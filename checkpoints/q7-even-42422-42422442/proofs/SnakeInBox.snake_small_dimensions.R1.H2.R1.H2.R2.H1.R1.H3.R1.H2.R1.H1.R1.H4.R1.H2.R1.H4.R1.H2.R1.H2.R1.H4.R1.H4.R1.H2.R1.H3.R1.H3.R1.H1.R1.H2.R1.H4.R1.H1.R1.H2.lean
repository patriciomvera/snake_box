import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H4_R1_H1_R1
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
private def s19634 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 136351119769646) (lf 57349) (lf 57349)) (node (lf 3288686629) (lf 9002776801278559600660) (lf 3288686629) (lf 3288686629)) (lf 581655) (lf 1148553160883421374)) (node (node (lf 13624254603) (lf 950349690724188172) (lf 13624254603) (lf 13624254603)) (node (lf 1499191) (lf 1071946878650089508) (lf 1499191) (lf 1499191)) (lf 8657838161) (lf 3457359)) (node (node (lf 46732801187861) (lf 116009886122026) (lf 46732801187861) (lf 46732801187861)) (node (lf 6912811079) (lf 1153035862406725680) (lf 6912811079) (lf 6912811079)) (lf 9150634525732254580904) (lf 878301994572759086)) (node (node (lf 1400995) (lf 7010429357724455305228) (lf 1400995) (lf 1400995)) (lf 131405666967751) (lf 2007157) (lf 136349643374616))) (node (node (node (lf 872488965) (lf 136351656640566) (lf 872488965) (lf 872488965)) (node (lf 61026184060967) (lf 81371108671508) (lf 61026184060967) (lf 61026184060967)) (lf 9076798002143725928598) (lf 3211529)) (node (node (lf 112159649513604) (lf 950349691261059092) (lf 112159649513604) (lf 112159649513604)) (node (lf 66524279136297) (lf 91263223595046) (lf 66524279136297) (lf 66524279136297)) (lf 1925283) (lf 3408225)) (node (node (lf 12282175639) (lf 140752454680624) (lf 12282175639) (lf 12282175639)) (node (lf 99135754527527676485877768) (lf 1044932977333436466) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (lf 110620845065368920025317422) (lf 786467)) (node (node (lf 88859811120682653817520134) (lf 6567806579146423091212) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (lf 62128917192783) (lf 16712130803) (lf 16643981340))) (node (node (node (lf 9597689991) (lf 13825212494) (lf 9597689991) (lf 9597689991)) (node (lf 1071961176664227982) (lf 8560036937906308562980) (lf 1071961176664227982) (lf 1071961176664227982)) (lf 761939) (lf 3506477)) (node (node (lf 96217938911367) (lf 950357388916310052) (lf 96217938911367) (lf 96217938911367)) (node (lf 69823216672815) (lf 801734195918815274) (lf 69823216672815) (lf 69823216672815)) (lf 16577798375) (lf 3375481)) (node (node (lf 2080612379) (lf 134155384815672) (lf 2080612379) (lf 2080612379)) (node (lf 15772262603) (lf 130849266565176) (lf 15772262603) (lf 15772262603)) (lf 8855513644349823500462) (lf 92368640737296)) (node (node (lf 31338833174565) (lf 801717706734059532) (lf 31338833174565) (lf 31338833174565)) (lf 132505178595529) (lf 113643749955258445950812216) (lf 116558836432926))) (node (node (node (lf 110511187370119) (lf 927851480844189768) (lf 110511187370119) (lf 110511187370119)) (node (lf 16308953267) (lf 936838887815643172) (lf 16308953267) (lf 16308953267)) (lf 6510321749) (lf 3522871)) (node (node (lf 936828446616682632) (lf 1099000915631702052) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 1613893) (lf 1044932977064558640) (lf 1613893) (lf 1613893)) (lf 132506789404841) (lf 10939924496)) (node (node (lf 999903581552459918) (lf 747672308155727880) (lf 999903581552459918) (lf 999903581552459918)) (lf 114912724033677) (lf 62129722499121) (lf 918813495263854608)) (node (node (lf 57728186064937) (lf 738671705970737172) (lf 57728186064937) (lf 57728186064937)) (lf 1744981) (lf 8523833459) (lf 131952670539816)))) (node (node (node (node (lf 1204357) (lf 13825065012) (lf 1204357) (lf 1204357)) (node (lf 7315218469) (lf 855765297221992468) (lf 7315218469) (lf 7315218469)) (lf 1777863) (lf 70927023743073)) (node (node (lf 13624500363) (lf 116007872364556) (lf 13624500363) (lf 13624500363)) (node (lf 34638307680295) (lf 9002866882067200196644) (lf 34638307680295) (lf 34638307680295)) (lf 106994141370981130044981282) (lf 3391829)) (node (node (lf 954846693886673028) (lf 1099000916034355242) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 13490512007) (lf 134148204101680) (lf 13490512007) (lf 13490512007)) (lf 16040943819) (lf 1080971124630487086)) (node (node (lf 3557072901) (lf 6272631652368769122316) (lf 3557072901) (lf 3557072901)) (lf 131405532717199) (lf 66528305913909) (lf 1116979577059786780))) (node (node (node (lf 11074084997) (lf 116561655005256) (lf 11074084997) (lf 11074084997)) (node (lf 61026049777679) (lf 7674701299961603538964) (lf 61026049777679) (lf 61026049777679)) (lf 8120901717) (lf 3440925)) (node (node (lf 43433863667727) (lf 122605479002132) (lf 43433863667727) (lf 43433863667727)) (node (lf 66524279119897) (lf 801731996895559718) (lf 66524279119897) (lf 66524279119897)) (lf 1876069) (lf 3514795)) (node (node (lf 12282224791) (lf 116010422992946) (lf 12282224791) (lf 12282224791)) (node (lf 128106595131529) (lf 1098976173398786098) (lf 128106595131529) (lf 128106595131529)) (lf 140203907735783) (lf 16107462768)) (node (node (lf 100616656707719) (lf 765688909715030028) (lf 100616656707719) (lf 100616656707719)) (lf 62127843418185) (lf 17114783987) (lf 109957605818396))) (node (node (node (lf 11208351879) (lf 14227865684) (lf 11208351879) (lf 11208351879)) (node (lf 62125695688745) (lf 6567806592340562624548) (lf 62125695688745) (lf 62125695688745)) (lf 1007691) (lf 3522863)) (node (node (lf 7600842271574514024582) (lf 122606552809508) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 17114325175) (lf 93465736577066) (lf 17114325175) (lf 17114325175)) (lf 16040911047) (lf 3473785)) (node (node (lf 1269907) (lf 116011630952516) (lf 1269907) (lf 1269907)) (node (lf 8634004080183119200394) (lf 9445669818923978719294) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 1974385) (lf 100065222246416)) (node (node (lf 26940786663433) (lf 1098955282677432332) (lf 26940786663433) (lf 26940786663433)) (lf 114912724066449) (lf 141303956300021) (lf 139648580960286))) (node (node (node (lf 110511187370117) (lf 8855365009061525962828) (lf 110511187370117) (lf 110511187370117)) (node (lf 64325255864371) (lf 1153011673150652452) (lf 64325255864371) (lf 64325255864371)) (lf 6241820701) (lf 3195205)) (node (node (lf 114358941221000) (lf 1004396186532397094) (lf 114358941221000) (lf 114358941221000)) (node (lf 117111747322053) (lf 1153019369732063280) (lf 117111747322053) (lf 117111747322053)) (lf 132506789388489) (lf 13087473688)) (node (node (lf 2080612369) (lf 1044909887320358920) (lf 2080612369) (lf 2080612369)) (lf 8117504253868195217548) (lf 111225898279995991730552880) (lf 86871619387416)) (node (node (lf 128104447402121) (lf 7674584206371291693076) (lf 128104447402121) (lf 128104447402121)) (lf 102762974726248130400632852) (lf 2007261) (lf 9371873823335123632168)))) (node (node (node (node (lf 1204359) (lf 17046683700) (lf 1204359) (lf 1204359)) (node (lf 7315267597) (lf 1098959680723877908) (lf 7315267597) (lf 7315267597)) (lf 2023635) (lf 141304358969585)) (node (node (lf 1946296333) (lf 950363984375562252) (lf 1946296333) (lf 1946296333)) (node (lf 1107989974220161190) (lf 936838889694953508) (lf 1107989974220161190) (lf 1107989974220161190)) (lf 1876163) (lf 3539285)) (node (node (lf 116558434312324) (lf 14965735472) (lf 116558434312324) (lf 116558434312324)) (node (lf 44535120453701) (lf 855781789896474674) (lf 44535120453701) (lf 44535120453701)) (lf 62129722712141) (lf 13423108168)) (node (node (lf 1026913085091496068) (lf 7010501415318493364236) (lf 1026913085091496068) (lf 1026913085091496068)) (lf 8781650092016033906830) (lf 16712114405) (lf 426012))) (node (node (node (lf 13221601413) (lf 139651399532616) (lf 13221601413) (lf 13221601413)) (node (lf 131403384971407) (lf 8781695095570539806740) (lf 131403384971407) (lf 131403384971407)) (lf 6510288921) (lf 3359007)) (node (node (lf 87420906365063) (lf 1071972719723921428) (lf 87420906365063) (lf 87420906365063)) (node (lf 1564843) (lf 1098969576328593446) (lf 1564843) (lf 1564843)) (lf 15638241477) (lf 3260777)) (node (node (lf 84122774184073) (lf 1153037515030003762) (lf 84122774184073) (lf 84122774184073)) (node (lf 8560226109437932765320) (lf 1098982770468175928) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 132507191861423) (lf 17046986878)) (node (node (lf 127005875298439) (lf 76969572433932) (lf 127005875298439) (lf 127005875298439)) (lf 62127843418129) (lf 16577781943) (lf 92369580261406))) (node (node (node (lf 7305658333200028598407) (lf 16643981408) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 7583703057) (lf 7674611236765148987428) (lf 7583703057) (lf 7583703057)) (lf 1810635) (lf 3326259)) (node (node (lf 3288473613) (lf 950373881590972452) (lf 3288473613) (lf 3288473613)) (node (lf 105015642808479) (lf 882798992701292586) (lf 105015642808479) (lf 105015642808479)) (lf 1908841) (lf 3416479)) (node (node (lf 1302559) (lf 1153052361456877678) (lf 1302559) (lf 1302559)) (node (lf 100344827939109294114947140) (lf 9445777915210640457808) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 62129856913489) (lf 116557896908816)) (node (node (lf 57727112241161) (lf 9445777877827245113356) (lf 57727112241161) (lf 57727112241161)) (lf 1080978823360118928) (lf 136905641238745) (lf 9371729708147047514152))) (node (node (node (lf 110512261243017) (lf 1004392885984198664) (lf 110512261243017) (lf 110512261243017)) (node (lf 31339638464533) (lf 801730900873592868) (lf 31339638464533) (lf 31339638464533)) (lf 1810637) (lf 3457353)) (node (node (lf 10403094675) (lf 1153037514224697382) (lf 10403094675) (lf 10403094675)) (node (lf 125908377247941) (lf 130849266139184) (lf 125908377247941) (lf 125908377247941)) (lf 128108474212521) (lf 1335324)) (node (node (lf 1946361873) (lf 74774038904840) (lf 1946361873) (lf 1946361873)) (lf 990906280989720716) (lf 140753663541480) (lf 900803493190074392)) (node (node (lf 1044928033423917192) (lf 747678905225494548) (lf 1044928033423917192) (lf 1044928033423917192)) (lf 9003002018649834406084) (lf 115457138711704186634747998) (lf 11677368366)))) (node (node (node (node (lf 1597579) (lf 113261912113206) (lf 1597579) (lf 1597579)) (node (lf 34637904994347) (lf 801722104780570644) (lf 34637904994347) (lf 34637904994347)) (lf 1826967) (lf 3293443)) (node (node (lf 112709673787525) (lf 1098994316951322636) (lf 112709673787525) (lf 112709673787525)) (node (lf 9076653868811560468630) (lf 1098968476817391652) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 1892547) (lf 3359067)) (node (node (lf 3691175943) (lf 14966161456) (lf 3691175943) (lf 3691175943)) (node (lf 57729259970569) (lf 1153019369732112434) (lf 57729259970569) (lf 57729259970569)) (lf 69826572574799) (lf 13825761358)) (node (node (lf 56628540153895) (lf 9002749775282748817420) (lf 56628540153895) (lf 56628540153895)) (lf 62127843434573) (lf 1117027414004498644) (lf 13825064988))) (node (node (node (lf 7231862348606289805445) (lf 131955086458956) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 855780147877691534) (lf 1153002877058121748) (lf 855780147877691534) (lf 855780147877691534)) (lf 14564368537) (lf 3490079)) (node (node (lf 113810124972175) (lf 950352990869733412) (lf 113810124972175) (lf 113810124972175)) (node (lf 1400987) (lf 882798990016774186) (lf 1400987) (lf 1400987)) (lf 15369543845) (lf 3441009)) (node (node (lf 118757524684948) (lf 127558314950712) (lf 118757524684948) (lf 118757524684948)) (node (lf 1663051) (lf 1098992666072973368) (lf 1663051) (lf 1663051)) (lf 140203773452463) (lf 756683904920027152)) (node (node (lf 8486322021408760414342) (lf 76973062094860) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 62128917192721) (lf 66528306077753) (lf 100066161770526))) (node (node (node (lf 79791760605869320014209028) (lf 139654620758136) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 63225610018867) (lf 801730896981262372) (lf 63225610018867) (lf 63225610018867)) (lf 1728715) (lf 3522869)) (node (node (lf 114908697059469) (lf 116009483468836) (lf 114908697059469) (lf 114908697059469)) (node (lf 565315) (lf 9445804915917683802154) (lf 565315) (lf 565315)) (lf 66527500509225) (lf 3441023)) (node (node (lf 86441664369572064459407374) (lf 738665108900970504) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 100344827939107644646129676) (lf 1071984262045859944) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 70926084186217) (lf 139647641436176)) (node (node (lf 31338833158153) (lf 666610817424326670) (lf 31338833158153) (lf 31338833158153)) (lf 1745107) (lf 1153058410315284696) (lf 112161460944936))) (node (node (node (lf 7379454317793767399556) (lf 1044951121154342920) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 11363446580124630417428) (lf 882795691481956388) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 778271) (lf 3457357)) (node (node (lf 1220629) (lf 116009885696042) (lf 1220629) (lf 1220629)) (node (lf 8412670170696942895236) (lf 107759387836464) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 136904835670185) (lf 10940039198)) (node (node (lf 319523) (lf 6272559594774731063308) (lf 319523) (lf 319523)) (lf 100949364644900102929432590) (lf 7852679219) (lf 113259898847256)) (node (node (lf 11745452171) (lf 765693303735009300) (lf 11745452171) (lf 11745452171)) (lf 729159) (lf 141304358887615) (lf 113261375242286))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 139649654702126) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 3288686605) (lf 9445498659048394145812) (lf 3288686605) (lf 3288686605)) (lf 103367511432038938879508502) (lf 2105473)) (node (node (lf 10403045515) (lf 1004392886252634124) (lf 10403045515) (lf 10403045515)) (node (lf 34638441930803) (lf 1098968476816965668) (lf 34638441930803) (lf 34638441930803)) (lf 106390194929471084095537232) (lf 3490127)) (node (node (lf 117108257235091) (lf 122606955888682) (lf 117108257235091) (lf 117108257235091)) (node (lf 4899528711) (lf 127550597431344) (lf 4899528711) (lf 4899528711)) (lf 9150666052579047833768) (lf 11678277678)) (node (node (lf 1466531) (lf 666609717912698892) (lf 1466531) (lf 1466531)) (lf 131405666967695) (lf 66528306159669) (lf 139648178307096))) (node (node (node (lf 4630585349) (lf 139650191573046) (lf 4630585349) (lf 4630585349)) (node (lf 34637904994319) (lf 1071938082557067284) (lf 34637904994319) (lf 34637904994319)) (lf 1777753) (lf 3326217)) (node (node (lf 112159850864772) (lf 1004392886789505044) (lf 112159850864772) (lf 112159850864772)) (node (lf 66524279136281) (lf 936839987327270950) (lf 66524279136281) (lf 66524279136281)) (lf 1990851) (lf 3440993)) (node (node (lf 10671546515) (lf 116010422566962) (lf 10671546515) (lf 10671546515)) (node (lf 128107132035271) (lf 8781695112063214223410) (lf 128107132035271) (lf 128107132035271)) (lf 140203907735787) (lf 1335392)) (node (node (lf 100617059377319) (lf 765688906225369100) (lf 100617059377319) (lf 100617059377319)) (lf 53331750412305) (lf 17114800375) (lf 17046683676))) (node (node (node (lf 10134560903) (lf 131955220676686) (lf 10134560903) (lf 10134560903)) (node (lf 3288719401) (lf 9002758795676143108132) (lf 3288719401) (lf 3288719401)) (lf 761931) (lf 3440943)) (node (node (lf 113810124955783) (lf 1004400584444756004) (lf 113810124955783) (lf 113810124955783)) (node (lf 69823216672799) (lf 801734199408476202) (lf 69823216672799) (lf 69823216672799)) (lf 15638257863) (lf 3408249)) (node (node (lf 10671579283) (lf 140751649374264) (lf 10671579283) (lf 10671579283)) (node (lf 13758980235) (lf 134148204101688) (lf 13758980235) (lf 13758980235)) (lf 9372026984762365821102) (lf 756683908678221840)) (node (node (lf 22542605918217) (lf 9002812825677532119052) (lf 22542605918217) (lf 22542605918217)) (lf 114912858284177) (lf 113643491687329514818043960) (lf 10603986974))) (node (node (node (lf 84122371432581) (lf 8855365006862502707272) (lf 84122371432581) (lf 84122371432581)) (node (lf 1089971177395601554) (lf 1044925280483147812) (lf 1089971177395601554) (lf 1089971177395601554)) (lf 6510321741) (lf 3277113)) (node (node (lf 936828446616682632) (lf 1153037514090479652) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 46734412161093) (lf 97863783039024) (lf 46734412161093) (lf 46734412161093)) (lf 136904835915945) (lf 13087408144)) (node (node (lf 999903581552427150) (lf 747672308692598792) (lf 999903581552427150) (lf 999903581552427150)) (lf 121510062301325) (lf 62129454063665) (lf 8855355968876922372112)) (node (node (lf 57727649128457) (lf 6567779561946705330196) (lf 57727649128457) (lf 57727649128457)) (lf 64327135043605) (lf 8523833451) (lf 136350717116456)))) (node (node (node (node (lf 1335429) (lf 14227767348) (lf 1335429) (lf 1335429)) (node (lf 7315218445) (lf 1044916484390125588) (lf 7315218445) (lf 7315218445)) (lf 2023641) (lf 70926621089889)) (node (node (lf 7453250302387237781643) (lf 1004400582834143244) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 93696104730989123407757334) (lf 9445588739837034741796) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 1892581) (lf 3424597)) (node (node (lf 116558434312338) (lf 116010422517808) (lf 116558434312338) (lf 116558434312338)) (node (lf 13893165191) (lf 140746079174704) (lf 13893165191) (lf 13893165191)) (lf 16040943787) (lf 1335348)) (node (node (lf 6778429477) (lf 738667307924226060) (lf 6778429477) (lf 6778429477)) (lf 8781650092566125297862) (lf 64328208916533) (lf 11274616860))) (node (node (node (lf 13221568645) (lf 13422559304) (lf 13221568645) (lf 13221568645)) (node (lf 91277957943850287122137102) (lf 855765300309114900) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (lf 5973385241) (lf 3473693)) (node (node (lf 87420906365067) (lf 116008409301012) (lf 87420906365067) (lf 87420906365067)) (node (lf 66524279021593) (lf 882796790993584166) (lf 66524279021593) (lf 66524279021593)) (lf 7047258181) (lf 3195235)) (node (node (lf 12282159239) (lf 122607492759602) (lf 12282159239) (lf 12282159239)) (node (lf 128107668971721) (lf 1153019369732538418) (lf 128107668971721) (lf 128107668971721)) (lf 132507192058031) (lf 16107724912)) (node (node (lf 127005875314855) (lf 9002776796880513089548) (lf 127005875314855) (lf 127005875314855)) (lf 44535388905489) (lf 16577880247) (lf 954876376337989660))) (node (node (node (lf 13355835527) (lf 136353669906516) (lf 13355835527) (lf 13355835527)) (node (lf 62125695688721) (lf 765702100364902436) (lf 62125695688721) (lf 62125695688721)) (lf 614427) (lf 3211569)) (node (node (lf 1187857) (lf 950363985986175012) (lf 1187857) (lf 1187857)) (node (lf 12819226783) (lf 1098971775351849002) (lf 12819226783) (lf 12819226783)) (lf 16040911015) (lf 3506553)) (node (node (lf 1269899) (lf 134154579509356) (lf 1269899) (lf 1269899)) (node (lf 1679437) (lf 1098986069003436100) (lf 1679437) (lf 1679437)) (lf 62129856946281) (lf 109960827043856)) (node (node (lf 57727649128487) (lf 1152998479011184652) (lf 57727649128487) (lf 57727649128487)) (lf 132505178579089) (lf 136905775554793) (lf 95668786282536))) (node (node (node (lf 92919001391241) (lf 1080976068271931468) (lf 92919001391241) (lf 92919001391241)) (node (lf 29140480991253) (lf 801730897383931940) (lf 29140480991253) (lf 29140480991253)) (lf 6241755165) (lf 3342661)) (node (node (lf 1204243) (lf 116009617195046) (lf 1204243) (lf 1204243)) (node (lf 112713432342661) (lf 114354578456624) (lf 112713432342661) (lf 112713432342661)) (lf 132506789388457) (lf 900827138058944536)) (node (node (lf 6509813789) (lf 1071931485487235080) (lf 6509813789) (lf 6509813789)) (lf 936861435992506508) (lf 111225898279994892218925104) (lf 92369177608216)) (node (node (lf 128104447385737) (lf 738671709997269012) (lf 128104447385737) (lf 128104447385737)) (lf 102762974726246480931749908) (lf 17181868252) (lf 1080956277062631464)))) (node (node (node (node (lf 1335431) (lf 1117009263874179124) (lf 1335431) (lf 1335431)) (node (lf 7315169293) (lf 1153002877057630228) (lf 7315169293) (lf 7315169293)) (lf 1728663) (lf 17249018097)) (node (node (lf 1946263557) (lf 1004407179904008204) (lf 1946263557) (lf 1946263557)) (node (lf 1107989974220161174) (lf 9002947946860493013028) (lf 1107989974220161174) (lf 1107989974220161174)) (lf 1876131) (lf 3359063)) (node (node (lf 1237015) (lf 116011630624816) (lf 1237015) (lf 1237015)) (node (lf 57729796874311) (lf 936846584397103154) (lf 57729796874311) (lf 57729796874311)) (lf 62129722662989) (lf 13423370312)) (node (node (lf 125355399856260) (lf 7674584201973245181964) (lf 125355399856260) (lf 125355399856260)) (lf 1712209) (lf 16712114389) (lf 12214255644))) (node (node (node (lf 11074183301) (lf 113263388508236) (lf 11074183301) (lf 11074183301)) (node (lf 105015105872015) (lf 9445777882225291624468) (lf 105015105872015) (lf 105015105872015)) (lf 8120901705) (lf 3408159)) (node (node (lf 96216999387271) (lf 1153037513016737812) (lf 96216999387271) (lf 96216999387271)) (node (lf 1564827) (lf 801734195516145706) (lf 1564827) (lf 1564827)) (lf 15638241445) (lf 3211631)) (node (node (lf 119307280490633) (lf 1153044112099770418) (lf 119307280490633) (lf 119307280490633)) (node (lf 8560262138234951729288) (lf 1153025966801928248) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 140203773485263) (lf 17047249022)) (node (node (lf 6715398561535624495238) (lf 855760899175481356) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 62128917192777) (lf 9372063017957968363702) (lf 756691605259616286))) (node (node (node (lf 1122313) (lf 17046683744) (lf 1122313) (lf 1122313)) (node (lf 11216124826914795094032) (lf 765702103854563364) (lf 11216124826914795094032) (lf 11216124826914795094032)) (lf 1810587) (lf 3375413)) (node (node (lf 3288473609) (lf 1004417077119418404) (lf 3288473609) (lf 3288473609)) (node (lf 140200551833775) (lf 936842188229836842) (lf 140200551833775) (lf 140200551833775)) (lf 66528037642343) (lf 3359103)) (node (node (lf 2080563215) (lf 630578717843881992) (lf 2080563215) (lf 2080563215)) (node (lf 100344237589254090412032012) (lf 1071971067906326608) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 62129856913457) (lf 9664462864)) (node (node (lf 31339370061861) (lf 1098955282677858316) (lf 31339370061861) (lf 31339370061861)) (lf 1080978823360086160) (lf 141303956185305) (lf 11274715176))) (node (node (node (lf 7379454313395251101828) (lf 950352988990685192) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 64325255864357) (lf 9002812838871671652388) (lf 64325255864357) (lf 64325255864357)) (lf 794719) (lf 3375437)) (node (node (lf 12013707411) (lf 116009885630506) (lf 12013707411) (lf 12013707411)) (node (lf 117111747289221) (lf 134148203675696) (lf 117111747289221) (lf 117111747289221)) (lf 136905372803273) (lf 548892)) (node (node (lf 6509797401) (lf 1152996279987929096) (lf 6509797401) (lf 6509797401)) (lf 100949364644900102929465414) (lf 132507124957392) (lf 100065759117336)) (node (node (lf 127554691580040) (lf 747678905762365460) (lf 127554691580040) (lf 127554691580040)) (lf 8117540287063797563540) (lf 115457138711704186634616894) (lf 100067235512366)))) (node (node (node (node (lf 1335443) (lf 116560447045686) (lf 1335443) (lf 1335443)) (node (lf 26941189349391) (lf 9002812830075578630164) (lf 26941189349391) (lf 26941189349391)) (lf 2023623) (lf 3350935)) (node (node (lf 79174300680324) (lf 1004396184921784334) (lf 79174300680324) (lf 79174300680324)) (node (lf 31339772813353) (lf 1153011673151143972) (lf 31339772813353) (lf 31339772813353)) (lf 1892515) (lf 3391835)) (node (node (lf 10268893331) (lf 130856849883184) (lf 10268893331) (lf 10268893331)) (node (lf 57729796874249) (lf 9445588747533616136242) (lf 57729796874249) (lf 57729796874249)) (lf 69826572574767) (lf 13826023502)) (node (node (lf 30239724199943) (lf 9445471633052583362572) (lf 30239724199943) (lf 30239724199943)) (lf 44535523155985) (lf 8523817079) (lf 14227767324))) (node (node (node (lf 2617319431) (lf 136353133035596) (lf 2617319431) (lf 2617319431)) (node (lf 1071961176664260774) (lf 747687701318516772) (lf 1071961176664260774) (lf 1071961176664260774)) (lf 16711885001) (lf 3162407)) (node (node (lf 113811198713999) (lf 1004396186398179364) (lf 113811198713999) (lf 113811198713999)) (node (lf 104465551409306) (lf 93465736511530) (lf 104465551409306) (lf 104465551409306)) (lf 7449927719) (lf 3457393)) (node (node (lf 972861642219094152) (lf 14160855096) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 5302231115) (lf 127550597431352) (lf 5302231115) (lf 5302231115)) (lf 140203773255855) (lf 9663905808)) (node (node (lf 8486322024707295297670) (lf 1098955282677366796) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 114912858317001) (lf 70926621024313) (lf 109961766567966))) (node (node (node (lf 84122371432583) (lf 7600977402648716738632) (lf 84122371432583) (lf 84122371432583)) (node (lf 92487031301390908245950482) (lf 90163711967268) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (lf 1728667) (lf 3359031)) (node (node (lf 114908697059465) (lf 122606553235492) (lf 114908697059465) (lf 114908697059465)) (node (lf 1614019) (lf 9445831937515448074282) (lf 1614019) (lf 1614019)) (lf 108807751488355205487591464) (lf 3473791)) (node (node (lf 87421577519247) (lf 6567779555349635563528) (lf 87421577519247) (lf 87421577519247)) (node (lf 100344827939109294114897932) (lf 1099005860212736104) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 62129722695761) (lf 7527172381168909221904)) (node (node (lf 57728185999397) (lf 1044913185855307790) (lf 57728185999397) (lf 57728185999397)) (lf 1728707) (lf 1121531563521933528) (lf 113260972589096))) (node (node (node (lf 9597722763) (lf 1153037512211431432) (lf 9597722763) (lf 9597722763)) (node (lf 11363716797751741530132) (lf 936838887815708708) (lf 11363716797751741530132) (lf 11363716797751741530132)) (lf 1827023) (lf 3490125)) (node (node (lf 29139004497941) (lf 950367284923760682) (lf 29139004497941) (lf 29139004497941)) (node (lf 8412670172895966150788) (lf 1044949469739221040) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 9150666052579048063176) (lf 10603749406)) (node (node (lf 417827) (lf 666609713886167052) (lf 417827) (lf 417827)) (lf 100949364644899552838074382) (lf 16577896691) (lf 116558433779736)) (node (node (lf 15772016811) (lf 6567806583544469602324) (lf 15772016811) (lf 15772016811)) (lf 974937) (lf 1153061708850118878) (lf 116559910174766))))) (node (node (node (node (node (lf 1106053) (lf 12214255668) (lf 1106053) (lf 1106053)) (node (lf 7315267627) (lf 801722100888240148) (lf 7315267627) (lf 7315267627)) (lf 1777875) (lf 70927023808625)) (node (node (lf 11476787339) (lf 950352989259120652) (lf 11476787339) (lf 11476787339)) (node (lf 31339772796967) (lf 1153011673150717988) (lf 31339772796967) (lf 31339772796967)) (lf 843877) (lf 3539279)) (node (node (lf 117108257235077) (lf 1071979318270083114) (lf 117108257235077) (lf 117108257235077)) (node (lf 13893181639) (lf 1071984262045827120) (lf 13893181639) (lf 13893181639)) (lf 9150666052578913616040) (lf 13087653934)) (node (node (lf 1351717) (lf 9002677717688710758412) (lf 1351717) (lf 1351717)) (lf 131405532717255) (lf 64329148440629) (lf 756691601501437980))) (node (node (node (lf 9463472261) (lf 112163608428616) (lf 9463472261) (lf 9463472261)) (node (lf 61026184060943) (lf 1098959680723943444) (lf 61026184060943) (lf 61026184060943)) (lf 6510288981) (lf 3375389)) (node (node (lf 1171471) (lf 950352989795991572) (lf 1171471) (lf 1171471)) (node (lf 31339638497305) (lf 1044926379994775590) (lf 31339638497305) (lf 31339638497305)) (lf 1597603) (lf 3473761)) (node (node (lf 12282159251) (lf 122607492333618) (lf 12282159251) (lf 12282159251)) (node (lf 128106595147913) (lf 9003056040948131495986) (lf 128106595147913) (lf 128106595147913)) (lf 132507192090831) (lf 786499)) (node (node (lf 96218610196615) (lf 7231889365801174908940) (lf 96218610196615) (lf 96218610196615)) (lf 62127843434513) (lf 16712130791) (lf 927851479636181020))) (node (node (node (lf 11208302727) (lf 136353267253326) (lf 11208302727) (lf 11208302727)) (node (lf 3288719377) (lf 9445480653445977653284) (lf 3288719377) (lf 3288719377)) (lf 1007709) (lf 3457327)) (node (node (lf 113811198828687) (lf 90165523972132) (lf 113811198828687) (lf 113811198828687)) (node (lf 12819292335) (lf 9002812842170206535722) (lf 12819292335) (lf 12819292335)) (lf 15638257831) (lf 3424633)) (node (node (lf 10671579275) (lf 140752454680632) (lf 10671579275) (lf 10671579275)) (node (lf 15772278987) (lf 140746079174712) (lf 15772278987) (lf 15772278987)) (lf 9372026984762097385646) (lf 95667175669776)) (node (node (lf 57727112241189) (lf 9445534683447366664204) (lf 57727112241189) (lf 57727112241189)) (lf 132505178595473) (lf 113643749955258445145505848) (lf 131951999451166))) (node (node (node (lf 92918464454789) (lf 1080973869248675912) (lf 92918464454789) (lf 92918464454789)) (node (lf 31339638579237) (lf 90167201628196) (lf 31339638579237) (lf 31339638579237)) (lf 6510321693) (lf 3350935)) (node (node (lf 114358941237388) (lf 1153044111160246308) (lf 114358941237388) (lf 114358941237388)) (node (lf 55530505183301) (lf 1071954575231434800) (lf 55530505183301) (lf 55530505183301)) (lf 128108608430249) (lf 878297595049787416)) (node (node (lf 8191210140077751713934) (lf 8560036922513145774088) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 121509793800333) (lf 70926083956785) (lf 1080943082923098128)) (node (node (lf 57728185999369) (lf 738671706507608084) (lf 57728185999369) (lf 57728185999369)) (lf 102762974726248130400632900) (lf 2105589) (lf 139649252048936)))) (node (node (node (node (lf 1597573) (lf 786484) (lf 1597573) (lf 1597573)) (node (lf 3288637453) (lf 81371108605972) (lf 3288637453) (lf 3288637453)) (lf 1777815) (lf 17249067257)) (node (node (lf 1155085) (lf 116007872430092) (lf 1155085) (lf 1155085)) (node (lf 135801968418983) (lf 882795694166409252) (lf 135801968418983) (lf 135801968418983)) (lf 1925349) (lf 3473749)) (node (node (lf 954846693886673028) (lf 122607492284464) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 8486430125394151096454) (lf 1153052355081388080) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 15772246187) (lf 1597492)) (node (node (lf 92370051022980) (lf 6567779557548658819084) (lf 92370051022980) (lf 92370051022980)) (lf 8191291231262545068174) (lf 16712114419) (lf 92365419511836))) (node (node (node (lf 10000375941) (lf 131954818023496) (lf 10000375941) (lf 10000375941)) (node (lf 96218744414351) (lf 9445669795834234535956) (lf 96218744414351) (lf 96218744414351)) (lf 6510288969) (lf 3490077)) (node (node (lf 96216999387275) (lf 116008409726996) (lf 96216999387275) (lf 96216999387275)) (node (lf 11511308765289750265880) (lf 936839987327336486) (lf 11511308765289750265880) (lf 11511308765289750265880)) (lf 7315693637) (lf 3309923)) (node (node (lf 1253401) (lf 1098994319501459506) (lf 1253401) (lf 1253401)) (node (lf 8560262142083443769540) (lf 9445831941913494585394) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 140203907735759) (lf 16644333688)) (node (node (lf 100617059360903) (lf 9445498654650347634700) (lf 100617059360903) (lf 100617059360903)) (lf 62128917192781) (lf 17114783975) (lf 113256140750876))) (node (node (node (lf 11208417415) (lf 139652204838996) (lf 11208417415) (lf 11208417415)) (node (lf 3288670225) (lf 7010528450110397169700) (lf 3288670225) (lf 3288670225)) (lf 1007643) (lf 3244337)) (node (node (lf 1140957193) (lf 1004407181514620964) (lf 1140957193) (lf 1140957193)) (node (lf 17114325167) (lf 1153014971685601322) (lf 17114325167) (lf 17114325167)) (lf 16577781927) (lf 3187075)) (node (node (lf 1946329101) (lf 134155384815724) (lf 1946329101) (lf 1946329101)) (node (lf 59928820162629) (lf 1044949470007853136) (lf 59928820162629) (lf 59928820162629)) (lf 62129856946257) (lf 112159850332176)) (node (node (lf 31338833174537) (lf 855760902262603788) (lf 31338833174537) (lf 31338833174537)) (lf 132505178546321) (lf 141303956300009) (lf 7600842277067709333544))) (node (node (node (lf 110511187435657) (lf 1080977167783559246) (lf 110511187435657) (lf 110511187435657)) (node (lf 64324987412517) (lf 7231925407792333471780) (lf 64324987412517) (lf 64324987412517)) (lf 14832804045) (lf 3408201)) (node (node (lf 3422724115) (lf 122606686961702) (lf 3422724115) (lf 3422724115)) (node (lf 125908377215173) (lf 127550328602672) (lf 125908377215173) (lf 125908377215173)) (lf 136904835899593) (lf 1080971123154092056)) (node (node (lf 6509813785) (lf 801715507710803976) (lf 6509813785) (lf 6509813785)) (lf 990906280989769868) (lf 141303419363561) (lf 95667712540696)) (node (node (lf 92919873962120) (lf 9002749779680795328532) (lf 92919873962120) (lf 92919873962120)) (lf 134705007206549) (lf 2089087) (lf 1144006672785342504)))) (node (node (node (node (lf 1204363) (lf 109963377180726) (lf 1204363) (lf 1204363)) (node (lf 1351139265060569100) (lf 801722101290909716) (lf 1351139265060569100) (lf 1351139265060569100)) (lf 1827015) (lf 141304291852528)) (node (node (lf 5167620109) (lf 116007872856076) (lf 5167620109) (lf 5167620109)) (node (lf 1107986125593821334) (lf 9445669804630327558180) (lf 1107986125593821334) (lf 1107986125593821334)) (lf 1925351) (lf 3424599)) (node (node (lf 3691192343) (lf 127558314950704) (lf 3691192343) (lf 3691192343)) (node (lf 44535120453641) (lf 97863783088178) (lf 44535120453641) (lf 44535120453641)) (lf 7584194637) (lf 13691543628)) (node (node (lf 1368103) (lf 738667311950757900) (lf 1368103) (lf 1368103)) (lf 44535523156041) (lf 136905641205973) (lf 13422362652))) (node (node (node (lf 13221666949) (lf 116561923440716) (lf 13221666949) (lf 13221666949)) (node (lf 131404458746023) (lf 1071938082557493268) (lf 131404458746023) (lf 131404458746023)) (lf 14564368585) (lf 3440927)) (node (node (lf 113809185431687) (lf 1153044110086504468) (lf 113809185431687) (lf 113809185431687)) (node (lf 1466539) (lf 93462246850602) (lf 1466539) (lf 1466539)) (lf 16443547845) (lf 3285391)) (node (node (lf 84122707067016) (lf 116011227922488) (lf 84122707067016) (lf 84122707067016)) (node (lf 8560262142083443769480) (lf 107759387836472) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 140203773485231) (lf 954873085252239432)) (node (node (lf 8486322024707362447522) (lf 882782497342357516) (lf 8486322024707362447522) (lf 8486322024707362447522)) (lf 53331750363153) (lf 2039929) (lf 95668115193886))) (node (node (node (lf 79790579942186610048679940) (lf 136355548954736) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 1466419) (lf 9002776810074652622884) (lf 1466419) (lf 1466419)) (lf 1827019) (lf 3391797)) (node (node (lf 44533509398537) (lf 1044951123033391140) (lf 44533509398537) (lf 44533509398537)) (node (lf 140200551833759) (lf 1098971775352274986) (lf 140200551833759) (lf 140200551833759)) (lf 66528037642313) (lf 3383707)) (node (node (lf 4228112407) (lf 630578718380752904) (lf 4228112407) (lf 4228112407)) (node (lf 100344827885064449117683724) (lf 1153035862406955088) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (lf 70926084202545) (lf 131951059927056)) (node (node (lf 26940786647049) (lf 1152998479011610636) (lf 26940786647049) (lf 26940786647049)) (lf 1080978823225868432) (lf 9445854497302812360920) (lf 100066832859176))) (node (node (node (lf 7379454317793297612932) (lf 122604673695752) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 64325255864341) (lf 9445534696641506197540) (lf 64325255864341) (lf 64325255864341)) (lf 778319) (lf 3391821)) (node (node (lf 12013723795) (lf 122606955397162) (lf 12013723795) (lf 12013723795)) (node (lf 7822338331541218279556) (lf 140746078748720) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 136905372803241) (lf 1597468)) (node (node (lf 6509797393) (lf 1098953083654602760) (lf 6509797393) (lf 6509797393)) (lf 100948774286038799349235726) (lf 140753663541456) (lf 109961363914776)) (node (node (lf 127554691563656) (lf 7010510426915794632724) (lf 127554691563656) (lf 127554691563656)) (lf 9003002018649834406036) (lf 115457138711701987074490430) (lf 109962840309806)))) (node (node (node (node (lf 1597587) (lf 12214599734) (lf 1597587) (lf 1597587)) (node (lf 61026184060971) (lf 9445534687845413175316) (lf 61026184060971) (lf 61026184060971)) (lf 1630359) (lf 3514795)) (node (node (lf 918813498284261508) (lf 122605076348942) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 31339772813337) (lf 9445804912619148918820) (lf 31339772813337) (lf 31339772813337)) (lf 1990891) (lf 3318163)) (node (node (lf 10671562903) (lf 134154579509296) (lf 10671562903) (lf 10671562903)) (node (lf 99135754527527676485877828) (lf 882803390747803698) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (lf 62129856700463) (lf 14228414548)) (node (node (lf 88858040197222780681601030) (lf 747674507178983436) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 53331750412361) (lf 8121147447) (lf 786460))) (node (node (node (lf 2617368583) (lf 139651667968076) (lf 2617368583) (lf 2617368583)) (node (lf 1071952929991475342) (lf 747687701855387684) (lf 1071952929991475342) (lf 1071952929991475342)) (lf 14564270233) (lf 3211559)) (node (node (lf 96217938911371) (lf 116009482977316) (lf 96217938911371) (lf 96217938911371)) (node (lf 1564735) (lf 1098971775351783466) (lf 1564735) (lf 1564735)) (lf 6912794663) (lf 3482023)) (node (node (lf 118757524684936) (lf 14966161464) (lf 118757524684936) (lf 118757524684936)) (node (lf 7181295691) (lf 1071984262045827128) (lf 7181295691) (lf 7181295691)) (lf 9372026984762366017742) (lf 6198817656675055681552)) (node (node (lf 1384489) (lf 1152998479011119116) (lf 1384489) (lf 1384489)) (lf 132505178595533) (lf 113643749955258445950943320) (lf 112160789856286))) (node (node (node (lf 92918464454791) (lf 918844281589432392) (lf 92918464454791) (lf 92918464454791)) (node (lf 11289920813158002606098) (lf 855774093315014692) (lf 11289920813158002606098) (lf 11289920813158002606098)) (lf 1663131) (lf 3424567)) (node (node (lf 114908697043081) (lf 1071979317867429924) (lf 114908697043081) (lf 114908697043081)) (node (lf 1630403) (lf 97860293378096) (lf 1630403) (lf 1630403)) (lf 108807751488355205353373736) (lf 3506559)) (node (node (lf 999886538786652302) (lf 738665109437841416) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 114912724082829) (lf 1153052355081388140) (lf 114912724082829) (lf 114912724082829)) (lf 62129722695729) (lf 900799096754339856)) (node (node (lf 57727112224777) (lf 6125057704176870785044) (lf 57727112224777) (lf 57727112224777)) (lf 1990867) (lf 1153058410315186392) (lf 116559507521576))) (node (node (node (lf 10403029131) (lf 950340894631034892) (lf 10403029131) (lf 10403029131)) (node (lf 11363716796102272647188) (lf 1044925280483213348) (lf 11363716796102272647188) (lf 11363716796102272647188)) (lf 2089183) (lf 3359055)) (node (node (lf 46731190542357) (lf 950373881993625642) (lf 46731190542357) (lf 46731190542357)) (node (lf 1630279) (lf 114356457701424) (lf 1630279) (lf 1630279)) (lf 9150666052579048063144) (lf 13087522846)) (node (node (lf 1351843) (lf 6567707499954620760076) (lf 1351843) (lf 1351843)) (lf 131405666967755) (lf 16443662515) (lf 10201333784)) (node (node (lf 15771984011) (lf 765693304271880212) (lf 15771984011) (lf 15771984011)) (lf 729111) (lf 1153061708849987774) (lf 11677728814))))) (node (node (node (node (node (lf 1138821) (lf 13422362676) (lf 1138821) (lf 1138821)) (node (lf 2885984269) (lf 81367618945044) (lf 2885984269) (lf 2885984269)) (lf 1827033) (lf 70927023808609)) (node (node (lf 13624270987) (lf 1004396184787566604) (lf 13624270987) (lf 13624270987)) (node (lf 34638441930791) (lf 855774096402137124) (lf 34638441930791) (lf 34638441930791)) (lf 942183) (lf 3375445)) (node (node (lf 83572884127876) (lf 1098994318964588586) (lf 83572884127876) (lf 83572884127876)) (node (lf 15503794375) (lf 130849266565168) (lf 15503794375) (lf 15503794375)) (lf 7449976939) (lf 900827139535339566)) (node (node (lf 3557105701) (lf 9445399575458545303564) (lf 3557105701) (lf 3557105701)) (lf 113813078204559) (lf 66528306044981) (lf 10603446300))) (node (node (node (lf 10000343173) (lf 113263120072776) (lf 10000343173) (lf 10000343173)) (node (lf 61026049810447) (lf 1153002877057695764) (lf 61026049810447) (lf 61026049810447)) (lf 5973385289) (lf 3391773)) (node (node (lf 43433863553039) (lf 116008409235476) (lf 43433863553039) (lf 43433863553039)) (node (lf 66524279119913) (lf 1071947978161651750) (lf 66524279119913) (lf 66524279119913)) (lf 8929278100447367282850) (lf 3490145)) (node (node (lf 10671546503) (lf 950363986925699122) (lf 10671546503) (lf 10671546503)) (node (lf 128107132035269) (lf 1071954575231909938) (lf 128107132035269) (lf 128107132035269)) (lf 132507192090799) (lf 1597536)) (node (node (lf 127005338443943) (lf 7674611223571009454092) (lf 127005338443943) (lf 127005338443943)) (lf 53331750395977) (lf 16712130743) (lf 954873077803057180))) (node (node (node (lf 13355786375) (lf 139651802185806) (lf 13355786375) (lf 13355786375)) (node (lf 7583703087) (lf 765702099828031524) (lf 7583703087) (lf 7583703087)) (lf 1007699) (lf 3506479)) (node (node (lf 7600842263877932630150) (lf 116009483042852) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 12819292319) (lf 9445534699940041080874) (lf 12819292319) (lf 12819292319)) (lf 16577847527) (lf 3449251)) (node (node (lf 1302683) (lf 122608298065982) (lf 1302683) (lf 1302683)) (node (lf 13893197963) (lf 1153055653616320568) (lf 13893197963) (lf 13893197963)) (lf 9372022478413690945710) (lf 9664102416)) (node (node (lf 31339370061863) (lf 76973062160396) (lf 31339370061863) (lf 31339370061863)) (lf 132505178579145) (lf 113643749955257345633878072) (lf 136350046027806))) (node (node (node (lf 92919001325701) (lf 927853679867445324) (lf 92919001325701) (lf 92919001325701)) (node (lf 31339638579221) (lf 1098968476816900132) (lf 31339638579221) (lf 31339638579221)) (lf 6241820749) (lf 3547567)) (node (node (lf 114358941237384) (lf 950352991003951142) (lf 114358941237384) (lf 114358941237384)) (node (lf 97926681079912863791333380) (lf 1098976173398310960) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 136905372803301) (lf 878301993096364056)) (node (node (lf 2080612377) (lf 74770549178376) (lf 2080612377) (lf 2080612377)) (lf 990906280989769924) (lf 111225898279995991998988336) (lf 10200776728)) (node (node (lf 128104447402149) (lf 7010501419716539875348) (lf 128104447402149) (lf 128104447402149)) (lf 102762089264516544363790356) (lf 2105565) (lf 8855364989270316662824)))) (node (node (node (node (lf 1138823) (lf 16643981364) (lf 1138823) (lf 1138823)) (node (lf 7315267621) (lf 1071938082557001748) (lf 7315267621) (lf 7315267621)) (lf 1728711) (lf 17249067249)) (node (node (lf 1946263563) (lf 122604942196748) (lf 1946263563) (lf 1946263563)) (node (lf 855784546461073558) (lf 8560226089090658467876) (lf 855784546461073558) (lf 855784546461073558)) (lf 1990885) (lf 3490133)) (node (node (lf 116558232961156) (lf 14160429104) (lf 116558232961156) (lf 116558232961156)) (node (lf 1646665) (lf 1153055653616320560) (lf 1646665) (lf 1646665)) (lf 130857655943338) (lf 12215148598)) (node (node (lf 125355601207458) (lf 738667308461096972) (lf 125355601207458) (lf 125355601207458)) (lf 8781650092566125265038) (lf 16443662549) (lf 11677319196))) (node (node (node (lf 11074117765) (lf 136352864600136) (lf 11074117765) (lf 11074117765)) (node (lf 131403384971431) (lf 1044916484659019796) (lf 131403384971431) (lf 131403384971431)) (lf 8120967257) (lf 3522845)) (node (node (lf 113809185431691) (lf 122605479493652) (lf 113809185431691) (lf 113809185431691)) (node (lf 1564851) (lf 1044926379994841126) (lf 1564851) (lf 1564851)) (lf 16443580645) (lf 3342691)) (node (node (lf 31337759285257) (lf 1099000916571226162) (lf 31337759285257) (lf 31337759285257)) (node (lf 7969930299079227113608) (lf 1044939574134423608) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 140203907735727) (lf 16644595832)) (node (node (lf 127005875364007) (lf 801717702841729036) (lf 127005875364007) (lf 127005875364007)) (lf 53331750395921) (lf 17114783927) (lf 1144030862041055260))) (node (node (node (lf 13356032135) (lf 16107044960) (lf 13356032135) (lf 13356032135)) (node (lf 7583703081) (lf 7231889378995314442276) (lf 7583703081) (lf 7583703081)) (lf 104576584825608356753915930) (lf 3162419)) (node (node (lf 26939175837705) (lf 936838888017231908) (lf 26939175837705) (lf 26939175837705)) (node (lf 17114325151) (lf 855777394937020458) (lf 17114325151) (lf 17114325151)) (lf 15503777959) (lf 3219847)) (node (node (lf 10478164980977407000588) (lf 140752454680684) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 59928551661581) (lf 8781695128555888640080) (lf 59928551661581) (lf 59928551661581)) (lf 62129856946225) (lf 113259361976336)) (node (node (lf 57728185999399) (lf 936825695555420172) (lf 57728185999399) (lf 57728185999399)) (lf 1080978823360118984) (lf 141303956283625) (lf 8855220874082240544808))) (node (node (node (lf 110512261177481) (lf 950349690455752712) (lf 110512261177481) (lf 110512261177481)) (node (lf 64324987412501) (lf 7674647265562168016932) (lf 64324987412501) (lf 64324987412501)) (lf 1810645) (lf 3424585)) (node (node (lf 10134659219) (lf 122606687027238) (lf 10134659219) (lf 10134659219)) (node (lf 117111478853765) (lf 7248216112) (lf 117111478853765) (lf 117111478853765)) (lf 136904835899561) (lf 286748)) (node (node (lf 6509813777) (lf 1044909887320424456) (lf 6509813777) (lf 6509813777)) (lf 990904631520952460) (lf 1153054011731804368) (lf 10200973336)) (node (node (lf 127554691580068) (lf 9445471637450629873684) (lf 127554691580068) (lf 127554691580068)) (lf 134704470204565) (lf 70927023726655) (lf 9372026945722454507560)))) (node (node (node (node (lf 1335435) (lf 112162400469046) (lf 1335435) (lf 1335435)) (node (lf 1433647) (lf 7674647256766074994708) (lf 1433647) (lf 1433647)) (lf 2023647) (lf 3252619)) (node (node (lf 112709673787531) (lf 122604942622732) (lf 112709673787531) (lf 112709673787531)) (node (lf 1107989974220062870) (lf 9003056033251550101540) (lf 1107989974220062870) (lf 1107989974220062870)) (lf 1990887) (lf 3490135)) (node (node (lf 3691241495) (lf 14160855088) (lf 3691241495) (lf 3691241495)) (node (lf 44535120437257) (lf 1098976173398360114) (lf 44535120437257) (lf 44535120437257)) (lf 1957999) (lf 13691805772)) (node (node (lf 30239724216359) (lf 8781388846397831544844) (lf 30239724216359) (lf 30239724216359)) (lf 53331750412365) (lf 16443547861) (lf 13690830876))) (node (node (node (lf 13221798021) (lf 13690994764) (lf 13221798021) (lf 13221798021)) (node (lf 131403384938639) (lf 1098959680724369428) (lf 131403384938639) (lf 131403384938639)) (lf 16711885013) (lf 3473695)) (node (node (lf 96217938927759) (lf 1004393987374891044) (lf 96217938927759) (lf 96217938927759)) (node (lf 1466523) (lf 855777391849898026) (lf 1466523) (lf 1466523)) (lf 16443547813) (lf 3375473)) (node (node (lf 972861642219094152) (lf 127550328823864) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 8560262142083443753096) (lf 1044949469739221048) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 140203773452495) (lf 83572547584016)) (node (node (lf 8486285992611741450374) (lf 1044912086343614476) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 62127843385361) (lf 70926621122617) (lf 10603626526))) (node (node (node (lf 79791760605869320014209030) (lf 139654083887216) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 30240126951443) (lf 9445498667844487168036) (lf 30240126951443) (lf 30240126951443)) (lf 1826971) (lf 3506485)) (node (node (lf 79724190736521) (lf 1044957720103157796) (lf 79724190736521) (lf 79724190736521)) (node (lf 1144019320927797406) (lf 1153014971686027306) (lf 1144019320927797406) (lf 1144019320927797406)) (lf 66528037642281) (lf 3408255)) (node (node (lf 4228112399) (lf 6125057697579801018376) (lf 4228112399) (lf 4228112399)) (node (lf 100344827939109294114947084) (lf 9445804936808404729936) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 62129856716849) (lf 136349106503696)) (node (node (lf 57727649128485) (lf 9445831921022773657612) (lf 57727649128485) (lf 57727649128485)) (lf 696403) (lf 1153058410315284712) (lf 109962437656616))) (node (node (node (lf 7379454317793767399558) (lf 122604673761288) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 64324987297813) (lf 855774093315080228) (lf 64324987297813) (lf 64324987297813)) (lf 1040479) (lf 3440973)) (node (node (lf 7748434236364146507923) (lf 950357389318963242) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 8412634141899923931268) (lf 104460852903984) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 132506789159081) (lf 10603487262)) (node (node (lf 6509764625) (lf 6051198665889813790732) (lf 6509764625) (lf 6509764625)) (lf 100949364644900102929465358) (lf 140753663492304) (lf 112160387203096)) (node (node (lf 1400875) (lf 747678909252026388) (lf 1400875) (lf 1400875)) (lf 9003002017000365523092) (lf 115457101795695841518534718) (lf 112161863598126)))) (node (node (node (node (lf 7158066364012550996100) (lf 131953610063926) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 26941189316623) (lf 936830091722686484) (lf 26941189316623) (lf 26941189316623)) (lf 2023575) (lf 3178761)) (node (node (lf 112159850864778) (lf 1071979316391034894) (lf 112159850864778) (lf 112159850864778)) (node (lf 66524279136309) (lf 9445831934216913190948) (lf 66524279136309) (lf 66524279136309)) (lf 1925315) (lf 3375457)) (node (node (lf 10268893319) (lf 140751649374256) (lf 10268893319) (lf 10268893319)) (node (lf 99135754527523827993837576) (lf 9445669812326908952626) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (lf 69826438094895) (lf 14228676692)) (node (node (lf 88859811084653856798556166) (lf 765688905688498188) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 62127843434569) (lf 8523800631) (lf 16107044892))) (node (node (node (lf 4765048839) (lf 116562057658446) (lf 4765048839) (lf 4765048839)) (node (lf 1071961176664260750) (lf 7674593222366639472676) (lf 1071961176664260750) (lf 1071961176664260750)) (lf 16711884953) (lf 3227943)) (node (node (lf 113810124955787) (lf 122606552743972) (lf 113810124955787) (lf 113810124955787)) (node (lf 34638307647519) (lf 1153014971685535786) (lf 34638307647519) (lf 34638307647519)) (lf 16040927463) (lf 3506545)) (node (node (lf 118757524668552) (lf 134154579509304) (lf 118757524668552) (lf 118757524668552)) (node (lf 13893214411) (lf 1153049056546455608) (lf 13893214411) (lf 13893214411)) (lf 9372026984762366017710) (lf 86871082516496)) (node (node (lf 26940786663461) (lf 801717703244398604) (lf 26940786663461) (lf 26940786663461)) (lf 114912858316945) (lf 113643749955258445950943288) (lf 113260301500446))) (node (node (node (lf 92919001325703) (lf 8855355999663247949896) (lf 92919001325703) (lf 92919001325703)) (node (lf 12282388627) (lf 882795691481890852) (lf 12282388627) (lf 12282388627)) (lf 999920077649821850) (lf 3506487)) (node (node (lf 79724123619464) (lf 1098994318561935396) (lf 79724123619464) (lf 79724123619464)) (node (lf 1663171) (lf 855781789896425520) (lf 1663171) (lf 1663171)) (lf 136905372803303) (lf 3539327)) (node (node (lf 999903581552459926) (lf 8560027915313891016712) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 112713566560397) (lf 1153055653616320620) (lf 112713566560397) (lf 112713566560397)) (lf 70926084186161) (lf 8855337954478412857360)) (node (node (lf 31339370061833) (lf 6272631656766815633428) (lf 31339370061833) (lf 31339370061833)) (lf 1728659) (lf 1153058410180968664) (lf 11275075624))) (node (node (node (lf 11476770955) (lf 1004384090159480844) (lf 11476770955) (lf 11476770955)) (node (lf 11363716797751741415444) (lf 90167201693732) (lf 11363716797751741415444) (lf 11363716797751741415444)) (lf 1826975) (lf 3408207)) (node (node (lf 46732801155093) (lf 1044951123436044330) (lf 46732801155093) (lf 46732801155093)) (node (lf 5302198343) (lf 1071971067906097200) (lf 5302198343) (lf 5302198343)) (lf 8855486620552901755048) (lf 11275624488)) (node (node (lf 1368227) (lf 666609714423037964) (lf 1368227) (lf 1368227)) (lf 114912858300559) (lf 1108019665060905138) (lf 131951596797976)) (node (node (lf 1053937981793255562) (lf 765693307761541140) (lf 1053937981793255562) (lf 1053937981793255562)) (lf 974919) (lf 1153061708313116862) (lf 131953073193006))))))
set_option maxRecDepth 524288 in
private def p19634 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x5622f8c4770be117de23b85f686f711d41bd437988ea0de21b9c47506e50dde23a83768cb3199c32c46978d521a5a316c6a90c591a6636786988cd31b3c33446798d7a19e2201c6c708051a5636386c48ceb1b4434a466b8da219d232ac6d10ca9113e36a844e8ccb199433546638d6a198a244c6ad09111a663558488889f1a6422746958d36113a201c69508051a5e34b8402834305e40d04bed88e62fb25ebc43508da2f5a630c11d02bd17d623b85f485db11bc1764bbf88fa2efa618c43f186130de21e8c3696eb0f045ba40a382fe028a357c17f0d5d133e0c084ce8ce312dc338419382fa064a17cc2db05f103de1ef80f6831f05f40c7419182fa06420c6c17d031906e60bf81b8837705fc0dd41b782fe06da0dac17f036906ce0bf81b287ef0f641fb43f387b20fca1a4c2df06910bd616d82f485ef0b6c17b438d88f60e32186c2dd061907fe0c081fe871711ec1c5439188f60e42300c47d0c0117ee23e85fa8bff11f42ff42638306098a5b0c18316c1317e0908b7082c711fc0b1415d88fe05720afc47f02bd17f623e85fc981b0b1c6064c5d8b5215fa5b6c47f16d9316e08d813682cb11fc0b24c59860a0f0c19a4c5786760d422eac43b0c2613cc2ea4c559796007a629c0b718a3051c165816188fe0582176c3d90b2e0bb25dfc5ad177d313e2cb858f179d313620f8138989711ec1828420989304e409e810318012f2e23f8bca988f0b841974c45864a1082621c2c702520a4a620c3e3123930fe036811d16f119ee354867a987b048409d466d8cda0c7261dc0ab0162007a27ec331065e12bc26184fc97cb05f45f24c39877e0d9a337c6c70cdd18be333862e986f0474036813696eb14c45ba4c358b8a1b04369c6d508ee1b4c2f94c3397721712618c5a70bb92f4e5e9837297bb11fc18283c317b930be150859d0b892dd623f8b74985b026400f4b75818a2dd21f3c3d707cd2f8e21b8be29857177426184208d3b183430cc5a30bb1000e001869d0c310fd61ec846f07e930a61a1845e984f0f340734c1d859a30725dac47d1769309621e806d01d2039c03d80a1006200b4197841d026d1a3e354868e8cfb1b5433e4c23804a026a610c2c11829307623e8c1c97c70f645f14c1f87ae10a4080858908d20fa25ebc3d917ad2dfe1ec8b7e983b183c29785fe8d771af435d4c1b881a107c2ec4c198b4a137c2ea43f188e217aa176c2ed07e1305e23e860d0b4617f25dbc2cf08fa2eda5f1c59317c52dae23f8bb68a8b11fc5b541e5954a07942a246498cce192260ac1970515304e1158c118db6191635e8644981f300c2e04c0d88fe04a40a3816498170cfc22f4c098206007a148c58f094d0a3e147841f0521301e090843902712ed61648bb4980b01b45bc4c0389b61b0a600c06300b6007a5ffc5890b812f0623f8bc097fb10f409c409d804a027232dc6d50cb514d629a8bf897f70bfc349c6d50d26100a5fcc5a90b5a129a1fac43907e92fde36d86818d7a1a025fac3cb06d92fce23f82cf16d52fc62198bef89aa17125f6c42d0766120a5f5c0b916ed2fa65b3801e871f0f141c74be78b4e17625f2c4b3031d2f8e23783f48cbb1b1c32e4be18b4a1684253457f87ba15fa5efc47d059e18025eec0b907192f6e1ec846d07e92f661ec83f497af0ba41f84bd5877e0cfc1b44bd386720dba353c3d907e101e635486a680ef01dc002807897a314d429c84a6979f148c29484a6979b10fc09c4bbd887e2ef25e5c14501560572330c6670cc12f2621d84f30bb92f1e34f8bc58daa1b4a5e1c4770b3e0b0c2f94689860a0cd2336c6890da219b2345c6c70d152f06163812916d52efe25f85fa977b048409c4bbb8b1a164425346398d5218e2313c6d10c4d2ee635386a90d952ede08e8b6a96ff11b417483f2899f01fc1178b7e899b133c2668420976b16bc2fe4b7d82fe133c5be4bb3805a02825d8c02d16ce026a5d7c41d065d2eae25784fc814713145d5409f813e001c0514bad887e04ea5c2c4cb0a162e140dd4bab809206ea5d4c1750ecd2e9e22f8b6706be02825d2c0f3174700b40834ba186be117a1b2c36508bd2e7e26084a6973b0c2400f4b9b886a10825ccc03507de043a5bec04f0371177e01a8b7c8baf175c20585de96c7052c0a4801e892b08b402481ff092a06ea366c17d16c5193e366864e85f70b6c17d4b97809e10825cac4bf09fd2e4e25f84fc972305f4017818c8d5f01240db463f891218f436786aa8c771b3431d46178c2e18fa30dc4890c361aba5c7c17d096e15f40c9800904c52e362fc8614971704845c4c43902792e1e20685da970b003c0ff4371881a0a5a1b5c37108a20daa5c1c17d006e12e40c84b81805e026a5bfc50b03fd18c636a86308ce315f42cc45058d921af433845038a0a122c281489388f62dd2448c89111261082204cb7b0a790cde0a2801e86630cdc204833096fb0b6c1f784b505f52dee284845e96f310f409e44dd8d42136e3688688890b137424284da8d070cec1a9461d8c3a1a0a5bbc47b060a0cfc1dd838c96eb0c141c74b73867e0d9a2a2c96112ce073c4b445438a8a12542a14b71887e04f25b7c50d08bd04fe15c845e826b04fc206813496db048c0a1816496d7051c0af4b698f02208414e880e96cf01f4040845e96cb12842468b638066064a5b0c0f304c5) (ReplayFast.packedGroup 6 0x8860ba87c2834300ec0d0421b920a086c44f421d88f611fc10b821d04420894474889b009201ec0644233846603220cfc4bb033d35f60b587a29af71f7c3d88d7982d61e2a6bbc4cb0d5d35d602480c88ccb199449c891103ae232248ac43f0bb91996332891503b622fa332c1d303c2235a118c23103fd188e3328622943f0bfc1ce83748be3166c30285f093d315f4131486993d2287c53d826b1625218e431885f073a21a250bc27104ce29624f4c9e9142e09c453749e984ca099c4f44d739ae609c41338a709ae729fc1358b1490b70eb442d4d7187320e7c42e485b87420ecc42d4863872e0e9c4314d6f808604c403a4d6d886e11bc2c986a69ad711c422f4d69885a0e74239408381e2020c00f4d598eea2f5c3bb49618d4a0dca194c6db0dba1a0403c837307f211ca17bc43900c6041409b402b805612c419482f692bf00bc050495992b229f452081cd12bd25664ac81c103b225924acc96f03862aba4abc46f08e20bea0eec1dd03ae072c0f1895683bb25640ee81c512c125666ac895880eb009c03a4d67885e0eb46b24019803200340504d658c1634126b1c4b7031d357e2c48d5e9ac32ba457a826904ce09945878a131a3629a26afcc1f02021a4432c827e9abb295454c820514cd356e4cc8a990422299a599ca691336084454d4a8b9666099454546df8dbe17126acc1d11475355e5748a75041e2caa524ca491aae2b8c1008a709aaf08141048a58962f00540874a4995862acc1078a4894372d9c69d809a942b285450d8a7304ea278a50dc27304e2286a50acb17142a09dc5354d55805a043a6a9c46b012a053a260c4c10b65354623785970bd5353e27b8d009a9b118c2394d4b88c60eb42394d49818602fc00f4d47806600dc1f945418932127c2a04c4f989e15d26a2c3c70aed350e29d85fe9a7f1a9c69f8bd89a832f6435380f31a7f00d40834127883a049c1c68347003d2dfe21a8b7e86270c4c3494d3d83fe142c2ba4d3b805a00c41f94c3b9a4e30ec19bcd2702c6058409383369a7302b4059801e9a6f019402e801e9a6b01ec06345358bfa14d42ff4d338cd61a0e0a686829a63051c0b04d2f87920cc2696c30b016a0e32526c20f149934ae25785769a5312742cc4d1d80de3472685c59b1a15349e0a1812302bd319e0a18c669a4b08341098a0c9a47050c22f4d21872e347e19d837698f70cec63d4c75824e31d2681c44d029d338e67185c497f711d45fd4637815218dc0ac427b87d2340c13d4d1d89ee0f341984d1b8066346625b81929a2f037c05281589a2b02ec0734bc78bea2f1c239432b88ce0fa2191c32b06461082689c4c309821082688c46107d1343e60183e89a17181c68546d38da611ca686c0b902b9342e2308c0e9a1316242338c0e9a0f0b8c1f34d058b821b7e5dc84728cc3198436f4d038d1e195a680c30507820cd267fc07102422de267eccf306591b4e369869e822311c41b3410b822200240854cfb887613cc1964cf9898a06ea241c085090533de285822f03fd18de31b837899eb01fc0ff4cf380560bea678c2df08bd33be29785fe99db00bc0c944e589ca13c42534ceb89f217721abc44b06ad33a60ea8af48a6f14dc29984a68b87167414f85c2828b051405f815c99cf0c3421046a98d520d5a1f2c3e519cb300c2de4ce38d2e1b2a670c07b0135337e14f85c099bb014c09e4cdb824204f266ccbcb0ccd017e02f811f026d335e224835699ab017c08f8bac99a701b409a4cd18676113a667c5a10afd33361e58576999700c417a4cc9887e31346614cc7806212d417c4cc585fe1b52661c43f198313d42ee4cbf80d607d263cc461084a0e9c1718c78997b03a40738097016a007a65dc4f50bad32e630985ea8183059405ec0bd0182007a65bc4d9185d2dce1de8b72996b01ac09a4cb38c1a32c62d185fa995f01ac09e4cad84c215fa655c4ef094d32a625c82fa994f107c09e46a58d021a92652c11d0279328e1cb86d48bab13cc19a83310836177c2ea4ca185c216043534c9f8d021b6c2fa4c0f981e0fa264ec4db07d1326e1e08c82993304a42d782d50525325e2d782d50c0132561ab86790c55324e16785fc9923004408346378d0218da646cc8d0665323e27c85d6991b106c2ee4c8b805a026a644c34106cd149622485f08717129c1a285250715321e00a8106990b2dec1c4834899070c141c64c8186860da263fc2ff06e904ae1a0845e824b04ac09244dd89ba0f9263ec6790d1931a6230858918d131ee052837698f30f9c26d86a108e519b623382e30cda0f9a63bc61d0d7d31d6091801e98e7051c0ae4c7189a2176a637c4b505ed31b619f838a98d70cec1ba4c6988e613741f44c67824603da5f7cb7b0a8112263058bee8007000c2444c658b5e17f2631c4b105ed31260d18296984300dc25c819297a7135430585c6970b313c2fd46d586760dca368c03505ed1b3e19f838c8d8f146c16085f48d8b068c14746bd860a0cb235ac02700560fca356c12b008f011c21046ab85e21a9a092c125003d1aa633e86728d3711d45e946678872312224ac59f18410e3e23d838e8907060424a425d83022e120cec179033905ee0bd825c84b705ec12d419f82f2067a173c2d905cd0dd623a837487d30f5c1f443e587ae0f921f5c3d707d511ce23984828be711dc2f9415988f2)) (q (ReplayFast.packedGroup 6 0xc442394e3182d61e6a717c16b105538b66968b629c5720ac714c1211809389e07c81349c4b05ac3cb4c8399062102619c3ad0f161e4c23984d70b3a0a846194c15822e0afc60a4ca399461e6263bc2ff0152147463b46cf877e1b3a711c0bb071938861e683349c3f05ac3c84e1d89aa13643f04e1b89b235e270cc16b0f29385e08b81589c2b01ac0744e0d854e38320d4c05d0352064c27581f29c27368c1058211156915a61c98568996f10cc65b4e1186c2332a35ac06b03d90db61e5836a85df0cfc1df836c80730bbc35a8d3b1a8e00e2662c3951989383e5e88df69c1b13642df4d2f85d201b46974e0b97ae0ba403683c909f930a65b18c289c13129c1a081fb0a1d258617f839d12c134162178d049c0f16242df4c778ad231dc1bc438187021082702c3cd0aed380e26a84330d2a0c741ff8bf09c0303cc15d4c6b872e31aa677c2a719dd37fe3a3829f0e910c2608f83089a9f01c46a74c478726311a6fec5af059218026fdc30507860d426fcc12110390f9621483e499df135c2df4ca18a1a0d225cec2cd19dd171e16e8b9c85470aa41518804863b1a5433785c719420c726fbc5af05a618026fac5ad0c0137ce3078bb491270f0c4494df189aa0ea42b44cd7873202a466b4def8d021a322d9c499094616cc62d4ded9a2613ea051c1ed014607d21c8c49905ba127c16f8390995303a406f80bb079d318e2148c0e916b239445a826b12652e6e01b8ca892a300cc0c8456b8a2a15aa3e6c1b3036a0134266430986122e6a1adc7cd12a1017602e81a903d90d561aa844306b52d4626a8b50864f0c9c6314deb89721b326f4c40b081a0a4a0d6c01f035a0a5a5a0caef1676154c5a04d739ae628844f582651431379e203845e9bcb0cec1cb851f06530ca42fa4d4d872e35326f1c4b703211ace23d83051735137621784630b121372290c6b30a410dc620583709bc30e5c4214cdf8b3a337a26ec3a705c613742394d29891a34a23afc3a70ebd014602e80509bbf1ad409b4cd78a3a347a289c44519ad144628985110d3137762ce859b1045316e16e83db0841069623e83d908de2d9a059c4390206316a028c0b3034a039c028830b079d376e2028413026d35766ae8ddb041e080456a4ddb9612082455e4ad193760f8c4bd4ab9957208441018ad095732be41058ab89bb3046c07b4dd7880a104c09c4c4d881631324a3c0b30612251a68ac3c51a2937560c784b70bd536f64c18977041e25ea5ffc18302fe0a52297c1211b7a04f21a8c335065e12c417d41538a5e183c2fd405988522ffa02bc59b0cfa054c6e5400180ae000402c42e58752144c17283508b7f16fc1fd85c69ba717d45fb8d1e9ba304846574c4985a616bc0908c489b9f0b2c2a24c838786320a0a9c15306e937362d785a904c5372e23b8bc50d26342e2238dc89a0f11740ae446788ce341a642c42f1a151226216848898d311446424bd3885e31a2336c4270cd91f3e2168bd28f9b1f343e7486390b6218a6b8c3a11ae11b1e2cf86c692b3048c0ae48f588c2256225ac4b511e9257e03f895e84bb08bc12e42ed886a0bb26e4c59b0be52f3e2d48bcf0bfd2e6e1ec8b9a9b8f0e7417f83729b8b117c642c0871909370e0a3847f1ad5370608e813d179630026dfc33b143d36f620582949b5f0f246d74b4f826210825a6cb4d15f6153c5a749ed942a289413289ec872314fc1c84d6788c6359a6ddc3cd1b5d36e61e581109b6f09946dacdb31592083c55a4db3840208245774db188fa0f6c16e8dab8b5e36aa1dec3bd02230b6c16f81109b5f0b6c16e806d087a0cba6d4c72f0c0e1cca6d1c9b1138e08144d14cfb85b60b7467d4da19b4618242538da11b5136b621f83db05ba169c6d5c121084136a639787331b4e11f41ed85a305ba10fc210811d1209369e37481730de9369609482969b471c9c2534da18c161c9a6cfc71705c61c7a057c0af068e0e32658c6111961256621284728d7b0f0435e41dd83ba2562655c51709a215c248dc1a3058a0a5a47ac3ef05f1227616685fc8463138c6554227810a142c118421b843623d448d822711393676007809a9b371f943d882c30fa9366620c84070279149e2958527094d365e42787c51b2b05ac3cf4d938ffa200c30388009b23216428f88449b1f143c2534d8d917e246410488f4928f069402848cd8832101c09b489781ba026a448c00b014110564668415082e106420389471121221e6c688870412225a6c6c2070426240a6c5c8831176082c46d4d899222084449e4d87896607ac0148190808b07a402249478426251a6c2c16f0f39360e11c84cb0a79360626581b89aff10642038138920b1bf4477c16b0de922de3ce87a10c0e1e8a0b6c8b70f3a05b43b348b782ce05ac3be4877898a06e23b4c7c30f0e05cc3b4487590ea244445f81c111d921d643a88b703a623ba43ac1c7037e2322022c4c5008a06e23dac7fd02d61ed2438c4cb03691fa602481b283b3199443887e903b22442438c665037a22fc46481c703be22dc3f388708fd306f40df81d303aa23bc3f3887683b307040ec81bd0cca23b43f38874843b01140db421b843a086a3f3c0450fa313140db47cd88f611f43e687d108f611f43e6851d0fd11f3628d85190f991f3e23d847d0fde1f3c28f87e691d310b4414489f82d61ec2112c16b10a1) (q (ReplayFast.packedGroup 6 0x67e0b586f080af3864415403f80ae20dc02b803f101a1e744248101183e05040a9c6910c5e354a028c413023e2fa201fc057106e0c8402b803f08660c3c0a9816d101a10e423785b50e421c943ce884f103a050423584d50752045c2ce829f0b8a380c36086350db219dc35c865b071e1ff402888530c2a0b0c61a8dcb0bea0a2c22485e30bc20c0c18082e50d3218f40cf81bd0a062cfa028c7230e4e01441a8438f8b3a10cc26a85c50d82196c08b82bf02b20a2c10f82291be10d46427856b0fbd0c8602b803f0866054c0b6880d087211bc3ce881d0282045c2ce832110a60b0c1a886c10c4a337c2c08bd901f2354a1a8c433071d0c8602b879d0282054c40e87230e4e00fc219816d101a11bc190860f0bd631342c080f90912337a0a9c057106e0d440b6846f0872048417b803f061e31bc07c84331ba2015c40687df0f3a214c0a0859b02a6122636186271aa50d46237816d087200fc6e88057101a16bc6d887230fbe0d441538321109e0ea470186b90ad50c86237832080af389470f8057007e1374718415389b20a9c2e240579c4a054c0b6843908de00fc1d384631c3e12240b58ddd085e11cc35186950d3e2f1432d86310f461e4c37986ef05862f0c08b829f19be17d4145844d0892178c2f08e030b0e12ec0ac80570d3208a42904489885e118c01f83a708e6387c0a986a302d61a54237842f0f26167414f8cdf091216043cf860f0bd5014660e80508727393c3c941539c4a118c0b6803f087237440a98e1f1afa166c1d38393054e35e21c9c42f08e61a8c34a8e1b0b89054e21c812107b211f42d78db108420bf41a88e25085e0e9c231847302a61a8a1a8c46f09aa136437f87e10643183c5c285ea82a719bc21c8cdd064100fe0b68153007e20dc4158853101a1e74036843d0b360d4442484290202342414f8df902790d4601f88370f3a05040a988530b3605b4415806d101a1c8c39385b502a20f6423780b305da13241a8881d022e0a7c16189570c2a213c72686c114660fe44b983931866210423d83c31c7e2d244a382d69867146464f86d4872701b4391872707260e64420847b1c7e047c60249738fbe06444b98ce9150928ce2378e3d19bd255e21e806d079a04f420c8d0e86a305b4715803f82a63864712816b08c605b401f895706a23774036842f0f3e0eb423986a30d2a1e44619829f026a03e466b435180da0f3421e8135027a10741a88035065d18fe3cd87a30f221624642403f9c4a255c6f08a33037a05ac2318ddd085e1e7c1d684730d3e1a8c32d8bc50d2a1e8c3c987910de61bbc08b82c3053e1b1c5e18cdf1b960a2c2fa85e30bc2161c01f819f097618fa519c957146637860b6806d087a04f420c811f02d605b46dd83cd08de132403680b307b21bc471f4d1588c637920a9c153106e20ac406879d12ae20742ce829f1a2a212421481011a1134560b6846f099201b4059843d0e461c9c71d813c9a1f047c71f49579c5205b2274c1871509054e0b6815300da38620a9c1531c49069621784610b12343c677415382a613a40d2816b0f3e0eb44ab8ca299af20145e9881a994732d40b64c3380b21e6a0d2c16d02a613a46198e1902d605b4059846f099210e4231842f0f3e1bd43c987910de20eb42ce829f08e61a7c351867d0d2a17142688c590f32335c3c78947034930ce67f8dd1196a201c416843901f237dc5e9882889d313a40a98a3382d6118c2178c330f3d13a60a984e91b2a05ac1d6816d026a255e07c879b17a61e42274c16d024210e423e85af07b2108417e81531c32312c0b584e88bbf0eb46f044e988c610bc3cf8799075a11cc34f867d1946335c3c741538c1e10bc0b681350ca2054c2fd85170a5a28cc21e83cd180a107419a832f09d2177c01a89570bd528ce23187f5104e02a41cb8d1f0d4a11ca4e8c16b0f2505364e8814d14650e3e3188bc51b9605642fa82fd05fe029428b838f108132de2ce8117086611e426c8cb705421b04671865b05fe30544208d150ff9393e65b878a9c9b18c45e281590bea029428b851911262102725c5190f31359e2c08d669c9303f41f44e4796ce02825e7c60f1aa22f3a037c471079201bc5eb82e90b1e0cc464484e4979f2f3c2fe4c77848e31da722c33f1a5937de1d983ad1049313e3078c4e9bd70e744214ca39bee145c29d8ca28ad7093c2b542ab85561dac153876e85570aa415587d29a1710e402f83f305e6007a297c52f03da32a60798033021d014603580b3087211bc6548d3b034a047c0284ca7806a12d232fc1f303da13ac0c945c188de166c6e586c10b8a170426885810d4e2f6432f828b032a37ac0f8465f8b36197c32e86970db2342a627c3cb189e0fc2328c40b194d186e1ef845e82f7186c328817a98df0fcc6378bd880af10cc17f8056986b166c61a4e4380660632720c60f177e140425785ea9c7f007c5b18b6708be021c0704e3d8b0217aa71dc11f034b11bc1ec847d16c6007c22f81a5010e037a4a3c06d128d132621e810500710e1609085af059238dc300847d07b211bc21c8db108422d8c264830d070a117a71cc25f021d38de0c1817f05312e8623783d90bca0adc5d086a6928f047c4a34e35879615d227bc4f70c2938ce2c78cac87cb183c1f843138622341418986c0862310a41eb85bd07ca1b04365869300f2) (ReplayFast.packedGroup 6 0x87e151876f053e1dca0d4c0a5143d055e1ed8cf082ab160468840f781ee1d2c1dc882c829b295c54d820b133503de1da83b30ea903261ee85988107097c6ec405f87b2016623d8c0a80af0bcc1f94053859a14d201fc5b502da00fc2388057061e0164029806b00be1c9c391880d0fbe136415380c9010604c43ce80f700d611c41ec8667068602d428189390223052c22f40838fbe0a9c26c879d010603de42480db8b12307c60185be81071f7c26c87230e4e0c3c23885b508722f6c1f985810b1e165c170808305fa0bfc42083bf067e31b429b80b50c2a140c0a640c980d61f7c15384d90e461c9c029809701ba035c3ce8c01030e357c424843902062f6c1f9858105c20d7c04182fd05fe0c8202fc05f019205b402c806b00ae387c0b5878b09b211e43cd879308c2162408b859d0621017e064816d00b201ac0318057007e017c06d80f9071e03e418783cb06d612d41f28e1f02d61e2c153830081b7017c064816d00b201ac02b830f007e036c6ca83b31c3e05ac18a878a81b7048403183cb016a04441b5845d06860be42498c0104be03da064c16d00b201ac02b803f08e211e406d80c902ae04c40aa816b0f26045c1c9415782da00fc238805700b2036c03580c90872018c23c813917b60fcc089811b1bc627a416d815702d60e4a0abc3cb016a0cfc1a18156819306a409880c88353018c035818d01ae037404b843902722f6c1f9841d023627a416d835f071a055e600870b0e320e7443440db82da01640358057007e048406481551c3e05ac02b816d00b201ac70e830f0b6a140c01f878b0f3e0a9c1d98b3f166e18541df80db0f32276c0ab80a9165e0b4c3c74155861e16d41e580b502220dac19f83430cce0bc424d870b0dfe1c6428084d9054e0e7459b40c9812e05ac37a86f10ccd02d62388bf480bf05b402c806b00ae0c3c01f85b501ba017c2818e1d02d606a2041c4330b7e141418f405f82da0164035816b02a9016602b843300b2203402f88490b12020c40e80c919bd020e05a816d007e0164406805f1092162402b8083109e1354219830f08e232d407c879d028211a460f82e50d0e1a4426d83ff0b3619f431786c310a616fc62487fd011a087c01a82f9021e12d425884b901e62a5c1328b24843f087c5ea8840843f0e7c28e869a811b02340a740b580b2203402f88490b12020c42787df019233ba02fc05702da00fc02c8083109e135440687230e4e11c423c843901661e740a080b51ba2207408b859d053e2fc436086c30d9218c432d86270d76017c07c810506260c0c3fe82bf02b20a2c0528229043e15a407043138e461c9c219808d012e007c0a7844119c60bfc42083bf1c89017e21c83d907e604e402f8d0b05e6106461440b58b6a05b402c880d0106213c02b84d5061e140c3ef8135020a06340c3824f14c5020e0b6803f00b2203402b843302a202d442485890626337c706881d01061f7a189c849101a032636184db183e1e7205ac03f079605b402c880d0e461c9c02b843308f210e40598313103a045c14f8135020a0c7470a8c4f01ce025c429801f058602d40648840863b00fc02c880d103a0a7c02b8433061e11c42da87df09b230bc65b89370d82111c7208bc51786214a189cb8b02d9016602b8059063a13f46518312863b15ac189805900ae00fc238816d087202cc65a81050b0e05ac37a86f1063a0efc65e431d886611e43c9879f0f221e6408b859d09aa0a7c17f831d19c61a8c2208bec8b0f0ecc6ca456b8626016402b816d1ba232d421c84fd81f20e3e0b5879f0f221e6c1d98bd28627016402b803f02da11e4189813501f205ac27e838e8a430ecc6f544fd887204f408983938b6a3874187850308661e4c1c9879f0f22167414f86cb07662cdc49b8697077e0bfc3cc43158f36162447a8bb91c190c4e0b6805700b205ac3c5812117121e7c3c8879b07660a9c2c488f517721f3a0d4c0990f161e7c3c8818d0766061c547405982d605440b6803f062a020c02b843308f21e4c3c881170b3a0a7c0d4879b07ae11842c4831300b106a601f816d0796039c0a880830f261e4414f81170de2385404c80970222015c2198479087202cc627801f0f4602d4161879901930bfc2e040838796385404c809701ce044423881211ba232d42028407081606a432f8bff0106068c60580c8862b00fc1e5805709fa03a42198479013205ac3c883930f1606343c98187054e1b0408b859d12ba29ec46283150d2513f60b5803f079603a40aac03f0796044402b843308e2025c04c8df30f221bc43c5818d0f46136415381870b36171436086cb178a05543cc847b067e34b400f8b630c35055603c859b086611e41ce82ff1ad2233c34b844502aa3722244c39f18ed0c861c68840860734e406f42e599ca0fa202bc16d05ca015c03683030912203440e88490b1210a466f86c309b6307c19044898606015c0b6806d05ca05ac190438f8f221e7c3cd81a50f150d461d0882686431e443c9879b0f3a162414f859d085211847138c0e860705b40908c0500ad0c0631f879c85cb05b401f85b508720b94180805700da36bc1e48bd705d213f42c0832f00de0c14391870b0e521c3c38c86f1085e167414f83a108ca3592180c2e502da10e401f85b51ba2382c02b42e582da10e401f83cb00ae01b41748baf1809)))) (q (q (ReplayFast.packedGroup 6 0x316c48287170e36044c19482db001a007428f8705175e0b2c37486f51ada1c7c084801901fa02542f7898086531c6c25184a50922127c24c8da105b61cac6b68c4b0dea1c4c662867d0ce5044e1cb846306761a94373859f0652167c35283fb072e118c23a8519022610c408a84730da61a7c223869305fe314c1ff41138d4a0fec375842d05fe0e5c231847508e61b4c34f86a3088e19f46df8403014a044c29a816305961b92375c701175e1bb462586ea8e031b943848dbb0e0d1b9e1fd8bc118a61c02352c2bd07f60e5c2318c531a622dac37280a5086211cc34f867d06ee36fc28c83ff98a21c1a1fdc39708c6147c1fd8d15148e0af41608d31014a0ddc31d869f0e6a353421d8431186a2dac37343fb872e118c1fd83ff08e61a9436a4c6d814a14d2634c69f181a318e052837698b7316c371423b837208ea62dc1750de914962cf85190a4931466258708989f184448247ed8b462272308c2df07b6370a2a0c5a30c2215045ef46118b46184464946058c0a1fb250ac3db05ba10e437949ed846e031a2c3c9ed142a09a4136858698370e7431d473585b635b439a468398362f32339c727073a1c7c230849f0946129424c84910ce61a1c34f88f51b421cac6dc871f0e2e367c341839298970f3467d43f388720fca0abc47f028e055a4f6ca1513da099c1358a82986b169c23f812918b51476423851d10051fbe1098a5a8fdb1fbc30587ec827f105c208850d027d30ce23786a68bab043c00285d4934726c44c78201134530be03581f489d30a6c27444d789ae0e8424341f583da33e40fa4c29823a2cba60ac47100b1303e1d085190c75302621c8bcb028e04e433b8c08981713d42bb4c03857a34c25fbc2c11a29141617f850497eb042c513482d81f611a441641c183822bb25f8c5a719812fa622e83668d831ae412f86c097b702946064bb980e22dc25d7c11d1b9d2e9e0628c50972f351c68c456f972e15ba5c5c1750ea10cb6279832c96e70f7c691432d887e0cb448a4b6f99fa24e2196c41b0bae0cb419a85930b2233ca575cb6f05751f9e0f487e6956311c45b94aa9956228f41368aa8955b15f45b044df8b4a137c2ee4aa395462bac55681bf14f52a8e5518a61038e28fa551c1c103a62a8a4aec96712c606fc4ae4b8988de164c65c4b85955e075c5504871846a21c217ac03505e9017e236805e866f06d43f481b30932001419b4b7d892e14025bcc51f14390c9e1b08326969300c45d341a188721a9a076c0ed03412cfe23e8614966f16841314b2f80d62dc248dc12112352c9621d8c8c952f10ec2d38cea943b28741c9463b8c7623d2547c59f148d287e303842f073a2a3c50f867d0d021a7c36d8473088a3722547c42f0b36112422186d294fb243c485828511d50dd619d8374948f35a428f869f0cfa2f14292c5251b8d28ce23785930bd52876343867d1989286e2d185fc8c032fcc167841f0c0205824f2c14708bd276e2348e4893370b2c0b1497388de117a4abc0670275254621d8c4a928f046c5e6493988760cd23f5c4b712a10c9621083250279181630286070fd524de0da88711be9233e1678c16918b11b4174836690ab1624631482d8b120aa463147cf84ca2ca20c1c18303020aea39fcc9d0cfd1c3e08e815c8dff1bfc3f082510e811bfe126824f0ea9021e04380c68de711f46d546ef823e011a36fc20b148d014608d805086fb2dec1be83488d93027c2388b668d6310fc67546638cc61ac22dec6090b3616f2360c5a705251aee09082928d732ef462f8027021d1aae14d8c148c6f0bfc31b469b8256129a300cdc50c01013e02781b68c770ddc34f434d823e01845bc431787b60f7422c8d8e85cf0d3418b82e68c47188c31d860b0c0a214a026cb7d03720134210456598e60b5a2aac5550aca157c5a9407d813601f40ae422184421a6c6c2873a8d3705a40b5875284431e1c110873e83430a140d045c7887a171c00f8061065d0dd61c98def06e91a6629885748d2f050c0ae4677823e02c40ae466f80da10f423682e916fe0f24264832f0206171c04b8c808c9f193c138826b1631193e5138265143918fe0088015018d18ee42b8607109d188e15f8850890f10bc36f425b859e051c2fe85ff083e089c0b241a18c76193c0d0848704b512ae25583190002188c17345bd885e13545f68bb90b7918f625981908c6b0f7c1ec810e8c370474020813c8bc310e40828dde852311bc6a882910bd5175600380c6807310d401c43778cfa2f141bb45c5832e08aa2e0c52d196116fe21f85d88b2b296c53e81cb1479161e4f2826f150515be2668ce68ad7167c14545698a4e15c229bc0f1020d14d608e8c728a4316bc300437786f20ddc1ff85248a0b17d45fb837a89fb1e44406816b0f6d136628681fe897304842d38bfe896b0f1c279856e8927184c5e444678b2a10dc355444188ba31a2219c4251a21020e0a4808287cb16ac6564393884e119a1c7c14312b10d461ec8a1a864311bc2f5431f885e3592093c123024d0c7621d85d4862b0d0428743138b262f5a188c7590c121d52181c4f30bad0b361668600860316942ee42f989661b320d3c1a703e50bce157829685e30f7c1ee826285cb103c1c6408b83f2022a15fc8590c122152151c2a30a4220b2151c3b306a105562128154845316bc1698e371c1d) (ReplayFast.packedGroup 6 0x263452c821114e125a62478b7c8e0f1c1c542826d168d0b7e6ae82df149107de524872b04ce07da16fc2690e5504be4bd8953025e26c216ec2df05b922462ba84bf0aed0b7616e838d001914c6298800d0a4d005e00b8890802b005400480a083ef1c7c0fb887990f227824b2c3d912e5258e55f820f15ad221652b88b914d10e361e2838c8e572214395495d8236043a4a4c1330c6a2d3a488c011000a043a487c0330a5d241e56e8a6b041e2c52395c72b14b52406016802f0b0d23fe0c3824f14b5204e21c88f88f0b1e1440948fd97c21762384c3c318490d561d482e306a901f601281d100f914be297870891f700a46c38d190bad23e623788d5984223521fbc46f07ed23de1088ab291e723cc4fe8acb04de2b02479c8f31402099c56248f384ea09a44fd48ef84d22362473c9f9042225e246ccabd1356084456a45958b2a080c1058a0c8b2b25ec10289828a8316542a048d5972e1a9a45cc201040a2a6a452c201041a26b244bca69157e081c4de47098e121b7e44b82130dbd225e4c58209133d204e4098a5c910b36d4525820514fd21e638f820513d51a9643c88851105193e32786a513dd2216442820f1256099449e48859222099448648799b1221e443dc8db042222fa43cc265042624aa439c267131921be689850090bf217c4378a0704d62b72437c27104ca281242fca5b142e278242ec0150012026a38dc71b1365204e57b8209156d1f3e0038b168f6709a446047358422243a0fbc1f704021cd20e2c1c514b51e361088a7e8ad316342c884f50ad11e163c28a8704022b3a3c2c20514991dc625b8cec8ed3079c5f247438052063239ec43f17cd1ce658a826d16851cd6395827113f21cbe1048a0c8e5736cc55a471f93fe27e410789de8e37273410789908e272ccc107820d13a914e629c85ad059907362d78129052e325c0e681628c0b18143f1416f82de1cf438987b282df05bc0b4816b0e8505be39c816f0f191c5e23684370d4d1c4e0b781750f0918fe21e8c588bab18fc2ea470d867e30e2384c52f14ca2aec10389b88adf15bc14a461b823a31cc6e183430c36031a383c26504d22a7a088c1ff07f60442382c0f1021d1c065b38bb28dfb37140b24287850e1bf4573826514cd1bf6139826914b11bb64d7826913750a1e5798a5b04da2b72142c287050a2b7a375c58d0afd0cbe21d832e8dd32b4c4e7820715211b9e11680de8dcb34fc08546d3800a3242352ca8504ce29d2339c1ab052d18f608080fb0ef5187e0038c868c2305ac3e345b9823a19dc62a434f853e207218dc0190f0d03fe07f879a861f0f2c1b342f3855203fc2c48a2483c7300409b41d797061a9a0eac0330c79070e09480b702c9030616580c0821b23c447181c310f503b665a8112819f22b44a583e31291015602a81d703aa21e202ac86f03c6235201dc2b50525008630888b90042361c47980550c2222e401080291a32241c01d88fb11fe0f6420884050c2e229447c85db07c609d42dc88128077184461088b8804323e443986111172104c202803b114a04ec097802111fe033c442802f06360c3c68c877104ea241a067c611117230844798873019e008447f8611117200ec452812f03be23ec220834f120101564428211120100864398611117200ec4528673110a00840f3861117ca22e201dc3d907be104c202803302190086473803b004223cc06781df025e015430f82f311ee099c07642f387ba0f7c208841305e6098a339c61111720cd62598cec838f071c14287d48667104c202813c86370f64207840506660cd41b08b9a821b04f4086430f87b20c3c18c831b11f6384447e4617805a18d2308c901041e23ca2dac4051bcd16ce10286cd12f116567098da304062b222a0ce1315dd14be297820d0422080c529452f89b2265410089a889b308141078988896b083410888d8895b09cc3e743b5876a0ee442f44ab855e161a252c4a507620eb43ae44a58eb60ee442e438788f6103c1c3845e8947048414a449f8b562e7a248c77d08cf1d4c0b8879c88c72b444da44479346111c52d82031495111e106820715690e0e03d80d9070601244f64441804612aa0d2c60b03490b9e25682e68863184c25a442d8856276a1c8c3910019100e22c844087ff022465043fb811213621dec46d08cd08de1de800c83cb14bc08541e18b5638ca0edc033020d074e2d284c5122907460128ce0839f009403f8896839b08dc6bb41cb856e2dea0e4c1c9038e257202bc46d00ad071653f8211131d07060e081c503ca07840ef8964838b07044b18aa103c62aba0e0c1c1038a07240e5896e838b07044b381d115d907060e381cf039a25a20dfc1c1037e16540e381cf14c507060e08b8503a6076c55241c1947a28ec0f08a40837f06fc0e281c087b711fc22f841302bd0ca64f08977042227aa0cec97f130a09a44be416d8c2e0672089c16d0ed103f6087801f023e199a006c00d11de1c9a00cc03f0441003639386fd001a11fc2da801901fa369c08e8439178216ca084c46f02ad03f630880fd001a1c6c21787170dea1c7c6a686a109b6307c386401985be0f6c6e18717059e34c407e871b001a10bc6a6869f0cfa0e5c0528d1f0a2e00645ef40fd801a16d43018da9003b324c00cc41f17e50036393872f18b62414006873318a61502006c72f189e)) (q (ReplayFast.packedGroup 6 0x213c05487fd033202640318093083a09e442083bf067e388a13cc59f0586045c0a085190bea1b7431c8d168127018c04c803f10a210fc3908725165e04dc3ef803501260b6a0ccc849007e214440687270e421c8c39281991082024c3ef8cb512ba2cba0ccc3bf067e02ec172822a81270a6c0c3859f0586045c080846907ae050423b85190bea1b5c36c86dd0c4e195432e8639029e09fc13c856b02b2024c04785850b16095c0cc803d0006178c19e867481530b0c08b803f10a2050440686610d8e1f7c36e8cb5165e18e408d8159021e3554054803505b727b442041d9903a203430983cb07e2302c6b184e90fbd06b621f81211ba2317c5de85a70d7226a43ef874307be03cc0ec89fa811700fc4288be302061c8c337882b0b26015c0a0872717120b6c42788410a320e7c0d6881d022e0b0c31b87fd011603f20d6cbe302061c8c337882b0b26015c21f81210b4e31c40d64489833608820d6c5a70e461c9c5c4884f0b260b6c42084890ffa022c16281ac84570efc19f8e2d00b1066e40687270e461df4429811d0336212411586eb10a2050c614881d0fbe167c5b58baf18e615bc30dc2bd0ffa02944208243032e147c60985f484572034424810104561d4c048847f08e22ebc3fe8245123e26f45d88a128be71a1c3488bc50c5e340c2f9422b901a21243a986eb10a2184c42782510c26213c21f811d08e22dac5d78147178231cc15e82af0ffa2074052851b0d8e1b6c322822b032a29f402c861a8dd7166c375419b8efa015c0cd86678e4e1c8c08e8c0883371df421c819b11f2199a0cdc47f033520d613289ae905b265413689c08d5703cc6aa466796d60ac4297411f812e199c08d811f0c7d19862cf86c70cc21aaa00cc15100310986130851b0a321fe2130c8430a3e1ffa095c29704c20f6409545ab8b3620b2130c5ab04c2310a37ec2490b891bae2828bc110390e6e0a2810318dd029e28f839b014e374a282c29f0a0919ce2d886728dbf084c58545c188fe1bf2294c2b50e550e46574826b14d10d460368e2085bb003405c82dd072103060a380c0817b02f45bf419b813e11b41a8411983360464145452788d211ac41a450588d2040442a437d8a3e141216ac45906f9073616a81cc89b31b7c173c21109b107462d086ea81af035c0e841c385a2070a011c02305cd015e21c8056864f00c4193440388aa100a291ccb30a4614a42e0800d17750c9621e83248a4b1824292413f827e07fa196c6130659014620c805086fb11441be433782fe0cda1c5c5b10715106e2938e088717106c2d5838a8c0331d433b43c7828e1802041c10301050ba61e382e91189078e63381e285d30d0c5bf82e9078e040c2e34183828e0b3c0c18109179d289619d8a2483c704745e581e2870b047466c430b86160e1253bcaeb094d29d65988a7704da2c42512c39518fd1c5e2798a2480af041402b42db87b211b41df833f0e2e016469682db16c5296e182832e8097051c23f804a8cef051c1658183018114ee62e853a805700ac2ed404b8b4e012a095c4cd07b20ef4236869a817b040c08280bc815f04ac5f04017815e005a31ec11d179611fc0a3856f0cee117c31e834894af12e46d6866694a710dc2c9869c949b2f5c27f4a4b801a34e223ac47519a11a5e34b80169483136c0aa83f0947710f46a74a2580da0f3449c4a178a5e00ee158803a86eb0bfc1ca83749403147c60d46bd89e61af24fec35d013d012e606804b084115be05c85348287047423f843f1b8215bc0a18d0c8d77169c35d47dd8b4e04843ee49fb809e0a524f7c11f00b604f24f6c47117a9013e21084cd009d031606288288adf047421f85a7177a1ae461f83df01e615ba4f2cbc1022519b617f83950cd9277e5b6826293b716bc16a8da4936726cc5ef49cd859e17fa4d9c2cf083e058a4d1c2cf028e0aea4cdc35d06c6117a48dc0110236339a29dc53b001a2f4241fc45b02b91b3e05c86ce828b0514061801e905304744cd41a3858a01ac48d81a308161b140f689a31879206e1bd8848901710f40368dfa860f0c1c2a347e78b3e2fda3eec43f0bb604ec3f382968c8f184c666464382d61f0231ec4a1003d1006426860710950dee1bd879a815b1824363408b812e0d0c0a580ad01150dee31e816b06f62ebc3e0437b86f62f043e0437b86f6100230ec209161510063fd87c108022edc426440188ca2e2c42586071036167429a80b9107e291c61f882886f7206c3fd87c11016233c4268b8b0b3e0b0461485350fba029405c829b032e090c41f851f0456191c32186450c3a197436d84950bee1004224837a93530b1436049a3806638e2360c1210d81267e3018bb50c450dde28f83768c7f025c616463d8f3605cc3bd438780da18fa043c2b907fe117a025c04b081e117c1c38086824f11fc17889e481ff18f407f8766802f02e416e83c5002e049c073802501c9264616e8d3701cd2626408880d0c0e203a4c2cbbb19711dae3ea829d0ed50e365038af304de2b7200bc0b9078a039405c8985083a0e3419f8016930b02e463941278172007c0938d071a59260e155880e93031f8c3ef86070fc925fe00a8d5492fb167424344ad92fa25bc10784ac92fb09941348d5a92e701fc5d9405580aa22f2383c707163229d41398b2c918309dc57348a19142230413788de92df) (q (ReplayFast.packedGroup 6 0x1b3c3bf877708de13520c1c0ad10b62f043b981550f0214143bd830303061dfa181c779028e216c5e0877302aa1e04282877b0b3a199c056847f08ca121c1d087751a0a10d42c0846f12ca35045eb83ff1345055646780ad82e602b40aa886317121dec212810b0ede1a9c5e087730f06180c232848110c2005c3b687790582147c36c8777067628743ba83cd09e60c0c21d85810b220fa4343867d06e60bf45b746d987960fc45148c0b055e358c434415582e602b400b87830ede2f043b980ad0ef2219c2cf84650a3e0b043f38a470bea1ddc36b86d909b61a540aa8781085e141466f88790ef505563098b890d4e0fc40aa877a90cf21843b6485b82e61dba34bc4f31c09005e1e28697083a048c00b469781722f2c34b40ad82e602b2274c4710d9e103c02c44238786296a056c8610efe216c3c184650eda146c4f280ad0ee61b1c36d86dd028e1a0403c84e917da108c21787750f0211bc18985930eee34fc433895890f316046ac44d59ace34fa243c3b309aa121a436c6091079219e05280b91a421de2274cbed09d1218e3c086070f050b7616e86e28b8b090c2e2485b8efe18243c140ad88ca1dfc3b687730f061dec056859f0a360b04212885a90c3314c023485b8dba2f1c03c83b309d108b62a4822c867f06f419f42e9846e0ba2173c21105cd18f63048c0e872b06641ca437d81960df22c2cd870b090d4621e835085ab115416a40fd81fa041a025c1290095055e0ab863c815f104405745698c2615a242ac5cb0aed0ba602b82e88973048452b41438972050a3fdc3df123516ce013894885cf16cc17345a58b4a30aa1e3c47f078d07260ca81c88dfb304437e444f889e11d419c8c828fdf04845ff478d8c121f223b1c8470c0e2112274cd4b09d11d863ff88030ff6303c3fc475f856a14ba344c2110d111b7e3898b330dbe26f20a6c897114a05323adc9d10f7113a63bb84e90ee91be65068af907c62c220cfc19f0df11cde21288e8809f0f6421b804e89d305d4239873707422fac3bc4047808e13a439d472f93962bd41088b448a0b1674282471f88d602546a9851519291bbe0808b788dd730344ef444b8d1a1a4433c862f06a70d4c225814e8d73167c3a446a781f22f8c07f44a38b4e128a0d6c1ad0f3d1a2e57787ef13611a261098a5c8ceb360c11f46698c7e0daa333c21f16d119863f1851d807e1ec2116c2610a39034e042822d1ae9034648b84b51129033606680d101a62552066c967019a26c2289c03f0f0d0d662248513188e0d62175c2eb065d19766c888008c970eb43a643bf8cd2192a0ecc1d9077e19564188607105d186e30d81ec8c733294110439590c62194435839510d918de16781128c5300a40744627977623f20bbc1b30f85011e0bb804688cf119c3ff419990b606621dfc3bf05c610040ec461b80d6044a2f9c37f07fd16ae5d7822082ef05dc248458b82d61f122c2c4b303ce06440028033187a21da2b5c91119a9145e0028d9c89d305cc39b44c7975a107c48a404797521242021c043008d12960148de280ef172c2e88c4500ed12262298be888cf200c30487fc88b304d40894165823a05921dfc83d106e181c41d43b78eae1d643038752876b1f843ef860b0fc50d963f087df0c121f921afc35f06c90c1e21d89390d120c1a1bec3b709490cfe15582a50f010cf630487a285ef1e7c3ce860b0f41066e0cd879e85cb12fc26385dc848b091412687ca85b700bc01b836e80ef01cc03b843f0ddd092e1258279875e0ed2125c24b075a1d7a125c76307661d6a10ac81d0ffa065c3ef41d9906e2124171882a8367214c161881c835b392c3d1419b8f1e092c39d41999ae221841d4886682b30ea43b0414590f21c7c100872e81170dac1b38459176100ae406802b025a279404540a7848e283a045c02b01f604b4429881d053a029c0458a3317e9022e0158853014e207407d829d02ce1f0c0968613109e179c2f2814708fe214c045810b1156288422f8515106e0cfc1a088410a32288c2a1853d1b9e169425f8b868117179c2f2814708fe10dc0458d3f0562349a053c81d053a059c3e18467028e11fc2cf88510b5621244b2833918a61ff41fd82c1014e23e40458acd150a08245a2408b8bca022a053c40d086a057441580a501720df4420408b88de0f6447c86a71692111a031c20d0f1900ae429877d101a018c41b808b014e1f0c0a0801910a200ac42481011aa618943148631178a1a2c1c9882b00da317c40e81170586167c0ac85f5014a145c44988410a32309c42740a9830e093c10a402b906e0064428843f028235b45f1859301f2354c312862b178a19e4054881d18be169c01540a99ada0b8404a846b178611245c480a906b1029e3938723014e30a43ef8145028620742cf8b6b175e15bc30d8534828b04741ec82f717c611bc081863c814f047440688510dd6212417b866681170884031809f106e20343be88530116212408086eb014e2142054c515109d029e08e8753012a11ac5b58baf178231cc15e87fd103a09142cf85f3014e0e4c420882b01862ee43ef81b30127065c4ce408b8efa04743a98063106e1c9c3918853087211bc0a38c6102ba17845d78bc1057a1ff440e859f014e21040a2810317fa31ba031c8530efa066c3e184890116212401f885108e220340d6881d03b2) (ReplayFast.packedGroup 6 0x15d202bc04b0c0602b42f6804f07e216442c08471046e1cdc0a3847f08ca04340578747198604043a083e9030e1a4432c827f04fa0a6c12a8c430e91013e02586090c0e17b418882bf0e520432025c1750096015c1ec80ad009e10f408e847f08ca042423782ed0992017c10b8083069602cc370874717121d5c21780bd0e9e1acc1e08a3b07161d040c887cd0e9237fc0cb8187147902f63f38d4d072e147c63487488107020c059874c81070ba461f86e080bf11bc2648109087a030405e8c3f1712040c04187450eae2f645ba859b1bfe16043a783971a09012e0ba805707b202b4027843d028e17b408e847f08ca03dc10b846f12ca132402f834b0096185405987550eae0dcc28d842f0b3602fc15e81630b822d5c1bf83d0816711bc26483d900da02cc0ab404b869611bc2f6821705ba0f6408e8be30206055c370804b0e921f9c3b6874e80bf17b416e80c50c2a017c3a687150709017e0a3847f12ca17b45bf8bd700be0d041a18d1b0a8609840ff8a9d15b2080458640f780ae02b4027843d08ca11bc2648109017a0d2c060810301062f8c61b8bd90e921d5c3aa87470b02167c14f83731a0903060348147023a16e40608744817b042403483850e8a1d3405e8828818b11bc26483d917c60c4c08181570e9901a65d7870280af05d402785ed015a04740348c050dc1013e0ba85ed015a047402780c50ade0b74370806918e602b42b781470dc2017c2378439023a17841cd404f815a0474232800d009e002c00d87190e2219dc1ce8d690a6a1c0c34f80a506ed013e006804f028e17b4056847f08ca01a45c48965070a1d5c19c874b0e9e166c6b48a470d3e1d1433e81a91051013e0a385ed015a11fc02b80c50ade1d1416e86e10e961d5407b851b00d21a143a4805f12ca303402783d5080618545ab40578bda02b408e8465001a0a8c02b800b00361c6438887290cee35a429a822d18c61a7a02bc2eb08de02b421c83d9054600342f6811d025635b45f18057006a040c0ab80c10e961d5402582f4825710e41ec800d023a11fc30a83851aa21d2c3aa83d30eae37b45a8405785d602b402b800d028e2f8c09581030b721d2c3aa82f58d0a1d22175c5ed015a01a438c871d0e5231b431e410d815a01a4304856f001a078c07c810d05ea0dec0568b6b057a30a40a18baf0a6a1fa4052856f05d60cb4198851f068e28741ce82ff0c961f621a3c32d104a1f5c24086491a3d0cc6404882710661f6c171829b032e2aaa196c7f90fea0dd43fb42eb903220543f98b79102d04362b7800d03c630a40a18baf0a6a1fa40a3843f0c0611fc23880c307960fc42c88775015e22443fd40c384c2150c3ff881f06ca065c1218aa680d302b4034810d0ade030a086c75717821072061c0ad187e02b4232853516d62f045d780a5057a0dec36c83a3143e201c282881480d302b42328147021a03142b782dd0e8a1d443a38425066201a45e087490b3e0b0405f875507820cb205fc3730a362f1a034c30508e20eec5bb8059018602fc1ef801f00d20baa198c101015a15bc0a3874b18f21d34238805917821d2434287550c262ac41f88ca7116504360568347021a2ebc3a787510e8a147c198874d072e1f9c31d8bdb0e910cc63a787450a3e1d443a38101015a119423883310e92167c16086cf0bea1d5436b861314810cc621f8c0d0876012c2ea8543116104361a3800d028e02b421f811d08fe30a40a1853516d62ebc0f1806d02aa029415e837b01f210c431e810d063a207c3ff87e71071043631e8425015a0474614843f02860554036847f08ca0f24219851f021a167c2fa86d70db6136c32283e705c20cc427985c50fc10436238881f021a1f52219c471015a0474614843f02860554036847f0f961d84086c613060e375408644318ff220643ed81970866184c4788307063b0f3418e430789e611c41e4843116f60c1a219c7f91086098437e86c6868f02b423284330f9e24441a3874b175e1d3c3a280c7148e303435c4347886603e4056843f023a119461481430a6a2dac5d78155014a0af41bd834718f213543fb8833151e205a26ac3470e6e119426a8a0108e2202440c87db0b3e065c3b786131baa061c52247758b72355401a836c8edf0a8c1308bc689ab11c43fc87f10f961d841ce8613079637540c38a94868f1fd441388150fae147c2cf834688670034056846503c61d443a787470e9604046b486a109b610cc2c08baf0e8a135435c8a4683c710fc5b582af03c51db66a48c728db32084422882f151e2002367c4250c7a14641d080a518062f1a342c0ad08ca2fb434f867d178a1494363874f018a1d12337c3850eb119b62b787588c970de4324c6850c92171226ac2c70fb9013e21f811d08fe30342d382c70106030c05f8297003e013c0828956825711fc0a3846d077a02bc21f811d058e04aa1a3c5f50db619142e24061887e13cc680806900c2007c05f8347193512e650e8cab0cd9107620e87508877169c249441d8e8e14143a443ff875a0e8438c866f10650e8e404850510310dce1dc864a86070e8c4214143823a2f2c23f84b91b5a050a0c1c005002203f20b9c54b15fd055623f87e9107e1f32056c047015a0554301801c82ab05cc5e081550cce216c05687810ee614142ce877b059e060c05c816313662db4206841d0a5a))))) (q (q (q (ReplayFast.packedGroup 6 0xe2a083cd81020d078e13582c90426078a0f0c1f903c110764f389e30512277203ac6d300e906be2858376834f06bc0d3441b835e1802025c1af0095103e0d78626845706bc115411f835e047a201c1af0d350ffe0d78a76870b06bc1c243db835e106a1e8c1af0c7d0ef60d78984877706bc2b443ab835e127a07ec1af01f90e8e0d78c7480a306bc0284053835e014a1cec1af0b8d0a460d7829080df06bc0374125835e0492118c1af04610e6e0d78b62871706bc61d437f835e13921bec1af18010dee0d78bba86f306bc5fc4377835e129a00fc1af003d0dd615882af03ed0dce0d7866886b724dc29c81b8820f21dc2b84035820e042c01a8c3286a705ac015435185360a9c41043478ed60a6c152877285470a8c4158841073e213a023c04709210aae15587e286731e2c14d8792866329a457a826515d10cb619588c7127e09b4491432b86561ecc46f432b84ca09cc496431d928a23941328932862710fc2ed43119a4e2f0413189a28617244c62088a682b734c41ed815b0a890c2669382af18cd0c062a08307040a082c37641d7860223640eb83e311cd0c06102820b08c50b9e180830704ce0b9c4fc430791ee2682180c595040a082c13389ae85f70bec2a042ff8a820bd413382ea85d30ba417f8b1504de2d0a17fc2e904ea099c59442fb85ea09a458489d304062b5217acae31382080c56142eb8b2a27fa174ca37143209a451042dd950e1c6c1068af6859325bc571820d13810afe0a28d5d04ea1caa15ec2751ab909f610788ae84f334946de42619b12223a12ac27304ee2882125ca551532082c4cc42399176236c11bc205117d08b646888d308bd08a645e84b5110107e61068213161209b457141e183c220b413681e3841e26ba0f0c9d3041e26ea031c287095a241c03189c904da263a0ecca6f152609a453d41d7957226920cfc723033e002c378419f833e1c8a0e0c47f08bd060e57a8acd040a2d12009c01300b604d4007c1af001e060a0dac1f305f207b20d8c145149209bc6ae41af8e4e1bd4005890483532964533826f13c1069e0fc8600821b04340954197909e145441b40f781ee16bc3f740f7859203da0bac3ff106e0e6442040f78b5e11f40ba830902421acc1768a15001a37cc07b846f07b214840f08b6304522fba0bac43901ee0f64379830b07b210e4379800d061a11f42d786ad19b505ce3e2816b109d058e23f822082b31f1c0abc2250f4100362d8849b093203dc090843908de0f640ab84cd099606bc0d881ab098a0034332815907ea040c00f8a1700fe01ec10d87ca82b311f42c985e50ae218141ad4157824216c40aac297055e0a5209bc13715f62c0c2a68b04826f04dc2ad8551160d04de0b98afc82572d342ab856116b104362a9856316a50426005802a81ef11bc09085e0818b221c6c540b3816608fa061c6171bad030661083cb06da15dc2758cec817f07ec29740bd877a293205dc46d034102ce05d8a4a815f050470b40938126092c3ae81590ec902b627181a6801b10e4006409384f20df443283ab10d5020e271830080d3175c0e084a5037d003600681d680c3182c243405f85e208fc11c84cb1b0201340088b3680af244409b404b97f217f200dc48f04c500363f584a50269002e0ba801b001602b4030800d00bd006e0ba804b0c06015c00580ad003619b429689cc803702b45db80ad0016006c034842f0096180c02b884d10221d643b18c1f0b1214d45e0868709b60294411867d0d86170c2688ccd107a31ac51282fd06a220c2034cbb710b1012e00580ad009605d4030c11d17e619b2025c175001a02b4025800b00bf04745f987310cdd012e0568bb70036002c025885880af013c5db80ac809f05d400d8623001621643988733015a1d641c2804b9782213441185051021006e0ba800b015a006c0a38d6d17c60424467803502061cc42dc8758803702b421f800b023a233c39987310eb219b4426853517822ebc61481551046200c40881e30fca04040cb804b1062013c00d404b8fca20440528847073a006c02583751079012e1e58e43030e28fa00dc80310ae150c1168249154d002e05685ed0096181c00581750c0628cc1db8da90e5a0e12005c175009617b4056811d0016015c056811d1b9e02b42f6804b0016017c02787510e8e040437186e10876006c1a5843d0c0604743a280690b021644041874f0d7a018400482fa8107109419586870cfa0e5c28f8c7b18e501a63a287490696306465d81b5013e1d0404a82430125017e05685ed0096002c08e8c050621006e02585ed015a047400d8057980a0eda00dc04b0c0617b4056801b09e6013c6a2874c809f051c23f8baf00da30dc38b831d081e0c1a00dc04b0c1217b405683110a6a2f045d7856f18521fa4061400b815a17b4025860708ca002c1a5801b076e195442581d90a6a2ebc2b783a7014a19743b18d1f143a34cc33f401b80161cdc232801b0e961d443a383a705c604041f3868d0d2219e4317809506a5006e05685ed001604342b787110e3a01a438586ef0e31002e39b80ad0bda012c303860308ca0dec00583b70caa20ec29a8baf0ade0fc4052865d0ec616044c4839d05fe040439f837880170dec2f6800b0e9a1c54086400b809e02b42f6804b0c06047411b80570936002c00d84a10dc219dc2b783cb0a8e) (ReplayFast.packedGroup 6 0x346c2be84b71a3200241578b8f06e210c46b1802903e6172c0aa81290225013e0ca80cd1a32001c6b184b702fa0ad42f285e9076e085c0ff83fb009e04fc15885fb093a0ae416d85b5051e23e42cc83bb02e6091c28a82850656118a1dbcd191ac600a40ca81f305020de63d0836d90a2035430842818bd2179468c80071ac612dc0be858d0776172c11881af0a1a17ec16d817303f614543fb4261935a08144ea40cd8bca1dc42a0826108020a0425b817d019a0db42f4845e86db14341fd8379113903363b8872f1a3215041308401050200a46108d6302fa03342f4845f0a1a0fec0568623076e037c074836d0be502b6056837a8803223439a893a87770eec27a804f0ae10efe25b817d0c4617a4041845f0a1a103a1d8c1f319ee0e3c2b8817285ab15dc16a85708633100442442ad821a04ac3e042818ee20ae42a041af897e06ba097c0ab025e262c29789b104ca0ad44d7412f9a3625ec055812f0afa26bc13389b0825f26e42f289bd0bd2346401489531a3625ec0048d63037a12dc61089b5015626c40978267135e2e3c1578281055a26dc3b4837111aa10c407f42ad8b760c642ac82ad0cc612121b7c29f06550d8e1d8870086c31d6c40e433f8876027a195c81d00161e4a155c75300161cea011c5870216044c5e08667014e294c1b78a32801f003c01189e50ccd008e0078023089229cc4b7858706c6035c035853505560a9c0ac400f804611242c3832b067e25bc00781d9004e067c1b1806d00b60e6c1b085e708850d8665c8701182a0a8a19fc5870046009c224832b021614dc6b6846f169225ba155c7e30b6e14720efc33f05550356428800b0f41008e224836103b2256c2c3832b050e077c06a896f14e229242b0897308e20ac415c8aeb06be0444536821700460efc1294363991601fc52443618656161c007844912dd003e0cf8361001e0d8c4b98a4886c70d8c1ae83d101e2117a1b0cc8b013e1f3c30f8361017511261328273050e083c59444438bd60fc41d8c46f12fd0ebe1d7827304ca24ba1d7c8e104d2230a1d6c94104da23221d2c4af10dd0e86493893504ca232a1cfc9e9155a251a1c8c3910aae15845ae439196aa153c5ab438f871e0e445778ae304ce28321c8c391073e099c507854b14150e7e576854b15e10e46572854b15c10e3e1c7854f0aba28c4591826716790e3e5a0838f04ce28bc2a98a34871f2c842a98b26870310e40d086d117b10dce1e2884086df180c08441a983520dbc502826d14210dbe13588c086d3137463c81010f110d0e23d8380867b072455443038722284a166cc53008d09065898a7b04da2ce211fca95145a09ac58f423d85e20aea0d6c1ad0ea60ec442741ad875e0eb43aa419382b60c0c3aa419186f20b320abc54902ad056e0ad8841074a1d4a0adc3b907421d3a0abc5df074220ca09bc7c30f7e0e843e2412b8f721e1c28287c6821b00fc0ab40e5975e011a058c23d05620902055c80d01561edc00587908157054427e40a78ece1e4414e879280df2bac088404f8a1607fa01bcabf137a082c5854005814e0014015879c800b029c0558005009e11142248c2100de05cc005814709d21e641d087a308e20dac2f583c90b021e5401b85bd14661e82037c77107e1013e053804f08e20014055817d184237540378097013233b41d1848b091a12cc386853d026d01be005879102e627b40d6879900de0e843d08c291ada1a9c0858987145a280c10583c9040606442b3406f885e1e8c0b981ad0f3217c41d086db0dba1a0403c88f508e61e6c221806f1b8e1e52053c0ab02e6029c005833c814f02ac0b9880d10a61e74311804f08e200140a38a331baa13a40868c291082040408585190162119c2a180a68163051c23f80b70596373c11f867508262dea027cc5308e20fec158815a806f04343ce87990f2a06b44b088f4800b02ac3018005009e00aa002c0ab016205cc002803701ca00bc4f68603025604343ce87a30f321e5447a863d0d3e029433e8bc50a4a30343c9419182561e7435f80790d6e19f447a87af0f561e9c28c8bed0886371a095c12b0f5a0e7c3d4412b87660e843d24005816200dc004800502fa0f241b940b18156308430a80e508e205f43868193031a122c24684b30a7a02c41a1809706dd02c66148471074604dc1b7845d025602c40c8801e85eb2364584820b1375075e55982f5041626ba0c8c10b0611057e0eb86f8826f05cc0a380e301b20572095c3a302b904363cd804f109103966b6861481c704dc086855d025503061a08d6a81570f2c05580c1012e0392060c3cb02fa02ac07183a3018205745c1848881830f2c07280970181038e017802901c503061c78990815711c406080ab001202e405b83cb02fa2e0c0c88c89091612cc2b98577090e0e2a055c3cb02fa02c41e880ab0c52007a060c0ab01620f2c0be80c1003e00dc1b940c1879603042b984b30012064a060c3cb06d2120422e80b9016e02c41e5817d184203041b5837319da048c245815f090f17e42a34481879630841b34369815602c4284847f16e605f400f83d1006e0da2236c6991a79118e41b8e250f7905ce3cf81730f3e013c427443b9916185c3e7846d16cd0b4e1698c648867213c3cf816b084910c60c98263005230f216ec71b0d120b72212c79f0f8a002c42741f98132)) (q (ReplayFast.packedGroup 6 0x392042c6e9010a084c16a40e595aa03944ff854104d22b0c08ac0f30066076c409810e81cb09d456440e1935608244e940859326273c10489a680f7021403d852e8177165c2c7800d06ed02de05b86070c2102de005816b0f9100c6305858a800700c430480030f4502be054899b01ce089c2ff862302e605f45858b0d0a9a2c02054c47d0c4602964a78921041e2392047c12505310236055893d127629fc2f285e7168609541368b15056a03cc15b844716920d8c6aa80bb174501be15882b5057201ba018c79d000700c404687c3178202a4052808d05ca20342c988490b021c94390885300621f0c40e80af0ffa091c28d80030efa30a405b818d0122001c05180d7025d000e160859f020211a41eb8477085610b408a829d04f61a1c348825704b2196c5e286930cb218bc08c828b0bee12f413f844d0bc6062c0c4814f011e000a05bc08d103a02bc3fe8247015200c43e182e5014a20340a385e90b262124080847f0c06020c614856b02ca06340dd82b1055e0244003812f14fa2ec40a240af806202343e181470596058404680310f8602dc07240a9806202343e1854905ca0294406859310920404234858110a60d940c38bc1103a0a6c13f86530cae196c347842d07d21df41fe8495175e1ff2041c43f0105029604686030a920b94519884905d60b9c04a8515014a02ac08081df105602bc32080a9191e0d92057c09508d618b433d83571aa502961758031011a1f0c2a4860305ce0ea40d68399105621045ee84510bd50236018800b0f1900c60b5803105ca180c5198848806305041728167011a0b9c0b5877d014a16044068101015e2104018882b019b054c1c9403188f620340808305006204842d38bbd12a216cc199403188d20f840d9881d006205a4319818d09b601b41f582e1084502be0b5880d02020234173814107320cec38f40a582ce05ac3be80cd084e20ac04682e708d2214c1fc8151012a145407088410e120882018c151015e0884052803081c30cec28c83990d521b52018c06d0786202c211803101c103360b588530c06059c3be82e50e7a20742cf8117036610fc04682e708d20f5c0a0847902a2074c343868d0c621a4c33c80af05fa088405280950a2a0d54415806d019a113a0e9c16702d61df404682e705ca180c429873d103a167c08b843f08d20f5c0a08479012a1454406810107260f9c6a9816910560b84312862b031a1a4c33c806d05fa0334197847507862102046c16b05ca0bac0cf858102ce0f843018853101a1df421f82ef103a04842d38c3102aa00ec0e98585011a0dec5de8a97062a24440db82350d761aac297408d820211a4415842707d21a44317852f02820232177c80d08e20f841eb8151022e167c16182ff0c6202bc11080a5061620ac2138bfb10820bbc663870c861701b41e480e685ff04042c084690282189434383e907d6109c170882b011a05441b583c904410bae30183f085cf21b441b42e58a92188a0c8c41f0816308c645813a830306040fd819085b70d443f1829f0fa900a601487de85ab29441058992851b361c2ee428588020a34142887d04ea2262124c79f04921e3a146c401115a09d44a5428584221004453827512390a06456894b04de24a2067c0cf040a0c2a0aec0330c6901f622d84130442011c0ae807d1bb601ec645418f94d6230c007418d8556088200dc0b9093a0d22004c18d031e002400d421f804a00b409a41e7872e315a0efc39318fa0d520d7c19f070906ae3068cb30d3a0b94299837a834f01941c54195859e0c420bfc181034d05f62aa8390803f05fc00f40fd830206ba066c44506b102b60cf80fc809f172442a40498f0e1f1c3e080db0f6d00e60ef89828053002c3c5401f80f6012400f4007800e013c68c80290ee2358c0558d1b02fa00e406682ff07f6143405640cd800e164c2f2804f1a3200a43b88d630156346c15a828505d6079c26380fe8073001c2f485e5009e03343b88d631a3600e45c782b7050a169c2da81e70bb900e605582ff00720ae422f892b04ce22ba01cc92904ce22b2003c04f0ee202ac68d800705fe06541bc40078bd217940278d19000e358c68d84b702fa15f45c782b7055e19c41ec88f90072101c20683710b6a19cc0f3837708060d1416a8395079e267c5aa404f819a34643b88d630156346c25b817d009e0b9c16d857d171e0adc157828d03ce06ac1bb82810bca17a433885fd07b223e401c821e850312dc0668d1b01561dc402782e70afa05f416d8d63171e06ac1bb81e71a320a3415782b7005230842f285e9182e2c942ee8405043f101c2da81cb08060d142b883cf01c7038c0b9404f843e346400382b51ac602ac68d817d0bca0eec1588a1b009e079c67b838f02e5013e158821f0bca34640038a1b02fa358c1dd82b5009e00a405581f30ba20a0415c8173048e358447688eb077d087e15880cd043e06542f28d19000e0ad402780291ac602ac68d84b702fa199c4098d2900960ec43d087691042212c06a885902021f1c16189f4843f346400382b51ac60ac43628de903fe23e469441958bca346400382b5019a358c0558d1b053e087c0f38cf7071e15c440f8bb502e5013e0ca82db009e087e68c82b5019a00a468d82b1051e04d410f42db819a1dc40558d1b096e0b9c5c782af06e20a1447c8670850b) (q (ReplayFast.packedGroup 6 0x185c35581a1001a2d241bb84550a1d011605585e502860b7c05581430bca012419685e70022067c03780450a760602022c5e70156050c2f28049065a01bc0fd82b10022067c031890100be044c03c804507560a4a022c0ab028617942c380230c2a018c4b9832d0bce012403782b1067e240402f811300f20a1c2b680110c0602142bf840b017a02c4022813c817b035c3284085822602ac0248587033e13041ed84e10986131433082db0b660cf202fcd2702fd00d621e84350215008e30985cf0286021401185e7056e0ad405582bf083206b42974023810a008c2e985cf055e151402f80f3006a2cbc1104085804613e427185cf028600440cf80ab0b0e0cb402485e70c1a07440b98231010a0ae40bc4085833e117c201850d068a06641e78701010901e60cf80ab1202014202fcbcd0225008e2e985cf0286004430685e7004612fc06d805f08fe0abc15b85450826072c2048ba70a7d017e06d82b7056a2e540b9805f08aa11ec06280791afe044a03cc4bf015603cc37286ab1ada02f4193809f02ea1cac6ae82730459017e06d82af056e0ad402f823d00f2048e30b852e80bf036c15782b7056a12fc0cf81cb0812117c1bb853f07120f9402f40db999e03f40bc40238c1a179c0b985cd0ba6173c0a180110c06067c055802308fe051c08480db067202342948587065a333c0918d13084213fc1ff8403060a0c8c1588701032e055c04241238246047437240db88fe067c1f28c0d188604a416382b5052e13143578317080614bc0e1809e804718342f385cf0286180c05581890336067406d802302c2003c22486bb15120a0c19c83530f71036e0ce82b5056e14bc05580db035b185c3558b491ad9067605583af056a067446d8273129906760ce81a7846e22ea0cec273041224220cdc1430c1a05cc05588ff1af5062615782b102f31cac05581611ab905963d082a90ecd054e27c84f682a31e8414f87928287004405582f919da001c08cc0eb056a0136174804d042203e60a9838c81d7001c055854101ca054206dc2bd028901d60c4885e809b04640ce4049875e0132008c011096212cc02480db01f2180c008804909de12cc25784b109ce036c0758075022612c4008804909de036c35d84a3058a1f446b6891081d703ac3c580ab01f20a1c12482c50d76044a07cc2b50a5e35b435540eb815635b408580eb02860a1c35d82d10335036e5e08079977a044a03ac1cd02110126008860309a201e403a80db026a301c024810913b607a40e640498442043465a804881b701d403c84b1095e02ac089800b01aa1df417983f7109101d603c80110966180c03a81130252042464c85af01b501d603c84b1095e180c268807509d6179c30781a1005604240b580498f8e02ac02482a70f6101d603c80110966180c05584d10c2a03dc40d807508d20db460f82a709b61a8400c842501f203ac64c40f98f861ec45f684f10f75006600c836c81d71aac3af40db974a285a03cc07913ca004203cc7a10022123c2468603033e02ac26880db0c2a1e7c07b879b01d60dfc3c582a700f103ae3ce80f70f3611843d080ab0b1212bc25984d10a061e546248bed07661e3c3518bd30d2a381c138824714cd036e3d084b1095e12cc05584eb0f16179c15381a10f3616240b28af280f301d41f080ab0f161e843ce8429034a381c23080f90d9601e423980190772334c155804880eb0f8405580db01aa01d2051c2b5174a14ba03ac2250091010e0558221021a04aa008c011015612bc259848f01462d84143848b01d6174c2e684ef09da05e4021820f0e7101361d68924808702ac1438179065a232453f804d1552069c0e48d6f008601d42d98433061a153c2b08a8106862a8a0d3c7df0f1600a444f4179865a05841d7800f009a09940e38a4281d7004425984af091e028c5b084b101d613c40bc417b81560f54049824082f3179c59f80ab065a018c1b1833f0e1a05e40b084491aba0a8c15c899b03b105e62f3870d01560cb403182870e56023415c820f13360a8c0ec40eb802202ac25984af091e028c5b082870916140c16d82ed021624440dc8aa90dfe01b461f81c91af5004605584b3095e123c0518b61096212a4245856d09ce13ac16d81a7002203ac0dc8aa902f202ac143872b011a241c0b282b1041e15e453a8a7915020a2416c84bb0a0e05ea0d3c48f16c202ac03185e7174606846aa40a3895e12cc05184e709d602ac2c382b5034d028e25980ab095e161c24782b5091a067c0dd80a306fe069e16d872a814712cc257848f0156161c13181ad036606ec07a819f0a0632d40898dcf0dd6069c05141bb891e12cc25780ab0b0e098c07a84ef179a02ac2c382b5068e1caa0d9c4b3015612bc2c382b510ba14ba0d6c4ab0155063e389818f0422001c5af80ab04062b5c15a8b2b04d22d120c7c2610156001c4eb82b5138a09a44e5418b973a11f42f4806e831305a46b981c512de08441338dbc82d3083410789c704ca0b220b3c83513150596541820f168505861398269031d054e0a9827504ce2b9a0a9ca1104d228120a8c2f504ea053e2ca89f8824b150417d86ed040a23bc18341198232270c13389c8823309d413789be822f319c20d40e5800e02ac07281190b2a081408b89d28233001c07280ab11b225e408bc2750a81039605582030422) (ReplayFast.packedGroup 6 0x10c3e040138036308400485e50156004c1ec86170042033c10288a7123a09bc48582af0179004e00d8ced091e00bc03e85e7002611fc0ca80051c8d004e00d8b9100fa179c2f280110c06044c409806b015a04343e0801f0192010c0f28dd1080e004a00fc01b022601f465a8b90803701f401a80090bce1794008801b0c2e007c02d82b7056a00ec0d38b4880b7044c00d802d0c2e067c0558179057225cc115808100b60374035806d03b235ec15181bf099e15ca02dc05b01ce133c4cd83cb11ba11f446b854b02e5020606b80d300b707740f88d7a803f17942f38009006a01f400d802d0c2e067c055847f18a60e2c03782af05bd006e055801f08fe314c184801b03622284037401b9782067c157812704c634c40fc80810035007e08983f50156161c089819f056e0ad415781a7028a357406d805b00da02f41f1801f1692332c1ef83d081b705140898ddb1692007c1f180bc807f180c3098d1d105e00fc3dd407d81b60314159807d013e145c11080470596305469a870e81bf03e410288f281b702342f280df0156036c09240df8bca002405582110416023417a8e1304d22acc06dc2af0189035626c808d85620312030c0ab133213644bb826f056a263201ac0350012083c10485e70bca01840c28287015501860558185056e0ad40108d8d1aba2d2413b803b13f100d60c285e50156018415a803480c306142f281e1015500d601a8273088d0026004808d00c214ba046c009056a0232062c22116d6011a056c06b0ca20c4a030c0090bca018405680ab153227ac13a8a7e817b02ac07f88490f362dac32140ad8156018412a85e50156018451b82711685018600485e70bca0184046c0ab0bca023422481611531018630b803b056a0adc5a4890311b6080448c403b8d5606845d2400980121794008806100760352032c0bd13ca044c05383c7021100ee01d806500d6067c0558113018a0e2a01dc0ab03e6037c01d848305f603ac0798033019202b201dc0ab13ca32d44098651024200cc087803b01e60bea06ac22100c21794055804716d6031615882af05f501862f3806100fa2e04110847f16cd01862f2800900c20314676848f005e179c05580d501b6028400a89e50226098c23f828116cd036e017806b1bb6233472340d5805e067c04b80d501d9031606480c5191503561d180d4818b03245d9834b184203145a18b4b017a032c0de812d00d611044ba40c5805e032405680f3184202ac0628b3504d22c72064c61f10261f3a062c02f176602b41a580ef01e60314064811301ab2fcc00240c9819606f4096806b088225c2062c34b019606f40558269017a04b4035844112d902f64f281130cce233c00240618bca004403085e500222d6c0558b3b04d20454590406196b602ac5178275167500263a18e4300c200245e0845880c3390c2f282e901550066080881a800300640d785e70bca00640d082e10c2a03dc0658b8d025a004430180ab02b202f401f84250f861bec37b87b908ca10bc14f859d00c21eec1c38d2f00da04dc3df87bd12fa0c7c23984d709a6160c350866b03ce152c2ae851112d6188400040bd8a26056200cc0bd1b2e180c1bc80bd0156031440d801902021f0c0958bd3034a0ecc3308cff0f7503163018379063602f65db861481671d9c005877c80eb12bc03c85e90a5e1cac03a8b670046027605580d517820dba03ac40708fe01d2011c023080e01d620c8caf0225008e011809d0a5e17a425780790022067c05582b500de014c0fd862300ea138414880a3021633dc35a409d804617a425780790022067c04e806f00a6188c0518cf70c35028e2ba8e35078a021a04ec5e9095e01e4089806b002607b2049c079015605141338a49056e15f45a483f30b31004e035819f196a004c10f8bb3015a0e6c115899b01e60aec11980e6804717a425780790022029404280230dbe02242f480a5010a067c05588850e5636dc1388d57028a0adc2be86ab155a2e945d9800d0805022605286df010a067c05582b505620ae4327811315d6012c22f8bb300d60cc40f6835d19ee05f42ba8172810b052c5b3845f0112053203cc3d90191008e0558011010a193c05285e900f2008c5cc80f1169101e600886de804702ac00880850226193c05285e9095e067c016805100f216642bd8022810b004405285e9095e067c15b82b50afa05342cc83d91692044c03cc3d907e610e4081810500a2344c1d28bab079a0e7202eca8b163501264888c2f0215011607982af1b9a17f201cc06b0139003e049800f04ca076201ac24b01c2081c1098ad480470c944b4401f94be2a341028a4e8023179402280230286067c05585e700720bc415b804900ba03cc1578b61056a00442b6872b0a5e0b6c33381510d5600b45b5806b0342197c0598b49003e086c3da4011856a125c011814300222cfc27d80350a5e1aac5d0836280bb01140a180ab056a0afa024c14302c601240224039808a050c01c816300930ad405582bf067e14ba01cc039008a050c29440398bce01140a18011007201240a9805d033e02ac15a825f057e14bc05186ab07a20e02024c5e7008a050c008819f015611f415a8dfd07ca12fc1bb81cb02460afa01cc023002200e4024860f172637f2024c5e7008a008c0a18011033e02ac30a856d056a0adc1f282bf0a5e)))) (q (q (ReplayFast.packedGroup 6 0x34ec20385b500de0ffc2988891014627f201fc07f014200fc04d4027804e0f6400380010b2e164c2f480a900de0ad40cf80010156014c311864e804f0f64003807f033e00040168bb319160ad41f685970b26163c15882b9007e02a457581110096017c31181730b2e0ac4000819f00960f6400380ab022635840138089049e02ec6cd403f9c6a03f4666403b931e21cc4bb4039800202ac0c38039039e01544cd40398aee05cc1278a6114ca156c531401b803600041f8401b8072257c15a80ab009a00e400085eb08de257c17c8e4316ca032408581ff0562031400d86e703e500e615a802b8156161c000844300c500a60008a1b001d005e00080ab1262238c13588b2801f0004519800b801e0024055810b0076000c07f80290016214c0158039008e2f041668017042a1ff442089f30a3e0cdc4388a2280730024023800f0052002c01d8003000200e434b882a807300ec00184f50012003c05980290016212405580ff0c8e00e2014c0ab001203fc01d8003001e00043cd802909ea00fc323879700821e5425c80170f3101060008696807f00240234029801e00a401f800f0012090c166878e807f02ac004800f016600a415280ff0216281a01dc03b001e0424004810b000200fc0538a26807f2f04007403b801203fc055402b80561df4301800301f60a9414e87df103a2a5c5f8882b086e212401c804709ea191a01cc0030c0620dc0b8818d181612e41b9403585b620143e982a1101d003e0898009806a164c0078009055e1b02007c035073e002601a800f087e067c00080ab001211f42d1891514361fb42fd82b305622efc2c985e90356148c5f78d6307be14bc6aa83748013010c0048035001e10fc0558d630b2617a42c8858d007200ec01f81f70c2e1f3c02d403f833e33d403781fd08260f7c30b837d027500ee01c8035001216342c88593001e358c0218041000202ac23f841708ae0c746bf82d7122a000c3e78bb3057603f471a4039806a00242c685910bd2164c0078d630086010421f819f0002013c26f83bd00ae0ae415883fb03fa2dac05a803b07fe04fc01c8414807702ac20883a10073124c01f80390075015e00780351ac614ba027c00100061b7a021c0090082013c01a800f000202ac6b185930bd216442c6805700060c743278043010a1b7c02dc43f033e00045d98d55023603c42d2840280af00d42c685910bd2003c21f819f0002137c08383bd0a6207ec058857501b214ba027c43f13dd010601a800f087e00042d38c3102420a542628041043a1f442c98056804f000402e80aa802314bc524872b1762099411c4009802210fc000800909be00d4007819f026a009c02085930bd216442c683bd0442244429881fb059608ea020c2c50d75009e01a800f087e004409a87eb031a000400484df0156164c48887cf048a06dc645812f0d16128c0488338802316ac0088bcd023a0882008c43f0002002426f800f043a00d42528131004e13cc5e4834d00d2013c1e0816f002231ca013c0270c6a04c421f80010012137c007821d006a1294039804118e6016c03b806902dd016e43a816e801310fc00486388087000405588e3126209944a14009806a003c25286ff0156217c2c987cf0012322c06a4003800605ca01fc7a30f260b0c3c3403b9c5e1eea01cc4630a4e00e404a83a70c8602ac08082e308960e4a01cc0ab0f86212441b81410202033201ac001087e003c39e85bf0bae16846268b6103aa02ac3838619000605cc5c483f112fe018a007c001001e1a0c0078035007201ac00080ab11f60dd450d8173031a094400186df014a247c3648c22807300d4007843f000202ac5d68c3d083e046c4f480070c9e217c1ba8d730bfa157c0b94035801e0004664400f806a194401a85a10b4e2d8420b8001010602ac035807100ce00e465d85d703d60fc40bd83d5001d00e62d184170822067c00085cb0b2617a41bd810f01e22dec060857107aa038a01ac0010d6210fc2ec8ca71986020c0cf8d6d0bd20dec3e780351aaa185c016805101e22dc4035803900b20d041e98366806b10fc00085d90106067c1bd85e90d62329c6b6803500d6019c1468635021e14bc078850d0382088201ac0010d6210fc2ec8ca71ada24440008083033e0dec62f8007017e07d2019c58f0b2e0dda010c0df05d1007e00381190155004e0c9815b109d004603d80c6801302ac577800715c60994532400585f60c042a0812504d2084417a4001802600d42f28001015608a40ae828480030014089801f0bca01f4009800500120004008802116ca03240ff8e4300361b9c0da4021856a018c055401f8bca002400980050002004415a80350156007c0d4821100c1007e002811300fa006c0028458803701ac3a1401189b2044c6108813002203940af80bd029d004601987051c02043a000c005002601f400485e5002202ac30182b1055e136400f81131842390c056881300d6043400087c101d21f0c1e5803f06d2118a002c01300fa00242f385e5033e11fc0a38c531782117c03784d900360abc1678005003e00cc5b280c907460d2405c8564803f02ac07282f503ae09bc0a7401b802600242f3847f00fa314c03784d90c062dac03285408027004c00d8ced091a00bc5c8807d0bca067c008860300fe0ac40ff838b0226204c05681a3021a) (ReplayFast.packedGroup 5 0x66055800f0ee2005c13a8269001600041028a03158e0c8465440178016000456d8b5f040a2c3a009c00b000222144b1800b0002221445c861c801f002c000818f006d002e00d80070026002c06882290426083c444400b802e000400d800f000e004c36f88b700060ac416e85e9056a02ac005801900de028c0c68091004e05a4126896f131e265c4c082830bde1b14411402782ce1a2a00cc01b000e004c15a86a50155002e00d82b5000e004c05586a5044e142c00b80010036003c00380130dbe22dc00182b105ba17a400582b5033e01bc117852b051e00cc0858829016e05da00bc01b000e004c0cf800108fa1b7c1588a1b176a17f42ff825d082216b42d4850b06ee12bc0df81ef076a17a460e806e8017006c003800b0002004c05582b5004e0ca41148017033e0ac450d85fd0bfe062c2d6850b0066006417b40178036001c00980010dbd002e01c8017056a006c0038013000202ac36f802704520ca401d800b003222da01dc00f0002006c00380130dbe067c3118d510bd2163c03788b70a620244051818c8073004c00d8007056a00e401d80aa80730ad400d8007002602ac013c1e304f1005e00d8007002602ac00b887f110609ac15a888a802f02ac00b820d115209ac15a890c802f006c003887a8027006c0098027021600240cf85e900fe00b40288c8b1766001c0008c05194e005c22a830f0151005e00982b1005a067c01389110736042c00485e900fe322c30b8bb3000e00044cd8017015e039c11380a2802f01fc0098bb30c2e00b40cf802712220e6c08585e900a2322c0048d2919ea30141588b6b000e00040358133074a35ec01c81bf05a60d6a009c03d000e000415a82b10052004c20880170bfa188a009c02705620004003803d005234a467a80a90bd20ae415a807f0156117c01f805906ba0104021823f0026043409b40438052000431185fd0816107c09c811280830ac401482b500fe067c00080ab04b6045c31181730132056c11f403f80520004055809f0692350c31181730606093c6298113196a198201ec5e9004e001c00082b5056200a46948cf5183a00f425785710aee133c0e781dd03e2260400b803f011900f60038027056a0ac40148d2919ea307402082170bd2152403f819f000202ac2cc80790af60234065803f08da15d411384cf010e026408b808f055a00a405588b7063204041b0841d007a27c45048289140900f60c3820f04a6286451589d913ee1934144803d02d9010600080ab116a22dc18c8101115209f4451403f8562073c1e580d9078a34c404388cd0225009e0cf800107b2009c2cb858f0bd20ad415882b9007e)) (q (ReplayFast.packedGroup 4 0xdc004800101560aec006847d176a01142fe8b6705b6006c0358190801b002c2978033006e003c0008003001a35fc4cd8d2b0069003600780030016008c15d87850a5e11c401980370012067c01686ab155a01442cb83ef001a02ec1ed803506820c546c984171b1a0d9c10c822302aa0e0c44d402388e200cc01b800f0016000405582af056600ac395852f06ea292430b801104ca025c0118003199a12bc11c803588e2067c000899b1122100a011c009000202ac5da82cf05b6008c65f4033801614bc01c849d07ba125c24780370012002c0cf8001015611c401d82af006a11f45da805318ba0d7c4cd80330e560dd4045804905b500d601c803b055e0f7460a8471093a125c01b8009001e002c00080ab00060fc43958375002238d4666854700ea0b1401a403b8016000415d857d07e100e624e8497091e00dc004800b033e0004229845702920fc4148872b0a5e005c049403780161cac0008113006e042c519809c806f002c089872b01560dd40a2802902ca03ec0594027801600040558443057d006e00082af13d217f407a840b0275006642880090ef9005e0058d55121e043a009c0010ee20fc404f400f8026002c0008183001e1dc400b80ab04ea006c00c800f0ee200042218a12803702ac0078771002e09d400084431471) (q (ReplayFast.packedGroup 3 0x1600680070016000405580130d9a006400280f31aa2005a00cc00d000e00042214013801a001c005819f000202ac00f8021066a00bc2bb8013055e0e2c06e8458802b0bdc00740118f8e05ac00c40098052002431b400d801614bc00680270bd2004400a86170e01005601b800d004e17a40088135004a030c7234011804e003400a809f006e00240008d7f0152005c2cb8d9901ba01b403588910a0215da006c00107e2008c01b8009001e002c00080ab0a5e003420883d90c2e17f418c8145020222da006c00b0a5e1cac2388037033e02ac00682b70292292413381450022047c00b400d801614bc395802308e2) (ReplayFast.packedGroup 1 0xf000a000c000800d000e0c840048005001e005440d8bb5030a02ac00e8113025a0044018834f1abd))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19634 : (runProg 6 (evenMask 217) (s19634,get4 s19634 0) p19634).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H4_R1_H1_R1.H2 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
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
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1257 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1495 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1552 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1589 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1590 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1609 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1612 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1613 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1615 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1616 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1743 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1793 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1838 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1843 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1844 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1984 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1987 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2034 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2050 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2051 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2052 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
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
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2091 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2180 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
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
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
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
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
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
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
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
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4149 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4213 := (m.poolC true [14, 31] [16] 0 0 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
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
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 54] [40] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6309 := (m.poolC false [17, 27] [40] 0 0 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6325 := (m.poolC false [17, 39] [40] 0 0 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [18, 23] [40] 1 0 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [18, 63] [40] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6436 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6444 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6502 := (m.poolC false [24, 30] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6520 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 30] [40] 1 0 (by decide))
  have Z6549 := (m.poolC false [27, 51] [40] 0 0 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 30, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [17, 30, 57] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 24, 30] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 24, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 30, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h16 h22 h32 h78 h88 h92 h93 h94 h112 h118 h126
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u80 := (R u16 Z777 16)
  have u86 := (R u22 Z1095 22)
  have u29 := (R u93 Z1466 93)
  have u30 := (R u94 Z1519 94)
  have u96 := (R u126 (R u94 (R u93 Z1549 93) 94) 126)
  have u90 := (R u126 (R u94 (R u93 Z1552 93) 94) 126)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u125 := (R u126 (R u109 (R u93 Z3141 93) 109) 126)
  have good : Claims4 f s19634 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z5548 u32 32) u96 96),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u22 Z1096 22),Z7225,(R u22 Z1096 22),(R u22 Z1096 22)⟩,(R u43 Z2223 43),(R Z3263 u125 125)⟩,⟨⟨(R u65 Z227 65),Z6042,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1360,(R Z7450 u92 92),Z1360,Z1360⟩,(R u16 Z2455 16),Z3684⟩,⟨⟨Z478,(R Z6434 u118 118),Z478,Z478⟩,⟨(R u43 Z1792 43),(R Z7677 u88 88),(R u43 Z1792 43),(R u43 Z1792 43)⟩,Z2678,Z4376⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z6909,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,Z2028,Z2946,(R (R Z5018 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z5669 u32 32) u96 96),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1155,(R (R Z7253 u92 92) u118 118),Z1155,Z1155⟩,(R u107 Z2241 107),Z3352⟩,⟨⟨(R (R Z298 u78 78) u86 86),Z6174,(R (R Z298 u78 78) u86 86),(R (R Z298 u78 78) u86 86)⟩,⟨Z1422,(R (R Z7502 u88 88) u92 92),Z1422,Z1422⟩,(R u113 Z2517 113),Z3759⟩,⟨⟨(R u107 Z548 107),(R Z6492 u88 88),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1862,(R Z7723 u118 118),Z1862,Z1862⟩,Z2810,(R (R (R Z4569 u32 32) u96 96) u112 112)⟩,⟨⟨Z960,Z6960,Z960,Z960⟩,Z2057,(R u107 Z3028 107),(R (R (R Z5154 u32 32) u78 78) u96 96)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R (R Z5769 u32 32) u96 96) u112 112),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1199 u88 88),Z7406,(R Z1199 u88 88),(R Z1199 u88 88)⟩,(R u45 Z2298 45),Z3533⟩,⟨⟨Z343,Z6306,Z343,Z343⟩,⟨Z1590,(R Z7578 u92 92),Z1590,Z1590⟩,(R u113 Z2603 113),Z3858⟩,⟨⟨(R u45 Z622 45),(R Z6564 u92 92),(R u45 Z622 45),(R u45 Z622 45)⟩,⟨(R u109 Z1924 109),(R (R Z7763 u92 92) u118 118),(R u109 Z1924 109),(R u109 Z1924 109)⟩,Z2836,(R (R Z4789 u32 32) u96 96)⟩,⟨⟨Z991,(R Z6988 u118 118),Z991,Z991⟩,Z2081,Z3075,(R (R Z5271 u32 32) u96 96)⟩⟩,⟨⟨⟨Z176,(R Z5797 u112 112),Z176,Z176⟩,⟨(R u93 Z1293 93),(R Z7428 u88 88),(R u93 Z1293 93),(R u93 Z1293 93)⟩,(R u45 Z2330 45),Z3579⟩,⟨⟨(R Z401 u80 80),Z6344,(R Z401 u80 80),(R Z401 u80 80)⟩,⟨Z1731,(R Z7638 u88 88),Z1731,Z1731⟩,Z2661,(R (R Z4010 u32 32) u96 96)⟩,⟨⟨(R Z774 u80 80),(R Z6794 u88 88),(R Z774 u80 80),(R Z774 u80 80)⟩,Z1982,Z2856,(R Z4878 u112 112)⟩,⟨⟨Z1007,(R Z7190 u88 88),Z1007,Z1007⟩,Z2155,(R u45 Z3117 45),(R (R Z5378 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z5610 u32 32) u90 90) u96 96),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u22 Z1102 22),(R Z7230 u88 88),(R u22 Z1102 22),(R u22 Z1102 22)⟩,(R u107 Z2228 107),Z3272⟩,⟨⟨(R u65 Z239 65),(R Z6054 u88 88),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1371,Z7466,Z1371,Z1371⟩,(R u49 Z2505 49),Z3708⟩,⟨⟨(R Z507 u78 78),Z6444,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R u107 Z1819 107),(R (R Z7683 u88 88) u118 118),(R u107 Z1819 107),(R u107 Z1819 107)⟩,(R u113 Z2719 113),Z4408⟩,⟨⟨(R u22 Z900 22),Z6933,(R u22 Z900 22),(R u22 Z900 22)⟩,Z2038,Z2962,(R Z5070 u78 78)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z5755 u32 32) u96 96),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1167,Z7266,Z1167,Z1167⟩,(R u43 Z2245 43),Z3454⟩,⟨⟨Z320,(R Z6188 u88 88),Z320,Z320⟩,⟨Z1429,(R Z7512 u92 92),Z1429,Z1429⟩,Z2522,Z3763⟩,⟨⟨(R u107 Z557 107),(R Z6518 u118 118),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1879,(R Z7728 u118 118),Z1879,Z1879⟩,Z2818,(R (R Z4574 u32 32) u96 96)⟩,⟨⟨Z970,(R Z6967 u118 118),Z970,Z970⟩,Z2061,(R u107 Z3037 107),(R (R Z5160 u78 78) u112 112)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R (R Z5774 u32 32) u96 96) u112 112),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1208,Z7412,Z1208,Z1208⟩,(R u45 Z2309 45),Z3543⟩,⟨⟨Z352,(R Z6312 u92 92),Z352,Z352⟩,⟨(R u93 Z1611 93),(R (R Z7593 u92 92) u118 118),(R u93 Z1611 93),(R u93 Z1611 93)⟩,(R u113 Z2613 113),Z3862⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z6638 u118 118),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1939,Z7807,Z1939,Z1939⟩,Z2840,(R (R Z4839 u32 32) u96 96)⟩,⟨⟨Z995,(R Z6999 u92 92),Z995,Z995⟩,Z2088,Z3079,(R (R Z5276 u32 32) u96 96)⟩⟩,⟨⟨⟨Z182,Z5819,Z182,Z182⟩,⟨Z1311,(R Z7433 u88 88),Z1311,Z1311⟩,(R u45 Z2336 45),Z3633⟩,⟨⟨(R (R Z405 u80 80) u88 88),Z6352,(R (R Z405 u80 80) u88 88),(R (R Z405 u80 80) u88 88)⟩,⟨Z1768,(R Z7642 u88 88),Z1768,Z1768⟩,Z2666,(R (R Z4084 u32 32) u96 96)⟩,⟨⟨(R u16 Z779 16),(R Z6824 u88 88),(R u16 Z779 16),(R u16 Z779 16)⟩,Z1991,Z2865,(R (R Z4927 u32 32) u96 96)⟩,⟨⟨Z1025,Z7196,Z1025,Z1025⟩,Z2178,(R u126 (R u94 Z3203 94) 126),Z5402⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R Z5616 u32 32) u90 90) u96 96),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u22 Z1111 22),(R Z7236 u88 88),(R u22 Z1111 22),(R u22 Z1111 22)⟩,(R u107 Z2233 107),Z3295⟩,⟨⟨(R u22 Z261 22),Z6070,(R u22 Z261 22),(R u22 Z261 22)⟩,⟨(R Z1408 u92 92),(R Z7475 u118 118),(R Z1408 u92 92),(R Z1408 u92 92)⟩,(R u113 Z2509 113),Z3715⟩,⟨⟨(R (R Z511 u78 78) u90 90),(R (R Z6456 u88 88) u92 92),(R (R Z511 u78 78) u90 90),(R (R Z511 u78 78) u90 90)⟩,⟨Z1838,(R Z7689 u92 92),Z1838,Z1838⟩,Z2737,(R (R Z4554 u32 32) u96 96)⟩,⟨⟨(R Z932 u86 86),Z6938,(R Z932 u86 86),(R Z932 u86 86)⟩,Z2048,(R u126 Z2983 126),(R (R (R (R Z5117 u32 32) u78 78) u90 90) u96 96)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z5760 u32 32) u96 96),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1190,Z7284,Z1190,Z1190⟩,(R u43 Z2249 43),Z3460⟩,⟨⟨Z331,Z6222,Z331,Z331⟩,⟨(R u94 (R u93 Z1494 93) 94),(R Z7529 u92 92),(R u94 (R u93 Z1494 93) 94),(R u94 (R u93 Z1494 93) 94)⟩,(R u113 Z2551 113),Z3797⟩,⟨⟨Z593,Z6530,Z593,Z593⟩,⟨Z1886,(R Z7746 u92 92),Z1886,Z1886⟩,Z2823,(R (R Z4586 u32 32) u96 96)⟩,⟨⟨Z982,(R (R Z6972 u88 88) u92 92),Z982,Z982⟩,Z2065,(R u107 Z3045 107),(R (R Z5198 u32 32) u96 96)⟩⟩,⟨⟨⟨Z139,(R (R (R Z5780 u32 32) u96 96) u112 112),Z139,Z139⟩,⟨(R u22 Z1217 22),Z7417,(R u22 Z1217 22),(R u22 Z1217 22)⟩,(R u109 Z2315 109),Z3561⟩,⟨⟨(R u16 Z367 16),Z6326,(R u16 Z367 16),(R u16 Z367 16)⟩,⟨Z1615,(R Z7614 u118 118),Z1615,Z1615⟩,Z2628,Z3875⟩,⟨⟨Z724,Z6708,Z724,Z724⟩,⟨Z1964,Z7836,Z1964,Z1964⟩,Z2846,(R (R Z4862 u32 32) u96 96)⟩,⟨⟨Z999,Z7030,Z999,Z999⟩,(R Z2099 u112 112),Z3092,Z5339⟩⟩,⟨⟨⟨Z187,Z5972,Z187,Z187⟩,⟨Z1321,(R Z7440 u118 118),Z1321,Z1321⟩,(R u126 (R u109 Z2363 109) 126),Z3656⟩,⟨⟨(R u65 Z437 65),Z6398,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1774,(R (R Z7649 u88 88) u92 92),Z1774,Z1774⟩,Z2670,(R (R (R Z4150 u32 32) u78 78) u96 96)⟩,⟨⟨(R u16 Z788 16),(R (R Z6844 u92 92) u118 118),(R u16 Z788 16),(R u16 Z788 16)⟩,(R Z1995 u118 118),(R (R Z2888 u88 88) u118 118),(R Z4982 u90 90)⟩,⟨⟨(R Z1038 u88 88),(R Z7203 u88 88),(R Z1038 u88 88),(R Z1038 u88 88)⟩,Z2202,Z3232,(R (R (R Z5511 u32 32) u90 90) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z5665 u32 32) u96 96),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1150,(R Z7244 u118 118),Z1150,Z1150⟩,(R u107 Z2237 107),Z3325⟩,⟨⟨Z286,Z6094,Z286,Z286⟩,⟨Z1412,(R Z7484 u118 118),Z1412,Z1412⟩,(R u113 Z2513 113),Z3733⟩,⟨⟨(R u43 Z532 43),(R (R Z6480 u88 88) u118 118),(R u43 Z532 43),(R u43 Z532 43)⟩,⟨Z1853,(R Z7696 u92 92),Z1853,Z1853⟩,Z2795,(R (R Z4562 u32 32) u96 96)⟩,⟨⟨Z945,Z6944,Z945,Z945⟩,Z2052,(R Z2996 u90 90),(R (R (R Z5150 u32 32) u78 78) u96 96)⟩⟩,⟨⟨⟨Z87,(R (R Z5764 u32 32) u96 96),Z87,Z87⟩,⟨(R Z1195 u88 88),(R Z7289 u118 118),(R Z1195 u88 88),(R Z1195 u88 88)⟩,(R u107 Z2272 107),Z3465⟩,⟨⟨Z335,Z6298,Z335,Z335⟩,⟨(R u94 (R u93 Z1500 93) 94),(R Z7571 u88 88),(R u94 (R u93 Z1500 93) 94),(R u94 (R u93 Z1500 93) 94)⟩,(R u113 Z2558 113),Z3828⟩,⟨⟨(R (R Z614 u80 80) u92 92),(R Z6552 u92 92),(R (R Z614 u80 80) u92 92),(R (R Z614 u80 80) u92 92)⟩,⟨Z1890,(R Z7757 u92 92),Z1890,Z1890⟩,Z2831,(R Z4752 u78 78)⟩,⟨⟨Z986,(R (R Z6978 u88 88) u118 118),Z986,Z986⟩,Z2069,Z3067,(R (R Z5248 u32 32) u96 96)⟩⟩,⟨⟨⟨Z167,(R (R Z5787 u32 32) u96 96),Z167,Z167⟩,⟨Z1258,(R Z7423 u88 88),Z1258,Z1258⟩,(R u109 Z2322 109),Z3570⟩,⟨⟨Z383,(R Z6334 u118 118),Z383,Z383⟩,⟨(R u49 (R u1 Z1688 1) 49),Z7631,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,Z2648,Z3883⟩,⟨⟨Z750,(R Z6781 u88 88),Z750,Z750⟩,⟨Z1968,(R Z7843 u118 118),Z1968,Z1968⟩,Z2851,(R (R Z4867 u32 32) u96 96)⟩,⟨⟨Z1003,(R Z7049 u118 118),Z1003,Z1003⟩,(R u109 (R u107 Z2129 107) 109),(R Z3101 u92 92),(R (R Z5374 u32 32) u96 96)⟩⟩,⟨⟨⟨Z193,Z6010,Z193,Z193⟩,⟨(R Z1328 u30 30),(R Z7446 u92 92),(R Z1328 u30 30),(R Z1328 u30 30)⟩,(R u45 (R u43 Z2395 43) 45),Z3675⟩,⟨⟨Z459,(R Z6410 u92 92),Z459,Z459⟩,⟨Z1781,(R (R Z7669 u88 88) u118 118),Z1781,Z1781⟩,Z2674,(R (R Z4214 u32 32) u96 96)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z6904,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,Z2021,(R u49 Z2902 49),(R (R Z5014 u32 32) u96 96)⟩,⟨⟨(R u93 Z1082 93),(R Z7215 u88 88),(R u93 Z1082 93),(R u93 Z1082 93)⟩,(R u43 Z2212 43),Z3246,(R (R Z5544 u32 32) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R (R Z5550 u32 32) u96 96),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u22 Z1098 22),Z7226,(R u22 Z1098 22),(R u22 Z1098 22)⟩,(R u43 Z2225 43),Z3264⟩,⟨⟨(R u65 Z231 65),Z6044,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1361,(R Z7451 u92 92),Z1361,Z1361⟩,Z2456,Z3686⟩,⟨⟨Z489,(R Z6436 u118 118),Z489,Z489⟩,⟨(R u43 Z1793 43),(R (R Z7678 u88 88) u118 118),(R u43 Z1793 43),(R u43 Z1793 43)⟩,Z2679,(R (R Z4382 u32 32) u96 96)⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z6913 u118 118),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,Z2032,Z2950,(R (R Z5020 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z5671 u32 32) u96 96),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1156,(R Z7254 u92 92),Z1156,Z1156⟩,Z2242,Z3359⟩,⟨⟨(R (R Z299 u78 78) u86 86),Z6176,(R (R Z299 u78 78) u86 86),(R (R Z299 u78 78) u86 86)⟩,⟨Z1423,(R Z7506 u88 88),Z1423,Z1423⟩,(R u113 Z2518 113),Z3760⟩,⟨⟨(R u107 Z551 107),(R Z6494 u92 92),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1869,Z7724,Z1869,Z1869⟩,Z2815,(R (R (R Z4570 u32 32) u96 96) u112 112)⟩,⟨⟨Z967,(R Z6961 u92 92),Z967,Z967⟩,Z2058,(R u107 Z3031 107),(R (R (R Z5156 u32 32) u78 78) u96 96)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z5770 u32 32) u96 96),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u22 Z1202 22),Z7409,(R u22 Z1202 22),(R u22 Z1202 22)⟩,(R u45 Z2299 45),Z3539⟩,⟨⟨Z344,Z6308,Z344,Z344⟩,⟨Z1591,(R Z7584 u118 118),Z1591,Z1591⟩,(R u113 Z2604 113),Z3859⟩,⟨⟨(R u109 Z657 109),(R Z6566 u92 92),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u109 Z1925 109),(R (R Z7764 u92 92) u118 118),(R u109 Z1925 109),(R u109 Z1925 109)⟩,Z2837,(R Z4794 u112 112)⟩,⟨⟨Z992,Z6990,Z992,Z992⟩,Z2082,Z3076,(R (R (R Z5272 u32 32) u96 96) u112 112)⟩⟩,⟨⟨⟨Z178,Z5798,Z178,Z178⟩,⟨(R Z1304 u90 90),(R Z7429 u88 88),(R Z1304 u90 90),(R Z1304 u90 90)⟩,(R u45 Z2331 45),Z3585⟩,⟨⟨(R Z402 u88 88),Z6346,(R Z402 u88 88),(R Z402 u88 88)⟩,⟨Z1742,(R (R Z7639 u88 88) u118 118),Z1742,Z1742⟩,Z2663,(R (R Z4012 u32 32) u96 96)⟩,⟨⟨(R Z775 u80 80),(R Z6796 u92 92),(R Z775 u80 80),(R Z775 u80 80)⟩,Z1984,Z2859,Z4879⟩,⟨⟨Z1008,Z7191,Z1008,Z1008⟩,Z2175,(R u45 Z3119 45),(R (R Z5379 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R Z5611 u32 32) u90 90) u96 96),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u22 Z1105 22),(R Z7233 u88 88),(R u22 Z1105 22),(R u22 Z1105 22)⟩,(R u107 Z2229 107),Z3281⟩,⟨⟨Z244,Z6060,Z244,Z244⟩,⟨Z1385,Z7467,Z1385,Z1385⟩,(R u113 Z2506 113),Z3710⟩,⟨⟨(R (R Z508 u78 78) u90 90),(R Z6450 u88 88),(R (R Z508 u78 78) u90 90),(R (R Z508 u78 78) u90 90)⟩,⟨(R u107 Z1828 107),(R (R Z7684 u88 88) u118 118),(R u107 Z1828 107),(R u107 Z1828 107)⟩,(R u113 Z2720 113),(R (R (R Z4430 u32 32) u90 90) u96 96)⟩,⟨⟨(R u22 Z901 22),(R Z6934 u88 88),(R u22 Z901 22),(R u22 Z901 22)⟩,Z2043,Z2966,(R (R (R Z5078 u32 32) u78 78) u96 96)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R (R Z5756 u32 32) u96 96) u112 112),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1173,(R Z7268 u118 118),Z1173,Z1173⟩,(R u43 Z2246 43),Z3455⟩,⟨⟨Z328,(R Z6194 u92 92),Z328,Z328⟩,⟨Z1433,(R Z7524 u92 92),Z1433,Z1433⟩,(R u49 Z2525 49),Z3767⟩,⟨⟨(R u107 Z558 107),(R Z6520 u118 118),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1880,(R Z7729 u118 118),Z1880,Z1880⟩,Z2820,(R (R Z4576 u32 32) u96 96)⟩,⟨⟨Z971,Z6969,Z971,Z971⟩,Z2062,(R u107 Z3041 107),(R Z5172 u78 78)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z5776 u32 32) u96 96),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1211,(R Z7413 u92 92),Z1211,Z1211⟩,(R u45 Z2310 45),Z3546⟩,⟨⟨Z353,Z6318,Z353,Z353⟩,⟨(R u93 Z1612 93),(R Z7595 u92 92),(R u93 Z1612 93),(R u93 Z1612 93)⟩,(R u113 Z2614 113),Z3863⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z6694 u118 118),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1943,(R Z7828 u118 118),Z1943,Z1943⟩,Z2841,(R (R Z4859 u32 32) u96 96)⟩,⟨⟨Z996,(R Z7000 u92 92),Z996,Z996⟩,Z2091,Z3080,(R (R Z5330 u32 32) u96 96)⟩⟩,⟨⟨⟨Z184,(R Z5828 u112 112),Z184,Z184⟩,⟨Z1315,(R Z7434 u92 92),Z1315,Z1315⟩,(R u45 Z2338 45),Z3641⟩,⟨⟨Z406,(R Z6354 u88 88),Z406,Z406⟩,⟨Z1770,(R (R Z7646 u88 88) u92 92),Z1770,Z1770⟩,Z2667,Z4088⟩,⟨⟨(R u16 Z781 16),(R Z6826 u88 88),(R u16 Z781 16),(R u16 Z781 16)⟩,(R Z1992 u118 118),Z2866,(R (R Z4942 u32 32) u96 96)⟩,⟨⟨Z1031,(R Z7198 u118 118),Z1031,Z1031⟩,Z2180,(R u126 (R (R Z3205 u118 118) u125 125) 126),(R Z5408 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z5640 u90 90),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u22 Z1114 22),(R Z7237 u88 88),(R u22 Z1114 22),(R u22 Z1114 22)⟩,(R u107 Z2234 107),(R u126 Z3301 126)⟩,⟨⟨(R u22 Z264 22),Z6072,(R u22 Z264 22),(R u22 Z264 22)⟩,⟨(R Z1409 u92 92),Z7477,(R Z1409 u92 92),(R Z1409 u92 92)⟩,(R u113 Z2510 113),Z3716⟩,⟨⟨Z512,(R Z6466 u88 88),Z512,Z512⟩,⟨Z1843,(R Z7691 u92 92),Z1843,Z1843⟩,Z2746,(R (R Z4556 u32 32) u96 96)⟩,⟨⟨(R (R Z934 u86 86) u90 90),Z6940,(R (R Z934 u86 86) u90 90),(R (R Z934 u86 86) u90 90)⟩,Z2049,(R u126 Z2984 126),(R (R (R Z5128 u32 32) u78 78) u96 96)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z5761 u32 32) u96 96),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1191,Z7286,Z1191,Z1191⟩,(R u43 Z2250 43),Z3462⟩,⟨⟨Z332,Z6230,Z332,Z332⟩,⟨(R u94 (R u93 Z1495 93) 94),(R Z7567 u88 88),(R u94 (R u93 Z1495 93) 94),(R u94 (R u93 Z1495 93) 94)⟩,(R u113 Z2552 113),Z3820⟩,⟨⟨Z606,Z6532,Z606,Z606⟩,⟨Z1887,(R Z7747 u92 92),Z1887,Z1887⟩,Z2827,(R (R Z4588 u32 32) u96 96)⟩,⟨⟨Z983,(R Z6974 u88 88),Z983,Z983⟩,Z2066,Z3047,(R Z5203 u112 112)⟩⟩,⟨⟨⟨Z141,(R (R (R Z5782 u32 32) u96 96) u112 112),Z141,Z141⟩,⟨(R Z1226 u32 32),(R Z7419 u118 118),(R Z1226 u32 32),(R Z1226 u32 32)⟩,(R u109 Z2317 109),Z3563⟩,⟨⟨(R u16 Z370 16),Z6328,(R u16 Z370 16),(R u16 Z370 16)⟩,⟨Z1616,(R Z7619 u118 118),Z1616,Z1616⟩,Z2633,Z3880⟩,⟨⟨(R u16 Z729 16),(R Z6719 u88 88),(R u16 Z729 16),(R u16 Z729 16)⟩,⟨Z1965,(R Z7837 u118 118),Z1965,Z1965⟩,Z2847,(R (R (R Z4863 u32 32) u96 96) u112 112)⟩,⟨⟨Z1000,(R Z7032 u118 118),Z1000,Z1000⟩,(R Z2100 u112 112),Z3095,(R (R (R Z5342 u32 32) u90 90) u96 96)⟩⟩,⟨⟨⟨Z190,Z5978,Z190,Z190⟩,⟨Z1322,Z7442,Z1322,Z1322⟩,(R u45 (R u43 Z2383 43) 45),Z3671⟩,⟨⟨(R u65 Z440 65),(R Z6402 u88 88),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1775,(R (R Z7650 u88 88) u92 92),Z1775,Z1775⟩,Z2671,(R (R (R Z4151 u32 32) u78 78) u96 96)⟩,⟨⟨(R u16 Z790 16),(R Z6847 u92 92),(R u16 Z790 16),(R u16 Z790 16)⟩,Z2017,(R (R Z2889 u88 88) u118 118),(R (R Z4992 u32 32) u96 96)⟩,⟨⟨(R (R Z1040 u88 88) u92 92),(R Z7205 u92 92),(R (R Z1040 u88 88) u92 92),(R (R Z1040 u88 88) u92 92)⟩,Z2203,Z3234,(R (R Z5522 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z5666 u32 32) u96 96),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1151,Z7246,Z1151,Z1151⟩,(R u107 Z2238 107),Z3328⟩,⟨⟨(R (R Z294 u78 78) u86 86),Z6120,(R (R Z294 u78 78) u86 86),(R (R Z294 u78 78) u86 86)⟩,⟨Z1415,(R Z7485 u118 118),Z1415,Z1415⟩,(R u113 Z2514 113),Z3735⟩,⟨⟨(R u107 Z542 107),(R Z6484 u88 88),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1856,Z7711,Z1856,Z1856⟩,Z2796,(R (R Z4564 u32 32) u96 96)⟩,⟨⟨Z953,Z6945,Z953,Z953⟩,Z2053,(R u43 Z3005 43),(R (R (R Z5151 u32 32) u78 78) u96 96)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z5765 u32 32) u96 96),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1196 u88 88),(R Z7399 u88 88),(R Z1196 u88 88),(R Z1196 u88 88)⟩,(R u107 Z2276 107),Z3498⟩,⟨⟨Z336,Z6300,Z336,Z336⟩,⟨(R (R u93 Z1518 93) u125 125),(R (R Z7574 u88 88) u118 118),(R (R u93 Z1518 93) u125 125),(R (R u93 Z1518 93) u125 125)⟩,(R u49 Z2588 49),Z3829⟩,⟨⟨(R Z615 u92 92),(R (R Z6554 u92 92) u118 118),(R Z615 u92 92),(R Z615 u92 92)⟩,⟨(R u45 Z1892 45),(R (R Z7759 u92 92) u118 118),(R u45 Z1892 45),(R u45 Z1892 45)⟩,Z2833,(R (R (R Z4758 u32 32) u78 78) u96 96)⟩,⟨⟨Z988,(R Z6980 u88 88),Z988,Z988⟩,Z2076,Z3070,(R (R Z5268 u32 32) u96 96)⟩⟩,⟨⟨⟨Z172,Z5789,Z172,Z172⟩,⟨Z1278,(R (R Z7424 u88 88) u92 92),Z1278,Z1278⟩,(R u109 Z2324 109),Z3572⟩,⟨⟨Z386,(R Z6336 u118 118),Z386,Z386⟩,⟨(R u113 (R u65 Z1714 65) 113),Z7632,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,Z2653,Z3884⟩,⟨⟨Z761,Z6782,Z761,Z761⟩,⟨Z1969,(R Z7844 u118 118),Z1969,Z1969⟩,Z2852,Z4868⟩,⟨⟨Z1004,(R Z7132 u92 92),Z1004,Z1004⟩,(R u109 (R u107 Z2139 107) 109),(R Z3102 u92 92),(R (R Z5375 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z221 65),Z6026,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1330 u30 30),(R Z7447 u92 92),(R Z1330 u30 30),(R Z1330 u30 30)⟩,(R u109 (R u107 Z2419 107) 109),Z3677⟩,⟨⟨Z471,Z6422,Z471,Z471⟩,⟨Z1782,(R Z7673 u88 88),Z1782,Z1782⟩,Z2675,(R (R Z4215 u32 32) u96 96)⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z6905 u88 88),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,Z2022,(R u113 Z2921 113),(R (R Z5015 u32 32) u96 96)⟩,⟨⟨(R u93 Z1083 93),Z7216,(R u93 Z1083 93),(R u93 Z1083 93)⟩,(R u43 Z2213 43),(R Z3258 u125 125),(R (R Z5545 u32 32) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R (R (R Z5588 u32 32) u90 90) u96 96),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u22 Z1099 22),(R Z7227 u88 88),(R u22 Z1099 22),(R u22 Z1099 22)⟩,(R u107 Z2226 107),Z3269⟩,⟨⟨(R u65 Z232 65),Z6050,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1362,(R Z7452 u92 92),Z1362,Z1362⟩,(R u49 Z2490 49),Z3688⟩,⟨⟨Z500,Z6440,Z500,Z500⟩,⟨(R u107 Z1815 107),(R Z7679 u88 88),(R u107 Z1815 107),(R u107 Z1815 107)⟩,Z2680,(R (R Z4384 u32 32) u96 96)⟩,⟨⟨Z883,Z6915,Z883,Z883⟩,Z2034,Z2956,(R Z5057 u78 78)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z5753 u32 32) u96 96),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1158,(R Z7255 u92 92),Z1158,Z1158⟩,(R u43 Z2243 43),Z3451⟩,⟨⟨Z300,Z6182,Z300,Z300⟩,⟨Z1427,(R Z7507 u88 88),Z1427,Z1427⟩,(R u113 Z2520 113),Z3761⟩,⟨⟨(R u107 Z554 107),(R Z6496 u92 92),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1873,Z7725,Z1873,Z1873⟩,Z2816,(R (R (R Z4571 u32 32) u96 96) u112 112)⟩,⟨⟨Z968,Z6964,Z968,Z968⟩,Z2059,(R u107 Z3033 107),(R Z5158 u78 78)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z5771 u32 32) u96 96),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u22 Z1204 22),Z7410,(R u22 Z1204 22),(R u22 Z1204 22)⟩,(R u45 Z2300 45),Z3540⟩,⟨⟨Z346,(R Z6309 u92 92),Z346,Z346⟩,⟨(R u93 Z1609 93),Z7586,(R u93 Z1609 93),(R u93 Z1609 93)⟩,(R u113 Z2605 113),Z3860⟩,⟨⟨(R u109 Z659 109),(R Z6568 u92 92),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R u109 Z1930 109),(R (R Z7765 u92 92) u118 118),(R u109 Z1930 109),(R u109 Z1930 109)⟩,Z2838,(R (R Z4816 u32 32) u96 96)⟩,⟨⟨Z993,Z6991,Z993,Z993⟩,Z2085,Z3077,(R (R Z5273 u32 32) u96 96)⟩⟩,⟨⟨⟨Z179,(R Z5807 u112 112),Z179,Z179⟩,⟨Z1309,(R (R Z7430 u88 88) u118 118),Z1309,Z1309⟩,(R u45 Z2333 45),Z3613⟩,⟨⟨(R (R Z403 u80 80) u88 88),Z6348,(R (R Z403 u80 80) u88 88),(R (R Z403 u80 80) u88 88)⟩,⟨Z1743,(R Z7640 u88 88),Z1743,Z1743⟩,Z2664,Z4068⟩,⟨⟨Z776,Z6801,Z776,Z776⟩,Z1987,Z2860,(R Z4894 u112 112)⟩,⟨⟨Z1009,(R Z7192 u92 92),Z1009,Z1009⟩,Z2176,(R u126 (R u94 Z3197 94) 126),(R (R Z5381 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R (R (R Z5612 u32 32) u90 90) u96 96) u112 112),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u22 Z1107 22),(R (R Z7234 u88 88) u118 118),(R u22 Z1107 22),(R u22 Z1107 22)⟩,(R u107 Z2230 107),(R u126 Z3291 126)⟩,⟨⟨Z247,(R Z6062 u92 92),Z247,Z247⟩,⟨Z1401,(R Z7470 u118 118),Z1401,Z1401⟩,(R u113 Z2507 113),Z3712⟩,⟨⟨(R Z509 u90 90),(R Z6452 u88 88),(R Z509 u90 90),(R Z509 u90 90)⟩,⟨Z1833,(R Z7686 u88 88),Z1833,Z1833⟩,(R u113 Z2726 113),(R (R (R Z4432 u32 32) u90 90) u96 96)⟩,⟨⟨(R (R Z930 u86 86) u90 90),Z6935,(R (R Z930 u86 86) u90 90),(R (R Z930 u86 86) u90 90)⟩,Z2044,(R u126 Z2973 126),(R (R Z5083 u78 78) u112 112)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z5757 u32 32) u96 96),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1186,Z7282,Z1186,Z1186⟩,(R u43 Z2247 43),Z3456⟩,⟨⟨Z329,(R Z6218 u118 118),Z329,Z329⟩,⟨(R Z1438 u32 32),(R Z7525 u92 92),(R Z1438 u32 32),(R Z1438 u32 32)⟩,(R u49 Z2528 49),Z3773⟩,⟨⟨Z565,Z6526,Z565,Z565⟩,⟨Z1884,Z7732,Z1884,Z1884⟩,Z2821,(R (R Z4578 u32 32) u96 96)⟩,⟨⟨Z979,Z6970,Z979,Z979⟩,Z2063,(R u107 Z3042 107),(R (R Z5173 u78 78) u112 112)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z5778 u32 32) u96 96),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u22 Z1213 22),Z7415,(R u22 Z1213 22),(R u22 Z1213 22)⟩,(R u45 Z2311 45),Z3547⟩,⟨⟨(R u16 Z364 16),Z6320,(R u16 Z364 16),(R u16 Z364 16)⟩,⟨(R u93 Z1613 93),(R Z7596 u92 92),(R u93 Z1613 93),(R u93 Z1613 93)⟩,(R u113 Z2616 113),Z3866⟩,⟨⟨(R u16 Z682 16),(R Z6696 u118 118),(R u16 Z682 16),(R u16 Z682 16)⟩,⟨Z1955,(R Z7833 u118 118),Z1955,Z1955⟩,Z2843,(R (R Z4860 u32 32) u96 96)⟩,⟨⟨Z997,(R Z7012 u118 118),Z997,Z997⟩,Z2094,Z3083,Z5333⟩⟩,⟨⟨⟨Z185,(R Z5843 u112 112),Z185,Z185⟩,⟨Z1316,Z7437,Z1316,Z1316⟩,(R u109 Z2360 109),Z3653⟩,⟨⟨(R u1 Z414 1),(R Z6356 u88 88),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1771,(R (R Z7647 u88 88) u92 92),Z1771,Z1771⟩,Z2668,Z4108⟩,⟨⟨(R u16 Z784 16),(R Z6835 u118 118),(R u16 Z784 16),(R u16 Z784 16)⟩,(R Z1993 u118 118),Z2871,(R (R Z4969 u32 32) u96 96)⟩,⟨⟨(R (R Z1036 u88 88) u92 92),Z7200,(R (R Z1036 u88 88) u92 92),(R (R Z1036 u88 88) u92 92)⟩,Z2200,Z3211,(R Z5411 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z5663 u32 32) u96 96),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R u22 Z1121 22) u30 30),(R Z7238 u92 92),(R (R u22 Z1121 22) u30 30),(R (R u22 Z1121 22) u30 30)⟩,(R u107 Z2235 107),(R (R Z3315 u96 96) u112 112)⟩,⟨⟨(R u22 Z267 22),(R Z6086 u118 118),(R u22 Z267 22),(R u22 Z267 22)⟩,⟨(R Z1410 u92 92),Z7478,(R Z1410 u92 92),(R Z1410 u92 92)⟩,(R u113 Z2511 113),Z3719⟩,⟨⟨(R u43 Z522 43),(R Z6476 u88 88),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1844,(R (R Z7693 u92 92) u118 118),Z1844,Z1844⟩,(R u22 Z2750 22),(R (R Z4558 u32 32) u96 96)⟩,⟨⟨Z936,(R Z6942 u118 118),Z936,Z936⟩,Z2050,Z2986,(R (R (R Z5148 u32 32) u78 78) u96 96)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5762 u32 32) u96 96),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1192,(R Z7287 u118 118),Z1192,Z1192⟩,(R u107 Z2270 107),Z3463⟩,⟨⟨Z333,Z6232,Z333,Z333⟩,⟨(R u94 (R u93 Z1497 93) 94),(R (R Z7568 u88 88) u92 92),(R u94 (R u93 Z1497 93) 94),(R u94 (R u93 Z1497 93) 94)⟩,(R u113 Z2556 113),Z3823⟩,⟨⟨(R (R Z612 u80 80) u92 92),(R Z6538 u92 92),(R (R Z612 u80 80) u92 92),(R (R Z612 u80 80) u92 92)⟩,⟨Z1888,(R (R Z7750 u92 92) u118 118),Z1888,Z1888⟩,Z2828,Z4600⟩,⟨⟨Z984,(R Z6975 u88 88),Z984,Z984⟩,Z2067,Z3052,(R (R Z5225 u32 32) u96 96)⟩⟩,⟨⟨⟨Z162,(R (R Z5783 u32 32) u96 96),Z162,Z162⟩,⟨Z1254,Z7421,Z1254,Z1254⟩,(R u109 Z2319 109),Z3564⟩,⟨⟨Z372,Z6330,Z372,Z372⟩,⟨Z1617,(R Z7628 u118 118),Z1617,Z1617⟩,Z2645,Z3881⟩,⟨⟨(R u16 Z730 16),(R Z6721 u92 92),(R u16 Z730 16),(R u16 Z730 16)⟩,⟨Z1966,(R Z7839 u118 118),Z1966,Z1966⟩,Z2849,(R (R Z4864 u32 32) u96 96)⟩,⟨⟨Z1001,(R Z7033 u118 118),Z1001,Z1001⟩,(R Z2101 u112 112),Z3099,(R (R Z5353 u32 32) u96 96)⟩⟩,⟨⟨⟨Z191,(R Z5984 u88 88),Z191,Z191⟩,⟨Z1323,Z7443,Z1323,Z1323⟩,(R u45 (R u43 Z2393 43) 45),Z3672⟩,⟨⟨(R u65 Z446 65),(R Z6404 u88 88),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1779,(R (R Z7651 u88 88) u92 92),Z1779,Z1779⟩,Z2672,(R (R (R Z4152 u32 32) u78 78) u96 96)⟩,⟨⟨(R u16 Z792 16),(R Z6879 u118 118),(R u16 Z792 16),(R u16 Z792 16)⟩,Z2018,(R (R Z2890 u88 88) u118 118),(R (R Z5012 u32 32) u96 96)⟩,⟨⟨(R (R Z1041 u88 88) u92 92),Z7207,(R (R Z1041 u88 88) u92 92),(R (R Z1041 u88 88) u92 92)⟩,Z2204,Z3236,(R (R Z5542 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R (R Z5667 u32 32) u96 96) u112 112),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1152,Z7247,Z1152,Z1152⟩,(R u107 Z2239 107),Z3337⟩,⟨⟨(R Z296 u86 86),(R Z6124 u88 88),(R Z296 u86 86),(R Z296 u86 86)⟩,⟨Z1416,Z7487,Z1416,Z1416⟩,(R u113 Z2515 113),Z3756⟩,⟨⟨(R u107 Z545 107),(R Z6486 u88 88),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1858,(R Z7714 u118 118),Z1858,Z1858⟩,Z2797,(R (R Z4566 u32 32) u96 96)⟩,⟨⟨Z957,(R Z6947 u88 88),Z957,Z957⟩,Z2054,(R u43 Z3009 43),(R (R (R (R Z5152 u32 32) u78 78) u96 96) u112 112)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z5767 u32 32) u96 96),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z1197 u88 88),(R Z7401 u92 92),(R Z1197 u88 88),(R Z1197 u88 88)⟩,(R u107 Z2277 107),Z3500⟩,⟨⟨Z340,(R Z6302 u88 88),Z340,Z340⟩,⟨Z1572,(R Z7576 u88 88),Z1572,Z1572⟩,(R u49 Z2591 49),Z3830⟩,⟨⟨(R (R Z616 u80 80) u92 92),(R (R Z6556 u92 92) u118 118),(R (R Z616 u80 80) u92 92),(R (R Z616 u80 80) u92 92)⟩,⟨(R u45 Z1904 45),(R Z7760 u92 92),(R u45 Z1904 45),(R u45 Z1904 45)⟩,Z2834,Z4768⟩,⟨⟨Z989,(R Z6981 u88 88),Z989,Z989⟩,Z2078,Z3073,(R (R Z5269 u32 32) u96 96)⟩⟩,⟨⟨⟨Z173,(R Z5791 u112 112),Z173,Z173⟩,⟨(R Z1280 u29 29),(R Z7426 u88 88),(R Z1280 u29 29),(R Z1280 u29 29)⟩,(R u109 Z2326 109),Z3575⟩,⟨⟨Z392,Z6340,Z392,Z392⟩,⟨(R u113 (R u65 Z1720 65) 113),(R (R Z7633 u88 88) u92 92),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,Z2654,Z3885⟩,⟨⟨(R Z772 u80 80),(R Z6783 u92 92),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1973,(R Z7850 u118 118),Z1973,Z1973⟩,Z2853,(R Z4871 u112 112)⟩,⟨⟨Z1005,Z7188,Z1005,Z1005⟩,(R u109 (R u107 Z2140 107) 109),(R Z3103 u92 92),(R (R Z5376 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z225 65),Z6034,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R Z1332 u30 30),(R Z7448 u92 92),(R Z1332 u30 30),(R Z1332 u30 30)⟩,(R u109 (R u107 Z2420 107) 109),Z3680⟩,⟨⟨Z472,Z6426,Z472,Z472⟩,⟨Z1784,(R (R Z7674 u88 88) u118 118),Z1784,Z1784⟩,Z2676,(R (R Z4216 u32 32) u96 96)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z6906,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,Z2025,(R u113 Z2928 113),(R (R (R Z5016 u32 32) u96 96) u112 112)⟩,⟨⟨(R u93 Z1088 93),(R Z7217 u92 92),(R u93 Z1088 93),(R u93 Z1088 93)⟩,(R u43 Z2214 43),(R Z3260 u125 125),(R (R (R Z5546 u32 32) u96 96) u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R (R (R Z5608 u32 32) u90 90) u96 96),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u22 Z1101 22),(R (R Z7228 u88 88) u92 92),(R u22 Z1101 22),(R u22 Z1101 22)⟩,(R u107 Z2227 107),Z3270⟩,⟨⟨(R u65 Z233 65),Z6052,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1365,(R Z7464 u118 118),Z1365,Z1365⟩,(R u49 Z2496 49),Z3707⟩,⟨⟨(R (R Z506 u78 78) u90 90),Z6442,(R (R Z506 u78 78) u90 90),(R (R Z506 u78 78) u90 90)⟩,⟨(R u107 Z1818 107),(R (R Z7682 u88 88) u118 118),(R u107 Z1818 107),(R u107 Z1818 107)⟩,(R u49 Z2682 49),Z4388⟩,⟨⟨(R u22 Z894 22),Z6916,(R u22 Z894 22),(R u22 Z894 22)⟩,Z2035,Z2961,(R (R (R Z5063 u32 32) u78 78) u96 96)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z5754 u32 32) u96 96),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1164,(R Z7256 u92 92),Z1164,Z1164⟩,(R u43 Z2244 43),Z3452⟩,⟨⟨Z310,(R Z6186 u88 88),Z310,Z310⟩,⟨Z1428,(R Z7509 u88 88),Z1428,Z1428⟩,(R u113 Z2521 113),Z3762⟩,⟨⟨(R u107 Z556 107),Z6502,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1875,(R Z7727 u118 118),Z1875,Z1875⟩,Z2817,(R (R (R Z4572 u32 32) u96 96) u112 112)⟩,⟨⟨Z969,Z6965,Z969,Z969⟩,Z2060,(R u107 Z3035 107),(R Z5159 u78 78)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z5773 u32 32) u96 96),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u22 Z1205 22),(R Z7411 u88 88),(R u22 Z1205 22),(R u22 Z1205 22)⟩,(R u45 Z2307 45),Z3542⟩,⟨⟨Z349,(R Z6310 u92 92),Z349,Z349⟩,⟨(R u93 Z1610 93),Z7587,(R u93 Z1610 93),(R u93 Z1610 93)⟩,(R u113 Z2612 113),Z3861⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z6616 u118 118),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u109 Z1931 109),(R Z7768 u92 92),(R u109 Z1931 109),(R u109 Z1931 109)⟩,Z2839,(R (R (R Z4828 u32 32) u90 90) u96 96)⟩,⟨⟨Z994,(R (R Z6997 u92 92) u118 118),Z994,Z994⟩,Z2087,Z3078,(R (R Z5274 u32 32) u96 96)⟩⟩,⟨⟨⟨Z181,(R Z5818 u112 112),Z181,Z181⟩,⟨Z1310,(R Z7432 u88 88),Z1310,Z1310⟩,(R u45 Z2334 45),Z3620⟩,⟨⟨(R (R Z404 u80 80) u88 88),Z6350,(R (R Z404 u80 80) u88 88),(R (R Z404 u80 80) u88 88)⟩,⟨Z1754,(R Z7641 u88 88),Z1754,Z1754⟩,Z2665,Z4076⟩,⟨⟨(R u16 Z778 16),(R (R Z6819 u88 88) u92 92),(R u16 Z778 16),(R u16 Z778 16)⟩,(R Z1990 u118 118),Z2864,(R (R (R Z4911 u32 32) u78 78) u96 96)⟩,⟨⟨Z1019,Z7194,Z1019,Z1019⟩,Z2177,(R u126 (R u94 Z3200 94) 126),Z5399⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R (R Z5614 u32 32) u90 90) u96 96),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u22 Z1108 22),(R Z7235 u88 88),(R u22 Z1108 22),(R u22 Z1108 22)⟩,(R u107 Z2232 107),(R u126 Z3292 126)⟩,⟨⟨(R u22 Z255 22),(R Z6064 u92 92),(R u22 Z255 22),(R u22 Z255 22)⟩,⟨(R Z1407 u92 92),Z7474,(R Z1407 u92 92),(R Z1407 u92 92)⟩,(R u113 Z2508 113),Z3713⟩,⟨⟨(R (R Z510 u78 78) u90 90),(R (R Z6454 u88 88) u92 92),(R (R Z510 u78 78) u90 90),(R (R Z510 u78 78) u90 90)⟩,⟨Z1837,(R Z7687 u88 88),Z1837,Z1837⟩,(R (R Z2731 u118 118) u125 125),(R (R Z4474 u32 32) u96 96)⟩,⟨⟨(R (R Z931 u86 86) u90 90),(R Z6936 u92 92),(R (R Z931 u86 86) u90 90),(R (R Z931 u86 86) u90 90)⟩,Z2047,(R u126 Z2978 126),(R (R (R Z5105 u32 32) u78 78) u96 96)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z5758 u32 32) u96 96),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1187,(R Z7283 u118 118),Z1187,Z1187⟩,(R u43 Z2248 43),Z3458⟩,⟨⟨Z330,(R Z6220 u118 118),Z330,Z330⟩,⟨(R u94 (R u93 Z1493 93) 94),(R Z7526 u92 92),(R u94 (R u93 Z1493 93) 94),(R u94 (R u93 Z1493 93) 94)⟩,(R u113 Z2550 113),Z3774⟩,⟨⟨Z579,Z6528,Z579,Z579⟩,⟨Z1885,(R Z7743 u92 92),Z1885,Z1885⟩,Z2822,(R (R Z4580 u32 32) u96 96)⟩,⟨⟨Z980,(R Z6971 u88 88),Z980,Z980⟩,Z2064,(R u107 Z3044 107),(R Z5182 u78 78)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R (R Z5779 u32 32) u96 96) u112 112),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u22 Z1214 22),Z7416,(R u22 Z1214 22),(R u22 Z1214 22)⟩,(R u45 Z2312 45),Z3553⟩,⟨⟨Z365,Z6325,Z365,Z365⟩,⟨(R u93 Z1614 93),(R Z7608 u118 118),(R u93 Z1614 93),(R u93 Z1614 93)⟩,(R u113 Z2617 113),Z3868⟩,⟨⟨(R Z696 u30 30),(R Z6700 u118 118),(R Z696 u30 30),(R Z696 u30 30)⟩,⟨Z1962,Z7834,Z1962,Z1962⟩,Z2844,(R (R Z4861 u32 32) u96 96)⟩,⟨⟨Z998,(R Z7023 u118 118),Z998,Z998⟩,(R Z2096 u112 112),Z3089,Z5336⟩⟩,⟨⟨⟨Z186,Z5970,Z186,Z186⟩,⟨Z1317,Z7438,Z1317,Z1317⟩,(R u126 (R u109 Z2361 109) 126),Z3654⟩,⟨⟨(R u65 Z434 65),(R Z6364 u92 92),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1772,(R (R (R Z7648 u88 88) u92 92) u118 118),Z1772,Z1772⟩,Z2669,(R (R (R Z4149 u32 32) u78 78) u96 96)⟩,⟨⟨(R u16 Z786 16),(R Z6843 u92 92),(R u16 Z786 16),(R u16 Z786 16)⟩,(R Z1994 u118 118),(R Z2887 u118 118),(R (R (R Z4981 u32 32) u90 90) u96 96)⟩,⟨⟨(R (R Z1037 u88 88) u92 92),Z7201,(R (R Z1037 u88 88) u92 92),(R (R Z1037 u88 88) u92 92)⟩,Z2201,Z3220,Z5414⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z5664 u32 32) u96 96),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1148,Z7242,Z1148,Z1148⟩,(R u107 Z2236 107),Z3322⟩,⟨⟨Z277,(R Z6088 u118 118),Z277,Z277⟩,⟨(R Z1411 u92 92),Z7481,(R Z1411 u92 92),(R Z1411 u92 92)⟩,(R u113 Z2512 113),Z3722⟩,⟨⟨(R u43 Z531 43),(R (R Z6478 u88 88) u118 118),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1850,(R Z7695 u92 92),Z1850,Z1850⟩,Z2787,(R (R Z4560 u32 32) u96 96)⟩,⟨⟨Z941,Z6943,Z941,Z941⟩,Z2051,(R u126 Z2989 126),(R (R (R Z5149 u32 32) u78 78) u96 96)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R (R Z5763 u32 32) u96 96) u112 112),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1193,(R Z7288 u118 118),Z1193,Z1193⟩,(R u107 Z2271 107),Z3464⟩,⟨⟨Z334,Z6296,Z334,Z334⟩,⟨(R u94 (R u93 Z1498 93) 94),(R Z7570 u88 88),(R u94 (R u93 Z1498 93) 94),(R u94 (R u93 Z1498 93) 94)⟩,(R u113 Z2557 113),Z3826⟩,⟨⟨(R Z613 u80 80),(R Z6549 u92 92),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1889,(R Z7754 u92 92),Z1889,Z1889⟩,Z2830,(R (R Z4741 u32 32) u96 96)⟩,⟨⟨Z985,(R Z6977 u88 88),Z985,Z985⟩,Z2068,Z3065,(R (R (R Z5237 u32 32) u90 90) u96 96)⟩⟩,⟨⟨⟨Z166,(R (R Z5785 u32 32) u96 96),Z166,Z166⟩,⟨Z1257,Z7422,Z1257,Z1257⟩,(R u109 Z2321 109),Z3569⟩,⟨⟨Z380,Z6332,Z380,Z380⟩,⟨(R Z1623 u96 96),(R Z7629 u118 118),(R Z1623 u96 96),(R Z1623 u96 96)⟩,Z2646,Z3882⟩,⟨⟨(R u16 Z732 16),Z6779,(R u16 Z732 16),(R u16 Z732 16)⟩,⟨Z1967,Z7841,Z1967,Z1967⟩,Z2850,(R (R Z4865 u32 32) u96 96)⟩,⟨⟨Z1002,Z7036,Z1002,Z1002⟩,(R u45 (R u43 Z2103 43) 45),(R Z3100 u92 92),(R (R Z5373 u32 32) u96 96)⟩⟩,⟨⟨⟨Z192,(R Z5992 u92 92),Z192,Z192⟩,⟨Z1327,(R Z7445 u92 92),Z1327,Z1327⟩,(R u45 (R u43 Z2394 43) 45),Z3674⟩,⟨⟨Z455,Z6406,Z455,Z455⟩,⟨Z1780,(R (R Z7663 u88 88) u118 118),Z1780,Z1780⟩,Z2673,(R (R Z4213 u32 32) u96 96)⟩,⟨⟨(R u16 Z795 16),Z6902,(R u16 Z795 16),(R u16 Z795 16)⟩,Z2020,(R (R Z2892 u88 88) u118 118),(R (R Z5013 u32 32) u96 96)⟩,⟨⟨Z1042,(R Z7211 u118 118),Z1042,Z1042⟩,Z2206,Z3237,(R (R Z5543 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R (R Z5668 u32 32) u96 96),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1154,(R Z7251 u92 92),Z1154,Z1154⟩,(R u107 Z2240 107),Z3351⟩,⟨⟨(R (R Z297 u78 78) u86 86),Z6160,(R (R Z297 u78 78) u86 86),(R (R Z297 u78 78) u86 86)⟩,⟨Z1417,Z7488,Z1417,Z1417⟩,(R u113 Z2516 113),Z3758⟩,⟨⟨(R u107 Z547 107),(R Z6490 u88 88),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1861,Z7722,Z1861,Z1861⟩,Z2807,(R (R Z4568 u32 32) u96 96)⟩,⟨⟨Z959,(R Z6959 u88 88),Z959,Z959⟩,Z2055,(R u43 Z3018 43),(R (R (R Z5153 u32 32) u78 78) u96 96)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z5768 u32 32) u96 96),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z1198 u88 88),Z7405,(R Z1198 u88 88),(R Z1198 u88 88)⟩,(R u107 Z2278 107),Z3501⟩,⟨⟨Z341,(R Z6304 u88 88),Z341,Z341⟩,⟨Z1589,(R Z7577 u88 88),Z1589,Z1589⟩,(R u113 Z2602 113),Z3831⟩,⟨⟨(R (R Z617 u80 80) u92 92),(R Z6562 u92 92),(R (R Z617 u80 80) u92 92),(R (R Z617 u80 80) u92 92)⟩,⟨(R u109 Z1918 109),(R Z7762 u92 92),(R u109 Z1918 109),(R u109 Z1918 109)⟩,Z2835,(R (R Z4774 u32 32) u96 96)⟩,⟨⟨Z990,(R Z6982 u92 92),Z990,Z990⟩,Z2079,Z3074,(R (R Z5270 u32 32) u96 96)⟩⟩,⟨⟨⟨Z175,Z5792,Z175,Z175⟩,⟨(R u93 Z1292 93),(R Z7427 u88 88),(R u93 Z1292 93),(R u93 Z1292 93)⟩,(R (R u109 Z2328 109) u125 125),Z3578⟩,⟨⟨(R (R Z400 u80 80) u88 88),Z6342,(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z7635 u88 88),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,Z2659,Z3886⟩,⟨⟨(R Z773 u80 80),Z6788,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1976,(R Z7851 u118 118),Z1976,Z1976⟩,Z2855,Z4872⟩,⟨⟨Z1006,Z7189,Z1006,Z1006⟩,(R u109 (R u107 Z2141 107) 109),(R Z3104 u92 92),(R (R (R Z5377 u32 32) u96 96) u112 112)⟩⟩,⟨⟨⟨(R u65 Z226 65),Z6036,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1333 u30 30),(R (R Z7449 u92 92) u118 118),(R Z1333 u30 30),(R Z1333 u30 30)⟩,(R u109 (R u107 Z2421 107) 109),Z3682⟩,⟨⟨Z475,Z6430,Z475,Z475⟩,⟨(R u43 Z1789 43),(R Z7675 u88 88),(R u43 Z1789 43),(R u43 Z1789 43)⟩,Z2677,(R (R Z4274 u32 32) u96 96)⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z6907 u92 92),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,Z2026,(R Z2942 u125 125),(R (R Z5017 u32 32) u96 96)⟩,⟨⟨(R Z1091 u86 86),(R Z7223 u118 118),(R Z1091 u86 86),(R Z1091 u86 86)⟩,(R u43 Z2222 43),(R Z3261 u125 125),(R (R Z5547 u32 32) u96 96)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19634 ok19634)
