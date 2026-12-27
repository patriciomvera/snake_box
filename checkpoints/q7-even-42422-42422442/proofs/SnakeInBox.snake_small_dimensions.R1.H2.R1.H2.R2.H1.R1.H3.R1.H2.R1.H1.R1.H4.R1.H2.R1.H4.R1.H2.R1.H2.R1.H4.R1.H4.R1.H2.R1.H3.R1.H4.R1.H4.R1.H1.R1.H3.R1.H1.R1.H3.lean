import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1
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
private def s23382 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 954870333587488792) (lf 57349) (lf 57349)) (node (lf 105015240155279) (lf 102259682132012) (lf 105015240155279) (lf 105015240155279)) (node (lf 1695823) (lf 765702100633337892) (lf 1695823) (lf 1695823)) (lf 141303419363561)) (node (node (lf 13892968591) (lf 95668451393582) (lf 13892968591) (lf 13892968591)) (node (lf 101167016476820) (lf 7822257252446690033710) (lf 101167016476820) (lf 101167016476820)) (node (lf 1777753) (lf 8707718980185845383210) (lf 1777753) (lf 1777753)) (lf 16846315707)) (node (node (lf 303139) (lf 116561319788628) (lf 303139) (lf 303139)) (node (lf 34638710399003) (lf 954865381221695546) (lf 34638710399003) (lf 34638710399003)) (node (lf 1876163) (lf 1153055658985029712) (lf 1876163) (lf 1876163)) (lf 3244331)) (node (node (lf 128105521160357) (lf 783718697226567720) (lf 128105521160357) (lf 128105521160357)) (node (lf 140750441873584) (lf 140749837066296) (lf 140750441873584) (lf 140750441873584)) (lf 9150666052579048063176) (lf 3408225))) (node (node (node (lf 2483200005) (lf 1116999921246863400) (lf 2483200005) (lf 2483200005)) (node (lf 1450033) (lf 109956263641132) (lf 1450033) (lf 1450033)) (node (lf 53331750412361) (lf 1071946878650122276) (lf 53331750412361) (lf 53331750412361)) (lf 9445818463007429755056)) (node (node (lf 1220629) (lf 927848738104918074) (lf 1220629) (lf 1220629)) (node (lf 93696104730988573316399126) (lf 954858784151928878) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 16711950553) (lf 8707908134668730171440) (lf 16711950553) (lf 16711950553)) (lf 141303889133792)) (node (node (lf 30239724216359) (lf 7084306412609045069848) (lf 30239724216359) (lf 30239724216359)) (node (lf 68723570860077) (lf 8855392024062220468288) (lf 68723570860077) (lf 68723570860077)) (lf 7047258181) (lf 3178809)) (node (node (lf 90068884532266470469812234) (lf 8264925063722461151272) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 1026937276696404162) (lf 8707601867903835865096) (lf 1026937276696404162) (lf 1026937276696404162)) (lf 16846250155) (lf 3178861))) (node (node (node (lf 11208417415) (lf 123156241842220) (lf 11208417415) (lf 11208417415)) (node (lf 11879702697) (lf 1008919572671741996) (lf 11879702697) (lf 11879702697)) (node (lf 16175079633) (lf 7010564480006927826982) (lf 16175079633) (lf 16175079633)) (lf 16712114405)) (node (node (lf 12282175639) (lf 107215269642304) (lf 12282175639) (lf 12282175639)) (node (lf 66524816023607) (lf 8855446057362144362542) (lf 66524816023607) (lf 66524816023607)) (node (lf 2056395) (lf 1153051259327840312) (lf 2056395) (lf 2056395)) (lf 3514795)) (node (node (lf 8486322024707295297670) (lf 6715398552731947221016) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 69823216672815) (lf 1080973870054113352) (lf 69823216672815) (lf 69823216672815)) (lf 16443547813) (lf 3260741)) (node (node (lf 59927477755949) (lf 8855364989270316662824) (lf 59927477755949) (lf 59927477755949)) (node (lf 57729796874309) (lf 1153022668803866632) (lf 57729796874309) (lf 57729796874309)) (lf 1957999) (lf 3424633))) (node (node (node (lf 13490266249) (lf 900815593925050414) (lf 13490266249) (lf 13490266249)) (node (lf 11289920815357025861650) (lf 131949851967532) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 9003002018649834406036) (lf 8781713119864653971494) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 141303956300009)) (node (node (lf 972861642219094152) (lf 131954482479180) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 106115288719513) (lf 1008906378532192310) (lf 106115288719513) (lf 106115288719513)) (node (lf 12986944728738600517712) (lf 140753326932028) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3244321)) (node (node (lf 57727112224777) (lf 8855301930079440338968) (lf 57727112224777) (lf 57727112224777)) (node (lf 35738356228145) (lf 8855392031758801862734) (lf 35738356228145) (lf 35738356228145)) (lf 66528037642313) (lf 3490127)) (node (node (lf 34637770743823) (lf 1116988373152940076) (lf 34637770743823) (lf 34637770743823)) (node (lf 8560262142083443769540) (lf 7010510423617259749390) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 62129856946281) (lf 3506559)))) (node (node (node (node (lf 548871) (lf 1080971123154092056) (lf 548871) (lf 548871)) (node (lf 131403384971431) (lf 1116994970222805036) (lf 131403384971431) (lf 131403384971431)) (node (lf 100949364644900102929465358) (lf 8781415881189735350308) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 132507057856721)) (node (node (lf 1450127) (lf 107214598144054) (lf 1450127) (lf 1450127)) (node (lf 134152767963284) (lf 837765196658720814) (lf 134152767963284) (lf 134152767963284)) (node (lf 5973385241) (lf 1153051258388316202) (lf 5973385241) (lf 5973385241)) (lf 14020088513050675347548)) (node (node (lf 1351843) (lf 1117015865977405536) (lf 1351843) (lf 1351843)) (node (lf 33539064422427) (lf 900825483691229248) (lf 33539064422427) (lf 33539064422427)) (node (lf 1892547) (lf 1153055660864077932) (lf 1892547) (lf 1892547)) (lf 3178801)) (node (node (lf 128105521160329) (lf 900812289283031080) (lf 128105521160329) (lf 128105521160329)) (node (lf 1614019) (lf 129749620613180) (lf 1614019) (lf 1614019)) (lf 9150666052578913616040) (lf 3514795))) (node (node (node (lf 1006706695) (lf 102265520603180) (lf 1006706695) (lf 1006706695)) (node (lf 35737416622121) (lf 1080973869248479276) (lf 35737416622121) (lf 35737416622121)) (node (lf 62127843418185) (lf 8707908128071660404772) (lf 62127843418185) (lf 62127843418185)) (lf 111830139851395719213236274)) (node (node (lf 10268876947) (lf 107214866972730) (lf 10268876947) (lf 10268876947)) (node (lf 135802505339063) (lf 95665833738286) (lf 135802505339063) (lf 135802505339063)) (node (lf 16711884953) (lf 1153052358302613552) (lf 16711884953) (lf 16711884953)) (lf 1157561459784024256)) (node (node (lf 88859811120685952419553314) (lf 819738698689380376) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 1423205656064114732) (lf 1080969472141819968) (lf 1423205656064114732) (lf 1423205656064114732)) (lf 7315693605) (lf 3178813)) (node (node (lf 1053944579064422562) (lf 8264961092519480180776) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 6912860231) (lf 8707610875103090622472) (lf 6912860231) (lf 6912860231)) (lf 68727060930637) (lf 3285391))) (node (node (node (lf 40134926082057) (lf 131954482479148) (lf 40134926082057) (lf 40134926082057)) (node (lf 16174686383) (lf 113258154016812) (lf 16174686383) (lf 16174686383)) (node (lf 1728707) (lf 1153022670817132582) (lf 1728707) (lf 1728707)) (lf 8523817079)) (node (node (lf 1499287) (lf 1008916280780783688) (lf 1499287) (lf 1499287)) (node (lf 35737953443865) (lf 1080959576402952238) (lf 35737953443865) (lf 35737953443865)) (node (lf 6510321741) (lf 140750239547452) (lf 6510321741) (lf 6510321741)) (lf 3227913)) (node (node (lf 22542605918217) (lf 7600842268271616311320) (lf 22542605918217) (lf 22542605918217)) (node (lf 12953575611) (lf 1080977167783411788) (lf 12953575611) (lf 12953575611)) (lf 7047274535) (lf 3375433)) (node (node (lf 26941189349415) (lf 1008898683964227624) (lf 26941189349415) (lf 26941189349415)) (node (lf 57729796874249) (lf 7674701293364533772296) (lf 57729796874249) (lf 57729796874249)) (lf 69826438324303) (lf 3187075))) (node (node (node (lf 5033517067) (lf 927837191689322542) (lf 5033517067) (lf 5033517067)) (node (lf 16308986035) (lf 6863008546213539004462) (lf 16308986035) (lf 16308986035)) (node (lf 729111) (lf 1153018273038991402) (lf 729111) (lf 729111)) (lf 141303956054201)) (node (node (lf 1810581) (lf 13087260748) (lf 1810581) (lf 1810581)) (node (lf 16711688377) (lf 8265096208204882935862) (lf 16711688377) (lf 16711688377)) (node (lf 140752589652184) (lf 1153052359242137662) (lf 140752589652184) (lf 140752589652184)) (lf 3227941)) (node (node (lf 57728185999369) (lf 954846689524023320) (lf 57728185999369) (lf 57728185999369)) (node (lf 4362575921) (lf 8855446078252865290324) (lf 4362575921) (lf 4362575921)) (lf 108807751488355205487820840) (lf 3424597)) (node (node (lf 61026049777679) (lf 864791188308672556) (lf 61026049777679) (lf 61026049777679)) (node (lf 8560262142083443769480) (lf 140747018305550) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 62129856913457) (lf 123158389325859)))) (node (node (node (node (lf 1204359) (lf 92369915838504) (lf 1204359) (lf 1204359)) (node (lf 105015105872015) (lf 105558217064492) (lf 105015105872015) (lf 105015105872015)) (node (lf 936862535504150670) (lf 1153018272636338212) (lf 936862535504150670) (lf 936862535504150670)) (lf 141303419314385)) (node (node (lf 1712265) (lf 1080963977066709046) (lf 1712265) (lf 1712265)) (node (lf 34638441930791) (lf 7600959373956556062766) (lf 34638441930791) (lf 34638441930791)) (node (lf 8120901705) (lf 1153022671488221232) (lf 8120901705) (lf 8120901705)) (lf 14093884496544902398014)) (node (node (lf 10773096719422698307588) (lf 1117024662070427760) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 105015911276715) (lf 954868679756578880) (lf 105015911276715) (lf 105015911276715)) (lf 1925283) (lf 3326257)) (node (node (lf 8560118009301034107016) (lf 1008898681950535720) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 46734412161093) (lf 7674485120582419595272) (lf 46734412161093) (lf 46734412161093)) (lf 7449960491) (lf 3260771))) (node (node (node (lf 2617368583) (lf 109962102112300) (lf 2617368583) (lf 2617368583)) (node (lf 62125695672361) (lf 113254932774956) (lf 62125695672361) (lf 62125695672361)) (node (lf 123709085573321) (lf 6789167522324991524902) (lf 123709085573321) (lf 123709085573321)) (lf 68727597867123)) (node (node (lf 1253525) (lf 927848738507571264) (lf 1253525) (lf 1253525)) (node (lf 105015642841239) (lf 9150512897748741242926) (lf 105015642841239) (lf 105015642841239)) (node (lf 778315) (lf 140749434224690) (lf 778315) (lf 778315)) (lf 3219847)) (node (node (lf 100617059377319) (lf 83567984345112) (lf 100617059377319) (lf 100617059377319)) (node (lf 35738356244527) (lf 1080973869248512072) (lf 35738356244527) (lf 35738356244527)) (lf 15906709733) (lf 3350935)) (node (node (lf 26941055131685) (lf 8855301938875533361192) (lf 26941055131685) (lf 26941055131685)) (node (lf 13490512007) (lf 7674611221371986198536) (lf 13490512007) (lf 13490512007)) (lf 110016824881924623630630956) (lf 3506545))) (node (node (node (lf 9740205152083657170948) (lf 13087244332) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 16174817457) (lf 116556554731564) (lf 16174817457) (lf 16174817457)) (node (lf 102762974726248130400632900) (lf 7674701309857208188966) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 1117028513516142774)) (node (node (lf 1677910025) (lf 109964250021960) (lf 1677910025) (lf 1677910025)) (node (lf 11511308769138242404392) (lf 95665968349230) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 8389369933) (lf 1062963868517138492) (lf 8389369933) (lf 8389369933)) (lf 3162383)) (node (node (lf 57727649128487) (lf 9150368770466037219352) (lf 57727649128487) (lf 57727649128487)) (node (lf 12819325111) (lf 1117009263874179148) (lf 12819325111) (lf 12819325111)) (lf 16577798375) (lf 3375437)) (node (node (lf 34637904994343) (lf 837765192095219756) (lf 34637904994343) (lf 34637904994343)) (node (lf 99135754527527676485877768) (lf 8707800026287440527368) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (lf 132507191861423) (lf 3416479))) (node (node (node (lf 1216014783430647818) (lf 1008901984982138926) (lf 1216014783430647818) (lf 1216014783430647818)) (node (lf 12416606357) (lf 7822239238048180518958) (lf 12416606357) (lf 12416606357)) (node (lf 1777863) (lf 828755793951522858) (lf 1777863) (lf 1777863)) (lf 9445854497302812229816)) (node (node (lf 1556630) (lf 1080977173353726030) (lf 1556630) (lf 1556630)) (node (lf 106115288604825) (lf 1008906380411404342) (lf 106115288604825) (lf 106115288604825)) (node (lf 876645) (lf 1153051260133146692) (lf 876645) (lf 876645)) (lf 3162407)) (node (node (lf 128104447402149) (lf 83571340050456) (lf 128104447402149) (lf 128104447402149)) (node (lf 141300197744825) (lf 1080980467258097748) (lf 141300197744825) (lf 141300197744825)) (lf 108807751488355205353373736) (lf 3359063)) (node (node (lf 91277957943849737030778894) (lf 954863182198259756) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 7181295691) (lf 1062930883168141332) (lf 7181295691) (lf 7181295691)) (lf 62129722499121) (lf 783715955561054232)))) (node (node (node (node (lf 106663500726406) (lf 107213658619944) (lf 106663500726406) (lf 106663500726406)) (node (lf 7010555477762724118670) (lf 1080969471201902636) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 1712209) (lf 882795691481989156) (lf 1712209) (lf 1712209)) (lf 9445818464107210014896)) (node (node (lf 3422724115) (lf 107214598553654) (lf 3422724115) (lf 3422724115)) (node (lf 93694038668630720082395158) (lf 9150485876150976970798) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 14564368585) (lf 7674728336952530599984) (lf 14564368585) (lf 14564368585)) (lf 141303956250849)) (node (node (lf 10773348923200854310916) (lf 136352529088632) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 137451705688234) (lf 105561572606016) (lf 137451705688234) (lf 137451705688234)) (lf 8929278100447367282850) (lf 3277107)) (node (node (lf 58827831877675) (lf 92367432810536) (lf 58827831877675) (lf 58827831877675)) (node (lf 97926681115941660810297348) (lf 8707529810309797806088) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 15906726059) (lf 3228009))) (node (node (node (lf 13355786375) (lf 113260637044780) (lf 13355786375) (lf 13355786375)) (node (lf 11216124826914795126824) (lf 136347495530540) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 16174948559) (lf 6789194543922755797030) (lf 16174948559) (lf 16174948559)) (lf 13724918087124272316500)) (node (node (lf 3691192343) (lf 1080969474624847936) (lf 3691192343) (lf 3691192343)) (node (lf 9076626847213796245654) (lf 8855392014166615818286) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 104576584825608356753915930) (lf 7674728341350577111096) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 3318163)) (node (node (lf 6715398561535624495238) (lf 1080947480969183256) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 69823350956079) (lf 8855392028460266979400) (lf 69823350956079) (lf 69823350956079)) (lf 16443613413) (lf 3522881)) (node (node (lf 59926403964965) (lf 8855337967672552390696) (lf 59926403964965) (lf 59926403964965)) (node (lf 44535120453701) (lf 828737102253850632) (lf 44535120453701) (lf 44535120453701)) (lf 131957302051044) (lf 3277173))) (node (node (node (lf 110511187370119) (lf 878301994572759086) (lf 110511187370119) (lf 110511187370119)) (node (lf 63225878470707) (lf 123153624596524) (lf 63225878470707) (lf 63225878470707)) (node (lf 121510330671253) (lf 1153025969352065062) (lf 121510330671253) (lf 121510330671253)) (lf 13872496543863466164312)) (node (node (lf 3825410057) (lf 116559171977292) (lf 3825410057) (lf 3825410057)) (node (lf 12953526455) (lf 8855301946572114755638) (lf 12953526455) (lf 12953526455)) (node (lf 794719) (lf 1071984262045827132) (lf 794719) (lf 794719)) (lf 3277077)) (node (node (lf 26940786647049) (lf 8855256894083166552088) (lf 26940786647049) (lf 26940786647049)) (node (lf 1581121) (lf 1117015860944044108) (lf 1581121) (lf 1581121)) (lf 16577781927) (lf 3490125)) (node (node (lf 61026184060943) (lf 927837185984806956) (lf 61026184060943) (lf 61026184060943)) (node (lf 128107132035269) (lf 1153051256106614792) (lf 128107132035269) (lf 128107132035269)) (lf 1080995317913600174) (lf 3383707))) (node (node (node (lf 11745222791) (lf 1116988376039227438) (lf 11745222791) (lf 11745222791)) (node (lf 16443138197) (lf 819750798014988334) (lf 16443138197) (lf 16443138197)) (node (lf 2023623) (lf 1044928579018129450) (lf 2023623) (lf 2023623)) (lf 2056315)) (node (node (lf 6510092313) (lf 1008922877850550356) (lf 6510092313) (lf 6510092313)) (node (lf 9150449853405433495704) (lf 1080963974583681078) (lf 9150449853405433495704) (lf 9150449853405433495704)) (node (lf 106994141370981130044981282) (lf 8781713142954398154832) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3309863)) (node (node (lf 128104447402121) (lf 8855446045267516456984) (lf 128104447402121) (lf 128104447402121)) (node (lf 1153027620231119024) (lf 936823494854443016) (lf 1153027620231119024) (lf 1153027620231119024)) (lf 136905372803273) (lf 3359067)) (node (node (lf 131403519221931) (lf 100063880069164) (lf 131403519221931) (lf 131403519221931)) (node (lf 12249052440094493458500) (lf 6272640672762163413028) (lf 12249052440094493458500) (lf 12249052440094493458500)) (lf 132507192107241) (lf 878307490654584856))))) (node (node (node (node (node (lf 155653) (lf 1008895936929988632) (lf 155653) (lf 155653)) (node (lf 131404458762415) (lf 927843783054671916) (lf 131404458762415) (lf 131404458762415)) (node (lf 61028331806735) (lf 7674611236765148987428) (lf 61028331806735) (lf 61028331806735)) (lf 141303419363537)) (node (node (lf 11745222791) (lf 107214061682734) (lf 11745222791) (lf 11745222791)) (node (lf 134152768077988) (lf 8264979110216524578862) (lf 134152768077988) (lf 134152768077988)) (node (lf 6510288981) (lf 8707800044979138199594) (lf 6510288981) (lf 6510288981)) (lf 16846250171)) (node (node (lf 319523) (lf 116561319805012) (lf 319523) (lf 319523)) (node (lf 33539064487979) (lf 102263037722682) (lf 33539064487979) (lf 33539064487979)) (node (lf 1876131) (lf 8781713156148537688168) (lf 1876131) (lf 1876131)) (lf 3309867)) (node (node (lf 128104447385737) (lf 819747494782402600) (lf 128104447385737) (lf 128104447385737)) (node (lf 1597507) (lf 140751649833016) (lf 1597507) (lf 1597507)) (lf 9150666052579048063144) (lf 3440993))) (node (node (node (lf 4630683653) (lf 95668450738220) (lf 4630683653) (lf 4630683653)) (node (lf 26941189365801) (lf 927851479636181036) (lf 26941189365801) (lf 26941189365801)) (node (lf 62127843434569) (lf 140748494700580) (lf 62127843434569) (lf 62127843434569)) (lf 1990771)) (node (node (lf 10182981044251920580612) (lf 1008913531397734458) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 105015777091763) (lf 1008901980485681198) (lf 105015777091763) (lf 105015777091763)) (node (lf 15101272217) (lf 8781695110963702595632) (lf 15101272217) (lf 15101272217)) (lf 141303889133760)) (node (node (lf 30239321546759) (lf 8264898033328603856920) (lf 30239321546759) (lf 30239321546759)) (node (lf 68723839311917) (lf 8855446067257749012544) (lf 68723839311917) (lf 68723839311917)) (lf 7047258149) (lf 3211577)) (node (node (lf 90068884532267569981440010) (lf 8855220874082240544808) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 125358554259650) (lf 6272640657369000624136) (lf 125358554259650) (lf 125358554259650)) (lf 15772246187) (lf 3195245))) (node (node (node (lf 13356032135) (lf 123158389325868) (lf 13356032135) (lf 13356032135)) (node (lf 132503030849705) (lf 1080977167783411756) (lf 132503030849705) (lf 132503030849705)) (node (lf 696403) (lf 828753594928267302) (lf 696403) (lf 696403)) (lf 16712114389)) (node (node (lf 1237139) (lf 109964249628744) (lf 1237139) (lf 1237139)) (node (lf 31339772715033) (lf 1008901982364893230) (lf 31339772715033) (lf 31339772715033)) (node (lf 137453719142602) (lf 1153052358839484472) (lf 137453719142602) (lf 137453719142602)) (lf 3547567)) (node (node (lf 1384489) (lf 6862972505321892069400) (lf 1384489) (lf 1384489)) (node (lf 11732417495893935570990) (lf 1080973870188331080) (lf 11732417495893935570990) (lf 11732417495893935570990)) (lf 15369543845) (lf 3293509)) (node (node (lf 59927477723173) (lf 927833890537193512) (lf 59927477723173) (lf 59927477723173)) (node (lf 44535120437257) (lf 936823494652952584) (lf 44535120437257) (lf 44535120437257)) (lf 69826572574799) (lf 3449251))) (node (node (node (lf 110512261243017) (lf 900827139535339566) (lf 110512261243017) (lf 110512261243017)) (node (lf 12550856883) (lf 136347764326444) (lf 12550856883) (lf 12550856883)) (node (lf 9003002017000365523092) (lf 1153052357631524902) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 136905775456441)) (node (node (lf 972878684850667668) (lf 136352529055820) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 136901614297241) (lf 1080963973643862070) (lf 136901614297241) (lf 136901614297241)) (node (lf 141302345474257) (lf 140753461166140) (lf 141302345474257) (lf 141302345474257)) (lf 3277089)) (node (node (lf 31339370061833) (lf 8265042148516679974936) (lf 31339370061833) (lf 31339370061833)) (node (lf 4362592305) (lf 8855446074954330406990) (lf 4362592305) (lf 4362592305)) (lf 66528037642281) (lf 3342673)) (node (node (lf 61027123585067) (lf 95665833492524) (lf 61027123585067) (lf 61027123585067)) (node (lf 7969930299079227113608) (lf 765690006005432334) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 62129856946257) (lf 3539327)))) (node (node (node (node (lf 155659) (lf 1116999920173121560) (lf 155659) (lf 155659)) (node (lf 105015105904783) (lf 102262903357484) (lf 105015105904783) (lf 105015105904783)) (node (lf 100949364644900102929432590) (lf 1153014974101405732) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 132507057856689)) (node (node (lf 1712271) (lf 927848737836482614) (lf 1712271) (lf 1712271)) (node (lf 1499191) (lf 8265006131814288850990) (lf 1499191) (lf 1499191)) (node (lf 6510288969) (lf 801737494722134064) (lf 6510288969) (lf 6510288969)) (lf 14020088513050675216444)) (node (node (lf 1368227) (lf 123158389555296) (lf 1368227) (lf 1368227)) (node (lf 67624059232299) (lf 7600959383852160712768) (lf 67624059232299) (lf 67624059232299)) (node (lf 1892515) (lf 1153055660998295662) (lf 1892515) (lf 1892515)) (lf 3211569)) (node (node (lf 6789194545579406164104) (lf 92364077367336) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 1630403) (lf 17180549180) (lf 1630403) (lf 1630403)) (lf 1925227) (lf 3539297))) (node (node (node (lf 1543577607) (lf 107214866432044) (lf 1543577607) (lf 1543577607)) (node (lf 62125695688745) (lf 1117002666804314156) (lf 62125695688745) (lf 62125695688745)) (node (lf 62128917192781) (lf 8781713118765142343716) (lf 62128917192781) (lf 62128917192781)) (lf 16443662515)) (node (node (lf 117108257235091) (lf 107214866989114) (lf 117108257235091) (lf 117108257235091)) (node (lf 101717107859607) (lf 95665967956014) (lf 101717107859607) (lf 101717107859607)) (node (lf 9150593986187708924056) (lf 828760191998033970) (lf 9150593986187708924056) (lf 9150593986187708924056)) (lf 1157561459784024256)) (node (node (lf 88859811084653856798556166) (lf 837753097467297816) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1423205656265465900) (lf 927851479636213832) (lf 1423205656265465900) (lf 1423205656265465900)) (lf 7852564549) (lf 3244349)) (node (node (lf 128654538793122) (lf 7379562412976084877352) (lf 128654538793122) (lf 128654538793122)) (node (lf 98531217785703672605851654) (lf 1153012773199069192) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 68727060930605) (lf 3375473))) (node (node (node (lf 9740061028098481635332) (lf 136350381572140) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 12953460905) (lf 1008922871206674476) (lf 12953460905) (lf 12953460905)) (node (lf 1728659) (lf 855775192826740774) (lf 1728659) (lf 1728659)) (lf 8121147447)) (node (node (lf 12282159239) (lf 1080973872671359048) (lf 12282159239) (lf 12282159239)) (node (lf 66524816023577) (lf 1080959576537169966) (lf 66524816023577) (lf 66524816023577)) (node (lf 8389402717) (lf 1062957271447273532) (lf 8389402717) (lf 8389402717)) (lf 3260681)) (node (node (lf 57727112241189) (lf 7822203197156533583896) (lf 57727112241189) (lf 57727112241189)) (node (lf 106115691372719) (lf 113258154016844) (lf 106115691372719) (lf 106115691372719)) (lf 7449927719) (lf 3408201)) (node (node (lf 34637904994347) (lf 9150666016837537234984) (lf 34637904994347) (lf 34637904994347)) (node (lf 57730333745161) (lf 7674728314962298044424) (lf 57730333745161) (lf 57730333745161)) (lf 69826438094895) (lf 3219847))) (node (node (node (lf 1171471) (lf 927848737299611694) (lf 1171471) (lf 1171471)) (node (lf 16308920467) (lf 7379517380278345973806) (lf 16308920467) (lf 16308920467)) (node (lf 974919) (lf 801734196187250730) (lf 974919) (lf 974919)) (lf 136904835801273)) (node (node (lf 1802388) (lf 954876383787122766) (lf 1802388) (lf 1802388)) (node (lf 12416524441) (lf 8855392018564662329398) (lf 12416524441) (lf 12416524441)) (node (lf 140752589652176) (lf 8560226106682844512324) (lf 140752589652176) (lf 140752589652176)) (lf 3260709)) (node (node (lf 97318121824421) (lf 1008889885857775640) (lf 97318121824421) (lf 97318121824421)) (node (lf 4362543153) (lf 9150593983432754987092) (lf 4362543153) (lf 4362543153)) (lf 108807456308923179341512744) (lf 3473749)) (node (node (lf 61027123585039) (lf 900819985864507436) (lf 61027123585039) (lf 61027123585039)) (node (lf 8560262142083443753096) (lf 6789167512429386874900) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 62129856716849) (lf 878294296514854936)))) (node (node (node (node (lf 1597575) (lf 107213658357800) (lf 1597575) (lf 1597575)) (node (lf 131404458746023) (lf 927847081589604396) (lf 131404458746023) (lf 131404458746023)) (node (lf 1071971074416656526) (lf 801730897652367396) (lf 1071971074416656526) (lf 1071971074416656526)) (lf 141303419314353)) (node (node (lf 1712305) (lf 1080971125167358006) (lf 1712305) (lf 1712305)) (node (lf 31339772698647) (lf 7822320302841473335342) (lf 31339772698647) (lf 31339772698647)) (node (lf 5973286937) (lf 1062946276330930224) (lf 5973286937) (lf 5973286937)) (lf 14093884496544365527102)) (node (node (lf 10773348923201055662114) (lf 131952335093872) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 138001528610987) (lf 1008911876090331200) (lf 138001528610987) (lf 138001528610987)) (lf 1990851) (lf 3162419)) (node (node (lf 1400875) (lf 1080956277062205480) (lf 1400875) (lf 1400875)) (node (lf 55531042086981) (lf 6272559592575707807752) (lf 55531042086981) (lf 55531042086981)) (lf 16040960235) (lf 3309923))) (node (node (node (lf 9597689991) (lf 109964249595948) (lf 9597689991) (lf 9597689991)) (node (lf 62126769446957) (lf 116553870311468) (lf 62126769446957) (lf 62126769446957)) (node (lf 132505178595529) (lf 7010528451209908797478) (lf 132505178595529) (lf 132505178595529)) (lf 68727597867109)) (node (node (lf 14295441557) (lf 954870336271843392) (lf 14295441557) (lf 14295441557)) (node (lf 135802505322675) (lf 927837189072076846) (lf 135802505322675) (lf 135802505322675)) (node (lf 680011) (lf 8707718984583891894322) (lf 680011) (lf 680011)) (lf 3252619)) (node (node (lf 96218610196615) (lf 927825091356885016) (lf 96218610196615) (lf 96218610196615)) (node (lf 69823350956091) (lf 109959619117128) (lf 69823350956091) (lf 69823350956091)) (lf 16443580645) (lf 3375425)) (node (node (lf 33538393350187) (lf 900812289551695912) (lf 33538393350187) (lf 33538393350187)) (node (lf 15503843527) (lf 1153014972222357512) (lf 15503843527) (lf 15503843527)) (lf 110016382146554406048989228) (lf 3359091))) (node (node (node (lf 10268778631) (lf 10939777068) (lf 10268778631) (lf 10268778631)) (node (lf 1080969475564880040) (lf 116556688949292) (lf 1080969475564880040) (lf 1080969475564880040)) (node (lf 102762089264516544363790356) (lf 8707718977986822127654) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 2039929)) (node (node (lf 1677893641) (lf 109964250038344) (lf 1677893641) (lf 1677893641)) (node (lf 11511308769138242404376) (lf 8264979114614571089974) (lf 11511308769138242404376) (lf 11511308769138242404376)) (node (lf 15101305045) (lf 1071971067906097212) (lf 15101305045) (lf 15101305045)) (lf 3244303)) (node (node (lf 57728185999399) (lf 783709906368053272) (lf 57728185999399) (lf 57728185999399)) (node (lf 12819325103) (lf 116556554731596) (lf 12819325103) (lf 12819325103)) (lf 15638257863) (lf 3391821)) (node (node (lf 26941189316623) (lf 864786790262095916) (lf 26941189316623) (lf 26941189316623)) (node (lf 99135754527527676485861384) (lf 8781587002582412951560) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (lf 1080995317913796814) (lf 3441021))) (node (node (node (lf 1216014783430647814) (lf 1008913530592428078) (lf 1216014783430647814) (lf 1216014783430647814)) (node (lf 16443187379) (lf 8264961095818015064110) (lf 16443187379) (lf 16443187379)) (node (lf 2023641) (lf 8781478934883053535274) (lf 2023641) (lf 2023641)) (lf 9187586568371679461560)) (node (node (lf 1556622) (lf 1117005970372755534) (lf 1556622) (lf 1556622)) (node (lf 136902151184553) (lf 1008906380545622070) (lf 136902151184553) (lf 136902151184553)) (node (lf 876647) (lf 1153055658179723332) (lf 876647) (lf 876647)) (lf 3211559)) (node (node (lf 101716705222823) (lf 8855364980474223640600) (lf 101716705222823) (lf 101716705222823)) (node (lf 141300197744817) (lf 1080987064193646688) (lf 141300197744817) (lf 141300197744817)) (lf 136904835915945) (lf 3408215)) (node (node (lf 97318524510375) (lf 1008906378532012076) (lf 97318524510375) (lf 97318524510375)) (node (lf 59928551710789) (lf 140747420958740) (lf 59928551710789) (lf 59928551710789)) (lf 62129454063665) (lf 878297595049787416)))) (node (node (node (node (lf 1409359877) (lf 927833893154439208) (lf 1409359877) (lf 1409359877)) (node (lf 8781442908838841073806) (lf 1116998268757737516) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 44535523156041) (lf 936838887815741476) (lf 44535523156041) (lf 44535523156041)) (lf 8892402629997261095088)) (node (node (lf 10134659219) (lf 878307492936286266) (lf 10134659219) (lf 10134659219)) (node (lf 93696104730989123407855654) (lf 900815591307804718) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 16711885013) (lf 8560226095687728234544) (lf 16711885013) (lf 16711885013)) (lf 141303956250817)) (node (node (lf 15369314469) (lf 136352529105016) (lf 15369314469) (lf 15369314469)) (node (lf 137451504287914) (lf 8265069192104676802624) (lf 137451504287914) (lf 137451504287914)) (lf 1876069) (lf 3359031)) (node (node (lf 90067113590792198824411146) (lf 6862972514117985091624) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 97926681115943859833552900) (lf 6272631650169745866760) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 16846282987) (lf 3260777))) (node (node (node (lf 10134610055) (lf 113262784528428) (lf 10134610055) (lf 10134610055)) (node (lf 11216124835161333678120) (lf 8322121772) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 132506252353737) (lf 792724797909237798) (lf 132506252353737) (lf 132506252353737)) (lf 13724936101522781798484)) (node (node (lf 10268893331) (lf 1080971125838446656) (lf 10268893331) (lf 10268893331)) (node (lf 1515577) (lf 9150539919346505515054) (lf 1515577) (lf 1515577)) (node (lf 1810643) (lf 9002893914660080746552) (lf 1810643) (lf 1810643)) (lf 3326211)) (node (node (lf 8486322024707362447522) (lf 1116976278525018136) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 34638576148527) (lf 8855446071655795523656) (lf 34638576148527) (lf 34638576148527)) (lf 15906676933) (lf 3547567)) (node (node (lf 59927477723179) (lf 954855485617045544) (lf 59927477723179) (lf 59927477723179)) (node (lf 57729259987013) (lf 7674674271766769500168) (lf 57729259987013) (lf 57729259987013)) (lf 16108069098) (lf 3252619))) (node (node (node (lf 110512261111943) (lf 837765199141748782) (lf 110512261111943) (lf 110512261111943)) (node (lf 11289668611578869858322) (lf 123153758814252) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 134704470204565) (lf 7674728331454972461094) (lf 134704470204565) (lf 134704470204565)) (lf 13872496543863466033208)) (node (node (lf 84628054252196339615170568) (lf 116553870311491) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 12416639145) (lf 8265042165009354391606) (lf 12416639145) (lf 12416639145)) (node (lf 778319) (lf 140753058463804) (lf 778319) (lf 778319)) (lf 3293461)) (node (node (lf 57727649128485) (lf 8855274908481676066840) (lf 57727649128485) (lf 57727649128485)) (node (lf 35738356260921) (lf 123153624596556) (lf 35738356260921) (lf 35738356260921)) (lf 15503777959) (lf 3359055)) (node (node (lf 34637770743847) (lf 954858784151683116) (lf 34637770743847) (lf 34637770743847)) (node (lf 128107668906181) (lf 6272631653468280750094) (lf 128107668906181) (lf 128107668906181)) (lf 1080995317645164718) (lf 3408255))) (node (node (node (lf 13892706439) (lf 1116999921649516590) (lf 13892706439) (lf 13892706439)) (node (lf 12416491669) (lf 819750798149206062) (lf 12416491669) (lf 12416491669)) (node (lf 1630359) (lf 1062942977796046890) (lf 1630359) (lf 1630359)) (lf 8523849851)) (node (node (lf 19328139288) (lf 1080980469741125716) (lf 19328139288) (lf 19328139288)) (node (lf 1531963) (lf 100064014860342) (lf 1531963) (lf 1531963)) (node (lf 1892581) (lf 9003074071839315427408) (lf 1892581) (lf 1892581)) (lf 3326247)) (node (node (lf 101716705222821) (lf 1080947481775046680) (lf 101716705222821) (lf 101716705222821)) (node (lf 140750441922744) (lf 950373879711924232) (lf 140750441922744) (lf 140750441922744)) (lf 136905372803241) (lf 3391835)) (node (node (lf 105015240155303) (lf 100064014286892) (lf 105015240155303) (lf 105015240155303)) (node (lf 12249124497688531386436) (lf 747687702123823140) (lf 12249124497688531386436) (lf 12249124497688531386436)) (lf 141303419363565) (lf 900827138058944536))))) (node (node (node (node (node (lf 90119) (lf 1008913529116033048) (lf 90119) (lf 90119)) (node (lf 105015105904807) (lf 1008908577555300396) (lf 105015105904807) (lf 105015105904807)) (node (lf 100949364644900102929465414) (lf 8560054952304818077732) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 141303419363505)) (node (node (lf 13892968591) (lf 878304194132918326) (lf 13892968591) (lf 13892968591)) (node (lf 134152768077972) (lf 9150422825756193669166) (lf 134152768077972) (lf 134152768077972)) (node (lf 5973385289) (lf 8707908131370195288106) (lf 5973385289) (lf 5973385289)) (lf 138004951548090)) (node (node (lf 352291) (lf 1080987066810892384) (lf 352291) (lf 352291)) (node (lf 33539064487963) (lf 8855446063959214129210) (lf 33539064487963) (lf 33539064487963)) (node (lf 1925351) (lf 1153051262549065832) (lf 1925351) (lf 1925351)) (lf 3457325)) (node (node (lf 101716705222793) (lf 837761893560320040) (lf 101716705222793) (lf 101716705222793)) (node (lf 565315) (lf 129749620514876) (lf 565315) (lf 565315)) (lf 9150634525732254580904) (lf 3473761))) (node (node (node (lf 4630814725) (lf 107214061027372) (lf 4630814725) (lf 4630814725)) (node (lf 35737416622125) (lf 954873077803057196) (lf 35737416622125) (lf 35737416622125)) (node (lf 62128917192783) (lf 7674728330355460833316) (lf 62128917192783) (lf 62128917192783)) (lf 8255348851)) (node (node (lf 1243039678052057092) (lf 1080971125435793466) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 101717107957927) (lf 1080959575597350958) (lf 101717107957927) (lf 101717107957927)) (node (lf 16711885001) (lf 8781713125362212110384) (lf 16711885001) (lf 16711885001)) (lf 141303889002688)) (node (node (lf 56628540153895) (lf 8855193843688383250456) (lf 56628540153895) (lf 56628540153895)) (node (lf 1423172670715281452) (lf 1008911878103760960) (lf 1423172670715281452) (lf 1423172670715281452)) (lf 7852630117) (lf 3277113)) (node (node (lf 129205167055019) (lf 783718702461075496) (lf 129205167055019) (lf 129205167055019)) (node (lf 1630279) (lf 747672308961034248) (lf 1630279) (lf 1630279)) (lf 9224444023324234301610) (lf 3244397))) (node (node (node (lf 7305658333200028598407) (lf 131952334995500) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 12953460911) (lf 1117005965339246636) (lf 12953460911) (lf 12953460911)) (node (lf 942163) (lf 7010591501604692099110) (lf 942163) (lf 942163)) (lf 1117027414004498644)) (node (node (lf 12282159251) (lf 927851487487967304) (lf 12282159251) (lf 12282159251)) (node (lf 66524279136297) (lf 1008901982499110958) (lf 66524279136297) (lf 66524279136297)) (node (lf 1810525) (lf 1153055657374416952) (lf 1810525) (lf 1810525)) (lf 3178761)) (node (node (lf 26940786663461) (lf 7084333434206809341976) (lf 26940786663461) (lf 26940786663461)) (node (lf 106115691405495) (lf 954876376337989708) (lf 106115691405495) (lf 106115691405495)) (lf 1892455) (lf 3342661)) (node (node (lf 11068532865974057410596) (lf 8855392010868080934952) (lf 11068532865974057410596) (lf 11068532865974057410596)) (node (lf 57730333745221) (lf 1062924286098374664) (lf 57730333745221) (lf 57730333745221)) (lf 69826572574767) (lf 3473785))) (node (node (node (lf 900812294652502150) (lf 95668450983982) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 12282388627) (lf 136347898544172) (lf 12282388627) (lf 12282388627)) (node (lf 729159) (lf 792726996932493354) (lf 729159) (lf 729159)) (lf 141303956185305)) (node (node (lf 972878684850667656) (lf 13087244364) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 12953526441) (lf 100064014467126) (lf 12953526441) (lf 12953526441)) (node (lf 141302345441489) (lf 140753863868476) (lf 141302345441489) (lf 141302345441489)) (lf 3178789)) (node (node (lf 57728186064937) (lf 8855337958876459368472) (lf 57728186064937) (lf 57728186064937)) (node (lf 35738222010417) (lf 1080977168588996686) (lf 35738222010417) (lf 35738222010417)) (lf 62129453998121) (lf 3375445)) (node (node (lf 61026049810447) (lf 95665967710252) (lf 61026049810447) (lf 61026049810447)) (node (lf 8560226109437932765320) (lf 8707628892800135020558) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 62129856946225) (lf 107214061027363)))) (node (node (node (node (lf 548875) (lf 107212585271320) (lf 548875) (lf 548875)) (node (lf 131404458746027) (lf 102263037575212) (lf 131404458746027) (lf 131404458746027)) (node (lf 100949364644899552838074382) (lf 792723698397610020) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (lf 141303419347153)) (node (node (lf 14026924169) (lf 954870335600754742) (lf 14026924169) (lf 14026924169)) (node (lf 34638441930803) (lf 8855301942174068244526) (lf 34638441930803) (lf 34638441930803)) (node (lf 8120967257) (lf 8707691961886615994416) (lf 8120967257) (lf 8120967257)) (lf 14020088513050138345532)) (node (node (lf 1400995) (lf 123156242088032) (lf 1400995) (lf 1400995)) (node (lf 34638576115755) (lf 8265042170506912530496) (lf 34638576115755) (lf 34638576115755)) (lf 1990891) (lf 3244337)) (node (node (lf 8560081976655523119240) (lf 927833887449907240) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 1663171) (lf 17181597756) (lf 1663171) (lf 1663171)) (lf 7449976939) (lf 3162467))) (node (node (node (lf 2617319431) (lf 105564055535660) (lf 2617319431) (lf 2617319431)) (node (lf 62126769446959) (lf 109959484866604) (lf 62126769446959) (lf 62126769446959)) (node (lf 62128917192777) (lf 1153051257985663012) (lf 62128917192777) (lf 62128917192777)) (lf 16577880243)) (node (node (lf 1220755) (lf 900827140743299136) (lf 1220755) (lf 1220755)) (node (lf 135802102669479) (lf 8265069182209072152622) (lf 135802102669479) (lf 135802102669479)) (node (lf 761931) (lf 7674674294856513683506) (lf 761931) (lf 761931)) (lf 3162371)) (node (node (lf 88859811120682653817520134) (lf 864774695634173976) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1564735) (lf 954873077803089992) (lf 1564735) (lf 1564735)) (lf 7852564517) (lf 3211583)) (node (node (lf 128655344099490) (lf 864783492532666408) (lf 128655344099490) (lf 128655344099490)) (node (lf 13893181639) (lf 6789167505832317108232) (lf 13893181639) (lf 13893181639)) (lf 62129722466349) (lf 3457393))) (node (node (node (lf 9740205152082650513412) (lf 136352529055788) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 132504104607913) (lf 1080980466318344236) (lf 132504104607913) (lf 132504104607913)) (node (lf 1744981) (lf 1062940778772791334) (lf 1744981) (lf 1744981)) (lf 8523800631)) (node (node (lf 1253401) (lf 1080973874818842696) (lf 1253401) (lf 1253401)) (node (lf 66524279021593) (lf 1116988373421981742) (lf 66524279021593) (lf 66524279021593)) (node (lf 6241820749) (lf 140750642249788) (lf 6241820749) (lf 6241820749)) (lf 3293449)) (node (node (lf 31339370061863) (lf 8264925054926368129048) (lf 31339370061863) (lf 31339370061863)) (node (lf 12953575607) (lf 1008922871206674508) (lf 12953575607) (lf 12953575607)) (lf 7986798631) (lf 3424585)) (node (node (lf 26941189349391) (lf 1080956277868068904) (lf 26941189349391) (lf 26941189349391)) (node (lf 99135754527527676485877828) (lf 8781532959386884407304) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (lf 110621361574202983892762670) (lf 3375485))) (node (node (node (lf 1215997189164187654) (lf 954858789453594670) (lf 1215997189164187654) (lf 1215997189164187654)) (node (lf 8929061901273685835922) (lf 819750794793762862) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 974871) (lf 8707664936990316838954) (lf 974871) (lf 974871)) (lf 9445854497302812360920)) (node (node (lf 12819030159) (lf 1008919579315667022) (lf 12819030159) (lf 12819030159)) (node (lf 16711622825) (lf 954863185017077814) (lf 16711622825) (lf 16711622825)) (node (lf 140752589619408) (lf 1153049061109858372) (lf 140752589619408) (lf 140752589619408)) (lf 3309861)) (node (node (lf 101716168335525) (lf 1080947480969445400) (lf 101716168335525) (lf 101716168335525)) (node (lf 11806208975238779568176) (lf 1008922873220038740) (lf 11806208975238779568176) (lf 11806208975238779568176)) (lf 108807751456828358694338600) (lf 3490133)) (node (node (lf 91277957943850287122169894) (lf 100060658843692) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 5302231115) (lf 828743699323617300) (lf 5302231115) (lf 5302231115)) (lf 62129722695761) (lf 89620398571544)))) (node (node (node (node (lf 1335443) (lf 783718705078321192) (lf 1335443) (lf 1335443)) (node (lf 131403384938639) (lf 954868679756480556) (lf 131403384938639) (lf 131403384938639)) (node (lf 1071971074416623758) (lf 1153019372147982372) (lf 1071971074416623758) (lf 1071971074416623758)) (lf 141303419117745)) (node (node (lf 114361021612168) (lf 1116999922186387510) (lf 114361021612168) (lf 114361021612168)) (node (lf 65424767508519) (lf 8265042160611307880494) (lf 65424767508519) (lf 65424767508519)) (node (lf 8120901657) (lf 1071953475719888944) (lf 8120901657) (lf 8120901657)) (lf 14093884494345342271550)) (node (node (lf 88255274378863047984037892) (lf 131954482577520) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 104466155454634) (lf 1080969471202000960) (lf 104466155454634) (lf 104466155454634)) (lf 1990819) (lf 3195187)) (node (node (lf 32438747504683) (lf 1116985074618040360) (lf 32438747504683) (lf 32438747504683)) (node (lf 46734412128261) (lf 666607515668217864) (lf 46734412128261) (lf 46734412128261)) (lf 16846266603) (lf 3178857))) (node (node (node (lf 10134560903) (lf 10939367468) (lf 10134560903) (lf 10134560903)) (node (lf 11215908654132681343016) (lf 123151745384492) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 14027448521) (lf 8781415882289246978086) (lf 14027448521) (lf 14027448521)) (lf 68727597867093)) (node (node (lf 1745045) (lf 1008911880586788928) (lf 1745045) (lf 1745045)) (node (lf 135801968418983) (lf 927837189206294574) (lf 135801968418983) (lf 135801968418983)) (node (lf 1007699) (lf 1062950674377441336) (lf 1007699) (lf 1007699)) (lf 3285391)) (node (node (lf 127005338443943) (lf 954846689523761176) (lf 127005338443943) (lf 127005338443943)) (node (lf 35738356211759) (lf 8265069196502723313736) (lf 35738356211759) (lf 35738356211759)) (lf 15638241477) (lf 3408193)) (node (node (lf 59926672416811) (lf 7600959370658021179432) (lf 59926672416811) (lf 59926672416811)) (node (lf 8486430125394151096454) (lf 7674638242969750470664) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 131957302051044) (lf 3178869))) (node (node (node (lf 11342520455) (lf 13087260716) (lf 11342520455) (lf 11342520455)) (node (lf 1466419) (lf 1080987063388209196) (lf 1466419) (lf 1466419)) (node (lf 102762974726248130400632852) (lf 8781505954281794551846) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 66528440393833)) (node (node (lf 3825410069) (lf 113262784528460) (lf 3825410069) (lf 3825410069)) (node (lf 11511308765289750265880) (lf 8855274924974350483510) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 1843421) (lf 140751447654460) (lf 1843421) (lf 1843421)) (lf 3293455)) (node (node (lf 57727112241161) (lf 783709906502271000) (lf 57727112241161) (lf 57727112241161)) (node (lf 12819292335) (lf 116556688949324) (lf 12819292335) (lf 12819292335)) (lf 15638257831) (lf 3440973)) (node (node (lf 61026184060967) (lf 900815587817930796) (lf 61026184060967) (lf 61026184060967)) (node (lf 128106595147973) (lf 9002947931467330224136) (lf 128106595147973) (lf 128106595147973)) (lf 1080995317913796782) (lf 3506557))) (node (node (node (lf 9961593105863866925062) (lf 1080959579020197934) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 12013838485) (lf 8855256906177794457646) (lf 12013838485) (lf 12013838485)) (node (lf 1777815) (lf 1153022671085568042) (lf 1777815) (lf 1777815)) (lf 9445854497302006923448)) (node (node (lf 12751913102) (lf 113262784905294) (lf 12751913102) (lf 12751913102)) (node (lf 136902151184537) (lf 9150666024534118629430) (lf 136902151184537) (lf 136902151184537)) (node (lf 942183) (lf 8707908152260916215888) (lf 942183) (lf 942183)) (lf 3227943)) (node (node (lf 128104984289447) (lf 8265096191712208519192) (lf 128104984289447) (lf 128104984289447)) (node (lf 141300197695665) (lf 1080987064327864416) (lf 141300197695665) (lf 141300197695665)) (lf 128108608430249) (lf 3424599)) (node (node (lf 105015240155307) (lf 1080963973643681836) (lf 105015240155307) (lf 105015240155307)) (node (lf 59928820162629) (lf 7674728321559367811092) (lf 59928820162629) (lf 59928820162629)) (lf 13577312605488510992464) (lf 878301993096364056)))) (node (node (node (node (lf 2483101701) (lf 927848736896958504) (lf 2483101701) (lf 2483101701)) (node (lf 8781505959783715618958) (lf 105561438289964) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 53331750412365) (lf 1044925280483246116) (lf 53331750412365) (lf 53331750412365)) (lf 9445818464107209818288)) (node (node (lf 12013707411) (lf 900827140340645946) (lf 12013707411) (lf 12013707411)) (node (lf 93696104730989123407855638) (lf 900815591442022446) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 14564368537) (lf 8707800048277673082928) (lf 14564368537) (lf 14564368537)) (lf 141303956119745)) (node (node (lf 125355601207458) (lf 13087260796) (lf 125355601207458) (lf 125355601207458)) (node (lf 35738222026797) (lf 8855365002464456196160) (lf 35738222026797) (lf 35738222026797)) (lf 7315726437) (lf 3424567)) (node (node (lf 90068884532267570048622626) (lf 7084333443002902364200) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 116561655931074) (lf 738665109706276872) (lf 116561655931074) (lf 116561655931074)) (lf 16040943819) (lf 3309929))) (node (node (node (lf 11208351879) (lf 116559171977260) (lf 11208351879) (lf 11208351879)) (node (lf 11216124835161333661736) (lf 8456339500) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 15101206729) (lf 7010555472807673069606) (lf 15101206729) (lf 15101206729)) (lf 13724936103172250566740)) (node (node (lf 1253527) (lf 1116999922857476160) (lf 1253527) (lf 1253527)) (node (lf 35737953558569) (lf 954858786836348974) (lf 35737953558569) (lf 35737953558569)) (node (lf 1810635) (lf 1153035866164822072) (lf 1810635) (lf 1810635)) (lf 3416479)) (node (node (lf 8486285992611741450374) (lf 83571205570584) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 69823216705591) (lf 9150593976835685220424) (lf 69823216705591) (lf 69823216705591)) (lf 15906676901) (lf 3178821)) (node (node (lf 33538393350181) (lf 1008898681950797864) (lf 33538393350181) (lf 33538393350181)) (node (lf 40136939708425) (lf 8560117987306438590472) (lf 40136939708425) (lf 40136939708425)) (lf 15906717924) (lf 3375481))) (node (node (node (lf 11342651529) (lf 878304193596047406) (lf 11342651529) (lf 11342651529)) (node (lf 11289920815357227327522) (lf 1117024657037197356) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 9003002018649834406084) (lf 8781587019075087368230) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 13872496543862660726840)) (node (node (lf 101715094446217) (lf 116561319460940) (lf 101715094446217) (lf 101715094446217)) (node (lf 12416639129) (lf 8855337975369133785142) (lf 12416639129) (lf 12416639129)) (node (lf 1040479) (lf 1071986461069115452) (lf 1040479) (lf 1040479)) (lf 3424537)) (node (node (lf 31338833158153) (lf 9150422813661565763608) (lf 31338833158153) (lf 31338833158153)) (node (lf 35738356260913) (lf 123153758814284) (lf 35738356260913) (lf 35738356260913)) (lf 1908841) (lf 3440975)) (node (node (lf 25841409253391) (lf 1008901980485435436) (lf 25841409253391) (lf 25841409253391)) (node (lf 128106595131529) (lf 738668408241160206) (lf 128106595131529) (lf 128106595131529)) (lf 1076488969238724782) (lf 3441023))) (node (node (node (lf 1433743) (lf 95668451377198) (lf 1433743) (lf 1433743)) (node (lf 16443187365) (lf 7379535394676855488558) (lf 16443187365) (lf 16443187365)) (node (lf 2023575) (lf 1071950177185005610) (lf 2023575) (lf 2023575)) (lf 8389615675)) (node (node (lf 19328139328) (lf 1080980471888609364) (lf 19328139328) (lf 19328139328)) (node (lf 34638710399027) (lf 8265006138411358617658) (lf 34638710399027) (lf 34638710399027)) (node (lf 1925349) (lf 1153051260938453072) (lf 1925349) (lf 1925349)) (lf 3162411)) (node (node (lf 128104984289445) (lf 1080947481909264408) (lf 128104984289445) (lf 128104984289445)) (node (lf 140750441922736) (lf 936823495659749384) (lf 140750441922736) (lf 140750441922736)) (lf 132506789159081) (lf 3318163)) (node (node (lf 97318524477583) (lf 864793387331960876) (lf 97318524477583) (lf 97318524477583)) (node (lf 12249124504285802504266) (lf 8707610890496253411364) (lf 12249124504285802504266) (lf 12249124504285802504266)) (lf 132507192107217) (lf 107212584878104))))) (node (node (node (node (node (lf 155655) (lf 1080953530968047640) (lf 155655) (lf 155655)) (node (lf 96218744414351) (lf 1080966172666970156) (lf 96218744414351) (lf 96218744414351)) (node (lf 100948774286038799349235726) (lf 8707628904894762926116) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 141303419347177)) (node (node (lf 1171593) (lf 878307492667850806) (lf 1171593) (lf 1171593)) (node (lf 134152365310100) (lf 837765196524503086) (lf 134152365310100) (lf 134152365310100)) (node (lf 8120901717) (lf 8781713122063677227050) (lf 8120901717) (lf 8120901717)) (lf 68727329366077)) (node (node (lf 417827) (lf 1080987068958376032) (lf 417827) (lf 417827)) (node (lf 67624059232307) (lf 1008908579568877626) (lf 67624059232307) (lf 67624059232307)) (node (lf 1990887) (lf 1153052362329145452) (lf 1990887) (lf 1990887)) (lf 3457327)) (node (node (lf 128105521225897) (lf 864783491727196200) (lf 128105521225897) (lf 128105521225897)) (node (lf 581699) (lf 129756532932668) (lf 581699) (lf 581699)) (lf 9150666052579047833768) (lf 3490145))) (node (node (node (lf 1105927) (lf 107214597963820) (lf 1105927) (lf 1105927)) (node (lf 62125695688749) (lf 1008916274136809516) (lf 62125695688749) (lf 62125695688749)) (node (lf 53331750395977) (lf 8707800041680603316260) (lf 53331750395977) (lf 53331750395977)) (lf 7852679219)) (node (node (lf 10268876947) (lf 1116999922454822970) (lf 10268876947) (lf 10268876947)) (node (lf 105015777091751) (lf 1116988373153185838) (lf 105015777091751) (lf 105015777091751)) (node (lf 14564270233) (lf 1153051258790969392) (lf 14564270233) (lf 14564270233)) (lf 141303352131776)) (node (node (lf 88858040197222780681601030) (lf 783709901133545496) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 11658900736126696767532) (lf 1080969472007602240) (lf 11658900736126696767532) (lf 11658900736126696767532)) (lf 7315693637) (lf 3309881)) (node (node (lf 102266259726498) (lf 783718702595293224) (lf 102266259726498) (lf 102266259726498)) (node (lf 5302198343) (lf 7674593206973476683784) (lf 5302198343) (lf 5302198343)) (lf 1941613) (lf 3162479))) (node (node (node (lf 1122313) (lf 131948912074796) (lf 1122313) (lf 1122313)) (node (lf 132504104607919) (lf 113258019799084) (lf 132504104607919) (lf 132504104607919)) (node (lf 1745107) (lf 7674674288259443916838) (lf 1745107) (lf 1745107)) (lf 2023543)) (node (node (lf 1237127) (lf 954873085252239432) (lf 1237127) (lf 1237127)) (node (lf 66524279136281) (lf 9150666020136072118318) (lf 66524279136281) (lf 66524279136281)) (node (lf 6510321749) (lf 1062953972912341052) (lf 6510321749) (lf 6510321749)) (lf 3211529)) (node (node (lf 31338833174565) (lf 783709903146827800) (lf 31338833174565) (lf 31338833174565)) (node (lf 106115691405487) (lf 1008919572671742028) (lf 106115691405487) (lf 106115691405487)) (lf 7449944167) (lf 3293511)) (node (node (lf 1433647) (lf 1008898683830009896) (lf 1433647) (lf 1433647)) (node (lf 57729259970569) (lf 140746615652360) (lf 57729259970569) (lf 57729259970569)) (lf 62129856700463) (lf 3506553))) (node (node (node (lf 2885804043) (lf 107214061273134) (lf 2885804043) (lf 2885804043)) (node (lf 12550824083) (lf 8456732716) (lf 12550824083) (lf 12550824083)) (node (lf 974937) (lf 8707655929791062081578) (lf 974937) (lf 974937)) (lf 141303956185273)) (node (node (lf 972878684850651272) (lf 10939777100) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 12953526425) (lf 8855364996966898057270) (lf 12953526425) (lf 12953526425)) (node (lf 123709823844560) (lf 8781713133058793504830) (lf 123709823844560) (lf 123709823844560)) (lf 3195173)) (node (node (lf 57727649128457) (lf 927825091357147160) (lf 57727649128457) (lf 57727649128457)) (node (lf 4362575929) (lf 1080977168723214414) (lf 4362575929) (lf 4362575929)) (lf 66527500509225) (lf 3391829)) (node (node (lf 61027123585063) (lf 837769590141796396) (lf 61027123585063) (lf 61027123585063)) (node (lf 8560262138234951729288) (lf 1062927584633257998) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 62129856913489) (lf 95668450910254)))) (node (node (node (node (lf 77978150488493595035746308) (lf 107212585287704) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 131403384971407) (lf 900825483422728236) (lf 131403384971407) (lf 131403384971407)) (node (lf 1071971074416656582) (lf 8707655926492527198244) (lf 1071971074416656582) (lf 1071971074416656582)) (lf 141303419347121)) (node (node (lf 1450121) (lf 1008913531129298998) (lf 1450121) (lf 1450121)) (node (lf 31339772796967) (lf 900815588086579246) (lf 31339772796967) (lf 31339772796967)) (node (lf 6510288921) (lf 8781478938181588418608) (lf 6510288921) (lf 6510288921)) (lf 14093884496544902529118)) (node (node (lf 1466531) (lf 123158389571680) (lf 1466531) (lf 1466531)) (node (lf 32439015923739) (lf 8855337980866691924032) (lf 32439015923739) (lf 32439015923739)) (lf 1925315) (lf 3309873)) (node (node (lf 8560118009301034123400) (lf 954855485616783400) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 1613893) (lf 17180647484) (lf 1613893) (lf 1613893)) (lf 7315742763) (lf 3228003))) (node (node (node (lf 4764803079) (lf 107215269134380) (lf 4764803079) (lf 4764803079)) (node (lf 35737416605737) (lf 109959619084332) (lf 35737416605737) (lf 35737416605737)) (node (lf 12396716465226540220488) (lf 6494019617145101828134) (lf 12396716465226540220488) (lf 12396716465226540220488)) (lf 2007157)) (node (node (lf 14295408787) (lf 107215269232704) (lf 14295408787) (lf 14295408787)) (node (lf 105015642841255) (lf 8855364992568851546158) (lf 105015642841255) (lf 105015642841255)) (node (lf 1007709) (lf 1062947375842558002) (lf 1007709) (lf 1007709)) (lf 3187075)) (node (node (lf 88859811120685952352403462) (lf 900803493190008856) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 35738356244535) (lf 1008916274136842312) (lf 35738356244535) (lf 35738356244535)) (lf 6778560549) (lf 3244351)) (node (node (lf 1053944579064422562) (lf 8265006128515753967656) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 15503794375) (lf 7231889363602151653384) (lf 15503794375) (lf 15503794375)) (lf 68726792233005) (lf 3482023))) (node (node (node (lf 9740205152083657170950) (lf 10939760684) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 16174686377) (lf 1117009263874179116) (lf 16174686377) (lf 16174686377)) (node (lf 64327135043605) (lf 140748628918310) (lf 64327135043605) (lf 64327135043605)) (lf 16712130743)) (node (node (lf 1677910037) (lf 1117002671837872200) (lf 1677910037) (lf 1677910037)) (node (lf 11511056563710617518104) (lf 1116988373556199470) (lf 11511056563710617518104) (lf 11511056563710617518104)) (node (lf 8389369941) (lf 1044949469739221052) (lf 8389369941) (lf 8389369941)) (lf 3326217)) (node (node (lf 26940786663433) (lf 8855220865286147522584) (lf 26940786663433) (lf 26940786663433)) (node (lf 12953575599) (lf 1080980466318344268) (lf 12953575599) (lf 12953575599)) (lf 16040927463) (lf 3457353)) (node (node (lf 61026184060971) (lf 819750793317302316) (lf 61026184060971) (lf 61026184060971)) (node (lf 99135164195684672269221896) (lf 8560226073697495678984) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (lf 132507192058063) (lf 3391869))) (node (node (node (lf 9961593105863866925062) (lf 954870335063883822) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 12416606373) (lf 7600878309163263246382) (lf 12416606373) (lf 12416606373)) (node (lf 103367511432038938879508502) (lf 8781451913285289263146) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 9445854497302812360888)) (node (node (lf 1228942) (lf 1080977171206242382) (lf 1228942) (lf 1228942)) (node (lf 16711622809) (lf 8855446061760190873654) (lf 16711622809) (lf 16711622809)) (node (lf 843877) (lf 8781713136357328388164) (lf 843877) (lf 843877)) (lf 3326245)) (node (node (lf 92919941079177) (lf 83571205832728) (lf 92919941079177) (lf 92919941079177)) (node (lf 106115691389105) (lf 1080980467123880020) (lf 106115691389105) (lf 106115691389105)) (lf 108807751488355205487591464) (lf 3539285)) (node (node (lf 91277957943850287122137102) (lf 927841584031383596) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 7181279307) (lf 8707691946493453205524) (lf 7181279307) (lf 7181279307)) (lf 62129722695729) (lf 107212584615960)))) (node (node (node (node (lf 1597587) (lf 878297596123529256) (lf 1597587) (lf 1597587)) (node (lf 131404458745999) (lf 1008911876090232876) (lf 131404458745999) (lf 131404458745999)) (node (lf 1071970524325265550) (lf 7231952429390097743908) (lf 1071970524325265550) (lf 1071970524325265550)) (lf 9445818464107210014928)) (node (node (lf 1204243) (lf 107214598537270) (lf 1204243) (lf 1204243)) (node (lf 34638307680295) (lf 8855337970971087274030) (lf 34638307680295) (lf 34638307680295)) (node (lf 15101272277) (lf 140749300006960) (lf 15101272277) (lf 15101272277)) (lf 115457101795695841518534718)) (node (node (lf 10773348921001831055364) (lf 131954482593904) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 137451705688242) (lf 105561438388288) (lf 137451705688242) (lf 137451705688242)) (lf 1597603) (lf 3227955)) (node (node (lf 32438613270539) (lf 92367298592808) (lf 32438613270539) (lf 32438613270539)) (node (lf 97926681079912863791333380) (lf 7674512142180183867400) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 15906726091) (lf 3211625))) (node (node (node (lf 11208302727) (lf 13086851116) (lf 11208302727) (lf 11208302727)) (node (lf 91882494649641645491191848) (lf 131948912148524) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 15101206735) (lf 6567833615037838524454) (lf 15101206735) (lf 15101206735)) (lf 13724936103172250681444)) (node (node (lf 1237015) (lf 1008913531800387648) (lf 1237015) (lf 1237015)) (node (lf 9076653869361651925142) (lf 8265096203806836424750) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1007691) (lf 140749836877880) (lf 1007691) (lf 1007691)) (lf 3293443)) (node (node (lf 100616656707719) (lf 1008889885857513496) (lf 100616656707719) (lf 100616656707719)) (node (lf 69823350956087) (lf 8855365006862502707272) (lf 69823350956087) (lf 69823350956087)) (lf 15638241445) (lf 3473729)) (node (node (lf 33538124898341) (lf 8265042157312772997160) (lf 33538124898341) (lf 33538124898341)) (node (lf 1646665) (lf 7674647250169005228040) (lf 1646665) (lf 1646665)) (lf 131957302051044) (lf 3195253))) (node (node (node (lf 13490004103) (lf 819750800632234030) (lf 13490004103) (lf 13490004103)) (node (lf 32439284424723) (lf 1117015860944044076) (lf 32439284424723) (lf 32439284424723)) (node (lf 119311307415701) (lf 9002866883166711824422) (lf 119311307415701) (lf 119311307415701)) (lf 66528306077753)) (node (node (lf 31337759285257) (lf 116553870311459) (lf 31337759285257) (lf 31337759285257)) (node (lf 11511308769138242289688) (lf 8265006136212335362102) (lf 11511308769138242289688) (lf 11511308769138242289688)) (node (lf 1810645) (lf 1062977062656868412) (lf 1810645) (lf 1810645)) (lf 3195157)) (node (node (lf 31339370061861) (lf 8264961083723387158552) (lf 31339370061861) (lf 31339370061861)) (node (lf 864796144299327662) (lf 1080987063388209228) (lf 864796144299327662) (lf 864796144299327662)) (lf 16040911015) (lf 3457357)) (node (node (lf 61027123601455) (lf 95662612267052) (lf 61027123601455) (lf 61027123601455)) (node (lf 128106595147913) (lf 1153035862943596552) (lf 128106595147913) (lf 128106595147913)) (lf 8855513644349823500462) (lf 3359103))) (node (node (node (lf 1171591) (lf 1080971124630487086) (lf 1171591) (lf 1171591)) (node (lf 16443138213) (lf 9150404811357684154414) (lf 16443138213) (lf 16443138213)) (node (lf 1728663) (lf 936842186350624810) (lf 1728663) (lf 1728663)) (lf 9445854496202495295672)) (node (node (lf 12751913102) (lf 113262784921678) (lf 12751913102) (lf 12751913102)) (node (lf 136901614182553) (lf 1080963974449463350) (lf 136901614182553) (lf 136901614182553)) (node (lf 942187) (lf 8781695128555888640080) (lf 942187) (lf 942187)) (lf 3260711)) (node (node (lf 128105521160359) (lf 8855392002071987912728) (lf 128105521160359) (lf 128105521160359)) (node (lf 106115624272048) (lf 131949852065904) (lf 106115624272048) (lf 106115624272048)) (lf 132506789388457) (lf 3490135)) (node (node (lf 97318524510351) (lf 1116992771199516716) (lf 97318524510351) (lf 97318524510351)) (node (lf 100344827939109294114947140) (lf 1153051256911921172) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 13577312605488510795824) (lf 878304192119652376)))) (node (node (node (node (lf 4630585349) (lf 1008913530189774888) (lf 4630585349) (lf 4630585349)) (node (lf 8781505959233624260750) (lf 105561572507692) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 62127843434573) (lf 1062939679261163556) (lf 62127843434573) (lf 62127843434573)) (lf 9445818464106941382832)) (node (node (lf 945853788350218387) (lf 107214866579514) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 93696104730989123407757334) (lf 927837185985052718) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 15101272265) (lf 8781587024572645507120) (lf 15101272265) (lf 15101272265)) (lf 141303419248833)) (node (node (lf 1368103) (lf 756688303235072024) (lf 1368103) (lf 1368103)) (node (lf 68723839311931) (lf 8265096213702441074752) (lf 68723839311931) (lf 68723839311931)) (lf 7852597349) (lf 3522871)) (node (node (lf 90068884478223274941366282) (lf 7379481348182792060968) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 125357748953282) (lf 7674584199774221926408) (lf 125357748953282) (lf 125357748953282)) (lf 16040943787) (lf 3342697))) (node (node (node (lf 13355835527) (lf 116561319460908) (lf 13355835527) (lf 13355835527)) (node (lf 106114751783081) (lf 954876376337989676) (lf 106114751783081) (lf 106114751783081)) (node (lf 16174948553) (lf 7674638259462424887334) (lf 16174948553) (lf 16174948553)) (lf 136905641205973)) (node (node (lf 10268893319) (lf 107215269625920) (lf 10268893319) (lf 10268893319)) (node (lf 35737953558553) (lf 954858786970566702) (lf 35737953558553) (lf 35737953558553)) (node (lf 2056413) (lf 1153049060304551992) (lf 2056413) (lf 2056413)) (lf 3449251)) (node (node (lf 8486322021408760414342) (lf 83571339788312) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 69823216705583) (lf 1008916276150272072) (lf 69823216705583) (lf 69823216705583)) (lf 16443547845) (lf 3195205)) (node (node (lf 59926672416805) (lf 1080956277062467624) (lf 59926672416805) (lf 59926672416805)) (node (lf 57729259986953) (lf 8707691939896383438856) (lf 57729259986953) (lf 57729259986953)) (lf 16108069092) (lf 3408249))) (node (node (node (lf 13490135177) (lf 878307492130979886) (lf 13490135177) (lf 13490135177)) (node (lf 11289920813158002606098) (lf 131949717749804) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 8117540287063797563540) (lf 1153035864956862502) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 13872496542763149099064)) (node (node (lf 828746454143238280) (lf 123158389325900) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 16711622839) (lf 954863182198439990) (lf 16711622839) (lf 16711622839)) (node (lf 1843297) (lf 1099008059235991612) (lf 1843297) (lf 1843297)) (lf 3522841)) (node (node (lf 57728185999397) (lf 864774696439644184) (lf 57728185999397) (lf 57728185999397)) (node (lf 4362592317) (lf 8456732748) (lf 4362592317) (lf 4362592317)) (lf 66527500755017) (lf 3457359)) (node (node (lf 61026049810471) (lf 1080959575597105196) (lf 61026049810471) (lf 61026049810471)) (node (lf 128107668906121) (lf 8707601871202370748430) (lf 128107668906121) (lf 128107668906121)) (lf 1974385) (lf 3473791))) (node (node (node (lf 1695887) (lf 107214061666350) (lf 1695887) (lf 1695887)) (node (lf 16443023509) (lf 837765193303277614) (lf 16443023509) (lf 16443023509)) (node (lf 1108004269683425430) (lf 140748897353770) (lf 1108004269683425430) (lf 1108004269683425430)) (lf 8523833403)) (node (node (lf 1335331) (lf 1117009268907638868) (lf 1335331) (lf 1335331)) (node (lf 34638710399019) (lf 8855301948771138011194) (lf 34638710399019) (lf 34638710399019)) (node (lf 1990885) (lf 1153052360450097232) (lf 1990885) (lf 1990885)) (lf 3195179)) (node (node (lf 101716168319113) (lf 1116976278794076184) (lf 101716168319113) (lf 101716168319113)) (node (lf 1153027620231119024) (lf 936849883133509688) (lf 1153027620231119024) (lf 1153027620231119024)) (lf 136904835670185) (lf 3375457)) (node (node (lf 131403519221927) (lf 900822184887795756) (lf 131403519221927) (lf 131403519221927)) (node (lf 12249124504285802504260) (lf 6494019616045590200356) (lf 12249124504285802504260) (lf 12249124504285802504260)) (lf 132507192107185) (lf 927848735823216664))))))
set_option maxRecDepth 524288 in
private def p23382 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2f4432b839b05a62f0a12dcbb70c4e096c31c871307d71f243da42d3972e113c2958bbb06b61a1c31e87b70d621c8c68982d2873714f45e884fb052a2f54003816b1aa22eec084828b027e04ec01e81c703e62e445d88bc300ce06ec1ad868707360c9a14ac00702d60a4e08485410239001e0038bc284b7026412d41e783b6079c5d84007852a2f240038bd507d60bf414943eb87d62ec45d38d5117760a545e48291000e2f542a081030c6e2e5c084811d028605f413b8bcf176e152404c825b0e2a1ac4379812903cf071c0f38d4287d735445dd829517922e9c148800717aa15040818637172e04240ed82ff023a050c0be8277179e2edc2a480990252357412d439b8336358c3944295800e2f5414a8bc317a20e6c5d881bb0b1e2e9c0818637172e35445dd8277176e0264147830304b61c5c3598701078b35340d0439b800e2f542a08ba70c6e35445dd810903ea04740a1817d04ee2f3c5db828f172e2edc04c854902062dec0d581a70a1e167c17d8bd304b61c5435886f302520fac0f4802717220064076809e852b2f0c0038bd50a82042414a8bb1023a050c0038bd50212150413b8bb706062e9c0818d5117760a3c31b8b970132096c38a86b10de604740be8bcf0a9202246a2424d8e261f243904243849a090c1238986849b274c1268980852b16640fa81aa852709dc5db4007974e04240038293179e05f46b342939aa22eec5e181030a92054c149868717a22f5c29e860f0b6e162c2c9859917a62ec40ef80891722019c69e86f30d621bfc0d18321033d0a4e6a88bbb02a6152432b851f0c6e2e5c36d856d076e0e8431e87b50d5e1bc46a88bbb0cae147c31b8b9702a6152436d856d076e0e8431e87b90d6a1d042b4829505260a441dd839b17950eee1c48543073d0e6e31b8b97076e0e846a88bbb02a6147c3178b7d16f22dec1c2838f00460f141dd839b08de1dd435f875d0fba35942e68bd10b5a29422e6c7a70f1a177c2a4851f02062df429e85b90b16164c2cc84f917a62ec45d786251a7a1a442e683ed080d0e86226844f17960e242a183a08db735445dd86570a3e18dc5cb87970d621edc31e86d7889a113c5e586b98712150c1d140a38b3206b2003cba70c6e2e5c6a88bbb0146050c0be8bcf0a3e195c2a48007089a113c5e583890a860e841db856d0f361ad43928726800f2e9c051817d179e15246a88bbb0cae147c0a18637172e1ae45e583890a86001c2b683b7073d001e08187950f2e1abc35886f10dae0fac00080068d73028c0be8bcf0a9235445dd86570a3e050c0818637172e008c35c85df0ad21e543cb86af0d621bc436b83eb000f001c05246b98c6e2e5c011838f070a028c0be8bcf0a9235445dd86570a3e050c08186b90d5e1bc409487270e461ac439f87b707321b6c31e47279abe2eea36dc6db17a21a1c5e146db8a7a16dc2c98599175d1ae61c2851f0e7a1e543da839b0ad21ae431e40a38c6e2e5c6a88bbb1a9e2f2c1c2852b0046113c6b48bcf0cae15240a98d6b0c7a028c37886af0e7a1e541cd85690bbe1ae62d485bb17a1028e5dd81530a92040c5cb812907d6071c00386b90bbe15a43cb86b10dae344c05146b9972e2eec129835905a2344c39380a30d721b6a6b5c1530a92040c3da87b70d5e1ac437887230f2e04a41688569038e0d642ef82529ad304246b3c5370239359626b84629ac71f2437e4d5f9a260b5231bcd511776042431b8bd10a7a04740a1816b02fa09d413f8ba7179e2f0c5db8bd502061524147862717ae183c2db85930b322f4c5d881df060604a412e8d5d8de6356e3e587148c6f35445dd810904ea09fc5e18bb717aa1a1c08386270a4a357408e84fb09fa14dc5e786570c6e1ed435786f10e26356c5d38d5f04ba0bec1818d61835a2ec26afc28b051a04ec0fd8bc89ab7041c0a9828f1ab5357631381071aa22eec0a1816b02fa2e9c5e7828f0cae18dc3da86af0de21c4c6adc3eb1ab3001c12f4d578932355626b84609aa707d40d34d5182f6353c5e58109023a09ec137827d09fa146c29e8b97176e2f545e18bd10132113c08386270d0e18ec3da86af0e26098417d830305fa2ec45e481f50351353e0848543023935360338d4b81122e426a4c27d17a9351e3dd86e89a8b34f45c8478f8d661e3c27c4d4397a635062cf81aa9a7f151c2b445bf89a6125c27345bb8b7613f42df4d3d820a00c40ee812a9a77153c2c04d39805a152409549cd932a159451549c5939a272c31a89c49a6f063c0c585370b0134d62cc81ae9a6706cc18189d08e9f1ebc3a74d31974e2ed40e48bb09a5f127c21e84e6979b01dc0774baf975e077c5e983c117992ebe5d883c1175d162630885878b1213ec2c34d2d888e125c23f4d2b89421a642744d2987b60f5423f4d278b4206aa341c31b0d061a0428c4d1b9a3600621f5c54902590f961f5847107c916761c4845b0a7e0e8a2cdc59d0b36130a692c4a701c9348e3c085718fa21d9a2b7c57109de15ba690c7d10f010fe61f683f88ec3170c3f084050d831b043b04d1f86a60d445394d1d875a10522edc59f035d17662ed85050bb1039e0d585a10b46130a06fc0e708ea037a68dc0c301ed346610a81409a2f1254163865a9a2b179c2f18cd69a272e5c06a8bba9a232f4c5e885e51769343e08281e305fe0672686c1010229) (q (ReplayFast.packedGroup 6 0x50c5da83650612067c0028791024d0c260038bb517760d94034811d174e00246988bb1020a050c37e86ff0d5e1ac439086f3059e049c00284f5176e09d4689406982120474003818f0a6e2e9c2a58bd30a9a151427984ef177600246988bb1020a1b7c5da8b7b051e0a445db827717862f541b2873d06160c243ca801704d614642c9859b17a213143438069033e1bf435ec6af0e520caa034cbc917a600245d886df16fa2de4034806709722e443bd82170d7a27943ed86948f2b00240038d31177604740c7853709de13cc5d3854b17a604241478bb7178609dc5ea873d05f62ed41b2829117920a2c5d881050dbe09b428687950d5e1bf40cf80671722085c423838113a51e560038bbb023a063c29b8ba7051e2edc5e1827717aa0a2c3948795175d1cf60038bb506ca00245d881050dbe067437e86af0e521e541938681023a050c2c9873c975f001c5da83650dbe04740a18109064a0cac17d868704da2f44286873c904f2f4c10b8b908d6b0bec35a44f58012001c6988ba71762041436f811d028613cc27a8549033e2f3c37f870103021ac43598bbb0de61c5c1478d59024d1d063ec87bc8db716445e946818d0e2f4209ac0091762001c5da826f178634cc5db4009800e2ed40048bbb026a0a361b28bc2826b04d45e4828d174e081408e81710dbe001c5da81091aa2069c0d585990b3e2f4c30d8a1913be0d140ec868117210a3609a8bc900122eec36f811d0286001c5da8109051a0a3c5db831104ee2f0c36d8bd5034e06b4106858b0b322f4468885250d0e1d02146c103026a2f240048bbb0dbe04740a18007176a0a340e3820d04162e443d086f10d5e1c2411b85df175e3442146c13517921b7c0038bb50212069c0d5859f17a607544e98345139d04d60048bbb023a050c0038bb50212351435786f1026a2e9c08181d105221ed4094854b1a8504d609a828d0dbe04740038bb5021235444fa8827026235226a8c11d02e22f3c0038bb5021217bc2f48bd117a6166410481aa904f277c09889f4851b04740b88bcf026a046c0048bbb0dbe001c5da828d176e09dc5e18bd50f4e2f442f7868714bd1a06103803d035614140a041359a8a1abc3788d510bbe0cb408e811b00122eec36f8143000e2ed408481ad0356071c3da8237174e1c340b881330262082409a86b3179e186c3cc8681051a2edc13b8bd50a3e1cf2340c8270032146413386809aa300245dd811d0286001c5da85990b3e2f4c30d81d702e22e9c08182910a9604a26a2c6df023a050c0038bb502121c246a285df046e071c6a4c1d71a85351638486df023a050c0038bb5175e35142cf8bd31a22075c11b4d458e521b7c08481ad1a7f0bec1928bc2975f047408d85990b6d1a063408316908f153c30085d484bb040c147825c8f43071c3da8031179234fc09547918de21c4e3e4870904690026389859f00111c4e08e816d174e040c0c08bcf0dbe001c5da8bd30bd209f41378bc317aa2edc28f8627001216645e8861b0d0e211c3d0400980120bec08481ac8013002438947198a7a16da004c0090d6b04740b68ba7020609f413d8bd5172e189c04c8260801304740a1816d174e06045e785490e2a1ac43798baf000e2ed4084800903aa350a004cd49023a05b45d387150d621bcc081814303022f3c2a4812b00122ebc38c86b50f22042428f862709f2162c0d54baf8206071c094812b052e00c45e4820b17211b7e0038bb50dbe2eba69fc54b041a2f4a5d7cbc3000e2ed40e08bd103661e9c5d847b5838e040c1488129024e152c0188bd3041e2e423d3c5990b791cf62db8bd70bbe17ec3038bd3179e195c69f46d7852a08ea08ec109023a1b5c0038bb50dbf14f45e881c117851b0e36186de8daf2f5c1498bd50e7a2eec36b86270e251b5e39e8bbb0dae1c4e1378bb68daf1edc1498bd517862f4434385250f4e2e5c39e8bbb000e2ed408380990dae1abc389826104be0bec18182fd05162ec45e483710d5a14dc2a18bcf179617bc1c287a117a608341ab46d785262f545e187b717a21a1c29287a7172e1ed436b863a8f6f042429e811c8f4316342a385b109f21e843e4878c8f4f1cf413d8bba8f47084c5e446658aaa04fc2c1804100861994330847e8f370e241d14797808611fa3a0c5b1046e1b8c3d1473d800e2ed45e1829317aa042408e85370a7a2f3c5e881650d0e265a393c03d02791b8e3e5870a8db7071c0038bb5021207542ed8bd28d7f15545e746ad8212047231ec7c90de116ce3d085b28c7317ec5eb46378f521b8a2e6c58f03390fae2ef85d4874316542cb84c285a72ec45da8d3103960abc5e442958de21f24384425b8f961bfa003c00702d60a545e481fb0212096c08e4295800e0b4c2e6829484b718dc5cb854117aa001c0b58d4f0a6e0f941d08d5117762f3c32b851b09f618945d882d31796008c1c28109027604f4013803d1722019c12d839b17920abc5db80990c4e003c31c83eb0d59096e1458637172e15045ea800702d6353c29b83e5074235445dd8bcf0cae146c169829517920abc12d462582d604240f9811d09fa06aa169c16b021204140838bb1176e07cc08e84fb09fa04ec13182d28b9b042417d839b176215b60f981a687370bfc5e142d383e606a214ac637000e05ac6a78bcb052a2f546a88bbb0212047429b853d179e) (ReplayFast.packedGroup 6 0x18b45cb8bd5051a11fc010852d023219ac37685850efa0edc69487431796046e1c2844f073101d65da8007173e00340a28ba702860a94087815b179e155409f803d1722004c09d81c702020bec134827104e62e5c5e18bd5004214b403a81bd176204640d286e50dd214643e487bb0a621bf4395836517a101d608081b100ce066c38087bb0dd20462006cbb50236003417d845b038e0d745d880750cee001c5cf85570aaa2f4c5e7852307350d765da811b001a116c0e382a5021e001c5cf8b7b041208145e98bc9178606f41ae85df1a2217a45e78bd70a6205dc332445b85f60a940878007173e01d409c814102ee155c5e78bd30a4617a41cd8bb106222f0c5e481bd03ae0d721cdc007173e04040d881cf026b1644034c069033901d617d8007173e00f45c88bc308b61b9437487c90f761bf4395807517620734033813480eb001c5cf81bd073501a638087bb0dd2044a006c11b054a2ed40878007173e040408e80690b620a340d78bb10d02141c311862b028204ec5ea8027007a05dc2968b91179e019c08986e50f921bf4368878d033e00342c78bd317a218e42eb840100e91a0608782a50b620a3408e826d00222f0c09c814102ee0b942ab8bcf17a617a41ae8357179116c608785050a1a05042c6c01104d901a65da811b054a04740878b7b0d061a040088043008200f4099826d172213fc286862d17860a3423f845b0dca1f2437e858d176208142d88bc90cd601a41ae4683976a046c152811d021e001c5cf81010a0a155c2aa828d17a62f3c2d885e90a462ec40898bc306ba1b945e487c904221bf45c8858d80ce1632340cbb502360a9408e810f027e05dc2d88bb10cef19dc5e1400d8b22151c0064677800e2e7c0d882a5021e116c37287c90dfa16340338b911a320844337cbd3179217362c88d0e8b632f3c5da811b054a04740038b9f041208145e98bc90bd22f0c0de835d88b60d7437386e3046d16360038b9f037a04040cf81350b220bfc3d18bd2823b071c087858d0282004401e826d172214340e6811c8b1b071c2828557035e2f4c0e78bb082372ed40878ba70236071c69881d503a22f4c5e4859f062206ba08dcbb502361f243728bc308b7001c5cf81bd061209cc5ea43eb8a72001c5cf802500422f2c5cb838908b60e8a184c1010a5a044a08dcba7176a043c0038b9f02021bc437e811b04e209cc5cb8bc317aa00840de81110dd21eec3d283eb0b622ec427b82ff17920c245eb858d17a6152c2c884f48b1b0dc431c83570d46085c3338b91179e152469e4309800e2e7c2968bb5037a04045e886870b1e16340cf806717ae2e441b883088b63001c5cf8101176a2f0c0de802102221ba43dd87a50a5a06b42cf85990d0216365e88bd31a2215162c685b087d7001c5cf8101176a06f45cb802102221ba43dd872b174e0bec27b839b1761046e37e86f1000e2e7c080828b02360a8c093854509de13cc2a58bc9000200140188bd31722166c08a819f0dce2ec43e5859f041e1c2c5e1835d07d608da2cdc007173e06f45e144f78dfa1bc40ce819b09e60014095439b85f60c445e4835d06490d9617d8007173e04042e68bb106222f245e1835d0d0e0c9a184c21706ad0a360038b9f03623582130c6e90f761cac1924135820206c40cd411d835e2ec208dc007173e040414582a5174e051409440698bbe160a005c49908fd0026021813e800f00245d880070b1e2f4429e859117a6162c31c85b6800f04740058171179e05b45dd8007176a0c242a38bd317860d9409a826104ee2f2414682af05f601a408d43458cde11cc33b430986122f0a006c19f001a13e2184c11d001605c45e7816d17761b7c0a18007176a0d9409a827717aa147c32b826117920abc034811b05f60a345e985e9046e15a414bc70d0f761e62146c00b055e01a408e816d177605c45e78bd50cae1b7c08482130aae274c4f08141002209b4286862d07d619bc34d89de80d3002c0048bb1000e2ed4084806884c300245d88007176a072c1cd811a826b001c5da811d001605b45dd836500122ec45db83030236072c09a8bc88237047408d8007176a002c0b68bbb06ca05c45e780091762041436f8143033a1bf43578709046e177c2f485ef17a62f4412ec5930b6d04d608e811b001600245d886df000e2ed408481c7039e07345e98b910aae00f40a08135069a27f209ac345105e1a0a034c1cf039a2f4c5c88557007a3462005c06904de2edc00587010d661c5c0348009000e34c412e86b5026909765d3811d028600245d88105000e34c40348181179e152400586ff0d621bcc0948297179234f45c886fd0d5e1c2436f8bb5042e2f4c2f4823880172e9c08e806903022f3c2a48009000e34c45d886df0286002c1818bc2801704140ce819b09ee0014005812b1aba0982034c009000e34c45d38bb1020a1b7c08e8143177601a41468bb7051e04a437986b10dfe1c545e1830304ba13dc0ce428d800e2eec5da828d00d200240038d31174e2ec436f811d02862f0c13b8bd506122f442c786870d7a13d2184c11d000e063c29b83090a9b164c2fc85b886132f4c0038bb5001234c45dd811d06121b7c0a18bb1174e01a42c8871309eb041437886fd02560c2e002819e8613001c1468bb480d32f0c034811d000e2e9c2798bbb001234c45d881050dbe))) (q (ReplayFast.packedGroup 6 0x1f240808069038e084c27b8ba680d300345dd8007173e00445da8bb10362055c08886e50f921bf4034858b0b1e2f4431c828c80d300445da8007173e2ec40d8810f020206840ce80671a620b4c27840118022043c0038b9f00d2354c5d88075037204bc5e840758022043c0348d5317622f0c03a81110dca1f2437e8011014a080c36d8007173e04040e38201033e019c5c840a59a9601d403481110dca1f2437e8011000e2e7c1848ba7055e0c9c125835680d301d40088007173e040417d831117622f0c0db81110dca1f2437e806906562f42034c01106222ec40038b9f178606dc17d807502221b943e486fd020201a46a6819a80eb00440068bbb000e2e7c0a3815f174e07ec5e7406980220c445d8808917220794034859317a501a60e381e503ba2f4c5d385570bfe1752008c10f000e2e7c0348011038e2f0c0e181b717a22ec4010c59903550046008806905f62f240068bbb021e001c5cf8bc3038606dc5e88bb10b3206ac0f98075174e1bd414887bb0e5e0082034c01104c601a41ac801105f602940a18134814b01a41ac801105f6029409acbc304c20442052c2fb001a2eec0878007173e051c0af8ba7179e155409d81f3176204d437e87c90e520d6469f4069979200345dd810f000e2e7c5bd8069014a2f0c1ad89e9130e0b0c14882c502be24b45d38a1b179e12a42aa813f0086010423f866117ad04d60068bbb021e001c5cf8101028e057c5d38bcf0aaa0ca409d8b91038e019c0cd40a584c60042034c01105f62f240878007173e04040a180a5176201a45d381e7059e13da034c143014a2ec400882fb000e2e7c0808175179e148c03481c703fe04d45e94069800e2e7c5e78523014a2ec4008826305f62f240878007173e04040f081410aae2f4c2c881e300d107865e4800d177600f45c881e113a60d6c5e140a580222f240068bbb17860d6c08886e504c61f244f486f100ea274c1a08a1e80232f240068bbb021e00440a18bc306b6029408886e50f921bc40fa89fd05fe0e645d841f58286043c05281110dd21eec395823f17620bfc0fa423f847e025e08781a6802300445e4800d1776043c0038b9f0202025c0a3815f07362e9c5e78bb106522e440f0806717860d6c05282ff1256066c16186ff0f961cb41a143a38c1616ea15ac10f0c5a0ad42c6813e812f2f24087809717622f0c05282ff1309025e08783eb012e2f0a167c7c90dca0442008cbc9021e2f0c05282cf00222ec41f5839b801a2eec087800707462e7a008c10f014a00345dd835b000e2e7c0808b7b05fe26140a3815f174e2f3c2aa832917220784033819b0dfe1f2c396801105160d0a008c985021e279c09f82c50022010c0208a0904da12a4316847e859f0f140878bc3014a00345dd8bc906b603340a1823f02221b9437387c90f961bc437e8723059e0e6c145829117622e9c17f85cd13a22f4c0f084f18aae2e4422dc03d02810f160878bc3014a00345dd8bc906b627f417f8bb1078a050c1f5c1110dca1f24378839a878b00345dd835b021e02944fe82ff1762001c5cf89870747051c2b68ba6814b001c0528b9e873700345dd810f073301d40d341fb821e0abc2aa817503f604ea0edc59103b50c9e0878007173e0404193813b002200f4283855704da2e445e982fb00ce16440f281a286cb2f4c5c8835d8b220794033819e864f0c9c08886e50f921bf4087813d0272155c157866e865307f42aa81750e4d0c9e0068bbb021e001c5cf814302be1afc09e4111800e2e7c0808110861300c40ee8101061204ac27784f302260ca4193430982021bc437987c90f961b9437f811309e20c9a088c113061204442948bd507d62f42193c06703ba067a0fac00d17760d9c19241db83be152c27a411989a6118203ac007173e07cc0fa8ba71792051c3da402186be0d0a006c007173e076c5e8800d03862f0a006c007173e00840ed8bd1000e2e7c1398bd50a5a01d417d810102321ba43dd872b001a2ec41888bc317921a1c1af8326801b1b943e486fd03b62f440038b9f00ea0bec00681010657163c1e243299ac61b92146c5b509f61752138c63d0dc909a61b7817303f6094a010c02104e22e5a0fbc1010231076e006812f8b76183c5eb4097800e2e7c0e1809680eb043c0038b9f178601d4052c1b703862ec404bc0a317a101d60038b9f04e62f542968271172e00845e1800d021e040408c86e50f921bc437e8075012e09b414582a3054a2f245d380a5176206b40d381e70b3e07dc5e98b910a9600c409740a583b60bfc0ce819b09e600140974097800e2e7c080852d0042046437587a90db2043c04b8265014a005c226844f17960a341348bb0851b06b427e83a284d3113c5e58007173e0404296802102321ba43dd872b0f4a09a429a853b179e2f44343832906560a3417f835917a62f24101835684d3113c5e5844d002e0e8a03ac007173e04041398bd50a5a09c45cb802102321ba43dd87a51786003427f850d0a26188c5eb807504d216dc5e84269800e2e7c080852d0042046437587a90f721a1c134428d8bc2151203ac007173e14b42ef86050c1e01d2134c63b089a113c1d18bca834b0ec400c407597a62f443438544801b043c0038b9f02022dec5da800d028605140ad8ba7179e0a942aa813f0022010c020807504da09c413984ff0a1a) (q (ReplayFast.packedGroup 6 0x12442b0865c825308fc4c88203025108fe167823f07e6260a11fc23f059e265c26589990cf61a6c4c984dd0c1e15143eb84a50fb226243bf858b891610b42704545847e0b3c4cb84cb133219ec34d899309ba183c3eb87d90efe151448f848f09c210ac4c545458b1618ea11fc63904062644330891f091e26641f989830c9a162c26e823f0a8a19c423a849b094a17e407780f1131e26244c2807f065a131c33f898d0d2210842cd45458c72080c4c88661123e123c11f858b068a266426e847d0bfe03bc3eb807f0fb226343bf89970996138421284210a8919862c584a90c7702f405880e28c730b3c4c8862d894208da311c43908290b3e4c3881110260b3a307c4dd0c9a1a44347832d0682170c4c0898d0c17021407945ff93321374323864f0bfe260c4c2867f067a1a422ffc47d0bf30d240784119888e04622e6c35101e116c604680e48b370c9c270458d865a0d04079807d1301162e17481288adb1f0c38e455b8f861b72279c5a91a1102be05780188253261c4cc84f30ada156c4c884d509ce162c07880c913060cdc094458b865a04a620c86991326266426e84371a5e26344c4898b02520e9c1f687608adb156c11b89908ab7261c2ad80f9123d156e4088813017a03bc1cd83008a8b264c2bc89888a5b01fc20844f7888e118222ec44708b913d63c48786828f164c2fc814689e712a4250891f01f2264211fc23f133113c61318314886319f418f868a8603029c04380e0851b12a4071423f847e265a019c0e50066029a11fc62f047e2614321898f051a261c10189910cfe133c24184dd060213841f989830c9a0b4c19e81ad0d210b4e241844305a50fce1a681da860308fc4c28643131e133c317828d130e080c4c884830cfe10c434582e90d12110c26e877f0f021f643e887790fae1d9c228898b07220fcc2d489890972264c252857906021a6c34886470ce9116e254835a886318bc11f89850c86263c14689870406264424184cf088613743e787d50fa21e243c0876d09c20b4e22a845101420b4a0cdc4a903350b4e20c80eb097a262c1c8841d1312263403f83ad08210a36267844306660c7c09a81cb0faa119c3c4876d08aa028426782d313060a344c880f90192247c25482e301c50fae26b8811102603ac05783c580320e6e0638bcc8733135407543658e761c7a1b0c4a50af219d21adc0b106b506b60d6876686b7038c05d80bf0031080e2508202864f1dfc185c7d90fad0ade32780c904c60b7c15b426189ba193419b8690847f265c33d8643131e08fc317832706b6264425084e71a5613a420c89930d3a261c1b0832d06a60c2c13089810fae0da42e287d90f5617dc2d4898a86c3022c079435b9022204c1958349130e03e448f8343816203aa193c643131e08fc26a89910cf6204440983270efe1f643eb830b065703cc078803b0653030c00c4327890612fc33d844309ba18bc270832706161f5c3ec87650f9a114434483f513150c9e079812f062e247c13980f9130e02241bb430b89ba0cb41a886910c9a260a184c0b301d5080624d84d304010b4e326833703950b3e07c891f055f12a405e8bcd014e0bbc07140a7814e0062146c23f09aa128427384e9132e2664130832d066e076c4c14261933204d43ea87890eda1f3c3e887db09ba110c0e5812908ce2634228843113120e444c5423f899e265a11bc4d509d108461d683e884171f443e7420389aa080634e84e883f70f4c3b381f58fa21d2a0f3c4a905ea06820f1c7c30ed107861a881db819203c20e5c4dd0cf604d434881af8f9e06b63e887da834302f4071419d9a421f3a0cdc0c101c5057e3c387890f8d04d633d868a825f02f40784115804a0452094c6991326265c4cc85c30cf61a4a08ec2091a81045e02681138de21f2436240a58ab6156423f40978b3e1752004c10b0ab6002203ac5990a6216f2034c10d035900462ff85b6801b040408b4007800e2e7c080800d177600445da8157025e01d437287c90de201a45d38097014a2f240898bb104161e845c84113814a2f2404b8069174e04bc03a86e50f9200345dd8007173e00445da815703b60c2441340a5812e071c0348ba7025e01d437287c90dfa1bc40068bbb000e2e7c0088bb502ae040414887b50252049c5d884f30615025e034812f001a2eec0038b9f00222ed40ab8097031634c44c0406980d204bc03a86e50f921bf40088bb5001a043c0038b9f0202044c5e482af023a04d42d880a5035e2e445d8806706ba067c5e9858f0aae2f4409d86390322051e29885b4826b044c5e4812f00ea1b943e486fd000e2e7c0808205042608441b28bb0814b00f40528191027104be008859b1769044e0068bbb00222ed41b08069000e2e7c0ab810f020204d40e3812f176208240518bd11a2214a40df82370222044a097c135038e00345dd8011176a0d840038b9f02ae06c40974135801a2eec0088bb506c2001c5cf8157012e2ec40d881cb025f01d437387cb0e1608d204bc069012d044637186e680d300345dd8007173e00445da82fb00d22f241b08bc3037a098403a40a58aaa116a03ac00d1776001c5cf8011176a055c088406985f600345dd8007173e00445da815702020c445d881b102221b943e486fd00d22f4c0e78591033901a60068bbb000e2e7c0088bb502ae2ec40d881110dca) (ReplayFast.packedGroup 6 0x139c20c8d2f086e28445078a13092601242b286f485bf162416f86eb125a285c24784d902521c6c16180d513d2118432780c9143a285450f80f101de132c33d8443065a0d5403f89d31426172c34987d70fb21d943bf845509c218bc2108a0f094a15e4339471b925a04a450b848f09b2287450f84cb0cf61c6c4f480c901e203bc196835500fe274c50985cb0d261f5c3ec877f0eb11c6e50f8a1d0cf6285c265848f09b21d843ec877f09c21c6c3a68a0e8e3720b441785790ee212943af8a168dd7286449681290dd60b0c4f480c90d4e03c4077835500fe274c12985d9142608ac2e38ca88dd724b450b878713d202e450c86eb091e13640948a11099213843bf87d90e361f5c3bd8a1e8f0f286409480c901e203bc1aa807f13a6094c2ec8a130456171c647477b8c9a1c4c36e89fd0cbe274a334c32d01e1118624d84d7088e02d423042df942e16243348a0f0e9a0b7a334ca170cd220b441787490af20b7c3b8875f94221abc3af47718736021c3b6c0190ed3030c07742df943a132c496848f09b213843bf87d905be0aec496812913d2287c33d87618fae1c6c05c864d0d221b74196864313a51d66270841d14211d264968a1714321bac3a486a70eb2286450e8a110b7616a40488cfc8eb3286450e8a110b7616a45ec4749873620b441780d30d4e1ac450c8a1d142216ec2d48bf68d5f0eb421a83e88c8701f407944618c861182334c92d094a283c334847505be04a4024882d13d203bc1cd807d00fe274c09c8a130242108462f808d1755197e03e835301e5162650b892d025220b44178a1b059a162417c8a1d0cbe283c2b38749142a111c05a80c901e20e6c151809f0031197e166865f0eb2123c26c80c901e2078419689fd143e19f432486ae8eb71a0c32d47598c6a285422387588cbf126450a86350886132c166848f09b2287c3ad86490ec2196c0af84e08b1304a44968a1b059a162432f8a0f00920e6c03286a51781197e094892d14360b3450b8499142a110c3528a1d0eda1d6c3b0843f197916264968a170b121a940948a1b059a123c26c8a1d09962e0c3b48a190ac632fc3b68759198a197c29987c10b061f0c282854f0f0616dc66184e10bc633023b6ca1b025228642b18cbf143a285431a8cc50a66191428385828ed304a41668b81105a20bc1cd843f197a1d843ad87678e9628523b0c4bd0e0e28443afc41d14251d6e2478a1f0c6a132c324865b0f7e03ac3e880a10ece11523acc4d70c5e02d42304589825224b450d82cd142e283c2b38049073601945e08bbd0b122eec3a6c42714211d2e26b80af01d51d262638443091e18d43a1c65f0f7e1f443b384510e830e44508473d88fa038a39dc15517f51bd61d383ed0b860f4437a84048e73038c07280ab0b191cbe1eb847e8e5b1e243ac41f5874e0fe41e781f50ea51ca6162864b0cb51a2e35f868a8e4719bc1b647218f861d3238fc0bd00be038238ec41b14691c5e32e87bd0e2b1f6426e87d70d211c4e33f84dd067a19343484707875a10d42964701858a1bfe325865c8dfb0fb420e848d09b2159c1c883a7079a101c37ac6e30e91114e22184528de3158c2b38a288dd710ac50846b7801e1df435b46e98f121db2371c7d90eb5008608680208dbb0d0436e46df8f5e1eb236ec121053d1b6e3d787068d7f1afc3e746d98b9a196a2ffc4cf0bfd1afe3e887be8bff19ec3248443090e18d42ff46bd897e0c5a35ac4430c6a115203cc07901291ace02f8d248ce31a7c2a2463987220e7467645ff88aa1d9c3b687d10f121efc3ed87d50cb21a3c2f086888b9b15c43df458d80a60062121c251070104a61218129132a0fcc06480f1130e1734196898513321374324867f0d221f5c3ec87bd0b1a264426a8671123e1254165865b1a5e26242ff85bf0c72263a338c58d1322135412180c91022204c25184e70c1f03bc1cd808d014e03822c6c243019203c41f9898701de204440980f9123e0e6c05380870032037c22582a3013d0fae32481ca8603111c6ab42d38d660a72167c7d90e35090e4cc82d31322204c40883010066247c26a89970cf60d6409489951306192c07583eb1a2e1ef43ec87d7059e183c196834113261a7c121837c87d7265c09489950c6a02d44c7403389aa02f425180f101de13a41b8803301d50b4e4cb867b09ba04a44ca89830c960b4c48f858d0d221f5c3ec8997025226544c1864b0f7a345c1f5867085a7265c2658129132a123433d84dd1306192c05e80f1065a1a443eb87d90eca1dfc27082d3131e0c2626b830885a7265c2658129132a18d416946b38e821c6a358c0ad00311abe32d86910d070c2c3de4681874e19de3ec877108dd19d62238d548ce318d44c7466f8e761ce231dc0a101d50c064c18129132a261c16083010c762642332c7df0cc31ebc3af463b89aa04a44ca89830c9634bc4c484910bfe16fc273898f08ea128c22180ef123e01fc05c898d09b60e9c23787710fb21ef468b86398c6a265a2ffc129132a124420c8441086e264c4c6898b0ac2136c1d383ed0cba1ef43ec875b080a170c4cc4301825226544c388111026136424680f9123e02f41cd80ef00d601fc4c68301093a129c4c78989098e10841d384e10efe1f643ad840707da262a2cdc2e701bd151622084ea859f137409489950c961a4433d8996847f)))) (q (q (ReplayFast.packedGroup 6 0xf463a9872108de19741e880b705762642393c7270f8d1e3e326846f0fb91cae3c7872a8fb30bac06f4799932a1f6400380b3093a1e624cac00700be1f64003849d016620b44178810932711e41f44991808e03924c7c3ad081d263602f80de90270e9c3bd47d98fb2204a3d2c4c70906109c1c887a4931703dc041c0830031097e01e825e9313159c38048139026283c50b8a15098e120c50e8a11084e0e4427087810ae211440038635143616ce25482ef034113e627c85b2930f017406f49858736029a4c1c64d0ac9260605e80ee925b19843c2491f817a0392423c5350f35209e25b83fc9027001c253882d105e017c3ec881181c202fc272460f817a183a3ecc0b1000d1f5e33087df0d2907ee1c884cd03f6114a3e8c6d908a91f3e05a845e8f97137405c864d0e4e1f8434747c9880a199434747c380d603da3e0c5c50d251eee33d868e8f6b12dc34745a78c9219ec23787270fba1f4c3e385a68f4319ec324868e818b03143d047498cfe1bfe32486908cb30b1c37f42df874e101a003ca110e92001c20c85bf142a133416f892d143a1ed412785bf142a1ee450d8635091213546978a0f0cb2287a3dcc4a10d3213b23dac749000e284450c8429141e1d8e26a8d2e8e83164c2de40cb81961d8a32cc7410c9219ec3b2857103c60c2c3df87d30b4f1a3c32c86890b8215742d3861a8e8318d4267874108a11d26003841905be285c3a4824f1422109c20e8a0f1426018403f80948f6719ec34447b19a461142357c061094a15fc35747af8cca10123d6c39108a60fdc3ab876a8f53102c33286928f4b1e942294007905e20b43b980068f4b15c43c084e08ee70e6c3b946c18d821ec23d1c0b50c891de63a683f88ee7022c3b645cd8c92159633d869084f311d40774137894a15fc3bc83e6800f0b7c49685650576001c2e680d90f1a286c16389e90b7e2854416882f09aa34bc273847308ea1dcc056813704f21d9e02a801884f32f5431a8a1c826f02b413c82b9026e0062003c565125a20b44178767142a036400347a184ca027a3ccc4d708be13dc3c9c53f073d1d9e4968a17091e17343cc85cd142e24b424782df14361d9c416882f0ee11dce507844d14220e741c88bf48ecf131c3b984e08b9b159406a892c8acb1d9c49685bf142a12243c68a1b09aa34bc5078741143a16fc50a8635099e15942e684508acb159432d478d89421e1e26a84e68ecf24b4416882f142e1d9c50d87870f1a1e4c50a8007816a001a3c9c48f0f311e363c3882d105e028400341119a1a044411e4787925a285c24782df008e1e4c50a8a1714221324270877f0dc61e34127809500d601fc3c38a13141e0e9c3cfc3ed080d1e4e50b8767143624b424787930f3328743cac4c70c6a138469184548f27034c49647678ece118450a400787361dc400c80070f23030c04f4767942e24b43c8848f05be20b441787930ee21d9a3c9c44d05be24b40508a1105da344c0308a0f073a0e4465c4791808e24b450b848f05be034c3b3c39b142e20b44178a1d099613843b987668f1b284450e8a190b7616a43538cfc8ee71e042b884530ee62842183c30709711ade35b87428f1314d41cf43cd879a19623c3c7810e9a12642be86af07ca284c508838f07f11df631a8558879b11ac1e6477b87da10123bcc4790ce51dde2e283410d291dce1c783910ee6283a3bac5c308091dce2bf83e4807300e423f4763818a00623b0c41f0b520fdc20286e30ea11ce624e873881cf043407346dd8c9a1b7208ac52f02291d7e0868d408eb3055469c41278206049a12fc10b1a31041e083825e8257040c095419f820a067a0d1c10503450e5e1c28396880f136c203445588861152228c44308a1138626c84e08d231374348469389ba1a4a347c4dd0d1d1a5e26e8696881b136c206440b89b6102a202c4db0809102626d84088e4f1e2439346c98f761b2239fc7cb0e7d1b9e3e586e68eaf1ebc3ab47058f5e1c12237c7c308dd1d4e3e187c08e9b1f443a946298fb218a225cc7d909711cc6398879e8e8f1cc43b147458e621d121d5c77d07551b563be86d48d9b1df436647258f521c9227cc7c909f11b463e486d08c531ecc31444f98f1a13e23a1c79309f112e63bc84b888df1dd423747278eee11ba35dc77308dd0eae3a383aa801f1aec007471f8a9204b6081812c8b1713642c5469589ba1a522acc64b1a2d0b8e253871e83370b8c0cd42b58ab20ad21aec10506b91c6e0858726823b043408e46f5821a34d231cc10d1a4d176e08685da813f112c04f413f821604fa0a0c10b0281069e08681a6827b042c09e413b821604ea09cc10b0271118e223846288bf111c22f439d87120e721cfc389073d0ed61c583b4835304340d441ab821a06aa136c10f04d9028e08680a289cb006405380bb01c10b7e27282de8a8b13542a2458989aa127c27444e5925a04a42c48a1b0c721392375c4d5093e10ec2734639892a0b3426a8d2f0882283c2df8567142a110c50e8635099e1d0a272c58909ca286c0948a190ac6135441784e91a5e125c5078587142a18e450845658c92287a272c589143604a450c856309aa34bc2c38565092e139426a8d2f141e1bac50a8a0f105e28441c8839d19d51bae2148a108acb24b409484d50aca28622c4c4d51a56286425084d5125a04a42b2ca1f09ba) (q (ReplayFast.packedGroup 6 0x1f142b8874f08a6034c1e941cb8c92133431a81ca8c7718ec5044db389a20e4436c44f789aa125c05a84f69b6303241aa80f09b5f170c20f85f6863b0c741b64d89886e09e613c84e69a73133450b409b818e026c00c429582a20a525fac64917e92e5e2688b9683f712140fd4b7b8a7616f2597cb2b165d108e21284228eef19343bb465982b234e2314c1b116f5111624a8658875711143144387870e0eaa130c4c71b1107e633d8260822b167c0fc4101820204526a9c10d1aa517fe26e85fe9b5b02f42fc445f892e117a6d5c67f06661bfa005c44700151b6631a86d908a136a621083a708091d861f684d10ec11f3e1c484d70f9d366e1f68b48997b0c7c5cb498d891e122447c419b8712343c1c6850f0a26005c1c585090a0202c406f898d130e023c04380910d5a16f41c0837708220a0414486450406066c34d8cbd0ba609b46d28cd1184e33e41888c83036e366a6d3c2510d360e026d2cda310a223942d689148b0b142428085850972160a6d1cda30b5216bc4244da391c216ac41b4da184161a22396c5a9083e1cb2687c4d71a1d134e24b84d308b9365e1c6850f0716142421b8d970821367e1c48d9d892e134c3e7443d87120e2c2848501093e10f41f083e300c2160a6cdc83b10aa170c4244cf78d0a130a454c67f0cf622a267accf51936179467b4d998c922ef26cbc0810baa103a6cac5d5082d364e28785010b7136462e588769b1f171c2e18882897310fc6c5430f87120e2c25383e6860b0b3c25c829f053a0c141878149180136366c6841d084e23126c6c8d50842230a687c49d1a1d1d5e3ab87849b170e241c5805f094e0f8a4e9c3890716274a0bec17d1ad1326625484490716193c060847e98e323a446983911205316e0dc806918e1309664c8c5b029e05145e58d671849362624184e088bf134c22f4d878b5617da3cac48d0f2934ce2cf8d3288f3125423c86589b0b00841a380a29b0713ec28285bc9b0314ec3cd4d7f82d61ab26bec87d10fe14623acc0d912410c6e087810d0635040e08187589af7199c3544d79821a01a428780189aef13f43564d759ae200326b9c2a70aaa04ea6b3c53703061ab20bcc1791acd35c636686ec9adf155c09f4d6d865a0dda1a5c34b06ed35ae2aa813e86bb1b946b1835c9acf15542c7c037027d067e2c7819e9acb155c09d4d61807a04e26afc037027935762aa813c9ab300a4026427184e2352a183c305060d152e016854a9aaf155c09e4d558e1608e26a8c5e91a9b151c2b54d4b806207a42a54d49883a1c526a2c0d90095152e2a5812a9a6b019c69a419185ca06426a1c6c90e193506095856b08db1cc437d429b8aae1c6a14cc29b08da0a6269fc207035534e60d88d0d803a343269ac591039e08e412d819e852b00c414a4d33841e06aa14ac54903a608e414a812a8e8b01343a286ce9a630d3c3214d298b961a4a5a4c3a70842101a59bc5c7084a1022071c4a301c52cbe59b8b3108422d22595c42b1655108e20f8423165d2cae212842d16552cde20e8427166d349e29885390cd9348e245842109c134862458d1989961382395c67f0e5503d6064834d01e9345e21285c31a261a3c233846b09c224b42024d138fbe1f8433084f5080a11942704d118b861dd432687d6902302cc26b849d08be13dc29f839f00be20421eec53507ba0e7a0fcc1f90355343e059845e8b030edc2c049cd87822cc2378c1290de2273452e4ced851202741364cc58112024c2084cbf84a20df265eccbd197e233421588c2997f10b421388e0997b241c464842311d932e6084810d1815057e0af865c84bf155c12f44e989a6125c2744ca989921382647c4c90856138262fc10b021206325fbc4d701d51cb61f685c307fa1cb434743178c720c5a5fac67b0cb61a0c3474bd789320fa25eac5050b012f4e1a087af8b960e9c1f687af0d2d1d0e5da80f507df031c00c402f89660fb41f786770e8600bc1d54bd180fe2f3e3b8809497931cc43774bc3884a1c525e0c34906f92ef633f871497770d2418b4bb7812a10fc1ce4b8380c22e0a5dac0c301e12ec61a480f2975f15ac0268bab8d9a1e725d3c3ed08110ca606383288eeb10a41f683a70ee92e7e1a7807d01e91c9e393865c8d03136c3404b978cfa16a4346443b893e10ec2764b918b5e1a325c1c57d087e0f9257dc64b0c922bea5bec1b1037e06f463d4b7b836e06e46494553891a154a5bcc08101292bb62b687dd0e250c9e19384e08aa7121c24a897488ab133422a45518aa6154423f4a1f8ba6086a50ec1050362045250dc1b7037a31a250cc64d0e2b1c542704a178722114a3adc4cf09a22d42348c67b0eb61a4250ac6490c962bb2509c65b02bf057c2704a11862e18e418a4a0f89fa06aa1b2c3650fc5282624389fd8c6a133c3e844798d061c4a12dc25b0e150d862bc82e906c20d1423c86410f360f8238ac7150efd27a631a865a93a712942bc83e08f5b12143d6400f8e8a003a38cc5990e31266629b81710d59265e1c684c28f83150432243618d360d82395c33f0f810c96395832483ef07dc3a286ee932b128c11b482f8a760e7a1e8c5610922192426e83ed074e170c202875d0cc20f443ef84b50d1d20b629f839f09a634ba3ccc3b508fd001e0038799094620b4417860f89aa183c273472d8e5a1f824c8c75107f9) (ReplayFast.packedGroup 6 0x4241408283014211526e4c2c10596255a4bac39112e9371e023818e8e2f192438b4c25815230926e2c14f0a950c060578300862b043c08683149b8702042e886229b8311043c34dbf874e106c1e74dbd807a04fa6ddc495058e192c39340c1818a0302640c4211689030616e80c101be161464041ad8b9a06b435a4a1389ea348a489c6490cf61b6450983f5122527a624389e8879b18d41e64989892226226bbcd77035510c631a8430967316a459c4db789aa0d0a6d9c0a1141130e61fb8c390d11204e20d88129b33028435ac4cf0d69365626784309b0f132c509c48d142533fe1198d8699ef10fc31043cd88520f323cfc41d0f3d33b61c88cec879b13341c88561079933b624384cd08a12ba61c88ae8879b12441e64c919a1e0e2440843ad875a10d40274b9189a20c8c5c8476b80021b24370474f846632421e6c4510ed615c43a787bf07991cde05980068e0b1c1439b4cb38ac211120d2c38b034930e61c7862f09a52fde0d88c2297df13a42df84410d452f7e32582c10cb5068626881a0934326841128128979704cc0c64bbf886a34725ccc5090a26194467542ff82160bfa5bbc5130a1e0e3467b4b718a120e2c287838d1b291f4624387d085d702c417541fb81aa03640fd4b6980c2063a590cced0505117e1158c3887ff04e409d80410149046605a849702321e4c22f41bd837a30b21fdc3fb095a0ffa416cb2110592d0e35082e516852d96350838087b30f643c446b5890e1ad25b0c2e504960dda5a1c24b07012ce62d78a60965313f4286864491df192c4774b2181aa03645cc4aff8ca61a82158c2b3056211fa3d9c4d704fa1eca416cbef01a62efa27bc4f7105a367250bc4d50ce125e61f6841d0b962596689869487d30ec41f444558c5e1152492c41d1951244e5ef865a8f670c046594795858e192c3a9856d0ab20a74317825505091ca663f8c69037a302a24ec25106ed0fbe26b8462834319f41908b90816718d42d787b280c70fbc47d8b23016204bc26489130f2a2b64325848d09c21e0c3a98b270166196c39482bb13620684031849d161e1ec4590479586a21e52489c42705c62c3a47dc0bd01de021c2cd48b9930a0b8a1f7c3ef164623ec5878427117622e432980070d562c9c2dd85af0ee633f23cac79515fd23ee1f78b2312c223ec56c864b058e244c05080b5164228245934913964e244c5fb8b2092270b1c325848d0efa1f1c27a8ca9083a2c7431d84bd0e0d23ee1f78b23019213240f080f101de2bfc03f87951197107458e4795891a0cb46cc8b2887df0fcc1f7879512f22bbc59d8495058e232c05083f315de241448380b516d2133450b87650616026c1a48b750e262c12465c3f315de192c5b98db317ee2da23cac795119623ec05a8b6e91f7232c3ca848d099202d447d88fd1672109c270832b0efe0cb418585cd16e123be3248af891971e544658bf716dd232e3ca88cb091a132407584d711f623f459c842709c20cac3bf832d0616260c5b848cb87e62bac26b89248f2b1134221848d099213641f987950c96232c21387b10722138431a877f0f0625ec48a89130ea60b1c05c865d0cee0e741df87730ee22f2a465c3f30f2a2d044b288cb119a1df43de830b06560cb44c18b428f2b113424684c91b6e18d457b43ef87de25e43ca87c516d11e561f98aef099a2dcc31a85590f7e082c5b98b750cf61a242d78a5487df2d944778b6507de18bc329830111f623f407584bd1a621dcc3838ab916c21764350879516e12d961f7863516ca02b448a89130789026e04d80f096cb0fbc31a865301d6245448984bd1a621dcc3838ac916ca17643508b770f2b10742e58cfe87df0fcc1f7879512492d9e03f80ee924b03ac477c0b5015a23ec47e83c48f2b123425e84d712ee2bac2ac87c709ea32a420e870716c10fbe24684c907e60fbc4bd8af7058e192c2ac87d10f8e028427a8ca901d6107425e870716c90fbe24684c911de028435a87950ae210743df8653015a0fbc32585590cb61a8449243ef87e622444498ae700fe0fbc07748ef891a0fcc07584bd1b7632a420e870712e62b9c47888ef0ab20cac3de832d061617345b34dbb87e61e0c6dd8753018e030c6de8891112600626dec559100e202400c4dbb8f061d4c3bf830b07e603c419685cd15f215644be40b38c6a02cc24e8b20816718bc31a80b3164136e602f859b8162166a6dbcaeb15ba1ec621383910f621382659c3bb08c5320615c858c81c3017c25380e109c931b6084828098cf0ec4027492585760b141c0824b12492f961b3836b1926024c66846c18b8e2f9436085f697cb171c5d34827895e209a5efc6bf0d11287e607862918cd018e0588062861b2f9c5ef81b717c90bfe285810d0a22287a17ec2fd190232cc1818cc685fb0bfc63d82fd18d90bfe18682ff195d33ae1c5844908fd32462d685f6984b099c39e484799d605e4612473d8176027a2c2c4730e79011605f80448573043c08582b8861f0c3c1b3836b192d0c3e6488369196d014602f8585061d013e1f4884707c50006027800100a107ee214856103f519962e186950cca2e9a175c2eb130d19d614482810c5609b2070c0bf00b20382031c0630fb102ce059867483970ccc18f81ca9b6b0d4c07843d388520f4a3e2c4d7016a03aa1e9c4cd0722125411f85610f7e))) (q (ReplayFast.packedGroup 6 0x1bc44ca8699145228b4517867b1bba106421b8a21144613442d483ed0b8637b44c846f18ec62da4514892f0de2001c51784d50f72110451585bf09ce28b41658495144a11d4334869096d31d8c51087630de2001c26f8a2d0b522754511841f16d20adc2e3822d0bee1eac371830b0ef611ac3dd8a2e96d31d8c51686f1000e197c6d889ff13d632f43e6830b03f228ba378c7630de11cb6324867b0e591bc6378892e93bb16a468346f189aa19c41018a2b092a20c441983f313ea34c451789eb13fe2d7c389867f058e02e43ee87170ada15743788b0905ca092c08f8771031d1e5e20089dd0b8e2982052c7970149169625f85a486ff02e436e4247848e0d3c1bf4b5f86820cf44e840bb84a20dfa02cc6b300b202ec00c4b4b84962da25a4c0b118d92cce090833b18660c0c6254af582422bd258ccc2f18760c0c61b42a7854e3592581c0f9000d2be609d8d610a121d0a57ac33b18812b96219898e95bb1354275471d95ba108438e4add944e10745104ad99a4e16f2381c1dd006234f403686d50df100462c98010834717b432b83c902d215ba08dc06703ca100c38181a28047008c08d412d805a15240aa812c93fb052c2a480311a8125c60ff813c91cf14342de41e396be078c4738db716b9239e0f18ad916aa02f407784cf0c6a0d6447488e7117201fc5998b4b1a461e041058d9513fa2c0a0f1c35912e20b2c0f180a115e9078e56c8b55099e18d43e886b50c96078c57287d303c236545814ad98ca60d6456c8bef16b92b6647488e701f220444b849fd96322b744b8849505961f140f08b5515ca192c4fe80a115b12b7647488e715b92bde3b9878695eb2c644b88ad9873203e45ae44b195b212c23d4c5cb0f512bbe6928260896f123421084b716921b8c330877f0fbe138425786fe896f123432484b7095a1c52575c4831a912b9e24686918c6a19243484ae39a46172c3bf86e306161ed63da8da895b31d9437188129127128434e84ec91230ce4465469795ee1a5c5778891112625661cd895895ab128435149598d620e6234bc69712b229d407c8ad88d2f1a5c56a889111262b761cd8c2500311a5e34b8af514ea2b6444888931bb6256407c8aef09aa12843b984e68d2f29d43298ae712b22a5c5778891112622e456e869715c52b9e53a8ad915ce2bac31a8d950faa1ba407c8aef09aa34bc56e8ced15c52b9e53a8ad90ca6330407c8aee952f1a8c4ca4a7594ea2244449832a94eb22441cd8893152e2bbc1a4834f15f22b8c56a867f14ea0cb468a8ae700fe1db268ac4c9083a378254bcae3112622446f28763069e29d41968af9112622444fa8ad50cfe080c57a88ef15ba1ebc4ea8ae693eb0d246f246979bc627d22b4c33f0b9619fc34b446d88da10a420d8aae88db2a5c20f8a90825704ac236856899b3192434a41df99c631fc0ef8c4e87d7133c31a83ea815302ec054828c99a70e441fd4ccf8c9636ca126c28f04991f6605887d893bb17142e58a42856f072c4ee41fb86a20ada0e5c1fb03961ee44f041cb839607ee6e581fb13c131966328d15199e17846684c6599a633642f68cdc981b02240774629981a2df43148c64981b303460f81b5180135ae1a4834d04d90b560bb8d6a849b0b5412681069bdb1b8c185877b08d61a3a6f5c5af0b5229326f2c4d51bc91cb6268872c9bd30d241bd4de782ea35726f2c09b01d5378e2458427034206746544de18b960fb46898d289bbf1a6411b4ddd89461e1a6edc0bd01620a36177828c9a4b10243bf4059817e01646924dd999c2308c0dc8c7e842f085c2ec4dd7840e155438d439787ea0f0c1cb4dd5894613b2217c5e3080610ba6e9c47505560022397c3df0e5d0026004813f008211fa138c2710019189e1568178820f189c0834101803e0404026470380de1b543814dd18a460032305c34f0c1507d606981f49b9f0d341954dcd80fe26024eac43713a92f3605f8bcc8ccb107c3324d89978e0f1c6664d719a860002080cd710201057e246815e808b01dc1ff804498bb17141e849a1934208a411789dc83af14742a483c90bda15aa0e8c1d103ae31722caccb5051e32ba204c6e30616102218cc5990b2a0c6269cc03103a604aa3ccc03702de0192052c0a50f312c26326829e8813102c204846b0f69275603f8d89097a10443ebc47b01dd0f461a0812118a9072e4eb8441039507ee26a89df13ca19244eb8d2f13aa0f4449387d713b210dc2df81fb13b51f5e24884290c9213741d38b090fae02dc33443d19a5e275425183d109ce10dc4ec41cb93ca16fc4ed81cb142e001a0e5c9e30c6a121c0e589d103c234e44e747b988821ee26e5c4d50942139c41188250ee5168e2d181aa8f831f041424dbf80fe276269ccbdf0d071a0c0fc4cc18d4613a2258c4851a7100be258802e8b4f13742d343d1883e0f421b0c4a506c11ebe20d87ae97a719345e941f5883607d265ec4d119791a3633d868c8dbb0b0c36e43798d360ba41bc49978892265a3e0c7c1050131b60878c6c98eb32dc66081bb18e90ece05680c485c30ecc31140c185c2066c05880c092f324b46914079848201e23ebc5c30fae1dea465c4c912f11d7621588ca8e031d743908dbe8beb15742fa43d38ac61c020fdc1fb07a52c2621487750b860fb41d3875d0f9212d4237442d885a10ac5844455821e) (q (ReplayFast.packedGroup 6 0x129c02f86b3088e02ac17881a5008a0062072c34f01ca0c2455b40e5876e014c1b8899480a70d3c1a680bd094604944ea80e500a6048c285851510da0ed469682010ca1049643782011731038e05e834f01de066c0538871130a261c00a40a7894616c46ee4077817a1acc1a78dcd01c601dc54a8aad08362a8a03bc0bd069e37344c080770d6603fc0928087014e037a092c861084221a2071c419017a1acc1a785bf1baa038c449869f014211b45528aab15522a9c2ff8aa08247128c1ad40ff90c610844354049891e120c3f987f10e96252a017caa9150e254c264867f109d00561a4834f065a048c10c85030fce2054440885b09ba193433f886511f61f143f8886d0f3602e41618489002a0dc417488790e261c5c01787dd029615b4584402f8212043c60a810918460c0c65c4015899a122422182c30172043408480ff002a0a2c22a86750eca1dbc05082cf0d860a7414f80db04b204940248305029200bc1c98c1682470a2c1a7839b0272064c28088170d5a0d3c1a4885d11f61fcc00b85131ad61f144378123064221fa091c8670586069c42e87e507120e0c0d8825704b20a145fd8c01183204940918199032e0e541c986b6850b0b0c0d3850f0a020a1462d85bd19690a16287850106de16f431441b198d6304c65581b106de322a10cc8fb04320d3c1a48a8704320a141cd834f065a1f144a98abd09122aa426686b1155219fc32680eb09aa2b0c1948b671a922aca142c34f15a108661a4834f043219ec33e8a8884330e6c3a58349069e0cb40c982190642250c4cd8a7f15122a0405c82c30b5e1344326856509121f6c3ee8691041615b45428689053a0ba431782550d620a1210cc39b0e960d3c19681ef00fe006405680eb098a13543b88219129225544a689471296193457542a189061c5210cc21906e20a6614c8bed01b22e5214cc0d501a62ee210ccbf301a62f1a0f7c39b0ed9064e47d8219032607bc196834f0692279415b8825124e2744326848f0cfe0304265871513ae10744ec822b86522d9a0f7c193043234c4412832a8327086447d81290516071c0c98af905420abc09081ef188a0dd461e822b176a071c14c845f058a2f840e681a718650b1609081c7051601fc0d38c331666073c57a8c5504da141c4234299988a0dd461e8c4b038e0304508825504e60a6462b856d0d0e1f746298983063229840d585fb1866073c62a42af832608641a0885506550a860948193051608640e38af90242316419d8341141a03cc03f8a49178209443cb85d918c507be0e382bb05860b1449d837b0d3624e449f85c507a217640f6c07f01e5064e0948121043223ec196834908be0bd415d82c3058a24fc49d864d0e261f743ef856d0db6064c15080b708d207b41c0822104a224e42e281ef00d603ba0f6c93f0e261f8427a87ef0d3a1a6c1b9893712720abc26584e1083210945e88932832704a447d832d0692117c17a82c3127e1c4c3ef86db058a24ec09081c705160954411869b06e624e411585c503da064c1818b191aca3252411c93f05760e0419681c70442094449c85c503da0c0c6278d6519c5117e4958a0d01721b742b687dd1306030217ac32d0252048447d8823018224fc05c845f05ea299414f82cf0f7a27a43e28a5288bf208c0948121038e0a2c42882e918921a6c1b9845f14c121461cd813890470d2419681290242071c47d828b0c9a1c4c3ee856d05320a7c05b80b9034e208c49d82e910a235840774851824230c41818c42904704a4090864d065a1c4c3ee856d053e23ec05c875313121a6449b80c115ce1f1449a421991f604a43f680b905862144425864b0432208c090893d065a0d2414f885315da20a249ec219104604a4086810b021e24f44148b3315e90866086810b00fa0d3c1228218927b043c32f83491421214609488fb0fda0b0c49e8959048a208c090885092b304a447d893d0fda0b0c086810b10a20484411807d069e086249ec5110216142c34d884510a624f432f83491046175462e493d8fda02e441487130fba34c42b686dd1045214608582e91891213e24787148ccb199452048478a1a1772408c341119518b642a801888b71f7c330881285eb19343258a6481830abc4fc80c1127a0bd452c80f907e6001a157c2af14b20bd6428884f12b10abe060893d01f2001c5338d3113c6030449e80b910a2213c3268341055e282c38987dd0fc215b427a86dd0252092c3e28a5114760984465841917a2291a157cd3113c60d240798a3b00fe232c52340c185ea27e415780c1000d0bd615780070c5a298c17a884f10a2116a316c28b102228b415780070c5a2964428884f0b360bac0298091011e04a43a58a3b073a159c52884270722211a408c2af1b72001a37ec64d112118b6428884f006618b2157c35910a2213c4088a510c5a296405e88b913022d9c17582af145a01ac5238a3b02521bf4531462d8c5a297e6ee8441152d18b634c84a10f72297c51d82030f0e001c21b8a67148e18b42e187751a2219844fc87df0d2619fc0f08a0a8c5b18b41998a0a8c5b299c316869d000e0cdc0f089f89457107c2d4867b0d1a170c6f687cc8d331d8c34c4991817a24be07880ef00fa0d5a378c0bd1b691a6641888330de21a6401980068d331bc46ee8699088228a234cc3590de21a642ef8a968d33) (ReplayFast.packedGroup 6 0x143c0cc8685132e135c26a898d098a0c7c33e833301f223e446f84431456241c14e888f019207f425288c9074e106c15780ef00d61ea214ec4db053a0e9c46482c5887e274a0ccc2fb0a1e144c342899709aa0662161c40701921f0a157c0f910e636c4447429d81721e3c389425781f2243a115c67f0b861a4a0d8c90f036222620ccc0f91215029e05388f681c713544cb40a791ea066405387ff01c622c412b88eb053a1f343e9830b0ea607e4115888b11e606c632784a103610a7607188b1053a0c8c41d429d84ae23ac26781350d1a18d4479819909420a746ef88f0853b16ac41d4257871236740ccc0a70ffe038c0cc88b084570b2c32489e88403126c3278cea833303e447640a7833223b425180bd19d6080444581db01de0aa40534201833223b425180bd0516376c5cc419991ea066447983891a1e23ac24180e3116204bc19688f70d220d9c1f5419991ee23d4254819903fa222a0ccc67b0712343c47584c70906038c458833703322862071c8f501c60aec115820111e623ac12b88ed11aa23dc12cc6350996123448940e384ae23b410088f309960e24289850104b208ac47586450c6a32ec47b867b0c92235407189e8845708ac142c7cf08ea17e212cc7c504ae23b410088f309961234475863511aa1ec44628259040223cc1c4819b17061ffc166881c84b3095c476820111e6235447586350a261404322850f11e22d942da842b0b52024c67d4257840223cc1c485130a02135407588f701421e8c32484d311d628240d685ff05760cb4478869f06f508ae47a820111e60fcc445864b002e144c136822b0ffe0b1c3e288eb1b66080428985010c8a0fcc00b826d0f820a1c11fc2e50d5908ae1c4851305ce343c05887c08433022c077420191ea080445088f708c223ac10188ed098e120c17481fb069237a4445869b0c9a23c410c83410c8621aa10cc67b0e2a10ac46a420188c223ac10188ed098e120c33e83f3111623dc326833d0e2a235420c8d8d0856274c47841fd8c9e06c60648cea833310646c58d8c832f12ec2a841258b3234fa091cac506622c1a072c1fd0e3501de28f83c70045014e1c887ad07ee1d5439080d3079d01161d383910ec100be1638690802b00541a4834f005e2a0c1a68a73158a011438987db04162a8c0d082b6805f00bc1a6834f13aa014c03b80e50172048c1018ac682471ee434f844108762b3c55884e909da2a6455384dd0c9a2aec240804881cb1a5c3dc8a768157136c0244077805e12540298045069a0d3c1968077058e02ac34f8acb10ea21dc348839b0e962ae2055c4e90a8a2b2c3488ab880ef285c34b405393aa01141a6834f00a629ec537820314ee1cb4536405393aa0d3c19682030ec6014c5678ab1153234445534053808a00bc1a7832d092a0b1c029867b0d221c5c2b087c51525014e01780b9069e2ad454e84db074e15846dd84430f8a2afa022c34f008a2b42024c41b074e110c26683910ef21aea022c349069e2a1c00a834f008a080c5614045802a0d3c5618a1713aa19fc017834d069e17640248045159101261a78acc808b0cb432484950dfe1f743ef87530ada1984022837114f202e416383d3088a2c2411f89a50aba047c5a58a9a808b1624024804514da32cc547404994de32cc5484045892a170c3ba8a6b058e0f4c66182e5133d00be022834f12a60d3c0228955002a253401789510092285c4a7404993aa25243968946805f080c4a64015808a0d241a7832d00920054017894312aa014c31a80aa80a717343ed820b099604d41908926805f0054265834f00ee012424680530c960d2419682c7005e2a2433e87c5157e2aac3be86350db2038e3df8d8707ea3682017c2c70172132c246864b0ca6137c26c85cd0cf61f7438b87150ea6156c2b687950cb60a7c05086330a92036c1e48155020600b437c86fb0e6215ac2ef84250d420e1c5c0846e802b0d3c02480530c9601141a4832d10fe21f45688015155200bc20e841917a22aca024c07700a601141a4834f065a01244a98a87159a2b44247864d0e261f8427a8015155200bc1c0869b01c90126022834f0736012403b8053002a0e041a4834f01c619340918a88802b092c00a40e380ee0d241a78381024a2a2433d80e2824b0d3c33e80e302472b3c555869b1596323c3c0820b03422792071c4cb00a60d3c19689830e2a1f8420c84f501c61a6c072886710ca2a945e88425153d039620c8c8f083a21d443b8bd1155d038e20c887b10f22a9c5e8841d156102ae3e2894a80ef014c172801480a70d3c1a68a79008a0d341a78941091e29b4029885910ae24941158a6e80a70d3c1a68a6d069229a43c0820b0342273a022c349069a0d3c196804505ce01dc6ed80ab01c629a453d8a7710b219fc324848706b6128c0298a7281c70b9c03b804506920d3c19680e3098e120c091864d01ca1c5433d8a8682470cb41a78349017a0b9c35980771bb6038c02284c70906048c56782610f061d4c4c482eb134d048e54e8a7d01cb19345de40e385ce038a055c2e71691014e2638714808b0b9c02280bd06920d341a7832d00ee014c245830914e22afc540864d0cfe1c542658abc80a71acc43088630e722a4a022c0bd069e039402280ab06e21acc02940ab89d21624549404581ca02f41a6834f10e221cc54a8ab705c6))))) (q (q (q (ReplayFast.packedGroup 6 0xcb41a080f300d610243bf88d1124a129424781fd025e1fd218cc41d0992119c23584e1125a1dea178c049014e227c18c81e10cbe222443388e90b960d0432682f10d2a1f7c3f0866109ea1384232848f08161ff403589808633029c2128d8d058a2382178c4df095e132c11542e38cf62e42161c4c907da344c6f6868f0efe119c27042af91d207e4444429d89920fb433d8d1683a319340e841f58b86193434741d18b861ed205dc2c510ed014e02488a700a61bc40298049114e02ec48484a3017a066e0f08b988177029c02488a700a621ec4718dad117a246c0f086fd1129014e47180a700a6242405d88cf014e10744058049114e143c284801301f222f41a483f30cbe225443d814116c22084090819b04a210fc2ee8c5103a230fa0cdc919002614241f9814110f6029c28789111b26175c2d485c718c102ee05d87c511fd02ee029890911c61e94471839100a62424264880b091e07d2029c80b11c60fb43b189191b3e2134467875b11fe16bc1d3841b0926014a024c19b009202ec05382e312120fcc44a89190cfa34c4471887b0676345448d4229895a1f22100c9030c6a24720d0c8fd0c6a24520cdc1a1009202ec053819b045209441f982fb08922ddc14e84c509ae154c100801506ee0aec1368649055e225c48588e5067a3522157c2af111e23e419e8690855f0abc19e888d04b22222157c6490d221c5420e88dc84db09b448e4201853a0abc13686490ad20cfc3ee87e10ea613d410082f1111d08062a98201124a20143be88f884031ff41008558855f0a7444b890b11ca247419e8d1484db2264487880f11d2240c32582c7083a18d46c3422b9216239468a891c8453285c02441a185f6112416181a0843311d410c41a1809202ec17d8b430f8a144c2808645002e144c1f9826d034211240748b76834314043568286833701240afc2e70335012605d81a1009208ac0af8229014e10f418c88df083e243c6d585c30fbe1b7c3a782ae863310f448342af887a210a114c22b091a06840af80490176029c02883310452249421288e084531234654835480a3017c3ec8050835332a413088dc82bf08ac02481a1014e057c25c848d06b5057e0af828b045601240d0838906ea1d8c40282cb1706207c06480f1055e243c19682291b561f8c337831d1085057e11580490342057c25c8763111e372432588df1216134418381a911f10c1e18c843082bf08ac02481a10176029c1ba815f01f21fd20afc32f0582192c24682fb002e144c13684db0712142400980f9170610fc3fe813f05f21fac1f684c9083a2494656815f188e2dfc3bf878b02a20c1c39143758972012218cc6bf13d108ae05d81a106ea24240538049063206a447f822b09722442115c909084a08aa1bac7630093068405d82e300910d6e198892506ab03e43fe43318efe0c2c6d582f4845709843bf830b0456246a182c0f91011078e2748c708093029c02488cf119212344698dab0fc213d449288c2809301240f180a7091624943bf86e31b3601ac0d080bb060a260418cc0f910150c1624589250efe0c2c6d586e31b3601ac4c082f4860703e440642f581f2203a0f1c0a70092068405d81e284af31fc64b81b519c1078e210838911c6078c3bf826101f2237468787fc83c70c2c6d581e2840318bc1c488e30c6a23740f8c0b507dd012646f80bb014e068420d83ed12120e9c02480ef00d6101c33087df03e10126484849109b611d405b80c90092223a0f8cdab121d01263e7864b009223e20d0c1a105c622da0d0c0bb014e08040f881a08403107445741f1899222ba0d0c8bd1182192433f848d0e2a0cf419f81a0835312643e741a1910e36c442f4195832a001a0ccc3f314e903d624187b0817703d405d891d05f6143c280806910aa16f419088e90b5e31ec0ca8d31110503d605d8199118102ee6ed82e30332029c33f80bb116e1fe424780f5110e193419e88b7014e22bc2648bc311760b146c681a881eb03240fe8201094a22cc4568db110be172c12b88ae817703d40d080a70176005469880f310ee01ac21285c315de118443741a989921c5205dc69b002a0ba405d41a181ea0b8c698887281eb376c17180a70a1e14240e385cb0bba068440280f500d606a406481fd0402129440087fb08422bba0d4c5cb067e0bec289801704da1fd432685690fbe1b6c17a850f05f6071c0d481f118de048414787eb05ca31ca07ac50f05f6071c0d48513002e142400980f504da1fd40a082f518de30d414782e918e50bd60ca87ee8343029c17183f3034202e417a41a185ea19342b487dd0ada1b7432685690fb6082c181890b11be068442143038a260bec28786850c9a15a43f084f5067e19fc2478997098a0e241c58d151a461c544618819083212942bf83e085eb223c19f867f05e3345444442e385f60b3a14ec67f0cfa24720ccc29d03320bec6ed8805059f1124161c4d516ed08ae199822a853b066417d80a70a1e144c14e867d09961a146ed880f0666265c26b88010ffa120c20e83ed1a2a249450c87150fe61dfc3fa846b06aa1b8c161429d83320bec2878513123a20343428c99112e1c4c3f084f5053a13144cb429d814e348c468829d0832362a14ec38904c2343c480425787221224258881301a61c020ccc51305f6143c342899709aa095c053851305f6) (q (ReplayFast.packedGroup 6 0x19c0cf405380fa069a028c5291a19012610785da805f0d240f640138092014400982cf1145004e0298051002600bc402890b011a0fcc2fc888f08ea192c16387cf11f236cc028802f002602342fc84750f9e23e41f9888f06920d644858053100a1fa402480a7070603ac35e88df04aa243c31a82c7092a2fd42e4867b099e110c32584db13d21b643de87bf072602ec10583a9026a02cc1d58324811b00bc028890b0026014c4028495116e0b2c0f0888f0c96023407188f9016e27a2071c90b0712135c231862f17be02de341890e811b2014447864b116e0b2c48580a1141202d447c402f83c2014c0098653014e00bc23a808d09aa08dc07187cf09ce19e420c86a3176203ac03580a1016e225c48e89150b8607d43ef8661174e239205bc0b701fe03dc40785ff100103fe44c85ff111903de32582c71412240c39688dc816f23bc34b81a111fa202416384cf0fa1023601784751b8100be02980130ca62e642408497011a17e407887f9117e221c45988c1065a00ba046c0130ca62e6424b849f0902014c0538db501e20cb404680b7111a1fd444c82cb0d2102de196864b058202dc48184d50c7502de160864b0cf61a44463886f0f5e2372046c4db101a240444b887f15f6234448e84430172172c1d3846f0fba3362029c0130ca602f4029808d0946066a046c0531b5a02f402880130ca6029c45b890f0c9207843788b9910e6129c0e585cb11921f7c330881311bd014e02880491146135428480130ca602f42518ceb0a26194427380bd094633ac07880ef0552023448f405180a2057c0098049014e02dc029889d07e6221432580f71a62217207bc421074e22ac57185cb095e08a205dc64b017219da029c34901e6014c044837c80a702dc1a48b6101e601ac14281e11a62137c029825106ee0aec009848d09be029c6c6826d035219243bf878308121d4c2e5865d102e159c43140b7802602dc1a480f30bf211d405d865307120e2c284850116c2160c21f808707c502ee1c4838b07c202341f340b78092004c05388ab0c920fcc698888510ba204444f4051809202dc44d80f7009202dc00980a7017a04bc077832d00d6014444e84b711550146009865300a102de00980a7016e02ec4608649117e132c3e78475093222b45718db510bd02ee32f80b70f9e126423a84d70712343c17a89970cf2004c24680a70c920c0c26580bb01fe19a438a40bb95c6224446140b78026137c32980a70a1e144c2848501016e265c3528679036202ec0ee865f1afa0ce411541dd8026192428986530a02191405381dd03c6197c43741e3912223720eec0130c6a077407c865f06861fca05dc0130362144c32985010c8a137c35288b3117e18d40ee865f10bd02de0d88013014e19240f180b7117e224405d40b7814e004c24681e3124a1dfc18580b708ea19a42e641e38a26004c32985010c8a137c35288e511ba18d40ee865f10cd0776053850f0a12071c2e585dd1a15072e2e583390d2902de05b81b1918223a40538013091a24943c1875304022f7c0f08898816f1314009848d014e02dc45788b3117e24943c0820b0e6d02de009848d014e02dc48088dd0cf624943c0820b172220fa05bc01303c2194c5cc80bd01f220343fa87fd05820962029caff002702dc0298049014e143c28480130362072c45188b706920fcc698890f111e21cc2ee81410b960f4440f824b05e60dda0e5c1cb11d22304280850f0f7216d402480a70712142434e88ab0ba6245c48e858903c6197c6c785a919dd072e25081fd0f720124053850f0a12174c0e588af11c2227c44483490d3a170c32f8ce90682219a0e5c4a103fa080c16780e30ec61e1c443865f0cf222b420c8bd310bd06c605b8053014e06c40ee824709421ee40fe82cf01c61d8c3c3865f0cf2369420c828b1bda1eac0e5869710ee2f4c46641cb9b5e1d3c11681ca8517170c6c84247814e012402980b70362077428785091146078432f888f10e6177432683370b960d642878501121619ec3d788c9058a241c2da86a713b9077646f84a10f7207f447088e5055e1f7c36f84d50b86139c20c8cff106d06c647480b700a60124053850f0a121404009890f115606c43dc828b122e174c32f8141083e24742da88831b1e16a411683351a0e33e43608c6119ce138c0ee89970626321a05bc05305e202dc12380f91bb6203a123c247014e0fb41618917118236b41a48d3101e6203c441806b091e2cdc4968c8e858723041a4825106f1091e02488aa81ef03e43fb40b7814e014c1788049016e03dc12385cb10ba01f407c89810fed091e20e84c907da344c18c869511220cdc42e8db1110903de0538049083a226c07b88a9058503de22485090b82170c2e588a510ba0054128869b00fa2e7c123821d08fa0bcc6e940b780a60bc405b80a68177197c43f40b7883a13241f6832f066219344b2864d065e0c7420e84c909b6170c05b848f0172138438a877f096a19dc1d3865f017502de197831d06b6122c1d3841d0992136c27087150efe1e0c25a86e31b3611bc03580b7130203dc1a987f286b70d6c3788809058a1fea1adc7f310ee12e44314331863a078432f8858865f0cb418e841d0992197c079812f0fe601ac24784e10efe1b8c2048d9b0b8602ee05d8862863b107426485cb058619ec18c88cb15c6) (ReplayFast.packedGroup 6 0x14c0918c97061e0b6c4d0412381923032029c053046d02de5c182bd00c215f462f874b1b01012602980c907e62d9c0778a8b164a2bf458d85cb19c601240ca8c7e80a7048c1288cbf192e02dc0e480c700a631fa063cbe901de031c0ec81d319c6083c627423787a2086611b821915b90fbe2118b3508522d1a1f3c76b01f50f8e40288030e960e741f38ccc874f243c1f141cf962622d445b8b0d0e960e740e7412386ae3324091833b074e2a2a0c2c143030e06140bd817319b62f1c6118c4f0a4634345e481f487c724345ae874b073a0f8c666433b960e2bcc19d8ac487cf25ac4ba8962832b065454543e396da0e4459f43618606210211ecb5916d60e4459e41cf86c22c7a0e4c1c9039a073c11e43e189a21a3206bc0d7196d0f462dd8ce1050b0f445b9828516b50f461e88a550b5228d21e8c5ab0b5e2d5a1e7c4ff11cd06be0d78982876b0d044c143ab875625ec2d7896c875716ac2d6896e87530ea42d585ad162d0ea659385af16290e9e19f834115a50d0e20f8342847b338c11e8be8872f004c03f82c502690c1e2678306857b093c15e4395899e10c21c9c4870d21068623b81a083af05540eb419f803e067a16cc315013501661c4805882470b64091438780ce1c0a1c1c52313f9072e2e5845b03950b7e1338790859325e41f6841b05bd0a9e16482a683b7076c6f580c086f7172c22d8d2886f32a8c570812113790dd6208801285930afc16489a8853716a414d40838026020a1b0c39119990cde19c833714e50d6e2b78bab00010d4e57989c902422b1216cc33906662a0a15ec57d19ed0a9e4ab82bd12450a6e21585f6850b16b406041db9bd616b45b7412f85d2369a07bc34d05b20dda06dc225050900ce07b8b1103b62c045aa833300662d3446e88d9025e0324077806b01b625a445c898516ce2cb42d98b45096e2d4206dc0f701b504be07b8b1116aa00cc5a68adf0c9a2d4c26580f9025e25a207bcb5500662d3407b896907e62b7c3268b53099604be097832d017a2d540ed8b010cfe00cc5a688dd11b20d6c45c8b6706a61c5207bcb5503b62c0446e88d907e62b7c19e80b905362d4423c82c70e9215743ee856d1612047c6988aa106fe26ec172824b01ee063c056876685372d540ed8b0107e62b7c19e864d00662d34247867f11ba23645a984cb13061c543ee84190ada34c41748aa11b4e0dfc5a789bb084a092c5e88b4483b7076c46e88d906920caa0edcb1116aa197c550829b16a5036e0198b4d01f22c42019c36111ba23645aa81db16221a7434f8b51169e192426a803307e627d44b48adf1602125416380b90e260cf423c87dd0aba158c2ad856d13760a7c17280eb023e028404d80db06e6371a0edcb5316aa0a9c0ed8b50854f2d4c5aa82a715be07e43ee875306b20d8432986a30dd62cb44c489bb16a6237446c829b15421104120807d179d0d8656e88dd11b21dca1adc8dd11b2122c2478b2d117225a21a9cc8116590a9e6d8829b1541076e26a84a11a56139c5a78437168a170c0ed429b83b617042e285cb169e0cbc5a241db83b60d4c5a641db91ba23640ed89690946183a0edc9d5168a1d8c59683a703b61f7c330867b09260a9c20c829a83b719ec0fc869315be0cb40ed429b9bba1e1c14d896909420b2c5a843538cf6237446c84cb01f225a405e835311722d9c3498b2d168a284c3f0429b8f0e0d6c23a866905350d6e1918a32854f101420584b300d61f2c07780c915bd0a6e33d86930fc619bc1b682210fbe19843ed820b0ec62cb44ea8b45074e135446e88d711b623641ac84e7054e2f3c25085df00d601f45a8840d15422fd438b8631095a0fc4112855f05361a321a9c32d025d0d0e2e1867b09a216a41f68ded0ea21f3461c42878212043c14342e18b9e0b8219ac73b17390cc65e38c2302c2336a197c07f0fae188a02fc05f094e13946488c66864f0b943db432582a207f60e986d703f90c760168549175d0b161c682c486330a5c11d431382e215546de43038e520c0c5fb8c968607286c0d98c1085eb0e2c1c6840f00250bce31482f305ea06cc0e08c0685eb303c0dd8bfe85e718a45be81c3143d0bc60c08d68859f1c745208a31084e288a08dc59102350b161c58013058710e420842af81061d0a154c42919a5035615480d301aa2eb2154cb9301b22faa153c4e715aa13aa14dc52509f104de1768061026d0a2e2278688850b08cc11789a284db133c33d82cb0c9218d434589e88227012c089854a84b703644a24239894a0f8a0dac1b5039a023412d823884b32f3400c42478936091c31f866c833b067434442478a6a14cc22e40a5886e0292095c0310a92074c095423d84be313a116c43716f108ae1a9898a8453076411c421582a207f2011c3b70045083e2ab8213028108060b78d5e83fb152469c41f58a46052c2a4856a83db08f407c800083c707546e241b18dce37420d4c013035210e40d841dd8996123419387a08363004c1c6838b0a5906a607f88730352217c00980f91b9a1fca0d4c01300fe005407941a188fa374a0cfc527072d03d626480f4811b06d4046419b84260a9a011c52b0045057e0bb8d72826b2dc400940ff9b2e004a07bc0b90f2901e634d836080ab015403c40e3816a1eca05dc4d70f3502de00a8356816736045eb882e814f085414d408d839a))) (q (ReplayFast.packedGroup 6 0x325c66a8cdb0be62f1c30f811080bf1edc0a1853d192e0bc40b88c4f0a9a338c2f581e303aa18f4384830f047501763db82eb028614f464b8bc701162fa402e8cdb00be338c03b83bb087e16ea03bcbc7199a362402a405f8bfa097202ec53d0f6e182417881710e32097465b8381061e077c10d825a80ab007c290804f9ab22eac6a84049992e2f1c5c68c23003a05640278cd50092336c2f983c90a460c74627810b00aa0f941c48d810a7602cc05d847b075e0ec40d280af06020e8404f862b0a3101560248cdb178e308c00e804f19aa0f2464b81590a4617cc18e8c4f105e015402e8be9024a0c0a024c04f1846325c5e3853100ee017c2988cd5009216e412e859719c6263c2f580fa80ef14c40278bc700ba017e3d3830280bb335406184df106620c45e882ce809f2f1c64b8c2302b200740458be9009e336c29180550a7620bc1db843f1ab2097406386ce80ab308c2918bc70052325c0ac801d199a36246ac81010d8a1b3c181863d0e6208546a88c4f023a338a027cc23192e14c430483d90b720974666859919c614bc63f830306ba1962024c1590afa04a2007c00f011e003c6708c970092042402781430122359c66d862102a205946278cb7006e1ab413d8da509f609bc00c81a1013d013e64b8ce1012233542f88d6719b6188402780611a9e01744df404f877633341fa89cc8093325c0078b8d184601240a1815702b6051465b8cdb189e00dc0bc862705561cbc16e80648093338464b8c23037e14a4007802b012204a466a80610be201243108a29084e28da024cc9707ba0624666802500a9009e2ab8209012d003e5e38027009205f466d804f028605540b482931a9e1ab46278cb719ca333427d862504de09ec1c2801f01ca31fc6588bf317d20414033809900ee00a4007404f82fa04245e38ce1009e024c1f283890d7212641f4874a809f024c0448cd517d200a40734049804e2f1c0158c970092050c0b38d6919b5012664b8109178e33840278257019a336c2f7851d02420edc67b8da500920f9402f86b9075602d407180d717e5012664b808b17d2048c671875f041a33241be83630091048e6a881d90f3a1cc43668711000203e411d412199c2336c28e8c970bde095c5e383bb199a362400f831d189e047430c8b310b5e2d02066cc9719c20bc46b4817105d6313c01680cd19aa17c4073857d022332dc1c0830f01b22582073c3bb0186333400f8745033d03360168cb7192e0f640458ccd17d20e0400f81d3061e0364025895f0d9a16b4387823a809f325c5e38ce1009e336c2f780e719aa188406683e50d72126410880fb946e107452140e799c2336c28e8c970bde039c1db808b17d20a540da8c4f18fe04746718d51052e08a2073cc9719c2336c2f783bb1b12022c5f48295036a313c63f811d0c3228a2066c3bb018633341fa8a2080a300b408b81e2809f0bc41c0830f000d009e5e38ce10056308c0138c97009e00740df815900a21bb436683b70a52033466a85f1000203e408840cd803a06fc0ac80510dda1b341db80cc809f2f1c013804e819b3564073408d81b20002027c02b1846325c0ac8ce1037e014437686cd0dce1c2c02786e51ac6033463f808d01cf022c5f440cd992e06fc0ac80510dce1c2c37686cd0a520074015808b17d200a402580f9022208d42f281c70ebe338a02ac30f0221013e64b8ce119aa17c406181ec804f308c5e38ce1171a009c0dc8c7f009e050c198814902ba313c65b855503e6057c0d380e702760a9435e404f99c2308c01381b918fe2f1c02a80cd076e06e463f811519c614a400e841901122fa468e80290806013436286cf0c7a1d1c3988d4b085e013c62785af19b605d44e14055819a0454671810d19c210642f180c305ea03ec666839f073a1e2427e8617035626e402a874a81f7030c6718ce10bc60fd44d9824f1661009e01380cd81263352027c5e11a99009e6118bc7171a10640668ccd004e050c198814902ba1e2429a83db07aa313c65b804f0aaa06840058663055a160c12483fe804f14a45e3801d00a21bb437786cd0e6203ec27d85350a7e336c67283c90bda075c2b581a3009a313c2a38cb7004e338c0c2897081f72f1c1cf83b7009a00a40448be8819b308c2948bc7003a07dc0cf40c78e62354467140c387920f0c66d8789199902de331800881570a4438f402b843200aa02ec3f51999012600385bb07523382015c04907a20e6c0f0865f005604e4627805d015609445e040ab95ae2a2c09089ae80bb197c0f0839b0272313c1bc805d024602f4606405d83c2197c1cd8139189e0d4c1538123066e08841b687330e6a0c2c105819513e60b8c578402b8092197c1cb81e107360f445c58b8f0286093c5e08c97016e073c1d3830f06d602ac066830900ba0bdc07d839d178e1b84666801f07ce1b24061823d092236241de804b0c9a00ac39340ab83c2197c1cb824f192e0e6c5e080b7039e0d8c66480c7074e0f8c05581c8818f325c21c807f17a2031c43841c99a3e08944f940ab8c9a02e40e48aa310e22ab454a874b01562ada0e4c225146a29040e58a26832b07e4561812103f2271a055c4850155048e4d08c9681872b845748ada80a72c4c58f83911619012611b8545046e0e6c02482491a6201f46d8892f058a030c00c8d7902120d82024c2370092) (q (ReplayFast.packedGroup 6 0x2ed404180f2819301ac26a80c9015a03c42508d2b09ce10dc049808b01fe0bfc0f740f1909621341e240df80d6032453284a110a6215457b40c981920b2c06f80f1141a01ac07b84d5018207840758ccf13f503c603580f709aa03041ca87d50dd2366407540df81920b2c03580c101ee09b41af8392819301ac06480df1b6e1fbc07b84d5018203ac0af82d881bf194c1ac806b14be24fa064c06b1b6e01ac060893f12560ccc18f81da80d7037c49b88411086032403580ef81f60402035c0df126e032450280c10cfa03c42308033099e210442182e91b4e29541f980dd13e6296c15b81a3035e28d414281110c9a17143ed87df04161b7c5cb868901de01ac03f866481df03bc059847508fa10640ca40f194ae03c41cd884110861ac2078c84110860ca41cd80df126e210442180f1065a0304095801907661e444f9825501720b1c32582d30ab104ae42088430c6a046401940df908202c4095812501bd03264208843033e03244f9419f9082210c05c865f0f8a0adc19580c100660cb41a48a5b000e07a40fc864d033e0afc3ee8129072615b452b829f03da0bb408f86a70af604940c741ed800e03040fd89f314b607b4176830e83db04a40cf865f056d07a6420884306523032095c2dd13e60bbc52b864b05ce001c15d884110860c2412c80c1006630941838a0481930ecc064822b0255011606083430b86011401941db81820fac07b41578a06145405883090c8a0a1a08cc39b0e9503de0198699076e0462019c03314961354075883f107a01e605683c4806700cc49a8b0300f200ce4c0806b107e20f445c807f144a00cc0d282c9147d01e649a8a5300f22894249883f107a0694019842709c21dfc185832b0182373c196898313e101e63b18a4b034a00cc6dc8935091e01e40f48a3f083a0fb449287810e9a03dc21f81db07f903de3b18a4b091e28fc49287810e9a1dfc3718157083a025403583f90f3e0e3c1d28239149e03dc06041e980f20eb423a8b6680f3023c03c81e9147d01e63b18a4b018207b421f807901ee293a0f6c763149600cc0608a4d053a294a0abc251149a09144ed85c704421e1436f829b018103de24680f704a207dc52687c709ea34640ab8425144a07b451f40f7907e20f424684cb01ee03741958a53142a276c196867b0e2a00cc68a841917a228fa0f6c1ed0f061d4c0f481f7891a092c1288129149a0f4c1f989f083db12340f48251149a323c01941e9886a20fc41e8bd082af055c01941cf8442073c0eb41b384ae06cc0e08c8883bf37640ef8c2d0376302a0efc1b70386322209dc13b193632842f18ca2827704ec2f685e7194904ee09d8c9c83af33d42f585f11a05073e2f485f319f1072e0dd8bda81ab035441681bb053107260d382f2837314dc69d41b5859a0e4a0d7c67b13061a4c34b85c514e506762d4819d191d016e02d83e8813b0a2404e828283470cec0d1833d1505069626484c70065068e1a0833a833f0dfc1a083651305065631786870bea19ca0c4c4a70b0d06162e287ba82cb142428785d505e9057e19680a10359055e2138d20828f043c084828281bb0d3c06e413b8bc2327a090c13b0856048209dc96d084a259a09cc57919ed04ae1a884f104c60c5a02ec17700b902ce0598bce816f02cc19440b5816a02da024c167009104960488087016607ba091c155063902160a8812a810702140414121883a25ca088c24b0325039e2e8832e817b02f40588991018a0b742c280df0572039a082c341035d0406194892e81f70ecc1e240d781de035c07940e79b620e5c2c6408181022efa072c22704622672071c4fd17a90336079808b019903765da82ae81af03241ab40cd89aa03c423a84e68197135413c40c78b7e0e72061c029023502ee07c89aa816f2cbc59d8b5708362d8a05acb2b07dd02ce1c5838d06e900e60ea86d703c500d601a8038815f30840dc8c7c8133026466b407580ea334204fc0b50d71026660e81b918f1025e5ee81b917c501d663b81b9183501966b486ad05d219041a2405f878e356202ec5550cd602da02acd47001901261e3805480570edc1e187891995004611d870d0d923512007c02b001e012404780108093004464b80490f6e359c0a1816f02fe336c6278091010e33545f4830f0be607f2024cc970022308c0488cd5010e2fa402483b700c201740a38cdb0be6056c032830302510176030808717d233546118c9719c634742f5840300ba336c30f815b1381017617a80571846325c5c683d707be01740ab8145196e313c31382d50216032c23f40498022021c5f4809119aa308c64b882f199a017c0a38cdb0be6056c1e0806518fe0c0c0e6804880cb008408e81c70706313a02fc05f0c3e16ea02fc2f51846325c02e814302ae051465b8c4f021600dc0bc801900ca0a9406e873c80bb335464b8ce30bd6021c5f48075192e31fc1818d34809328743738d5480232f1c024805d0f6e05f429e816b02f6336c0088c4f196e338c0498cd50bce0224175824f04822fa406c81e9129d01760248bc71846007402e8cd500be336c19883c90a4602245f4802900ef35d4026405f8746012202ec09300932f1c024805d19aa017c03b83e516f616ec2c9861e80ef017466a8bc700be336c1e48c970be61edc17581430a7a0eec666801f0a420c74627816d0e82) (ReplayFast.packedGroup 6 0xd5a088c13b039e17bc0eb40ff8a420f1c091402f92fa03fc4ad81e10d2e197c4a7802f12c225ec1da87db041619ec4b68b91000d03fe40380cf12da04040178961066619fc03f89731a2a01f44a7402f92f6066408081110242001c1d5896d1a6200bc4a7895b064203fa088c64d0202132c33d88071a6203844a7897706820a82082c4df0203018c07dc101033203ea080c0fb16e634c45608b57050a040407f8b74820303ec5b98007120a0c845828349015103fe08283e081f7001c5918b7306461a9c00740f79bb623ec54b86aa81eb2574190897e81df03a4261401380260f12070c0130231037600980dc81bf004c35840cf802607ba066c0130ecd026e009809a8197004c3a540c980261d0a060c0130e7102fe0098d1a817b004c28c401980260062031c01300f20e641cd80630d6102e605c8c29036e321205cc1c303763012059c1c9000d02c618883768153004c19540a184a216ea03cc0890126032a035c2f3000d018e00380458a2204340848503002f16f41794013802e1f3c23a8b670025005e035801700260e3403c8063008a22fc45e88b3115e18d407a88ad01522b9435285c1014102a603c8045117e005c45e88b30c6a22bc28985010c8a143c2da86ab09e622ea022c0a9035202c400b80790d56140428785b5008a001c6d1832319c1011602280628163004c1c58dc28153071c1cb40a180c6005c28985010c8a004c1c48cf3014234040ee843318e102861c480170a2614043228cf30a1e0fd42de8d0880c723e448580171212004c1c688df00fe1c1c16288c9079a241a022c0130716011448080170d42245428785010b6e004c1c48da511ca33c4215839119fa10d44684017871a0e2c0098cc5002e018c6c9408181520da41b58cb4802f004c1c6850f002e145c1c580810356020c20b820d0c85020600380130a020bcc35686af05d6118417680a100f201ac04080b1116e22bc45688b3034a0aa43ab858a816308cc054cc9306ce3232050c07900d602042d688af06aa237a040c07900d6018c45d8305120d01e60318d31026a022c0b2406b81fe018e1c58013008b370c1cb40338386304200ac1b304ae31a40dd8ca6800f018c0358015008a137c42a8853127e299407c8079000e046406089fb006618d40c98111147a0b941c080f50d420284517406b802a0114058885510a629940708c91147a28bc01980f50c6a0302031c06301620a3417780a918da02fc00a862c80c7011423080330906131c00a893f01f201e400389fb05d203040978111032629841bb8a3d191e0d243c08a0d0e9a15c4105867d00d6018c22987a50c5e0e3c09b8a2e80f3005442a885301f501ae00a80c1147a0114265801514c22ce421583fb104e0a2a00ac0150f8a00ca00ac06b01020054003804501f21fbc3f6807880d702040358015000e011407584bf063603e43f782df0789020603586f1072e376c612815704b101ae00a80bd008a005400380f90fde1fb407740638906131c0ce401587e6018c00a864d00d61dfc18580c113060ed43dd832d005e02cc2e180811a62277a059cd3113b101ae022826100c6120c059806b191e10940178a3080d7011451b802f00d502ce00a8063069202060c982e5093901ae4928a42802b018c00a869704a2030403580b9025e27da035c9ed008a120c49280b2802b01ac4f6801513d601142418c8f0efe0c2c0608045053a1eec0c289ef0b8202044e7406b80c627b400a89eb008a191c32489f7018201ac34b829d016700bc4f7406b894a094421f869b0af204e430f859315b1018e031806b13ce02cc19f8d31139d02ce031806b0d2e030400a89eb089a02840978db9025227dc0da892880d7011424184c70c9a01ac0598a07067a2ef420e8a36816719340228483098e113426f80b3067a2ef40c980a10e3902ce060867b0c9a011424184c701661c5420e8a00816734c45af406b802a011424184c7016613843bf830b0e26281c4ff8251087e01aa059c419016621144248a4302222f42059c419002a11341288d31072e064c0508a2310622f42050c251170615f403086b9032101ae415882917a2280a031c06313ce01142418d31139e1cac3f084f5191e27b2031c0c10cf6018c32680450906131c6988b5f0e2a10ac50040638c9a011424184c7067a2ef420c842b084a28c441a811100fe02ca00ac3f30182011426380630b161dfc18586e3008a0054395877713ce00bc4f6829d13dd00566988045139e00540e88dbf01e5018e0228483098e018c47d80a104a2030431a80f50172098403580c9126101ae32487650ae20c2c3df806a8193106431a84430d6a114406783b90b4d02e6324877f0f060c2c3a9806b80d60aec4f440a180c6011424184c704a2030433d80a1109621341f98d3113ee278432683410e2a2b8c20c8bd114890286097806280d735b42e6406380c6028402287a5146d018e02284c70906018c52e8a37084e13843bf830b088606640f3864d018224e41da80b913be1a043058a4280c70d6402284df00c628da022c06b008a0cb4066404580d6032400384d50ce201ac064800709aa03ac0508699040613dc4ea803301be299451c8a5d008a291206fc06b0d3203040d68a3d079a2982064c06b09aa03ac34c80c101be19ec06482b706720e5c4ea839b0d6220d41bd883881e3)))) (q (q (ReplayFast.packedGroup 6 0x356436286d100e5010e110800100b60094053861b1bae01066b4806a8003002c66580d5178a0094220843f0222338466b86150c060f1c2908c9319ba059c4db8d510f3a1b3401f80bb000100f60058ccb01aa2f1402d803d17ce01040888ce119ae185430180eb1925010602d803d01aa025406a8bc50016332c66883c300b600f45f38043004a08841288249000e3384309860519ae0f9466e8623080626d45488b0b02c205a40f580ac801703545e28025013e335c0058d4f0112024c60f8be719a200740b0852300520f2403b400b813e016c0858025013a002c020861b014e066c05f40418016016c085843f01960e72005c0d5013e016c0218041001610fc3e2839c8017002c5e2409d81aa2f1404f8cd71926059c02d8025013a010c02080a10017002c60f80e500d5002e1dd86b90162002a050ccb501aa2f1402d810b004a106421f839d19c200fc0608be50eb1027604e8d6f027e186c27d843f073d02760858d4f003202742ce82650501027e02d8025013e357403e80d5022233843098094813f0444670861301aa04bc02d408782c6056465a82f1183d01c60508cc680b7313402d80d51789016e02d814f029205546498c1f02fa335a02dc07100b60edc0438ccb0776307c3c48cd70792148c6688ce10c063374045827117cd021e2ef80ff0786335c0888cd080e3007c00e801b1996307c04f8bf080b700b42ef804d0d9e1cc402d8cd703ea048c0518c1f0a3e337c13e82770b29016e67086010c2633740288c92804b093c02d807119ae15f42bb839f1996044466880d5178a0f0c60f80250af601ac649809b02862e1c04a8d3319ba01446268177040e00f469f85a301960372038c24f00b6021c038806a810f15740438be7049e016c0358c1f1926026c5e2818d01ca047421f8cdd0092332c1cf8bb709fa032c09981aa810f093c02d806b010e022c05e41118c22338202dc05b000d03a60bf808080b7093c64985df0222335c02d8bc5010e05bc0bf8be7189a0204192405b8222335c2ef805b199603fc0748c4c80b70444127809b0d720eec21f849900b6032a074c11119ae093c64980e9011633845f3860301d503a600f811119ae0f1c092824f1926050c2ef861b023a31ec0748be702560ecc12f40e9839a03a2092c111049e324c2ef8225023231340b680808233011c66b8143023e152407f8103031e332c37d83bb0e620edc13e856b0a3e337a088c24f1926050c2be8d6702e21e245e28c4d199600b400f8ce10c02184466e8cd103c60f0c08b40ed876e0f1c1cf8cca81d7012466e40e98476350c6ac40e5803a33442ef8cd70c360f242918123023a3132070c03f0701036e06d80e5151a088c4d8401186d6004206ec5a1165203bc14440d5811e04ea059c03f0d4d029669780a509cd02c6239899280e304340924063802e026c054400580e20014039403f807e005c07980630162026c06e80b30c722eea05ec0e90129018e031827b025200fa031c0f306ee0d3c0798377007e0d240d3403f81e6005c04d80cf000e03cc00b813906ee0d3c1a6814100d6022c47d839b0222026c00980e101da01fc03180df01aa03ac3c8826b007e13ec27e85370bba186c08c403f80d6026c356818f028e02f401f8601042d051e2b981970aea12aa088c06b01360c4c107861b022200bc06f80d48283005c079813b8136049209cc0f3002e01ac13d809b04de02ba096cc9319ae17a466e412986e208fc27e806901d609bc35e410f8bda17cc64940b181e602c4087812904e60dda094c0f306220d3c059410f81e6005c03540b1802e02c41b8810f015102c6079806b016203cc03580b300d214341a58b208233044401740e99a66186a05cc42b025102be3c88012815b0714382836c814700b408b812c814308343af409b82120434035409982de163a02bc0b900ae06ec0e18c0881070a8c152821e80af02bc05c403f897a169201dc099007605840a5813a807700ec01f815502722e7201fcbf903760cd40b0814b174900ee5fe8c2902aa2e8201bcd090cae341201ac59f0b2601aa010c5110b79005e0508035064e001c01f803b006a015c1b88017021a008404385bb0bf6087401b80de80af00ec02b8017021a00842dd860d012a02b40414017806a0dc401d8007002e026a02bc007006a0c9c01fc37d1b0a0c0a01dc0eb007e00ec05185bb1b0a008408686bd06fa183404a8267010500fe01a803b01460b942dd8d831b0a008404380eb197e1af42fd821d054a163a01dc035064e00ec01f8371176900fe18180068077001c00b8012806b16ec1218d830d3e183434d860701e600ec0a3849d1a620d34009812507360504225818f0f6e00d201dc5390b7a00ec3e28b288077369c2dd4035879e360c47d8377051203a408c81470f8a037c141803f006a02541f284ab007500d602b84ab006900fe1598650807700ec01f847f05621942079c373011203ca09dcba9174a06ec5d1413783e2271204bc30d012e070c09b407580ea04ec0dd81c3180504ee64181b7184d04e65cd81bb174104de0e5830c826b335c5e28169196902e66438cdd036e30aa04cc0b9013102ce37a80b281ff007c07f40ab82a602aa095c10b025504be01e8094802f140c0848511002d04ae01e8018825310a4586412181f61d7458a411987422dea062c2df018a) (q (ReplayFast.packedGroup 6 0x307c00c8025804600440008252804700440798ce0803300440478bc5003a00bc5f38029012633440a18241030e00940b9875f19ae313463d85490792045c69e40118002324c0118cdd0032009c0a18011189a00b460f806b00562f140c6818b003a01441db8ce10cce038c0d5402d804e050c008803118990046013801102da0384013801102da00b400c802f17ce324c0118cdd03b200040408a8c802300ac5e28027028600640178be71926008c66e8c1f00d600740088cd70092148c665804f076e283c1cf4011805a0044013402d805e2f9c0158bc5004e0064649802319ba07645c3812d19c205c40bb806b196a00fc04080d9128a261c2d1863901dd00ae01a80278032324c0008ce1007e036c0034019813600bc013806b0032313410280c8803300ac0138c1f0046337464980190bd633440488bc5003a0564670812d0002014401683b701b2161c3338cb48057009c60f8023003204b466e8c930bd633441ec8ccb0a5e02445e2801d02b200bc5f38029005609c4626402b983e00740bb8cb501b235d40254019804e00ac00c8011983e00d45e2801d005e2f9c01481431926008c66e81d90002004465a8177189a00e401680f902010066013802b006a026c0178bcb0ed2006201ac09b005e1da4066402b804e307c0118cdd192600bc5f380010056335c0ad803519a2100c4e08bbf082a104c4dc8471097a26fc21384e701f500d660f85231926056c0118cdd005e2f9c0ec8001170a2e245c3841901222f14014801d009200446658cb5137e0fec3a8804f076e0f2c1df80ed073a1e4c27d8cdf006a012c06980d117e219dc22c84570c8e19544e58085048e313401f81a1014a1a9a01ac15b03621b1a015c027183e00bc5f38c93004633740ec8001006a03545e28029003a00ac1ec8ccb002214bc65a803d0b0e0edc03b403d8cce3382015ccdd005e2f9c0008cd1080627045df802b137100d60138c1f192605140ac8c4d178a36c40bc40279926009c6268031028605446b48cd6806300bc5f380311926008c66e8d4b0df21b3401a85eb025a35a46688181030632d45e283d91996007c6a24035805e2f9c0118cdd1a9618f43848c9303b208ec01a80e9007a0bc4040403d978a00bc5f38c93004633740ec8040806b324c0178be70002353c6b486ad19ae146c2a0808519be194c09b402780463374649802f17ce00044cc8cd7025a009c0b38bc5012233446708403007e00d43cc8bbf163a08bc0034035800203da013c023133204b466b802f17ce324c66e8027006a2f1402483bb199500d6000809102de33444dc8d4f0782332a013c023133204b466b8cdd192600bc5f38001177e009c6a789c11996100c0248cd101222f12013c3b7004604b466b802f17ce324c66e81d9000201840b68131178a32d434b802705820b1c6b8823a804f0d6c2b782bf0631008e0118c4d004e266466b8027004631342ab8035013236c4100403580463134017809b006a084c06440359926009c0008023189a047463d8bc5005e02542ec8167005e2f9c0148067039a100421a806f07761b4c66586c9003e017a013c023189a0004013806a804700f46498023029e05145e28d67183d008e01e8023178a359c035803500d2197c3af4023807a153c0178be700620004023809507b2332c00f80230096036465a82f100d600d43af85d3045a338401f8d7a804700f40178047012a0f64665854f17ce324c0e9803100021b143688023006a01cc20085d2804700bc5f380311926074c362863d024e1b2c39286c70e7e011c08f800105e235a465a808101b20a3c02182d7195e2fc432982771a6e008c66f40438a6e053c0178be703a600c4000827f04ea337c657828f024e1bcc37b86f91ab61c94366810705a2000c32985811ab100f60178be71926335c01e8c7b02a215241c3404199ae03fc66581191a9d00f666b8c93007a0d8c038403d805e2f9c10a86f70c6e0004670803f01fa137c353402f811600ba016c14f005a0754089402f807a00bc3b180c6805f338401f80010d520224670803f19a20004020802f021e335c33380810172016a017c0fb005e2c3c2138b14808300f40448ce1007e334464980010086335c2f980408087338401f8c9301360f74333857f178a32d4040805901b2058c490403d8112338401f8cd1192600f42f5810f19ba335c021805300f615fc33380a7196a0204626814d135a10ac4d7407b8086338401f80010d51014e0218cd1011200f40878cd719963384000805280b710b45894053807e026c05a807b01961aa43338081085a014a021ccd1011200f40878cd7192617ac66e80010ec61e340dc8d3300d500f66708cd1000200f43b1803f008303ec017807f024100be07c80f7005d00f66688001007a01fc05a403d80020412012ccdd0286334466b8c650792151c29181230ad631343ce81730d9a023465a400b81b2034c65a827b17e100060208c930112016c012803d0082324c1248d5719ba04f4282800b01aa00046f383e5178a332c66883c317ce0b842018a9103ca06ac63d404181aa2f140058ccb000233441e1803d003e016c012822100862f9c04f8d5d010e18741048040813f2f140148221199633441e1801f19ae186c0b38d571ab2071c10486c518f61b4404ec06700d9021e01486011aba33740e38403010e) (ReplayFast.packedGroup 4 0x440178be70002023c0498bc519a200a4011800502fa335c001814302aa04d41298c4d04de07cc13481ff18f60bf408d8cdc800700440478bc5000a05f466b80090006006c00f8bf1199609ec13f82750a8632d466f8caf1afe002c32b824d18990026008809319a2023c5e2800502fa335c1e48023005e2f9c0148001009a1b1431e80091a9e094c1f281c71372040c63281ff189900260178be70022023c5e2802901263344002817d19ae0f2402686c50c7a05ec0b58cb5189a028c2a480ab051e34f46638caf18f60c446a94005801200440028cb5011e2f1460f801d005e2f9c014815d1a8a1b1c37386c50c7a37440068cd709de05d46268d4b1a7a337408a8c7a801300940088005196a023c5e28c1f003a00bc5f3802902ba351436286d1038e002404e8c7a801300440028cb5011e2f1460f801d005e2f9c014815d1a8a1b1431e811503e633746a58c4c800b004460f809319a200bc5f38027038e002400c8c4d005631ec08a8cdd0806352c37c86d5000900ae008808f178a002400c8c4d038e00bc5f38067003a00a41c384ef00da0154369401980220004085826901e1002600880190046024c668808f178a00bc5f38001170e05240b08c4d19ae07cc13481ff0aaa31ec66e80c305f60bf404182b500ba00240c482f8804f))) (q (ReplayFast.packedGroup 3 0x40624005800a00ec40d4009800201fc00480e701ad002603f843916ce11ec16180b709820c6a002c09700ea100c02b40038a060082000c003000a005c01f8007070200040318015068e0b946bb4003800a000c1b783150151000e002803f1bd1000600480030002308a001c0030379002664b8003194d00060df8000800b005c0058109000a09bc13d80ae800b0014128800500160024079800718ea003c047800c801f00140be80f3000e011c06c800f0b36092c1498065075600dc07a400d800e003c5d981bb17b1002e004800501e6077c0034009800a09140d34005807e001c00a8d31034d000e0e080328003) (q (ReplayFast.packedGroup 1 0x33c054801300fa0002001c10d0212042c00380450006002c0478093011201e40598009049e181430980048003037c000400b8212043400181de8003) (ReplayFast.packedGroup 0 0x39b0006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23382 : (runProg 6 (evenMask 217) (s23382,get4 s23382 0) p23382).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1.H3 := by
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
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
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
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
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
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
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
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
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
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
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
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
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1436 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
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
  have Z1469 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1583 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1585 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1587 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1590 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1593 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1612 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1615 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1628 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1633 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1637 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1639 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1642 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1838 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1851 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1857 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1883 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1898 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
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
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2095 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2199 := (m.upC 41 1 [45, 33, 9] (by decide))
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
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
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
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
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
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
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
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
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
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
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
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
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
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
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
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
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
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3918 := (m.poolC true [22] [16, 32] 0 1 (by decide))
  have Z3919 := (m.poolC true [22] [16, 32] 1 0 (by decide))
  have Z3954 := (m.poolC true [47] [16, 32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4625 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4627 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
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
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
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
  have Z5523 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z6005 := (m.poolC false [3, 39] [40] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6545 := (m.poolC false [27, 39] [40] 0 0 (by decide))
  have Z6565 := (m.poolC false [27, 63] [40] 0 0 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6585 := (m.poolC false [29, 53] [40] 0 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6587 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [18, 24, 30] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [18, 30, 53] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [18, 30, 57] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [30, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h8 h16 h64 h70 h72 h78 h79 h90 h94 h126 h127
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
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
  have u15 := (R u79 Z724 79)
  have u80 := (R u16 Z777 16)
  have u26 := (R u90 Z1307 90)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u109 (R u107 (R u79 Z2421 79) 107) 109)
  have u49 := Z2488
  have u113 := Z2489
  have u77 := (R u109 (R u79 (R u78 Z648 78) 79) 109)
  have good : Claims4 f s23382 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4100,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1182,(R (R Z5456 u86 86) u102 102),Z1182,Z1182⟩,⟨Z1996,(R Z7414 u94 94),Z1996,Z1996⟩,Z2871⟩,⟨⟨(R u72 Z336 72),(R Z4418 u127 127),(R u72 Z336 72),(R u72 Z336 72)⟩,⟨(R (R u90 Z1354 90) u94 94),Z5536,(R (R u90 Z1354 90) u94 94),(R (R u90 Z1354 90) u94 94)⟩,⟨Z2242,Z7608,Z2242,Z2242⟩,(R u109 Z3150 109)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4688 u126 126),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1469,(R Z5726 u102 102),Z1469,Z1469⟩,⟨(R u113 Z2509 113),(R Z7842 u64 64),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3521⟩,⟨⟨Z1030,(R Z5313 u86 86),Z1030,Z1030⟩,⟨(R (R Z1677 u80 80) u94 94),(R Z6565 u64 64),(R (R Z1677 u80 80) u94 94),(R (R Z1677 u80 80) u94 94)⟩,Z2675,Z3759⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4304,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1201,(R (R Z5473 u86 86) u102 102),Z1201,Z1201⟩,⟨Z2054,(R Z7458 u94 94),Z2054,Z2054⟩,Z2892⟩,⟨⟨Z459,Z4528,Z459,Z459⟩,⟨Z1386,(R Z5560 u102 102),Z1386,Z1386⟩,⟨(R u107 Z2274 107),Z7678,(R u107 Z2274 107),(R u107 Z2274 107)⟩,(R (R Z3311 u126 126) u127 127)⟩,⟨⟨Z941,Z4942,Z941,Z941⟩,⟨Z1528,Z5775,Z1528,Z1528⟩,(R u49 Z2525 49),Z3581⟩,⟨⟨Z1067,Z5335,Z1067,Z1067⟩,⟨(R Z1781 u66 66),Z6789,(R Z1781 u66 66),(R Z1781 u66 66)⟩,(R u113 Z2725 113),Z3810⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4350 u86 86),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u72 Z1233 72),(R Z5489 u86 86),(R u72 Z1233 72),(R u72 Z1233 72)⟩,⟨(R u72 Z2095 72),Z7514,(R u72 Z2095 72),(R u72 Z2095 72)⟩,(R u90 Z2987 90)⟩,⟨⟨(R u107 Z548 107),(R Z4588 u127 127),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1420,Z5577,Z1420,Z1420⟩,⟨(R u109 Z2325 109),(R Z7765 u64 64),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3337⟩,⟨⟨Z988,Z4967,Z988,Z988⟩,⟨Z1590,(R Z5812 u126 126),Z1590,Z1590⟩,(R u113 Z2557 113),Z3637⟩,⟨⟨Z1110,Z5399,Z1110,Z1110⟩,⟨Z1849,(R Z6847 u64 64),Z1849,Z1849⟩,Z2787,Z3860⟩⟩,⟨⟨⟨(R u72 Z186 72),Z4386,(R u72 Z186 72),(R u72 Z186 72)⟩,⟨(R Z1279 u26 26),(R (R Z5505 u86 86) u127 127),(R Z1279 u26 26),(R Z1279 u26 26)⟩,⟨Z2204,Z7561,Z2204,Z2204⟩,Z3083⟩,⟨⟨(R Z613 u80 80),(R Z4636 u102 102),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1445,(R Z5682 u102 102),Z1445,Z1445⟩,⟨(R Z2456 u64 64),(R (R Z7793 u64 64) u94 94),(R Z2456 u64 64),(R Z2456 u64 64)⟩,Z3471⟩,⟨⟨Z1005,Z5017,Z1005,Z1005⟩,⟨Z1630,Z5839,Z1630,Z1630⟩,Z2645,Z3686⟩,⟨⟨Z1162,(R Z5428 u86 86),Z1162,Z1162⟩,⟨Z1884,Z7087,Z1884,Z1884⟩,Z2841,Z3885⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4108,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1187,(R Z5461 u86 86),Z1187,Z1187⟩,⟨Z2020,Z7420,Z2020,Z2020⟩,Z2878⟩,⟨⟨(R u72 (R u70 Z382 70) 72),(R Z4484 u102 102),(R u72 (R u70 Z382 70) 72),(R u72 (R u70 Z382 70) 72)⟩,⟨(R (R u90 Z1359 90) u94 94),(R Z5541 u127 127),(R (R u90 Z1359 90) u94 94),(R (R u90 Z1359 90) u94 94)⟩,⟨(R u43 Z2246 43),(R Z7629 u64 64),(R u43 Z2246 43),(R u43 Z2246 43)⟩,(R Z3179 u64 64)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4700,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1474,(R Z5753 u102 102),Z1474,Z1474⟩,⟨(R u113 Z2513 113),(R Z7851 u64 64),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3545⟩,⟨⟨Z1035,(R Z5318 u86 86),Z1035,Z1035⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z6587 u94 94),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,Z2680,Z3763⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4326 u86 86),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1206,(R Z5477 u86 86),Z1206,Z1206⟩,⟨Z2061,Z7479,Z2061,Z2061⟩,Z2916⟩,⟨⟨(R u90 Z488 90),(R Z4548 u126 126),(R u90 Z488 90),(R u90 Z488 90)⟩,⟨Z1393,(R (R Z5564 u102 102) u126 126),Z1393,Z1393⟩,⟨(R u107 Z2278 107),(R Z7686 u64 64),(R u107 Z2278 107),(R u107 Z2278 107)⟩,(R Z3315 u127 127)⟩,⟨⟨Z958,(R Z4954 u86 86),Z958,Z958⟩,⟨(R (R Z1544 u14 14) u26 26),(R Z5785 u127 127),(R (R Z1544 u14 14) u26 26),(R (R Z1544 u14 14) u26 26)⟩,(R u49 Z2529 49),Z3598⟩,⟨⟨(R Z1090 u86 86),Z5358,(R Z1090 u86 86),(R Z1090 u86 86)⟩,⟨(R u43 Z1801 43),Z6802,(R u43 Z1801 43),(R u43 Z1801 43)⟩,Z2748,Z3823⟩⟩,⟨⟨⟨Z161,(R Z4356 u86 86),Z161,Z161⟩,⟨(R u72 Z1237 72),(R (R Z5493 u86 86) u127 127),(R u72 Z1237 72),(R u72 Z1237 72)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z7530 u64 64),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,(R u43 Z3005 43)⟩,⟨⟨(R u107 (R u79 Z557 79) 107),Z4604,(R u107 (R u79 Z557 79) 107),(R u107 (R u79 Z557 79) 107)⟩,⟨Z1430,(R Z5582 u126 126),Z1430,Z1430⟩,⟨(R u45 Z2331 45),(R (R Z7775 u64 64) u94 94),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3353⟩,⟨⟨Z992,Z4972,Z992,Z992⟩,⟨(R u79 Z1601 79),(R Z5819 u102 102),(R u79 Z1601 79),(R u79 Z1601 79)⟩,(R u49 Z2579 49),Z3652⟩,⟨⟨Z1149,(R Z5411 u127 127),Z1149,Z1149⟩,⟨Z1856,Z6857,Z1856,Z1856⟩,Z2801,Z3866⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4394,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u90 Z1287 90),Z5521,(R u90 Z1287 90),(R u90 Z1287 90)⟩,⟨(R u43 Z2214 43),(R Z7577 u64 64),(R u43 Z2214 43),(R u43 Z2214 43)⟩,Z3097⟩,⟨⟨(R u78 (R u70 Z715 70) 78),(R (R Z4648 u102 102) u127 127),(R u78 (R u70 Z715 70) 78),(R u78 (R u70 Z715 70) 78)⟩,⟨(R u90 Z1452 90),Z5693,(R u90 Z1452 90),(R u90 Z1452 90)⟩,⟨(R (R Z2484 u80 80) u111 111),(R Z7816 u64 64),(R (R Z2484 u80 80) u111 111),(R (R Z2484 u80 80) u111 111)⟩,Z3491⟩,⟨⟨Z1009,(R Z5030 u102 102),Z1009,Z1009⟩,⟨(R u16 Z1639 16),Z5853,(R u16 Z1639 16),(R u16 Z1639 16)⟩,Z2650,Z3710⟩,⟨⟨Z1167,(R Z5444 u86 86),Z1167,Z1167⟩,⟨Z1888,(R (R Z7144 u64 64) u94 94),Z1888,Z1888⟩,Z2847,Z3954⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4254 u86 86),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1191,(R (R Z5465 u86 86) u102 102),Z1191,Z1191⟩,⟨(R Z2044 u111 111),(R Z7433 u64 64),(R Z2044 u111 111),(R Z2044 u111 111)⟩,Z2883⟩,⟨⟨(R u72 (R u70 Z392 70) 72),Z4498,(R u72 (R u70 Z392 70) 72),(R u72 (R u70 Z392 70) 72)⟩,⟨Z1365,Z5552,Z1365,Z1365⟩,⟨(R u43 Z2250 43),(R Z7651 u64 64),(R u43 Z2250 43),(R u43 Z2250 43)⟩,(R Z3234 u64 64)⟩,⟨⟨(R Z904 u26 26),Z4712,(R Z904 u26 26),(R Z904 u26 26)⟩,⟨Z1503,(R Z5762 u102 102),Z1503,Z1503⟩,(R u113 Z2517 113),Z3551⟩,⟨⟨Z1041,(R Z5322 u86 86),Z1041,Z1041⟩,⟨Z1742,Z6742,Z1742,Z1742⟩,(R u49 Z2694 49),Z3771⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4334 u86 86),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1214,(R (R Z5481 u86 86) u102 102),Z1214,Z1214⟩,⟨Z2080,Z7491,Z2080,Z2080⟩,Z2947⟩,⟨⟨(R u90 (R u78 Z497 78) 90),Z4564,(R u90 (R u78 Z497 78) 90),(R u90 (R u78 Z497 78) 90)⟩,⟨Z1398,Z5569,Z1398,Z1398⟩,⟨(R u45 Z2303 45),(R (R Z7704 u64 64) u94 94),(R u45 Z2303 45),(R u45 Z2303 45)⟩,Z3320⟩,⟨⟨Z967,(R (R Z4958 u86 86) u102 102),Z967,Z967⟩,⟨Z1574,(R Z5792 u102 102),Z1574,Z1574⟩,(R u113 Z2549 113),Z3613⟩,⟨⟨Z1096,Z5378,Z1096,Z1096⟩,⟨(R u107 Z1819 107),Z6812,(R u107 Z1819 107),(R u107 Z1819 107)⟩,Z2756,Z3831⟩⟩,⟨⟨⟨(R Z167 u8 8),(R (R Z4364 u86 86) u126 126),(R Z167 u8 8),(R Z167 u8 8)⟩,⟨(R u72 Z1247 72),(R (R Z5497 u86 86) u126 126),(R u72 Z1247 72),(R u72 Z1247 72)⟩,⟨Z2176,Z7540,Z2176,Z2176⟩,(R Z3047 u127 127)⟩,⟨⟨(R u16 Z570 16),(R Z4616 u126 126),(R u16 Z570 16),(R u16 Z570 16)⟩,⟨(R Z1435 u26 26),(R (R Z5586 u126 126) u127 127),(R Z1435 u26 26),(R Z1435 u26 26)⟩,⟨(R u45 Z2337 45),(R Z7783 u94 94),(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3382⟩,⟨⟨Z996,Z4976,Z996,Z996⟩,⟨(R u79 Z1610 79),(R Z5825 u102 102),(R u79 Z1610 79),(R u79 Z1610 79)⟩,(R u113 Z2603 113),Z3671⟩,⟨⟨Z1153,(R Z5420 u86 86),Z1153,Z1153⟩,⟨Z1862,Z6870,Z1862,Z1862⟩,Z2823,Z3875⟩⟩,⟨⟨⟨(R (R Z324 u8 8) u15 15),Z4402,(R (R Z324 u8 8) u15 15),(R (R Z324 u8 8) u15 15)⟩,⟨(R u90 Z1336 90),Z5526,(R u90 Z1336 90),(R u90 Z1336 90)⟩,⟨(R u107 Z2228 107),(R Z7588 u94 94),(R u107 Z2228 107),(R u107 Z2228 107)⟩,Z3101⟩,⟨⟨(R (R (R u79 (R Z773 u77 77) 79) u80 80) u111 111),Z4660,(R (R (R u79 (R Z773 u77 77) 79) u80 80) u111 111),(R (R (R u79 (R Z773 u77 77) 79) u80 80) u111 111)⟩,⟨Z1456,(R Z5700 u126 126),Z1456,Z1456⟩,⟨(R u49 Z2491 49),(R Z7829 u64 64),(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3498⟩,⟨⟨Z1019,(R (R Z5035 u102 102) u127 127),Z1019,Z1019⟩,⟨Z1658,(R Z5859 u127 127),Z1658,Z1658⟩,Z2654,Z3716⟩,⟨⟨Z1174,(R Z5448 u86 86),Z1174,Z1174⟩,⟨(R u45 Z1904 45),(R Z7261 u94 94),(R u45 Z1904 45),(R u45 Z1904 45)⟩,Z2856,Z4066⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u69 69),(R Z4284 u102 102),(R (R (R u65 Z34 65) u66 66) u69 69),(R (R (R u65 Z34 65) u66 66) u69 69)⟩,⟨Z1195,(R Z5469 u86 86),Z1195,Z1195⟩,⟨Z2049,(R Z7454 u94 94),Z2049,Z2049⟩,Z2888⟩,⟨⟨(R u1 Z414 1),(R Z4512 u127 127),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1381,Z5556,Z1381,Z1381⟩,⟨(R u107 Z2270 107),Z7667,(R u107 Z2270 107),(R u107 Z2270 107)⟩,Z3307⟩,⟨⟨(R Z908 u26 26),(R Z4724 u126 126),(R Z908 u26 26),(R Z908 u26 26)⟩,⟨(R (R Z1516 u77 77) u94 94),(R (R Z5767 u102 102) u127 127),(R (R Z1516 u77 77) u94 94),(R (R Z1516 u77 77) u94 94)⟩,(R u113 Z2521 113),Z3559⟩,⟨⟨Z1051,(R (R Z5326 u86 86) u127 127),Z1051,Z1051⟩,⟨Z1755,Z6760,Z1755,Z1755⟩,(R u113 Z2714 113),Z3795⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4342 u86 86),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1224 u8 8),(R (R Z5485 u86 86) u102 102),(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨(R u72 Z2085 72),Z7502,(R u72 Z2085 72),(R u72 Z2085 72)⟩,(R Z2970 u26 26)⟩,⟨⟨(R u43 Z522 43),Z4574,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1410,Z5573,Z1410,Z1410⟩,⟨(R u45 Z2312 45),Z7748,(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3326⟩,⟨⟨Z983,(R Z4962 u86 86),Z983,Z983⟩,⟨Z1581,Z5803,Z1581,Z1581⟩,(R u113 Z2553 113),Z3619⟩,⟨⟨Z1102,Z5386,Z1102,Z1102⟩,⟨Z1838,(R Z6839 u94 94),Z1838,Z1838⟩,(R (R Z2783 u86 86) u102 102),Z3847⟩⟩,⟨⟨⟨Z176,Z4376,Z176,Z176⟩,⟨Z1267,(R (R Z5501 u86 86) u126 126),Z1267,Z1267⟩,⟨Z2199,(R Z7545 u64 64),Z2199,Z2199⟩,(R Z3073 u64 64)⟩,⟨⟨(R u16 Z582 16),(R Z4626 u102 102),(R u16 Z582 16),(R u16 Z582 16)⟩,⟨(R u90 Z1440 90),Z5668,(R u90 Z1440 90),(R u90 Z1440 90)⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z7788 u94 94),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,Z3417⟩,⟨⟨Z1001,Z4998,Z1001,Z1001⟩,⟨Z1625,(R Z5829 u102 102),Z1625,Z1625⟩,(R u113 Z2616 113),Z3677⟩,⟨⟨Z1158,(R Z5424 u86 86),Z1158,Z1158⟩,⟨Z1875,(R Z6880 u64 64),Z1875,Z1875⟩,(R Z2837 u127 127),Z3881⟩⟩,⟨⟨⟨(R u72 Z332 72),Z4410,(R u72 Z332 72),(R u72 Z332 72)⟩,⟨(R u90 Z1343 90),(R Z5530 u126 126),(R u90 Z1343 90),(R u90 Z1343 90)⟩,⟨(R u107 Z2238 107),(R Z7600 u94 94),(R u107 Z2238 107),(R u107 Z2238 107)⟩,Z3105⟩,⟨⟨(R u16 Z796 16),Z4676,(R u16 Z796 16),(R u16 Z796 16)⟩,⟨Z1464,(R Z5704 u127 127),Z1464,Z1464⟩,⟨(R u49 Z2505 49),Z7837,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3505⟩,⟨⟨Z1025,Z5047,Z1025,Z1025⟩,⟨(R Z1673 u94 94),Z6005,(R Z1673 u94 94),(R Z1673 u94 94)⟩,Z2671,Z3733⟩,⟨⟨Z1178,(R (R Z5452 u86 86) u126 126),Z1178,Z1178⟩,⟨(R Z1965 u6 6),Z7398,(R Z1965 u6 6),(R Z1965 u6 6)⟩,Z2867,Z4084⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4102,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1183,(R Z5457 u86 86),Z1183,Z1183⟩,⟨Z2006,Z7417,Z2006,Z2006⟩,Z2874⟩,⟨⟨(R u79 Z343 79),(R Z4420 u127 127),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R (R u90 Z1355 90) u94 94),Z5537,(R (R u90 Z1355 90) u94 94),(R (R u90 Z1355 90) u94 94)⟩,⟨(R u43 Z2243 43),Z7619,(R u43 Z2243 43),(R u43 Z2243 43)⟩,(R u109 Z3151 109)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4692 u127 127),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1471,(R (R Z5731 u102 102) u127 127),Z1471,Z1471⟩,⟨(R u113 Z2510 113),Z7843,(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3524⟩,⟨⟨Z1031,(R Z5315 u86 86),Z1031,Z1031⟩,⟨Z1678,(R Z6566 u64 64),Z1678,Z1678⟩,Z2676,Z3760⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4314 u86 86),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1202,(R Z5474 u86 86),Z1202,Z1202⟩,⟨Z2055,(R (R Z7460 u64 64) u94 94),Z2055,Z2055⟩,Z2893⟩,⟨⟨(R Z483 u26 26),Z4536,(R Z483 u26 26),(R Z483 u26 26)⟩,⟨Z1387,(R Z5561 u102 102),Z1387,Z1387⟩,⟨(R u107 Z2275 107),Z7679,(R u107 Z2275 107),(R u107 Z2275 107)⟩,(R (R Z3312 u126 126) u127 127)⟩,⟨⟨Z944,Z4947,Z944,Z944⟩,⟨Z1534,Z5779,Z1534,Z1534⟩,(R u49 Z2526 49),Z3582⟩,⟨⟨Z1068,Z5336,Z1068,Z1068⟩,⟨(R (R Z1782 u66 66) u102 102),Z6793,(R (R Z1782 u66 66) u102 102),(R (R Z1782 u66 66) u102 102)⟩,(R u113 Z2726 113),Z3811⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4352 u86 86),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1234,(R Z5490 u86 86),Z1234,Z1234⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z7522 u94 94),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,(R u90 Z2988 90)⟩,⟨⟨(R u107 (R u79 Z551 79) 107),(R Z4592 u102 102),(R u107 (R u79 Z551 79) 107),(R u107 (R u79 Z551 79) 107)⟩,⟨Z1421,(R Z5579 u126 126),Z1421,Z1421⟩,⟨(R (R u109 (R Z2328 u77 77) 109) u111 111),(R Z7767 u64 64),(R (R u109 (R Z2328 u77 77) 109) u111 111),(R (R u109 (R Z2328 u77 77) 109) u111 111)⟩,Z3339⟩,⟨⟨Z989,Z4968,Z989,Z989⟩,⟨(R Z1593 u15 15),(R Z5813 u127 127),(R Z1593 u15 15),(R Z1593 u15 15)⟩,(R u113 Z2558 113),Z3639⟩,⟨⟨Z1113,(R Z5401 u126 126),Z1113,Z1113⟩,⟨Z1850,(R Z6850 u94 94),Z1850,Z1850⟩,Z2795,Z3861⟩⟩,⟨⟨⟨Z187,Z4388,Z187,Z187⟩,⟨(R u90 Z1281 90),(R (R Z5506 u86 86) u126 126),(R u90 Z1281 90),(R u90 Z1281 90)⟩,⟨Z2206,(R Z7565 u64 64),Z2206,Z2206⟩,Z3087⟩,⟨⟨(R Z614 u80 80),(R Z4640 u102 102),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨Z1449,(R Z5683 u102 102),Z1449,Z1449⟩,⟨Z2475,(R (R Z7795 u64 64) u94 94),Z2475,Z2475⟩,Z3472⟩,⟨⟨Z1006,Z5024,Z1006,Z1006⟩,⟨(R u16 Z1633 16),Z5843,(R u16 Z1633 16),(R u16 Z1633 16)⟩,Z2646,Z3696⟩,⟨⟨Z1163,(R (R Z5429 u86 86) u126 126),Z1163,Z1163⟩,⟨Z1885,(R Z7098 u94 94),Z1885,Z1885⟩,Z2843,Z3886⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4112,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1188,(R (R Z5462 u86 86) u126 126),Z1188,Z1188⟩,⟨Z2021,(R Z7422 u64 64),Z2021,Z2021⟩,Z2879⟩,⟨⟨(R u72 (R u70 Z383 70) 72),Z4488,(R u72 (R u70 Z383 70) 72),(R u72 (R u70 Z383 70) 72)⟩,⟨Z1360,Z5546,Z1360,Z1360⟩,⟨(R u43 Z2247 43),(R Z7634 u94 94),(R u43 Z2247 43),(R u43 Z2247 43)⟩,(R Z3181 u64 64)⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4704 u126 126),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1475,Z5754,Z1475,Z1475⟩,⟨(R u113 Z2514 113),(R Z7852 u64 64),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3546⟩,⟨⟨Z1036,(R (R Z5319 u86 86) u102 102),Z1036,Z1036⟩,⟨(R u113 (R u65 Z1720 65) 113),(R (R Z6597 u64 64) u94 94),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,Z2681,Z3764⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4328 u86 86),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1208,(R Z5478 u86 86),Z1208,Z1208⟩,⟨Z2063,Z7483,Z2063,Z2063⟩,(R u113 Z2928 113)⟩,⟨⟨Z489,(R Z4552 u127 127),Z489,Z489⟩,⟨Z1394,(R (R Z5565 u102 102) u127 127),Z1394,Z1394⟩,⟨Z2294,(R Z7688 u94 94),Z2294,Z2294⟩,(R Z3316 u126 126)⟩,⟨⟨Z959,(R Z4955 u86 86),Z959,Z959⟩,⟨(R (R Z1545 u14 14) u26 26),(R Z5789 u102 102),(R (R Z1545 u14 14) u26 26),(R (R Z1545 u14 14) u26 26)⟩,(R u49 Z2530 49),Z3601⟩,⟨⟨(R (R Z1091 u69 69) u86 86),Z5373,(R (R Z1091 u69 69) u86 86),(R (R Z1091 u69 69) u86 86)⟩,⟨Z1807,(R Z6805 u64 64),Z1807,Z1807⟩,Z2749,Z3826⟩⟩,⟨⟨⟨(R Z162 u8 8),(R Z4358 u86 86),(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R u72 Z1244 72),(R Z5494 u86 86),(R u72 Z1244 72),(R u72 Z1244 72)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z7531 u94 94),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,(R u43 Z3009 43)⟩,⟨⟨(R u107 Z558 107),Z4606,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1432,(R Z5583 u127 127),Z1432,Z1432⟩,⟨(R u45 Z2332 45),(R Z7778 u94 94),(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3355⟩,⟨⟨Z993,Z4973,Z993,Z993⟩,⟨Z1603,(R (R Z5822 u102 102) u127 127),Z1603,Z1603⟩,(R u49 Z2588 49),Z3653⟩,⟨⟨Z1150,Z5412,Z1150,Z1150⟩,⟨Z1857,Z6863,Z1857,Z1857⟩,Z2807,Z3868⟩⟩,⟨⟨⟨Z300,Z4396,Z300,Z300⟩,⟨(R u90 Z1290 90),Z5523,(R u90 Z1290 90),(R u90 Z1290 90)⟩,⟨(R u43 Z2222 43),(R Z7579 u94 94),(R u43 Z2222 43),(R u43 Z2222 43)⟩,Z3098⟩,⟨⟨(R (R (R u78 (R Z720 u77 77) 78) u80 80) u94 94),Z4652,(R (R (R u78 (R Z720 u77 77) 78) u80 80) u94 94),(R (R (R u78 (R Z720 u77 77) 78) u80 80) u94 94)⟩,⟨(R u90 Z1453 90),Z5694,(R u90 Z1453 90),(R u90 Z1453 90)⟩,⟨(R (R Z2485 u80 80) u111 111),Z7818,(R (R Z2485 u80 80) u111 111),(R (R Z2485 u80 80) u111 111)⟩,Z3493⟩,⟨⟨Z1016,(R Z5031 u102 102),Z1016,Z1016⟩,⟨(R u16 Z1642 16),Z5854,(R u16 Z1642 16),(R u16 Z1642 16)⟩,Z2651,Z3712⟩,⟨⟨Z1168,(R Z5445 u86 86),Z1168,Z1168⟩,⟨Z1889,Z7217,Z1889,Z1889⟩,Z2850,Z4060⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4256 u86 86),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1192,(R Z5466 u86 86),Z1192,Z1192⟩,⟨(R Z2046 u111 111),(R Z7435 u94 94),(R Z2046 u111 111),(R Z2046 u111 111)⟩,Z2884⟩,⟨⟨(R u72 (R u70 Z395 70) 72),Z4500,(R u72 (R u70 Z395 70) 72),(R u72 (R u70 Z395 70) 72)⟩,⟨Z1368,Z5553,Z1368,Z1368⟩,⟨(R u43 Z2251 43),(R Z7656 u94 94),(R u43 Z2251 43),(R u43 Z2251 43)⟩,(R Z3235 u64 64)⟩,⟨⟨(R Z905 u26 26),(R Z4714 u126 126),(R Z905 u26 26),(R Z905 u26 26)⟩,⟨Z1507,(R Z5763 u102 102),Z1507,Z1507⟩,(R u113 Z2518 113),Z3553⟩,⟨⟨Z1042,(R Z5323 u86 86),Z1042,Z1042⟩,⟨Z1748,Z6751,Z1748,Z1748⟩,(R u113 Z2708 113),Z3773⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4336 u86 86),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1216,(R (R Z5482 u86 86) u102 102),Z1216,Z1216⟩,⟨Z2081,Z7493,Z2081,Z2081⟩,Z2957⟩,⟨⟨(R u78 Z498 78),Z4568,(R u78 Z498 78),(R u78 Z498 78)⟩,⟨Z1399,(R Z5570 u126 126),Z1399,Z1399⟩,⟨(R u45 Z2306 45),Z7708,(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3322⟩,⟨⟨Z968,(R Z4959 u86 86),Z968,Z968⟩,⟨Z1576,(R (R Z5795 u102 102) u127 127),Z1576,Z1576⟩,(R u113 Z2550 113),Z3614⟩,⟨⟨Z1097,(R Z5382 u102 102),Z1097,Z1097⟩,⟨(R u107 Z1827 107),(R Z6817 u64 64),(R u107 Z1827 107),(R u107 Z1827 107)⟩,Z2757,Z3833⟩⟩,⟨⟨⟨(R u72 Z172 72),(R (R Z4366 u86 86) u127 127),(R u72 Z172 72),(R u72 Z172 72)⟩,⟨(R Z1249 u86 86),(R (R Z5498 u86 86) u127 127),(R Z1249 u86 86),(R Z1249 u86 86)⟩,⟨Z2177,Z7542,Z2177,Z2177⟩,Z3052⟩,⟨⟨(R u16 Z576 16),(R Z4620 u127 127),(R u16 Z576 16),(R u16 Z576 16)⟩,⟨(R Z1436 u26 26),Z5658,(R Z1436 u26 26),(R Z1436 u26 26)⟩,⟨(R u109 Z2356 109),(R Z7784 u94 94),(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3385⟩,⟨⟨Z998,(R Z4977 u126 126),Z998,Z998⟩,⟨(R u79 Z1612 79),(R (R Z5826 u102 102) u126 126),(R u79 Z1612 79),(R u79 Z1612 79)⟩,(R u113 Z2604 113),Z3672⟩,⟨⟨Z1154,(R Z5421 u86 86),Z1154,Z1154⟩,⟨Z1863,Z6871,Z1863,Z1863⟩,(R Z2834 u127 127),Z3876⟩⟩,⟨⟨⟨(R (R Z325 u8 8) u15 15),Z4404,(R (R Z325 u8 8) u15 15),(R (R Z325 u8 8) u15 15)⟩,⟨(R u90 Z1337 90),Z5527,(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨(R u107 Z2229 107),Z7594,(R u107 Z2229 107),(R u107 Z2229 107)⟩,Z3102⟩,⟨⟨(R (R (R u79 (R Z774 u77 77) 79) u80 80) u111 111),Z4664,(R (R (R u79 (R Z774 u77 77) 79) u80 80) u111 111),(R (R (R u79 (R Z774 u77 77) 79) u80 80) u111 111)⟩,⟨Z1457,(R Z5701 u127 127),Z1457,Z1457⟩,⟨(R u49 Z2495 49),(R Z7832 u64 64),(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3500⟩,⟨⟨Z1020,Z5038,Z1020,Z1020⟩,⟨Z1660,(R Z5864 u126 126),Z1660,Z1660⟩,Z2663,Z3718⟩,⟨⟨Z1175,(R Z5449 u86 86),Z1175,Z1175⟩,⟨Z1949,(R (R Z7264 u64 64) u94 94),Z1949,Z1949⟩,Z2859,Z4068⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4286,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1197,(R Z5470 u86 86),Z1197,Z1197⟩,⟨Z2050,(R Z7455 u94 94),Z2050,Z2050⟩,Z2889⟩,⟨⟨(R u65 Z434 65),Z4516,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1382,(R Z5557 u126 126),Z1382,Z1382⟩,⟨(R u107 Z2271 107),Z7673,(R u107 Z2271 107),(R u107 Z2271 107)⟩,Z3308⟩,⟨⟨(R u90 Z924 90),(R Z4728 u127 127),(R u90 Z924 90),(R u90 Z924 90)⟩,⟨(R (R Z1517 u77 77) u94 94),Z5769,(R (R Z1517 u77 77) u94 94),(R (R Z1517 u77 77) u94 94)⟩,Z2522,Z3572⟩,⟨⟨Z1063,Z5329,Z1063,Z1063⟩,⟨Z1756,Z6780,Z1756,Z1756⟩,(R u113 Z2718 113),Z3797⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4344 u86 86),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z1226 u8 8),(R (R (R Z5486 u86 86) u102 102) u126 126),(R Z1226 u8 8),(R Z1226 u8 8)⟩,⟨Z2092,(R Z7503 u94 94),Z2092,Z2092⟩,(R Z2971 u26 26)⟩,⟨⟨(R u107 Z542 107),Z4576,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1413,Z5574,Z1413,Z1413⟩,⟨(R u109 Z2314 109),Z7752,(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3327⟩,⟨⟨Z984,(R Z4963 u86 86),Z984,Z984⟩,⟨Z1583,Z5807,Z1583,Z1583⟩,(R u113 Z2554 113),Z3620⟩,⟨⟨Z1104,(R Z5391 u102 102),Z1104,Z1104⟩,⟨Z1840,Z6842,Z1840,Z1840⟩,(R (R (R Z2784 u86 86) u102 102) u126 126),Z3854⟩⟩,⟨⟨⟨Z177,Z4378,Z177,Z177⟩,⟨(R Z1275 u26 26),(R (R Z5502 u86 86) u127 127),(R Z1275 u26 26),(R Z1275 u26 26)⟩,⟨Z2201,Z7546,Z2201,Z2201⟩,(R Z3075 u64 64)⟩,⟨⟨Z589,(R Z4627 u102 102),Z589,Z589⟩,⟨(R u90 Z1441 90),Z5675,(R u90 Z1441 90),(R u90 Z1441 90)⟩,⟨(R u45 (R u43 Z2393 43) 45),(R (R Z7790 u64 64) u94 94),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,Z3418⟩,⟨⟨Z1002,Z5008,Z1002,Z1002⟩,⟨Z1626,(R (R Z5830 u102 102) u126 126),Z1626,Z1626⟩,(R u113 Z2617 113),Z3680⟩,⟨⟨Z1159,(R Z5425 u86 86),Z1159,Z1159⟩,⟨Z1877,Z7069,Z1877,Z1877⟩,(R Z2838 u127 127),Z3882⟩⟩,⟨⟨⟨(R u72 Z333 72),Z4412,(R u72 Z333 72),(R u72 Z333 72)⟩,⟨(R u90 Z1347 90),(R Z5531 u127 127),(R u90 Z1347 90),(R u90 Z1347 90)⟩,⟨(R u107 Z2239 107),(R Z7601 u94 94),(R u107 Z2239 107),(R u107 Z2239 107)⟩,(R u45 Z3108 45)⟩,⟨⟨(R u16 (R (R (R Z799 u8 8) u14 14) u15 15) 16),Z4678,(R u16 (R (R (R Z799 u8 8) u14 14) u15 15) 16),(R u16 (R (R (R Z799 u8 8) u14 14) u15 15) 16)⟩,⟨Z1466,(R (R Z5707 u126 126) u127 127),Z1466,Z1466⟩,⟨(R u113 Z2506 113),Z7838,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3506⟩,⟨⟨Z1026,(R Z5052 u126 126),Z1026,Z1026⟩,⟨(R (R Z1674 u80 80) u94 94),Z6006,(R (R Z1674 u80 80) u94 94),(R (R Z1674 u80 80) u94 94)⟩,Z2672,Z3735⟩,⟨⟨Z1179,(R (R Z5453 u86 86) u127 127),Z1179,Z1179⟩,⟨(R Z1966 u6 6),(R Z7402 u94 94),(R Z1966 u6 6),(R Z1966 u6 6)⟩,Z2868,Z4088⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z4104,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1185,(R Z5459 u86 86),Z1185,Z1185⟩,⟨Z2017,Z7418,Z2017,Z2017⟩,Z2875⟩,⟨⟨(R u79 Z346 79),Z4472,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R (R u90 Z1356 90) u94 94),Z5539,(R (R u90 Z1356 90) u94 94),(R (R u90 Z1356 90) u94 94)⟩,⟨(R u43 Z2244 43),Z7623,(R u43 Z2244 43),(R u43 Z2244 43)⟩,(R (R Z3153 u126 126) u127 127)⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4694,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1472,Z5743,Z1472,Z1472⟩,⟨(R u113 Z2511 113),(R Z7845 u64 64),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3531⟩,⟨⟨Z1032,(R Z5316 u86 86),Z1032,Z1032⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z6585 u94 94),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,Z2678,Z3761⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4316 u86 86),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1203,(R Z5475 u86 86),Z1203,Z1203⟩,⟨Z2057,Z7468,Z2057,Z2057⟩,(R u49 Z2898 49)⟩,⟨⟨(R (R Z484 u14 14) u26 26),Z4540,(R (R Z484 u14 14) u26 26),(R (R Z484 u14 14) u26 26)⟩,⟨Z1388,(R Z5562 u102 102),Z1388,Z1388⟩,⟨(R u107 Z2276 107),Z7682,(R u107 Z2276 107),(R u107 Z2276 107)⟩,(R (R Z3313 u126 126) u127 127)⟩,⟨⟨Z945,Z4948,Z945,Z945⟩,⟨(R (R Z1540 u14 14) u26 26),(R Z5782 u127 127),(R (R Z1540 u14 14) u26 26),(R (R Z1540 u14 14) u26 26)⟩,(R u49 Z2527 49),Z3585⟩,⟨⟨Z1083,(R Z5338 u126 126),Z1083,Z1083⟩,⟨Z1784,(R Z6797 u94 94),Z1784,Z1784⟩,Z2731,Z3813⟩⟩,⟨⟨⟨Z139,(R Z4354 u86 86),Z139,Z139⟩,⟨(R u72 Z1235 72),(R Z5491 u86 86),(R u72 Z1235 72),(R u72 Z1235 72)⟩,⟨(R u45 (R u43 Z2114 43) 45),Z7523,(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,(R Z2993 u126 126)⟩,⟨⟨(R u107 Z554 107),Z4596,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1422,(R Z5580 u127 127),Z1422,Z1422⟩,⟨Z2329,(R Z7768 u64 64),Z2329,Z2329⟩,Z3351⟩,⟨⟨Z990,Z4969,Z990,Z990⟩,⟨Z1599,(R Z5817 u102 102),Z1599,Z1599⟩,Z2575,Z3641⟩,⟨⟨(R Z1121 u6 6),Z5404,(R Z1121 u6 6),(R Z1121 u6 6)⟩,⟨Z1851,(R Z6852 u94 94),Z1851,Z1851⟩,Z2796,Z3862⟩⟩,⟨⟨⟨(R Z191 u66 66),(R Z4390 u102 102),(R Z191 u66 66),(R Z191 u66 66)⟩,⟨(R u90 Z1283 90),(R (R Z5507 u86 86) u127 127),(R u90 Z1283 90),(R u90 Z1283 90)⟩,⟨(R u43 Z2212 43),(R Z7569 u94 94),(R u43 Z2212 43),(R u43 Z2212 43)⟩,Z3095⟩,⟨⟨(R Z616 u80 80),(R (R Z4644 u102 102) u126 126),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u90 Z1450 90),(R (R Z5686 u102 102) u127 127),(R u90 Z1450 90),(R u90 Z1450 90)⟩,⟨Z2478,(R (R Z7796 u64 64) u94 94),Z2478,Z2478⟩,Z3488⟩,⟨⟨Z1007,Z5025,Z1007,Z1007⟩,⟨Z1636,(R Z5848 u126 126),Z1636,Z1636⟩,Z2647,Z3707⟩,⟨⟨Z1164,(R (R Z5430 u86 86) u127 127),Z1164,Z1164⟩,⟨Z1886,Z7103,Z1886,Z1886⟩,Z2844,Z3918⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4116 u126 126),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1189,(R (R Z5463 u86 86) u127 127),Z1189,Z1189⟩,⟨Z2022,(R Z7425 u94 94),Z2022,Z2022⟩,Z2880⟩,⟨⟨(R u72 Z386 72),Z4492,(R u72 Z386 72),(R u72 Z386 72)⟩,⟨Z1361,Z5547,Z1361,Z1361⟩,⟨(R u43 Z2248 43),Z7648,(R u43 Z2248 43),(R u43 Z2248 43)⟩,(R Z3182 u64 64)⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4706 u127 127),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1477,Z5756,Z1477,Z1477⟩,(R u113 Z2515 113),Z3547⟩,⟨⟨Z1038,(R Z5320 u86 86),Z1038,Z1038⟩,⟨(R u113 (R u65 Z1723 65) 113),(R (R Z6598 u64 64) u94 94),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,(R u49 Z2682 49),Z3765⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4330 u86 86),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1210,(R (R Z5479 u86 86) u126 126),Z1210,Z1210⟩,⟨Z2066,(R Z7485 u64 64),Z2066,Z2066⟩,(R u113 Z2934 113)⟩,⟨⟨(R u90 (R u78 Z491 78) 90),Z4556,(R u90 (R u78 Z491 78) 90),(R u90 (R u78 Z491 78) 90)⟩,⟨Z1395,Z5567,Z1395,Z1395⟩,⟨(R u45 Z2299 45),Z7691,(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3317⟩,⟨⟨Z960,(R Z4956 u86 86),Z960,Z960⟩,⟨Z1572,(R Z5790 u102 102),Z1572,Z1572⟩,(R u49 Z2531 49),Z3608⟩,⟨⟨(R (R Z1093 u69 69) u86 86),(R Z5374 u102 102),(R (R Z1093 u69 69) u86 86),(R (R Z1093 u69 69) u86 86)⟩,⟨(R u107 Z1815 107),Z6808,(R u107 Z1815 107),(R u107 Z1815 107)⟩,Z2750,Z3829⟩⟩,⟨⟨⟨(R Z164 u8 8),(R Z4360 u86 86),(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z1245,(R Z5495 u86 86),Z1245,Z1245⟩,⟨Z2155,(R Z7535 u94 94),Z2155,Z2155⟩,(R u43 Z3018 43)⟩,⟨⟨Z565,Z4608,Z565,Z565⟩,⟨Z1433,(R Z5584 u126 126),Z1433,Z1433⟩,⟨(R u45 Z2334 45),(R (R Z7781 u64 64) u94 94),(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3357⟩,⟨⟨Z994,Z4974,Z994,Z994⟩,⟨(R u79 Z1604 79),(R Z5823 u102 102),(R u79 Z1604 79),(R u79 Z1604 79)⟩,(R u49 Z2590 49),Z3654⟩,⟨⟨Z1151,(R Z5413 u126 126),Z1151,Z1151⟩,⟨Z1858,Z6866,Z1858,Z1858⟩,Z2813,Z3873⟩⟩,⟨⟨⟨(R (R Z321 u8 8) u15 15),Z4398,(R (R Z321 u8 8) u15 15),(R (R Z321 u8 8) u15 15)⟩,⟨Z1306,(R Z5524 u102 102),Z1306,Z1306⟩,⟨(R u43 Z2224 43),Z7584,(R u43 Z2224 43),(R u43 Z2224 43)⟩,Z3099⟩,⟨⟨(R u79 Z767 79),Z4656,(R u79 Z767 79),(R u79 Z767 79)⟩,⟨(R u90 Z1454 90),(R Z5697 u127 127),(R u90 Z1454 90),(R u90 Z1454 90)⟩,⟨(R (R Z2486 u80 80) u111 111),(R Z7826 u64 64),(R (R Z2486 u80 80) u111 111),(R (R Z2486 u80 80) u111 111)⟩,Z3495⟩,⟨⟨Z1017,(R Z5032 u102 102),Z1017,Z1017⟩,⟨(R Z1647 u64 64),(R Z5856 u127 127),(R Z1647 u64 64),(R Z1647 u64 64)⟩,Z2652,Z3713⟩,⟨⟨Z1170,(R (R Z5446 u86 86) u102 102),Z1170,Z1170⟩,⟨(R u45 Z1892 45),(R Z7248 u94 94),(R u45 Z1892 45),(R u45 Z1892 45)⟩,Z2852,(R Z4062 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4258,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1193,(R Z5467 u86 86),Z1193,Z1193⟩,⟨(R Z2047 u111 111),(R Z7443 u64 64),(R Z2047 u111 111),(R Z2047 u111 111)⟩,Z2886⟩,⟨⟨(R (R u72 Z404 72) u80 80),Z4504,(R (R u72 Z404 72) u80 80),(R (R u72 Z404 72) u80 80)⟩,⟨Z1369,Z5554,Z1369,Z1369⟩,⟨(R u43 Z2252 43),(R Z7657 u94 94),(R u43 Z2252 43),(R u43 Z2252 43)⟩,(R Z3236 u64 64)⟩,⟨⟨Z906,(R Z4716 u126 126),Z906,Z906⟩,⟨(R (R Z1513 u77 77) u94 94),(R Z5764 u102 102),(R (R Z1513 u77 77) u94 94),(R (R Z1513 u77 77) u94 94)⟩,(R u113 Z2519 113),Z3555⟩,⟨⟨Z1044,(R Z5324 u86 86),Z1044,Z1044⟩,⟨Z1749,(R Z6755 u94 94),Z1749,Z1749⟩,(R u113 Z2712 113),Z3793⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4338 u86 86) u102 102),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1222 u8 8),(R (R Z5483 u86 86) u102 102),(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨(R u72 Z2082 72),Z7498,(R u72 Z2082 72),(R u72 Z2082 72)⟩,Z2958⟩,⟨⟨(R u90 (R u78 Z504 78) 90),Z4570,(R u90 (R u78 Z504 78) 90),(R u90 (R u78 Z504 78) 90)⟩,⟨Z1401,(R Z5571 u127 127),Z1401,Z1401⟩,⟨(R u45 Z2307 45),(R Z7737 u94 94),(R u45 Z2307 45),(R u45 Z2307 45)⟩,Z3324⟩,⟨⟨Z969,(R Z4960 u86 86),Z969,Z969⟩,⟨Z1577,Z5797,Z1577,Z1577⟩,(R u113 Z2551 113),Z3615⟩,⟨⟨Z1099,Z5383,Z1099,Z1099⟩,⟨Z1833,Z6823,Z1833,Z1833⟩,(R (R Z2781 u102 102) u126 126),Z3842⟩⟩,⟨⟨⟨(R u72 Z173 72),(R (R Z4368 u86 86) u127 127),(R u72 Z173 72),(R u72 Z173 72)⟩,⟨Z1254,(R Z5499 u86 86),Z1254,Z1254⟩,⟨Z2178,Z7543,Z2178,Z2178⟩,Z3054⟩,⟨⟨(R u16 Z577 16),(R Z4624 u102 102),(R u16 Z577 16),(R u16 Z577 16)⟩,⟨(R Z1437 u26 26),Z5659,(R Z1437 u26 26),(R Z1437 u26 26)⟩,⟨(R u109 (R u78 Z2359 78) 109),(R (R Z7786 u64 64) u94 94),(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,Z3388⟩,⟨⟨Z999,(R Z4978 u127 127),Z999,Z999⟩,⟨(R u79 Z1615 79),(R (R Z5827 u102 102) u127 127),(R u79 Z1615 79),(R u79 Z1615 79)⟩,(R u113 Z2605 113),Z3674⟩,⟨⟨Z1155,(R Z5422 u86 86),Z1155,Z1155⟩,⟨Z1866,Z6872,Z1866,Z1866⟩,(R Z2835 u127 127),Z3878⟩⟩,⟨⟨⟨(R Z326 u15 15),Z4406,(R Z326 u15 15),(R Z326 u15 15)⟩,⟨(R u90 Z1341 90),Z5528,(R u90 Z1341 90),(R u90 Z1341 90)⟩,⟨(R u107 Z2230 107),(R Z7596 u64 64),(R u107 Z2230 107),(R u107 Z2230 107)⟩,Z3103⟩,⟨⟨(R (R (R u79 Z775 79) u80 80) u111 111),(R Z4668 u126 126),(R (R (R u79 Z775 79) u80 80) u111 111),(R (R (R u79 Z775 79) u80 80) u111 111)⟩,⟨Z1458,Z5702,Z1458,Z1458⟩,⟨(R u49 Z2496 49),Z7833,(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3501⟩,⟨⟨Z1022,Z5042,Z1022,Z1022⟩,⟨Z1669,(R Z5865 u127 127),Z1669,Z1669⟩,Z2664,Z3719⟩,⟨⟨Z1176,(R Z5450 u86 86),Z1176,Z1176⟩,⟨Z1955,Z7272,Z1955,Z1955⟩,(R Z2861 u64 64),Z4076⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4288,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1199,(R (R Z5471 u86 86) u126 126),Z1199,Z1199⟩,⟨Z2051,(R Z7456 u94 94),Z2051,Z2051⟩,Z2890⟩,⟨⟨(R u65 Z440 65),Z4520,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1383,(R Z5558 u127 127),Z1383,Z1383⟩,⟨(R u107 Z2272 107),Z7674,(R u107 Z2272 107),(R u107 Z2272 107)⟩,Z3309⟩,⟨⟨(R (R Z932 u66 66) u86 86),(R (R Z4732 u126 126) u127 127),(R (R Z932 u66 66) u86 86),(R (R Z932 u66 66) u86 86)⟩,⟨Z1521,Z5770,Z1521,Z1521⟩,(R u49 Z2523 49),Z3575⟩,⟨⟨Z1064,Z5330,Z1064,Z1064⟩,⟨(R (R Z1779 u66 66) u102 102),(R Z6784 u94 94),(R (R Z1779 u66 66) u102 102),(R (R Z1779 u66 66) u102 102)⟩,(R u113 Z2719 113),Z3799⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4346 u86 86),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1227 u8 8),(R (R (R Z5487 u86 86) u102 102) u127 127),(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨(R u72 Z2093 72),Z7504,(R u72 Z2093 72),(R u72 Z2093 72)⟩,(R Z2972 u26 26)⟩,⟨⟨(R u107 (R u79 Z545 79) 107),Z4580,(R u107 (R u79 Z545 79) 107),(R u107 (R u79 Z545 79) 107)⟩,⟨Z1418,(R Z5575 u126 126),Z1418,Z1418⟩,⟨(R u109 Z2315 109),(R Z7758 u64 64),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3331⟩,⟨⟨Z985,(R (R Z4964 u86 86) u126 126),Z985,Z985⟩,⟨Z1585,Z5808,Z1585,Z1585⟩,(R u113 Z2555 113),Z3632⟩,⟨⟨Z1106,(R Z5392 u102 102),Z1106,Z1106⟩,⟨Z1841,Z6843,Z1841,Z1841⟩,(R (R (R Z2785 u86 86) u102 102) u126 126),Z3858⟩⟩,⟨⟨⟨(R u72 Z184 72),Z4380,(R u72 Z184 72),(R u72 Z184 72)⟩,⟨(R Z1276 u26 26),(R Z5503 u86 86),(R Z1276 u26 26),(R Z1276 u26 26)⟩,⟨Z2202,Z7554,Z2202,Z2202⟩,(R Z3077 u64 64)⟩,⟨⟨Z605,(R Z4628 u102 102),Z605,Z605⟩,⟨(R u90 Z1442 90),Z5676,(R u90 Z1442 90),(R u90 Z1442 90)⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z7791 u94 94),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,Z3434⟩,⟨⟨Z1003,Z5009,Z1003,Z1003⟩,⟨Z1627,(R (R Z5831 u102 102) u127 127),Z1627,Z1627⟩,Z2628,Z3683⟩,⟨⟨Z1160,(R Z5426 u86 86),Z1160,Z1160⟩,⟨Z1879,(R Z7073 u94 94),Z1879,Z1879⟩,(R Z2839 u127 127),Z3883⟩⟩,⟨⟨⟨(R u79 (R u72 Z334 72) 79),(R Z4414 u126 126),(R u79 (R u72 Z334 72) 79),(R u79 (R u72 Z334 72) 79)⟩,⟨(R u90 Z1348 90),Z5533,(R u90 Z1348 90),(R u90 Z1348 90)⟩,⟨(R u107 Z2240 107),(R Z7602 u94 94),(R u107 Z2240 107),(R u107 Z2240 107)⟩,(R u45 Z3115 45)⟩,⟨⟨(R u16 (R (R (R Z801 u8 8) u14 14) u15 15) 16),Z4680,(R u16 (R (R (R Z801 u8 8) u14 14) u15 15) 16),(R u16 (R (R (R Z801 u8 8) u14 14) u15 15) 16)⟩,⟨Z1467,Z5712,Z1467,Z1467⟩,⟨(R u113 Z2507 113),(R Z7839 u64 64),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3517⟩,⟨⟨Z1028,(R Z5053 u127 127),Z1028,Z1028⟩,⟨(R (R Z1675 u80 80) u94 94),Z6007,(R (R Z1675 u80 80) u94 94),(R (R Z1675 u80 80) u94 94)⟩,Z2673,Z3756⟩,⟨⟨Z1180,(R Z5454 u86 86),Z1180,Z1180⟩,⟨(R Z1967 u6 6),Z7407,(R Z1967 u6 6),(R Z1967 u6 6)⟩,Z2869,(R Z4092 u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4106,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1186,(R Z5460 u86 86),Z1186,Z1186⟩,⟨Z2018,Z7419,Z2018,Z2018⟩,Z2877⟩,⟨⟨(R u72 (R u70 Z380 70) 72),Z4476,(R u72 (R u70 Z380 70) 72),(R u72 (R u70 Z380 70) 72)⟩,⟨(R (R u90 Z1358 90) u94 94),(R Z5540 u126 126),(R (R u90 Z1358 90) u94 94),(R (R u90 Z1358 90) u94 94)⟩,⟨(R u43 Z2245 43),Z7627,(R u43 Z2245 43),(R u43 Z2245 43)⟩,Z3176⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4696,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1473,(R Z5746 u127 127),Z1473,Z1473⟩,⟨(R u113 Z2512 113),(R Z7850 u64 64),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3540⟩,⟨⟨Z1033,(R Z5317 u86 86),Z1033,Z1033⟩,⟨(R u49 (R u1 Z1694 1) 49),(R Z6586 u94 94),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,Z2679,Z3762⟩⟩,⟨⟨⟨Z88,(R Z4324 u86 86),Z88,Z88⟩,⟨Z1205,(R Z5476 u86 86),Z1205,Z1205⟩,⟨Z2060,Z7475,Z2060,Z2060⟩,(R u49 Z2902 49)⟩,⟨⟨(R u78 Z486 78),Z4544,(R u78 Z486 78),(R u78 Z486 78)⟩,⟨Z1391,(R Z5563 u102 102),Z1391,Z1391⟩,⟨(R u107 Z2277 107),(R Z7684 u64 64),(R u107 Z2277 107),(R u107 Z2277 107)⟩,(R (R Z3314 u126 126) u127 127)⟩,⟨⟨Z957,(R Z4952 u86 86),Z957,Z957⟩,⟨(R Z1541 u26 26),(R Z5784 u126 126),(R Z1541 u26 26),(R Z1541 u26 26)⟩,(R u49 Z2528 49),Z3586⟩,⟨⟨(R (R Z1089 u69 69) u86 86),(R Z5339 u127 127),(R (R Z1089 u69 69) u86 86),(R (R Z1089 u69 69) u86 86)⟩,⟨(R u43 Z1789 43),Z6800,(R u43 Z1789 43),(R u43 Z1789 43)⟩,Z2734,Z3818⟩⟩,⟨⟨⟨Z141,(R Z4355 u86 86),Z141,Z141⟩,⟨Z1236,(R (R Z5492 u86 86) u126 126),Z1236,Z1236⟩,⟨(R u109 (R u107 Z2129 107) 109),Z7525,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,Z2999⟩,⟨⟨(R u107 (R u79 Z556 79) 107),Z4600,(R u107 (R u79 Z556 79) 107),(R u107 (R u79 Z556 79) 107)⟩,⟨Z1423,Z5581,Z1423,Z1423⟩,⟨(R u45 Z2330 45),(R Z7772 u94 94),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3352⟩,⟨⟨Z991,(R Z4971 u102 102),Z991,Z991⟩,⟨Z1600,(R Z5818 u102 102),Z1600,Z1600⟩,(R u49 Z2576 49),Z3649⟩,⟨⟨Z1148,(R Z5410 u126 126),Z1148,Z1148⟩,⟨Z1853,(R (R Z6855 u64 64) u94 94),Z1853,Z1853⟩,Z2797,Z3863⟩⟩,⟨⟨⟨(R u1 Z206 1),(R Z4392 u102 102),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u90 Z1286 90),(R (R (R Z5508 u86 86) u126 126) u127 127),(R u90 Z1286 90),(R u90 Z1286 90)⟩,⟨(R u43 Z2213 43),Z7574,(R u43 Z2213 43),(R u43 Z2213 43)⟩,Z3096⟩,⟨⟨(R Z617 u80 80),(R (R Z4646 u102 102) u127 127),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u90 Z1451 90),Z5689,(R u90 Z1451 90),(R u90 Z1451 90)⟩,⟨(R (R Z2483 u80 80) u111 111),Z7812,(R (R Z2483 u80 80) u111 111),(R (R Z2483 u80 80) u111 111)⟩,Z3489⟩,⟨⟨Z1008,(R Z5029 u102 102),Z1008,Z1008⟩,⟨(R u16 Z1637 16),(R Z5849 u127 127),(R u16 Z1637 16),(R u16 Z1637 16)⟩,Z2648,Z3708⟩,⟨⟨Z1166,(R Z5443 u86 86),Z1166,Z1166⟩,⟨Z1887,(R Z7141 u94 94),Z1887,Z1887⟩,Z2846,Z3919⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4120 u127 127),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1190,(R Z5464 u86 86),Z1190,Z1190⟩,⟨(R Z2043 u111 111),Z7430,(R Z2043 u111 111),(R Z2043 u111 111)⟩,Z2881⟩,⟨⟨(R u72 (R u70 Z391 70) 72),Z4496,(R u72 (R u70 Z391 70) 72),(R u72 (R u70 Z391 70) 72)⟩,⟨Z1362,(R Z5551 u102 102),Z1362,Z1362⟩,⟨(R u43 Z2249 43),Z7649,(R u43 Z2249 43),(R u43 Z2249 43)⟩,(R Z3232 u64 64)⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4708 u127 127),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1483,Z5757,Z1483,Z1483⟩,(R u113 Z2516 113),Z3550⟩,⟨⟨Z1040,(R Z5321 u86 86),Z1040,Z1040⟩,⟨Z1731,(R (R Z6599 u64 64) u94 94),Z1731,Z1731⟩,(R u49 Z2688 49),Z3769⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4332 u86 86),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1212,(R (R Z5480 u86 86) u127 127),Z1212,Z1212⟩,⟨(R Z2072 u8 8),Z7489,(R Z2072 u8 8),(R Z2072 u8 8)⟩,Z2946⟩,⟨⟨(R u78 Z492 78),(R Z4560 u102 102),(R u78 Z492 78),(R u78 Z492 78)⟩,⟨Z1397,Z5568,Z1397,Z1397⟩,⟨(R u45 Z2300 45),(R Z7701 u94 94),(R u45 Z2300 45),(R u45 Z2300 45)⟩,Z3318⟩,⟨⟨Z962,(R Z4957 u86 86),Z962,Z962⟩,⟨Z1573,(R Z5791 u102 102),Z1573,Z1573⟩,(R u49 Z2532 49),Z3609⟩,⟨⟨(R Z1094 u69 69),Z5377,(R Z1094 u69 69),(R Z1094 u69 69)⟩,⟨(R u107 Z1818 107),Z6811,(R u107 Z1818 107),(R u107 Z1818 107)⟩,Z2754,Z3830⟩⟩,⟨⟨⟨(R Z166 u8 8),(R (R Z4362 u86 86) u126 126),(R Z166 u8 8),(R Z166 u8 8)⟩,⟨(R u72 Z1246 72),(R Z5496 u86 86),(R u72 Z1246 72),(R u72 Z1246 72)⟩,⟨Z2175,(R (R Z7538 u64 64) u94 94),Z2175,Z2175⟩,(R u107 Z3035 107)⟩,⟨⟨(R u16 Z566 16),Z4612,(R u16 Z566 16),(R u16 Z566 16)⟩,⟨(R Z1434 u26 26),(R Z5585 u127 127),(R Z1434 u26 26),(R Z1434 u26 26)⟩,⟨(R u45 Z2335 45),(R Z7782 u94 94),(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3359⟩,⟨⟨Z995,Z4975,Z995,Z995⟩,⟨(R u79 Z1606 79),(R Z5824 u102 102),(R u79 Z1606 79),(R u79 Z1606 79)⟩,(R u113 Z2602 113),Z3656⟩,⟨⟨Z1152,(R Z5419 u86 86),Z1152,Z1152⟩,⟨Z1859,Z6869,Z1859,Z1859⟩,Z2819,Z3874⟩⟩,⟨⟨⟨(R Z323 u8 8),Z4400,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨(R u90 Z1335 90),Z5525,(R u90 Z1335 90),(R u90 Z1335 90)⟩,⟨(R u43 Z2225 43),Z7585,(R u43 Z2225 43),(R u43 Z2225 43)⟩,Z3100⟩,⟨⟨(R (R (R u79 (R Z772 u77 77) 79) u80 80) u111 111),Z4658,(R (R (R u79 (R Z772 u77 77) 79) u80 80) u111 111),(R (R (R u79 (R Z772 u77 77) 79) u80 80) u111 111)⟩,⟨(R u90 Z1455 90),Z5698,(R u90 Z1455 90),(R u90 Z1455 90)⟩,⟨(R u49 Z2490 49),Z7827,(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3496⟩,⟨⟨Z1018,(R (R Z5034 u102 102) u126 126),Z1018,Z1018⟩,⟨Z1656,(R Z5858 u126 126),Z1656,Z1656⟩,Z2653,Z3715⟩,⟨⟨Z1173,(R Z5447 u86 86),Z1173,Z1173⟩,⟨(R u45 Z1898 45),Z7253,(R u45 Z1898 45),(R u45 Z1898 45)⟩,Z2853,(R Z4064 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4260,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1194,(R Z5468 u86 86),Z1194,Z1194⟩,⟨(R Z2048 u111 111),Z7446,(R Z2048 u111 111),(R Z2048 u111 111)⟩,Z2887⟩,⟨⟨Z406,(R Z4508 u126 126),Z406,Z406⟩,⟨Z1371,Z5555,Z1371,Z1371⟩,⟨(R u107 Z2269 107),(R (R Z7659 u64 64) u94 94),(R u107 Z2269 107),(R u107 Z2269 107)⟩,Z3237⟩,⟨⟨(R Z907 u26 26),(R Z4720 u127 127),(R Z907 u26 26),(R Z907 u26 26)⟩,⟨(R (R Z1515 u77 77) u94 94),(R (R Z5766 u102 102) u126 126),(R (R Z1515 u77 77) u94 94),(R (R Z1515 u77 77) u94 94)⟩,(R u113 Z2520 113),Z3557⟩,⟨⟨Z1050,(R (R Z5325 u86 86) u126 126),Z1050,Z1050⟩,⟨Z1754,Z6758,Z1754,Z1754⟩,(R u113 Z2713 113),Z3794⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4340 u86 86) u102 102),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1223,(R (R Z5484 u86 86) u102 102),Z1223,Z1223⟩,⟨(R u72 Z2084 72),Z7501,(R u72 Z2084 72),(R u72 Z2084 72)⟩,(R Z2968 u26 26)⟩,⟨⟨Z512,Z4572,Z512,Z512⟩,⟨Z1409,Z5572,Z1409,Z1409⟩,⟨(R u45 Z2309 45),(R (R Z7740 u64 64) u94 94),(R u45 Z2309 45),(R u45 Z2309 45)⟩,Z3325⟩,⟨⟨Z970,(R Z4961 u86 86),Z970,Z970⟩,⟨Z1579,Z5798,Z1579,Z1579⟩,(R u113 Z2552 113),Z3617⟩,⟨⟨Z1100,Z5385,Z1100,Z1100⟩,⟨Z1837,Z6833,Z1837,Z1837⟩,(R (R Z2782 u86 86) u126 126),Z3843⟩⟩,⟨⟨⟨(R u72 Z174 72),Z4374,(R u72 Z174 72),(R u72 Z174 72)⟩,⟨Z1266,(R Z5500 u86 86),Z1266,Z1266⟩,⟨Z2196,Z7544,Z2196,Z2196⟩,Z3067⟩,⟨⟨Z579,(R Z4625 u102 102),Z579,Z579⟩,⟨(R Z1439 u26 26),Z5667,(R Z1439 u26 26),(R Z1439 u26 26)⟩,⟨(R u109 (R u78 Z2362 78) 109),(R Z7787 u94 94),(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,Z3413⟩,⟨⟨Z1000,Z4997,Z1000,Z1000⟩,⟨(R Z1620 u127 127),(R Z5828 u102 102),(R Z1620 u127 127),(R Z1620 u127 127)⟩,(R u113 Z2614 113),Z3675⟩,⟨⟨Z1157,(R (R Z5423 u86 86) u102 102),Z1157,Z1157⟩,⟨Z1873,(R Z6873 u64 64),Z1873,Z1873⟩,Z2836,Z3880⟩⟩,⟨⟨⟨(R u79 (R u72 Z331 72) 79),Z4408,(R u79 (R u72 Z331 72) 79),(R u79 (R u72 Z331 72) 79)⟩,⟨(R u90 Z1342 90),Z5529,(R u90 Z1342 90),(R u90 Z1342 90)⟩,⟨(R u107 Z2234 107),(R Z7599 u94 94),(R u107 Z2234 107),(R u107 Z2234 107)⟩,Z3104⟩,⟨⟨(R (R u79 (R Z776 u77 77) 79) u111 111),(R Z4672 u127 127),(R (R u79 (R Z776 u77 77) 79) u111 111),(R (R u79 (R Z776 u77 77) 79) u111 111)⟩,⟨Z1459,(R Z5703 u126 126),Z1459,Z1459⟩,⟨(R u49 Z2499 49),Z7834,(R u49 Z2499 49),(R u49 Z2499 49)⟩,Z3503⟩,⟨⟨Z1024,Z5043,Z1024,Z1024⟩,⟨(R (R Z1672 u80 80) u94 94),(R (R Z5871 u126 126) u127 127),(R (R Z1672 u80 80) u94 94),(R (R Z1672 u80 80) u94 94)⟩,Z2667,Z3722⟩,⟨⟨Z1177,(R Z5451 u86 86),Z1177,Z1177⟩,⟨Z1964,(R Z7289 u64 64),Z1964,Z1964⟩,(R Z2864 u64 64),Z4080⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4296,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1200,(R (R Z5472 u86 86) u127 127),Z1200,Z1200⟩,⟨Z2052,(R Z7457 u94 94),Z2052,Z2052⟩,Z2891⟩,⟨⟨(R Z455 u77 77),(R Z4524 u102 102),(R Z455 u77 77),(R Z455 u77 77)⟩,⟨Z1385,(R Z5559 u102 102),Z1385,Z1385⟩,⟨(R u107 Z2273 107),Z7675,(R u107 Z2273 107),(R u107 Z2273 107)⟩,Z3310⟩,⟨⟨Z936,(R Z4937 u86 86),Z936,Z936⟩,⟨Z1523,Z5774,Z1523,Z1523⟩,(R u49 Z2524 49),Z3579⟩,⟨⟨Z1065,Z5331,Z1065,Z1065⟩,⟨(R (R Z1780 u66 66) u102 102),Z6787,(R (R Z1780 u66 66) u102 102),(R (R Z1780 u66 66) u102 102)⟩,(R u113 Z2720 113),Z3800⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4348 u86 86),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1232,(R Z5488 u86 86),Z1232,Z1232⟩,⟨(R u72 Z2094 72),Z7506,(R u72 Z2094 72),(R u72 Z2094 72)⟩,Z2986⟩,⟨⟨(R u107 Z547 107),(R Z4584 u126 126),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1419,(R Z5576 u127 127),Z1419,Z1419⟩,⟨(R u109 Z2316 109),(R Z7762 u64 64),(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3333⟩,⟨⟨Z986,(R (R Z4965 u86 86) u127 127),Z986,Z986⟩,⟨Z1587,(R Z5810 u127 127),Z1587,Z1587⟩,(R u113 Z2556 113),Z3633⟩,⟨⟨Z1108,(R Z5393 u102 102),Z1108,Z1108⟩,⟨Z1847,Z6844,Z1847,Z1847⟩,(R (R (R Z2786 u86 86) u102 102) u126 126),Z3859⟩⟩,⟨⟨⟨(R u72 Z185 72),Z4384,(R u72 Z185 72),(R u72 Z185 72)⟩,⟨(R Z1278 u26 26),(R (R Z5504 u86 86) u126 126),(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨Z2203,(R Z7556 u64 64),Z2203,Z2203⟩,(R Z3078 u64 64)⟩,⟨⟨(R Z612 u80 80),(R Z4632 u102 102),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u90 Z1443 90),(R Z5681 u102 102),(R u90 Z1443 90),(R u90 Z1443 90)⟩,⟨Z2435,(R Z7792 u94 94),Z2435,Z2435⟩,Z3439⟩,⟨⟨Z1004,(R Z5013 u102 102),Z1004,Z1004⟩,⟨(R u16 Z1628 16),(R (R (R Z5837 u102 102) u126 126) u127 127),(R u16 Z1628 16),(R u16 Z1628 16)⟩,Z2636,Z3684⟩,⟨⟨Z1161,(R Z5427 u86 86),Z1161,Z1161⟩,⟨Z1883,Z7078,Z1883,Z1883⟩,Z2840,Z3884⟩⟩,⟨⟨⟨(R u79 (R u72 Z335 72) 79),(R Z4416 u126 126),(R u79 (R u72 Z335 72) 79),(R u79 (R u72 Z335 72) 79)⟩,⟨(R u90 Z1353 90),(R Z5534 u102 102),(R u90 Z1353 90),(R u90 Z1353 90)⟩,⟨(R (R u107 Z2241 107) u111 111),(R (R Z7604 u64 64) u94 94),(R (R u107 Z2241 107) u111 111),(R (R u107 Z2241 107) u111 111)⟩,(R u45 Z3121 45)⟩,⟨⟨Z830,Z4684,Z830,Z830⟩,⟨Z1468,Z5713,Z1468,Z1468⟩,⟨(R u113 Z2508 113),(R Z7841 u64 64),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3519⟩,⟨⟨Z1029,(R Z5054 u126 126),Z1029,Z1029⟩,⟨(R Z1676 u80 80),Z6545,(R Z1676 u80 80),(R Z1676 u80 80)⟩,Z2674,Z3758⟩,⟨⟨Z1181,(R Z5455 u86 86),Z1181,Z1181⟩,⟨(R Z1969 u6 6),Z7411,(R Z1969 u6 6),(R Z1969 u6 6)⟩,Z2870,Z4096⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23382 ok23382)
