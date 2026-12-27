import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H3_R1_H3_R1_H2_R1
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
private def s12426 : Store4 := (node (node (node (node (node (lf 90119) (lf 1026932878649892996) (lf 2039929) (lf 1004407179635572744)) (node (lf 3422724115) (lf 696403) (lf 3490079) (lf 936836692550746120)) (node (lf 19596091396) (lf 1126021966727823514) (lf 3252619) (lf 1153052360450097232)) (node (lf 16443138213) (lf 136905372803273) (lf 1294366) (lf 16443138213))) (node (node (lf 4630814725) (lf 114912455598217) (lf 17114816747) (lf 140752454778892)) (node (lf 2080579607) (lf 581655) (lf 3309875) (lf 8781587002582412951560)) (node (lf 15637815461) (lf 1585320401457348696) (lf 3383707) (lf 15637815461)) (node (lf 93696104730989123407757334) (lf 131957302001868) (lf 113261912113206) (lf 93696104730989123407757334))) (node (node (lf 11208302727) (lf 1062963875027697860) (lf 9445881518900173848766) (lf 17181696160)) (node (lf 101715631349897) (lf 9076798002143725928598) (lf 3457353) (lf 1062942981286101034)) (node (lf 11879669903) (lf 1594336947366314084) (lf 112160387203096) (lf 11879669903)) (node (lf 12416639129) (lf 62129856913457) (lf 112162400469046) (lf 12416639129))) (node (node (lf 13624500363) (lf 5436465225) (lf 3547567) (lf 140752455090226)) (node (lf 1319053) (lf 16711950553) (lf 3440993) (lf 1071986464424575084)) (node (lf 1450033) (lf 16443547845) (lf 7600959361861928157208) (lf 1450033)) (node (lf 139650796011678) (lf 13724918087124272316500) (lf 116562057658446) (lf 139650796011678)))) (node (node (node (lf 1106053) (lf 5302198343) (lf 13872496543863466033208) (lf 1004392886252634124)) (node (lf 46730922074117) (lf 1744981) (lf 3260709) (lf 7674584199774221926408)) (node (lf 161631833481222) (lf 761941) (lf 3449251) (lf 161631833481222)) (node (lf 12416491669) (lf 7449976939) (lf 131951999451166) (lf 12416491669))) (node (node (lf 10000375941) (lf 8560262142083443753096) (lf 208915397443676) (lf 1004407180038225934)) (node (lf 10671562903) (lf 1827033) (lf 3350935) (lf 1153025967607234572)) (node (lf 15637815433) (lf 141302345441441) (lf 3506559) (lf 15637815433)) (node (lf 9076653869361651925142) (lf 13503521126143666995278) (lf 139650191573046) (lf 9076653869361651925142))) (node (node (lf 10268778631) (lf 1695823) (lf 141304358904033) (lf 1071979317867429924)) (node (lf 7969822186296669536392) (lf 5973385241) (lf 3408207) (lf 140749435043890)) (node (lf 12819243151) (lf 1990891) (lf 136349643374616) (lf 12819243151)) (node (lf 2039993) (lf 13577312604388730732592) (lf 131953610063926) (lf 2039993))) (node (node (lf 112159649513604) (lf 7583965261) (lf 3195157) (lf 140752455188542)) (node (lf 10551960982613777399830) (lf 16711884953) (lf 3162467) (lf 1153035865225297962)) (node (lf 168232929902643) (lf 7449927719) (lf 9371864807339775852568) (lf 168232929902643)) (node (lf 175926021652528) (lf 16712114389) (lf 123159530176596) (lf 175926021652528)))) (node (node (node (lf 80273610948740) (lf 1646665) (lf 9445854497302812360888) (lf 950363984375562252)) (node (lf 10268876947) (lf 134704470204565) (lf 3227943) (lf 1153018270757289992)) (node (lf 1499303) (lf 1040479) (lf 3187075) (lf 1499303)) (node (lf 2007189) (lf 15906726091) (lf 112160789856286) (lf 2007189))) (node (node (lf 1105927) (lf 13893197963) (lf 14093884496544902398014) (lf 140752454844436)) (node (lf 12282159251) (lf 1728711) (lf 3506497) (lf 828750302298963988)) (node (lf 1044936280432214152) (lf 1153045214564909216) (lf 7379409281792660979736) (lf 1044936280432214152)) (node (lf 1515577) (lf 17114734831) (lf 1736788) (lf 1515577))) (node (node (lf 1138699) (lf 100949364644900102929465358) (lf 141304291786976) (lf 140752454991910)) (node (lf 2080595979) (lf 8120901705) (lf 3391829) (lf 140749837697080)) (node (lf 12819193999) (lf 7047258149) (lf 109961363914776) (lf 12819193999)) (node (lf 4228309023) (lf 141303419314353) (lf 116561655005256) (lf 4228309023))) (node (node (lf 1006739465) (lf 7584096337) (lf 3408153) (lf 140753864745076)) (node (lf 8191075032088930599054) (lf 679963) (lf 3285391) (lf 1153051258790969392)) (node (lf 16308953267) (lf 1908841) (lf 8265096191712208519192) (lf 16308953267)) (node (lf 46734412128261) (lf 8523817079) (lf 139653010145376) (lf 46734412128261)))) (node (node (node (lf 1409392645) (lf 99135754527527676485877828) (lf 9445854496202495295672) (lf 1044957718492545036)) (node (lf 14295441557) (lf 1098995421161226388) (lf 3244331) (lf 7674701293364533772296)) (node (lf 15637733541) (lf 2089183) (lf 3416479) (lf 15637733541)) (node (lf 31339772796967) (lf 7584194637) (lf 136350046027806) (lf 31339772796967))) (node (node (lf 4764852231) (lf 130305886871693) (lf 141304358985967) (lf 122607493185586)) (node (lf 1253401) (lf 1826967) (lf 3211591) (lf 828752502127525924)) (node (lf 163834346430474) (lf 942181) (lf 9150296712871999160344) (lf 163834346430474)) (node (lf 8120639513) (lf 17114718415) (lf 2080894) (lf 8120639513))) (node (node (lf 10403029131) (lf 8781650092016033906830) (lf 3219847) (lf 140752455024682)) (node (lf 10805797005) (lf 14564368585) (lf 3424599) (lf 140750643003460)) (node (lf 16040583335) (lf 16443580645) (lf 123155503644696) (lf 16040583335)) (node (lf 12819292319) (lf 9224480056519836713138) (lf 116561923440716) (lf 12819292319))) (node (node (lf 3288440841) (lf 123709085556937) (lf 3522841) (lf 1152999579059339272)) (node (lf 15100813471) (lf 1826971) (lf 3457393) (lf 1153055657374416952)) (node (lf 1466533) (lf 16175145191) (lf 9150593950447406153752) (lf 1466533)) (node (lf 117111478853765) (lf 16712130743) (lf 1004379691844468744) (lf 117111478853765))))) (node (node (node (node (lf 155655) (lf 1026937276696404100) (lf 66528306077753) (lf 1004380791624548364)) (node (lf 7748434236364146507923) (lf 1745107) (lf 3522847) (lf 1044923083607834632)) (node (lf 19596607525) (lf 6510321749) (lf 3375481) (lf 19596607525)) (node (lf 1515685) (lf 16712081641) (lf 109961766567966) (lf 1515685))) (node (node (lf 9463472261) (lf 128106595131529) (lf 1711434936395595868) (lf 122606285078542)) (node (lf 3691192343) (lf 974871) (lf 3359031) (lf 9002947931467330224136)) (node (lf 15637880997) (lf 1585320401457348688) (lf 3408255) (lf 15637880997)) (node (lf 105015642841255) (lf 1957999) (lf 116560447045686) (lf 105015642841255))) (node (node (lf 13355786375) (lf 936861435992506508) (lf 9408965512754617893054) (lf 1004393987374891044)) (node (lf 6789122479188201341064) (lf 6510288981) (lf 3490121) (lf 882802294725836848)) (node (lf 12819243175) (lf 1925349) (lf 113259898847256) (lf 12819243175)) (node (lf 16711622839) (lf 62129722499121) (lf 113261912113206) (lf 16711622839))) (node (node (lf 1155085) (lf 7583965263) (lf 3375377) (lf 140752455139384)) (node (lf 87971266199692) (lf 15101272217) (lf 3490145) (lf 140753327358060)) (node (lf 925745) (lf 15369543845) (lf 7822320290746845429784) (lf 925745)) (node (lf 4228325425) (lf 16712114419) (lf 131955220676686) (lf 4228325425)))) (node (node (node (lf 1138821) (lf 12027736546106405347334) (lf 13872496543862660726840) (lf 1004396184787566604)) (node (lf 1243006692703223812) (lf 64327135043605) (lf 3309861) (lf 7674593206973476683784)) (node (lf 161635054829607) (lf 761933) (lf 3473785) (lf 161635054829607)) (node (lf 16443187365) (lf 7449960491) (lf 139648580960286) (lf 16443187365))) (node (node (lf 13221601413) (lf 5302231115) (lf 208914994790492) (lf 140752454795278)) (node (lf 10268893319) (lf 1777863) (lf 3375425) (lf 1153035863212032012)) (node (lf 828759099600830600) (lf 141302345375905) (lf 3539327) (lf 828759099600830600)) (node (lf 9076626847213796245654) (lf 140203907735787) (lf 1638472) (lf 9076626847213796245654))) (node (node (lf 10268778629) (lf 61028331806735) (lf 141303956250849) (lf 140752454975524)) (node (lf 7969822190145161576584) (lf 6510288969) (lf 3440975) (lf 936849888300892216)) (node (lf 16040583345) (lf 133056612319460) (lf 139648178307096) (lf 16040583345)) (node (lf 16711622809) (lf 141303419363505) (lf 139650191573046) (lf 16711622809))) (node (node (lf 1171471) (lf 62128917192777) (lf 3227925) (lf 1099000917779185732)) (node (lf 10551960982613777399822) (lf 1007709) (lf 3178857) (lf 1153025970023153712)) (node (lf 1378164161762451474) (lf 6912794663) (lf 7822347312344609701912) (lf 1378164161762451474)) (node (lf 21475295280) (lf 16443547861) (lf 131955623329876) (lf 21475295280)))) (node (node (node (lf 1089541) (lf 57729259987013) (lf 9445854497302812229816) (lf 1004407179904008204)) (node (lf 1253525) (lf 1098997070630109380) (lf 3326247) (lf 7674647250169005228040)) (node (lf 12282290311) (lf 778271) (lf 3219847) (lf 12282290311)) (node (lf 16443023509) (lf 16846250155) (lf 113260301500446) (lf 16443023509))) (node (node (lf 1006706695) (lf 1679437) (lf 14093884496544365527102) (lf 122606553661476)) (node (lf 10671546503) (lf 1728663) (lf 3522881) (lf 140748226986004)) (node (lf 19998793738) (lf 1153045214564843680) (lf 7600770210677578252312) (lf 19998793738)) (node (lf 3825655833) (lf 16175194319) (lf 1835104) (lf 3825655833))) (node (node (lf 2885787659) (lf 100949364644900102929432590) (lf 141303889133792) (lf 1004399485335765034)) (node (lf 1302683) (lf 5973286937) (lf 3424597) (lf 1062953976402378814)) (node (lf 16040583339) (lf 7315693605) (lf 112160387203096) (lf 16040583339)) (node (lf 8523341879) (lf 141303419117745) (lf 123158724870216) (lf 8523341879))) (node (node (lf 3288457229) (lf 123709085573325) (lf 3424537) (lf 7674476113383164837896)) (node (lf 8191210140627843104918) (lf 1007691) (lf 3342703) (lf 8707800052675719594040)) (node (lf 1515699) (lf 66528037642313) (lf 8855392002071987912728) (lf 1515699)) (node (lf 11953940561512800755716) (lf 8121147447) (lf 139654083887216) (lf 11953940561512800755716)))) (node (node (node (lf 2483134469) (lf 99135754527527676485877768) (lf 2056315) (lf 1062972117002059788)) (node (lf 14295408773) (lf 974937) (lf 3162419) (lf 7674728314962298044424)) (node (lf 12416589991) (lf 1826975) (lf 3506557) (lf 12416589991)) (node (lf 34638441930791) (lf 1080994218402152652) (lf 139648580960286) (lf 34638441930791))) (node (node (lf 4765048839) (lf 130306155323589) (lf 141304358985919) (lf 122607895838776)) (node (lf 31337759285257) (lf 2023623) (lf 3293511) (lf 1062939682751217700)) (node (lf 15704875146) (lf 876647) (lf 9371657641756916432920) (lf 15704875146)) (node (lf 1515703) (lf 1974385) (lf 131954818023496) (lf 1515703))) (node (node (lf 11476770955) (lf 1712209) (lf 3252619) (lf 1004407182319927344)) (node (lf 1319067) (lf 16711885013) (lf 3318163) (lf 1044949473497514064)) (node (lf 16040386703) (lf 15638241477) (lf 131951596797976) (lf 16040386703)) (node (lf 17114325175) (lf 2007157) (lf 123158993305676) (lf 17114325175))) (node (node (lf 5436219405) (lf 132506252353741) (lf 3359007) (lf 7674512142180183867400)) (node (lf 123705863954585) (lf 2056403) (lf 3482023) (lf 1153035866567475262)) (node (lf 1466517) (lf 16712016103) (lf 9150666008041444212760) (lf 1466517)) (node (lf 117111747289221) (lf 16577880247) (lf 122606285029384) (lf 117111747289221))))) (node (node (node (node (lf 155659) (lf 1026937276964839556) (lf 13872496543863466164312) (lf 1004384090159480844)) (node (lf 1220629) (lf 1990867) (lf 3178789) (lf 1062937482117349384)) (node (lf 160535408844804) (lf 794717) (lf 3408249) (lf 160535408844804)) (node (lf 1515669) (lf 16712016073) (lf 112160789856286) (lf 1515669))) (node (node (lf 10000343173) (lf 8560226109437932765320) (lf 208915397509228) (lf 1004392886386851854)) (node (lf 3691241495) (lf 103367511432038938879508502) (lf 3424567) (lf 1153035862943596552)) (node (lf 12416589961) (lf 1585320401457315920) (lf 3441023) (lf 12416589961)) (node (lf 7010591510958326464662) (lf 69826572574799) (lf 131953610063926) (lf 7010591510958326464662))) (node (node (lf 1122313) (lf 1062963875027697804) (lf 141304358969585) (lf 1004396186398179364)) (node (lf 7969714099905612644488) (lf 5973385289) (lf 3391821) (lf 1062946279820984368)) (node (lf 11879637135) (lf 1990885) (lf 116558433779736) (lf 11879637135)) (node (lf 136901614297241) (lf 13577312605488510795824) (lf 116560447045686) (lf 136901614297241))) (node (node (lf 13758472331) (lf 53331750395977) (lf 3457297) (lf 1004417078864248894)) (node (lf 1302559) (lf 16711885001) (lf 3514795) (lf 140753864228980)) (node (lf 1974449) (lf 7449944167) (lf 9150485864056349065240) (lf 1974449)) (node (lf 21475344440) (lf 16443662549) (lf 136353267253326) (lf 21475344440)))) (node (node (node (lf 1138823) (lf 13893181639) (lf 13872496542763149099064) (lf 1004399483322499084)) (node (lf 1243039678253408274) (lf 102762974726248130400632900) (lf 3162407) (lf 7674611221371986198536)) (node (lf 161635054706694) (lf 794719) (lf 3506553) (lf 161635054706694)) (node (lf 1351829) (lf 16040960235) (lf 100066161770526) (lf 1351829))) (node (node (lf 13221666949) (lf 13893214411) (lf 2089087) (lf 122606285127700)) (node (lf 12282175639) (lf 2023641) (lf 3408193) (lf 1062937482520002574)) (node (lf 1044936280432230564) (lf 1153045214564909264) (lf 86871619387416) (lf 1044936280432230564)) (node (lf 9076653869361651826838) (lf 140203907735783) (lf 1671244) (lf 9076653869361651826838))) (node (node (lf 13490135177) (lf 100949364644900102929465414) (lf 141304291852528) (lf 1004396186532397094)) (node (lf 7969822190145161560200) (lf 8120967257) (lf 3457359) (lf 1062950677867495480)) (node (lf 16040468623) (lf 1876069) (lf 100065759117336) (lf 16040468623)) (node (lf 16711622809) (lf 141303419347121) (lf 112163608428616) (lf 16711622809))) (node (node (lf 5301854223) (lf 6510223433) (lf 3277077) (lf 1099008066416705644)) (node (lf 10551960982613777367054) (lf 761883) (lf 3162479) (lf 8707800048277673082928)) (node (lf 168232929878034) (lf 16040927463) (lf 9150512885654113337368) (lf 168232929878034)) (node (lf 1613893) (lf 1117027414004498644) (lf 139652204838996) (lf 1613893)))) (node (node (node (lf 1409359877) (lf 40136939708425) (lf 9187586568371679461560) (lf 1004410478438940684)) (node (lf 14295441557) (lf 972894631594852500) (lf 3162411) (lf 7674674271766769500168)) (node (lf 11879637157) (lf 1843423) (lf 3375485) (lf 11879637157)) (node (lf 1499191) (lf 15772246187) (lf 116558836432926) (lf 1499191))) (node (node (lf 2617319431) (lf 100344827939109294114947140) (lf 14093884494345342271550) (lf 122606687879206)) (node (lf 12282224791) (lf 1827015) (lf 3547567) (lf 8707800032884510294036)) (node (lf 19999309867) (lf 843877) (lf 7822131139562495524888) (lf 19999309867)) (node (lf 8120639543) (lf 17114718443) (lf 1966192) (lf 8120639543))) (node (node (lf 2885804043) (lf 100949364644899552838074382) (lf 3162371) (lf 1004407181917274154)) (node (lf 1269907) (lf 8120901657) (lf 3473749) (lf 140750240350270)) (node (lf 16040419471) (lf 7852564517) (lf 113259898847256) (lf 16040419471)) (node (lf 8523341855) (lf 9445818464106941382832) (lf 131954818023496) (lf 8523341855))) (node (node (lf 5435940877) (lf 123709085573321) (lf 3473689) (lf 1152998479547695112)) (node (lf 8191210140627843104910) (lf 614427) (lf 3375473) (lf 9002947957855609290808)) (node (lf 12416606373) (lf 13282196226605860044900) (lf 9150539907251877609496) (lf 12416606373)) (node (lf 117111747322053) (lf 8523800631) (lf 9371900862525073948744) (lf 117111747322053)))) (node (node (node (lf 2483200005) (lf 99135754527527676485861384) (lf 1040507) (lf 1071979316256817164)) (node (lf 1745045) (lf 729111) (lf 3195187) (lf 8560226073697495678984)) (node (lf 15637815463) (lf 1843297) (lf 3539325) (lf 15637815463)) (node (lf 34638307680295) (lf 131957302051044) (lf 1490998) (lf 34638307680295))) (node (node (lf 9597689991) (lf 114912724033677) (lf 9445881521099734106334) (lf 122608298491966)) (node (lf 10330573028832560988180) (lf 1630359) (lf 3408201) (lf 140748495519780)) (node (lf 11879669927) (lf 942183) (lf 100065759117336) (lf 11879669927)) (node (lf 12416639129) (lf 62129856946281) (lf 136352864600136) (lf 12416639129))) (node (node (lf 13624254603) (lf 62127843434573) (lf 3260675) (lf 140752455073840)) (node (lf 1269901) (lf 14564368537) (lf 3375457) (lf 1098992669026058320)) (node (lf 16040583311) (lf 16443613413) (lf 136349643374616) (lf 16040583311)) (node (lf 140200551833759) (lf 8121131109) (lf 131955086458956) (lf 140200551833759))) (node (node (lf 1225023082331226120) (lf 132506252353737) (lf 3440927) (lf 792721504474628104)) (node (lf 15100813465) (lf 2056395) (lf 3506545) (lf 1153051259730493502)) (node (lf 2007219) (lf 16175145189) (lf 9372026936926361485336) (lf 2007219)) (node (lf 1026937276964864197) (lf 17114783927) (lf 1004392885984198664) (lf 1026937276964864197))))) (node (node (node (node (lf 1161938600137375748) (lf 1630279) (lf 13872496543863466164280) (lf 122606285062156)) (node (lf 46730922074131) (lf 1728659) (lf 3227941) (lf 140748226887688)) (node (lf 160535408844804) (lf 6241820749) (lf 3424633) (lf 160535408844804)) (node (lf 2007225) (lf 9150666052579048063176) (lf 116558836432926) (lf 2007225))) (node (node (lf 13221568645) (lf 8560262142083443769480) (lf 208915397509212) (lf 1004393985898496014)) (node (lf 10268893331) (lf 1777875) (lf 3506487) (lf 1153022669072302092)) (node (lf 15637881009) (lf 123709622460577) (lf 3473791) (lf 15637881009)) (node (lf 9076653869361651925158) (lf 13503584177088541573222) (lf 136351656640566) (lf 9076653869361651925158))) (node (node (lf 4899151881) (lf 1062963875027648652) (lf 141304358969569) (lf 1004407181514620964)) (node (lf 7969822190145161576596) (lf 8120901717) (lf 3359055) (lf 828760198708920370)) (node (lf 16040468647) (lf 1990887) (lf 131951596797976) (lf 16040468647)) (node (lf 1515673) (lf 13577312605488242360368) (lf 123157516910646) (lf 1515673))) (node (node (lf 13758472325) (lf 5436448841) (lf 3178773) (lf 1071979319612260414)) (node (lf 10551960965571011592206) (lf 14564270233) (lf 3539297) (lf 1153035864956862502)) (node (lf 168228903346194) (lf 7047274535) (lf 9371846792941266337816) (lf 168228903346194)) (node (lf 21475344432) (lf 16712114405) (lf 139651802185806) (lf 21475344432)))) (node (node (node (lf 1204363) (lf 15503794375) (lf 9445854497302812360920) (lf 1004403881369075724)) (node (lf 1243039678052057092) (lf 102762974726248130400632852) (lf 3211559) (lf 7674638242969750470664)) (node (lf 1324114369164140550) (lf 778319) (lf 3539321) (lf 1324114369164140550)) (node (lf 2007205) (lf 16846266603) (lf 7822239229252087496734) (lf 2007205))) (node (node (lf 13221798021) (lf 15772262603) (lf 14093884496544902529118) (lf 1004407180440879124)) (node (lf 10671546515) (lf 1777815) (lf 3440961) (lf 1153035863346249742)) (node (lf 1044936279761125512) (lf 1013431976446263456) (lf 86871619387416) (lf 1044936279761125512)) (node (lf 9076653868811560468630) (lf 140203907735759) (lf 1687630) (lf 9076653868811560468630))) (node (node (lf 900803497552822404) (lf 100948774286038799349235726) (lf 141304291852512) (lf 1004407181648838694)) (node (lf 2080595987) (lf 6510288921) (lf 3490127) (lf 1098979474886524984)) (node (lf 12819194023) (lf 7852597349) (lf 7527091320773662916632) (lf 12819194023)) (node (lf 1564735) (lf 141303419314385) (lf 113263120072776) (lf 1564735))) (node (node (lf 927828394254614662) (lf 7583965257) (lf 3375385) (lf 140753462091886)) (node (lf 105014166282383) (lf 680011) (lf 3211631) (lf 1153035865627951152)) (node (lf 12282388627) (lf 16577798375) (lf 9371873814539030609944) (lf 12282388627)) (node (lf 46734412161093) (lf 2023543) (lf 131956428636256) (lf 46734412161093)))) (node (node (node (lf 2483101701) (lf 57729796874309) (lf 9445854497302006923448) (lf 1004417075508805644)) (node (lf 10268876933) (lf 1098997070630109332) (lf 3195179) (lf 1153022668803866632)) (node (lf 12416508069) (lf 1827023) (lf 3391869) (lf 12416508069)) (node (lf 34638441930803) (lf 1941613) (lf 131951999451166) (lf 34638441930803))) (node (node (lf 2617368583) (lf 100344827939109294114947084) (lf 115457101795695841518534718) (lf 122606956314666)) (node (lf 12282159239) (lf 2023647) (lf 3293509) (lf 765702107344224292)) (node (lf 163834346430474) (lf 876645) (lf 8855148807692109463576) (lf 163834346430474)) (node (lf 66524279136281) (lf 17114718439) (lf 2031736) (lf 66524279136281))) (node (node (lf 9597722763) (lf 8781650092566125297862) (lf 3187075) (lf 1071979318270083114)) (node (lf 1269899) (lf 15101272277) (lf 3359063) (lf 1062957274937262148)) (node (lf 12819161231) (lf 6778560549) (lf 116558433779736) (lf 12819161231)) (node (lf 69823216672799) (lf 7852679219) (lf 139651399532616) (lf 69823216672799))) (node (node (lf 3288457225) (lf 132506252353743) (lf 3490073) (lf 7674485120582419595272)) (node (lf 10805829785) (lf 1007643) (lf 3408241) (lf 1153051259327840312)) (node (lf 16443187379) (lf 13282196222757368004680) (lf 9371900836136794882072) (lf 16443187379)) (node (lf 125907840344261) (lf 17114800375) (lf 9150593983432754987092) (lf 125907840344261)))) (node (node (node (lf 4630683653) (lf 128107132035269) (lf 17114816755) (lf 1099000914021089292)) (node (lf 1237015) (lf 974919) (lf 3227955) (lf 8707800026287440527368)) (node (lf 12416589989) (lf 12986944728738600517712) (lf 3359103) (lf 12416589989)) (node (lf 93696104730989123407855638) (lf 131957302051020) (lf 112162400469046) (lf 93696104730989123407855638))) (node (node (lf 10134560903) (lf 130305886822541) (lf 9445881521099733975230) (lf 130856850292846)) (node (lf 10330573028832560988168) (lf 2023575) (lf 3424585) (lf 1062940782262845478)) (node (lf 12819243179) (lf 942187) (lf 1245208) (lf 12819243179)) (node (lf 16711622839) (lf 62129856946225) (lf 109963377180726) (lf 16711622839))) (node (node (lf 11476787339) (lf 5436465229) (lf 3514795) (lf 1004407182454145074)) (node (lf 1319061) (lf 15101272265) (lf 3408225) (lf 1062977066146562152)) (node (lf 1071961176731369614) (lf 15906676933) (lf 139648178307096) (lf 1071961176731369614)) (node (lf 17114325151) (lf 8121131093) (lf 139651667968076) (lf 17114325151))) (node (node (lf 1225023082331209736) (lf 1080978823360118984) (lf 3473695) (lf 828750301493657608)) (node (lf 123156108132504) (lf 2056347) (lf 3178869) (lf 1153051260133146692)) (node (lf 12013838485) (lf 16712016101) (lf 100066161770526) (lf 12013838485)) (node (lf 954875284611965060) (lf 9372063017957968363702) (lf 1004396184519131144) (lf 954875284611965060))))))
set_option maxRecDepth 524288 in
private def p12426 : Prog := (q (q (q (ReplayFast.packedGroup 6 0xc8c1e1842888330a0c149441189ca138a201c095052d0ede18c81df076211021dac3b5076e0d2a1d6c3b108790eae1d583ad06950f8617480c687830ba40ac433d86220cf20bfc2c9050205fa1cfc4e509610e061728381082d0c0e20e830306c60e4e26e838f8a42147a1bbc31107ea074c218436386220fd40eb8430869f10c41a0c51f0a4212ac0f2433f83aa0c4c19ec305022e065c28b829b0a32137c190433b87ea074c0cb4331862a0cc219bc20d044d056e0ad8426866b146428b432789a2146425e419b8a12134a0cbc311083a045c21885170a32148a0bfc28f017a134428c847082b7133c28b4159815a031a0a9c4e50901053e204814789c61394286413b83ca04d623d811d8a4212aa08bc41d084d045618a839e820f0fdc1f482db082503be16c829480c307d414a403183720b5405f40138a1a00162728476800300c434c80010d26001434a819700261214288849b02fe056a002c0010d26001434481850cf6007404081870d460d541eb810700ab05b423c8484806300c402a868a806300c434680050d12004c08a84850cee14440ae80ee8063000434981530d420da409d8335091900060b9869500261214288848d00c21a2c018869900021a340a8819b0ced0186018869900ab004c2428511092a053c0ac8157064e1a32018c0610d1e05cc0f186948003045c00984850a22125400081330d16015401841178d420e2c09a84990a02121c009406180c21a3408b868b066a000208bc0610d1a0014344811d0d3a0d440a381170d4104de029813682d30e3c0b443358a221214009406180261214288848d02e6018434a43278d4219dc11fc38b047d004e00280130d11045601b8115021a0cd419d8103031208fa08ac48d091e14442898485092e040c19b823e8027040c08a810106a61a8c009869e85170aac1568326847f015409b423988da13c4244419d87f204f617283850829018609e813f0d16018434c41898e3e12120bac4db096d05ae248848482d308e4180415b8cf6037c340411986de0d2a08bc38b026a12642808487020500861c5813480270d7400286890026008400e801b0d3619ec3398291040904561aa810281df1a841b4838b0679000624a848d026a04cc19d80010219037600d81008063056c33b4005800a037434680ef07161a8419d81170d2a05e43498031032e1c82077c00502321a7407783650d420454390412388220ab420c4115800a045c34a811506c503be0bc80ef0d2500c60c6818f0cf61a8c04083d70e4e00c2077c00502321a740c6818f0cf61a8c1eb834f0062115c27483408063001408b869502321a74201834f09d613fc1bb83e104220a2a002c16902ea1a2c0b481230d3a0d9c06e868d0d26001424b8459091e042c38b819d0cee1a640b586930d1604540b481230d3a0d9c002849708b2123c085819d0d321c5c33b810d006213bc0c4868f02ba1a841e083a9049203bc03740058d1605a4091869d06ce0374002868c82d7057411f4005826a04cc19f8001000a043438e816c82d30374345868d0d2a05ac0bc86930332042c2478459092e12740b4833f02690d8e0f1868e867b123424a810d000204da0b5c33d0d160d8c0bc818d0d2619ec1c98081000205aa1b1c6950d1606641b1418986c6014406e868d0312123c22c849702650626028839301ba1a2c346810b0e2e06640ce86770d2a1a640ae86a1071604dc24c845b093e06221c9c0dd0d161a3419d833d06ce04dc34e84970932048c22c845b0d2a123c24f81990e36042211fc38b0d4105ae0b5871d0211055622a800681bb045434781550d2a078c34c818d031e05e433d86a30d2602041eb823f0d1606640b5849d08b2123c06e810a847f055434a81150d1e078c0a7869882d306640b4419b80c200dc34c80dd021905560aa872481df03bc340415582aa06260c581890d4619ec1eb808102d9055608b868b02461a741b3849d08b2123c09dc10b021a067401b869902a219da06ec3690e4501860cd810b02120da401b86a102aa19da02dc05b01ba018409d83930601081611f82048e4f115c24d816a88f3144424d446188c211e2392c1750d251c8e0a986a08e43056434c44918a2212321c8c45b0921064e1c783910601060602981328243123c2898496822b0454090417f8102059a090c1930d461a2c0bf867b023e1a5409081810d3a1a4c1b380810332059c24e8459091e042a0c9c68b03260d8e0bc8692805f00bc1b1820085170a24145869b005e0d8c101471f8a2212520c9c11f0d2a06641eb817f0cf602040b5849d08b2123c090869d06ce042a0bfc11f0d2a0454090817f03261a2c34e86930d460d9c0cc83d7021605a438ec48f0a26127238dc00302d51c6616c829687431404243439586a600740834061872a018409d439f85ae0cba1a1c39f06860e8238bc03702191c56290847a8e2700d41b3810c8e23141c28484ae864f0c541948327087a0bf412b44c189f61302308c31505060b5c16040f181a603c2114c6110c260b02112c22905560892387c0d501ae0042386c4df0e17146426844cf8a32137a12cc23104b1117e22f84ce8e130c5413c832c819b120427285288187033415780c2870f0d641c3470785aa06dc204470583a20172181c30d05860c0c190470381a603ca02ec0a501d1016602c805d0601) (ReplayFast.packedGroup 6 0xb8c198445b871a0e6a1ffc22306b6009c101436f81fa1c62192c09505290c8e139832c85df0b5c198426d86de0ffa0aac2cf04da011c192845b0a2100ce00a869501da0344067803302aa023a0a3c4c508b20c8a07ac2cd04d6051c24b406185b207d403083db010a03d2152c47f093e11f4189806d04120a94177824e817b0b5405e432385aa0c8c274424d85e60932191c519017903d61f9832281670b640304029805200ac14a40af8d3a02bc06982af016603d4071829500ae00ac008474b8dde01e435547498812069c21540af815e1a72280c0b30a01158e16382d10ac5135e1ef84d68bef07bc26bc4d70519108621084428ae30b3416382d50ae10a3e183828e8aeb15d416785f68e4709dc1994677858e0f7c18487228647028c33b430d84f60cca138c2df066107e6138832281df0744052830d03c9026e0fc809b01dd1d1e1ef84088e8b002c0274743876211021f3c3df0a410db620b843f08820f9c1b6841e8e83011c1b983468e7f0444096472780da1c9c1284169870a105a06cc22f0486090406c816882470e0c091473d86c207f2345c4470d151cee38780110e730194071473788220c8239ac1c701851cce10682568e63012405580c4846f0bcc11b470989760cd41cc87090469032602480ab01911cbe01581fe8e5b0afc06343f584120c3a188c3f50621120e25f84c50905032617481cd01911cae05480ca8e4b024c392472984a60944150872785ea039a392c1cb01850106020812c883307b41ed841883bb0774079472389ae0a3a390c02b04011c6e22c84ca8e3309f416f832e8e1b12fc10d470985e6108a383c1bb0da11c16050830f80da0c3a381c49f08fd1a8e15184088d2706ec2724387845e0d2a1b1c1d909c90a161fd8171050901a6179842e80b30164034405d8e2a0e3c1b1805c86b30b5c19643478a22004c2894025804a013a058c359070e0d1c1f640838162020a265c47d09960c3a290c511002613a228cc3db0a41144e0db86928a23028c0db80be8a130fc41c9448387be0dcc24143e9816e0fa2283c70d051913f638a80e688bf117c27e4501815e004227dc3f10623107418843c587320f12041c16f010513ce1b08200899b08b412b417f85920f7c184828f02fe1c2c15184cc842b0fcc164828107be0c2427485030a0a12f43858215051913b617a824e89cb04440d6440589da101226dc4c509b613940f683db053105560aa846689e30f7c2744147828e0c92276c29f043113961b9840c89b712fc262837304320a7c20544d98456093222ac111034908961c2822488630094013829487d302c4008421d85d20872187c30f07d10c36186845481d70c4c0754325861a0c92127c30f049d0a3e140828e851b0a041464323861a0c8a188c3110861039e18980e681db0c4c0764433862210ca217c311085d10de188843684ab0c3c12a4253861e094a126c30f04990946187825089871394261446b8a0211aa234c51308d1119627d8464854b142415244c58a12141a25dc519098912a625484f28417136c105446d89e211b20aac51102a912e628884ec854b1364152420b8976082a22ec4b90415001e22e800681d30c4c074431f861a0c7a0fac2d903e91a8606980f7015203ca21ac311086913a61f9870687b30c4c38243c181fa13a2143c1c5078103be14180ee833b070c0ce40f1863603c212cc31704b10a1614283d881070a1c0414333862a0cca197c315065d0cb618a832c85330a0c14c429585060a5212bc31704ad110e18c8442887b0c6421e469d86361c0a079c31b01e503d618d80f4887f0c6421f44418632110213cc2df04f10b6e16f8708852f0b6c141809d052d0fa607382f5049d0a5e1f482968d3708b412242c1862e0834160421d818e030c15f8045082a0dc410e4279862a09e4197447b862a11ea190c30d06411a660d384268ce706f43394695862602840744521810a0a4a25fc509097d147e29083110a3e10c21d6c31907591a4e1f9840a8d1f0c6c0ef80f2826b0c4c09a468d8412086a345c3f70825075e05080bc80bb0c4c0eb805c898f1484263468988b212ba0fac28303e9018614180608d03139c28bc4b303d513e627d84f882770c4c09d41a7834e145a33bc2d50ced135e26b8408869f0c441a7467b8762114a1c9c30d060a10741c94677817a004c20441a78a3214120d2c1a5057e069a241c483080919ce04a80ad05ba031a27fc28107be0a3a277c3990da513a61718481815a06f4240413581d204d40f4411d823a079a271c70f01c5135e385850489a70fc40cb44d185061c62267c28103de0a32251c521094513362828408897b148426b82a486c70bdc1b144b78506025416e8296896b0c5413e82df065912ce25a84b2894b149c24fc4fb0999127602380be819b0c4c0eb80cc872710c41c9832089370b4424bc3730815121e18a80f9090d100e1418402892b011c000448f80b20042246c0470435121e05a81d90e05120e14f821a8903024c063447b84f60cb2066c41d019a017223bc4b5090511ce28484a488b7138422cc50908e503360668362827704ec07444578a32145c2144455895612c429084e508f6138c07482ed06410d060e9834106ed047608e851e883f108420f834a873f12041cf81e685270a0c14b41f583ea0a4a1e1c305061a12ac26e851503ce)) (q (ReplayFast.packedGroup 6 0xe2106c1530b7104ae08881bb025502de04580b70b91069e22483af04ee1c8c145832c816f0ff418a82c1041a09d405b83e9065a1c3c11883010872095a045c4490969015618580a105aa01b402a829f034e102417b84fd0a050156036822b06160bac12782f700aa1322009c2d5008e0dcc05f8013045100e61fe81db0881001e01c80cf01a2001c236808a82af0fcc0da840880a306e4262845908e6055c27480510062067c0d083d7010205b438e871286ab02741a9c3eb05250d36042809d02fe17a21a4c43f0cf6110a1a3c1ef0aad0d16023868684030b5c14984f3021106be11084310401044e08981ae866f0b1c27f431f8aee07bc2b3429981060ff41f48011022606b20f8c1f1068a0d241cd41a7834e1022147c4d1053107c61ae83ec80770a04147828d097a02040f8803b06d6022c234845c8083010409840d5808e16fa020c041009d020e06a808284cb09940f78507063d0c9622d842107350a660178298863707442e543178b1a166a17fc2df04ea0cda175c22b00da039c381824e846f0bac378418183a202840dc818109d2140c2878715096608da0a9c0a10372075409a84fb0a4a14a422c8153006201dc076413b83aa04ec17b834e85f302840dc84a7094600140a984ab006208de076807703d101c618580a10a061414286871509760cd4002842300620bdc11b807101cd0bae362832b0dd90ae615c86cc846f0bac11b413587e207540f4813509560bdc28f42b98dee0cac37940c185ae030215bc2d50372102a0d3c1a708450ad61bc837d083d081604982048553014c16e84f308050a56156872c85230bfc071424d8126014c16e840306c20804218824b830e030a114c407053610320e0c1db07fa02b40e084e4840b013439a41e38126071c06341dd87e207540cb41a385be09d4197419985560cba0c4c2d703070274149418185aa14820b5c2d5068d05762b8857482af0b54289415185aa144209cc41d06ed04de16a8562825b0b84345410b816a0772084c2d70529040e07e849681bb0e9412684328183027414a405f81260a1a02ac3350845014e16e832480a306e405e402b84d20f12010c2e1088e0fdc1b6868a803b1094175842a8037005c1a88713003305ac08240038182000c18c831b055200640bc817d02f60a4c070863d03c2068c0ca862d0c6618d400e801b020a12142488109006a00dc2fd82910c45006e1a6835706aa0d4c335866d0056081200cc0c10006038431e82b900320adc18c831b03c204440d5401981820c6418d80190376078200cc00301c218f2001c02100aa030400186230c0e18f431d815102ba055c31b863f0c6a0e2c1b4813709320e841c880dd021618cc0cc81790c71000e0608055056a0adc18a82b906360aa400d805101fe1a540a48141029a189c05c82290c5e1954333801900a60e2c09c8499072211ac04580030e2d014600d80c10042015431481e30c55006e060802100aa006c31483890c55006e028865b0c1a054432980530035014618b82b5056e0c6418a82b906360aa4081803d01be03fc03780b900a2017c00d82290c5e19a4227845100f6190420a83cf0cc9006e0ae81570c3e05e409683750cb2192c310866f003604041c581888207040c18c831b03c2187c0d181790255040e15a82b705720aa411480790c01030618c831b018100860dd8020818316e403ac1d50b010086010874d06320c540e4864e8043060c02a80750c061824081815102ba121430580210c3901d603a83150636030431181c701fd030600d8101090a124438f815102ba055c0c086370c9a195c06086150bfd01d6319862502a205740ab86450c92190c0c084990722030430a85fc80ab0c6418a831b05f201d402a85f9089d015603a81830c96188400d818502e6061c318866100aa19c203ac24b00ea0adc18c82b90636078408881ab02f606540bc817d0346188431886710c96194400c8355020a00dc0b58108849701d4125838986ea0adc18c831506360aa42278415031e08fc0f0437586320c54227838308a1092e03a81e38ea605f415b831905720c6c302407580ea184c30781e30c1a188418c8315089e11443a783cd0ea610041dd83cb07a2185c30d818f0c3a186430483650712092c1a88375075212e4275407580ea191c334865d03c6198a323c6470cbe0adc18c831505521d5a32fc2b7057205f40d4874c8c8f01d4039865a8c8300640be818f0cbe191c040808b0472037203ac2b7057219043a7875302fa06a43a680750cc91906334874d02221d4202ac355020a02041eb805485f30be415b8319062a0aa40718185032219043abc44f08a21d561c184148ea70adc18c83150552113c22883d108291d3e18c831507a611421e6c319062a0f3422840c181821d3a3a8c2b7057206bc0b981ac8e9f0c5418d80fe8e9b0c6c3a6858d83aa074c2c6474d8632172c18c831b03a2166a34ac3150636024c07f464f889e19a230fc2b706320ae418d81e102ae06aa30ac0350e2d18160f081430355043e01a810e85230c5c18d86948207040414881028bf3072c07f429186aa187c1a8861906ae185400b801d0bf20a4430246278c9e05240a186268c9f18a40a2864e85230a441ff40218e3e008238bc369021908fe0dd873e82431c5c090823e8d2b015c28cc03d00dd06260c48138892f) (ReplayFast.packedGroup 6 0xf7c37281f10dc6015401d85db04ee170201dc3df058e0e6401d82770b91015617c839900a9026600380a5013217742a981b905aa17042ec85db013a0fcc13b80f507b613442e640998802001c22980990bd6000404e82cd04ce1acc26e84e10e2a11642ad81b9014202fc2e4803383a200ca052c401000e114c17c8401000e114c02a809987320d0c37140558026156a028c05109c1004e0dc8706800f0c7400980b905c6026409d85230e16029400f80cb06120cdc003808500aa02c2065c2e3065e0c7413e8001049a176204cc01301720c740528099000e0f0405882350b95029600982e301720c7404c82c7000e0f0405885c904f2024c2df832f06e609bc13985c3041201b4065809f0996071c10684828133029400982e3065e09cc12d8279078202642e885e1049e171204cc0a500260b8c1978099021207ec11e82e30e62138a052c01305c60cbc18e80a500260b8c04c81a1021102c600085c0814b00042ec409b82c6079a00fc27b065d001e1ef8309058e0a0418983f3036a0744052815709ae19dc281801f0e2a12f41ec800701d9022e1cc85a480ab06f40ac40138026054c009805501030c241ef81dc80ab004c216840100aa08a42ab4055863a00be00085528027088413c801304f60c3408a8449026e157c0dc80a10bda175c18483df008e060401885cb08e211840dd870b0a1e1b2c14682170819004e11082790802004c226833304b609cc2af85d70136179a009c27900aa04dc04081b90142022c05883df01ae004c01785be81af022c05883fd01ae0cbc15781bb02220b4206bc3df04b606e40dd811103b604bc06ac17d034902c60dc82790ba21d0413780d50b89022e0dc80a104f217542f5804706120f7c018846f08e2118438a84c70e16143c146840d0426085c38280b10bc5020602a82790aae0f7c2ad808b0102096c13985510a9a093c2aa408b80aa155c1ef855b04f2022c040c40101021542045c55b04f2096c13983fd061215442aa837302c601b41048257074606ec0ed808b022206b404f84cb03360cdc042829100ca019c1f440d58136035413985e081630ee40cc408d8d1207aa040c26f06e61b7405886da80ab02040dc818907b601542da4081822a02040d881b5018202740fd823d01c6035c29e81db0531020608a82890182062404e823b030e05f40c786c70d621b3435c8081011a08e41ca42f98e0e06e42a94221844216b2179c457095903a61cf80e885e30ed404542eb82220ff4168c1db03590b06166826684530454177827b0899032e1ef830904120b4416082290362031c0658085008a0cdc193821a85830c2416885050a161c2c26083370d1a021402280c48553106c213419984e6066426642a584e60cba145c2e3065d09de0ab85030a1a1c5420883d905da0c820a7c3ef07fa171c166814f04cf0c14190425f8762022a12bc3c708be094a127c06d05a20fcc0e880a5054a03b204dc0a10135092e28b850e80ab09e408a82d704b609cc0b181eb095612b42578715098e0cd42628055003a08a411585cf077a1c9a11ac449061908c6131826f0ac108ae14e86a284430c740004219861610a4179823480ab0dcc16884c500aa0a7c24d419f87e607440284053859a06d40774001800216cc17180fd065e08cc049819f00a60686149824d0442092a0cfc03b0b61025602982a9012a009c061403b87be067c00080b9007616720cfc5b30782000201dc1d1036a0fcc16383070bee02941f98313058e0c1c20485030a0a1c54251870b01da06840cf806d0075082e168820a841b01140614001800216ca105c28d09aa1c2c2608505080905ae0b181ea8277075427d4077879213dc19a801c8003000429f403785ae0a4a017c1810372028416a831307e60744028802f05f211f40d0819f07b203b401b83d705e2033c036807702da00c40b584a108de0d9c10584bc825f1b3c37a832b0df102de16b8029040101be1f8813a80ab131425f840d08320862017c1b9014204ba000c1b9014208cc000820d005e01bc02a83df0bd609a40b18399016e08aa02ac1b9046616d41cc82690302015405b85c281ab06ec365406f805e06e4050806f04ea03541ef85eb0772058c39982fd011608ae2e2812f87e6074402884af03d1035613a818107721ccc17e859d01170ff40ed844280df00bc0dc80a1046601bc04585d10baa0f7c1cc818101aa02de0dd83430571022e18581b9008e00c423884750e1613e404583df0bd60e640b183730791022e16a8013099e17aa037c26904ce1752017c30b0142022c22481a7005e01bc1ef85d10bc2026e023806d04121c6c018406f805e060403785bf00e30ff40ed874280df028416a8047006211bc2388715098e1c2c1fa84cf0bc100be133825f0b9d00060dc82330506062406082d7013a0f6c1f583e503da08340c080010136022c017806f073209a402a85c30376076c1fe8325057101be0c480c1013a0fac1f28001011616d2017c18103720c2c05080b7073209a4038822906e20bfc02280310e1211c2000c3db030206e4050823309e600bc39080090016009c03780d5076a000206ac5bf00261722000c1b900020e641348071045204440dd8371025d00061fe85d5008e099c0ed80010882110c195829080df039422481a700de08ac2e180d500da19e2115c3ab0892))) (q (q (ReplayFast.packedGroup 6 0x1e089825b01fa074c188852708ca024c00c80070192011403f806309c5012e21681e0804f015c04980c9006e073409182e901fa0f84143800f052a030c05385a300b6084420a8027009604a4361873b03de167a02bc1cd0246015c0b185b480af073409685b90202024c02b81d100ba12ac0f34057819200dc0e6812d0b16161c0e9831101fa044c292800f00ae001c12d84bf058a1cec10e81ef0b0904d60b18588820303ec08041238896048a06ec35b01b904ce0dc80950a7904661fd811881ff07f439e80fe824b0c2409240e585ae039205cc3f70171049616384d680e701cc37741218372029208fc44b0205046e170844b08f502d60e180b482130fdc22283b681ab0efc04440cf83720fc400940b985c2111c207402d8e5e00b40714095836606d42a4406787e606d40b1849b0e22019a002c04706e609bc24d850b0a1a130400280ce810f03e42c0407187f2070c01540698152078a02cc44500e100ae170844b01290046131801080530e3c26383a504c6021a007c00f040a16aa008c1d50021006e12e8399083a02241d281090a29005e1b7810e80230e94034806d0171003e2d58135002e09e42a083bb062a09c40d1854302c600ac2a584470a9204cc008853d036a0fcc00780290a89005e09a83bb04f20d0c16f832f04b6068c0b185ad00360e6411b86d3029604fc0a18149002e016437086c10d7e1ab436f83650241006e16f8279034616b40b183bb06860cbc12d8399046e005c055801b01aa06cc0e486cc81ab168401585a88037073c088819d0386035200bc01b032a044435f811b0d9a049c08f81250dbe1aec342836706a2005a08dc1b90b6d006e00d82b9037206cc2d3401b824e047c08d81250dbe1aec35f801b0d0904d638c85b48267000c29640d7800216da05ac0b507f20d8a016c02d03fd028e05180d6825f063414740cf819e035a04bc0a3012d044e07e828a80d311dc295847f093e01b41d28068804b0b941fc81c302d1008e012804f0046038a048c385012103de07b8100815f02840dc813480b30b84197838504fd00a6069809d01c602bc14182ef05ae030408a844d005208f421d8058821f040c005844c81ff0d6c207409185ca089a029c0530001019618483df09a5015e053809101fd01560da83408023034c085400f860e0b1c1cc83df0e91002e17180fd0126002c07180070e621c3a005c09305c603f439882e301fa040c14584490016078c00380a70021002e102805700ca003c005831904fe043c12c843900aa078a087c2bd03c500660498734802f005c00c810e80570e94131841d005613d4084c4c7071e136414f842e815b02b40d4404d809a079a082c0f906610406054809301ff072c1f040f580a6000a077c0b5016103b60d9834081d70fc40dc834e81cf02d400a40e58862080206ec21f03f9035e169849c81a3076435040cf853a0a8410d40cb85c20cb2063c2e9082502f618f856880d3094c128829f00d102e607680eb05420a8c17a82f704aa129421b40b181f21a72055c2e1088e0cc2052c1630d0207e2041c06d0e2a131c04181cf08820e8c394409980760c5a04bc1b7028d00ce0198242804f0ffc013820306c2105204ac383082d023e1c783c2811310742144087886a0a7c06e4085859e06cc0774083898e1c5403680ed01d60a842764067836a07440f4405380a6019c072831d038203fa033c0670b7101ae166850880cf0b341f881d5072501860dc854c80b7058c2d2405380a61672003c1c7000d015615980ab091d01462548492809b1cdc2584049868e154a01dc1d5063500ce1af839c802b06ec1754013858e1d1a003c04b012e030a001c40101ca001c001842d03aa113c36a81e1002a024c09d852908220b0400a81bd022202b414a80c3009601240d5816f0002004a00ac13b0a52104416081530ab1000e001801480271cec2ed40038006004c02985cb012600cc0da859c8067001c01982cd04ce139c25984df066a0c14003840100a607942e281cf07be0aa40a7834880670b7401981b10186031c02680a70156012c39d809480670b74166826709ce12cc26f8335060a014c0f281cf096e0d4c1ed83e5076a0aa40a784428027000c0de8673060a0b340e085ed0126120404183df01860b9c02580490bae1c3c00882650e72177a001c0030026005600385b28027004c029854c80270b3413384e10b3a02840cf40038026001c200853f037200ec001844f0e0d000e16a81b904ce138422c81d7010a00cc0dc82d504ce138422c81d7010a097c17d81db0762028405f801509ce12cc26f833509ba1c54182800305220aa402d83db07be0f740f5816102be01ac07380cf01a2023c233846d0e3e12242d8810502660a3c35b403b8372001c00085f10bb60d34019c25f03b60ff4041829100ca019c14c83e9002205cc0894013800e10041898453007608cc009853f0372028416a86d100660c241ef817f010e1b92019c00700a206e416a80a100c2099c26e84e10e2a116405e8031010a00cc2e280b300aa16fa030c2d5037217a42e380610e82174a028c2d50142172402885ee802710040038453002614fa043c089010e05dc0c586c90d7a0404242848b08f205d40b3816d07e60f9c19c84d7042a07ca028c3f303a20144133405584d6136a01dc401000e114c04c8289058e) (ReplayFast.packedGroup 6 0x7c01983f70006032c13981630b0200c42d7403787ee0b8400180b9030e105a019c003019609cc06e4005803e00742db804705a606e4002401f80060b6c2d540138006004a00ec5b50006002c00e811b04f60c3407082db08f60ab4001801e801b01b413086a50d5e003428c401f834e007c2d5803302c20ec41ea82b5087900ce02380330bca00c60368261010600c200fc583008e164c13086ab0d4a003428c86af02ca01ca00ec01d023616d200ec00b0b6a000c16d801f03c209ec1ac801d008e00dc2eb401d82ca000c23d82af055a0a9c18680e104f60d6418a801d022206ec0d5817102f21cfc1bc837d07fe03641a54037808616f2018c46300f9007e0b28003061a038413d8359003e16e4011c03f017d007e35486fb00f61baa00ec6a50cea01ec348400b81f2002c00180910d0d006e00180fb020d005e00183230556030a009c3b9014d0016137816b000a0dcc04684ae801703e413c80088007002c00d8003088e028a005c0170016000c223803b008a16dc0b181b9006605ac25784c508b20544018809f054608ac00983db031200542c74017803616d2005c0f9000600ec00580168007000c2dc401b800611242dc4007885a075408e85910036164a001c42d003a000c003844c803b0074001801f085a113429681d505c201d42ad8089054a006613980e101b6006200fc42d00061134170801d006e0cbc2c0801f04e6008a01bc003003a0cac07080db0b02007c00c80238b6a016c1cc85ac803f02ec2da40038006018200ec03b01f2005e0048211001d000e00e80fd05c6008c200842d0782113400b8099003e09340018122803b00742168401089a008c0288003019d007606f80e106520cac011803b00860d542188023008606241f2818f07b600dc07d80c1083a01541f88401085a00ec02984fb009603ac0cb852302c20c2c19a801d072e017402780e5008200f4122826d045e046202ec0b3044608fc2a74053839e115404c4043883a00fc03280e2807f0754067403d807e010c3084023880210b407c803b089a1c64031800981a6008c0068009007a03c2028c2d7022a007c08682d7007610c413e83d3079e03940c28040805f00bc2964049861201da01dc05d009204a401d832b0652028c06d80e1019a16dc0dc816b095612bc38a84c7098a03e42c085ab00a6028402885ad0032049c2d7403b80ba012401d80a3821e14fa01dc0a901a60174024844d021604a4087800f007605ac05b84af06e6116405185a68153012404ac581000616da048c047001d012602e8315088e0124094812b065603f407080f901b6006407480bb019a175c0e48225012207dc15d82b1041e04f406283e30151006618a822d012a00641c680ef032504ae17082a501ba04ac392853e8257121c092800f0b5206cc0954125883a0406076859c81d301d42a540dd8b7202ee2c080110b5d016e20e816303aa0284074809b05da0bca024c44700ba04a4024832b01fa037c29f83430b5a0e64134869f0d6a02ec0e482b880930d0c14b872500b6040402480dc8227121c29e404986861504069800f0732084401680490dad0376170816301ba068c089855e81bb154c1cc825b00921b5c09280dd0e7a12b4064809903cd04062d68399001e0d0c080412b808e072433f412980ba16d2093c263061d049625d83350431044e2aa801b0aa502262a9809b073212b419a80888203011c34240ef8562133205bc163008e19fc34181270cf902c60ec869280a3081c14f8051044d01d6297855b0022155202ec05d00c3112c2db405d80ea040402e84490b72040406980750e3202c413d80b700c2015e02b85b080c3044c2a28065039e03bc03041138a8a0fc402481248163045405881cf00ca1074071c0eb0a8902de04e80b701c5040603a87190892040408982e3090209ec04c824d0006161c032858a824701942c3410180ea1124001858b00ea059400180cf022a0b5c0c183cf031e061c09840cf8a5e015c2ca40758656044c07c832902ca112406785b9083a01d407540cf8a96107402a852d0a7a075403285450256063c0c140af815e033a02ec2e300ba061439540b181f202c4157832e819f0fc416a81b9020207ac1ed84af098a0a4c067403385aa06e40508032819f033c2ca411f839e0192006c00d0e8903c628080f0814f029c155832280df028400081b900de177a015c3f7039200aa044c30b011104762cb81d50be504360c7812e80a30dc415b4035871600d41b4810d00a20e9a030c1b500c101de1ef837304de082c0f68241072e01da080c24b0811006e185801a816702cc0c881f4806f05ec0be803681f706140c38036811f074c20e808f02710336137849481930fe40df8414818b064c1ce40c38766029a05fc1d50b3102b61fc80ac8153091c12281f7070d029e13984cc812b09cc34d409382b6099a03ec04704c201f2046c29f0e1901fe0e283f9018d01a615f82af03921d52031c2e300d1017e07c833280bb0b8c07d80a901890126024855080b70cbc19982e10899015e184841d03720fc41ef86990025012e08e84fa807704cc04a85a68067023405f402782ba15c416182c90af100660198342800f002c2dc80fd00be009c089811f01fa0f6c07b804b0032001c09a80cd05da0cea00cc42d0b9215fc008803b0b4209cc1a184ef0b3d)) (q (ReplayFast.packedGroup 5 0xdfc20f8006801b0014084800501ee039c2da859d001a06cc29f400d860a0292002c0050b6d002e1828092801306ec1fe801503b61154157817d0829001e17883e305090016002800303be1a8416084e1098a001c2d8853f09e2039c2ce40078582138429f80e70b3a025c0aa82d90b55001600180f50b01000e2d98001801a002c0018005000e00041a180090b6e0b841fb801b01fe16d41cc86ff0b6207bc2d54009800e16dc1c280368003040c18e8401000203e41388008800300042c0400b8006040c0068007096a002c0558009801e025400483450a7d002e003802b063a035c0434007800e000c081853e800f0034001800b05c2041406585b90022001412d800b0006001c185841d02020b8400183f9037e105c209837107b605f408b851b0a3a130c2598455039e065c04d829b053e12342dd4007868609d4003802503c21bf420e80ed0115004600580710249003600285ac8017000c08185b700160014001831d001a177c000853b020a03e406982d705be00b405e86d8801b001418e802f083a0154089400b800a000c005835905de0b5c0608355013a03ec07080f9035e06e40028003063a01bc35386970b1601e4057400b8372001418e806f0016015c2c5800301f200243688687030e011c37283df0be9002e18e800500de000c16f81050086162a002c00302060034002800b0022000c065827304b6058c00983f70aaa020c25581eb03ce06c40e780208027000c17081050a5d004600182e1020a032c139852f0aaa00442af400d800a157400182db000a002c00680130aa208c400b855500ce0dcc0b1820900da095c1d180390a99005e2978003020a03e406982af0d1d003600581630776001400182db001a005c00f8023003200742b64019800609cc00c8332803b00742b740238a7214cc139822d06b2012429a401f8ace14c42b2801d83aa012a00bc3bb049203a2006c00b000a000c02f810501f2034c13982af05ae03cc0e7800d0ada15bc032856a801b073c0b181e7039e12ac014855e8017001400b800b000a151c001801d00260b6c297855104f60d640068554803b007402f400b800a002c00bc11b0a8d002e0018005003e002c1398359002e15f42bd80810ae5002e002800300160d6400ec27b0a8d002e002801f001615b42b780810ad5002e002801f00060074005800d04f615f42bd811d00ca15ca006c26100da000c16d8333001a1abc070874b028a05040a4814d0dce1ba437d8701004600d200fc003003a14e429d853704f60d64067401d80be041407c80d304f60abc16b82e101e615f42b9811f0af5002e00182db0aa10016002800b003a) (q (ReplayFast.packedGroup 3 0xab415780b10b390006008841d0002009c005801300ae16da009c55707be1572008c41d0a7e03b405a859c801f0e0c064400d800e05940dd83f902220e0c39f806902f206aa003c0030b6a0024006800500021144003800f01a2160407a85b6801f06f403f83db02fa0cf40e780ac800f1074182853f000e07542c080b5024216da006c0090b6a023c2ce4009800a16e2003c305059e099c02683c309be0e3c19a80d5086500160018005001a001c222829707ee00240e580c707020f6c1d6841b00160b0c16585d08013160429f808500b21672003c00d000a0c1414b85810b6a16c41618163009a07442ce800906f6) (ReplayFast.packedGroup 2 0x600240008581067e0f6c0ea806b000a001c2db84b705d216c4181800f0b390016000858101ea16dc29f80010b020cfc1ed841d01da00342ce4001800a16e400080f70d42073c03585b680031074000853f059e03b400583db0306)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok12426 : (runProg 5 (evenMask 217) (s12426,get4 s12426 0) p12426).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H3_R1_H3_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1334 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1562 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1564 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1615 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1616 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1749 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2052 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2059 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2065 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2068 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2069 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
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
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
  have Z2235 := (m.upC 42 1 [46, 34] (by decide))
  have Z2236 := (m.upC 42 1 [46, 58] (by decide))
  have Z2237 := (m.upC 42 1 [46, 10] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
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
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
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
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4325 := (m.poolC true [21, 28] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 28] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 15] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 18] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 15] [46] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 30] [46] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [15, 24] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [24, 30] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [30, 39] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6648 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  intro h8 h16 h22 h29 h64 h78 h84 h87 h90 h93 h94 h110
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := negOk (f:=f) (i:=29) (fun eq => h29 ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u14 := (R u78 Z671 78)
  have u20 := (R u84 Z989 84)
  have u23 := (R u87 Z1148 87)
  have u26 := (R u90 Z1307 90)
  have u30 := (R u94 Z1519 94)
  have u96 := (R u94 (R u90 (R u78 Z1557 78) 90) 94)
  have u86 := (R u94 (R u90 (R u78 Z1562 78) 90) 94)
  have u126 := (R u94 (R u90 (R u78 Z1564 78) 90) 94)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u17 := (R (R (R (R Z4325 u22 22) u29 29) u86 86) u93 93)
  have u81 := (R (R (R (R Z4326 u22 22) u29 29) u86 86) u93 93)
  have u33 := (R (R (R (R Z4327 u22 22) u29 29) u86 86) u93 93)
  have u97 := (R (R (R (R Z4328 u22 22) u29 29) u86 86) u93 93)
  have u32 := (R (R (R (R (R Z5454 u22 22) u29 29) u86 86) u93 93) u96 96)
  have u62 := (R (R (R (R (R Z5462 u22 22) u29 29) u86 86) u93 93) u126 126)
  have good : Claims4 f s12426 := ⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z1780 u97 97),Z3052,Z6000⟩,⟨(R u1 Z414 1),(R u45 (R u43 Z2103 43) 45),Z3465,(R Z6773 u16 16)⟩,⟨(R (R (R (R Z904 u17 17) u20 20) u22 22) u26 26),(R (R u109 Z2328 109) u110 110),Z3854,(R Z7841 u64 64)⟩,⟨(R u90 Z1342 90),Z2671,(R (R (R (R Z5211 u22 22) u29 29) u86 86) u93 93),(R u90 Z1342 90)⟩⟩,⟨⟨(R u1 Z45 1),Z1876,(R u109 Z3145 109),(R Z6100 u64 64)⟩,⟨(R u43 Z519 43),(R u43 Z2223 43),Z3560,Z6871⟩,⟨(R u84 Z1028 84),(R (R Z2458 u16 16) u64 64),Z3881,(R u84 Z1028 84)⟩,⟨Z1385,(R (R Z2786 u86 86) u126 126),(R (R Z5447 u22 22) u86 86),Z1385⟩⟩,⟨⟨(R u65 Z117 65),(R Z1990 u110 110),Z3262,(R (R Z6292 u16 16) u64 64)⟩,⟨Z608,(R u107 Z2241 107),Z3656,(R Z7328 u16 16)⟩,⟨(R u87 Z1177 87),(R u49 (R (R Z2505 u17 17) u33 33) 49),(R (R Z4958 u22 22) u86 86),(R u87 Z1177 87)⟩,⟨(R u84 Z1447 84),Z2847,(R (R Z5655 u29 29) u93 93),(R u84 Z1447 84)⟩⟩,⟨⟨(R u65 Z239 65),(R u8 Z2056 8),Z3339,(R Z6532 u64 64)⟩,⟨(R u94 (R u78 Z711 78) 94),(R u107 Z2274 107),Z3760,(R Z7392 u16 16)⟩,⟨Z1201,(R u113 Z2556 113),Z5022,Z1201⟩,⟨(R (R Z1621 u93 93) u96 96),(R Z2970 u26 26),(R (R Z5732 u29 29) u93 93),(R (R Z1621 u93 93) u96 96)⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),(R u43 Z1789 43),(R Z3075 u64 64),Z6044⟩,⟨Z474,Z2155,Z3493,Z6787⟩,⟨(R (R (R Z957 u17 17) u20 20) u23 23),(R u62 (R u45 Z2335 45) 62),Z3861,(R (R (R Z957 u17 17) u20 20) u23 23)⟩,⟨(R u90 Z1347 90),(R u49 Z2682 49),(R (R Z5218 u22 22) u86 86),(R u90 Z1347 90)⟩⟩,⟨⟨(R u65 Z66 65),Z1889,(R (R u62 (R Z3182 u30 30) 62) u64 64),Z6140⟩,⟨(R u107 Z545 107),(R u107 Z2227 107),Z3613,(R Z7015 u64 64)⟩,⟨(R u84 Z1034 84),Z2480,Z3885,(R u84 Z1034 84)⟩,⟨Z1409,(R Z2810 u23 23),(R (R Z5453 u22 22) u86 86),Z1409⟩⟩,⟨⟨(R u84 Z175 84),Z1996,Z3298,Z6340⟩,⟨Z615,(R u43 Z2246 43),Z3682,(R (R Z7352 u16 16) u64 64)⟩,⟨(R u87 Z1182 87),(R u113 Z2515 113),(R (R Z4963 u22 22) u86 86),(R u87 Z1182 87)⟩,⟨(R u90 (R u84 Z1454 84) 90),(R Z2866 u64 64),(R (R Z5659 u29 29) u93 93),(R u90 (R u84 Z1454 84) 90)⟩⟩,⟨⟨(R (R Z296 u72 72) u86 86),(R u8 Z2065 8),Z3413,(R Z6628 u64 64)⟩,⟨(R Z747 u16 16),(R u107 Z2278 107),Z3765,(R Z7622 u64 64)⟩,⟨(R (R (R Z1276 u17 17) u26 26) u29 29),(R u49 Z2588 49),Z5035,(R (R (R Z1276 u17 17) u26 26) u29 29)⟩,⟨(R (R u32 (R Z1650 u16 16) 32) u64 64),(R u90 Z2988 90),(R (R Z5738 u29 29) u93 93),(R (R u32 (R Z1650 u16 16) 32) u64 64)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),Z1837,Z3100,Z6070⟩,⟨(R u90 Z488 90),Z2201,Z3501,(R Z6828 u64 64)⟩,⟨(R u87 (R u84 Z967 84) 87),(R u45 (R u43 Z2394 43) 45),Z3866,(R u87 (R u84 Z967 84) 87)⟩,⟨(R u94 (R u90 Z1352 90) 94),(R u113 Z2713 113),(R (R Z5260 u29 29) u93 93),(R u94 (R u90 Z1352 90) 94)⟩⟩,⟨⟨Z88,(R u109 Z1931 109),(R Z3234 u64 64),(R Z6232 u64 64)⟩,⟨(R u107 Z554 107),(R u107 Z2232 107),Z3618,(R Z7178 u16 16)⟩,⟨(R u84 Z1041 84),(R Z2484 u110 110),Z4928,(R u84 Z1041 84)⟩,⟨Z1413,(R u87 Z2822 87),(R (R (R (R Z5458 u22 22) u29 29) u86 86) u93 93),Z1413⟩⟩,⟨⟨Z194,Z2020,(R (R Z3314 u96 96) u126 126),(R Z6400 u64 64)⟩,⟨(R u45 Z633 45),(R u43 Z2250 43),Z3708,(R (R Z7361 u16 16) u64 64)⟩,⟨(R u87 Z1188 87),(R u49 Z2526 49),(R (R Z5003 u29 29) u93 93),(R u87 Z1188 87)⟩,⟨(R u32 Z1578 32),Z2884,(R (R Z5719 u29 29) u93 93),(R u32 Z1578 32)⟩⟩,⟨⟨(R u8 Z354 8),(R u8 Z2069 8),Z3433,(R Z6712 u64 64)⟩,⟨Z772,(R u45 Z2308 45),Z3823,(R Z7684 u64 64)⟩,⟨(R u90 Z1284 90),Z2628,Z5042,(R u90 Z1284 90)⟩,⟨Z1749,(R u43 Z3005 43),(R (R Z5746 u29 29) u93 93),Z1749⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z1858,Z3104,Z6084⟩,⟨(R u90 Z501 90),(R Z2206 u110 110),Z3521,Z6857⟩,⟨(R u84 Z1019 84),(R u109 (R u107 Z2420 107) 109),Z3875,(R u84 Z1019 84)⟩,⟨Z1362,(R u62 Z2748 62),(R (R Z5265 u29 29) u93 93),Z1362⟩⟩,⟨⟨(R u1 Z101 1),Z1979,Z3239,(R Z6252 u16 16)⟩,⟨Z565,(R u107 Z2237 107),Z3644,(R Z7297 u16 16)⟩,⟨(R (R (R Z1068 u17 17) u23 23) u29 29),(R u49 Z2492 49),Z4934,(R (R (R Z1068 u17 17) u23 23) u29 29)⟩,⟨(R u32 Z1432 32),(R u87 Z2833 87),(R (R (R (R Z5463 u22 22) u29 29) u86 86) u93 93),(R u32 Z1432 32)⟩⟩,⟨⟨(R u65 Z225 65),Z2048,Z3320,(R Z6448 u64 64)⟩,⟨(R u78 Z699 78),(R u107 Z2270 107),Z3719,(R (R Z7382 u16 16) u64 64)⟩,⟨(R u87 Z1192 87),(R u113 Z2550 113),(R (R Z5007 u29 29) u93 93),(R u87 Z1192 87)⟩,⟨(R u87 Z1615 87),Z2942,(R (R Z5726 u29 29) u93 93),(R u87 Z1615 87)⟩⟩,⟨⟨(R u8 Z365 8),Z2086,Z3439,(R Z6747 u64 64)⟩,⟨(R u78 Z807 78),(R u109 Z2321 109),Z3829,(R Z7768 u64 64)⟩,⟨(R u94 (R u90 Z1338 90) 94),(R u84 Z2661 84),Z5048,(R u94 (R u90 Z1338 90) 94)⟩,⟨Z1772,(R u107 Z3035 107),Z5956,Z1772⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z1781 u97 97),Z3067,Z6032⟩,⟨Z455,(R u109 (R u107 Z2129 107) 109),Z3467,(R Z6774 u16 16)⟩,⟨(R (R (R (R Z905 u17 17) u20 20) u22 22) u26 26),(R u45 Z2330 45),Z3858,(R (R (R (R Z905 u17 17) u20 20) u22 22) u26 26)⟩,⟨(R u94 (R u90 Z1344 90) 94),(R u84 Z2672 84),(R (R Z5213 u22 22) u86 86),(R u94 (R u90 Z1344 90) 94)⟩⟩,⟨⟨(R u65 Z62 65),Z1879,(R (R u62 Z3179 62) u64 64),(R Z6108 u16 16)⟩,⟨(R u43 Z522 43),(R u43 Z2224 43),Z3572,Z6872⟩,⟨(R u84 Z1030 84),(R (R Z2459 u16 16) u64 64),Z3882,(R u84 Z1030 84)⟩,⟨Z1397,Z2787,(R (R Z5448 u22 22) u86 86),Z1397⟩⟩,⟨⟨(R u65 Z118 65),(R Z1991 u110 110),Z3263,Z6296⟩,⟨Z612,(R u43 Z2243 43),Z3658,(R Z7336 u16 16)⟩,⟨(R u87 Z1179 87),(R u113 Z2507 113),(R (R Z4959 u22 22) u86 86),(R u87 Z1179 87)⟩,⟨(R u84 Z1448 84),Z2856,(R (R Z5656 u29 29) u93 93),(R u84 Z1448 84)⟩⟩,⟨⟨Z247,(R u8 Z2059 8),Z3392,(R Z6568 u64 64)⟩,⟨(R (R u78 Z719 78) u110 110),(R u107 Z2275 107),Z3762,(R (R Z7394 u16 16) u64 64)⟩,⟨(R u32 (R u8 Z1221 8) 32),(R u113 Z2558 113),Z5023,(R u32 (R u8 Z1221 8) 32)⟩,⟨(R u32 Z1630 32),(R u90 Z2976 90),(R (R Z5734 u29 29) u93 93),(R u32 Z1630 32)⟩⟩⟩,⟨⟨⟨(R u65 Z20 65),(R Z1807 u33 33),(R Z3077 u64 64),Z6052⟩,⟨(R (R Z480 u14 14) u26 26),Z2175,Z3495,Z6800⟩,⟨(R (R (R Z958 u17 17) u20 20) u23 23),(R u62 (R u45 Z2337 45) 62),Z3862,(R (R (R Z958 u17 17) u20 20) u23 23)⟩,⟨(R u90 Z1348 90),(R u49 Z2694 49),(R (R Z5221 u22 22) u86 86),(R u90 Z1348 90)⟩⟩,⟨⟨(R u65 Z68 65),(R u45 Z1892 45),(R (R u62 (R Z3184 u30 30) 62) u64 64),(R Z6168 u64 64)⟩,⟨(R u107 Z547 107),(R u107 Z2228 107),Z3614,(R Z7026 u64 64)⟩,⟨(R u84 Z1036 84),Z2481,Z3886,(R u84 Z1036 84)⟩,⟨Z1410,Z2815,(R (R (R (R Z5455 u22 22) u29 29) u86 86) u93 93),Z1410⟩⟩,⟨⟨(R u84 Z181 84),Z2006,Z3307,(R Z6348 u64 64)⟩,⟨Z616,(R u43 Z2247 43),Z3683,(R Z7356 u16 16)⟩,⟨(R u87 Z1183 87),(R u113 (R (R Z2521 u81 81) u97 97) 113),(R (R Z4965 u22 22) u86 86),(R u87 Z1183 87)⟩,⟨(R u90 Z1455 90),Z2875,(R (R Z5662 u29 29) u93 93),(R u90 Z1455 90)⟩⟩,⟨⟨Z300,Z2066,Z3415,Z6648⟩,⟨(R Z748 u16 16),(R u45 Z2300 45),Z3793,(R Z7666 u64 64)⟩,⟨(R (R Z1278 u17 17) u26 26),(R u49 Z2591 49),Z5036,(R (R Z1278 u17 17) u26 26)⟩,⟨(R (R u32 (R (R Z1651 u16 16) u30 30) 32) u64 64),(R u90 Z2992 90),(R (R Z5739 u29 29) u93 93),(R (R u32 (R (R Z1651 u16 16) u30 30) 32) u64 64)⟩⟩⟩,⟨⟨⟨Z35,Z1840,Z3101,Z6072⟩,⟨(R u90 (R u78 Z497 78) 90),(R Z2202 u110 110),Z3506,Z6833⟩,⟨(R u87 Z979 87),(R u45 (R u43 Z2395 43) 45),Z3868,(R u87 Z979 87)⟩,⟨(R u90 Z1353 90),(R u113 Z2725 113),(R (R Z5261 u29 29) u93 93),(R u90 Z1353 90)⟩⟩,⟨⟨(R u1 Z89 1),Z1943,(R Z3235 u64 64),(R Z6236 u16 16)⟩,⟨(R u107 Z556 107),(R u107 Z2234 107),Z3619,(R (R Z7187 u16 16) u64 64)⟩,⟨(R (R (R (R Z1063 u17 17) u22 22) u23 23) u29 29),(R Z2485 u110 110),Z4930,(R (R (R (R Z1063 u17 17) u22 22) u23 23) u29 29)⟩,⟨(R u32 Z1419 32),(R u87 Z2823 87),(R (R (R (R Z5459 u22 22) u29 29) u86 86) u93 93),(R u32 Z1419 32)⟩⟩,⟨⟨(R u1 Z200 1),Z2021,(R (R Z3316 u96 96) u126 126),Z6404⟩,⟨(R u109 (R u78 Z648 78) 109),(R u43 Z2251 43),Z3710,(R Z7373 u16 16)⟩,⟨(R u87 Z1189 87),(R u49 Z2529 49),(R (R Z5004 u29 29) u93 93),(R u87 Z1189 87)⟩,⟨(R u32 Z1579 32),Z2886,(R (R Z5720 u29 29) u93 93),(R u32 Z1579 32)⟩⟩,⟨⟨(R u8 Z356 8),Z2077,Z3434,Z6725⟩,⟨Z773,(R u45 Z2309 45),Z3825,Z7755⟩,⟨(R u94 (R u90 Z1334 90) 94),Z2645,Z5043,(R u94 (R u90 Z1334 90) 94)⟩,⟨(R Z1754 u33 33),(R u43 Z3009 43),(R (R Z5749 u29 29) u93 93),(R Z1754 u33 33)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z1862,Z3105,Z6088⟩,⟨(R u78 Z503 78),(R u43 Z2213 43),Z3553,Z6863⟩,⟨(R u84 Z1020 84),(R u109 (R u107 Z2421 107) 109),Z3878,(R u84 Z1020 84)⟩,⟨Z1365,(R Z2781 u126 126),(R (R Z5267 u29 29) u93 93),Z1365⟩⟩,⟨⟨(R u1 Z104 1),Z1981,Z3241,(R Z6256 u16 16)⟩,⟨Z579,(R u107 Z2238 107),Z3649,(R Z7303 u16 16)⟩,⟨(R (R (R Z1093 u81 81) u86 86) u93 93),(R u49 Z2495 49),Z4936,(R (R (R Z1093 u81 81) u86 86) u93 93)⟩,⟨(R u90 (R u84 Z1441 84) 90),Z2840,(R (R Z5477 u22 22) u86 86),(R u90 (R u84 Z1441 84) 90)⟩⟩,⟨⟨(R u65 Z226 65),Z2049,Z3322,Z6464⟩,⟨(R u94 (R u78 Z700 78) 94),(R u107 Z2271 107),Z3756,(R Z7383 u16 16)⟩,⟨(R u87 Z1193 87),(R u113 Z2551 113),(R (R Z5008 u29 29) u93 93),(R u87 Z1193 87)⟩,⟨(R u87 Z1616 87),Z2946,(R (R Z5727 u29 29) u93 93),(R u87 Z1616 87)⟩⟩,⟨⟨(R u8 Z369 8),Z2089,Z3460,Z6758⟩,⟨Z810,(R u109 Z2323 109),Z3830,(R Z7807 u64 64)⟩,⟨(R u94 (R u90 Z1339 90) 94),(R u84 Z2663 84),Z5051,(R u94 (R u90 Z1339 90) 94)⟩,⟨Z1775,(R u107 Z3041 107),(R Z5968 u16 16),Z1775⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z1782 u97 97),(R Z3073 u64 64),Z6036⟩,⟨Z459,(R u109 (R u107 Z2140 107) 109),Z3488,(R Z6775 u16 16)⟩,⟨(R (R (R Z906 u17 17) u20 20) u22 22),(R u62 (R u45 Z2332 45) 62),Z3859,(R (R (R Z906 u17 17) u20 20) u22 22)⟩,⟨(R u94 (R u90 Z1345 90) 94),(R u84 Z2674 84),(R (R Z5214 u22 22) u86 86),(R u94 (R u90 Z1345 90) 94)⟩⟩,⟨⟨(R u65 Z63 65),Z1886,(R (R u62 (R Z3180 u30 30) 62) u64 64),Z6112⟩,⟨(R u43 Z531 43),(R u43 Z2225 43),Z3575,(R Z6873 u64 64)⟩,⟨(R u84 Z1032 84),(R (R Z2460 u16 16) u64 64),Z3883,(R u84 Z1032 84)⟩,⟨Z1407,Z2795,(R (R Z5450 u22 22) u86 86),Z1407⟩⟩,⟨⟨Z141,(R Z1993 u110 110),Z3295,Z6300⟩,⟨Z613,(R u43 Z2244 43),Z3672,(R Z7339 u16 16)⟩,⟨(R u87 Z1180 87),(R u113 Z2508 113),(R (R Z4960 u22 22) u86 86),(R u87 Z1180 87)⟩,⟨Z1449,(R Z2864 u64 64),(R (R Z5657 u29 29) u93 93),Z1449⟩⟩,⟨⟨(R u78 Z282 78),Z2060,Z3395,Z6608⟩,⟨Z724,(R u107 Z2276 107),Z3763,(R (R Z7397 u16 16) u64 64)⟩,⟨(R u87 (R u84 Z1234 84) 87),(R u49 Z2576 49),Z5026,(R u87 (R u84 Z1234 84) 87)⟩,⟨(R (R u32 (R (R Z1648 u16 16) u30 30) 32) u64 64),(R u90 Z2982 90),(R (R Z5735 u29 29) u93 93),(R (R u32 (R (R Z1648 u16 16) u30 30) 32) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),(R u107 Z1815 107),(R Z3078 u64 64),Z6056⟩,⟨(R (R Z482 u14 14) u26 26),Z2176,Z3498,Z6812⟩,⟨(R (R (R Z959 u17 17) u20 20) u23 23),(R u45 (R u43 Z2383 43) 45),Z3863,(R (R (R Z959 u17 17) u20 20) u23 23)⟩,⟨(R u94 (R u90 Z1350 90) 94),(R u113 Z2708 113),(R (R Z5247 u29 29) u93 93),(R u94 (R u90 Z1350 90) 94)⟩⟩,⟨⟨(R u65 Z70 65),(R u109 Z1918 109),Z3211,(R Z6172 u16 16)⟩,⟨(R u107 Z548 107),(R u107 Z2229 107),Z3615,(R Z7064 u16 16)⟩,⟨(R u84 Z1037 84),(R Z2482 u110 110),(R (R Z4922 u22 22) u86 86),(R u84 Z1037 84)⟩,⟨Z1411,Z2818,(R (R (R (R Z5456 u22 22) u29 29) u86 86) u93 93),Z1411⟩⟩,⟨⟨(R u84 Z187 84),Z2017,(R (R Z3312 u96 96) u126 126),Z6352⟩,⟨Z617,(R u43 Z2248 43),Z3684,(R Z7358 u16 16)⟩,⟨(R u87 Z1184 87),Z2522,(R (R Z4991 u29 29) u93 93),(R u87 Z1184 87)⟩,⟨(R u84 Z1459 84),Z2881,(R (R Z5717 u29 29) u93 93),(R u84 Z1459 84)⟩⟩,⟨⟨(R u8 Z309 8),(R u8 Z2067 8),Z3417,Z6696⟩,⟨(R Z749 u16 16),(R u45 Z2301 45),Z3818,Z7674⟩,⟨(R (R (R Z1279 u17 17) u26 26) u29 29),(R u113 Z2602 113),Z5039,(R (R (R Z1279 u17 17) u26 26) u29 29)⟩,⟨Z1731,(R Z2993 u126 126),(R (R Z5742 u29 29) u93 93),Z1731⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z1841,Z3102,Z6076⟩,⟨(R u78 Z498 78),(R Z2203 u110 110),Z3517,Z6842⟩,⟨(R u84 Z1016 84),(R u109 (R u107 Z2409 107) 109),Z3873,(R u84 Z1016 84)⟩,⟨Z1360,(R u113 Z2726 113),(R (R Z5262 u29 29) u93 93),Z1360⟩⟩,⟨⟨(R u1 Z91 1),Z1964,(R Z3236 u64 64),(R Z6240 u16 16)⟩,⟨(R u107 Z557 107),(R u107 Z2235 107),Z3620,Z7279⟩,⟨(R (R (R (R Z1064 u17 17) u22 22) u23 23) u29 29),(R u49 Z2490 49),Z4931,(R (R (R (R Z1064 u17 17) u22 22) u23 23) u29 29)⟩,⟨(R u32 Z1420 32),(R u87 Z2828 87),(R (R (R (R Z5460 u22 22) u29 29) u86 86) u93 93),(R u32 Z1420 32)⟩⟩,⟨⟨(R u1 Z206 1),Z2022,Z3317,Z6420⟩,⟨(R u109 (R u78 Z651 78) 109),(R u43 Z2252 43),Z3712,(R (R Z7376 u16 16) u64 64)⟩,⟨(R u87 Z1190 87),(R u49 Z2531 49),(R (R Z5005 u29 29) u93 93),(R u87 Z1190 87)⟩,⟨(R u32 Z1582 32),Z2891,(R (R Z5721 u29 29) u93 93),(R u32 Z1582 32)⟩⟩,⟨⟨(R u8 Z357 8),Z2080,Z3436,(R Z6730 u64 64)⟩,⟨Z774,(R u45 Z2310 45),Z3826,Z7757⟩,⟨(R u90 Z1335 90),(R Z2650 u20 20),Z5044,(R u90 Z1335 90)⟩,⟨Z1768,(R u43 Z3018 43),Z5806,Z1768⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z1863,(R u62 (R u45 Z3108 45) 62),Z6092⟩,⟨(R u90 (R u78 Z504 78) 90),(R u43 Z2214 43),Z3555,Z6869⟩,⟨(R u84 Z1022 84),Z2435,Z3879,(R u84 Z1022 84)⟩,⟨Z1371,(R (R Z2782 u86 86) u126 126),(R (R (R (R Z5443 u22 22) u29 29) u86 86) u93 93),Z1371⟩⟩,⟨⟨(R u65 Z115 65),Z1982,Z3258,(R Z6264 u16 16)⟩,⟨(R Z588 u16 16),(R u107 Z2239 107),Z3653,(R (R Z7306 u16 16) u64 64)⟩,⟨(R u87 Z1175 87),(R u49 Z2496 49),(R (R Z4954 u22 22) u86 86),(R u87 Z1175 87)⟩,⟨(R u90 Z1442 90),Z2841,(R (R Z5478 u22 22) u86 86),(R u90 Z1442 90)⟩⟩,⟨⟨(R u65 Z227 65),Z2052,Z3323,(R Z6492 u64 64)⟩,⟨(R u94 (R u78 Z705 78) 94),(R u107 Z2272 107),Z3758,(R Z7386 u16 16)⟩,⟨(R u87 Z1194 87),(R u113 Z2553 113),(R (R Z5009 u29 29) u93 93),(R u87 Z1194 87)⟩,⟨Z1617,(R u62 Z2957 62),(R (R Z5728 u29 29) u93 93),Z1617⟩⟩,⟨⟨(R (R u8 Z378 8) u16 16),Z2092,Z3463,(R Z6767 u16 16)⟩,⟨(R u78 Z816 78),(R u109 Z2325 109),Z3831,(R Z7814 u64 64)⟩,⟨(R u94 (R u90 Z1340 90) 94),(R u84 Z2667 84),Z5053,(R u94 (R u90 Z1340 90) 94)⟩,⟨(R Z1778 u97 97),(R u107 Z3044 107),Z5972,(R Z1778 u97 97)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z1784,(R Z3074 u64 64),(R Z6040 u16 16)⟩,⟨Z463,(R u109 (R u107 Z2141 107) 109),Z3491,(R (R Z6778 u16 16) u64 64)⟩,⟨(R (R (R Z908 u17 17) u22 22) u26 26),(R u45 Z2334 45),Z3860,(R (R (R Z908 u17 17) u22 22) u26 26)⟩,⟨(R u94 (R u90 Z1346 90) 94),Z2675,(R (R Z5216 u22 22) u86 86),(R u94 (R u90 Z1346 90) 94)⟩⟩,⟨⟨(R u65 Z65 65),Z1888,(R (R u62 (R Z3181 u30 30) 62) u64 64),Z6116⟩,⟨(R u107 Z542 107),(R u107 Z2226 107),Z3578,(R Z7000 u64 64)⟩,⟨(R u84 Z1033 84),Z2479,Z3884,(R u84 Z1033 84)⟩,⟨Z1408,(R Z2809 u23 23),(R (R Z5451 u22 22) u86 86),Z1408⟩⟩,⟨⟨(R u8 Z159 8),(R Z1995 u110 110),Z3296,Z6320⟩,⟨Z614,(R u43 Z2245 43),Z3680,(R Z7343 u16 16)⟩,⟨(R u87 Z1181 87),(R u113 Z2512 113),(R (R Z4962 u22 22) u86 86),(R u87 Z1181 87)⟩,⟨(R u90 (R u84 Z1453 84) 90),(R Z2865 u64 64),(R (R Z5658 u29 29) u93 93),(R u90 (R u84 Z1453 84) 90)⟩⟩,⟨⟨(R u78 Z291 78),(R u8 Z2062 8),Z3412,Z6620⟩,⟨(R Z746 u16 16),(R u107 Z2277 107),Z3764,(R Z7556 u64 64)⟩,⟨(R (R (R Z1275 u17 17) u26 26) u29 29),(R u49 Z2579 49),Z5028,(R (R (R Z1275 u17 17) u26 26) u29 29)⟩,⟨(R (R u32 (R (R Z1649 u16 16) u30 30) 32) u64 64),(R u90 Z2987 90),(R (R Z5737 u29 29) u93 93),(R (R u32 (R (R Z1649 u16 16) u30 30) 32) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u107 Z1818 107),Z3099,Z6064⟩,⟨(R (R Z484 u14 14) u26 26),Z2178,Z3500,Z6823⟩,⟨(R (R Z960 u17 17) u20 20),(R u45 (R u43 Z2393 43) 45),Z3864,(R (R Z960 u17 17) u20 20)⟩,⟨(R u94 (R u90 Z1351 90) 94),(R u113 Z2712 113),Z5252,(R u94 (R u90 Z1351 90) 94)⟩⟩,⟨⟨(R u65 Z71 65),(R u109 Z1924 109),(R Z3232 u64 64),Z6204⟩,⟨(R u107 Z551 107),(R u107 Z2230 107),Z3616,(R Z7162 u64 64)⟩,⟨(R u84 Z1039 84),(R Z2483 u110 110),(R (R Z4926 u29 29) u93 93),(R u84 Z1039 84)⟩,⟨Z1412,Z2821,(R (R (R (R Z5457 u22 22) u29 29) u86 86) u93 93),Z1412⟩⟩,⟨⟨(R Z189 u72 72),Z2018,(R (R Z3313 u96 96) u126 126),Z6372⟩,⟨(R u45 Z631 45),(R u43 Z2249 43),Z3686,(R Z7360 u16 16)⟩,⟨(R u87 Z1185 87),(R u49 Z2524 49),Z4994,(R u87 Z1185 87)⟩,⟨Z1572,Z2883,(R (R Z5718 u29 29) u93 93),Z1572⟩⟩,⟨⟨(R Z348 u72 72),(R u8 Z2068 8),Z3432,(R Z6708 u64 64)⟩,⟨Z758,(R u45 Z2306 45),Z3820,(R Z7677 u64 64)⟩,⟨(R u90 Z1283 90),(R u113 Z2603 113),Z5041,(R u90 Z1283 90)⟩,⟨Z1742,Z2999,(R (R Z5743 u29 29) u93 93),Z1742⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1849,Z3103,Z6080⟩,⟨(R u90 Z499 90),(R Z2204 u110 110),Z3519,(R Z6847 u64 64)⟩,⟨(R u84 Z1017 84),(R u109 (R u107 Z2419 107) 109),Z3874,(R u84 Z1017 84)⟩,⟨Z1361,Z2734,(R (R Z5264 u29 29) u93 93),Z1361⟩⟩,⟨⟨(R u1 Z100 1),Z1967,Z3237,(R Z6244 u16 16)⟩,⟨(R u107 Z558 107),(R u107 Z2236 107),Z3639,(R Z7294 u16 16)⟩,⟨(R (R (R Z1065 u17 17) u22 22) u23 23),(R u49 Z2491 49),Z4933,(R (R (R Z1065 u17 17) u22 22) u23 23)⟩,⟨Z1423,(R u87 Z2831 87),(R (R (R (R Z5461 u22 22) u29 29) u86 86) u93 93),Z1423⟩⟩,⟨⟨(R u65 Z221 65),Z2043,Z3318,Z6440⟩,⟨(R u109 (R u78 Z653 78) 109),(R u107 Z2269 107),Z3716,(R Z7379 u16 16)⟩,⟨(R u87 Z1191 87),(R u49 Z2532 49),(R (R Z5006 u29 29) u93 93),(R u87 Z1191 87)⟩,⟨Z1591,(R u49 Z2902 49),(R (R Z5724 u29 29) u93 93),Z1591⟩⟩,⟨⟨(R u8 Z359 8),Z2083,Z3437,Z6742⟩,⟨(R u78 Z804 78),(R u45 Z2311 45),Z3827,(R Z7765 u64 64)⟩,⟨(R u90 Z1337 90),(R Z2652 u20 20),Z5046,(R u90 Z1337 90)⟩,⟨Z1769,(R u107 Z3031 107),Z5854,Z1769⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z1875,(R u109 Z3143 109),Z6096⟩,⟨Z512,(R u43 Z2222 43),Z3557,Z6870⟩,⟨(R u84 Z1026 84),(R Z2457 u16 16),Z3880,(R u84 Z1026 84)⟩,⟨Z1383,(R (R Z2784 u86 86) u126 126),(R (R Z5446 u22 22) u86 86),Z1383⟩⟩,⟨⟨(R u65 Z116 65),Z1988,Z3260,(R Z6284 u16 16)⟩,⟨(R Z590 u16 16),(R u107 Z2240 107),Z3654,(R Z7316 u16 16)⟩,⟨(R u87 Z1176 87),(R u49 Z2499 49),(R (R (R (R Z4955 u22 22) u29 29) u86 86) u93 93),(R u87 Z1176 87)⟩,⟨(R u90 Z1443 90),Z2844,(R (R Z5654 u29 29) u93 93),(R u90 Z1443 90)⟩⟩,⟨⟨(R u65 Z232 65),(R u8 Z2053 8),Z3337,Z6504⟩,⟨(R u94 (R u78 Z709 78) 94),(R u107 Z2273 107),Z3759,(R Z7388 u16 16)⟩,⟨(R u87 Z1198 87),(R u113 Z2554 113),(R (R Z5011 u29 29) u93 93),(R u87 Z1198 87)⟩,⟨(R u87 Z1618 87),(R u62 Z2958 62),(R (R Z5731 u29 29) u93 93),(R u87 Z1618 87)⟩⟩,⟨⟨(R (R u8 Z379 8) u16 16),(R Z2098 u72 72),Z3464,(R Z6769 u16 16)⟩,⟨(R (R Z828 u72 72) u96 96),(R u109 Z2327 109),Z3842,(R Z7829 u64 64)⟩,⟨(R u90 Z1341 90),(R u84 Z2669 84),(R (R Z5210 u22 22) u86 86),(R u90 Z1341 90)⟩,⟨(R Z1779 u97 97),Z3047,Z5980,(R Z1779 u97 97)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p12426 ok12426)
