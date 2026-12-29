import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H3_R1_H4_R1_H3_R1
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
private def s24998 : Store4 := (node (node (node (node (node (node (lf 3589) (lf 13423423281176) (lf 3589) (lf 3589)) (node (lf 46486153) (lf 7471614250740760) (lf 46486153) (lf 46486153)) (node (lf 25684696735) (lf 8879680902955066) (lf 25684696735) (lf 25684696735)) (node (lf 16808995429) (lf 8385310030842916) (lf 16808995429) (lf 16808995429))) (node (node (lf 22584560772) (lf 26222850112) (lf 22584560772) (lf 22584560772)) (node (lf 6589009423) (lf 6415946446563358) (lf 6589009423) (lf 6589009423)) (node (lf 109141) (lf 28364535850) (lf 109141) (lf 109141)) (node (lf 34021432029) (lf 15966568216624) (lf 34021432029) (lf 34021432029))) (node (node (lf 24333593235) (lf 23116929040) (lf 24333593235) (lf 24333593235)) (node (lf 8527149196461202) (lf 12804402738216) (lf 8527149196461202) (lf 8527149196461202)) (node (lf 66435797) (lf 12250336224264) (lf 66435797) (lf 66435797)) (lf 199973)) (node (node (lf 18979) (lf 33855434768) (lf 18979) (lf 18979)) (node (lf 5660817756472759322) (lf 12392891181102) (lf 5660817756472759322) (lf 5660817756472759322)) (node (lf 28628555) (lf 8176262159829004) (lf 28628555) (lf 28628555)) (lf 212315))) (node (node (node (lf 99987) (lf 13424498599966) (lf 99987) (lf 99987)) (node (lf 31590274699) (lf 13214572118040) (lf 31590274699) (lf 31590274699)) (node (lf 50691761) (lf 17480549963840) (lf 50691761) (lf 50691761)) (node (lf 16868812368052) (lf 13491047004196) (lf 16868812368052) (lf 16868812368052))) (node (node (lf 53302923) (lf 11840162639888) (lf 53302923) (lf 53302923)) (node (lf 32124526247) (lf 8879264827995166) (lf 32124526247) (lf 32124526247)) (node (lf 42519) (lf 32779583036) (lf 42519) (lf 42519)) (node (lf 34291441343) (lf 16243326221372) (lf 34291441343) (lf 34291441343))) (node (node (lf 14429703) (lf 13218315528208) (lf 14429703) (lf 14429703)) (node (lf 10844766129637396) (lf 17477328760872) (lf 10844766129637396) (lf 10844766129637396)) (node (lf 124651) (lf 8313288797461516) (lf 124651) (lf 124651)) (lf 203057)) (node (node (lf 30781297317) (lf 8947708622027800) (lf 30781297317) (lf 30781297317)) (node (lf 16021045) (lf 8950048037044270) (lf 16021045) (lf 16021045)) (node (lf 12814616116631596) (lf 8314800894396430) (lf 12814616116631596) (lf 12814616116631596)) (lf 218023))) (node (node (node (lf 39131781) (lf 26216537128) (lf 39131781) (lf 39131781)) (node (lf 14641550861) (lf 8881050729097240) (lf 14641550861) (lf 14641550861)) (node (lf 30653383812) (lf 17483234322508) (lf 30653383812) (lf 30653383812)) (node (lf 17345866345) (lf 8174891259944998) (lf 17345866345) (lf 17345866345))) (node (node (lf 10615537167) (lf 12390725860368) (lf 10615537167) (lf 10615537167)) (node (lf 8386960926002318) (lf 14589766969374) (lf 8386960926002318) (lf 8386960926002318)) (node (lf 31765065) (lf 8383519566338056) (lf 31765065) (lf 31765065)) (node (lf 67501761) (lf 9023998784497774) (lf 67501761) (lf 67501761))) (node (node (lf 14863981684872) (lf 17479207775248) (lf 14863981684872) (lf 14863981684872)) (node (lf 50163379) (lf 8949360573836332) (lf 50163379) (lf 50163379)) (node (lf 61196997) (lf 6907425731921932) (lf 61196997) (lf 61196997)) (lf 220481)) (node (node (lf 31052357287) (lf 6415395885439000) (lf 31052357287) (lf 31052357287)) (node (lf 8740697631) (lf 13218330214452) (lf 8740697631) (lf 8740697631)) (node (lf 62770863) (lf 17611278546958) (lf 62770863) (lf 62770863)) (lf 215421))) (node (node (node (lf 43851399) (lf 26220207158) (lf 43851399) (lf 43851399)) (node (lf 31855040141) (lf 6767240414255134) (lf 31855040141) (lf 31855040141)) (node (lf 14649952781) (lf 19080706062) (lf 14649952781) (lf 14649952781)) (node (lf 66975467) (lf 8597104265027626) (lf 66975467) (lf 66975467))) (node (node (lf 4463113) (lf 13216704909328) (lf 4463113) (lf 4463113)) (node (lf 46489261) (lf 6767379195386920) (lf 46489261) (lf 46489261)) (node (lf 113307) (lf 8174062599686152) (lf 113307) (lf 113307)) (lf 200975)) (node (node (lf 81439) (lf 19959824) (lf 81439) (lf 81439)) (node (lf 50686633) (lf 17477865607212) (lf 50686633) (lf 50686633)) (node (lf 64872167) (lf 6908250365648908) (lf 64872167) (lf 64872167)) (lf 210255)) (node (node (lf 14103628297) (lf 7471064494922776) (lf 14103628297) (lf 14103628297)) (node (lf 17062194719) (lf 13218587115574) (lf 17062194719) (lf 17062194719)) (node (lf 67490481) (lf 8597238751192084) (lf 67490481) (lf 67490481)) (lf 24176781328)))) (node (node (node (node (lf 71301) (lf 13426107645976) (lf 71301) (lf 71301)) (node (lf 87595) (lf 6768201681630232) (lf 87595) (lf 87595)) (node (lf 34275684015) (lf 8881055292500026) (lf 34275684015) (lf 34275684015)) (node (lf 16807930421) (lf 8315216164049956) (lf 16807930421) (lf 16807930421))) (node (node (lf 3938827) (lf 17480969944128) (lf 3938827) (lf 3938827)) (node (lf 6319525391) (lf 12390743697438) (lf 6319525391) (lf 6319525391)) (node (lf 6128983214411523092) (lf 16246161070122) (lf 6128983214411523092) (lf 6128983214411523092)) (node (lf 17626208786652) (lf 17615841949744) (lf 17626208786652) (lf 17626208786652))) (node (node (lf 28635902613) (lf 12530312829968) (lf 28635902613) (lf 28635902613)) (node (lf 8201201189) (lf 13216708067368) (lf 8201201189) (lf 8201201189)) (node (lf 113369) (lf 16785836374024) (lf 113369) (lf 113369)) (lf 197927)) (node (node (lf 84643) (lf 6062590089247768) (lf 84643) (lf 84643)) (node (lf 25145726619) (lf 8949360842271790) (lf 25145726619) (lf 25145726619)) (node (lf 32298539) (lf 8319473550413836) (lf 32298539) (lf 32298539)) (lf 220075))) (node (node (node (lf 9703941) (lf 13426109218846) (lf 9703941) (lf 9703941)) (node (lf 8245948021818506) (lf 20432588824) (lf 8245948021818506) (lf 8245948021818506)) (node (lf 35395) (lf 17480549964864) (lf 35395) (lf 35395)) (node (lf 31780467) (lf 17614231336996) (lf 31780467) (lf 31780467))) (node (node (lf 10346570253) (lf 12802238984208) (lf 10346570253) (lf 10346570253)) (node (lf 23533014671) (lf 13215366414366) (lf 23533014671) (lf 23533014671)) (node (lf 111315) (lf 16246167885892) (lf 111315) (lf 111315)) (node (lf 17626476174526) (lf 17618526308412) (lf 17626476174526) (lf 17626476174526))) (node (node (lf 48050839) (lf 14592710305808) (lf 48050839) (lf 48050839)) (node (lf 32930883237) (lf 7471067179277356) (lf 32930883237) (lf 32930883237)) (node (lf 8530729332999330) (lf 5991532539160588) (lf 8530729332999330) (lf 8530729332999330)) (lf 220469)) (node (node (lf 30783392389) (lf 6415121007530008) (lf 30783392389) (lf 30783392389)) (node (lf 32799291) (lf 12531135441972) (lf 32799291) (lf 32799291)) (node (lf 66444005) (lf 8596413312158734) (lf 66444005) (lf 66444005)) (lf 211321))) (node (node (node (lf 51718789) (lf 26217585708) (lf 51718789) (lf 51718789)) (node (lf 8200149517) (lf 8954168252889112) (lf 8200149517) (lf 8200149517)) (node (lf 30922343558) (lf 18275399688) (lf 30922343558) (lf 30922343558)) (node (lf 13237654830239832) (lf 15965226039334) (lf 13237654830239832) (lf 13237654830239832))) (node (node (lf 11978432910470) (lf 21225290768) (lf 11978432910470) (lf 11978432910470)) (node (lf 8737021481) (lf 17475986583582) (lf 8737021481) (lf 8737021481)) (node (lf 56994457) (lf 9776435043336) (lf 56994457) (lf 56994457)) (lf 131777)) (node (node (lf 15482395) (lf 24984974352) (lf 15482395) (lf 15482395)) (node (lf 64847543) (lf 13217243889708) (lf 64847543) (lf 64847543)) (node (lf 62245541) (lf 8596275604768780) (lf 62245541) (lf 62245541)) (lf 204101)) (node (node (lf 8104385361822854) (lf 11840171038744) (lf 8104385361822854) (lf 8104385361822854)) (node (lf 17062723127) (lf 17341499873332) (lf 17062723127) (lf 17062723127)) (node (lf 17486886587566) (lf 6274108103346196) (lf 17486886587566) (lf 17486886587566)) (lf 211867))) (node (node (node (lf 70153) (lf 26221252666) (lf 70153) (lf 70153)) (node (lf 12117892221068) (lf 7470927861274654) (lf 12117892221068) (lf 12117892221068)) (node (lf 11688645605230604) (lf 19886012436) (lf 11688645605230604) (lf 11688645605230604)) (node (lf 129661) (lf 13079533877290) (lf 129661) (lf 129661))) (node (node (lf 9573450028423176) (lf 22580056080) (lf 9573450028423176) (lf 9573450028423176)) (node (lf 46488233) (lf 6415947788740648) (lf 46488233) (lf 46488233)) (node (lf 104091) (lf 11425702497288) (lf 104091) (lf 104091)) (lf 211225)) (node (node (lf 25543128214) (lf 34124369936) (lf 25543128214) (lf 25543128214)) (node (lf 25817606312) (lf 23116946476) (lf 25817606312) (lf 25817606312)) (node (lf 60657319) (lf 9019312706707468) (lf 60657319) (lf 60657319)) (lf 221519)) (node (node (lf 46486183) (lf 6415945641256984) (lf 46486183) (lf 46486183)) (node (lf 25954186927) (lf 8879680366084150) (lf 25954186927) (lf 25954186927)) (node (lf 30729779) (lf 16787446986772) (lf 30729779) (lf 30729779)) (lf 25812566032)))) (node (node (node (node (lf 71303) (lf 14594741413912) (lf 71303) (lf 71303)) (node (lf 5372024291182003210) (lf 7471889128649752) (lf 5372024291182003210) (lf 5372024291182003210)) (node (lf 8950050334534814) (lf 14594320928832) (lf 8950050334534814) (lf 8950050334534814)) (node (lf 34021435061) (lf 6908253586874404) (lf 34021435061) (lf 34021435061))) (node (node (lf 19668491) (lf 28505319502) (lf 19668491) (lf 19668491)) (node (lf 14910508559) (lf 6767927609027614) (lf 14910508559) (lf 14910508559)) (node (lf 8600134121530516) (lf 28366108720) (lf 8600134121530516) (lf 8600134121530516)) (node (lf 17347436095) (lf 8601228238968880) (lf 17347436095) (lf 17347436095))) (node (node (lf 14592728181394) (lf 23373831184) (lf 14592728181394) (lf 14592728181394)) (node (lf 15717393957) (lf 8879678487035944) (lf 15717393957) (lf 15717393957)) (node (lf 120549) (lf 8389841758244872) (lf 120549) (lf 120549)) (lf 208167)) (node (node (lf 84517) (lf 6555171302161432) (lf 84517) (lf 84517)) (node (lf 17205419664538) (lf 7471892081439790) (lf 17205419664538) (lf 17205419664538)) (node (lf 65920747) (lf 9023435875342348) (lf 65920747) (lf 65920747)) (lf 202089))) (node (node (node (lf 18094597) (lf 14594742986782) (lf 18094597) (lf 18094597)) (node (lf 8200149547) (lf 20432590872) (lf 8200149547) (lf 8200149547)) (node (lf 100933) (lf 17343110508608) (lf 100933) (lf 100933)) (node (lf 33353271) (lf 8319476771639332) (lf 33353271) (lf 33353271))) (node (node (lf 23122482308) (lf 20421554192) (lf 23122482308) (lf 23122482308)) (node (lf 32123999887) (lf 8950045889560606) (lf 32123999887) (lf 32123999887)) (node (lf 126675) (lf 5216926054750216) (lf 126675) (lf 126675)) (node (lf 17347443265) (lf 16386939738172) (lf 17347443265) (lf 17347443265))) (node (node (lf 6414433838244998) (lf 12806265531408) (lf 6414433838244998) (lf 6414433838244998)) (node (lf 32930876053) (lf 6767792049121324) (lf 32930876053) (lf 32930876053)) (node (lf 27576869) (lf 8172963624921100) (lf 27576869) (lf 27576869)) (lf 210235)) (node (node (lf 8034428933981316) (lf 11565293129752) (lf 8034428933981316) (lf 8034428933981316)) (node (lf 16794286637) (lf 12806001816628) (lf 16794286637) (lf 16794286637)) (node (lf 17349179197612) (lf 6697144399978510) (lf 17349179197612) (lf 17349179197612)) (lf 217465))) (node (node (node (lf 3936775) (lf 17343526271022) (lf 3936775) (lf 3936775)) (node (lf 14645746213) (lf 6555859302240286) (lf 14645746213) (lf 14645746213)) (node (lf 14112033289) (lf 14522663326732) (lf 14112033289) (lf 14112033289)) (node (lf 33356411) (lf 8316590822030374) (lf 33356411) (lf 33356411))) (node (node (lf 23395376774) (lf 21237873680) (lf 23395376774) (lf 23395376774)) (node (lf 6588486161) (lf 6556135522326568) (lf 6588486161) (lf 6588486161)) (node (lf 47643) (lf 9016975707610120) (lf 47643) (lf 47643)) (lf 203659)) (node (node (lf 49100435) (lf 17479744648208) (lf 49100435) (lf 49100435)) (node (lf 33201942183) (lf 13217256472620) (lf 33201942183) (lf 33201942183)) (node (lf 8601235784829092) (lf 6274519346467852) (lf 8601235784829092) (lf 8601235784829092)) (lf 214345)) (node (node (lf 6587436581) (lf 8878301950007320) (lf 6587436581) (lf 6587436581)) (node (lf 8471211567) (lf 17341499895860) (lf 8471211567) (lf 8471211567)) (node (lf 62771889) (lf 11427313110036) (lf 62771889) (lf 62771889)) (lf 219519))) (node (node (node (lf 9808650761) (lf 26221277242) (lf 9808650761) (lf 9808650761)) (node (lf 16241060825228) (lf 6345165384997918) (lf 16241060825228) (lf 16241060825228)) (node (lf 11759152057322510) (lf 16795911120916) (lf 11759152057322510) (lf 11759152057322510)) (node (lf 16807942717) (lf 16378081343530) (lf 16807942717) (lf 16807942717))) (node (node (lf 76309) (lf 12392604915728) (lf 76309) (lf 76309)) (node (lf 91699) (lf 7471478959269928) (lf 91699) (lf 91699)) (node (lf 24422989) (lf 8596412506852360) (lf 24422989) (lf 24422989)) (lf 215325)) (node (node (lf 15897) (lf 34124371984) (lf 15897) (lf 15897)) (node (lf 25817075864) (lf 8881053413451820) (lf 25817075864) (lf 25817075864)) (node (lf 16267907625) (lf 13487825778700) (lf 16267907625) (lf 16267907625)) (lf 217429)) (node (node (lf 61166247) (lf 12389926856728) (lf 61166247) (lf 61166247)) (node (lf 25954184863) (lf 8951423500331062) (lf 25954184863) (lf 25954184863)) (node (lf 64349875) (lf 8598475701782548) (lf 64349875) (lf 64349875)) (lf 51157008)))) (node (node (node (node (lf 75403) (lf 17343520503832) (lf 75403) (lf 75403)) (node (lf 25144153739) (lf 13214559535128) (lf 25144153739) (lf 25144153739)) (node (lf 17071665) (lf 25790289984) (lf 17071665) (lf 17071665)) (node (lf 32943483573) (lf 9019315927932964) (lf 32943483573) (lf 32943483573))) (node (node (lf 53287563) (lf 17345813477460) (lf 53287563) (lf 53287563)) (node (lf 23802500751) (lf 8949358694788126) (lf 23802500751) (lf 23802500751)) (node (lf 48729) (lf 31193878588) (lf 48729) (lf 48729)) (node (lf 6886012573489609790) (lf 16379155085362) (lf 6886012573489609790) (lf 6886012573489609790))) (node (node (lf 8139287) (lf 17340694551568) (lf 8139287) (lf 8139287)) (node (lf 15719492117) (lf 22580072488) (lf 15719492117) (lf 15719492117)) (node (lf 120551) (lf 5780013988191244) (lf 120551) (lf 120551)) (lf 208171)) (node (node (lf 5263725831013024772) (lf 10878098881560) (lf 5263725831013024772) (lf 5263725831013024772)) (node (lf 8740173365) (lf 13217513898030) (lf 8740173365) (lf 8740173365)) (node (lf 61707947) (lf 5851894829828110) (lf 61707947) (lf 61707947)) (lf 209261))) (node (node (node (lf 37032581) (lf 17475986556446) (lf 37032581) (lf 37032581)) (node (lf 6051088909) (lf 20432591896) (lf 6051088909) (lf 6051088909)) (node (lf 5840189336398889988) (lf 34124373064) (lf 5840189336398889988) (lf 5840189336398889988)) (node (lf 66973415) (lf 9023439096567844) (lf 66973415) (lf 66973415))) (node (node (lf 73231) (lf 17475181228048) (lf 73231) (lf 73231)) (node (lf 6697148857535630) (lf 17475986561054) (lf 6697148857535630) (lf 6697148857535630)) (node (lf 111193) (lf 9638996088840) (lf 111193) (lf 111193)) (node (lf 67501821) (lf 17624968783932) (lf 67501821) (lf 67501821))) (node (node (lf 9857674860046344) (lf 24448101392) (lf 9857674860046344) (lf 9857674860046344)) (node (lf 10915272581735462) (lf 8878854390179884) (lf 10915272581735462) (lf 10915272581735462)) (node (lf 30722597) (lf 6203738284902412) (lf 30722597) (lf 30722597)) (lf 220475)) (node (node (lf 5299825684777029154) (lf 8878027072098328) (lf 5299825684777029154) (lf 5299825684777029154)) (node (lf 32799277) (lf 13218317631540) (lf 32799277) (lf 32799277)) (node (lf 12886153764588590) (lf 13075775780878) (lf 12886153764588590) (lf 12886153764588590)) (lf 201607))) (node (node (node (lf 39654023) (lf 26219681844) (lf 39654023) (lf 39654023)) (node (lf 23801976485) (lf 8878027877404702) (lf 23801976485) (lf 23801976485)) (node (lf 11547632701048840) (lf 14526153000972) (lf 11547632701048840) (lf 11547632701048840)) (node (lf 66451187) (lf 12117460672554) (lf 66451187) (lf 66451187))) (node (node (lf 6581132813) (lf 11979749609488) (lf 6581132813) (lf 6581132813)) (node (lf 10700453750265896) (lf 8878304097490984) (lf 10700453750265896) (lf 10700453750265896)) (node (lf 63003) (lf 5851894024521736) (lf 63003) (lf 63003)) (lf 222127)) (node (node (lf 31253) (lf 14594320924688) (lf 31253) (lf 31253)) (node (lf 48065177) (lf 23105933356) (lf 48065177) (lf 48065177)) (node (lf 62771943) (lf 8174475453420556) (lf 62771943) (lf 62771943)) (lf 215373)) (node (node (lf 14105727527) (lf 6767377047903256) (lf 14105727527) (lf 14105727527)) (node (lf 17062196783) (lf 12806281786422) (lf 17062196783) (lf 17062196783)) (node (lf 121577) (lf 8315626333429780) (lf 121577) (lf 121577)) (lf 26212315152))) (node (node (node (lf 4758337233296296964) (lf 25812572224) (lf 4758337233296296964) (lf 4758337233296296964)) (node (lf 8468586027) (lf 7471065300229150) (lf 8468586027) (lf 8468586027)) (node (lf 109267) (lf 28362962980) (lf 109267) (lf 109267)) (node (lf 6849877879488034876) (lf 12255704933424) (lf 6849877879488034876) (lf 6849877879488034876))) (node (node (lf 11422413333) (lf 23104346128) (lf 11422413333) (lf 11422413333)) (node (lf 32664021683) (lf 6556822717099048) (lf 32664021683) (lf 32664021683)) (node (lf 47693) (lf 12112897269768) (lf 47693) (lf 47693)) (lf 217375)) (node (node (lf 17055257) (lf 34124373008) (lf 17055257) (lf 17055257)) (node (lf 8202774059) (lf 8954170937243692) (lf 8202774059) (lf 8202774059)) (node (lf 61197993) (lf 16786373244940) (lf 61197993) (lf 61197993)) (lf 213335)) (node (node (lf 31319216805) (lf 8878851705825304) (lf 31319216805) (lf 31319216805)) (node (lf 34276212383) (lf 13219123986490) (lf 34276212383) (lf 34276212383)) (node (lf 125557) (lf 6203878945082404) (lf 125557) (lf 125557)) (lf 33874049040))))) (node (node (node (node (node (lf 5639) (lf 12803740038168) (lf 5639) (lf 5639)) (node (lf 61170345) (lf 12527377345560) (lf 61170345) (lf 61170345)) (node (lf 34275686063) (lf 8950049647657018) (lf 34275686063) (lf 34275686063)) (node (lf 16808995413) (lf 6204153822991396) (lf 16808995413) (lf 16808995413))) (node (node (lf 11565309168772) (lf 17343120734272) (lf 11565309168772) (lf 11565309168772)) (node (lf 14911036967) (lf 6556683935967262) (lf 14911036967) (lf 14911036967)) (node (lf 15725791765) (lf 14525355555882) (lf 15725791765) (lf 15725791765)) (node (lf 9024618900871388) (lf 16241447172144) (lf 9024618900871388) (lf 9024618900871388))) (node (node (lf 28628560531) (lf 17340426115088) (lf 28628560531) (lf 28628560531)) (node (lf 8527424074368146) (lf 8879266170172456) (lf 8527424074368146) (lf 8527424074368146)) (node (lf 48719) (lf 13074970474504) (lf 48719) (lf 48719)) (lf 202021)) (node (node (lf 20003) (lf 34124394512) (lf 20003) (lf 20003)) (node (lf 25684698795) (lf 8878854658615342) (lf 25684698795) (lf 25684698795)) (node (lf 28628523) (lf 8316999649232908) (lf 28628523) (lf 28628523)) (lf 215387))) (node (node (node (lf 6836920372497540) (lf 12528863702046) (lf 6836920372497540) (lf 6836920372497540)) (node (lf 6556273527833738) (lf 8879676339552280) (lf 6556273527833738) (lf 6556273527833738)) (node (lf 67470015) (lf 14594320931904) (lf 67470015) (lf 67470015)) (node (lf 8883330578753716) (lf 15964957603876) (lf 8883330578753716) (lf 8883330578753716))) (node (node (lf 72205) (lf 11977602117648) (lf 72205) (lf 72205)) (node (lf 25682075279) (lf 8949633572697118) (lf 25682075279) (lf 25682075279)) (node (lf 36375) (lf 34393335356) (lf 36375) (lf 36375)) (node (lf 17626477227246) (lf 16793084132412) (lf 17626477227246) (lf 17626477227246))) (node (node (lf 40185491) (lf 24178092048) (lf 40185491) (lf 40185491)) (node (lf 47539877) (lf 11980293299244) (lf 47539877) (lf 47539877)) (node (lf 120483) (lf 9016976244481036) (lf 120483) (lf 120483)) (lf 211253)) (node (node (lf 24337795717) (lf 6063277284020248) (lf 24337795717) (lf 24337795717)) (node (lf 16793237045) (lf 23385381934) (lf 16793237045) (lf 16793237045)) (node (lf 66444011) (lf 5992769758186510) (lf 66444011) (lf 66444011)) (lf 210291))) (node (node (node (lf 43326085) (lf 12530072972332) (lf 43326085) (lf 43326085)) (node (lf 8200149541) (lf 8951419473799192) (lf 8200149541) (lf 8200149541)) (node (lf 15696546595972) (lf 33855434828) (lf 15696546595972) (lf 15696546595972)) (node (lf 6777925770117435480) (lf 8597103728156710) (lf 6777925770117435480) (lf 6777925770117435480))) (node (node (lf 4865508142411944966) (lf 12528165338128) (lf 4865508142411944966) (lf 4865508142411944966)) (node (lf 90673) (lf 8881051534403614) (lf 90673) (lf 90673)) (node (lf 23368217) (lf 8594625800443912) (lf 23368217) (lf 23368217)) (lf 131837)) (node (node (lf 79387) (lf 13219120837648) (lf 79387) (lf 79387)) (node (lf 48064167) (lf 6768204365984812) (lf 48064167) (lf 48064167)) (node (lf 61196965) (lf 8174063136557068) (lf 61196965) (lf 61196965)) (lf 222127)) (node (node (lf 31050256007) (lf 6556133374842904) (lf 31050256007) (lf 31050256007)) (node (lf 17062723131) (lf 8879680097648692) (lf 17062723131) (lf 17062723131)) (node (lf 66969263) (lf 6909212706765838) (lf 66969263) (lf 66969263)) (lf 219517))) (node (node (node (lf 52240007) (lf 17343528368182) (lf 52240007) (lf 52240007)) (node (lf 23801973389) (lf 11840975296542) (lf 23801973389) (lf 23801973389)) (node (lf 11688645605233732) (lf 28357195790) (lf 11688645605233732) (lf 11688645605233732)) (node (lf 66975419) (lf 9019316733239338) (lf 66975419) (lf 66975419))) (node (node (lf 6581131785) (lf 22567473168) (lf 6581131785) (lf 6581131785)) (node (lf 46489257) (lf 11979756428328) (lf 46489257) (lf 46489257)) (node (lf 128723) (lf 8385168833792008) (lf 128723) (lf 128723)) (lf 211217)) (node (node (lf 16530959) (lf 28476215312) (lf 16530959) (lf 16530959)) (node (lf 50686617) (lf 23116945452) (lf 50686617) (lf 50686617)) (node (lf 62770887) (lf 8174887770284044) (lf 62770887) (lf 62770887)) (lf 213327)) (node (node (lf 14105727497) (lf 11977621527576) (lf 14105727497) (lf 14105727497)) (node (lf 17062190623) (lf 13218587639862) (lf 17062190623) (lf 17062190623)) (node (lf 119473) (lf 13076581087252) (lf 119473) (lf 119473)) (lf 26220194832)))) (node (node (node (node (lf 75397) (lf 26212339736) (lf 75397) (lf 75397)) (node (lf 7931189803) (lf 12802242671640) (lf 7931189803) (lf 7931189803)) (node (lf 34275683999) (lf 17342305202234) (lf 34275683999) (lf 34275683999)) (node (lf 15729994293) (lf 9018903611069476) (lf 15729994293) (lf 15729994293))) (node (node (lf 11278859) (lf 51158088) (lf 11278859) (lf 11278859)) (node (lf 14910510631) (lf 8878852511131678) (lf 14910510631) (lf 14910510631)) (node (lf 6128982939130169364) (lf 16383600024618) (lf 6128982939130169364) (lf 6128982939130169364)) (node (lf 17419646130396) (lf 8316592164207664) (lf 17419646130396) (lf 17419646130396))) (node (node (lf 28635900549) (lf 12805191785488) (lf 28635900549) (lf 28635900549)) (node (lf 8201201173) (lf 13216708591656) (lf 8201201173) (lf 8201201173)) (node (lf 67221720) (lf 17610473240584) (lf 67221720) (lf 67221720)) (lf 200999)) (node (node (lf 85667) (lf 6132958833949720) (lf 85667) (lf 85667)) (node (lf 33737762475) (lf 6768204634420270) (lf 33737762475) (lf 33737762475)) (node (lf 28087851) (lf 8600948529221644) (lf 28087851) (lf 28087851)) (lf 200035))) (node (node (node (lf 18092549) (lf 26213912606) (lf 18092549) (lf 18092549)) (node (lf 8245948290253962) (lf 17337741774872) (lf 8245948290253962) (lf 8245948290253962)) (node (lf 101059) (lf 14594330372160) (lf 101059) (lf 101059)) (node (lf 33354359) (lf 6909215659555876) (lf 33354359) (lf 33354359))) (node (node (lf 20208141) (lf 13214557417488) (lf 20208141) (lf 20208141)) (node (lf 32123999911) (lf 7472302250819614) (lf 32123999911) (lf 32123999911)) (node (lf 111303) (lf 16795923703876) (lf 111303) (lf 111303)) (node (lf 17557085609150) (lf 16248963387452) (lf 17557085609150) (lf 17557085609150))) (node (node (lf 41758355) (lf 24190674960) (lf 41758355) (lf 41758355)) (node (lf 47532693) (lf 11980305882156) (lf 47532693) (lf 47532693)) (node (lf 117349) (lf 6202638773266444) (lf 117349) (lf 117349)) (lf 210231)) (node (node (lf 6345029317903492) (lf 6555858496933912) (lf 6345029317903492) (lf 6345029317903492)) (node (lf 17070645) (lf 8878992902876212) (lf 17070645) (lf 17070645)) (node (lf 62245549) (lf 6204150870201358) (lf 62245549) (lf 62245549)) (lf 213369))) (node (node (node (lf 51726981) (lf 12392902453294) (lf 51726981) (lf 51726981)) (node (lf 14645748269) (lf 6063278089326622) (lf 14645748269) (lf 14645748269)) (node (lf 14112034373) (lf 28355622920) (lf 14112034373) (lf 14112034373)) (node (lf 13238136269754456) (lf 16240104994854) (lf 13238136269754456) (lf 13238136269754456))) (node (node (lf 21243958406) (lf 21226339344) (lf 21243958406) (lf 21243958406)) (node (lf 6589010449) (lf 8954169058195486) (lf 6589010449) (lf 6589010449)) (node (lf 111257) (lf 6694807132445704) (lf 111257) (lf 111257)) (lf 197891)) (node (node (lf 41760403) (lf 14593515615248) (lf 41760403) (lf 41760403)) (node (lf 48058007) (lf 13217244938284) (lf 48058007) (lf 48058007)) (node (lf 64342725) (lf 9018488072980492) (lf 64342725) (lf 64342725)) (lf 209221)) (node (node (lf 8104935117636742) (lf 11840171563032) (lf 8104935117636742) (lf 8104935117636742)) (node (lf 8740691487) (lf 17341499874356) (lf 8740691487) (lf 8740691487)) (node (lf 122605) (lf 11289874155540) (lf 122605) (lf 122605)) (lf 213375))) (node (node (node (lf 5507387911) (lf 26221254714) (lf 5507387911) (lf 5507387911)) (node (lf 16241464267940) (lf 11840987879454) (lf 16241464267940) (lf 16241464267940)) (node (lf 11759152057324614) (lf 28358768660) (lf 11759152057324614) (lf 11759152057324614)) (node (lf 17346914925) (lf 13491852310570) (lf 17346914925) (lf 17346914925))) (node (node (lf 75283) (lf 17339889242128) (lf 75283) (lf 75283)) (node (lf 50684589) (lf 6556685278144552) (lf 50684589) (lf 50684589)) (node (lf 128667) (lf 6696456399899656) (lf 128667) (lf 128667)) (lf 213273)) (node (node (lf 25543128206) (lf 28476217360) (lf 25543128206) (lf 25543128206)) (node (lf 25817606296) (lf 17340426132524) (lf 25817606296) (lf 25817606296)) (node (lf 8671741968485542) (lf 12250873095180) (lf 8671741968485542) (lf 8671741968485542)) (lf 211285)) (node (node (lf 23800925833) (lf 6556683130660888) (lf 23800925833) (lf 23800925833)) (node (lf 25954186911) (lf 8950049110786102) (lf 25954186911) (lf 25954186911)) (node (lf 6669628066400871474) (lf 17612083853332) (lf 6669628066400871474) (lf 6669628066400871474)) (lf 25787400208)))) (node (node (node (node (lf 75399) (lf 20432569880) (lf 75399) (lf 75399)) (node (lf 25144679083) (lf 12802255254552) (lf 25144679083) (lf 25144679083)) (node (lf 8949980942916766) (lf 25801297984) (lf 8949980942916766) (lf 8949980942916766)) (node (lf 34021427925) (lf 8174890991509540) (lf 34021427925) (lf 34021427925))) (node (node (lf 37558923) (lf 51179598) (lf 37558923) (lf 37558923)) (node (lf 14914706959) (lf 7471615056047134) (lf 14914706959) (lf 14914706959)) (node (lf 8599858840176788) (lf 28366633010) (lf 8599858840176788) (lf 8599858840176788)) (node (lf 6886012574028586078) (lf 9023990462998576) (lf 6886012574028586078) (lf 6886012574028586078))) (node (node (lf 7471476828873860) (lf 23374355472) (lf 7471476828873860) (lf 7471476828873860)) (node (lf 15717393941) (lf 8950047231737896) (lf 15717393941) (lf 15717393941)) (node (lf 124645) (lf 8601222870259720) (lf 124645) (lf 124645)) (lf 197931)) (node (node (lf 7125357093) (lf 6766277536267288) (lf 7125357093) (lf 7125357093)) (node (lf 17205419660442) (lf 8949635720180782) (lf 17205419660442) (lf 17205419660442)) (node (lf 62772939) (lf 9023985631160332) (lf 62772939) (lf 62772939)) (lf 207209))) (node (node (node (lf 9710085) (lf 26213937182) (lf 9710085) (lf 9710085)) (node (lf 6588487181) (lf 17337741776920) (lf 6588487181) (lf 6588487181)) (node (lf 11428729413) (lf 17480549986368) (lf 11428729413) (lf 11428729413)) (node (lf 31247927) (lf 8389845516341284) (lf 31247927) (lf 31247927))) (node (node (lf 45161098) (lf 14588952195088) (lf 45161098) (lf 45161098)) (node (lf 25681546895) (lf 14589757526046) (lf 25681546895) (lf 25681546895)) (node (lf 108183) (lf 5779876012365832) (lf 108183) (lf 108183)) (node (lf 17347441217) (lf 16799258171452) (lf 17347441217) (lf 17347441217))) (node (node (lf 78361) (lf 13218583964688) (lf 78361) (lf 78361)) (node (lf 16791892478100) (lf 12392610162732) (lf 16791892478100) (lf 16791892478100)) (node (lf 28625477) (lf 8313701114325004) (lf 28625477) (lf 28625477)) (lf 212283)) (node (node (lf 8034429470852228) (lf 11565293654040) (lf 8034429470852228) (lf 8034429470852228)) (node (lf 32801341) (lf 12806013350964) (lf 32801341) (lf 32801341)) (node (lf 122479) (lf 8385994272825358) (lf 122479) (lf 122479)) (lf 219513))) (node (node (node (lf 10228231) (lf 12531146714164) (lf 10228231) (lf 10228231)) (node (lf 14641547789) (lf 6766965536346142) (lf 14641547789) (lf 14641547789)) (node (lf 11547632701049924) (lf 14523468636172) (lf 11547632701049924) (lf 11547632701049924)) (node (lf 32831035) (lf 9020278269049894) (lf 32831035) (lf 32831035))) (node (node (lf 11978432910470) (lf 17338547059728) (lf 11978432910470) (lf 11978432910470)) (node (lf 8737020433) (lf 6767241756432424) (lf 8737020433) (lf 8737020433)) (node (lf 63059) (lf 10188751906824) (lf 63059) (lf 63059)) (lf 206083)) (node (node (lf 49100427) (lf 25788710928) (lf 49100427) (lf 49100427)) (node (lf 8668436843023510) (lf 8879679023906860) (lf 8668436843023510) (lf 8668436843023510)) (node (lf 29151847) (lf 11701117277196) (lf 29151847) (lf 29151847)) (lf 216393)) (node (node (lf 5513169417) (lf 8948670694709272) (lf 5513169417) (lf 5513169417)) (node (lf 8471211551) (lf 17478939373620) (lf 8471211551) (lf 8471211551)) (node (lf 131823) (lf 6204151675507732) (lf 131823) (lf 131823)) (lf 221567))) (node (node (node (lf 9808654857) (lf 17343529416762) (lf 9808654857) (lf 9808654857)) (node (lf 16241464264844) (lf 6415534129699870) (lf 16241464264844) (lf 16241464264844)) (node (lf 6020685853350202382) (lf 16787447004692) (lf 6020685853350202382) (lf 6020685853350202382)) (node (lf 6849983639570143324) (lf 16790399776810) (lf 6849983639570143324) (lf 6849983639570143324))) (node (node (lf 11422411283) (lf 12530044393488) (lf 11422411283) (lf 11422411283)) (node (lf 7933291059) (lf 12392085874728) (lf 7933291059) (lf 7933291059)) (node (lf 32815701) (lf 6204150064894984) (lf 32815701) (lf 32815701)) (lf 218397)) (node (node (lf 15889) (lf 28476218384) (lf 15889) (lf 15889)) (node (lf 95803) (lf 8951422158153772) (lf 95803) (lf 95803)) (node (lf 12674634408839208) (lf 15961736378380) (lf 12674634408839208) (lf 12674634408839208)) (lf 218453)) (node (node (lf 31317118601) (lf 12389927381016) (lf 31317118601) (lf 31317118601)) (node (lf 34276212407) (lf 17341768331318) (lf 34276212407) (lf 34276212407)) (node (lf 64874163) (lf 9020688169994260) (lf 64874163) (lf 64874163)) (lf 42790928)))) (node (node (node (node (lf 83595) (lf 17480959458328) (lf 83595) (lf 83595)) (node (lf 31590275755) (lf 13214560583704) (lf 31590275755) (lf 31590275755)) (node (lf 17070641) (lf 14594320930880) (lf 17070641) (lf 17070641)) (node (lf 17350255036628) (lf 12254094320676) (lf 17350255036628) (lf 17350255036628))) (node (node (lf 44899979) (lf 17488621141116) (lf 44899979) (lf 44899979)) (node (lf 32124526251) (lf 6768202486936606) (lf 32124526251) (lf 32124526251)) (node (lf 61017) (lf 31730751548) (lf 61017) (lf 61017)) (node (lf 6885977045520137278) (lf 16791473518642) (lf 6885977045520137278) (lf 6885977045520137278))) (node (node (lf 14430743) (lf 17478134029328) (lf 14430743) (lf 14430743)) (node (lf 15717386773) (lf 22580074536) (lf 15717386773) (lf 15717386773)) (node (lf 124647) (lf 6202226456402956) (lf 124647) (lf 124647)) (lf 220461)) (node (node (lf 5263726380768838660) (lf 7469964983286808) (lf 5263726380768838660) (lf 5263726380768838660)) (node (lf 17070651) (lf 7472304398303278) (lf 17070651) (lf 17070651)) (node (lf 121453) (lf 6203738553337870) (lf 121453) (lf 121453)) (lf 203119))) (node (node (node (lf 39129733) (lf 17480961031198) (lf 39129733) (lf 39129733)) (node (lf 14641550885) (lf 17337741777944) (lf 14641550885) (lf 14641550885)) (node (lf 5840189336935760900) (lf 28476218444) (lf 5840189336935760900) (lf 5840189336935760900)) (node (lf 66973367) (lf 11704606938150) (lf 66973367) (lf 66973367))) (node (node (lf 6316368399) (lf 11566088993808) (lf 6316368399) (lf 6316368399)) (node (lf 8386960926004390) (lf 14589757529118) (lf 8386960926004390) (lf 8386960926004390)) (node (lf 23374409) (lf 6694669693491208) (lf 23374409) (lf 23374409)) (node (lf 34560932545) (lf 8601230118017086) (lf 34560932545) (lf 34560932545))) (node (node (lf 40185481) (lf 14592978742288) (lf 40185481) (lf 40185481)) (node (lf 10915272581735446) (lf 6556823253969964) (lf 10915272581735446) (lf 10915272581735446)) (node (lf 26511909) (lf 6274107029604364) (lf 26511909) (lf 26511909)) (lf 201023)) (node (node (lf 5299825134215644166) (lf 8948395816800280) (lf 5299825134215644166) (lf 5299825134215644166)) (node (lf 97855) (lf 13218318680116) (lf 97855) (lf 97855)) (node (lf 66969323) (lf 15962004813838) (lf 66969323) (lf 66969323)) (lf 211325))) (node (node (node (lf 43848327) (lf 26219682868) (lf 43848327) (lf 43848327)) (node (lf 23801976461) (lf 6345027946043422) (lf 23801976461) (lf 23801976461)) (node (lf 20748875) (lf 16246153205772) (lf 20748875) (lf 20748875)) (node (lf 66451179) (lf 6908254392180778) (lf 66451179) (lf 66451179))) (node (node (lf 4464137) (lf 12392068042768) (lf 4464137) (lf 4464137)) (node (lf 10699422554935312) (lf 8948672842192936) (lf 10699422554935312) (lf 10699422554935312)) (node (lf 6237280849675981850) (lf 6203737748031496) (lf 6237280849675981850) (lf 6237280849675981850)) (lf 198921)) (node (node (lf 31245) (lf 25801293840) (lf 31245) (lf 31245)) (node (lf 50687657) (lf 14591636574252) (lf 50687657) (lf 50687657)) (node (lf 64869095) (lf 8315212942824460) (lf 64869095) (lf 64869095)) (lf 216397)) (node (node (lf 14103629321) (lf 11977608944664) (lf 14103629321) (lf 14103629321)) (node (lf 17062196767) (lf 8879268049220662) (lf 17062196767) (lf 17062196767)) (node (lf 131821) (lf 8597101312237588) (lf 131821) (lf 131821)) (lf 26213891088))) (node (node (node (lf 22722974341) (lf 26222827584) (lf 22722974341) (lf 22722974341)) (node (lf 6589011471) (lf 11978426833950) (lf 6589011471) (lf 6589011471)) (node (lf 108227) (lf 14522670142502) (lf 108227) (lf 108227)) (node (lf 34560407277) (lf 8597242509288496) (lf 34560407277) (lf 34560407277))) (node (node (lf 22309397) (lf 23105394704) (lf 22309397) (lf 22309397)) (node (lf 32664022707) (lf 12529524829224) (lf 32664022707) (lf 32664022707)) (node (lf 64093) (lf 6697143594672136) (lf 64093) (lf 64093)) (lf 218399)) (node (node (lf 12817) (lf 28485658640) (lf 12817) (lf 12817)) (node (lf 8471209515) (lf 6556686083450926) (lf 8471209515) (lf 8471209515)) (node (lf 61196969) (lf 17611010111500) (lf 61196969) (lf 61196969)) (lf 214359)) (node (node (lf 44386953) (lf 8949220450527256) (lf 44386953) (lf 44386953)) (node (lf 25684700847) (lf 13219124510778) (lf 25684700847) (lf 25684700847)) (node (lf 16808995443) (lf 11429460593700) (lf 16808995443) (lf 16808995443)) (lf 34142485520))))) (node (node (node (node (node (lf 4650039322884967428) (lf 13425302336536) (lf 4650039322884967428) (lf 4650039322884967428)) (node (lf 61166217) (lf 8878989144779800) (lf 61166217) (lf 61166217)) (node (lf 34275686047) (lf 17342305177658) (lf 34275686047) (lf 34275686047)) (node (lf 16808995381) (lf 6274522567693348) (lf 16808995381) (lf 16808995381))) (node (node (lf 22588494470) (lf 17343530989632) (lf 22588494470) (lf 22588494470)) (node (lf 14911036943) (lf 6767790170073118) (lf 14911036943) (lf 14911036943)) (node (lf 6128983214411523140) (lf 14526160865322) (lf 6128983214411523140) (lf 6128983214411523140)) (node (lf 17626208790764) (lf 16378886649904) (lf 17626208790764) (lf 17626208790764))) (node (node (lf 24333593221) (lf 17477865592848) (lf 24333593221) (lf 24333593221)) (node (lf 8527424342803602) (lf 8949634914874408) (lf 8527424342803602) (lf 8527424342803602)) (node (lf 65119) (lf 15961199507464) (lf 65119) (lf 65119)) (lf 207141)) (node (node (lf 22051) (lf 17488603052048) (lf 22051) (lf 22051)) (node (lf 25684694683) (lf 8949223403317294) (lf 25684694683) (lf 25684694683)) (node (lf 29152843) (lf 8598474628040716) (lf 29152843) (lf 29152843)) (lf 218459))) (node (node (node (lf 3412485) (lf 13424767036446) (lf 3412485) (lf 3412485)) (node (lf 8245948290520738) (lf 8950045084254232) (lf 8245948290520738) (lf 8245948290520738)) (node (lf 67470001) (lf 25801301056) (lf 67470001) (lf 67470001)) (node (lf 17350251358388) (lf 16239836559396) (lf 17350251358388) (lf 17350251358388))) (node (node (lf 11805197) (lf 12389920550928) (lf 11805197) (lf 11805197)) (node (lf 32124526223) (lf 13215364841502) (lf 32124526223) (lf 32124526223)) (node (lf 60951) (lf 34415116348) (lf 60951) (lf 60951)) (node (lf 17626477227198) (lf 16244131530812) (lf 17626477227198) (lf 17626477227198))) (node (node (lf 41759383) (lf 24179140624) (lf 41759383) (lf 41759383)) (node (lf 47539861) (lf 11980294347820) (lf 47539861) (lf 47539861)) (node (lf 124611) (lf 5780426305054732) (lf 124611) (lf 124611)) (lf 214325)) (node (node (lf 24338844293) (lf 6133646028722200) (lf 24338844293) (lf 24338844293)) (node (lf 16021037) (lf 17340694567982) (lf 16021037) (lf 16021037)) (node (lf 62248621) (lf 6203875992292366) (lf 62248621) (lf 62248621)) (lf 207221))) (node (node (node (lf 51714693) (lf 13424770706476) (lf 51714693) (lf 51714693)) (node (lf 6588484109) (lf 17337741799448) (lf 6588484109) (lf 6588484109)) (node (lf 15696546595972) (lf 17488603052152) (lf 15696546595972) (lf 15696546595972)) (node (lf 13238136269760616) (lf 9019316196368422) (lf 13238136269760616) (lf 13238136269760616))) (node (node (lf 23529856651) (lf 12803044293648) (lf 23529856651) (lf 23529856651)) (node (lf 8737021485) (lf 8951420279105566) (lf 8737021485) (lf 8737021485)) (node (lf 31765017) (lf 9016838268655624) (lf 31765017) (lf 31765017)) (lf 67500737)) (node (node (lf 15899) (lf 24983401488) (lf 15899) (lf 15899)) (node (lf 64843443) (lf 12804939609132) (lf 64843443) (lf 64843443)) (node (lf 64346853) (lf 8314800625960972) (lf 64346853) (lf 64346853)) (lf 198981)) (node (node (lf 6415535501558918) (lf 6767239608948760) (lf 6415535501558918) (lf 6415535501558918)) (node (lf 8740695599) (lf 8950048842350644) (lf 8740695599) (lf 8740695599)) (node (lf 34288293551) (lf 8598062579612686) (lf 34288293551) (lf 34288293551)) (lf 221565))) (node (node (node (lf 43855495) (lf 13426116558906) (lf 43855495) (lf 43855495)) (node (lf 31856089765) (lf 11840976345118) (lf 31856089765) (lf 31856089765)) (node (lf 11687544079550476) (lf 17611278558734) (lf 11687544079550476) (lf 11687544079550476)) (node (lf 65922747) (lf 12254899627050) (lf 65922747) (lf 65922747))) (node (node (lf 12853773) (lf 22568521744) (lf 12853773) (lf 12853773)) (node (lf 50684591) (lf 11979769011240) (lf 50684591) (lf 50684591)) (node (lf 108187) (lf 5992768952880136) (lf 108187) (lf 108187)) (lf 205077)) (node (node (lf 5155429569463331854) (lf 31494160) (lf 5155429569463331854) (lf 5155429569463331854)) (node (lf 47534745) (lf 17340426131500) (lf 47534745) (lf 47534745)) (node (lf 62770855) (lf 8315625259687948) (lf 62770855) (lf 62770855)) (lf 215375)) (node (node (lf 23800925861) (lf 8878439388961816) (lf 23800925861) (lf 23800925861)) (node (lf 5730834862954798110) (lf 7472305472045110) (lf 5730834862954798110) (lf 5730834862954798110)) (node (lf 131761) (lf 13488899520532) (lf 131761) (lf 131761)) (lf 25007256592)))) (node (node (node (node (lf 83589) (lf 26212341784) (lf 83589) (lf 83589)) (node (lf 5372024291182269986) (lf 12802243720216) (lf 5372024291182269986) (lf 5372024291182269986)) (node (lf 34275679903) (lf 25789763648) (lf 34275679903) (lf 34275679903)) (node (lf 6705727163172169780) (lf 12116655366180) (lf 6705727163172169780) (lf 6705727163172169780))) (node (node (lf 19667467) (lf 33874049096) (lf 19667467) (lf 19667467)) (node (lf 14914706987) (lf 8949221255833630) (lf 14914706987) (lf 14914706987)) (node (lf 8600134121530564) (lf 16795916888106) (lf 8600134121530564) (lf 8600134121530564)) (node (lf 17626207213788) (lf 8317004481071152) (lf 17626207213788) (lf 17626207213788))) (node (node (lf 12389946041476) (lf 13217510218768) (lf 12389946041476) (lf 12389946041476)) (node (lf 15719492147) (lf 7472303592996904) (lf 15719492147) (lf 15719492147)) (node (lf 6381115388755739682) (lf 8316586795498504) (lf 6381115388755739682) (lf 6381115388755739682)) (lf 202023)) (node (node (lf 87715) (lf 6344065068055576) (lf 87715) (lf 87715)) (node (lf 13081846043802) (lf 12805195461678) (lf 13081846043802) (lf 13081846043802)) (node (lf 62773995) (lf 8390117173024780) (lf 62773995) (lf 62773995)) (lf 207203))) (node (node (node (lf 5511685) (lf 26213914654) (lf 5511685) (lf 5511685)) (node (lf 88621) (lf 17475181252632) (lf 88621) (lf 88621)) (node (lf 102083) (lf 8881056097806400) (lf 102083) (lf 102083)) (node (lf 31780407) (lf 8175853064191012) (lf 31780407) (lf 31780407))) (node (node (lf 23122482308) (lf 20419981328) (lf 23122482308) (lf 23122482308)) (node (lf 25681548943) (lf 13215377424414) (lf 25681548943) (lf 25681548943)) (node (lf 126681) (lf 16799283079276) (lf 126681) (lf 126681)) (node (lf 131713) (lf 16798721298492) (lf 131713) (lf 131713))) (node (node (lf 41758343) (lf 17341499861008) (lf 41758343) (lf 41758343)) (node (lf 64318117) (lf 8878442073316396) (lf 64318117) (lf 64318117)) (node (lf 30724709) (lf 10189288777740) (lf 30724709) (lf 30724709)) (lf 213303)) (node (node (lf 8034429471640226) (lf 6766964731039768) (lf 8034429471640226) (lf 8034429471640226)) (node (lf 16794286645) (lf 6768205439726644) (lf 16794286645) (lf 16794286645)) (node (lf 66443949) (lf 11701385712654) (lf 66443949) (lf 66443949)) (lf 214393))) (node (node (node (lf 6907426824589445) (lf 12805194150958) (lf 6907426824589445) (lf 6907426824589445)) (node (lf 14642600461) (lf 6344753068134430) (lf 14642600461) (lf 14642600461)) (node (lf 9816541705) (lf 14519710525452) (lf 9816541705) (lf 9816541705)) (node (lf 13238136269230168) (lf 16789862905894) (lf 13238136269230168) (lf 13238136269230168))) (node (node (lf 23391442054) (lf 21226863632) (lf 23391442054) (lf 23391442054)) (node (lf 8737021457) (lf 6345029288220712) (lf 8737021457) (lf 8737021457)) (node (lf 48733) (lf 8313288260590600) (lf 48733) (lf 48733)) (lf 199939)) (node (node (lf 41760395) (lf 24995984400) (lf 41760395) (lf 41760395)) (node (lf 64843431) (lf 13217245462572) (lf 64843431) (lf 64843431)) (node (lf 64342693) (lf 11426239368204) (lf 64342693) (lf 64342693)) (lf 211273)) (node (node (lf 8104935922943110) (lf 7470927055968280) (lf 8104935922943110) (lf 8104935922943110)) (node (lf 17062723119) (lf 8881054487193652) (lf 17062723119) (lf 17062723119)) (node (lf 67493609) (lf 6907426805663764) (lf 67493609) (lf 67493609)) (lf 215423))) (node (node (node (lf 5509489161) (lf 26221255738) (lf 5509489161) (lf 5509489161)) (node (lf 8315629705185420) (lf 8878302755313694) (lf 8315629705185420) (lf 8315629705185420)) (node (lf 11758050531118094) (lf 16246155302932) (lf 11758050531118094) (lf 11758050531118094)) (node (lf 17346914877) (lf 15965762910250) (lf 17346914877) (lf 17346914877))) (node (node (lf 13380115) (lf 17477328719888) (lf 13380115) (lf 13380115)) (node (lf 50684585) (lf 6767791512250408) (lf 50684585) (lf 50684585)) (node (lf 17209452237978) (lf 8174200038640648) (lf 17209452237978) (lf 17209452237978)) (lf 220441)) (node (node (lf 25543126158) (lf 31496208) (lf 25543126158) (lf 25543126158)) (node (lf 24474898584) (lf 17477865610284) (lf 24474898584) (lf 24474898584)) (node (lf 119401) (lf 8175025209238540) (lf 119401) (lf 119401)) (lf 212309)) (node (node (lf 31319216807) (lf 6767789364766744) (lf 31319216807) (lf 31319216807)) (node (lf 34276212411) (lf 14592978753590) (lf 34276212411) (lf 34276212411)) (node (lf 64875251) (lf 6909213512072212) (lf 64875251) (lf 64875251)) (lf 26222821392)))) (node (node (node (node (lf 83591) (lf 20432586264) (lf 83591) (lf 83591)) (node (lf 23533541003) (lf 8879264022688792) (lf 23533541003) (lf 23533541003)) (node (lf 98881) (lf 17343110484032) (lf 98881) (lf 98881)) (node (lf 34021427893) (lf 8315628480913444) (lf 34021427893) (lf 34021427893))) (node (node (lf 40704651) (lf 33874049102) (lf 40704651) (lf 40704651)) (node (lf 23802500775) (lf 12528182651934) (lf 23802500775) (lf 23802500775)) (node (lf 8600133718083732) (lf 14526162962482) (lf 8600133718083732) (lf 8600133718083732)) (node (lf 6886012574028577854) (lf 13080607619122) (lf 6886012574028577854) (lf 6886012574028577854))) (node (node (lf 14592727393412) (lf 14591904996368) (lf 14592727393412) (lf 14592727393412)) (node (lf 8201194005) (lf 22568538152) (lf 8201194005) (lf 8201194005)) (node (lf 117443) (lf 9023435338471432) (lf 117443) (lf 117443)) (lf 199979)) (node (node (lf 5262036981152760836) (lf 10878097308696) (lf 5262036981152760836) (lf 5262036981152760836)) (node (lf 17205014647962) (lf 13217512325166) (lf 17205014647962) (lf 17205014647962)) (node (lf 62772907) (lf 10189557213198) (lf 62772907) (lf 62772907)) (lf 209257))) (node (node (node (lf 18098693) (lf 17343522076702) (lf 18098693) (lf 18098693)) (node (lf 14642600491) (lf 17475181254680) (lf 14642600491) (lf 14642600491)) (node (lf 11427678725) (lf 8954173621598272) (lf 11427678725) (lf 11427678725)) (node (lf 66973427) (lf 8390120394250276) (lf 66973427) (lf 66973427))) (node (node (lf 23122482308) (lf 20432564240) (lf 23122482308) (lf 23122482308)) (node (lf 32128196263) (lf 17475986559006) (lf 32128196263) (lf 32128196263)) (node (lf 126615) (lf 5990982246471688) (lf 126615) (lf 126615)) (node (lf 17346916929) (lf 17623895038012) (lf 17346916929) (lf 17346916929))) (node (node (lf 3361483273) (lf 24446528528) (lf 3361483273) (lf 3361483273)) (node (lf 93751) (lf 7471479496140844) (lf 93751) (lf 93751)) (node (lf 28625445) (lf 9017388561344524) (lf 28625445) (lf 28625445)) (lf 215355)) (node (node (lf 85543) (lf 7470652178059288) (lf 85543) (lf 85543)) (node (lf 16017965) (lf 8879267780785204) (lf 16017965) (lf 16017965)) (node (lf 17074804303) (lf 9019312975142926) (lf 17074804303) (lf 17074804303)) (lf 221561))) (node (node (node (lf 10231303) (lf 12806024623156) (lf 10231303) (lf 10231303)) (node (lf 14645746189) (lf 11566097387550) (lf 14645746189) (lf 14645746189)) (node (lf 11546531175368712) (lf 18812270604) (lf 11546531175368712) (lf 11546531175368712)) (node (lf 33355323) (lf 8389845784776742) (lf 33355323) (lf 33355323))) (node (node (lf 2285640201) (lf 17475986537488) (lf 2285640201) (lf 2285640201)) (node (lf 8737018385) (lf 7470929203451944) (lf 8737018385) (lf 8737018385)) (node (lf 42523) (lf 8172963088050184) (lf 42523) (lf 42523)) (lf 207763)) (node (node (lf 16004629) (lf 25789759504) (lf 16004629) (lf 16004629)) (node (lf 50687669) (lf 8950047768608812) (lf 50687669) (lf 50687669)) (node (lf 27577895) (lf 6696731814679564) (lf 27577895) (lf 27577895)) (lf 211277)) (node (node (lf 14103629349) (lf 6345164579691544) (lf 14103629349) (lf 14103629349)) (node (lf 17062196791) (lf 8954172010985524) (lf 17062196791) (lf 17062196791)) (node (lf 67493553) (lf 11702191019028) (lf 67493553) (lf 67493553)) (lf 20410282000))) (node (node (node (lf 4757210232804084740) (lf 17480968371258) (lf 4757210232804084740) (lf 4757210232804084740)) (node (lf 89647) (lf 6556271619103774) (lf 89647) (lf 89647)) (node (lf 43603) (lf 14522669618212) (lf 43603) (lf 43603)) (node (lf 6849983639570135100) (lf 17615036643370) (lf 6849983639570135100) (lf 6849983639570135100))) (node (node (lf 13906453) (lf 12804923349008) (lf 13906453) (lf 13906453)) (node (lf 15449483827) (lf 8878853853308968) (lf 15449483827) (lf 15449483827)) (node (lf 47701) (lf 11700580406280) (lf 47701) (lf 47701)) (lf 220445)) (node (node (lf 33311) (lf 31497232) (lf 33311) (lf 33311)) (node (lf 8471737907) (lf 17340426154028) (lf 8471737907) (lf 8471737907)) (node (lf 12673603213496360) (lf 16236615333900) (lf 12673603213496360) (lf 12673603213496360)) (lf 221525)) (node (node (lf 46486181) (lf 7471476811786264) (lf 46486181) (lf 46486181)) (node (lf 25954180767) (lf 8954172279420982) (lf 25954180767) (lf 25954180767)) (node (lf 65922739) (lf 9023574388038676) (lf 65922739) (lf 65922739)) (lf 31491600)))) (node (node (node (node (lf 99979) (lf 13423693290526) (lf 99979) (lf 99979)) (node (lf 25144678027) (lf 13214561107992) (lf 25144678027) (lf 25144678027)) (node (lf 33849917) (lf 25801300032) (lf 33849917) (lf 33849917)) (node (lf 17350255036596) (lf 8597240898675748) (lf 17350255036596) (lf 17350255036596))) (node (node (lf 53288587) (lf 10878086295568) (lf 53288587) (lf 53288587)) (node (lf 25682075303) (lf 7471889933956126) (lf 25682075303) (lf 25682075303)) (node (lf 45591) (lf 32779576892) (lf 45591) (lf 45591)) (node (lf 34560931567) (lf 8316592432643122) (lf 34560931567) (lf 34560931567))) (node (node (lf 14429715) (lf 12531118139408) (lf 14429715) (lf 14429715)) (node (lf 10844766129644580) (lf 14591109146664) (lf 10844766129644580) (lf 10844766129644580)) (node (lf 118467) (lf 9776971914252) (lf 118467) (lf 118467)) (lf 198961)) (node (node (lf 24338846373) (lf 10878109891608) (lf 24338846373) (lf 24338846373)) (node (lf 16794286651) (lf 13217524908078) (lf 16794286651) (lf 16794286651)) (node (lf 16805829165) (lf 11289068849166) (lf 16805829165) (lf 16805829165)) (lf 205711))) (node (node (node (lf 43324037) (lf 12392097146920) (lf 43324037) (lf 43324037)) (node (lf 8199099917) (lf 17475181255704) (lf 8199099917) (lf 8199099917)) (node (lf 30657317570) (lf 28485658700) (lf 30657317570) (lf 30657317570)) (node (lf 64868023) (lf 12116923801638) (lf 64868023) (lf 64868023))) (node (node (lf 10611335695) (lf 11840967949328) (lf 10611335695) (lf 10611335695)) (node (lf 8385998717799566) (lf 21237898270) (lf 8385998717799566) (lf 8385998717799566)) (node (lf 31765077) (lf 8172413332232200) (lf 31765077) (lf 31765077)) (node (lf 131839) (lf 9023580830489668) (lf 131839) (lf 131839))) (node (node (lf 40184457) (lf 24459111440) (lf 40184457) (lf 40184457)) (node (lf 10915271640894486) (lf 12530061700140) (lf 10915271640894486) (lf 10915271640894486)) (node (lf 62247653) (lf 11288800413708) (lf 62247653) (lf 62247653)) (lf 209815)) (node (node (lf 24607806119) (lf 6133920906631192) (lf 24607806119) (lf 24607806119)) (node (lf 8740697655) (lf 13218319204404) (lf 8740697655) (lf 8740697655)) (node (lf 62772911) (lf 16236883769358) (lf 62772911) (lf 62772911)) (lf 212349))) (node (node (node (lf 52236935) (lf 17341510121524) (lf 52236935) (lf 52236935)) (node (lf 23264578189) (lf 6415396690745374) (lf 23264578189) (lf 23264578189)) (node (lf 31460263050) (lf 16795909023756) (lf 31460263050) (lf 31460263050)) (node (lf 66451131) (lf 8174891796815914) (lf 66451131) (lf 66451131))) (node (node (lf 6581132809) (lf 12529507520528) (lf 6581132809) (lf 6581132809)) (node (lf 10700453750263824) (lf 6415535471877160) (lf 10700453750263824) (lf 10700453750263824)) (node (lf 113363) (lf 11288263542792) (lf 113363) (lf 113363)) (lf 200969)) (node (node (lf 16001549) (lf 17343110479888) (lf 16001549) (lf 16001549)) (node (lf 50687641) (lf 23116943404) (lf 50687641) (lf 50687641)) (node (lf 61198023) (lf 8596687921632268) (lf 61198023) (lf 61198023)) (lf 218445)) (node (node (lf 6587435529) (lf 11977609993240) (lf 6587435529) (lf 6587435529)) (node (lf 8470158879) (lf 8949636793922614) (lf 8470158879) (lf 8470158879)) (node (lf 121521) (lf 9019313780449300) (lf 121521) (lf 121521)) (lf 24172840464))) (node (node (node (lf 11565309168772) (lf 26222828608) (lf 11565309168772) (lf 11565309168772)) (node (lf 14911036971) (lf 8878440194268190) (lf 14911036971) (lf 14911036971)) (node (lf 124627) (lf 14523476500522) (lf 124627) (lf 124627)) (node (lf 34023009005) (lf 13080339183664) (lf 34023009005) (lf 34023009005))) (node (node (lf 11422411269) (lf 23105918992) (lf 11422411269) (lf 11422411269)) (node (lf 6556824359486610) (lf 8878991292263464) (lf 6556824359486610) (lf 6556824359486610)) (node (lf 113365) (lf 8174887233413128) (lf 113365) (lf 113365)) (lf 220447)) (node (node (lf 33305) (lf 17345794844688) (lf 33305) (lf 33305)) (node (lf 5660817894048293914) (lf 6767792317556782) (lf 5660817894048293914) (lf 5660817894048293914)) (node (lf 31333140648) (lf 8316587332369420) (lf 31333140648) (lf 31333140648)) (lf 218455)) (node (node (lf 61166245) (lf 6767926803721240) (lf 61166245) (lf 61166245)) (node (lf 25684700831) (lf 7472306008916026) (lf 25684700831) (lf 25684700831)) (node (lf 16271074869) (lf 6696460157996068) (lf 16271074869) (lf 16271074869)) (lf 13421544225816))))) (node (node (node (node (node (lf 69253) (lf 13216056901656) (lf 69253) (lf 69253)) (node (lf 8174891678910600) (lf 8949357889481752) (lf 8174891678910600) (lf 8174891678910600)) (node (lf 25683648159) (lf 17342305179706) (lf 25683648159) (lf 25683648159)) (node (lf 16271059509) (lf 11704338502692) (lf 16271059509) (lf 16271059509))) (node (node (lf 22588494468) (lf 17480559688768) (lf 22588494468) (lf 22588494468)) (node (lf 8468059687) (lf 7471477617092638) (lf 8468059687) (lf 8468059687)) (node (lf 6128138514200037396) (lf 15971283161130) (lf 6128138514200037396) (lf 6128138514200037396)) (node (lf 17626208790748) (lf 16791205083184) (lf 17626208790748) (lf 17626208790748))) (node (node (lf 28628560517) (lf 12392873352208) (lf 28628560517) (lf 28628560517)) (node (lf 92725) (lf 13216707018792) (lf 92725) (lf 92725)) (node (lf 48671) (lf 16236078462984) (lf 48671) (lf 48671)) (lf 208165)) (node (node (lf 26147) (lf 5921852599843864) (lf 26147) (lf 26147)) (node (lf 33738815147) (lf 6556823522405422) (lf 33738815147) (lf 33738815147)) (node (lf 29152811) (lf 9020687096252428) (lf 29152811) (lf 29152811)) (lf 207763))) (node (node (node (lf 5509637) (lf 13425303909406) (lf 5509637) (lf 5509637)) (node (lf 8245123388097674) (lf 14588952219672) (lf 8245123388097674) (lf 8245123388097674)) (node (lf 34410429616) (lf 17343110487104) (lf 34410429616) (lf 34410429616)) (node (lf 126583) (lf 16789594470436) (lf 126583) (lf 126583))) (node (node (lf 20193805) (lf 12527360028688) (lf 20193805) (lf 20193805)) (node (lf 25681548967) (lf 13215365890078) (lf 25681548967) (lf 25681548967)) (node (lf 6165082517612825622) (lf 17620555857982) (lf 6165082517612825622) (lf 6165082517612825622)) (node (lf 17626477223102) (lf 16793889441852) (lf 17626477223102) (lf 17626477223102))) (node (node (lf 40185479) (lf 24179664912) (lf 40185479) (lf 40185479)) (node (lf 64318131) (lf 11980294872108) (lf 64318131) (lf 64318131)) (node (lf 124579) (lf 5850795049756684) (lf 124579) (lf 124579)) (lf 219445)) (node (node (lf 30783396517) (lf 6344752262828056) (lf 30783396517) (lf 30783396517)) (node (lf 16793237037) (lf 6556824327711796) (lf 16793237037) (lf 16793237037)) (node (lf 34019333805) (lf 11426507803662) (lf 34019333805) (lf 34019333805)) (lf 203659))) (node (node (node (lf 43330181) (lf 13426112888876) (lf 43330181) (lf 43330181)) (node (lf 14642600485) (lf 17475181277208) (lf 14642600485) (lf 14642600485)) (node (lf 20746823) (lf 14522662278152) (lf 20746823) (lf 20746823)) (node (lf 13238136269760600) (lf 8597241167111206) (lf 13238136269760600) (lf 13238136269760600))) (node (node (lf 23529856647) (lf 13215362726928) (lf 23529856647) (lf 23529856647)) (node (lf 6589012497) (lf 17338547105822) (lf 6589012497) (lf 6589012497)) (node (lf 111317) (lf 6202225919532040) (lf 111317) (lf 111317)) (lf 67500737)) (node (node (lf 30235) (lf 24984450064) (lf 30235) (lf 30235)) (node (lf 50163367) (lf 8879266707043372) (lf 50163367) (lf 50163367)) (node (lf 62245573) (lf 8385169370662924) (lf 62245573) (lf 62245573)) (lf 200005)) (node (node (lf 8104935923207842) (lf 11840169990168) (lf 8104935923207842) (lf 8104935923207842)) (node (lf 8740695583) (lf 17341499871284) (lf 8740695583) (lf 8740695583)) (node (lf 34288291503) (lf 9023985899595790) (lf 34288291503) (lf 34288291503)) (lf 210303))) (node (node (node (lf 52252295) (lf 25007263802) (lf 52252295) (lf 52252295)) (node (lf 31855037069) (lf 11840976869406) (lf 31855037069) (lf 31855037069)) (node (lf 11688645605233676) (lf 14522665423892) (lf 11688645605233676) (lf 11688645605233676)) (node (lf 65918651) (lf 8315766725174314) (lf 65918651) (lf 65918651))) (node (node (lf 12853769) (lf 14591099686928) (lf 12853769) (lf 12853769)) (node (lf 25950509737) (lf 8948810281147432) (lf 25950509737) (lf 25950509737)) (node (lf 128715) (lf 6203875186985992) (lf 128715) (lf 128715)) (lf 206101)) (node (node (lf 21381065870) (lf 33855410192) (lf 21381065870) (lf 21381065870)) (node (lf 50680473) (lf 17477865609260) (lf 50680473) (lf 50680473)) (node (lf 64868007) (lf 8597100238495756) (lf 64868007) (lf 64868007)) (lf 216399)) (node (node (lf 44388005) (lf 8948808133663768) (lf 44388005) (lf 44388005)) (node (lf 25954186935) (lf 13218598649910) (lf 25954186935) (lf 25954186935)) (node (lf 17624191848624) (lf 16237689075732) (lf 17624191848624) (lf 17624191848624)) (lf 26221245456)))) (node (node (node (node (lf 99973) (lf 26212342808) (lf 99973) (lf 99973)) (node (lf 5372023466279846922) (lf 12802244244504) (lf 5372023466279846922) (lf 5372023466279846922)) (node (lf 8950050334534830) (lf 25790287936) (lf 8950050334534830) (lf 8950050334534830)) (node (lf 34021435093) (lf 6697147352768548) (lf 34021435093) (lf 34021435093))) (node (node (lf 11279883) (lf 28505319500) (lf 11279883) (lf 11279883)) (node (lf 14910510607) (lf 6556821374921758) (lf 14910510607) (lf 14910510607)) (node (lf 7755433910044820) (lf 17620550615082) (lf 7755433910044820) (lf 7755433910044820)) (node (lf 130687) (lf 9020691928090672) (lf 130687) (lf 130687))) (node (node (lf 14588969297028) (lf 23372782608) (lf 14588969297028) (lf 14588969297028)) (node (lf 7126927893) (lf 13216719601704) (lf 7126927893) (lf 7126927893)) (node (lf 118501) (lf 8319473013542920) (lf 118501) (lf 118501)) (lf 207143)) (node (node (lf 91811) (lf 6414433812757528) (lf 91811) (lf 91811)) (node (lf 17205419664554) (lf 12805196510254) (lf 17205419664554) (lf 17205419664554)) (node (lf 62248619) (lf 8601223407130636) (lf 62248619) (lf 62248619)) (lf 209251))) (node (node (node (lf 9705989) (lf 26213915678) (lf 9705989) (lf 9705989)) (node (lf 6588487205) (lf 14588952221720) (lf 6588487205) (lf 6588487205)) (node (lf 104131) (lf 8951424842508352) (lf 104131) (lf 104131)) (node (lf 31254071) (lf 8316590553594916) (lf 31254071) (lf 31254071))) (node (node (lf 37033092) (lf 20421029904) (lf 37033092) (lf 37033092)) (node (lf 32128196267) (lf 8879677144858654) (lf 32128196267) (lf 32128196267)) (node (lf 111255) (lf 5005819820644360) (lf 111255) (lf 111255)) (node (lf 17347443321) (lf 17623358165052) (lf 17347443321) (lf 17347443321))) (node (node (lf 48053911) (lf 17478939338768) (lf 48053911) (lf 48053911)) (node (lf 64318101) (lf 6556685815015468) (lf 64318101) (lf 64318101)) (node (lf 27576901) (lf 6906326220285964) (lf 27576901) (lf 27576901)) (lf 214327)) (node (node (lf 8033879178167428) (lf 11565292081176) (lf 8033879178167428) (lf 8033879178167428)) (node (lf 17070637) (lf 12806000768052) (lf 17070637) (lf 17070637)) (node (lf 34019330733) (lf 12113702576142) (lf 34019330733) (lf 34019330733)) (lf 215971))) (node (node (node (lf 69127) (lf 26218109998) (lf 69127) (lf 69127)) (node (lf 8199096845) (lf 6415121812836382) (lf 8199096845) (lf 8199096845)) (node (lf 14112034313) (lf 14521858017292) (lf 14112034313) (lf 14112034313)) (node (lf 128635) (lf 17614499772454) (lf 128635) (lf 128635))) (node (node (lf 23395376778) (lf 14589757504528) (lf 23395376778) (lf 23395376778)) (node (lf 8737020457) (lf 6415398032922664) (lf 8737020457) (lf 8737020457)) (node (lf 63069) (lf 8594763239398408) (lf 63069) (lf 63069)) (lf 201987)) (node (node (lf 49102491) (lf 17342305170448) (lf 49102491) (lf 49102491)) (node (lf 25683644055) (lf 7472304129867820) (lf 25683644055) (lf 25683644055)) (node (lf 60132005) (lf 6204150601765900) (lf 60132005) (lf 60132005)) (lf 213321)) (node (node (lf 86569) (lf 11840182573080) (lf 86569) (lf 86569)) (node (lf 17062723103) (lf 8951423231895604) (lf 17062723103) (lf 17062723103)) (node (lf 122601) (lf 8596276678510612) (lf 122601) (lf 122601)) (lf 217471))) (node (node (node (lf 9804456457) (lf 14594750326842) (lf 9804456457) (lf 9804456457)) (node (lf 16241464267916) (lf 8948671500015646) (lf 16241464267916) (lf 16241464267916)) (node (lf 11759152057324558) (lf 16787446998548) (lf 11759152057324558) (lf 11759152057324558)) (node (lf 17346910781) (lf 16240641865770) (lf 17346910781) (lf 17346910781))) (node (node (lf 47000211) (lf 11980286482448) (lf 47000211) (lf 47000211)) (node (lf 13217941772456) (lf 12392073291816) (lf 13217941772456) (lf 13217941772456)) (node (lf 113245) (lf 8385306272746504) (lf 113245) (lf 113245)) (lf 212253)) (node (node (lf 13078081645710) (lf 33855412240) (lf 13078081645710) (lf 13078081645710)) (node (lf 25817600152) (lf 14591646017580) (lf 25817600152) (lf 25817600152)) (node (lf 16267923017) (lf 13075507345420) (lf 16267923017) (lf 16267923017)) (lf 214357)) (node (node (lf 44387977) (lf 12389925808152) (lf 44387977) (lf 44387977)) (node (lf 25954184879) (lf 17341768308790) (lf 25954184879) (lf 25954184879)) (node (lf 65923827) (lf 8598063384919060) (lf 65923827) (lf 65923827)) (lf 51154960)))) (node (node (node (node (lf 99975) (lf 26212364312) (lf 99975) (lf 99975)) (node (lf 31587130027) (lf 8949632767390744) (lf 31587130027) (lf 31587130027)) (node (lf 8740698673) (lf 17480549961792) (lf 8740698673) (lf 8740698673)) (node (lf 34021419701) (lf 8597103459721252) (lf 34021419701) (lf 34021419701))) (node (node (lf 44898955) (lf 34142485582) (lf 44898955) (lf 44898955)) (node (lf 25682075307) (lf 8878989950086174) (lf 25682075307) (lf 25682075307)) (node (lf 45651) (lf 28371355708) (lf 45651) (lf 45651)) (node (lf 6886012574026480702) (lf 16241715607602) (lf 6886012574026480702) (lf 6886012574026480702))) (node (node (lf 14592728181380) (lf 23385365520) (lf 14592728181380) (lf 14592728181380)) (node (lf 15719492133) (lf 14591099703336) (lf 15719492133) (lf 15719492133)) (node (lf 117411) (lf 9023985094289416) (lf 117411) (lf 117411)) (lf 203051)) (node (node (lf 5263726381306497570) (lf 10878098357272) (lf 5263726381306497570) (lf 5263726381306497570)) (node (lf 8809174868251802) (lf 13217513373742) (lf 8809174868251802) (lf 8809174868251802)) (node (lf 65918635) (lf 8595176361568270) (lf 65918635) (lf 65918635)) (lf 199021))) (node (node (node (lf 18106885) (lf 17475986540062) (lf 18106885) (lf 18106885)) (node (lf 8199099941) (lf 14588952222744) (lf 8199099941) (lf 8199099941)) (node (lf 5840188786643076100) (lf 28476217416) (lf 5840188786643076100) (lf 5840188786643076100)) (node (lf 64874167) (lf 8601226628356132) (lf 64874167) (lf 64874167))) (node (node (lf 45161092) (lf 17337741750288) (lf 45161092) (lf 45161092)) (node (lf 32123997839) (lf 14589757528094) (lf 32123997839) (lf 32123997839)) (node (lf 16934037458070) (lf 6202088480577544) (lf 16934037458070) (lf 16934037458070)) (node (lf 67501821) (lf 17624163474492) (lf 67501821) (lf 67501821))) (node (node (lf 6564361) (lf 24447577104) (lf 6564361) (lf 6564361)) (node (lf 10911423350197270) (lf 12392622745644) (lf 10911423350197270) (lf 10911423350197270)) (node (lf 30722629) (lf 5992632050796556) (lf 30722629) (lf 30722629)) (lf 219451)) (node (node (lf 7394316839) (lf 11565304664088) (lf 7394316839) (lf 7394316839)) (node (lf 32799285) (lf 8949636525487156) (lf 32799285) (lf 32799285)) (node (lf 17074789935) (lf 12251141530638) (lf 17074789935) (lf 17074789935)) (lf 199555))) (node (node (node (lf 37556871) (lf 13218341486644) (lf 37556871) (lf 37556871)) (node (lf 5408123594653062156) (lf 11566109970462) (lf 5408123594653062156) (lf 5408123594653062156)) (node (lf 11547632701049864) (lf 28356671500) (lf 11547632701049864) (lf 11547632701049864)) (node (lf 66976507) (lf 9023989120821286) (lf 66976507) (lf 66976507))) (node (node (lf 4464141) (lf 11842310131728) (lf 4464141) (lf 4464141)) (node (lf 5478632320136138768) (lf 11842330056744) (lf 5478632320136138768) (lf 5478632320136138768)) (node (lf 38427) (lf 9017388024473608) (lf 38427) (lf 38427)) (lf 209815)) (node (node (lf 10765) (lf 25790283792) (lf 10765) (lf 10765)) (node (lf 48065193) (lf 23105409068) (lf 48065193) (lf 48065193)) (node (lf 29150759) (lf 6907838048785420) (lf 29150759) (lf 29150759)) (lf 212301)) (node (node (lf 6587436553) (lf 6556270813797400) (lf 6587436553) (lf 6587436553)) (node (lf 8471207455) (lf 6768205708162102) (lf 8471207455) (lf 8471207455)) (node (lf 122545) (lf 12114507882516) (lf 122545) (lf 122545)) (lf 20418670608))) (node (node (node (lf 4758337232222555140) (lf 26222825536) (lf 4758337232222555140) (lf 4758337232222555140)) (node (lf 6589011495) (lf 6767377853209630) (lf 6589011495) (lf 6589011495)) (node (lf 58963) (lf 14523474927652) (lf 58963) (lf 58963)) (node (lf 6849983639568037948) (lf 8316591358901290) (lf 6849983639568037948) (lf 6849983639568037948))) (node (node (lf 22295061) (lf 13217241782288) (lf 22295061) (lf 22295061)) (node (lf 25146780339) (lf 8949222598010920) (lf 25146780339) (lf 25146780339)) (node (lf 32815693) (lf 6696731277808648) (lf 32815693) (lf 32815693)) (lf 215327)) (node (node (lf 8139281) (lf 33855413264) (lf 8139281) (lf 8139281)) (node (lf 8471737899) (lf 17477865631788) (lf 8471737899) (lf 8471737899)) (node (lf 6489412817325690920) (lf 16374054811660) (lf 6489412817325690920) (lf 6489412817325690920)) (lf 210263)) (node (node (lf 23800924809) (lf 12389938391064) (lf 23800924809) (lf 23800924809)) (node (lf 34276212399) (lf 13219122937914) (lf 34276212399) (lf 34276212399)) (node (lf 8813030826419378) (lf 9023986704902164) (lf 8813030826419378) (lf 8813030826419378)) (lf 51179536)))) (node (node (node (node (lf 83603) (lf 12391424747550) (lf 83603) (lf 83603)) (node (lf 31590276779) (lf 7472301445513240) (lf 31590276779) (lf 31590276779)) (node (lf 11267803901884464) (lf 17343110486080) (lf 11267803901884464) (lf 11267803901884464)) (node (lf 17350255028404) (lf 13078728570916) (lf 17350255028404) (lf 17350255028404))) (node (node (lf 44906123) (lf 11565283684368) (lf 44906123) (lf 44906123)) (node (lf 23802498703) (lf 12803060560926) (lf 23802498703) (lf 23802498703)) (node (lf 42567) (lf 32804497468) (lf 42567) (lf 42567)) (node (lf 34560931519) (lf 13494536666172) (lf 34560931519) (lf 34560931519))) (node (node (lf 14433815) (lf 12805997094928) (lf 14433815) (lf 14433815)) (node (lf 10844766129644564) (lf 17339889283112) (lf 10844766129644564) (lf 10844766129644564)) (node (lf 118435) (lf 6905913903422476) (lf 118435) (lf 118435)) (lf 201009)) (node (node (lf 23264053893) (lf 8877339877325848) (lf 23264053893) (lf 23264053893)) (node (lf 8202775085) (lf 8879679292342318) (lf 8202775085) (lf 8202775085)) (node (lf 12815647313020972) (lf 6696319766251534) (lf 12815647313020972) (lf 12815647313020972)) (lf 209263))) (node (node (node (lf 51712645) (lf 13216730873896) (lf 51712645) (lf 51712645)) (node (lf 14645746219) (lf 14588961663000) (lf 14645746219) (lf 14645746219)) (node (lf 28505900164) (lf 17345794844748) (lf 28505900164) (lf 28505900164)) (node (lf 17487962426550) (lf 6697147621204006) (lf 17487962426550) (lf 17487962426550))) (node (node (lf 10615529999) (lf 11978407427088) (lf 10615529999) (lf 10615529999)) (node (lf 8386960926004366) (lf 17338547084318) (lf 8386960926004366) (lf 8386960926004366)) (node (lf 23374361) (lf 8313150821636104) (lf 23374361) (lf 23374361)) (node (lf 67501761) (lf 9023993147353156) (lf 67501761) (lf 67501761))) (node (node (lf 56963721) (lf 17341768297488) (lf 56963721) (lf 56963721)) (node (lf 10915272581729302) (lf 8878991829134380) (lf 10915272581729302) (lf 10915272581729302)) (node (lf 64344805) (lf 6696319497816076) (lf 64344805) (lf 64344805)) (lf 215361)) (node (node (lf 31050257063) (lf 6345027140737048) (lf 31050257063) (lf 31050257063)) (node (lf 8740697647) (lf 7472305203609652) (lf 8740697647) (lf 8740697647)) (node (lf 66969319) (lf 16374323247118) (lf 66969319) (lf 66969319)) (lf 213919))) (node (node (node (lf 39657095) (lf 26220206134) (lf 39657095) (lf 39657095)) (node (lf 31855040165) (lf 6556134180149278) (lf 31855040165) (lf 31855040165)) (node (lf 14649955909) (lf 14522663851022) (lf 14649955909) (lf 14649955909)) (node (lf 66975475) (lf 8315629286219818) (lf 66975475) (lf 66975475))) (node (node (lf 12853775) (lf 12804386476048) (lf 12853775) (lf 12853775)) (node (lf 25950510765) (lf 6556272961281064) (lf 25950510765) (lf 25950510765)) (node (lf 128733) (lf 6696318960945160) (lf 128733) (lf 128733)) (lf 206089)) (node (node (lf 9998691924977676) (lf 17480549957648) (lf 9998691924977676) (lf 9998691924977676)) (node (lf 48059033) (lf 17340426129452) (lf 48059033) (lf 48059033)) (node (lf 61197991) (lf 12113434140684) (lf 61197991) (lf 61197991)) (lf 221517)) (node (node (lf 14105727525) (lf 11977610517528) (lf 14105727525) (lf 14105727525)) (node (lf 17062194735) (lf 13218586066998) (lf 17062194735) (lf 17062194735)) (node (lf 131817) (lf 12251946837012) (lf 131817) (lf 131817)) (lf 24201947152))) (node (node (node (lf 20437077124) (lf 14594751899712) (lf 20437077124) (lf 20437077124)) (node (lf 8468586023) (lf 8948808938970142) (lf 8468586023) (lf 8468586023)) (node (lf 108179) (lf 14523744937002) (lf 108179) (lf 108179)) (node (lf 34560404205) (lf 13492657616944) (lf 34560404205) (lf 34560404205))) (node (node (lf 4974933052512019460) (lf 14591636559888) (lf 4974933052512019460) (lf 4974933052512019460)) (node (lf 8527424343074466) (lf 8949360036965416) (lf 8527424343074466) (lf 8527424343074466)) (node (lf 129757) (lf 9019312169836552) (lf 129757) (lf 129757)) (lf 198949)) (node (node (lf 33297) (lf 17483234322448) (lf 33297) (lf 33297)) (node (lf 5660817894048289818) (lf 7471479764576302) (lf 5660817894048289818) (lf 5660817894048289818)) (node (lf 29153899) (lf 8598062311177228) (lf 29153899) (lf 29153899)) (lf 210267)) (node (node (lf 31317117577) (lf 12527365811224) (lf 31317117577) (lf 31317117577)) (node (lf 34275686071) (lf 13219135520826) (lf 34275686071) (lf 34275686071)) (node (lf 15733664309) (lf 8174203796737060) (lf 15733664309) (lf 15733664309)) (lf 11841667356696))))))
set_option maxRecDepth 524288 in
private def part0 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3b6cf563df8eda3de959d37bd08e28589fa5a7969605991ee5a48c06219814e6c38dee6c94e7f39f883d7b5c3127b55fa70be93a57e8c80e0b65def2608ae23254ec377b8ec17e7ccb632c8a513a8cf5e3a85f8f2d49f8d7e1df867e79edd37ace8637a5f9f2659f9b0bf82fa4505f9703991f17e4c2fa4e75f8f2d18a517d4ccae2069f513e3cc963d48f922828f8e34a5e4332a8a0a1ea8c6234a4e677908e657e2ccaa1ea9ef57e1df5e4e2d38a0bd91ed7e0cd727dc5f7f3168c957dec8162b95f777da8e99243c8ea2435f7327f9f6d371df6a3714da70028f0e3694ee73c48ee57dbc99628559df0318199671da2267183aa6775f6b3e48ec17d9c07603e5f6303680e24e35e7b0c69e797d2c7be7d25f5f27f89967b65f5b23a897a07d8c0e27a89117d5cae226080e222bc88e22b5f5335b9f4f2e18d4d71fc80a78c59f767d9c7e0e99c1d7d2c36e19f492323c89217d1cc8e7ccdf323de5f4326289f623a81ee30189127cfd3463235f1723a81ee7c55f3b0979f370a782dd78ac7ce3609e297cccf7e3d55f2f3798f123e15f2b3298c0a7c9c74633a5f2335d95997c7c9be27087217c6c8ea7c5cc062445eef1ff9e29569c9c27a0534776c8f5546bd34646b9eee1ae95a57c4cc567925f0f19d9f0b1be8e5b3969f073df8e6579bcca279b5f0301c8161395cf923954b8b2e29d9d7bfde763d45ef32238eef3e48eee2535d9f31a8c722944e833a18e8156dcf9e3b3cf423b3559b32b8d49525cc2e2808d0d46bd59a46b949556ccc0a32355af3169d9d56ac7da21351af0b991ad567c9f623a8c0633a82b2244559b56689964d1d3460bd91ad566d59e7bc959a56d87f23608a1626f89c235295a325a82d1566d5ae3168a0a7be95b232889f635791ae0bd93460929ece56887aa1d48d2a3e38f963e48f7e3dd8e6633a9ef62fc8c0656a95997becd8e7b85ef7179871d7bcd5a67bbc2fe46b5eeb2029da57b9cd727b8c9fe28555ab56a88f227e892308489217b7c9fe7b6cd862855ed72a183597b4c96a7b3c7d67695e0323c9e0137ece8637e5ecb2758d0d7b1c676397cf5e3975ec327f9ebf32e8d0d7aec7f235289d60b45eb73308cbe2945eb323e8cbe2fb5d0b1479d097abccc62028d557aac8f2248491b23c89197a9c1de17e5ea3206810f2e18d51042c10a003810d7a7c9fe3435e9b26d88da3c08f7e3b14b8f2e28b8e2945e9717b87197a4cca61ce8ce97a3c5e674a5e8b2dd8b7e2945e871f89e8309782d179fde423b65e7b2c7844d79dcf923e35e3b1d99e3979cca0a318879234a5e6f2828c621f08d2979acc621e49e49799cf7e3de5e633e09e522444edf3b78cea3d78f81797c5e618f5e5b22c9e573b68e9f3df8e9d794cf5e3b75e4f1fe825e7695e4b2828ca23589e3a34a9e473de9e433df8f9578fceda3df8dd52accab23514df73c48df5377cf7e3775e3b3589e373288ce978cc24a7695e2f0a682d10ccc06e0cc4e1303b8ad33848f6e36d4acf2b48ace25b5e2b3318ae731d8d49296ca5a3208ae5789c08205a5e231978c39787c42e2945e1b04b8159785c9d60b744c32c7812e130845105bc13e2764167059801205b5dd32b28b2a7748399784ca9630e5e0f2c3851e047841d0f6c53e2af83da7795e0b0bd91d1781c11e144841d780c9fa2485dff04d85321135dfb7778dfd77dcd222dc432f0c08a7218b832d16cce023dc8e3e16c4b4b2d28a513c8cf4e3c85df30a982a20115def3e48f51672ce2e36899c9365cd960024f4b15480c21138a320e64d9b3668009376c82a1b545bb77585b936ccdb23764dab36a8f49342cd0a26f8d1977ac0c625b488b2158889033c0ce25b4b432c1830a04588c22d05de70308391778c38a0e3802228c84553ccca9a0c4865a0d64b432d0841d36bcdae3cc5ddf3db8e11386c3120258a9e0d84da33688e193c7ca1a36b8f1d2b1c85a0318ac62245ddb16c9dd73848f6e38e4e2b3dc8e290f2c3ca0c4852a776835e2878a227755ddb00380120e48a321134dcf21580962a78881221c8560258a9e2214dab36a8dcd389cf6e3895dd70e49dd3008844d67bc3120258a9e0d759d70218159381cf4e3814f2f2cc81421144b432d08e263db8f2d672c30a02a85120dd4def2a58879068c94e37b8f5e3bd419f0678022068450f49592f6304930113fc0a62aa837513cc4f267299e613f99ed13cc50e67584f2673450f14384ee67d5dcf04d8b1e1154e7f3d68f5e39f5dcb23c89222478bf22188c9a22c8f633d88ea73d08ea5771c8f2263896d770c3b20e899c176fcb2e1135dbb3338cca2945db70a680452c9c4ea05d9db52c8cb262c889d976dd31605f933176ccf7e3b64de33b78f5e37848cb22d88c976bccc63535dab2ca84551c7c28e1d086f91c6c71e27587192d7c56e0e64b4f2d38b5e2945da70a782d1768c77a767c5e619d5d9b179873218f5d972628c8d266c8ea24c899a2445d9304a81322765d8f0778601762c3020cc5d87020815d) (ReplayFast.packedGroup 6 0x8229815823df467ca608b79087aa08d85e67b1cc627b18f99821d47e3579485820c23681fc5e61ea8c6281edf8a396867581dce2a38f60730bd925581bcc2a3425e4732887b63e49e4634a606b2d98bcd08bcde639b422308b801608860673018c8d808c01203f5fc725d9fc53c5c1363c55ffb29e8d09772cca27725f277fe88e17b6ccaa1ec8d29747c12e1135bbb21789d95aac7da5a9cb8676b56a32258c915a7c96a0b7569b7ad8d455a5c0860d956933299f254e2ccc61c8443f10f87253a5ce9638351ef74789066ee4c4b4e289963128d5a2859ee227e96a65a7969647b96925a6814e25d8866808a05d598ca8e22054c33168c913d8cf623244c4b530938a2658c4a27e9ed9530d38a31294c25a589f2084966226589fa28596a61db8d7a2f296a25a4969a5aa91ee0598c0a22d888e328814e33a9abe3dd81be7da88d9530d38a31289fa265891e7aa8a962208f4a0a0824a53082e647b4def224896d312d38a265969e3129ee25a98dee5988c121dba06330f9d717f0c1f66f54c4b5a78c4a5a8938a2659ee65aa8c5625e8dee5988c0e7cf9f59312d6a65a78dee5988c4a25e96a1312ddca3288c49234c90a7f088d1817c9e22329fc2242605b2428c874d18c85815cefa3aa60533298ef937bd38a1b28ded813cc3e812cc12811c1f6810c76e6f4603f2a5887980ec6fa39c8f8980dc14e6c960332d488812d1cb522d1602f22d8ef980ac08a21f4f5b2238f59809c18a06380452d7c0c22d75f7f2b89f7d808cc065a85e073189e057c5cd727c5601f20582d1796c8662789e5a243601b7cf8911805c08a2205feb7fa8f9d804c8d656d8d252c0cb02286600f2cd8bcd802cc762058d55801c80a7ff600303f80260865fff3318d497fecece37c5ff72528c8d7fccf967998f917fbc98a4235feb3b388dd7f9cca23158d257f8c7162765fdf00c82197f6ca3630d48b322c9e5779589092c8cb2222e5fd722388d97f4c07e21f416b04981697f3cca23395fcb56d88d57f1c86624388c67f0ceb63b8568727888665a1890d7efcefe3e85f4b2639ee578ecc56781cca234a5df70b3829e2075de32a58881312cd7a5aa4c3f3128a2630f5dd322d88d9770ca627624da72b28399286cda62864f7335c8f712a0ca822204f9327d8ca61d48ce93dfc0962a783653dccc765664f6f32b8d453d7dfaa3514f5b22d88d53d3c0922204f4b01d807e2474f4702e896d3d0cc627d24f3f2a99df52d0c4822d04f3b35d95a90ccca760cc4f2b27d9e393c6c31a7784f170c68f493c4c3067814f0f0c69dd13a1c3ae77044ff0ed84fd2d7c3162d743770c183750dcc3060dc441f0c2841d106c30a10644230c2842121bc85221b4873214887121dc85221d491723a8915236ca06236491323a8911242c8ea2424d2b2828d290b2ca0e0b24d2f2828d2d349ca0a3494d372828d35239ca0623948e328188e1235ca0623548df28188dd0cdc3020cd432b0c0832938dce8638d4e733a18e71394ce863944eff3c48efd3bccf123bc4de73c48de5002cf4e0024f033dc8f01366cf723664e8f3dc8e8d380cf723804eb73d08eb5253cf5e2534f0b3d78f59392cf5e3924ef73df8ef53abcf7e3ab4bd73e48bd53becf923be4e633e48e6139ece7a3cf4f0739e8f293a5ce7a3a54dbf3c38dbd372cf3a3724d973db8d952f5cf462f54a1b3c68a193c0cf1628649b73c189b53bfcf0a26d4efb3bf89b53bdcf0226d494f3bd894d3bccefa2534d9f3bc894d002cd9e0025fbb00c86057cec24a0b44d332828d31765cc5a7655ea70c79ea5783c30a7835dff0c69dfd779c3167795dcf0c69dcd76fc31a76f5dab0c69da90d9c3120d943630c4836121ec85621e4bef23e8bed0d6c3120d6435f0c4835d0d5c3120d543970c583950e6c3160e644470c684450e4c3160e4438f0c5838d0e2c3160e2492b23c8929247c8f2247492723c892522ec85e22e487f215887d220c85622048932168891115c31a115444b0c68449114c31a114444f0c6844d181c31e181460b0c78609180c31e18045fb0c785f917fc31e17f5d8f0c79d8d1fec7fa7ce5eb331a9eb1130c31a13043db0c583d93cbc31a3cb43cb12c83c97edc2460a05fb30a788020b55faf7bf8c8d2accc722ac5fab3098c1e7a25f1732b9f792d1cb467674d1b2d48c2a3465dcb3049dc93aecf863c48eb9772c8ea27d876e7725e633b98f853a7c88e23288aa3a78ead772ccea07d9e615a1de562294def37b9389567d3463244e9b26289f67c54def2658dee5a89f865a989f646b8d7a28589fa5a7969623a959e5a1828e32991ee5a6969228188b67d589b63a68f923bf559f37b91ee0b99c7e5304edb3168c8d37bd38a5a896aa3159f865a98d5e32891ae37b8972264969e5a48c062b88eda3214def7e196a65a896aa37b91ad423cc563578ca227d876e3029f4633a4def3578dee3de969e27e8bbe47b96960599692038814e2608ae2772827a65e4f7b3158d5e328897a3018c8e)) (q (ReplayFast.packedGroup 6 0x4c18c6236742431ad86c21b3a0ba079824204641231ad86c21b3a0ba079811a04882430bd92f5048c6b61b086ce82e81e6046a07230486b61b081e61b3a0ba04681220bd9301048c12208ec2f649e41232fca07227f8df604882f64c1412327f9ebe04887aa08e412308d812208ec2f64a6412331885e681e411b51f93ee046812208e8bf23049ec2522423b08e9efa2579ece4ce82e645a423b4fb947e07d8c3e8109489048d3ee51f81f63638c3e5228c12810411b4fb81f650194260468d5a3608d8e822948e304a09d046d42617987420a381f627a88ea409902a0488bf23048bfe305948a27f9efa25c945237d948e2828c627e28caa1ea8e7239a8e6e3bf8fa63ba8e5e3798d36243867219d82be2ab8b0a21a823a090811a286412350985e61d081f627a863e3918e4e3988ee67e2891252389723179efa04848d73518b9634442c70b99151079caba1ad86ce23582c607981f627a897a3039f5a3ba8dea3948eb60a387420af863e17993fe053914d3add416506915250785cf219814e81741e750094220a381e62fc975627f8d8e37d8eb652141e70a3940217394823639efa2568f3a5218cae7c88c5e35187ee4cd8b660794f3b0a38eb72828caa7e28e6a39b8e5e825945e51b894227ca101173c7420a38ca607e93361738f963a994868219e41173df067999f8a3e494863568c5d07ec5e61e99f0a07e42c72358aba1b382c617393367b3895e7be94823a99486637908d173c6b61b388d62ae8c0e27a81f63ad897a0b1a0ba17389fe7be8cba3449ebe2578b362a29ece4ca932e21e94c1173c1f630386ce82e86c230f9bd21db876a4cf93a21f585ce2134eb725e8d5a360a0c680642c70a282c22358aba82e86ce1b086b61768d9256b98de5678eb63ce87da76b8c3e2d98b8606781e607d9b2e0b19bdd079d402513946e4f0823e22387ba07958df25e8982513559f36495ae423959d56bcbf27b09755567cd923d989fe32e8d122cd8b5221e959e0b99165567c1f656794c20b99159567c2e645754c321988d20ad9bc93d9c2e645b4eb78318a0e5039486516823e23a897a7d68ed63bb888e51e4ea73608c5d37dccae3434c5f3178a16374c95a2579eb9317c9c226f87f25688eb5235c98a2aea0ba1b086b61768d9207a8dd23039f5a3b58e562358c5a08d82e20bd8ea67b88a1630f89be6398c5e2268df64b3896a42392d23adc7f23524ea77d682f60b882363168ed63988c0e07a8d92262895a2578c5e7ae9ece396889a4b49f8a4a24e5b2828a064bc4c5f2629192317919937dcd927b3884e1dd95ae6f4876e60248d77d68ee23ad8ea63b59f6a26289ea36482f649a926e49c886622388b622988c62358ada5674dd31ad8dd20bd9275374caba36485da82e86c21ad9e5e3968c3e0bd92c60bd8dd222392e5374c1ea63798e608d8c5a2628ef23bb8f6637494c209c8ada2289be237d92fa42392fd396c2362ae8d927be895a25782f60b8919e7ae9ece4bf92968258e5a7e25e5f2ae81ea364a0ba1b086b62fc9e5e27f82f67af929617987423439bbe32c85fd797caba30282f64be559f2cda069317ca062264abb2ae86c21ad8c5e0bd924607b89ea25e88ea567924a3b5a0d1567d23a491924e31682364faca067bc4c5f2ae86ce1b08c5d37dc87e373887a003807e1038a1e2a3839a319cb862f34c5f4f793e221989ea25e914a4f9814e22388ca22d8e9e3aa9f6a06d88d92c0c97a56789112aec6c21b393ea0bd925107ec23e84441e70609f260b2412323a8aba40a9026509933a52285e60a487a628389e63048ca61d186fa39a8e6e3988e4a3978df63bf8f76797863a19b86760b28cf207e81e63178c6604880aa29a8b01234c9e221988d1844c7a656b610f3bf8f85842c912826e09a18f61072ce8ced840c8b63bf57eb3168c565fa60ff2578a15823cc0a82360fb2d684e583be0ee83fa0fa72c849e6a760ff117848a1219aa583ec46e11c9abd83be0ee7069a7211e9c0583be0ee69b849270360f7117848e1219cdd83cc46e11d9d0583bc4661189a7983aca363105cc37439ace11e9cc15a8c08e53aca9a0d954e753987c61ec951d539d4e61ed970d266c89e1ea87c253a489f1ee87a21ef9545226c8ea2268ed63ba9db23bb8db23d582722278c91245cc62501489b23a899a245889a09c8dd236c8eee3da96a1226c89a2288eee3d48c912aec23e08d93392adcaba2ad896d839ca9a3105ffb29f9ff9838c46e1219cc5837cb5a05860db2a484ce0d960d73158c5a4a060b34fba0b254460b782d9515834c86624360cf7989e35832cc0e4965faf3289fae34a57e33158c5a5f860c73158c5a50360c31c89dbe1c660bf004844d82ec6ce1b0822182dc2ee49660b30bb925508cc23254a60af219a05d82ac7d2829c4261c9608b5e8a08a52260a325e8c06279a019827de5e7909e76391609b3b98e4d825c7aa56b5e5f1d19e5d5d5cc0e30294815d4d7523019755824de76790608b5f9988a) (ReplayFast.packedGroup 6 0x6eb622f6f19d3e2419d4583cc78283c622b02ba22701c8101888ccae2e18d6e35147338828caa1cc85e6795cf967c186f9326c8ea2788ef5229de562294c8b3228936326621f31589ee302875a792605334c904b56d86750a4c2928145047411904a011621b2009da5885c2d60b689c283f616b31d8c6a1805f3f27b88667cf5fa30979fa1834c9e283460f31de878654c5dd70ec9dd5567cc5656741fb0a481f9796c976796568725d96850e1c3160e154e71e4a169286c80a2864bd7117a0f1266d4e6347899923bc8ee2f5620b359a209871cca2871456b0328569675c12e675607b01ea079807c25e80743330c083313c3c5563c362130929ecd873c98e873620f2659ef95a8c6625a8620b32a8786881549732e9495771cac677162073158d29880cc7231a9eb67a28d4d7cfcc067cf89092c8c9da04e8b2187fcc567d19e3587ec29e0b361f73639f893b7cc123b7891187ccf967998ce5700cf967999e35688c98e27e8919671da2267183b60f09c0172ac8562928a2a264891e246821230e5c670b98fed709c3ee0d75bff27f8d8e7db99d9688da2272a83a671959db0b882e63ec4e8766c9c263a19bfe0ee99d966ac32284084a2848470b1c289d937acdea0af41072be81062b880e666a61ef1f7884d87adbf213561e732e8d11875c8f62168c7687561e332e89d9877db0a3209b01720cb5a3425c2766c99fa70983a672061db0fca1ad875c25225b61d31f4884d873c9fa24761cb109834e13461c73589e71870c17e45e61bf86f964e05d91f986fc18205e91dd850c1362caa1412e0c0220564b7b2e08b7a29461b7587961a301962155fc446112801286d4bef05f957d13fcbee29443070c184fd86eca321135a5f0219a5d86dca220d761b304b844586bca8686ac0860d761a71a3a1a32af838d867ca860ffa18b01e835d0f9c3e6862619b1968d0d2b2caca0e5438728e838601161972af8395864d1aa1e092a1863c2e64af616385895615ebc7b65eb4b432998b41862cabe02d8395861d73e61a8b6e61361832b2838d85fc6461c8617b030838985dd73205e9219843c0b60e44cf302d83892c5c1aa02880e92c4cb122c5a10e33c617377ea15585bc79e1e48786547616b1f087aa54d6167029a151858c7a6601615f156819d856caa62ba615702a85228544b3f2bf8cde2cf61532ab837581dc11e81d614f0b991d1852d1560b8918d851c13676a494b02b819519ccaca779466f19c894a19b4e672a98a62399805e76260772c384fa16da0761075dd702a9dd5850c5621135dd72aa850216d9dd60dd4d2f2db8d2d15ac96a3518d4a2b2856a1a783997bcc0727bc5e3b3579e39234c976234613f09787e20b6613b3168ae232461376af9c1a1299d056fcc44a115812e13959d712e99d5530cc5653059cf2a38a9634259b367383be0ec83c666c59cf6fc83c20ea99cd6fcdbf266d613370c849e6b4612f70b849e6b3612b2a6865a3106127005815d702dad67119ae61229d016b5dad66b184866a15ad712784927095a7769d9ad6732849e6a85ad711b84726b55a777029c3611e9a75840e1268409aa611d9a79840c48284061276ba9c4a11c9cdd848e12211e849e70461236ad846e6a2611f2a48d09745c01200c821d734c00e009821d6aadcd26aa9cee11e9af96aac47e12a9aa9734dd4273484826b75c1f7079d16717849670f5d17121848e7505c1f7079d161289cf9846c07a697ca920d74067019806e0179a5d845ca9a0d66113055814a4a34e530c98c0e39461031299c0d836c0860d560bb04686d9827de5e1b6609b59b85e65a2609700681597c8df222569ef9394df5a07d8eea3948641822cb2a1125bf30ed9bf181ec3ee0d54de75448de654a607300c822981acc0e2c060432a483597f2c9f205582bd2d7caca2d75f8b27e898e2854917347a0c62455f272808b523098d057bfdaf23209ae57bcc1260575ed304b815d7b0c08e025891d3d7cd123d78d0d7aec31e0c6871a42a5e5f0469d8f26389fa3648a156f7c98e27e81de2f89d8e6f75db71ef95196f8ca8a30e58df24698de7aa4be717f8bea2f98d496f7cc3a2a5891d077deaa24681de637c09208655af26f89c21c9559f3578ca2530cc8e7bf8d25507c00e057541b1ef93fd505c082022891d4ffcb6e22388b67f28d353d7ccae2d18f5d40ac2560b682d60969db5409dd9e3544f3b021a0d93c9c7ba6e24eb73298ce939cc1260664b8b3528b8a3534e6f28985fd399caea3c18e0d393c29e0b542570a582560b44df7356884d379c5e654f4d9f0a4874632981f9317c7d60b54c170959ecd2ffcc0e7d681f61d085e68264b0b2ba80ee2aecdbe3c94a1b3319ed235248df7e28e66790486b01c815d19dc8b6237463f2d68d11090c1f66f4423b109871908cccba1c841e708d8231046cd9204641232fa8601046c6b61b086ce82e81e60468122090823a18f82f64ba463f281897e07b89ea24482e276c88ea08d82f646892ca3a9888e))) (q (q (ReplayFast.packedGroup 6 0x52bcd628e84bd32f49e0a4db4c1b1fc9f212f4df5e3068bd285394ad306cc1a58f4dcb1ae95f5306c9fa58e963627789c247482fe05382e658794ae8848ea67a19f3a580a28657d87760a387521b195e607d9ef608bc22e0af4bd358f8c1a09282d27db88462f4961d36ac0ae39c4c1b0a796021d482967db91d20bf961e3a988461b186ba59095e657d85fa1ea9e8d2f4c2fe47441ff07689062f481fe36a8c1921dc1fe3728875903c68217e609700da095902c02600c81998ffc0128ff640737a8ee9900cc1209063ff04da3a98fec13611563f7202829e7ff9dae25aa1420b762978a584de0d563f379790798fbcf928facf823c2a0658f9c07a8f8ca860d8616f04d8445083c992083a16d8adc6628ad486f028804a06a80ed0c1ca5e0c1886e3a38e158f7c0ae03fa3a7004819984de1368e9569f2c8969d248c99224863db1ea8f8d2cbcb2e1145b9b3609f89019c65a89c406302a85020dd405b019805a692806a6a0405b01680626e661378f6a136121848a6ba61378f69aca127a1358f6c4a2129848e6af63a78f6a3a669c84aa84d63a7125a3a58f6dc2a6a2849271263d72b38ded8f4ccae27f8d7234363cf318867d8f2cb2e11263c71708b7a2f35df723c88fa31149ab0929df68ef49a782786d50b2c9aa0b241a326c89a606882c98f0cd3256d88e58efc24a0b663bb3318d45106cb0e1468419159c68e15963b71c19da9159c5660f383898ecc1f61da9a5984ec2f647760f324d9e492cccb3211360bb82e86d51e0c78283c60d3260a1397d3c7ee7d34b1325da0d1226c9862264b072c18b11506cc6250648b325d88b15d1c17a05d97458ebc79648463ab137a29613463a71269a7958bd1ce037962d8e8cca233b563347480de58c639f23f88fa1805f4f35f9f4d6eec8f66ee62c32eda2c13a4ca2a2928c41372cdca3a445a716985aa46b639b1eb87a6484639706092ed8e4cc761f98d518e3cd123438b523104c8732189118e2c76a7f25fab5de87425fd5f2732b8d6e7c99faa7ac9e898e1ccaa3e363833b28ea222a420309182020a0637f078890d8dec1ee2446377006803e08663733738929880e202352488b2a388898dbc08e08a636b39e8e218d9c91e7789ea93e3cc563e363070238355152c54a8c147831e787818d8cc2e780633f17ba33d8d7dee625695998d6c3ae85963570c7831a1c648ab22388a9201c80676b420708180458d4ca8e2a289198d3cc0a3b6634b316823e3bb634708f82c979fde3a79f9f193b7c9e63b75f3f2609f3d7dfc9827df630b602a30a60363434be92ce21992dd5d2d74a05e92317a4cc067a4606725ea0658cfc7f608e5d9376488b93b8c8663b88f598ced4160575f1b2799f196e2c1826e263372799e91784c91e7849ea97a6c93a7a65ad310995ad5ebc7c25eb4ee33b89ad16dac8666b4c97a278890967fdad267f81aa6da63332a388798cbc1768cb4c2b30a8c22294632f05e93bd816c97a816632b3619f898c9cc76204a3017fdcb3222e5e9b3c29ff5632c88e6329e995a9c80635e96a58c8c8065a95e032639e018c7c19615c631b361863d5e7cc0a5e7631735e9f898c4c98e505a2a58c3cd7a7bb4b4f7e78b4d8c2c866604630731d8812355410f31d8812043630335e810d8bfde8a35e8d458becc7635162f71179c518bccca23299805326c8b6326610727ba105384c3060298e118bbcc0633a62eb32b8d6e18f5fbf32a9fbe8824b4f3448d0e3078b4d3b8cece3b862e728b8a4e30e62e3021a2715a4e03a5a462df28a8a4a30e62db2b383958b5ca3a2928c7e216579f301979d8b4c0e28b3cae2796601b25ea0198b2c00e05862c74da80e245962c32e58d4526dc8b6223894e26d62bf67388798aec6568adc08e0d86277023a2758acc12606462af3739a218aacbda30e8a1e31f40cb0e2838e0328acd8a9c98e7809de287362a30bb92058a7cb1e114629b0c4831a1344d7735d8d11894cd821f6a2522855f1b25e9f198a5ca920d8629302b80f987ccca287c628f3608ae71f98ae58a2ca222908c358a1cca6328960986aca9a131a1a98a0cc7635461f387c9e3989fcbe28914293283829119dcb6e05f867589ecb1e11262772a483655aacd7e5aa443310c872589cca9a0d85cc72a28c35705dcea7318486705626f32b8d1189ac4d632d9bf1899cd7e21362631098575803cada803625f1f69dad841cca61d3a1057f3cc062ce9fcd896c5ca21362571f69ffd054cb3a05488cd894c95a7ff624f0f5a24b02d810188fde6676c89ee25e8c06242a23e32662472a68c39890c71a1a1857588fc8be339616f3d282817ccdf3232247831e387825ee60f385ba0f2551623b1d68c0a33a559b35c95997edcaf22bd9eb574edc2a2f59cbd73bcc5a31597d5733dcce3028c065df5ccf5e18c0e61646ef1bb9cee74e86f275046ef1bb9cde1ba9ccd1bbc6f61bb9d2d216c85a23d896d081c9920819fb56b3dace2419a5588dca2228c8af988cdcfe7438906) (ReplayFast.packedGroup 6 0x4ac958e30495814accc0a30395854a5c1b606b996d49dcc065434f470938f45494dd9227651cf1209c05143c50e47381a1224dcce6189856304978102ec0ba224522b66381c268d51ff3018c0a54351df1459b55473cc0683245cf173a13a4de45cf59589961738a1636491de467c2fe31245cf2659ede59689fa5948c0625e964a591964e17391dd459deee8f2a08a3514bd7459a0f62f59cb1459dc1a712846a7034f633018f927989f193c9c0ca72743f30fc9ed510cc04677c843122cc86622c4d9f2d4a06d346c3e28654c9709e8076100a2912f8c24a87e4a1b2db817e7fa8d25152ccae27fa3d23448d1a3088b468bf41a306892524bd854a4ac82ca24f92fe1f69f224be8c0a30f8c967bb92763319f4e3a9922a4b9819e46781823c9493f24f81a24948c964bd8be227f8a192f8d2fa30f8c0a1db9d71286ca1a36792f9286c54a4ac82ca28687ce0688c967db916632e9ebe3448a8a3108be21c8829e6e44d9f06892524bd8c967db9fee4594a1b0688c967dba0b924fc1a232592f60b2854a4ac8d5e4be8cba88389fe344a31a8e38b5228d811a47f92c606892524bd91ce04286368108afa2b8832667041a34bd82ca15292b23679166262893e1dd87d21f387da1f5922a49d92fe5f8919e08d92c64b581a24b9493f15292b20468f621aa893e6e2919d24fd1ce49d922a0db8c964bd82ca15292b20a782d2286895e4bf87be24f8d5e7be92f93d8c54a4ac8c960b2884e6e2919e0a782d60b4853225795ae2854d9f15286c64ac4c971528d924ac4a0f1dc88af2ce9ae90b2d2f62838d5a66b94ae4bf854a4ac82ca3578c564a592fa8839efa72089724b186364b98bf23d888ad283d2f64a58d9e3e68f0a52b92fe3158c9615292b2283898a653529766b91ce2b892c5367d4ae4bf929615292b23678a0d66bc54a04692b152bc54a4ac8a0e3a999ae4674dfb2568a150b2c54a4ac8a0e0b292fa37e8d5a4a592c652b919e30686aa4bf927632a92e64b5941a48a98d31faa25935dc9fe35d54af15292b20b298d24be4d7732ba2c235d42cb15292b237e92f635792fe3a9919e0b2899652b42cb15292b237e92f635792fe3a9919e35692964b58a1626f92c68a39f4e4b9898249d922a22388b61e98c5a08f81820b288d937ed1fe4a5854a4ac8dfa4be8d8e4b581661d29b9537ecdfa4678a0e6e2c54a4ac99af0b8994f1b1916537ed1fe4a58a0e15292b23a992fe4b5a1063dd9e76367de421aa9275283ca0e494929615292b24bd8d9e4678dfa356994e4be8c3e3028d5e4bf87e6043922a4b9819e1eb9b89653d2f615292b2367919e634e20e52b4dfb4bd8d9e4678a0e4a592f64948dfa52bc2e24594dfb15292b237e92fe360a28e3b4c9be7db4dfb15292b288392fa3028c567914d9f283929615292b23678ea64bf86ba494854a4ac91660889fee07a92fa363811a18d810a66b4d9f356925215292b21d0828e1f88ea688592fe56981722828caa7db916608892c607a92d64b989f222d888e2368ec66348ef5283d2524a5854a4ac927637e8d9e467828e1d092f68838ea64be92fe32987aa3578a0d367d2764a58dfa494854a4aca20e36792f937ed1666e4927645992524a5854a4aca0823a992fd367cd9e4bd4a0f1799e56790493f65380ca72948e77de89d6807467f3bd8ece24f88e5152c54a0ba919d068ca0e223818206893fd0b2ca0e3b28ed22538dfa0b2454b15292fa3619f726ef454b4bd854a49d8d6a1d982fa459824a4b5867e4bf94ae1e4a1c64a5a21e3e9a21a4948e8248a883e16486ca473467f0be91664b5824a1d989f64bd8d6a15292763168d7a71f9f6e4a589c24b1828e1de8ca60b482ce4b9888e206817228188b648a88da3b18eca3b49f063bd8e5e3a086fe250867e13b883d2c8cb22355454b6ef89961529ede4be454b6ef9e4e4a5873609792f63349bc248a880e7e882d227586b24948c3e3029d461e188324bf854a7435bc327d92f66ef9e4e4a5873613a877e67792fe3159e4a30286b249459df265825e31d8816807a3be78b89ca677896d52bd2764bd877a1ce8ca64bf9e063e58f9a3e78fa67c19e663c28ece3a0883e0a389f61bf94ae11a92764b592e64b1888e22d9f7e3d6a0762365bbf0be9165104c4121365b9f329a03a33a569332985e61d196916e5c1566bd5b930b8919d693c9fa3d2a2a5672c7b28e1564311387d21144f136728f1158bc5522af9de518dc63658b80e603692c518de2c6513423b1f482390cde1720cd4633056812a0b3462f0088012040462b18a86360ab82b26a683a26af462b18a9a4a0ad9b9518ac62a0ad9bae0e89ba118ada560e89a4d188c63218a862218b86126f046370ab82b269e463318d8632713862670d4633185863270e46376e49b961869b9d188c62a6ef86226f4462b18d862a1879d3558fc02200480f958ec7361d9968d58de10284884aa11f9a6d57dc06a21d55e709f810938cca620cd441f3888e32001c376001841d)) (q (ReplayFast.packedGroup 6 0x4e850871b88f724008d5a7e282ee0bc8d5e42196e63a994d247ec2e6068508730191ae4218839477ca7e30d908b28d8af920ed1e647d883a47c50870b990863a996c21d896cd421d4ca53187630388761400c2f246b8ae25af8d5e5b08ea653182e647c4d9707d8d953dcd6ea27d8d5a0bc91ae5b19f8a5b796ba25d88663dc4fff08d80e607b878e2434f7348088b25b446e33569f8a0bb82f246b8c4a7e186de7db89de1b88ffe5b796ba5b1920225d8f713ffcd6a5af96e25b292062608f7321988b305380e23a7483b83493466da476327888b11d1e0428458d090bbc7621ae86aa0bb87460bc8d5a20e4d9727aa06920ecd967e28f7246b883a0bd81a247ca2ce47d4f7307a968d365d1ae4df9efa450810a26393920599f62088939a05381f66584be72ec99791e5c2e645047637e182ed1d1c2ee7e186ba13cc6924e742ef13c8c4a0bb85ce1f78d5a89642ef13c8c4a1ae86aa13a82ee4e7937e4e88d5e4e99e2a1f98ea64e193121d187ae067a1be6dc42ef1a4876213c8c4a1e594ce0bb91f920edf627e547973a996da35796d51e3de3e09c476313c8c4a1a4878e1d88182870478f3a982f61e3476313a86ba1aa82f246b819e1e587621f99f2620e94b645e94be0368746042999120ed1ae0bb91ea1eb810a47c80e666547973569eee1d8c7625378d5e536478f4828d5e48147631d88d5e8a847630bb92091a4c2f648044f31e38c76356810e459882a0bc91ae173859213c868e205883a1a485de067a1be6d291de6d94693356878e7bb84f2205883a0bc91ae04385ce1648c7635086e20609df2067963a6d744f30bc91ae356878e04385ce164882a13c883a1e586911b8d6d635a96d11a4c19e177a1be6d844f331d8d4a275a28246b810e17385924599eee20a825e0b785de677a3de19c86e21a984f21919f6267d877e47a42f335686921d886b61ab86be31282f22f9883a1e3825e7dea28231d9eee04389d632f82de771a40a30f822218186a60f3862259b8d6a59c4be73dc8d9635982fe482478f4008d6235996e90bcc6921d886b61af8be6312878e35a82f24e84be73128be63dc82f24e94be73128d667c8478f0b8939d1d8cd5a3ff86ce2658c4a1d88d623599ee25ba47633ff86ce31286ca1a4876278c8be6421883a1e390035bb8d6a5bc483b5358d6a536478f356869278ca3221b38c4a1e38692067a1be20e9b712f9de563ff47633ff86ce3128d5a26586ca1a490861d896ee35a9ee240047631a48ffe1b286ce3128d5a4218be67dc900235a87625a2a09a1de9d29421cd5a422967a421968235a967e27f8f5e5668cae31aa38d5a3c1ee59a50035bc968e59c963a2f9877a7a34fff4008ffe3569b8a7c496f23599e997c4cd5a35a9e9b7918c496e2db8a6e681196e2d0023ff8c4a35a82fa4e850034e79b8a0469f113ffcd5a3ff9f8a82e4fff1b08c4a3ff90023599fa5400c6c27a64fff8d786933569e463568c4a1a486ca7a68d6a3598c4a0be93a24e98ffe40085497c9c2e25365e9b7e48c491a4cc4a1a48d970bf92011a4cd5a1a486d63128d6a3129f720bf92051a4cc4a3658d5a1af86821a49e9a35a8d667c4937e3ff90024e893a63db938e4e58b667c9939a3038ee24e45f130be8c497a6cc4a59b939e6e296de07c9e9a5bb9f125ae5e9b2059e997c4d6d25b18b6e6e44f5f2808cae3d75f0f26f8a15365c5ce3658d5a7918c4a7c386ca7e48c4a3568d667e989fe37ea2217c3cd5a7918c4a27f9f0e3599f125359f6e7c8c2f24e75f132039f721b55f0f20a9e561b5880e20493a60bc94dd795c9fe3569f6d365c5ce36586ce3129e563588d6a5bb881a0ba94d5795d6ea35996f220682ea5364d977958d961b08c4a3588d6a4e796ee2069e9b0bc94d5795d3a25ba9e563128d665bc881a0bc94d9795cd5a7914d973568d96791df8a0464d9731286d63588d6a20496ed299c30a04780a236548772418a6607681fe2ce887509dc0b209d80f9709c07a7095e0b05281564574bfb0528bf977ccd462e18d4a21085dd2fec1564b648ef2908b6117acc5a2fe85ea23b5d930bf92e13a5ca7621c8e960cc5b936e48b1118fcd8a18f5ca780789d680248e322388e1054c8b60545c372db888e22da3c16f0cc063159fad6efc80278c490f07b890d6e5cd5e7d05b933b59f6a3d65b8b3569f892c8deea2028cc625a8b220b54ebb3ae8ced6d5c29e27647131c49fe168dc9ea8de59c32009f3566bc07203f998f008815d34dcb6e34d594f27c814e23257e328089d9596df2e0af56572608c0682b565332988ea3018efe3e1a335593c88e05c8ec6236564b1ec8b6e32a8d35591ca9a8ad537b0a78cc62028725001caae2c3851600152ff3598c5634c52fb2798c067c452f7303a0193cbcf2e2c7816e11452b330b8d8e8d89a223428216598412b04a815d1d8c73a1d8968949dd2b249d472f0c7831a1cb52e723e86054b5c2ea46146fb31686fa7c39e9a39a52c74ac951149dd27654552b3) (ReplayFast.packedGroup 6 0x22d828e28182fe1b994ae3fc8d6a5944f5b7e082fa3d6512344582fe0be8fb22659ede3a49121449c2fe3f851233fd8ff2068878646751170bf8fed440cc068fb50ef43b8fd9430cfda43b8fda04189967b7910a1d490c143ec1ee3d850f787396a268850ef0bd9011436e05665350c343d814e007803a057910a440802e43b965643f8e9240480fe037997142dc8167de825e785509f15b8199424d9aa58d505f0bd8fe1407c9fa7db429327b88ea21989760a488c73aa8ed62318cd62424f5b0bf8fb1216c86625f9b923d6826e8e0410704190fa21682fa407485b417909243091264279122216912e04190fa79390da8828f9676c9f5a1ac90b5427df8a3618e91424c996092885a19aa2d5216c99604190fa417824a7ba9ee621690da44a91263a48c4e35a91228198c063d59e668cd505f04190fa0ba905d264c9922474107041909244a8cba427901e4ee9bba0a791154eed09227f9129427c10642493be44a509333481062159092407909e8b782e2688905e793a0b9427d092407810642790c279391170b8905d427c856420909240782364498c5a4ee8cd20078a4a0108a2a4488c360878c06639889a44550931b18cd23a48a4a28a8c364499122301801e01090b608aa0453a4c9fa72a4107041905e0b8901e3a486c642d4107041912a4499092357909d424ce9242d94c6041912a44990924308c5a3a490b62159f424489083873865e6884107449a20e4078d8e010801e28e8a2a00b93ba7e2821e445811a0419081531c6c6407509f3a9912d424ce921aa90b53a4ca4a28a860e3a49122424a1f630e50932159a213a4c042292860e18190da449801e28e8a2a00b89023038e9253190c2179811a42083960d89c8e70e836e0e883264279cf616f9091531c042292860e18189023a4801e28a811a1ae836208986210ffc3fe8f953bf8849bfe41753bb21581e207ba1ce44853b732e9f1e34453af28089194b8c15605292e12d2cb562d2522714f9de5488dd526f982ba6c351f30fd8065339e3ea33951eb28188b63be91f126dcd9279189b61f587ea56f91ea48893ad47ac7d61fa89b64858d925c680e27e297225c787e25c3823607b878f25d878e2c449b73649e461fa92222109f8a1f587e21fc877626d89c2275829a1b691ea8c68d0e1738166111865a83b49b73649e461fa92227e287f21dd89b60b3895e489534b67c934706f9991479c1265078e7126dcd9279187ea48887e21fc877605c9f8a479934625c89b60bd93b64ee93c222a93bd4d1df8a489defa47ad1ea0bd923606892323de922d479d1e618d914625f89b5488cd927e2824a7db89961b189c20b3a40a4808282487c22a003a3a5480c0ae18b8199236c1268b28e7122ac88e21988b622a9f7623649b7484923645181a24879222396922608d8caa318828e23a89ea26d51eb4f393c64f0919e4f251e7479934a03795c5479c0da03893b5467cd5e78e8c067fc517b196a11e0d751433579bc13bcc9824234e6f39b836135de0c21138a421804b932908b91235cf9e3b38f5913cc8d635d920613c9f8624fdefa2579ecd225c80a8d744f33dc9f863a98d8e8839efa24f9f8a25c84f222582f60bb93864e987aa32a8f8e2b89179225c2ee47a920a45081a21ea8a0a32a9e4208d88ea27a8f8e3e58fa23bc9db2225890d24fcc6231696ed235c8d624f8c4a0bf91e524fc8d6481a20e24f517b04691ad35dd20635da20e31282fe4804d7735d93120bd917935dc2e64d1493f47982f64e048d7481893e35d89fe35c8cae31d88d535ddf868838d7524fd20646786924679f5e53394c631582ee7be86aa26391e2532893d533c2f646754cb07a89ea4bd519f7d791424679f5e0bb8d8e1aa9f8a4df939e4e693a307d93a1531df9a31253a327a8c564bd520753193a20bd9205531d20646794c61b19671531d6ea0bb860e4818d925b29f8a5b88c3e0598c0e80d47331e4873147cceaa2334f733dc8c4a0bf91f13dcd6ba3dc82ee88396be36496ae7db89c247c96b20b988b65318ea609282d25b087ea3158ca228685cd52fc8168a04eef3bb8ed66da539705396554e3dec253a53470b8914115ac56a033c0ce8f548a725d886622388a5480c2ea45e4f473d1810147dc2363d050873959da1400c07680048b32e1881a7a888b2353451371e9b5e1449cb1375c8663a74d97024887d35dd3a60bd920922cc9d6568483b7c2866d1b8ce6a397866d0bcc5ca87442ef0bb82f246b8d5a7e286e23659ee2883897220e967a5b7939e5ae823607b80e609c8dd676c8b125b1483b3568d961b8a20e7e282ee0bc91ae22c8ae232096b64e382f620e48b31b88d968838d5a7b8895a7e288b24e68d765b982f624f4fff0bd81a122ccd961b882f23569ee225ca20e46b88b247d82f64e448b322c8f7347c82f64e348b327a88663dc914222c93953dcc0e607b9e59365c6e23569f8a0bb82f246b8f72400908659f96be5b896ca316898221989ea36596721b18ffe)))) (q (q (q (ReplayFast.packedGroup 6 0xee81ce4714b9b63e81ce63e8b9a2e799152e6c0520ee832a3808e3e37f9dde0cb845a2cf98f60f88abe16d84ea1429de662f4b3f141a35929aca6a6234a7323c88a28cc990929ac0522f1990e0f0832a3838dae2f28bba6448a6a0cb845a6478bae6458b3e640432b0cb845a762832a29c8a62183991a1c3990d0cbcb9a2f2832d432c8f24324b9b26e8952285430722883051c3c8fa23c870d0cbc32e63e4a5724198cd20bcc1230296dd0f9d66e30196690cbc32e64383be640848623c91ae0468836312432f64084860bb991e23e88f20f998f60e891ae102988e0148b9a64585068d68e16380832a762832e1838a563109919184ccd213c43e7640848627289c60f891ae0ee988e0f9868e1a199061c998fe20b86121ba8c4a1aa965d432c8a280a990903bc0a206e80ed431c95227650c31189ae9123c48e4309a9e11f9abd430c4aa1209cb1123daca72f847a741445f117848a1268466704445f1239a8a1179ab5123c46a1239a6d42fcdce591891942cc76679250a30b99585427dd9261050830d384e141dd302358930541acd6a828506760a886661650635e688665e3470f29f8c411c2c70e1c2505f6b39ac1416c29e4e250575d281768e550533019b6921cc8a221c504f04980c2427430701583053fcc1268ff4e973578ff12c5c04a2c5415327b8151229c9e222942f336282f125fc06e3a5490f25f890d411c98e693504331d916540ec846791503725f9a3540cc40a579502f3579fe5408c3e2869455f157a3b5406c07a47c5017131a1d9133c4ce697500b0509ff52ccc1422cc4ffb166858e3124c8725e8c853fcc9ee7f34fe31fda2413f7cd6a56c4fdb357a1f13f3cd6a88e4fc727fa3193edc9fa8c44eef1e797ad3a4cd26317d5b62384a4b01c816928ac1ee4fd482702386560d5467320789b6209456f15b8671253c2f6522491f47b9d25216c31a004803a04d9029215c35a0d582d72888012114410785b84460a682d5010c562851402f00b80420ba82e63f64043292804228a810630d8e92676802d041c04200b885a0418a062159a220b98ff26768fde0688fe21ae888e26088ea3019b6a3f1a34a3b542cb25e88ea281888e3bb42936969a561219a49010c02e01082e66ff8fd9069c9fe32ea319010c2ea00bc292041891e00b81a625390ca0078042448821e40282ca435494f247829200b82fa40241a700b829221681a6247894e43a900a0078a4a0108a2a4398d5e3ed90de30d821e30181ee0be8c5e6fb4fb70a4802e21681a6247894e43a900a26288562639a2227e8bf22858a3a317cd92432494f4028ea60be90c900bc1a6793802d217cc06567402f069891e0a7885e00e802e43b8c5e36482f2066485f216891e069894e2174f6b7608f6a75e485f215882a1b590820a7885e20a8ffa3ed82fa3de9031253c1a6253896a2028d7a7ff494f0699eea069829e217885a8b58972263894e7b39da644290fe4448776450494f21681a68b5898e25c829e217891e041a21a7698776253877620a8ffa35a9bc23edc2fa408494f281903244c90c642897ea446913623a82362db888e2538f9a4bf491f069824a2478fb626590153edc1a671f891f0a4885a26581067b790e63a490d64378fce4348fb6595466324686622475017793a2d534ccb6e1e68d313fed1164444f6b2419be93b8cee27ab4f2b8018ee325a9ee9069c1a641a8d86069906a27f8ee241482fa7db8ff9069cee24148cd20698e920be8ff928ecd6a3159f463ca439b1e692f9069cee241490622168d6a0a4904e0be8ffa2658766301897a3348a4a28a8c36007804200e8a3a00b8ff641da1d64118eda3da8e8235e96a6069903a0e69b8e1e29cae140883d3fdcc0635a8c568fa8f293b8cee24188ff641aa20e4484ff73b890622159a228738a4a28a8cd27884ee30a4904e21681064168ff64158ee26e48c0607b906a8838ff93fdcb6640590763fd9055405cd828974ff72238b6622d89ea2db903a36485ca3fd81ee07d8ffa1b190413fddfc6803968523dc76679a485f21788f627fa1e13edc14e435485b3fb885a0bd902d3d6c29e317485b3fb885a0b99065216c292438803a00b8be26ef81990a4c292216902e0bd8fed216cf5a36482927db89962708fb671990651fcc7f27ce42933d68d9221689967e29f6e2708ff60a481a20b990623edcea67a190c10a4cf5a7e2a20e26581061ae82923ed8ea6430429304188b62928a2a30d88560b98fde3fc8866301829275f4fb73ed90564e590693fdcf5a7e2911e1ae90be2ff86c642c485b6768f5a3648106281885a3fe901a4058fb20a389f23a988b640d9f8a32a902223a8866436485b00799da3d68d921b981060109f8a087905e0b2cd927e288560bd8fb63f782ca3a9886621681ee3fd9be62db8d2226d9bd94eecd927db512f0fea2b944ae3ea7a451270bf81a1448c85600780428739a2230b8219445c2fa40d50c3092a2d53d6d0c204191164488d7a4498f5a7e289f2) (ReplayFast.packedGroup 6 0x85949af29883c2762455f0128e1113fc31a15784fd233c9ae26c8eba2334c3330c9ea9330ccbe3308b8e4094ddb04286366848cd66854dd36849a163359a0d36bc98e63747e70c5831a15d468332f8cc27a2902507ec7e61a0a0ba6e681f9104c146104483b17988391f9c1fa35fa3922eb81fa1f9a26534fc2e229ac2e645249a74c682f646049530bd91a120ec7a20db88391a0c9be30e81f919bdf323e445231a099d107ec522275866e07e93da0b8950a80789a5090df8a08841fb19b81fa09087521488cbe32b89be254a316088495329a8952322c1f607a943d29cc0127f7483785282f60b9932519be31619b46e3891a2ad19bc66e32b81fa0908522224875227d89d626f9f6e3568d3e3ad9f3a3e18ee61b887f3556871f0b992b51b8df5a47e955519bc52227589be7db8d3e7ce85ff54282c70b99241090ccc614882c65d681fa5ff8c0a1db8cae26f8d7a5d69f8a7db97fa30f822209042c70b182e23318ea60bd91890b1ccc61d682c63a99321145cf1e10741fb27581fa32287f207e8c8a09289d619b86e21488cae33198021d08c8a29c8cbe3308c9e52f85fe5f485e674c88361dd881a1c785165cf4837322883607e4c8b07e8cae1488c8a1d68d3b0b992b9322ccae26f955e30ecd827db41fb07e8a72360a3926e6a0b907ecc3a07e852232b82e25574c3b3a989d680786d507eca721b8852232b944607e8ea64cf41fb32b8cc650a87423278d828e4940a07e948929cca7234e852232b89be30e9f6e5114c3b26f8cae34e8a727db8ea62a5cf664cf4a731488cae3318a726008ea60b8954129ccd3a7e2826608886e21d081ea34e852232b89be28589523748a570bd897f0b891a5254cc3e2249bd11b8c52232b97861b88ea654546e332b86e232b85225e1875b3608ed11c3c01604046e30b893f1148ca5637689d680785220ba82fe460452314889d680789be1c38dd9145c5161b8452325485221d68c9e27d82ea2e68d6a3028fce3e18f823e28ee63c28e827d68c8a20f82fa25fa3164cd497f1618cbe32b89be7db899634f9d4630f8c3a8918a722a5a35270f9c1e09e9d3e0ef897e2289a052e6c2ea0bf91a11a0c68272449530ba8cc627589528078a5631d82fa1dd93221dfa3024c54a7332f8cae26f8a6b2639e11295c9be1ce496727d828e5968f91254c9be1ce8dd920dc9d67ce452314882ea32b89be0be933e1cecd7a7db45233318cae27585221ce82d209282fa50a473b32b8cc626f8d3e0be9f6e50a45233318cbe275a01e17f8cae1d589be14885e620d8d3e0b4824a1ce48377db873b0be9409148c9d68078cae26f82fa148940a1c3c24a7db866f34f82d1148ccc232b8cc632789be1de9ef674a8e6a34f8d422068e5e74c866e1459f6e4f2451714885166dba3fa73246830f09bf518fc8fe4b9461b0889fc10b5c87e0b58879185c55a85b42271418225181c50a16d432f0cb99350aec2ba64f4373636995a24199510cbc2ba636432b8469895089caae0dc407701d98ea089865629a422727289c623e88fe08987261ca8682180422723e88fe18198fe640807663a88f218688fa23f860663f86166288226623807663a8f3a02199020ca98fa27188f226e863e64383c6432975e254832e1ce978e84a8d1518fc3fa8f8432f623832a63e807663a8f3a644849627189ba64390ca5dc966618f834277d978e3389919089d90201d98ea3ce832e644990201d98ea27188f226e83f64068226386991a34598ce6428ce224197990cbc07663a83f60cb46170ca807663a8146185988e01e83f68a54617051832a01d98ea1c398f60f38616023a3aa209461718599011c3d90223e88fe18198fe01d98ea23c870e186c61a84a99191c3c32a63e83ae640807663a88f21c389520468886643832a63e990a22888365dc4953643807663a8e1a64288a2577470f01d98ea23c8a8625483fa1c3a2ba64295e22959919254c07663a88f2221432b01d98ea0fa807663a89ca27188fa23f832a191860618084db1a087250cac07663a832a64084c662884da19586170ae98cd136c07663a832a64098fe0cb89c6272872a132991213198a2386990a23097621cd86ea5dd8842641432f01d98ea185861a6339646646432b01d98ea0ca8f3201d83ea63a432b01d98ea646832a0fa807620998e90cac07663a98ce0fa832a643a1ae0cb432b633807663a83ea67b990a241832a25989520a0832a623990a22888f209b944d0cac07663a807a0fb89ca27188f226e80666468226633832a709a07a67b8a92191990a6448d16640872a2418ce2604874a481432b01d98ea08998ce131832d089c07a23c88fe195827a089407713698ce01d8329018caaa0184a6b63384db0ac99010cbc2ae628407723c88fe09e8076087432b62380520c88a6a63e83ba0ca8e0a3838dbe3c18b9a6438a6229c80ee36b98be103832e413a15a645432f0cb845a0c898a21368b96399991529cc32e0c890ca29c84d936bd88e29a98fa)) (q (ReplayFast.packedGroup 6 0x1d7876613c45ab54e859a16a95c954ed22e16491d1549d29a1df922d2eac2fa0bf91691ffcc7633187fe2ea550f11380120d754f307b93ed18cc1f618c54876d79d0a72c54832029dad51fe006202896a7cd508701c862e057482f135882e1374def009824637b4e47135a2e2137493727a914a453915207d89352e3c02e2e349371799d9a8428e4624e8936421546f27082cd513c2fe50054230be82fe45b541f1cd87664a754030ba91394f0c81a409539b33481a613c536b35e8f29412cb6e41251fb35e88b1412d04a40b4fff4498ffd37ec9be37e4fff0548ffe50f48e305f88e1428c24a670475b866840d054c1528838d92428936a054875a88491fa5619582562950e3bc95654dac75a1f6a25e2eb884d428c6c60544ecb7b484d51d6c1521d6824a27393ba27082ce04686c63ce92023ae49d37bc8eb9273c4ea3ad89c24ee475b054a20e1d691fa54e475b06890a258e89d21d691fa5628d5e560475b05481a23a4875a06790a227c875232989ce0b9956655d8a0622d817e7f58ec66308ef5274c15227481a21ae82e6054952623786c654349d358e81523a481a22658d9228589be2749f4e57749d3068819e42889f232989ce0b9956655d8a0622d817e63249cf0b994f11d6c75a7d3463727389d282a41533a486363648ffe5788ea60a787d624f8f5a79394860b4948205c9402328895e5138a1626f81a251b88b67f5941a3b193c23aba0aa05493993a8cb966604ddb049941e0654a1b003998d1facd8256a463706894223a48dda57881a20538ea62868ffe513948651f946e32a8c5618d96464f046370688d8e1fa85ca56c811a0bb81664da863604285a265b4a1b37695e23a88a1a3ff946d286c1a23a98d8e3a488b63ff948651f8caa3158a1a26da25a4f04ddb3b295e23768ea63ffa085508c2f65084ddb3768ecb3ff9481376d5e25928dda3a8cffe5084ddb0688ca23648e9227c87523ff947e3a894027908f967998f9233b811a2fc8dd93a8d44e36487e2885817251b88b67f58eca3a8811a7d5936919fca0a22d8b6e34b8f9619f8f9d592d5e23a98ffe52156471ec93fd58ec28a0a3953958dc7726ba4ae71aa81fa2b94c5f5928b6e05f8c5d1a0c68288055e306882e60bd9335577c2e6562505b1aa9059104cb3610455cf095a0260b655c71fa884d56ec8161a09f7956cc5d6213556f2db902d517e17e1034e933a49126364983539accc639a4e933a491fa55b95ba61f945e60d8ea66208d5e61e545f3a495ba61f8d6a61e4e93068945e56e987e47e956e0bf98363a99882328986e56c90265f689b631898762db817e3a455bf2e1881a35355bb7d781a2517c2f65174e6b0a7880a8018e6a76b55b31ae912660d55a32db8e91567c69a56746a31a895a271184aa6a155a312884a66b946a36c49c621279d551a7d00a1c240cf1a786a2033469b37386611a5c69a1a580cd567dec242fa2728dc559b28ba2e63994ebb2658eb955ac31a0c787d21c654cf53694cd2fac60217ea39e2fa9b5520bc0868f843e720b83e553ac31e0c48621536c7661cd9769533d75a1d49785531daf675a848273a54c332e9ebe52bc9c21ca508b42294ae121848a6bc54af84b9d0d422dc4e70b84926a445032899089018c3b214085ba0184b0b0298aaa2c254ab738850a6d6549b72e9ac611e9d014efdcfe6b0847a72d5397119849273645772de85754e2dc164e2a2f6744538b838846270c4bd72f5938a4e584621259c114e5dc2a11f9c054e2cbd683d84a274e44c304b84c22cb8d110bcc44e0bc84514bfc12e7c052e704b8451487caf229451f389ea3ca3444c1f2808cb23078d0d47bd1ee84c84861249a9547bdaf6714848a74450c329c801259889192dec02e2de4c9b2818c99123dcc21239af21199ce5123c4921189ab911ac48e11a91ee11990c147bc46a73784926ad446b125849a11a9aa5473c50271d51b723c97e146bc01a00f8229459c1f67d68de28e2513707d89ea9019f5940ae02640a51330bd925d18cd6fe07b93a911cc0722928631117c45e11c5123111a16e04f82cd447c7aa1f09505246ca0224a44774e3891911cc47211d84a6473447769c84766a7511b32c9fba2cb51172ad8af9056c032005815943fc01281c50ef2a6969543ac07a0d550e71ea919d438ca1e7f64d5703794a915bdca615b82d92f6ccbe2f68d552b3cace84350df00ca125436df8a08a47273289c0288141231c681221c950d72898361434d1b60b99499432c28e6e7505b07ea28d1e8c7a256e95be1ea95cd1e8d05a1ec87a257f505b57c87be582504f0bd91d9409df3a2709f6d3f3d0263f3930d409c2e644f8fcf0b882f645d4f8b2878a324094f671b19e5e0424f3b902921d267c99e5304ed32f284e53aec24a0a04eb726d9f3911cc45e70a9cbe11c9ac90a9c44e2cc844a0a989d939ac9625a74e676888f4e7804e1b2029059384c56202b8e0b04d81992eacd562ea8d4905ed2d261c817a55a4ad303a8ad2) (ReplayFast.packedGroup 6 0x24d8a3a1d5860e30f8e822ea81f66f48f8e18381fa0928d7a56f8f3a3ead46e7db4f8f16a9f5a7948f8227a930a4a88d6a7ca4e8316a841e0bf8e82068897a7d69db23d58f8e4698d6a8d3a30e4614f8f0bf91a93a0c5aa0bf893671f9e4e2ea81f64c2a0d641a4bab0bf841e0684a3b183850d24dc2fe2ea8a3a0be883e16a841e3ff8c0e1d5860e45c9f1624d4a3b107860e28ea0b92eac5aa1078ffe07d8c0e1d5860e0888c3e6f44a3b0be9e4e8c39341081c9ea07d92f502ec8f228c8a462908c7e25b80c602e8205107e32a10749234009045117c98e27e94160578a723ed441f24889fa107825208386b21179f8a2638bb62f2a3662ea96721af90bd248d422117c45e2488e81117c41e3a086b228e82fe16a82de5178f8e117898249192c24b48786887445f3a089fa1078252083898e8d986b25179f8a2f28bb60b78a3a0bf85aa1af898e27e90be59c9122059845e478908e4824f8f48f92a2485928e1e6a21d3a0c83e7e28d5a1078a3a0bf85aa0b795de3298e820be917245687862608f8e2b886ae44f4f1f45e83553b0c08a05747932798791396d2764b141ff01a81fd300ca1e83a4bf71d594d91c5c716446487329788712dacff616a477b27987792b7c97a45049af01489ad194c65289f490f27a890d159c0c21594a830228a81250cb7e2dd88f700b8a511e4cd6a44a454b35b854907fca6e07f477b35a9e911ccc1f24bd441f10782fe0ba91a60be90b250046ff1b29175107ca3a0bf941e27e8942092820e7e28d5a26385aa35ea3660788212107927e4a7930a496828e1cc441f16a841e49a92823bc9239107c5aa10792d249187924b0441f27d85aa8358e5a2608ec23ea828e329877a8238fba3f0924e497963a22388b623d93fe3e38f963e6a0122fd8c022b88ade3779f063bd8e5e2da8f1e7f2841e1bf4fab4a8923e1e4c7928874ec34a3a08e49249430bf95b227d8a3a0bf941e7e28d5a16a8d7a39695de835828e32982fa4538fae3ea915e456916245c877a79c88b6506898222388f63e38f963e6a0122fd8c022b88ade7c19e663bd8e5e2da8f1e1bfa106107c942107a3cd3a0c2fa3a04a3b3b09e4e0bf95ca3b08fde79389230bf9f8a27e85aa0ba892216a8d7a4648a3a46a4fdf3b09e4e20f4ec33b08fde0bf95c93f7c2fe7e28d5a16a942271f9e326ef8be25fa877605c92de4c292324b39c364bb4ec33b08fde42cc5aa0ba82fe7e289fa35e91aa4b588f6248cbf230289224604fdf20f8ec30bf9f8a35689fa26385aa4879c7e0929e326ef8be2083877605ca36683582123b0925e491924a49390ca4834ec327d85aa30290b276492d24bc898233b8ec23f7521f0bf89fa23c8b220be91724569162453915e328a1c65068f9e4518ece4879fb159cc9fa26384e6135965b04ba3392eac1662ea459b4a8859a5c94a3b2608a39560cece33b557b06c99a155dd5760ba878a45f55778eb918554ec6561969e013a0c5aa45291723bc91592eac4f284d8b9b3df90f516acb9a16a91252e6cb9a26389fa0bf9f8a3a09ede35e8baa49e92da4c0930624889f21d995753a0df8a35682ea0bf898e2e69ede35e8baa49e91a249592da4c092ea4c192ca2378792328929a2358e81549d4264fb88de5234fef2068b893f9d74653d817e55e4e836ef922d2c8c29e2c84b9b16a912627e8e822e6825e20382fe2ea9fa2095820e3f98fee809545f203802e09789fa263a3be09586b20839ede566a025513c20e573521f05c8ced3a0c5aa44982fe48b89fa2638a1635682ea0bf91a279382de4b6929a54993064b28e824ba42df0978c762058d7a7de94be2759dc60b750cb32888d53d7c25220395cd238cb6e2384cef22d9fd51cbc72e5178af64874cc335b8f5d104c6fe1048ced2e2ccc22e24fa77e281a13a0ccaa2354d637e78fc534bc9f643248f727d88f5235cb6e2358d2d240d74e5bd836e57545ab16a8d5a54e82fe4c18d622ea9f724c0483f0be944d16acbaa265883e16a82fe59c9ede4c089024a6483f16a82fe59c8baa265967e59695827b7930116ac2fe49585aa20f9f5e2ea48ab25d88a920fcbaa0bf96724c0929a4b686b2328828e49ea1c63e58c9a4ba45ab0bf82fa16a9f5e45a45ab0bf8baa4c0967e0ba82fe46896721d9965a0bf9e4e49ea1c63e98e821b285aa20f565b1dd9e32596567f0ba82fe0be916a6ef91a159ecb5a3f185d289a54f307d94f159cd53a0bf930559acf76599ca0680b565b1e6879e53d56530bf91a5593d64e5ee877e5c4564f1e2877a5c9564b1e687924844d3348c927e4bb8c6234c564725d9dc9240c7865604633240863158ed23a790925d578c2ea46255df0be9151572c2ea46955b30be916d56ac2fe0be9171562c29e200a0a528ac1f628a55872039e81560cd621d989ea304a0f27724913833891155dcbf279a553b2ea82fe0ba9f8254e91a1559c88e7da9dd154edc7e092929a4c0828e3298d7a7db92ea4b689c24b288b6326964e0b3475f))) (q (q (ReplayFast.packedGroup 6 0x1c99e3a2fc88923e59e0237781e20af814e49040c71ae82ea031953653b955e55887b21e69559031c2ea19f80c6600973e60f8caa1ec982a235984d031c67e0318ca20ba973a5ff983a1ec98262359849031c252265879a1dda3be7ce95a678b89ca7db8bca2ed819a00380c602b812a25b8eba1398c6e1b88f3919fc2ea5d0980661985930ba986a0be8f766109f6a60b92be61482db05f8ced0a5c5aa0ba82da4f6931a4ea93d64fd93f27a187b227082964fb879225187250b6c5aa21d85927a1825e1f882860b6893619f942a4f2948a32a87b28818f9676c889d19fc17227d8ca224494264f187b219f49472fc8dae054467f518867e51c491327d8c0a2449e3524dd49250b948e247c2fa244cf863b9889f7d68897763815121dc2ea50494464ec944a1ec879a51045ab0ba85aa79388761ae950921dc6ba79382ea53b956255682ea793955e27d8c0a78d8f7679d956e55445ab16a9e4e4c645ab79385934cf93424c5933a27d8c0a78d8f7679d956e4cc40bb02e85aa21d8592225889e54a8592225889e54488de54f489f266891254b889e54549131c9875647f489f237879a5504897565953253f951a55189f6227828e5a48c0a5644593092899636485d64ee9f8a40989ba27081521cd8c3e26d82ce1648f3a3da891e14186ce3c9487702ea09e16a483f4c793424c688de4c8482b5499405207c7b21e6cc0a1c947934f5919e4fc45ab0ba859a16a8767548953655888de54245ab207a3be7ce89962709f6e0a689ca0928bca2ef819a03080c602b86d225b8eba103a2aa8ab8f39166c2ea50493da4fe88de51240bb02e859a88485aa564958e54a94f627d8ca231887be34a8f967999e36396875727e93b916acd927e29276818459b02e859a16a9339186c61a054459b1f5829e3d69ece30581220968e0902ec2ea02e876655640bb1d5879278c87760928be20a782ea02e98665f398620e6889216647931d582ea51047570a7875678c8be2092877602e878b0ba9cee733877e1c9985a08197851c9c9f61c9477f0ba9cee5e2820661740bb23c9f8a02e8bca2ed8cca1b8967116ad33e4c793424c685aa4c547670ba952253b955e55885aa542413b0ba92ba49092be27d8c0a16640bb265a2d627e820e276813a02e88b91d7c14e58447570ba94464f693b24fe944a16ac9f630287be166dc0278144af67c81aa6d743770dda36a2dc441f01a88750bec9f67ca42eb0ba82f90e6c9ea27c8e910bec4ae0e69f5e0be42ff05ca3c10bec41e3ff89ea23a85aa3598a0a0bf82fa457916216688b6454828e7ef459b0e68cd206984f21d79e0a16647377f48d963ae44af0e687561d99f820bf84ae0be839a7d4913912bc77e1cd82fe1078ffe27a85aa25e839a0be8cae35c89fe334914645691628ba915e13c8866782858a10588ca8178ebe2fc8e363418b3612b477f0bf95dd1d9c39a7d795a91d5c39a7d782fa0bf839a20f889645c459b361856f0599af50e6c2ea16696520bf85aa107856e166839a1d59bbe449929e4b7828e32aa20a3e58c9a4bb45770df85751d5d422166c56e10785991cbc97a3018911166cb6a449439b0e6872e166839a1d987560bf86b24964767166839a59485aa15b8c563598d1e1d5882a26a81720bf925a4b7927e1e692ee34c8b6e22d8f9a8f08e5e25186ca3d091d51cbc2fe48c459b0e69421164cac625b8ac22e48c7d0e6c56e1d9841e16a839a0bf81a24be879a1e192150e6c5921d9841e16a9e4e0bf81a20e6917d164c76610785aa0bf81a259292f915bc2ea164856e0bf8baa27a85aa25e841e4c291a635e824a4bb9f6e4b789c222d92ce8d082ce05c9fd622a8ec60349db28df8eb9164d42215bc2ea2ea82fe15b8592166a32616a86fe4618c5a1e496a646246ff35e93c1166c59215b8baa0be85aa0bfa3265a986fd164c56e16a8baa0bf875656a8e7e46aa0d66ef87924a8456f2ea82fe16685921cb856e67787561ac918115bcbaa0bf859a164872e1d5856d1decd7a239456f31d87660be85aa35a8c06452913a451915209788161df8d2e17886a61ab856d1cbc72e16a877a5788a3a461477b09289ea23a85aa35e9f6e27082ce05c878a498927249b828e329966a1de478b35a8c0625e8c5a3b687923d4928e4a495664a2472f0be85aa1bfd14e28e9151164c59a2ea82fe8c385aa1d582fa1d9872e71f8d6a301897a45f918655d91822d785921bf472f35a8c0625e8fb2452913a45391461e28b5e161859244f8d7a1cb459b0bf8baa1d5893616695aa39fc6b2497459b1d985aa35a8c0625e964e4a08c5a2d7879216649372ea82fe24d85aa25e8c0635a92823b68f5676c9d9241492d124dc75624d9e4e1ac951924dde4e24d4b5f39f8ed91cbccc6801948251f9eee202829e4de8c6a2dd8b5e384872d28ecc5a1e449370be93411d5c2ea1d582fe16a841e3598c5608181a11d5c7567d789351d5c2fe10785aa3a087560689f5a7948f82462877a469475710782fe) (ReplayFast.packedGroup 5 0x481828630f83e60becd9275c42870ba875631242534e793864e9881e4df40c70ba8c4a031a2123dc94d652d94de2609dca22540c74e793a64c4937e1e69e4e1ef938102ec0c602e40f7203824a569820e3d740c703180f609482861ae93224cf931a24793390a1c5be1ae95860a182fa76381520888c3e10689ea4fc948a45b81f65d59f5a6ed8eea0728de9106c8ea27d8ca210693ee4f9a2ee3dd96664f8441b3049dca07d9bb625e942645a81ca25942fb1ae89364fd42530ba82524c99536542955e55689960be8f863b99f5a170955627e8a162ed96721af959d094c2ea097880e094910a441986a61897865118c565698f5e081820e616425320382ea27da2f209489967ce95a628582862ed945e1cd889230f9d4e33a993a6509d663dd8efa22f983a5dd909e4e88e91094c80e09782ea50490124f6900e51082fa3e18ee67d6943e27e898e5739f8a5059ec22ed8ed103dc0c603d85be79386ba4cf93424ce931a3158ca21fd84261c685f61b9866a13a82ea1e68c0a1f2863639d8f7638a9e763498b66106a262739837a6f88e4503dc7f60ba9e4e542955e558955a3288c5630286363dd8f8279d8f0a3498b66170a2620de94a677b9549031c0c603d8252145c51627385ea54095065449516447919e16645eb17a952e54a951e0be8f863b99f5a16645eb31888de54f8206166c756054451713a89ce551959654c906e41c951a564828e32985e60be89f63168c0a3dd8f82823866e3958e6217a8e4a24c893a24b870218e867a2c18a620ea8aaa14543233048c0e622425320a82520c889f63289d8e054897a8bb9dca3dd93d282493d50c8d42a50288de4fc42534fd948e831820622540f7031859a094824a26582ea8b585aa0c8889281880f61dd878a5e097fe23797cd03dc5c2092a3be2ef8bb62e987e657386d203d833e1038552135432316a8996092a2d60ba89fa7e2820e2f28bb659ca2a65668322567834207895ce39987762fc86425e187265e046430ba86423928f8218d980223797d118dc9f678d45ab265824a8b582ea5e2986a44397d660198668bc828e179877e30286fa27e877651342530ba8765031c0c609485be1f48297364884d094dbbe0ba950a0ba9bbe5579562556908e2609549031c42603186361f495ae1c682524c79342318931a4ce9bde0818151094cc162fa40c70ba944651293da510908e260943102ec0ba16a829603186ba0ba975a5e1978a5be828e1ec89f65e09776)) (q (ReplayFast.packedGroup 4 0x3e085c279d8f0a40b8b66898837a4709dee4a9413b16682ea0b992661f08139166c2ea86340bb02e85ce1668d8e87d863b0998641166c0ba14585ce02ea32a16645eb17a91c203992a517ac0de036960d166c2663ff82ea031863a16645cf02e85ea1734643054822207b9bd517ac5ea19082f6496464317a913227d82f6763815207b872e49545eb17a82f64c29d8e054930218ecc56532463349f88de4a745eb0999d8e054822230fa401173c0ba17385170ba8515173c5ce0ba8599173c0c67fb82ea106459b0bd92b5145c2f6490413b0ba813a4ad441b0bd92b9031c2ea0bd92bd02ec0c602e42872db817e81440c733484f27d780c60a18d8e16f95c6106a1ee20f441b36385be87442870ba94424f6944a315a32a094c20650f40c70ba80c64c993164ce93424c68c5606993227b68f9676c9f5a87d8151031c0c63639efa24f89722638152088811a6f5863228a81f653c93d64f7934e2b899c9031c2ea4ec94424f6944a31580c65049eda3e59db27d6a32a50f40c779386d502ec0ba03192060ba8c4a0a18f721068756094441b0ba8c4a6ef86ba14542874e793a64df8ef23dc40c702e80c6173425352d94de59194d1031d20603182520ba8c4a) (ReplayFast.packedGroup 1 0xb9917104ec13a0ba82c504ec2ea04e859a34e837a0ba82e64ad92861ed87990dec2ea31282e60ba92b6315879a30287761f186364868f76))))) (ReplayFast.packedGroup 0 0xdec2e602e42c7))
set_option maxRecDepth 524288 in
private def tab0 : List (Nat × Nat) := [(1,5378642594998538279),(2,7154040715702963204),(11,195),(16,32126883471),(22,13491068016645),(24,3698763702738959),(25,32927468164),(29,55399466),(46,8949217211996190),(49,34141699097),(50,7614279934628007),(51,14871642861223),(59,4758337853920645636),(61,3843905249899789977),(65,6697835918612127),(66,44118153),(67,34426678959),(70,55673513),(72,3429327725530789010),(74,40704644),(78,2347282893571645003807),(84,55673428),(86,45164173),(89,88205),(90,23123008132),(91,8811239545853579),(94,17475986558991),(103,45694095),(104,55617552),(105,66418349),(119,4403268670215775896),(121,12528182637079),(126,66975412),(127,2237906735346757653),(128,14867740567176),(129,8812364343861),(131,15146913442949),(136,28501422229),(137,10351840516657191),(139,11089407459731468),(140,17411578094746),(142,13288004476589),(144,34407002261),(148,1002915324499944882072088),(149,49888915),(157,22588232324),(161,1182883606523211701777),(164,3176314563976243212),(165,50691248),(169,4511847916955588779),(174,16795902683661),(177,17475181231640),(178,1118157802722487996950),(181,14595018807467),(182,11757019470257681),(183,34281451167),(186,65),(187,45154860),(188,8917752445228682),(190,16793489958972),(191,676481290659013052632126),(193,3699591022661129),(200,8954164760848949),(202,4276848191599835144),(203,16246155302925),(204,20075359784997),(205,1025597568283200200196),(213,12392635386500),(214,15692245061797),(215,15691170269828),(216,15692244011652),(217,15692245060228),(220,4403831274281687125),(221,1164148211437266816518),(222,8949217211996177),(225,8139638313653380),(226,12530342776454),(227,15829952975015),(228,15828877659782),(229,15829951401606),(230,108637),(242,23801450149),(246,31319215759),(249,7471479506922028),(252,16035843758245),(255,31320001161),(260,63240340393445830122564773761010906125),(262,17343110479897),(263,1081100529051486138389),(264,10492234943714826),(268,1182384384219665763208324),(271,8812267649719962),(273,12805221734026),(274,16105367754923),(275,16103756617354),(276,16105367230090),(277,16105367754378),(279,28635639949),(282,16241463466029),(284,11841130011273),(285,3970782160059717797),(291,8597104271353901),(299,3175539672419934733),(304,4620602807860418189),(307,31853726349),(310,8808968173212826),(316,45152300),(319,310080955790626680631388362378),(320,63820456),(323,17345809541648),(324,3176526907431739439),(325,25817016345),(328,4185192348230111782),(338,17557474601634),(343,969752721797568010761),(345,25679448719),(346,4620675246253515943),(347,17615305078796),(349,1144947401774976614355618),(356,1201808839678965645601327),(358,34141699103),(361,11842315641361),(362,161304052226441850121364340538428),(364,10313425657288744),(366,10383794401464336),(378,13216704901641),(382,12806297577106),(383,13218340175924),(384,16654588274322),(385,5480285985354817551),(386,16655125669522),(388,66410540),(389,13150429730447),(390,2365009096892586424373),(392,16791486146613),(394,6203878971349033),(395,44111497),(396,2327646843779058526736),(398,4619158392362006553),(399,28368791731),(404,33887184549),(408,7755433906367141),(412,8949980942916654),(413,11760318274625041),(416,9024753373904034),(420,23116929049),(421,29046173351),(422,15147331840677),(423,15146520770219),(424,8319476780027949),(443,8316592448919611),(447,34271477401),(450,7755020111804075),(451,22587183750),(452,7755020110751403),(453,8918918933338283),(454,25550480554),(455,25801293855),(457,2310320030674353212),(460,2310108439505037849),(461,28505882265),(462,66959513),(465,9024609486721189),(469,55935641),(470,620167088392958849333939336),(471,6766952913576461),(472,2093335253306593809),(478,66940575),(479,2346562317775701867641),(480,8949636802314815),(483,1533938089839831048),(485,11840162643480),(486,2310320030660196405),(488,4582214044959669800),(506,34276210352),(508,25811284032),(510,25146769038),(511,34274635441),(513,17626474051247),(521,23129574037),(523,4259608400108016808),(525,25811300416),(526,1126334332071501910554),(533,6556685844697253),(534,25546276491),(535,4477021459099733),(538,37033097),(539,9293627406424585),(540,11406963394220548),(542,59877573),(543,55675524),(544,59869828),(545,55675557),(546,31865277060),(548,8881056112503360),(550,572496795310984970644500),(553,4088545417140809),(554,2996110820121608),(555,4256332460615293452),(556,34426674847),(558,61445770),(561,1946807060977882754225220),(562,11687544348772364),(563,1182847226775824512524),(564,4088820294521356),(566,23399046797),(568,11760318273576465),(569,34426678943),(571,17349985290412),(573,16661580728482),(576,1718832164550442772519),(578,11970670340647492),(579,45656344601),(581,12527379213848),(582,17418832677012),(584,28635639945),(585,16796599290004),(586,16797136160916),(591,34007774879),(592,17556010027170),(594,21243958409),(595,17337741799441),(596,21237873689),(607,17338547057168),(612,15146924716692),(615,2310319755123800664),(617,12390752086046),(619,20080191621641),(621,25954172462),(628,10946970984077),(643,8313149337131532),(646,72327),(658,23123008137),(661,33864349721),(662,12675254495530024),(665,7009926146103710212),(666,12389920554520),(668,24199113355),(672,61180557),(677,17338554447896),(684,17626477220583),(685,16042699105430),(686,185097),(690,16448426692230),(691,3898510775968148617),(692,524607676662008246438916),(695,8744182524478),(697,34426684087),(704,2183901960995908116),(706,970258039749507813892),(708,23376050819604),(709,9291426235685385),(712,17553049613983),(713,5569582465032719),(715,17273598334602),(716,27291900075),(719,20218437193225),(720,7499696068109),(721,8989434124272802),(722,8530935482505890),(723,1211263484088794374298274),(734,16662251265698),(736,23122480772),(738,4620673727438872226),(739,8988677133917858),(742,28635650213),(756,44101672),(757,16241463478317),(758,17556413734078),(760,25140474510),(761,8348335192676360),(763,4545196082710716943),(765,17342319854141),(766,31480333),(767,8326480686645),(768,32944007348),(773,25953123987),(774,34291942047),(775,34426185429),(778,4566279105339288226),(780,8072368540183188),(782,34283291289),(783,33887201460),(786,25814925356),(791,2291985805262741009),(793,9024754457600175),(801,1182775522678407211540),(802,7472301440264725),(805,23795670665),(816,17557479589026),(825,605618033333973109749845),(827,22962928652814),(828,12530342776457),(834,34426185964),(838,31320526470),(845,6885977045511994415),(847,24199063583),(853,3031980833195172361),(856,8917482270710434),(861,460276575888292072804394122),(870,7081983121665035268),(871,34426178229),(872,203559),(873,16448428265094),(874,23391443593),(875,8600133710196882),(876,221977),(879,207625),(881,171793),(882,6802149252033576),(883,101029),(884,4620287241299982344),(885,850138490570293909512),(886,41492109),(887,213789),(888,174877),(889,3357094069227513374),(891,8671190059659923),(893,25953919105),(894,67237623),(896,201509),(897,203557),(898,23398784646),(900,32122936969),(902,34274632863),(905,199467),(908,10281059184822788),(913,4421843539809621160),(915,25550470798),(916,4263158245251625),(918,8881054496123422),(919,215863),(921,64080085),(922,17626469332639),(923,3357094072058727044),(924,23391443590),(926,208751),(929,8174891275718697),(931,201541),(932,55617612),(933,6849948455055694381),(934,23381431069209),(935,850138279326084241416),(936,8348335194249224),(937,66945695),(939,213837),(941,13284240077358),(942,21380802696),(944,51714698),(946,8315629703600772),(947,217935),(951,1182847719083229604372),(952,34288006815),(953,219989),(955,6768205724679711),(957,7516303143849202714),(959,7732475925962986522),(960,7083676930625537058),(961,208745),(963,16448427742887),(964,1913118077396995599),(965,12530075127439),(966,6556823552086183),(967,9024608411929220),(968,203625),(970,34426680991),(971,4511953470075001003),(972,32928518309),(974,14592733948559),(975,6597816280586419758),(977,4439156311382626948),(978,15147331818117),(979,59869845),(982,25953123982),(984,4512205824620052),(985,50686601),(987,17626478013678),(988,45125676),(990,17078481493),(991,26488166565),(994,4620674419600751778),(996,26130613856315),(1001,67151888),(1002,17613566848142),(1009,66450605),(1011,22590074920),(1014,2292234987869616190),(1016,8386755707362986),(1017,11978426819087),(1019,4620673727434933407),(1020,6345304867675787),(1022,13217237851665),(1023,55652436),(1024,24199113353),(1026,104107),(1029,31319214733),(1030,64309897),(1031,67218073),(1032,31322889383),(1033,34409627289),(1034,3501490389229839492),(1036,61190793),(1037,45664479769),(1038,50691753),(1040,9024747328854187),(1042,2292234982895410702),(1043,17477328719897),(1044,11971292707461705),(1045,17340694543887),(1046,66945719),(1047,2254039801739206746124),(1048,4547099897441323572),(1049,4547100722075044416),(1053,8954165164278288),(1056,8319272911983756),(1057,44112521),(1058,8597103466047533),(1060,16240656586797),(1063,34141699148),(1064,12874072011406),(1069,17626459618958),(1072,4566244124840243339),(1073,17209454072986),(1076,12392095836200),(1077,16723036162692),(1078,17616384369796),(1079,75405),(1080,33887211220),(1081,4477021452531255),(1082,12392635386505),(1083,16860476164749),(1085,28639844517),(1086,4512205824620057),(1087,28501420683),(1088,4512205833284155),(1093,8213655783559318),(1096,6556273527832214),(1099,31332584085),(1101,4263158245241868),(1113,4263160526952986),(1127,4477021452532795),(1131,28501427861),(1133,17419637986458),(1139,3068292482136298511),(1143,17350252669096),(1145,45686413),(1146,1127200186143159366668),(1147,9019315931119661),(1148,4620602807860943019),(1149,10915890115400217),(1150,66936479),(1152,23397998217),(1153,33868019756),(1160,9020688173170756),(1161,15829280312975),(1162,3175539957498389006),(1172,8812202962793613),(1189,6202088480580111),(1196,34013020853),(1208,34124356109),(1209,16105367230093),(1215,23130348169),(1233,5005534751367688),(1234,6202225922679304),(1242,66942623),(1246,34274628767),(1250,9019316742717485),(1251,4421283068725254309),(1253,8174470607165965),(1254,66418220),(1256,8813170436661),(1259,17418833472196),(1261,9024617007642290),(1262,57770649),(1263,3537026258465480749),(1264,17626457521817),(1274,7444104398663094806),(1285,15147331820165),(1286,2292126543291641391),(1311,17626460667534),(1313,4293630996130062383),(1317,17626199062197),(1318,4185544604816269357),(1322,4293417954743442986),(1323,17209580414122),(1327,17626474049183),(1328,9024618080593066),(1329,4620001231375464493),(1331,8879680917633588),(1337,6768202503454263),(1338,32791930933),(1347,4223403268374352037),(1358,55929509),(1369,28391767314958),(1370,25953132195),(1371,13449174320455215),(1374,2363746079900447283720),(1375,6556273527836837),(1376,29216401035790),(1378,17205013863071),(1383,15147331834021),(1384,1182883749941030968846),(1387,29712021162),(1389,196431),(1390,4620673727437030559),(1391,17626477190815),(1393,17618136293023),(1401,56971401),(1405,923853091921182337554),(1419,16034633436815),(1420,11560988717577),(1421,8313149345257996),(1423,22588495497),(1424,8246431608559242),(1429,2256062974486942220),(1430,15147331835533),(1432,62229124),(1433,7444245411029359130),(1434,6867784658725935642),(1436,16246431111844),(1438,8914451360469668),(1445,15692245060237),(1446,2365785584796439774370),(1448,32928516757),(1449,66942639),(1450,34276210351),(1492,4546044365341223988),(1493,4547097972903799320),(1511,4583128694741332597),(1588,34410421919),(1619,22825489696785),(1635,37031556),(1643,39918217),(1644,6203878968185385),(1649,4295601049061874729),(1651,34426178245),(1653,44911245),(1655,17548074106521),(1659,26486067365),(1663,2364358781392341983249),(1672,64072388),(1693,6274522591290413),(1706,8316591367289901),(1716,15212554837677),(1717,4185544192499415597),(1765,4477021461195289),(1766,66955969),(1775,25144671897),(1784,17350255041204),(1788,4259643996797228708),(1794,8174891000975405),(1823,34274623129),(1824,34426185901),(1841,17350255041236),(1844,28494080647),(1851,8950049109503552),(1861,28494080651),(1863,16103756617357),(1889,39131786),(1891,109249),(1893,13238136269205017),(1895,8989020060222626),(1898,16448965138058),(1899,17626474052795),(1900,213845),(1901,2345984652560332512798),(1902,8847113526539938),(1903,17271987721866),(1904,10281058111080964),(1907,16311526184591),(1909,3697732239499279),(1910,10383794401466408),(1911,199463),(1912,64326276),(1914,8670227165945479),(1918,151333),(1919,16104159270543),(1920,64072340),(1921,13449243309407287),(1922,20412903437),(1923,20493313791503),(1926,23130348164),(1927,2236207379967984883362),(1929,23124581002),(1930,34276210359),(1931,25543126155),(1932,25550470809),(1934,26267918594622),(1936,26268053304887),(1939,49114783),(1940,215893),(1943,98985),(1944,195413),(1945,213885),(1947,13449243309403679),(1950,16309915047562),(1951,4477021452532756),(1957,13081847360170),(1959,34426189044),(1961,12806297577109),(1964,34289608370),(1965,8989294401258658),(1966,13080902530100),(1967,17626207205563),(1968,15147331832453),(1969,13484350219510806),(1970,17626207205531),(1971,25953123990),(1973,16035842445477),(1974,13449243307570735),(1975,129752),(1976,67238616),(1977,66976472),(1980,37558921),(1981,11056284949048885),(1983,4403685648710793228),(1985,213819),(1987,67237592),(1989,34291936927),(1990,23381431069204),(1991,29712021170),(1998,25543128217),(1999,2310249386641496649),(2000,4512205833284121),(2002,66976469),(2003,34291155631),(2006,45665790517),(2007,129689),(2009,11565312316038),(2011,67221657),(2012,67238553),(2014,17626477194911),(2016,66976409),(2018,131285),(2019,8918308121838754),(2023,8918925657080994),(2024,24607800974),(2026,6768205443399741),(2029,8989294794986146),(2034,9997661137810452),(2036,55675529),(2043,8744182508057),(2046,34426180325),(2047,17626476149947),(2049,17626476148383),(2053,59869837),(2054,2310108442728114708),(2056,20437602950),(2058,55675533),(2060,34019314308),(2063,64334021),(2064,16310720352421),(2066,16787449358901),(2067,4547099900675140149),(2070,1182775522678407211588),(2072,4620567072915646524),(2079,8735306836502),(2082,16448965138603),(2083,1182847685961388684853),(2085,45172365),(2092,12390752120884),(2093,8878852511131673),(2095,16103756617349),(2097,8949357888204312),(2101,17479206497808),(2102,12392635386509),(2103,17417874248836),(2105,16868808157349),(2107,12117487982637),(2110,17409695369356),(2111,67221655),(2114,1071571583011992658964),(2116,24979724813),(2117,16860476166309),(2122,32946890917),(2125,16241461893165),(2127,25952075406),(2128,32123213455),(2132,10351839440555526),(2133,20218434833935),(2134,12674015933009960),(2135,25680493711),(2136,2346201817042747686455),(2137,10351839440555529),(2138,17556665624210),(2139,12805221734031),(2141,6767365232016911),(2142,12530342776463),(2144,16448428265639),(2145,4584536900700790336),(2146,15691170269833),(2148,4582212389222776336),(2149,16036109831814),(2151,31317904009),(2152,16036111405223),(2154,16860072462989),(2155,16034767653517),(2156,12805221734029),(2157,4547100727991107624),(2158,15897598187146),(2162,4131889198145559180),(2163,55937172),(2167,2254689023221767112716),(2169,17626205108411),(2170,4259643996797229732),(2173,66431681),(2175,1182883855705276723260),(2179,66421401),(2180,25953123993),(2181,34409627278),(2185,22585610886),(2186,22586137225),(2187,4402422449830132796),(2188,4402421487757457456),(2189,61723304),(2191,1970409671077994240973338),(2194,22592426628),(2195,23800386180),(2196,34283291323),(2197,17626476151483),(2199,17626474054331),(2203,17626478008540),(2205,16310720350869),(2206,16311526185131),(2208,17626474052791),(2210,33887213268),(2211,34291155639),(2214,23667754636),(2215,16311525660298),(2220,11978432912006),(2222,30645766805),(2223,34426169541),(2224,34291182829),(2228,2182738192483231761),(2230,3898511325723962502),(2233,33887185059),(2234,34291955885),(2235,3507191623460580272700),(2238,17626477223095),(2241,12392635386517),(2242,8881055292492346),(2243,66942647),(2245,130773),(2247,1755617390109824455814),(2248,34426681007),(2250,129749),(2251,6132530270970383),(2252,62236869),(2254,15147331820170),(2255,12875151531693),(2256,17345794837008),(2257,10066998415078414),(2260,16317309628629),(2261,49903267),(2264,34013014676),(2267,14592731589266),(2268,16797136145044),(2269,24201998485),(2278,6415521380318736),(2284,5216919218313740),(2286,17626476174523),(2289,1211162135224064717707938),(2290,17273598859435),(2292,66976500),(2294,1182883750150548780599),(2300,13287060957224),(2301,9024747865200287),(2304,8595174071760949),(2306,45688463),(2307,13150431831698)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check0 : fits4 (runProg 6 (evenMask 217) (s24998,get4 s24998 0) part0).1 tab0 = true := by rfl
set_option maxRecDepth 524288 in
private def after0 : Store4 := carry4 6 s24998 tab0
set_option maxRecDepth 524288 in
private def part1 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x61847b70ba984d1e0c7821ed47273578725317df8a0544b473158c5d267c9e62d1498b2628c561cc8c0e2674d2f2b192b934ac2e64704d270ba90f1346c2ea5554d070ba928533ac2ea4a94a972958a95332c2e25654cbf2539301326c2e64d04c6f0b891a12fac2e65634bbf2ef929648a4bbf07381be072995d1e3c0e61e347b71eda1625f54bab4af8b5f2d7918d1edceee1ed479f1e793392e9e1423934b930bd94112e0c6b24994b6f09590291edd4e6548479f52387b650945931e785912dac9e23754b5f1ed92852d1c9ee3a44b072b092b92b5c2e65564ac70b9955d2b0c2f65114abb279a2ed2aac2f651040db2aa80da03894512aad2ca03991692a3d6324db4a6b2798c0625ea1fd28ec6ba03e44bf2c784be2a4950d28ad9ba669861e680487301588710c8c3225df49cf0ba91c1251c8fa32f8d4a350894513bc4ee24d42a72c782a689e49b3008a02126ac01617e444b1f387de11245832528581266d8f2648848a62b42a732e82a525be23207289676969ae22419af1258cb463db481b1299af51dfe17a860877e52143932878a222068391256c65a342479b0038b8112bc79a12b45bb14185ba2cf4957590884d254c7069034947276870a04f9da91e1d34a1e181b66d749370ba9219144d03209d8ab513bc4ee14449334ae80e260a48972259a3a06d997124bc35a0d58a2282f448367a9a0e1209971030c0c2382491f472962a0379361244c0c239c489706b81c26644523225852123bdb7a68e84a66ce48df70f9d42235c4a66b748d30e2838e008a1b922fcd468eea3c914eddae8f28d4d0e5c7ca14e8f8a0e5489722583aa0ed99b9227d05653e48977119a0a0e99c9121dc7e68a08d5225680c921bcf46042483f263959d1e5c79641d8d6a359930912bc4ae6af400b0768009115d0fe115482b7e28c41207c45a11245a71698ffa16895c113fc02e2df8b7676784fe1a0481b008844d204d0423c3456b00b8b7e2dd89427679eb623e856913dc19e801804113bc4f66d684ee6d344f713d91cd1e5d2be4ae8d5e4ad43772ab8375065c1961e59de91f9c9622718d451f2c8128a047b3255895a2b596991e6c79a65c81b2664479b06e81c668e479702f81951e4d93e64b8906635400738980051e2cb3e1419dd91e1c1ce4d1477f52a84fa13d9b7d1d9c54e213475702da2251cbc50685447033808e3e06f85b51bec54e40840ef22880ed1b8c4b674746bf02b810103bc05629780ee2aea159181c1ba181467f21b8aba2ba467b2a3a01519bc0866638d19194c1c26854643206a21518ec24a3ea46374559432038935917dc5f64ca80e24c3461b451818245845f70368d55173c5ce85d817606092ad173d18e554817e53b45ab1fb884d166d32e4cd88664ca45931e1918915bc14a05592dd11cc2e64ce44130b9933d0dec2ea27c89f660f42bf0a389f679087aa3e58dde7c19e6610482bd03dc2ea463814e55340c703d826603182420de80c603d9bd607b9f8a0ba863a5df437b03180f60998379031cd8602ec47203180ba116856e052815649245171f8884d11cc0f609980c60dec1ea0909bd5031c0f6364851609981ea031822230f9bd20bd850d031cd9203182ea0bd837a7fb92b5106c2e225442534699fee46841df28988ed04ec7be78140f703d80ba116813a077a20e36382524f8815615b4253363a20e87d815208881f61169e0a0599a69077c1de1d5845a36485f6059814a6bd41df7638c3e088815236481de4fc93ee4f893de3a59e6241441df07d9bee3049756522413b02e82520778139094c0f602e82522659ede04e43235dd88665dc42fb0ba82f904ec13a0ba889230f845a0ba81666bc82fb05281564aa413b1168b9a7e28bb62f28139094c2ea4c994424f68c56094a32a0ba93da510845a51189f6328879a3028cea1dd8f863b99f5a50f89fa26382567e28dae2f28bb64e3813b059a13503dc0f6166813a0b1420f2ce88d104ec6361d582e617340f702e80f64fd951a0ba978a884976e116a20e5ea824a5e9925e052813a0548c3e5e78f626bc81e211c8eb904ec2ea1d5978903dc0ba08380f604e8152106a20e30fa20e0c882f9106d48e50b828e4599469083c0f6106820e04e815207d8592884959225e8ede26c916655c45934d0948e793a0c6081441b883893e4d0420f565a212524413b76380f70ba944a0ba95622659ede0ba986604e98060a391124438592610974245985aa03d985d04ecbe2793824a11682ea6199f5e1df986a27e9f8a083984205a81562ce8bb66ba40bb02e82e204e437b7e282ea361841904ec0ba04e81de363a20e87d861a29a41df7d782ea0b9915504ec0ba04e837a07780ba1d582e617dcc3e364850e75c41df34f813a1e582e6077815230f822207da40252297566f441df27e898e45a916e1e687761ed87c61f09152451914e16f84261c685f607786526f884d50dec0ba0de86370b9925d0dec0ba04e82c60de8756173c6ba05493068358205) (ReplayFast.packedGroup 6 0x213877619c9f8a1df81520d881ee3b8836e71e9ba21959cd26fd83ba7d999d10afd15249892a24a682be48542970e786da2658d927db9f8a21389ba0548c3e1dd867203282961d48ca60b2859671e9d0e0db8c125d442cb0a38c0a20e84190a5ced20db82961659c8a7218cda71e429748f81f63b642473608ae616a82461b182963a98a950a5c2461b18d823a9802206782961d49f8a0548f661e185e2461913a468919a465919208d8c5a30182c9178c39e0b89146453861a1df836e6d345bf00d801a057a2990a5cea60a585730bd82e64c8429746282e245442473608ea60089f8a054824610c82962fa84560b99515115c28e1d08bfe44d814e5f7443338d93010a5d29e0b99541091c39e1b689963609f6e26e80ca7e28c3e0548ea6008819e09182961d4841a1e1827a7f4908625b441b30f923a483850e3b74297541976624096f648f8c0605d9b51091c39e1b687068128bb288d845620b423f3379a25069cd8e2134023069802108ec6568dc4197021886a3a140670198ec9008c2461f484261c685be55a802217c864613484d608f8d925718dd9008c29608e802209187d2109871a16f9e5e1b69e4e3f8868a1a18b6615c8ff206581522138d5a1068cca32f898a82d441b52294924e893f108ec24616f823a36495c50b1c92a4fd423f15f8b562de423b0a5802209187d2109871a16f9e5e2138d5a08e86aa3f8868a1a18b6615c8ff2065823e0b1892a82c42c705482c624a89e508fc15208f82c624a93ed0b1c97a217419723c898e065423f39f80b908ec2460a5802279786da08f841a08e81521f485be2138d5a0bd8a5508fde5e1b687d216f884e35684261c685e20b1933a523823e50142c71f484261c6864a0b193410a5c2461f4842656b93b9008c2461f4842656b85be55a9e5e3a98cc63609e2a30e9ffe35380221b68c6a2e38432872424717582461f58295295e0d67d049e70b895191f1cc566e54253054892a4ea82524fb47071db8c12812993e7439d5a09e80ca0ec83c667842531f18add091c7060bd87060919e2a1aa82e246a8252460470717582461aa86ba78a87ce1c1492b0548222813462b45c916e45a862a1f6cd5e03147072138d5a02e862a0b9931a1db933d18ad14a1db916d0e2cbb23a1436345b892a45a42b34db93762b79371091caca1dd87da2119f8a05482461b1824e0bd88467e281521dd82e60a0d3424cf8ade4ce424f09382e229591aa3de91a1093d17245b8ade45a42472b288461f69e5e1b689960ac82468ae808e2878a264368c7e2c242477978aca1f686da26588467db89ba0ac836227089be7e28c3e05488420a0824e09189e60e28bbe14386290e2c4ba021838a1ca462b3bca04a07d92ee48c91a60609b2d0d8c6da01e83622878a2631f8f450acde5e1b689962b288467db89ba03289de7e28c3e05488421f68776067862a0ac90fe7618bbe139850e2cd8bb23a191d64748fda47642b30678c3e0ac819e2f490d2303a04a07d9b2e41594b10accc3e3a18bb220b87061888c3e3bc8eee1e182e616582b23969bb518ac27a42184d21c1862218a90d1339dd9e7ff4acb1758295279cff2064438b4358601009c38e0e28a36009860124ad14e45c914606887be2b7467b48487c6461464b16f842608e864605484d62798b363158ca23578c06339423f08f87c27b19e6d0afd1f61ef8e5e3e69e3900ec76e02e402300e802200480320af44332868aca8c7423b16f87d2109823a6b4864e192864624a84d619e84d10afe35610c41e307886560af4f0b13984de0d39e1d1c3c0261c34abb0aa8ab9059c45a0594efb79392653b2ceca1394ef349792563de92593bbd7025c28f7a5c14c0b48e927e49e8c0a4a04ed33b481f65d34ee349f927a46792813b7c36e7264edb4a692a279f929d3b4d7b25ed9e7e5ee49d727589c2845a0423454ebf0ac82b669a463318c93093a8d38a13091ed3a5c7426004c0b302872534dcc621ef8d353a0d3d61d493f139fd4921db93f535dcd760484e770ba97fe1d48d3139cc2ea5fb875260a4e632709ec92d7c80a2d74e570ba87721d2980137bcb5687a4ba7860a1a22f342930a484862419a811dfcf1a1df4b5f3b88ba64de48bf8fd88bd164c5922d7478b0eb8789258cd6e25847570f78755189c1a659e441f189841d20fc9fa20f45a711685a5204c55620440ef0f180ed07fc62607f4d1b0548d19030c552030491314f89112c2c8fe37b49a30ed8b09233c9a22334ccf05f9049157c3b6157443f333843d393e0ee8a7a135392c2ea61a496b6ec9d1a2419d2122fe08a448896a22f4207316820538dd25a4a78bfe49f4e2b0bd93d9389c2e64a94b6b21989760538b6a65381b637ad5663aa4de33a8997d377c2ea0b99509375ccea36bc2f650c48370ba8835365c9762da4d6725d80e22da4d5755e9989083c1560834d4b5998eaa2324d437db9155243c86607b890e3789fc934fd6664ab4a6b3578a6934ed6663aa994d34cc2ea)) (q (ReplayFast.packedGroup 6 0x98cc6209844e30ba96f9137e0420d580860bb447732ea3c911ac76a03143e71f595ad0bbc46a13780b9081c4e242480bb0bb857202e8612481820600e82e6478420718480ba15c82ea3129b9a0ba8c4a36092060bb8c3e0f99d720b9876e47840bb18485720bb920608180ba00e84f21d494b6793965d081c20615c82ea31281fa11da28e52e44770ba8ea6312420715c82ea312866a18484f216a86120ba8c4a15c866a13c859a0bb820611d459b3a994b513cd2060ba8c4a0bb80ba00e8752597966e52da21213c457315c82ea312859a16f86c613c45d71f08add13cc2ea31285d64e0967613c8c4e3159682360a25513cc4f211d82ee7d045d711d8f7213c85d63d59db24148e9a4e445d731684f211d8c0625e82ee32345bf0ba84763dc84f23018c4a0bb90fa3e48f863b990521b1939116acea6535459b0ba8c4a1a486c64e745730ba86aa312455736498d111dc4760ba9d8e31244770ba815231244730ba97fd115c2ea42b44330ba907d106c2ea52944131049a3212a9b41104c4a21279a410d8c46269489066ab42cb124847a6e9890672d42c784da1b22f542bf4b89af10ace1367868bd50a5d9ee198428b3df84750a1c28a8d1422f2808b4d079c1e608b42737b0941613942631ef8285094d9fe35581ba0719a45093cd5a36080b9079c1e645f87be19e422f4a091aa1ee923507dc1fa7d341e71f08679078ca220d08ded019e2e653a402326a8e6d007de5e078801e008a20e01986aa46e82f64d440670088d8e883801e08b86d9008c1e20078022019824e07981f61aa825107dc01e0788022019824e09c80c63569f8a093801e00881e201982720318d5a0798266054822207b82e207d42530bd91b907dcc3e1b69bd207d8e59079c1e61b186aa4d441e709c80c63569f8a0798152094892a4dc42531ae8dca57e8a6a57f424f00781e23a9905a52782e646e406758195f201986aa41695d65809fee58241e379781e287d825209381e2363801e054826208d904e3188a0a07b8bd20bd91c62268bf27204263363a20e44f93764db8fce175884e4d789b62d19365094c1e2883801e3068fcd093c1e2007802246f802288382f64d541e3007824e09482621b1829605482b20af82b241381e22f442b31b193724dd936e078cca61d487aa1c98d5e2fc9e0217581e10a5c2960ac82bf0bd91d50accbd20bd87c647642974dd87aa0ac426309c80c6356826231742731d4874257a42632f48bfe09887aa57b42632ff95ea46795ed094cea600782521b18fcd094cd823a9824e0079f8a05490d22ff8bd1093c01e00891be09382f658296064d596021b18d5e00e95d5093c01e00891be3a982e6528422f3f381f71758515079d34e1ae95d1065c742031406757c86ba4d5401f008839e07d81961b186aa27f8d8e1758b5a3f185be08b8d9e8ba9c8201989c632d8cb20548bf2196800e005801e294a1ea8f195c62b682622ad8972094829607b90363ba9db236c8f5609380da07982710a5c9160a0829632484710a5c39a3d59db20b9859a24242834569162229915d094c2520bd945a51a88a651e42530b29171093cc56324419717581f60e780223638b5a3f18d0a3918cb632c822e84a8c42019a0fa6fc9ffa0048196091c5562f3422f2d6883e59c41f71758022091824e07d86aa1ae822e0bd86ba094851610442531ae86aa35680ba09487420bd8e8108bd16e496929e1d080c6356851625f41f709381f61b1822e36482f61b19f8a0549466515814e0388d9651d42530bd942908bd27e45b82363649f8a05492de4b381ee1e341f709382460e780221b682523649f6e7e2884e27781521dd82820a3829632a82be5e897e6621874207d9ef6053822d0afccaa0a388ea1159792053906235297950a5d88a11597a90a0d76a605980e07da2d26024253496863210c8d5a317424f0918022094824e1aa86ba1f782820a5875237d80c50a5c7de21386ba1aa8d5a02e876e0bd93d50a0c62a0a087520318d5a1458361093c25209180220a5824e0af8d9257182f61b18c9a1d49f8a0548a6a11c42bf093802209182520a586c636495c615c424f008824609482961b18d925719f8a21381521dd824d0a5c9f60a582be1d480c63569f8a571884e05487760b18ade0b9952a5448e5a379a07e07d893a84242c70b995325468bfe56442bf3649f8a571884e05487760af8ade0b9953d0afc2e655142970a087520318d5a7e2884e0548c3e14387763028ef2179a04a7a99d350a0d23e4a8929a1db87d9094c24600882961aa86ba0af87520318d5a145841a0bd87520318d5a16a87767e281520b182520a045ab1788d5e1e785aa4f145e34d093ce1eb85ab1659cf9106c62a0d8c2ca3578c6d0b2c2e246a42bf3649f8a213815224a87765db8ade5d94297091839e00882961b18d920af82ca1d4884e1dd86727e285961df815271e82f60db940e46794050b2c84e1dd9f8a05482f650b8ade50942bf36482961b1839e0af8752) (ReplayFast.packedGroup 6 0x29788a226846632038661116c45a3cc4acb11692e511dc45a11d439311683912adc45a2d741df11681dd137c45a1374297116a0d909cc45a0a540bb09c80b900bc02e02e428b11682890acc45a0ac41e307880b92a5ceca02e401f00780b92a3c45a3a84a6b1168d7522fc45a22f492f116892d14ec45a14e479b11687990a9c45a0a94a5711692fd294c45a86248131168811293c45a8c1461b18680b9292d67202e462718980b928ed58a02e4a2f1169e7920bc82e02e4a2b11690e9130c45a1304a0311691f10bcc45a0bc47171168715279c45a43d49df11690ed275c45a292415b1168159041c45a04149ab1168f2d0b5c45a0b5432b1168329185c45a185498b42080b925fc45a8a748571168855209c45a20945e317880b925cc45a7b548db11688d91d1c45a1d143f311683f125bc45a845496b1169695258c45a5904957116a3f524ec45a2cb4927116a3c915cc57202e491f116a16d246c45a2cc49178cf80b9240cfc602e48d38ba80b9233c45a89d48a7116a27921ac45a786485f72080b9212c45a8674847116a1ad20ec45a55f482b116a089206c45a850416b11681691f7c45a81047db11696a11f4e0fa02e47cf1168f151f0c45a77f47b31169e251ebc45a67b479f1169dbd132c4ca02e433f0cf80b90d2c34a02e4367116836512ec4ba02e44c713180b912cc4b202e44b712d80b910bc42e02e443710d80b910ac42a02e433b0ce80b90d6c45a0d6435f116835d0d5c45a0d545df11685dd111c45a11145d317480b9170c5c202e478f1168b61114c45a114444f116844d139c4e602e43430d080b91dfcb5602e434f0d380b9134c4d202e442710980b91d9c7762b7474f6738c26688467b19e80b909ac86627888ea36588ca3aa8eb24fa9e5209a8b11020c0720209a0e09bc26e6f3473f35e85f11c1c65619689251bdc6c21bac11a112c45a2e6438b6c79b123209b21069c1a600780ba0e2849e124801688386ea1bd99b5069c01e02e8016051a0ee84d8b1e1c1844a069470736380161c1873e3a1a20e00780ba005814684da0ee2c7963e255473f005801e02e814683b8766234470700780ba00581462eca1351bdc156247438b363838a051801e02e801683ba13626689fe0a995c68838fcd1bae20e042438b00780ba0518016266a0ee84d89fe0a9801e02e801683ba136883884e153810a0e2468b1a2849211899691a2d96e11e99e5036c0da2a346834889a6a2419b25125c1520d8c6820d884921259b066c7890669940170078f3200787061ba801e00580128a786f50d8c96a12a905d005c36200586467c78d8e7af40170d8868a007835a0d589d6289801618082311c1cd8e3c746eb1ba86f73638d091bac01e20999ee24681520d880ba13386ea21282c91bacbba2134363007882667b80ba21188421d18f1e196864600480862468d0a05486f68a782cb12386ea0b2836241746f700787d279e94c11bae23225984660ab9ba91a4c47e12a86ea6a8468b1aa801e3638745001ddde001422b06a82291a0e232259849a6f39d4a2419d6508bcd7e007a25e5aa8b76113402f00b822d19ec02e3c2467300b8ce5198c02e2db439700b8395192c02e258463300b87b1187c02e3fb461b00b8d61184c02e56e45f300b8681179c02e2e245e300b8b4916fc02e7e345ab00b8cc1166c02e30a454b00b854915cc02e8f1455f00b9fb513cc02e7e744d700b9d9d11bc02e7ad446b00b9db9011c02e011439315383910b1c01e0b180b9115c60e11a436f0ba954d0c7c31e7149a9612a9c710c7c31e2069d690c7c4a21279b2108ac8a215741772d680b903fc8ce47a406731d83160c7881609786a500fcbba081402b019802a115803e2f29f8900fc31200f801a0c7822a03f8621019c02a0c683120c7845605880660db8176188436f019803e0068d8643640670c4831a058806646b898e27e836d019c02a01984550dbcbb6285417733f8175064c31a0c4a29a83b80b9058c4d62f580b903fca4e28b8c4100aca4e0c4803e0068a2e0c7816200a80fe7e290da311862103fc02a212801e02e8a460c6831228b8b622f5402b03f802905dca4e28b882903fc01e02e831a0c4801a00d884215c402b058801e02e831a0c4801a0c7802a1c681763f2a20e433900603fa376037876a28a41770c6831e1c6801e02e831200da0963939a7605d816200780ba1cf831200f801a1bd9c3e212861e4369bc505dc16200780ba1cf831a0c4803e006831e7329c0e1879baa21290d9058c16213c8fbe42a9eba1f582e640f416342e801e02e803600a8fbe058909616690aa7ae87ce1f590a640f819205d846e0dba3f111bc31a0c483166d19b4e11b9b31166cfbe00780ba0589096163831a0c4801a0c5802a1d3841671d9c0e72c85da41e836e0e990a628e99e9058c01e02e831a0c4801a00d85ca058a0ed13cc01e02e831a0c4801a00d84f242585ca15ce0ee8378bd513cc01e02e84163ef801e02e831a825874a0529aa5))) (q (q (ReplayFast.packedGroup 6 0x3a9805a00781660b282c621080be0d8a216763811a0428556096815278b82d2398819a2f18bba00385fe6aa887e0d586aa05ec7a20a08f7a05e92d10a0d2ce8d0856e2b89b01096cd920a0805a00781660b282c621080be0d8a2161559d8e054811a0f9895e097825a7b78bba1b6819a2f185fe6aa864674588860e343e73648282016801e05982ca0b1884202f8362885855676381520469e2e0b4819a398800e734887e2f18bba17f9aaa0d586460e3c14a1a0838a877896633786928c243630f9a0fe7b340bf1558d9202f42c71558d9221385161f585720b142cb155801e0599d8e0548d9218e90261cda2121b18f3a21086160b2428300781667638152016811a0a093ba1ae86c62708106303838e2e8908a20987de0d8438f041801e0599d8e04685ca2108bba0e38b4618b870e17f8a6a111438f067876a2254283763811a042838e17284120a082f618d4283172819e00781667638152016999e3018281104c2e617d438f763811a042801e0598d9221385168578bbd0a0cd9200785ca06788962ee819e342889e66684aa65741b72b899f905ecae2301823e0398281016dd8e80f845a0468d9200784c2438a28a4778c3e1aa864e19786c607785fe184805a13986a20c785ca21087c2207838e042a2167c78fce8948ae22eb99c606d81e6348889605e841106dcb4a06d84a61289add184c16600745ff007816608141df0779cc5130c01e05984c2176c03e13444c37b789fe364818240284c2213832233e813e431457300782723ff8886046801620983622c78a921e34273007898e27e844a1b08271145c4d20bb8a921168e66134801e3ff888604688260b2445b007865a1ba8459117c4626b1418327f85ca364801e2808bba879416f246892605b8445041c02e00781060609e5e0d5835a0a580122888946210845d060c02e007816600b8106060884213484e6797832204d862e2ef43232c78945041c02e3648106213412310488ed041c18200b832236485ca0489d8e041a20e4ee902626f8bae35385160b99db6540451730f818200b801e059814a0b98e5a6bf410700b832217686d902fc01e88581067b380be38242c700788a60b144df1279b3606a99b5117c4de134432300b832209787e20078d921559e4e05985161ada13e0419e2e0668bba003835608143231178321150cbc62ec84e50c8c02e1ae89a500bc2ea17f81820ba802e3619f7238a402f0ba818200b81225de97765e09786333978a35e868e0c8863a1b543230ba977a060977600b81225e09786333978a35e814e90285425d694ce0a38ca647998aa0e59f8a0c84543386a16a801402f00b8d5a06082ea15c82f64f68d7a3619bbe15045733778181150d4ce031402f00b89c20ba81827db8e2900bc2ea5de9776060977200b9f6e27e8b6a5df445f0b9818100bc2ea5dc977a060977605389f200a93da03789860b98d963a7950a5df886223c89fa1178922873998a65c8a7215094ce2cc8c1e1d381761708a4a00b85722bc883d150d9720ba96a6200978a10f997622e8d222768de232e8cde5e141830ba924200781824608d92763924a05981a2055924621985424968b3a1dc9aea8cc9ae1150c1a24929246219801e055893e8af923e138c74a6b84183060925a0ba924288382e245244c3007a1e613084e5093ca3209341f72de8bcd060c2ea490818207d925e007877213880c5060d24a0ba924200781661dc815606044e33579255060c1220b0924e067818268e446b3438bfe342428b0a28469093ca422fb4123483812200784e1048c4e204896f61d2824e0bd93aa7db89c23ad8541048c122150c2e653841230a784e226d9e4e3058a6a216812109ac98609a41e317481e10c5c5420c542f30bc801d15ddbf2058428b28f8575015c056268427309c8289093cd8e09340670198611251c96200744d383b84d113fc31a13f439727c8d390c5c3160e5456331a8945144c40a14444f715884f515ac31615a4ba38cc888680a84e5071c8662e881c606e8dea2324bff32c85bd2fbc5be13cc4f23444ba322a81b23654aa32e88aa12fac5c22ee831d139e1361394bd73f992ea468818248b467b17885c219e4b9b26f94ad1d9c76678c469b26389fa2ed8bca1a68162292965a84d4b8f60b982a6099e7e6084b8b0ba981d2d7cb5e3924b6f5f593fa5f387c65f445eb0ba85e915dca3628785c615d4b630ba982500ec60e00e4b5f0ba803a5e24b270ba9829227cb262274b5b51293b250e94323578ca231595a12c9d0562fb46372c9a32e4c545eb17a86351fdc7f67a5423f3748b5a08f9a2d2d6ccda3389a292d5c4a26a44abb2ae9f190a4d05e0a489652d3d2424ae879600e4b4b7289c5e0e99a192d1c3f628a4b331da874a2c24b2f06892a621992a9009c686009468f07e9f7915fc68e15f41b771599be7169bfa6cf81b6268468f1a385792c2c2ea5d6496b2a183f225a82ed2b9c3f629442330a7880208c4a5f30b86d51bdc6f600749a3) (ReplayFast.packedGroup 6 0xc48bca2f18bae0f98bba172845e20185f20c5863214b865a1c182ea39594c60be9efe2599855117c39217085c60d7808e2948bca2f183e62ee8442172820f1eb89e63ae844e08382ea0be998a6bd877224c420f0ba961a5839622584a1b6083444f1e584660ba8796118844e0388ae265e9a0a12a9a1d113cb26357982d0e4cbca2f183e62ee844217085ca17182061a8831e0e4852e14c828218e878211387960ba84661b4817b1179f8a05e44670b9841905ec4623208ae205e8b262ce9819118cbfa609983a6128d66615445f1939f1e7db444f2ee85c20f985ca2f2831e0e4820614b8282110853218e87821718d0a4ed864e1b4444317285c61b744131dc8d310a0c28210484aa1289a7d107ce561e088dd104c8d670f43e705985c10e4cd5a0dccb86081852e08b4307755830675242730dc801e0e482720468826221845a05086121254393050837218484e50dcc8422eb822d0d8cbd6048432b0ba8329060c182266849212798ed0d5c5762ca8b1a058432f0ba85cd0cacd061d492b90bcc2f64fe42d70ba915601691690b2c0ae01142bb0ba92b507ac9ee231402f0398d5a347879627f82ea350826634780e61e58d5a0ba92b63158cea09a89024e68d060a382ba00b874207a9f8a2cba2be0889bc90aecc9e4aa89f236782d206888ea07b8b1234f8ed509accea4aa82fa0ae82ca1d2876a4a1802e52581a209a92ad0b2cb520be816633a82ca00b82d28cc8b2e6b842d330b8e650b2c166099860e07a9a5a3d388ce4009ae215099722ee88a270242bb4aa8cea27f8d1232e8d061d2828e2438fa5039c01e039805a055d30205081662fe8a0e4b640e70508d5a34282ca130407701d82ea3f540770168fe901ac0e60fa84c60a58646021835e288815613389c626ea1aa345882623c888605a806a64d83720548e5501ac0e613183ea021835e288829619181562b28076209a1aa40588f2221847e1e4993e64998d664c98c6076992e107806a099810a625406b214806a21c8a663a2415727289c61ca872214b86e1039c0e623c88fe0aea36e05542bb23e88f2839415723c88860fa80e605589ca27188fa23f82d60b4863e18084b213641571f784c9039c3ea23c888627289c61838656191865a0b584ca0bc80761ca82ea0ae832e64b879262b9926635832a29b81525868156076982203995f50cbc2ea23c847a1d298b262689060c8c1525fe42f32a484ca0d7801227289c612f897e14b87210b5c9ba27288f222189c634582d200784b201d872a0c882f20b582b90c8c8f222182ea60f985a60090661e486f264a42d723c82d633887923a442f30cb98b50b5c2d62309956338992d0b5d8ae33898b90b4c9c626e8d1623c82ba0b581520b48e910b5c7920dc84aa626890662c42d323c82ea055985a1dc98ad0aed8e20ae98b9060c18226642934ef84661249cd5087d3be1189aad069dab21179ae5060d8a6121989d050cd920b58b1e00781421e386122ee9f8a0168a7a2a4801e2139c0a04683220e4862e66c8bd1050c2d62c782f22d480120b484c20b581820d886c60b58b1e0bc80122d482d2050813e0d58032184801e069908a4ac8152222821e0a4438f1219a810d8cd8a7e2836204182d62c782f20048b520b48d8a00790fe18887167a743630b58b1e0bc80122d482d213043571b386c204690c233e91b50b5c01e0b586f61f786c61848bba14542d71848bba13442d300783661b0835d0b2c6f600542c7199862204142bf08489910adda8e1289aed0a0dc5e6be849e750425b2279056469422f3548dfa35341e76c69d621279c6905edc6e6c7849e759416f246870a05b405b05e825a7638152016811a364801e05981e62138ba21dd828208b87ea1fb82b6301908a20e848d0adc19e05991a68d0856e4159a3d0a0c1e600781660169d8e0468d9227f8d0a7af80162a38bb24228c82702422f0078166054822e469a34215b82e26c2916e1b1850d08bcc061dc8ade0af41e72ee9d8e04685ca0b482c601682ca210801e059817a09681e61c695ae17f86464ee896a3f3810624a8281079dd8e04685ca0b482c601682ca210801e059817a0968152364822e209892e1aa86467c7a2522f181e688b82b63af87728d0a1dd08bc17a0b1805a0b28842007825a76381520468d9208b86aa1ae81063f3876a394422f00781660c785ca06782d28d5815208b84420d581e60b58c06469a3424159b850b5c1e60b59d450d5e25e2a886710b5c1e60ad9afd08bc01e113822e88d81e61a88c826bf9d7612a9d450b4c01e1eb887a8cc887e28885fe004844d0b1c05a0b29d8e046801e0b187ae8cc82d617f42cb3648bba34242c721085ca007816605e825a763815201682c61aa905a1ae8106088850e18a81f21da9bd10b1c2c68d0929e15b84e10b1cc061dc9d466bca112055a39a465417b0969d8e054805a0468d9200785563a981660b2810a0b1884202f83620b4895e0979ede2ee8bc617f9aaa22181790b4cd92)) (q (ReplayFast.packedGroup 6 0x9981aa028805e01d8a620448302024847a725a1560cd8e161838d9a075821911edc4a0f09aea2c5826606a820613983d214a91b21499d4221085e9009c64600944670eb80a61418ad1118c3c60ee9d562119c49115c3ae0f19c9658b9d55071c01e01681662fe9ae9018c1c635e9f0e05982ea0be8d7a1128456395858601882ee139845e3538bce1858dce21289e66b884ae2cb445f2e18829018c166112845639582ea0be8d7a6bd8d1e2e58bb23539ae611788a6185854e68e80626a6445f2e59aee2ec9ae62a985da6a98a923738b0e13e878e2799ae22dca28a2cb8f366bc85a23c88a59115c1c67b9424327f808e35c8cae7a782420be8166064a3b21528105071c2ea265898e3ff89ea11582f650e94360719431115c2ea085444b2ad816611296a60ba8455112cab611282ea1dc8d2d115c19e0be85ce68e444f0fa8205112c9fe02381662e58bba0648649101c7da05984d22c78a8a1e382433408cfe1979f6e090425b173840609643e75338bf60f940cb1a580c9110c2ea7ea44130598389101cd6a2f5438b1398bca0b384e602f82de10182ea0be838a1048d3222b98390e2c6a20c79efe3208b560e240bf18484e6210820601680be0d8441f081805a0d887d602f4363139803e06783610b2c03e319412701c81260b243e71db8e950c9c11a0b741530228869046c106007876a3649f8a054801e0f98d927e2811a00786120168bd20c98bfa69e43f305296350f9c11a0d6429727f84f1054c3e6007844a0168106007811a29382960548bfa8ec43e70508a22007861213982061f08122016803e2078f5a2f5406306f8061069c1a64e594990e4c4020b7427336082710cac2ea615431b1d791c10b8c9de0bb41f700f81f50b7c03e17742932e7855e8be426b0c4831a058422b0738055065c17a065421705e8835065c8362659ede06581a20f99f89065d2ba4af817a46392b61758392499417b05e821626581967b78229065c21609a92be05e92862e08195085c17a4a1826a0b582e2085417b0a4826a0c5817a4e68d860be81662cba2be6c3429309a92be05e81a24ae92b61d987c60b5426b05e81a24ad826a4ae82923019c7e0b58e9a76c8f563ca8d5a7658ef909ad2b635c9f7209a42934a1817a06892b625e82924ae417b263817a4af82de4ad82d671f9ee60dc417b0ca928605e81950cac32a05ec17a107432b00b8d1e49080c6115876e4e692b90b7c32a0b792650cac2660fc89fa23c8b21085c2660ca8215107cd1e00b92ba00e821e490422b08a92b50fcd2b619a822a297a3d10f9c3164ae803a49092be4ad83720e492660f9869a06843e71d985d6463432b0f981a20c586e60ca869a03143e70c592ba43e92b50b8cd86085c3164af82e24ad821606542e30c592ba0b592b643e8fa509ac2d60b8918e7c589fe35c92660238c5a09a8175085c17a0f981a105ec98e30ba3624eb821605e43e70f992be0fc82d607b89ea0f992be315a01a2fc81760b343f30b58c5636182690f9cfd215243730dc821e8c58b4d0dcd2ba0dc92850e4c6b22d3422b4a192ba08a8373068897a0a4cc0606888ea32989f60a392aa4ab96663b58b2e242422b4a192ba31689f67e28d5a0879242823898233a421f1a69f89065c02e3478196490417b80c82cd023cd7289b406b0a4821d00fcbba00f808e6758069023c17a01a85c6170803e08a88561ac808e05e422b05e808e01a853205e90a21ac87fe170803e1718a2a0fc896e041806a14a853217284ea0b3876a08a8d5a031422b1eb89e61139d527279b826859d5e08a9af505ec17a11042cf3618d0905ec5ca01a85327e8883501acbae17081660b3806a2f285c6170803e17284ea02394c61eb89e60dc83922a68d0a05e43931ac83590dcc6b225c42cf01a85c617085ca04285ea059848101acbca00f85c217182ce01a8372342865a1d1437317085ca1da8e561fd81050d4c76a04142b7164a1922ea428332e8939079c64e1a9403f0f98bca0ba803e14a852e14d85ca17082fa17183520a087721d2876a0418bba01a852e14d85ca079986a60185ee4ed42836bd9a7a6b79a9a6bb8bba2f18d221a883aa58941e71708bba0c7828234882b607942cf17085ca0b3431700b92bd0b3c7ca2018316395408f01a85c217283165a98e560598d7a2e1808e17184ea2ee8bc60d48a9a1eb89e60dc89be353852e531817b05e82ea0b343731ce80690d4cbba0dc42cf059a1b60be9efe118406b01a84420b389c211742cf09282ce1519f390a6c29a06282cd083c2ea60e417b7599d4e6bc8b42739406b0e4831602385c217285c62ee8bc62f286d21b7816601a841e2fa86a20ba879605e846501acbca1b781662658a1e2898c7e1b48bc62ee806a209835221b820d118c4624ad439317285c61b783e617285c61b485ca208852e0e486462e6845f2f29f6d0e4c52e00f431702385ca1718d8636786d1023c5c21718bba2f283920d6895a0e485c2171835e023800e0d687ae) (ReplayFast.packedGroup 6 0x17440574799af60709202685404f0128d7a09c9b8218e90b61b7804e014c2ea05e404f0139d1217481666bd831e06a83ee685404f06e81b268599ae6bd404b35e8272012819e0cb9b81012cd7a0b2803e09a804a001873e2a18dda139404b00f8d7a2e1800275b8afe09a810e0b29b82009804a727854e08b404b00f9d122e19d6e13a994a34780aa0dd839e0eb83a21409a167149086212807a0ff851219e402705882ee19b8579001c55a37682ed000c0060009d6207182ea0658b86009402f27f808d009c00605e819e1739b79008c2ea065400b05e858a24d40070019d0600280220099ef26de402700181be74140230019d060009d626ba82ee06c8e126de400b0739a0d001c0022eb9d61000c022683800a74181ce00980062738022683800a74181ce00180020fe83ce7559c961418b3e0159dde7528e3a0258a9e22185b654e8365009c022683800a741800636481ce75a884e09c802e40e91d9008c1c600083f6017800a00882ee0c99b7a7419cde13e8b0e00180022d9836a2ab857a3c483f601240230029d06000802612e9aea0fd804e6de81b2008404f01e83f61af402700083f6009404b16991b1009c00a741802207281be6ba89d66de402300189cd002c00a68380020fa81c600180020b784c66ba81c2273400b001800201e83ee07180526ba86be6de81ae27340070e7800607180266de80020149aea06b82de12c9cde147803e24d40070099b7a0e7800274180060089a0e02881ba0f1846201d9d5612e882e2a1912e73786466f3830a0479e0e74b804e00240230e7810a0008006675827e0e78002001808609d9d060098b6664d802275583b272580b62b3857e8b6402309f839e0008006021827664d8a8644540070009aea0e780228ae8005008c0020099b7a7419aea06c8022683809e01e839e2a19d56775a24a72540230099b7a7419aea06c82ee142839e00080a20f183ae0129d567258a862af86fa44b80220d7835a167800e86586aa1ac8215008dbce0e780266de9aea04480020c48b660078936109842e23d806e1918686008406f750807674b830e0768d9a37081860b082b62f69eb1009c39e000806e683807e0099d0611582ed009cbc601b9a0e000807e6ba804a0e79d560ed9c9614f83ca48985660099cde2879d4274b871a1bb830a2c381168ae851a48584224269bce035800b0028e2d01fc39e01f9d0613186120b7407f0e783c60eb9d567258a862af8af901bc39e017c00202b807a040405307182de13140070ab9bcd000dc4a01780020019a0e02b8052139820604d853206640530e7a225001c3c20ee83a603a4003001816201780020309c95000c05201b8002683406f00184e67419c4a2cf9dfa01f400300180020178daa139400301480061398162741826a0179c4a13a855215684267259d4220c878a68381260959dda741883201b878a683801e1cb80020b994a61029d5616c9dc101bc01e16b918e4a18e421e98da20894053017800613981627418052154855a7259d4220c89d668381ce16e4053712805e139808a752806e0589d06247879a8ac9e4e1f3816a2959c960209a0e0738465001c05e0018092014809f07182fa6ba40932ab8aa6027405302480ee6839c4a26b8e0e3c18a62017800608181360148bca2ba9d6a06688a2296800e7529de2759400701480ee683805e71288da01f84b637f9cde0018912725405371284ea03b9a0e017853e725a1663858e0214c820601f808a3888e7a3c18e1e36f9cde2c38aae1519d420149d6a3cf8091014dd4a2148e8e38080a601483023568bc27558a6238c830622888722788f0203c8aee3148731022c08a05a40ef0178c966f3840288a82ae6ba40eb741809f75583da725405f6de81d6741809e68381ba71283ba01480a20178152099846603a9c9636e8e0203b807d054db7a0759d060279a0e06e9c4a0ee8052017816204b82d605681527528a7603b9c960cd87b26f381f287381a103bc1d67419b7a0279a0e01781620549d4a03b9d562af83e21048a7e2be415b74183ba01f8e0238f860501fc9ae0cc807e755409f71281d6741815a02d9c960e8809e1cb8e16380805e01c816204b8219056c05e01c81d6058812e6de9d06142826a71280460ac9d560ef8ec2752815a09b42b3102a22509bc7020cc421b0ac83323b09d49075c05e0759a0e086826d0c9c756725426f1749085086c1d668381c60e441d70179b7a712816612d9cde7838e2e38189ae024cbc6755407f2a09d49017db7a1398bc608184e67129936755805e0e783c20ea9a0e0249c95017c07e7529d562a99c4a2989aea0179a0e228867d017c206139993601783d6024c52a33c95e61a5405f7129d562989aea01784e6725a1560cd8e161838e02770811a0e4407f75584e66ba9c4a0249a0e01f84028939c9606b83aa07189cd024dc4a6ba805e13983c20248db636e9dde380a15638c89ae725860e0f48325024daea71283c22c5826e71283c26ba8b16)))) (q (q (q (ReplayFast.packedGroup 6 0x580621d48d7a0ba800a016898e27e9f6e05e80068d480660bc405b005800a0188752329828e35e82ea01c805601688e65f0405b005837a35e805a3ff88ea4148ed659988e65f1400b00580621d48ca60a380720de82ea015a316002805a3ff88ea4148ed6599943a0bd8179016c01635e9f6e18e93c226f91e605e80068b0814e2ec8c6a7319efd002c0161d48d7a1b98d263a498323018a0601694367db863a4f089be5cb80068b08bba7738c6a31c85e2005841672c858e002407335b9f727d2806e3ff40630ba801605e806201c880a78c801635e8e6a27f8ac101cc01660089fe35c9f6e2e44063005936a34184720ba80160158d7a5fc97f67e2814e59597f9017c0e200b405b07b82363168899015c2ea0058cea005805660b805a0188b62357805e60a40630058b62015982e315807260882e6552806260a82f650c876644097ed016c0163568072608805660b8a0a0b9954a0168d86606982a2d88ca231580765ef807e3e59eda79397ed01fddb27998aba88f407700580726088b6260a8c06015982e3288a0a01687be04e8b8e1c98f960aaa23d01cc016015806260a9f8a356803a1a69771018df5e018405f7dc8dad015c0160b9954a606805627c814e017982223a806e60a82f650c9c7e5fb8e720a38ca60018b3647a406f00589fe02388d22ee8241017c01635e89fa017405b0169f5e01b405b005972a01c80163758016356805a552982a4f0982e357982501cc0165ca805a55291fa005805a552806e6ef8e725fb982a60b80c61ac821e5ef98221ea919e609406f0058dd5018c01636b405f7db8dad016c01638940570058b8900bc0160ba91c20bd80160ba935a265802e7b7962100bc2ea00b805600582ea334960e584802e347803a576821e586961e3159f3d015c016357961d00bc0160ba960e5849626587843235e961600b854a588831a015402f00582ea58981fa10c805a00b85aa2408bba0909619016c0160ba831a589961635e960e584961e58880575959f8a586404f01c807a139404b1398aca058404320084260a28a3900cc0160be4027005a185007c6de005cd92005801e00998d201681420598361009c01e05981420098016107801d009c026005801e22980bd009c14217f8017050805a1169e5e364811a00880161b18f6625380da08f4023009802235e804200b82ea2e58031009cd920168026010c0420ae8156007404301680220ba805a0dc817a46392ae4aaa3228c3893617392661ee828637c958233a403300c805a0658fd2192802d00cd2b6009c9fe00781428798bfa059929a039874a6bd400709c8d7a012802e0108006013803200984e60818056174402700c804e0098006010802e0128d7a09c816647985d22a5835601c947e096999100cc04e2df8b760098006010802e0128d7a09c831201785d20d0833a0cf894217c846e23e80320bb91e6437812a49489fa30f9eb2018825a202881617e40630fd999100ccd7a402856227e8c3e13f9eb200c8951017c04e001804200b804a35e827200081660fa82ee206845e255825a68e849a6d74057206845e0488956096402703480060108d7a0138bae09a8056009881201781e20d0a30e1398a1a369405f4028d7a250856a2848561009c0d201380562eb826a0098006010802e09c840e37399d6017844a117405f034840e4028b7635e83420ce8942135856213d89fa2ef8c3e1439c9a7539d0e08a9d59015cbae09a8b7e001804235e82720bb816205991e64378a1a0218342011812a250846e04c88fa2768a121e1856a13b404f0098006010804a35e8bce17481660fa8d7a1f9802e09c82060e2853a05b89fa8a288be1f0825a0484027010802e35e8af62e78bc609a855e0a48d4631a84d600984e60588166437812e10d8a4a1829d8630d82c5009c3fa01040070108d7a2e182ca00f810e2bc8af609a85e6187846e0018d4600984d610b81660fe8541010c04a35e82720008042018804e0b2803e043805601780766749c7a17a83ba2659bf62a1806e2be40772afa1962be8a1a2a18541017c27201799f20e899ba2a186de2be899601bdf0e2ac405704290862658055017c5ea0eb83a60999c1a1b48dce19686461959cfe7439cf26eb8cd607f404f010819e09c804a00b825a0139992631806217a89960179b760ed80ca6d3406310682ea34a405f09c8042067804a00b825a013999217a899635e98c62e78bc66df9b5e01882ea1e29b4e2e980ce21d405735e8b860b287e6150807a2a1810202c9115013c04218b894a042908668e827a0ab9b29010cd7a09c804218e90b61b7404347e8d7a09c91e601382de01586de019868e0108989015d1e635e82727db99de7dc89fa85e8bc64808eba1b4865e19585220baa1b60c69af1013d1fa47982720bb84e638280ae01086de3ae86561b4404335ea30e01094bd012cd7a09c804a01380520b2803e04395be4f0826a15786dd014d1e66bd8052015805e38280ae194405f0bb94c6) (ReplayFast.packedGroup 6 0x18810504bc9967b780260ba80ea2b78051046cd5e01440ab00c81ea0ba80aa029819e03580de5068055037cc9e328802602dc01224040b300c80d5016c176240939a36186260b38cb20789f8a016409b0b9815901cc2e606a406b7b88025012c77200340330bd8021004cd8600c801202d8d0a27f8d1232d8cba406804900cc06a00c816600480b627f807233d89aa02c818101cc9fe004803201a8b1e1148a1626589b101ac16602d84d22a48ae6004403300480b205980b613489fe06b843a2ec9c0a06080122e58052015900a1a78ae21c4802e08c83de160401302d89fe00c80123618d123428cb632e8aca012865a0b8401300c80b627f82ee004847601c401300c80b60bb84e609a89fe3618d123428cb20a08a9a2fb80120d78af207d40330598b5206582d28cc80563618032003802202d89fe134811a01a8d0e0a081362ec9ad6228812e137996d01ac0b606489fe361819605485be00c84d240281ae0608b520b4a3321018cfa02689da26a813e0a883862ec806d00cc00e0d48d860598bb200380b605e834601581c600c806a069403305e83462ec831227f815216f81c600880b6050813609480560088cd2191865a195805200ca1de03799863209979037c8a20379b166b681fe698414302d89fe28b8282050417b2ec802202d805600b805216880e206d415328d8c2211a41430df875904bc00e1218492659411b04681d60e39ac1046dae2710848a73f40b704683ea00f89fe02d84762f28bba34440b705985d902cca922b940270ba81ea02c815222d817a0148c56008818606c8d5a02d814208780c604b80566ef9e322f8888e00987760bf40b700882ea02d41b30ba802206c89fa02dc0b601582ea02c8b6a05441b30ba81b107ac2ea00141430ba8141061c2ea06141db2388055075c4921279c21073c03e05d833a2bc81ce16641630d3877e05841cf058842e070c16613941970d4800f059800d036c2ea036400f070819600381d600085421a880562289ae21299c41070c1ce0fa8119065c1ce2ee81ce046800207681cd003c1ce075800204681660768166073811a075844e0708166073802207581ea24698ae0718dce00380120e28e0a1e7844680f9a3a27e89da0a7819507ac53222541db65c84a60fa99b9070c1c200841d72ee81cf059802207681ce0758021076c14a65c41d70709abd072c65a08e41c73739662778841106ec2ea02541b37db814106bc4d206082a506ac2ea033419f0ba80ad039c2ea039413b3ff8052068813a2678c063158d5e06740473ae82020828045068c2f6029419f8168c8621981ee02b405f008805e015419b2ce80ad005c0161104197005832d061c0162b1417b0058e4905cc0162db416f0058b5905ac0162d7415b005836d055c0162c2415300587b5050c0162c1413b0058ac104cc0160de412f00583e504ac0163224127005909d048c016224411f0059ced046c0160b7411700597d5044c01661040f7005983103cc01655340ef00597c103ac01661140e70059851036c0165cc40d70059439033c01655440cb00597c5030c01661740bf00597c902dc01661640b3005983d02bc01650d40ab00593f9029c01651240a30059411027c0165c54097005972d024c0165cd408f00593b1022c01655540870059535020c01653b407f005932501dc01660140733618d1101bce86103802d01ac68a2288069016c33a31040530ba80164ad8052356806e0059f8a01d8329014c0160b9955a0bd9442265805a5ce805201f98667b7806e39d9e4e5f3826201c407f0059c7e7e08e75014c0160b9955a0bd944201480c608780160ca806e01dc0562da8071016c05a35e80160ba92b62b588b2016c016016802236182ea7dc8aa901cc0160ba9849016c0160ba92b600582ea612801601c806e01682ea39d8d5a03198662828d3227d84720a38ca622d80763bf8fa20bd9e4251086b25f3407700588ea1a6832901cc01601c82ea6198a0a34c89f601684720a38e76329806e01f984a0c5814e01d88ea62a832a26389fa8ce80567db89b251080de624407700588b63bd8ec60bd944218e817201d407f005806e0ba98662828d3227d805a11c828e39d8ca6651803e744984a06588b63bd8ec606f807733b805501cc2ea00587f101bc016083405b00582ea01680160ba871d016d55a00582ea2009e3201640633568039001cd7a7e280160018056002955a55380f6554955601b9656557400b0b98021001c0160ba8072018805635e837a001800a1d480527e280670058ffe019943a43e9849014c01635e863a4f091e6014817a6bd8bba0729d11019c0161d48ca60a38ffe019983a43e9435019c01665196662198ed60e590524ad400b00580720ba983e0028055001c0160ba8072015800660f800b1ed800a6168b6a05e400b0058d7a27e9f6e2b08179001c016018828e01c837a35e82ea0158ca6001984a60e800a0ca89fa7db805b2aa8179002c8b623a8976219966607a4007)) (q (ReplayFast.packedGroup 5 0x16809e023c08e015409f2878a2619e408f00f801a1878035019c9fe028815236781f5016c03e0068016059815e062842a1908162015803627f80a205481f500dc02600f801a3ff80520ba813a0688ae2357802e03a804200e401b00d801a0578191005cada01382ea00580aa015813a56f855e00740172b6839a3ff805201382ea2fc8a7e187811e016802603d805600b87620058b01016ca7e3ff8052334804a30d8bde28e805a00c803a4398061013c08e203825e013802636180c9013c08e00f80ee00880521ac806609a804e00e80ea3ff898e27e809e02e8661027c9fa00f81ca070404f1ac87fa24586ae063804a01380f9019c0ee00880521ac80660278ffe04480eb30188ea27d82ea0a382f63298f9201c966a02b409f26389fa8d48e65019cbb627d80ee02386b20ba80567e2806603a809d03bc6b20ba8d5a0238022203810e014825e032802635781a1032c03e27f80ca36780a203b826a1668c7a0e081e5023c2ea1ac800600c808d044de4e00e40db0bd808d027c91600e40870048772009407700180d9017c00606e403b00882f6021803a017802200182e602786fe01d403b04580263478052357812e044821e00e815504bc1160098f7a01441177d78085044c2ea0c8409f0ba809d03dc01207340ef291824d03ac01207740e7004861900eccd200e40d700487d1032c01221740b3004878d02ac0a20b340a70049399028c01205d40870ba80a101dc2ea02140730ba80d5018c2ea029405f0ba8075016c2ea05c401707b819d001c022001805a01c400701682ea02c80161ac8005005c2ea01680b2016800613a82ea677899679380160318d5a7b79f8a18e80f6479802203a8c3e1cd8f3a0538965016c022015805207a805e0168026018814e05f8d5e35684ea0ba8032595816e40780c1017c05a07a8026014800613a82ea00e8106008817e0bd86b205b405b016802e018802205f814e165805d016c01213a8059017c02201780560748dc633b406300880620098d867dc82f606740630ba806204480562388ece3e7956e0144063001877a02640070ba800602a806200889960ba9ede00980ca03b81163338051032c06200882ea03281120378d363e78ece07640cb02a89967b7813201880220ba80ca03980c204d812e3b141370b6805504bc14e3ab88ca2198055039c9967b79f8a0878d5a05a40cb037867656d8d35018c06207a80e5018c2ea34780ca1ef80aa2659ede009812e0879f8a) (ReplayFast.packedGroup 4 0x8bba2ed9abe0b981be7e280ce22a8089002c00a015402f0088016026401f00f805d006c2e603c400b00882e600580060ba808200f800a00580320ba807e014898e27e82be0848c321b2802e2b8802203880f2220814e50580ba3d28be5002c02200582ea002808a0338b6a03c400f021800d005c02201382ea00589960879ede009801e6ef803a32986ca015802e01489822b8801a3568d7a0479102030a3da02f401b005801e00f801a26586ca092829a18e9026063855a0119ef2040807a176401f005821e00182ea0258092053805201d82ea00180962659ede00d8025005c21e00182ea036803e0068016007804a0108025012cd9e03980662bc8109010cffe01482ea0bd80ae01c814e00dd656015401f00f839a3ff80523568d8600980ea00e801e00d84260584037361802635e8d5a23a82ea021814a0bd806202b80720378b3a03f401f0148d5a3ff8d8600980ea00e829e200843e00f801a01382ea00782f605980b206683f1007c042007401700f8ffe01480163568d7a361802601280ea00e84260588036015401700f801a0058066009804a016834a01b808e1df8246058408f00f801a0058066009804a023405b00f801a0058066009804a))) (q (q (ReplayFast.packedGroup 3 0x30082962a680d6008803e00780762da8091005c0120008cd230f40130058012003800a02a8026006802e6bc814e008402f00082ea048401b0468125005c00e00280020ba81fa02d812230f9af20058022053805e4f08019005c00207e80b630f802604182228128ffd004c00e00082ea03181fa02d8122818400f0008d5a35e80c5002c14600081060ba800a088812a3ff805244d8c0e0a39bd200e80a630f400b008800e004800a2748639004c00e265806a0008106334a04d003c00243f9d85002c2e63464003015800a00380d20048026008814a02180160ba816600b8b3a) (ReplayFast.packedGroup 1 0x14003009800627e898e00081061db800e2854007000810600187421db803a0298025001c00200a80060ba800e0028012005802601580a2)) (ReplayFast.packedGroup 0 0xa32a))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H3_R1_H4_R1_H3_R1.H3 := by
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
  have Z87:=zl 1 1 [3,5,9,17,33] (by decide)
  have Z88:=m.sepC 2 (by decide)
  have Z141:=m.sepC 3 (by decide)
  have Z147:=zu 3 0 [2,7,19] (by decide)
  have Z158:=zu 3 0 [7,11,19] (by decide)
  have Z159:=zu 3 0 [7,11,35] (by decide)
  have Z160:=zu 3 0 [7,19,35] (by decide)
  have Z161:=zu 3 0 [11,19,35] (by decide)
  have Z162:=zl 3 0 [2,1,7,11,19] (by decide)
  have Z164:=zl 3 0 [2,1,7,19,35] (by decide)
  have Z165:=zl 3 0 [2,1,11,19,35] (by decide)
  have Z181:=zu 3 1 [1,11,19] (by decide)
  have Z188:=zl 3 1 [2,1,7,11,19] (by decide)
  have Z189:=zl 3 1 [2,1,7,11,35] (by decide)
  have Z190:=zl 3 1 [2,1,7,19,35] (by decide)
  have Z191:=zl 3 1 [2,1,11,19,35] (by decide)
  have Z192:=zl 3 1 [2,7,11,19,35] (by decide)
  have Z193:=zl 3 1 [1,7,11,19,35] (by decide)
  have Z247:=m.sepC 5 (by decide)
  have Z261:=zu 5 0 [7,13,21] (by decide)
  have Z262:=zu 5 0 [7,13,37] (by decide)
  have Z263:=zu 5 0 [7,21,37] (by decide)
  have Z267:=zu 5 0 [13,21,37] (by decide)
  have Z294:=zl 5 1 [4,7,1,13,21] (by decide)
  have Z295:=zl 5 1 [4,7,1,13,37] (by decide)
  have Z296:=zl 5 1 [4,7,1,21,37] (by decide)
  have Z297:=zl 5 1 [4,7,13,21,37] (by decide)
  have Z298:=zl 5 1 [4,1,13,21,37] (by decide)
  have Z299:=zl 5 1 [7,1,13,21,37] (by decide)
  have Z300:=m.sepC 6 (by decide)
  have Z308:=zu 6 0 [7,14,22] (by decide)
  have Z309:=zu 6 0 [7,14,38] (by decide)
  have Z310:=zu 6 0 [7,22,38] (by decide)
  have Z320:=zu 6 0 [14,22,38] (by decide)
  have Z321:=zl 6 0 [7,4,2,14,22] (by decide)
  have Z340:=zu 6 1 [4,14,22] (by decide)
  have Z343:=zu 6 1 [2,14,22] (by decide)
  have Z347:=zl 6 1 [7,4,2,14,22] (by decide)
  have Z348:=zl 6 1 [7,4,2,14,38] (by decide)
  have Z349:=zl 6 1 [7,4,2,22,38] (by decide)
  have Z350:=zl 6 1 [7,4,14,22,38] (by decide)
  have Z351:=zl 6 1 [7,2,14,22,38] (by decide)
  have Z352:=zl 6 1 [4,2,14,22,38] (by decide)
  have Z354:=zu 7 0 [6,5,3] (by decide)
  have Z355:=zu 7 0 [6,5,15] (by decide)
  have Z356:=zu 7 0 [6,5,23] (by decide)
  have Z358:=zu 7 0 [6,3,15] (by decide)
  have Z359:=zu 7 0 [6,3,23] (by decide)
  have Z361:=zu 7 0 [6,15,23] (by decide)
  have Z364:=zu 7 0 [5,3,15] (by decide)
  have Z365:=zu 7 0 [5,3,23] (by decide)
  have Z367:=zu 7 0 [5,15,23] (by decide)
  have Z370:=zu 7 0 [3,15,23] (by decide)
  have Z376:=zl 7 0 [6,5,3,23,39] (by decide)
  have Z406:=m.sepC 8 (by decide)
  have Z459:=m.sepC 9 (by decide)
  have Z469:=zu 9 0 [8,25,41] (by decide)
  have Z471:=zu 9 0 [11,13,25] (by decide)
  have Z472:=zu 9 0 [11,13,41] (by decide)
  have Z475:=zu 9 0 [11,25,41] (by decide)
  have Z478:=zu 9 0 [13,25,41] (by decide)
  have Z479:=zu 9 0 [1,25,41] (by decide)
  have Z483:=zl 9 0 [8,11,1,25,41] (by decide)
  have Z488:=zu 9 1 [8,11,25] (by decide)
  have Z489:=zu 9 1 [8,11,41] (by decide)
  have Z499:=zu 9 1 [11,1,25] (by decide)
  have Z500:=zu 9 1 [11,1,41] (by decide)
  have Z501:=zu 9 1 [11,25,41] (by decide)
  have Z505:=zu 9 1 [1,25,41] (by decide)
  have Z506:=zl 9 1 [8,11,13,1,25] (by decide)
  have Z507:=zl 9 1 [8,11,13,1,41] (by decide)
  have Z508:=zl 9 1 [8,11,13,25,41] (by decide)
  have Z509:=zl 9 1 [8,11,1,25,41] (by decide)
  have Z510:=zl 9 1 [8,13,1,25,41] (by decide)
  have Z511:=zl 9 1 [11,13,1,25,41] (by decide)
  have Z559:=zl 10 1 [11,8,14,2,26] (by decide)
  have Z565:=m.sepC 11 (by decide)
  have Z567:=zu 11 0 [10,9,3] (by decide)
  have Z576:=zu 11 0 [9,15,3] (by decide)
  have Z589:=zl 11 0 [10,9,3,27,43] (by decide)
  have Z599:=zu 11 1 [10,3,27] (by decide)
  have Z605:=zu 11 1 [9,3,27] (by decide)
  have Z611:=zu 11 1 [3,27,43] (by decide)
  have Z613:=zl 11 1 [10,9,15,3,43] (by decide)
  have Z618:=m.sepC 12 (by decide)
  have Z622:=zu 12 0 [13,14,44] (by decide)
  have Z628:=zu 12 0 [13,28,44] (by decide)
  have Z677:=zu 13 0 [12,9,29] (by decide)
  have Z682:=zu 13 0 [15,9,5] (by decide)
  have Z683:=zu 13 0 [15,9,29] (by decide)
  have Z685:=zu 13 0 [15,5,29] (by decide)
  have Z688:=zu 13 0 [9,5,29] (by decide)
  have Z696:=zl 13 0 [12,9,5,29,45] (by decide)
  have Z724:=m.sepC 14 (by decide)
  have Z732:=zu 14 0 [15,6,30] (by decide)
  have Z750:=zl 14 0 [12,10,6,30,46] (by decide)
  have Z772:=zl 14 1 [15,12,10,6,46] (by decide)
  have Z773:=zl 14 1 [15,12,10,30,46] (by decide)
  have Z774:=zl 14 1 [15,12,6,30,46] (by decide)
  have Z775:=zl 14 1 [15,10,6,30,46] (by decide)
  have Z776:=zl 14 1 [12,10,6,30,46] (by decide)
  have Z778:=zu 15 0 [14,13,11] (by decide)
  have Z779:=zu 15 0 [14,13,7] (by decide)
  have Z780:=zu 15 0 [14,13,31] (by decide)
  have Z782:=zu 15 0 [14,11,7] (by decide)
  have Z783:=zu 15 0 [14,11,31] (by decide)
  have Z788:=zu 15 0 [13,11,7] (by decide)
  have Z789:=zu 15 0 [13,11,31] (by decide)
  have Z791:=zu 15 0 [13,7,31] (by decide)
  have Z883:=m.sepC 17 (by decide)
  have Z894:=zu 17 0 [19,21,25] (by decide)
  have Z904:=zl 17 0 [16,19,21,25,1] (by decide)
  have Z905:=zl 17 0 [16,19,21,25,49] (by decide)
  have Z906:=zl 17 0 [16,19,21,1,49] (by decide)
  have Z907:=zl 17 0 [16,19,25,1,49] (by decide)
  have Z920:=zu 17 1 [19,21,25] (by decide)
  have Z921:=zu 17 1 [19,21,1] (by decide)
  have Z922:=zu 17 1 [19,21,49] (by decide)
  have Z923:=zu 17 1 [19,25,1] (by decide)
  have Z926:=zu 17 1 [21,25,1] (by decide)
  have Z927:=zu 17 1 [21,25,49] (by decide)
  have Z929:=zu 17 1 [25,1,49] (by decide)
  have Z930:=zl 17 1 [16,19,21,25,1] (by decide)
  have Z931:=zl 17 1 [16,19,21,25,49] (by decide)
  have Z932:=zl 17 1 [16,19,21,1,49] (by decide)
  have Z933:=zl 17 1 [16,19,25,1,49] (by decide)
  have Z934:=zl 17 1 [16,21,25,1,49] (by decide)
  have Z936:=m.sepC 18 (by decide)
  have Z941:=zu 18 0 [19,22,26] (by decide)
  have Z958:=zl 18 0 [19,16,22,26,50] (by decide)
  have Z959:=zl 18 0 [19,16,22,2,50] (by decide)
  have Z967:=zu 18 1 [19,22,26] (by decide)
  have Z969:=zu 18 1 [19,22,50] (by decide)
  have Z980:=zu 18 1 [22,26,50] (by decide)
  have Z981:=zu 18 1 [22,2,50] (by decide)
  have Z983:=zl 18 1 [19,16,22,26,2] (by decide)
  have Z984:=zl 18 1 [19,16,22,26,50] (by decide)
  have Z985:=zl 18 1 [19,16,22,2,50] (by decide)
  have Z986:=zl 18 1 [19,16,26,2,50] (by decide)
  have Z988:=zl 18 1 [16,22,26,2,50] (by decide)
  have Z989:=m.sepC 19 (by decide)
  have Z990:=zu 19 0 [18,17,23] (by decide)
  have Z992:=zu 19 0 [18,17,3] (by decide)
  have Z993:=zu 19 0 [18,17,51] (by decide)
  have Z995:=zu 19 0 [18,23,3] (by decide)
  have Z996:=zu 19 0 [18,23,51] (by decide)
  have Z999:=zu 19 0 [18,3,51] (by decide)
  have Z1001:=zu 19 0 [17,23,3] (by decide)
  have Z1002:=zu 19 0 [17,23,51] (by decide)
  have Z1005:=zu 19 0 [17,3,51] (by decide)
  have Z1008:=zu 19 0 [23,3,51] (by decide)
  have Z1016:=zu 19 1 [18,17,23] (by decide)
  have Z1017:=zu 19 1 [18,17,27] (by decide)
  have Z1020:=zu 19 1 [18,23,27] (by decide)
  have Z1021:=zu 19 1 [18,23,3] (by decide)
  have Z1022:=zu 19 1 [18,23,51] (by decide)
  have Z1023:=zu 19 1 [18,27,3] (by decide)
  have Z1024:=zu 19 1 [18,27,51] (by decide)
  have Z1025:=zu 19 1 [18,3,51] (by decide)
  have Z1026:=zu 19 1 [17,23,27] (by decide)
  have Z1027:=zu 19 1 [17,23,3] (by decide)
  have Z1028:=zu 19 1 [17,23,51] (by decide)
  have Z1029:=zu 19 1 [17,27,3] (by decide)
  have Z1030:=zu 19 1 [17,27,51] (by decide)
  have Z1031:=zu 19 1 [17,3,51] (by decide)
  have Z1032:=zu 19 1 [23,27,3] (by decide)
  have Z1033:=zu 19 1 [23,27,51] (by decide)
  have Z1035:=zu 19 1 [27,3,51] (by decide)
  have Z1038:=zl 19 1 [18,17,23,3,51] (by decide)
  have Z1042:=m.sepC 20 (by decide)
  have Z1044:=zu 20 0 [21,22,28] (by decide)
  have Z1064:=zl 20 0 [21,22,16,28,52] (by decide)
  have Z1065:=zl 20 0 [21,22,16,4,52] (by decide)
  have Z1068:=zl 20 0 [22,16,28,4,52] (by decide)
  have Z1070:=zu 20 1 [21,22,28] (by decide)
  have Z1071:=zu 20 1 [21,22,4] (by decide)
  have Z1072:=zu 20 1 [21,22,52] (by decide)
  have Z1076:=zu 20 1 [21,28,4] (by decide)
  have Z1077:=zu 20 1 [21,28,52] (by decide)
  have Z1082:=zu 20 1 [22,28,4] (by decide)
  have Z1083:=zu 20 1 [22,28,52] (by decide)
  have Z1088:=zu 20 1 [28,4,52] (by decide)
  have Z1089:=zl 20 1 [21,22,16,28,4] (by decide)
  have Z1090:=zl 20 1 [21,22,16,28,52] (by decide)
  have Z1091:=zl 20 1 [21,22,16,4,52] (by decide)
  have Z1093:=zl 20 1 [21,16,28,4,52] (by decide)
  have Z1094:=zl 20 1 [22,16,28,4,52] (by decide)
  have Z1095:=m.sepC 21 (by decide)
  have Z1096:=zu 21 0 [20,23,17] (by decide)
  have Z1097:=zu 21 0 [20,23,29] (by decide)
  have Z1098:=zu 21 0 [20,23,5] (by decide)
  have Z1099:=zu 21 0 [20,23,53] (by decide)
  have Z1100:=zu 21 0 [20,17,29] (by decide)
  have Z1101:=zu 21 0 [20,17,5] (by decide)
  have Z1102:=zu 21 0 [20,17,53] (by decide)
  have Z1103:=zu 21 0 [20,29,5] (by decide)
  have Z1104:=zu 21 0 [20,29,53] (by decide)
  have Z1105:=zu 21 0 [20,5,53] (by decide)
  have Z1106:=zu 21 0 [23,17,29] (by decide)
  have Z1107:=zu 21 0 [23,17,5] (by decide)
  have Z1108:=zu 21 0 [23,17,53] (by decide)
  have Z1109:=zu 21 0 [23,29,5] (by decide)
  have Z1110:=zu 21 0 [23,29,53] (by decide)
  have Z1111:=zu 21 0 [23,5,53] (by decide)
  have Z1112:=zu 21 0 [17,29,5] (by decide)
  have Z1113:=zu 21 0 [17,29,53] (by decide)
  have Z1114:=zu 21 0 [17,5,53] (by decide)
  have Z1115:=zu 21 0 [29,5,53] (by decide)
  have Z1119:=zl 21 0 [20,23,29,5,53] (by decide)
  have Z1122:=zu 21 1 [20,23,17] (by decide)
  have Z1124:=zu 21 1 [20,23,5] (by decide)
  have Z1127:=zu 21 1 [20,17,5] (by decide)
  have Z1128:=zu 21 1 [20,17,53] (by decide)
  have Z1131:=zu 21 1 [20,5,53] (by decide)
  have Z1133:=zu 21 1 [23,17,5] (by decide)
  have Z1134:=zu 21 1 [23,17,53] (by decide)
  have Z1140:=zu 21 1 [17,5,53] (by decide)
  have Z1142:=zl 21 1 [20,23,17,29,5] (by decide)
  have Z1143:=zl 21 1 [20,23,17,29,53] (by decide)
  have Z1144:=zl 21 1 [20,23,17,5,53] (by decide)
  have Z1145:=zl 21 1 [20,23,29,5,53] (by decide)
  have Z1146:=zl 21 1 [20,17,29,5,53] (by decide)
  have Z1147:=zl 21 1 [23,17,29,5,53] (by decide)
  have Z1148:=m.sepC 22 (by decide)
  have Z1149:=zu 22 0 [23,20,18] (by decide)
  have Z1150:=zu 22 0 [23,20,30] (by decide)
  have Z1151:=zu 22 0 [23,20,6] (by decide)
  have Z1152:=zu 22 0 [23,20,54] (by decide)
  have Z1153:=zu 22 0 [23,18,30] (by decide)
  have Z1154:=zu 22 0 [23,18,6] (by decide)
  have Z1155:=zu 22 0 [23,18,54] (by decide)
  have Z1158:=zu 22 0 [23,6,54] (by decide)
  have Z1159:=zu 22 0 [20,18,30] (by decide)
  have Z1160:=zu 22 0 [20,18,6] (by decide)
  have Z1161:=zu 22 0 [20,18,54] (by decide)
  have Z1163:=zu 22 0 [20,30,54] (by decide)
  have Z1164:=zu 22 0 [20,6,54] (by decide)
  have Z1167:=zu 22 0 [18,6,54] (by decide)
  have Z1168:=zu 22 0 [30,6,54] (by decide)
  have Z1175:=zu 22 1 [23,20,18] (by decide)
  have Z1176:=zu 22 1 [23,20,30] (by decide)
  have Z1177:=zu 22 1 [23,20,6] (by decide)
  have Z1178:=zu 22 1 [23,20,54] (by decide)
  have Z1179:=zu 22 1 [23,18,30] (by decide)
  have Z1180:=zu 22 1 [23,18,6] (by decide)
  have Z1181:=zu 22 1 [23,18,54] (by decide)
  have Z1182:=zu 22 1 [23,30,6] (by decide)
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
  have Z1195:=zl 22 1 [23,20,18,30,6] (by decide)
  have Z1196:=zl 22 1 [23,20,18,30,54] (by decide)
  have Z1197:=zl 22 1 [23,20,18,6,54] (by decide)
  have Z1198:=zl 22 1 [23,20,30,6,54] (by decide)
  have Z1199:=zl 22 1 [23,18,30,6,54] (by decide)
  have Z1201:=m.sepC 23 (by decide)
  have Z1203:=zu 23 0 [22,21,31] (by decide)
  have Z1204:=zu 23 0 [22,21,7] (by decide)
  have Z1206:=zu 23 0 [22,19,31] (by decide)
  have Z1207:=zu 23 0 [22,19,7] (by decide)
  have Z1209:=zu 23 0 [22,31,7] (by decide)
  have Z1212:=zu 23 0 [21,19,31] (by decide)
  have Z1213:=zu 23 0 [21,19,7] (by decide)
  have Z1215:=zu 23 0 [21,31,7] (by decide)
  have Z1218:=zu 23 0 [19,31,7] (by decide)
  have Z1222:=zl 23 0 [22,21,19,31,7] (by decide)
  have Z1223:=zl 23 0 [22,21,19,31,55] (by decide)
  have Z1224:=zl 23 0 [22,21,19,7,55] (by decide)
  have Z1226:=zl 23 0 [22,19,31,7,55] (by decide)
  have Z1229:=zu 23 1 [22,21,31] (by decide)
  have Z1231:=zu 23 1 [22,21,55] (by decide)
  have Z1234:=zu 23 1 [22,19,55] (by decide)
  have Z1236:=zu 23 1 [22,31,55] (by decide)
  have Z1238:=zu 23 1 [21,19,31] (by decide)
  have Z1240:=zu 23 1 [21,19,55] (by decide)
  have Z1242:=zu 23 1 [21,31,55] (by decide)
  have Z1245:=zu 23 1 [19,31,55] (by decide)
  have Z1248:=zl 23 1 [22,21,19,31,7] (by decide)
  have Z1254:=m.sepC 24 (by decide)
  have Z1255:=zu 24 0 [25,26,28] (by decide)
  have Z1258:=zu 24 0 [25,26,56] (by decide)
  have Z1281:=zu 24 1 [25,26,28] (by decide)
  have Z1287:=zu 24 1 [25,28,56] (by decide)
  have Z1293:=zu 24 1 [26,28,56] (by decide)
  have Z1301:=zl 24 1 [25,26,28,16,8] (by decide)
  have Z1302:=zl 24 1 [25,26,28,16,56] (by decide)
  have Z1304:=zl 24 1 [25,26,16,8,56] (by decide)
  have Z1305:=zl 24 1 [25,28,16,8,56] (by decide)
  have Z1306:=zl 24 1 [26,28,16,8,56] (by decide)
  have Z1307:=m.sepC 25 (by decide)
  have Z1312:=zu 25 0 [24,29,17] (by decide)
  have Z1313:=zu 25 0 [24,29,9] (by decide)
  have Z1314:=zu 25 0 [24,29,57] (by decide)
  have Z1315:=zu 25 0 [24,17,9] (by decide)
  have Z1316:=zu 25 0 [24,17,57] (by decide)
  have Z1317:=zu 25 0 [24,9,57] (by decide)
  have Z1324:=zu 25 0 [29,17,9] (by decide)
  have Z1325:=zu 25 0 [29,17,57] (by decide)
  have Z1326:=zu 25 0 [29,9,57] (by decide)
  have Z1327:=zu 25 0 [17,9,57] (by decide)
  have Z1329:=zl 25 0 [24,27,29,17,57] (by decide)
  have Z1330:=zl 25 0 [24,27,29,9,57] (by decide)
  have Z1333:=zl 25 0 [27,29,17,9,57] (by decide)
  have Z1335:=zu 25 1 [24,27,17] (by decide)
  have Z1336:=zu 25 1 [24,27,9] (by decide)
  have Z1337:=zu 25 1 [24,27,57] (by decide)
  have Z1342:=zu 25 1 [24,17,57] (by decide)
  have Z1347:=zu 25 1 [27,17,9] (by decide)
  have Z1348:=zu 25 1 [27,17,57] (by decide)
  have Z1349:=zu 25 1 [27,9,57] (by decide)
  have Z1353:=zu 25 1 [17,9,57] (by decide)
  have Z1358:=zl 25 1 [24,29,17,9,57] (by decide)
  have Z1360:=m.sepC 26 (by decide)
  have Z1381:=zl 26 0 [27,24,30,18,10] (by decide)
  have Z1382:=zl 26 0 [27,24,30,18,58] (by decide)
  have Z1383:=zl 26 0 [27,24,30,10,58] (by decide)
  have Z1384:=zl 26 0 [27,24,18,10,58] (by decide)
  have Z1385:=zl 26 0 [27,30,18,10,58] (by decide)
  have Z1387:=zu 26 1 [27,24,30] (by decide)
  have Z1388:=zu 26 1 [27,24,18] (by decide)
  have Z1390:=zu 26 1 [27,24,58] (by decide)
  have Z1391:=zu 26 1 [27,30,18] (by decide)
  have Z1393:=zu 26 1 [27,30,58] (by decide)
  have Z1394:=zu 26 1 [27,18,10] (by decide)
  have Z1395:=zu 26 1 [27,18,58] (by decide)
  have Z1403:=zu 26 1 [30,18,10] (by decide)
  have Z1404:=zu 26 1 [30,18,58] (by decide)
  have Z1412:=zl 26 1 [24,30,18,10,58] (by decide)
  have Z1440:=zu 27 1 [26,25,31] (by decide)
  have Z1441:=zu 27 1 [26,25,19] (by decide)
  have Z1442:=zu 27 1 [26,25,11] (by decide)
  have Z1444:=zu 27 1 [26,31,19] (by decide)
  have Z1445:=zu 27 1 [26,31,11] (by decide)
  have Z1447:=zu 27 1 [26,19,11] (by decide)
  have Z1450:=zu 27 1 [25,31,19] (by decide)
  have Z1451:=zu 27 1 [25,31,11] (by decide)
  have Z1453:=zu 27 1 [25,19,11] (by decide)
  have Z1456:=zu 27 1 [31,19,11] (by decide)
  have Z1461:=zl 27 1 [26,25,31,19,59] (by decide)
  have Z1462:=zl 27 1 [26,25,31,11,59] (by decide)
  have Z1463:=zl 27 1 [26,25,19,11,59] (by decide)
  have Z1464:=zl 27 1 [26,31,19,11,59] (by decide)
  have Z1465:=zl 27 1 [25,31,19,11,59] (by decide)
  have Z1466:=m.sepC 28 (by decide)
  have Z1467:=zu 28 0 [29,30,24] (by decide)
  have Z1468:=zu 28 0 [29,30,20] (by decide)
  have Z1471:=zu 28 0 [29,24,20] (by decide)
  have Z1477:=zu 28 0 [30,24,20] (by decide)
  have Z1489:=zl 28 0 [29,30,24,12,60] (by decide)
  have Z1490:=zl 28 0 [29,30,20,12,60] (by decide)
  have Z1491:=zl 28 0 [29,24,20,12,60] (by decide)
  have Z1503:=zu 28 1 [30,24,20] (by decide)
  have Z1506:=zu 28 1 [30,20,12] (by decide)
  have Z1507:=zu 28 1 [30,20,60] (by decide)
  have Z1509:=zu 28 1 [24,20,12] (by decide)
  have Z1510:=zu 28 1 [24,20,60] (by decide)
  have Z1513:=zl 28 1 [29,30,24,20,12] (by decide)
  have Z1514:=zl 28 1 [29,30,24,20,60] (by decide)
  have Z1515:=zl 28 1 [29,30,24,12,60] (by decide)
  have Z1516:=zl 28 1 [29,30,20,12,60] (by decide)
  have Z1517:=zl 28 1 [29,24,20,12,60] (by decide)
  have Z1518:=zl 28 1 [30,24,20,12,60] (by decide)
  have Z1520:=zu 29 0 [28,31,25] (by decide)
  have Z1522:=zu 29 0 [28,31,13] (by decide)
  have Z1523:=zu 29 0 [28,31,61] (by decide)
  have Z1524:=zu 29 0 [28,25,21] (by decide)
  have Z1525:=zu 29 0 [28,25,13] (by decide)
  have Z1526:=zu 29 0 [28,25,61] (by decide)
  have Z1527:=zu 29 0 [28,21,13] (by decide)
  have Z1528:=zu 29 0 [28,21,61] (by decide)
  have Z1529:=zu 29 0 [28,13,61] (by decide)
  have Z1531:=zu 29 0 [31,25,13] (by decide)
  have Z1532:=zu 29 0 [31,25,61] (by decide)
  have Z1533:=zu 29 0 [31,21,13] (by decide)
  have Z1534:=zu 29 0 [31,21,61] (by decide)
  have Z1535:=zu 29 0 [31,13,61] (by decide)
  have Z1536:=zu 29 0 [25,21,13] (by decide)
  have Z1538:=zu 29 0 [25,13,61] (by decide)
  have Z1539:=zu 29 0 [21,13,61] (by decide)
  have Z1572:=m.sepC 30 (by decide)
  have Z1573:=zu 30 0 [31,28,26] (by decide)
  have Z1574:=zu 30 0 [31,28,22] (by decide)
  have Z1575:=zu 30 0 [31,28,14] (by decide)
  have Z1576:=zu 30 0 [31,28,62] (by decide)
  have Z1577:=zu 30 0 [31,26,22] (by decide)
  have Z1578:=zu 30 0 [31,26,14] (by decide)
  have Z1579:=zu 30 0 [31,26,62] (by decide)
  have Z1580:=zu 30 0 [31,22,14] (by decide)
  have Z1581:=zu 30 0 [31,22,62] (by decide)
  have Z1582:=zu 30 0 [31,14,62] (by decide)
  have Z1583:=zu 30 0 [28,26,22] (by decide)
  have Z1584:=zu 30 0 [28,26,14] (by decide)
  have Z1585:=zu 30 0 [28,26,62] (by decide)
  have Z1586:=zu 30 0 [28,22,14] (by decide)
  have Z1587:=zu 30 0 [28,22,62] (by decide)
  have Z1588:=zu 30 0 [28,14,62] (by decide)
  have Z1589:=zu 30 0 [26,22,14] (by decide)
  have Z1590:=zu 30 0 [26,22,62] (by decide)
  have Z1591:=zu 30 0 [26,14,62] (by decide)
  have Z1592:=zu 30 0 [22,14,62] (by decide)
  have Z1593:=zl 30 0 [31,28,26,22,14] (by decide)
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
  have Z1620:=zl 30 1 [31,28,26,22,62] (by decide)
  have Z1621:=zl 30 1 [31,28,26,14,62] (by decide)
  have Z1624:=zl 30 1 [28,26,22,14,62] (by decide)
  have Z1625:=m.sepC 31 (by decide)
  have Z1627:=zu 31 0 [30,29,23] (by decide)
  have Z1633:=zu 31 0 [30,23,15] (by decide)
  have Z1639:=zu 31 0 [29,23,15] (by decide)
  have Z1641:=zu 31 0 [29,15,63] (by decide)
  have Z1647:=zl 31 0 [30,29,27,23,63] (by decide)
  have Z1656:=zu 31 1 [30,27,23] (by decide)
  have Z1658:=zu 31 1 [30,27,63] (by decide)
  have Z1669:=zu 31 1 [27,23,63] (by decide)
  have Z1675:=zl 31 1 [30,29,23,15,63] (by decide)
  have Z1731:=m.sepC 33 (by decide)
  have Z1742:=zu 33 0 [35,37,41] (by decide)
  have Z1746:=zu 33 0 [35,41,1] (by decide)
  have Z1754:=zl 33 0 [32,35,37,49,1] (by decide)
  have Z1755:=zl 33 0 [32,35,41,49,1] (by decide)
  have Z1756:=zl 33 0 [32,37,41,49,1] (by decide)
  have Z1778:=zl 33 1 [32,35,37,41,49] (by decide)
  have Z1779:=zl 33 1 [32,35,37,41,1] (by decide)
  have Z1780:=zl 33 1 [32,35,37,49,1] (by decide)
  have Z1781:=zl 33 1 [32,35,41,49,1] (by decide)
  have Z1782:=zl 33 1 [32,37,41,49,1] (by decide)
  have Z1833:=zl 34 1 [35,32,38,50,2] (by decide)
  have Z1840:=zu 35 0 [34,33,51] (by decide)
  have Z1841:=zu 35 0 [34,33,3] (by decide)
  have Z1847:=zu 35 0 [34,51,3] (by decide)
  have Z1853:=zu 35 0 [33,51,3] (by decide)
  have Z1858:=zl 35 0 [34,33,39,43,51] (by decide)
  have Z1859:=zl 35 0 [34,33,39,43,3] (by decide)
  have Z1862:=zl 35 0 [34,39,43,51,3] (by decide)
  have Z1863:=zl 35 0 [33,39,43,51,3] (by decide)
  have Z1939:=zl 36 1 [37,38,32,52,4] (by decide)
  have Z1949:=zu 37 0 [36,33,53] (by decide)
  have Z1962:=zu 37 0 [33,53,5] (by decide)
  have Z1964:=zl 37 0 [36,39,33,45,53] (by decide)
  have Z1965:=zl 37 0 [36,39,33,45,5] (by decide)
  have Z1967:=zl 37 0 [36,39,45,53,5] (by decide)
  have Z1969:=zl 37 0 [39,33,45,53,5] (by decide)
  have Z2017:=zl 38 0 [39,36,34,46,54] (by decide)
  have Z2018:=zl 38 0 [39,36,34,46,6] (by decide)
  have Z2020:=zl 38 0 [39,36,46,54,6] (by decide)
  have Z2021:=zl 38 0 [39,34,46,54,6] (by decide)
  have Z2022:=zl 38 0 [36,34,46,54,6] (by decide)
  have Z2155:=m.sepC 41 (by decide)
  have Z2175:=zu 41 0 [33,57,9] (by decide)
  have Z2176:=zl 41 0 [40,43,45,33,57] (by decide)
  have Z2177:=zl 41 0 [40,43,45,33,9] (by decide)
  have Z2178:=zl 41 0 [40,43,45,57,9] (by decide)
  have Z2179:=zl 41 0 [40,43,33,57,9] (by decide)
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
  have Z2329:=m.sepC 45 (by decide)
  have Z2336:=zu 45 0 [44,41,13] (by decide)
  have Z2338:=zu 45 0 [44,37,13] (by decide)
  have Z2339:=zu 45 0 [44,61,13] (by decide)
  have Z2472:=zu 47 1 [45,43,39] (by decide)
  have Z2484:=zl 47 1 [46,45,43,63,15] (by decide)
  have Z2505:=zl 48 0 [49,50,52,56,32,16] (by decide)
  have Z2521:=zl 48 1 [49,50,52,56,32,16] (by decide)
  have Z2522:=m.sepC 49 (by decide)
  have Z2574:=zl 49 1 [51,53,57,33,17] (by decide)
  have Z2626:=zl 50 1 [51,54,58,34,18] (by decide)
  have Z2628:=m.sepC 51 (by decide)
  have Z2636:=zu 51 0 [50,59,35] (by decide)
  have Z2648:=zu 51 0 [59,35,19] (by decide)
  have Z2650:=zl 51 0 [50,49,55,59,19] (by decide)
  have Z2651:=zl 51 0 [50,49,55,35,19] (by decide)
  have Z2652:=zl 51 0 [50,49,59,35,19] (by decide)
  have Z2661:=zu 51 1 [50,55,19] (by decide)
  have Z2667:=zu 51 1 [49,55,19] (by decide)
  have Z2678:=zl 51 1 [50,49,59,35,19] (by decide)
  have Z2734:=m.sepC 53 (by decide)
  have Z2754:=zu 53 0 [61,37,21] (by decide)
  have Z2756:=zl 53 0 [52,55,49,61,21] (by decide)
  have Z2757:=zl 53 0 [52,55,49,37,21] (by decide)
  have Z2762:=zu 53 1 [52,55,61] (by decide)
  have Z2764:=zu 53 1 [52,55,21] (by decide)
  have Z2769:=zu 53 1 [52,61,21] (by decide)
  have Z2771:=zu 53 1 [55,49,61] (by decide)
  have Z2773:=zu 53 1 [55,49,21] (by decide)
  have Z2775:=zu 53 1 [55,61,21] (by decide)
  have Z2778:=zu 53 1 [49,61,21] (by decide)
  have Z2785:=zl 53 1 [52,49,61,37,21] (by decide)
  have Z2787:=m.sepC 54 (by decide)
  have Z2801:=zu 54 0 [52,62,38] (by decide)
  have Z2807:=zu 54 0 [62,38,22] (by decide)
  have Z2809:=zl 54 0 [55,52,50,62,22] (by decide)
  have Z2815:=zu 54 1 [55,52,62] (by decide)
  have Z2817:=zu 54 1 [55,52,22] (by decide)
  have Z2818:=zu 54 1 [55,50,62] (by decide)
  have Z2820:=zu 54 1 [55,50,22] (by decide)
  have Z2822:=zu 54 1 [55,62,22] (by decide)
  have Z2828:=zu 54 1 [52,62,22] (by decide)
  have Z2831:=zu 54 1 [50,62,22] (by decide)
  have Z2839:=zl 54 1 [52,50,62,38,22] (by decide)
  have Z2869:=zu 55 1 [54,53,39] (by decide)
  have Z2871:=zu 55 1 [54,51,63] (by decide)
  have Z2872:=zu 55 1 [54,51,39] (by decide)
  have Z2873:=zu 55 1 [54,51,23] (by decide)
  have Z2874:=zu 55 1 [54,63,39] (by decide)
  have Z2875:=zu 55 1 [54,63,23] (by decide)
  have Z2876:=zu 55 1 [54,39,23] (by decide)
  have Z2878:=zu 55 1 [53,51,39] (by decide)
  have Z2880:=zu 55 1 [53,63,39] (by decide)
  have Z2882:=zu 55 1 [53,39,23] (by decide)
  have Z2883:=zu 55 1 [51,63,39] (by decide)
  have Z2884:=zu 55 1 [51,63,23] (by decide)
  have Z2885:=zu 55 1 [51,39,23] (by decide)
  have Z2886:=zu 55 1 [63,39,23] (by decide)
  have Z2888:=zl 55 1 [54,53,51,63,23] (by decide)
  have Z2916:=zl 56 0 [57,58,60,40,24] (by decide)
  have Z2942:=zl 56 1 [57,58,60,40,24] (by decide)
  have Z2946:=m.sepC 57 (by decide)
  have Z2947:=zu 57 0 [56,59,61] (by decide)
  have Z2950:=zu 57 0 [56,59,25] (by decide)
  have Z2956:=zu 57 0 [56,41,25] (by decide)
  have Z2957:=zu 57 0 [59,61,49] (by decide)
  have Z2958:=zu 57 0 [59,61,41] (by decide)
  have Z2959:=zu 57 0 [59,61,25] (by decide)
  have Z2962:=zu 57 0 [59,41,25] (by decide)
  have Z2965:=zu 57 0 [61,41,25] (by decide)
  have Z2966:=zu 57 0 [49,41,25] (by decide)
  have Z2971:=zl 57 0 [56,61,49,41,25] (by decide)
  have Z2978:=zu 57 1 [56,61,41] (by decide)
  have Z2979:=zu 57 1 [56,61,25] (by decide)
  have Z2989:=zu 57 1 [61,49,41] (by decide)
  have Z2990:=zu 57 1 [61,49,25] (by decide)
  have Z2991:=zu 57 1 [61,41,25] (by decide)
  have Z2992:=zu 57 1 [49,41,25] (by decide)
  have Z2993:=zl 57 1 [56,59,61,49,41] (by decide)
  have Z2994:=zl 57 1 [56,59,61,49,25] (by decide)
  have Z2995:=zl 57 1 [56,59,61,41,25] (by decide)
  have Z2996:=zl 57 1 [56,59,49,41,25] (by decide)
  have Z2997:=zl 57 1 [56,61,49,41,25] (by decide)
  have Z2998:=zl 57 1 [59,61,49,41,25] (by decide)
  have Z2999:=m.sepC 58 (by decide)
  have Z3047:=zl 58 1 [59,56,62,50,26] (by decide)
  have Z3063:=zu 59 0 [57,63,51] (by decide)
  have Z3073:=zl 59 0 [58,57,63,51,43] (by decide)
  have Z3074:=zl 59 0 [58,57,63,51,27] (by decide)
  have Z3075:=zl 59 0 [58,57,63,43,27] (by decide)
  have Z3076:=zl 59 0 [58,57,51,43,27] (by decide)
  have Z3077:=zl 59 0 [58,63,51,43,27] (by decide)
  have Z3078:=zl 59 0 [57,63,51,43,27] (by decide)
  have Z3105:=m.sepC 60 (by decide)
  have Z3158:=m.sepC 61 (by decide)
  have Z3169:=zu 61 0 [63,57,53] (by decide)
  have Z3171:=zu 61 0 [63,57,29] (by decide)
  have Z3173:=zu 61 0 [63,53,29] (by decide)
  have Z3176:=zu 61 0 [57,53,29] (by decide)
  have Z3179:=zl 61 0 [60,63,57,53,45] (by decide)
  have Z3181:=zl 61 0 [60,63,57,45,29] (by decide)
  have Z3182:=zl 61 0 [60,63,53,45,29] (by decide)
  have Z3183:=zl 61 0 [60,57,53,45,29] (by decide)
  have Z3186:=zu 61 1 [60,63,53] (by decide)
  have Z3189:=zu 61 1 [60,57,53] (by decide)
  have Z3195:=zu 61 1 [63,57,53] (by decide)
  have Z3201:=zu 61 1 [57,53,45] (by decide)
  have Z3205:=zl 61 1 [60,63,57,53,45] (by decide)
  have Z3206:=zl 61 1 [60,63,57,53,29] (by decide)
  have Z3207:=zl 61 1 [60,63,57,45,29] (by decide)
  have Z3208:=zl 61 1 [60,63,53,45,29] (by decide)
  have Z3209:=zl 61 1 [60,57,53,45,29] (by decide)
  have Z3210:=zl 61 1 [63,57,53,45,29] (by decide)
  have Z3211:=m.sepC 62 (by decide)
  have Z3220:=zu 62 0 [63,54,30] (by decide)
  have Z3232:=zl 62 0 [63,60,58,54,46] (by decide)
  have Z3234:=zl 62 0 [63,60,58,46,30] (by decide)
  have Z3235:=zl 62 0 [63,60,54,46,30] (by decide)
  have Z3236:=zl 62 0 [63,58,54,46,30] (by decide)
  have Z3237:=zl 62 0 [60,58,54,46,30] (by decide)
  have Z3239:=zu 62 1 [63,60,54] (by decide)
  have Z3241:=zu 62 1 [63,60,30] (by decide)
  have Z3252:=zu 62 1 [60,54,30] (by decide)
  have Z3258:=zl 62 1 [63,60,58,54,46] (by decide)
  have Z3260:=zl 62 1 [63,60,58,46,30] (by decide)
  have Z3261:=zl 62 1 [63,60,54,46,30] (by decide)
  have Z3262:=zl 62 1 [63,58,54,46,30] (by decide)
  have Z3263:=zl 62 1 [60,58,54,46,30] (by decide)
  have Z3264:=m.sepC 63 (by decide)
  have Z3265:=zu 63 0 [62,61,59] (by decide)
  have Z3268:=zu 63 0 [62,61,31] (by decide)
  have Z3271:=zu 63 0 [62,59,31] (by decide)
  have Z3277:=zu 63 0 [61,59,31] (by decide)
  have Z3292:=zu 63 1 [62,61,55] (by decide)
  have Z3293:=zu 63 1 [62,61,47] (by decide)
  have Z3294:=zu 63 1 [62,61,31] (by decide)
  have Z3298:=zu 63 1 [62,55,47] (by decide)
  have Z3299:=zu 63 1 [62,55,31] (by decide)
  have Z3300:=zu 63 1 [62,47,31] (by decide)
  intro h14 h16 h78 h92 h94 h104 h112 h120 h124
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := (m.pinC 0 0 (by decide))
  have u65 := (m.pinC 0 1 (by decide))
  have u80 := (R u16 (m.sepC 15 (by decide)) 16)
  have u28 := (R u92 (m.sepC 27 (by decide)) 92)
  have u40 := (R u104 (m.sepC 39 (by decide)) 104)
  have u103 := (R u120 (R u112 (R u104 (zu 39 1 [38,47,55] (by decide)) 104) 112) 120)
  have u102 := (R u120 (R u112 (R u104 (zu 39 1 [37,47,55] (by decide)) 104) 112) 120)
  have u100 := (R u120 (R u112 (R u104 (zu 39 1 [35,47,55] (by decide)) 104) 112) 120)
  have u72 := (R u120 (R u112 (R u104 (zu 39 1 [47,55,7] (by decide)) 104) 112) 120)
  have u43 := (m.pinC 42 0 (by decide))
  have u107 := (m.pinC 42 1 (by decide))
  have u45 := (m.pinC 44 0 (by decide))
  have u109 := (m.pinC 44 1 (by decide))
  have u111 := (R u112 (R u109 (R u107 (zu 46 1 [47,44,42] (by decide)) 107) 109) 112)
  have u49 := (m.pinC 48 0 (by decide))
  have u113 := (m.pinC 48 1 (by decide))
  have u56 := (R u120 (m.sepC 55 (by decide)) 120)
  have bk1 := C4Bank424224423x1 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u1 (@R f) m.upC
  have bk43 := C4Bank424224423x43 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u43 (@R f) m.upC
  have bk45 := C4Bank424224423x45 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u45 (@R f) m.upC
  have bk49 := C4Bank424224423x49 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u49 (@R f) m.upC
  have bk65 := C4Bank424224423x65 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u65 (@R f) m.upC
  have bk107 := C4Bank424224423x107 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u107 (@R f) m.upC
  have bk109 := C4Bank424224423x109 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u109 (@R f) m.upC
  have bk113 := C4Bank424224423x113 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u113 (@R f) m.upC
  have good : Claims4 f s24998 := ⟨⟨⟨⟨⟨⟨bk1.1.1.1.1.2.1,(zp true [11,21] [32] 0 1 (by decide)),bk1.1.1.1.1.2.1,bk1.1.1.1.1.2.1⟩,⟨(R u92 Z1032 92),(zp true [11,26,41] [] 0 0 (by decide)),(R u92 Z1032 92),(R u92 Z1032 92)⟩,⟨Z1612,(zp true [28,31,61] [] 0 0 (by decide)),Z1612,Z1612⟩,⟨Z2957,(zp false [17,18,54] [] 0 0 (by decide)),Z2957,Z2957⟩⟩,⟨⟨(R (R Z190 u72 72) u100 100),(R (zp true [31,59] [32] 0 1 (by decide)) u124 124),(R (R Z190 u72 72) u100 100),(R (R Z190 u72 72) u100 100)⟩,⟨Z1154,(zp true [14,25,26] [] 0 0 (by decide)),Z1154,Z1154⟩,⟨Z2155,(R (zp false [20,29] [40] 1 0 (by decide)) u94 94),Z2155,Z2155⟩,⟨Z3201,(R (zp false [23,29,51] [] 0 0 (by decide)) u94 94),Z3201,Z3201⟩⟩,⟨⟨Z488,(R (R (zp true [7,21,59] [] 0 0 (by decide)) u72 72) u124 124),Z488,Z488⟩,⟨Z1304,(R (zp true [19,28,59] [] 0 0 (by decide)) u124 124),Z1304,Z1304⟩,⟨bk109.2.1.2.2.2.1,(R (zp false [3,24,29] [] 0 0 (by decide)) u94 94),bk109.2.1.2.2.2.1,bk109.2.1.2.2.2.1⟩,(zb 17 1 (by decide))⟩,⟨⟨(R u49 bk1.1.2.2.2.1.2 49),(R (R (zp true [7,59,61] [] 0 0 (by decide)) u72 72) u124 124),(R u49 bk1.1.2.2.2.1.2 49),(R u49 bk1.1.2.2.2.1.2 49)⟩,⟨Z1491,(R (zp true [22,25,59] [] 0 0 (by decide)) u124 124),Z1491,Z1491⟩,⟨bk49.2.2.1.1.1,(zp false [5,33,51] [] 0 0 (by decide)),bk49.2.2.1.1.1,bk49.2.2.1.1.1⟩,(zb 44 1 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.1.1,(zp true [14,25] [32] 0 1 (by decide)),bk65.1.2.1.1.1,bk65.1.2.1.1.1⟩,⟨Z1088,(R (zp true [11,31,59] [] 0 0 (by decide)) u124 124),Z1088,Z1088⟩,⟨(R u92 Z1656 92),(R (zp true [31,37,62] [] 0 0 (by decide)) u102 102),(R u92 Z1656 92),(R u92 Z1656 92)⟩,⟨(R Z2996 u124 124),(R (zp false [17,29,33] [] 0 0 (by decide)) u94 94),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨bk65.2.2.1.1.1,(R (zp true [7,11,21] [] 0 0 (by decide)) u72 72),bk65.2.2.1.1.1,bk65.2.2.1.1.1⟩,⟨Z1181,(zp true [14,28,61] [] 0 0 (by decide)),Z1181,Z1181⟩,⟨bk43.1.2.2.1.1,(R (zp false [29,57] [46] 0 0 (by decide)) u94 94),bk43.1.2.2.1.1,bk43.1.2.2.1.1⟩,⟨Z3252,(R (zp false [29,30,53] [] 0 0 (by decide)) u94 94),Z3252,Z3252⟩⟩,⟨⟨bk43.1.1.1.2.2.2,(R (zp true [7,25,31] [] 0 0 (by decide)) u72 72),bk43.1.1.1.2.2.2,bk43.1.1.1.2.2.2⟩,⟨(R Z1333 u28 28),(R (zp true [19,59,62] [] 0 0 (by decide)) u124 124),(R Z1333 u28 28),(R Z1333 u28 28)⟩,⟨bk113.1.2.1.1.1,(zp false [5,6,53] [] 0 0 (by decide)),bk113.1.2.1.1.1,bk113.1.2.1.1.1⟩,(zb 23 2 (by decide))⟩,⟨⟨Z922,(zp true [11,14,62] [] 0 0 (by decide)),Z922,Z922⟩,⟨(R u14 Z1525 14),(zp true [22,31,62] [] 0 0 (by decide)),(R u14 Z1525 14),(R u14 Z1525 14)⟩,⟨(R Z2757 u56 56),(zp false [6,17,53] [] 0 0 (by decide)),(R Z2757 u56 56),(R Z2757 u56 56)⟩,(m.conC 9 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.1,(R (zp true [19,38] [32] 0 1 (by decide)) u103 103),bk65.1.2.2.1.2.1,bk65.1.2.2.1.2.1⟩,⟨Z1105,(zp true [11,41,61] [] 0 0 (by decide)),Z1105,Z1105⟩,⟨(R (R Z1780 u100 100) u102 102),(R (zp true [37,41,62] [] 0 0 (by decide)) u102 102),(R (R Z1780 u100 100) u102 102),(R (R Z1780 u100 100) u102 102)⟩,⟨Z3063,(zp false [18,23,51] [] 0 0 (by decide)),Z3063,Z3063⟩⟩,⟨⟨Z320,(R (zp true [7,14,25] [] 0 0 (by decide)) u72 72),Z320,Z320⟩,⟨Z1199,(R (zp true [14,41,59] [] 0 0 (by decide)) u124 124),Z1199,Z1199⟩,⟨bk43.2.1.1.2.2.2,(zp false [3,5,54] [] 0 0 (by decide)),bk43.2.1.1.2.2.2,bk43.2.1.1.2.2.2⟩,⟨(R u112 Z3300 112),(zp false [54,57,63] [] 0 0 (by decide)),(R u112 Z3300 112),(R u112 Z3300 112)⟩⟩,⟨⟨(R Z613 u80 80),(R (zp true [7,26,62] [] 0 0 (by decide)) u72 72),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u92 Z1387 92),(zp true [21,26,62] [] 0 0 (by decide)),(R u92 Z1387 92),(R u92 Z1387 92)⟩,⟨bk113.1.2.1.2.2.2,(zp false [5,17,33] [] 0 0 (by decide)),bk113.1.2.1.2.2.2,bk113.1.2.1.2.2.2⟩,(zb 31 5 (by decide))⟩,⟨⟨Z980,(zp true [11,21,26] [] 0 0 (by decide)),Z980,Z980⟩,⟨Z1575,(R (zp true [25,31,59] [] 0 0 (by decide)) u124 124),Z1575,Z1575⟩,⟨(R u120 Z2820 120),(R (zp false [6,29,63] [] 0 0 (by decide)) u94 94),(R u120 Z2820 120),(R u120 Z2820 120)⟩,(zb 61 2 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.2,(R (zp true [26,38] [32] 0 1 (by decide)) u103 103),bk65.2.1.1.2.1.2,bk65.2.1.1.2.1.2⟩,⟨Z1131,(zp true [14,21,31] [] 0 0 (by decide)),Z1131,Z1131⟩,⟨Z1962,(R (zp false [6,29] [40] 0 0 (by decide)) u94 94),Z1962,Z1962⟩,⟨bk109.2.2.2.2.2.1,(zp false [20,23,57] [] 0 0 (by decide)),bk109.2.2.2.2.2.1,bk109.2.2.2.2.2.1⟩⟩,⟨⟨(R u16 Z364 16),(R (zp true [7,19,31] [] 0 0 (by decide)) u72 72),(R u16 Z364 16),(R u16 Z364 16)⟩,⟨(R u120 Z1231 120),(zp true [19,22,31] [] 0 0 (by decide)),(R u120 Z1231 120),(R u120 Z1231 120)⟩,⟨bk109.1.2.2.1.2,(zp false [3,17,51] [] 0 0 (by decide)),bk109.1.2.2.1.2,bk109.1.2.2.1.2⟩,(zb 6 1 (by decide))⟩,⟨⟨Z724,(R (R (R (zp true [7,35,37] [] 0 0 (by decide)) u72 72) u100 100) u102 102),Z724,Z724⟩,⟨(R u92 Z1450 92),(R (zp true [21,35,62] [] 0 0 (by decide)) u100 100),(R u92 Z1450 92),(R u92 Z1450 92)⟩,⟨bk113.2.1.1.2.2.1,(zp false [5,23,33] [] 0 0 (by decide)),bk113.2.1.1.2.2.1,bk113.2.1.1.2.2.1⟩,(zb 38 0 (by decide))⟩,⟨⟨Z1005,(zp true [11,22,41] [] 0 0 (by decide)),Z1005,Z1005⟩,⟨Z1591,(R (zp true [26,31,37] [] 0 0 (by decide)) u102 102),Z1591,Z1591⟩,⟨(R u120 Z2884 120),(zp false [9,24,57] [] 0 0 (by decide)),(R u120 Z2884 120),(R u120 Z2884 120)⟩,(R (zp true [7,25] [32] 0 0 (by decide)) u72 72)⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.1,(zp true [11,31] [32] 0 1 (by decide)),bk65.1.1.1.2.1,bk65.1.1.1.2.1⟩,⟨Z1042,(zp true [11,28,31] [] 0 0 (by decide)),Z1042,Z1042⟩,⟨Z1616,(zp true [28,41,61] [] 0 0 (by decide)),Z1616,Z1616⟩,⟨Z2965,(zp false [17,20,53] [] 0 0 (by decide)),Z2965,Z2965⟩⟩,⟨⟨bk1.2.2.1.2.1.2,(zp true [31,62] [32] 0 1 (by decide)),bk1.2.2.1.2.1.2,bk1.2.2.1.2.1.2⟩,⟨Z1160,(R (zp true [14,25,59] [] 0 0 (by decide)) u124 124),Z1160,Z1160⟩,⟨Z2178,(zp false [20,53] [40] 1 0 (by decide)),Z2178,Z2178⟩,⟨(R Z3208 u94 94),(R (zp false [23,29,63] [] 0 0 (by decide)) u94 94),(R Z3208 u94 94),(R Z3208 u94 94)⟩⟩,⟨⟨Z501,(R (zp true [7,22,26] [] 0 0 (by decide)) u72 72),Z501,Z501⟩,⟨Z1312,(R (zp true [19,31,37] [] 0 0 (by decide)) u102 102),Z1312,Z1312⟩,⟨(R u112 (R u104 Z2472 104) 112),(R (zp false [3,29,57] [] 0 0 (by decide)) u94 94),(R u112 (R u104 Z2472 104) 112),(R u112 (R u104 Z2472 104) 112)⟩,(zb 18 0 (by decide))⟩,⟨⟨(R u113 bk65.1.2.2.2.1.2 113),(zp true [11,14,21] [] 0 0 (by decide)),(R u113 bk65.1.2.2.2.1.2 113),(R u113 bk65.1.2.2.2.1.2 113)⟩,⟨Z1509,(zp true [22,26,62] [] 0 0 (by decide)),Z1509,Z1509⟩,⟨bk49.2.1.2.2.2.1,(zp false [5,51,53] [] 0 0 (by decide)),bk49.2.1.2.2.2.1,bk49.2.1.2.2.2.1⟩,(m.conC 10 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.2,(zp true [14,31] [32] 0 1 (by decide)),bk1.1.2.1.1.2.2,bk1.1.2.1.1.2.2⟩,⟨Z1093,(R (R (zp true [11,35,59] [] 0 0 (by decide)) u100 100) u124 124),Z1093,Z1093⟩,⟨(R u49 bk1.2.1.2.2.1.1 49),(R (zp true [31,38,62] [] 0 0 (by decide)) u103 103),(R u49 bk1.2.1.2.2.1.1 49),(R u49 bk1.2.1.2.2.1.1 49)⟩,⟨bk43.2.2.2.2.1.1,(R (zp false [17,29,63] [] 0 0 (by decide)) u94 94),bk43.2.2.2.2.1.1,bk43.2.2.2.2.1.1⟩⟩,⟨⟨Z263,(R (zp true [7,11,28] [] 0 0 (by decide)) u72 72),Z263,Z263⟩,⟨Z1186,(R (zp true [14,31,38] [] 0 0 (by decide)) u103 103),Z1186,Z1186⟩,⟨bk107.1.2.2.2.2.1,(zp false [33,53] [40] 1 0 (by decide)),bk107.1.2.2.2.2.1,bk107.1.2.2.2.2.1⟩,⟨(R Z3262 u111 111),(R (zp false [29,33,63] [] 0 0 (by decide)) u94 94),(R Z3262 u111 111),(R Z3262 u111 111)⟩⟩,⟨⟨bk107.1.1.1.1.2.2,(R (zp true [7,25,41] [] 0 0 (by decide)) u72 72),bk107.1.1.1.1.2.2,bk107.1.1.1.1.2.2⟩,⟨Z1342,(zp true [21,22,41] [] 0 0 (by decide)),Z1342,Z1342⟩,⟨(R u113 Z2521 113),(zp false [5,9,20] [] 0 0 (by decide)),(R u113 Z2521 113),(R u113 Z2521 113)⟩,(zb 25 5 (by decide))⟩,⟨⟨Z929,(zp true [11,19,26] [] 0 0 (by decide)),Z929,Z929⟩,⟨(R u14 Z1529 14),(R (zp true [25,26,59] [] 0 0 (by decide)) u124 124),(R u14 Z1529 14),(R u14 Z1529 14)⟩,⟨(R u120 Z2771 120),(zp false [6,18,57] [] 0 0 (by decide)),(R u120 Z2771 120),(R u120 Z2771 120)⟩,(zb 59 0 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.2.2.1.1,(R (zp true [21,38] [32] 0 1 (by decide)) u103 103),bk65.1.2.2.2.1.1,bk65.1.2.2.2.1.1⟩,⟨Z1109,(zp true [11,61,62] [] 0 0 (by decide)),Z1109,Z1109⟩,⟨(R (R Z1833 u100 100) u103 103),(R (zp false [3,29] [40] 0 0 (by decide)) u94 94),(R (R Z1833 u100 100) u103 103),(R (R Z1833 u100 100) u103 103)⟩,⟨(R Z3076 u28 28),(R (zp false [18,29,51] [] 0 0 (by decide)) u94 94),(R Z3076 u28 28),(R Z3076 u28 28)⟩⟩,⟨⟨(R Z347 u72 72),(R (R (zp true [7,14,35] [] 0 0 (by decide)) u72 72) u100 100),(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1206,(R (zp true [14,59,62] [] 0 0 (by decide)) u124 124),Z1206,Z1206⟩,⟨bk107.2.1.2.1.1,(R (zp false [3,6,29] [] 0 0 (by decide)) u94 94),bk107.2.1.2.1.1,bk107.2.1.2.1.1⟩,(R u120 (R u112 (zu 63 1 [55,47,31] (by decide)) 112) 120)⟩,⟨⟨bk45.1.1.1.2.2.1,(R (R (zp true [7,28,38] [] 0 0 (by decide)) u72 72) u103 103),bk45.1.1.1.2.2.1,bk45.1.1.1.2.2.1⟩,⟨(R u92 Z1393 92),(R (zp true [21,31,35] [] 0 0 (by decide)) u100 100),(R u92 Z1393 92),(R u92 Z1393 92)⟩,⟨bk113.1.2.2.1.2.2,(zp false [5,17,57] [] 0 0 (by decide)),bk113.1.2.2.1.2.2,bk113.1.2.2.1.2.2⟩,(zb 33 3 (by decide))⟩,⟨⟨Z985,(R (zp true [11,21,37] [] 0 0 (by decide)) u102 102),Z985,Z985⟩,⟨Z1579,(R (zp true [25,37,61] [] 0 0 (by decide)) u102 102),Z1579,Z1579⟩,⟨(R Z2839 u103 103),(zp false [9,17,24] [] 0 0 (by decide)),(R Z2839 u103 103),(R Z2839 u103 103)⟩,(m.conC 6 (by decide))⟩⟩,⟨⟨⟨Z141,(R (zp true [28,35] [32] 0 1 (by decide)) u100 100),Z141,Z141⟩,⟨(R Z1142 u94 94),(zp true [14,21,41] [] 0 0 (by decide)),(R Z1142 u94 94),(R Z1142 u94 94)⟩,⟨(R Z1969 u40 40),(R (zp false [9,29] [40] 0 0 (by decide)) u94 94),(R Z1969 u40 40),(R Z1969 u40 40)⟩,⟨Z3158,(R (zp false [20,29,30] [] 0 0 (by decide)) u94 94),Z3158,Z3158⟩⟩,⟨⟨(R Z376 u40 40),(R (R (zp true [7,19,59] [] 0 0 (by decide)) u72 72) u124 124),(R Z376 u40 40),(R Z376 u40 40)⟩,⟨(R u120 Z1240 120),(zp true [19,25,26] [] 0 0 (by decide)),(R u120 Z1240 120),(R u120 Z1240 120)⟩,⟨bk109.1.2.1.1.2,(R (zp false [3,18,29] [] 0 0 (by decide)) u94 94),bk109.1.2.1.1.2,bk109.1.2.1.1.2⟩,(zb 11 0 (by decide))⟩,⟨⟨(R (R Z773 u80 80) u111 111),(R (R (zp true [7,35,62] [] 0 0 (by decide)) u72 72) u100 100),(R (R Z773 u80 80) u111 111),(R (R Z773 u80 80) u111 111)⟩,⟨(R (R u92 Z1461 92) u124 124),(R (R (zp true [21,38,59] [] 0 0 (by decide)) u103 103) u124 124),(R (R u92 Z1461 92) u124 124),(R (R u92 Z1461 92) u124 124)⟩,⟨bk113.2.1.1.1.2.1,(zp false [5,23,63] [] 0 0 (by decide)),bk113.2.1.1.1.2.1,bk113.2.1.1.1.2.1⟩,(zb 38 5 (by decide))⟩,⟨⟨(R u92 Z1020 92),(zp true [11,25,26] [] 0 0 (by decide)),(R u92 Z1020 92),(R u92 Z1020 92)⟩,⟨Z1600,(zp true [26,31,61] [] 0 0 (by decide)),Z1600,Z1600⟩,⟨bk49.2.2.2.1.1,(R (zp false [9,29,57] [] 0 0 (by decide)) u94 94),bk49.2.2.2.1.1,bk49.2.2.2.1.1⟩,(R (zp true [7,31] [16] 1 0 (by decide)) u72 72)⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.1,(zp true [11,41] [32] 0 1 (by decide)),bk65.1.1.2.1.2.1,bk65.1.1.2.1.2.1⟩,⟨Z1068,(zp true [11,28,41] [] 0 0 (by decide)),Z1068,Z1068⟩,⟨Z1621,(R (zp true [31,35,41] [] 0 0 (by decide)) u100 100),Z1621,Z1621⟩,⟨Z2979,(zp false [17,23,33] [] 0 0 (by decide)),Z2979,Z2979⟩⟩,⟨⟨bk1.2.2.2.1.1,(R (zp true [38,41] [32] 0 1 (by decide)) u103 103),bk1.2.2.2.1.1,bk1.2.2.2.1.1⟩,⟨Z1167,(zp true [14,26,31] [] 0 0 (by decide)),Z1167,Z1167⟩,⟨Z2204,(R (zp false [23,29] [40] 1 0 (by decide)) u94 94),Z2204,Z2204⟩,⟨Z3220,(zp false [23,53,57] [] 0 0 (by decide)),Z3220,Z3220⟩⟩,⟨⟨(R Z508 u78 78),(R (R (zp true [7,22,37] [] 0 0 (by decide)) u72 72) u102 102),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1316,(zp true [19,31,61] [] 0 0 (by decide)),Z1316,Z1316⟩,⟨bk113.1.1.1.2.2.1,(zp false [3,51,54] [] 0 0 (by decide)),bk113.1.1.1.2.2.1,bk113.1.1.1.2.2.1⟩,(zb 18 5 (by decide))⟩,⟨⟨Z883,(zp true [11,14,28] [] 0 0 (by decide)),Z883,Z883⟩,⟨(R Z1515 u94 94),(zp true [22,28,41] [] 0 0 (by decide)),(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨bk113.2.2.2.1.1,(zp false [5,53,63] [] 0 0 (by decide)),bk113.2.2.2.1.1,bk113.2.2.2.1.1⟩,(zb 51 2 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.2.1.1,(zp true [14,41] [32] 0 1 (by decide)),bk1.1.2.2.1.1,bk1.1.2.2.1.1⟩,⟨Z1097,(R (R (zp true [11,37,59] [] 0 0 (by decide)) u102 102) u124 124),Z1097,Z1097⟩,⟨Z1731,(R (zp true [31,59,61] [] 0 0 (by decide)) u124 124),Z1731,Z1731⟩,⟨bk43.2.2.2.2.2.1,(zp false [17,51,53] [] 0 0 (by decide)),bk43.2.2.2.2.2.1,bk43.2.2.2.2.2.1⟩⟩,⟨⟨(R (R Z296 u72 72) u102 102),(R (R (zp true [7,11,38] [] 0 0 (by decide)) u72 72) u103 103),(R (R Z296 u72 72) u102 102),(R (R Z296 u72 72) u102 102)⟩,⟨Z1190,(zp true [14,31,62] [] 0 0 (by decide)),Z1190,Z1190⟩,⟨bk107.1.2.2.1.2.2,(zp false [3,5,9] [] 0 0 (by decide)),bk107.1.2.2.1.2.2,bk107.1.2.2.1.2.2⟩,⟨Z3268,(R (zp false [29,53,54] [] 0 0 (by decide)) u94 94),Z3268,Z3268⟩⟩,⟨⟨Z559,(R (zp true [7,26,28] [] 0 0 (by decide)) u72 72),Z559,Z559⟩,⟨Z1353,(zp true [21,25,31] [] 0 0 (by decide)),Z1353,Z1353⟩,⟨bk49.1.2.1.2.1,(zp false [5,9,51] [] 0 0 (by decide)),bk49.1.2.1.2.1,bk49.1.2.1.2.1⟩,(zb 28 0 (by decide))⟩,⟨⟨Z933,(R (zp true [11,19,37] [] 0 0 (by decide)) u102 102),Z933,Z933⟩,⟨Z1534,(R (zp true [25,28,37] [] 0 0 (by decide)) u102 102),Z1534,Z1534⟩,⟨(R Z2785 u102 102),(zp false [6,23,30] [] 0 0 (by decide)),(R Z2785 u102 102),(R Z2785 u102 102)⟩,(zb 59 3 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.2.1.2.2,(zp true [22,61] [32] 0 1 (by decide)),bk1.2.1.2.1.2.2,bk1.2.1.2.1.2.2⟩,⟨Z1113,(zp true [14,19,28] [] 0 0 (by decide)),Z1113,Z1113⟩,⟨Z1853,(zp false [5,20] [40] 1 0 (by decide)),Z1853,Z1853⟩,⟨bk45.2.2.2.2.1.1,(zp false [18,30,53] [] 0 0 (by decide)),bk45.2.2.2.2.1.1,bk45.2.2.2.2.1.1⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),(R (R (zp true [7,14,59] [] 0 0 (by decide)) u72 72) u124 124),(R (R Z351 u72 72) u103 103),(R (R Z351 u72 72) u103 103)⟩,⟨Z1213,(zp true [19,21,28] [] 0 0 (by decide)),Z1213,Z1213⟩,⟨bk45.1.2.2.1.2.2,(zp false [3,6,63] [] 0 0 (by decide)),bk45.1.2.2.1.2.2,bk45.1.2.2.1.2.2⟩,(m.conC 2 (by decide))⟩,⟨⟨bk109.1.1.1.2.2.2,(R (zp true [7,28,62] [] 0 0 (by decide)) u72 72),bk109.1.1.1.2.2.2,bk109.1.1.1.2.2.2⟩,⟨Z1404,(R (zp true [21,31,59] [] 0 0 (by decide)) u124 124),Z1404,Z1404⟩,⟨Z2574,(zp false [5,20,24] [] 0 0 (by decide)),Z2574,Z2574⟩,(zb 35 2 (by decide))⟩,⟨⟨Z990,(zp true [11,21,61] [] 0 0 (by decide)),Z990,Z990⟩,⟨Z1583,(R (zp true [25,59,61] [] 0 0 (by decide)) u124 124),Z1583,Z1583⟩,⟨(R u120 Z2873 120),(R (zp false [9,18,29] [] 0 0 (by decide)) u94 94),(R u120 Z2873 120),(R u120 Z2873 120)⟩,(zb 62 4 (by decide))⟩⟩,⟨⟨⟨Z160,(R (zp true [28,59] [32] 0 1 (by decide)) u124 124),Z160,Z160⟩,⟨(R Z1146 u94 94),(zp true [14,22,25] [] 0 0 (by decide)),(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨(R Z2021 u40 40),(zp false [9,57] [40] 1 0 (by decide)),(R Z2021 u40 40),(R Z2021 u40 40)⟩,⟨Z3176,(R (zp false [20,29,54] [] 0 0 (by decide)) u94 94),Z3176,Z3176⟩⟩,⟨⟨Z459,(R (zp true [7,21,25] [] 0 0 (by decide)) u72 72),Z459,Z459⟩,⟨Z1254,(zp true [19,25,41] [] 0 0 (by decide)),Z1254,Z1254⟩,⟨bk45.2.1.2.2.1,(zp false [3,18,57] [] 0 0 (by decide)),bk45.2.1.2.2.1,bk45.2.1.2.2.1⟩,(zb 13 2 (by decide))⟩,⟨⟨(R u16 (R u14 Z778 14) 16),(R (R (zp true [7,37,62] [] 0 0 (by decide)) u72 72) u102 102),(R u16 (R u14 Z778 14) 16),(R u16 (R u14 Z778 14) 16)⟩,⟨(R (R u92 Z1465 92) u124 124),(zp true [21,41,61] [] 0 0 (by decide)),(R (R u92 Z1465 92) u124 124),(R (R u92 Z1465 92) u124 124)⟩,⟨Z2648,(R (zp false [5,29,33] [] 0 0 (by decide)) u94 94),Z2648,Z2648⟩,(zb 41 3 (by decide))⟩,⟨⟨(R u92 Z1024 92),(R (zp true [11,25,37] [] 0 0 (by decide)) u102 102),(R u92 Z1024 92),(R u92 Z1024 92)⟩,⟨Z1604,(zp true [26,41,62] [] 0 0 (by decide)),Z1604,Z1604⟩,⟨bk113.2.2.2.1.2.1,(zp false [9,33,57] [] 0 0 (by decide)),bk113.2.2.2.1.2.1,bk113.2.2.2.1.2.1⟩,(R (R (zp true [7,37] [32] 0 1 (by decide)) u72 72) u102 102)⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.2.1,(zp true [11,61] [32] 0 1 (by decide)),bk65.1.1.2.2.2.1,bk65.1.1.2.2.2.1⟩,⟨Z1076,(R (zp true [11,31,35] [] 0 0 (by decide)) u100 100),Z1076,Z1076⟩,⟨(R u16 Z1633 16),(R (R (zp true [31,37,38] [] 0 0 (by decide)) u102 102) u103 103),(R u16 Z1633 16),(R u16 Z1633 16)⟩,⟨Z2992,(zp false [17,23,63] [] 0 0 (by decide)),Z2992,Z2992⟩⟩,⟨⟨bk65.2.2.1.2.1.1,(zp true [41,61] [32] 0 1 (by decide)),bk65.2.2.1.2.1.1,bk65.2.2.1.2.1.1⟩,⟨Z1177,(zp true [14,26,62] [] 0 0 (by decide)),Z1177,Z1177⟩,⟨bk43.1.2.2.2.2.2,(R (zp false [29,51] [40] 1 0 (by decide)) u94 94),bk43.1.2.2.2.2.2,bk43.1.2.2.2.2.2⟩,⟨Z3236,(R (zp false [24,29,54] [] 0 0 (by decide)) u94 94),Z3236,Z3236⟩⟩,⟨⟨bk43.1.1.1.1.1,(R (zp true [7,22,61] [] 0 0 (by decide)) u72 72),bk43.1.1.1.1.1,bk43.1.1.1.1.1⟩,⟨Z1326,(R (R (zp true [19,35,59] [] 0 0 (by decide)) u100 100) u124 124),Z1326,Z1326⟩,⟨bk113.1.1.2.1.2.2,(zp false [5,6,17] [] 0 0 (by decide)),bk113.1.1.2.1.2.2,bk113.1.1.2.1.2.2⟩,(zb 20 5 (by decide))⟩,⟨⟨Z906,(R (zp true [11,14,38] [] 0 0 (by decide)) u103 103),Z906,Z906⟩,⟨Z1520,(R (zp true [22,31,38] [] 0 0 (by decide)) u103 103),Z1520,Z1520⟩,⟨bk113.2.1.2.2.2.1,(zp false [6,17,18] [] 0 0 (by decide)),bk113.2.1.2.2.2.1,bk113.2.1.2.2.2.1⟩,(zb 53 5 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.2,(zp true [14,62] [32] 0 0 (by decide)),bk65.1.2.1.2.1.2,bk65.1.2.1.2.1.2⟩,⟨Z1101,(R (R (zp true [11,38,59] [] 0 0 (by decide)) u103 103) u124 124),Z1101,Z1101⟩,⟨Z1755,(R (R (zp true [35,38,62] [] 0 0 (by decide)) u100 100) u103 103),Z1755,Z1755⟩,⟨bk107.2.2.2.2.2.2,(zp false [17,53,63] [] 0 0 (by decide)),bk107.2.2.2.2.2.2,bk107.2.2.2.2.2.2⟩⟩,⟨⟨Z300,(R (zp true [7,11,62] [] 0 0 (by decide)) u72 72),Z300,Z300⟩,⟨Z1195,(R (zp true [14,37,62] [] 0 0 (by decide)) u102 102),Z1195,Z1195⟩,⟨Z2242,(R (zp false [3,5,29] [] 0 0 (by decide)) u94 94),Z2242,Z2242⟩,⟨(R u112 Z3293 112),(R (zp false [29,57,63] [] 0 0 (by decide)) u94 94),(R u112 Z3293 112),(R u112 Z3293 112)⟩⟩,⟨⟨(R Z589 u28 28),(R (R (zp true [7,26,38] [] 0 0 (by decide)) u72 72) u103 103),(R Z589 u28 28),(R Z589 u28 28)⟩,⟨(R Z1382 u28 28),(zp true [21,25,61] [] 0 0 (by decide)),(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨bk49.1.2.2.2.2.1,(zp false [5,17,23] [] 0 0 (by decide)),bk49.1.2.2.2.2.1,bk49.1.2.2.2.2.1⟩,(zb 28 5 (by decide))⟩,⟨⟨Z958,(zp true [11,19,61] [] 0 0 (by decide)),Z958,Z958⟩,⟨(R u14 Z1539 14),(R (zp true [25,31,35] [] 0 0 (by decide)) u100 100),(R u14 Z1539 14),(R u14 Z1539 14)⟩,⟨(R Z2809 u56 56),(R (zp false [6,29,30] [] 0 0 (by decide)) u94 94),(R Z2809 u56 56),(R Z2809 u56 56)⟩,(m.conC 1 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.2,(R (zp true [25,37] [32] 0 1 (by decide)) u102 102),bk65.2.1.1.2.2.2,bk65.2.1.1.2.2.2⟩,⟨Z1122,(zp true [14,19,61] [] 0 0 (by decide)),Z1122,Z1122⟩,⟨(R Z1863 u40 40),(zp false [5,33] [40] 1 0 (by decide)),(R Z1863 u40 40),(R Z1863 u40 40)⟩,⟨bk109.2.2.2.1.2.1,(R (zp false [20,23,29] [] 0 0 (by decide)) u94 94),bk109.2.2.2.1.2.1,bk109.2.2.2.1.2.1⟩⟩,⟨⟨Z356,(R (zp true [7,19,22] [] 0 0 (by decide)) u72 72),Z356,Z356⟩,⟨(R Z1223 u56 56),(zp true [19,21,61] [] 0 0 (by decide)),(R Z1223 u56 56),(R Z1223 u56 56)⟩,⟨bk45.2.1.1.2.2.2,(zp false [3,17,18] [] 0 0 (by decide)),bk45.2.1.1.2.2.2,bk45.2.1.1.2.2.2⟩,(m.conC 11 (by decide))⟩,⟨⟨(R u16 (R u14 Z683 14) 16),(R (zp true [7,31,41] [] 0 0 (by decide)) u72 72),(R u16 (R u14 Z683 14) 16),(R u16 (R u14 Z683 14) 16)⟩,⟨(R u92 Z1442 92),(R (R (zp true [21,35,38] [] 0 0 (by decide)) u100 100) u103 103),(R u92 Z1442 92),(R u92 Z1442 92)⟩,⟨bk113.2.1.2.1.2.2,(zp false [5,20,51] [] 0 0 (by decide)),bk113.2.1.2.1.2.2,bk113.2.1.2.1.2.2⟩,(zb 37 2 (by decide))⟩,⟨⟨Z996,(zp true [11,22,31] [] 0 0 (by decide)),Z996,Z996⟩,⟨Z1587,(R (zp true [26,28,59] [] 0 0 (by decide)) u124 124),Z1587,Z1587⟩,⟨(R u120 (R u104 Z2878 104) 120),(zp false [9,23,53] [] 0 0 (by decide)),(R u120 (R u104 Z2878 104) 120),(R u120 (R u104 Z2878 104) 120)⟩,(R (zp true [7,11] [32] 0 1 (by decide)) u72 72)⟩⟩,⟨⟨⟨Z165,(R (zp true [31,37] [16] 1 0 (by decide)) u102 102),Z165,Z165⟩,⟨Z1150,(zp true [14,22,41] [] 0 0 (by decide)),Z1150,Z1150⟩,⟨(R u109 bk107.1.2.1.1.2.1 109),(R (zp false [17,29] [40] 1 0 (by decide)) u94 94),(R u109 bk107.1.2.1.1.2.1 109),(R u109 bk107.1.2.1.1.2.1 109)⟩,⟨Z3183,(R (zp false [23,24,29] [] 0 0 (by decide)) u94 94),Z3183,Z3183⟩⟩,⟨⟨Z475,(R (R (zp true [7,21,35] [] 0 0 (by decide)) u72 72) u100 100),Z475,Z475⟩,⟨Z1287,(zp true [19,26,28] [] 0 0 (by decide)),Z1287,Z1287⟩,⟨(R u45 (R u14 Z2338 14) 45),(R (zp false [3,23,29] [] 0 0 (by decide)) u94 94),(R u45 (R u14 Z2338 14) 45),(R u45 (R u14 Z2338 14) 45)⟩,(zb 14 3 (by decide))⟩,⟨⟨(R u16 Z783 16),(R (R (zp true [7,38,62] [] 0 0 (by decide)) u72 72) u103 103),(R u16 Z783 16),(R u16 Z783 16)⟩,⟨Z1471,(zp true [21,61,62] [] 0 0 (by decide)),Z1471,Z1471⟩,⟨(R u120 Z2661 120),(R (zp false [5,29,57] [] 0 0 (by decide)) u94 94),(R u120 Z2661 120),(R u120 Z2661 120)⟩,(zb 42 1 (by decide))⟩,⟨⟨Z1028,(zp true [11,25,61] [] 0 0 (by decide)),Z1028,Z1028⟩,⟨Z1608,(R (zp true [28,31,37] [] 0 0 (by decide)) u102 102),Z1608,Z1608⟩,⟨Z2946,(zp false [17,18,23] [] 0 0 (by decide)),Z2946,Z2946⟩,(R (zp true [7,61] [32] 0 1 (by decide)) u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.2.1.2.1,(zp true [11,28] [16] 1 0 (by decide)),bk1.1.1.2.1.2.1,bk1.1.1.2.1.2.1⟩,⟨(R u92 Z1033 92),(R (zp true [11,26,59] [] 0 0 (by decide)) u124 124),(R u92 Z1033 92),(R u92 Z1033 92)⟩,⟨Z1613,(zp true [28,31,62] [] 0 0 (by decide)),Z1613,Z1613⟩,⟨Z2958,(zp false [17,20,23] [] 0 0 (by decide)),Z2958,Z2958⟩⟩,⟨⟨(R Z191 u100 100),(zp true [31,61] [16] 1 0 (by decide)),(R Z191 u100 100),(R Z191 u100 100)⟩,⟨Z1155,(zp true [14,25,28] [] 0 0 (by decide)),Z1155,Z1155⟩,⟨Z2175,(zp false [20,30] [40] 1 0 (by decide)),Z2175,Z2175⟩,⟨Z3205,(R (zp false [23,29,53] [] 0 0 (by decide)) u94 94),Z3205,Z3205⟩⟩,⟨⟨Z489,(R (zp true [7,21,61] [] 0 0 (by decide)) u72 72),Z489,Z489⟩,⟨Z1305,(zp true [19,28,61] [] 0 0 (by decide)),Z1305,Z1305⟩,⟨(R u45 bk43.2.2.1.1.2.2 45),(R (zp false [3,29,30] [] 0 0 (by decide)) u94 94),(R u45 bk43.2.2.1.1.2.2 45),(R u45 bk43.2.2.1.1.2.2 45)⟩,(zb 17 2 (by decide))⟩,⟨⟨(R u49 bk1.1.2.2.2.2.1 49),(R (R (zp true [7,59,62] [] 0 0 (by decide)) u72 72) u124 124),(R u49 bk1.1.2.2.2.2.1 49),(R u49 bk1.1.2.2.2.2.1 49)⟩,⟨Z1503,(zp true [22,25,61] [] 0 0 (by decide)),Z1503,Z1503⟩,⟨bk49.2.1.2.2.2.2,(zp false [5,33,53] [] 0 0 (by decide)),bk49.2.1.2.2.2.2,bk49.2.1.2.2.2.2⟩,(zb 44 2 (by decide))⟩⟩,⟨⟨⟨(R u65 Z34 65),(zp true [14,26] [16] 1 0 (by decide)),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1089,(zp true [11,31,61] [] 0 0 (by decide)),Z1089,Z1089⟩,⟨(R u92 Z1658 92),(R (zp true [31,38,41] [] 0 0 (by decide)) u103 103),(R u92 Z1658 92),(R u92 Z1658 92)⟩,⟨Z2997,(R (zp false [17,29,51] [] 0 0 (by decide)) u94 94),Z2997,Z2997⟩⟩,⟨⟨Z247,(R (zp true [7,11,22] [] 0 0 (by decide)) u72 72),Z247,Z247⟩,⟨Z1182,(zp true [14,28,62] [] 0 0 (by decide)),Z1182,Z1182⟩,⟨bk43.1.2.1.2.2.1,(R (zp false [29,63] [40] 0 0 (by decide)) u94 94),bk43.1.2.1.2.2.1,bk43.1.2.1.2.2.1⟩,⟨(R Z3258 u111 111),(R (zp false [29,30,57] [] 0 0 (by decide)) u94 94),(R Z3258 u111 111),(R Z3258 u111 111)⟩⟩,⟨⟨bk107.1.1.1.2.1.1,(R (R (zp true [7,25,35] [] 0 0 (by decide)) u72 72) u100 100),bk107.1.1.1.2.1.1,bk107.1.1.1.2.1.1⟩,⟨(R u92 Z1335 92),(R (zp true [21,22,35] [] 0 0 (by decide)) u100 100),(R u92 Z1335 92),(R u92 Z1335 92)⟩,⟨bk113.1.1.2.2.2.1,(zp false [5,6,63] [] 0 0 (by decide)),bk113.1.1.2.2.2.1,bk113.1.1.2.2.2.1⟩,(zb 25 0 (by decide))⟩,⟨⟨Z923,(zp true [11,19,21] [] 0 0 (by decide)),Z923,Z923⟩,⟨Z1526,(R (R (zp true [22,38,59] [] 0 0 (by decide)) u103 103) u124 124),Z1526,Z1526⟩,⟨(R u120 Z2762 120),(zp false [6,18,20] [] 0 0 (by decide)),(R u120 Z2762 120),(R u120 Z2762 120)⟩,(zb 56 0 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.2,(zp true [21,26] [16] 1 0 (by decide)),bk65.1.2.1.2.2.2,bk65.1.2.1.2.2.2⟩,⟨Z1106,(zp true [11,41,62] [] 0 0 (by decide)),Z1106,Z1106⟩,⟨(R Z1781 u100 100),(R (R (zp true [37,59,61] [] 0 0 (by decide)) u102 102) u124 124),(R Z1781 u100 100),(R Z1781 u100 100)⟩,⟨Z3073,(zp false [18,23,57] [] 0 0 (by decide)),Z3073,Z3073⟩⟩,⟨⟨Z321,(R (zp true [7,14,26] [] 0 0 (by decide)) u72 72),Z321,Z321⟩,⟨Z1201,(zp true [14,41,61] [] 0 0 (by decide)),Z1201,Z1201⟩,⟨bk43.2.1.1.2.2.1,(zp false [3,5,57] [] 0 0 (by decide)),bk43.2.1.1.2.2.1,bk43.2.1.1.2.2.1⟩,(R u120 (R u112 (zu 63 1 [61,55,47] (by decide)) 112) 120)⟩,⟨⟨Z618,(R (zp true [7,28,31] [] 0 0 (by decide)) u72 72),Z618,Z618⟩,⟨(R u92 Z1388 92),(zp true [21,28,31] [] 0 0 (by decide)),(R u92 Z1388 92),(R u92 Z1388 92)⟩,⟨bk113.1.2.1.2.2.1,(zp false [5,17,51] [] 0 0 (by decide)),bk113.1.2.1.2.2.1,bk113.1.2.1.2.2.1⟩,(m.conC 11 (by decide))⟩,⟨⟨Z981,(zp true [11,21,28] [] 0 0 (by decide)),Z981,Z981⟩,⟨Z1576,(zp true [25,31,61] [] 0 0 (by decide)),Z1576,Z1576⟩,⟨(R u120 Z2822 120),(zp false [6,30,33] [] 0 0 (by decide)),(R u120 Z2822 120),(R u120 Z2822 120)⟩,(zb 61 4 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.1,(zp true [26,61] [32] 0 1 (by decide)),bk65.2.1.1.2.2.1,bk65.2.1.1.2.2.1⟩,⟨Z1133,(R (zp true [14,21,35] [] 0 0 (by decide)) u100 100),Z1133,Z1133⟩,⟨(R Z1964 u40 40),(R (zp false [6,29] [40] 1 0 (by decide)) u94 94),(R Z1964 u40 40),(R Z1964 u40 40)⟩,⟨bk109.2.2.2.2.1,(zp false [20,23,63] [] 0 0 (by decide)),bk109.2.2.2.2.1,bk109.2.2.2.2.1⟩⟩,⟨⟨Z365,(R (R (zp true [7,19,35] [] 0 0 (by decide)) u72 72) u100 100),Z365,Z365⟩,⟨(R u120 Z1234 120),(R (zp true [19,22,35] [] 0 0 (by decide)) u100 100),(R u120 Z1234 120),(R u120 Z1234 120)⟩,⟨bk109.1.2.2.1.1,(zp false [3,17,54] [] 0 0 (by decide)),bk109.1.2.2.1.1,bk109.1.2.2.1.1⟩,(zb 7 0 (by decide))⟩,⟨⟨(R u16 Z732 16),(R (R (zp true [7,35,41] [] 0 0 (by decide)) u72 72) u100 100),(R u16 Z732 16),(R u16 Z732 16)⟩,⟨(R u92 Z1451 92),(R (R (zp true [21,37,59] [] 0 0 (by decide)) u102 102) u124 124),(R u92 Z1451 92),(R u92 Z1451 92)⟩,⟨bk113.2.1.1.2.1,(zp false [5,23,51] [] 0 0 (by decide)),bk113.2.1.1.2.1,bk113.2.1.1.2.1⟩,(zb 38 1 (by decide))⟩,⟨⟨Z1008,(R (zp true [11,22,59] [] 0 0 (by decide)) u124 124),Z1008,Z1008⟩,⟨Z1592,(R (zp true [26,31,38] [] 0 0 (by decide)) u103 103),Z1592,Z1592⟩,⟨(R u120 (R u104 Z2885 104) 120),(R (zp false [9,29,30] [] 0 0 (by decide)) u94 94),(R u120 (R u104 Z2885 104) 120),(R u120 (R u104 Z2885 104) 120)⟩,(R (zp true [7,26] [32] 0 1 (by decide)) u72 72)⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.1,(R (zp true [11,35] [32] 0 1 (by decide)) u100 100),bk65.1.1.1.2.2.1,bk65.1.1.1.2.2.1⟩,⟨Z1044,(R (zp true [11,28,35] [] 0 0 (by decide)) u100 100),Z1044,Z1044⟩,⟨Z1617,(R (zp true [28,59,61] [] 0 0 (by decide)) u124 124),Z1617,Z1617⟩,⟨Z2966,(zp false [17,20,63] [] 0 0 (by decide)),Z2966,Z2966⟩⟩,⟨⟨bk1.2.2.1.1.2.2,(R (R (zp true [35,38] [32] 0 1 (by decide)) u100 100) u103 103),bk1.2.2.1.1.2.2,bk1.2.2.1.1.2.2⟩,⟨Z1161,(zp true [14,25,61] [] 0 0 (by decide)),Z1161,Z1161⟩,⟨Z2179,(zp false [20,54] [40] 1 0 (by decide)),Z2179,Z2179⟩,⟨(R Z3209 u94 94),(zp false [23,30,53] [] 0 0 (by decide)),(R Z3209 u94 94),(R Z3209 u94 94)⟩⟩,⟨⟨Z505,(R (zp true [7,22,28] [] 0 0 (by decide)) u72 72),Z505,Z505⟩,⟨Z1313,(R (zp true [19,31,38] [] 0 0 (by decide)) u103 103),Z1313,Z1313⟩,⟨(R u112 (R (R Z2484 u80 80) u111 111) 112),(R (zp false [3,29,63] [] 0 0 (by decide)) u94 94),(R u112 (R (R Z2484 u80 80) u111 111) 112),(R u112 (R (R Z2484 u80 80) u111 111) 112)⟩,(zb 18 1 (by decide))⟩,⟨⟨(R u113 bk65.1.2.2.2.2.1 113),(zp true [11,14,22] [] 0 0 (by decide)),(R u113 bk65.1.2.2.2.2.1 113),(R u113 bk65.1.2.2.2.2.1 113)⟩,⟨Z1510,(zp true [22,28,31] [] 0 0 (by decide)),Z1510,Z1510⟩,⟨bk49.2.1.2.2.1,(zp false [5,51,57] [] 0 0 (by decide)),bk49.2.1.2.2.1,bk49.2.1.2.2.1⟩,(zb 48 1 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.1,(R (zp true [14,35] [32] 0 1 (by decide)) u100 100),bk1.1.2.1.2.1.1,bk1.1.2.1.2.1.1⟩,⟨Z1094,(R (zp true [11,35,61] [] 0 0 (by decide)) u100 100),Z1094,Z1094⟩,⟨(R u113 bk65.2.1.2.2.1.1 113),(R (zp true [31,41,59] [] 0 0 (by decide)) u124 124),(R u113 bk65.2.1.2.2.1.1 113),(R u113 bk65.2.1.2.2.1.1 113)⟩,⟨bk43.2.2.2.2.1.2,(zp false [17,30,33] [] 0 0 (by decide)),bk43.2.2.2.2.1.2,bk43.2.2.2.2.1.2⟩⟩,⟨⟨(R u14 Z267 14),(R (zp true [7,11,31] [] 0 0 (by decide)) u72 72),(R u14 Z267 14),(R u14 Z267 14)⟩,⟨Z1187,(zp true [14,31,41] [] 0 0 (by decide)),Z1187,Z1187⟩,⟨bk107.1.2.2.2.1.2,(zp false [33,57] [40] 1 0 (by decide)),bk107.1.2.2.2.1.2,bk107.1.2.2.2.1.2⟩,⟨(R Z3263 u111 111),(R (zp false [29,51,53] [] 0 0 (by decide)) u94 94),(R Z3263 u111 111),(R Z3263 u111 111)⟩⟩,⟨⟨bk107.1.1.2.1.1,(R (R (zp true [7,25,59] [] 0 0 (by decide)) u72 72) u124 124),bk107.1.1.2.1.1,bk107.1.1.2.1.1⟩,⟨(R u92 Z1347 92),(R (zp true [21,22,59] [] 0 0 (by decide)) u124 124),(R u92 Z1347 92),(R u92 Z1347 92)⟩,⟨Z2522,(zp false [5,9,23] [] 0 0 (by decide)),Z2522,Z2522⟩,(zb 26 0 (by decide))⟩,⟨⟨Z930,(zp true [11,19,28] [] 0 0 (by decide)),Z930,Z930⟩,⟨(R u14 Z1531 14),(zp true [25,26,61] [] 0 0 (by decide)),(R u14 Z1531 14),(R u14 Z1531 14)⟩,⟨(R u120 Z2773 120),(zp false [6,20,23] [] 0 0 (by decide)),(R u120 Z2773 120),(R u120 Z2773 120)⟩,(zb 59 1 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.1,(zp true [22,25] [16] 1 0 (by decide)),bk65.1.2.1.1.2.1,bk65.1.2.1.1.2.1⟩,⟨Z1110,(zp true [14,19,21] [] 0 0 (by decide)),Z1110,Z1110⟩,⟨Z1840,(R (zp false [3,29] [40] 1 0 (by decide)) u94 94),Z1840,Z1840⟩,⟨(R Z3077 u28 28),(R (zp false [18,29,53] [] 0 0 (by decide)) u94 94),(R Z3077 u28 28),(R Z3077 u28 28)⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),(R (R (zp true [7,14,37] [] 0 0 (by decide)) u72 72) u102 102),(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨Z1207,(zp true [14,61,62] [] 0 0 (by decide)),Z1207,Z1207⟩,⟨(R u112 bk107.2.1.2.2.1.2 112),(zp false [3,6,30] [] 0 0 (by decide)),(R u112 bk107.2.1.2.2.1.2 112),(R u112 bk107.2.1.2.2.1.2 112)⟩,(zb 0 0 (by decide))⟩,⟨⟨bk109.1.1.1.2.1,(R (zp true [7,28,41] [] 0 0 (by decide)) u72 72),bk109.1.1.1.2.1,bk109.1.1.1.2.1⟩,⟨(R u92 Z1394 92),(R (zp true [21,31,37] [] 0 0 (by decide)) u102 102),(R u92 Z1394 92),(R u92 Z1394 92)⟩,⟨bk113.2.1.1.1.1,(zp false [5,17,63] [] 0 0 (by decide)),bk113.2.1.1.1.1,bk113.2.1.1.1.1⟩,(zb 33 5 (by decide))⟩,⟨⟨Z986,(R (zp true [11,21,38] [] 0 0 (by decide)) u103 103),Z986,Z986⟩,⟨Z1580,(R (zp true [25,38,61] [] 0 0 (by decide)) u103 103),Z1580,Z1580⟩,⟨(R u120 (R u104 Z2869 104) 120),(R (zp false [9,17,29] [] 0 0 (by decide)) u94 94),(R u120 (R u104 Z2869 104) 120),(R u120 (R u104 Z2869 104) 120)⟩,(zb 62 1 (by decide))⟩⟩,⟨⟨⟨Z147,(R (zp true [28,37] [32] 0 1 (by decide)) u102 102),Z147,Z147⟩,⟨(R Z1143 u94 94),(R (zp true [14,21,59] [] 0 0 (by decide)) u124 124),(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨(R Z2017 u40 40),(R (zp false [9,29] [40] 1 0 (by decide)) u94 94),(R Z2017 u40 40),(R Z2017 u40 40)⟩,⟨Z3169,(R (zp false [20,29,33] [] 0 0 (by decide)) u94 94),Z3169,Z3169⟩⟩,⟨⟨Z406,(R (zp true [7,19,61] [] 0 0 (by decide)) u72 72),Z406,Z406⟩,⟨(R u120 Z1242 120),(zp true [19,25,28] [] 0 0 (by decide)),(R u120 Z1242 120),(R u120 Z1242 120)⟩,⟨bk109.2.1.2.1.1,(zp false [3,18,30] [] 0 0 (by decide)),bk109.2.1.2.1.1,bk109.2.1.2.1.1⟩,(zb 11 1 (by decide))⟩,⟨⟨(R (R Z774 u80 80) u111 111),(R (R (zp true [7,37,41] [] 0 0 (by decide)) u72 72) u102 102),(R (R Z774 u80 80) u111 111),(R (R Z774 u80 80) u111 111)⟩,⟨(R (R u92 Z1462 92) u124 124),(R (zp true [21,38,61] [] 0 0 (by decide)) u103 103),(R (R u92 Z1462 92) u124 124),(R (R u92 Z1462 92) u124 124)⟩,⟨Z2626,(R (zp false [5,24,29] [] 0 0 (by decide)) u94 94),Z2626,Z2626⟩,(zb 41 0 (by decide))⟩,⟨⟨Z1021,(zp true [11,25,28] [] 0 0 (by decide)),Z1021,Z1021⟩,⟨Z1601,(zp true [26,31,62] [] 0 0 (by decide)),Z1601,Z1601⟩,⟨Z2916,(R (zp false [9,29,63] [] 0 0 (by decide)) u94 94),Z2916,Z2916⟩,(R (zp true [7,31] [32] 0 0 (by decide)) u72 72)⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.2,(R (zp true [11,59] [16] 0 0 (by decide)) u124 124),bk65.1.1.2.1.2.2,bk65.1.1.2.1.2.2⟩,⟨Z1070,(R (zp true [11,28,59] [] 0 0 (by decide)) u124 124),Z1070,Z1070⟩,⟨Z1624,(R (R (zp true [31,35,59] [] 0 0 (by decide)) u100 100) u124 124),Z1624,Z1624⟩,⟨Z2989,(zp false [17,23,51] [] 0 0 (by decide)),Z2989,Z2989⟩⟩,⟨⟨bk65.2.2.1.2.1.2,(R (R (zp true [38,59] [32] 0 1 (by decide)) u103 103) u124 124),bk65.2.2.1.2.1.2,bk65.2.2.1.2.1.2⟩,⟨Z1168,(zp true [14,26,41] [] 0 0 (by decide)),Z1168,Z1168⟩,⟨Z2205,(R (zp false [24,29] [40] 1 0 (by decide)) u94 94),Z2205,Z2205⟩,⟨Z3232,(zp false [23,57,63] [] 0 0 (by decide)),Z3232,Z3232⟩⟩,⟨⟨Z509,(R (R (zp true [7,22,38] [] 0 0 (by decide)) u72 72) u103 103),Z509,Z509⟩,⟨Z1317,(zp true [19,31,62] [] 0 0 (by decide)),Z1317,Z1317⟩,⟨bk113.1.1.1.2.2.2,(zp false [3,53,57] [] 0 0 (by decide)),bk113.1.1.1.2.2.2,bk113.1.1.1.2.2.2⟩,(zb 20 0 (by decide))⟩,⟨⟨Z894,(zp true [11,14,31] [] 0 0 (by decide)),Z894,Z894⟩,⟨(R Z1516 u94 94),(zp true [22,28,62] [] 0 0 (by decide)),(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨bk113.2.2.1.2.2.2,(zp false [5,57,63] [] 0 0 (by decide)),bk113.2.2.1.2.2.2,bk113.2.2.1.2.2.2⟩,(zb 51 4 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.2,(R (zp true [14,59] [32] 0 1 (by decide)) u124 124),bk1.1.2.2.1.2.2,bk1.1.2.2.1.2.2⟩,⟨Z1098,(R (zp true [11,37,61] [] 0 0 (by decide)) u102 102),Z1098,Z1098⟩,⟨Z1742,(R (zp true [31,59,62] [] 0 0 (by decide)) u124 124),Z1742,Z1742⟩,⟨bk43.2.2.1.2.2.1,(zp false [17,51,54] [] 0 0 (by decide)),bk43.2.2.1.2.2.1,bk43.2.2.1.2.2.1⟩⟩,⟨⟨(R (R (R Z297 u72 72) u78 78) u102 102),(R (zp true [7,11,41] [] 0 0 (by decide)) u72 72),(R (R (R Z297 u72 72) u78 78) u102 102),(R (R (R Z297 u72 72) u78 78) u102 102)⟩,⟨Z1191,(R (zp true [14,35,41] [] 0 0 (by decide)) u100 100),Z1191,Z1191⟩,⟨bk107.1.2.2.1.1,(zp false [3,5,17] [] 0 0 (by decide)),bk107.1.2.2.1.1,bk107.1.2.2.1.1⟩,⟨Z3271,(R (zp false [29,53,57] [] 0 0 (by decide)) u94 94),Z3271,Z3271⟩⟩,⟨⟨Z565,(R (zp true [7,26,31] [] 0 0 (by decide)) u72 72),Z565,Z565⟩,⟨(R Z1358 u94 94),(R (zp true [21,25,35] [] 0 0 (by decide)) u100 100),(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨bk49.1.2.2.1.2.2,(zp false [5,9,53] [] 0 0 (by decide)),bk49.1.2.2.1.2.2,bk49.1.2.2.1.2.2⟩,(zb 28 1 (by decide))⟩,⟨⟨Z934,(R (zp true [11,19,38] [] 0 0 (by decide)) u103 103),Z934,Z934⟩,⟨(R u14 Z1535 14),(R (zp true [25,28,59] [] 0 0 (by decide)) u124 124),(R u14 Z1535 14),(R u14 Z1535 14)⟩,⟨Z2787,(zp false [6,23,54] [] 0 0 (by decide)),Z2787,Z2787⟩,(zb 59 4 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.2.1.1,(zp true [25,26] [16] 1 0 (by decide)),bk1.2.1.2.1.1,bk1.2.1.2.1.1⟩,⟨Z1114,(zp true [14,19,31] [] 0 0 (by decide)),Z1114,Z1114⟩,⟨(R Z1858 u40 40),(zp false [5,23] [40] 1 0 (by decide)),(R Z1858 u40 40),(R Z1858 u40 40)⟩,⟨bk45.2.2.2.1.1,(zp false [18,30,63] [] 0 0 (by decide)),bk45.2.2.2.1.1,bk45.2.2.2.1.1⟩⟩,⟨⟨(R Z352 u103 103),(R (zp true [7,14,61] [] 0 0 (by decide)) u72 72),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1215,(zp true [19,21,31] [] 0 0 (by decide)),Z1215,Z1215⟩,⟨bk45.1.2.2.1.2.1,(R (zp false [3,9,29] [] 0 0 (by decide)) u94 94),bk45.1.2.2.1.2.1,bk45.1.2.2.1.2.1⟩,(zb 0 4 (by decide))⟩,⟨⟨bk109.1.1.1.2.2.1,(R (R (zp true [7,31,35] [] 0 0 (by decide)) u72 72) u100 100),bk109.1.1.1.2.2.1,bk109.1.1.1.2.2.1⟩,⟨Z1412,(zp true [21,31,61] [] 0 0 (by decide)),Z1412,Z1412⟩,⟨bk49.2.1.2.1.2.1,(R (zp false [5,20,29] [] 0 0 (by decide)) u94 94),bk49.2.1.2.1.2.1,bk49.2.1.2.1.2.1⟩,(zb 35 3 (by decide))⟩,⟨⟨Z992,(zp true [11,21,62] [] 0 0 (by decide)),Z992,Z992⟩,⟨Z1584,(R (zp true [25,59,62] [] 0 0 (by decide)) u124 124),Z1584,Z1584⟩,⟨(R u120 (R u104 Z2874 104) 120),(zp false [9,20,23] [] 0 0 (by decide)),(R u120 (R u104 Z2874 104) 120),(R u120 (R u104 Z2874 104) 120)⟩,(zb 62 5 (by decide))⟩⟩,⟨⟨⟨Z161,(zp true [28,61] [32] 0 1 (by decide)),Z161,Z161⟩,⟨(R Z1147 u94 94),(zp true [14,22,26] [] 0 0 (by decide)),(R Z1147 u94 94),(R Z1147 u94 94)⟩,⟨Z2022,(zp false [9,57] [46] 0 0 (by decide)),Z2022,Z2022⟩,⟨Z3179,(R (zp false [20,29,57] [] 0 0 (by decide)) u94 94),Z3179,Z3179⟩⟩,⟨⟨Z469,(R (zp true [7,21,26] [] 0 0 (by decide)) u72 72),Z469,Z469⟩,⟨Z1255,(R (zp true [19,25,59] [] 0 0 (by decide)) u124 124),Z1255,Z1255⟩,⟨bk45.2.1.2.2.2.1,(zp false [3,20,23] [] 0 0 (by decide)),bk45.2.1.2.2.2.1,bk45.2.1.2.2.2.1⟩,(zb 13 4 (by decide))⟩,⟨⟨(R u16 (R u14 Z779 14) 16),(R (R (zp true [7,38,41] [] 0 0 (by decide)) u72 72) u103 103),(R u16 (R u14 Z779 14) 16),(R u16 (R u14 Z779 14) 16)⟩,⟨Z1466,(zp true [21,41,62] [] 0 0 (by decide)),Z1466,Z1466⟩,⟨(R Z2650 u56 56),(R (zp false [5,29,51] [] 0 0 (by decide)) u94 94),(R Z2650 u56 56),(R Z2650 u56 56)⟩,(zb 41 4 (by decide))⟩,⟨⟨Z1025,(R (zp true [11,25,38] [] 0 0 (by decide)) u103 103),Z1025,Z1025⟩,⟨Z1605,(R (zp true [26,59,61] [] 0 0 (by decide)) u124 124),Z1605,Z1605⟩,⟨bk113.2.2.2.2.1.2,(zp false [9,33,63] [] 0 0 (by decide)),bk113.2.2.2.2.1.2,bk113.2.2.2.2.1.2⟩,(R (R (zp true [7,59] [16] 1 0 (by decide)) u72 72) u124 124)⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.1.1,(zp true [11,62] [32] 0 1 (by decide)),bk65.1.1.2.2.1.1,bk65.1.1.2.2.1.1⟩,⟨Z1077,(R (zp true [11,31,37] [] 0 0 (by decide)) u102 102),Z1077,Z1077⟩,⟨(R u16 Z1639 16),(R (zp true [31,37,41] [] 0 0 (by decide)) u102 102),(R u16 Z1639 16),(R u16 Z1639 16)⟩,⟨(R Z2993 u124 124),(R (zp false [17,24,29] [] 0 0 (by decide)) u94 94),(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨bk65.2.2.1.2.2.2,(zp true [61,62] [32] 0 1 (by decide)),bk65.2.2.1.2.2.2,bk65.2.2.1.2.2.2⟩,⟨Z1178,(zp true [14,28,31] [] 0 0 (by decide)),Z1178,Z1178⟩,⟨bk43.2.1.1.1.1,(R (zp false [29,53] [40] 1 0 (by decide)) u94 94),bk43.2.1.1.1.1,bk43.2.1.1.1.1⟩,⟨Z3237,(R (zp false [24,29,57] [] 0 0 (by decide)) u94 94),Z3237,Z3237⟩⟩,⟨⟨bk43.1.1.1.1.2.2,(R (zp true [7,22,62] [] 0 0 (by decide)) u72 72),bk43.1.1.1.1.2.2,bk43.1.1.1.1.2.2⟩,⟨Z1327,(R (R (zp true [19,37,59] [] 0 0 (by decide)) u102 102) u124 124),Z1327,Z1327⟩,⟨bk113.1.1.2.2.1,(zp false [5,6,23] [] 0 0 (by decide)),bk113.1.1.2.2.1,bk113.1.1.2.2.1⟩,(zb 21 5 (by decide))⟩,⟨⟨Z907,(zp true [11,14,41] [] 0 0 (by decide)),Z907,Z907⟩,⟨(R u14 Z1522 14),(zp true [22,31,41] [] 0 0 (by decide)),(R u14 Z1522 14),(R u14 Z1522 14)⟩,⟨Z2734,(zp false [6,17,23] [] 0 0 (by decide)),Z2734,Z2734⟩,(zb 54 2 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.1,(zp true [14,62] [32] 0 1 (by decide)),bk65.1.2.1.2.2.1,bk65.1.2.1.2.2.1⟩,⟨Z1102,(R (zp true [11,38,61] [] 0 0 (by decide)) u103 103),Z1102,Z1102⟩,⟨Z1756,(R (R (zp true [37,38,41] [] 0 0 (by decide)) u102 102) u103 103),Z1756,Z1756⟩,⟨bk107.2.2.2.2.2.1,(R (zp false [18,20,29] [] 0 0 (by decide)) u94 94),bk107.2.2.2.2.2.1,bk107.2.2.2.2.2.1⟩⟩,⟨⟨Z308,(R (zp true [7,14,19] [] 0 0 (by decide)) u72 72),Z308,Z308⟩,⟨Z1196,(R (zp true [14,38,41] [] 0 0 (by decide)) u103 103),Z1196,Z1196⟩,⟨bk43.2.1.2.1.2.1,(zp false [3,5,30] [] 0 0 (by decide)),bk43.2.1.2.1.2.1,bk43.2.1.2.1.2.1⟩,⟨Z3294,(zp false [30,53,57] [] 0 0 (by decide)),Z3294,Z3294⟩⟩,⟨⟨(R u92 Z599 92),(R (zp true [7,26,41] [] 0 0 (by decide)) u72 72),(R u92 Z599 92),(R u92 Z599 92)⟩,⟨(R Z1383 u28 28),(zp true [21,26,28] [] 0 0 (by decide)),(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨bk49.1.2.1.1.2.2,(zp false [5,17,24] [] 0 0 (by decide)),bk49.1.2.1.1.2.2,bk49.1.2.1.1.2.2⟩,(zb 30 1 (by decide))⟩,⟨⟨Z959,(zp true [11,19,62] [] 0 0 (by decide)),Z959,Z959⟩,⟨Z1572,(R (zp true [25,31,37] [] 0 0 (by decide)) u102 102),Z1572,Z1572⟩,⟨(R u120 Z2815 120),(R (zp false [6,29,51] [] 0 0 (by decide)) u94 94),(R u120 Z2815 120),(R u120 Z2815 120)⟩,(zb 61 0 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.2.1.1,(R (zp true [25,38] [32] 0 1 (by decide)) u103 103),bk65.2.1.2.1.1,bk65.2.1.2.1.1⟩,⟨Z1124,(zp true [14,21,25] [] 0 0 (by decide)),Z1124,Z1124⟩,⟨bk45.1.1.2.2.1,(zp false [5,53] [40] 1 0 (by decide)),bk45.1.1.2.2.1,bk45.1.1.2.2.1⟩,⟨bk109.2.2.2.1.1,(zp false [20,23,33] [] 0 0 (by decide)),bk109.2.2.2.1.1,bk109.2.2.2.1.1⟩⟩,⟨⟨(R u16 Z358 16),(R (zp true [7,19,25] [] 0 0 (by decide)) u72 72),(R u16 Z358 16),(R u16 Z358 16)⟩,⟨(R Z1224 u56 56),(zp true [19,21,62] [] 0 0 (by decide)),(R Z1224 u56 56),(R Z1224 u56 56)⟩,⟨(R u45 Z2312 45),(zp false [3,17,23] [] 0 0 (by decide)),(R u45 Z2312 45),(R u45 Z2312 45)⟩,(zb 3 0 (by decide))⟩,⟨⟨(R u16 (R u14 Z685 14) 16),(R (R (zp true [7,31,59] [] 0 0 (by decide)) u72 72) u124 124),(R u16 (R u14 Z685 14) 16),(R u16 (R u14 Z685 14) 16)⟩,⟨(R u92 Z1444 92),(R (zp true [21,35,41] [] 0 0 (by decide)) u100 100),(R u92 Z1444 92),(R u92 Z1444 92)⟩,⟨bk113.2.1.2.2.1,(zp false [5,20,53] [] 0 0 (by decide)),bk113.2.1.2.2.1,bk113.2.1.2.2.1⟩,(zb 37 3 (by decide))⟩,⟨⟨Z999,(R (zp true [11,22,35] [] 0 0 (by decide)) u100 100),Z999,Z999⟩,⟨Z1588,(zp true [26,28,61] [] 0 0 (by decide)),Z1588,Z1588⟩,⟨(R u120 (R u104 Z2880 104) 120),(zp false [9,23,57] [] 0 0 (by decide)),(R u120 (R u104 Z2880 104) 120),(R u120 (R u104 Z2880 104) 120)⟩,(R (zp true [7,14] [32] 0 1 (by decide)) u72 72)⟩⟩,⟨⟨⟨Z181,(R (zp true [31,37] [32] 0 1 (by decide)) u102 102),Z181,Z181⟩,⟨Z1151,(R (zp true [14,22,59] [] 0 0 (by decide)) u124 124),Z1151,Z1151⟩,⟨(R u109 bk107.1.2.1.1.2.2 109),(zp false [18,20] [40] 1 0 (by decide)),(R u109 bk107.1.2.1.1.2.2 109),(R u109 bk107.1.2.1.1.2.2 109)⟩,⟨Z3186,(zp false [23,24,57] [] 0 0 (by decide)),Z3186,Z3186⟩⟩,⟨⟨(R u14 Z478 14),(R (R (zp true [7,21,37] [] 0 0 (by decide)) u72 72) u102 102),(R u14 Z478 14),(R u14 Z478 14)⟩,⟨Z1293,(R (zp true [19,26,59] [] 0 0 (by decide)) u124 124),Z1293,Z1293⟩,⟨(R u45 (R u14 Z2339 14) 45),(zp false [3,23,30] [] 0 0 (by decide)),(R u45 (R u14 Z2339 14) 45),(R u45 (R u14 Z2339 14) 45)⟩,(zb 14 4 (by decide))⟩,⟨⟨(R u16 (R u14 Z788 14) 16),(R (R (zp true [7,41,59] [] 0 0 (by decide)) u72 72) u124 124),(R u16 (R u14 Z788 14) 16),(R u16 (R u14 Z788 14) 16)⟩,⟨Z1477,(zp true [22,25,28] [] 0 0 (by decide)),Z1477,Z1477⟩,⟨(R u120 Z2667 120),(R (zp false [5,29,63] [] 0 0 (by decide)) u94 94),(R u120 Z2667 120),(R u120 Z2667 120)⟩,(zb 42 2 (by decide))⟩,⟨⟨(R u92 Z1029 92),(zp true [11,25,62] [] 0 0 (by decide)),(R u92 Z1029 92),(R u92 Z1029 92)⟩,⟨Z1609,(R (zp true [28,31,38] [] 0 0 (by decide)) u103 103),Z1609,Z1609⟩,⟨Z2947,(R (zp false [17,18,29] [] 0 0 (by decide)) u94 94),Z2947,Z2947⟩,(R (zp true [7,62] [32] 0 1 (by decide)) u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(zp true [11,28] [32] 0 1 (by decide)),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u92 Z1035 92),(zp true [11,26,61] [] 0 0 (by decide)),(R u92 Z1035 92),(R u92 Z1035 92)⟩,⟨Z1614,(R (zp true [28,35,61] [] 0 0 (by decide)) u100 100),Z1614,Z1614⟩,⟨Z2959,(zp false [17,20,24] [] 0 0 (by decide)),Z2959,Z2959⟩⟩,⟨⟨(R (R Z192 u72 72) u100 100),(zp true [31,61] [32] 0 1 (by decide)),(R (R Z192 u72 72) u100 100),(R (R Z192 u72 72) u100 100)⟩,⟨Z1158,(zp true [14,25,31] [] 0 0 (by decide)),Z1158,Z1158⟩,⟨Z2176,(zp false [20,33] [40] 1 0 (by decide)),Z2176,Z2176⟩,⟨(R Z3206 u94 94),(R (zp false [23,29,54] [] 0 0 (by decide)) u94 94),(R Z3206 u94 94),(R Z3206 u94 94)⟩⟩,⟨⟨Z499,(R (zp true [7,21,62] [] 0 0 (by decide)) u72 72),Z499,Z499⟩,⟨Z1306,(zp true [19,28,62] [] 0 0 (by decide)),Z1306,Z1306⟩,⟨(R u45 bk43.2.2.1.2.1.1 45),(R (zp false [3,29,51] [] 0 0 (by decide)) u94 94),(R u45 bk43.2.2.1.2.1.1 45),(R u45 bk43.2.2.1.2.1.1 45)⟩,(zb 17 4 (by decide))⟩,⟨⟨(R u49 bk1.1.2.2.2.2.2 49),(R (zp true [7,61,62] [] 0 0 (by decide)) u72 72),(R u49 bk1.1.2.2.2.2.2 49),(R u49 bk1.1.2.2.2.2.2 49)⟩,⟨Z1506,(zp true [22,25,62] [] 0 0 (by decide)),Z1506,Z1506⟩,⟨bk49.2.2.1.2.2.1,(zp false [5,33,57] [] 0 0 (by decide)),bk49.2.2.1.2.2.1,bk49.2.2.1.2.2.1⟩,(zb 44 4 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.2,(zp true [14,26] [32] 0 1 (by decide)),bk1.1.2.1.2.1.2,bk1.1.2.1.2.1.2⟩,⟨Z1090,(zp true [11,31,62] [] 0 0 (by decide)),Z1090,Z1090⟩,⟨(R u92 Z1669 92),(R (R (zp true [31,38,59] [] 0 0 (by decide)) u103 103) u124 124),(R u92 Z1669 92),(R u92 Z1669 92)⟩,⟨(R Z2998 u124 124),(R (zp false [17,29,53] [] 0 0 (by decide)) u94 94),(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨(R u14 Z261 14),(R (zp true [7,11,25] [] 0 0 (by decide)) u72 72),(R u14 Z261 14),(R u14 Z261 14)⟩,⟨Z1184,(R (zp true [14,31,35] [] 0 0 (by decide)) u100 100),Z1184,Z1184⟩,⟨bk43.2.1.1.2.1.2,(R (zp false [29,63] [40] 1 0 (by decide)) u94 94),bk43.2.1.1.2.1.2,bk43.2.1.1.2.1.2⟩,⟨(R Z3260 u111 111),(R (zp false [29,33,53] [] 0 0 (by decide)) u94 94),(R Z3260 u111 111),(R Z3260 u111 111)⟩⟩,⟨⟨bk107.1.1.1.1.1,(R (R (zp true [7,25,37] [] 0 0 (by decide)) u72 72) u102 102),bk107.1.1.1.1.1,bk107.1.1.1.1.1⟩,⟨(R u92 Z1336 92),(R (zp true [21,22,37] [] 0 0 (by decide)) u102 102),(R u92 Z1336 92),(R u92 Z1336 92)⟩,⟨bk113.1.2.1.1.2.2,(zp false [5,9,17] [] 0 0 (by decide)),bk113.1.2.1.1.2.2,bk113.1.2.1.1.2.2⟩,(zb 25 2 (by decide))⟩,⟨⟨Z926,(zp true [11,19,22] [] 0 0 (by decide)),Z926,Z926⟩,⟨(R u14 Z1527 14),(R (zp true [22,38,61] [] 0 0 (by decide)) u103 103),(R u14 Z1527 14),(R u14 Z1527 14)⟩,⟨(R u120 Z2764 120),(zp false [6,18,23] [] 0 0 (by decide)),(R u120 Z2764 120),(R u120 Z2764 120)⟩,(zb 57 4 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.2.1.1,(zp true [21,26] [32] 0 1 (by decide)),bk65.1.2.2.1.1,bk65.1.2.2.1.1⟩,⟨Z1107,(R (zp true [11,59,61] [] 0 0 (by decide)) u124 124),Z1107,Z1107⟩,⟨(R Z1782 u102 102),(R (zp true [59,61,62] [] 0 0 (by decide)) u124 124),(R Z1782 u102 102),(R Z1782 u102 102)⟩,⟨(R Z3074 u28 28),(zp false [18,23,63] [] 0 0 (by decide)),(R Z3074 u28 28),(R Z3074 u28 28)⟩⟩,⟨⟨Z340,(R (zp true [7,14,28] [] 0 0 (by decide)) u72 72),Z340,Z340⟩,⟨Z1203,(zp true [14,41,62] [] 0 0 (by decide)),Z1203,Z1203⟩,⟨bk43.2.2.1.1.1,(zp false [3,5,63] [] 0 0 (by decide)),bk43.2.2.1.1.1,bk43.2.2.1.1.1⟩,(R u120 (zu 63 1 [61,55,31] (by decide)) 120)⟩,⟨⟨(R u45 (R u14 Z622 14) 45),(R (R (zp true [7,28,35] [] 0 0 (by decide)) u72 72) u100 100),(R u45 (R u14 Z622 14) 45),(R u45 (R u14 Z622 14) 45)⟩,⟨(R u92 Z1390 92),(R (zp true [21,28,59] [] 0 0 (by decide)) u124 124),(R u92 Z1390 92),(R u92 Z1390 92)⟩,⟨bk113.1.2.2.2.2.1,(zp false [5,17,53] [] 0 0 (by decide)),bk113.1.2.2.2.2.1,bk113.1.2.2.2.2.1⟩,(zb 33 0 (by decide))⟩,⟨⟨Z983,(zp true [11,21,31] [] 0 0 (by decide)),Z983,Z983⟩,⟨Z1577,(zp true [25,31,62] [] 0 0 (by decide)),Z1577,Z1577⟩,⟨Z2828,(zp false [6,30,57] [] 0 0 (by decide)),Z2828,Z2828⟩,(zb 61 5 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.1,(zp true [28,31] [32] 0 1 (by decide)),bk65.2.1.1.1.2.1,bk65.2.1.1.1.2.1⟩,⟨Z1134,(R (zp true [14,21,37] [] 0 0 (by decide)) u102 102),Z1134,Z1134⟩,⟨(R Z1965 u40 40),(zp false [6,63] [40] 0 0 (by decide)),(R Z1965 u40 40),(R Z1965 u40 40)⟩,⟨bk109.2.2.1.2.2.1,(R (zp false [20,24,29] [] 0 0 (by decide)) u94 94),bk109.2.2.1.2.2.1,bk109.2.2.1.2.2.1⟩⟩,⟨⟨(R u16 Z367 16),(R (R (zp true [7,19,37] [] 0 0 (by decide)) u72 72) u102 102),(R u16 Z367 16),(R u16 Z367 16)⟩,⟨(R u120 Z1236 120),(R (zp true [19,22,59] [] 0 0 (by decide)) u124 124),(R u120 Z1236 120),(R u120 Z1236 120)⟩,⟨bk109.1.2.1.2.2.1,(zp false [3,18,20] [] 0 0 (by decide)),bk109.1.2.1.2.2.1,bk109.1.2.1.2.2.1⟩,(zb 9 3 (by decide))⟩,⟨⟨Z750,(R (R (R (zp true [7,35,59] [] 0 0 (by decide)) u72 72) u100 100) u124 124),Z750,Z750⟩,⟨(R u92 Z1453 92),(R (zp true [21,37,61] [] 0 0 (by decide)) u102 102),(R u92 Z1453 92),(R u92 Z1453 92)⟩,⟨bk113.2.1.1.1.2.2,(zp false [5,23,53] [] 0 0 (by decide)),bk113.2.1.1.1.2.2,bk113.2.1.1.1.2.2⟩,(zb 38 2 (by decide))⟩,⟨⟨Z1016,(zp true [11,22,61] [] 0 0 (by decide)),Z1016,Z1016⟩,⟨Z1593,(zp true [26,31,41] [] 0 0 (by decide)),Z1593,Z1593⟩,⟨(R u120 (R u104 Z2886 104) 120),(R (zp false [9,29,33] [] 0 0 (by decide)) u94 94),(R u120 (R u104 Z2886 104) 120),(R u120 (R u104 Z2886 104) 120)⟩,(R (zp true [7,28] [16] 1 0 (by decide)) u72 72)⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.1,(R (zp true [11,37] [32] 0 1 (by decide)) u102 102),bk65.1.1.1.1.1,bk65.1.1.1.1.1⟩,⟨Z1064,(R (zp true [11,28,37] [] 0 0 (by decide)) u102 102),Z1064,Z1064⟩,⟨Z1618,(R (R (zp true [31,35,37] [] 0 0 (by decide)) u100 100) u102 102),Z1618,Z1618⟩,⟨Z2971,(R (zp false [17,23,29] [] 0 0 (by decide)) u94 94),Z2971,Z2971⟩⟩,⟨⟨bk1.2.2.1.2.1.1,(R (zp true [35,61] [32] 0 1 (by decide)) u100 100),bk1.2.2.1.2.1.1,bk1.2.2.1.2.1.1⟩,⟨Z1163,(zp true [14,25,62] [] 0 0 (by decide)),Z1163,Z1163⟩,⟨Z2202,(zp false [20,57] [40] 1 0 (by decide)),Z2202,Z2202⟩,⟨(R Z3210 u94 94),(zp false [23,33,53] [] 0 0 (by decide)),(R Z3210 u94 94),(R Z3210 u94 94)⟩⟩,⟨⟨(R Z506 u78 78),(R (zp true [7,22,31] [] 0 0 (by decide)) u72 72),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1314,(zp true [19,31,41] [] 0 0 (by decide)),Z1314,Z1314⟩,⟨(R u49 Z2505 49),(zp false [3,30,53] [] 0 0 (by decide)),(R u49 Z2505 49),(R u49 Z2505 49)⟩,(zb 18 2 (by decide))⟩,⟨⟨(R u113 bk65.1.2.2.2.2.2 113),(zp true [11,14,25] [] 0 0 (by decide)),(R u113 bk65.1.2.2.2.2.2 113),(R u113 bk65.1.2.2.2.2.2 113)⟩,⟨(R Z1513 u94 94),(R (zp true [22,28,35] [] 0 0 (by decide)) u100 100),(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨bk113.2.2.1.2.1,(zp false [5,53,54] [] 0 0 (by decide)),bk113.2.2.1.2.1,bk113.2.2.1.2.1⟩,(zb 48 4 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.1,(R (zp true [14,37] [32] 0 1 (by decide)) u102 102),bk1.1.2.2.1.2.1,bk1.1.2.2.1.2.1⟩,⟨Z1095,(R (zp true [11,35,62] [] 0 0 (by decide)) u100 100),Z1095,Z1095⟩,⟨(R u113 bk65.2.1.2.2.1.2 113),(zp true [31,41,61] [] 0 0 (by decide)),(R u113 bk65.2.1.2.2.1.2 113),(R u113 bk65.2.1.2.2.1.2 113)⟩,⟨bk43.2.2.2.1.2.1,(zp false [17,30,51] [] 0 0 (by decide)),bk43.2.2.2.1.2.1,bk43.2.2.2.1.2.1⟩⟩,⟨⟨(R (R Z294 u72 72) u78 78),(R (R (zp true [7,11,35] [] 0 0 (by decide)) u72 72) u100 100),(R (R Z294 u72 72) u78 78),(R (R Z294 u72 72) u78 78)⟩,⟨Z1188,(R (zp true [14,31,59] [] 0 0 (by decide)) u124 124),Z1188,Z1188⟩,⟨bk107.2.1.1.1.1,(zp false [53,57] [40] 1 0 (by decide)),bk107.2.1.1.1.1,bk107.2.1.1.1.1⟩,⟨Z3264,(R (zp false [29,51,57] [] 0 0 (by decide)) u94 94),Z3264,Z3264⟩⟩,⟨⟨bk107.1.1.1.2.1.2,(R (zp true [7,25,61] [] 0 0 (by decide)) u72 72),bk107.1.1.1.2.1.2,bk107.1.1.1.2.1.2⟩,⟨(R u92 Z1348 92),(zp true [21,22,61] [] 0 0 (by decide)),(R u92 Z1348 92),(R u92 Z1348 92)⟩,⟨bk49.1.2.2.1.1,(R (zp false [5,9,29] [] 0 0 (by decide)) u94 94),bk49.1.2.2.1.1,bk49.1.2.2.1.1⟩,(zb 26 1 (by decide))⟩,⟨⟨Z931,(zp true [11,19,31] [] 0 0 (by decide)),Z931,Z931⟩,⟨Z1532,(zp true [25,28,31] [] 0 0 (by decide)),Z1532,Z1532⟩,⟨(R u120 Z2775 120),(R (zp false [6,20,29] [] 0 0 (by decide)) u94 94),(R u120 Z2775 120),(R u120 Z2775 120)⟩,(zb 59 2 (by decide))⟩⟩,⟨⟨⟨Z87,(zp true [22,28] [32] 0 0 (by decide)),Z87,Z87⟩,⟨Z1111,(zp true [14,19,25] [] 0 0 (by decide)),Z1111,Z1111⟩,⟨Z1841,(zp false [5,9] [40] 1 0 (by decide)),Z1841,Z1841⟩,⟨(R Z3078 u28 28),(R (zp false [18,29,57] [] 0 0 (by decide)) u94 94),(R Z3078 u28 28),(R Z3078 u28 28)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),(R (R (zp true [7,14,38] [] 0 0 (by decide)) u72 72) u103 103),(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨Z1209,(zp true [19,21,25] [] 0 0 (by decide)),Z1209,Z1209⟩,⟨bk45.1.2.2.2.2.2,(zp false [3,6,53] [] 0 0 (by decide)),bk45.1.2.2.2.2.2,bk45.1.2.2.2.2.2⟩,(zb 0 1 (by decide))⟩,⟨⟨bk109.1.1.1.1.2,(R (R (zp true [7,28,59] [] 0 0 (by decide)) u72 72) u124 124),bk109.1.1.1.1.2,bk109.1.1.1.1.2⟩,⟨(R u92 Z1395 92),(R (zp true [21,31,38] [] 0 0 (by decide)) u103 103),(R u92 Z1395 92),(R u92 Z1395 92)⟩,⟨bk113.1.2.2.2.2.2,(R (zp false [5,18,29] [] 0 0 (by decide)) u94 94),bk113.1.2.2.2.2.2,bk113.1.2.2.2.2.2⟩,(zb 35 0 (by decide))⟩,⟨⟨Z988,(zp true [11,21,41] [] 0 0 (by decide)),Z988,Z988⟩,⟨Z1581,(zp true [25,41,61] [] 0 0 (by decide)),Z1581,Z1581⟩,⟨(R u120 Z2871 120),(zp false [9,17,33] [] 0 0 (by decide)),(R u120 Z2871 120),(R u120 Z2871 120)⟩,(zb 62 2 (by decide))⟩⟩,⟨⟨⟨Z158,(R (zp true [28,38] [32] 0 1 (by decide)) u103 103),Z158,Z158⟩,⟨Z1144,(zp true [14,21,61] [] 0 0 (by decide)),Z1144,Z1144⟩,⟨(R Z2018 u40 40),(zp false [9,53] [40] 1 0 (by decide)),(R Z2018 u40 40),(R Z2018 u40 40)⟩,⟨Z3171,(R (zp false [20,29,51] [] 0 0 (by decide)) u94 94),Z3171,Z3171⟩⟩,⟨⟨bk1.2.2.2.2.1.2,(R (zp true [7,19,62] [] 0 0 (by decide)) u72 72),bk1.2.2.2.2.1.2,bk1.2.2.2.2.1.2⟩,⟨(R u120 Z1245 120),(zp true [19,25,31] [] 0 0 (by decide)),(R u120 Z1245 120),(R u120 Z1245 120)⟩,⟨(R (R u109 Z2328 109) u111 111),(zp false [3,18,51] [] 0 0 (by decide)),(R (R u109 Z2328 109) u111 111),(R (R u109 Z2328 109) u111 111)⟩,(zb 11 5 (by decide))⟩,⟨⟨(R (R Z775 u80 80) u111 111),(R (R (R (zp true [7,37,59] [] 0 0 (by decide)) u72 72) u102 102) u124 124),(R (R Z775 u80 80) u111 111),(R (R Z775 u80 80) u111 111)⟩,⟨(R (R u92 Z1463 92) u124 124),(R (zp true [21,38,62] [] 0 0 (by decide)) u103 103),(R (R u92 Z1463 92) u124 124),(R (R u92 Z1463 92) u124 124)⟩,⟨Z2628,(zp false [5,24,51] [] 0 0 (by decide)),Z2628,Z2628⟩,(zb 41 1 (by decide))⟩,⟨⟨Z1022,(zp true [11,25,31] [] 0 0 (by decide)),Z1022,Z1022⟩,⟨Z1602,(R (zp true [26,37,41] [] 0 0 (by decide)) u102 102),Z1602,Z1602⟩,⟨bk113.2.2.2.1.2.2,(zp false [9,30,33] [] 0 0 (by decide)),bk113.2.2.2.1.2.2,bk113.2.2.2.1.2.2⟩,(R (zp true [7,31] [32] 0 1 (by decide)) u72 72)⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.2,(R (zp true [11,59] [32] 0 0 (by decide)) u124 124),bk65.1.1.1.2.2.2,bk65.1.1.1.2.2.2⟩,⟨Z1071,(zp true [11,28,61] [] 0 0 (by decide)),Z1071,Z1071⟩,⟨Z1625,(R (zp true [31,35,61] [] 0 0 (by decide)) u100 100),Z1625,Z1625⟩,⟨Z2990,(zp false [17,23,53] [] 0 0 (by decide)),Z2990,Z2990⟩⟩,⟨⟨bk65.2.2.1.1.2.1,(R (zp true [38,61] [32] 0 1 (by decide)) u103 103),bk65.2.2.1.1.2.1,bk65.2.2.1.1.2.1⟩,⟨Z1175,(R (zp true [14,26,59] [] 0 0 (by decide)) u124 124),Z1175,Z1175⟩,⟨Z2206,(zp false [24,33] [40] 1 0 (by decide)),Z2206,Z2206⟩,⟨Z3234,(R (zp false [24,29,30] [] 0 0 (by decide)) u94 94),Z3234,Z3234⟩⟩,⟨⟨(R Z510 u78 78),(R (zp true [7,22,41] [] 0 0 (by decide)) u72 72),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1324,(R (R (zp true [19,35,37] [] 0 0 (by decide)) u100 100) u102 102),Z1324,Z1324⟩,⟨bk113.1.1.1.1.2.2,(zp false [3,53,63] [] 0 0 (by decide)),bk113.1.1.1.1.2.2,bk113.1.1.1.1.2.2⟩,(zb 20 1 (by decide))⟩,⟨⟨Z904,(R (zp true [11,14,35] [] 0 0 (by decide)) u100 100),Z904,Z904⟩,⟨(R Z1517 u94 94),(R (zp true [22,31,35] [] 0 0 (by decide)) u100 100),(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨bk113.2.2.1.2.2.1,(R (zp false [6,9,29] [] 0 0 (by decide)) u94 94),bk113.2.2.1.2.2.1,bk113.2.2.1.2.2.1⟩,(zb 51 5 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.2.2.1.1,(zp true [14,61] [32] 0 1 (by decide)),bk1.1.2.2.2.1.1,bk1.1.2.2.2.1.1⟩,⟨Z1099,(R (zp true [11,37,62] [] 0 0 (by decide)) u102 102),Z1099,Z1099⟩,⟨Z1746,(zp true [31,61,62] [] 0 0 (by decide)),Z1746,Z1746⟩,⟨bk107.2.2.2.1.1,(zp false [17,53,54] [] 0 0 (by decide)),bk107.2.2.2.1.1,bk107.2.2.2.1.1⟩⟩,⟨⟨(R (R Z298 u78 78) u102 102),(R (R (zp true [7,11,59] [] 0 0 (by decide)) u72 72) u124 124),(R (R Z298 u78 78) u102 102),(R (R Z298 u78 78) u102 102)⟩,⟨Z1192,(R (zp true [14,35,62] [] 0 0 (by decide)) u100 100),Z1192,Z1192⟩,⟨bk107.2.1.1.2.1.2,(zp false [3,5,20] [] 0 0 (by decide)),bk107.2.1.1.2.1.2,bk107.2.1.1.2.1.2⟩,⟨Z3277,(R (zp false [29,53,63] [] 0 0 (by decide)) u94 94),Z3277,Z3277⟩⟩,⟨⟨Z567,(R (R (zp true [7,26,35] [] 0 0 (by decide)) u72 72) u100 100),Z567,Z567⟩,⟨Z1360,(zp true [21,25,41] [] 0 0 (by decide)),Z1360,Z1360⟩,⟨bk49.1.2.2.1.2.1,(zp false [5,9,63] [] 0 0 (by decide)),bk49.1.2.2.1.2.1,bk49.1.2.2.1.2.1⟩,(zb 28 2 (by decide))⟩,⟨⟨Z936,(zp true [11,19,41] [] 0 0 (by decide)),Z936,Z936⟩,⟨(R u14 Z1536 14),(zp true [25,28,61] [] 0 0 (by decide)),(R u14 Z1536 14),(R u14 Z1536 14)⟩,⟨Z2801,(zp false [6,23,63] [] 0 0 (by decide)),Z2801,Z2801⟩,(zb 59 5 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.1.2.1.2,(zp true [25,28] [16] 1 0 (by decide)),bk1.2.1.1.2.1.2,bk1.2.1.1.2.1.2⟩,⟨Z1115,(R (zp true [14,19,35] [] 0 0 (by decide)) u100 100),Z1115,Z1115⟩,⟨(R Z1859 u40 40),(R (zp false [5,29] [40] 0 0 (by decide)) u94 94),(R Z1859 u40 40),(R Z1859 u40 40)⟩,⟨bk45.2.2.2.2.1.2,(zp false [18,51,54] [] 0 0 (by decide)),bk45.2.2.2.2.1.2,bk45.2.2.2.2.1.2⟩⟩,⟨⟨Z354,(R (zp true [7,14,62] [] 0 0 (by decide)) u72 72),Z354,Z354⟩,⟨Z1218,(zp true [19,21,41] [] 0 0 (by decide)),Z1218,Z1218⟩,⟨bk45.1.2.1.2.2.2,(zp false [3,9,51] [] 0 0 (by decide)),bk45.1.2.1.2.2.2,bk45.1.2.1.2.2.2⟩,(m.conC 4 (by decide))⟩,⟨⟨(R u14 Z677 14),(R (R (zp true [7,31,37] [] 0 0 (by decide)) u72 72) u102 102),(R u14 Z677 14),(R u14 Z677 14)⟩,⟨(R u92 Z1440 92),(zp true [21,31,62] [] 0 0 (by decide)),(R u92 Z1440 92),(R u92 Z1440 92)⟩,⟨bk49.2.1.1.2.2.2,(zp false [5,20,30] [] 0 0 (by decide)),bk49.2.1.1.2.2.2,bk49.2.1.1.2.2.2⟩,(zb 37 0 (by decide))⟩,⟨⟨Z993,(zp true [11,22,25] [] 0 0 (by decide)),Z993,Z993⟩,⟨Z1585,(zp true [25,61,62] [] 0 0 (by decide)),Z1585,Z1585⟩,⟨(R u120 Z2875 120),(R (zp false [9,20,29] [] 0 0 (by decide)) u94 94),(R u120 Z2875 120),(R u120 Z2875 120)⟩,(R (zp true [7,11] [16] 0 0 (by decide)) u72 72)⟩⟩,⟨⟨⟨Z162,(zp true [28,62] [32] 0 1 (by decide)),Z162,Z162⟩,⟨Z1148,(zp true [14,22,28] [] 0 0 (by decide)),Z1148,Z1148⟩,⟨(R u45 bk43.1.2.1.1.2.1 45),(zp false [17,20] [40] 1 0 (by decide)),(R u45 bk43.1.2.1.1.2.1 45),(R u45 bk43.1.2.1.1.2.1 45)⟩,⟨Z3181,(R (zp false [20,29,63] [] 0 0 (by decide)) u94 94),Z3181,Z3181⟩⟩,⟨⟨(R u14 Z471 14),(R (zp true [7,21,28] [] 0 0 (by decide)) u72 72),(R u14 Z471 14),(R u14 Z471 14)⟩,⟨Z1258,(zp true [19,25,61] [] 0 0 (by decide)),Z1258,Z1258⟩,⟨(R u45 (R u14 Z2336 14) 45),(R (zp false [3,20,29] [] 0 0 (by decide)) u94 94),(R u45 (R u14 Z2336 14) 45),(R u45 (R u14 Z2336 14) 45)⟩,(zb 13 5 (by decide))⟩,⟨⟨(R u16 (R u14 Z780 14) 16),(R (R (R (zp true [7,38,59] [] 0 0 (by decide)) u72 72) u103 103) u124 124),(R u16 (R u14 Z780 14) 16),(R u16 (R u14 Z780 14) 16)⟩,⟨Z1467,(R (zp true [21,59,61] [] 0 0 (by decide)) u124 124),Z1467,Z1467⟩,⟨(R Z2651 u56 56),(R (zp false [5,29,53] [] 0 0 (by decide)) u94 94),(R Z2651 u56 56),(R Z2651 u56 56)⟩,(zb 41 5 (by decide))⟩,⟨⟨(R u92 Z1026 92),(zp true [11,25,41] [] 0 0 (by decide)),(R u92 Z1026 92),(R u92 Z1026 92)⟩,⟨Z1606,(zp true [26,61,62] [] 0 0 (by decide)),Z1606,Z1606⟩,⟨bk113.2.2.2.2.2.2,(zp false [9,54,63] [] 0 0 (by decide)),bk113.2.2.2.2.2.2,bk113.2.2.2.2.2.2⟩,(R (R (zp true [7,59] [32] 0 0 (by decide)) u72 72) u124 124)⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.1.2,(zp true [14,22] [32] 0 1 (by decide)),bk65.1.1.2.2.1.2,bk65.1.1.2.2.1.2⟩,⟨Z1082,(R (zp true [11,31,38] [] 0 0 (by decide)) u103 103),Z1082,Z1082⟩,⟨(R u16 Z1641 16),(R (R (zp true [31,37,59] [] 0 0 (by decide)) u102 102) u124 124),(R u16 Z1641 16),(R u16 Z1641 16)⟩,⟨(R Z2994 u124 124),(zp false [17,24,57] [] 0 0 (by decide)),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨bk65.2.2.2.1.1,(R (zp true [7,11,14] [] 0 0 (by decide)) u72 72),bk65.2.2.2.1.1,bk65.2.2.2.1.1⟩,⟨Z1179,(zp true [14,28,41] [] 0 0 (by decide)),Z1179,Z1179⟩,⟨bk43.1.2.2.2.1.1,(R (zp false [29,57] [40] 0 0 (by decide)) u94 94),bk43.1.2.2.2.1.1,bk43.1.2.2.2.1.1⟩,⟨Z3239,(zp false [24,30,53] [] 0 0 (by decide)),Z3239,Z3239⟩⟩,⟨⟨bk43.1.1.2.1.2.1,(R (zp true [7,25,26] [] 0 0 (by decide)) u72 72),bk43.1.1.2.1.2.1,bk43.1.1.2.1.2.1⟩,⟨(R Z1329 u28 28),(R (zp true [19,41,59] [] 0 0 (by decide)) u124 124),(R Z1329 u28 28),(R Z1329 u28 28)⟩,⟨bk113.1.1.2.1.2.1,(R (zp false [5,6,29] [] 0 0 (by decide)) u94 94),bk113.1.1.2.1.2.1,bk113.1.1.2.1.2.1⟩,(zb 23 0 (by decide))⟩,⟨⟨Z920,(R (zp true [11,14,59] [] 0 0 (by decide)) u124 124),Z920,Z920⟩,⟨Z1523,(R (zp true [22,31,59] [] 0 0 (by decide)) u124 124),Z1523,Z1523⟩,⟨Z2754,(R (zp false [6,17,29] [] 0 0 (by decide)) u94 94),Z2754,Z2754⟩,(m.conC 3 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.2,(zp true [19,25] [16] 1 0 (by decide)),bk65.1.2.1.1.2.2,bk65.1.2.1.1.2.2⟩,⟨Z1103,(R (zp true [11,38,62] [] 0 0 (by decide)) u103 103),Z1103,Z1103⟩,⟨(R (R Z1778 u100 100) u102 102),(R (R (zp true [37,41,59] [] 0 0 (by decide)) u102 102) u124 124),(R (R Z1778 u100 100) u102 102),(R (R Z1778 u100 100) u102 102)⟩,⟨bk107.2.2.1.2.2.1,(R (zp false [18,23,29] [] 0 0 (by decide)) u94 94),bk107.2.2.1.2.2.1,bk107.2.2.1.2.2.1⟩⟩,⟨⟨Z309,(R (zp true [7,14,21] [] 0 0 (by decide)) u72 72),Z309,Z309⟩,⟨Z1197,(R (R (zp true [14,38,59] [] 0 0 (by decide)) u103 103) u124 124),Z1197,Z1197⟩,⟨bk43.2.1.2.2.1.1,(zp false [3,5,51] [] 0 0 (by decide)),bk43.2.1.2.2.1.1,bk43.2.1.2.2.1.1⟩,⟨(R u120 (R u112 Z3298 112) 120),(zp false [33,54,63] [] 0 0 (by decide)),(R u120 (R u112 Z3298 112) 120),(R u120 (R u112 Z3298 112) 120)⟩⟩,⟨⟨(R u92 Z605 92),(R (R (zp true [7,26,59] [] 0 0 (by decide)) u72 72) u124 124),(R u92 Z605 92),(R u92 Z605 92)⟩,⟨(R Z1384 u28 28),(R (zp true [21,26,59] [] 0 0 (by decide)) u124 124),(R Z1384 u28 28),(R Z1384 u28 28)⟩,⟨bk113.1.2.2.1.1,(R (zp false [5,17,29] [] 0 0 (by decide)) u94 94),bk113.1.2.2.1.1,bk113.1.2.2.1.1⟩,(m.conC 5 (by decide))⟩,⟨⟨Z967,(zp true [11,21,22] [] 0 0 (by decide)),Z967,Z967⟩,⟨Z1573,(R (zp true [25,31,38] [] 0 0 (by decide)) u103 103),Z1573,Z1573⟩,⟨(R u120 Z2817 120),(R (zp false [6,29,53] [] 0 0 (by decide)) u94 94),(R u120 Z2817 120),(R u120 Z2817 120)⟩,(zb 61 1 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.1,(zp true [25,61] [16] 1 0 (by decide)),bk65.2.1.2.1.2.1,bk65.2.1.2.1.2.1⟩,⟨Z1127,(zp true [14,21,26] [] 0 0 (by decide)),Z1127,Z1127⟩,⟨(R (R Z1939 u102 102) u103 103),(zp false [5,57] [40] 1 0 (by decide)),(R (R Z1939 u102 102) u103 103),(R (R Z1939 u102 102) u103 103)⟩,⟨bk109.2.2.1.2.2.2,(zp false [20,23,51] [] 0 0 (by decide)),bk109.2.2.1.2.2.2,bk109.2.2.1.2.2.2⟩⟩,⟨⟨Z359,(R (zp true [7,19,26] [] 0 0 (by decide)) u72 72),Z359,Z359⟩,⟨(R Z1226 u56 56),(zp true [19,22,26] [] 0 0 (by decide)),(R Z1226 u56 56),(R Z1226 u56 56)⟩,⟨bk109.1.2.2.2.2.1,(R (zp false [3,17,29] [] 0 0 (by decide)) u94 94),bk109.1.2.2.2.2.1,bk109.1.2.2.2.2.1⟩,(zb 3 1 (by decide))⟩,⟨⟨(R u14 Z688 14),(R (zp true [7,31,61] [] 0 0 (by decide)) u72 72),(R u14 Z688 14),(R u14 Z688 14)⟩,⟨(R u92 Z1445 92),(R (R (zp true [21,35,59] [] 0 0 (by decide)) u100 100) u124 124),(R u92 Z1445 92),(R u92 Z1445 92)⟩,⟨bk113.2.1.2.1.2.1,(zp false [5,20,57] [] 0 0 (by decide)),bk113.2.1.2.1.2.1,bk113.2.1.2.1.2.1⟩,(zb 37 4 (by decide))⟩,⟨⟨Z1001,(R (zp true [11,22,37] [] 0 0 (by decide)) u102 102),Z1001,Z1001⟩,⟨Z1589,(zp true [26,28,62] [] 0 0 (by decide)),Z1589,Z1589⟩,⟨(R u120 (R u104 Z2882 104) 120),(zp false [9,23,63] [] 0 0 (by decide)),(R u120 (R u104 Z2882 104) 120),(R u120 (R u104 Z2882 104) 120)⟩,(R (zp true [7,25] [16] 0 0 (by decide)) u72 72)⟩⟩,⟨⟨⟨(R Z188 u72 72),(R (zp true [31,38] [32] 0 1 (by decide)) u103 103),(R Z188 u72 72),(R Z188 u72 72)⟩,⟨Z1152,(zp true [14,22,61] [] 0 0 (by decide)),Z1152,Z1152⟩,⟨(R u109 bk107.1.2.1.2.1.1 109),(zp false [20,23] [40] 1 0 (by decide)),(R u109 bk107.1.2.1.2.1.1 109),(R u109 bk107.1.2.1.2.1.1 109)⟩,⟨Z3189,(R (zp false [23,29,30] [] 0 0 (by decide)) u94 94),Z3189,Z3189⟩⟩,⟨⟨Z479,(R (R (zp true [7,21,38] [] 0 0 (by decide)) u72 72) u103 103),Z479,Z479⟩,⟨Z1301,(zp true [19,26,61] [] 0 0 (by decide)),Z1301,Z1301⟩,⟨(R u112 bk109.2.2.1.1.1 112),(zp false [3,23,51] [] 0 0 (by decide)),(R u112 bk109.2.2.1.1.1 112),(R u112 bk109.2.2.1.1.1 112)⟩,(zb 14 5 (by decide))⟩,⟨⟨(R u16 (R u14 Z789 14) 16),(R (zp true [7,41,61] [] 0 0 (by decide)) u72 72),(R u16 (R u14 Z789 14) 16),(R u16 (R u14 Z789 14) 16)⟩,⟨Z1489,(zp true [22,25,31] [] 0 0 (by decide)),Z1489,Z1489⟩,⟨(R (R Z2678 u100 100) u124 124),(zp false [5,30,53] [] 0 0 (by decide)),(R (R Z2678 u100 100) u124 124),(R (R Z2678 u100 100) u124 124)⟩,(zb 42 4 (by decide))⟩,⟨⟨(R u92 Z1030 92),(zp true [11,26,31] [] 0 0 (by decide)),(R u92 Z1030 92),(R u92 Z1030 92)⟩,⟨Z1610,(zp true [28,31,41] [] 0 0 (by decide)),Z1610,Z1610⟩,⟨Z2950,(zp false [17,18,30] [] 0 0 (by decide)),Z2950,Z2950⟩,(zp true [11,14] [32] 0 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk65.1.1.1.1.2.1,(zp true [11,31] [16] 1 0 (by decide)),bk65.1.1.1.1.2.1,bk65.1.1.1.1.2.1⟩,⟨Z1038,(zp true [11,26,62] [] 0 0 (by decide)),Z1038,Z1038⟩,⟨Z1615,(R (zp true [28,37,61] [] 0 0 (by decide)) u102 102),Z1615,Z1615⟩,⟨Z2962,(R (zp false [17,20,29] [] 0 0 (by decide)) u94 94),Z2962,Z2962⟩⟩,⟨⟨(R (R Z193 u72 72) u100 100),(zp true [31,62] [16] 1 0 (by decide)),(R (R Z193 u72 72) u100 100),(R (R Z193 u72 72) u100 100)⟩,⟨Z1159,(zp true [14,25,41] [] 0 0 (by decide)),Z1159,Z1159⟩,⟨Z2177,(zp false [20,51] [40] 1 0 (by decide)),Z2177,Z2177⟩,⟨(R Z3207 u94 94),(R (zp false [23,29,57] [] 0 0 (by decide)) u94 94),(R Z3207 u94 94),(R Z3207 u94 94)⟩⟩,⟨⟨Z500,(R (zp true [7,22,25] [] 0 0 (by decide)) u72 72),Z500,Z500⟩,⟨Z1307,(R (zp true [19,31,35] [] 0 0 (by decide)) u100 100),Z1307,Z1307⟩,⟨(R u45 bk43.2.2.1.1.2.1 45),(R (zp false [3,29,53] [] 0 0 (by decide)) u94 94),(R u45 bk43.2.2.1.1.2.1 45),(R u45 bk43.2.2.1.1.2.1 45)⟩,(zb 17 5 (by decide))⟩,⟨⟨(R u49 bk1.2.1.1.1.1 49),(zp true [11,14,19] [] 0 0 (by decide)),(R u49 bk1.2.1.1.1.1 49),(R u49 bk1.2.1.1.1.1 49)⟩,⟨Z1507,(zp true [22,26,28] [] 0 0 (by decide)),Z1507,Z1507⟩,⟨bk49.2.2.1.2.1,(zp false [5,33,63] [] 0 0 (by decide)),bk49.2.2.1.2.1,bk49.2.2.1.2.1⟩,(m.conC 4 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.1,(zp true [14,28] [32] 0 1 (by decide)),bk1.1.2.1.2.2.1,bk1.1.2.1.2.2.1⟩,⟨Z1091,(R (zp true [11,35,41] [] 0 0 (by decide)) u100 100),Z1091,Z1091⟩,⟨(R (R Z1675 u80 80) u94 94),(R (zp true [31,38,61] [] 0 0 (by decide)) u103 103),(R (R Z1675 u80 80) u94 94),(R (R Z1675 u80 80) u94 94)⟩,⟨Z2999,(R (zp false [17,29,57] [] 0 0 (by decide)) u94 94),Z2999,Z2999⟩⟩,⟨⟨(R u14 Z262 14),(R (zp true [7,11,26] [] 0 0 (by decide)) u72 72),(R u14 Z262 14),(R u14 Z262 14)⟩,⟨Z1185,(R (zp true [14,31,37] [] 0 0 (by decide)) u102 102),Z1185,Z1185⟩,⟨(R u43 Z2225 43),(zp false [30,63] [40] 1 0 (by decide)),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R Z3261 u111 111),(R (zp false [29,33,57] [] 0 0 (by decide)) u94 94),(R Z3261 u111 111),(R Z3261 u111 111)⟩⟩,⟨⟨bk107.1.1.1.1.2.1,(R (R (zp true [7,25,38] [] 0 0 (by decide)) u72 72) u103 103),bk107.1.1.1.1.2.1,bk107.1.1.1.1.2.1⟩,⟨(R u92 Z1337 92),(R (zp true [21,22,38] [] 0 0 (by decide)) u103 103),(R u92 Z1337 92),(R u92 Z1337 92)⟩,⟨bk113.1.2.1.1.2.1,(zp false [5,9,18] [] 0 0 (by decide)),bk113.1.2.1.1.2.1,bk113.1.2.1.1.2.1⟩,(zb 25 4 (by decide))⟩,⟨⟨Z927,(zp true [11,19,25] [] 0 0 (by decide)),Z927,Z927⟩,⟨Z1528,(zp true [25,26,28] [] 0 0 (by decide)),Z1528,Z1528⟩,⟨Z2769,(R (zp false [6,18,29] [] 0 0 (by decide)) u94 94),Z2769,Z2769⟩,(m.conC 2 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.2,(zp true [21,31] [32] 0 1 (by decide)),bk65.1.2.2.1.2.2,bk65.1.2.2.1.2.2⟩,⟨Z1108,(R (zp true [11,59,62] [] 0 0 (by decide)) u124 124),Z1108,Z1108⟩,⟨bk43.1.1.2.1.2.2,(zp false [3,20] [40] 1 0 (by decide)),bk43.1.1.2.1.2.2,bk43.1.1.2.1.2.2⟩,⟨(R Z3075 u28 28),(zp false [18,24,57] [] 0 0 (by decide)),(R Z3075 u28 28),(R Z3075 u28 28)⟩⟩,⟨⟨Z343,(R (zp true [7,14,31] [] 0 0 (by decide)) u72 72),Z343,Z343⟩,⟨Z1204,(R (zp true [14,59,61] [] 0 0 (by decide)) u124 124),Z1204,Z1204⟩,⟨(R u112 bk107.2.1.2.1.2.2 112),(zp false [3,6,23] [] 0 0 (by decide)),(R u112 bk107.2.1.2.1.2.2 112),(R u112 bk107.2.1.2.1.2.2 112)⟩,(R u112 (zu 63 1 [61,47,31] (by decide)) 112)⟩,⟨⟨(R u45 (R u14 Z628 14) 45),(R (R (zp true [7,28,37] [] 0 0 (by decide)) u72 72) u102 102),(R u45 (R u14 Z628 14) 45),(R u45 (R u14 Z628 14) 45)⟩,⟨(R u92 Z1391 92),(zp true [21,28,61] [] 0 0 (by decide)),(R u92 Z1391 92),(R u92 Z1391 92)⟩,⟨bk113.1.2.2.2.1,(zp false [5,17,54] [] 0 0 (by decide)),bk113.1.2.2.2.1,bk113.1.2.2.2.1⟩,(zb 33 1 (by decide))⟩,⟨⟨Z984,(R (zp true [11,21,35] [] 0 0 (by decide)) u100 100),Z984,Z984⟩,⟨Z1578,(R (zp true [25,35,61] [] 0 0 (by decide)) u100 100),Z1578,Z1578⟩,⟨Z2831,(zp false [6,57,63] [] 0 0 (by decide)),Z2831,Z2831⟩,(zb 62 0 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.2,(R (zp true [28,35] [16] 1 0 (by decide)) u100 100),bk65.2.1.1.1.2.2,bk65.2.1.1.1.2.2⟩,⟨Z1140,(R (zp true [14,21,38] [] 0 0 (by decide)) u103 103),Z1140,Z1140⟩,⟨(R Z1967 u40 40),(zp false [9,20] [40] 1 0 (by decide)),(R Z1967 u40 40),(R Z1967 u40 40)⟩,⟨bk109.2.2.1.2.1,(zp false [20,24,53] [] 0 0 (by decide)),bk109.2.2.1.2.1,bk109.2.2.1.2.1⟩⟩,⟨⟨(R u16 Z370 16),(R (zp true [7,19,41] [] 0 0 (by decide)) u72 72),(R u16 Z370 16),(R u16 Z370 16)⟩,⟨Z1238,(zp true [19,22,62] [] 0 0 (by decide)),Z1238,Z1238⟩,⟨bk109.1.2.1.2.1,(zp false [3,18,23] [] 0 0 (by decide)),bk109.1.2.1.2.1,bk109.1.2.1.2.1⟩,(zb 9 4 (by decide))⟩,⟨⟨(R (R Z772 u80 80) u111 111),(R (R (zp true [7,35,61] [] 0 0 (by decide)) u72 72) u100 100),(R (R Z772 u80 80) u111 111),(R (R Z772 u80 80) u111 111)⟩,⟨(R u92 Z1456 92),(R (zp true [21,37,62] [] 0 0 (by decide)) u102 102),(R u92 Z1456 92),(R u92 Z1456 92)⟩,⟨bk113.2.1.1.2.2.2,(zp false [5,23,57] [] 0 0 (by decide)),bk113.2.1.1.2.2.2,bk113.2.1.1.2.2.2⟩,(zb 38 3 (by decide))⟩,⟨⟨(R u92 Z1017 92),(zp true [11,22,62] [] 0 0 (by decide)),(R u92 Z1017 92),(R u92 Z1017 92)⟩,⟨Z1599,(R (zp true [26,31,59] [] 0 0 (by decide)) u124 124),Z1599,Z1599⟩,⟨(R u120 Z2888 120),(R (zp false [9,29,53] [] 0 0 (by decide)) u94 94),(R u120 Z2888 120),(R u120 Z2888 120)⟩,(R (zp true [7,28] [32] 0 1 (by decide)) u72 72)⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.2,(R (zp true [11,38] [32] 0 1 (by decide)) u103 103),bk65.1.1.1.1.2.2,bk65.1.1.1.1.2.2⟩,⟨Z1065,(R (zp true [11,28,38] [] 0 0 (by decide)) u103 103),Z1065,Z1065⟩,⟨Z1620,(R (R (zp true [31,35,38] [] 0 0 (by decide)) u100 100) u103 103),Z1620,Z1620⟩,⟨Z2978,(zp false [17,23,30] [] 0 0 (by decide)),Z2978,Z2978⟩⟩,⟨⟨bk1.2.2.1.2.2.2,(R (zp true [37,41] [32] 0 1 (by decide)) u102 102),bk1.2.2.1.2.2.2,bk1.2.2.1.2.2.2⟩,⟨Z1164,(zp true [14,26,28] [] 0 0 (by decide)),Z1164,Z1164⟩,⟨Z2203,(zp false [20,63] [40] 1 0 (by decide)),Z2203,Z2203⟩,⟨Z3211,(zp false [23,33,63] [] 0 0 (by decide)),Z3211,Z3211⟩⟩,⟨⟨(R Z507 u78 78),(R (R (zp true [7,22,35] [] 0 0 (by decide)) u72 72) u100 100),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1315,(R (zp true [19,31,59] [] 0 0 (by decide)) u124 124),Z1315,Z1315⟩,⟨bk113.1.1.1.2.1,(zp false [3,51,53] [] 0 0 (by decide)),bk113.1.1.1.2.1,bk113.1.1.1.2.1⟩,(zb 18 4 (by decide))⟩,⟨⟨(R u113 bk65.2.1.1.1.1 113),(zp true [11,14,26] [] 0 0 (by decide)),(R u113 bk65.2.1.1.1.1 113),(R u113 bk65.2.1.1.1.1 113)⟩,⟨(R Z1514 u94 94),(R (zp true [22,28,37] [] 0 0 (by decide)) u102 102),(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨bk113.2.2.1.1.1,(zp false [5,53,57] [] 0 0 (by decide)),bk113.2.2.1.1.1,bk113.2.2.1.1.1⟩,(zb 48 5 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.2,(R (zp true [14,38] [32] 0 1 (by decide)) u103 103),bk1.1.2.1.2.2.2,bk1.1.2.1.2.2.2⟩,⟨Z1096,(R (zp true [11,37,41] [] 0 0 (by decide)) u102 102),Z1096,Z1096⟩,⟨(R u113 bk65.2.1.2.2.2.1 113),(zp true [31,41,62] [] 0 0 (by decide)),(R u113 bk65.2.1.2.2.2.1 113),(R u113 bk65.2.1.2.2.2.1 113)⟩,⟨bk43.2.2.1.2.2.2,(zp false [17,30,53] [] 0 0 (by decide)),bk43.2.2.1.2.2.2,bk43.2.2.1.2.2.2⟩⟩,⟨⟨(R (R (R Z295 u72 72) u78 78) u102 102),(R (R (zp true [7,11,37] [] 0 0 (by decide)) u72 72) u102 102),(R (R (R Z295 u72 72) u78 78) u102 102),(R (R (R Z295 u72 72) u78 78) u102 102)⟩,⟨Z1189,(zp true [14,31,61] [] 0 0 (by decide)),Z1189,Z1189⟩,⟨bk107.1.2.2.2.1.1,(zp false [3,5,6] [] 0 0 (by decide)),bk107.1.2.2.2.1.1,bk107.1.2.2.2.1.1⟩,⟨Z3265,(R (zp false [29,51,63] [] 0 0 (by decide)) u94 94),Z3265,Z3265⟩⟩,⟨⟨bk107.1.1.1.2.2.1,(R (zp true [7,25,62] [] 0 0 (by decide)) u72 72),bk107.1.1.1.2.2.1,bk107.1.1.1.2.2.1⟩,⟨(R u92 Z1349 92),(zp true [21,25,28] [] 0 0 (by decide)),(R u92 Z1349 92),(R u92 Z1349 92)⟩,⟨bk49.1.2.1.2.2.1,(zp false [5,9,33] [] 0 0 (by decide)),bk49.1.2.1.2.2.1,bk49.1.2.1.2.2.1⟩,(zb 26 2 (by decide))⟩,⟨⟨Z932,(R (zp true [11,19,35] [] 0 0 (by decide)) u100 100),Z932,Z932⟩,⟨(R u14 Z1533 14),(R (zp true [25,28,35] [] 0 0 (by decide)) u100 100),(R u14 Z1533 14),(R u14 Z1533 14)⟩,⟨Z2778,(R (zp false [6,23,29] [] 0 0 (by decide)) u94 94),Z2778,Z2778⟩,(m.conC 8 (by decide))⟩⟩,⟨⟨⟨Z88,(R (zp true [22,38] [32] 0 1 (by decide)) u103 103),Z88,Z88⟩,⟨Z1112,(zp true [14,19,26] [] 0 0 (by decide)),Z1112,Z1112⟩,⟨Z1847,(zp false [5,17] [40] 1 0 (by decide)),Z1847,Z1847⟩,⟨Z3105,(R (zp false [18,29,63] [] 0 0 (by decide)) u94 94),Z3105,Z3105⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),(R (zp true [7,14,41] [] 0 0 (by decide)) u72 72),(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨Z1212,(zp true [19,21,26] [] 0 0 (by decide)),Z1212,Z1212⟩,⟨bk45.2.1.1.1.1,(zp false [3,6,57] [] 0 0 (by decide)),bk45.2.1.1.1.1,bk45.2.1.1.1.1⟩,(zb 0 2 (by decide))⟩,⟨⟨bk109.1.1.1.1.1,(R (zp true [7,28,61] [] 0 0 (by decide)) u72 72),bk109.1.1.1.1.1,bk109.1.1.1.1.1⟩,⟨Z1403,(zp true [21,31,41] [] 0 0 (by decide)),Z1403,Z1403⟩,⟨bk113.1.2.1.2.1,(zp false [5,20,23] [] 0 0 (by decide)),bk113.1.2.1.2.1,bk113.1.2.1.2.1⟩,(zb 35 1 (by decide))⟩,⟨⟨Z989,(R (zp true [11,21,59] [] 0 0 (by decide)) u124 124),Z989,Z989⟩,⟨Z1582,(zp true [25,41,62] [] 0 0 (by decide)),Z1582,Z1582⟩,⟨(R u120 (R u104 Z2872 104) 120),(zp false [9,17,57] [] 0 0 (by decide)),(R u120 (R u104 Z2872 104) 120),(R u120 (R u104 Z2872 104) 120)⟩,(zb 62 3 (by decide))⟩⟩,⟨⟨⟨Z159,(zp true [28,41] [32] 0 1 (by decide)),Z159,Z159⟩,⟨(R Z1145 u94 94),(zp true [14,21,62] [] 0 0 (by decide)),(R Z1145 u94 94),(R Z1145 u94 94)⟩,⟨(R Z2020 u40 40),(zp false [9,57] [40] 0 0 (by decide)),(R Z2020 u40 40),(R Z2020 u40 40)⟩,⟨Z3173,(R (zp false [20,29,53] [] 0 0 (by decide)) u94 94),Z3173,Z3173⟩⟩,⟨⟨bk65.2.2.2.2.1.2,(R (zp true [7,21,22] [] 0 0 (by decide)) u72 72),bk65.2.2.2.2.1.2,bk65.2.2.2.2.1.2⟩,⟨(R Z1248 u72 72),(R (zp true [19,25,35] [] 0 0 (by decide)) u100 100),(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨Z2329,(zp false [3,18,54] [] 0 0 (by decide)),Z2329,Z2329⟩,(zb 13 1 (by decide))⟩,⟨⟨(R Z776 u111 111),(R (R (zp true [7,37,61] [] 0 0 (by decide)) u72 72) u102 102),(R Z776 u111 111),(R Z776 u111 111)⟩,⟨(R (R u92 Z1464 92) u124 124),(R (zp true [21,41,59] [] 0 0 (by decide)) u124 124),(R (R u92 Z1464 92) u124 124),(R (R u92 Z1464 92) u124 124)⟩,⟨Z2636,(R (zp false [5,29,30] [] 0 0 (by decide)) u94 94),Z2636,Z2636⟩,(zb 41 2 (by decide))⟩,⟨⟨(R u92 Z1023 92),(R (zp true [11,25,35] [] 0 0 (by decide)) u100 100),(R u92 Z1023 92),(R u92 Z1023 92)⟩,⟨Z1603,(R (zp true [26,37,61] [] 0 0 (by decide)) u102 102),Z1603,Z1603⟩,⟨bk113.2.2.2.2.1.1,(zp false [9,30,57] [] 0 0 (by decide)),bk113.2.2.2.2.1.1,bk113.2.2.2.2.1.1⟩,(R (R (zp true [7,35] [32] 0 1 (by decide)) u72 72) u100 100)⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.1,(R (zp true [11,59] [32] 0 1 (by decide)) u124 124),bk65.1.1.2.1.1,bk65.1.1.2.1.1⟩,⟨Z1072,(zp true [11,28,62] [] 0 0 (by decide)),Z1072,Z1072⟩,⟨Z1627,(R (zp true [31,35,62] [] 0 0 (by decide)) u100 100),Z1627,Z1627⟩,⟨Z2991,(zp false [17,23,57] [] 0 0 (by decide)),Z2991,Z2991⟩⟩,⟨⟨bk65.2.2.1.1.2.2,(R (zp true [38,62] [32] 0 1 (by decide)) u103 103),bk65.2.2.1.1.2.2,bk65.2.2.1.1.2.2⟩,⟨Z1176,(zp true [14,26,61] [] 0 0 (by decide)),Z1176,Z1176⟩,⟨bk43.1.2.2.2.2.1,(R (zp false [29,33] [40] 1 0 (by decide)) u94 94),bk43.1.2.2.2.2.1,bk43.1.2.2.2.2.1⟩,⟨Z3235,(R (zp false [24,29,53] [] 0 0 (by decide)) u94 94),Z3235,Z3235⟩⟩,⟨⟨(R Z511 u78 78),(R (R (zp true [7,22,59] [] 0 0 (by decide)) u72 72) u124 124),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1325,(R (zp true [19,35,41] [] 0 0 (by decide)) u100 100),Z1325,Z1325⟩,⟨bk113.1.1.1.1.2.1,(zp false [3,57,63] [] 0 0 (by decide)),bk113.1.1.1.1.2.1,bk113.1.1.1.1.2.1⟩,(zb 20 2 (by decide))⟩,⟨⟨Z905,(R (zp true [11,14,37] [] 0 0 (by decide)) u102 102),Z905,Z905⟩,⟨Z1518,(R (zp true [22,31,37] [] 0 0 (by decide)) u102 102),Z1518,Z1518⟩,⟨bk113.2.1.2.2.2.2,(zp false [6,9,57] [] 0 0 (by decide)),bk113.2.1.2.2.2.2,bk113.2.1.2.2.2.2⟩,(zb 53 0 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.1,(zp true [14,62] [16] 0 0 (by decide)),bk1.1.2.1.1.2.1,bk1.1.2.1.1.2.1⟩,⟨Z1100,(R (zp true [11,38,41] [] 0 0 (by decide)) u103 103),Z1100,Z1100⟩,⟨Z1754,(R (R (zp true [35,37,41] [] 0 0 (by decide)) u100 100) u102 102),Z1754,Z1754⟩,⟨bk107.2.2.1.2.2.2,(zp false [17,53,57] [] 0 0 (by decide)),bk107.2.2.1.2.2.2,bk107.2.2.1.2.2.2⟩⟩,⟨⟨(R (R (R Z299 u72 72) u78 78) u102 102),(R (zp true [7,11,61] [] 0 0 (by decide)) u72 72),(R (R (R Z299 u72 72) u78 78) u102 102),(R (R (R Z299 u72 72) u78 78) u102 102)⟩,⟨Z1193,(R (zp true [14,37,41] [] 0 0 (by decide)) u102 102),Z1193,Z1193⟩,⟨(R (R u107 Z2241 107) u111 111),(zp false [3,5,23] [] 0 0 (by decide)),(R (R u107 Z2241 107) u111 111),(R (R u107 Z2241 107) u111 111)⟩,⟨(R u120 Z3292 120),(R (zp false [29,54,63] [] 0 0 (by decide)) u94 94),(R u120 Z3292 120),(R u120 Z3292 120)⟩⟩,⟨⟨(R u16 Z576 16),(R (R (zp true [7,26,37] [] 0 0 (by decide)) u72 72) u102 102),(R u16 Z576 16),(R u16 Z576 16)⟩,⟨(R Z1381 u28 28),(R (zp true [21,25,59] [] 0 0 (by decide)) u124 124),(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨bk49.1.2.2.2.2.2,(zp false [5,17,20] [] 0 0 (by decide)),bk49.1.2.2.2.2.2,bk49.1.2.2.2.2.2⟩,(zb 28 4 (by decide))⟩,⟨⟨Z941,(R (zp true [11,19,59] [] 0 0 (by decide)) u124 124),Z941,Z941⟩,⟨(R u14 Z1538 14),(zp true [25,28,62] [] 0 0 (by decide)),(R u14 Z1538 14),(R u14 Z1538 14)⟩,⟨Z2807,(R (zp false [6,24,29] [] 0 0 (by decide)) u94 94),Z2807,Z2807⟩,(m.conC 0 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.2,(zp true [25,31] [16] 1 0 (by decide)),bk65.2.1.2.1.2.2,bk65.2.1.2.1.2.2⟩,⟨Z1119,(R (zp true [14,19,59] [] 0 0 (by decide)) u124 124),Z1119,Z1119⟩,⟨(R Z1862 u40 40),(R (zp false [5,29] [40] 1 0 (by decide)) u94 94),(R Z1862 u40 40),(R Z1862 u40 40)⟩,⟨bk109.2.2.2.1.2.2,(zp false [18,57,63] [] 0 0 (by decide)),bk109.2.2.2.1.2.2,bk109.2.2.2.1.2.2⟩⟩,⟨⟨(R u16 Z355 16),(R (zp true [7,19,21] [] 0 0 (by decide)) u72 72),(R u16 Z355 16),(R u16 Z355 16)⟩,⟨Z1222,(R (zp true [19,21,59] [] 0 0 (by decide)) u124 124),Z1222,Z1222⟩,⟨bk45.1.2.1.2.1,(zp false [3,9,63] [] 0 0 (by decide)),bk45.1.2.1.2.1,bk45.1.2.1.2.1⟩,(m.conC 5 (by decide))⟩,⟨⟨(R u16 (R u14 Z682 14) 16),(R (R (zp true [7,31,38] [] 0 0 (by decide)) u72 72) u103 103),(R u16 (R u14 Z682 14) 16),(R u16 (R u14 Z682 14) 16)⟩,⟨(R u92 Z1441 92),(R (R (zp true [21,35,37] [] 0 0 (by decide)) u100 100) u102 102),(R u92 Z1441 92),(R u92 Z1441 92)⟩,⟨bk49.2.1.1.1.2.1,(zp false [5,20,33] [] 0 0 (by decide)),bk49.2.1.1.1.2.1,bk49.2.1.1.1.2.1⟩,(zb 37 1 (by decide))⟩,⟨⟨Z995,(zp true [11,22,28] [] 0 0 (by decide)),Z995,Z995⟩,⟨Z1586,(zp true [26,28,31] [] 0 0 (by decide)),Z1586,Z1586⟩,⟨(R u120 (R u104 Z2876 104) 120),(R (zp false [9,23,29] [] 0 0 (by decide)) u94 94),(R u120 (R u104 Z2876 104) 120),(R u120 (R u104 Z2876 104) 120)⟩,(R (zp true [7,11] [32] 0 0 (by decide)) u72 72)⟩⟩,⟨⟨⟨Z164,(R (zp true [31,35] [32] 0 1 (by decide)) u100 100),Z164,Z164⟩,⟨Z1149,(zp true [14,22,31] [] 0 0 (by decide)),Z1149,Z1149⟩,⟨(R u45 bk43.1.2.1.2.1.1 45),(zp false [17,23] [40] 1 0 (by decide)),(R u45 bk43.1.2.1.2.1.1 45),(R u45 bk43.1.2.1.2.1.1 45)⟩,⟨Z3182,(zp false [20,30,53] [] 0 0 (by decide)),Z3182,Z3182⟩⟩,⟨⟨(R u14 Z472 14),(R (zp true [7,21,31] [] 0 0 (by decide)) u72 72),(R u14 Z472 14),(R u14 Z472 14)⟩,⟨Z1281,(zp true [19,25,62] [] 0 0 (by decide)),Z1281,Z1281⟩,⟨bk45.2.1.2.1.2.1,(zp false [3,20,30] [] 0 0 (by decide)),bk45.2.1.2.1.2.1,bk45.2.1.2.1.2.1⟩,(zb 14 2 (by decide))⟩,⟨⟨(R u16 Z782 16),(R (R (zp true [7,38,61] [] 0 0 (by decide)) u72 72) u103 103),(R u16 Z782 16),(R u16 Z782 16)⟩,⟨Z1468,(R (zp true [21,59,62] [] 0 0 (by decide)) u124 124),Z1468,Z1468⟩,⟨Z2652,(R (zp false [5,29,54] [] 0 0 (by decide)) u94 94),Z2652,Z2652⟩,(zb 42 0 (by decide))⟩,⟨⟨Z1027,(R (zp true [11,25,59] [] 0 0 (by decide)) u124 124),Z1027,Z1027⟩,⟨Z1607,(R (zp true [28,31,35] [] 0 0 (by decide)) u100 100),Z1607,Z1607⟩,⟨Z2942,(zp false [9,57,63] [] 0 0 (by decide)),Z2942,Z2942⟩,(R (R (zp true [7,59] [32] 0 1 (by decide)) u72 72) u124 124)⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.2.2,(zp true [14,25] [16] 1 0 (by decide)),bk65.1.1.2.2.2.2,bk65.1.1.2.2.2.2⟩,⟨Z1083,(zp true [11,31,41] [] 0 0 (by decide)),Z1083,Z1083⟩,⟨(R Z1647 u28 28),(R (zp true [31,37,61] [] 0 0 (by decide)) u102 102),(R Z1647 u28 28),(R Z1647 u28 28)⟩,⟨(R Z2995 u124 124),(R (zp false [17,29,30] [] 0 0 (by decide)) u94 94),(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨bk65.2.1.2.2.2.2,(R (zp true [7,11,19] [] 0 0 (by decide)) u72 72),bk65.2.1.2.2.2.2,bk65.2.1.2.2.2.2⟩,⟨Z1180,(R (zp true [14,28,59] [] 0 0 (by decide)) u124 124),Z1180,Z1180⟩,⟨bk43.1.2.2.1.2.1,(R (zp false [29,57] [40] 1 0 (by decide)) u94 94),bk43.1.2.2.1.2.1,bk43.1.2.2.1.2.1⟩,⟨Z3241,(R (zp false [29,30,33] [] 0 0 (by decide)) u94 94),Z3241,Z3241⟩⟩,⟨⟨bk43.1.1.1.2.2.1,(R (zp true [7,25,28] [] 0 0 (by decide)) u72 72),bk43.1.1.1.2.2.1,bk43.1.1.1.2.2.1⟩,⟨(R Z1330 u28 28),(R (zp true [19,59,61] [] 0 0 (by decide)) u124 124),(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨bk113.1.1.2.1.1,(zp false [5,6,33] [] 0 0 (by decide)),bk113.1.1.2.1.1,bk113.1.1.2.1.1⟩,(zb 23 1 (by decide))⟩,⟨⟨Z921,(zp true [11,14,61] [] 0 0 (by decide)),Z921,Z921⟩,⟨Z1524,(zp true [22,31,61] [] 0 0 (by decide)),Z1524,Z1524⟩,⟨(R Z2756 u56 56),(zp false [6,17,30] [] 0 0 (by decide)),(R Z2756 u56 56),(R Z2756 u56 56)⟩,(zb 54 5 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.1,(zp true [19,31] [16] 1 0 (by decide)),bk65.1.2.1.2.1.1,bk65.1.2.1.2.1.1⟩,⟨Z1104,(R (zp true [11,41,59] [] 0 0 (by decide)) u124 124),Z1104,Z1104⟩,⟨(R (R Z1779 u100 100) u102 102),(R (zp true [37,41,61] [] 0 0 (by decide)) u102 102),(R (R Z1779 u100 100) u102 102),(R (R Z1779 u100 100) u102 102)⟩,⟨(R Z3047 u124 124),(zp false [18,23,30] [] 0 0 (by decide)),(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨Z310,(R (zp true [7,14,22] [] 0 0 (by decide)) u72 72),Z310,Z310⟩,⟨Z1198,(R (zp true [14,38,61] [] 0 0 (by decide)) u103 103),Z1198,Z1198⟩,⟨bk43.2.1.2.1.1,(zp false [3,5,53] [] 0 0 (by decide)),bk43.2.1.2.1.1,bk43.2.1.2.1.1⟩,⟨(R u120 Z3299 120),(zp false [33,57,63] [] 0 0 (by decide)),(R u120 Z3299 120),(R u120 Z3299 120)⟩⟩,⟨⟨(R u92 Z611 92),(R (zp true [7,26,61] [] 0 0 (by decide)) u72 72),(R u92 Z611 92),(R u92 Z611 92)⟩,⟨(R Z1385 u28 28),(zp true [21,26,61] [] 0 0 (by decide)),(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨bk113.1.2.2.1.2.1,(zp false [5,17,30] [] 0 0 (by decide)),bk113.1.2.2.1.2.1,bk113.1.2.2.1.2.1⟩,(zb 31 2 (by decide))⟩,⟨⟨Z969,(zp true [11,21,25] [] 0 0 (by decide)),Z969,Z969⟩,⟨Z1574,(zp true [25,31,41] [] 0 0 (by decide)),Z1574,Z1574⟩,⟨(R u120 Z2818 120),(R (zp false [6,29,54] [] 0 0 (by decide)) u94 94),(R u120 Z2818 120),(R u120 Z2818 120)⟩,(m.conC 7 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.1,(R (zp true [26,37] [32] 0 1 (by decide)) u102 102),bk65.2.1.1.2.1.1,bk65.2.1.1.2.1.1⟩,⟨Z1128,(zp true [14,21,28] [] 0 0 (by decide)),Z1128,Z1128⟩,⟨Z1949,(zp false [6,20] [40] 1 0 (by decide)),Z1949,Z1949⟩,⟨bk109.2.2.2.2.2.2,(zp false [20,23,53] [] 0 0 (by decide)),bk109.2.2.2.2.2.2,bk109.2.2.2.2.2.2⟩⟩,⟨⟨(R u16 Z361 16),(R (zp true [7,19,28] [] 0 0 (by decide)) u72 72),(R u16 Z361 16),(R u16 Z361 16)⟩,⟨Z1229,(zp true [19,22,28] [] 0 0 (by decide)),Z1229,Z1229⟩,⟨bk109.2.1.1.1.1,(zp false [3,17,30] [] 0 0 (by decide)),bk109.2.1.1.1.1,bk109.2.1.1.1.1⟩,(zb 3 4 (by decide))⟩,⟨⟨(R u14 Z696 14),(R (zp true [7,31,62] [] 0 0 (by decide)) u72 72),(R u14 Z696 14),(R u14 Z696 14)⟩,⟨(R u92 Z1447 92),(R (zp true [21,35,61] [] 0 0 (by decide)) u100 100),(R u92 Z1447 92),(R u92 Z1447 92)⟩,⟨bk113.2.1.2.1.1,(R (zp false [5,23,29] [] 0 0 (by decide)) u94 94),bk113.2.1.2.1.1,bk113.2.1.2.1.1⟩,(zb 37 5 (by decide))⟩,⟨⟨Z1002,(R (zp true [11,22,38] [] 0 0 (by decide)) u103 103),Z1002,Z1002⟩,⟨Z1590,(R (zp true [26,31,35] [] 0 0 (by decide)) u100 100),Z1590,Z1590⟩,⟨(R u120 (R u104 Z2883 104) 120),(R (zp false [9,24,29] [] 0 0 (by decide)) u94 94),(R u120 (R u104 Z2883 104) 120),(R u120 (R u104 Z2883 104) 120)⟩,(R (zp true [7,25] [16] 1 0 (by decide)) u72 72)⟩⟩,⟨⟨⟨(R (R Z189 u72 72) u100 100),(zp true [31,41] [32] 0 1 (by decide)),(R (R Z189 u72 72) u100 100),(R (R Z189 u72 72) u100 100)⟩,⟨Z1153,(zp true [14,22,62] [] 0 0 (by decide)),Z1153,Z1153⟩,⟨(R u109 bk107.1.2.1.2.1.2 109),(zp false [20,24] [40] 1 0 (by decide)),(R u109 bk107.1.2.1.2.1.2 109),(R u109 bk107.1.2.1.2.1.2 109)⟩,⟨Z3195,(R (zp false [23,29,33] [] 0 0 (by decide)) u94 94),Z3195,Z3195⟩⟩,⟨⟨Z483,(R (zp true [7,21,41] [] 0 0 (by decide)) u72 72),Z483,Z483⟩,⟨Z1302,(zp true [19,26,62] [] 0 0 (by decide)),Z1302,Z1302⟩,⟨(R u112 bk109.2.2.1.1.2 112),(zp false [3,23,63] [] 0 0 (by decide)),(R u112 bk109.2.2.1.1.2 112),(R u112 bk109.2.2.1.1.2 112)⟩,(zb 17 0 (by decide))⟩,⟨⟨(R u16 (R u14 Z791 14) 16),(R (zp true [7,41,62] [] 0 0 (by decide)) u72 72),(R u16 (R u14 Z791 14) 16),(R u16 (R u14 Z791 14) 16)⟩,⟨Z1490,(zp true [22,25,41] [] 0 0 (by decide)),Z1490,Z1490⟩,⟨bk49.2.2.1.1.2.2,(zp false [5,30,57] [] 0 0 (by decide)),bk49.2.2.1.1.2.2,bk49.2.2.1.1.2.2⟩,(zb 44 0 (by decide))⟩,⟨⟨Z1031,(R (zp true [11,26,37] [] 0 0 (by decide)) u102 102),Z1031,Z1031⟩,⟨Z1611,(R (zp true [28,31,59] [] 0 0 (by decide)) u124 124),Z1611,Z1611⟩,⟨Z2956,(zp false [17,18,51] [] 0 0 (by decide)),Z2956,Z2956⟩,(zp true [11,21] [16] 1 0 (by decide))⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (splice4 (n:=217) (p:=part0) (a:=tab0) (depth:=6) (init4 good) check0) part1 check1)
