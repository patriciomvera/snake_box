import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1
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
private def s29709 : Store4 := (node (node (node (node (node (node (lf 3589) (lf 210231) (lf 8174478674646052) (lf 3589)) (node (lf 31052353159) (lf 8953892301238288) (lf 31052353159) (lf 31052353159)) (node (lf 14112033289) (lf 17488066179124) (lf 14112033289) (lf 14112033289)) (node (lf 30722629) (lf 8313288797461516) (lf 30722629) (lf 30722629))) (node (node (lf 27017945737) (lf 209263) (lf 8386547249868838) (lf 27017945737)) (node (lf 8468059687) (lf 14589757511710) (lf 8468059687) (lf 8468059687)) (node (lf 6020685853350202382) (lf 34150087776) (lf 6020685853350202382) (lf 6020685853350202382)) (node (lf 121453) (lf 7331287467587596) (lf 121453) (lf 121453))) (node (node (lf 19499129481) (lf 32263430184) (lf 8597929704060976) (lf 19499129481)) (node (lf 8470687255) (lf 14183076237352) (lf 8470687255) (lf 8470687255)) (node (lf 6128138514200037396) (lf 14525086070822) (lf 6128138514200037396) (lf 6128138514200037396)) (node (lf 65922739) (lf 31177363476) (lf 65922739) (lf 65922739))) (node (node (lf 29173822089) (lf 16522790363232) (lf 29173822089) (lf 29173822089)) (node (lf 97855) (lf 66649132) (lf 97855) (lf 97855)) (node (lf 128733) (lf 7328125834763272) (lf 128733) (lf 128733)) (node (lf 6885977045520137278) (lf 23666909226) (lf 6885977045520137278) (lf 6885977045520137278)))) (node (node (node (lf 6836920372497540) (lf 206149) (lf 8175028430464036) (lf 6836920372497540)) (node (lf 7663276581) (lf 13764315338776) (lf 7663276581) (lf 7663276581)) (node (lf 8177095005538440) (lf 27429214266) (lf 8177095005538440) (lf 8177095005538440)) (node (lf 27577895) (lf 27954028556) (lf 27577895) (lf 27577895))) (node (node (lf 53288587) (lf 13420736819216) (lf 6486041923969066) (lf 53288587)) (node (lf 6589010449) (lf 41445406) (lf 6589010449) (lf 6589010449)) (node (lf 15192072783) (lf 15349712975884) (lf 15192072783) (lf 15192072783)) (node (lf 17074789935) (lf 22854259726) (lf 17074789935) (lf 17074789935))) (node (node (lf 13380115) (lf 26894700590) (lf 8317829383233586) (lf 13380115)) (node (lf 8668436978551958) (lf 62971944) (lf 8668436978551958) (lf 8668436978551958)) (node (lf 60951) (lf 15972895346736) (lf 60951) (lf 60951)) (node (lf 33354359) (lf 6274520420209684) (lf 33354359) (lf 33354359))) (node (node (lf 40708749) (lf 13763241594896) (lf 40708749) (lf 40708749)) (node (lf 66944671) (lf 17479744648238) (lf 66944671) (lf 66944671)) (node (lf 59095765) (lf 5851894024521736) (lf 59095765) (lf 59095765)) (node (lf 205711) (lf 31721576496) (lf 205711) (lf 205711)))) (node (node (node (lf 43330181) (lf 203089) (lf 8316590553594916) (lf 43330181)) (node (lf 31451858058) (lf 25004373016) (lf 31451858058) (lf 31451858058)) (node (lf 14651005453) (lf 8458432386473032) (lf 14651005453) (lf 14651005453)) (node (lf 16267907625) (lf 8596275604768780) (lf 16267907625) (lf 16267907625))) (node (node (lf 73231) (lf 26212326424) (lf 6909079025907754) (lf 73231)) (node (lf 32664022707) (lf 8952244912832542) (lf 32664022707) (lf 32664022707)) (node (lf 32401366733) (lf 55396388) (lf 32401366733) (lf 32401366733)) (node (lf 15195757137) (lf 8596275873204238) (lf 15195757137) (lf 15195757137))) (node (node (lf 55913107) (lf 99892) (lf 8387374836385852) (lf 55913107)) (node (lf 65368759) (lf 14043220831276) (lf 65368759) (lf 65368759)) (node (lf 8670640303869078) (lf 15349993995324) (lf 8670640303869078) (lf 8670640303869078)) (node (lf 31780469) (lf 8597238751192084) (lf 31780469) (lf 31780469))) (node (node (lf 10069198377858062) (lf 16512031153168) (lf 10069198377858062) (lf 10069198377858062)) (node (lf 101059) (lf 17074673999918) (lf 101059) (lf 101059)) (node (lf 15491736383696) (lf 6204150064894984) (lf 15491736383696) (lf 15491736383696)) (node (lf 208149) (lf 27966611516) (lf 208149) (lf 208149)))) (node (node (node (lf 6977933276680327) (lf 217441) (lf 6274935152992294) (lf 6977933276680327)) (node (lf 8200149517) (lf 8953343619162136) (lf 8200149517) (lf 8200149517)) (node (lf 31864494733) (lf 33339535436) (lf 31864494733) (lf 31864494733)) (node (lf 17074703682760) (lf 6486037897437196) (lf 17074703682760) (lf 17074703682760))) (node (node (lf 14177456430726) (lf 13770109259806) (lf 6486180168229936) (lf 14177456430726)) (node (lf 8202250789) (lf 27400366120) (lf 8202250789) (lf 8202250789)) (node (lf 32405562001) (lf 14523743364132) (lf 32405562001) (lf 32405562001)) (node (lf 32409232049) (lf 8175712672446478) (lf 32409232049) (lf 32409232049))) (node (node (lf 41758343) (lf 17480968371258) (lf 41758343) (lf 41758343)) (node (lf 33738290867) (lf 17069842143276) (lf 33738290867) (lf 33738290867)) (node (lf 59093705) (lf 6202088480577544) (lf 59093705) (lf 59093705)) (node (lf 17144231342264) (lf 25544391716) (lf 17144231342264) (lf 17144231342264))) (node (node (lf 91811) (lf 8739487532224528) (lf 91811) (lf 91811)) (node (lf 8036632260609156) (lf 52465716) (lf 8036632260609156) (lf 8036632260609156)) (node (lf 118435) (lf 8386543223336968) (lf 118435) (lf 118435)) (node (lf 207141) (lf 6203878945082404) (lf 207141) (lf 207141))))) (node (node (node (node (lf 75397) (lf 219447) (lf 6274934884556836) (lf 75397)) (node (lf 15829951136902) (lf 21246262296) (lf 15829951136902) (lf 15829951136902)) (node (lf 5912387943877872648) (lf 25012237366) (lf 5912387943877872648) (lf 5912387943877872648)) (node (lf 64344805) (lf 6484113752074252) (lf 64344805) (lf 64344805))) (node (node (lf 13764332424324) (lf 207221) (lf 8175715893671974) (lf 13764332424324)) (node (lf 14914706987) (lf 17475986544670) (lf 14914706987) (lf 14914706987)) (node (lf 7825252091006094) (lf 34156379256) (lf 7825252091006094) (lf 7825252091006094)) (node (lf 32408721101) (lf 8597924872222732) (lf 32408721101) (lf 32408721101))) (node (node (lf 28097979023) (lf 26221245484) (lf 8598479459878960) (lf 28097979023)) (node (lf 5588619561984091158) (lf 52465704) (lf 5588619561984091158) (lf 5588619561984091158)) (node (lf 29718055573) (lf 15972892725286) (lf 29718055573) (lf 29718055573)) (node (lf 6705586425683814452) (lf 5992633124538388) (lf 6705586425683814452) (lf 6705586425683814452))) (node (node (lf 7612489329617032) (lf 17487010528368) (lf 7612489329617032) (lf 7612489329617032)) (node (lf 8471207455) (lf 26670) (lf 8471207455) (lf 8471207455)) (node (lf 114331) (lf 19899885576) (lf 114331) (lf 114331)) (node (lf 17557085600958) (lf 25545964586) (lf 17557085600958) (lf 17557085600958)))) (node (node (node (lf 18092549) (lf 213321) (lf 6697697108586532) (lf 18092549)) (node (lf 14107824677) (lf 39868440) (lf 14107824677) (lf 14107824677)) (node (lf 20748875) (lf 30113579066) (lf 20748875) (lf 20748875)) (node (lf 61198023) (lf 32785885196) (lf 61198023) (lf 61198023))) (node (node (lf 72205) (lf 26210232336) (lf 8174891796815914) (lf 72205)) (node (lf 15179471401) (lf 7049677465744414) (lf 15179471401) (lf 15179471401)) (node (lf 15187876425) (lf 58530830) (lf 15187876425) (lf 15187876425)) (node (lf 32409245391) (lf 25270188046) (lf 32409245391) (lf 32409245391))) (node (node (lf 47000211) (lf 32263430190) (lf 8316455798995000) (lf 47000211)) (node (lf 7664855577) (lf 66649128) (lf 7664855577) (lf 7664855577)) (node (lf 111303) (lf 15349186064434) (lf 111303) (lf 111303)) (node (lf 31247927) (lf 8315214016566292) (lf 31247927) (lf 31247927))) (node (node (lf 58010253) (lf 37769232) (lf 58010253) (lf 58010253)) (node (lf 34275683999) (lf 15420568410158) (lf 34275683999) (lf 34275683999)) (node (lf 113365) (lf 6485212726839304) (lf 113365) (lf 113365)) (node (lf 206089) (lf 25279625266) (lf 206089) (lf 206089)))) (node (node (node (lf 3936775) (lf 221525) (lf 8317827504185380) (lf 3936775)) (node (lf 8200149547) (lf 8950594840072216) (lf 8200149547) (lf 8200149547)) (node (lf 5984022775292528652) (lf 30117249096) (lf 5984022775292528652) (lf 5984022775292528652)) (node (lf 6489412817325690920) (lf 8174200575511564) (lf 6489412817325690920) (lf 6489412817325690920))) (node (node (lf 10615537167) (lf 13770107686936) (lf 8386822664648746) (lf 10615537167)) (node (lf 16655124874386) (lf 33317476392) (lf 16655124874386) (lf 16655124874386)) (node (lf 32405562063) (lf 58545194) (lf 32405562063) (lf 32405562063)) (node (lf 29678185) (lf 6696732083115022) (lf 29678185) (lf 29678185))) (node (node (lf 55913093) (lf 14044993460278) (lf 8599305704218684) (lf 55913093)) (node (lf 95803) (lf 17066889341996) (lf 95803) (lf 95803)) (node (lf 31765077) (lf 15971287879740) (lf 31765077) (lf 31765077)) (node (lf 16271069753) (lf 8597651068055572) (lf 16271069753) (lf 16271069753))) (node (node (lf 15277104901262) (lf 13763241601040) (lf 15277104901262) (lf 15277104901262)) (node (lf 11428729413) (lf 17488066179118) (lf 11428729413) (lf 11428729413)) (node (lf 30257295568) (lf 7330049980126216) (lf 30257295568) (lf 30257295568)) (node (lf 217369) (lf 32798468156) (lf 217369) (lf 217369)))) (node (node (node (lf 9804456457) (lf 202083) (lf 7330466323521574) (lf 9804456457)) (node (lf 14645746213) (lf 21218480158) (lf 14645746213) (lf 14645746213)) (node (lf 8318658068976836) (lf 8459670142369870) (lf 8318658068976836) (lf 8318658068976836)) (node (lf 28628523) (lf 8315625259687948) (lf 28628523) (lf 28628523))) (node (node (lf 6581132813) (lf 42810398) (lf 8597242509288496) (lf 6581132813)) (node (lf 15718443557) (lf 32241641512) (lf 15718443557) (lf 15718443557)) (node (lf 8459670569717904) (lf 14525085546532) (lf 8459670569717904) (lf 8459670569717904)) (node (lf 32407659185) (lf 8387368662370318) (lf 32407659185) (lf 32407659185))) (node (node (lf 78361) (lf 16519569137736) (lf 78361) (lf 78361)) (node (lf 33738815155) (lf 17070110579756) (lf 33738815155) (lf 33738815155)) (node (lf 56988313) (lf 8313150821636104) (lf 56988313) (lf 56988313)) (node (lf 128635) (lf 31718430756) (lf 128635) (lf 128635))) (node (node (lf 5263726381305709572) (lf 7895337473710096) (lf 5263726381305709572) (lf 5263726381305709572)) (node (lf 27037191) (lf 17482160576564) (lf 27037191) (lf 27037191)) (node (lf 124611) (lf 8175711867140104) (lf 124611) (lf 124611)) (node (lf 202023) (lf 6696460157996068) (lf 202023) (lf 202023))))) (node (node (node (node (lf 75399) (lf 212283) (lf 7330466055086116) (lf 75399)) (node (lf 5513169417) (lf 12802238992408) (lf 5513169417) (lf 5513169417)) (node (lf 31327621829) (lf 8952248134058038) (lf 31327621829) (lf 31327621829)) (node (lf 62245573) (lf 22316862476) (lf 62245573) (lf 62245573))) (node (node (lf 11278859) (lf 215971) (lf 7331428396203046) (lf 11278859)) (node (lf 14910508559) (lf 14039999601694) (lf 14910508559) (lf 14910508559)) (node (lf 107089) (lf 14525078206472) (lf 107089) (lf 107089)) (node (lf 16524545476812) (lf 8317824282959884) (lf 16524545476812) (lf 16524545476812))) (node (node (lf 28097979017) (lf 99884) (lf 8601228238968880) (lf 28097979017)) (node (lf 33200369331) (lf 54041640) (lf 33200369331) (lf 33200369331)) (node (lf 8600134121530516) (lf 15352405205034) (lf 8600134121530516) (lf 8600134121530516)) (node (lf 17075377129684) (lf 6625951826855956) (lf 17075377129684) (lf 17075377129684))) (node (node (lf 81563) (lf 7469551592681488) (lf 81563) (lf 81563)) (node (lf 17062194735) (lf 47737902) (lf 17062194735) (lf 17062194735)) (node (lf 128715) (lf 23657996296) (lf 128715) (lf 128715)) (node (lf 33354353) (lf 31720003626) (lf 33354353) (lf 33354353)))) (node (node (node (lf 18106885) (lf 212301) (lf 8597653215539236) (lf 18106885)) (node (lf 14105727497) (lf 13764315342872) (lf 14105727497) (lf 14105727497)) (node (lf 61710027) (lf 33334816826) (lf 61710027) (lf 61710027)) (node (lf 64868007) (lf 6274107029604364) (lf 64868007) (lf 64868007))) (node (node (lf 38083211) (lf 15419373043728) (lf 6626916852327466) (lf 38083211)) (node (lf 63267473) (lf 26885001246) (lf 63267473) (lf 63267473)) (node (lf 15187876369) (lf 15349713500174) (lf 15187876369) (lf 15187876369)) (node (lf 17487022118118) (lf 31981100046) (lf 17487022118118) (lf 17487022118118))) (node (node (lf 76309) (lf 26886311988) (lf 8601229312710712) (lf 76309)) (node (lf 16255315481) (lf 24441808940) (lf 16255315481) (lf 16255315481)) (node (lf 126675) (lf 16795918985266) (lf 126675) (lf 126675)) (node (lf 65400503) (lf 6626776460582932) (lf 65400503) (lf 65400503))) (node (node (lf 29568346252) (lf 12801165252624) (lf 29568346252) (lf 29568346252)) (node (lf 50164401) (lf 17070110579758) (lf 50164401) (lf 50164401)) (node (lf 65119) (lf 8596275067897864) (lf 65119) (lf 65119)) (node (lf 211217) (lf 32795846706) (lf 211217) (lf 211217)))) (node (node (node (lf 39654023) (lf 217431) (lf 8390120394250276) (lf 39654023)) (node (lf 6051088909) (lf 8740313239693336) (lf 6051088909) (lf 6051088909)) (node (lf 28105348749) (lf 8953899817431112) (lf 28105348749) (lf 28105348749)) (node (lf 33481412297) (lf 6626363069977612) (lf 33481412297) (lf 33481412297))) (node (node (lf 27821153927) (lf 51195928) (lf 8316591358901290) (lf 27821153927)) (node (lf 7664330261) (lf 26862443560) (lf 7664330261) (lf 7664330261)) (node (lf 32401365705) (lf 58554428) (lf 32401365705) (lf 32401365705)) (node (lf 29676081) (lf 8597100506931214) (lf 29676081) (lf 29676081))) (node (node (lf 14433815) (lf 17480967322678) (lf 8390123615475772) (lf 14433815)) (node (lf 5658706694147429402) (lf 15418152481836) (lf 5658706694147429402) (lf 5658706694147429402)) (node (lf 25473561) (lf 16383604743228) (lf 25473561) (lf 25473561)) (node (lf 33485089513) (lf 8317825356701716) (lf 33485089513) (lf 33485089513))) (node (node (lf 7824008685366414) (lf 16512031156240) (lf 7824008685366414) (lf 7824008685366414)) (node (lf 28642218693) (lf 47737908) (lf 28642218693) (lf 28642218693)) (node (lf 118501) (lf 7330462296989704) (lf 118501) (lf 118501)) (node (lf 213279) (lf 31726819396) (lf 213279) (lf 213279)))) (node (node (node (lf 4758337232222555140) (lf 207209) (lf 6697285060158502) (lf 4758337232222555140)) (node (lf 8468586027) (lf 14177439076382) (lf 8468586027) (lf 8468586027)) (node (lf 8318657665534092) (lf 8953900622737486) (lf 8318657665534092) (lf 8318657665534092)) (node (lf 62248651) (lf 8315762698642444) (lf 62248651) (lf 62248651))) (node (node (lf 10884489743) (lf 51141672) (lf 8316179847344176) (lf 10884489743)) (node (lf 15719492117) (lf 12806265531432) (lf 15719492117) (lf 15719492117)) (node (lf 42515) (lf 15352403632164) (lf 42515) (lf 42515)) (node (lf 16593398636720) (lf 22318959636) (lf 16593398636720) (lf 16593398636720))) (node (node (lf 9857679021583380) (lf 14183643782220) (lf 9857679021583380) (lf 9857679021583380)) (node (lf 6697975103968410) (lf 17070915889196) (lf 6697975103968410) (lf 6697975103968410)) (node (lf 48667) (lf 5850382196022280) (lf 48667) (lf 48667)) (node (lf 66975467) (lf 23665860646) (lf 66975467) (lf 66975467))) (node (node (lf 30644978820) (lf 8458424870280208) (lf 30644978820) (lf 30644978820)) (node (lf 52792967) (lf 55617588) (lf 52792967) (lf 52792967)) (node (lf 117349) (lf 7331836686534664) (lf 117349) (lf 117349)) (node (lf 203051) (lf 8385310030842916) (lf 203051) (lf 203051))))) (node (node (node (node (lf 83595) (lf 198981) (lf 8597103459721252) (lf 83595)) (node (lf 14105727527) (lf 17475181236248) (lf 14105727527) (lf 14105727527)) (node (lf 31327621769) (lf 34139077686) (lf 31327621769) (lf 31327621769)) (node (lf 60132005) (lf 24732790796) (lf 60132005) (lf 60132005))) (node (node (lf 44898955) (lf 210303) (lf 8388196517322790) (lf 44898955)) (node (lf 90673) (lf 17475986545694) (lf 90673) (lf 90673)) (node (lf 10892384785) (lf 15346491738124) (lf 10892384785) (lf 10892384785)) (node (lf 122479) (lf 8601223407130636) (lf 122479) (lf 122479))) (node (node (lf 14317311564940) (lf 24470383662) (lf 8316180115779634) (lf 14317311564940)) (node (lf 6697699689188502) (lf 17072526508072) (lf 6697699689188502) (lf 6697699689188502)) (node (lf 45639) (lf 15348380230704) (lf 45639) (lf 45639)) (node (lf 32946899156) (lf 8596276678510612) (lf 32946899156) (lf 32946899156))) (node (node (lf 41760403) (lf 7047751441333264) (lf 41760403) (lf 41760403)) (node (lf 50165407) (lf 14181197181998) (lf 50165407) (lf 50165407)) (node (lf 113245) (lf 27952979976) (lf 113245) (lf 113245)) (node (lf 197891) (lf 25279100976) (lf 197891) (lf 197891)))) (node (node (node (lf 51712645) (lf 213327) (lf 8175715625236516) (lf 51712645)) (node (lf 14376786475) (lf 39872536) (lf 14376786475) (lf 14376786475)) (node (lf 105037) (lf 7895344989902920) (lf 105037) (lf 105037)) (node (lf 16267923017) (lf 7329638200133644) (lf 16267923017) (lf 16267923017))) (node (node (lf 27552717445) (lf 17480957361168) (lf 6627329169190954) (lf 27552717445)) (node (lf 5514450355327091730) (lf 8739901728136222) (lf 5514450355327091730) (lf 5514450355327091730)) (node (lf 15192072721) (lf 14521860114452) (lf 15192072721) (lf 15192072721)) (node (lf 17486886587598) (lf 6203738553337870) (lf 17486886587598) (lf 17486886587598))) (node (node (lf 4974933052512019460) (lf 30115938356) (lf 8386962519522364) (lf 4974933052512019460)) (node (lf 16255308313) (lf 33317480492) (lf 16255308313) (lf 16255308313)) (node (lf 114327) (lf 16247775352888) (lf 114327) (lf 114327)) (node (lf 66973367) (lf 6486176410133524) (lf 66973367) (lf 66973367))) (node (node (lf 29577259148) (lf 17474107496464) (lf 29577259148) (lf 29577259148)) (node (lf 49901744) (lf 16522768597038) (lf 49901744) (lf 49901744)) (node (lf 130783) (lf 6626087655197704) (lf 130783) (lf 130783)) (node (lf 210195) (lf 31186800696) (lf 210195) (lf 210195)))) (node (node (node (lf 43851399) (lf 207763) (lf 6485629070234662) (lf 43851399)) (node (lf 14641550861) (lf 30104666136) (lf 14641550861) (lf 14641550861)) (node (lf 31864494789) (lf 27702369356) (lf 31864494789) (lf 31864494789)) (node (lf 8742248285587656) (lf 8315212942824460) (lf 8742248285587656) (lf 8742248285587656))) (node (node (lf 10877042234502) (lf 26213902366) (lf 8599303288299562) (lf 10877042234502)) (node (lf 15719492147) (lf 33317477416) (lf 15719492147) (lf 15719492147)) (node (lf 32401365649) (lf 14522669618212) (lf 32401365649) (lf 32401365649)) (node (lf 32409246417) (lf 8316175283941390) (lf 32409246417) (lf 32409246417))) (node (node (lf 40185479) (lf 15419384053818) (lf 8319482677219408) (lf 40185479)) (node (lf 25685227179) (lf 14183076237356) (lf 25685227179) (lf 25685227179)) (node (lf 59093717) (lf 18826139656) (lf 59093717) (lf 59093717)) (node (lf 33484550841) (lf 23665336356) (lf 33484550841) (lf 33484550841))) (node (node (lf 26147) (lf 25002275856) (lf 26147) (lf 26147)) (node (lf 30789700229) (lf 14045636759604) (lf 30789700229) (lf 30789700229)) (node (lf 117411) (lf 8597237140579336) (lf 117411) (lf 117411)) (node (lf 220447) (lf 32810002536) (lf 220447) (lf 220447)))) (node (node (node (lf 20573393543) (lf 197999) (lf 6697697377021990) (lf 20573393543)) (node (lf 6589009423) (lf 12528165345310) (lf 6589009423) (lf 6589009423)) (node (lf 6020685853485732934) (lf 8953901428043860) (lf 6020685853485732934) (lf 6020685853485732934)) (node (lf 62772907) (lf 8316175015505932) (lf 62772907) (lf 62772907))) (node (node (lf 10884489737) (lf 25007256616) (lf 7331292299425840) (lf 10884489737)) (node (lf 93751) (lf 13768878748712) (lf 93751) (lf 93751)) (node (lf 108179) (lf 16795915315236) (lf 108179) (lf 108179)) (node (lf 6669628066400871474) (lf 24734887956) (lf 6669628066400871474) (lf 6669628066400871474))) (node (node (lf 20574972553) (lf 15420862808142) (lf 20574972553) (lf 20574972553)) (node (lf 8809037429298330) (lf 17074673999916) (lf 8809037429298330) (lf 8809037429298330)) (node (lf 6237280849675981850) (lf 6483700898339848) (lf 6237280849675981850) (lf 6237280849675981850)) (node (lf 17488499299514) (lf 25544916006) (lf 17488499299514) (lf 17488499299514))) (node (node (lf 13838863879) (lf 8459661820870672) (lf 13838863879) (lf 13838863879)) (node (lf 8106588688450694) (lf 17484844941364) (lf 8106588688450694) (lf 8106588688450694)) (node (lf 27576869) (lf 5780013988191244) (lf 27576869) (lf 27576869)) (node (lf 197939) (lf 6485628801799204) (lf 197939) (lf 197939)))))) (node (node (node (node (node (lf 4650039322884967428) (lf 213303) (lf 8315216164049956) (lf 4650039322884967428)) (node (lf 24471487622) (lf 34129116176) (lf 24471487622) (lf 24471487622)) (node (lf 14114132489) (lf 66649140) (lf 14114132489) (lf 14114132489)) (node (lf 30722597) (lf 5780426305054732) (lf 30722597) (lf 30722597))) (node (node (lf 10464723799172) (lf 218023) (lf 6697972254930982) (lf 10464723799172)) (node (lf 6319525391) (lf 16513910200350) (lf 6319525391) (lf 6319525391)) (node (lf 32132931215) (lf 33348972656) (lf 32132931215) (lf 32132931215)) (node (lf 15195216429) (lf 8175712404011020) (lf 15195216429) (lf 15195216429))) (node (node (lf 23794622093) (lf 83496) (lf 8316592164207664) (lf 23794622093)) (node (lf 8470160935) (lf 14595394670632) (lf 8470160935) (lf 8470160935)) (node (lf 6128983214411523092) (lf 15349719791654) (lf 6128983214411523092) (lf 6128983214411523092)) (node (lf 8813030826419378) (lf 31714236436) (lf 8813030826419378) (lf 8813030826419378))) (node (node (lf 12664958429320) (lf 17072546181216) (lf 12664958429320) (lf 12664958429320)) (node (lf 8471211567) (lf 24441808942) (lf 8471211567) (lf 8471211567)) (node (lf 113307) (lf 8172550771186696) (lf 113307) (lf 113307)) (node (lf 34291445487) (lf 23935345706) (lf 34291445487) (lf 34291445487)))) (node (node (node (lf 68101) (lf 209221) (lf 8315765919867940) (lf 68101)) (node (lf 6587435529) (lf 14176633772056) (lf 6587435529) (lf 6587435529)) (node (lf 8177644761352328) (lf 27697650746) (lf 8177644761352328) (lf 8177644761352328)) (node (lf 29150759) (lf 31175266316) (lf 29150759) (lf 29150759))) (node (node (lf 44906123) (lf 13421542128656) (lf 6626779413372970) (lf 44906123)) (node (lf 15179472425) (lf 6556821374921758) (lf 15179472425) (lf 15179472425)) (node (lf 13040393745) (lf 14525347691532) (lf 13040393745) (lf 13040393745)) (node (lf 6597710796861000750) (lf 23659569166) (lf 6597710796861000750) (lf 6597710796861000750))) (node (node (lf 4938833749578622995) (lf 27431573550) (lf 8600953629495346) (lf 4938833749578622995)) (node (lf 8668436843023510) (lf 17486992433192) (lf 8668436843023510) (lf 8668436843023510)) (node (lf 6165082517612825622) (lf 16246162642992) (lf 6165082517612825622) (lf 6165082517612825622)) (node (lf 31780407) (lf 6485626654315540) (lf 31780407) (lf 31780407))) (node (node (lf 49624725) (lf 14175560028176) (lf 49624725) (lf 49624725)) (node (lf 25684700831) (lf 14045636759598) (lf 25684700831) (lf 25684700831)) (node (lf 59095757) (lf 5992631513925640) (lf 59095757) (lf 59095757)) (node (lf 207763) (lf 31990012976) (lf 207763) (lf 207763)))) (node (node (node (lf 51718789) (lf 211285) (lf 8386959298296868) (lf 51718789)) (node (lf 16105366963338) (lf 7472851201331224) (lf 16105366963338) (lf 16105366963338)) (node (lf 14654151237) (lf 27701320776) (lf 14654151237) (lf 14654151237)) (node (lf 6489413298765219912) (lf 6203875723856908) (lf 6489413298765219912) (lf 6489413298765219912))) (node (node (lf 6316368399) (lf 26212329496) (lf 7331291494119466) (lf 6316368399)) (node (lf 12806297306258) (lf 32253730846) (lf 12806297306258) (lf 12806297306258)) (node (lf 28105874065) (lf 43040292) (lf 28105874065) (lf 28105874065)) (node (lf 29679209) (lf 6626088460504078) (lf 29679209) (lf 29679209))) (node (node (lf 40184453) (lf 12806293058614) (lf 8177093236006972) (lf 40184453)) (node (lf 33468804761) (lf 14180660309036) (lf 33468804761) (lf 33468804761)) (node (lf 111193) (lf 14526165583932) (lf 111193) (lf 111193)) (node (lf 31780457) (lf 6627326216400916) (lf 31780457) (lf 31780457))) (node (node (lf 10069198377856014) (lf 17061789064208) (lf 10069198377856014) (lf 10069198377856014)) (node (lf 102083) (lf 62971950) (lf 102083) (lf 102083)) (node (lf 15491736383696) (lf 6485625043702792) (lf 15491736383696) (lf 15491736383696)) (node (lf 211225) (lf 31187849276) (lf 211225) (lf 211225)))) (node (node (node (lf 70153) (lf 220075) (lf 6486041387098150) (lf 70153)) (node (lf 14645748269) (lf 33325903896) (lf 14645748269) (lf 14645748269)) (node (lf 31867640517) (lf 8953900354302028) (lf 31867640517) (lf 31867640517)) (node (lf 17074703681736) (lf 6626775386841100) (lf 17074703681736) (lf 17074703681736))) (node (node (lf 14177456166022) (lf 14044987168798) (lf 6626917657633840) (lf 14177456166022)) (node (lf 8202250773) (lf 27669325864) (lf 8202250773) (lf 8202250773)) (node (lf 8459670569720008) (lf 15348377084964) (lf 8459670569720008) (lf 8459670569720008)) (node (lf 32408720081) (lf 8316450161850382) (lf 32408720081) (lf 32408720081))) (node (node (lf 48053911) (lf 14045667956808) (lf 48053911) (lf 48053911)) (node (lf 25416259227) (lf 53516332) (lf 25416259227) (lf 25416259227)) (node (lf 65389273) (lf 6624300948789256) (lf 65389273) (lf 65389273)) (node (lf 8777846451450040) (lf 26349701156) (lf 8777846451450040) (lf 8777846451450040))) (node (node (lf 84517) (lf 26881331216) (lf 84517) (lf 84517)) (node (lf 8036632797480068) (lf 14183613110324) (lf 8036632797480068) (lf 8036632797480068)) (node (lf 124651) (lf 6697968228399112) (lf 124651) (lf 124651)) (node (lf 208165) (lf 6274247689784356) (lf 208165) (lf 208165))))) (node (node (node (node (lf 83589) (lf 220471) (lf 6486041118662692) (lf 83589)) (node (lf 15829951136902) (lf 20413173784) (lf 15829951136902) (lf 15829951136902)) (node (lf 5912387943877871624) (lf 8949636793922614) (lf 5912387943877871624) (lf 5912387943877871624)) (node (lf 61196997) (lf 8313701114325004) (lf 61196997) (lf 61196997))) (node (node (lf 13764334260870) (lf 209269) (lf 8316453383075878) (lf 13764334260870)) (node (lf 14910510607) (lf 21220056094) (lf 14910510607) (lf 14910510607)) (node (lf 8389164252632206) (lf 15346490689544) (lf 8389164252632206) (lf 8389164252632206)) (node (lf 32408718029) (lf 8316587332369420) (lf 32408718029) (lf 32408718029))) (node (node (lf 23794621065) (lf 27700010028) (lf 8599304093605936) (lf 23794621065)) (node (lf 5588619561984085014) (lf 17481623703592) (lf 5588619561984085014) (lf 5588619561984085014)) (node (lf 32939281045) (lf 15348110221354) (lf 32939281045) (lf 32939281045)) (node (lf 13096641922902068) (lf 6203739358644244) (lf 13096641922902068) (lf 13096641922902068))) (node (node (lf 14868143221896) (lf 65111672) (lf 14868143221896) (lf 14868143221896)) (node (lf 17062196783) (lf 34124359726) (lf 17062196783) (lf 17062196783)) (node (lf 108235) (lf 7328538151626760) (lf 108235) (lf 108235)) (node (lf 17557083503806) (lf 26351274026) (lf 17557083503806) (lf 17557083503806)))) (node (node (node (lf 9705989) (lf 214345) (lf 7331015810904100) (lf 9705989)) (node (lf 14103628297) (lf 17475181238296) (lf 14103628297) (lf 14103628297)) (node (lf 54368971) (lf 8952248670928954) (lf 54368971) (lf 54368971)) (node (lf 61197991) (lf 5851894561392652) (lf 61197991) (lf 61197991))) (node (node (lf 10346570253) (lf 13424763366416) (lf 8315629286219818) (lf 10346570253)) (node (lf 15179471377) (lf 7894102402167838) (lf 15179471377) (lf 15179471377)) (node (lf 10891858449) (lf 14521858541582) (lf 10891858449) (lf 10891858449)) (node (lf 34288819943) (lf 25538624526) (lf 34288819943) (lf 34288819943))) (node (node (lf 47001235) (lf 83502) (lf 8386824543696952) (lf 47001235)) (node (lf 16255315509) (lf 27669322796) (lf 16255315509) (lf 16255315509)) (node (lf 126681) (lf 14525357653042) (lf 126681) (lf 126681)) (node (lf 65400563) (lf 8596688995374100) (lf 65400563) (lf 65400563))) (node (node (lf 58030741) (lf 17474107494416) (lf 58030741) (lf 58030741)) (node (lf 17480431529118) (lf 17069842143278) (lf 17480431529118) (lf 17480431529118)) (node (lf 113357) (lf 6625950216243208) (lf 113357) (lf 113357)) (node (lf 208137) (lf 25548061746) (lf 208137) (lf 208137)))) (node (node (node (lf 10228231) (lf 210263) (lf 8599302482993188) (lf 10228231)) (node (lf 6588487181) (lf 7473126079240216) (lf 6588487181) (lf 6588487181)) (node (lf 5984585725245949964) (lf 8742243827507272) (lf 5984585725245949964) (lf 5984585725245949964)) (node (lf 6489413298765205544) (lf 6204150601765900) (lf 6489413298765205544) (lf 6489413298765205544))) (node (node (lf 21378702987) (lf 14044985595928) (lf 8597928898754602) (lf 21378702987)) (node (lf 8527424342803602) (lf 22568) (lf 8527424342803602) (lf 8527424342803602)) (node (lf 30253883025) (lf 55402544) (lf 30253883025) (lf 30253883025)) (node (lf 15195230801) (lf 8315213211259918) (lf 15195230801) (lf 15195230801))) (node (node (lf 14588969297028) (lf 15419383005238) (lf 8319479992864828) (lf 14588969297028)) (node (lf 8202774059) (lf 47737900) (lf 8202774059) (lf 8202774059)) (node (lf 23374361) (lf 15972898492476) (lf 23374361) (lf 23374361)) (node (lf 31773241) (lf 6697969839011860) (lf 31773241) (lf 31773241))) (node (node (lf 15281266963606) (lf 14038120556560) (lf 15281266963606) (lf 15281266963606)) (node (lf 5840188786643076100) (lf 66649134) (lf 5840188786643076100) (lf 5840188786643076100)) (node (lf 52837) (lf 8315212405953544) (lf 52837) (lf 52837)) (node (lf 218393) (lf 31725246526) (lf 218393) (lf 218393)))) (node (node (node (lf 9808650761) (lf 207203) (lf 8174891259944998) (lf 9808650761)) (node (lf 14641547789) (lf 21220053022) (lf 14641547789) (lf 14641547789)) (node (lf 7754883078391948) (lf 8742244632813646) (lf 7754883078391948) (lf 7754883078391948)) (node (lf 29152811) (lf 8597100238495756) (lf 29152811) (lf 29152811))) (node (node (lf 10876100109) (lf 51199006) (lf 6627329974497328) (lf 10876100109)) (node (lf 15718443541) (lf 33317480488) (lf 15718443541) (lf 15718443541)) (node (lf 8459670569193616) (lf 15349719267364) (lf 8459670569193616) (lf 8459670569193616)) (node (lf 16593399697616) (lf 8177087061991438) (lf 16593399697616) (lf 16593399697616))) (node (node (lf 7656974857) (lf 17069324955720) (lf 7656974857) (lf 7656974857)) (node (lf 25684694683) (lf 54041644) (lf 25684694683) (lf 25684694683)) (node (lf 65385113) (lf 5217063493704712) (lf 65385113) (lf 65385113)) (node (lf 33355379) (lf 31986867236) (lf 33355379) (lf 33355379))) (node (node (lf 43336836) (lf 8458287431325712) (lf 43336836) (lf 43336836)) (node (lf 5876288089845695494) (lf 15420836846644) (lf 5876288089845695494) (lf 5876288089845695494)) (node (lf 124579) (lf 8316449356544008) (lf 124579) (lf 124579)) (node (lf 208167) (lf 7329778860313636) (lf 208167) (lf 208167))))) (node (node (node (node (lf 83591) (lf 219451) (lf 8174890991509540) (lf 83591)) (node (lf 14103629349) (lf 14588952203288) (lf 14103629349) (lf 14103629349)) (node (lf 28104297097) (lf 32260022326) (lf 28104297097) (lf 28104297097)) (node (lf 62245541) (lf 22853735436) (lf 62245541) (lf 62245541))) (node (node (lf 11279883) (lf 199555) (lf 8386959566732326) (lf 11279883)) (node (lf 14914706959) (lf 15414394379294) (lf 14914706959) (lf 14914706959)) (node (lf 10892384841) (lf 15349711927304) (lf 10892384841) (lf 10892384841)) (node (lf 32274502860) (lf 8319473550413836) (lf 32274502860) (lf 32274502860))) (node (node (lf 12114126772360) (lf 34142485548) (lf 6627330242932786) (lf 12114126772360)) (node (lf 25684176551) (lf 17070915889192) (lf 25684176551) (lf 25684176551)) (node (lf 8599858840176788) (lf 16246161070122) (lf 8599858840176788) (lf 8599858840176788)) (node (lf 33350345956) (lf 6696320571557908) (lf 33350345956) (lf 33350345956))) (node (node (lf 79507) (lf 8736188997316624) (lf 79507) (lf 79507)) (node (lf 17062194719) (lf 17479207775278) (lf 17062194719) (lf 17062194719)) (node (lf 104091) (lf 24731742216) (lf 104091) (lf 104091)) (node (lf 33354337) (lf 31988440106) (lf 33354337) (lf 33354337)))) (node (node (node (lf 37032581) (lf 215373) (lf 6697971986495524) (lf 37032581)) (node (lf 14107824649) (lf 14039194298392) (lf 14107824649) (lf 14107824649)) (node (lf 54367883) (lf 34140126266) (lf 54367883) (lf 54367883)) (node (lf 60657319) (lf 6485213263710220) (lf 60657319) (lf 60657319))) (node (node (lf 27552717451) (lf 16518884679696) (lf 6697285597029418) (lf 27552717451)) (node (lf 63005328) (lf 7262020650440734) (lf 63005328) (lf 63005328)) (node (lf 15192072777) (lf 15349981936654) (lf 15192072777) (lf 15192072777)) (node (lf 16524813913294) (lf 32786409486) (lf 16524813913294) (lf 16524813913294))) (node (node (lf 11415071251) (lf 26894700596) (lf 6909218880781372) (lf 11415071251)) (node (lf 7664325145) (lf 24979728428) (lf 7664325145) (lf 7664325145)) (node (lf 108183) (lf 16797529598002) (lf 108183) (lf 108183)) (node (lf 66973427) (lf 7330463907602452) (lf 66973427) (lf 66973427))) (node (node (lf 29577262228) (lf 14175560030224) (lf 29577262228) (lf 29577262228)) (node (lf 49640113) (lf 54041646) (lf 49640113) (lf 49640113)) (node (lf 48671) (lf 5992768952880136) (lf 48671) (lf 48671)) (node (lf 215313) (lf 25281198136) (lf 215313) (lf 215313)))) (node (node (node (lf 43848327) (lf 218455) (lf 8601226628356132) (lf 43848327)) (node (lf 14641550885) (lf 28494047256) (lf 14641550885) (lf 14641550885)) (node (lf 31863445189) (lf 34143796296) (lf 31863445189) (lf 31863445189)) (node (lf 33483510501) (lf 6696731814679564) (lf 33483510501) (lf 33483510501))) (node (node (lf 27824824975) (lf 26213896222) (lf 8598066337709098) (lf 27824824975)) (node (lf 15718443571) (lf 27669322792) (lf 15718443571) (lf 15718443571)) (node (lf 28105347729) (lf 61974124) (lf 28105347729) (lf 28105347729)) (node (lf 15194169905) (lf 6627325411094542) (lf 15194169905) (lf 15194169905))) (node (node (lf 14429703) (lf 13770116599866) (lf 8601229849581628) (lf 14429703)) (node (lf 5660817894048293930) (lf 16517668303916) (lf 5660817894048293930) (lf 5660817894048293930)) (node (lf 31765065) (lf 16385215355964) (lf 31765065) (lf 31765065)) (node (lf 33485083321) (lf 8601224480872468) (lf 33485083321) (lf 33485083321))) (node (node (lf 18979) (lf 17061789067280) (lf 18979) (lf 18979)) (node (lf 28641168005) (lf 14181197182004) (lf 28641168005) (lf 28641168005)) (node (lf 120549) (lf 8174887233413128) (lf 120549) (lf 120549)) (node (lf 215327) (lf 32800565316) (lf 215327) (lf 215327)))) (node (node (node (lf 4758337233296296964) (lf 209257) (lf 8175028698899494) (lf 4758337233296296964)) (node (lf 6589011471) (lf 41439262) (lf 6589011471) (lf 6589011471)) (node (lf 8318658068973708) (lf 34145369166) (lf 8318658068973708) (lf 8318658068973708)) (node (lf 62248619) (lf 8597237677450252) (lf 62248619) (lf 62248619))) (node (node (lf 6581131785) (lf 51144744) (lf 8597654826151984) (lf 6581131785)) (node (lf 15717386773) (lf 17066889341992) (lf 15717386773) (lf 15717386773)) (node (lf 109267) (lf 15972892200996) (lf 109267) (lf 109267)) (node (lf 16593130201264) (lf 22855832596) (lf 16593130201264) (lf 16593130201264))) (node (node (lf 5047131659050690568) (lf 16520106008652) (lf 5047131659050690568) (lf 5047131659050690568)) (node (lf 8809175004832938) (lf 55617580) (lf 8809175004832938) (lf 8809175004832938)) (node (lf 42571) (lf 5991119685426184) (lf 42571) (lf 42571)) (node (lf 66975419) (lf 23934297126) (lf 66975419) (lf 66975419))) (node (node (lf 30644978820) (lf 8739899849088016) (lf 30644978820) (lf 30644978820)) (node (lf 60661447) (lf 16522768597044) (lf 60661447) (lf 60661447)) (node (lf 28627557) (lf 8317823746088968) (lf 28627557) (lf 28627557)) (node (lf 210223) (lf 8596416264948772) (lf 210223) (lf 210223))))) (node (node (node (node (lf 99979) (lf 200005) (lf 6486178557617188) (lf 99979)) (node (lf 7661178377) (lf 20414748696) (lf 7661178377) (lf 7661178377)) (node (lf 31329718921) (lf 7191380785926202) (lf 31329718921) (lf 31329718921)) (node (lf 8601235784829092) (lf 25269663756) (lf 8601235784829092) (lf 8601235784829092))) (node (node (lf 53287563) (lf 211867) (lf 8389845784776742) (lf 53287563)) (node (lf 6589012521) (lf 12528165349406) (lf 6589012521) (lf 6589012521)) (node (lf 13040393801) (lf 15347297047564) (lf 13040393801) (lf 13040393801)) (node (lf 17075330639) (lf 6624851509913614) (lf 17075330639) (lf 17075330639))) (node (node (lf 14317311564936) (lf 26220194862) (lf 8597655094587442) (lf 14317311564936)) (node (lf 8668436978558118) (lf 58769448) (lf 8668436978558118) (lf 8668436978558118)) (node (lf 45591) (lf 15349185540144) (lf 45591) (lf 45591)) (node (lf 33350338772) (lf 6626089265810452) (lf 33350338772) (lf 33350338772))) (node (node (lf 41760395) (lf 8736601314180112) (lf 41760395) (lf 41760395)) (node (lf 66944699) (lf 15418152481838) (lf 66944699) (lf 66944699)) (node (lf 25475669) (lf 31174217736) (lf 25475669) (lf 25475669)) (node (lf 199555) (lf 25547537456) (lf 199555) (lf 199555)))) (node (node (node (lf 39131781) (lf 215375) (lf 8316453114640420) (lf 39131781)) (node (lf 5372024291182003210) (lf 8738251655375896) (lf 5372024291182003210) (lf 5372024291182003210)) (node (lf 14649955909) (lf 8458294947518536) (lf 14649955909) (lf 14649955909)) (node (lf 16270021193) (lf 8174063136557068) (lf 16270021193) (lf 16270021193))) (node (node (lf 53813901) (lf 26212323352) (lf 8316179042037802) (lf 53813901)) (node (lf 5516420680164066322) (lf 27690310686) (lf 5516420680164066322) (lf 5516420680164066322)) (node (lf 6056784125626454032) (lf 15346493835284) (lf 6056784125626454032) (lf 6056784125626454032)) (node (lf 123505) (lf 6625951021549582) (lf 123505) (lf 123505))) (node (node (lf 9716666117399556) (lf 32263430196) (lf 8598068753628220) (lf 9716666117399556)) (node (lf 10981448363298840) (lf 26668) (lf 10981448363298840) (lf 10981448363298840)) (node (lf 126663) (lf 16795920558136) (lf 126663) (lf 126663)) (node (lf 64868023) (lf 6626913899537428) (lf 64868023) (lf 64868023))) (node (node (lf 81439) (lf 12801165253648) (lf 81439) (lf 81439)) (node (lf 49377456) (lf 17072526508078) (lf 49377456) (lf 49377456)) (node (lf 114335) (lf 6696456399899656) (lf 114335) (lf 114335)) (node (lf 198933) (lf 31723673656) (lf 198933) (lf 198933)))) (node (node (node (lf 52240007) (lf 211297) (lf 6626366559638566) (lf 52240007)) (node (lf 8200149541) (lf 8952244107526168) (lf 8200149541) (lf 8200149541)) (node (lf 28105345677) (lf 28507678796) (lf 28105345677) (lf 28105345677)) (node (lf 17074703682788) (lf 8385581687526412) (lf 17074703682788) (lf 17074703682788))) (node (node (lf 7258857692533894) (lf 12528863702046) (lf 8319477576945706) (lf 7258857692533894)) (node (lf 7126927893) (lf 23592) (lf 7126927893) (lf 7126927893)) (node (lf 32405562057) (lf 15347303339044) (lf 32405562057) (lf 32405562057)) (node (lf 32409246385) (lf 8597650262749198) (lf 32409246385) (lf 32409246385))) (node (node (lf 48050839) (lf 16518895689786) (lf 8601232533936208) (lf 48050839)) (node (lf 33738816187) (lf 16519547359276) (lf 33738816187) (lf 33738816187)) (node (lf 56994505) (lf 5779876012365832) (lf 56994505) (lf 56994505)) (node (lf 33481405113) (lf 23933772836) (lf 33481405113) (lf 33481405113))) (node (node (lf 84643) (lf 7191375148781584) (lf 84643) (lf 84643)) (node (lf 8036632798268098) (lf 14595394670644) (lf 8036632798268098) (lf 8036632798268098)) (node (lf 120551) (lf 6627324605788168) (lf 120551) (lf 120551)) (node (lf 199973) (lf 32005741676) (lf 199973) (lf 199973)))) (node (node (node (lf 27015844487) (lf 201071) (lf 7331016079339558) (lf 27015844487)) (node (lf 14911036967) (lf 13765120645150) (lf 14911036967) (lf 14911036967)) (node (lf 6020121941324106766) (lf 34146942036) (lf 6020121941324106766) (lf 6020121941324106766)) (node (lf 65918635) (lf 8597649994313740) (lf 65918635) (lf 65918635))) (node (node (lf 9575653213215756) (lf 26221245480) (lf 8175717235849264) (lf 9575653213215756)) (node (lf 8470687283) (lf 48788520) (lf 8470687283) (lf 8470687283)) (node (lf 109141) (lf 16797525927972) (lf 109141) (lf 109141)) (node (lf 65923827) (lf 25271760916) (lf 65923827) (lf 65923827))) (node (node (lf 24870465161) (lf 54101582) (lf 24870465161) (lf 24870465161)) (node (lf 96829) (lf 62971948) (lf 96829) (lf 96829)) (node (lf 114397) (lf 6624438387743752) (lf 114397) (lf 114397)) (node (lf 130687) (lf 31182082086) (lf 130687) (lf 130687))) (node (node (lf 5299825134215644166) (lf 30102568976) (lf 5299825134215644166) (lf 5299825134215644166)) (node (lf 102985) (lf 17074673999924) (lf 102985) (lf 102985)) (node (lf 30726757) (lf 5991120222297100) (lf 30726757) (lf 30726757)) (node (lf 202035) (lf 6626366291203108) (lf 202035) (lf 202035)))))) (node (node (node (node (node (lf 69253) (lf 214327) (lf 8385584908751908) (lf 69253)) (node (lf 30917873314) (lf 10878088920088) (lf 30917873314) (lf 30917873314)) (node (lf 5912387943877872708) (lf 7894105623393334) (lf 5912387943877872708) (lf 5912387943877872708)) (node (lf 26511909) (lf 6202638773266444) (lf 26511909) (lf 26511909))) (node (node (lf 7047339141565572) (lf 214387) (lf 6909078489036838) (lf 7047339141565572)) (node (lf 14910510631) (lf 17063668111390) (lf 14910510631) (lf 14910510631)) (node (lf 32132402831) (lf 8953905186140272) (lf 32132402831) (lf 32132402831)) (node (lf 12814822679300172) (lf 8316449893414924) (lf 12814822679300172) (lf 12814822679300172))) (node (node (lf 23794622089) (lf 99880) (lf 8386960908909616) (lf 23794622089)) (node (lf 5586648824694721558) (lf 15420031537192) (lf 5586648824694721558) (lf 5586648824694721558)) (node (lf 32940337861) (lf 14527770435622) (lf 32940337861) (lf 32940337861)) (node (lf 125557) (lf 32787982356) (lf 125557) (lf 125557))) (node (node (lf 14863981684872) (lf 58820192) (lf 14863981684872) (lf 14863981684872)) (node (lf 8471211551) (lf 24979728430) (lf 8471211551) (lf 8471211551)) (node (lf 114379) (lf 8383657005292552) (lf 114379) (lf 114379)) (node (lf 34291441343) (lf 24740655146) (lf 34291441343) (lf 34291441343)))) (node (node (node (lf 3412485) (lf 206151) (lf 8597240898675748) (lf 3412485)) (node (lf 14105727525) (lf 16513104893976) (lf 14105727525) (lf 14105727525)) (node (lf 8177645701663880) (lf 8951011720338490) (lf 8177645701663880) (lf 8177645701663880)) (node (lf 62771943) (lf 31712139276) (lf 62771943) (lf 62771943))) (node (node (lf 53302923) (lf 26210229264) (lf 6697148158074922) (lf 53302923)) (node (lf 15179472401) (lf 7893827524258846) (lf 15179472401) (lf 15179472401)) (node (lf 15187877393) (lf 15349981412364) (lf 15187877393) (lf 15187877393)) (node (lf 6597218146260130862) (lf 23928005646) (lf 6597218146260130862) (lf 6597218146260130862))) (node (node (lf 39660179) (lf 27691621422) (lf 8601228507404338) (lf 39660179)) (node (lf 94777) (lf 65073192) (lf 94777) (lf 94777)) (node (lf 111315) (lf 16247773255728) (lf 111315) (lf 111315)) (node (lf 31254071) (lf 6626364143719444) (lf 31254071) (lf 31254071))) (node (node (lf 49624717) (lf 14587878461456) (lf 49624717) (lf 49624717)) (node (lf 34275686071) (lf 52465710) (lf 34275686071) (lf 34275686071)) (node (lf 115421) (lf 6203737748031496) (lf 115421) (lf 115421)) (node (lf 209815) (lf 32795322416) (lf 209815) (lf 209815)))) (node (node (node (lf 51726981) (lf 212309) (lf 8598065532402724) (lf 51726981)) (node (lf 16105366963338) (lf 8739488605966360) (lf 16105366963338) (lf 16105366963338)) (node (lf 14649952781) (lf 28506630216) (lf 14649952781) (lf 14649952781)) (node (lf 6489413298765219880) (lf 6485350702664716) (lf 6489413298765219880) (lf 6489413298765219880))) (node (node (lf 10611335695) (lf 13424765463576) (lf 8175716430542890) (lf 10611335695)) (node (lf 16655125669538) (lf 33327476766) (lf 16655125669538) (lf 16655125669538)) (node (lf 32401366729) (lf 58542116) (lf 32401366729) (lf 32401366729)) (node (lf 29679185) (lf 6696457205206030) (lf 29679185) (lf 29679185))) (node (node (lf 55915157) (lf 13425310200886) (lf 8317830725410876) (lf 55915157)) (node (lf 65368729) (lf 14592978742316) (lf 65368729) (lf 65368729)) (node (lf 25473621) (lf 15350799304764) (lf 25473621) (lf 25473621)) (node (lf 31779433) (lf 6697694961102868) (lf 31779433) (lf 31779433))) (node (node (lf 5155429569463331854) (lf 37772304) (lf 5155429569463331854) (lf 5155429569463331854)) (node (lf 104131) (lf 17486992433198) (lf 104131) (lf 104131)) (node (lf 30257297624) (lf 6626362533106696) (lf 30257297624) (lf 30257297624)) (node (lf 213273) (lf 31724722236) (lf 213273) (lf 213273)))) (node (node (node (lf 9802355207) (lf 221537) (lf 6626778876502054) (lf 9802355207)) (node (lf 14642600461) (lf 8953893374980120) (lf 14642600461) (lf 14642600461)) (node (lf 31863442061) (lf 34144844876) (lf 31863442061) (lf 31863442061)) (node (lf 120427) (lf 6697144131543052) (lf 120427) (lf 120427))) (node (node (lf 74257) (lf 15419376713758) (lf 6697286402335792) (lf 74257)) (node (lf 15719494197) (lf 28476205096) (lf 15719494197) (lf 15719494197)) (node (lf 7895689420968080) (lf 14524548673572) (lf 7895689420968080) (lf 7895689420968080)) (node (lf 32408720049) (lf 8386818906552334) (lf 32408720049) (lf 32408720049))) (node (node (lf 48049799) (lf 14183106911304) (lf 48049799) (lf 48049799)) (node (lf 33738290859) (lf 17482160576556) (lf 33738290859) (lf 33738290859)) (node (lf 59093657) (lf 7327988395808776) (lf 59093657) (lf 59093657)) (node (lf 17144228196536) (lf 27960320036) (lf 17144228196536) (lf 17144228196536))) (node (node (lf 7125357093) (lf 8950593766330384) (lf 7125357093) (lf 7125357093)) (node (lf 101959) (lf 17069842143284) (lf 101959) (lf 101959)) (node (lf 120515) (lf 6909074462504968) (lf 120515) (lf 120515)) (node (lf 197927) (lf 6485353923890212) (lf 197927) (lf 197927))))) (node (node (node (node (lf 99973) (lf 198969) (lf 6626778608066596) (lf 99973)) (node (lf 6587436581) (lf 20414746648) (lf 6587436581) (lf 6587436581)) (node (lf 31327621831) (lf 26891292726) (lf 31327621831) (lf 31327621831)) (node (lf 61196965) (lf 8595176093132812) (lf 61196965) (lf 61196965))) (node (node (lf 13764334260868) (lf 203659) (lf 8386822127777830) (lf 13764334260868)) (node (lf 8468057615) (lf 12528165346334) (lf 8468057615) (lf 8468057615)) (node (lf 8389164252630158) (lf 15348101308424) (lf 8389164252630158) (lf 8389164252630158)) (node (lf 16524545476812) (lf 8176262159829004) (lf 16524545476812) (lf 16524545476812))) (node (node (lf 28089588361) (lf 32263430188) (lf 8319478382252080) (lf 28089588361)) (node (lf 25684176563) (lf 14595931543592) (lf 25684176563) (lf 25684176563)) (node (lf 8600134121530564) (lf 15349720840234) (lf 8600134121530564) (lf 8600134121530564)) (node (lf 33484564181) (lf 6274108103346196) (lf 33484564181) (lf 33484564181))) (node (node (lf 14868143220872) (lf 66684542) (lf 14868143220872) (lf 14868143220872)) (node (lf 17062196767) (lf 12806265531438) (lf 17062196767) (lf 17062196767)) (node (lf 128723) (lf 22047377416) (lf 128723) (lf 128723)) (node (lf 17556546632894) (lf 27961892906) (lf 17556546632894) (lf 17556546632894)))) (node (node (node (lf 9710085) (lf 216393) (lf 8175440747327524) (lf 9710085)) (node (lf 7663276553) (lf 13764315339800) (lf 7663276553) (lf 7663276553)) (node (lf 61709003) (lf 32261070906) (lf 61709003) (lf 61709003)) (node (lf 64872167) (lf 5992632050796556) (lf 64872167) (lf 64872167))) (node (node (lf 9432437527680004) (lf 13425300239376) (lf 8597104265027626) (lf 9432437527680004)) (node (lf 10703752285149224) (lf 25005945886) (lf 10703752285149224) (lf 10703752285149224)) (node (lf 15192072781) (lf 15347297571854) (lf 15192072781) (lf 15192072781)) (node (lf 34288819919) (lf 26343933966) (lf 34288819919) (lf 34288819919))) (node (node (lf 47003283) (lf 99886) (lf 8597930777802808) (lf 47003283)) (node (lf 7664849433) (lf 23596) (lf 7664849433) (lf 7664849433)) (node (lf 111255) (lf 15349991373874) (lf 111255) (lf 111255)) (node (lf 66974455) (lf 6274932737073172) (lf 66974455) (lf 66974455))) (node (node (lf 58030733) (lf 19339434000) (lf 58030733) (lf 58030733)) (node (lf 50166457) (lf 53516334) (lf 50166457) (lf 50166457)) (node (lf 49759) (lf 8174062599686152) (lf 49759) (lf 49759)) (node (lf 203021) (lf 31185227826) (lf 203021) (lf 203021)))) (node (node (node (lf 10231303) (lf 213335) (lf 8319476771639332) (lf 10231303)) (node (lf 14642600491) (lf 27420301336) (lf 14642600491) (lf 14642600491)) (node (lf 5984586550283110412) (lf 32264740936) (lf 5984586550283110412) (lf 5984586550283110412)) (node (lf 6489413298764681256) (lf 6274519346467852) (lf 6489413298764681256) (lf 6489413298764681256))) (node (node (lf 27821153931) (lf 15419375140888) (lf 7331428933073962) (lf 27821153931)) (node (lf 8202250803) (lf 24441805864) (lf 8202250803) (lf 8202250803)) (node (lf 32401366673) (lf 58548272) (lf 32401366673) (lf 32401366673)) (node (lf 29678161) (lf 6626775655276558) (lf 29678161) (lf 29678161))) (node (node (lf 8139287) (lf 47793718) (lf 8389848737566780) (lf 8139287)) (node (lf 8471209515) (lf 14181197181996) (lf 8471209515) (lf 8471209515)) (node (lf 25473609) (lf 16246165788732) (lf 25473609) (lf 25473609)) (node (lf 31765049) (lf 8597925945964564) (lf 31765049) (lf 31765049))) (node (node (lf 15281266963598) (lf 14175560034320) (lf 15281266963598) (lf 15281266963598)) (node (lf 5840189336398889988) (lf 12806265531444) (lf 5840189336398889988) (lf 5840189336398889988)) (node (lf 58983) (lf 6626774849970184) (lf 58983) (lf 58983)) (node (lf 220441) (lf 31993683006) (lf 220441) (lf 220441)))) (node (node (node (lf 9808654857) (lf 199017) (lf 8315628749348902) (lf 9808654857)) (node (lf 14645746189) (lf 12803044298782) (lf 14645746189) (lf 14645746189)) (node (lf 8317833031813260) (lf 32266313806) (lf 8317833031813260) (lf 8317833031813260)) (node (lf 62773995) (lf 6486175336391692) (lf 62773995) (lf 62773995))) (node (node (lf 6581132809) (lf 17480961031198) (lf 7331017421516848) (lf 6581132809)) (node (lf 8201194005) (lf 26664) (lf 8201194005) (lf 8201194005)) (node (lf 43603) (lf 15349987703844) (lf 43603) (lf 43603)) (node (lf 16593399697584) (lf 8389842563551246) (lf 16593399697584) (lf 16593399697584))) (node (node (lf 9855475836790792) (lf 52528712) (lf 9855475836790792) (lf 9855475836790792)) (node (lf 33738815147) (lf 17482429013036) (lf 33738815147) (lf 33738815147)) (node (lf 47691) (lf 19094576136) (lf 47691) (lf 47691)) (node (lf 33355323) (lf 32792176676) (lf 33355323) (lf 33355323))) (node (node (lf 59853474) (lf 27418204176) (lf 59853474) (lf 59853474)) (node (lf 54366919) (lf 54041652) (lf 54366919) (lf 54366919)) (node (lf 100003) (lf 8386818101245960) (lf 100003) (lf 100003)) (node (lf 197931) (lf 8174203796737060) (lf 197931) (lf 197931))))) (node (node (node (node (lf 99975) (lf 209815) (lf 8315628480913444) (lf 99975)) (node (lf 7663276583) (lf 17062862802968) (lf 7663276583) (lf 7663276583)) (node (lf 31325522569) (lf 33333768246) (lf 31325522569) (lf 31325522569)) (node (lf 64342725) (lf 23659044876) (lf 64342725) (lf 64342725))) (node (node (lf 37558923) (lf 201607) (lf 8177090283216934) (lf 37558923)) (node (lf 5444222897855681574) (lf 17063668112414) (lf 5444222897855681574) (lf 5444222897855681574)) (node (lf 13040393805) (lf 15972884860936) (lf 13040393805) (lf 13040393805)) (node (lf 31871060172) (lf 8600948529221644) (lf 31871060172) (lf 31871060172))) (node (node (lf 14313150027912) (lf 42756142) (lf 6697698987634738) (lf 14313150027912)) (node (lf 24878337687) (lf 55617576) (lf 24878337687) (lf 24878337687)) (node (lf 8600133718083732) (lf 16247771682858) (lf 8600133718083732) (lf 8600133718083732)) (node (lf 33350345940) (lf 8174064210298900) (lf 33350345940) (lf 33350345940))) (node (node (lf 79499) (lf 20438855696) (lf 79499) (lf 79499)) (node (lf 17062190623) (lf 13768878748718) (lf 17062190623) (lf 17062190623)) (node (lf 128667) (lf 25268615176) (lf 128667) (lf 128667)) (node (lf 33350241) (lf 32793749546) (lf 33350241) (lf 33350241)))) (node (node (node (lf 39129733) (lf 216397) (lf 6909078220601380) (lf 39129733)) (node (lf 7931189803) (lf 14588952209432) (lf 7931189803) (lf 7931189803)) (node (lf 61707915) (lf 7262026287585352) (lf 61707915) (lf 61707915)) (node (lf 8671741968485542) (lf 6625950753114124) (lf 8671741968485542) (lf 8671741968485542))) (node (node (lf 53811851) (lf 42803216) (lf 8315766725174314) (lf 53811851)) (node (lf 7933291059) (lf 8739764289181726) (lf 7933291059) (lf 7933291059)) (node (lf 13040390673) (lf 16385203297294) (lf 13040390673) (lf 13040390673)) (node (lf 17487022118094) (lf 5851894829828110) (lf 17487022118094) (lf 17487022118094))) (node (node (lf 11422413333) (lf 28505319476) (lf 8175856285416508) (lf 11422413333)) (node (lf 16255314473) (lf 26862446636) (lf 16255314473) (lf 16255314473)) (node (lf 114375) (lf 15349992946744) (lf 114375) (lf 114375)) (node (lf 64874167) (lf 8315626333429780) (lf 64874167) (lf 64874167))) (node (node (lf 29577262220) (lf 17061789063184) (lf 29577262220) (lf 29577262220)) (node (lf 49903800) (lf 17482429013038) (lf 49903800) (lf 49903800)) (node (lf 115423) (lf 6203875186985992) (lf 115423) (lf 115423)) (node (lf 216337) (lf 25549634616) (lf 216337) (lf 216337)))) (node (node (node (lf 52236935) (lf 212315) (lf 6204154091426854) (lf 52236935)) (node (lf 8199099917) (lf 8459662894612504) (lf 8199099917) (lf 8199099917)) (node (lf 27567950477) (lf 7895482965728332) (lf 27567950477) (lf 27567950477)) (node (lf 33481411273) (lf 7330050516997132) (lf 33481411273) (lf 33481411273))) (node (node (lf 27824823947) (lf 26213898270) (lf 8176266186360874) (lf 27824823947)) (node (lf 8201201189) (lf 30089960488) (lf 8201201189) (lf 8201201189)) (node (lf 32405562061) (lf 61980268) (lf 32405562061) (lf 32405562061)) (node (lf 29663793) (lf 6697694155796494) (lf 29663793) (lf 29663793))) (node (node (lf 40185491) (lf 14044994508858) (lf 8317831799152708) (lf 40185491)) (node (lf 5660817894048289818) (lf 17067426214956) (lf 5660817894048289818) (lf 5660817894048289818)) (node (lf 23368217) (lf 16247776925758) (lf 23368217) (lf 23368217)) (node (lf 33484559065) (lf 22323153956) (lf 33484559065) (lf 33484559065))) (node (node (lf 20003) (lf 37775376) (lf 20003) (lf 20003)) (node (lf 30791801541) (lf 15418152481844) (lf 30791801541) (lf 30791801541)) (node (lf 124645) (lf 8315624722817032) (lf 124645) (lf 124645)) (node (lf 217375) (lf 31729965136) (lf 217375) (lf 217375)))) (node (node (node (lf 4758337233298133510) (lf 203117) (lf 8386134933005350) (lf 4758337233298133510)) (node (lf 14911036971) (lf 17475986542622) (lf 14911036971) (lf 14911036971)) (node (lf 106063) (lf 32267886676) (lf 106063) (lf 106063)) (node (lf 65920747) (lf 6627325142659084) (lf 65920747) (lf 65920747))) (node (node (lf 10876099081) (lf 24470383656) (lf 6697973597108272) (lf 10876099081)) (node (lf 5550549658663143444) (lf 47737896) (lf 5550549658663143444) (lf 5550549658663143444)) (node (lf 108227) (lf 16246159497252) (lf 108227) (lf 108227)) (node (lf 124531) (lf 23661142036) (lf 124531) (lf 124531))) (node (node (lf 9857679021583368) (lf 53577292) (lf 9857679021583368) (lf 9857679021583368)) (node (lf 8809175004832922) (lf 17483234322476) (lf 8809175004832922) (lf 8809175004832922)) (node (lf 38427) (lf 6202225919532040) (lf 38427) (lf 38427)) (node (lf 65922747) (lf 24739606566) (lf 65922747) (lf 65922747))) (node (node (lf 85543) (lf 27686640656) (lf 85543) (lf 85543)) (node (lf 54365831) (lf 17072526508084) (lf 54365831) (lf 54365831)) (node (lf 30724709) (lf 8599298724896776) (lf 30724709) (lf 30724709)) (node (lf 216367) (lf 6204153822991396) (lf 216367) (lf 216367))))) (node (node (node (node (lf 83603) (lf 202053) (lf 6626916047021092) (lf 83603)) (node (lf 14107824679) (lf 12527360038936) (lf 14107824679) (lf 14107824679)) (node (lf 8177645701663940) (lf 7261749530628154) (lf 8177645701663940) (lf 8177645701663940)) (node (lf 118375) (lf 25538100236) (lf 118375) (lf 118375))) (node (node (lf 40705675) (lf 215423) (lf 8600952018882598) (lf 40705675)) (node (lf 6589012497) (lf 12803044304926) (lf 6589012497) (lf 6589012497)) (node (lf 15187877449) (lf 14523468636172) (lf 15187877449) (lf 15187877449)) (node (lf 17075330607) (lf 22048950286) (lf 17075330607) (lf 17075330607))) (node (node (lf 14317311563912) (lf 25007256622) (lf 8597929972496434) (lf 14317311563912)) (node (lf 8668436978558102) (lf 17484844941352) (lf 8668436978558102) (lf 8668436978558102)) (node (lf 42567) (lf 14525088692272) (lf 42567) (lf 42567)) (node (lf 126583) (lf 8174201649253396) (lf 126583) (lf 126583))) (node (node (lf 49102491) (lf 21244165136) (lf 49102491) (lf 49102491)) (node (lf 50163359) (lf 17067426214958) (lf 50163359) (lf 50163359)) (node (lf 25475661) (lf 31711090696) (lf 25475661) (lf 25475661)) (node (lf 201987) (lf 26352846896) (lf 201987) (lf 201987)))) (node (node (node (lf 43326085) (lf 216399) (lf 8386821859342372) (lf 43326085)) (node (lf 25009407114) (lf 24467500056) (lf 25009407114) (lf 25009407114)) (node (lf 14651005509) (lf 27432884296) (lf 14651005509) (lf 14651005509)) (node (lf 16270021161) (lf 8314800625960972) (lf 16270021161) (lf 16270021161))) (node (node (lf 53811845) (lf 21917358104) (lf 8597654020845610) (lf 53811845)) (node (lf 5516420955041973266) (lf 28495620126) (lf 5516420955041973266) (lf 5516420955041973266)) (node (lf 28105874121) (lf 16247765915668) (lf 28105874121) (lf 28105874121)) (node (lf 15195757161) (lf 6696319766251534) (lf 15195757161) (lf 15195757161))) (node (node (lf 9716666118187524) (lf 33328787508) (lf 7331843665856572) (lf 9716666118187524)) (node (lf 10985778093516840) (lf 34124359724) (lf 10985778093516840) (lf 10985778093516840)) (node (lf 102039) (lf 16797531170872) (lf 102039) (lf 102039)) (node (lf 8953906156129462) (lf 6697282644239380) (lf 8953906156129462) (lf 8953906156129462))) (node (node (lf 10069194215795726) (lf 13763241597968) (lf 10069194215795726) (lf 10069194215795726)) (node (lf 35395) (lf 58769454) (lf 35395) (lf 35395)) (node (lf 115297) (lf 8174200038640648) (lf 115297) (lf 115297)) (node (lf 205077) (lf 32797419576) (lf 205077) (lf 205077)))) (node (node (node (lf 43855495) (lf 213345) (lf 6696735304340518) (lf 43855495)) (node (lf 6588484109) (lf 8742237385056280) (lf 6588484109) (lf 6588484109)) (node (lf 31867642573) (lf 8459669873934412) (lf 31867642573) (lf 31867642573)) (node (lf 16524007557320) (lf 8596687921632268) (lf 16524007557320) (lf 16524007557320))) (node (node (lf 14175577117830) (lf 13424767036446) (lf 8390121199556650) (lf 14175577117830)) (node (lf 15717393957) (lf 34124356648) (lf 15717393957) (lf 15717393957)) (node (lf 30253879953) (lf 14523474927652) (lf 30253879953) (lf 30253879953)) (node (lf 32409244369) (lf 6909075267811342) (lf 32409244369) (lf 32409244369))) (node (node (lf 41758355) (lf 48842298) (lf 8601235755161704) (lf 41758355)) (node (lf 25416263339) (lf 17069305270316) (lf 25416263339) (lf 25416263339)) (node (lf 65385173) (lf 5850244757067784) (lf 65385173) (lf 65385173)) (node (lf 17144231350488) (lf 24739082276) (lf 17144231350488) (lf 17144231350488))) (node (node (lf 85667) (lf 7261743893483536) (lf 85667) (lf 85667)) (node (lf 7473132551373956) (lf 16519547359284) (lf 7473132551373956) (lf 7473132551373956)) (node (lf 124647) (lf 8175436989231112) (lf 124647) (lf 124647)) (node (lf 202021) (lf 32811051116) (lf 202021) (lf 202021)))) (node (node (node (lf 27017941639) (lf 203119) (lf 8175441015762982) (lf 27017941639)) (node (lf 8468585999) (lf 14039999600670) (lf 8468585999) (lf 8468585999)) (node (lf 6020685853485732878) (lf 32271032416) (lf 6020685853485732878) (lf 6020685853485732878)) (node (lf 61707947) (lf 6697968765270028) (lf 61707947) (lf 61707947))) (node (node (lf 9575653213215752) (lf 26894700584) (lf 8316454725253168) (lf 9575653213215752)) (node (lf 7664854567) (lf 17479744648232) (lf 7664854567) (lf 7664854567)) (node (lf 15725791765) (lf 15348109172774) (lf 15725791765) (lf 15725791765)) (node (lf 64349875) (lf 25540197396) (lf 64349875) (lf 64349875))) (node (node (lf 24870464137) (lf 16521179750484) (lf 24870464137) (lf 24870464137)) (node (lf 8202775085) (lf 17486992433196) (lf 8202775085) (lf 8202775085)) (node (lf 113363) (lf 6694807132445704) (lf 113363) (lf 113363)) (node (lf 33349183) (lf 31718955046) (lf 33349183) (lf 33349183))) (node (node (lf 5299825683971458054) (lf 32250060816) (lf 5299825683971458054) (lf 5299825683971458054)) (node (lf 14114132549) (lf 62971956) (lf 14114132549) (lf 14114132549)) (node (lf 28625477) (lf 6483701435210764) (lf 28625477) (lf 28625477)) (node (lf 212277) (lf 6696735035905060) (lf 212277) (lf 212277)))))) (node (node (node (node (node (lf 71301) (lf 217399) (lf 8596691142857764) (lf 71301)) (node (lf 30913938566) (lf 10878089968664) (lf 30913938566) (lf 30913938566)) (node (lf 5911824443228325896) (lf 8738530559816758) (lf 5911824443228325896) (lf 5911824443228325896)) (node (lf 62247653) (lf 6273007517968396) (lf 62247653) (lf 62247653))) (node (node (lf 13763258682500) (lf 205173) (lf 7331290957248550) (lf 13763258682500)) (node (lf 8468059663) (lf 41441310) (lf 8468059663) (lf 8468059663)) (node (lf 8389164252632262) (lf 34154282096) (lf 8389164252632262) (lf 8389164252632262)) (node (lf 12814822679300140) (lf 8386818638116876) (lf 12814822679300140) (lf 12814822679300140))) (node (node (lf 28089589385) (lf 25007256620) (lf 8598067143015472) (lf 28089589385)) (node (lf 5588619561984091174) (lf 17069305270312) (lf 5588619561984091174) (lf 5588619561984091174)) (node (lf 32940337813) (lf 15352404156454) (lf 32940337813) (lf 32940337813)) (node (lf 16271059509) (lf 5851895635134484) (lf 16271059509) (lf 16271059509))) (node (node (lf 14868143221908) (lf 63014512) (lf 14868143221908) (lf 14868143221908)) (node (lf 17062196791) (lf 30089963566) (lf 17062196791) (lf 17062196791)) (node (lf 128735) (lf 8594763239398408) (lf 128735) (lf 128735)) (node (lf 17557085609182) (lf 25277528106) (lf 17557085609182) (lf 17557085609182)))) (node (node (node (lf 9703941) (lf 211273) (lf 6627328363884580) (lf 9703941)) (node (lf 7661177353) (lf 17062862805016) (lf 7661177353) (lf 7661177353)) (node (lf 8177645701662856) (lf 28502960186) (lf 8177645701662856) (lf 8177645701662856)) (node (lf 64869095) (lf 31980575756) (lf 64869095) (lf 64869095))) (node (node (lf 7118946179815563) (lf 21915265040) (lf 7330466860392490) (lf 7118946179815563)) (node (lf 6588486161) (lf 8949358694788126) (lf 6588486161) (lf 6588486161)) (node (lf 13040392777) (lf 16247763818508) (lf 13040392777) (lf 13040392777)) (node (lf 34288819947) (lf 24733315086) (lf 34288819947) (lf 34288819947))) (node (node (lf 40708755) (lf 30115938350) (lf 8175718309591096) (lf 40708755)) (node (lf 7664855593) (lf 17488066179112) (lf 7664855593) (lf 7664855593)) (node (lf 114393) (lf 14524552343602) (lf 114393) (lf 114393)) (node (lf 33353271) (lf 6696732888421396) (lf 33353271) (lf 33353271))) (node (node (lf 49621645) (lf 17061789061136) (lf 49621645) (lf 49621645)) (node (lf 34275686047) (lf 14183613110318) (lf 34275686047) (lf 34275686047)) (node (lf 58043085) (lf 6274106492733448) (lf 58043085) (lf 58043085)) (node (lf 222127) (lf 24742752306) (lf 222127) (lf 222127)))) (node (node (node (lf 69127) (lf 217429) (lf 8176265381054500) (lf 69127)) (node (lf 6588487205) (lf 26883428376) (lf 6588487205) (lf 6588487205)) (node (lf 5984586550283113540) (lf 8459669337063496) (lf 5984586550283113540) (lf 5984586550283113540)) (node (lf 6489131342348980264) (lf 6626088192068620) (lf 6489131342348980264) (lf 6489131342348980264))) (node (node (lf 10615529999) (lf 13425302336536) (lf 8316453919946794) (lf 10615529999)) (node (lf 16654588003474) (lf 34132786206) (lf 16654588003474) (lf 16654588003474)) (node (lf 28105872017) (lf 55399466) (lf 28105872017) (lf 28105872017)) (node (lf 29679153) (lf 6626363338413070) (lf 29679153) (lf 29679153))) (node (node (lf 28628560517) (lf 13770115551286) (lf 8388199470112828) (lf 28628560517)) (node (lf 33334586520) (lf 15417615608876) (lf 33334586520) (lf 33334586520)) (node (lf 23374409) (lf 15352409923644) (lf 23374409) (lf 23374409)) (node (lf 31779385) (lf 8316176089247764) (lf 31779385) (lf 31779385))) (node (node (lf 25677344399) (lf 17474107497488) (lf 25677344399) (lf 25677344399)) (node (lf 100933) (lf 65073198) (lf 100933) (lf 100933)) (node (lf 30257297616) (lf 6696731277808648) (lf 30257297616) (lf 30257297616)) (node (lf 214297) (lf 31993158716) (lf 214297) (lf 214297)))) (node (node (node (lf 5509489161) (lf 197987) (lf 6697147621204006) (lf 5509489161)) (node (lf 8199096845) (lf 34131213336) (lf 8199096845) (lf 8199096845)) (node (lf 31867640461) (lf 28508203086) (lf 31867640461) (lf 31867640461)) (node (lf 29153899) (lf 8174887770284044) (lf 29153899) (lf 29153899))) (node (node (lf 2285640201) (lf 16518888349726) (lf 8315767530480688) (lf 2285640201)) (node (lf 7664323093) (lf 30089963560) (lf 7664323093) (lf 7664323093)) (node (lf 8459670569719952) (lf 15349182394404) (lf 8459670569719952) (lf 8459670569719952)) (node (lf 32408707761) (lf 7331837491841038) (lf 32408707761) (lf 32408707761))) (node (node (lf 6414433838244998) (lf 15420057501768) (lf 6414433838244998) (lf 6414433838244998)) (node (lf 25684698795) (lf 16520352668716) (lf 25684698795) (lf 25684698795)) (node (lf 65385161) (lf 8172413332232200) (lf 65385161) (lf 65385161)) (node (lf 17143959761080) (lf 31181557796) (lf 17143959761080) (lf 17143959761080))) (node (node (lf 5263726380768838660) (lf 7262018771392528) (lf 5263726380768838660) (lf 5263726380768838660)) (node (lf 20746823) (lf 53516340) (lf 20746823) (lf 20746823)) (node (lf 120483) (lf 7331286930716680) (lf 120483) (lf 120483)) (node (lf 200999) (lf 6626091413294116) (lf 200999) (lf 200999))))) (node (node (node (node (lf 71303) (lf 205113) (lf 6697147352768548) (lf 71303)) (node (lf 7661178405) (lf 12527360036888) (lf 7661178405) (lf 7661178405)) (node (lf 31325523593) (lf 30112530486) (lf 31325523593) (lf 31325523593)) (node (lf 64346853) (lf 22048425996) (lf 64346853) (lf 64346853))) (node (node (lf 71179) (lf 211321) (lf 8597928361883686) (lf 71179)) (node (lf 14914706983) (lf 12803044301854) (lf 14914706983) (lf 14914706983)) (node (lf 8389164117101710) (lf 15349175054344) (lf 8389164117101710) (lf 8389164117101710)) (node (lf 32274502884) (lf 8598474628040716) (lf 32274502884) (lf 32274502884))) (node (node (lf 28097979021) (lf 83500) (lf 8600953361059888) (lf 28097979021)) (node (lf 24878343847) (lf 53516328) (lf 24878343847) (lf 24878343847)) (node (lf 7755433910044820) (lf 15349989276714) (lf 7755433910044820) (lf 7755433910044820)) (node (lf 33484557013) (lf 6485214337452052) (lf 33484557013) (lf 33484557013))) (node (node (lf 15482395) (lf 10464699887632) (lf 15482395) (lf 15482395)) (node (lf 8470158879) (lf 17066889341998) (lf 8470158879) (lf 8470158879)) (node (lf 108187) (lf 22852686856) (lf 108187) (lf 108187)) (node (lf 8989227831901374) (lf 31183130666) (lf 8989227831901374) (lf 8989227831901374)))) (node (node (node (lf 18098693) (lf 211277) (lf 8316178236731428) (lf 18098693)) (node (lf 14107828777) (lf 39869464) (lf 14107828777) (lf 14107828777)) (node (lf 53843595) (lf 8953348182564922) (lf 53843595) (lf 53843595)) (node (lf 62770855) (lf 6203738284902412) (lf 62770855) (lf 62770855))) (node (node (lf 9434640309031940) (lf 13770105589776) (lf 6486179362923562) (lf 9434640309031940)) (node (lf 10703752285147152) (lf 8949633572697118) (lf 10703752285147152) (lf 10703752285147152)) (node (lf 13040392721) (lf 14525079779342) (lf 13040392721) (lf 13040392721)) (node (lf 34288291535) (lf 31712663566) (lf 34288291535) (lf 34288291535))) (node (node (lf 7400970914441363) (lf 34142485550) (lf 8176268065409080) (lf 7400970914441363)) (node (lf 16255315497) (lf 34124356652) (lf 16255315497) (lf 16255315497)) (node (lf 108231) (lf 16247773780018) (lf 108231) (lf 108231)) (node (lf 65400551) (lf 6486038971179028) (lf 65400551) (lf 65400551))) (node (node (lf 25273378956) (lf 12526286297104) (lf 25273378956) (lf 25273378956)) (node (lf 50166449) (lf 17482160576558) (lf 50166449) (lf 50166449)) (node (lf 48719) (lf 8314800089090056) (lf 48719) (lf 48719)) (node (lf 206093) (lf 31722100786) (lf 206093) (lf 206093)))) (node (node (node (lf 37556871) (lf 214359) (lf 8600951750447140) (lf 37556871)) (node (lf 8199099941) (lf 27688737816) (lf 8199099941) (lf 8199099941)) (node (lf 31864494795) (lf 33338486856) (lf 31864494795) (lf 31864494795)) (node (lf 33483510503) (lf 6485625580573708) (lf 33483510503) (lf 33483510503))) (node (node (lf 21378702983) (lf 16518886776856) (lf 8175853869497386) (lf 21378702983)) (node (lf 7664330277) (lf 24979725352) (lf 7664330277) (lf 7664330277)) (node (lf 30253882057) (lf 55403570) (lf 30253882057) (lf 30253882057)) (node (lf 29676113) (lf 6697144399978510) (lf 29676113) (lf 29676113))) (node (node (lf 14430743) (lf 51211318) (lf 8600954971672636) (lf 14430743)) (node (lf 8471205403) (lf 14593515615276) (lf 8471205403) (lf 8471205403)) (node (lf 31769177) (lf 16247776401468) (lf 31769177) (lf 31769177)) (node (lf 6777679273082794040) (lf 8598063384919060) (lf 6777679273082794040) (lf 6777679273082794040))) (node (node (lf 15281266961550) (lf 15412515334160) (lf 15281266961550) (lf 15281266961550)) (node (lf 5840189336935760900) (lf 15417615608884) (lf 5840189336935760900) (lf 5840189336935760900)) (node (lf 6381115388755739682) (lf 6697143594672136) (lf 6381115388755739682) (lf 6381115388755739682)) (node (lf 210207) (lf 31189946436) (lf 210207) (lf 210207)))) (node (node (node (lf 4758336132710927364) (lf 201065) (lf 6486178826052646) (lf 4758336132710927364)) (node (lf 6589011495) (lf 13765120643102) (lf 6589011495) (lf 6589011495)) (node (lf 8318658068976780) (lf 33340059726) (lf 8318658068976780) (lf 8318658068976780)) (node (lf 65919723) (lf 6626912825795596) (lf 65919723) (lf 65919723))) (node (node (lf 10876100105) (lf 42753064) (lf 8175442357940272) (lf 10876100105)) (node (lf 15719492133) (lf 34124359720) (lf 15719492133) (lf 15719492133)) (node (lf 58963) (lf 14527769911332) (lf 58963) (lf 58963)) (node (lf 16593399685296) (lf 22050523156) (lf 16593399685296) (lf 16593399685296))) (node (node (lf 9857674860046344) (lf 17481641819208) (lf 9857674860046344) (lf 9857674860046344)) (node (lf 25145726619) (lf 16521157978156) (lf 25145726619) (lf 25145726619)) (node (lf 47643) (lf 5780013451320328) (lf 47643) (lf 47643)) (node (lf 66975475) (lf 22860551206) (lf 66975475) (lf 66975475))) (node (node (lf 30644978820) (lf 7895474912664592) (lf 30644978820) (lf 30644978820)) (node (lf 60658375) (lf 17070915889204) (lf 60658375) (lf 60658375)) (node (lf 8530729332999330) (lf 8597924335351816) (lf 8530729332999330) (lf 8530729332999330)) (node (lf 199979) (lf 8314941286140964) (lf 199979) (lf 199979))))) (node (node (node (node (lf 75403) (lf 222127) (lf 8385997225615396) (lf 75403)) (node (lf 6587436553) (lf 39866392) (lf 6587436553) (lf 6587436553)) (node (lf 31329723081) (lf 8953897401511990) (lf 31329723081) (lf 31329723081)) (node (lf 64342693) (lf 23927481356) (lf 64342693) (lf 64342693))) (node (node (lf 40704651) (lf 213919) (lf 8317827772620838) (lf 40704651)) (node (lf 5444222897855679502) (lf 41442334) (lf 5444222897855679502) (lf 5444222897855679502)) (node (lf 15187877453) (lf 14521858017292) (lf 15187877453) (lf 15187877453)) (node (lf 32274499788) (lf 8390117173024780) (lf 32274499788) (lf 32274499788))) (node (node (lf 7330463521249416) (lf 51144750) (lf 8175442626375730) (lf 7330463521249416)) (node (lf 25683650215) (lf 16522768597032) (lf 25683650215) (lf 25683650215)) (node (lf 45651) (lf 16385210637354) (lf 45651) (lf 45651)) (node (lf 17075377129684) (lf 8314801699702804) (lf 17075377129684) (lf 17075377129684))) (node (node (lf 95899) (lf 10877016226832) (lf 95899) (lf 95899)) (node (lf 50165431) (lf 14043757704238) (lf 50165431) (lf 50165431)) (node (lf 8811378329097370) (lf 26342361096) (lf 8811378329097370) (lf 8811378329097370)) (node (lf 31777377) (lf 24742228016) (lf 31777377) (lf 31777377)))) (node (node (node (lf 43324037) (lf 210255) (lf 7331290688813092) (lf 43324037)) (node (lf 6320051723) (lf 17062862809112) (lf 6320051723) (lf 6320051723)) (node (lf 8247326714725514) (lf 7473132521691208) (lf 8247326714725514) (lf 8247326714725514)) (node (lf 119401) (lf 6696319497816076) (lf 119401) (lf 119401))) (node (node (lf 38083205) (lf 51191824) (lf 8597241703982122) (lf 38083205)) (node (lf 15449482771) (lf 27421874206) (lf 15449482771) (lf 15449482771)) (node (lf 15187874321) (lf 55388180) (lf 15187874321) (lf 15187874321)) (node (lf 17487022116046) (lf 5992632319232014) (lf 17487022116046) (lf 17487022116046))) (node (node (lf 9714463336047620) (lf 30107549748) (lf 8316593774820412) (lf 9714463336047620)) (node (lf 16255314457) (lf 30089963564) (lf 16255314457) (lf 16255314457)) (node (lf 126687) (lf 15972897443896) (lf 126687) (lf 126687)) (node (lf 66973415) (lf 8597101312237588) (lf 66973415) (lf 66973415))) (node (node (lf 15143558260876) (lf 37771280) (lf 15143558260876) (lf 15143558260876)) (node (lf 49903792) (lf 55617582) (lf 49903792) (lf 49903792)) (node (lf 114383) (lf 6485350165793800) (lf 114383) (lf 114383)) (node (lf 220433) (lf 26354944056) (lf 220433) (lf 220433)))) (node (node (node (lf 39657095) (lf 215387) (lf 6274522836128806) (lf 39657095)) (node (lf 14645746219) (lf 8741137873420312) (lf 14645746219) (lf 14645746219)) (node (lf 31863445133) (lf 8458432923343948) (lf 31863445133) (lf 31863445133)) (node (lf 33483510473) (lf 8174475453420556) (lf 33483510473) (lf 33483510473))) (node (node (lf 27824823943) (lf 26213899294) (lf 8317828309491754) (lf 27824823943)) (node (lf 8201201173) (lf 32241638440) (lf 8201201173) (lf 8201201173)) (node (lf 30253882001) (lf 15346766466084) (lf 30253882001) (lf 30253882001)) (node (lf 32409246441) (lf 7331012858114062) (lf 32409246441) (lf 32409246441))) (node (node (lf 41759383) (lf 14594750326842) (lf 8319481066606660) (lf 41759383)) (node (lf 25685227187) (lf 48788524) (lf 25685227187) (lf 25685227187)) (node (lf 31765017) (lf 16385215880254) (lf 31765017) (lf 31765017)) (node (lf 33484559033) (lf 22860026916) (lf 33484559033) (lf 33484559033))) (node (node (lf 22051) (lf 24465402896) (lf 22051) (lf 22051)) (node (lf 28642216581) (lf 48788532) (lf 28642216581) (lf 28642216581)) (node (lf 117443) (lf 6626912288924680) (lf 117443) (lf 117443)) (node (lf 218399) (lf 31736256616) (lf 218399) (lf 218399)))) (node (node (node (lf 4758337233298133508) (lf 207213) (lf 6627328632320038) (lf 4758337233298133508)) (node (lf 8468586023) (lf 21220055070) (lf 8468586023) (lf 8468586023)) (node (lf 14919441935) (lf 33341632596) (lf 14919441935) (lf 14919441935)) (node (lf 62772939) (lf 8175437526102028) (lf 62772939) (lf 62772939))) (node (node (lf 10884489741) (lf 26220194856) (lf 6909079831214128) (lf 10884489741)) (node (lf 5552520258781464596) (lf 17479207775272) (lf 5552520258781464596) (lf 5552520258781464596)) (node (lf 124627) (lf 16247770109988) (lf 124627) (lf 124627)) (node (lf 30729779) (lf 23929578516) (lf 30729779) (lf 30729779))) (node (node (lf 9857679021582344) (lf 17482178690124) (lf 9857679021582344) (lf 9857679021582344)) (node (lf 8809175004828826) (lf 58769452) (lf 8809175004828826) (lf 8809175004828826)) (node (lf 63003) (lf 6272594664233992) (lf 63003) (lf 63003)) (node (lf 65918651) (lf 25276479526) (lf 65918651) (lf 65918651))) (node (node (lf 7394316839) (lf 28491950096) (lf 7394316839) (lf 7394316839)) (node (lf 60657287) (lf 58769460) (lf 60657287) (lf 60657287)) (node (lf 27576901) (lf 19095624716) (lf 27576901) (lf 27576901)) (node (lf 198961) (lf 6274522567693348) (lf 198961) (lf 198961))))) (node (node (node (node (lf 99987) (lf 204101) (lf 6697284791723044) (lf 99987)) (node (lf 14103629321) (lf 12802238994456) (lf 14103629321) (lf 14103629321)) (node (lf 7614145052117128) (lf 26892341306) (lf 7614145052117128) (lf 7614145052117128)) (node (lf 29151847) (lf 26343409676) (lf 29151847) (lf 29151847))) (node (node (lf 44899979) (lf 217471) (lf 6274935689863210) (lf 44899979)) (node (lf 15179472429) (lf 14039999604766) (lf 15179472429) (lf 15179472429)) (node (lf 10892382737) (lf 15348102357004) (lf 10892382737) (lf 10892382737)) (node (lf 15195741743) (lf 22317386766) (lf 15195741743) (lf 15195741743))) (node (node (lf 75283) (lf 26221245486) (lf 8598067411450930) (lf 75283)) (node (lf 8668024526163094) (lf 17074673999912) (lf 8668024526163094) (lf 8668024526163094)) (node (lf 36375) (lf 15349722413104) (lf 36375) (lf 36375)) (node (lf 31780467) (lf 6204151675507732) (lf 31780467) (lf 31780467))) (node (node (lf 49100427) (lf 19339431952) (lf 49100427) (lf 49100427)) (node (lf 66944695) (lf 48788526) (lf 66944695) (lf 66944695)) (node (lf 24422989) (lf 32784836616) (lf 24422989) (lf 24422989)) (node (lf 203659) (lf 31184703536) (lf 203659) (lf 203659)))) (node (node (node (lf 51714693) (lf 221519) (lf 8597928093448228) (lf 51714693)) (node (lf 31455794850) (lf 7049676660438040) (lf 31455794850) (lf 31455794850)) (node (lf 10891856397) (lf 7895482428857416) (lf 10891856397) (lf 10891856397)) (node (lf 15194165801) (lf 8385169370662924) (lf 15194165801) (lf 15194165801))) (node (node (lf 14038137640068) (lf 26212325400) (lf 6697972791801898) (lf 14038137640068)) (node (lf 25146779283) (lf 30106239006) (lf 25146779283) (lf 25146779283)) (node (lf 30253883085) (lf 43034148) (lf 30253883085) (lf 30253883085)) (node (lf 29679213) (lf 8314800894396430) (lf 29679213) (lf 29679213))) (node (node (lf 40184467) (lf 83508) (lf 8317006091683900) (lf 40184467)) (node (lf 48590489) (lf 13768341875756) (lf 48590489) (lf 48590489)) (node (lf 126615) (lf 14525360274492) (lf 126615) (lf 126615)) (node (lf 127609) (lf 8315763772384276) (lf 127609) (lf 127609))) (node (node (lf 10069198377858070) (lf 14038120553488) (lf 10069198377858070) (lf 10069198377858070)) (node (lf 36419) (lf 17484844941358) (lf 36419) (lf 36419)) (node (lf 12391577405141072) (lf 8314937528044552) (lf 12391577405141072) (lf 12391577405141072)) (node (lf 206101) (lf 26355992636) (lf 206101) (lf 206101)))) (node (node (node (lf 52252295) (lf 215393) (lf 8596691411293222) (lf 52252295)) (node (lf 14642600485) (lf 32252157976) (lf 14642600485) (lf 14642600485)) (node (lf 29717011085) (lf 32265789516) (lf 29717011085) (lf 29717011085)) (node (lf 17073763371208) (lf 6274931663331340) (lf 17073763371208) (lf 17073763371208))) (node (node (lf 14177456430730) (lf 13425303909406) (lf 8601227433662506) (lf 14177456430730)) (node (lf 15717393941) (lf 26862446632) (lf 15717393941) (lf 15717393941)) (node (lf 32401363601) (lf 15348108648484) (lf 32401363601) (lf 32401363601)) (node (lf 32409244337) (lf 7331287736023054) (lf 32409244337) (lf 32409244337))) (node (node (lf 48049811) (lf 51213370) (lf 48049811) (lf 48049811)) (node (lf 25416263323) (lf 52465708) (lf 25416263323) (lf 25416263323)) (node (lf 56994457) (lf 5990982246471688) (lf 56994457) (lf 56994457)) (node (lf 17144231350456) (lf 25275955236) (lf 17144231350456) (lf 17144231350456))) (node (node (lf 87715) (lf 7472850127589392) (lf 87715) (lf 87715)) (node (lf 8036082504795268) (lf 17069305270324) (lf 8036082504795268) (lf 8036082504795268)) (node (lf 118467) (lf 8316174478635016) (lf 118467) (lf 118467)) (node (lf 204069) (lf 5992772710976548) (lf 204069) (lf 204069)))) (node (node (node (lf 20573393541) (lf 205711) (lf 8316178505166886) (lf 20573393541)) (node (lf 14911036943) (lf 14177439078430) (lf 14911036943) (lf 14911036943)) (node (lf 6020685853485730830) (lf 33344778336) (lf 6020685853485730830) (lf 6020685853485730830)) (node (lf 8812479994762410) (lf 6909074999375884) (lf 8812479994762410) (lf 8812479994762410))) (node (node (lf 9575653213214728) (lf 30115938344) (lf 8386823469955120) (lf 9575653213214728)) (node (lf 8470687271) (lf 14045636759592) (lf 8470687271) (lf 8470687271)) (node (lf 6128983214411523140) (lf 15349182918694) (lf 6128983214411523140) (lf 6128983214411523140)) (node (lf 64874163) (lf 26345506836) (lf 64874163) (lf 64874163))) (node (node (lf 29173822101) (lf 55674452) (lf 29173822101) (lf 29173822101)) (node (lf 96955) (lf 65073196) (lf 96955) (lf 96955)) (node (lf 113355) (lf 6905913366551560) (lf 113355) (lf 113355)) (node (lf 17076903487) (lf 31987391526) (lf 17076903487) (lf 17076903487))) (node (node (lf 5299825684776764422) (lf 33323806736) (lf 5299825684776764422) (lf 5299825684776764422)) (node (lf 10890807817) (lf 65073204) (lf 10890807817) (lf 10890807817)) (node (lf 28625445) (lf 6624438924614668) (lf 28625445) (lf 28625445)) (node (lf 220469) (lf 7330053738222628) (lf 220469) (lf 220469)))))))
set_option maxRecDepth 524288 in
private def part0 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2b28b89909cb52909509744d909629164c33998e6e2f764bf2dca4461d08a7e3c45acb2799ac992ecb6a26d8ac22e064b716a9eb992cd13e41ed10641e64af03482e98b5ce46195a2d592ac9c22e3648b1d08b763b9a48a3c464a70c8a43d928cc5632e649f04b8041926c99a24664973988ec1924cb4626a8b818b6cb768b6648f2a6896a2df648b29b8a7e8b6c7328b64fb340b8fb1921df667e485d27af4b872d189ae2e1500b4489009920c2e242fd0be3e3d1223e3647f3978e562f7647b356890d91dcb721d08f122ca8395910cb5a0c78b7e42d91360a6871291064472dc87428b34f9f9118f9d91ccaa22d6831e046837d91bcee23b78bdd91ac9ee3b78e053dfc9e63df6467145a1fd288c9e62d38a21286c9e628847a31e88a19918c1762d5898621588d5917cc0e347645b2798a19915ccda36ba381161c252161411b8b882e1045c11600281198fecca68fe51173128c0e44564533538d562f7644f2b5830d912c652184644744d90b5910cf9e0df643f2dd873a0b183958fdcad68fd4cc70b08cc590ec3360658391902ca96276a409405d02e4056437398a4332b38cae3b2642f339848144cd13644c642b0ce8b768b686ea0ae82c616364270a28365908c7460b1a2d9907ccae378474b1d2a3cd906c28609f80418c6cb6a2d2a319905c816422d08a904d12e414640f2b5868a8ff640b28182e23e2d08a44b8f89901cee6396a4032dc87363c463ff0ab830d8fece5a2dc8c9e2f78ee23538f0d8fdc2b60c363f32798e1e8c18bdd3ebd0c63eb63ef0ad8e7218e63eb2ae8ec18f9caa22df63e30cd83958f7cab62d48a1d8f6cb4e1e88a1d8cec1328ce63d73198c622a063d333c8d618f3cee639c8f118f2e38a37e803e2f744130ee8c66104425b2f18bce09685918f1cbce2ed80a61034f974318f958f0cc0e32d63b70efa3b58efcefa3618d458eecce68edc13212163b33078d298ebc1462cb63ab339847d8e9cace2a063a33728c0e3158cb53f4c3c23f4639f0f085858e6cc568d063973128d618e4c2962d483698e3c13e120638b0f08dfa16363870f08e02163504342c90418e0cc0e346637f0f08baa163637b2ea8bc634a637722b88ce2cb48c73078e2638c8eb22d48a1e2cb88c63388d298dcc8aa2cb636f3138bdd8dac77a27e87998d8c61e0f0a362101861e8d9c3c2008858d8d8c61e0f08bba102630b3048cb9445cdae32e441302f84113d2c0868c24ecf3d291153afcebe2958ecd8d7ccda34762c33bd8d45444c73e3584f333cc800543acc263474fef44690e9157cfee157510f8d68d291f1c78223287c53fdc77a30089fa1e74ff30eda2c1231c8c62298b2d3e6d1263fc4f4f3d38f993d1cb222374e1738582763d191110f8c3b630983e13f8cff64468fe13d0c7821f14f373128cb909cc24237b83b240c903e3cd8f423fc8f7a4438576384866209c43d70ed807a0f5448b101840a0078bb61224d2f0ed8d2d3f4c2520574fcb4498fc90f6c3b630b83d93cfcf3e3f4635b3378ce22cb63570d58b2d156c55a3fbcfca4498fed100cbde01084022f7804239d82ca1904fdf44a8fdd8d4c00a003840e2ed848115cc24215c634f0cb86e90f9c3b60f9634b0ed83d96fac7820228c321ef5be72f18d1d6f8c7820228c321f04f7f2ae8a253d1cf463df4fdb0ed8c1a0f648e74498fd9236c8e62bf88d96e4e3020db4f5f42c8f5d6c5cab66b2cb522884f5b4469039057cdfa16441230ed83de6f8a3460f680826c5807a6b28046003877a0ed8ba62f88c2630b9be66fa888a27e879e40e8f3e3d684826e4812212c815d8d1c3b60f543df0ed808a30c83dd3eed0ea4468fb98d0c0b2103633f33e814a12150d33cf90d22e7633b33c848134bc58616280122ea83e5349cd262e98d2d8cdc3ae02685060fd63332ed8d198cbcf628acd1363e741c32c988d506fc1be00781c16e7c3c20c9832e1645b832548c768ac5b770258c420fd55935648c7e5ae589736788066255b676dd9b666e084ee6e35b776e79b761389b696e7c5021379b9d8caca4e292832a8c9c14a2cb44fb8c984fa6e384e66be44fb13e84e26b963276e79aea1439b818c8ccda35c505b4419059331c19e8c54cc33318ba23305b5b10c841a6d6631f2daa31b2b18b898c5c3220e462f72dba2f5652ccf23595947651994a2a0631333d84818c3ceee3ba8bdd213c33601048432138a52210630b1e08a1630a87c58c1ccee33a8b2d8c0c3260ca8041326cad20c54c9744b90892e5cc9a2e58c958bfc336053489321488918becb6e1f6885625e89118bdc7da24662f33b98f15267cb6a2678b462e062ef21588d18bacee6380859135bccf21224d6b35b8bb635a62e70baa2e33e791363e162df1a186e72b583150c6c47a120832e33d8cfa2cb43070c68a5a0c146c71b1814612146e31b98b2a1b862db0ce83958b5c56a18462d30a7826a0b962cf0c883958b2c2a20df412f04b81362cb62c72f38ba68b0c0820f962bf094858d) (ReplayFast.packedGroup 6 0x954661f01f87bd0b7c29a06282de978cf8e97841af06ba315986c12a05f66172d28369984ca7e0e5660f1f3818a9789056204660b2b08b89981cb22238660306291011d3c74e97fcee63c465fb3c48f0e1c08d320e188fa97dd07a3ea4f8b234807e1f042db3e282d997cc12e05f505b291905a20465ef2188d5224365eb3bba38d92ecb4a92e65e701a8109205c816422d08a27f65d705aa5d5978cfa641d9101977c06605f801e04265db1f68911975c85e23565d301c87b9973cc1e34765cb2168b2d446c2ca44665c78ac8379939cb5605da4e5970c792280888e96fd06a423655b2cf87929568a01961c16e0dc65672d2a4e5948cb4a2e2649b0ae8041923cac22e4647b30a87bd38dc8562434e2b38d8baa38a64432b18b918fccb4a2e363e72ba88f58f2c2ba09763078c18d658efce723c463ab30587bd23cc85223c635329d8ec98b4cd3623c5b771f688396d6cb422e25137196a3e544bc06a01c8a1d44ac0aa2a051271eaa459448cc1e3088eba29d8839446c2be010510b22388f241b905d441ce1a8fc51032d7a58509cc5a609c431b0ef831943fce4e94850f32a8a441439c3c28f250d730fa3bd433ca968b450c7178a56542cc98a91e50af2dba49942acb5a923448b0ef848940bc3be8ea457310b9b590ecc3b215c4f0310f9b751e7c3be8d4447f0ee847d0e0cb660e045770ec857515ec3b215e43f70ea83f50ffc3aa0ff44770eb84751e5c77a1e5479b1de87990f4c77a1e743a70e983d123dcb5e23d4a072768a0527fc9da27f438b2d983890decb660de43872d983852d8cb623c049032d7890123fcb5e23f48f32d788f123ecb5e23e43cf0e983cd3ffd02e3ff4f734318f71001d11a001503744a90353edd12a3ed506b44190693dad1063da4df34488df1412d122412509b44b9099418d12e4184ffb44b8ff9091d1360914fe744d8fe540ad02a44050a740a90e5411d02a41147d742c87d53d4d0b23d4501f43f901d3ded0fe3de4b9f4498b9d3ccd1263cc50a344990f137cd10a37c4b9f4338b9d427d0d62e74af342b8af1426d0aa2bc4a474288a45412d09e2914f734298a453ced09a29147d741287d5091cf7209140073ce80050fec3aa0fe65bb0a8837f2d9837d96dcaa22dfcb5a2df65b31b3a3ce2f1847a96bc02e16447a32ad8b4e1e865ab0c8a5a70ab83952e1cb6a2e1654b2b5a549953cad295363e32dda3e18fdc6868fd45870f085858f7c9e68f74ff70178ff58e3c3be8e363430eea3418cec3be8ce4cc72dd8cc58c5cb768c5415f0f0815d8c4c3be8c462f32dca2f18bac3c28ba4d6f0ef8d6d1edc7821ed47c31e087c1381c9ee38146c70ef86c5097c9f209744170ee841511ec3be11e4b8f2da8b8d2e2cb6a2e24b832da8b81103c3ba103440b0ee8409101c3ba1014a2b2798a29287c9e62874a272798a2521bc78a21b47bb1e087b91efc7821ef49132db89112e4cb6a2e447f31e187f18f3c3be11f44870ef8485120c3be12049172db8915243cb6e243491b2db8919247cb6e2474f1f2dc8f1d3c3cb723c34f172dc8f15164c3c216445970f08595163c3c2163458b0f085898afc3c28af62df0ada2dd0e7cb760e743932dd83910e5cb760e5439b2dd83993c4cb723c44f1b2dc8f191d1c7468f3646b399a4698eec3be8ee639b0eea3998cfc3be8cf499f2b0899d968c16e058a59f010a41a0aa8309966cb4a92acb6a92a659701c88d5964c1760da43a32dd83a18b3cb768b3658f2dd8cc6058820201082ba8c5658b2d581760d865870de8aea23d658300882958f9c29e2a88b5a0ba90be8f9657f21588dd91cc29a91c657b0198105902c26a90265772d4816e0a4836195ccb520d9836a0a4828295bc162010656b2db87da2a0656717585e681365634088fa190ecb7690e503b2078a813fbcfee40e64932daa491904c7ce224880e9049061957cc1a32e655b4228809067c1960678041955cb4625f88d1954cb660a6837d415d122415654f0ab81020c2654b39886863b2417305c8041280c9da280640b383a4095adcc7a32096b5951c7ce2044feb4418fea14b654339886863b0653f3968ec194ec79220265373e9900a18565333038bdd0b8c29a0b8652f04089be08d652b03382e91d2cb721d262cb2d9871e8b2647b1f6a479949ca7a0c2642f4168f913dbd02e3db506f44d906d510c0ce03594410bbc3be90b42db0bb8a360b665231c8a5056d9c0da6d9651f3aea46a8fe47a327987a18f6c9e68f6651b3208aa603587ce24f8811945ca5a944ca7e3b0650f3978c9e3ae650b2dc8e5a3c465070fb86158bdc98a8bd65034418fe98f3cb760b1833a0e846371cb8b6a8f3463318c8a7e18d64ff0a6a40993ec28a93dc2b62af830d93ccb022c186e9908cb7690864c72daa4c593bc90606f64eb0408c99939e3020d864e305d8239937c0fe03c8041936c5621dd5b172799b15935cad20c3502344b9021934c9da1e489fd933c06605f500344d9001932cb4a2dda4c7)) (q (ReplayFast.packedGroup 6 0x3648be634252f34bca8b24b4895a4b168b3259894e4b952f34c092ce24e92f142eca8a42e68af3a59ce9a2acf6e432672b2a2a729a29dc261279c1da28c4d67fd55171c287065454fff7f2a0fe9b29c8917bd0923ff85eda20c46aa20689f803a0a6126a031a26dc8282984ca80c68975c3846a5ea689333ca3cda23c4a6781688b10f9fc1a21c7060fb9ef1a20c5367fa66537da859e7b062d70c7a2d61c2a65185ae16aa2084a61289ce1a20e04612c9c6185ae16a7fb84d6726687fa1fa882873848e811688312684a6804687f85aa13e12f9fed872e1ca138850283061cb87284de838687b0f2a877193a035891e246a1da04a1759e19a1dc5d21739e81891e23679c85e680d622fa1da2463a3a22da1dce963a2a235a1ce872718848e72f68731288496804686f726a13e12e9feda1acc268d2665340190221a865eb317a651313cc4e39e46eb0ce86ea1b8a5ea0e668670218041a18c8faa17cada2df68070c8a576331819e1d6a805a16c74206768574388c8da14c08228a684f020808a287684b2ef8bca35968472d4a459a10cb3a5f3683f5f38d0659d683b2d4a7912b9cfaa41e8fa62d9818a1f3904a2b988f5a0dc32e0da683337ea82f3078e25a0ac58a3808dfe3c468273898c2a28768232c08b061bb681f29e82c2244a81b21980418f6cab68f668172ad8849a04c48233c8ce63775eff13c9efda03c07601f8a1d961cb520a4a585a02c3220da419f9f5819da01e30295c419f067884f9f5839e0e682c221368039308f190dccb528b3a7d60c88a5a0b0839a0d88a1e04a807e010435f0d78b060dc67ff04a81b9938c9a693867fb1bf876d900cee6900658f05ba58d9fdc19635b50671e487ce2cd90659fcc33a0e667ef2968a7a21141a31fa81a224467eb3c994cd9f9cbc638b656f05ba56d9f8c9be08e63cb0cca3c99f7c70a0a8a2d60c790123eb83899f6c2ba8b667d70aea2cd405d0168b554bb3ca94b99f4c4ba1359e699f3cc8e038a7cb3d490e1530c58e1ba54b73c98f2e53054ab52d8f2252a67c78b5a79e96e649b0b0a4998b4c95221487ce8b449af2d189ad9f0ca922a994859efcd4275867bb9848b8a9edca56296a4759ece7b250166132c18b021d0a6129eb67b33c893f99ebc7423c45067224a5be419a7ab4158e8a20267372d1a7359e9cac226e8b91416cb5e1f3905926bc9ae2e362d70a8a2d59e8c32621b8b2d9e7cfae404679b064a7139c483899e5c3260d967930cb86fe0d962d71c2a2d50b7c7ce0b7678f73584a2856678b2c08f119e1d8663c99851960e5829e2a78685184ce725678b12384ba12d9ca19e1c49e1289cc5960e5828069c5e12a9fe9960e58271684c27fd678312384be12da18d9dfc49e129a1f9960c4961249c6972ec48e12e9cb960bc24a0b3580f002a5815cec082551cc2e0f9551b5ce951a1ca8716551551b546871a5c6573b557870e1c9951d5c7d73a603982e1c5971d5ced55e5ce870a54a555f1c787061c8955d9dec00e00b829593fcb3693f411b0a6811a95467770218f41970cb3e214a55a364a5c10b7c0d20b767732cf8a059dbc82e2068a819dacc523138a819d2cb3628167473a28b959cfe74a9cf85b29d1501740590919d9cb762dc87559d2df929d29f61280c792280676338393a99d7cdfe8af675b37ea2bd9d5d4063c993f59d4c6ea8c486e19d3c00e120674b16a9ed99d1c5de7ad673f9cf9f519d0c9922e3673f16e9ebd9cec0760a5673726a8b8d9ccce0e529672f6fb9ada0799d458f7c7da26288491e9c7a60a4a3dd90dc68290d672b3e7a6f553cc66253c67272b38cae20e67230038109925c682925671f2a3a5c19c6c54a07e50eb33990e99c5e6d25bb671397d88fd94ac67294a670f04c84819c2d0023e1670726089159c0c0a695e66ff1e28b2d9bed6ee5c08f265bf66db1caa6d99bdcb362df66f3356890d9bbcd5a3c666eb312a46d9b9c6829b8cf123c6a53e3b28ee23b78c4a3048bdd9b7c71e9b6c1860e166d791b8f0d9b4cf2e5bf66cf1c483819b2cc269b1c07a0f966c3307a6bf3368bdd427d09e41087959aece72357a6a96e4c00e6e466b73b986e96e4cb5605a9b91989c18a98988f99acc18a0de66af2d58b2d9aac73e91b8f11988c31e98866a703391359a8cc221ef65bf2cf889296f89fd98ae62a0de669f2ee8e259a6cc2a1ed669721788e19a4e302010a68f05a83619a2cdf638966870ac810d9a0cee63c7667f0ad831599ec7da24366770ac830999cc1020c1666f2958a7e0c2666b01f87b9999ca7e0c3666330a87c1997c18a0e048f31f388f1996c0861f066571f08c22237665302c8415993ce927dd664b2d5a3020d966031f3a6018bbc9828bb66473968ec9990c2ae90e8cc6906663f3968f0d381c582381663b30c8f4198dca7e0c5663341e90c198bc2ae0c550bb2818c9642e8b7d98aca3e23d65bb1c2831e96e659f0aca59d989caea0de5b5b2ac9b591d4c7520e564171e48b3e9058a01988c71a) (ReplayFast.packedGroup 6 0x9c95d1b7478e8a746698b7309cf21269c9d9c9c78a1e1a6f1920db426e9a026108a0d579cc7821e1a725219e98a3ca8bde2198d761e0801a00f8f5e4c6a482911a61292fa4a60c88a5a0aba7924a0a2ea4a783620d98a1e46892be15a86528ed92fe09a9e720f992223478766a1f64832dc878200f9316396a406164a4829cacaba2d48a1d920d1d64a092fe38c8a8a2cda72a2b58ace46892da09a829a25990ba9bd9dee169a4819cae72aa6769a32ae8a1da67c9ea00f878600a8a823b0868a0b34f5f3ca8f5da66cad627a878639882b62a04f5f2f7801a00f93164c68f5e38c82967b9c68a2b5a53d3d7cbde00fa4061648b72396878227a87862ae8b520a28a829169ee61a0873e3d786317b9d1a290192be3969282006803e00a929e0b3856a19487420c89f4e3c6839a3aba5ea0f99ee648269971a2a44d9cac6823b0437f9ca837d752c18a752699377b85ba777698f901873e165687715aa875a62d30a2f7698714fa155219cf2e4c2419b066886624468f7a3d8d1a3378f0da55c9962e368bb2629b75692cb4228746a728587c11a8c6a62bb86a168fcc4a33a8bdd686cb4a9315657063932d4d6d35a59581864d9535b064818a4d659ff04f99e733c8481605d8166799a1a12d99b5679c49267f581768f99be1279a155e0e95668f57733c896f5557c00a007817d553d9e655384b61349a49553d9be13199ed1f1c07e30887c5546cb6e2daa8b937ccb722dd951a37c954e557871260557275c997825dd8f225dc57833c98f2a5e05257495925a2f75aaf1459aad553cb722dd8df2557951a553697b11ea3ce003a979653cb6e2dd8186650c18e55d591f647994264c84d2653596b65a9651a60c1320bb59a366899aa13499893c0ccfe2f743ab0ea8f01a5fd92667584226816703085a70169bcbb61205a130ef84862f2804167fc48e67559e76a79a3e12f99d566bd9fe66b99e61079a1166bc43a11499ad67fd9fe69b8426673697b2e983e5666d99a662697704c8479666d99a1239991a5ccc1a9b15aab66299aa12f9999651d9da29a8a6e29c8a4e6aa994568ada2a64d84a66535a2b12884d668a696f64c99b612c99eda5ada361329a71a59cc5610269630c7a551a57cc1aa56c06e0f9591fa5684d61339a9d645d916673991e1159a6da56d9d613699ed6aac4d66aa6957649844667567879e198613f8d31a3c99309056c15a0e943b33f883b1a54c18a65459fba549a3666f841e67e6953a5499ae11099fda54c42a10699cda53cdee09085759d5cc56029841564ae7564ff579331784095e2cf265e357275e4978a3cb977d54cc0b21014df32dc8b76546953237c9725645d916119844e679591764a8452645694b01a810d646cc563d7460f183a94ea529a36107844e646694f18399be673842a11699aea4f9915a52c41a110844667fa93e647591b18399faa4f9919a51c0a610369430298405a4fc0a668bcc56103596b5928f2658d54e30638186538595b65a995a1499a2d65ac5121439969056c15a3f04f5f103802a2f7415b3d78159a4ec0a6a4dcc5e103693302583f95ccc09a1489731343ccce35f8d0d37cc70a5d04af337c8af1534d59e56e871a534573331183f5546cb722dd9519547cb6e2dd951e5cc818a4dd692f04a81b5a4acf2663e692704f8d6d9bdca8a9bd6923323a91f4298fd5a46cc5e8d0460f1839a6e68d844a67369172b58ec9690c5c6173a07d183c60e690845266f460f110845e679460b1838a4218269132b38ad6044582f0bc982da43c0be02c8911a42cce68e34b872b28b85a41c7ce24d88f5a3ecaca0c35877a3e987624d98ada40c5ce168a011a3fe8fe17385a281168ff81785b688c586b256986961cc92e24e987161ac9422599869a3ec92a2539881a3dccda34668f320a8c1601c87c1093cc0e3078eb904ec24e04e80413e7ca3228f8b7e3e7837da3bc2c61ce839da3acabe03f828e0c268e70a28b522af8a1e2868c2a95d836296281621ef81029678309a38dcc680684d687e68df01c8c1620a87bda22cce6872cc2634860f30fb872283c616719a865619b941d84fc28a28760af0ef83ba0f0a1ca859a0ae13ba13d6dac5621db5067253906556fd5d231d95bd6d0db6a11284321189b416dae88a11584266da688ba229b49a36e0321339cd5854e152862a072123a1f5854e15212484b68006153809849e85468d7a35a07274184ba87d68d7a359cce12d9c75a35c4ce130a025a34db367bd84227b3559356596b656496f17d6c06a0445ee77ad9ee61099f59737c9123595c9ba349cde85884ce7265cdf12784a273768d37fba03a12a9c61a33e8ce81b84a274068cf12a849e71c5cab8619caa1339ffda28e8cea289ca21299c69a28c4b2a2868cf742a076128a18da32e8ca12a84ce80168cb72c849e71e68c7081821e24468c3109843280668bf36ba3c1a2ec8c227361eb852a01e127a1e9a2de8b6a2ea082131a065a2ec4b612fa26da2de01e88184d287a68b3))) (q (q (ReplayFast.packedGroup 6 0x18c8e6a1645427040a7e14c8d4260359321aaec72a7556ab7022a63999ac7ba99a80860d75bbb897a5d26ee6ab319b86625e86aaf1549f41aaacba62ed8cb5aa9c0820f8698711a8d06a616aa304a81b1aa7cba62ea8ef1aa6c2521646a97101840a02ea3d5aa4c40e02e8639aa3c82644b87bdaa2c3422cb58572ab829a0b9582305284852b6e33e2cb489b3398485225c8962b68899602d80a1c6870a608580b61587266026a031cdaa022e26a8703185718eacd7631e95bd208c8228ea6a831bb86f21cba2bda9fc32e3b986eda9eca562968639a9dcdf63bc6a732e98bc63896a6f0278105a9ac73e8ef6a67a979f75a98cc2e9b16a5f78182d66ce42bf18c86420af8591a96e8229e46a57154a219a94c59e79f6a4f39c8f19a92ca4e2cb6a472dca33e04c8b2e3b88485a90cc1e3088a29a8fc72e6da6a3b1bf87366da6a3704c817da8cc5621dc6a2f0f788415dfd77e1c6872a5cd577f61587125df6a2b26689156facb526c59be9a89cb522cb6a231cf876d6b2e8266b26a1f1cd876da15cc329b1477f1dfa855a86c7368bc6a171c4a961a84d81a03493ad9cce73251c677309a8e0e9dc6a0f1cd8769a7ae9ea86d6a0b2c88f0d953e6429536a070c8a2ce0e6812a0926a03295a5fd9ddcc229dd69ff029810d1f6c91624787da2755beb6fa8a29a75e9da968492f2afa9d51f8c7e224b62b7002800e06c62ab214818a0dea5f623d5ea38ad9ea227ea2a9902cb3e90269fb0a0829201069f73419859a7cc132010673b0d9a73a0da69ef80a89e28555d977719d7e1279d95a7ae1763a4a1bda79c78627a8a819e8c02e27ca7a1a78e3c2303a331a27d2262afa47aa75659f296a59d999e89e949e52612f848e86f652788884a685645ef17ba77189dcba62ed8cbd097c2aa09762672928a660c35e97295a665705cb022ca8361702dc1670184be7025e63164863d4f7e1ee88089fa798508b7a5a26627ea275258ca52949492f212883e3058f41202c09e019810d03bc962256892e4f740eb4228809000c0ea00080eda3ac95231da41546ed226a75a8ea91e51b746d91ba01069df47491d601069db0ac80fa0c269d70a29ac99f9cba69f9498f263a5d92e0ca522e069cf09aa559280cb260e442c32cf8a01092c2c20928041646c3ba64662d715aa2d59dfc13e11e652b2aba529905ca8e905655b2a3a559448cc0e44866df3398d2161dd86a61d5873250987142ecb3642e5a431759a41278c48e9df47d70a8a6dd091c9e2091477f1df87d5433c65243362932dca291a55cb4aa5546a730a86a5a2fcc4aa2f582f028982da72c06e8d167c32aba7c1975cb5697547530b1875142ccb7242c68fb0aba2d9692cab2692681b19f82b6a3e491b24689161faa819a6fce6e399a46e9148f15442c852442671b034a719a41c2ae0c5a43a93765931e08bd22eb8b52a6f62a7214a9058a4c9ea1e18ad63968a814c1c70a1c492353d7cbca2f48bda2ef8bae2198f264c449bb1e092262f48bae38c8f5e4c189ba94453071bfa4da1e092262f48bae38c93063d7622f2d5a591884e9ce88485ca177a05d884e2528a985d281d4f5f4199a1a1e092262f48bae38c801a1e28bca00f878600d83e6a72a9da1588482a75a2121638f5e0cb86f22c0836a085821ea31a9b24c592f288ba5568a4a09616a9281884e9d61da87824898bd22eb8e320ad872e88489ba295830da75cbbe00aa9da1038bd200f86fe1d7859218ca9d5a76c7824898bd22eb8e3200f8bbe00a87761bf859226ea9d60ad830e1038a5618f69d71e092262f48bae38c8f5da74d2224ba8d064c369cf898a0a6170a2a5955e5564a069cb2ef8bae32f9b4232d655738392fd944cad694462132f4803e1648bbe00a8f5e103863d3d7d28226e8bae00683e62f4803e164a2464a7856a4af49bb1e0922626ea31a4198f5d4c1cad62ef8bae3af8ec229fa4ea32e4f5f2b5868a39f82622f28bd22f68bbe2eb92fe4c28a8a4ba8f5e3af8ec24c38c6e32b8a7e4b6831625380c690550672f28bae95592d634749bb4a08bca00d92221218bae00683e62f28bd22f68bbe68688664c2878248992fe26e93161e08bca2eb8e0e3c9930e4c69b421589d1e4b692f64b58d2a4baa89e1e4906612ea2114b5c7821e28b5605d89b223549bb2a28a922a393064b5a4ba26e69c70be8775a6dc1520d766b72aea845955cb56a6d613f1bf832e1cda6b5489cb5284f521b1e0878a9554b432ac8b4291649bb1e087862ef8bae2b089ba32d8839485d2164898d364866513944a44da70c68a396a915a6fce2691669bb3bc8b2da6dc7821e2817623864838919e921679e316decd622475b4326fa9a515cdb4292085727f684466de69b31e087862b48845a33e7ee3265caba339ca9a6bcdc60869b4285469ab0f1a8a2134a8c9997c6d62cb61e34b8a17612fa1414b8c48e129a1e14b2c71a99752c74b1892a25392c94b1d2e224d92c584fcabe84f69a71e08786a67c1022b4883d747c99a) (ReplayFast.packedGroup 6 0xb1aa04a88e85c288d6c6bb1aa07e167a259b1ac59a16aa061b19c72eb046ba70c183160a18a6629c82b2ae966ff2dd83229bf6c6315a864e83768770f2a875b17c6fa15a83ca80e68270a1816e0d74a232af8b4ea098a21b16c67e93e649f2ca832692766e71cf8e722aea6e5b15c322a02a61a0e468bb2958a763958e5e5af8caea2e898a3af878297b8c2a4878bddb14c3ee14b6c4f3c997ed1fac90e24587ea06c6c4b31799e6b11c01e1036c432b58ec1b0fce32a688e25b0ec09a13c83f5b0de01681684327f26c337ac9eba1179ecd787de1e16fa061b0bc3220e668e3b0ba8e212d84ba74268e3b0b9cd2133a8e1b0bc4d213584be7316be3b0babe271784daa386be3131abe1b0be02a71e84c281d6c2bb0a844a1109f71b0adf3e1149f2dadededa77789fa7b16a9f33da3cd9c6cdf6aa78e316ddc97a6dd4aef27989ee38c4aeb25ba719290c96aade4a3f391865e94142930c887329f686fe9e4a73aa028292a81490329e83910e0c3860e08a3e2908aea2bb890292c8b61b09c946afda9ae28dd0b628d61271c883ee8496c233b98f0db07ceae304a69e32f63930cba391b06c04a2f9888a7a4c8021e55e877a19e921779e1db05c68aa456c131a28ad60ada2de8fd8e62952a4963f4ac0fa4f863d33eccfa1206c0b7b9a9c23c48f1a37e8c1268f6b738ba8f11aa4c6322ee8e6aaa44cab0cb816a9d44ca332a8ca291b4a370e1838228dab71ae0e54a3b08c12b0169db41ba2b2ae069af3eaab6241e8a3223f6627062a2b241babb61c08f1a34ca625449ce1e2ae9125448cace448674b2a2a749381ce6a38142c32a382c1202c202202681f2b4a9d9970c21ea6b493b24ea5c12b9c93e2b966ab0aea81d980c93e98048172a3881590ace729aa6413249a4114b2eb3e90a4f5f2de8f5d3e7c71a0c7818a25192ca3e7a85dafeca9a25a818aafe6c0737e8e318d4ca528d4576306281865d86c03317a3d1affcee698f6bfb1f3a85dafdc946aed6bf32199311afbc26a42e5103251818a2a690aa1f390b6a17906e4406beb27c8295af9cc5e3596be31329c69af7c03e00682954d2d34a0349605af0cc1a3fc4a17285abc1af6c6ae190560f3078e314d3d34e034960daf5c9f227b858daf4d8063ca97f9af3c65a43f6bcb52f8f2a53354bb52e94c9644d9063ca9911971cf622b7a5c5aefc0ceaef6bc72ae8a21af0e5ce23851370369135aefc65a0ba6bbb00a80361e181b22446bb741ba2b2062a3e70e1838228fa3e5addca9eadd66833b9832e2dc86ee8c9a33a298a681aecce0e5c46baf06680419bfc9ea9bf6bab24d96d5287cd5a2876afbabe98cdae9e3022cb6ba323888da21589d1ae7cbae2f48e2dae6cc2a2386b971f2a6f1ae4cf7a40f670721589822374a1f215a7051ebc7ae2876b8f06493e9ae2c8c222b890dae1d0364376b83062a6279898a3e23f66cf0c7a6cdadfc85625ea679adec0d207e6b7719b82e1a17cfaa8ac907a42da85e23d6b6b2518b3a2df90b68ac906eada6b732b78b7dadbce721cf8f19adac85298ac18a98a66ef39c873e9bb6b670dea6262b7906e42da5b5ad8cfaa8ac907a42da8619bcc856260a6f19b3c1869b36b5f21590b1ad6c99a9bc679b1f3831e9e664ff09aa4fd902c66e9026b572c98361927ca660aca49d98dca5698d6b43054ab41ad4e9be3c46b4f1299f0d1a9c0861a96b4b1359f4140ad02a3f5647b287a47a2866b47020a345ad0c22608e818224888f5acfc3c20ef86e194dc7ce249880d941c2a21c7a50590bcc22307a4598b2c2a21c7a2ca0fba5350b9c2e690ba545ac9c93a1f38192ac96b3b2ed8d1daccc32eacc6b371cfaa31accc6fe88b65972d58b26965a301acbcb260da6b2b2f38d1dac9c71234fa711a62cd02a6284b2132a141ac8c29a8b98379958e5621aa6b1f26c8239013c04e0f36b1b4fb93c61e493d9995e65623557675d9818a4e262ab8aa8381ac5c85626188ddac4c0b206c49ff1e489fe23c6b0f9d08d5aac2c9922bf8b02243ab0729d8f0d23cc92623c64e3040a4e1ac0d80e9796677a398abe0a292260ca83261eb8042937a6759a2e8f22364b832d1897e2e08e351eace2a2c88b029a287aa30788d1755c1927556aff26f8de5abece0e5f66adb489a89e0a280720c149ffab689fdabdc79227fca922cf89fd97dc18a214a5f5abccad20a287a6a7692261e0a302a39655b1f3a55994ec95294e65f70e1a5f6abc486f33e886d89ee27a2229d01abcc93223d6aef2988f0dab4ead25fe6aeb3d881f9ab9cf6207d62ab8cb81f528ecb66214818a24ca2aa0de8a3a4268fa18c9e3260c64cb33038cb1ab8c16205b91193c7ce6e3c74c6b1fb8c69ab7d0421e6582335b98220ca8b2dab6d07a4236a2b356aa299a7cba29a76ad789685da8186ad338398e9ab3e3d610563332e8a33139ecbbe2f48e7aa7969bb2f48bca1e2a9b9ab2cbae2ef8cb16decbbe1e18bca1e29b79ab1c7561da6ac3002817daafc12a02781b19f8c642)) (q (ReplayFast.packedGroup 6 0x13284b27c057ab7c884967d0579f70a9c4a1269c255c3ccc695b539f0f78a254e4e89e1ee527b41c8fa28f952732d4836149bdc163c45263979810a019836144fed4a0b0408b022a8512d8c67e39c8641224c7ce214ab4222441ab96a82ae8c587020609a1a06aac4e313927249b97d6990970e4e7a4a6a3ea4465e797aa5fc8e4e3b68d422d8913e940ac52573514f1f3893e23f4feb2c6a63d313ed5696aa8fa9298c4eb5882ae8c581821c097ae5c497a23b68d4239395da3fa8b61313ed5e68682ae313914e498a4ea1a2a0b249e4c4fb57ac4e31392669909391313cef64ea8ad2b1382ae2dda4ea040a642a6c8bd2a79a4a61a28c4db58c1aa5f66d5f1fda5aa1d0ad5d947ce5a9476d5f5ee97fe2b5ac4e0aba3161a28316027a94a90ead65b56ce5a3268eb9b13da1a0aba446a65ad5a0ab9a1ab57ac4d9e8c80a0d841af1628bc6380a7a106ada1a0aba31606b81aab55ad6249c926e906ac4fb13a9965fa6d630aba31606a81aeb58ad6749f92829066d63b55ad5f3c982aea6597fdb56e0b26006d57601ad531d0a5a9b53c3222dd89ea9bf86b6a6e6d4b421906e23c65ff396a5fd1d3ce5a1d36d4701b8305b50c26a0466d3f1a38771b4ecba23128e323ae6d370dcaa06a026d332b3a569b4bca5a9486d2b2b5816205bad2603ca4de90682aa9136d279678315b48c1762d583229908361b47e676abca89db46c68a98dac41b45c7163508eda2d8691f2b3884953acb56acb88e1536d4da1c4871653a54db536872a57e5e932a0881e0c55ddb0f083ba18c5dd73ca9635774c51e3be95b9773cbee7a443f70fda91e3225b0b24f9b0a3709dce7755b0b7769dd22009b09773db022009dcd3c7c40a5e48f1db44df027cc849e7ac6b8339886862b5ab81af5ebd68af8e022cb6c53150ac5106bc2b206b6d0f8cf8ce68eb8485b42c59e8926d07009803206e6cf7b3d9541b40c9ee1646cff029a949b3ee5564c56cf75628e0e55e6cf370a81ce6c840df4118f560376cef0ac91299d8e7627ac415b1358bfe0566ceb12c9fe9acecba2ace67637c084a270a4c074ffa7624fb404f301804dab4ead26416bb3aec976d5c6c69a14086065c656cf34e8d425b36ce71d2ace3aa7a8923c3663323c8a9a2cea6318e9ccba32d8e628e96cdf0818391278ecde9e089e28516cdf806a0761269ff5a3bc1a6a3b6cdb36f8c99b35c0ce2a5a2e6a58649f2af828aa0e92269098b520c1830e0d7a76601ca49dab5c7321ce85958a7ce968a75e8711384367f350c77a190c6ab56cd3177a035b33c5b2b1a622788985a6174a039889e04e16ea2258a7ce8e8a76ccb094a2be1cb8591adcc73e39cab728fb4817255879220567131f3893e062a711b31ec163049ee5a8bc9be32baa2e15c46bb1ae8591b30c6823988639a81c076a8164771cc87698eac7420aba5a60e7a476295a3a9b21ec860e76cbf39886820adac42b05864218e8c9e1038022057663398c8b7d972e5ca2f76cbb02f840d326e3fa3b7a63d03ec2b203e8c99b2de77a60381b991ecd162f7548744ba4794efcc0e3af509f1de909d4d2ce5a3c64a1ba908a2a28688ca2ada61d3c0c9ea27b8b162c68f01178c5e277d9f921759f65178c5e277c85ca78245e317185e27de53234c8934a03680ce4ef53234c89485b2ccc161f06caf21e87fe1e54d832b28b9125dcd8225d676f74e9ec21439ead25dc8ee25d5eff374a76e330462b296862a7bf6adf16d85be7b6576b23b8efa5da5eff104841602e8a813eecfc227eaadd343cdca8f043a71348d0e3ee83a513dc4f67d19efe75844f713d84fe1489ee113ddd4613d9d3db23c01e003810d88ec2fa0d7604bb2395d57a0df321069eed79de04a88e9e7617785aa7a0604bb2ba04a81f85be80e604b16b85e28126caf7869e2216c9e3179de23a79d85ba7a6623b17985da16da2399fae7ea53168cb007800e04168a3a28a8ca13684ae7166cab0c08836045482f3ad882e3306ca72fc83cd2e6c5fa2e66ca310783cd0e1c1920a883859b5cd5a930a6d592bcaaa92b69070ab8316a41820e0ccc3320e46ae721c89f61e4a66a6cb69db062a9daab966870c3a6860c151bb2afaaf299d91b9b27c28aa0e6c9b1f78845b25c036006817db24c032005817d593cc2a98756472b38ac62754863218891d577c02200b81b9574d5d65748f22577563f5928f2e590563b0a2830558cd63a58f96323ca964d58ed64658e8f2258b56473c98f2e5916c33a2a81f5b0aec2ab0c4b9b3f28f9aa4c8b9a15d6c8f5778f265736c8b7da9f0a1a69f4db21cad61a2a3ab0c5830e027806a04e60b38eaa5a93ffe0ee82c84ae12784aa3ff63ab1d097ee5eecf2660155bf8ea95be32097b93fad13e15083ee3fa6c8337e8589b1fc31e0a8870a0e262ffacc81762d489e62dd8322331a58aa7e8196217a2feaa78b2db1ec09201281ce0386c772f98c422018d963236c732fb83aa1e590363f36be37af848e7c368e3a38abe1b1bccf61216c6b) (ReplayFast.packedGroup 6 0x1b0815d09cc4a63408bfe12f9f021359c2615e9b1e0f18f4a3e0826e7c68dee173805a0858e5209e827233584523a48d960f38fc64298c8a30e8c42a519edd09ec4a61359c263408bf6394835a3e08dee17383c63dd8a2a27e97e109ce8f220a892e045426f37b821609b8e52173805a0198e162fd83c609c817e09e801e38488264e4810909cc34a0d6999221c88b62288f762cb89fa3fd903e09c8f7a7c182761b08e0208f859109bcdee173805a08580666648e162fd83c60d6834a04b817e21c88b62288f762cb8df6b0f8c12335845219e83ce008823e3ef8fc23de904209b87960b487f6498412f0d6999200b816a04b8df619e9f1ea378c12b0f467b37d85ce01684520f38fbe407875e1bf9f121648e967c185f619e4f8312984d67098d020d38bf515ec4a61359c263408bf63ed8f8215e4fb712f84a67c08d021d98bf53e0c3c63d282d6173844e09880c60c194193ddce127b14f4b7ae84a67c24f4340d90a61e58d06323447311c9c3670984ae7124ecf7ab9ed212b9ebd394df2a1299fb9385d98e12999a5384dfa21299f1537be88e7794cd77c784a67eb4c7301f87be6c58f412fdcbf6134ab4d2fddf221279f89284cc420fd457b0d39de5012c04e28487d21d98a1215e84a201387d20129b1e1359f222fd9f2a7c28e8e1748c722558ebd2fdcc1e2828d2634a8dca36d8cde7c79f2698f87661d79f0a7c4a3c61149dd27b74a13012a86aa729b3a12c9b1d15ec04e1f49eae12c9ed215e89567b348c7aa69b9e0d8457b12c9ed23498db61d99eba3a5857a1afded61d79ec21448efa4e1934a4e3457b12c9ed23498db67b581561d79ec21448efa5d5934a5d7404b013857a1f486be12c84a27b489567b38d263739eca012887f1d99eb904eca763ae404b20181ea3498d7666299820128e961198b9643790e240d8f520388002b1e808e02582d674e9eaa77783ba21f9ec61e08c22021a77634a813a284a35921fc04a21f9dcd1afc57a1f4804a0139eae1359f222fd9de61af9f2a23189567c748c717984563a2aca63f190a63498d763738b962019f191afdde666399923078d2634a8d763728db63738bc63379f1e7c99f1a2fc845630f880632390de3edaca617385b67c29f0623186be0964bf715e9eae1359f22031804e2fd8f4a7c58d263728dce7c788427c6880221f81ea4ed4bf7013857a7ab84d67c889567ca857a7ab9f1e3a28bf67c28ebe1748c734e981565f24bf7013857a1d987d1255cdca34947d31f49eae1339f0d1f4c4aa1289ebd15ecbf615e87d2ad1a86a2554c032f18e31255c3da12c9e06aad9fa20319fba8d289fa30693ee25581569fb8ace0c2961a03394952fdeb463009f0a1f4aab67c580c677983060b583da2fd9f29300cc021d9804d300cc0211c4c333fc835d300c152aa9835d15ee86a15e4bf727e93ee055949515ec04e1f483da11c8fda8d28c32ad1876615e49577ee9fa22559e0627e986e05593ed15ec0c60c1857a12c9de67ca9f1e7c282d63a485d651b457b0c1857a7eeaa667e89e0627e94a11f4c3da1f44a0ba9c8d29255dfae2009fa11f4eb466fa46177c784aa7e1457b7eea64e7eb447311c9f2212a9f8911cc4da12c9f0d0fcc3f27de8e967ec43f33a38e8a7dc404f01383f215da86a11c457715d9c261239c1d15dc4ba1259ead0fcc04e11c9f0270a84a2a1a9eb10a9eb862e540cb3fc954638cac3e282a84d013c4720a9999a0fc80ca15d835a0d2804e4434577b448492af8404f032835a01340cb665848e660404f0d380ca308804e7b1848e7ce40cb77a848e777404f3078c0e2f8805e0329f4a7ac9f3e179827a6c8845601388023ee427b27e85e6017806605fac8ea3287f60b4a36aae48279032cd260d3aa423088c1e3038be22ea848e7b39edaade93ee15385766c6806605fa5f2032802e16f97d67ad45770178d76200a36a41090e29d140cb0d3aa423088c1e123ab7a4fb853a1539eda3039ece3498d762f88baa2e9817e97c811e04a9d3a0789eca36c9ed63a28cd630f80ca3229eb643686c2428a2c23bc43f30a9999a11c998e7c09eae12d9f0e0d3835a0d29de6016a35a34a8be23038c1e3089f1e7ca9f1611285e627e83ce3ef8fc23de904209ea36a0b487f6200a5de6c742a79b28471032cdee300877a0eb805e09089fa09d93ee3dd8f8214e88e63e68f322e790463b3847615d82a60fc8e521f48ff68da8e121a68aa6032895631c881241390023a3861511cd7aa5e797f22fd99aa6699f220eb84921239f8a7b4834e0d6807a781a5f205f954600b812a7ee9bea82c9d5e98e9f5e7e8824237b85be1de8c0227e805e4fb82760768f763e09b3a3e690463b3a95e15ea36a3849fae11c8c722e74bf713184be1269eae6649f0e663807a0d3835a05fa5f200b95467ca8bf682c8e167c160b31b08e021644e177799bea7ca8e1698e9f155fcd7aa5e79f027d084a60f59eb1385c9fa0178e155f5c6c21644e170908dee16f8e155ead7aa)))) (q (q (q (ReplayFast.packedGroup 6 0x4bc4360b58242168812e40685fa19d412f04b9d3a8e69eaa10d8b9907dc05a017808a12c9c1e0d3826d04bc3ae04980923cc405f00180e209b808a12c8fda711834e01e95467ec9f72031878e78083060b585d627e83f209c4007038808a12c8006a729ab2a5c9b35001c05a022849a12c826e03883c62fe8cd27ac9c1e6c69ece08580660018836017aa6e0d3a3feaaf405f01680e27b3808a3348bfa09b849a7ac84b2707800620c9eca21e87f601982161de83ae74e812604b80a204182f20ad82aa777a7560179eaa1e5809a14190322398f3211d82421a4a39e7ad412f01680e27b3808a3348bfa09b849a7ac84b2707800620c9eca20d8f4a04b8d9a07d834e0c341f7085875e7b08066041a7020089eaa1bf85fe9f8982504bc0e20169ece0228cd22fe826e1269eb212c9c1e0018836660881e6628a829da9d3a20c9eca01982163408d7636f9ed623b85160d39dde7a581f60179eaa04b8c4640c90a23524007019821666299821de83ae045810e202802202380a60ac9d3a0d39eaa91381261419dde7a58cc20179efe35d8dbe7b29ed623b8c4635290fa43d8f3e00190d23f783fe0908dea11d85f27ad869216540e309b808a12c849a01680e2200826607f83c70ea83d68d1806e6ac43ab1d99eb1099c2660d39c1d099e9ca0d39ab1091cabe91641ff038880201681fe777a9ca6c441ff016808a12c826670780e22009b1a1fe849a7ac82463d29eca662998201787f609b878e0ea83ce07f85a27ad8dfa0f18e2a0fe922697743fb6c68a2204543c737e80660d6834a0f188a22cb86c2164858a008a3f604243c7019817e977802e8fda38907fc4b270787fa200849a7ac82466c680661fd8cd20f189f638a81feb23817d0f4de96a4541ff12c9c1e7b288be1268d928c79c1e7b29eb209183d237083fa9bd90ca3db81fe1af43fb1bfa8950f4d3a25f981fea2aa6f50f3ce963d243c770788026c680661fe9eb209187f60f181162b5a6850f1c7fa2008bfa1e397de4e99a4a07f97ea3da90c242a8b3aa2c8fee0f443ab7078c6e7b6ab7a0ea4267038880209b878e02284b20f6826627e826631ba9ca6ac9b260eace9217582763af97dd09dc35a28a427351b8f7e51a4267a729b3d091c2160879b31038c08a12c849a01680e27ac83d670a41f708580a69c0841604382b693540e3022826e03884b207d83d68d1a9ca8d2800a6ac8ba21039c2210f827507dc4b20f581f61d79c3907dc502144850e7089c4ea469bed038c26e02284b20169c1e0389eaa039826607d875e9db41f731b82461038c5e1d781f5091c78e002801e029817e0879eca210887a5d141f77b081f60399d3a0498bfa3349ed635e83aa2218876091834e7779ed630f9ec207d997e661878e1de83ae1e6827227dab7a0f390da4288b9e0f18ed635143cf7b58c3e3218e7e38a43c70eb88e64288b9e11d8d461a6869e3bf8af10eacbfa1e58cd2091c24640c426721c808a016826e12c9c1e2fe8cd205d834e1599dde35d805e1e5904243b8d09091d0a243540e704a8206ac4a4a654c40e302284b2334849a0eb805a31082460999b1a10f80e609da33611b850a14080e1099c246016808a12c9c1e09b821621f84b270780663108c6e1e3864a10e80e68cd9d3a04a880a027aa6e05f8ad20d3a3fe6dd81b5091c05a02284b2707826e07dc05e0d39ddd039cbfa3f38f423f540e32fe877a02583aa43690de4388fca2e78f3240d8f52a4c89deb2b9dce1e680e6038829e15b8e4a34188762a5826607d8f623da906e09188fa2b8877e29143ab0258bfa1de8c92323ac763419dce42790324118e3e3f28f323d5a93203980e20a7856e19881f6184900a3d9427731088020148bfab1c83aa341a92109bcd02016827a3b3408b0f19f0a09b9f16022805a7ab83da7ca8bfa1fda3460f5a34a0028012020806e7098ba22ea8c1a7799b1e2229f1e27e827240c8fca3e682767ca83ce10f9ede10585f2187a94e7c143cf57087a257243c709b808a0169eae19283da7caa3468d2808201b8c1a7799b1ea339f1e17584660b5941909ec3d611c4273017a36909bc05a0f79ead022c05a7ab808a3f69f1d022c05a7abab4609b9b1e0169eae0f79f162009de60f59c26222ac1a40c8fca8d180120f6a34a7ca8baa27e8272022827716f9f0616385f21879ede0258c4210f83f9022d7b65ec8b4e02242737799b1e7c283060b585d6518426f016a9ca7ab405b3408bf612f84a67c08766016423f02882f6041412f0198116a3287f620a817e3dd88721e5405b0f18f4a12f84a67c084d6709857a6c782160198bfe3408e162fd8f8237b805a173826e7c6827204b8f7621e823e3f090420f4879627d87f61fe8e2a7c78eaa9a1811508fc21601983ceb2884527b79f1e9d580a69c082b604388360c3412f173805a04b83ceb2884527b79f1e9d5a70293da8f104bcfbe3de8c2a173805a0858066664835a0d2812e05f88aa2cb8df638c89f609d823e0909f06) (ReplayFast.packedGroup 6 0x85142db04b868256582da596812e0ff8611151c79290443ff2b58aba2b38a86192a4069ed83fe5a596ae54396e651487060c7ad410ffd436598966654594ee0ff966a0c780da8b9a5510b6c12e18484760b6965911dcb725e48feaaa542db04b8612396a4020b68702184812e1a287425a5959619283ee5ab945259d950e15aa9629e786090b6c546184812e565a5fea0a82da59b968e11d96a10b6e5fea0a868a3968f123b78b2a2c0934a34c8b721a7921248396a650f96663568d568fea452947969a4418c2e38281f65a793620b68562aa1469f97fa82a5a5967611dc3ee11d454759686121518ede04ba406aa78b722c686821b08eb2aa5869e1d687621d446c304b8682184a4061518ede162aa9e2c69676596868a2dc86c24d2875a1d88752aa584062ae800a603a34679d46c304b8682184854659697923c2869f04b8682184a4065659696a2196ad151d65a04b8d761a086129018e5a565a63e3c4869ea24875a1d887522ea8bba27b8bc68d28d6615190e68e7802200482561b0a9123ad85711b0ceba95a8cb9151c12e1d48baa8d2967656585461a08612901868a91a8e0a3ab8e1a15c80c61de968e1b096a11ded4520b696e51d4c12e56585461a08612901858a5a596ae1b0c3ee82aa0ca1a5a0c11afc9f22798b1e9ce469f18997910b6c26a19282da9d2467b02187b9184c12e8c6861118dc2ae8c583229e88309184c12e1a0969604b868a51497025bb861218d812e1a0864a3ca86770a78aa256586763e182ea03180da5bd936e5af8562a8b89be54c823519dc29e400867918dd59618d829e15e8f868ac900219d867baf3965919dd65e1f5951118dc12e1a29451184d6ee04b868a5c0945204b959618486760a7857a9c2863519dc6825a5461304b86825a595960a7863640486124db463719290fe596461304b8f2a5bd8f96487868233184064888562a0196e618490ce59d461356580c6036aa2e5af457b2a883cf0a7abbd099e5069e787d504bc3ce9be95960999696487857a5ab812e543874259684faa21412f5bf82665a5857a5ab965a0c7812e56582665a58e86192a2c915ed5963b9a48a1cd8f1e596950e0fb871e7bc412f04b83ce0999596192a6fa5a5965a5bb96fe2a78e4615e950e1c78a3e40490023eb911e3a78e0a1f5936ea8e96ae0c7a552514892e59d8e0e5b945ff356aa2a42b8b22ac1457b0c88742969868d04bc3ce04b456f0e7839a29f8b2a9eb44fb10295321018bbe002884d11dc56a1c1a0e111bc98a99e43ff59882a253b43fb2ee8cbd0f3c266686868d0f1c322a02ac5601d83650ecd6ea3c896dd0ebc95e9a9430f2cf8815099c26659642739cd8d29099c67e51496fe09c83ae099867e565864a2aba4a654383b218d8e721cfaa6ab398f1a2c083c64d9969a4d6830d0f1cd5a15995966d68b8e2e2a60a38a890620b81165ad84fa7ec944230143b30a695964dba52a3e1a2b29b697010ebc266a5596d509cc2725bf82669e989ae6d6959659d96e65af96c609a80da320892690543ab2c0aa6909dc9228fc42735bfa4a609c8192595427323a81be09c82750c3c0ce09b42772ab9596192936e03396ae09b950d09cc72e1d2950eaae9701099c67e565864a9c5a6fa39c874a1cfaa4e3c48b2a099426f0c7ab21099cd325bb94525ab96f62a88d5a59696d607d936e1d4950e1c4aa1691c8262064ab6224aa58a5b141f72a880ce150894606381fa3d88f6a41b90c2a1840e75ab80e65a5412f9c596f5049cb3a2df40e79f1950d038c24e34a408b3038dae347405f3368db6348405b1fa81bd001c05a04b8d023b3808a12c9c1e038849a7ac8f4a0d39dde334875e1bf9ec20019eb61a685f616881265e680e618c4007016812e02284b270780067b1849a7ac8d023b382660388f4a1bf875e0d2835a6629982017a76e07d405f04a82060178e0216480229f581b1099c07e3648d9a7b39eca090c8b620841f712c9c1e1269eb25e1ac2e01f998a66085620178e02164802e05f88b607d8241049dec21a685a204941f774e807e1e08d0205a8a1e0998dbe3c18d567b38be63a581f67aa83ba5e4840e44680228ba8639099deca1e09ed63758f1a23b8c16492a9bd090deca2c89d3a7b082427b589165da424333a8dbea9d8ef20fc8ebe380aa925c741ff305a61d049dd3a0499ec29db85f60ec847507dcc4210e809a14183f504bc0e2001808a12c812e0f79c3e7db807a5519fa60d39dfe175a9727e78e92a729b2e0c182d63af946d04bc00602284ae3408472a159f7d038c00602284b212684ae0168d020388ece0f79f7d038c3aa0f583de70f405f01fa37297c400702284b2126805a09b80e200183aa3f683d6711400700180c6038826e02284b2126805a0179eb27078f4a7b381f677783060b5812e7aaa39a74e80927b28dd2037c21e159409302480522fe87feb2b81de037412f12c9c1e014878e1de9dde0b5812e7ad81fe7b6ab7a09d85d651a41ff3048dfa0d6ac3d)) (q (ReplayFast.packedGroup 6 0xa52809e21896d614ba546543904ea3e91325abad16596430f04b87721c095965af80d62488e0a0f6894e543852eb0a96d631b89825b1830eab696e5253c12ea3e82ae1ce96aea65965a5a58fd20fbac6259d452f062abfaafd8a350e9c99a5b5812e1dc870226c96c6488921e2b5a906543965a350819223c907e3ec8381011c12e2b589665af9596011936e158852e0e9894e0f68a05259ce5e3278ec9253c40aa51a2dd14bd5965af85620e9812e487922225389365b196d626289650e9c12e48792222b5ac423afa4969438a763959e9698d8ca62f78ff29d5a5eeaea8a05011d6be2a6959648792222b5812e25a80d6011ac423afa4969438a763958c6e32996962f7a5ee5b5a5464138fe60e9853259683ee1c88d42063852d0e9ca1e5658a069d59b31011d5965af80d625a81ca487922201183a6b058e5e39589dd0e9d5965af80d625a812e3278a1e0e94a07281a1da83d841a8154a07281a02210a9fd5281c41e110a0d10e9d59659685426e8a1da808a946107a0d1011d5962b5812e5968a063278ea23728dbe2879b32a518a225a583ee1c8a0f684ba1327f59a0a683a1221938bfeb3b875e043a10e01183a5288c2b6b198641287e95e0484a0759695962b5812eb05a54a29f8a6229b9696aa583ee84aa0f61149fd65cea99527dd596487922203988e619da6fa2b5812e1fda43232ba436a2e8a763978e563af96965b589f6277883a15883de596840a4db83ee251a12a7f5845283d49f7039a6fa04b88e690c87f6a2e96d690d969632b8ebe3978a7e565970219da99603e973a10589f6370965a0fb8d427f8a102114a13527dc12e039a6fa2398cae3af867690c8a7ea65973ab0a9595277cde69b08de1262c6a69184967a65830629e82aa0ac80feaeb48fb15aa23519dc0e65bb8676239d7023ca96f519dd676039970203996ee514a6fa56588e632b96be036866635d965a19d8aa2929950e0a682ea3e1a2b2988a6da5ab936e1bfaa3d19dd6ee59680e651495965af80da199a6fa04b9696a5983ee6db81160728675239d45256586662a8812e3af8e0a0f6965a23996e62cd826a281a4fe421950e400a4a65a5829eaf348e7596959604b89e62ae8eca29b8e625a5829eaa583eeaf3a0fa7f290121128f96831857a158936d22ac262a6d48873fe900521fdb26a509ee921ddf4e92d9f6520dcbba39d882f16486391eee32e2ba45ff1cb876911dc10293a80fa0c182aaa1940e75bb80e6487922204b85fe5bda6d2396847654387429eda6e111dc5fe5bd87ba9b4a4065ab8e5a487922204b89665af8ace1df965a94f8f1259d95961cf84765a547bb17f96f69b4a4065ab8e5a48792222cd812e9bd90b68aca5ba5a5873e3c48b2a596882eb02a3ed17fcb3604b88365a587ba17f945221d950e1d0a48a9ed96ae596a53e1c196fe1989f6921dc5fe514887e4db8b3620d96960a7812e21d8e3a391a4025bf96ae90c870a0c796be25a837d21fc5fe5148b3620d96962a2812ea8c87021cd87425ab950e0c79676194ad4117fcb3620d87ba5a5921e488812e8ea9ee654396fe39188764dbaa321cd965a5ab887e060819217f96d521fe7de59d487707288765abaa1a34c8d5a596935a5b5871eb0948770a88a8a2768b5a1c2831e96e837e3e98946257904a5b5ab965b14837487922204b874a39c873e5ab8f1a3c4965a34c8d5a2ca96d6a8c936e251818e20ba3aa5438712b09482f51490f290f950d1eec9f62cd921e488812e59d8e2a396a40690c96ae59696be1ee9696b20870620b8e322ee8bc637da6d69eba63e5b5950e34c89360a8a79920be4065ab856a396812eb31882e51447bb04b8e5a90c96be596a4065ab8d7648792221cf87eaa93acbe3298d5a51496d61dc893643c87b9039d6e6487922204b80e65bf8e5a2aea3ea3868eca59da4069b996ae5a5858a15a96762ae8b52487922220b9452489828aa6583060aa82b244ba692a37482f1949f4d039d6e604b882e24b945220d969619880e6543874292fa48aaa7a82ab2296ad039d452198837621d8736039967521dc12e1da9f6a1bf870a5ab48375bb8f2e5bd812e39c873e3c6877236f83f120bd6e604b882e1d2a4a61cfac5a5ab950e59694521c4967619b9f6920bd69620b950e1d0a4be15b8ee659695325aba886565482f5a596ee5b9965a04b871e20b86f61bf9676b2096ae195a7de15aa2d6139a22a1d7a1c120bce463cb96f6487922204b87761da856292795964db945219c8265208e7aa41d481f0149dcd205c7421da47eb1cfaa4e355a4291eec7ba396812e3af8eca3828ace2aea7b654194f654085624cb896aafb94ed1eece5a04b940e1eea7b63b247bb45f917ab3694491e6c02a00f82cea79478f1cf86411dfce5a2b38ca23b2477b6f09b861459af11d4e0fa112a0c51b0de866dc4477b2085f20fb864e15a8476837469f2d588d1184c9a6237460b396934a9ba8f110b6ce5a326a91504bc12e8c682d90ffe0ca7668506) (ReplayFast.packedGroup 6 0x40087b65c4465319488931cc973d194c75e1d6824a1ce97124e29722011856a194945e90388e60a1889256d46535c886527cb854e56d48938d1a879031c9261f389da2cf87923ce90962919062413907a031424b1ce824a5c846a35e2979517adb5610b9fcd092c73201185ea09283c20ed91de48e86a2b1792291a8c3b60f0875aa1d922917ac7321d080462eb803600f8bd22f2801a48f91e20f9847aab585ea460865a1a8875a1d7ad4e0d6a98a48b906634a8356221e8fe7a346a31cc923e00f8bd2ab5ac5e48b45eb00f8bd2ab5873200d847a0c882ae26e81aa1d688e9092c5f233184060c887321d0804609282aeb48a31646ea642953a4ca90e83aa9dfa99617aa346010825e1628baa2ee8bc634a8d7232f86a20d7a58eb37857256d46a338a875e376a666aec99125dd45eba0980fe1d68305092c3221cc87020118892393824a95d973e517971256d976e1be856a19487b60f2826a22185e9092c7325cf889239385f233184060c887321c080468d1824a1bd875a1d7945e5c495b619487b615a83ca401a0367f2a016408858a161842e1a88baa2f1a58a6d4849a1258d2a9639c79092e3463318322011a572092945e5c495b65db86fa0f2826a788424b0c88cc695ca34617c8732011a77a161824a11e971223ac6fa15aa03a8589c9a123acde87148931d09795222e7521208bc6163480f107a1dd1edc29e15aa449198c67e99f43ab069a31509de6527d5412f0aba315011c12e5c08b5a09d80463c896be92e96f509dc0466d682762d6812e6868b4a2e383aa19896ea5b6899625f89924dc96c65be80d2a3a826a59e466309d80462d286629d096d5198d7722d643ab2d6812e01194565118f22264944909dc04668682760ea945109dc27601143ab2d683aa1988f224db804696696f5198c0460ea9b5a1f38b5a04b93725baa59a26b96fa5b18c76a7396790eacb5a0ea83b30348aa60a6a60e3a58b990eac0466d680d21f38b5e2d68aa604b83aa41d9056204880e3a18c7619887b60ec89da412a4a60a798251edc0466d687b61e496e51edc0469cd96c5198c0466d687f62d68e7e540898a1e4a73653e43ab1f3950e0118b4a2e28a5a04ba31606088f623f88520ea965a23a96ce34f96f90eac12e011a7365b28d4259640c794d80c6224412f04b89f64db412f1ed86620ea80469ee812e0728a3692e8ac22ba8aa62bc965a06f888a4d6894d222cd32072804604b94fe50387ce24f818e03488fe76b9af241d89aa36ca5de41594fa76c9bfa222a5352bcc0469ee8af25434b9f4259086abd4af3adbaa1a28d8ac22ba83aa2bc818a2b081ca0ea80469ee812e2534b9b062893e1f3829a978a4ad2bcd4465a1969a0a6a5ba8b8a4ad2b0cac21984aeb011a7ba198a4ba53d81ca0ea812e5ac818a253c1be75347b719880469ee894e04b950a27d936a2ba8aca6d68d82924a4ba5b889925b087b65ae87925d881be7564aeb25389f64da80469ee950a19883aa92e944e5ae829a92b8f868ac906e98096d22b0cd5a2bc49f7011a59a198c94e19896fd1eeca569484663011965a19886732b0a521198c0469ee950e19c936e06183aa5af8aa619894520a680d292b826e3e48f6a2ba8b4aa8096a5198d6be01183aa04ba4c66d68b465b996c61e4866119cc94e01189ae9e99b5a5b196be5b9879219c9452330812e01189ae9e99b5a1ed83aa253959289747b719ea5d20c1467325380469e996be6d696e626b96c61e483aa04b959633095920369bb9198df6e9a687b630583f10eac3aa011a7ba253866254296f219c8a562b08aca90096be51396aa0c789f659687120e2a9564da438b0a681861ee838927dc94e198804619c8aca51383aa04b89f65a4865a56549f72968a56a9a873ea9386423b8abe519ce5220114663011a5220118aca514867256543ab5658b5a19783aaadb96950eac6625658b5a19780469ee894e3708d5a3608b8e0ea89f52d6c94e5bf49f7011a4ba3a68e8e3a5943a59f968627d89ae92a9b5a5a08b3203a96892bcc046ac2a7412b8ca563c346632538662011812e1dc873e5a58ae2686944d2b8c65259c4663011812e1dc873e5a58662686945128fcb469314a37686804527dc9f659f96864d7829a034893e9834a23a139545287caaa034a60d27dd50a53c940d262d5065428c7653d40eb2a3879224987ce03a494f8c68045239ecca9d68677395ac41183c2b618f872e3f443a77bd84527aa430f0fb864e83c9fca837875e16aa0ed011c0465bb40e70ada9460c5404703986769be88e65c089f601189220c3812e2b589660e9812e2b58966565840a103a9460ad8e62952a49600280be0c48ca638283e6098860e42e8a8227996e50e9cdd295284090c3c046565812e0c38562374965ab05a54a5a583ee29f936e7a5a636a52809e0e9a31654343a70619d3d0c3d5965af80460e9936e035892204b8ad62598a9a48792221dc87020c3ac423af8a7638e8e567a5a63631b8ca636e8bde))) (q (q (ReplayFast.packedGroup 6 0xa811a00f86820b38742072802a00d89c52b7c03e00aab6e3c687420b3479b0468e5a2dc8acea79829e072879a1ede31a0e8cbca2f48bda2ef8bae219930d0dec11a396829e072860e8c692f62f28bd22f687862ef8bae0dea7ae0e88ace2e68cd61e6cace1e0801a1e1a43232b823e21143a38c6829e072811a39692f6183837a1d0a7ae2ca83a24a5919a006803600a810a4b380d206e924e06387066be43a300d802a0b181ba0e8437b4668e5a2dc91ca0c7818a0a6837a3e98f8e1ed8d32adb92961e68a86aef91fd1edd1ca466829a0c7818a0de8faa41e8bca2f48bda2ef8bae1ed914e4b3a43633547b746691ca0a6831e4a5879a1c28ace9c492cd046e31a4c2803e1a48bd216492f6183829e4c681ca1e08bca00d802a3bc92824688aa21ed8b322b78b369bf92fe06d8d7aa68871a062a952752826237a811a1669d511edcaa2251801a00f803600aa5b63e790b6a779002929929e393870e1ed49372f28bbea8c8d651a5c742a8c429f0a7860e8c68696450916245c8aa22dc8e5a24d864a1a091564548e3e451879a0c7870a2aead424fb4e3f00d802a38f49370a7869645ca31a18391424bd803600a89364518e3f1d089c706eac2d24dd1622f28bd22f68bbe2eb8e3e3968aa290c914a457aa1606487ce24da85d1a5c29e4c68bca1a480368c6860e12190660068bbe2eb802a39486961a084160f98e4a1588c8a6da81121d08e751a5cbca2eb8d2a3968b72183a31a2f4803e1dd88161da85621cfa98ea74879a2b392f2271a1ae8a286968904e532f290662eb8d2a1a480368c6860e121801a2f4803e2ef802a16483e639285623228e52a8c868210581123a68e92461922e4999b664794e9b00a801a0448bbe105918a48d928e6d991ed3a4c56aa1f804539dce5a2dc879a3ad85724824e531588e5a2dc801a2f4803e00d8bbe2eb802a1d0873e1d681c61e684162ae829638c8ebea44823636e8e52321cc8689185a616e9e1d394c4f648b4e4b2f28bae34a8e5a2dc87820068bd200f8bda2ef8d66a74ab6e3c687421e68aba2b3829638c92f22719ea221992f930ed0b6049429f4968ef618392f62f28bbe3508d720a78e4a394868230e4e5335086922f4803e2ef802a165918a1058e76394a0e939dc3ee45d4e5315a9185392cbbe2f28d7200d92f600a81c6392429f3bd8bbe2f28d7200d92f600a829e0718d420a78e4b2f2869200d84867c99d6211a819246a429f35087163948e4a0a7929d394c73a7e64e4b4a78716393ad1644e900a1edabce4794e3f219916538ecbca2f48bda2ef8bae21991cd37bc046351e9aaa284b5b2d6a01e7fe849671b460f1a286922f48ad61e08bca2eb92261838e327b98ef231b8dea9444c6f29b8ec11b9c2ae1b9460f31b868a18385f23518ad61a4801a00a8dee7b98e3a32baac6043a62d38ee31a1838c6e37b868a1a4803e2f485f21658bca2f68bbe2eb8e16a578e3a219927538ec56a3844e1737bad19384ec6a384acd28894e13b1a85ca8894def1e092262f48bae38c4deb1e289ea340c3468d54c6f1e092261a28bd22eb8a2f38c8ebd1b9c03600a8c6d183c68a35186922f4803e1838a2e37b8bbe00a91ee10586e528bc03600a82ae06e839d1b9d1568c692964bd801a00f803600a81b646d9306062894676a9d8aafd843610aaae9183cdea1a28d468c692f6006803e00d802a1c0860e4a5915625186e629f82ae90c91b614b928d1b9cd4637a860e455a31a4a587021a28ad64bd801a00f803600aa2924a88eda1b9810e79c89a24a48a2e46d83223404a2f2ce88522518b5e0c7818a49eab6a28b90991b9c68a1b9460f1a28ad60068bbe00a82b6398a436925810e103860e0c44deb8c6869237a4def0ad8e6220b4deb2f28bd22f68bbe2eb8dea219982537ac68a2f4803e2ef802a0ad8e621039e61365c5ce7d34d7b006803e00d802aa7740e71a28ad6398a3f6039860e9254d471a289b9340c03600a82ae98b839208381b928ec29a28e4cd72199301324c2ae8a4412724a8125322c9be79c469f1e0878a1a74c87891a48216885b68184c6f06ea31530fce327b94bf72fd8ecd30ecbbe00a8e620b1873a10386412ffce622dd82c6a794b9b2c68b0e2a04b5b2d684ba128a1492d6dcca1239ca52bcdc6672784a673c4aebb0c8b7d2b0e8aa2904aa71bf86e1291c3ca8054a1f0a68a1d28de1de3a3a21d27ddcf63a59d2926ace96879498b8d6a45d253cd263368d1e2e88c229188d6523fcb560da424b09297861d097963ca977a1d0979609297863c8a31a5e348f72d2a74123ac1d26ac457b5518eb9092c57a6868249239dcc2719848e727424b15e9b5a9cd824a0c88b4a948a742296a316224acb60d8489304aaac29ff46a31a8941603495a11a8c0ce035945915ec57a1d086531a8977915ec7425de88925e5857a194868a903873a23997221a2a40e2b582ae0c5806a8d195b65c4ac5e011457b517824a4e2873a5c88e4e23a857a56d48eb1c08f86) (ReplayFast.packedGroup 6 0xafc4387031801a00a92c2324918e1d0934a24d856e9fd868297a91f648fa84a32285624a981126d9438303192be04692f635e8382908929d0e0c5f22f28bbe3bd802a35c841649687328499209049c0c64aa81261d392ed049c0c64aa92f62f28bbe3bd8d724918d421cca4227e692461c89291046c33a2de8bca2f48bda2ef8bae049811a21992e5046d3160498b7a2f28bd22f68bbe2eb886604680c690192b5046d2f61b9811a4c4892a0e09251049c10a0ce931603192f632292c61d1872604991beaff91da35091ad049d2f603193160ce810a32292c61d18c8a049a4064d2ab6e4a9923e1c0928a1f38a9a064a85e0e141273228a0604992c20e0923d049ca9a15892ea2ce812642d906e8a9819221186fe1dd868a46048471bf9b6a1cb91e244d92351c9cc8a1c988462cda6324ba4b37322abfe281d2de0e09241211cc8a211474732280c64bd8d321d18725211d1c698c91c11c9d2aa4a98a9a23c906e30e410b4c580c64bd916e04287264af87479018bca2ef8d711c9c9462f28bd22ef8bae47592beaff931a0e09255042d3160ce92ea183a8fa46892f645b89462cea5b642d906e042929e0eb9209183c0c64af46032b38845042cb764bd916e2518b7a006802a2ff8746a668ace06089ca0429b3228191968a991910e0c192350872aa6b83810cece9245b93160ce802a3a480362cd81b64bd8602006803e2ef860e654a99a1059d3e36e8a7e1c98e2e46d83ee4694e2f4bd86021c9860e00a8e9200d81b62ef841674f8bca38b8e4e35ca7be4a84e2f25187d6a6b8d3234fac2238b472718391ae48d8726393925d1c9c9461c9ac2614b8d364908e9a4944dbb4bd8b36183802a3a4803606d8bbe2f2a29235c8dba7584e2f2518d4214791da4c4852e3a692dd36ed31a35ecd42496460f062860d2cde8fa180433b4689316180878200f8b362d5833a2aea45a2ffa38a1bf87321ba433b1808b562cd803e0ce86fe9ce4b3700a8e9200d81b64bd801a2cd810a35e818a2819ad92cdcbca1808e4e3a68b560cb802a3a4803606d92f6006878a27a8bae1b9818a38ba9524858b2e3479d5e00186ca75484d20f99d391b9cb7a38e46032de80c62f28bd22f68bbe2eb8e7a3a480c6456801a27a802a3a692a62d58602463810a03486e62dd832238fa9b91b9c0c645692f600d802a06d8dba46f46034bd80c645689461e0803600a868a1b9922606d91be4aba952062852e2cda99a753910218092893a6c9a279c4e93acc80c62f48bda2eb8b7a2f28bbe4b58e7b21992b539dcb4ea684e531a28771393cee62dc878a27a832e9ab49c32708d81392c03e9ce4e2f0a6818a251a9aead9411b2f28bd22f68bbe2eb8b7a21940c7031811a4c54dbb0629ad928eced228e4cd719fab35150c46a150469374f9d421429d610bfc74296940c7046869203182fe9cda59ab258bd22eb829e388a7363358bd22eb8e220068bca00d848634aacfa0f9a6660114cd72d28b8e0068bca00d8bae3738dd212183e637b87660fc4b432ca83691e6c29ab3542ff4c2879a0bf929e9f192811e6c2fe0dd92f62f28bd200d8bbe2eb802a3c9931a1cf81c6495871275540c70e880c60468bd22eb8b4a0a7a60aab2879a3889fb22d08c7632092012d0d2d231e91f91e6cb4a982801a00a8e8a0449b3646892da0369209031da1a03183a117ec18a75940c70bf92f600f879a2d080c619f89ba2e69171031c5fa45b8a9e1e092264b59b42158929e2d78e460a892ea4bf80c64b64b9b19fab712d0c02a0bf837600d81ca06d811a4bd818a1e09226ae7acfa759479b3c985fb68693090bfc2fe47545430fb853682a42ff150811a00d802a0bf879a17e856206eac2e1d08fe117ee4a60c88b761a489ea2d0a9ba2d4868e17e4b439298742b4f4b333c993192b7e18685384b67ff49c72fd80451e6c3222dd869227a8b4a1e3e7baa6e45431a489ea1508b6a2d291d69ee8322a6e460f06391ad150c5424728f2e47345fb2f48bae388869200f859600683e6af78c864a04543150a44629f8742a128f19150cbca2f48bda2ef8bae2198f5e4c042ff1a4803e2f4a4a61658b7604687820068bae489a5aa0ab86e61d089ba39e875a0bf83e638b9e7606a91b10deda4a5ce8b410b3c31eac9429f2aca591046d2f60a7837a25181ca183a31a1a487820068bca00d8bbe00a879a042811a4649176035848606e840e460818e1509b026b99ae26ba89d21428dd26c2411b1a4860e0a7811a0de879a0b38e5a2dca9e62ae81ca006802a04292f61e08bd200f80362eb8a0606e85fa1a08eb2165925a0f982960639ade6b59afe6bb9b0e16e89fa49a45fb2ef802a1038bca00d84862f4803e1e38596496818e6b99af26b89aee17e850a07d91ed0b3c29e072860e006802a1e6810a04692f60de89463968bbe2eb8a5a2b782ce3b289c632e8dba6cc8a0703480ce47e49c74bd894646481ca006802a0428bbe2eb8cba45d8dbe36e80d6103812228142cf0a7860e)) (q (ReplayFast.packedGroup 4 0xb0d842a10ea025110c80e1d48442114a0d5203dfca7f0845e7f6478f1068426203474f181a0351d1cba630047277859c0678b84ca01146e724a93e1183c3be003803604f884d0cde77e11e83360e645fb7049c1a1699c0d13de77eb0b875e092a77ea2484f50e8dfc280b852275c438716d8d950e0c2c69f8433b7e59f5e7c8971a7be42df1cc81a69fc426329da91d049cb4e285410b2a489da2d787ce2e740c7183810a04980c64c28e4e2cc40c70ce860e031810a39f83860b7a83a96482622ad92c64ba91a24a08b3a96d90beadd42df0428386049860e0e08bd20428e7e2eb8e2203183764bd803600a81b60b7a556042438704993090cec1264c2860e04281260ce83833c983a2a8e93190cec60e031837604292f600d802a06d916e2f48e7e2ebac9e388a55617e42df17e916d049da1a0428e7e0a7860e2d286fe0cb8e49046c93e0b740c747580c604681264ac8b4a0c88b7627a878d049c11a4c2ad2e8b691d5046d1d603192be0428f269229319042d3168c6930a4c592f60ce810a04681260e083861b9a4222ef802a105874e2ce892a32292de2a6925e2f2803698c8b7e42d906e8a9851614884827b746e70e1874e2de8bca2f48bda2ef8bae) (ReplayFast.packedGroup 3 0x2d84e3b39cace538bc6fe91d4bfb2feacad381ce5ab314b3700d8b35022ccda0224dbb080aabd2ccc78a2cc4d976de80c521bc06e551414b052886d33ec14a33e4d7b2d39125324e7260314c8b74780c530ed21a0314c038d08bb68e3440377684010b9caaa0b94bff33c982124eca8e24e4b9f9aeab6d2dfc9eaa6e4b5f2cfa71d2cdc0326e44b33aee80c52addd469df9f01285e4b24534a073978c56a45493711a85367c0492b3ba8e05213e8e201148470f6939d203c07e1f188caa05a6a11ebe05a3a2a0611e3c4be1329c1d1d4cb4e1eb444381784ca719442b110878e))))) (q (ReplayFast.packedGroup 2 0x99749772fe87fe3d6908225d4e6b743a07a135a2a1393ce6a8db48e72398e4e80584967fc4e4f12e84a2850457715da761392d766061ab8d18ac24a96a415b29f8629015c056056493b1f3893903acb3e03a411b2aa81190ebcb3a0eb4e3f1cca7f914bc93e14b456f1d0856d2d8c2b6) (ReplayFast.packedGroup 1 0x3a4d0c63a49a4278885d27a64e13384a226b1a4e13b338e113a7d7e21e497c13a4d0c669085c21729e312fec6da)))
set_option maxRecDepth 524288 in
private def tab0 : List (Nat × Nat) := [(0,9293627408785417),(1,44620333),(17,44),(18,14041628039693),(19,14042440212525),(21,3838674940729866),(22,4294759097229713034),(23,16455824414897),(34,62773993),(36,3840672102620681),(49,105667),(50,16868812372133),(55,32267133581),(56,8777845512450252),(57,17142069948057),(58,4088545417140809),(59,7895474917122637),(62,27026076295),(66,1118157802722487996950),(69,26883465353),(70,2784586084132881),(72,14315832778760),(73,2264057852479580744332),(75,41759374),(78,17143959761095),(82,27702433451),(86,8107689538571927),(87,32932193938),(92,1894291770786889143430),(102,14321486209675),(103,6838846670840452),(104,14321487258247),(106,41759284),(107,2051559021878282118803),(111,27690344591),(112,7754883076798092),(125,1985002155293291025),(127,16039071025805),(143,12733407892100),(144,16039741299332),(145,16797136160921),(146,50150958),(147,17144229513944),(150,31590016667),(151,12252776573075),(152,8777913554014856),(153,2127673134846066193),(155,1587346799245663240),(156,16593264953569),(157,6697699014376501),(158,16243074091565),(164,7753918579293848),(167,33345088195),(169,11443182326026280),(175,4440069733091471014),(176,23376050819604),(179,2038411621419466262),(182,2356453950441824273561),(183,27832172177),(184,9857679023157780),(185,491865409691184547768328),(187,62215818),(191,34267280537),(193,24736245896),(195,445726918385153980801244713),(198,15285306873482),(204,21380015758),(205,25550214815),(206,2180145093238617361516),(215,49358988),(220,7507628377325204),(222,30254925989),(223,1750392832935080982),(224,3429292678999260818),(225,12668288387605),(226,1043558275920834343441),(228,21381065870),(229,25543128214),(230,25543128206),(231,25543126158),(232,2198338930803937926692),(233,8174203784417830),(234,27824827537),(235,3418182885061137),(236,2182562408059122193),(241,7754605907487888),(243,9857678891561489),(244,17142336533140),(245,84621),(246,125605),(247,101029),(248,62212740),(249,59853444),(252,32810037369),(253,567718890720012741398022),(254,17075106334920),(255,1737170469836129591343),(256,586227236880787430946968708),(257,47795846),(258,60386471),(259,60378758),(260,52260007),(261,30917873286),(266,8175442374248489),(272,2180036229888750148132),(283,16593392080073),(284,16243074078765),(285,1857453454348530295434),(286,48846474),(287,31455794855),(288,61429386),(289,31455794826),(290,25012295335),(317,13012990512287),(318,13081172067487),(331,3418322745441809),(336,1626381770900662671913),(337,850138490570293909512),(342,10387092936349736),(343,10387092936347664),(347,66928270),(348,8174891275718697),(349,12117487982637),(350,8777844836616836),(353,25012299413),(354,32529542323),(355,32528492178),(356,32529540754),(357,16655125669522),(376,16792833566773),(378,1736990112672209195556),(379,548607702689322720577556),(382,2253823699325828737036),(383,25282048183),(384,8776878598490248),(386,4602448570858699938),(387,25546276491),(388,4259152724754768524),(389,8175716430535181),(394,41759278),(396,13081444705446),(397,7755432151822996),(404,34156429358),(408,29039080072),(412,115401),(413,17143962628249),(414,14595962014357),(420,8385585185578510),(421,17555861356177),(423,31730014915),(424,13764308509193),(425,32935873173),(430,16655527532178),(431,29583308952),(432,1736990112672211292710),(433,31456581275),(440,13081982624938),(441,2217325329197302061584),(442,13081982624927),(457,4257601787620509716),(465,64345812),(466,66942647),(467,1700312792289846775332),(468,14872049166469),(478,2198483185216870440456),(479,4602520035490623650),(483,11288813265453),(485,11406618723912196),(486,785105595571998831121),(487,44912261),(488,32805067465),(489,55939717),(490,17281938989261),(491,4403688677065388068),(493,65396931),(494,126689),(495,15695473642116),(496,15696547383940),(497,31865277069),(500,12942121654797),(501,19661164658193),(502,2217904611242115932302),(504,1996074744839822970500),(506,8988606929137314),(508,15833181032070),(514,26881104521),(515,4277589541349825160),(517,34274898079),(519,22279223282185),(520,3092013497195602152516),(523,2273315703342833151122),(525,4168023892954000530),(528,15970888681608),(529,29046950548),(531,16243075664012),(536,16386830994574),(537,4367733418503521393),(539,64309897),(541,6627330270195765),(543,12668826045448),(545,2180036724131590336565),(546,1755833985929707070602),(548,14183630446221),(549,11688643994617868),(550,31858448010),(554,49293837),(561,16659690120844),(566,16245767637132),(569,3320853479591800877),(570,4935164522405384),(572,22967089928777),(573,63292111),(574,2253823697115934649909),(575,27563996300),(576,26751087758),(579,16383207118022),(580,14321487285390),(581,16383207117966),(582,2198916836179791387780),(583,16383071587470),(586,32812922551),(587,64072345),(589,6204139729869353),(590,3981685824983572),(595,32275028625),(597,31870785713),(600,26749511816),(601,17143556845752),(605,525189488995583131390468),(610,4331810379952923802),(611,14252096430734),(615,59087561),(618,4401999271676662320),(619,59087505),(622,26220769937),(624,32405533329),(625,31724754084),(631,1159216193984630490751138),(632,4258024827678390317),(637,4403688673844193292),(639,2183831177381321289),(640,27287956622),(641,17142202322585),(642,17075375818956),(644,1108825958292836601350),(645,13483184274809358),(646,8601302889474189),(647,1876317633397928465),(648,16865856432805),(649,16796599290004),(650,16797136160916),(651,8777569961879736),(653,4403688678676025392),(654,2316726490774383374865),(655,59087513),(656,4903334301642531342),(657,1700276763011386989097),(681,25550480554),(685,12805457597454),(688,6362500580910572046),(694,4511425704493667994),(695,1921854294739407362602),(696,34291178713),(697,2649236575264828042257),(698,896327513966534466572),(699,64342227),(700,2180036442655526246924),(716,27968486544),(717,14112764532358),(720,33746417804),(726,3428939870648695853),(727,1948551218563944980),(728,17549015993497),(735,8952115813512346),(736,32002907853),(737,30252806801),(738,59095256),(739,59095248),(740,59093200),(741,12674635349135400),(742,34273571474),(743,8987710757367458),(765,16243074091053),(766,4006951489216804523),(767,4512023977606608043),(768,44912271),(769,17070922197520),(780,30651009676),(782,31734471363),(783,8989158572927129),(787,21380776500),(794,8671741968469127),(795,17143957401784),(796,8600682262505613),(801,8597655107217461),(802,34288797329),(804,34288804035),(805,213845),(806,4602449121966916770),(808,4602520039787431074),(810,7225878260835469),(812,8742248823246024),(816,33349030600),(817,41755271),(821,17555861090961),(830,104107),(832,8811376984816277),(835,17074301029553),(841,63036108),(843,25012299429),(849,8316453934667821),(858,34154340046),(859,32126883466),(862,33480354509),(864,59089049),(869,34154317454),(878,21243959945),(890,17209716734613),(891,16243074091148),(892,29979405375),(897,34290911897),(900,8597930794108981),(901,33471410824),(906,65137364),(907,49115295),(909,16383207119558),(910,66940587),(911,49111199),(914,27686616591),(915,4457805617201508002),(916,33470111897),(922,2199420568770440624173),(925,17139791923348),(926,586255627069774972827812922),(932,8597930790430773),(934,17143550022339),(935,14595392834100),(943,33484296376),(960,4295746193206367394),(963,34291182830),(964,34291182782),(965,34291178686),(966,34290130110),(973,16524813650120),(977,8847524773337740),(979,221977),(987,221969),(988,7732335187937758230),(994,1116585389422719347036301),(1003,219935),(1012,32932193941),(1014,119461),(1016,34150123129),(1020,59853461),(1023,3393192548852849190),(1029,12006193872267807),(1032,213819),(1034,188199),(1035,62223531),(1038,2273154701721233337481),(1040,207685),(1045,215881),(1046,558200063828146558086152),(1048,213837),(1049,53839505),(1050,217933),(1058,2254040297070268808252),(1061,7444104811786046486),(1062,7516303143849202714),(1066,24202299085329),(1067,8495816743920270),(1068,17555867407561),(1082,32274470565),(1084,1750639123141246489),(1090,1016519721563463126084),(1092,8460704723599031),(1093,32140284616),(1094,6838365632402564),(1096,17143019446473),(1098,4439367835568378503),(1099,15147331818117),(1103,3876132708717076),(1107,11759150042456590),(1161,55937177),(1173,16661580728366),(1176,3970215149742133894),(1179,17556534012044),(1180,28628822156),(1202,8812748686325407),(1208,4257884074858010149),(1224,7472851217065993),(1234,34290916542),(1235,4474617616490574345),(1263,17143961078456),(1271,2254040225876890908720),(1289,8493269950734988),(1313,3970782161138690185),(1322,4584116884305395736),(1325,8953343617843736),(1326,4584399458793472536),(1328,2310209191628093600914),(1332,8949633556175912),(1334,8949633556176424),(1336,7258844646351375),(1338,16245362620556),(1349,10866148535860),(1350,8460565802721421),(1351,7858916141063183),(1356,47795855),(1361,64309892),(1363,8318861535430701),(1367,27418237575),(1391,16519549735476),(1396,17488096028712),(1399,27687461007),(1411,32946903764),(1420,17488096116776),(1422,28636689032),(1423,33348960808),(1425,8777430504675472),(1427,16863704746637),(1475,6836922119430797),(1481,17488096116782),(1484,20218434833935),(1486,64309909),(1496,8739896604500495),(1503,8952248663047711),(1504,4023837646242478121),(1508,62745767),(1511,8315629294606860),(1514,16241463417357),(1518,34123072052),(1532,16241463418925),(1538,4583551327031819807),(1539,28494080647),(1541,7859057904404525),(1547,12528190827145),(1557,5048292744135714824),(1562,7262026296771153),(1564,7895344994361935),(1565,8458432946422353),(1573,4476028839681892873),(1604,17488096063585),(1605,8178123507044393),(1606,16661581514919),(1607,8318861532272685),(1610,17488091881488),(1616,7258844643729935),(1617,4259257241962576941),(1618,16524812852395),(1619,29942882831),(1622,8389227854724655),(1626,34156429352),(1638,15348110280749),(1640,16247776430125),(1643,8178123507583017),(1657,62740106),(1662,7858783025449001),(1663,62740111),(1668,6556063871077508),(1670,115353),(1674,8318859110013477),(1675,61165190),(1679,4530145099213014178),(1691,60642954),(1706,16247773284397),(1707,4295286025266943503),(1714,8742383976032916),(1750,115413),(1754,32396376209),(1760,2180902467831573027401),(1767,63530651),(1784,28506688165),(1785,32677944036),(1794,2179892115261703333900),(1797,65874060),(1834,3753621256284446765),(1838,4401504215877573157),(1847,2217922979065431166094),(1862,4403689498477889548),(1893,2180108500249846241806),(1909,30098121256),(1910,25549696675),(1949,8597929985124405),(1952,6626778876498469),(1953,3392558803611570697),(1956,1163855207281271477711510),(1957,33200091796),(1977,34290919577),(1983,2291836020415978103446),(2006,13764335571590),(2066,17488091834408),(2091,13080365655087),(2127,66942642),(2132,4185967233640484909),(2137,12527377609269),(2138,4257672570829038637),(2162,16524545464485),(2168,4257884090161715749),(2170,1755833598076016681005),(2180,4403829692127303733),(2187,27563996305),(2190,12944132085897),(2201,28368253588),(2205,33347719880),(2206,1921998830070982023740),(2215,8600954972960825),(2218,738988346639628114956),(2220,211743),(2221,21244223109),(2223,32528492181),(2225,61688469),(2227,49888918),(2228,11760322838567497),(2230,49102486),(2231,33468265096),(2232,147225),(2235,8495681052187332),(2236,34288008379),(2237,16593392079502),(2238,27836912270),(2239,7508384828440209),(2240,13353362459780),(2241,2217922837779799710874),(2242,16868545252552),(2243,8847113526539938),(2244,65885834),(2245,41757838),(2246,127713),(2247,65389276),(2248,17486887374030),(2249,8811378329081498),(2250,17209454057099),(2252,32274501324),(2254,62740109),(2255,53310635),(2256,60378767),(2257,84612),(2258,116901),(2259,17205419931314),(2260,33481133752),(2262,8354875116201114),(2263,32275028708),(2264,48588455),(2265,32528492167),(2269,4511953607518925965),(2270,63822540),(2271,30783661714),(2272,16524545479372),(2273,33736451730),(2274,32931145362),(2276,3393296862760474756),(2277,17487022118121),(2278,61165199),(2279,25012299410),(2280,17074301002407),(2281,1135521152922279992716950),(2283,4511425704497862283),(2284,32945591500),(2285,31455794829),(2286,31858448013),(2287,34291154103),(2288,17074704732902),(2289,61689481),(2290,23932512403),(2291,61437099),(2292,17487022116011),(2293,8142874722520726),(2294,28642218644),(2295,8495405637407368),(2296,25543126155),(2298,17144231340728),(2299,8985096327357593),(2300,115408),(2301,33468265108),(2302,4602449191089046690),(2304,66972859),(2305,66974395),(2306,4263160526942742),(2307,33461973652),(2310,6836921314907270),(2311,8777502042460848),(2312,49114783),(2313,28637738137),(2314,8987851014893218),(2315,16317309628629),(2316,17144230548152),(2317,33483494071),(2318,21380014731),(2320,65389264),(2321,66928278),(2323,17135885954196),(2324,4602202831495201954),(2325,32140284620),(2326,16797136956100),(2327,32274502889),(2329,2198555448270330287631),(2331,8989294401258658),(2334,2236405857767107429538),(2335,8777913827689634),(2337,8597930790385717),(2339,59089097),(2341,33484288183),(2342,6836922120737924),(2343,1968079770319981200537),(2344,16524007018663),(2345,93855),(2350,63292105),(2352,8989020060222626),(2353,59095193),(2355,14038137640073),(2356,6128983214411520585),(2358,32395849873),(2359,3500503712831706249),(2360,14114516710033),(2361,3699788615086574724),(2362,13837351070865),(2363,16452047937679),(2364,15212555105970),(2366,28636704409),(2368,217903),(2369,5588619149530911263),(2370,34291184318),(2371,17143962128088),(2373,33484271767),(2374,11548799724179985),(2376,115416),(2377,4403828865601919525),(2379,8493269950734990),(2380,4367839247170372770),(2382,3027305320353377849926),(2383,17556950855864),(2384,17143955549849),(2386,33481125529),(2390,1876493624795238932),(2391,16524007542949),(2392,5174429134292276250),(2393,4060076585274903684),(2395,6836920374336134),(2397,28628820613),(2398,10464724849286),(2399,8318658069502604),(2400,6626779440683053),(2401,28637733509),(2402,27555080337),(2405,1922161172281818157702),(2406,63292049),(2407,3500503713500958852),(2408,1995748863673328013446),(2409,25543128217),(2410,49888921),(2411,32529540747),(2412,50161323),(2414,38401764895),(2415,1071499419523797518348),(2416,298917569017931142805918603817),(2417,18772907535374),(2418,310071218169265385156247110810),(2419,32946379498),(2420,14595962014345),(2421,27971127435),(2422,14321487286926),(2423,7191376240384649),(2426,32125832847),(2428,2309849960703166847620),(2429,1425851497592925201),(2430,1206513730503195102030862),(2431,34290891963),(2433,8847524772546700),(2434,59095241),(2436,66960031),(2437,30248350860),(2438,14038138165892),(2439,15695473642125),(2440,19670831480345),(2441,7448935515048132113),(2442,3085761198471752987665),(2445,33200091784),(2447,34291184366),(2449,17556947710136),(2450,3699790403672804484),(2453,2032968233056112547972),(2454,15696547383957),(2456,16864778488452),(2457,4403828865614538797),(2458,14595962014396),(2459,33191962760),(2460,13837351069841),(2461,7508384828437137),(2462,16383207118025),(2463,14868151087752),(2464,8987158718281357),(2465,3898159617423777924),(2466,4259610603434612873),(2467,15145839962251),(2469,8318657663932555),(2471,65137383),(2474,1922197201079376878724),(2476,10068163423644689),(2477,33484286660),(2479,4367909821669803170),(2481,59853453),(2482,62212749),(2483,19661701529105),(2487,16524543891627),(2491,34288803511),(2492,17555867409094),(2493,47270111824),(2497,8495681052187276),(2499,61429389),(2502,17488500074682),(2504,7047339142091398),(2506,33476151444),(2507,6202226479473166),(2508,14588961942040),(2509,63292109),(2510,7755155661992082),(2511,16792832002101),(2512,32405567695),(2515,61429381),(2516,6697975103960202),(2518,32931145365),(2519,33199580821),(2521,29980718262),(2522,8213862748890262),(2524,6129158860989295129),(2526,28494080651),(2527,48846479),(2528,8316453904472613),(2529,17488091903034),(2530,34290121406),(2531,2253679302109797833253),(2532,57767572),(2533,29577259155),(2537,59085457),(2539,34291182751),(2540,17486997156368),(2542,66962079),(2544,14595412521561),(2546,185097),(2547,271296174662301883736263684),(2548,4257600674257446925),(2549,49888915),(2550,49102483),(2551,4261370867760654),(2553,33350342356),(2554,17488072983064),(2559,14175577119366),(2560,4602061611485199522),(2562,29577264780),(2563,15147331820165),(2564,16589357405834),(2566,30247039636),(2567,27017947271),(2568,15212555105962),(2569,25273115269),(2570,17549016788147),(2571,33350345965),(2572,33350343347),(2573,29577279116),(2574,55932564),(2575,27410094644),(2576,27405892148),(2577,32805857988),(2582,8985368246166148),(2586,121509),(2587,1644936749329871821354),(2588,3212766672973224491),(2591,4257672983957496877),(2592,1626381700530844226084),(2593,6696446063304233),(2594,16524537583269),(2596,62747819),(2598,2254760378779105778212),(2601,5992632055781900),(2603,3393190481241602060),(2605,4258096021861596205),(2607,33348770537),(2608,3392910653373043239),(2609,7297072978272909),(2610,20438914697),(2612,8174203805159465),(2613,4185967232828887085),(2614,2253679091003568709677),(2615,31326309001),(2616,8316454739974189),(2617,7507624617128593),(2619,27831123601),(2620,31328406153),(2621,8988952148429004),(2622,49102489),(2623,4257884226808998421),(2624,3212766661833941013),(2626,62215823),(2627,14321487269511),(2629,17144228180121),(2630,62738063),(2633,32126883471),(2634,16522772542064),(2635,7258857692535430),(2637,62738054),(2638,62738057),(2639,61165193),(2640,47795849),(2641,60378761),(2645,59088529),(2646,59853449),(2647,61164169),(2649,61172903),(2650,4259256831234300429),(2651,4259255867573033508),(2652,61164173),(2653,48846477),(2654,48846501),(2655,4023836959047710761),(2656,62215821),(2657,2179892323954302148141),(2660,6274108120918548),(2661,33460399252),(2662,17140997254809),(2663,7332188635869841),(2665,14320680120977),(2672,34290913433),(2673,12942924130953),(2674,84617),(2677,1021888558582964276238984),(2678,1984404021099373068),(2680,17074704732876),(2682,2254762350482360162346),(2683,2180108711771348426797),(2684,3500820990654745732),(2685,8457045773939757),(2686,7507624615810182),(2687,13766347526788),(2688,34284615867),(2689,6838846670842509),(2690,34290130123),(2691,34274899640),(2692,7049400704053769),(2694,66968763),(2695,34274899632),(2696,34274897584),(2697,8811377389573274),(2700,32396374161),(2701,14041762306692),(2702,34288793233),(2705,4601426637876966541),(2706,8811240487490714),(2707,34288008375),(2708,2179927578348851841556),(2709,2180901341381238217257),(2710,13081982620820),(2711,8313700577473049),(2712,64309901),(2713,8316176096614425),(2714,66974903),(2715,10464725373572),(2716,65137387),(2717,17488500085946),(2718,14937676148402),(2719,17549017314986),(2720,4512127189820978325),(2722,4511425704497851021),(2723,2106899606564699736713),(2725,15284770008231),(2726,32529540757),(2727,65893547),(2728,10877042236038),(2729,62212757),(2730,33349031657),(2731,8315621635807785),(2732,24459375129),(2739,4006810749037784198),(2740,17074698119792),(2743,16789577950741),(2744,6838365632406157),(2745,3609503721126662664),(2747,34291178707),(2748,14664268853905),(2750,14596209699406),(2751,8495682661212305),(2752,7472851218407561),(2755,34288812751),(2756,11497396838026),(2757,8318657934729868),(2758,7473132537416208),(2759,8493544826542216),(2762,32274499747),(2763,29581211788),(2764,53835409),(2766,63036135),(2767,25550747299),(2769,84629),(2770,8315612895136269),(2772,4602484304986602658),(2773,29581191308),(2774,8988604112669841),(2775,17555867409097),(2779,66968759),(2782,8598477857663524),(2783,31998188233),(2784,17139651929753),(2785,185157),(2786,8390194910039181),(2790,4421846912977966220),(2792,1135548714669354949615756),(2793,1182624660796196881248904),(2796,28485937710),(2797,14536653850295825),(2800,61164181),(2801,17143954774676),(2802,17486999241240),(2804,34154267188),(2805,4006950936773473429),(2806,2272360834531140127894),(2807,28505354389),(2810,14596888930948),(2815,34290916539),(2816,17487022085799),(2817,32943220915),(2819,4439752661021568137),(2820,33469066905),(2821,33484820633),(2823,32944525497),(2827,49888910),(2830,10351221367918095),(2831,8636831934548116),(2832,17144231325849),(2833,60378763),(2834,62740135),(2838,55930521),(2843,33737496202),(2847,19661703626254),(2848,32932195507),(2849,2300121126672312119958),(2850,6697699015947832),(2851,26881365641),(2852,27423219853),(2853,27431608461),(2854,8178677567555720),(2855,55932569),(2858,16040811896969),(2860,16040144767620),(2862,60395175),(2864,17136699139222),(2866,32530851477),(2870,4602449121285595810),(2872,34290103467),(2874,1626381703966952278029),(2875,4439367835569164935),(2876,6202088480580111),(2877,17070925867550),(2879,13766348841097),(2880,28368791186),(2881,27691655311),(2882,2254760445845004642853),(2883,4511953608862430379),(2885,13449173369910831),(2887,7507624616862340),(2888,7226149641728657),(2889,1995749638349062213764),(2890,4492423663213421197),(2891,115351),(2892,8777841881485974),(2893,3970675300470178975),(2894,4494257246646939860),(2896,813190148403008123929),(2897,12666569828485),(2900,66928281),(2902,2356454056207012955298)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check0 : fits4 (runProg 6 (evenMask 217) (s29709,get4 s29709 0) part0).1 tab0 = true := by rfl
set_option maxRecDepth 524288 in
private def after0 : Store4 := carry4 6 s29709 tab0
set_option maxRecDepth 524288 in
private def part1 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xa36a201470e07e80c84c272051bf7ca9eda1239f492b7cade470849e46f51c3470a06d3ccd1e647384be3cc51e716785a6a2651e3179a1d1476d97267085be67c51d7671997616f99f5473dc6280484ca81143fb1628baa0fe47e305b81022b4a5a2abc87e1472e872a1b4beb2398bea4014f7754ca9420894beb16785a6443455f13c855e3dd40970258c429f343f72fa8e8a0fd44ff86484fe76351631e29161471cafe2c1814d470cade124a02146fe186123a1f146ed1b646e849e12d9f0146edeb21249ead46ddebe7c3848e7cc51b31e1878a24380c546bc046278c9e246b91b212484c680151b380a84ae7fa51af278a782134a9ed46acf4201151a71e1878a031899a468470f602954a555870e56051a3468890d04eca5204e51a367f8cfa244519b73e9cca12d9c6d3b5cb3e3b551977ef9fc21249fcd464d19282d848e832519312d849e82a51631e191060314717458977e5498716560518f463843210b9acd463daba1189c913d2dac2721843e7334f433d0918e46484963d25193463a18e1309cb1463c4c6132849a728518b3798dda2e88ba62668d71440d102785518713ca0b5460c5d67b6517f0f2a881441c99a24450bf44190bd18cc47a8f3801e00b8bb62f1840e164863145ec06e0f851772b5a4960ada3f63f4acc145ce1c280d84be88c51635df955542fd0be805515f8d1ab46413515b254879222551576aa8b2d451c00645291467d0515337689be89d514b0019f21451c48e7b45143a5d878f450878e7b484ba71251437acab4a70a50331539b213cfcf3e40c439311ea77e051839144ec06ea5791375518ebd44cd132791a17a16fa15d44cd13279585a285b513317585a67905127288a459190ce629458641447ccda36ba39540cd03244784d6b3a511f71784a672547231c8970a1c397051c8c7161c89799441e1e2441510f720849680351077fc849a817510342e849a78b50ff43f910264c4887a948885440d10212f9a5e1679a71440da361679a3143fe96a43f99ee13299bd43fc59e1359a5d437d0de67250fb9da8cbd43dec6e2cb50e743990f679785b687050f7173859e79650e7805a90278550e325195c5437d9f227c90db16999c1435c4ca81750d32e98baa96b8485433c31e958a5b92e6d0ce2e69e79433c59e1689e25432e516b3050c7162a39e2f1802e12150c31299e6942fd2e285050bb7949e3e12f9e11429c8522d750a315593a90e9d0a20e99ee9428d0a27dc841e7b350a3109843a7ae509fa34842610f9b192b8cae2aa5487f033865a21f48775908c7658445cb93ea49d171db5a68682950e7c5ae0e785e23f485d90e7c39e16bc5ae21d9f5217185c21729eb65ce9f6121dc59e169859a1689f927af973a77d45af7d99f4e21d85ae16c9df25ce9f79171df4e7d485c677b50873ca982520dc6e28e186ed176c5da7d99ebe1739df5176c8367ae85da77c483717085c677745e392185e217785ca7ae45e37de85c27b6439f0e785e20578012551439f020aa9a2ea83e50afc2be8ef43839f582c60e7838220da341420d4da53447071c1959a567870e56e507b1d2a4061a3470741e87161c195ed41ed5e21c895f941bd63e58d504f03f8305412c2aeb21a5a5411c7be2894dff162ac8237fac41098e43232b826140fc562ac750370c8a57540ccf3e80aa1561289cd10cfc48233ea3ce0cf8b2d2b6c6b21b18ad940ad7aa5e746077aa9ec21819eb5407ca7e29582220c5501b406901e7fe84b271b501f13584a6729501b745a082128a1a1402caf212c84d67fc5007401900a874859e80c500b17485a68045007879a01616ea1c118dcad618d420f0278906083900304f81b93fecb722db8d693fdc2069ff4fef0019c4a7c884a27b44feb2ae8a8132dcc1a32d482f2b3883d0b2d5163f595350afcede3b98e720afab6e317840e00882ca20b4fe73a4aa9a3844fdf3b78ee2914a8013f5c70a1c497052b9cae69ac4fcf1159ebd3f2c7860318c8a3ba8d5a2474b631cf8b62adb4fc73b7934aa708e0668f4b9b173a03d2d8c67e2d88b9a8fb8252a4e83053f0c012043438b1c483893efd7ee3eed7fa3cb97fd0fdc09a31084f20fd4fb73048ec93eccb022e24fab14185168464fa796080453e7db9a10fa1f527cc9f2b404f8b25f88563e2a57d3e6cad69504f97209a5d13e4c3be27b89ea339a5313e3c4323dd4f8318995313dfcb1aabb4c8fae18c8d3decb1e2be973a0db4f77310ac393dacbf21098c423234f67925a9653d8cc0e3718cb93d6cc4a3d64f5f2928b893d6c9ee27a8c0e9af4f5736d8cda3594f533d499ea12b99b13d4c4d21279a25352ca4aa924977077887a25d4c47311973240a8d493d2c4927424f433d08f4a72584ae7314f4b13684b28514f43734a15612aa1f93cfcf3e12e84ca125a0053cfcf3e71e848e72c4f3f12684be7164f3b12e84ca67a4f33174ad093c7cc1e2bb4f072e88ba63584eff279aa253bac02a00d81b13b5ca8e9344ecf2d5a655) (ReplayFast.packedGroup 6 0x220c87a220a8de7439c6a6b19bfe7238cce53c487b89e888221e9cfd511df8a51194fb4b98045511cdd235d8132a8d955e019807e1e7a70ea5d8cfa332aa1a53b944632b992a19494f653494fa77281de6f654f78439b720779d85511c9165119f8253d887a4df94fa81e9dca6f68422077935153ec52275454f781aa2826f29dba53cc42231154ef40081b22438a7a8b654478439b7284294461ff98793eacfaa846a0b61459d853ead4ee3ea850a77254ef8648522763537f5d3937e251975153ae06a129a181536e186129a06d534e28e1489dbd528dfce129a0b5525ca1662d546b766a0ca0ff809a284545f1089b994a8d2a2731545b0779d99515c01e0038111514ce1a8fa544f6d68e31048c1e6048544b512841a10ca071512dfce112a111511e10e21ea109510cbbab4e543f1cda925446cf0630c4d730f983de2e88ba68bb8d712ffcbfa2ff45831cb911a160acc150ee49a8c54c5b3168d7150de68a37954330078481461d1863fc44e71399d8e1379d85461cba235c44e7139918507cd94e65841e707c81e6740536f4db9bce0789af5506ccf23178d712ace5222ac8e29505c07a0d7540f0f794e94f8cf26563539360381054d9d3924d993d7ad1835d4edd63e58b53a7847a10a27e9e35048dac607b8121076c1da6b181d26bd41db07681e66ff53a36868672045539f04381162b5aced4e4c3d64d9538f118842e844522f641a92a643445f48b9629116c45e6f4845a893445f118845e6ed4f831dd8f821db44ff0b59d3513ac4fe13a84e67724f6b906a649302c4be8a547971e59b56118a0711e5c44a1119bd117ac5ea111841a6dc406330280621e5ab863da53732d583194d9df324d99ebd4dbc1f20769dbd4dac3be8c3ac6d4d9c04612f9f89323cc8e2075363339a45d4d7c2161594da71a28115157cda615746e71b993d54d6cc4a95749d708889d54cbcc2298752fb03392f94c4c066a9b495361c987e25498a94c1d37a036933d4c0c9be1f894254bec0d2582425b0968b2d093ce5a591824d426c85242652f763298421c6956d4bcc0060ce52ef2ea9be5440ccf63bc50c3238a33e40a50bb44090ba12390c1426cb664268fa241ca6294b9c0067e252e321684814b7c4ba7af52d773a92d381384a285c4b977e28b967af52cf81384d689450d712e90d54b1e9ca8d180820c14a230f2854e7ac42472af83de28882454b0d4be34194994afdc7a16e9ce14ade07a74384a286452b32c288e108ac8de08a885e93752af1a282b63988662ae0ac0e95252ab7e3850a7c352a76e6a1f21ffa1ed4a8db9a0739d994a7c48e1259ebe9b29c3527fe8ae74148f3003929d208c9fe20888f14a7c85e995529747f88d14a4c0d203594314a3c0d203594210a4e8fa0a4491b46c891925dc05225d4847ad188451afcafa1af415b2998159287c73e2874b370078b350a3cabe0a3424301f82414a2cd563538d5a0318bdd4a0cad27a447f71fdaae511dc78211d4c2f2a5ad41032cc2e03244fb0ee84f9282cc1e28248eb9cbacf207688e9311c8ee1488c450dec3de0de527b5d8952a063957149ac04e011493f1e1878a24f5267895a1721459da5411ebc641147532ae8eb90a3c28e1d44a172858045068c9e635e8b4e8c3a5c9066c19a0684d3f617974234f9849497c912031513f8d68d1d34dcd3644f43330cc81a1494cdc6374884d2e5c4d670d40032e5a7ca000524f8a1a06e109a10d492ca5a29f8eb9491c2b203c83153e2cb463e252432a0a3d6b2e523f3b0a30a3b2463b39882b61a1ab8218e523b34198c148dc09e400522f77d9f7e27e9f9148add9a919a145488dee27cf843e6c8509f4279eed41fc8a222f8b2d3f2cf3e0114f6f1e28fc92aae46e98f48db08888d9291c64e14d8a45287c67e8fb438b0c78389285cd0663a424f093a8f5273c7da273496f3af8e5638c41fb25b8aaa034818a07e8a1d204ed16350818e28541fb361896e1f3914e41d907e4158f6e2048da207e4fdf3f7ab51487ea9e98f521b1a092171cf82bd484c10232e520f11a9149039c68a2b58966039520b0799f2d039c0e645d51ff344a47947ecc1a30b8ec524fc91e03141731a2a4d9059c16605c43b324f83b1098c9a2098487721d964947dd642341961d47bd1ee47da0721369c7547dc4d21359d0547bdd2682684ce8a551630528bf9441ea9e8c943839088381354cd06a9542930a486fe1ccab3d240c58e79d43ab96095950b7c42683b41a30b781a62668902068900a36d99e6271a9ca01e8229068c90235482de069916226681a22ec83b60ef83aa29e9106215856234a91ad402c23601982312bcde8a81485b688a4a03402a1762bc84a281742df0699162266856208d823201981a20b78903069899a24590ae2c98901068c1a6010a6aa28081a10b7c99a069856208c834e2f583b62ec8d52a3b82de8e7899a069856208c82360d68176b0b8d2a1d68de6a37ac3e321927d479cb061bc51c347091e612d84ba74451e7)) (q (ReplayFast.packedGroup 6 0x5499641366cc5ea469792103873e39c80be3c48b2233a9cdd35ce72a38c4d0b023856533bec5a4ab4ccf023936648b93b6adb86eaa598ccd334d306333c7625494ccb3128d6a3588f0633ba5da3cd4be702393664d780464d9845e0878be620280992f9c08e2f94c4385ca252129a04d2f9d6422cddeee6ca84227af4a134ff8f2e4fd46c35e38f2e5de445f02385664d941f307c86c283b41f307c84227a1a04d07cdb561079bb5068c1a235fa07684584226f541a3846a07a1089bd902bc0ae8a28d928a140af3668d9e8a5409b026a28e35fa289026cd8a366a2a1023c45e023940e026845e2d5808e9c1936637b8562a02872a0118cfa38e991e23788e20688dd226886a6b3f80ae1a08ebd02bcdee5068e6a02b94ee194992a14994e2528862654941a32d5836e2cd8b1e0c640af02c9001026c09a117808e503409b1178b56023a70635d936637b8562a02804633e81be18e88de53b8dc237489a202680ae47b8be6068865256daa1a5528479068ce7e284909e369860102bc0b6a0da77d023c45e02389a202b81a2271a9720f78dd6a4e8841068c0ae117808e05a81762d5a33aa5d872a300aa1a1cba436194992a07c831a6a8995e1499a7d02bc45e05ea346117808e268804605a81762d589c66798cfaa5d80ae37588d2a868cae20a865264a81f255c931e077995e0c6408f117817a8d1845e4d9808e0688c42a5d872a1cb8caa1878769310c16a011817a05da9fe55c937e3108dc23179792a4694da103a4a642288060778cca4de93ba0649331332c856a434c434df8be621c8d76375898222d8ff653a908a207880241090ee31184563104c4756896020639341310e0767fd8cd234241a3117816a011817a05d9366023a9fe55c83ba2d58dd236f8c568e6a9661a7ab6e310848233ea9762f1a276234832e1cbacb2b2781a21a89aa665885266a04c43536908a077992a4d493c6036a2de4ca408f117817a8d18046023880b8ce8bf5023c08ea86a976271408f117817a2d5808e35c808e8ce89c5023c45e05ea3464d9845e011816a05d817a2d58d763118dd622d8c420438116202808e4898cca120a9762e98bc69e482fa38c86021da8ebe96c8e128124ccb4e68faa4df86522f98e7e1a286022844c4321c95723108cce4dc9a066759a8a3329a95333da026749a866a48ccb2008061311c04605d817a2d58d763748c460458bf633ea976234ac9eb2c4c47011816a05d817a2d58bf61208cfaa5da31202b8cca234832eb2c8efe681a97e6a99a8e3119961310c8724278c4255c4c8f3339545310d37e4e694ea2f98c422008c8d180c60253ea24e107a07155cd926648937254b550381e84a686454d36f39ac60759af54c7d4d28435307540a29a770852689a46a31a893064c74ff702c8ff553ad4ea89f445f11795570f593d5551c8066f24ccf1fe87fe6f4445f4d9845e3338dee33c8482007a936333804637b8cf21208dbe47b85625529545146c51a52855470118562370935258795460559d01552d09e53ea23aa325547587895e58d4ccf011a33a4b94bf33338bf20759dc21099d752fcdc6a1099d052f9cbe62fca0754dfd37e8a555377af9eee1099f8554bdb566f584a66e254fb53e8601536d4da8a2552b149850e8645527549a0726d584668135527549844e1149bd1549e24e1159bb5544e29a8628516770550f85fa066129a26d53ec43a109a04d117c45e53e93d5542dd0e72885166ff550710284062e8800a0f94b432c08b4153ec3d6117c45e53e550354084566f69af61499bc5540e07a75d852681954ff24789c953ecb9601154f33bf8e3153bddc66ff84d675d54a3819a26e1359cf91cac406102801e69b40b702d872a135a2a21489dc5511e2f2aa78f15487ebfe487463b18ea1154e6d4a2845537f81c84a6862445f11794f94aace4a54b508b7718feb75d84a676348836e29bda1459af521ec9e63fa47bf4aa9eed160c7be160a11a140a1911efe17e89c850a84146eb3df8b72a938f1a295aa95180e1127f3845283b4583147851282d445f4d98582375821e04caa36004806601fa70e33ea9762f1845e0cb821e55786eaaa886022948a761ef8eca1d8a751180c91e18089c91efca5229d8eca3ae86828e246eb929873216386e9117d366a5da70e04ca31233e8582375821ea8d879e4d9821e0cbaa36087807e01980761ef89ca1e9845d1efcb6e3bf845f9f9909e1174583158944637b8dd20118cfa64780ae2458582771a2a28a29d0a81d81d623b93460f29399160ccfa37480ae245804646c8d7653c87bea59ab6e53b8ca632b85811efd4f2220937e18e80b6135872b81e852275d463b72384d67f3458333e83bea59879e68ba4a61a087be007887a8c4847a160937e0cb872e3bf8e3262d863a6038e9242297d21ca953d53bd92a19494ee6ff80b60779c8ea4f9ac553bc4d60759d7502ddd0e1489bfd02bccfa9df813e53b80ae02d890e8b681bd53ce06e1359d01333dc8e0759d85) (ReplayFast.packedGroup 6 0x87b4be307a808e36b8db610b996a0118db23368d2a30891222f88c8f67fa1522b78c8e5844be302381ea36d8db208d81ea0238dae36d842e65a8cda34a8be239f804636c8d764d4a9824db946a85443f71b083f6a3550ef1e1878a49741e30789bfd156d06e8f086c1146c1da4d441d776681d687c41eb07a808e1468ce6a86a3cd078dcc60789d010fdc3f647041eb146808e15681ea43a8da754d80b5156c08ea1a85592fcc01e9c8455b156808e36981ea37888c226080c626889b21b08d161468ce60ef996a4d4a47eb058116a4281d9156c562146808ea428dce3698d1607a8ce60ef855a2fc909f07b82ed2fcd96a64a924e9c38bf10fddcc672383f66ff4da707a8da61b0996a023851a3398d2a3088c1e333868aa60835e9ada77a1204da7023851a3398d2aa428dce07a90ee33391221588da6156c51a023a90a37381ea339909e4d4a70e15650ef65a8562427924e40e8bf264a41ef00da8ca91fac1507acff6023851a07a9361074c1ee0749dbd07ad12a0238dc61468dcaa6081ea0ef91b243b911944dc72e8f3512b0238dca07a851aa60912aa71835d44ae8ca0bb511b0238c0e1468ce634a50ef08ca22e027a59540ec13293341eb40e81ea17a80b540ec51a07a85ea0238dc640ea98208e503b146808e40e935107ac08e303851a3398dca34741e743b81ea87c81e66f341eb07a81ee6e650ef73181e66b1503b339a982120813e0764d8f36390393fed4063ca93f5043ccae043442f10b8ffa83250430ff863940ee1fe361a1f5363cd8e368a2993fec42e3fe4a1328493f93fed38e6dc451b1468ff70238fcf309a6ca30c41230489b9a73181ea87c4f8f52a94ad3d9d1b60114d8b5e197963ca97791efcd9e362a299146c51a1ef4ccf30793bd2cde07274184a28624833819a17e1289cf91efc7be56d451b3d9851a0118b3608585831f49c35146d5363e38cce14687621a285822cd811620c97867e08d8a7e34f9f01a93913e3d536333808e8f08bb69174f7b52d94b93dac16a3da4ccf3338f677a09ebd333c08e37295351b0d44a832a8c287d45eb1b085ea83243033339b290bdc0a60bd867e0c0aacd083c20ea5949d7275aa1aadb848913ac4ea48a445b116a1f687584666e64d0b0298d0a95e47971e5a01a6e6845687d481f4db881e6e641cf0739b29156c55a534420f3159a2e02f820d3d1c9d68f44f0354986264c14ea72e88ba650c840d397e95a2e8a94535fc3968ad4d0b19fa941306cc1a6ca4ccf75481de7e04cb79528a061054c1b3f39f85076c1da4a8481f516a1f10a9c8020a9881d073dc360739d51156c55a74081ce76f455b07a81de6ff44f30289129139c4f21568f8d0ffc4e60ff4b433a88eaa2d04be73a98eb608f8b4340e939d10bcf9e10c842e6f4481b097a4dd1b0c5ea517a01918ec6c25e14603a328d6d15ec06e396a9c2410857917fce5a901ace1146debe7bb841e7d9447f8d2a3462e9a74d117cb023d141a32c0a60502dc63a59040af35f922d026c7621a094c1023c0ae11f8be602381a237b809a31797921038ffa1a08e6200280be02e80b62b3a55e44d40b73d98f7a2a0409b2f981a237b80ae0ee80b60238cce0268d0a3068c569578f022069a2ea59820f02ea3a5068c0ae2f9808e146ac0202b80b611f8cce68ba966007868217f847902bc0ae11f8be60239366068845e2f980ae023911a068c0b63338be602b8c1a30c40af2f98dee11f81a202ba406a2440af0688be637b847e02d808e4d98d6a8f4863a3978c4ab05860242780ae1d88682088820e0d7ac2e60b86beb4c8115068cbe637b847e02d81a24878639068c0b6026808e4d981a2088856518eddd6594451f8e4835d11fc0b62f9808e11f863a32d8d7e33397921cf8e72147463b11f8be637b808e02d8d7e146c9d62d0447f2f993d6023804602d8be637b863a35f86c23fda89267f851902dcbe64f580b62f9808e37b90ee1ca86821da872e11f847a2edac45275cc5e5e489d610350efb128b4248b4f673d98ebd2d0cb723df8b422b84cb73158cb5422ceca410cace0455003a4eab6ea5049d7007874a35b445f396835e5ce845e1d8851f2d08f11117e53e3af8ace4d640b702d8be64f540b72f980b61178b5637ba836a24445f2f98dee02d9366023851e1178cfaa2499fe9018d6a8f496421f9898e312909e275891139ae4f2a0d451f0238be637b80b6011a89267f863a48b9786146c73614694ed02dcbe60239366011863a39a978602d851e159820a528876207c96413fdea1a9df80b53eae33aa86a975364ebca52c4d7f35f991263f4d7f3c88f2e6404ccf3328ccd342da9e35f9aa5333e29635fa2992f9c3d62f94ccb3618d928a84ae3adb8ae12f9d3662f9821e3424be72f9808e4d98cca11782163338d9a3ea922d333d3660238be6332845e01182163339ebe3fd872a2fd4ff70119366085808e1a096421da872ea5d952e1138c41332c09a02ba39a3668cc93eae91a5e48d9a3328682))) (q (q (ReplayFast.packedGroup 6 0x1d895065499351093cdce0c0824d08bcba208b424f4d4938a372804610b8882544824e115a6ca07b442fa1a8f021ca424f093842e1a09505103c1e60008565079c3fe10380620238002079445b27584ea4e241e711681db076881ea608dc613a81e656d445b24f83ba4d4938a13a8ce6a1a97821e58c563039a2ea59991a3e48e4e00780ba49084863aa8929103c3fe24f8002018808e10389d698f84ea13795b636381e64e0440f36283f632343ff00080620ee808e3179792103802a11683fe36d85650ffe8be0ff84e636c881e4d4879630987e9139ca12079906d116c062317840e00a97920238cda0ee845a36d84e63d5445b0189792000808e1568dae36c881e1a0845a4d4455b0188c5e103802a5e4808e33683ba35984e735884e62e744ff0cb86ed0ffccda358992a36c881d0fdc1daa6084e907accce91fa431079c1da9b2879502fc6e64fc400313f8562023806200084fe087821602fa6ca0fd83fe07a81e6146c68254980b507ad6323349725079ce7ea60a6ca104840a203a33221c8c1a56d951222081e607a82a502fcc563039a2e3728cba8e880be20b88ca34944ff02380029b28be1139c68233344df0ee8c563038ca232e442f2cd950a07b824e1288456763888254aa942189883108bcbb634a40030008562018822e3dd86261db422f936800308b806202380020ffcf7e2dcab6e2b8840a2c08b2a2e8913d000c002018808e02b80461a0a86a1ca858107bc1ee81e400300080ad093d5124998466114888239792b607bdd761459ff5000c22e018808e33381ee0008d8a02d8d1e4998bb68f1840e220800a02f80ba11384660f999d2675a3a681c41ef33981ed000c04608b81ca018808e102a966a509506318a3325498eca56d8ace000422f018808e317824e36d8db2a51822d093c062023824e0fdcc5e3368d623d58d9a2618d250eacc5e3d1424f018808e336876e31791125e441eb1ef8d868a341e7079a281000c87222092d64ad8b363a58d860a981e622c88a672a891662588066208ebe00088ee1a984fd079ddba145a181074dd8e1289d7501bc17634a406302381ea018806e356824e07481e60ea8d1622443ab01881ea01b8d5a079808e36c824e06fad063248d56336a46e930a7ad079c1ea023806e36b8db607986c201881d2a60824e3568db235d83fe4cf95aa569894687c9dbe8a18ade139a10d079c08e9b281d3093806207a806e356808e36d81e60fd8fa648d808e07a806e36d83f636b86c236c81d20ea43f7023917a079c06e02381ea36c8dae36d81e610b83ab4d4824f07a806e0238dae36d824e0eaa6caa6082021b083f50eac24e01b806202381ea36c8db645e83a9093c24e07a806e023a9829b28db63d9424f02381ea01b8db636c8239078c176349412361d988e62e8926634406f048856601b4123023894e07a406f0188b7207a808e078824e137806e1468122232855a1a2857a95e806602a80263d68be515ec51a17a9352207857a254964115eccda3129116359890a20b455b33681ef3338d1d048c08e07a81e201b851a13780623e9877607b8121146e8be25486c24ed41ef901868a180412317a81e64d4406f137824e078806207a808e309a6ca43a806ea2f895230893b501bcff239683e60f7806e39d81224fb938a0ff81ee8ad8e323b7a7ad137c1e201881ea0238ff62f883ab3e9876e50f8231093c1e202381ea093a45625486c259041ef4f793a6137a18279289fa86541e3018808e07a81e215e855a1db889e22e88c207b874293b89d21b083aa1468cb228493b61529a3932ccb723c28bfd274d0ea410457b02381ea07881ee15e86c241b457b07a808e336855a2618d662e88da5156c08e07a8cda368808e07a80620788d5e156808e07a81e207b8906309a88a0ff8c22146d5b256b8f2e56a424f336a1c907bccda3128cb235989068bea381078c06202381ea336a406078a9c2346824e22c88c21468d662748ba22f08aceb268c2215e81ee35b83a9146c8c2241a2fa0458519093c24e0234d1b01881e2a70a40602381ea3368d1a26188c22698d662e88daa1b083aaa498d6e515822536ac08e369c8c230c4da38cc8d65346cd2602341e302381ea3368c0e3128d6624181e23d84257095a39d323cffa4fe49532548daa367a1f5254e1f2368a28520ed86a25441e38be8d19075c116a9b8ace01c8839018c06202381d6a1a8da5075c08e44781e9074c1e207481d5308c6c2a56842d146c42e14643f70ff95b5018c08e018917a02381ea36c8db60118c2296099fe08c81ea0238dae36d86c265a8046308a58267f83be0188d7633693520fd8d1642743f71b0804634a961e30781560fd4c2302381ea36d8be3011a98246d40ab045a57a2b380aa20e4063023a86a02381ea36d8dae10b804636c806296081e667f822e4d4406307a808e36b8db610b804636c8be22328842323808e232887207a8dae36d842e36c8d7601881764d440634db94f6806a1f64a98062) (ReplayFast.packedGroup 6 0x38a81fa0c0aad23a38d061559f761d99f41063c6fe027818a04686729ee9a1a06342e3292831aaa7a329063d8be5d6956e526987a0e29841062c046027ab0e966a3f22489b5a8c68672686811a1bd818a30183f64ff418b027ab0e8c686fe19c9a1a1ce818e027ab0e966a7ba6d6a31a19c9a1a046851a0a6809eac3a59a9eea52229581be35da3f22489b5a8c68e2a2a186fe19c8b4a07e87ea392818a19b842e0c79d660b898ce3a08ae5063da1a046949a0469a1a027a7ba96686728c6ab0e2089b5a06f818e0469a1a027a7ba96686728c6ab0e2089b5a62d81be38a81fa3928e0e759418f38aacf655a9566548866e14e818e76d8766768482f31d80e9042c10a03a482320897c9062c29a5f897da5eb8b3e214818a0c78a3a97e410b3a18109208d7b254f939651983b25f1481f1e48a8e1f38821146d4124ce956256280d214646c31e48b3e1b0481308ea95e3cf4797a249445103cdb2a248f3d027e31a02743ff21487ce2499096417888d027c11a02783fe68686726d6840e631940253298f260098a2966a95609a990a24e98e1103da1a4ffa59aa5598c2531840e63b46c31f39109103d7fe09a98de6278d3664143ff027811a1bd9a1a2d286722e39b5a9f089220118796966a9561b086560ff98f660198a6643837663243ff3c883fe62697fa63aaad210347979ec8c069d083f51bac26a42943f74fba7c24f693aa4caab1a4f183f64fa440f1e483f7214a5be09a866e2d784d617b437709a8939027db5a02781fb686811a63094c663b97fe2d2867209a8a962e3989e01182c224880d21e4815642383f641a98de225899248e9905027da1a02798f607e809e04694ce6018672948866e09a840e6298a5a011909203483763d39856563409f072811a3c8809e52998ea2d28672948a7426228a5a01198ce03483760ec8519027cf2207e8a922d286722e380462488156027842e1b0948e9cca7421e4a5be527442f0a6a40a5fea742203409f2d28f2210b94121b0a742027442f07e8046055a52229686722d28a92046837656195629d080d20fd95750ddc6fe072a2ce8c5875e9df804d07ec1fa0dd811a62d86fe52697ce61092f61ba43ff3c898bd027e52229681ca046a4a6027a2ce8c5868e1d78892076842d07ec11a55ba52229686fe072811a8b3a3161d7a77e49a411b68689ae2d1899e9cd8b8e248897e046932a6d6a31a4fb81fa4ff933a4f193aa4fa93fa0a68c7619b826a0b980da4d441fb6d6a31a9488a5a1bfa4a60c883968c5875a577a39e4ffaab20ff411b2d18b8e25f89228c686fe9cd899e07e811a1cee7ba523941252794c651c9482062a7de51eab6e34c914e41d9056946942d046e31a948873a9ee9b5a01185561e598ee046826a5ff479738a8a862958796203866e0b880d20ec8c76abe9fb27deacaa6cf42e3621988a989826a3e182e1203d7c20ec97d91e5ce2ab3d95427d2866e1d99f791cee7ba8c6879507ee31a9cd81fa152c6c253141fb2d18b8e25fa736267a5222969b5a8c6873a152880e20481fa62748133c886560ec98a5203ce2a558acf603481166cf47eb60f98620ec9845152c6fe0c883968c5875e09281821528d6a2ad9f46011846a34e8d3d1cece2aab480461ce87971e595851efc656635479762699060ec98d91cec3220e5875e092853a7d241fb56281fa63746eb0c7866e30b46c35338f2252f411b62798de0469589195d8da3c898e5189cf2256346033c898a517ace42204457b05da58a15e8b260028ecd027cb4a92e809d15ee58a2c9a5960058ecd156ceda1aa454764e84a266e451b4ce957a558956e55d8a9205583f5027c322027802a498409f0c892622fc800a009809e50e41dbaac81d9012c04a71244eb2b2a67d076d4721959479050c14207644e7ab79f621799eb5137e33e12188e22e9a659116d53215c44576c89f3e1159eb110bdb264829c31103caae9dc43ff38a93ae30193aa23e93b10fdcb3e15143030019fb90b1c2c603380d652242c74f080da4c9424f8aba08e129a1a907bd34e50a41e74a49615050c14212984a274b41db86e9cb6135a009050e0a212c9c7d023d3428bd9345018cce63a98d1d000c06207681e6000a946319a942023a93a08281ee373a4a606fab12050890d07bc06200081da079820a093900202b41e7000808e076806202c81e61588db6373a34254c8ba22ed8c6634a8e3606f81ba0b1873a8f841e73fd8062000a39aa469532adb851a02b41db0188f8200040a7004807624040030768062a50a3c6023917a0298002400824e194996a07991361e7810619f8769079c0a668ba93a07981ee5448d0a1149265093e94631880a668ba9421a08cb642241e71608045076c00202381da1598dce0c0808e00081e607680628e883fe093842e1ba424f64a80ae3738301076c3fe023824e076808e00083fe07983f611680610fdc6520fd9929093c1e60ff806218e80ae27584e9079c06202381e610383fe000824d10beb6e)) (q (ReplayFast.packedGroup 6 0x3cf490731f92e514fc53e9018e3e2a1453f00a8b561e081b200d80c68bb853e00f801a6848905365c3e627849075fc80451a7c0c62db83222df856e1d089064d241b30318b6e2f2878600d8bae00a8d2a3478b569bc869e06c832238f8b7d18dcbae00686360f98782489868a2b580c62db8bca2f4802a38c9ee6385896e945810e917a99635886fe3bc8de935bc09e9854d632f280361208ded30fe01280c85be7854b3338c9e7527ac34a0d68b7d1a7c0c6365898243b4637b2580c62db801a2f289ea1e180362ef8bae30f8a862cc869e358890aadfab8a22f937218d80460f9834e278469fb2580c6260869e031ac9626091b23a68c3e2a18ad62dba99a1e08bd22eb88ce022a6ca489863638c896e0be8d6d2ccc0c62dbac9630f8a862cc890a22fa5aa0c887322df4b33031898246c8db61a74a870318a862608b3114fd25a011853a14f916530fc7822f48bae4898c3d363d30a25792e935bcbd200f858e0ab81aa0c2834e9cf4d670019f8a7c3929e7cc4d5f2b48102a754d5b961ad1d23ccefe9de488b593835d067d03606740e32b3856226f8cae2228de233680e1155c1721bf855515ecb5626c817640f88f203ca41a15e4d3f027aa1d34ec68ab4a4d3734d9fbe1459d6934dc5221429d6d346da2aa5b4d0b12b9d6d33bccee6fc84da75f4cef13484ce7004cd333484d21339c49334dc1e1369ed10b3c75e45082cd32dc76630649272499df132cc76615d42d77c29de60b59b1d328dc5a727845272b4c7f5fc84924524c6716e9eb9317c3ca42044cba72a346a1a8fda01e84c921cc87212d84d27d048737ac84c67b444cb3d08226300922221c84c21329f89315e86a3064c4b70a9c3612d9c1d140c5368079fea1409fc130beb3a3039211308e8e2a5d89e1306c3d640a4c070f791252fccb4e90b45831f4a8a616041e707993552f9ce0e5924be32bfab2d19bc66e19995e528dc0d651849ab28d8e8a26a4a072818409261cc7e62748ab2b58ced0b0d15a22a82c11e9c986607477b1e9a425122c65a03683ee0459b6e122979254c8779244cfba244496f25b8ec92e7e7b24ff4b5f1d7800124acad624a8ebe3b0a95e98d4b2702787692bad2823304ae702787752b8c2860d74adf9fa94b128cc93a55f42eb0a68932aeda5f63e18a320ba426760482665cf47a70a287a62b743af4ea83ae5f34adfa07a301244da1a5fb4463161a7968e744570fba0ce122979254ca14a8828516767444711584466c684627b347e724489161f9a3d12abcf7a3e34a9709485c52a4c40a1018bba8d94a8f8afa791099ce4609947d72a883cf1f5a2e20f34447115844a1119b35208c822607462756186265624a873ba8d9528ec58e3844a1756f95d65fd8c7e5ef49d71cd80ad0c4cfd205789d60c449fb7ad85a27ae49d70088fc1274d7daad797c1261d08660c49535638f2a561494faf4a4063ee493b4f8958924ad73a21b8305249c5d2777490b2ef8bca35891b123ec5322ba410b0429861208c82260948bb2958e666b248b32b3a4a1146c51a60c488b32baafd0ccd7ba5ff419b266833229e82ba0664333069a43a0cc48372228835229d792a598dd907ec95e07e42e329382e1207c926207489f21792e1225ca8e94e47e305d87e120eea8e3e546c324986c1048c83a0484893027aa0d223c2024c448833959451056ca72056487f232932d17cc5f221f443f14c8f31025c43e02547e3a6987e121cd18e3d24853464919520cdcba443482f1a090c9208cf2e60a47eb960889aa38473b6168f2a61946eb0019f9517bdc9664e9105155c5620398756394451b3c9982910bc576226878d0ffdf0240b91410fdc75e7c0438b396a916b4aa6727058f3698f43770228f3d0c0c70a43342e7a24921d0b3c75e45141fb2ce81562ba418fa59a0c5062c46a14da882850841e82a411b1e59f11042cf2e616409f01181fa063811a0628d260279b5a8c68e2a1bf867268682ce0c0810a52f949e52394a620b94c5042c09e1bf9b5a8c68e2a062811a349818e07e82ce0c08672042989e64197fe63b8376637410b02786fe6d6a31a38a818a0468d2606381fa0b3830204282e50c0e5222d28b6aa5593b24fe82e24e28d0611aa1bd0b9e31a38a867263a988a2858c76330a2b9042c18a04686728fc809e6d6a7ba8c6892206381fa0b9829a1bf8d260b38e2a9488a862d28b6a1bd810a34182e20c0826a19b85ee898876694943035f0882e5f6410b626810a63642e755e933a5589586550958aa558c7609aa55a55d42cf8c69b5a6868c060b3a73253142cf6d6a31aab48d06a55a7bab3da3f224886720a682ce62797fe63b86ea63742cf8c6a7ba6d6acf62d9aad2341a9569488a8619c8e82abe82e6622984e0b3abb10b9c9da2cf8e0e3a783fe5f041fb063809e6d6811a62d818a8fc89228c6a7ba19c9a1a63098be5f3956e526987a4f6866e09a829a31da95662c82e6036961d063c18e2da8b4a94886fe062811a0b88d266d6a31a) (ReplayFast.packedGroup 6 0x17b92be16e860712f9cbd17bdd3212f9cd5100cc86401834e100452b02780461d9a892321834e0d5834651180ae20b852a0f280b514ac7663498046437aa9e8c9850337c994510fc09e1f689ce02f9ec9100c43e45c90d673d85ba71943c3aa9ad460f843bb2fa91c903be33e04c834a0d690f502fc0ee0ee80be24c894662e40bf02f80ef03b83c2250894a4f443c303b93ce25c98a90eed8d21b9895e62b403b20ca78e80c40270068cc690ea9f9005d27e00e80460ed83ba0f0840200583ca1814017100803a0058026477a0ae15a86fe47c440300e801600980461d68bd62f383b62f08bb24818a46495403b00580462f58bce0ef83b62f08bb200e929a481872e0f29256a2092b900ec01600e80460ef83b60ee91ea0f2850248c403b00580260118bd62f383be0ed8bb20f09dda1a08e2600e8d2a1bf840247281760ed92062889169100c3be0ed92064ae83ca7b0869a7ab403b00980460ef83b60f0a87e3cfa66616f80330d390b9005c02614a801a2f3803a1d7801600c8bb22f58766100804647a83ca48c80460ef83b61bf9286155c46a7ab452b01180261d7876648183b60ee83c20f2864e814874e7f240272f583b600e80162ec83c249f80266d685c62cc4027011927e0ef83c200986e200086fa4ae402749f852a15583be0ed804696089e22ec8bce34a8bd62f0802600086fa4ae81761cc916aaa89256474818614e9d45155d27e0f0876216b452b49f8bd60ed8bb20f082721d8944e38442730118bce0ef83b62ec89e209c8d1d13dcf2a601445b8f384f60e48bb602e8415115c09e0e2ebd25fb42478cfaa9e23c8479069e5de70f418f00683222dda2ceb0b819e2968a6629f81a6af48fba3c6a612510a305060e86a8d1807a46a411f0068ad2040ad25031c01a03c80fe8c080c60d84057133a00100fc03e1a2867e5e880565fb811e158818e06097aea8e8331063c1aa550867e5e895da01186fe1d697ae5c4870a14d8455047c03e1a28fbe015c03e576868a5ff80460278b866d689c29e997ce34997e25fe8a1633097c234187923549b828ab821e0f791ed00fc01a00f9712576845a5e883ee01185364b1927e0729a1a5fb894eaf48fba5eb8b722b58d3a7b9a9c238182460e28a0611a92462bb860a90683460d5875e047898a17b9fc2015a0d900fc01a11695da011971214d81aa4b1927e158a4da1dc86fe00f87560638d3aa7082e60dd8c99063d71257697a20fb97fe38a865e06389a9116c1aa1169a1a2d8855613ac3325fb445b116a81a8fd8fbd116c01a116927e09f828695ba30235b97ee485abd1116c0f213aa2de0a7d7ee2d8833106cc01a08b857aace418300681aa550927e35697e268697ee06c8a8a1c282a22768b6601182465ff8fba391a4da1929712576846a94183ee14d90124038fae3dca502b1f87ca14a81820648d3242b97d9091c01a356817234e9ee6381835e5ce8e3217f92ee37b41b30cc8172af440c7097a56d00fc01a576927eb16892e2af8b520a28246b47aaf205b904e44bac1e00dc45a089402b1be8001006c1b24c5863606c829e2f28bd22f68bbe2eb88664c380c6006878a2f28bd200f8bda1e180362eb802a3f8930a011ab5a9bc928a2a7ac9645b8d8e4ba8d2a24faa1a2ce81560609a1223e8c7d18dc636031a956011863602780c6006878a2f287862eb869e264a7364688d2ab2583e6351469f18d809e0068bca2eb8d1e30eac9636646370118bd206c8bae38880c61e0801a1e28bca00f8bda1e180362ef802a219930a4c5930e4bf8fe23c98636ad690b24a2817e34a92ea45b92daa8681561e49a12746869e31f41b306c90661ed801a2f280362eb8046348897a235848236548d725e890a2ef8bda2f488d62eb8bca21987b606c906634880461e0801a00f86fe0d6834e8ed83e61649276b0f90baa1f85be999497b2ef8bda2f488d62eb8bca21987b606c90663488046031801a1e2878600da8c612083e64808d621d9927626e8a02199919d242c7b606c90662f28bae34880361208c7d235c1b2031899691047b706c906632280c62db801a2f28bae01185624698d2a31f83e627886fe27a463703187869bc931914fc732a0841b300a803e00d801a14f9a1206c80460318bca2ef8bae18d87b62358dd234783e632e897a05f8fed235d1b236f89091edc63606c85661a7cdd2324463714f81b21ed8636984869e324856518dc7b60c88bae006853e06c86360318b6e1e28bca2f480363bc8b7e3bf8b56af78e3205f835e1d98ebd1edc02a00f8036006853e68481b28c680c62db87822f28bd22eb88d63bc87b637a87669ca8a2d235c04600a803e00d801a6848bca2f48bda2ef8bae4968f6e347920e39e47b7011801a2f28bae0f98bf62a18d2914fc1b214fac962d587b603187821e1a2ee36dab8914fc6fe1e0801a1e28bca2eb83e63588d2a3478b5637388d506cc01a00f80362eb802a06c853e05f8c7e68486fe366c3e63584c7f011801a2eb83e6)))) (q (q (q (ReplayFast.packedGroup 6 0xf89e1118eca4e31b452f1a6804614b83ca027906d14bc52e17cc6fe40b452f1bf85f27ae809e4bba82e1a68046042852e80385a61759feeaa69e1117cc01a02780ae4bba82e1a6ab3a01180160f890ea309aaa60048d1e90a858e3369132a86810a14bc46a18e44bb9f586ae8f2448b15d80450ddd93666d84ba685430f78482a71259c05075c1d60a980e69d98dfe1d780460c3828a0dd8a7e3958e5a1d581aa0e483ba5838f3d0ddc01a0a282862b58966005804690ca916b1086a63298aee38c8bc68f38f3e3d8a3b2975857a4e7ad250c3c1d60a980e61d780469039e967058756a45a63e0b983750a9c01a039a766005834eb4a83067a5a266019a4324e741d700687761e182a61d58e5a075a916005acd9075c30e1dd87860a98756396a4320b9a4da8c687020118b5e0758bf614b8db6a82848914bc116127846a1a89b19122c1163728dce8d4890e14b848aa849b1d14bd32a504948e14b949d122c1be7c29b1e7c79f1a750865a2018c450c3c7761e182a61d5a4da8c6830e07595f660493b25cf955a1f594810c3ce5a1228dbea4542a71dda4da8c68786205824a0c3a31a01182a600086fa06a42a7092804611a88161dd878617c95ea1df82a6a5d9f0a1079ead17cc0461dda31a2d786fa5768046092846a20583ee0a9c7761e180461dfa9767b782a631884090c3d5f660493b261498660fb830e17c94810c3ca069038c4e161830d122c01a00582d9098c01aace8d1e2f38cda2aa41d75de87861d8848a0758cae2b3a6461d541d75de87861d8848a32ba4328d48a7e1e289a209881d68c5478b1d8a43229f83922b38cae1d78046160955e8c5a57a8f7a7fd122d4b2607963612298911e1c72eb04873e1d8875e011877e011a9762fd8e620a987861598dce372a432910811621f80021279eca7ae9ec66c69ece1fe86a2119846a57c4787011a9762fd8562078477f1df86410a9c046a5d8bf67ab9f0a0a9856208782169109b1e11380b50a9df0a39f856635d8dce372a4329109f1a7c7811621f84526c79f164d4942e0a9895e4be477f40b85811d3c14623f46e782484ce74846433348b9517be40202b420f00c820e1bfa979083c04600180320f68d2600c820e17b86fe1908046a5e8cb5190c09e0eba9ca3f68d2e0c1aa663af8aaea9a83d670545efad1803114acbc635caa710ebc3ae14aa23216fa26114ac3ae17585a289243af7a99e7e1699e8d083c03234997fa0eb820e11585ee1a6852a1d78fda190469b0278fbd190e50a3af973a705452b011a97a5f39712a6197ad0ebc3d600ccd2601180320eb852a17b82ce1dc4553473a1ce12e9ce10cdc6fe0cd452b00c809e5fb801a15480320d384561d7852a0eb97faa0f8d260058fba9428fc651c877ea97821697745530118d261548fed17bc09e25397ed154c0321d7809e11597ee2538fbaa24934914ac03234997faa0f9f760ebc032083c76601197faa0f8d26027820eaab95cd083c75a1d980465fea83e34980162538fba1a0868a57697ae5e8947215483ae881818e54540331bf85ee1d980320d3804614a83ca08386e6190869a085955d1b9d35e0c1469b190821695e46431d98d260118006a99942d17bc0460838d26451452b3499ed20838006011420fa5d803301180321a690c696c820e0f2809e38e80b5140e7d2702426b17b84d688884ba17b420f00c869a14a90c61a090d227c917614086e609a8e0a3af820e190426b1d3826ab019e311d3c8826e7927109acd2609aac0682946e72bd8b120d8452b1a680324318e3a14a469b34986373fb804514ac09e02b45033f4850110fc43e78445033af8586aa686429258baa22c443f78b84b27014033349804610f80323fb410b042985100cc43e3498046140803109ac0464b0826a525403310f8d26011852aa1f90be168803114acd2610f80461d7834e14a86367849e1a7899e2e1a6a9f661046373498046001a8fd14ac52a16d85cea3f84a6857452b22184a6791859e79045031d9914510fc52a10f85021d98635140c43e1d986e510fc43e14a874e10f8502a248f1601183ca02780b5197d9de6788b2d140c52a8cf85020d2834e0d6a3b61978cf61e0450310f852a8cf8d26011874e11ea3ce18c832a2e98bc638c85023bf474fa248df65119101197d9ce67185a265d444301191ce110872510fc75e1d6852a8cf8d26011aa9e10f874e197878243f834e43984bea3f9979197c34a0d1865d1e0cb2e3528efe2988aee3ed8e291d3c35a0d5865f43984ba12fa8fe702443f14aaa9e9df875e1d6a33e349804619790fe473843e0d587264398443168844110fc046349875e1d38ada2cb8bfe2e98bc6a9c834610f8e32b0f822608c8aba2099485197c75e14a86378cf8d26011834a0d6a3b62e98cf62bb915514acd26011852a1d6875e100452b14a863619786e51d3d9ba3ce992d1b9cd261a7c78e011465f0d391d647680ed18dc046349852a197a97618d465f12e84d688885ba8734637) (ReplayFast.packedGroup 6 0x62c06e00c803a04080fe0888d820508c2e01b803200e810203f822236081422b582163af8eca7a586a60628b4e0708371062cad6333896d050d13a08282220858046351800233e85fe1f9822a048818a23781422d381c508ac6e613484da71c4143088821606288de2d3a8f100ec0321d9806e083875e027803a050833e0858222082822a08c827e7a5422b00680162d582290cfc14200e80321d9806e083875e027a6360c181760cf82aa0ac83a2021c01a0058b222ca845e0688212021804205386caaa7433f01b8032027875e083876600e814205d830698da4ea0c58a4a2938abe0cf8b022ca81a2ac580861f08ba28c18f1a02b433f02783a108cc45e0e84143006801600c876601b820e2b59246050821605982aa0c5414301b820e2d58141071e6623af414300e80321d9806e08381422c8845e0688612088901e0c186a6b104143006806e00c820e1d9803a08cab162b592461d7801641292c602780469428d8a1158d6a0f2833e2378cfa217901a05081c6149851275b433f00c876649192c6011822208483161988a6629c84060cf8d3605042332b58bb62168612237901e48f4227238821e234418b08588d900ec06e00c80371d9825900cc18a01b820e05d803201b868a062809e02b801a08c80321a2806ea1a867e062820e1d682260058b7200d8f163c48cda2958a629308bf200692eea0b820e02780461bf8b56b48ad0e2d6803ab3d88221c2810900dcb2a96282fa00d423300c818a027868a19f806e01182320fe8f3e02b88221a683ca0ea8b021b28ede231810a15a91cd0eac04600c868a01b818a08c83fa02780ae3cf820e1d682263c583aa33c85721b182fa96243fb01b80321a2818a08c809e083875a0f7ab46a7281a299b83a33c480ad08cc06e062817608342279388cc1062c0321a2806e0898cc20408232062a9e2269823908cc23200c82263f68046a38806e1a2aaaa9c3422708c847e006823200c801619f822604c844603c80fe8c0870e43186ce1db426b09aa072302a1f509ac26a12d84d2886426b82684c6809422708c803288e8572300822508cc06e06091ae34981820118176960418b8f0a9e233087de23288c2a6740331dd801a005915e01b8032011ab3299d81762d5825a3cfa33e9df88e2184822603fa8f21f08ea610a406f158806e19f92c6062877105cc26aa26406f01baa3a01b8172158ab321ce41731c583a208c81722708562011885219483ee146981d0e8c2321588c56011423315880461c584ca1c5806e05c89c2158876e15887361ca8232a6081328ce83fa12042331588046a3882ee19484ea04f85360f2823236c83a11c5c6fe01b470f00682fa20643fb454a81101bc17227080460fe806e1d6a5aa1c58786431879613aa7860f2878a607870e15aa03d1e2c93a146856a1c2a03d1e1c7161e1804615885751e1c01a1c583fa01b875a00581722708562011835a0d3834a05d80c6a398e2a1ce85721e18fdea0a8c0ea1fa66642e85be00f478713aa78645f8651031c01a0058d5e05d821a031858a2ea8bba2f18cbe34a8de51cec40a08b88a51c5c5621abc046a5e8c5501bc56201ba97a060406f00683fa0058172158804611d902e96086ae01b817608b840a970823640282fa03ca30295b825e8de858901bc20254c857289d8c0e01b46af00589be1f8466b00084ea1bea78511dcc2201143fb93684764b1817215883fa3dd44774b1856210a84762b486ad11dd2c619a856210a80161ab89be509a52e040883e04a84751abd2c6005817289da3ce1ab8c0e32fa69e24b81b11abc172158804646b83fa3cf466b158842a67e81720118a5229e8a762978c52491928243ea2761fc8c0e266a3ce20483fa46b41731588e5219a86fe05c466b1a2892a07543fb006801605d835a0d393020c1a94203183fa10a418b270872e039ac5a38a873e1cb804613a86520f28536805900619aa5b218b818a618415b15c815aa46822e37646a313484da71945efb1085ed173c6a21ab85ce46046af7de85e67ae43871ab838627e46af77b9df21679ddd1a8c926782465b19699ca69d85ba693465b19690da67c465b16785d2698426309899310eecad63b142a7239803a0ee85d6174a2be19682a6785466705a817a006a49a8b34373279ab3a4bb8c1ea0b8a0e0dc913d096c6fe096452f6569a1e6ab99650dcca6e48f426312599bd096c52e4bb825a5838aba0838f1e3338d1e3388cde098ab3a199a3da0dcac82398923d199caba0838b4e3018456011809e340828a36480b60f286666734373006852e333826202786ae4bb825a5838aba0838b4e3018d1e3398456011801614a88ca0c3875e0dc8d8a11a863a2e68712254871518ee15e7fc85b6791430f47290e6239859e168830d096c52e3338d1e3388cde09884560838ebe18e86fe09686a23f68c851abc73a61446a314b863a3338d1e3388cde0838b5634083463528a623b0425b2d589f2096465b8af858e7919e5600485d2)) (q (ReplayFast.packedGroup 6 0x152803a18985ea25fa66a626860263a98be1e487f605581a517ac606641403b9488a5a8c69b5a19c8b4a024809e8b3a2da0f1824a00e990e641989a63685ea616460719583b2626460352f80d2626449b1268496123a26e73ea6ca81945ff1be9859100c17a10045ef16fa87d178e21679985e680845db66385da124848e67445db68e849e66e41e396681e1172e8b6466a3ba87a45af1279f010b1c0760d0a37697c41ef0b181ed057c5ce057838515ec3ca154c0067b444cb85984c90e0e7d60e0a39d149c1324dc955d060c47e060451b0d4aa89144c8727e29ebe12f9f31135c5b615484d61814503a868d4e12042130848045132c66e51d42131408725067c016084401b006819d117c01ab4d444f006970d107c01a1de41eb00681e9100c01a3da43fb00693690f0c01a4a543bb00691fd0eac01a91f43a30068fc50dcc01a3f7433f00686090b7c01a27742db00682d90b0c01ab4942b3006ad210aac01ab4742a7006ad590a4c01ab36427f00685c909cc01aa16424f0068291088c01aae94213006a2fd082c01aab84207006aa05075c01a96741c7006a9f9070c01a68f41b3006a419062c01a8fe4167006a301047c01a8c340f30068bdd010c01a01040c71588035030c35eaa9940d021c0c226b98ca26b80c2024a31a02140c30308092027804634180c603c90520478c7622587ce966a956195411f0278092030804634180c603c90528c6811ea5598e21b087ce3618895047c09e0118d0603c90728c6a2d2a5598dd03cd06232582c1031c0c66d6a31a63b40c70249b5a3c898f5030c0929e986029e9a31a62740939e9a59a626a31a96699066d6a59a26b98ea024990e62f881e3509785024e59a8c6a9561ef40873c898c100ecb823c1a35e3e2403300c9906320989900ccc7a261401f00e8032007868a592403b00c803a686963500ece7e00e803258f403f16b85e29d685d900ec03a005801a158817699d80c100ec9c200c801e1a2996a00e803258a801ab54aa3a007801615893021a2867e00c803e587961259295ea53995f62f990163b5406f01182a65764063666a35900ec01a2af8562011801e1a280162119226b478d5a24ba8e601f8a0aa9c86c63cf401f006806201b827e0a282860058086007a56e8c0a22e9368d264b18dee8f38ba62f18e323f9803d007c0861dd806e0a292462b58e2a2958a4e29280f203e82b20078086005827e01880320b48046158847a4b18aea02481b234992ee00e8fe6164840a28795d1024ce2a37b8176081821e19e818a050824e8a59dc28a180926f4408701b8062011834e021801e0318562096847aad18fed031c086007806e0d38062011847aad1811e3cf408701b80860d38062031811f0f0804640b8575031c06e021834e0a2827e0188046ad18f3e8f38ba62f1859238c840200f40c35098579021c01a01b801690683560d1834e0a1828a09f8562083825a021885e1848d4a9958222ae9406f006904e0c180f201b8562085835e0838016939406f006830603c904e030809e09c806e95940c3006830603c904e01880164b1a4e6030835e08380c6075aa31031c01a4138016b4792c638a85ce00f40c3006830603c904e005a4e6018ad2a1dd820e0d6803265a8cd603140631bf832eacc8032005811e03085624b1816601881c217f80b5070c0321da873665a418b47da2122854167006832e005811e0308562b27ad2a0858e2a98d85ed047c06e35b40c31bf877501bc01a2b28b92491821a96840630118dee960805f1588d2500ec01aa09ad1e011817688b8b56acc8be22ca832a8c087eaae9811e9678a523b382120304033011806e00e805e00c8ad61a2a2de491831698d830610182aa07181f2070820a062801a01181f2133849e0b7816604080629178ce66af844e727418b006820a011805e00c868a2b592460c1a2de10183160aaa636071803a07c81c201b82de059818a12a8232339a5ce91783b90b7cbb2aca42336d19fbe10d9ff1082c04601780321a28ad649183068b784060c582aa98d81c600e81f2070806e34941c308a820a01d81c2136a05e7f784366d7422b134822a6ef841e6df422b113842283f420b006822a08c843681786a212b820a7fc42330069fde13684ae062820a7ef422b0069b5e13684ae0629b46082c3bea7c41c747e8ff1070c18a1349ad21139cf1062dab67158436719410b2928a660c5403300c806e3498b86042403300c810b01b805e00e800201180ae2d889121be810a900a13e9d7a66d00cc18a00e80320118d820878641062c03a5554143050a09a127a1b5050c4d212ba001017c03a00c821688e805d048c43a7154103114842672240ff03f84520b740ff7f3843a81340637419c7673b849e1078ca20189c91017c032088821600e806e011876a360805e03f864211c89d6a5e40ff01b81020178cc245eab3aa5183a5017c0320888d8208280fe040821600e806e011913a0508cce0628d22017a6de33889160489ca9) (ReplayFast.packedGroup 6 0x4ca9760528536072809609580120cb8835095e70e2f1a976a8d8caa2d58a8d093c0961dd41f730788ca09541ab0118cfa14d81ca02a814a02581aaa6081328cea9768c484821408ba62f1a6c614499a21ca86be0cb831a3bf9372149835238c817e40eaaa231c801220d876213a95da3af8dd206b822a00041af06b9ed106ac04602581aa07d82ee003802e14741f7011847e19041aba5e902e19040ab025824e01181aa0ae800213a95da55580aaa5d877d02ac09601185365c4853a15f81aa1af814a07280162fd85823738dca07d87c602a884209b9b1e1279b1907dcb762ae8b52aa5845e1d883a5052e4a607d9a1a05281f692e853607288f615b429f01180963738bf509bc0ce28d41f75fb814a0a78536550814a157971206185a619284ea1d2a6eeadb95da51c8d3203381f609b97a5169c14a48584e9052d5428c6971290d88aa5fb853601197c251c829a14e8186052a5c6290453702593aa96680021588046576971214d857f06085a61449eb2a6085ad14fc57e9d4424f9f6a4a60c8824e1cc853e18388350aec322005a4461d0a6120ae845e9ce45d3059836516dc1aa55045a70d7ab460ff456f51c93aa550880e5ff455f2a88a9e51b455b0d9836a01daa35066c19a25797cd14ac9be90743eb557a5790ccc3ea0cc449b1248499148caba41145072e98529139ce5a22e40a710c855d014c07a029403300c8875009c05200944df34f8085131c6229d744bf22684dd12ec932426409b1d9809909fc01609f419349e93e64cd81924e144a72c091e50f1cb4a9cd809eb4b83c5116c1ca4aa8e4a65044570278bf50ecd42e53983b2588444f310844e7fc84d285d444f12784ae817442b10a99ba67a84c6674442b10a84b61349a4510ada9a12f9a39105cf526639a9a12999d1103c41610a840e6d2442b12f84c66d544176ea9b5e12d9bd5103c4d26e643ff0ff8c4a13092dd0ffcc4a7cc84ce7ac43f7059a3590f8c56208343df0f785d21679a650f7d9f616999c50e6c3de0e69eda0f7c5d21679f610e6c5a67ad439769e85ba673438f7e09c421339ec90ced9da696859e69a43372e68af10ccc69214185227c9430b793a1a61799ff90c0c62e2a442cf30f823b08e9e5a16e9e6d08ec5b647841db08e81d90b0c4e6a649e090afc9f219642b37de8c667d342730a181b2b3b82c1095cdfab0f424b2938a720c2424739c864508ec23a82285be80f423b17985b688f41db79e9e2616e9e9d071c5ce02541af7b59ec674e9b1a25d9ec9067c9f2660996e16d999d063dfe678385be7f1415f0578095053c34e0c1411baf6863d039c3de068409702797ee1bf97ae02597fe046801e0538046025818e38e868e039aa3240ba97a0b3418f007818e1cf82be011876657689365c4418f011868e076818e7c2411b0538096046954292981aa1d0a4461a3833609581dab22411b05380464ea97121c4846a14e8186046875e2ad419b251896a274414f0258331039cf2e5fe40975eb814e01180e640b95da5c4846a1c48536025415b3069145039c15a05397ae0669806011818e1c68eda0c786f6156830240997a23eba6220399471066c0465c482e6483415b011814e5eb97fa0838b5605684564ea90a225c819a096819e5f8a6f642da2b29b39711067ce5a01180162ae8c0635e8eca0b3833d066c7661d686823f59f35056c15aaf441970f68fda3af415b486820e05d8b5601197ae053831e1bd97a296e870a3e89022056a50a3b486aa063c46a5c4415b08380461d6875e09690c20f7878d053c016550814e006818e1d08455053c04655097ae05393aa576815a153875e09286ae11a83fd056c336001a4a60c883960958a7e296845613e95da0ce854e05687663728ec9056c9360659f35053e4a65eb874215b934a97a97a2576a8865c4414b2b090a9025c3f67c4406f0ea8879009cbee2008095006c01a06783220668b76011801e1bf856292980260528356091814e06b81c63cf806e3718c0e08e8d2a01aabea8d6406f1bf85620c8a4a6066819e009801e2dd80460528246006814e06b81c63318f3e08b84168de960e37889be01b875a7d6a2ce0e68b5a056870501bc0461588f3e10a806d071c562aa9abc237641af06b8f3e8b1918506bc22e8c8414f158801e01180161a582721d0868e01a80824d2840e08e414b06780461bf8562929819a00983221168362053814aa1a842d065c7225c5414f06591c5052c0461bfa4a61168562066819e40a802792986fe0058b760d3835a11381ae8f2401b06780162d4801a0d3844e8f284ba929ac821628a2a2ea8c71006c01600683222d4819e331819a2dd836200981c6296838e05380160718b52052886a0118c060ac85623cf42b390b8d29053cefe05386b6aa7419f067817626c856208e94360c8a58a00582b226c8176158823a01aa77a01183e20bb8575069c32219988fd024c6fe2d5a80a1cc866500ed8fa024a31a2e798fa8c68092011809e68686728fc9b5a))) (q (q (ReplayFast.packedGroup 6 0x71c20e0d2834e0d681c63c7a3b2a9c8c1e141a35a98784db29ba431071e6ca0d381c5130c2c202544bb0d2834e0d686fe3038d2a8de809612e84c2162868e3ab82c1130cc0e34aa37a025868238982c2130804512ec6fe3378ce201184ba130c9f201844bb025863a4398c8612399ce53c44b73a480a9126c0aa3a48e120d482c6380acc911fc0aab328e11095c2563594453015952611f845212781e111fc47e12a81b21199ab511fc1e21199b450a6c29a7e142cb160804506cc2ca73a40fb03e81b1116c45a3929339113c472011443b2d588fea0d832a11e44375fb89724ea412302083e5040df1a7e0849e7b240ff03f810213384aa078843a7ef41030b2810204840830209415109deca7ea84d27e0427f7ae9f761349f6508cc27e543422b7658fea134842507cc44e07c822a115823210d84ae7f744576d184ae6d744273429d95074c1d20fc43c77ca849e7b643b3663849e66043332d584020ec429b1859f1e711849e9b29ecd03ac4260a680d6011809e03a84560218b4a0f183321134457011809e3ea8d2611340eb10980ea03587621158566087845f2e48b8e295a789115c0ea03580861594427011809e0f186410f3cf1a3c58a563ec40572cd805612a83cd078dff272784ce85c40eb035804602781e22138fa63398d223038c1e03a441302784de3498475078c09e10484de0788475104c09e2d280460cc804d0e9e1ba8a8849e8284333a5d832e156429b19280d639f804602783a69e980862248cc2349864a0a6a9760cc43a70f183a50fcdbf66fc849e6ff43cf1279c750f1c0d634943b305983690e9c64a0b881550e3ccfa2fe81a90b8c09e2d2a5220b88769055c45601140d7011809e9cd80d61da87761588b4a948a3f23748dce05582e211383333a58143050937d0b8c55a1b582e1055c09e035877694880462d2a3f23748dce055aa620fc4157a0d835e0a682e25ce81550bac2ea74a8e8e73b42eb3a289f50a6c3a60e341570a7833213684aaa7a40eb4708e8aa3540d7027a59a0f188f6686a3f24e880ea055829a37481be0ec845a0358c826c1429b01183b215380d63209b9a6e98dc66ea840e136a9726b0415703aa3f2248a52229588f696683c692ea736011829a14c87623708f1a629988661e95625d28156350a9d90a6c0ea9669b5a4e89a1a92e80460a696064c890310a6e4ba6d6a59a0f19a1a03a809e1dba7c20a6872e5d2961252395620f398190a6c09e1db870203aa5226868b4a23da59a0f1864a92ea73601182ea0a6aa220b8974a584873a15098190bad55251f983657c983a03382e90a6c0ea23da59a0f1a4ba9cd829a27695fe58594de5808b3e3b6831e12e429b027876e1c080ea686a59a0f1864a92e948e1e6956103ae73692e9b5a96683c623d9a1a9f0a3f224893ee4d493c64f68c82276932a4fa933a03680ea0a68e8241644073098d290e9d1ee3a586a273c84ce817438f47ba8ae3a592cd0ccc33272784ae73c43330cc84ae3a59d250ccce9672b42cb727849e719429f8a7a24e3a2a25906accfaaa7a3ae11e414b2ca813f160ad0e19040570159cad02ac09655580aa06aa7362da814a025813e8c688f62d29a1a8fc86be1a387760a79162a5d413f025804614d80aa92e813e19080aa373a3f104fc1ca0258fa621382ee04fac8e23a41ab02a814a02581a9093ccee53b41ab8c69a1a1a3876902ac0aa09381aa011809609542bb9e48b56129a37a163827b00b801205f4257241819b06684c212d84927aba6ca709419b7c084aa1279c2a9b29eb102ac19a06a809602a86e20958e0213f4257025819a06a80aa1b8814a8afaa5902ee3468d280128df40ab06a804602580aaa1a827902ac762066873605280aa095a966104840610280ba2e88bba31895da13a991621e8a2d095c76206a80460258bf637283a657640ab1d8971206a80aa052804614d8096a508bf61608db63728dba0e9833274f8186535424f0258001066c0aa052824e1d58256011824e06a97ee14d971214e870202a809655097ae06681860c787d28aa4257a1a8255093c256a1a809609382ba000424f02a814a09342bb06a8096011838e87a97120958db605282ca13382b90e3c49a12d9ff90b2c25606a814a0118536025971214e85ca3738db637282ba127a19a86782ca82e842657642cba5095326e381de76442bb7fea086145850a75e95327f4427f09f84ae127a08109fdffa134a1a1095c25606a8046025826f0f58bf5095c1aa011809611c424f5c482ca54e871e5e641ab06a824e1a282563ea84e9095c04611f82560258641095c256093a86a33987629c3826d095c0960958db61db426f01180960ff4257339a3cea8681aa093868a13a424f0958046093847e052872a33e8096190a90a01185360258dce36d8dca24583a60e390e257342570938cfa06a85360728096005a98204ca9769c385022e98bc6095826ea8d8b5609f840238c80fa1f088d23748ebe13a426f01980760c14257) (ReplayFast.packedGroup 6 0x339491029c3a602984ae134a009023c1ae1349fb67be9fa20239d5d048db1a6ca84d26ce40e754b8456134849e6e540db07992920369329037c06228e80a9023c1de1ff88ee108808d035c8b601faa35029d5020e9407b3748ebd012db1a1199ecd009c006012401b006807a1d883ce0358dc203780a6ad18025035c01a01e8762117407b029ab4600980a6ad180e60ed80d601ea6c62e9815602780461378121055c09e5578b4a17440a703980d6011a31a02780ea055884e029806610381921378475064da1a19c81ed055c0d6006809e1d883ce0558dee0788a5639b8b92370994a2658565029c0e6035809e21391ae029aa35055c0d6011809e3ea8bf5039c1562678b46035809e039884e46a837a6f8889e23840e72d180d6006809e1d883ce2e2aa02a248a5637b80e63c4415703580460278faa09b41238ed8905035c00e9cd80462d1801a0278b8aa808b8e2928a56230820630980d63c6a89216040d72dc87620e38fa5006c7ba0068ae6035821e8fc40d7035801a02789ae0038ba6048844d006c0d62e981220068156006809e0358ba604880460648471080c5c60c98d6d064da1a01e8ae66d6809e2d2819205f827a0caa739064e7361594123900a3cd006e40240b80d63038c26003a7ba011a31a027a3f225f88c200640d708080d61588ae5035c2029cd800eac380d6900a7ba011a31a027819206f8122a5da6c608a41239eeab0e06fa31a03581929cd800e011809e048824d080c09e1dd820226b8565081cd1e8d78ee23c34203074800e02781e237b80de8fc41e3900ace1074c09e04841cb33c8cda46b41c760f928e4ec41b33bd8f220358039066c4860c341131a28ad60a2922658e9e9601ca4329a14027027835d006c05606f801a074819227f8e964b4401b06f801a3a581920fc84aa044401b06c84aa078400f3498026339819a40b86fe003801a8de8d2a30781c9006c02640b800e1bf8769003c0260bb802e003902e0cb86fe071801a1d8835e0da8e6a8de8b528af81fb19f8295071c02617c81c5072c47e12d41c7011819a00683fd066c0263398405009e86a006802612240f70dd8262128848e64f402703d820e1bf8766372a37aa1a8026307a3b23c78a0a5838ce23378aba3b28a6e53c8d020c9815d009c0f6a1aa37a1d986fe0258026aa685cd03dcfce03d41131339d6d03dc01a0b240bf0a782ea13387ae3a38e96827406312d825238480a9017dc5270785ba70b40270258766008c39a0ac401b006805e071801a1d9a6ca01180220098a4a2be8b1e948855a0ec4023011955e00881c600687661d885329b28a4e2bd8b762da8a6a2c38b122db8002156a92e02f84fe36d8dca37380aa14b884a1be972a5cb97364dd951e2a681f9009c04609eac92071801a1d987629b2802601d83420d48206a8da61a8d68d2634a8db63738c1e246a3f200080aa11683c61779d39009c1c600687661d8a982a9681c60068766349a37a09e955e9b2802602a859279d4023071801a1d9a6ca0858066557ac9209eaa360fa816619f82fa0aea39e0d98af62be80620768d25006c01a9b28022038c076171827a029e59a1044023006834e0118002a608199006e982071801a0088c1e029820e0d6a3b22828016141822e8de8eae3ac883a0b740a701181c69b285da605802200680633078d2a009850655780f69874023071a6ca029835a8de8d26008801e19f827a24080a9008cd2602a801a07180a62238d268de835a2bf80669b29e76018858e1a3858a008827a901811214a898e0388cda31640a700681c69b2864a011a7928de8d2608280961d68236164858a09e867e18781ca080821a12e82460c29eb27b39eaa74e80a67b2430b0f285e656d9dfa77a84e2779424701182460fd83ca0c2a20e8569da214395b50c2c3ca123830a82f84ee56d43f780ca09e7f980a6760424782585e2123a1b108de6ca8de8d26130820b0d99b9e076de7602a4063186876d009e37a0058c1ea0b960e3ac8d2a2d4a80e0fd401b011804e071a6ca00980628de86fe082858a083801a1d6835a0d28096007864a12e873a15c9422507823615a81da6969a568d6a3b108dd422507870a502420b071a6ca0098062083875a027801e005864a1a0820a12e8236187857250b42370078adeadb824636ca91a08d40630958045009c046009a6ca46e834a0d68f1e018a3b1009c2d2071864a0118492025820e1bf835a9b28d768de8a1a1f184ba111804e46f82c207285e6162861e7809de26c4802677f44471bf809601191beade82c27b384461628e8a1a09625124c0469b291b9071cd269b2a37a12481c613ac4b611f87690ecc3b200040bf2db8b122c28b6a02f951a6a3865e1279a21124cc1e07180468de8d2634a8ce63388cde13a80760d08352389a31e9368d4a124a5f21dd8a6e2558ec9124ca4a29880026638eca124849e372a6ca66e44eb3078d2a3378d268de81c6a0b8e322bb85062d48abaa03a61e90c8a6e936a5f1)) (q (ReplayFast.packedGroup 6 0x9d4087a0c8082b01402f00b804501cc28a0088e2900bc6fe01c80968cf87661d7a97a021a3ce11eaa9e00b8ba62f1814618c94f237c833902fc34e0e14087021802f8f3847a2f1802e1ae408701c8766a5e824e0258c86091a33eaa78d0101cc5f201c408300588822ae81ed01cc0721bfa97501cc6fea5e878d00ec486a9da33e8eb40338c6801a00c8b7a5ff81b26014033686803a01180321be809e1af80821a3801a02193a202786be19c8b4a6d6804601c80a202f872e9e4832e9de853e9ce40bf071812101ccb4a0278b6a01c40839488a5a295a3f22d2803a01180321be809e2da87767bf8ab203280bea0d986100ec0820744033020809e00c8c326d68e2a00c9b5a0068086027803a0038b469cd899e28f8b8e25f80c279da77a603ab02a0281b60738b9d030c09e00e800e9cd92ee2d18a3e6d6818d00ec09e011864200cc0829b180a200e80c29cd8031032c0829b1809e3848e9201d8a95030c01a021804602780ea06493a2039403302780462678cc200c814100ee70e2f19b5a04c8e2a020a6c600e801a0218566022c01a021809e9cd817e01d8b4a082403b020809e8d2808a02891ae04c84822ed81ca00e8dda37789b632f403b02781ca00680462de803aaaa8cca09a40a300388c22d18b8d022c08202787768d2876e2138fa60038ce628f91361a34083022ab460228016028801a021809e02081560d740a3027808a0f580c1022c08a0329b5a2d28baa027a4c60638b8e8c68e2a30d80a29cd925237480e207640cb6d68b4a9828b8e027a66a1ec88b608040a39828cc1022c09e2ea8ba201180162da80fa0038b462e38b8a0818a4a01cc36aa0d8149009c19e0254023009808aae082b61a1a54a39880222b580168b78172489882a01c8312a7f8119022c02200986feb2040271a2801e032808a0088ad601186fe04483da1d1a71a00980a20a1834e0d5834603b82f203c84828cfac8e136878103cc0220f68ad603c8fca03d8c1e2d0896d03bc6fe00580ee088800e8cf8fc9028c026008808a044874601183da1bf80960c1a9960f480a232b810eb238066066402700883da0258386011802202281121d186fe8f383da0328ad60a1834e009810a25b8cce3fb410b3048ea2372810e2bb8d1a13c40270d3804600881121d186fe8f38ad603b800e00940fb0ee800d032cad602280229918c1200582da396a4322bb8dae0a48b7202580fa21b80ca4e790e6019821201140fb2b5a6460058022304833e0b68dae0a4814e00883da3f286b20b9408b0088ad6022820e09683da0c5810a29c80fa9018b5615981aa0538fc903ecad6008820e03bc31629c810a98d830600586fe2d5963a09ca71a2178221032c06a0bc80222dc8e5aa458c122bb8b41022c20e0968016022834e0d2806605aa44e09780a2010408b2d58016022a44e09883620288072059408b0088b560878ad6005809e0bc806a0a2808a25b8c2aae8a69603e408b2d0a8f24ac4023025868a3af8fda008868ab108e569458f9a8afa44d017c05e01180ca942808a0f5ab46705408b011934a017808a1d981ad022e5fe9428ede0228046005818a0dc8b1a2dc8b0206a934a355805e3af8c2a03b81263f283e200941274d2a50a3b7808a355801697f83720628ebe30a80ee0d3aa3209e815d03bcb222c083c23708771032c26e9428b2a2c080c9022c05e9428b2a2c08046022826e032c3d6ad1836d022e50a3b78b024d28cea083808a032812605d8566942a5fe011934a33a80ed049cb220689c160498c2a38c40ef8ed9145022c016083a5fe011a50a3b78b1a396934a2dc808a94fa4963ae8766a0a8fda0708c1603b81a1022e50a3b7934a005820e2c88b0202287723af81c23058226159408b2ae8ace94280160e8a5fe0118b1a2c08b721a08766a0a808a70583d603b408bad1834e9de84be3f2405f011934a022a50a2ca8b1a2c08e5a97fa9c200581de08e8ebe1d487661a0a86aa0a805e705a77a10b423b003a50a2caa31aa1a88fe08e829b345837109bd34a97fa8922fd423b08ea50a2ca8b0297f8b1aa918bf508ee50a2caa5fe4d28002349808a08e88fe230a3ba0408d9e0a6423b17f823502cc0b2aa8418f6e78366094a739054c2ce054818e10c826d054c23a112841a0a7405f054805d08bc22e44c84b20eb429f78ea0e616fa13909be09e78a85be81041eb07a811505ccb520aa8abe44b9639017c0960b0834e01740ef0d3809603b817217b90b9098cb56ad588e105cc17203ba665093c2be025422f08b85f9091c3de0e59a5108dc0aa5fe421311084d6084422f08b9ce61689cf508bc5d616f9cd9087cb162bb8f1eae6421b288996903cd98e151848e125992d01bc0163868e1e01b87ee03c420302782020d742170859b566d885b26d342170859bb21779bad085c5aa16e9bdd081c8c234941ef25980f1079c92e0a292261078889078c4022b8833105ec17a23f41df2dc8c1e0dc913d06bd1468ce878d036c1e603693ca) (ReplayFast.packedGroup 6 0x18559035c00610e40cb00184a5031c00613f40c3001aa7d02fc006a0d40bb00188fd029c0069a0409f001ab3d025c006aa0408f0019b69021c00608a408300191ad01fc0060d7407700186f101cc0061db4053001818100ac0aa0e24003001804600a80025fb86fa614402b014802a5eb948201c955a001801e4ec95f60e7864a1a2867e099986101cc006014802a52097ae011a4a618a832204b82fe0ab98120e495f654c83ee1938ffe1a2866900ac05201c807616d800600a804501dc006011802a51c4073014804601c801e020947101cc0060c78052005804601386fa08d843651c8f2a6018b722d897a21c282a20df97e22798b52079828a1398abe01c84f2078405301480aaaf4800601f80525eb80860b486be2dc80062d597ae08d804606a97124838fce01d809610d408708d97cea10895a43c9711014c00600080060218fce001800e01186fa02593b2014808e0954097001800e01181760238581014c0061be808e01d8582251897225a88ae611983e01485fd023c0068ee874e2264087021808b001955501fc006555807d020c6fa013407f011807e020408701180830018642a5d8bf501fc0060b480160038b5602097ae5568b769298322a0281a61d0807e3f386be118a376a9da73d020c006003804600a8006005823655081a61d084f501fc0060038b562dd83221afa35901dc0063f385822308101019c0061dd406300189c5014cdb611b404b001858100fc00600f40370b188ce34a402f0018cf69f9851a12d401300191b9002c00619080060178132002954e10a80124dcaa35004c006002805e01d81da12d800604c801200d876d002c0060178132014802e374a33aa5da70e33ea3122f1a27699e807a9238062002807e019879e06e80020018049018c0061d8aa368d38b561e8a792063867e8af405b016885606f40530018bf6018a33a3758006a5d813233ea3129c38bc6035807a1d8808207686de022802e02a805222f8365014c0063eaaa3640e805219f812265a992a0338add020c00601d83420d4a34e352a2be094a84607e407b00184e9018e33a376402f0018512009800602aa73e001806e018807a00b880a375402f32b8ca600b8eb6289807e148407b001868a01d834213182520a587522aea6b632b81fe05a8762925883616140270098ebd018c06201bc0061904063001806e00c80aa0058dc2018807a3aea50e0a98a6229b808222d8b5605a88a22608c360c683aa0298cfe000811e1be973e6198d4261140830018eba39580aa3988052492813a05faa36986813608a891e8c5845901ec06201b813a3708ac62b3807a05a812a04d94fd01eca4e292807a0018b060c68bf501ec0062b58ace2b18a4e292806e01e80aa018924a04e8dc2020907e05f827a272a5de01d81da021a70e00d8d7e21840870018ac6039800202187621bb40871be8ad62b381c5020e312017406f0018511018c02e090a6b5013c006000402f009a97200b8dbe32b8dd23298c9e3ad8562013405f0018bf5013c00692587621a2a4420058372045800201380a608c80e63be80d9013c00602a81161028132a5da70e33e83fa2f192ca014805a1f0804b048808e109403718686ce1658bc6121402f001a97214440270018026a5c802e8fa888239880dd00bc006009a97212d807600b800601884b603786760a5402f00184b601d80623e68295009c0063f68641008c76a001c006a1a8046008802e0564023001802e02580461d98026a1a83d60f6ab464858021009c76600181961bf87660018046a72802e027a786194ab464b1846a0b58add008c0ba08b4007001804600b9146008805e05d800d001c766001402301280061a086fe1d9804601b802e0258022009857666682c20d2858a380804e8dd9145008c0223c7800e1bf80061d98046012806e00d802e15d999a0d288ca8dd8e769c640230018766008804501ccb52020828e01c40830caa68d01cc9e699b89620928abe0758a8101bc34e017406b01a82fa04581063e7823e01b87a1017c0061d9802e122404b027803664a80061d98046086809500dc046001876600b914600d80061d6800e005829a4bba82eace804a1bf8766025809e41ba3c2017926e05d8a22284405f001875a1d980362dc80962988e72a0a868e05482f699b404b0d3800600b8cb100dc0061d6805d001c04600b800615d80960d385ce00d800600b800e45140370d3835a025803607d838500dc006008c02e4514007025800602f875e00d805e0088006012802e0258a0285a839a168859e17d843e01c921613240370018036929802200b875e1bf84fa4bc404b00b8096406834e0cd40371bf802200b809615e875e008802e42086e9001c6fe1d7802200b80960e0803600185523179f9500dc75e485a829008c75e0318036372800e005829a3448d161bf808202583ca00b809e012802219485569e14023005802207a404b02583ca0129eb9020c096027996a3af808225b8086a9e8706))))) (q (q (ReplayFast.packedGroup 5 0x1e983ee017872a7aa40070028032000ab32003804615880060238012058801602081066aa802e33ea3121b3851a03f4017002801205b8032000aa3a158ab3200383e6a5c9189004c00a1588032000ab3200380521a7400b002801a000832e0048026013808a011856621c400b00680020cb8012005808a0118026002802f00b813202f807e2d4a77a1a28e2900bc32e009804633e84828c48bc61d1a83a0a08efea9c809a6aa4027003a98202e401b0049b5a8fca52219c9a1a4e88a4a0098b4a8c6801a2da808a011a73600380da002832e9f98039009e31a022804601580260818101009cb4a2da808a0118d6e02f8b2a03b40130228046009802e009800e2d5808a00492ee00580020cba79202f809622b8b0e3b98eee97380ae323868a1a0806a00d802aaf5810900dc0b60338d9100bc0a201240130098016022804600b8762004402f003a736000832e02e816a03d8b569e48d160278aa601c80c609484c636d8dca047a36231a8041009c08a0184017005808a00b803600080460098e2e0168736030405b18d992a28c865265a81860218dba02c80dd00bc0220228016011806e022803633e810e009a70e0168af62be8b5200b80ad016c08a0058036000a70e2f18ba61b6832e0ef802601180da389805a002aaa9015c01a0344037005808a01882e22d18b262da8f5e0e3401700c8002008872e04380660098016003808a0118036372996a035805603ca942039401700880a20098002003808aa6088c20cb801601d8b1a2c3807a1ea80f9005c00e23380029e480660088016009acca1b48bba343805901ec112000405b000809205a8b560cb8026022804602980221cb80ae019a79201680aa01e80760c099ae65a407b0228046a60a70ea9c8009016c026022804627989ee016a70e9f98079016c04e03a998e2308db628c992a194849e016818665540ab2d5832e8c9a37601da75a002402700980371598065009c066000808a0118026038800e3338d12372801602a8aee0eaa9163b28a4e2aeac06583838637da77a00d848203240e3013808a01180e202a8046170859a1549eb696c8021029c73602941133b980ad034cb9e04480d215241132de989e06c98a5043c01a1cd8001009cebe3728025032c0ca02f4007001a4d9042c00608541070018429040c00604840ff00181d903ec00612640f7001817903cc0061144057001805503bc00604f40eb0018415039c00603f40e3001827d037c00607c40db) (ReplayFast.packedGroup 1 0x2280320008006008810e1cb803e00a40070028032000801e41e800a0018032000ab32003804602b80b6362868200a83ca)) (ReplayFast.packedGroup 0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1.H1 := by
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
  have Z148:=zu 3 0 [2,7,35] (by decide)
  have Z158:=zu 3 0 [7,11,19] (by decide)
  have Z159:=zu 3 0 [7,11,35] (by decide)
  have Z160:=zu 3 0 [7,19,35] (by decide)
  have Z161:=zu 3 0 [11,19,35] (by decide)
  have Z163:=zl 3 0 [2,1,7,11,35] (by decide)
  have Z164:=zl 3 0 [2,1,7,19,35] (by decide)
  have Z165:=zl 3 0 [2,1,11,19,35] (by decide)
  have Z166:=zl 3 0 [2,7,11,19,35] (by decide)
  have Z167:=zl 3 0 [1,7,11,19,35] (by decide)
  have Z172:=zu 3 1 [2,7,11] (by decide)
  have Z174:=zu 3 1 [2,7,35] (by decide)
  have Z176:=zu 3 1 [2,11,35] (by decide)
  have Z178:=zu 3 1 [1,7,11] (by decide)
  have Z185:=zu 3 1 [7,11,35] (by decide)
  have Z188:=zl 3 1 [2,1,7,11,19] (by decide)
  have Z189:=zl 3 1 [2,1,7,11,35] (by decide)
  have Z190:=zl 3 1 [2,1,7,19,35] (by decide)
  have Z191:=zl 3 1 [2,1,11,19,35] (by decide)
  have Z192:=zl 3 1 [2,7,11,19,35] (by decide)
  have Z193:=zl 3 1 [1,7,11,19,35] (by decide)
  have Z194:=m.sepC 4 (by decide)
  have Z244:=zl 4 1 [5,6,12,20,36] (by decide)
  have Z247:=m.sepC 5 (by decide)
  have Z263:=zu 5 0 [7,21,37] (by decide)
  have Z268:=zl 5 0 [4,7,1,13,21] (by decide)
  have Z272:=zl 5 0 [4,1,13,21,37] (by decide)
  have Z275:=zu 5 1 [4,7,13] (by decide)
  have Z277:=zu 5 1 [4,7,37] (by decide)
  have Z282:=zu 5 1 [4,13,37] (by decide)
  have Z284:=zu 5 1 [7,1,13] (by decide)
  have Z286:=zu 5 1 [7,1,37] (by decide)
  have Z288:=zu 5 1 [7,13,37] (by decide)
  have Z291:=zu 5 1 [1,13,37] (by decide)
  have Z296:=zl 5 1 [4,7,1,21,37] (by decide)
  have Z300:=m.sepC 6 (by decide)
  have Z308:=zu 6 0 [7,14,22] (by decide)
  have Z309:=zu 6 0 [7,14,38] (by decide)
  have Z310:=zu 6 0 [7,22,38] (by decide)
  have Z320:=zu 6 0 [14,22,38] (by decide)
  have Z328:=zu 6 1 [7,4,14] (by decide)
  have Z330:=zu 6 1 [7,4,38] (by decide)
  have Z331:=zu 6 1 [7,2,14] (by decide)
  have Z333:=zu 6 1 [7,2,38] (by decide)
  have Z335:=zu 6 1 [7,14,38] (by decide)
  have Z341:=zu 6 1 [4,14,38] (by decide)
  have Z344:=zu 6 1 [2,14,38] (by decide)
  have Z347:=zl 6 1 [7,4,2,14,22] (by decide)
  have Z348:=zl 6 1 [7,4,2,14,38] (by decide)
  have Z349:=zl 6 1 [7,4,2,22,38] (by decide)
  have Z350:=zl 6 1 [7,4,14,22,38] (by decide)
  have Z351:=zl 6 1 [7,2,14,22,38] (by decide)
  have Z352:=zl 6 1 [4,2,14,22,38] (by decide)
  have Z353:=m.sepC 7 (by decide)
  have Z354:=zu 7 0 [6,5,3] (by decide)
  have Z356:=zu 7 0 [6,5,23] (by decide)
  have Z357:=zu 7 0 [6,5,39] (by decide)
  have Z359:=zu 7 0 [6,3,23] (by decide)
  have Z360:=zu 7 0 [6,3,39] (by decide)
  have Z363:=zu 7 0 [6,23,39] (by decide)
  have Z365:=zu 7 0 [5,3,23] (by decide)
  have Z366:=zu 7 0 [5,3,39] (by decide)
  have Z369:=zu 7 0 [5,23,39] (by decide)
  have Z372:=zu 7 0 [3,23,39] (by decide)
  have Z377:=zl 7 0 [6,5,15,23,39] (by decide)
  have Z378:=zl 7 0 [6,3,15,23,39] (by decide)
  have Z379:=zl 7 0 [5,3,15,23,39] (by decide)
  have Z380:=zu 7 1 [6,5,3] (by decide)
  have Z382:=zu 7 1 [6,5,23] (by decide)
  have Z385:=zu 7 1 [6,3,23] (by decide)
  have Z386:=zu 7 1 [6,3,39] (by decide)
  have Z389:=zu 7 1 [6,23,39] (by decide)
  have Z391:=zu 7 1 [5,3,23] (by decide)
  have Z392:=zu 7 1 [5,3,39] (by decide)
  have Z395:=zu 7 1 [5,23,39] (by decide)
  have Z398:=zu 7 1 [3,23,39] (by decide)
  have Z400:=zl 7 1 [6,5,3,15,23] (by decide)
  have Z401:=zl 7 1 [6,5,3,15,39] (by decide)
  have Z402:=zl 7 1 [6,5,3,23,39] (by decide)
  have Z403:=zl 7 1 [6,5,15,23,39] (by decide)
  have Z404:=zl 7 1 [6,3,15,23,39] (by decide)
  have Z405:=zl 7 1 [5,3,15,23,39] (by decide)
  have Z406:=m.sepC 8 (by decide)
  have Z429:=zl 8 0 [9,10,12,24,40] (by decide)
  have Z455:=zl 8 1 [9,10,12,24,40] (by decide)
  have Z459:=m.sepC 9 (by decide)
  have Z463:=zu 9 0 [8,11,41] (by decide)
  have Z475:=zu 9 0 [11,25,41] (by decide)
  have Z480:=zl 9 0 [8,11,13,1,25] (by decide)
  have Z483:=zl 9 0 [8,11,1,25,41] (by decide)
  have Z484:=zl 9 0 [8,13,1,25,41] (by decide)
  have Z485:=zl 9 0 [11,13,1,25,41] (by decide)
  have Z486:=zu 9 1 [8,11,13] (by decide)
  have Z492:=zu 9 1 [8,13,41] (by decide)
  have Z496:=zu 9 1 [11,13,1] (by decide)
  have Z498:=zu 9 1 [11,13,41] (by decide)
  have Z500:=zu 9 1 [11,1,41] (by decide)
  have Z503:=zu 9 1 [13,1,41] (by decide)
  have Z509:=zl 9 1 [8,11,1,25,41] (by decide)
  have Z559:=zl 10 1 [11,8,14,2,26] (by decide)
  have Z565:=m.sepC 11 (by decide)
  have Z579:=zu 11 0 [9,3,27] (by decide)
  have Z586:=zl 11 0 [10,9,15,3,27] (by decide)
  have Z587:=zl 11 0 [10,9,15,3,43] (by decide)
  have Z588:=zl 11 0 [10,9,15,27,43] (by decide)
  have Z589:=zl 11 0 [10,9,3,27,43] (by decide)
  have Z590:=zl 11 0 [10,15,3,27,43] (by decide)
  have Z591:=zl 11 0 [9,15,3,27,43] (by decide)
  have Z593:=zu 11 1 [10,9,3] (by decide)
  have Z599:=zu 11 1 [10,3,27] (by decide)
  have Z605:=zu 11 1 [9,3,27] (by decide)
  have Z607:=zu 11 1 [9,27,43] (by decide)
  have Z611:=zu 11 1 [3,27,43] (by decide)
  have Z612:=zl 11 1 [10,9,15,3,27] (by decide)
  have Z613:=zl 11 1 [10,9,15,3,43] (by decide)
  have Z614:=zl 11 1 [10,9,15,27,43] (by decide)
  have Z615:=zl 11 1 [10,9,3,27,43] (by decide)
  have Z616:=zl 11 1 [10,15,3,27,43] (by decide)
  have Z617:=zl 11 1 [9,15,3,27,43] (by decide)
  have Z648:=zu 12 1 [13,14,44] (by decide)
  have Z651:=zu 12 1 [13,8,44] (by decide)
  have Z653:=zu 12 1 [13,4,44] (by decide)
  have Z654:=zu 12 1 [13,28,44] (by decide)
  have Z702:=zu 13 1 [12,9,5] (by decide)
  have Z703:=zu 13 1 [12,9,29] (by decide)
  have Z705:=zu 13 1 [12,5,29] (by decide)
  have Z714:=zu 13 1 [9,5,29] (by decide)
  have Z715:=zu 13 1 [9,5,45] (by decide)
  have Z716:=zu 13 1 [9,29,45] (by decide)
  have Z717:=zu 13 1 [5,29,45] (by decide)
  have Z718:=zl 13 1 [12,15,9,5,29] (by decide)
  have Z719:=zl 13 1 [12,15,9,5,45] (by decide)
  have Z720:=zl 13 1 [12,15,9,29,45] (by decide)
  have Z721:=zl 13 1 [12,15,5,29,45] (by decide)
  have Z722:=zl 13 1 [12,9,5,29,45] (by decide)
  have Z723:=zl 13 1 [15,9,5,29,45] (by decide)
  have Z724:=m.sepC 14 (by decide)
  have Z746:=zl 14 0 [15,12,10,6,46] (by decide)
  have Z747:=zl 14 0 [15,12,10,30,46] (by decide)
  have Z748:=zl 14 0 [15,12,6,30,46] (by decide)
  have Z749:=zl 14 0 [15,10,6,30,46] (by decide)
  have Z750:=zl 14 0 [12,10,6,30,46] (by decide)
  have Z767:=zu 14 1 [10,6,30] (by decide)
  have Z772:=zl 14 1 [15,12,10,6,46] (by decide)
  have Z773:=zl 14 1 [15,12,10,30,46] (by decide)
  have Z774:=zl 14 1 [15,12,6,30,46] (by decide)
  have Z775:=zl 14 1 [15,10,6,30,46] (by decide)
  have Z776:=zl 14 1 [12,10,6,30,46] (by decide)
  have Z883:=m.sepC 17 (by decide)
  have Z894:=zu 17 0 [19,21,25] (by decide)
  have Z907:=zl 17 0 [16,19,25,1,49] (by decide)
  have Z908:=zl 17 0 [16,21,25,1,49] (by decide)
  have Z930:=zl 17 1 [16,19,21,25,1] (by decide)
  have Z931:=zl 17 1 [16,19,21,25,49] (by decide)
  have Z932:=zl 17 1 [16,19,21,1,49] (by decide)
  have Z933:=zl 17 1 [16,19,25,1,49] (by decide)
  have Z934:=zl 17 1 [16,21,25,1,49] (by decide)
  have Z936:=m.sepC 18 (by decide)
  have Z941:=zu 18 0 [19,22,26] (by decide)
  have Z956:=zu 18 0 [26,2,50] (by decide)
  have Z959:=zl 18 0 [19,16,22,2,50] (by decide)
  have Z960:=zl 18 0 [19,16,26,2,50] (by decide)
  have Z962:=zl 18 0 [16,22,26,2,50] (by decide)
  have Z982:=zu 18 1 [26,2,50] (by decide)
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
  have Z1044:=zu 20 0 [21,22,28] (by decide)
  have Z1045:=zu 20 0 [21,22,4] (by decide)
  have Z1051:=zu 20 0 [21,28,52] (by decide)
  have Z1068:=zl 20 0 [22,16,28,4,52] (by decide)
  have Z1089:=zl 20 1 [21,22,16,28,4] (by decide)
  have Z1090:=zl 20 1 [21,22,16,28,52] (by decide)
  have Z1091:=zl 20 1 [21,22,16,4,52] (by decide)
  have Z1093:=zl 20 1 [21,16,28,4,52] (by decide)
  have Z1094:=zl 20 1 [22,16,28,4,52] (by decide)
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
  have Z1149:=zu 22 0 [23,20,18] (by decide)
  have Z1150:=zu 22 0 [23,20,30] (by decide)
  have Z1151:=zu 22 0 [23,20,6] (by decide)
  have Z1152:=zu 22 0 [23,20,54] (by decide)
  have Z1153:=zu 22 0 [23,18,30] (by decide)
  have Z1154:=zu 22 0 [23,18,6] (by decide)
  have Z1155:=zu 22 0 [23,18,54] (by decide)
  have Z1156:=zu 22 0 [23,30,6] (by decide)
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
  have Z1168:=zu 22 0 [30,6,54] (by decide)
  have Z1170:=zl 22 0 [23,20,18,30,54] (by decide)
  have Z1173:=zl 22 0 [23,18,30,6,54] (by decide)
  have Z1201:=m.sepC 23 (by decide)
  have Z1202:=zu 23 0 [22,21,19] (by decide)
  have Z1204:=zu 23 0 [22,21,7] (by decide)
  have Z1205:=zu 23 0 [22,21,55] (by decide)
  have Z1207:=zu 23 0 [22,19,7] (by decide)
  have Z1208:=zu 23 0 [22,19,55] (by decide)
  have Z1211:=zu 23 0 [22,7,55] (by decide)
  have Z1213:=zu 23 0 [21,19,7] (by decide)
  have Z1214:=zu 23 0 [21,19,55] (by decide)
  have Z1217:=zu 23 0 [21,7,55] (by decide)
  have Z1223:=zl 23 0 [22,21,19,31,55] (by decide)
  have Z1226:=zl 23 0 [22,19,31,7,55] (by decide)
  have Z1247:=zu 23 1 [31,7,55] (by decide)
  have Z1250:=zl 23 1 [22,21,19,7,55] (by decide)
  have Z1255:=zu 24 0 [25,26,28] (by decide)
  have Z1270:=zu 24 0 [26,8,56] (by decide)
  have Z1275:=zl 24 0 [25,26,28,16,8] (by decide)
  have Z1278:=zl 24 0 [25,26,16,8,56] (by decide)
  have Z1279:=zl 24 0 [25,28,16,8,56] (by decide)
  have Z1292:=zu 24 1 [26,28,8] (by decide)
  have Z1293:=zu 24 1 [26,28,56] (by decide)
  have Z1301:=zl 24 1 [25,26,28,16,8] (by decide)
  have Z1302:=zl 24 1 [25,26,28,16,56] (by decide)
  have Z1304:=zl 24 1 [25,26,16,8,56] (by decide)
  have Z1305:=zl 24 1 [25,28,16,8,56] (by decide)
  have Z1306:=zl 24 1 [26,28,16,8,56] (by decide)
  have Z1308:=zu 25 0 [24,27,29] (by decide)
  have Z1309:=zu 25 0 [24,27,17] (by decide)
  have Z1310:=zu 25 0 [24,27,9] (by decide)
  have Z1311:=zu 25 0 [24,27,57] (by decide)
  have Z1312:=zu 25 0 [24,29,17] (by decide)
  have Z1313:=zu 25 0 [24,29,9] (by decide)
  have Z1314:=zu 25 0 [24,29,57] (by decide)
  have Z1315:=zu 25 0 [24,17,9] (by decide)
  have Z1316:=zu 25 0 [24,17,57] (by decide)
  have Z1317:=zu 25 0 [24,9,57] (by decide)
  have Z1318:=zu 25 0 [27,29,17] (by decide)
  have Z1319:=zu 25 0 [27,29,9] (by decide)
  have Z1320:=zu 25 0 [27,29,57] (by decide)
  have Z1321:=zu 25 0 [27,17,9] (by decide)
  have Z1322:=zu 25 0 [27,17,57] (by decide)
  have Z1323:=zu 25 0 [27,9,57] (by decide)
  have Z1324:=zu 25 0 [29,17,9] (by decide)
  have Z1325:=zu 25 0 [29,17,57] (by decide)
  have Z1326:=zu 25 0 [29,9,57] (by decide)
  have Z1327:=zu 25 0 [17,9,57] (by decide)
  have Z1328:=zl 25 0 [24,27,29,17,9] (by decide)
  have Z1333:=zl 25 0 [27,29,17,9,57] (by decide)
  have Z1360:=m.sepC 26 (by decide)
  have Z1361:=zu 26 0 [27,24,30] (by decide)
  have Z1362:=zu 26 0 [27,24,18] (by decide)
  have Z1365:=zu 26 0 [27,30,18] (by decide)
  have Z1366:=zu 26 0 [27,30,10] (by decide)
  have Z1371:=zu 26 0 [24,30,18] (by decide)
  have Z1381:=zl 26 0 [27,24,30,18,10] (by decide)
  have Z1382:=zl 26 0 [27,24,30,18,58] (by decide)
  have Z1383:=zl 26 0 [27,24,30,10,58] (by decide)
  have Z1385:=zl 26 0 [27,30,18,10,58] (by decide)
  have Z1387:=zu 26 1 [27,24,30] (by decide)
  have Z1388:=zu 26 1 [27,24,18] (by decide)
  have Z1390:=zu 26 1 [27,24,58] (by decide)
  have Z1391:=zu 26 1 [27,30,18] (by decide)
  have Z1394:=zu 26 1 [27,18,10] (by decide)
  have Z1397:=zu 26 1 [24,30,18] (by decide)
  have Z1407:=zl 26 1 [27,24,30,18,10] (by decide)
  have Z1408:=zl 26 1 [27,24,30,18,58] (by decide)
  have Z1409:=zl 26 1 [27,24,30,10,58] (by decide)
  have Z1410:=zl 26 1 [27,24,18,10,58] (by decide)
  have Z1411:=zl 26 1 [27,30,18,10,58] (by decide)
  have Z1412:=zl 26 1 [24,30,18,10,58] (by decide)
  have Z1413:=m.sepC 27 (by decide)
  have Z1415:=zu 27 0 [26,25,19] (by decide)
  have Z1416:=zu 27 0 [26,25,11] (by decide)
  have Z1417:=zu 27 0 [26,25,59] (by decide)
  have Z1421:=zu 27 0 [26,19,11] (by decide)
  have Z1422:=zu 27 0 [26,19,59] (by decide)
  have Z1423:=zu 27 0 [26,11,59] (by decide)
  have Z1427:=zu 27 0 [25,19,11] (by decide)
  have Z1428:=zu 27 0 [25,19,59] (by decide)
  have Z1429:=zu 27 0 [25,11,59] (by decide)
  have Z1433:=zu 27 0 [19,11,59] (by decide)
  have Z1434:=zl 27 0 [26,25,31,19,11] (by decide)
  have Z1435:=zl 27 0 [26,25,31,19,59] (by decide)
  have Z1445:=zu 27 1 [26,31,11] (by decide)
  have Z1446:=zu 27 1 [26,31,59] (by decide)
  have Z1449:=zu 27 1 [26,11,59] (by decide)
  have Z1458:=zu 27 1 [31,11,59] (by decide)
  have Z1463:=zl 27 1 [26,25,19,11,59] (by decide)
  have Z1466:=m.sepC 28 (by decide)
  have Z1471:=zu 28 0 [29,24,20] (by decide)
  have Z1477:=zu 28 0 [30,24,20] (by decide)
  have Z1480:=zu 28 0 [30,20,12] (by decide)
  have Z1487:=zl 28 0 [29,30,24,20,12] (by decide)
  have Z1488:=zl 28 0 [29,30,24,20,60] (by decide)
  have Z1490:=zl 28 0 [29,30,20,12,60] (by decide)
  have Z1493:=zu 28 1 [29,30,24] (by decide)
  have Z1494:=zu 28 1 [29,30,20] (by decide)
  have Z1496:=zu 28 1 [29,30,60] (by decide)
  have Z1497:=zu 28 1 [29,24,20] (by decide)
  have Z1498:=zu 28 1 [29,24,12] (by decide)
  have Z1499:=zu 28 1 [29,24,60] (by decide)
  have Z1500:=zu 28 1 [29,20,12] (by decide)
  have Z1501:=zu 28 1 [29,20,60] (by decide)
  have Z1503:=zu 28 1 [30,24,20] (by decide)
  have Z1505:=zu 28 1 [30,24,60] (by decide)
  have Z1506:=zu 28 1 [30,20,12] (by decide)
  have Z1507:=zu 28 1 [30,20,60] (by decide)
  have Z1509:=zu 28 1 [24,20,12] (by decide)
  have Z1513:=zl 28 1 [29,30,24,20,12] (by decide)
  have Z1514:=zl 28 1 [29,30,24,20,60] (by decide)
  have Z1515:=zl 28 1 [29,30,24,12,60] (by decide)
  have Z1516:=zl 28 1 [29,30,20,12,60] (by decide)
  have Z1517:=zl 28 1 [29,24,20,12,60] (by decide)
  have Z1519:=m.sepC 29 (by decide)
  have Z1524:=zu 29 0 [28,25,21] (by decide)
  have Z1548:=zu 29 1 [28,31,13] (by decide)
  have Z1572:=m.sepC 30 (by decide)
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
  have Z1599:=zu 30 1 [31,28,26] (by decide)
  have Z1601:=zu 30 1 [31,28,14] (by decide)
  have Z1602:=zu 30 1 [31,28,62] (by decide)
  have Z1604:=zu 30 1 [31,26,14] (by decide)
  have Z1605:=zu 30 1 [31,26,62] (by decide)
  have Z1608:=zu 30 1 [31,14,62] (by decide)
  have Z1610:=zu 30 1 [28,26,14] (by decide)
  have Z1611:=zu 30 1 [28,26,62] (by decide)
  have Z1614:=zu 30 1 [28,14,62] (by decide)
  have Z1617:=zu 30 1 [26,14,62] (by decide)
  have Z1624:=zl 30 1 [28,26,22,14,62] (by decide)
  have Z1652:=zu 31 1 [30,29,27] (by decide)
  have Z1653:=zu 31 1 [30,29,23] (by decide)
  have Z1656:=zu 31 1 [30,27,23] (by decide)
  have Z1662:=zu 31 1 [29,27,23] (by decide)
  have Z1674:=zl 31 1 [30,29,27,15,63] (by decide)
  have Z1675:=zl 31 1 [30,29,23,15,63] (by decide)
  have Z1676:=zl 31 1 [30,27,23,15,63] (by decide)
  have Z1677:=zl 31 1 [29,27,23,15,63] (by decide)
  have Z1731:=m.sepC 33 (by decide)
  have Z1742:=zu 33 0 [35,37,41] (by decide)
  have Z1754:=zl 33 0 [32,35,37,49,1] (by decide)
  have Z1755:=zl 33 0 [32,35,41,49,1] (by decide)
  have Z1756:=zl 33 0 [32,37,41,49,1] (by decide)
  have Z1768:=zu 33 1 [35,37,41] (by decide)
  have Z1772:=zu 33 1 [35,41,1] (by decide)
  have Z1774:=zu 33 1 [37,41,49] (by decide)
  have Z1775:=zu 33 1 [37,41,1] (by decide)
  have Z1776:=zu 33 1 [37,49,1] (by decide)
  have Z1778:=zl 33 1 [32,35,37,41,49] (by decide)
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
  have Z1869:=zu 35 1 [34,39,51] (by decide)
  have Z1873:=zu 35 1 [34,51,3] (by decide)
  have Z1875:=zu 35 1 [33,39,51] (by decide)
  have Z1876:=zu 35 1 [33,39,3] (by decide)
  have Z1879:=zu 35 1 [33,51,3] (by decide)
  have Z1880:=zu 35 1 [39,43,51] (by decide)
  have Z1882:=zu 35 1 [39,51,3] (by decide)
  have Z1883:=zu 35 1 [43,51,3] (by decide)
  have Z1884:=zl 35 1 [34,33,39,43,51] (by decide)
  have Z1885:=zl 35 1 [34,33,39,43,3] (by decide)
  have Z1886:=zl 35 1 [34,33,39,51,3] (by decide)
  have Z1887:=zl 35 1 [34,33,43,51,3] (by decide)
  have Z1888:=zl 35 1 [34,39,43,51,3] (by decide)
  have Z1889:=zl 35 1 [33,39,43,51,3] (by decide)
  have Z1939:=zl 36 1 [37,38,32,52,4] (by decide)
  have Z1943:=m.sepC 37 (by decide)
  have Z1949:=zu 37 0 [36,33,53] (by decide)
  have Z1955:=zu 37 0 [39,33,53] (by decide)
  have Z1956:=zu 37 0 [39,33,5] (by decide)
  have Z1959:=zu 37 0 [39,53,5] (by decide)
  have Z1960:=zu 37 0 [33,45,53] (by decide)
  have Z1962:=zu 37 0 [33,53,5] (by decide)
  have Z1964:=zl 37 0 [36,39,33,45,53] (by decide)
  have Z1965:=zl 37 0 [36,39,33,45,5] (by decide)
  have Z1966:=zl 37 0 [36,39,33,53,5] (by decide)
  have Z1969:=zl 37 0 [39,33,45,53,5] (by decide)
  have Z1972:=zu 37 1 [36,39,53] (by decide)
  have Z1973:=zu 37 1 [36,39,5] (by decide)
  have Z1975:=zu 37 1 [36,33,53] (by decide)
  have Z1976:=zu 37 1 [36,33,5] (by decide)
  have Z1979:=zu 37 1 [36,53,5] (by decide)
  have Z1981:=zu 37 1 [39,33,53] (by decide)
  have Z1982:=zu 37 1 [39,33,5] (by decide)
  have Z1983:=zu 37 1 [39,45,53] (by decide)
  have Z1984:=zu 37 1 [39,45,5] (by decide)
  have Z1985:=zu 37 1 [39,53,5] (by decide)
  have Z1986:=zu 37 1 [33,45,53] (by decide)
  have Z1988:=zu 37 1 [33,53,5] (by decide)
  have Z1989:=zu 37 1 [45,53,5] (by decide)
  have Z1990:=zl 37 1 [36,39,33,45,53] (by decide)
  have Z1991:=zl 37 1 [36,39,33,45,5] (by decide)
  have Z1992:=zl 37 1 [36,39,33,53,5] (by decide)
  have Z1993:=zl 37 1 [36,39,45,53,5] (by decide)
  have Z1994:=zl 37 1 [36,33,45,53,5] (by decide)
  have Z1995:=zl 37 1 [39,33,45,53,5] (by decide)
  have Z1996:=m.sepC 38 (by decide)
  have Z2006:=zu 38 0 [39,54,6] (by decide)
  have Z2017:=zl 38 0 [39,36,34,46,54] (by decide)
  have Z2018:=zl 38 0 [39,36,34,46,6] (by decide)
  have Z2020:=zl 38 0 [39,36,46,54,6] (by decide)
  have Z2021:=zl 38 0 [39,34,46,54,6] (by decide)
  have Z2022:=zl 38 0 [36,34,46,54,6] (by decide)
  have Z2032:=zu 38 1 [39,54,6] (by decide)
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
  have Z2077:=zu 39 1 [38,37,47] (by decide)
  have Z2078:=zu 39 1 [38,37,55] (by decide)
  have Z2079:=zu 39 1 [38,37,7] (by decide)
  have Z2081:=zu 39 1 [38,35,55] (by decide)
  have Z2082:=zu 39 1 [38,35,7] (by decide)
  have Z2083:=zu 39 1 [38,47,55] (by decide)
  have Z2084:=zu 39 1 [38,47,7] (by decide)
  have Z2085:=zu 39 1 [38,55,7] (by decide)
  have Z2086:=zu 39 1 [37,35,47] (by decide)
  have Z2087:=zu 39 1 [37,35,55] (by decide)
  have Z2088:=zu 39 1 [37,35,7] (by decide)
  have Z2089:=zu 39 1 [37,47,55] (by decide)
  have Z2090:=zu 39 1 [37,47,7] (by decide)
  have Z2091:=zu 39 1 [37,55,7] (by decide)
  have Z2092:=zu 39 1 [35,47,55] (by decide)
  have Z2093:=zu 39 1 [35,47,7] (by decide)
  have Z2094:=zu 39 1 [35,55,7] (by decide)
  have Z2095:=zu 39 1 [47,55,7] (by decide)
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
  have Z2197:=zu 41 1 [43,57,9] (by decide)
  have Z2199:=zu 41 1 [45,33,9] (by decide)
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
  have Z2329:=m.sepC 45 (by decide)
  have Z2359:=zu 45 1 [44,47,13] (by decide)
  have Z2362:=zu 45 1 [44,41,13] (by decide)
  have Z2364:=zu 45 1 [44,37,13] (by decide)
  have Z2435:=m.sepC 47 (by decide)
  have Z2457:=zl 47 0 [46,45,43,39,15] (by decide)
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
  have Z2636:=zu 51 0 [50,59,35] (by decide)
  have Z2645:=zu 51 0 [55,59,35] (by decide)
  have Z2646:=zu 51 0 [55,59,19] (by decide)
  have Z2647:=zu 51 0 [55,35,19] (by decide)
  have Z2648:=zu 51 0 [59,35,19] (by decide)
  have Z2649:=zl 51 0 [50,49,55,59,35] (by decide)
  have Z2650:=zl 51 0 [50,49,55,59,19] (by decide)
  have Z2651:=zl 51 0 [50,49,55,35,19] (by decide)
  have Z2652:=zl 51 0 [50,49,59,35,19] (by decide)
  have Z2653:=zl 51 0 [50,55,59,35,19] (by decide)
  have Z2654:=zl 51 0 [49,55,59,35,19] (by decide)
  have Z2659:=zu 51 1 [50,55,59] (by decide)
  have Z2662:=zu 51 1 [50,59,35] (by decide)
  have Z2665:=zu 51 1 [49,55,59] (by decide)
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
  have Z2750:=zu 53 0 [55,37,21] (by decide)
  have Z2755:=zl 53 0 [52,55,49,61,37] (by decide)
  have Z2756:=zl 53 0 [52,55,49,61,21] (by decide)
  have Z2763:=zu 53 1 [52,55,37] (by decide)
  have Z2772:=zu 53 1 [55,49,37] (by decide)
  have Z2781:=zl 53 1 [52,55,49,61,37] (by decide)
  have Z2782:=zl 53 1 [52,55,49,61,21] (by decide)
  have Z2783:=zl 53 1 [52,55,49,37,21] (by decide)
  have Z2784:=zl 53 1 [52,55,61,37,21] (by decide)
  have Z2785:=zl 53 1 [52,49,61,37,21] (by decide)
  have Z2786:=zl 53 1 [55,49,61,37,21] (by decide)
  have Z2787:=m.sepC 54 (by decide)
  have Z2795:=zu 54 0 [55,62,38] (by decide)
  have Z2796:=zu 54 0 [55,62,22] (by decide)
  have Z2797:=zu 54 0 [55,38,22] (by decide)
  have Z2807:=zu 54 0 [62,38,22] (by decide)
  have Z2809:=zl 54 0 [55,52,50,62,22] (by decide)
  have Z2810:=zl 54 0 [55,52,50,38,22] (by decide)
  have Z2815:=zu 54 1 [55,52,62] (by decide)
  have Z2816:=zu 54 1 [55,52,38] (by decide)
  have Z2818:=zu 54 1 [55,50,62] (by decide)
  have Z2821:=zu 54 1 [55,62,38] (by decide)
  have Z2830:=zu 54 1 [50,62,38] (by decide)
  have Z2835:=zl 54 1 [55,52,50,62,22] (by decide)
  have Z2836:=zl 54 1 [55,52,50,38,22] (by decide)
  have Z2837:=zl 54 1 [55,52,62,38,22] (by decide)
  have Z2838:=zl 54 1 [55,50,62,38,22] (by decide)
  have Z2839:=zl 54 1 [52,50,62,38,22] (by decide)
  have Z2840:=m.sepC 55 (by decide)
  have Z2841:=zu 55 0 [54,53,51] (by decide)
  have Z2842:=zu 55 0 [54,53,63] (by decide)
  have Z2843:=zu 55 0 [54,53,39] (by decide)
  have Z2845:=zu 55 0 [54,51,63] (by decide)
  have Z2848:=zu 55 0 [54,63,39] (by decide)
  have Z2849:=zu 55 0 [54,63,23] (by decide)
  have Z2851:=zu 55 0 [53,51,63] (by decide)
  have Z2852:=zu 55 0 [53,51,39] (by decide)
  have Z2854:=zu 55 0 [53,63,39] (by decide)
  have Z2857:=zu 55 0 [51,63,39] (by decide)
  have Z2858:=zu 55 0 [51,63,23] (by decide)
  have Z2859:=zu 55 0 [51,39,23] (by decide)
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
  have Z2890:=zl 55 1 [54,53,63,39,23] (by decide)
  have Z2891:=zl 55 1 [54,51,63,39,23] (by decide)
  have Z2892:=zl 55 1 [53,51,63,39,23] (by decide)
  have Z2893:=m.sepC 56 (by decide)
  have Z2916:=zl 56 0 [57,58,60,40,24] (by decide)
  have Z2942:=zl 56 1 [57,58,60,40,24] (by decide)
  have Z2946:=m.sepC 57 (by decide)
  have Z2962:=zu 57 0 [59,41,25] (by decide)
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
  have Z3047:=zl 58 1 [59,56,62,50,26] (by decide)
  have Z3052:=m.sepC 59 (by decide)
  have Z3053:=zu 59 0 [58,57,63] (by decide)
  have Z3057:=zu 59 0 [58,63,51] (by decide)
  have Z3063:=zu 59 0 [57,63,51] (by decide)
  have Z3065:=zu 59 0 [57,63,27] (by decide)
  have Z3067:=zu 59 0 [57,51,27] (by decide)
  have Z3070:=zu 59 0 [63,51,27] (by decide)
  have Z3071:=zu 59 0 [63,43,27] (by decide)
  have Z3076:=zl 59 0 [58,57,51,43,27] (by decide)
  have Z3080:=zu 59 1 [58,57,51] (by decide)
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
  have Z3153:=zl 60 1 [61,62,56,52,28] (by decide)
  have Z3211:=m.sepC 62 (by decide)
  have Z3220:=zu 62 0 [63,54,30] (by decide)
  have Z3229:=zu 62 0 [58,54,30] (by decide)
  have Z3237:=zl 62 0 [60,58,54,46,30] (by decide)
  have Z3248:=zu 62 1 [60,58,54] (by decide)
  have Z3252:=zu 62 1 [60,54,30] (by decide)
  have Z3258:=zl 62 1 [63,60,58,54,46] (by decide)
  have Z3260:=zl 62 1 [63,60,58,46,30] (by decide)
  have Z3261:=zl 62 1 [63,60,54,46,30] (by decide)
  have Z3262:=zl 62 1 [63,58,54,46,30] (by decide)
  have Z3263:=zl 62 1 [60,58,54,46,30] (by decide)
  have Z3269:=zu 63 0 [62,59,55] (by decide)
  have Z3270:=zu 63 0 [62,59,47] (by decide)
  have Z3272:=zu 63 0 [62,55,47] (by decide)
  have Z3281:=zu 63 0 [59,55,47] (by decide)
  have Z3317:=zb 0 0 (by decide)
  have Z3318:=m.conC 0 (by decide)
  have Z3321:=zb 0 2 (by decide)
  have Z3322:=m.conC 2 (by decide)
  have Z3324:=m.conC 3 (by decide)
  have Z3326:=m.conC 4 (by decide)
  have Z3328:=m.conC 5 (by decide)
  have Z3339:=m.conC 11 (by decide)
  have Z3357:=zb 3 4 (by decide)
  have Z3359:=zb 3 5 (by decide)
  have Z3375:=zb 5 2 (by decide)
  have Z3378:=zb 5 4 (by decide)
  have Z3392:=zb 7 0 (by decide)
  have Z3394:=zb 7 2 (by decide)
  have Z3395:=zb 7 3 (by decide)
  have Z3399:=zb 7 5 (by decide)
  have Z3401:=zb 8 0 (by decide)
  have Z3412:=zb 9 0 (by decide)
  have Z3417:=zb 9 3 (by decide)
  have Z3418:=zb 9 4 (by decide)
  have Z3420:=zb 9 5 (by decide)
  have Z3432:=zb 11 0 (by decide)
  have Z3433:=zb 11 1 (by decide)
  have Z3434:=zb 11 2 (by decide)
  have Z3436:=zb 11 3 (by decide)
  have Z3437:=zb 11 4 (by decide)
  have Z3439:=zb 11 5 (by decide)
  have Z3460:=zb 14 0 (by decide)
  have Z3462:=zb 14 1 (by decide)
  have Z3463:=zb 14 2 (by decide)
  have Z3464:=zb 14 3 (by decide)
  have Z3465:=zb 14 4 (by decide)
  have Z3467:=zb 14 5 (by decide)
  have Z3489:=zb 17 1 (by decide)
  have Z3491:=zb 17 2 (by decide)
  have Z3493:=zb 17 3 (by decide)
  have Z3495:=zb 17 4 (by decide)
  have Z3496:=zb 17 5 (by decide)
  have Z3498:=zb 18 0 (by decide)
  have Z3500:=zb 18 1 (by decide)
  have Z3501:=zb 18 2 (by decide)
  have Z3506:=zb 18 5 (by decide)
  have Z3517:=zb 20 0 (by decide)
  have Z3519:=zb 20 1 (by decide)
  have Z3521:=zb 20 2 (by decide)
  have Z3536:=zb 22 0 (by decide)
  have Z3540:=zb 22 3 (by decide)
  have Z3545:=zb 23 0 (by decide)
  have Z3553:=zb 24 0 (by decide)
  have Z3557:=zb 24 2 (by decide)
  have Z3564:=zb 25 1 (by decide)
  have Z3570:=zb 25 5 (by decide)
  intro h16 h62 h64 h78 h80 h84 h86 h87 h90 h96 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := (m.pinC 0 0 (by decide))
  have u65 := (m.pinC 0 1 (by decide))
  have u14 := (R u78 (m.sepC 13 (by decide)) 78)
  have u32 := (R u96 (m.sepC 31 (by decide)) 96)
  have u43 := (m.pinC 42 0 (by decide))
  have u107 := (m.pinC 42 1 (by decide))
  have u45 := (m.pinC 44 0 (by decide))
  have u109 := (m.pinC 44 1 (by decide))
  have u49 := (m.pinC 48 0 (by decide))
  have u113 := (m.pinC 48 1 (by decide))
  have u128 := (R u64 (m.sepC 63 (by decide)) 64)
  have bk1 := C4Bank424224423x1 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u1 (@R f) m.upC
  have bk43 := C4Bank424224423x43 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u43 (@R f) m.upC
  have bk45 := C4Bank424224423x45 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u45 (@R f) m.upC
  have bk49 := C4Bank424224423x49 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u49 (@R f) m.upC
  have bk65 := C4Bank424224423x65 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u65 (@R f) m.upC
  have bk107 := C4Bank424224423x107 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u107 (@R f) m.upC
  have bk109 := C4Bank424224423x109 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u109 (@R f) m.upC
  have bk113 := C4Bank424224423x113 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u113 (@R f) m.upC
  have good : Claims4 f s29709 := ⟨⟨⟨⟨⟨⟨bk1.1.1.1.1.2.1,(zb 26 0 (by decide)),(zp false [17,20,51] [] 0 0 (by decide)),bk1.1.1.1.1.2.1⟩,⟨Z982,(zp true [7,59,62] [] 0 0 (by decide)),Z982,Z982⟩,⟨Z1853,(R (zp true [25,59,62] [] 0 0 (by decide)) u90 90),Z1853,Z1853⟩,⟨bk49.1.2.2.2.2.2,(zp false [5,6,53] [] 0 0 (by decide)),bk49.1.2.2.2.2.2,bk49.1.2.2.2.2.2⟩⟩,⟨⟨Z185,(zb 54 5 (by decide)),(zp false [18,27,54] [] 0 0 (by decide)),Z185⟩,⟨Z1159,(R (zp true [14,21,41] [] 0 0 (by decide)) u86 86),Z1159,Z1159⟩,⟨Z2022,(R (R (zp true [47,61,62] [] 0 0 (by decide)) u62 62) u126 126),Z2022,Z2022⟩,⟨Z2734,(zp false [5,29,39] [] 0 0 (by decide)),Z2734,Z2734⟩⟩,⟨⟨Z380,(R (zp true [19,55] [32] 0 1 (by decide)) u84 84),(zp false [23,29,57] [] 0 0 (by decide)),Z380⟩,⟨Z1366,(R (zp true [19,35,38] [] 0 0 (by decide)) u84 84),Z1366,Z1366⟩,⟨Z2177,(zp false [18,29] [40] 1 0 (by decide)),Z2177,Z2177⟩,⟨bk113.2.2.2.2.2.2,(R (R (zp false [9,15,51] [] 0 0 (by decide)) u16 16) u80 80),bk113.2.2.2.2.2.2,bk113.2.2.2.2.2.2⟩⟩,⟨⟨Z611,(zp true [47,55] [32] 0 1 (by decide)),Z611,Z611⟩,⟨Z1572,(R (R (R (zp true [21,61,62] [] 0 0 (by decide)) u62 62) u86 86) u126 126),Z1572,Z1572⟩,⟨bk109.2.1.1.1.1,(zp false [3,6,39] [] 0 0 (by decide)),bk109.2.1.1.1.1,bk109.2.1.1.1.1⟩,⟨Z3237,(R (R (zp false [15,20,23] [] 0 0 (by decide)) u16 16) u80 80),Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(zb 33 4 (by decide)),(zp false [17,24,51] [] 0 0 (by decide)),(R u65 Z34 65)⟩,⟨Z1000,(R (zp true [11,21,35] [] 0 0 (by decide)) u86 86),Z1000,Z1000⟩,⟨Z1886,(R (R (zp true [28,37,61] [] 0 0 (by decide)) u62 62) u126 126),Z1886,Z1886⟩,⟨bk49.2.1.1.2.2.2,(R (R (zp false [5,15,39] [] 0 0 (by decide)) u16 16) u80 80),bk49.2.1.1.2.2.2,bk49.2.1.1.2.2.2⟩⟩,⟨⟨bk65.2.2.2.1.1,(zp true [7,11] [32] 0 1 (by decide)),(zp false [20,23,27] [] 0 0 (by decide)),bk65.2.2.2.1.1⟩,⟨Z1207,(R (R (R (zp true [14,25,61] [] 0 0 (by decide)) u62 62) u90 90) u126 126),Z1207,Z1207⟩,⟨Z2057,(zp false [5,29] [46] 0 1 (by decide)),Z2057,Z2057⟩,⟨Z2807,(R (R (zp false [6,15,20] [] 0 0 (by decide)) u16 16) u80 80),Z2807,Z2807⟩⟩,⟨⟨bk1.2.2.2.2.1.2,(R (zp true [22,35] [32] 0 1 (by decide)) u87 87),(zp false [24,39,53] [] 0 0 (by decide)),bk1.2.2.2.2.1.2⟩,⟨Z1411,(R (R (R (zp true [19,55,61] [] 0 0 (by decide)) u62 62) u84 84) u126 126),Z1411,Z1411⟩,⟨bk43.2.1.1.2.1.2,(zp false [23,51] [46] 0 1 (by decide)),bk43.2.1.1.2.1.2,bk43.2.1.1.2.1.2⟩,⟨bk43.2.2.2.2.1.2,(zp false [9,20,24] [] 0 0 (by decide)),bk43.2.2.2.2.1.2,bk43.2.2.2.2.1.2⟩⟩,⟨⟨(R u78 Z702 78),(R (zp true [7,19,35] [] 0 0 (by decide)) u84 84),(R u78 Z702 78),(R u78 Z702 78)⟩,⟨(R u96 Z1608 96),(R (zp true [22,28,62] [] 0 0 (by decide)) u87 87),(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨bk109.2.2.1.1.1,(zp false [3,17,18] [] 0 0 (by decide)),bk109.2.2.1.1.1,bk109.2.2.1.1.1⟩,⟨Z3324,(R (R (zp false [15,23,53] [] 0 0 (by decide)) u16 16) u80 80),Z3324,Z3324⟩⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.2,(zb 39 2 (by decide)),(zp false [17,30,53] [] 0 0 (by decide)),bk65.1.2.2.1.2.2⟩,⟨(R (R Z1091 u86 86) u87 87),(R (R (zp true [11,28,61] [] 0 0 (by decide)) u62 62) u126 126),(R (R Z1091 u86 86) u87 87),(R (R Z1091 u86 86) u87 87)⟩,⟨Z1959,(zp true [35,38,55] [] 0 0 (by decide)),Z1959,Z1959⟩,⟨Z2648,(zp false [5,17,57] [] 0 0 (by decide)),Z2648,Z2648⟩⟩,⟨⟨Z300,(R (zp true [11,22] [32] 0 1 (by decide)) u87 87),(zp false [20,29,33] [] 0 0 (by decide)),Z300⟩,⟨Z1293,(zp true [14,47,62] [] 0 0 (by decide)),Z1293,Z1293⟩,⟨Z2078,(R (R (zp false [15,17] [40] 1 0 (by decide)) u16 16) u80 80),Z2078,Z2078⟩,⟨Z2843,(zp false [6,17,57] [] 0 0 (by decide)),Z2843,Z2843⟩⟩,⟨⟨(R u78 Z492 78),(R (R (R (zp true [25,61] [32] 0 1 (by decide)) u62 62) u90 90) u126 126),(zp false [29,33,54] [] 0 0 (by decide)),(R u78 Z492 78)⟩,⟨(R u96 Z1446 96),(R (zp true [21,26,37] [] 0 0 (by decide)) u86 86),(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u107 Z2241 107),(zp false [29,30] [46] 0 1 (by decide)),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u64 Z3053 64),(zp false [9,24,57] [] 0 0 (by decide)),(R u64 Z3053 64),(R u64 Z3053 64)⟩⟩,⟨⟨(R Z748 u16 16),(R (zp true [7,22,55] [] 0 0 (by decide)) u87 87),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u113 bk65.2.1.2.2.1.1 113),(R (zp true [22,55,59] [] 0 0 (by decide)) u87 87),(R u113 bk65.2.1.2.2.1.1 113),(R u113 bk65.2.1.2.2.1.1 113)⟩,⟨(R Z2482 u128 128),(zp false [3,20,23] [] 0 0 (by decide)),(R Z2482 u128 128),(R Z2482 u128 128)⟩,⟨Z3420,(R (R (zp false [15,29,39] [] 0 0 (by decide)) u16 16) u80 80),Z3420,Z3420⟩⟩⟩,⟨⟨⟨Z139,(zb 47 3 (by decide)),(zp false [18,23,24] [] 0 0 (by decide)),Z139⟩,⟨Z1109,(zp true [11,55,62] [] 0 0 (by decide)),Z1109,Z1109⟩,⟨Z1985,(R (R (zp true [37,59,61] [] 0 0 (by decide)) u62 62) u126 126),Z1985,Z1985⟩,⟨(R Z2679 u84 84),(zp false [5,23,27] [] 0 0 (by decide)),(R Z2679 u84 84),(R Z2679 u84 84)⟩⟩,⟨⟨(R Z351 u87 87),(zp true [14,35] [32] 0 1 (by decide)),(zp false [23,24,27] [] 0 0 (by decide)),(R Z351 u87 87)⟩,⟨Z1318,(R (R (zp true [19,25,37] [] 0 0 (by decide)) u84 84) u90 90),Z1318,Z1318⟩,⟨Z2095,(zp false [17,24] [40] 1 0 (by decide)),Z2095,Z2095⟩,⟨Z2876,(zp false [6,29,51] [] 0 0 (by decide)),Z2876,Z2876⟩⟩,⟨⟨bk107.1.1.1.2.1.2,(zp true [28,62] [32] 0 1 (by decide)),bk107.1.1.1.2.1.2,bk107.1.1.1.2.1.2⟩,⟨Z1499,(R (zp true [21,37,59] [] 0 0 (by decide)) u86 86),Z1499,Z1499⟩,⟨bk107.2.1.2.2.2.1,(zp false [3,5,23] [] 0 0 (by decide)),bk107.2.1.2.2.2.1,bk107.2.1.2.2.2.1⟩,⟨(R Z3101 u128 128),(R (R (zp false [15,17,30] [] 0 0 (by decide)) u16 16) u80 80),(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩,⟨⟨(R u113 bk65.2.1.1.1.1 113),(zp true [7,35,59] [] 0 0 (by decide)),(R u113 bk65.2.1.1.1.1 113),(R u113 bk65.2.1.1.1.1 113)⟩,⟨Z1781,(R (R (R (zp true [25,35,61] [] 0 0 (by decide)) u62 62) u90 90) u126 126),Z1781,Z1781⟩,⟨bk113.1.1.2.1.1,(zp false [3,27,54] [] 0 0 (by decide)),bk113.1.1.2.1.1,bk113.1.1.2.1.1⟩,⟨Z3495,(zp false [17,18,23] [] 0 0 (by decide)),Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.1,(zb 26 4 (by decide)),(zp false [17,23,24] [] 0 0 (by decide)),bk65.1.1.1.2.2.1⟩,⟨(R Z986 u84 84),(R (R (zp true [11,14,61] [] 0 0 (by decide)) u62 62) u126 126),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1862,(R (R (zp true [26,28,61] [] 0 0 (by decide)) u62 62) u126 126),Z1862,Z1862⟩,⟨bk113.1.2.2.1.2.1,(zp false [5,9,27] [] 0 0 (by decide)),bk113.1.2.2.1.2.1,bk113.1.2.2.1.2.1⟩⟩,⟨⟨(R Z191 u84 84),(zb 57 4 (by decide)),(zp false [18,29,51] [] 0 0 (by decide)),(R Z191 u84 84)⟩,⟨Z1163,(R (zp true [14,21,62] [] 0 0 (by decide)) u86 86),Z1163,Z1163⟩,⟨Z2044,(R (R (zp true [59,61,62] [] 0 0 (by decide)) u62 62) u126 126),Z2044,Z2044⟩,⟨Z2763,(zp false [5,29,57] [] 0 0 (by decide)),Z2763,Z2763⟩⟩,⟨⟨Z389,(R (zp true [21,28] [32] 0 1 (by decide)) u86 86),(zp false [23,33,57] [] 0 0 (by decide)),Z389⟩,⟨Z1383,(R (R (R (zp true [19,35,61] [] 0 0 (by decide)) u62 62) u84 84) u126 126),Z1383,Z1383⟩,⟨Z2199,(zp false [18,51] [46] 0 1 (by decide)),Z2199,Z2199⟩,⟨Z2970,(zp false [9,17,20] [] 0 0 (by decide)),Z2970,Z2970⟩⟩,⟨⟨Z615,(zp true [55,62] [32] 0 1 (by decide)),Z615,Z615⟩,⟨Z1586,(R (R (R (R (zp true [22,25,61] [] 0 0 (by decide)) u62 62) u87 87) u90 90) u126 126),Z1586,Z1586⟩,⟨bk109.2.1.1.1.2,(R (R (zp false [3,9,15] [] 0 0 (by decide)) u16 16) u80 80),bk109.2.1.1.1.2,bk109.2.1.1.1.2⟩,⟨(R Z3260 u128 128),(R (R (zp false [15,20,30] [] 0 0 (by decide)) u16 16) u80 80),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.1,(zb 35 1 (by decide)),(zp false [17,27,30] [] 0 0 (by decide)),bk1.1.2.1.2.1.1⟩,⟨Z1004,(R (R (R (zp true [11,21,61] [] 0 0 (by decide)) u62 62) u86 86) u126 126),Z1004,Z1004⟩,⟨bk45.1.1.2.2.1,(R (R (zp true [28,47,61] [] 0 0 (by decide)) u62 62) u126 126),bk45.1.1.2.2.1,bk45.1.1.2.2.1⟩,⟨bk113.2.1.2.1.2.1,(R (R (zp false [5,15,57] [] 0 0 (by decide)) u16 16) u80 80),bk113.2.1.2.1.2.1,bk113.2.1.2.1.2.1⟩⟩,⟨⟨Z247,(R (zp true [7,25] [32] 0 1 (by decide)) u90 90),(zp false [20,23,51] [] 0 0 (by decide)),Z247⟩,⟨Z1214,(zp true [14,28,35] [] 0 0 (by decide)),Z1214,Z1214⟩,⟨Z2061,(R (R (zp false [6,15] [46] 0 1 (by decide)) u16 16) u80 80),Z2061,Z2061⟩,⟨Z2816,(R (R (zp false [6,15,29] [] 0 0 (by decide)) u16 16) u80 80),Z2816,Z2816⟩⟩,⟨⟨bk65.2.2.2.2.1.2,(R (zp true [22,55] [32] 0 1 (by decide)) u87 87),(zp false [27,29,53] [] 0 0 (by decide)),bk65.2.2.2.2.1.2⟩,⟨Z1416,(R (R (R (zp true [19,61,62] [] 0 0 (by decide)) u62 62) u84 84) u126 126),Z1416,Z1416⟩,⟨bk107.1.2.2.2.1.2,(zp false [24,27] [46] 0 1 (by decide)),bk107.1.2.2.2.1.2,bk107.1.2.2.2.1.2⟩,⟨bk43.2.2.1.2.2.1,(zp false [9,20,53] [] 0 0 (by decide)),bk43.2.2.1.2.2.1,bk43.2.2.1.2.2.1⟩⟩,⟨⟨(R u78 Z715 78),(R (R (R (zp true [7,19,61] [] 0 0 (by decide)) u62 62) u84 84) u126 126),(R u78 Z715 78),(R u78 Z715 78)⟩,⟨Z1617,(R (zp true [22,37,47] [] 0 0 (by decide)) u87 87),Z1617,Z1617⟩,⟨(R u109 (R u78 Z2362 78) 109),(zp false [3,17,27] [] 0 0 (by decide)),(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,⟨Z3357,(R (R (zp false [15,24,29] [] 0 0 (by decide)) u16 16) u80 80),Z3357,Z3357⟩⟩⟩,⟨⟨⟨bk1.2.1.2.1.2.2,(zb 41 5 (by decide)),(zp false [17,39,53] [] 0 0 (by decide)),bk1.2.1.2.1.2.2⟩,⟨Z1097,(zp true [11,35,62] [] 0 0 (by decide)),Z1097,Z1097⟩,⟨Z1965,(R (R (zp true [35,47,61] [] 0 0 (by decide)) u62 62) u126 126),Z1965,Z1965⟩,⟨Z2652,(zp false [5,18,51] [] 0 0 (by decide)),Z2652,Z2652⟩⟩,⟨⟨Z320,(zp true [11,35] [32] 0 1 (by decide)),(zp false [20,29,54] [] 0 0 (by decide)),Z320⟩,⟨(R Z1305 u90 90),(R (R (zp true [19,21,59] [] 0 0 (by decide)) u84 84) u86 86),(R Z1305 u90 90),(R Z1305 u90 90)⟩,⟨Z2083,(R (R (zp false [15,20] [46] 0 1 (by decide)) u16 16) u80 80),Z2083,Z2083⟩,⟨(R u64 Z2851 64),(zp false [6,20,30] [] 0 0 (by decide)),(R u64 Z2851 64),(R u64 Z2851 64)⟩⟩,⟨⟨(R u78 Z503 78),(zp true [26,37] [32] 0 1 (by decide)),(zp false [29,39,57] [] 0 0 (by decide)),(R u78 Z503 78)⟩,⟨Z1466,(R (zp true [21,26,59] [] 0 0 (by decide)) u86 86),Z1466,Z1466⟩,⟨bk43.2.1.2.2.1.1,(zp false [29,51] [40] 1 0 (by decide)),bk43.2.1.2.2.1.1,bk43.2.1.2.2.1.1⟩,⟨Z3067,(zp false [9,27,57] [] 0 0 (by decide)),Z3067,Z3067⟩⟩,⟨⟨(R Z772 u80 80),(R (zp true [7,25,35] [] 0 0 (by decide)) u90 90),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1742,(R (zp true [22,59,62] [] 0 0 (by decide)) u87 87),Z1742,Z1742⟩,⟨(R (R Z2486 u80 80) u128 128),(zp false [3,20,39] [] 0 0 (by decide)),(R (R Z2486 u80 80) u128 128),(R (R Z2486 u80 80) u128 128)⟩,⟨Z3436,(R (R (zp false [15,29,57] [] 0 0 (by decide)) u16 16) u80 80),Z3436,Z3436⟩⟩⟩,⟨⟨⟨Z159,(zb 48 2 (by decide)),(zp false [18,23,39] [] 0 0 (by decide)),Z159⟩,⟨Z1113,(R (R (zp true [14,19,22] [] 0 0 (by decide)) u84 84) u87 87),Z1113,Z1113⟩,⟨Z1990,(zp true [38,47,55] [] 0 0 (by decide)),Z1990,Z1990⟩,⟨bk49.2.1.2.2.2.2,(zp false [5,23,53] [] 0 0 (by decide)),bk49.2.1.2.2.2.2,bk49.2.1.2.2.2.2⟩⟩,⟨⟨Z356,(R (R (zp true [14,61] [16] 1 0 (by decide)) u62 62) u126 126),(zp false [23,24,57] [] 0 0 (by decide)),Z356⟩,⟨Z1322,(R (R (zp true [19,25,55] [] 0 0 (by decide)) u84 84) u90 90),Z1322,Z1322⟩,⟨Z2100,(zp false [17,29] [40] 1 0 (by decide)),Z2100,Z2100⟩,⟨Z2885,(zp false [6,33,54] [] 0 0 (by decide)),Z2885,Z2885⟩⟩,⟨⟨Z565,(zp true [35,55] [32] 0 1 (by decide)),Z565,Z565⟩,⟨Z1505,(R (zp true [21,38,59] [] 0 0 (by decide)) u86 86),Z1505,Z1505⟩,⟨bk107.2.1.1.2.2.1,(zp false [3,5,53] [] 0 0 (by decide)),bk107.2.1.1.2.2.1,bk107.2.1.1.2.2.1⟩,⟨Z3105,(R (R (zp false [15,17,53] [] 0 0 (by decide)) u16 16) u80 80),Z3105,Z3105⟩⟩,⟨⟨Z908,(zp true [7,37,47] [] 0 0 (by decide)),Z908,Z908⟩,⟨bk43.1.2.1.1.1,(R (zp true [25,37,62] [] 0 0 (by decide)) u90 90),bk43.1.2.1.1.1,bk43.1.2.1.1.1⟩,⟨bk113.1.2.1.1.2.2,(zp false [3,29,51] [] 0 0 (by decide)),bk113.1.2.1.1.2.2,bk113.1.2.1.1.2.2⟩,⟨Z3501,(zp false [17,18,30] [] 0 0 (by decide)),Z3501,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.2,(zb 28 1 (by decide)),(zp false [17,23,39] [] 0 0 (by decide)),bk65.1.1.2.1.2.2⟩,⟨Z992,(R (zp true [11,19,28] [] 0 0 (by decide)) u84 84),Z992,Z992⟩,⟨Z1875,(zp true [26,47,62] [] 0 0 (by decide)),Z1875,Z1875⟩,⟨bk113.1.2.2.2.1,(R (R (zp false [5,15,18] [] 0 0 (by decide)) u16 16) u80 80),bk113.1.2.2.2.1,bk113.1.2.2.2.1⟩⟩,⟨⟨bk1.2.2.1.1.2.2,(m.conC 8 (by decide)),(zp false [18,30,39] [] 0 0 (by decide)),bk1.2.2.1.1.2.2⟩,⟨Z1167,(R (zp true [14,22,37] [] 0 0 (by decide)) u87 87),Z1167,Z1167⟩,⟨Z2049,(zp false [3,29] [40] 1 0 (by decide)),Z2049,Z2049⟩,⟨(R Z2783 u86 86),(zp false [5,39,53] [] 0 0 (by decide)),(R Z2783 u86 86),(R Z2783 u86 86)⟩⟩,⟨⟨Z398,(R (R (R (zp true [21,61] [32] 0 1 (by decide)) u62 62) u86 86) u126 126),(zp false [23,53,57] [] 0 0 (by decide)),Z398⟩,⟨Z1390,(R (R (R (zp true [19,38,61] [] 0 0 (by decide)) u62 62) u84 84) u126 126),Z1390,Z1390⟩,⟨Z2204,(zp false [20,39] [46] 0 1 (by decide)),Z2204,Z2204⟩,⟨(R Z2993 u126 126),(zp false [9,17,29] [] 0 0 (by decide)),(R Z2993 u126 126),(R Z2993 u126 126)⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),(zp true [7,11,41] [] 0 0 (by decide)),(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨Z1590,(R (R (R (zp true [22,26,61] [] 0 0 (by decide)) u62 62) u87 87) u126 126),Z1590,Z1590⟩,⟨bk109.1.2.1.2.1,(R (R (zp false [3,15,23] [] 0 0 (by decide)) u16 16) u80 80),bk109.1.2.1.2.1,bk109.1.2.1.2.1⟩,⟨(R u64 Z3269 64),(R (R (zp false [15,20,53] [] 0 0 (by decide)) u16 16) u80 80),(R u64 Z3269 64),(R u64 Z3269 64)⟩⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.1,(zb 37 1 (by decide)),(zp false [17,27,57] [] 0 0 (by decide)),bk1.1.2.1.1.2.1⟩,⟨Z1008,(R (zp true [11,25,35] [] 0 0 (by decide)) u90 90),Z1008,Z1008⟩,⟨bk109.1.1.2.2.2.2,(R (R (zp true [28,59,61] [] 0 0 (by decide)) u62 62) u126 126),bk109.1.1.2.2.2.2,bk109.1.1.2.2.2.2⟩,⟨bk113.2.1.1.2.2.2,(zp false [5,17,24] [] 0 0 (by decide)),bk113.2.1.1.2.2.2,bk113.2.1.1.2.2.2⟩⟩,⟨⟨(R u78 Z275 78),(zp true [7,47] [32] 0 1 (by decide)),(zp false [20,24,29] [] 0 0 (by decide)),(R u78 Z275 78)⟩,⟨(R u96 Z1247 96),(R (R (zp true [14,35,61] [] 0 0 (by decide)) u62 62) u126 126),(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2065,(zp false [6,29] [46] 0 1 (by decide)),Z2065,Z2065⟩,⟨(R Z2835 u87 87),(R (R (zp false [6,15,54] [] 0 0 (by decide)) u16 16) u80 80),(R Z2835 u87 87),(R Z2835 u87 87)⟩⟩,⟨⟨Z459,(R (zp true [25,35] [16] 1 0 (by decide)) u90 90),(zp false [27,53,57] [] 0 0 (by decide)),Z459⟩,⟨Z1423,(R (R (zp true [21,25,26] [] 0 0 (by decide)) u86 86) u90 90),Z1423,Z1423⟩,⟨bk107.1.2.2.1.2.2,(zp false [24,57] [40] 1 0 (by decide)),bk107.1.2.2.1.2.2,bk107.1.2.2.1.2.2⟩,⟨bk107.2.2.2.1.2.1,(zp false [9,23,29] [] 0 0 (by decide)),bk107.2.2.2.1.2.1,bk107.2.2.2.1.2.1⟩⟩,⟨⟨(R (R u78 Z719 78) u80 80),(R (zp true [7,21,28] [] 0 0 (by decide)) u86 86),(R (R u78 Z719 78) u80 80),(R (R u78 Z719 78) u80 80)⟩,⟨(R u96 Z1656 96),(R (zp true [22,38,59] [] 0 0 (by decide)) u87 87),(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u45 bk43.2.2.1.2.1.1 45),(zp false [3,17,57] [] 0 0 (by decide)),(R u45 bk43.2.2.1.2.1.1 45),(R u45 bk43.2.2.1.2.1.1 45)⟩,⟨Z3392,(R (R (zp false [15,24,57] [] 0 0 (by decide)) u16 16) u80 80),Z3392,Z3392⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.2,(zb 42 3 (by decide)),(zp false [17,53,54] [] 0 0 (by decide)),bk65.2.1.1.2.2.2⟩,⟨Z1101,(zp true [11,41,59] [] 0 0 (by decide)),Z1101,Z1101⟩,⟨Z1973,(zp true [35,59,62] [] 0 0 (by decide)),Z1973,Z1973⟩,⟨Z2662,(zp false [5,20,29] [] 0 0 (by decide)),Z2662,Z2662⟩⟩,⟨⟨Z333,(R (R (zp true [11,61] [32] 0 1 (by decide)) u62 62) u126 126),(zp false [20,30,53] [] 0 0 (by decide)),Z333⟩,⟨Z1310,(R (R (zp true [19,22,35] [] 0 0 (by decide)) u84 84) u87 87),Z1310,Z1310⟩,⟨Z2087,(R (R (zp false [15,29] [46] 0 1 (by decide)) u16 16) u80 80),Z2087,Z2087⟩,⟨(R u64 Z2858 64),(zp false [6,23,57] [] 0 0 (by decide)),(R u64 Z2858 64),(R u64 Z2858 64)⟩⟩,⟨⟨bk43.1.1.1.2.2.1,(zp true [26,62] [32] 0 1 (by decide)),(zp false [29,53,54] [] 0 0 (by decide)),bk43.1.1.1.2.2.1⟩,⟨Z1487,(R (zp true [21,28,47] [] 0 0 (by decide)) u86 86),Z1487,Z1487⟩,⟨bk43.2.1.2.2.1.2,(zp false [29,54] [40] 1 0 (by decide)),bk43.2.1.2.2.1.2,bk43.2.1.2.2.1.2⟩,⟨Z3080,(zp false [9,39,53] [] 0 0 (by decide)),Z3080,Z3080⟩⟩,⟨⟨Z776,(R (zp true [7,25,55] [] 0 0 (by decide)) u90 90),Z776,Z776⟩,⟨Z1768,(R (R (R (zp true [25,26,61] [] 0 0 (by decide)) u62 62) u90 90) u126 126),Z1768,Z1768⟩,⟨bk113.1.1.1.2.1,(zp false [3,23,39] [] 0 0 (by decide)),bk113.1.1.1.2.1,bk113.1.1.1.2.1⟩,⟨Z3462,(R (R (zp false [15,33,53] [] 0 0 (by decide)) u16 16) u80 80),Z3462,Z3462⟩⟩⟩,⟨⟨⟨Z164,(zb 51 4 (by decide)),(zp false [18,24,30] [] 0 0 (by decide)),Z164⟩,⟨Z1150,(R (zp true [14,19,38] [] 0 0 (by decide)) u84 84),Z1150,Z1150⟩,⟨Z1994,(zp true [38,59,62] [] 0 0 (by decide)),Z1994,Z1994⟩,⟨bk113.2.2.1.1.2.1,(zp false [5,24,53] [] 0 0 (by decide)),bk113.2.2.1.1.2.1,bk113.2.2.1.1.2.1⟩⟩,⟨⟨Z363,(R (R (zp true [19,22] [32] 0 1 (by decide)) u84 84) u87 87),(zp false [23,27,53] [] 0 0 (by decide)),Z363⟩,⟨Z1326,(R (zp true [19,26,28] [] 0 0 (by decide)) u84 84),Z1326,Z1326⟩,⟨(R u45 bk43.1.2.1.2.1.2 45),(zp false [17,39] [46] 0 1 (by decide)),(R u45 bk43.1.2.1.2.1.2 45),(R u45 bk43.1.2.1.2.1.2 45)⟩,⟨(R Z2891 u128 128),(R (R (zp false [9,15,18] [] 0 0 (by decide)) u16 16) u80 80),(R Z2891 u128 128),(R Z2891 u128 128)⟩⟩,⟨⟨(R Z588 u16 16),(zp true [37,38] [32] 0 1 (by decide)),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1513,(R (zp true [21,41,59] [] 0 0 (by decide)) u86 86),Z1513,Z1513⟩,⟨bk45.2.1.1.1.2.1,(zp false [3,6,18] [] 0 0 (by decide)),bk45.2.1.1.1.2.1,bk45.2.1.1.1.2.1⟩,⟨bk109.2.2.2.2.2.1,(R (R (zp false [15,18,23] [] 0 0 (by decide)) u16 16) u80 80),bk109.2.2.2.2.2.1,bk109.2.2.2.2.2.1⟩⟩,⟨⟨(R (R Z933 u84 84) u90 90),(zp true [7,38,55] [] 0 0 (by decide)),(R (R Z933 u84 84) u90 90),(R (R Z933 u84 84) u90 90)⟩,⟨bk107.1.1.2.2.1.1,(R (R (R (zp true [25,41,61] [] 0 0 (by decide)) u62 62) u90 90) u126 126),bk107.1.1.2.2.1.1,bk107.1.1.2.2.1.1⟩,⟨Z2522,(zp false [3,33,39] [] 0 0 (by decide)),Z2522,Z2522⟩,⟨Z3521,(zp false [17,18,54] [] 0 0 (by decide)),Z3521,Z3521⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.1.1,(zb 33 0 (by decide)),(zp false [17,23,57] [] 0 0 (by decide)),bk65.1.1.2.2.1.1⟩,⟨Z996,(R (zp true [11,19,62] [] 0 0 (by decide)) u84 84),Z996,Z996⟩,⟨Z1882,(R (R (zp true [26,61,62] [] 0 0 (by decide)) u62 62) u126 126),Z1882,Z1882⟩,⟨bk113.1.2.1.2.1,(R (R (zp false [5,15,27] [] 0 0 (by decide)) u16 16) u80 80),bk113.1.2.1.2.1,bk113.1.2.1.2.1⟩⟩,⟨⟨bk65.2.2.1.1.2.2,(zb 62 0 (by decide)),(zp false [18,39,54] [] 0 0 (by decide)),bk65.2.2.1.1.2.2⟩,⟨Z1201,(R (zp true [14,22,62] [] 0 0 (by decide)) u87 87),Z1201,Z1201⟩,⟨Z2053,(zp false [5,17] [46] 0 1 (by decide)),Z2053,Z2053⟩,⟨Z2787,(zp false [5,53,57] [] 0 0 (by decide)),Z2787,Z2787⟩⟩,⟨⟨(R Z403 u80 80),(R (zp true [22,26] [16] 1 0 (by decide)) u87 87),(zp false [24,27,53] [] 0 0 (by decide)),(R Z403 u80 80)⟩,⟨Z1407,(R (zp true [19,47,59] [] 0 0 (by decide)) u84 84),Z1407,Z1407⟩,⟨bk43.1.2.2.2.1.2,(zp false [23,24] [46] 0 1 (by decide)),bk43.1.2.2.2.1.2,bk43.1.2.2.2.1.2⟩,⟨(R (R Z2997 u90 90) u126 126),(zp false [9,17,57] [] 0 0 (by decide)),(R (R Z2997 u90 90) u126 126),(R (R Z2997 u90 90) u126 126)⟩⟩,⟨⟨bk109.1.1.1.2.1,(zp true [7,14,35] [] 0 0 (by decide)),bk109.1.1.1.2.1,bk109.1.1.1.2.1⟩,⟨(R u96 Z1601 96),(R (zp true [22,28,38] [] 0 0 (by decide)) u87 87),(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨Z2329,(R (R (zp false [3,15,39] [] 0 0 (by decide)) u16 16) u80 80),Z2329,Z2329⟩,⟨Z3317,(R (R (zp false [15,23,29] [] 0 0 (by decide)) u16 16) u80 80),Z3317,Z3317⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.1,(zb 38 1 (by decide)),(zp false [17,29,51] [] 0 0 (by decide)),bk65.1.2.1.2.1.1⟩,⟨Z1051,(R (R (R (zp true [11,25,61] [] 0 0 (by decide)) u62 62) u90 90) u126 126),Z1051,Z1051⟩,⟨Z1943,(zp true [35,37,47] [] 0 0 (by decide)),Z1943,Z1943⟩,⟨Z2636,(zp false [5,17,39] [] 0 0 (by decide)),Z2636,Z2636⟩⟩,⟨⟨Z286,(zp true [7,62] [32] 0 1 (by decide)),(zp false [20,27,29] [] 0 0 (by decide)),Z286⟩,⟨Z1275,(zp true [14,38,59] [] 0 0 (by decide)),Z1275,Z1275⟩,⟨Z2069,(zp false [9,17] [40] 1 0 (by decide)),Z2069,Z2069⟩,⟨(R Z2839 u87 87),(zp false [6,17,23] [] 0 0 (by decide)),(R Z2839 u87 87),(R Z2839 u87 87)⟩⟩,⟨⟨Z483,(R (zp true [25,47] [32] 0 1 (by decide)) u90 90),(zp false [29,30,54] [] 0 0 (by decide)),Z483⟩,⟨Z1433,(R (R (zp true [21,25,59] [] 0 0 (by decide)) u86 86) u90 90),Z1433,Z1433⟩,⟨bk107.2.1.1.1.2.1,(zp false [27,53] [46] 0 1 (by decide)),bk107.2.1.1.1.2.1,bk107.2.1.1.1.2.1⟩,⟨bk107.2.2.2.2.2.1,(zp false [9,24,27] [] 0 0 (by decide)),bk107.2.2.2.2.2.1,bk107.2.2.2.2.2.1⟩⟩,⟨⟨(R (R u78 Z723 78) u80 80),(R (zp true [7,21,62] [] 0 0 (by decide)) u86 86),(R (R u78 Z723 78) u80 80),(R (R u78 Z723 78) u80 80)⟩,⟨(R (R u96 (R Z1676 u80 80) 96) u128 128),(R (zp true [22,47,55] [] 0 0 (by decide)) u87 87),(R (R u96 (R Z1676 u80 80) 96) u128 128),(R (R u96 (R Z1676 u80 80) 96) u128 128)⟩,⟨(R u109 bk107.2.2.1.2.1.1 109),(zp false [3,18,29] [] 0 0 (by decide)),(R u109 bk107.2.2.1.2.1.1 109),(R u109 bk107.2.2.1.2.1.1 109)⟩,⟨Z3401,(R (R (zp false [15,27,51] [] 0 0 (by decide)) u16 16) u80 80),Z3401,Z3401⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.2,(m.conC 4 (by decide)),(zp false [18,20,27] [] 0 0 (by decide)),bk65.2.1.1.2.1.2⟩,⟨Z1105,(R (R (zp true [11,47,61] [] 0 0 (by decide)) u62 62) u126 126),Z1105,Z1105⟩,⟨Z1981,(R (R (zp true [37,38,61] [] 0 0 (by decide)) u62 62) u126 126),Z1981,Z1981⟩,⟨Z2675,(zp false [5,20,53] [] 0 0 (by decide)),Z2675,Z2675⟩⟩,⟨⟨(R Z347 u87 87),(R (zp true [14,25] [32] 0 1 (by decide)) u90 90),(zp false [20,39,57] [] 0 0 (by decide)),(R Z347 u87 87)⟩,⟨Z1314,(R (R (zp true [19,22,59] [] 0 0 (by decide)) u84 84) u87 87),Z1314,Z1314⟩,⟨Z2091,(zp false [17,20] [40] 1 0 (by decide)),Z2091,Z2091⟩,⟨Z2869,(zp false [6,27,53] [] 0 0 (by decide)),Z2869,Z2869⟩⟩,⟨⟨bk107.1.1.1.1.2.1,(zp true [28,47] [32] 0 1 (by decide)),(zp false [39,51,53] [] 0 0 (by decide)),bk107.1.1.1.1.2.1⟩,⟨Z1494,(R (zp true [21,35,38] [] 0 0 (by decide)) u86 86),Z1494,Z1494⟩,⟨bk107.2.1.2.1.2.2,(R (R (zp false [3,5,15] [] 0 0 (by decide)) u16 16) u80 80),bk107.2.1.2.1.2.2,bk107.2.1.2.1.2.2⟩,⟨Z3094,(R (R (zp false [15,17,23] [] 0 0 (by decide)) u16 16) u80 80),Z3094,Z3094⟩⟩,⟨⟨(R u49 bk1.2.1.1.1.1 49),(R (R (zp true [7,28,61] [] 0 0 (by decide)) u62 62) u126 126),(R u49 bk1.2.1.1.1.1 49),(R u49 bk1.2.1.1.1.1 49)⟩,⟨Z1776,(R (zp true [25,35,37] [] 0 0 (by decide)) u90 90),Z1776,Z1776⟩,⟨bk113.1.1.1.1.2.1,(zp false [3,24,57] [] 0 0 (by decide)),bk113.1.1.1.1.2.1,bk113.1.1.1.1.2.1⟩,⟨Z3467,(R (R (zp false [15,51,57] [] 0 0 (by decide)) u16 16) u80 80),Z3467,Z3467⟩⟩⟩,⟨⟨⟨Z172,(zb 54 0 (by decide)),(zp false [18,27,30] [] 0 0 (by decide)),Z172⟩,⟨Z1154,(R (zp true [14,21,26] [] 0 0 (by decide)) u86 86),Z1154,Z1154⟩,⟨Z2017,(zp true [41,59,62] [] 0 0 (by decide)),Z2017,Z2017⟩,⟨bk113.2.2.1.2.2.1,(zp false [5,27,53] [] 0 0 (by decide)),bk113.2.2.1.2.2.1,bk113.2.2.1.2.2.1⟩⟩,⟨⟨Z372,(R (zp true [19,28] [16] 1 0 (by decide)) u84 84),(zp false [23,29,39] [] 0 0 (by decide)),Z372⟩,⟨Z1360,(R (zp true [19,28,35] [] 0 0 (by decide)) u84 84),Z1360,Z1360⟩,⟨(R u109 bk107.1.2.1.2.1.2 109),(zp false [17,57] [40] 1 0 (by decide)),(R u109 bk107.1.2.1.2.1.2 109),(R u109 bk107.1.2.1.2.1.2 109)⟩,⟨Z2916,(R (R (zp false [9,15,27] [] 0 0 (by decide)) u16 16) u80 80),Z2916,Z2916⟩⟩,⟨⟨Z593,(zp true [38,47] [32] 0 1 (by decide)),Z593,Z593⟩,⟨Z1517,(R (zp true [21,55,59] [] 0 0 (by decide)) u86 86),Z1517,Z1517⟩,⟨(R u45 Z2312 45),(zp false [3,6,27] [] 0 0 (by decide)),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R Z3153 u126 126),(R (R (zp false [15,18,30] [] 0 0 (by decide)) u16 16) u80 80),(R Z3153 u126 126),(R Z3153 u126 126)⟩⟩,⟨⟨Z956,(zp true [7,47,55] [] 0 0 (by decide)),Z956,Z956⟩,⟨Z1833,(R (zp true [25,47,62] [] 0 0 (by decide)) u90 90),Z1833,Z1833⟩,⟨bk49.1.2.1.2.1,(zp false [5,6,17] [] 0 0 (by decide)),bk49.1.2.1.2.1,bk49.1.2.1.2.1⟩,⟨Z3553,(zp false [17,20,27] [] 0 0 (by decide)),Z3553,Z3553⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(zb 26 1 (by decide)),(zp false [17,20,53] [] 0 0 (by decide)),(R u1 Z18 1)⟩,⟨(R (R Z983 u84 84) u87 87),(R (R (zp true [7,61,62] [] 0 0 (by decide)) u62 62) u126 126),(R (R Z983 u84 84) u87 87),(R (R Z983 u84 84) u87 87)⟩,⟨Z1856,(R (R (R (zp true [25,61,62] [] 0 0 (by decide)) u62 62) u90 90) u126 126),Z1856,Z1856⟩,⟨bk49.1.2.2.2.2.1,(zp false [5,9,17] [] 0 0 (by decide)),bk49.1.2.2.2.2.1,bk49.1.2.2.2.2.1⟩⟩,⟨⟨(R Z188 u84 84),(m.conC 9 (by decide)),(zp false [18,29,30] [] 0 0 (by decide)),(R Z188 u84 84)⟩,⟨Z1160,(R (zp true [14,21,55] [] 0 0 (by decide)) u86 86),Z1160,Z1160⟩,⟨Z2032,(R (R (zp true [55,59,61] [] 0 0 (by decide)) u62 62) u126 126),Z2032,Z2032⟩,⟨Z2750,(zp false [5,29,51] [] 0 0 (by decide)),Z2750,Z2750⟩⟩,⟨⟨Z382,(R (R (R (zp true [19,61] [16] 1 0 (by decide)) u62 62) u84 84) u126 126),(zp false [23,30,53] [] 0 0 (by decide)),Z382⟩,⟨Z1371,(R (zp true [19,35,41] [] 0 0 (by decide)) u84 84),Z1371,Z1371⟩,⟨Z2178,(zp false [18,29] [46] 0 1 (by decide)),Z2178,Z2178⟩,⟨Z2942,(R (R (zp false [9,15,53] [] 0 0 (by decide)) u16 16) u80 80),Z2942,Z2942⟩⟩,⟨⟨(R Z612 u80 80),(zp true [47,59] [32] 0 1 (by decide)),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1583,(R (R (zp true [22,25,26] [] 0 0 (by decide)) u87 87) u90 90),Z1583,Z1583⟩,⟨bk109.1.2.2.1.2,(zp false [3,6,51] [] 0 0 (by decide)),bk109.1.2.2.1.2,bk109.1.2.2.1.2⟩,⟨Z3248,(R (R (zp false [15,20,24] [] 0 0 (by decide)) u16 16) u80 80),Z3248,Z3248⟩⟩⟩,⟨⟨⟨Z35,(zb 33 5 (by decide)),(zp false [17,24,53] [] 0 0 (by decide)),Z35⟩,⟨Z1001,(R (zp true [11,21,38] [] 0 0 (by decide)) u86 86),Z1001,Z1001⟩,⟨Z1887,(R (R (zp true [28,38,61] [] 0 0 (by decide)) u62 62) u126 126),Z1887,Z1887⟩,⟨bk49.2.1.1.1.2.1,(R (R (zp false [5,15,51] [] 0 0 (by decide)) u16 16) u80 80),bk49.2.1.1.1.2.1,bk49.2.1.1.1.2.1⟩⟩,⟨⟨bk65.2.1.2.2.2.2,(zp true [7,14] [32] 0 1 (by decide)),(zp false [20,23,29] [] 0 0 (by decide)),bk65.2.1.2.2.2.2⟩,⟨Z1208,(zp true [14,26,28] [] 0 0 (by decide)),Z1208,Z1208⟩,⟨Z2058,(zp false [5,30] [40] 1 0 (by decide)),Z2058,Z2058⟩,⟨Z2809,(R (R (zp false [6,15,23] [] 0 0 (by decide)) u16 16) u80 80),Z2809,Z2809⟩⟩,⟨⟨Z429,(R (zp true [22,37] [32] 0 1 (by decide)) u87 87),(zp false [24,51,57] [] 0 0 (by decide)),Z429⟩,⟨Z1412,(R (zp true [19,55,62] [] 0 0 (by decide)) u84 84),Z1412,Z1412⟩,⟨(R u43 Z2225 43),(zp false [23,53] [40] 1 0 (by decide)),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨bk43.2.2.2.1.2.1,(zp false [9,20,27] [] 0 0 (by decide)),bk43.2.2.2.1.2.1,bk43.2.2.2.1.2.1⟩⟩,⟨⟨(R u78 Z703 78),(R (zp true [7,19,38] [] 0 0 (by decide)) u84 84),(R u78 Z703 78),(R u78 Z703 78)⟩,⟨Z1610,(R (zp true [22,35,37] [] 0 0 (by decide)) u87 87),Z1610,Z1610⟩,⟨bk109.2.1.2.2.2.2,(zp false [3,17,20] [] 0 0 (by decide)),bk109.2.1.2.2.2.2,bk109.2.1.2.2.2.2⟩,⟨Z3326,(R (R (zp false [15,23,54] [] 0 0 (by decide)) u16 16) u80 80),Z3326,Z3326⟩⟩⟩,⟨⟨⟨bk65.1.2.2.2.1.1,(zb 41 0 (by decide)),(zp false [17,30,54] [] 0 0 (by decide)),bk65.1.2.2.2.1.1⟩,⟨(R Z1093 u86 86),(zp true [11,35,41] [] 0 0 (by decide)),(R Z1093 u86 86),(R Z1093 u86 86)⟩,⟨Z1960,(R (R (zp true [35,38,61] [] 0 0 (by decide)) u62 62) u126 126),Z1960,Z1960⟩,⟨Z2649,(zp false [5,18,23] [] 0 0 (by decide)),Z2649,Z2649⟩⟩,⟨⟨Z308,(R (zp true [11,25] [32] 0 1 (by decide)) u90 90),(zp false [20,29,39] [] 0 0 (by decide)),Z308⟩,⟨(R Z1301 u90 90),(R (R (zp true [14,55,61] [] 0 0 (by decide)) u62 62) u126 126),(R Z1301 u90 90),(R Z1301 u90 90)⟩,⟨Z2079,(R (R (zp false [15,17] [46] 0 0 (by decide)) u16 16) u80 80),Z2079,Z2079⟩,⟨(R u64 Z2845 64),(zp false [6,18,29] [] 0 0 (by decide)),(R u64 Z2845 64),(R u64 Z2845 64)⟩⟩,⟨⟨(R u78 Z496 78),(zp true [26,28] [16] 1 0 (by decide)),(zp false [29,39,51] [] 0 0 (by decide)),(R u78 Z496 78)⟩,⟨Z1449,(R (zp true [21,26,38] [] 0 0 (by decide)) u86 86),Z1449,Z1449⟩,⟨Z2242,(zp false [29,33] [40] 1 0 (by decide)),Z2242,Z2242⟩,⟨(R u64 Z3057 64),(zp false [9,27,29] [] 0 0 (by decide)),(R u64 Z3057 64),(R u64 Z3057 64)⟩⟩,⟨⟨(R Z749 u16 16),(R (zp true [7,22,59] [] 0 0 (by decide)) u87 87),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R u113 bk65.2.1.2.2.1.2 113),(R (R (R (zp true [22,55,61] [] 0 0 (by decide)) u62 62) u87 87) u126 126),(R u113 bk65.2.1.2.2.1.2 113),(R u113 bk65.2.1.2.2.1.2 113)⟩,⟨(R Z2483 u80 80),(zp false [3,20,27] [] 0 0 (by decide)),(R Z2483 u80 80),(R Z2483 u80 80)⟩,⟨Z3432,(R (R (zp false [15,29,51] [] 0 0 (by decide)) u16 16) u80 80),Z3432,Z3432⟩⟩⟩,⟨⟨⟨Z141,(m.conC 10 (by decide)),(zp false [18,23,27] [] 0 0 (by decide)),Z141⟩,⟨Z1110,(R (R (zp true [11,59,61] [] 0 0 (by decide)) u62 62) u126 126),Z1110,Z1110⟩,⟨Z1986,(zp true [37,59,62] [] 0 0 (by decide)),Z1986,Z1986⟩,⟨(R Z2680 u84 84),(zp false [5,23,29] [] 0 0 (by decide)),(R Z2680 u84 84),(R Z2680 u84 84)⟩⟩,⟨⟨(R Z352 u87 87),(zp true [14,37] [32] 0 1 (by decide)),(zp false [23,24,29] [] 0 0 (by decide)),(R Z352 u87 87)⟩,⟨Z1319,(R (R (zp true [19,25,38] [] 0 0 (by decide)) u84 84) u90 90),Z1319,Z1319⟩,⟨Z2096,(zp false [17,24] [46] 0 1 (by decide)),Z2096,Z2096⟩,⟨Z2878,(zp false [6,29,53] [] 0 0 (by decide)),Z2878,Z2878⟩⟩,⟨⟨bk107.1.1.1.2.2.1,(zp true [35,37] [32] 0 1 (by decide)),bk107.1.1.1.2.2.1,bk107.1.1.1.2.2.1⟩,⟨Z1500,(R (R (R (zp true [21,37,61] [] 0 0 (by decide)) u62 62) u86 86) u126 126),Z1500,Z1500⟩,⟨bk107.2.1.2.2.2.2,(zp false [3,5,29] [] 0 0 (by decide)),bk107.2.1.2.2.2.2,bk107.2.1.2.2.2.2⟩,⟨Z3102,(R (R (zp false [15,17,33] [] 0 0 (by decide)) u16 16) u80 80),Z3102,Z3102⟩⟩,⟨⟨Z883,(R (R (zp true [7,35,61] [] 0 0 (by decide)) u62 62) u126 126),Z883,Z883⟩,⟨Z1782,(R (zp true [25,37,38] [] 0 0 (by decide)) u90 90),Z1782,Z1782⟩,⟨bk113.1.2.1.1.1,(zp false [3,29,30] [] 0 0 (by decide)),bk113.1.2.1.1.1,bk113.1.2.1.1.1⟩,⟨Z3496,(zp false [17,18,24] [] 0 0 (by decide)),Z3496,Z3496⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.1,(zb 26 5 (by decide)),(zp false [17,23,27] [] 0 0 (by decide)),bk65.1.1.1.1.1⟩,⟨(R Z988 u87 87),(R (R (zp true [11,19,22] [] 0 0 (by decide)) u84 84) u87 87),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1863,(zp true [26,28,62] [] 0 0 (by decide)),Z1863,Z1863⟩,⟨bk113.1.2.1.2.2.2,(zp false [5,9,53] [] 0 0 (by decide)),bk113.1.2.1.2.2.2,bk113.1.2.1.2.2.2⟩⟩,⟨⟨(R Z192 u84 84),(zb 57 5 (by decide)),(zp false [18,29,53] [] 0 0 (by decide)),(R Z192 u84 84)⟩,⟨Z1164,(R (R (zp true [14,22,25] [] 0 0 (by decide)) u87 87) u90 90),Z1164,Z1164⟩,⟨Z2046,(zp false [3,17] [46] 0 1 (by decide)),Z2046,Z2046⟩,⟨Z2772,(zp false [5,30,53] [] 0 0 (by decide)),Z2772,Z2772⟩⟩,⟨⟨Z391,(R (zp true [21,38] [32] 0 1 (by decide)) u86 86),(zp false [23,39,57] [] 0 0 (by decide)),Z391⟩,⟨Z1385,(R (zp true [19,35,62] [] 0 0 (by decide)) u84 84),Z1385,Z1385⟩,⟨Z2201,(zp false [20,23] [46] 0 1 (by decide)),Z2201,Z2201⟩,⟨(R Z2971 u62 62),(zp false [9,17,23] [] 0 0 (by decide)),(R Z2971 u62 62),(R Z2971 u62 62)⟩⟩,⟨⟨(R Z616 u80 80),(R (R (zp true [59,61] [32] 0 1 (by decide)) u62 62) u126 126),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨Z1587,(R (R (zp true [22,25,62] [] 0 0 (by decide)) u87 87) u90 90),Z1587,Z1587⟩,⟨bk109.1.2.1.2.2.2,(zp false [3,9,39] [] 0 0 (by decide)),bk109.1.2.1.2.2.2,bk109.1.2.1.2.2.2⟩,⟨(R Z3261 u128 128),(R (R (zp false [15,20,33] [] 0 0 (by decide)) u16 16) u80 80),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.2,(zb 35 2 (by decide)),(zp false [17,27,39] [] 0 0 (by decide)),bk1.1.2.1.2.2.2⟩,⟨Z1005,(R (zp true [11,21,62] [] 0 0 (by decide)) u86 86),Z1005,Z1005⟩,⟨bk109.1.1.2.1.1,(zp true [28,47,62] [] 0 0 (by decide)),bk109.1.1.2.1.1,bk109.1.1.2.1.1⟩,⟨bk113.2.1.2.1.1,(zp false [5,17,18] [] 0 0 (by decide)),bk113.2.1.2.1.1,bk113.2.1.2.1.1⟩⟩,⟨⟨Z263,(zp true [7,26] [32] 0 1 (by decide)),(zp false [20,23,53] [] 0 0 (by decide)),Z263⟩,⟨Z1217,(zp true [14,28,47] [] 0 0 (by decide)),Z1217,Z1217⟩,⟨Z2062,(zp false [6,17] [40] 1 0 (by decide)),Z2062,Z2062⟩,⟨Z2818,(R (R (zp false [6,15,30] [] 0 0 (by decide)) u16 16) u80 80),Z2818,Z2818⟩⟩,⟨⟨bk65.2.2.2.1.2.1,(R (R (R (zp true [22,61] [16] 1 0 (by decide)) u62 62) u87 87) u126 126),(zp false [27,29,54] [] 0 0 (by decide)),bk65.2.2.2.1.2.1⟩,⟨Z1417,(R (R (zp true [21,22,38] [] 0 0 (by decide)) u86 86) u87 87),Z1417,Z1417⟩,⟨bk107.2.1.1.1.1,(zp false [24,30] [40] 1 0 (by decide)),bk107.2.1.1.1.1,bk107.2.1.1.1.1⟩,⟨bk107.2.2.2.2.1.1,(zp false [9,20,57] [] 0 0 (by decide)),bk107.2.2.2.2.1.1,bk107.2.2.2.2.1.1⟩⟩,⟨⟨(R u78 Z716 78),(R (zp true [7,19,62] [] 0 0 (by decide)) u84 84),(R u78 Z716 78),(R u78 Z716 78)⟩,⟨(R Z1624 u87 87),(R (zp true [22,37,59] [] 0 0 (by decide)) u87 87),(R Z1624 u87 87),(R Z1624 u87 87)⟩,⟨(R u109 (R u78 Z2364 78) 109),(zp false [3,17,29] [] 0 0 (by decide)),(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,⟨Z3359,(R (R (zp false [15,24,30] [] 0 0 (by decide)) u16 16) u80 80),Z3359,Z3359⟩⟩⟩,⟨⟨⟨bk1.2.1.2.1.1,(zb 42 0 (by decide)),(zp false [17,39,57] [] 0 0 (by decide)),bk1.2.1.2.1.1⟩,⟨Z1098,(zp true [11,37,41] [] 0 0 (by decide)),Z1098,Z1098⟩,⟨Z1966,(zp true [35,55,59] [] 0 0 (by decide)),Z1966,Z1966⟩,⟨Z2653,(zp false [5,20,23] [] 0 0 (by decide)),Z2653,Z2653⟩⟩,⟨⟨Z328,(zp true [11,37] [32] 0 1 (by decide)),(zp false [20,29,57] [] 0 0 (by decide)),Z328⟩,⟨Z1306,(R (R (R (R (zp true [19,21,61] [] 0 0 (by decide)) u62 62) u84 84) u86 86) u126 126),Z1306,Z1306⟩,⟨Z2084,(R (R (zp false [15,23] [40] 1 0 (by decide)) u16 16) u80 80),Z2084,Z2084⟩,⟨Z2852,(zp false [6,20,53] [] 0 0 (by decide)),Z2852,Z2852⟩⟩,⟨⟨(R Z509 u90 90),(zp true [26,47] [32] 0 1 (by decide)),(zp false [29,51,53] [] 0 0 (by decide)),(R Z509 u90 90)⟩,⟨Z1471,(R (R (R (zp true [21,26,61] [] 0 0 (by decide)) u62 62) u86 86) u126 126),Z1471,Z1471⟩,⟨bk43.2.1.2.1.1,(zp false [29,51] [46] 0 1 (by decide)),bk43.2.1.2.1.1,bk43.2.1.2.1.1⟩,⟨(R u64 Z3070 64),(zp false [9,29,30] [] 0 0 (by decide)),(R u64 Z3070 64),(R u64 Z3070 64)⟩⟩,⟨⟨(R Z773 u80 80),(R (zp true [7,25,37] [] 0 0 (by decide)) u90 90),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1754,(R (R (R (zp true [22,61,62] [] 0 0 (by decide)) u62 62) u87 87) u126 126),Z1754,Z1754⟩,⟨bk49.1.1.1.1.2.2,(zp false [3,20,53] [] 0 0 (by decide)),bk49.1.1.1.1.2.2,bk49.1.1.1.1.2.2⟩,⟨Z3437,(R (R (zp false [15,30,53] [] 0 0 (by decide)) u16 16) u80 80),Z3437,Z3437⟩⟩⟩,⟨⟨⟨Z160,(zb 48 4 (by decide)),(zp false [18,23,51] [] 0 0 (by decide)),Z160⟩,⟨Z1114,(R (R (zp true [14,19,25] [] 0 0 (by decide)) u84 84) u90 90),Z1114,Z1114⟩,⟨Z1991,(zp true [38,55,59] [] 0 0 (by decide)),Z1991,Z1991⟩,⟨bk49.2.2.1.2.1,(zp false [5,23,57] [] 0 0 (by decide)),bk49.2.2.1.2.1,bk49.2.2.1.2.1⟩⟩,⟨⟨Z357,(R (R (zp true [14,61] [32] 0 1 (by decide)) u62 62) u126 126),(zp false [23,27,29] [] 0 0 (by decide)),Z357⟩,⟨Z1323,(R (R (zp true [19,25,59] [] 0 0 (by decide)) u84 84) u90 90),Z1323,Z1323⟩,⟨Z2101,(zp false [17,29] [46] 0 1 (by decide)),Z2101,Z2101⟩,⟨(R Z2887 u128 128),(zp false [6,39,51] [] 0 0 (by decide)),(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩,⟨⟨Z579,(zp true [35,59] [32] 0 1 (by decide)),Z579,Z579⟩,⟨Z1506,(R (R (R (zp true [21,38,61] [] 0 0 (by decide)) u62 62) u86 86) u126 126),Z1506,Z1506⟩,⟨bk107.2.2.1.1.1,(zp false [3,6,9] [] 0 0 (by decide)),bk107.2.2.1.1.1,bk107.2.2.1.1.1⟩,⟨bk45.2.2.2.2.2.2,(R (R (zp false [15,17,54] [] 0 0 (by decide)) u16 16) u80 80),bk45.2.2.2.2.2.2,bk45.2.2.2.2.2.2⟩⟩,⟨⟨(R (R (R Z930 u84 84) u86 86) u90 90),(zp true [7,37,55] [] 0 0 (by decide)),(R (R (R Z930 u84 84) u86 86) u90 90),(R (R (R Z930 u84 84) u86 86) u90 90)⟩,⟨Z1807,(R (zp true [25,38,47] [] 0 0 (by decide)) u90 90),Z1807,Z1807⟩,⟨bk113.1.2.1.1.2.1,(zp false [3,29,53] [] 0 0 (by decide)),bk113.1.2.1.1.2.1,bk113.1.2.1.1.2.1⟩,⟨Z3506,(zp false [17,18,39] [] 0 0 (by decide)),Z3506,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.2,(zb 28 4 (by decide)),(zp false [17,23,51] [] 0 0 (by decide)),bk65.1.1.1.2.2.2⟩,⟨Z993,(R (zp true [11,19,41] [] 0 0 (by decide)) u84 84),Z993,Z993⟩,⟨Z1876,(R (R (zp true [26,55,61] [] 0 0 (by decide)) u62 62) u126 126),Z1876,Z1876⟩,⟨bk113.1.2.2.1.2.2,(R (R (zp false [5,15,20] [] 0 0 (by decide)) u16 16) u80 80),bk113.1.2.2.1.2.2,bk113.1.2.2.1.2.2⟩⟩,⟨⟨bk1.2.2.1.2.2.2,(m.conC 0 (by decide)),(zp false [18,30,54] [] 0 0 (by decide)),bk1.2.2.1.2.2.2⟩,⟨Z1168,(R (zp true [14,22,47] [] 0 0 (by decide)) u87 87),Z1168,Z1168⟩,⟨Z2050,(zp false [3,29] [46] 0 1 (by decide)),Z2050,Z2050⟩,⟨(R (R Z2784 u86 86) u126 126),(zp false [5,51,53] [] 0 0 (by decide)),(R (R Z2784 u86 86) u126 126),(R (R Z2784 u86 86) u126 126)⟩⟩,⟨⟨(R Z400 u80 80),(R (zp true [21,62] [32] 0 1 (by decide)) u86 86),(zp false [24,27,29] [] 0 0 (by decide)),(R Z400 u80 80)⟩,⟨Z1391,(R (zp true [19,41,59] [] 0 0 (by decide)) u84 84),Z1391,Z1391⟩,⟨Z2205,(zp false [20,53] [40] 1 0 (by decide)),Z2205,Z2205⟩,⟨(R (R Z2994 u90 90) u126 126),(zp false [9,17,30] [] 0 0 (by decide)),(R (R Z2994 u90 90) u126 126),(R (R Z2994 u90 90) u126 126)⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(zp true [7,11,59] [] 0 0 (by decide)),(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨Z1591,(R (zp true [22,26,62] [] 0 0 (by decide)) u87 87),Z1591,Z1591⟩,⟨bk109.1.2.1.1.2,(R (R (zp false [3,15,27] [] 0 0 (by decide)) u16 16) u80 80),bk109.1.2.1.1.2,bk109.1.2.1.1.2⟩,⟨(R u64 Z3270 64),(R (R (zp false [15,20,54] [] 0 0 (by decide)) u16 16) u80 80),(R u64 Z3270 64),(R u64 Z3270 64)⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.2,(zb 37 2 (by decide)),(zp false [17,29,30] [] 0 0 (by decide)),bk65.1.2.1.2.1.2⟩,⟨Z1009,(R (zp true [11,25,37] [] 0 0 (by decide)) u90 90),Z1009,Z1009⟩,⟨bk109.1.1.2.2.2.1,(R (R (zp true [28,61,62] [] 0 0 (by decide)) u62 62) u126 126),bk109.1.1.2.2.2.1,bk109.1.1.2.2.2.1⟩,⟨bk113.2.1.1.1.2.1,(zp false [5,17,27] [] 0 0 (by decide)),bk113.2.1.1.1.2.1,bk113.2.1.1.1.2.1⟩⟩,⟨⟨Z277,(zp true [7,55] [32] 0 1 (by decide)),(zp false [20,24,30] [] 0 0 (by decide)),Z277⟩,⟨(R (R (R Z1250 u84 84) u86 86) u87 87),(zp true [14,37,38] [] 0 0 (by decide)),(R (R (R Z1250 u84 84) u86 86) u87 87),(R (R (R Z1250 u84 84) u86 86) u87 87)⟩,⟨Z2066,(zp false [6,30] [46] 0 1 (by decide)),Z2066,Z2066⟩,⟨(R Z2836 u87 87),(R (R (zp false [6,15,57] [] 0 0 (by decide)) u16 16) u80 80),(R Z2836 u87 87),(R Z2836 u87 87)⟩⟩,⟨⟨Z463,(R (zp true [25,35] [32] 0 1 (by decide)) u90 90),(zp false [29,30,33] [] 0 0 (by decide)),Z463⟩,⟨Z1427,(R (R (zp true [21,25,28] [] 0 0 (by decide)) u86 86) u90 90),Z1427,Z1427⟩,⟨bk107.1.2.2.1.1,(zp false [24,57] [46] 0 1 (by decide)),bk107.1.2.2.1.1,bk107.1.2.2.1.1⟩,⟨bk107.2.2.2.1.1,(zp false [9,23,39] [] 0 0 (by decide)),bk107.2.2.2.1.1,bk107.2.2.2.1.1⟩⟩,⟨⟨(R (R u78 Z720 78) u80 80),(R (zp true [7,21,38] [] 0 0 (by decide)) u86 86),(R (R u78 Z720 78) u80 80),(R (R u78 Z720 78) u80 80)⟩,⟨(R u96 Z1662 96),(R (R (R (zp true [22,38,61] [] 0 0 (by decide)) u62 62) u87 87) u126 126),(R u96 Z1662 96),(R u96 Z1662 96)⟩,⟨(R u45 bk43.2.2.1.1.2.1 45),(zp false [3,18,20] [] 0 0 (by decide)),(R u45 bk43.2.2.1.1.2.1 45),(R u45 bk43.2.2.1.1.2.1 45)⟩,⟨Z3394,(R (R (zp false [15,27,29] [] 0 0 (by decide)) u16 16) u80 80),Z3394,Z3394⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.1,(zb 42 4 (by decide)),(zp false [17,53,57] [] 0 0 (by decide)),bk65.2.1.2.1.1⟩,⟨Z1102,(R (R (zp true [11,41,61] [] 0 0 (by decide)) u62 62) u126 126),Z1102,Z1102⟩,⟨Z1975,(R (R (zp true [35,61,62] [] 0 0 (by decide)) u62 62) u126 126),Z1975,Z1975⟩,⟨Z2665,(zp false [5,20,30] [] 0 0 (by decide)),Z2665,Z2665⟩⟩,⟨⟨Z335,(R (zp true [14,19] [32] 0 1 (by decide)) u84 84),(zp false [20,30,57] [] 0 0 (by decide)),Z335⟩,⟨Z1311,(R (R (zp true [19,22,38] [] 0 0 (by decide)) u84 84) u87 87),Z1311,Z1311⟩,⟨Z2088,(R (R (zp false [15,53] [40] 1 0 (by decide)) u16 16) u80 80),Z2088,Z2088⟩,⟨Z2859,(zp false [6,27,29] [] 0 0 (by decide)),Z2859,Z2859⟩⟩,⟨⟨bk43.1.1.1.2.2.2,(zp true [28,35] [32] 0 1 (by decide)),(zp false [29,53,57] [] 0 0 (by decide)),bk43.1.1.1.2.2.2⟩,⟨Z1488,(R (zp true [21,28,55] [] 0 0 (by decide)) u86 86),Z1488,Z1488⟩,⟨bk43.2.1.1.2.2.2,(zp false [29,54] [46] 0 1 (by decide)),bk43.2.1.1.2.2.2,bk43.2.1.1.2.2.2⟩,⟨Z3087,(zp false [9,53,57] [] 0 0 (by decide)),Z3087,Z3087⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.1.2 49),(R (zp true [7,25,59] [] 0 0 (by decide)) u90 90),(R u49 bk1.1.2.2.2.1.2 49),(R u49 bk1.1.2.2.2.1.2 49)⟩,⟨Z1772,(R (zp true [25,28,38] [] 0 0 (by decide)) u90 90),Z1772,Z1772⟩,⟨bk113.1.1.1.2.2.1,(zp false [3,23,51] [] 0 0 (by decide)),bk113.1.1.1.2.2.1,bk113.1.1.1.2.2.1⟩,⟨Z3463,(R (R (zp false [15,33,57] [] 0 0 (by decide)) u16 16) u80 80),Z3463,Z3463⟩⟩⟩,⟨⟨⟨Z165,(zb 51 5 (by decide)),(zp false [18,24,51] [] 0 0 (by decide)),Z165⟩,⟨Z1151,(R (R (R (zp true [14,19,61] [] 0 0 (by decide)) u62 62) u84 84) u126 126),Z1151,Z1151⟩,⟨Z1995,(R (R (zp true [38,61,62] [] 0 0 (by decide)) u62 62) u126 126),Z1995,Z1995⟩,⟨bk113.2.2.1.1.1,(zp false [5,24,57] [] 0 0 (by decide)),bk113.2.2.1.1.1,bk113.2.2.1.1.1⟩⟩,⟨⟨Z365,(R (R (zp true [19,25] [32] 0 1 (by decide)) u84 84) u90 90),(zp false [23,27,57] [] 0 0 (by decide)),Z365⟩,⟨Z1327,(R (zp true [19,26,59] [] 0 0 (by decide)) u84 84),Z1327,Z1327⟩,⟨(R u109 bk107.1.2.1.1.2.1 109),(zp false [17,51] [46] 0 1 (by decide)),(R u109 bk107.1.2.1.1.2.1 109),(R u109 bk107.1.2.1.1.2.1 109)⟩,⟨(R Z2892 u128 128),(R (R (zp false [9,15,20] [] 0 0 (by decide)) u16 16) u80 80),(R Z2892 u128 128),(R Z2892 u128 128)⟩⟩,⟨⟨Z589,(zp true [37,55] [32] 0 1 (by decide)),Z589,Z589⟩,⟨Z1514,(R (R (R (zp true [21,41,61] [] 0 0 (by decide)) u62 62) u86 86) u126 126),Z1514,Z1514⟩,⟨bk45.1.2.2.1.1,(zp false [3,6,20] [] 0 0 (by decide)),bk45.1.2.2.1.1,bk45.1.2.2.1.1⟩,⟨bk109.2.2.2.2.1,(R (R (zp false [15,18,24] [] 0 0 (by decide)) u16 16) u80 80),bk109.2.2.2.2.1,bk109.2.2.2.2.1⟩⟩,⟨⟨(R (R Z934 u86 86) u90 90),(zp true [7,38,59] [] 0 0 (by decide)),(R (R Z934 u86 86) u90 90),(R (R Z934 u86 86) u90 90)⟩,⟨bk107.1.1.2.2.2.2,(R (zp true [25,47,55] [] 0 0 (by decide)) u90 90),bk107.1.1.2.2.2.2,bk107.1.1.2.2.2.2⟩,⟨bk49.1.2.1.2.2.2,(zp false [3,39,53] [] 0 0 (by decide)),bk49.1.2.1.2.2.2,bk49.1.2.1.2.2.2⟩,⟨Z3536,(zp false [17,18,57] [] 0 0 (by decide)),Z3536,Z3536⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.1.2,(zb 33 1 (by decide)),(zp false [17,24,27] [] 0 0 (by decide)),bk65.1.1.2.2.1.2⟩,⟨Z997,(R (R (zp true [11,21,25] [] 0 0 (by decide)) u86 86) u90 90),Z997,Z997⟩,⟨Z1883,(zp true [28,35,37] [] 0 0 (by decide)),Z1883,Z1883⟩,⟨Z2574,(R (R (zp false [5,15,29] [] 0 0 (by decide)) u16 16) u80 80),Z2574,Z2574⟩⟩,⟨⟨bk65.2.2.1.2.1.1,(m.conC 6 (by decide)),(zp false [18,51,54] [] 0 0 (by decide)),bk65.2.2.1.2.1.1⟩,⟨Z1202,(R (zp true [14,25,26] [] 0 0 (by decide)) u90 90),Z1202,Z1202⟩,⟨Z2054,(zp false [5,20] [46] 0 1 (by decide)),Z2054,Z2054⟩,⟨Z2795,(zp false [6,9,29] [] 0 0 (by decide)),Z2795,Z2795⟩⟩,⟨⟨(R Z404 u80 80),(R (zp true [22,26] [32] 0 1 (by decide)) u87 87),(zp false [24,27,57] [] 0 0 (by decide)),(R Z404 u80 80)⟩,⟨Z1408,(R (R (R (zp true [19,47,61] [] 0 0 (by decide)) u62 62) u84 84) u126 126),Z1408,Z1408⟩,⟨bk43.1.2.2.2.1.1,(zp false [23,27] [46] 0 1 (by decide)),bk43.1.2.2.2.1.1,bk43.1.2.2.2.1.1⟩,⟨(R (R Z2998 u90 90) u126 126),(zp false [9,18,29] [] 0 0 (by decide)),(R (R Z2998 u90 90) u126 126),(R (R Z2998 u90 90) u126 126)⟩⟩,⟨⟨bk109.1.1.1.1.2,(zp true [7,14,59] [] 0 0 (by decide)),bk109.1.1.1.1.2,bk109.1.1.1.1.2⟩,⟨(R u96 Z1602 96),(R (zp true [22,28,47] [] 0 0 (by decide)) u87 87),(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨bk45.2.2.1.1.2.1,(R (R (zp false [3,15,51] [] 0 0 (by decide)) u16 16) u80 80),bk45.2.2.1.1.2.1,bk45.2.2.1.1.2.1⟩,⟨Z3318,(R (R (zp false [15,23,30] [] 0 0 (by decide)) u16 16) u80 80),Z3318,Z3318⟩⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.1,(zb 38 2 (by decide)),(zp false [17,29,53] [] 0 0 (by decide)),bk65.1.2.2.1.2.1⟩,⟨Z1068,(zp true [11,26,59] [] 0 0 (by decide)),Z1068,Z1068⟩,⟨Z1949,(zp true [35,37,55] [] 0 0 (by decide)),Z1949,Z1949⟩,⟨Z2645,(zp false [5,17,51] [] 0 0 (by decide)),Z2645,Z2645⟩⟩,⟨⟨(R u78 Z288 78),(R (zp true [11,19] [32] 0 1 (by decide)) u84 84),(zp false [20,27,53] [] 0 0 (by decide)),(R u78 Z288 78)⟩,⟨Z1278,(R (R (zp true [14,38,61] [] 0 0 (by decide)) u62 62) u126 126),Z1278,Z1278⟩,⟨Z2072,(zp false [9,17] [46] 0 1 (by decide)),Z2072,Z2072⟩,⟨Z2840,(zp false [6,17,29] [] 0 0 (by decide)),Z2840,Z2840⟩⟩,⟨⟨(R Z484 u14 14),(R (zp true [25,55] [32] 0 1 (by decide)) u90 90),(zp false [29,30,57] [] 0 0 (by decide)),(R Z484 u14 14)⟩,⟨(R Z1434 u32 32),(R (R (R (R (zp true [21,25,61] [] 0 0 (by decide)) u62 62) u86 86) u90 90) u126 126),(R Z1434 u32 32),(R Z1434 u32 32)⟩,⟨bk107.1.2.1.2.2.2,(zp false [27,57] [40] 1 0 (by decide)),bk107.1.2.1.2.2.2,bk107.1.2.1.2.2.2⟩,⟨bk107.2.2.1.2.2.1,(zp false [9,24,29] [] 0 0 (by decide)),bk107.2.2.1.2.2.1,bk107.2.2.1.2.2.1⟩⟩,⟨⟨Z724,(R (zp true [7,22,28] [] 0 0 (by decide)) u87 87),Z724,Z724⟩,⟨(R (R u96 (R Z1677 u80 80) 96) u128 128),(R (zp true [22,47,59] [] 0 0 (by decide)) u87 87),(R (R u96 (R Z1677 u80 80) 96) u128 128),(R (R u96 (R Z1677 u80 80) 96) u128 128)⟩,⟨(R u109 bk107.2.2.1.1.2.1 109),(zp false [3,18,30] [] 0 0 (by decide)),(R u109 bk107.2.2.1.1.2.1 109),(R u109 bk107.2.2.1.1.2.1 109)⟩,⟨Z3412,(R (R (zp false [15,27,53] [] 0 0 (by decide)) u16 16) u80 80),Z3412,Z3412⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.1,(zb 47 0 (by decide)),(zp false [18,20,29] [] 0 0 (by decide)),bk65.2.1.1.2.2.1⟩,⟨Z1106,(zp true [11,47,62] [] 0 0 (by decide)),Z1106,Z1106⟩,⟨Z1982,(R (R (zp true [37,41,61] [] 0 0 (by decide)) u62 62) u126 126),Z1982,Z1982⟩,⟨(R Z2676 u84 84),(zp false [5,20,54] [] 0 0 (by decide)),(R Z2676 u84 84),(R Z2676 u84 84)⟩⟩,⟨⟨Z348,(zp true [14,26] [16] 1 0 (by decide)),(zp false [20,51,53] [] 0 0 (by decide)),Z348⟩,⟨Z1315,(R (R (R (R (zp true [19,22,61] [] 0 0 (by decide)) u62 62) u84 84) u87 87) u126 126),Z1315,Z1315⟩,⟨Z2092,(zp false [17,20] [46] 0 1 (by decide)),Z2092,Z2092⟩,⟨Z2870,(zp false [6,27,57] [] 0 0 (by decide)),Z2870,Z2870⟩⟩,⟨⟨bk107.1.1.1.1.2.2,(zp true [28,55] [32] 0 1 (by decide)),(zp false [39,53,57] [] 0 0 (by decide)),bk107.1.1.1.1.2.2⟩,⟨Z1496,(R (zp true [21,35,55] [] 0 0 (by decide)) u86 86),Z1496,Z1496⟩,⟨bk107.2.1.2.1.2.1,(zp false [3,5,17] [] 0 0 (by decide)),bk107.2.1.2.1.2.1,bk107.2.1.2.1.2.1⟩,⟨Z3098,(R (R (zp false [15,17,24] [] 0 0 (by decide)) u16 16) u80 80),Z3098,Z3098⟩⟩,⟨⟨(R u113 bk65.1.2.2.2.1.2 113),(zp true [7,35,37] [] 0 0 (by decide)),(R u113 bk65.1.2.2.2.1.2 113),(R u113 bk65.1.2.2.2.1.2 113)⟩,⟨Z1778,(R (zp true [25,35,41] [] 0 0 (by decide)) u90 90),Z1778,Z1778⟩,⟨bk113.1.1.2.1.2.2,(zp false [3,27,29] [] 0 0 (by decide)),bk113.1.1.2.1.2.2,bk113.1.1.2.1.2.2⟩,⟨Z3489,(R (R (zp false [15,53,54] [] 0 0 (by decide)) u16 16) u80 80),Z3489,Z3489⟩⟩⟩,⟨⟨⟨Z174,(zb 54 1 (by decide)),(zp false [18,27,39] [] 0 0 (by decide)),Z174⟩,⟨Z1155,(R (zp true [14,21,35] [] 0 0 (by decide)) u86 86),Z1155,Z1155⟩,⟨Z2018,(R (R (zp true [41,61,62] [] 0 0 (by decide)) u62 62) u126 126),Z2018,Z2018⟩,⟨bk113.2.1.2.2.2.2,(zp false [5,27,57] [] 0 0 (by decide)),bk113.2.1.2.2.2.2,bk113.2.1.2.2.2.2⟩⟩,⟨⟨(R Z377 u16 16),(R (zp true [19,28] [32] 0 1 (by decide)) u84 84),(zp false [23,29,51] [] 0 0 (by decide)),(R Z377 u16 16)⟩,⟨Z1361,(R (R (R (zp true [19,28,61] [] 0 0 (by decide)) u62 62) u84 84) u126 126),Z1361,Z1361⟩,⟨Z2155,(zp false [17,57] [46] 0 1 (by decide)),Z2155,Z2155⟩,⟨bk113.2.2.2.2.1.1,(R (R (zp false [9,15,29] [] 0 0 (by decide)) u16 16) u80 80),bk113.2.2.2.2.1.1,bk113.2.2.2.2.1.1⟩⟩,⟨⟨Z599,(R (R (zp true [38,61] [32] 0 1 (by decide)) u62 62) u126 126),Z599,Z599⟩,⟨Z1519,(R (R (R (zp true [21,55,61] [] 0 0 (by decide)) u62 62) u86 86) u126 126),Z1519,Z1519⟩,⟨bk109.1.2.2.2.2.2,(zp false [3,6,29] [] 0 0 (by decide)),bk109.1.2.2.2.2.2,bk109.1.2.2.2.2.2⟩,⟨Z3211,(R (R (zp false [15,18,51] [] 0 0 (by decide)) u16 16) u80 80),Z3211,Z3211⟩⟩,⟨⟨Z959,(R (R (zp true [7,47,61] [] 0 0 (by decide)) u62 62) u126 126),Z959,Z959⟩,⟨Z1837,(R (zp true [25,55,59] [] 0 0 (by decide)) u90 90),Z1837,Z1837⟩,⟨bk49.1.2.2.2.1,(zp false [5,6,20] [] 0 0 (by decide)),bk49.1.2.2.2.1,bk49.1.2.2.2.1⟩,⟨Z3557,(zp false [17,20,29] [] 0 0 (by decide)),Z3557,Z3557⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk65.1.1.1.1.2.1,(zb 26 2 (by decide)),(zp false [17,20,54] [] 0 0 (by decide)),bk65.1.1.1.1.2.1⟩,⟨(R (R Z984 u84 84) u87 87),(R (zp true [11,14,19] [] 0 0 (by decide)) u84 84),(R (R Z984 u84 84) u87 87),(R (R Z984 u84 84) u87 87)⟩,⟨Z1858,(zp true [26,28,47] [] 0 0 (by decide)),Z1858,Z1858⟩,⟨bk49.1.2.1.1.2.2,(zp false [5,9,23] [] 0 0 (by decide)),bk49.1.2.1.1.2.2,bk49.1.2.1.1.2.2⟩⟩,⟨⟨Z189,(zb 56 2 (by decide)),(zp false [18,29,33] [] 0 0 (by decide)),Z189⟩,⟨Z1161,(R (zp true [14,21,59] [] 0 0 (by decide)) u86 86),Z1161,Z1161⟩,⟨Z2041,(zp true [55,59,62] [] 0 0 (by decide)),Z2041,Z2041⟩,⟨(R Z2755 u62 62),(zp false [5,29,53] [] 0 0 (by decide)),(R Z2755 u62 62),(R Z2755 u62 62)⟩⟩,⟨⟨Z385,(R (R (R (zp true [19,61] [32] 0 1 (by decide)) u62 62) u84 84) u126 126),(zp false [23,30,54] [] 0 0 (by decide)),Z385⟩,⟨Z1381,(R (zp true [19,35,47] [] 0 0 (by decide)) u84 84),Z1381,Z1381⟩,⟨Z2195,(zp false [18,39] [40] 1 0 (by decide)),Z2195,Z2195⟩,⟨Z2946,(R (R (zp false [9,15,57] [] 0 0 (by decide)) u16 16) u80 80),Z2946,Z2946⟩⟩,⟨⟨(R Z613 u80 80),(R (R (zp true [47,61] [32] 0 1 (by decide)) u62 62) u126 126),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1584,(R (R (zp true [22,25,28] [] 0 0 (by decide)) u87 87) u90 90),Z1584,Z1584⟩,⟨bk109.2.1.1.2.1,(zp false [3,6,54] [] 0 0 (by decide)),bk109.2.1.1.2.1,bk109.2.1.1.2.1⟩,⟨Z3252,(R (R (zp false [15,20,27] [] 0 0 (by decide)) u16 16) u80 80),Z3252,Z3252⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.2,(zb 34 4 (by decide)),(zp false [17,24,57] [] 0 0 (by decide)),bk1.1.2.1.2.1.2⟩,⟨Z1002,(R (zp true [11,21,55] [] 0 0 (by decide)) u86 86),Z1002,Z1002⟩,⟨Z1888,(zp true [28,38,62] [] 0 0 (by decide)),Z1888,Z1888⟩,⟨bk113.2.1.2.1.2.2,(R (R (zp false [5,15,53] [] 0 0 (by decide)) u16 16) u80 80),bk113.2.1.2.1.2.2,bk113.2.1.2.1.2.2⟩⟩,⟨⟨bk65.2.2.1.1.1,(R (zp true [7,22] [32] 0 1 (by decide)) u87 87),(zp false [20,23,30] [] 0 0 (by decide)),bk65.2.2.1.1.1⟩,⟨Z1211,(zp true [14,26,47] [] 0 0 (by decide)),Z1211,Z1211⟩,⟨Z2059,(zp false [5,30] [46] 0 1 (by decide)),Z2059,Z2059⟩,⟨Z2810,(R (R (zp false [6,15,24] [] 0 0 (by decide)) u16 16) u80 80),Z2810,Z2810⟩⟩,⟨⟨bk65.2.2.2.2.2.1,(R (zp true [22,38] [16] 1 0 (by decide)) u87 87),(zp false [24,53,57] [] 0 0 (by decide)),bk65.2.2.2.2.2.1⟩,⟨Z1413,(R (R (R (zp true [19,59,61] [] 0 0 (by decide)) u62 62) u84 84) u126 126),Z1413,Z1413⟩,⟨bk107.1.2.2.2.2.1,(zp false [23,53] [46] 0 1 (by decide)),bk107.1.2.2.2.2.1,bk107.1.2.2.2.2.1⟩,⟨bk43.2.2.1.2.2.2,(zp false [9,20,29] [] 0 0 (by decide)),bk43.2.2.1.2.2.2,bk43.2.2.1.2.2.2⟩⟩,⟨⟨(R u78 Z705 78),(R (zp true [7,19,41] [] 0 0 (by decide)) u84 84),(R u78 Z705 78),(R u78 Z705 78)⟩,⟨Z1611,(R (R (R (zp true [22,35,61] [] 0 0 (by decide)) u62 62) u87 87) u126 126),Z1611,Z1611⟩,⟨(R u109 (R u78 Z2359 78) 109),(zp false [3,17,23] [] 0 0 (by decide)),(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,⟨Z3328,(R (R (zp false [15,23,57] [] 0 0 (by decide)) u16 16) u80 80),Z3328,Z3328⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.1,(zb 41 1 (by decide)),(zp false [17,30,57] [] 0 0 (by decide)),bk65.1.2.1.1.2.1⟩,⟨(R Z1094 u87 87),(zp true [11,35,59] [] 0 0 (by decide)),(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨Z1962,(R (R (zp true [35,41,61] [] 0 0 (by decide)) u62 62) u126 126),Z1962,Z1962⟩,⟨Z2650,(zp false [5,18,27] [] 0 0 (by decide)),Z2650,Z2650⟩⟩,⟨⟨Z309,(zp true [11,26] [32] 0 1 (by decide)),(zp false [20,29,51] [] 0 0 (by decide)),Z309⟩,⟨(R Z1302 u90 90),(R (R (zp true [14,59,61] [] 0 0 (by decide)) u62 62) u126 126),(R Z1302 u90 90),(R Z1302 u90 90)⟩,⟨Z2081,(R (R (zp false [15,17] [46] 0 1 (by decide)) u16 16) u80 80),Z2081,Z2081⟩,⟨(R u64 Z2848 64),(zp false [6,18,30] [] 0 0 (by decide)),(R u64 Z2848 64),(R u64 Z2848 64)⟩⟩,⟨⟨(R u78 Z498 78),(zp true [26,28] [32] 0 1 (by decide)),(zp false [29,39,53] [] 0 0 (by decide)),(R u78 Z498 78)⟩,⟨(R u96 Z1458 96),(R (zp true [21,26,41] [] 0 0 (by decide)) u86 86),(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨bk43.2.1.2.1.2.2,(zp false [29,33] [46] 0 1 (by decide)),bk43.2.1.2.1.2.2,bk43.2.1.2.1.2.2⟩,⟨(R u64 Z3063 64),(zp false [9,27,30] [] 0 0 (by decide)),(R u64 Z3063 64),(R u64 Z3063 64)⟩⟩,⟨⟨Z750,(R (R (R (zp true [7,22,61] [] 0 0 (by decide)) u62 62) u87 87) u126 126),Z750,Z750⟩,⟨(R u113 bk65.2.1.2.2.2.1 113),(R (zp true [22,55,62] [] 0 0 (by decide)) u87 87),(R u113 bk65.2.1.2.2.2.1 113),(R u113 bk65.2.1.2.2.2.1 113)⟩,⟨(R (R Z2484 u80 80) u128 128),(zp false [3,20,29] [] 0 0 (by decide)),(R (R Z2484 u80 80) u128 128),(R (R Z2484 u80 80) u128 128)⟩,⟨Z3433,(R (R (zp false [15,29,53] [] 0 0 (by decide)) u16 16) u80 80),Z3433,Z3433⟩⟩⟩,⟨⟨⟨Z148,(zb 47 5 (by decide)),(zp false [18,23,29] [] 0 0 (by decide)),Z148⟩,⟨Z1111,(zp true [11,59,62] [] 0 0 (by decide)),Z1111,Z1111⟩,⟨Z1988,(R (R (zp true [37,61,62] [] 0 0 (by decide)) u62 62) u126 126),Z1988,Z1988⟩,⟨Z2681,(zp false [5,23,30] [] 0 0 (by decide)),Z2681,Z2681⟩⟩,⟨⟨Z353,(zp true [14,47] [32] 0 1 (by decide)),(zp false [23,24,30] [] 0 0 (by decide)),Z353⟩,⟨Z1320,(R (R (zp true [19,25,41] [] 0 0 (by decide)) u84 84) u90 90),Z1320,Z1320⟩,⟨Z2097,(zp false [17,27] [40] 1 0 (by decide)),Z2097,Z2097⟩,⟨Z2879,(zp false [6,29,54] [] 0 0 (by decide)),Z2879,Z2879⟩⟩,⟨⟨bk107.1.1.1.2.2.2,(zp true [35,38] [32] 0 1 (by decide)),bk107.1.1.1.2.2.2,bk107.1.1.1.2.2.2⟩,⟨Z1501,(R (zp true [21,37,62] [] 0 0 (by decide)) u86 86),Z1501,Z1501⟩,⟨bk107.2.1.2.2.1.2,(zp false [3,5,39] [] 0 0 (by decide)),bk107.2.1.2.2.1.2,bk107.2.1.2.2.1.2⟩,⟨(R Z3103 u128 128),(R (R (zp false [15,17,39] [] 0 0 (by decide)) u16 16) u80 80),(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩,⟨⟨Z894,(zp true [7,35,62] [] 0 0 (by decide)),Z894,Z894⟩,⟨Z1784,(R (zp true [25,37,59] [] 0 0 (by decide)) u90 90),Z1784,Z1784⟩,⟨bk113.1.1.2.2.2.2,(zp false [3,29,33] [] 0 0 (by decide)),bk113.1.1.2.2.2.2,bk113.1.1.2.2.2.2⟩,⟨Z3498,(zp false [17,18,27] [] 0 0 (by decide)),Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.2,(zb 27 0 (by decide)),(zp false [17,23,29] [] 0 0 (by decide)),bk65.1.1.1.1.2.2⟩,⟨Z990,(R (R (zp true [11,19,25] [] 0 0 (by decide)) u84 84) u90 90),Z990,Z990⟩,⟨Z1869,(R (R (zp true [26,35,61] [] 0 0 (by decide)) u62 62) u126 126),Z1869,Z1869⟩,⟨bk113.1.2.1.2.2.1,(zp false [5,9,57] [] 0 0 (by decide)),bk113.1.2.1.2.2.1,bk113.1.2.1.2.2.1⟩⟩,⟨⟨(R Z193 u84 84),(m.conC 2 (by decide)),(zp false [18,29,54] [] 0 0 (by decide)),(R Z193 u84 84)⟩,⟨Z1165,(R (zp true [14,22,26] [] 0 0 (by decide)) u87 87),Z1165,Z1165⟩,⟨Z2047,(zp false [3,23] [46] 0 1 (by decide)),Z2047,Z2047⟩,⟨(R Z2781 u126 126),(zp false [5,33,51] [] 0 0 (by decide)),(R Z2781 u126 126),(R Z2781 u126 126)⟩⟩,⟨⟨Z392,(R (zp true [21,55] [32] 0 1 (by decide)) u86 86),(zp false [23,51,53] [] 0 0 (by decide)),Z392⟩,⟨Z1387,(R (zp true [19,37,41] [] 0 0 (by decide)) u84 84),Z1387,Z1387⟩,⟨Z2202,(zp false [20,29] [46] 0 1 (by decide)),Z2202,Z2202⟩,⟨Z2975,(zp false [9,17,24] [] 0 0 (by decide)),Z2975,Z2975⟩⟩,⟨⟨(R Z617 u80 80),(R (R (zp true [61,62] [32] 0 1 (by decide)) u62 62) u126 126),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨Z1588,(R (zp true [22,26,28] [] 0 0 (by decide)) u87 87),Z1588,Z1588⟩,⟨bk109.1.2.2.1.1,(R (R (zp false [3,15,17] [] 0 0 (by decide)) u16 16) u80 80),bk109.1.2.2.1.1,bk109.1.2.2.1.1⟩,⟨(R Z3262 u128 128),(R (R (zp false [15,20,39] [] 0 0 (by decide)) u16 16) u80 80),(R Z3262 u128 128),(R Z3262 u128 128)⟩⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.2,(zb 35 3 (by decide)),(zp false [17,27,51] [] 0 0 (by decide)),bk1.1.2.2.1.2.2⟩,⟨Z1006,(R (zp true [11,22,35] [] 0 0 (by decide)) u87 87),Z1006,Z1006⟩,⟨bk109.1.1.2.2.1,(R (R (zp true [28,55,61] [] 0 0 (by decide)) u62 62) u126 126),bk109.1.1.2.2.1,bk109.1.1.2.2.1⟩,⟨bk113.2.1.1.2.2.1,(zp false [5,17,20] [] 0 0 (by decide)),bk113.2.1.1.2.2.1,bk113.2.1.1.2.2.1⟩⟩,⟨⟨(R Z268 u14 14),(zp true [7,28] [32] 0 1 (by decide)),(zp false [20,23,57] [] 0 0 (by decide)),(R Z268 u14 14)⟩,⟨(R Z1223 u32 32),(R (R (zp true [14,28,61] [] 0 0 (by decide)) u62 62) u126 126),(R Z1223 u32 32),(R Z1223 u32 32)⟩,⟨Z2063,(zp false [6,20] [46] 0 1 (by decide)),Z2063,Z2063⟩,⟨Z2821,(R (R (zp false [6,15,33] [] 0 0 (by decide)) u16 16) u80 80),Z2821,Z2821⟩⟩,⟨⟨bk65.2.2.2.2.1.1,(R (R (R (zp true [22,61] [32] 0 1 (by decide)) u62 62) u87 87) u126 126),(zp false [27,29,57] [] 0 0 (by decide)),bk65.2.2.2.2.1.1⟩,⟨Z1421,(R (R (R (R (zp true [21,22,61] [] 0 0 (by decide)) u62 62) u86 86) u87 87) u126 126),Z1421,Z1421⟩,⟨bk107.1.2.2.2.1.1,(zp false [24,30] [46] 0 1 (by decide)),bk107.1.2.2.2.1.1,bk107.1.2.2.2.1.1⟩,⟨bk107.2.2.2.2.1.2,(zp false [9,23,24] [] 0 0 (by decide)),bk107.2.2.2.2.1.2,bk107.2.2.2.2.1.2⟩⟩,⟨⟨(R u78 Z717 78),(R (R (zp true [7,21,22] [] 0 0 (by decide)) u86 86) u87 87),(R u78 Z717 78),(R u78 Z717 78)⟩,⟨(R u96 Z1652 96),(R (R (R (zp true [22,37,61] [] 0 0 (by decide)) u62 62) u87 87) u126 126),(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u45 bk43.2.2.1.2.1.2 45),(zp false [3,17,51] [] 0 0 (by decide)),(R u45 bk43.2.2.1.2.1.2 45),(R u45 bk43.2.2.1.2.1.2 45)⟩,⟨Z3375,(R (R (zp false [15,24,51] [] 0 0 (by decide)) u16 16) u80 80),Z3375,Z3375⟩⟩⟩,⟨⟨⟨bk1.2.1.1.2.1.2,(zb 42 1 (by decide)),(zp false [17,51,53] [] 0 0 (by decide)),bk1.2.1.1.2.1.2⟩,⟨Z1099,(R (R (zp true [11,37,61] [] 0 0 (by decide)) u62 62) u126 126),Z1099,Z1099⟩,⟨Z1969,(R (R (zp true [35,55,61] [] 0 0 (by decide)) u62 62) u126 126),Z1969,Z1969⟩,⟨Z2654,(zp false [5,20,24] [] 0 0 (by decide)),Z2654,Z2654⟩⟩,⟨⟨Z330,(zp true [11,47] [32] 0 1 (by decide)),(zp false [20,30,39] [] 0 0 (by decide)),Z330⟩,⟨Z1308,(R (R (zp true [19,22,26] [] 0 0 (by decide)) u84 84) u87 87),Z1308,Z1308⟩,⟨Z2085,(R (R (zp false [15,23] [46] 0 1 (by decide)) u16 16) u80 80),Z2085,Z2085⟩,⟨(R u64 Z2854 64),(zp false [6,23,29] [] 0 0 (by decide)),(R u64 Z2854 64),(R u64 Z2854 64)⟩⟩,⟨⟨bk43.1.1.1.1.1,(R (R (zp true [26,61] [16] 1 0 (by decide)) u62 62) u126 126),(zp false [29,51,54] [] 0 0 (by decide)),bk43.1.1.1.1.1⟩,⟨Z1477,(R (zp true [21,28,38] [] 0 0 (by decide)) u86 86),Z1477,Z1477⟩,⟨bk43.2.1.2.2.2.1,(zp false [29,53] [40] 1 0 (by decide)),bk43.2.1.2.2.2.1,bk43.2.1.2.2.2.1⟩,⟨(R u64 Z3071 64),(zp false [9,29,57] [] 0 0 (by decide)),(R u64 Z3071 64),(R u64 Z3071 64)⟩⟩,⟨⟨(R Z774 u80 80),(R (zp true [7,25,38] [] 0 0 (by decide)) u90 90),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1755,(R (zp true [25,26,28] [] 0 0 (by decide)) u90 90),Z1755,Z1755⟩,⟨bk49.1.1.2.1.2.2,(zp false [3,23,29] [] 0 0 (by decide)),bk49.1.1.2.1.2.2,bk49.1.1.2.1.2.2⟩,⟨Z3439,(R (R (zp false [15,30,54] [] 0 0 (by decide)) u16 16) u80 80),Z3439,Z3439⟩⟩⟩,⟨⟨⟨Z161,(zb 51 0 (by decide)),(zp false [18,23,53] [] 0 0 (by decide)),Z161⟩,⟨Z1115,(R (zp true [14,19,28] [] 0 0 (by decide)) u84 84),Z1115,Z1115⟩,⟨Z1992,(R (R (zp true [38,55,61] [] 0 0 (by decide)) u62 62) u126 126),Z1992,Z1992⟩,⟨bk113.2.2.1.2.1,(zp false [5,24,27] [] 0 0 (by decide)),bk113.2.2.1.2.1,bk113.2.2.1.2.1⟩⟩,⟨⟨Z359,(zp true [14,62] [32] 0 1 (by decide)),(zp false [23,27,39] [] 0 0 (by decide)),Z359⟩,⟨Z1324,(R (R (R (R (zp true [19,25,61] [] 0 0 (by decide)) u62 62) u84 84) u90 90) u126 126),Z1324,Z1324⟩,⟨(R u45 bk43.1.2.1.1.2.1 45),(zp false [17,30] [46] 0 1 (by decide)),(R u45 bk43.1.2.1.1.2.1 45),(R u45 bk43.1.2.1.1.2.1 45)⟩,⟨(R Z2888 u128 128),(zp false [6,51,54] [] 0 0 (by decide)),(R Z2888 u128 128),(R Z2888 u128 128)⟩⟩,⟨⟨(R Z586 u16 16),(R (R (zp true [35,61] [32] 0 1 (by decide)) u62 62) u126 126),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1507,(R (zp true [21,38,62] [] 0 0 (by decide)) u86 86),Z1507,Z1507⟩,⟨bk45.1.2.2.2.1,(R (R (zp false [3,6,15] [] 0 0 (by decide)) u16 16) u80 80),bk45.1.2.2.2.1,bk45.1.2.2.2.1⟩,⟨bk45.2.2.2.2.1.2,(R (R (zp false [15,17,57] [] 0 0 (by decide)) u16 16) u80 80),bk45.2.2.2.2.1.2,bk45.2.2.2.2.1.2⟩⟩,⟨⟨(R (R (R Z931 u84 84) u86 86) u90 90),(R (R (zp true [7,37,61] [] 0 0 (by decide)) u62 62) u126 126),(R (R (R Z931 u84 84) u86 86) u90 90),(R (R (R Z931 u84 84) u86 86) u90 90)⟩,⟨bk107.1.1.2.1.2.2,(R (R (R (zp true [25,38,61] [] 0 0 (by decide)) u62 62) u90 90) u126 126),bk107.1.1.2.1.2.2,bk107.1.1.2.1.2.2⟩,⟨bk113.1.1.1.1.1,(zp false [3,29,54] [] 0 0 (by decide)),bk113.1.1.1.1.1,bk113.1.1.1.1.1⟩,⟨Z3517,(zp false [17,18,51] [] 0 0 (by decide)),Z3517,Z3517⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.1,(m.conC 5 (by decide)),(zp false [17,23,53] [] 0 0 (by decide)),bk65.1.1.2.1.1⟩,⟨Z994,(R (zp true [11,19,59] [] 0 0 (by decide)) u84 84),Z994,Z994⟩,⟨Z1879,(R (R (zp true [26,59,61] [] 0 0 (by decide)) u62 62) u126 126),Z1879,Z1879⟩,⟨bk113.2.1.1.1.1,(R (R (zp false [5,15,23] [] 0 0 (by decide)) u16 16) u80 80),bk113.2.1.1.1.1,bk113.2.1.1.1.1⟩⟩,⟨⟨bk65.2.2.1.2.1.2,(m.conC 1 (by decide)),(zp false [18,39,51] [] 0 0 (by decide)),bk65.2.2.1.2.1.2⟩,⟨Z1170,(R (zp true [14,22,59] [] 0 0 (by decide)) u87 87),Z1170,Z1170⟩,⟨Z2051,(zp false [3,51] [46] 0 1 (by decide)),Z2051,Z2051⟩,⟨(R (R Z2785 u86 86) u126 126),(zp false [5,51,57] [] 0 0 (by decide)),(R (R Z2785 u86 86) u126 126),(R (R Z2785 u86 86) u126 126)⟩⟩,⟨⟨(R Z401 u80 80),(R (R (zp true [22,25] [16] 1 0 (by decide)) u87 87) u90 90),(zp false [24,27,30] [] 0 0 (by decide)),(R Z401 u80 80)⟩,⟨Z1394,(R (R (R (zp true [19,41,61] [] 0 0 (by decide)) u62 62) u84 84) u126 126),Z1394,Z1394⟩,⟨Z2206,(zp false [20,53] [46] 0 1 (by decide)),Z2206,Z2206⟩,⟨(R (R Z2995 u90 90) u126 126),(zp false [9,17,51] [] 0 0 (by decide)),(R (R Z2995 u90 90) u126 126),(R (R Z2995 u90 90) u126 126)⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),(R (R (zp true [7,11,61] [] 0 0 (by decide)) u62 62) u126 126),(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨Z1592,(R (zp true [22,28,35] [] 0 0 (by decide)) u87 87),Z1592,Z1592⟩,⟨bk109.2.1.2.1.1,(R (R (zp false [3,15,29] [] 0 0 (by decide)) u16 16) u80 80),bk109.2.1.2.1.1,bk109.2.1.2.1.1⟩,⟨(R u64 Z3272 64),(R (R (zp false [15,20,57] [] 0 0 (by decide)) u16 16) u80 80),(R u64 Z3272 64),(R u64 Z3272 64)⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.1,(zb 37 3 (by decide)),(zp false [17,29,33] [] 0 0 (by decide)),bk65.1.2.1.2.2.1⟩,⟨Z1044,(R (zp true [11,25,41] [] 0 0 (by decide)) u90 90),Z1044,Z1044⟩,⟨bk109.1.2.1.1.1,(zp true [35,37,38] [] 0 0 (by decide)),bk109.1.2.1.1.1,bk109.1.2.1.1.1⟩,⟨Z2626,(zp false [5,17,29] [] 0 0 (by decide)),Z2626,Z2626⟩⟩,⟨⟨(R u78 Z282 78),(R (R (zp true [7,61] [16] 1 0 (by decide)) u62 62) u126 126),(zp false [20,24,53] [] 0 0 (by decide)),(R u78 Z282 78)⟩,⟨Z1255,(zp true [14,37,59] [] 0 0 (by decide)),Z1255,Z1255⟩,⟨Z2067,(zp false [6,54] [46] 0 1 (by decide)),Z2067,Z2067⟩,⟨(R Z2837 u87 87),(zp false [6,17,18] [] 0 0 (by decide)),(R Z2837 u87 87),(R Z2837 u87 87)⟩⟩,⟨⟨Z475,(R (zp true [25,41] [32] 0 1 (by decide)) u90 90),(zp false [29,30,51] [] 0 0 (by decide)),Z475⟩,⟨Z1428,(R (R (zp true [21,25,35] [] 0 0 (by decide)) u86 86) u90 90),Z1428,Z1428⟩,⟨bk107.2.1.1.1.2.2,(zp false [27,30] [46] 0 1 (by decide)),bk107.2.1.1.1.2.2,bk107.2.1.1.1.2.2⟩,⟨bk107.2.2.1.2.2.2,(zp false [9,23,53] [] 0 0 (by decide)),bk107.2.2.1.2.2.2,bk107.2.2.1.2.2.2⟩⟩,⟨⟨(R (R u78 Z721 78) u80 80),(R (zp true [7,21,59] [] 0 0 (by decide)) u86 86),(R (R u78 Z721 78) u80 80),(R (R u78 Z721 78) u80 80)⟩,⟨(R (R u96 (R Z1674 u80 80) 96) u128 128),(R (zp true [22,38,62] [] 0 0 (by decide)) u87 87),(R (R u96 (R Z1674 u80 80) 96) u128 128),(R (R u96 (R Z1674 u80 80) 96) u128 128)⟩,⟨(R u109 bk107.2.2.1.2.1.2 109),(zp false [3,18,23] [] 0 0 (by decide)),(R u109 bk107.2.2.1.2.1.2 109),(R u109 bk107.2.2.1.2.1.2 109)⟩,⟨Z3395,(R (R (zp false [15,27,30] [] 0 0 (by decide)) u16 16) u80 80),Z3395,Z3395⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.1,(zb 44 1 (by decide)),(zp false [18,20,23] [] 0 0 (by decide)),bk65.2.1.2.1.2.1⟩,⟨Z1103,(zp true [11,47,55] [] 0 0 (by decide)),Z1103,Z1103⟩,⟨Z1976,(zp true [37,38,47] [] 0 0 (by decide)),Z1976,Z1976⟩,⟨Z2668,(zp false [5,20,39] [] 0 0 (by decide)),Z2668,Z2668⟩⟩,⟨⟨Z341,(R (zp true [14,21] [32] 0 1 (by decide)) u86 86),(zp false [20,33,51] [] 0 0 (by decide)),Z341⟩,⟨Z1312,(R (R (zp true [19,22,47] [] 0 0 (by decide)) u84 84) u87 87),Z1312,Z1312⟩,⟨Z2089,(R (R (zp false [15,53] [46] 0 1 (by decide)) u16 16) u80 80),Z2089,Z2089⟩,⟨(R u64 Z2860 64),(zp false [6,27,30] [] 0 0 (by decide)),(R u64 Z2860 64),(R u64 Z2860 64)⟩⟩,⟨⟨bk107.1.1.1.2.1.1,(zp true [28,37] [32] 0 1 (by decide)),(zp false [33,39,53] [] 0 0 (by decide)),bk107.1.1.1.2.1.1⟩,⟨Z1490,(R (zp true [21,28,59] [] 0 0 (by decide)) u86 86),Z1490,Z1490⟩,⟨bk43.2.1.1.2.2.1,(zp false [30,53] [46] 0 1 (by decide)),bk43.2.1.1.2.2.1,bk43.2.1.1.2.2.1⟩,⟨Z3092,(R (R (zp false [15,17,18] [] 0 0 (by decide)) u16 16) u80 80),Z3092,Z3092⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.2.1 49),(R (R (R (zp true [7,25,61] [] 0 0 (by decide)) u62 62) u90 90) u126 126),(R u49 bk1.1.2.2.2.2.1 49),(R u49 bk1.1.2.2.2.2.1 49)⟩,⟨Z1774,(R (zp true [25,28,47] [] 0 0 (by decide)) u90 90),Z1774,Z1774⟩,⟨bk113.1.1.1.2.2.2,(zp false [3,23,53] [] 0 0 (by decide)),bk113.1.1.1.2.2.2,bk113.1.1.1.2.2.2⟩,⟨Z3464,(R (R (zp false [15,39,53] [] 0 0 (by decide)) u16 16) u80 80),Z3464,Z3464⟩⟩⟩,⟨⟨⟨Z166,(zb 53 2 (by decide)),(zp false [18,24,54] [] 0 0 (by decide)),Z166⟩,⟨Z1152,(R (zp true [14,19,62] [] 0 0 (by decide)) u84 84),Z1152,Z1152⟩,⟨Z1996,(R (R (zp true [41,55,61] [] 0 0 (by decide)) u62 62) u126 126),Z1996,Z1996⟩,⟨bk113.2.2.2.1.1,(zp false [5,27,29] [] 0 0 (by decide)),bk113.2.2.2.1.1,bk113.2.2.2.1.1⟩⟩,⟨⟨Z366,(R (zp true [19,26] [16] 1 0 (by decide)) u84 84),(zp false [23,29,30] [] 0 0 (by decide)),Z366⟩,⟨Z1328,(R (R (R (zp true [19,26,61] [] 0 0 (by decide)) u62 62) u84 84) u126 126),Z1328,Z1328⟩,⟨(R u109 bk107.1.2.1.1.2.2 109),(zp false [17,53] [40] 1 0 (by decide)),(R u109 bk107.1.2.1.1.2.2 109),(R u109 bk107.1.2.1.1.2.2 109)⟩,⟨Z2893,(R (R (zp false [9,15,23] [] 0 0 (by decide)) u16 16) u80 80),Z2893,Z2893⟩⟩,⟨⟨(R Z590 u16 16),(R (R (zp true [37,61] [32] 0 1 (by decide)) u62 62) u126 126),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1515,(R (zp true [21,41,62] [] 0 0 (by decide)) u86 86),Z1515,Z1515⟩,⟨bk45.1.2.1.2.1,(zp false [3,6,23] [] 0 0 (by decide)),bk45.1.2.1.2.1,bk45.1.2.1.2.1⟩,⟨bk109.2.2.1.2.2.1,(R (R (zp false [15,18,27] [] 0 0 (by decide)) u16 16) u80 80),bk109.2.2.1.2.2.1,bk109.2.2.1.2.2.1⟩⟩,⟨⟨Z936,(R (R (zp true [7,38,61] [] 0 0 (by decide)) u62 62) u126 126),Z936,Z936⟩,⟨bk107.1.1.2.2.2.1,(R (zp true [25,47,59] [] 0 0 (by decide)) u90 90),bk107.1.1.2.2.2.1,bk107.1.1.2.2.2.1⟩,⟨bk49.1.2.2.1.1,(zp false [3,39,57] [] 0 0 (by decide)),bk49.1.2.2.1.1,bk49.1.2.2.1.1⟩,⟨Z3540,(zp false [17,20,23] [] 0 0 (by decide)),Z3540,Z3540⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.2.2,(zb 33 2 (by decide)),(zp false [17,24,29] [] 0 0 (by decide)),bk65.1.1.2.2.2.2⟩,⟨Z998,(R (zp true [11,21,26] [] 0 0 (by decide)) u86 86),Z998,Z998⟩,⟨Z1884,(zp true [28,35,38] [] 0 0 (by decide)),Z1884,Z1884⟩,⟨Z2575,(R (R (zp false [5,15,30] [] 0 0 (by decide)) u16 16) u80 80),Z2575,Z2575⟩⟩,⟨⟨bk65.2.2.1.2.2.1,(zb 62 2 (by decide)),(zp false [18,51,57] [] 0 0 (by decide)),bk65.2.2.1.2.2.1⟩,⟨Z1204,(R (zp true [14,25,28] [] 0 0 (by decide)) u90 90),Z1204,Z1204⟩,⟨Z2055,(zp false [5,23] [40] 1 0 (by decide)),Z2055,Z2055⟩,⟨Z2796,(R (R (zp false [6,15,17] [] 0 0 (by decide)) u16 16) u80 80),Z2796,Z2796⟩⟩,⟨⟨(R Z405 u80 80),(R (zp true [22,28] [16] 1 0 (by decide)) u87 87),(zp false [24,29,57] [] 0 0 (by decide)),(R Z405 u80 80)⟩,⟨Z1409,(R (zp true [19,47,62] [] 0 0 (by decide)) u84 84),Z1409,Z1409⟩,⟨bk43.1.2.2.1.2.1,(zp false [23,29] [40] 1 0 (by decide)),bk43.1.2.2.1.2.1,bk43.1.2.2.1.2.1⟩,⟨Z2999,(zp false [9,18,51] [] 0 0 (by decide)),Z2999,Z2999⟩⟩,⟨⟨bk109.1.1.1.1.1,(R (R (zp true [7,14,61] [] 0 0 (by decide)) u62 62) u126 126),bk109.1.1.1.1.1,bk109.1.1.1.1.1⟩,⟨(R u96 Z1604 96),(R (zp true [22,28,59] [] 0 0 (by decide)) u87 87),(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨bk45.2.2.1.1.1,(R (R (zp false [3,15,53] [] 0 0 (by decide)) u16 16) u80 80),bk45.2.2.1.1.1,bk45.2.2.1.1.1⟩,⟨Z3321,(R (R (zp false [15,23,33] [] 0 0 (by decide)) u16 16) u80 80),Z3321,Z3321⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.2,(zb 38 3 (by decide)),(zp false [17,29,54] [] 0 0 (by decide)),bk65.1.2.1.2.2.2⟩,⟨(R (R Z1089 u86 86) u87 87),(R (R (zp true [11,26,61] [] 0 0 (by decide)) u62 62) u126 126),(R (R Z1089 u86 86) u87 87),(R (R Z1089 u86 86) u87 87)⟩,⟨Z1955,(R (R (zp true [35,37,61] [] 0 0 (by decide)) u62 62) u126 126),Z1955,Z1955⟩,⟨Z2646,(zp false [5,17,53] [] 0 0 (by decide)),Z2646,Z2646⟩⟩,⟨⟨(R u78 Z291 78),(R (zp true [11,21] [16] 1 0 (by decide)) u86 86),(zp false [20,27,57] [] 0 0 (by decide)),(R u78 Z291 78)⟩,⟨Z1279,(R (R (zp true [14,41,61] [] 0 0 (by decide)) u62 62) u126 126),Z1279,Z1279⟩,⟨Z2076,(zp false [9,53] [46] 0 1 (by decide)),Z2076,Z2076⟩,⟨Z2841,(zp false [6,17,30] [] 0 0 (by decide)),Z2841,Z2841⟩⟩,⟨⟨(R Z485 u14 14),(R (zp true [25,59] [16] 1 0 (by decide)) u90 90),(zp false [29,33,39] [] 0 0 (by decide)),(R Z485 u14 14)⟩,⟨(R Z1435 u32 32),(R (R (zp true [21,25,62] [] 0 0 (by decide)) u86 86) u90 90),(R Z1435 u32 32),(R Z1435 u32 32)⟩,⟨bk107.1.2.1.2.2.1,(zp false [27,57] [46] 0 1 (by decide)),bk107.1.2.1.2.2.1,bk107.1.2.1.2.2.1⟩,⟨Z3047,(zp false [9,24,30] [] 0 0 (by decide)),Z3047,Z3047⟩⟩,⟨⟨(R Z746 u16 16),(R (zp true [7,22,35] [] 0 0 (by decide)) u87 87),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u49 bk1.2.1.2.2.1.1 49),(R (R (R (zp true [22,47,61] [] 0 0 (by decide)) u62 62) u87 87) u126 126),(R u49 bk1.2.1.2.2.1.1 49),(R u49 bk1.2.1.2.2.1.1 49)⟩,⟨Z2435,(zp false [3,18,51] [] 0 0 (by decide)),Z2435,Z2435⟩,⟨Z3417,(R (R (zp false [15,27,57] [] 0 0 (by decide)) u16 16) u80 80),Z3417,Z3417⟩⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.1,(zb 47 1 (by decide)),(zp false [18,20,30] [] 0 0 (by decide)),bk65.2.1.1.1.2.1⟩,⟨Z1107,(zp true [11,55,59] [] 0 0 (by decide)),Z1107,Z1107⟩,⟨Z1983,(zp true [37,47,55] [] 0 0 (by decide)),Z1983,Z1983⟩,⟨(R Z2677 u84 84),(zp false [5,20,57] [] 0 0 (by decide)),(R Z2677 u84 84),(R Z2677 u84 84)⟩⟩,⟨⟨(R Z349 u87 87),(zp true [14,26] [32] 0 1 (by decide)),(zp false [20,53,54] [] 0 0 (by decide)),(R Z349 u87 87)⟩,⟨Z1316,(R (R (zp true [19,22,62] [] 0 0 (by decide)) u84 84) u87 87),Z1316,Z1316⟩,⟨Z2093,(zp false [17,23] [40] 1 0 (by decide)),Z2093,Z2093⟩,⟨Z2872,(zp false [6,29,33] [] 0 0 (by decide)),Z2872,Z2872⟩⟩,⟨⟨bk107.1.1.2.1.1,(R (R (zp true [28,61] [16] 1 0 (by decide)) u62 62) u126 126),(zp false [51,53,57] [] 0 0 (by decide)),bk107.1.1.2.1.1⟩,⟨Z1497,(R (zp true [21,35,59] [] 0 0 (by decide)) u86 86),Z1497,Z1497⟩,⟨bk107.2.1.2.2.1.1,(zp false [3,5,18] [] 0 0 (by decide)),bk107.2.1.2.2.1.1,bk107.2.1.2.2.1.1⟩,⟨(R Z3099 u128 128),(R (R (zp false [15,17,27] [] 0 0 (by decide)) u16 16) u80 80),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨(R u113 bk65.1.2.2.2.2.1 113),(zp true [7,35,38] [] 0 0 (by decide)),(R u113 bk65.1.2.2.2.2.1 113),(R u113 bk65.1.2.2.2.2.1 113)⟩,⟨Z1779,(R (zp true [25,35,55] [] 0 0 (by decide)) u90 90),Z1779,Z1779⟩,⟨bk113.1.1.2.2.1,(zp false [3,27,51] [] 0 0 (by decide)),bk113.1.1.2.2.1,bk113.1.1.2.2.1⟩,⟨Z3491,(R (R (zp false [15,53,57] [] 0 0 (by decide)) u16 16) u80 80),Z3491,Z3491⟩⟩⟩,⟨⟨⟨Z176,(zb 54 2 (by decide)),(zp false [18,27,51] [] 0 0 (by decide)),Z176⟩,⟨Z1156,(R (zp true [14,21,37] [] 0 0 (by decide)) u86 86),Z1156,Z1156⟩,⟨Z2020,(R (R (zp true [47,55,61] [] 0 0 (by decide)) u62 62) u126 126),Z2020,Z2020⟩,⟨bk113.2.1.2.2.2.1,(zp false [5,29,30] [] 0 0 (by decide)),bk113.2.1.2.2.2.1,bk113.2.1.2.2.2.1⟩⟩,⟨⟨(R Z378 u16 16),(R (zp true [19,35] [32] 0 1 (by decide)) u84 84),(zp false [23,29,53] [] 0 0 (by decide)),(R Z378 u16 16)⟩,⟨Z1362,(R (zp true [19,28,62] [] 0 0 (by decide)) u84 84),Z1362,Z1362⟩,⟨Z2175,(zp false [18,23] [46] 0 1 (by decide)),Z2175,Z2175⟩,⟨bk113.2.2.2.1.2.1,(R (R (zp false [9,15,30] [] 0 0 (by decide)) u16 16) u80 80),bk113.2.2.2.1.2.1,bk113.2.2.2.1.2.1⟩⟩,⟨⟨Z605,(zp true [41,55] [32] 0 1 (by decide)),Z605,Z605⟩,⟨Z1524,(R (zp true [21,55,62] [] 0 0 (by decide)) u86 86),Z1524,Z1524⟩,⟨bk109.1.2.2.2.2.1,(zp false [3,6,30] [] 0 0 (by decide)),bk109.1.2.2.2.2.1,bk109.1.2.2.2.2.1⟩,⟨(R u64 Z3220 64),(R (R (zp false [15,18,53] [] 0 0 (by decide)) u16 16) u80 80),(R u64 Z3220 64),(R u64 Z3220 64)⟩⟩,⟨⟨Z960,(R (R (zp true [7,55,61] [] 0 0 (by decide)) u62 62) u126 126),Z960,Z960⟩,⟨Z1849,(R (R (R (zp true [25,55,61] [] 0 0 (by decide)) u62 62) u90 90) u126 126),Z1849,Z1849⟩,⟨bk49.1.2.2.1.2.2,(zp false [5,6,27] [] 0 0 (by decide)),bk49.1.2.2.1.2.2,bk49.1.2.2.1.2.2⟩,⟨Z3564,(zp false [17,20,30] [] 0 0 (by decide)),Z3564,Z3564⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk65.1.1.1.2.1,(zb 26 3 (by decide)),(zp false [17,20,57] [] 0 0 (by decide)),bk65.1.1.1.2.1⟩,⟨(R (R Z985 u84 84) u87 87),(R (zp true [11,14,21] [] 0 0 (by decide)) u86 86),(R (R Z985 u84 84) u87 87),(R (R Z985 u84 84) u87 87)⟩,⟨Z1859,(zp true [26,28,59] [] 0 0 (by decide)),Z1859,Z1859⟩,⟨bk113.1.2.2.1.1,(zp false [5,9,24] [] 0 0 (by decide)),bk113.1.2.2.1.1,bk113.1.2.2.1.1⟩⟩,⟨⟨(R Z190 u84 84),(zb 57 3 (by decide)),(zp false [18,29,39] [] 0 0 (by decide)),(R Z190 u84 84)⟩,⟨Z1162,(R (R (R (zp true [14,21,61] [] 0 0 (by decide)) u62 62) u86 86) u126 126),Z1162,Z1162⟩,⟨Z2043,(R (R (zp true [55,61,62] [] 0 0 (by decide)) u62 62) u126 126),Z2043,Z2043⟩,⟨(R Z2756 u62 62),(zp false [5,29,54] [] 0 0 (by decide)),(R Z2756 u62 62),(R Z2756 u62 62)⟩⟩,⟨⟨Z386,(R (zp true [21,28] [16] 1 0 (by decide)) u86 86),(zp false [23,30,57] [] 0 0 (by decide)),Z386⟩,⟨Z1382,(R (zp true [19,35,59] [] 0 0 (by decide)) u84 84),Z1382,Z1382⟩,⟨Z2197,(zp false [18,39] [46] 0 1 (by decide)),Z2197,Z2197⟩,⟨Z2962,(zp false [9,17,18] [] 0 0 (by decide)),Z2962,Z2962⟩⟩,⟨⟨(R Z614 u80 80),(R (R (zp true [55,61] [32] 0 1 (by decide)) u62 62) u126 126),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨Z1585,(R (R (zp true [22,25,47] [] 0 0 (by decide)) u87 87) u90 90),Z1585,Z1585⟩,⟨bk109.2.1.1.2.2.2,(zp false [3,6,57] [] 0 0 (by decide)),bk109.2.1.1.2.2.2,bk109.2.1.1.2.2.2⟩,⟨(R Z3258 u128 128),(R (R (zp false [15,20,29] [] 0 0 (by decide)) u16 16) u80 80),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.2,(zb 35 0 (by decide)),(zp false [17,27,29] [] 0 0 (by decide)),bk1.1.2.1.1.2.2⟩,⟨Z1003,(R (zp true [11,21,59] [] 0 0 (by decide)) u86 86),Z1003,Z1003⟩,⟨Z1889,(R (R (zp true [28,41,61] [] 0 0 (by decide)) u62 62) u126 126),Z1889,Z1889⟩,⟨bk113.2.1.2.2.1,(R (R (zp false [5,15,54] [] 0 0 (by decide)) u16 16) u80 80),bk113.2.1.2.2.1,bk113.2.1.2.2.1⟩⟩,⟨⟨Z244,(R (zp true [7,25] [16] 1 0 (by decide)) u90 90),(zp false [20,23,39] [] 0 0 (by decide)),Z244⟩,⟨Z1213,(zp true [14,26,62] [] 0 0 (by decide)),Z1213,Z1213⟩,⟨Z2060,(zp false [5,53] [46] 0 1 (by decide)),Z2060,Z2060⟩,⟨Z2815,(R (R (zp false [6,15,27] [] 0 0 (by decide)) u16 16) u80 80),Z2815,Z2815⟩⟩,⟨⟨bk65.2.2.2.2.2.2,(R (zp true [22,47] [32] 0 1 (by decide)) u87 87),(zp false [27,29,51] [] 0 0 (by decide)),bk65.2.2.2.2.2.2⟩,⟨Z1415,(R (zp true [19,59,62] [] 0 0 (by decide)) u84 84),Z1415,Z1415⟩,⟨bk107.1.2.2.2.2.2,(zp false [24,27] [40] 1 0 (by decide)),bk107.1.2.2.2.2.2,bk107.1.2.2.2.2.2⟩,⟨bk43.2.2.2.2.2.1,(zp false [9,20,30] [] 0 0 (by decide)),bk43.2.2.2.2.2.1,bk43.2.2.2.2.2.1⟩⟩,⟨⟨(R u78 Z714 78),(R (zp true [7,19,59] [] 0 0 (by decide)) u84 84),(R u78 Z714 78),(R u78 Z714 78)⟩,⟨Z1614,(R (zp true [22,37,38] [] 0 0 (by decide)) u87 87),Z1614,Z1614⟩,⟨bk109.2.1.2.2.1,(zp false [3,17,24] [] 0 0 (by decide)),bk109.2.1.2.2.1,bk109.2.1.2.2.1⟩,⟨Z3339,(R (R (zp false [15,24,27] [] 0 0 (by decide)) u16 16) u80 80),Z3339,Z3339⟩⟩⟩,⟨⟨⟨Z88,(zb 41 3 (by decide)),(zp false [17,33,51] [] 0 0 (by decide)),Z88⟩,⟨Z1096,(R (R (zp true [11,35,61] [] 0 0 (by decide)) u62 62) u126 126),Z1096,Z1096⟩,⟨Z1964,(zp true [35,47,55] [] 0 0 (by decide)),Z1964,Z1964⟩,⟨Z2651,(zp false [5,18,29] [] 0 0 (by decide)),Z2651,Z2651⟩⟩,⟨⟨Z310,(zp true [11,28] [32] 0 1 (by decide)),(zp false [20,29,53] [] 0 0 (by decide)),Z310⟩,⟨(R Z1304 u90 90),(R (R (zp true [14,61,62] [] 0 0 (by decide)) u62 62) u126 126),(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨Z2082,(R (R (zp false [15,20] [40] 1 0 (by decide)) u16 16) u80 80),Z2082,Z2082⟩,⟨(R u64 Z2849 64),(zp false [6,20,29] [] 0 0 (by decide)),(R u64 Z2849 64),(R u64 Z2849 64)⟩⟩,⟨⟨Z500,(zp true [26,35] [32] 0 1 (by decide)),(zp false [29,39,54] [] 0 0 (by decide)),Z500⟩,⟨(R (R Z1463 u84 84) u90 90),(R (zp true [21,26,47] [] 0 0 (by decide)) u86 86),(R (R Z1463 u84 84) u90 90),(R (R Z1463 u84 84) u90 90)⟩,⟨bk43.2.1.2.1.2.1,(zp false [29,39] [46] 0 1 (by decide)),bk43.2.1.2.1.2.1,bk43.2.1.2.1.2.1⟩,⟨(R u64 Z3065 64),(zp false [9,27,53] [] 0 0 (by decide)),(R u64 Z3065 64),(R u64 Z3065 64)⟩⟩,⟨⟨Z767,(R (zp true [7,22,62] [] 0 0 (by decide)) u87 87),Z767,Z767⟩,⟨Z1731,(R (R (R (zp true [22,59,61] [] 0 0 (by decide)) u62 62) u87 87) u126 126),Z1731,Z1731⟩,⟨(R (R Z2485 u80 80) u128 128),(zp false [3,20,30] [] 0 0 (by decide)),(R (R Z2485 u80 80) u128 128),(R (R Z2485 u80 80) u128 128)⟩,⟨Z3434,(R (R (zp false [15,29,54] [] 0 0 (by decide)) u16 16) u80 80),Z3434,Z3434⟩⟩⟩,⟨⟨⟨Z158,(zb 48 0 (by decide)),(zp false [18,23,30] [] 0 0 (by decide)),Z158⟩,⟨Z1112,(R (R (zp true [11,61,62] [] 0 0 (by decide)) u62 62) u126 126),Z1112,Z1112⟩,⟨Z1989,(R (R (zp true [38,41,61] [] 0 0 (by decide)) u62 62) u126 126),Z1989,Z1989⟩,⟨bk49.2.2.1.1.2.2,(zp false [5,23,51] [] 0 0 (by decide)),bk49.2.2.1.1.2.2,bk49.2.2.1.1.2.2⟩⟩,⟨⟨Z354,(zp true [14,55] [32] 0 1 (by decide)),(zp false [23,24,53] [] 0 0 (by decide)),Z354⟩,⟨Z1321,(R (R (zp true [19,25,47] [] 0 0 (by decide)) u84 84) u90 90),Z1321,Z1321⟩,⟨Z2099,(zp false [17,27] [46] 0 1 (by decide)),Z2099,Z2099⟩,⟨Z2882,(zp false [6,33,39] [] 0 0 (by decide)),Z2882,Z2882⟩⟩,⟨⟨Z559,(zp true [35,47] [32] 0 1 (by decide)),Z559,Z559⟩,⟨Z1503,(R (zp true [21,38,55] [] 0 0 (by decide)) u86 86),Z1503,Z1503⟩,⟨bk107.2.1.1.2.2.2,(zp false [3,5,51] [] 0 0 (by decide)),bk107.2.1.1.2.2.2,bk107.2.1.1.2.2.2⟩,⟨(R Z3104 u128 128),(R (R (zp false [15,17,51] [] 0 0 (by decide)) u16 16) u80 80),(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩,⟨⟨Z907,(zp true [7,37,38] [] 0 0 (by decide)),Z907,Z907⟩,⟨bk43.1.1.2.1.2.2,(R (R (R (zp true [25,37,61] [] 0 0 (by decide)) u62 62) u90 90) u126 126),bk43.1.1.2.1.2.2,bk43.1.1.2.1.2.2⟩,⟨bk113.1.1.2.2.2.1,(zp false [3,29,39] [] 0 0 (by decide)),bk113.1.1.2.2.2.1,bk113.1.1.2.2.2.1⟩,⟨Z3500,(zp false [17,18,29] [] 0 0 (by decide)),Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.1,(zb 27 3 (by decide)),(zp false [17,23,30] [] 0 0 (by decide)),bk65.1.1.2.1.2.1⟩,⟨Z991,(R (zp true [11,19,26] [] 0 0 (by decide)) u84 84),Z991,Z991⟩,⟨Z1873,(R (R (zp true [26,47,61] [] 0 0 (by decide)) u62 62) u126 126),Z1873,Z1873⟩,⟨bk113.1.2.2.2.2.1,(R (R (zp false [5,15,17] [] 0 0 (by decide)) u16 16) u80 80),bk113.1.2.2.2.2.1,bk113.1.2.2.2.2.1⟩⟩,⟨⟨Z194,(zb 59 0 (by decide)),(zp false [18,29,57] [] 0 0 (by decide)),Z194⟩,⟨Z1166,(R (zp true [14,22,28] [] 0 0 (by decide)) u87 87),Z1166,Z1166⟩,⟨Z2048,(zp false [3,27] [46] 0 1 (by decide)),Z2048,Z2048⟩,⟨(R (R Z2782 u86 86) u126 126),(zp false [5,33,57] [] 0 0 (by decide)),(R (R Z2782 u86 86) u126 126),(R (R Z2782 u86 86) u126 126)⟩⟩,⟨⟨Z395,(R (R (R (zp true [21,61] [16] 1 0 (by decide)) u62 62) u86 86) u126 126),(zp false [23,51,57] [] 0 0 (by decide)),Z395⟩,⟨Z1388,(R (R (R (zp true [19,37,61] [] 0 0 (by decide)) u62 62) u84 84) u126 126),Z1388,Z1388⟩,⟨Z2203,(zp false [20,30] [46] 0 1 (by decide)),Z2203,Z2203⟩,⟨Z2986,(zp false [9,17,27] [] 0 0 (by decide)),Z2986,Z2986⟩⟩,⟨⟨bk45.1.1.1.2.2.1,(R (zp true [7,11,22] [] 0 0 (by decide)) u87 87),bk45.1.1.1.2.2.1,bk45.1.1.1.2.2.1⟩,⟨Z1589,(R (zp true [22,26,59] [] 0 0 (by decide)) u87 87),Z1589,Z1589⟩,⟨bk109.1.2.1.2.2.1,(R (R (zp false [3,15,20] [] 0 0 (by decide)) u16 16) u80 80),bk109.1.2.1.2.2.1,bk109.1.2.1.2.2.1⟩,⟨Z3263,(R (R (zp false [15,20,51] [] 0 0 (by decide)) u16 16) u80 80),Z3263,Z3263⟩⟩⟩,⟨⟨⟨bk1.1.2.2.2.1.1,(zb 37 0 (by decide)),(zp false [17,27,53] [] 0 0 (by decide)),bk1.1.2.2.2.1.1⟩,⟨Z1007,(R (R (R (zp true [11,22,61] [] 0 0 (by decide)) u62 62) u87 87) u126 126),Z1007,Z1007⟩,⟨bk109.1.1.2.1.2,(zp true [28,55,62] [] 0 0 (by decide)),bk109.1.1.2.1.2,bk109.1.1.2.1.2⟩,⟨bk113.2.1.1.1.2.2,(zp false [5,17,23] [] 0 0 (by decide)),bk113.2.1.1.1.2.2,bk113.2.1.1.1.2.2⟩⟩,⟨⟨(R Z272 u14 14),(zp true [7,35] [32] 0 1 (by decide)),(zp false [20,24,27] [] 0 0 (by decide)),(R Z272 u14 14)⟩,⟨(R Z1226 u32 32),(zp true [14,28,62] [] 0 0 (by decide)),(R Z1226 u32 32),(R Z1226 u32 32)⟩,⟨Z2064,(zp false [6,29] [40] 1 0 (by decide)),Z2064,Z2064⟩,⟨Z2830,(R (R (zp false [6,15,53] [] 0 0 (by decide)) u16 16) u80 80),Z2830,Z2830⟩⟩,⟨⟨Z455,(R (zp true [22,62] [32] 0 1 (by decide)) u87 87),(zp false [27,33,51] [] 0 0 (by decide)),Z455⟩,⟨Z1422,(R (R (zp true [21,22,62] [] 0 0 (by decide)) u86 86) u87 87),Z1422,Z1422⟩,⟨bk107.1.2.2.1.2.1,(zp false [24,53] [46] 0 1 (by decide)),bk107.1.2.2.1.2.1,bk107.1.2.2.1.2.1⟩,⟨bk107.2.2.2.1.2.2,(zp false [9,23,27] [] 0 0 (by decide)),bk107.2.2.2.1.2.2,bk107.2.2.2.1.2.2⟩⟩,⟨⟨(R (R u78 Z718 78) u80 80),(R (zp true [7,21,26] [] 0 0 (by decide)) u86 86),(R (R u78 Z718 78) u80 80),(R (R u78 Z718 78) u80 80)⟩,⟨(R u96 Z1653 96),(R (zp true [22,37,62] [] 0 0 (by decide)) u87 87),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u45 bk43.2.2.1.1.2.2 45),(zp false [3,17,53] [] 0 0 (by decide)),(R u45 bk43.2.2.1.1.2.2 45),(R u45 bk43.2.2.1.1.2.2 45)⟩,⟨Z3378,(R (R (zp false [15,24,53] [] 0 0 (by decide)) u16 16) u80 80),Z3378,Z3378⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.2,(zb 42 2 (by decide)),(zp false [17,51,57] [] 0 0 (by decide)),bk65.2.1.2.1.2.2⟩,⟨Z1100,(R (R (zp true [11,38,61] [] 0 0 (by decide)) u62 62) u126 126),Z1100,Z1100⟩,⟨Z1972,(R (R (zp true [35,59,61] [] 0 0 (by decide)) u62 62) u126 126),Z1972,Z1972⟩,⟨Z2659,(zp false [5,20,27] [] 0 0 (by decide)),Z2659,Z2659⟩⟩,⟨⟨Z331,(zp true [11,55] [32] 0 1 (by decide)),(zp false [20,30,51] [] 0 0 (by decide)),Z331⟩,⟨Z1309,(R (R (zp true [19,22,28] [] 0 0 (by decide)) u84 84) u87 87),Z1309,Z1309⟩,⟨Z2086,(R (R (zp false [15,24] [40] 1 0 (by decide)) u16 16) u80 80),Z2086,Z2086⟩,⟨(R u64 Z2857 64),(zp false [6,23,30] [] 0 0 (by decide)),(R u64 Z2857 64),(R u64 Z2857 64)⟩⟩,⟨⟨bk43.1.1.1.1.2.2,(R (R (zp true [26,61] [32] 0 1 (by decide)) u62 62) u126 126),(zp false [29,51,57] [] 0 0 (by decide)),bk43.1.1.1.1.2.2⟩,⟨Z1480,(R (zp true [21,28,41] [] 0 0 (by decide)) u86 86),Z1480,Z1480⟩,⟨bk43.2.1.2.2.2.2,(zp false [29,53] [46] 0 1 (by decide)),bk43.2.1.2.2.2.2,bk43.2.1.2.2.2.2⟩,⟨Z3076,(zp false [9,30,57] [] 0 0 (by decide)),Z3076,Z3076⟩⟩,⟨⟨(R Z775 u80 80),(R (zp true [7,25,47] [] 0 0 (by decide)) u90 90),(R Z775 u80 80),(R Z775 u80 80)⟩,⟨Z1756,(R (zp true [25,26,47] [] 0 0 (by decide)) u90 90),Z1756,Z1756⟩,⟨(R u49 Z2505 49),(zp false [3,23,30] [] 0 0 (by decide)),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3460,(R (R (zp false [15,33,51] [] 0 0 (by decide)) u16 16) u80 80),Z3460,Z3460⟩⟩⟩,⟨⟨⟨Z163,(zb 51 1 (by decide)),(zp false [18,24,27] [] 0 0 (by decide)),Z163⟩,⟨Z1149,(R (zp true [14,19,35] [] 0 0 (by decide)) u84 84),Z1149,Z1149⟩,⟨Z1993,(R (R (zp true [38,59,61] [] 0 0 (by decide)) u62 62) u126 126),Z1993,Z1993⟩,⟨bk113.2.2.1.1.2.2,(zp false [5,24,29] [] 0 0 (by decide)),bk113.2.2.1.1.2.2,bk113.2.2.1.1.2.2⟩⟩,⟨⟨Z360,(R (R (zp true [19,22] [16] 1 0 (by decide)) u84 84) u87 87),(zp false [23,27,51] [] 0 0 (by decide)),Z360⟩,⟨Z1325,(R (R (zp true [19,25,62] [] 0 0 (by decide)) u84 84) u90 90),Z1325,Z1325⟩,⟨(R u45 bk43.1.2.1.2.1.1 45),(zp false [17,39] [40] 1 0 (by decide)),(R u45 bk43.1.2.1.2.1.1 45),(R u45 bk43.1.2.1.2.1.1 45)⟩,⟨(R Z2890 u128 128),(R (R (zp false [9,15,17] [] 0 0 (by decide)) u16 16) u80 80),(R Z2890 u128 128),(R Z2890 u128 128)⟩⟩,⟨⟨(R Z587 u16 16),(zp true [35,62] [32] 0 1 (by decide)),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1509,(R (zp true [21,41,55] [] 0 0 (by decide)) u86 86),Z1509,Z1509⟩,⟨bk45.1.2.2.1.2.2,(zp false [3,6,17] [] 0 0 (by decide)),bk45.1.2.2.1.2.2,bk45.1.2.2.1.2.2⟩,⟨bk109.2.2.2.2.2.2,(R (R (zp false [15,18,20] [] 0 0 (by decide)) u16 16) u80 80),bk109.2.2.2.2.2.2,bk109.2.2.2.2.2.2⟩⟩,⟨⟨(R (R Z932 u84 84) u86 86),(zp true [7,38,47] [] 0 0 (by decide)),(R (R Z932 u84 84) u86 86),(R (R Z932 u84 84) u86 86)⟩,⟨bk107.1.1.2.2.1.2,(R (zp true [25,41,59] [] 0 0 (by decide)) u90 90),bk107.1.1.2.2.1.2,bk107.1.1.2.2.1.2⟩,⟨(R u113 Z2521 113),(zp false [3,29,57] [] 0 0 (by decide)),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3519,(zp false [17,18,53] [] 0 0 (by decide)),Z3519,Z3519⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.2.1,(m.conC 11 (by decide)),(zp false [17,23,54] [] 0 0 (by decide)),bk65.1.1.2.2.2.1⟩,⟨Z995,(R (R (R (zp true [11,19,61] [] 0 0 (by decide)) u62 62) u84 84) u126 126),Z995,Z995⟩,⟨Z1880,(zp true [26,59,62] [] 0 0 (by decide)),Z1880,Z1880⟩,⟨bk113.1.2.2.2.2.2,(R (R (zp false [5,15,24] [] 0 0 (by decide)) u16 16) u80 80),bk113.1.2.2.2.2.2,bk113.1.2.2.2.2.2⟩⟩,⟨⟨bk65.2.2.1.1.2.1,(m.conC 7 (by decide)),(zp false [18,39,53] [] 0 0 (by decide)),bk65.2.2.1.1.2.1⟩,⟨Z1173,(R (R (R (zp true [14,22,61] [] 0 0 (by decide)) u62 62) u87 87) u126 126),Z1173,Z1173⟩,⟨Z2052,(zp false [5,17] [40] 1 0 (by decide)),Z2052,Z2052⟩,⟨(R (R Z2786 u86 86) u126 126),(zp false [5,53,54] [] 0 0 (by decide)),(R (R Z2786 u86 86) u126 126),(R (R Z2786 u86 86) u126 126)⟩⟩,⟨⟨Z402,(R (R (zp true [22,25] [32] 0 1 (by decide)) u87 87) u90 90),(zp false [24,27,51] [] 0 0 (by decide)),Z402⟩,⟨Z1397,(R (zp true [19,47,55] [] 0 0 (by decide)) u84 84),Z1397,Z1397⟩,⟨bk43.1.2.2.2.2.1,(zp false [20,54] [46] 0 1 (by decide)),bk43.1.2.2.2.2.1,bk43.1.2.2.2.2.1⟩,⟨(R Z2996 u90 90),(zp false [9,17,53] [] 0 0 (by decide)),(R Z2996 u90 90),(R Z2996 u90 90)⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),(R (zp true [7,14,21] [] 0 0 (by decide)) u86 86),(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨(R u96 Z1599 96),(R (zp true [22,28,37] [] 0 0 (by decide)) u87 87),(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u109 Z2328 109),(R (R (zp false [3,15,33] [] 0 0 (by decide)) u16 16) u80 80),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u64 Z3281 64),(R (R (zp false [15,23,27] [] 0 0 (by decide)) u16 16) u80 80),(R u64 Z3281 64),(R u64 Z3281 64)⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.2,(zb 38 0 (by decide)),(zp false [17,29,39] [] 0 0 (by decide)),bk65.1.2.1.1.2.2⟩,⟨Z1045,(R (zp true [11,25,59] [] 0 0 (by decide)) u90 90),Z1045,Z1045⟩,⟨Z1939,(zp true [35,37,41] [] 0 0 (by decide)),Z1939,Z1939⟩,⟨Z2628,(zp false [5,17,30] [] 0 0 (by decide)),Z2628,Z2628⟩⟩,⟨⟨(R u78 Z284 78),(R (R (zp true [7,61] [32] 0 1 (by decide)) u62 62) u126 126),(zp false [20,24,57] [] 0 0 (by decide)),(R u78 Z284 78)⟩,⟨Z1270,(R (R (zp true [14,37,61] [] 0 0 (by decide)) u62 62) u126 126),Z1270,Z1270⟩,⟨Z2068,(R (R (zp false [9,15] [40] 1 0 (by decide)) u16 16) u80 80),Z2068,Z2068⟩,⟨(R Z2838 u87 87),(zp false [6,17,20] [] 0 0 (by decide)),(R Z2838 u87 87),(R Z2838 u87 87)⟩⟩,⟨⟨(R Z480 u14 14),(R (zp true [25,47] [16] 1 0 (by decide)) u90 90),(zp false [29,30,53] [] 0 0 (by decide)),(R Z480 u14 14)⟩,⟨Z1429,(R (R (zp true [21,25,47] [] 0 0 (by decide)) u86 86) u90 90),Z1429,Z1429⟩,⟨bk107.2.1.1.2.1.1,(zp false [27,51] [46] 0 1 (by decide)),bk107.2.1.1.2.1.1,bk107.2.1.1.2.1.1⟩,⟨bk107.2.2.2.2.2.2,(zp false [9,23,57] [] 0 0 (by decide)),bk107.2.2.2.2.2.2,bk107.2.2.2.2.2.2⟩⟩,⟨⟨(R u78 Z722 78),(R (R (R (zp true [7,21,61] [] 0 0 (by decide)) u62 62) u86 86) u126 126),(R u78 Z722 78),(R u78 Z722 78)⟩,⟨(R (R u96 (R Z1675 u80 80) 96) u128 128),(R (R (R (zp true [22,41,61] [] 0 0 (by decide)) u62 62) u87 87) u126 126),(R (R u96 (R Z1675 u80 80) 96) u128 128),(R (R u96 (R Z1675 u80 80) 96) u128 128)⟩,⟨(R u109 bk107.2.2.1.1.2.2 109),(zp false [3,18,27] [] 0 0 (by decide)),(R u109 bk107.2.2.1.1.2.2 109),(R u109 bk107.2.2.1.1.2.2 109)⟩,⟨Z3399,(R (R (zp false [15,27,33] [] 0 0 (by decide)) u16 16) u80 80),Z3399,Z3399⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.1,(zb 44 2 (by decide)),(zp false [18,20,24] [] 0 0 (by decide)),bk65.2.1.1.2.1.1⟩,⟨Z1104,(zp true [11,47,59] [] 0 0 (by decide)),Z1104,Z1104⟩,⟨Z1979,(zp true [37,38,55] [] 0 0 (by decide)),Z1979,Z1979⟩,⟨Z2671,(zp false [5,20,51] [] 0 0 (by decide)),Z2671,Z2671⟩⟩,⟨⟨Z344,(R (zp true [14,22] [32] 0 1 (by decide)) u87 87),(zp false [20,39,53] [] 0 0 (by decide)),Z344⟩,⟨Z1313,(R (R (zp true [19,22,55] [] 0 0 (by decide)) u84 84) u87 87),Z1313,Z1313⟩,⟨Z2090,(zp false [17,18] [46] 0 1 (by decide)),Z2090,Z2090⟩,⟨Z2867,(zp false [6,27,39] [] 0 0 (by decide)),Z2867,Z2867⟩⟩,⟨⟨bk107.1.1.1.1.1,(zp true [28,41] [32] 0 1 (by decide)),(zp false [33,51,53] [] 0 0 (by decide)),bk107.1.1.1.1.1⟩,⟨Z1493,(R (R (R (zp true [21,28,61] [] 0 0 (by decide)) u62 62) u86 86) u126 126),Z1493,Z1493⟩,⟨bk43.2.2.1.1.1,(zp false [30,54] [46] 0 1 (by decide)),bk43.2.2.1.1.1,bk43.2.2.1.1.1⟩,⟨Z3093,(R (R (zp false [15,17,20] [] 0 0 (by decide)) u16 16) u80 80),Z3093,Z3093⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.2.2 49),(R (R (zp true [7,26,61] [] 0 0 (by decide)) u62 62) u126 126),(R u49 bk1.1.2.2.2.2.2 49),(R u49 bk1.1.2.2.2.2.2 49)⟩,⟨Z1775,(R (R (R (zp true [25,28,61] [] 0 0 (by decide)) u62 62) u90 90) u126 126),Z1775,Z1775⟩,⟨bk113.1.1.1.1.2.2,(zp false [3,24,29] [] 0 0 (by decide)),bk113.1.1.1.1.2.2,bk113.1.1.1.1.2.2⟩,⟨Z3465,(R (R (zp false [15,51,53] [] 0 0 (by decide)) u16 16) u80 80),Z3465,Z3465⟩⟩⟩,⟨⟨⟨Z167,(zb 53 4 (by decide)),(zp false [18,27,29] [] 0 0 (by decide)),Z167⟩,⟨Z1153,(R (R (zp true [14,21,25] [] 0 0 (by decide)) u86 86) u90 90),Z1153,Z1153⟩,⟨Z2006,(R (R (zp true [41,59,61] [] 0 0 (by decide)) u62 62) u126 126),Z2006,Z2006⟩,⟨bk113.2.2.1.2.2.2,(zp false [5,27,51] [] 0 0 (by decide)),bk113.2.2.1.2.2.2,bk113.2.2.1.2.2.2⟩⟩,⟨⟨Z369,(R (zp true [19,26] [32] 0 1 (by decide)) u84 84),(zp false [23,29,33] [] 0 0 (by decide)),Z369⟩,⟨Z1333,(R (zp true [19,26,62] [] 0 0 (by decide)) u84 84),Z1333,Z1333⟩,⟨(R u109 bk107.1.2.1.2.1.1 109),(zp false [17,53] [46] 0 1 (by decide)),(R u109 bk107.1.2.1.2.1.1 109),(R u109 bk107.1.2.1.2.1.1 109)⟩,⟨bk49.2.2.2.1.1,(R (R (zp false [9,15,24] [] 0 0 (by decide)) u16 16) u80 80),bk49.2.2.2.1.1,bk49.2.2.2.1.1⟩⟩,⟨⟨(R Z591 u16 16),(zp true [37,62] [32] 0 1 (by decide)),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1516,(R (R (R (zp true [21,47,61] [] 0 0 (by decide)) u62 62) u86 86) u126 126),Z1516,Z1516⟩,⟨bk45.2.1.1.2.2.2,(zp false [3,6,24] [] 0 0 (by decide)),bk45.2.1.1.2.2.2,bk45.2.1.1.2.2.2⟩,⟨bk109.2.2.1.2.1,(R (R (zp false [15,18,29] [] 0 0 (by decide)) u16 16) u80 80),bk109.2.2.1.2.1,bk109.2.2.1.2.1⟩⟩,⟨⟨Z941,(R (R (zp true [7,41,61] [] 0 0 (by decide)) u62 62) u126 126),Z941,Z941⟩,⟨bk107.1.2.1.1.1,(R (R (R (zp true [25,47,61] [] 0 0 (by decide)) u62 62) u90 90) u126 126),bk107.1.2.1.1.1,bk107.1.2.1.1.1⟩,⟨bk49.1.2.1.2.2.1,(R (R (zp false [5,6,15] [] 0 0 (by decide)) u16 16) u80 80),bk49.1.2.1.2.2.1,bk49.1.2.1.2.2.1⟩,⟨Z3545,(zp false [17,20,24] [] 0 0 (by decide)),Z3545,Z3545⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.2.1.1.1,(zb 33 3 (by decide)),(zp false [17,24,30] [] 0 0 (by decide)),bk65.1.2.1.1.1⟩,⟨Z999,(R (zp true [11,21,28] [] 0 0 (by decide)) u86 86),Z999,Z999⟩,⟨Z1885,(R (R (zp true [28,35,61] [] 0 0 (by decide)) u62 62) u126 126),Z1885,Z1885⟩,⟨bk49.2.1.2.1.2.1,(R (R (zp false [5,15,33] [] 0 0 (by decide)) u16 16) u80 80),bk49.2.1.2.1.2.1,bk49.2.1.2.1.2.1⟩⟩,⟨⟨bk65.2.2.1.2.2.2,(zb 62 3 (by decide)),(zp false [20,23,24] [] 0 0 (by decide)),bk65.2.2.1.2.2.2⟩,⟨Z1205,(R (zp true [14,25,37] [] 0 0 (by decide)) u90 90),Z1205,Z1205⟩,⟨Z2056,(zp false [5,23] [46] 0 1 (by decide)),Z2056,Z2056⟩,⟨Z2797,(R (R (zp false [6,15,18] [] 0 0 (by decide)) u16 16) u80 80),Z2797,Z2797⟩⟩,⟨⟨Z406,(R (zp true [22,28] [32] 0 1 (by decide)) u87 87),(zp false [24,30,57] [] 0 0 (by decide)),Z406⟩,⟨Z1410,(R (zp true [19,55,59] [] 0 0 (by decide)) u84 84),Z1410,Z1410⟩,⟨bk43.1.2.1.2.2.1,(zp false [23,29] [46] 0 1 (by decide)),bk43.1.2.1.2.2.1,bk43.1.2.1.2.2.1⟩,⟨bk43.2.2.2.2.1.1,(zp false [9,20,23] [] 0 0 (by decide)),bk43.2.2.2.2.1.1,bk43.2.2.2.2.1.1⟩⟩,⟨⟨bk109.1.1.1.2.2.1,(R (R (zp true [7,19,22] [] 0 0 (by decide)) u84 84) u87 87),bk109.1.1.1.2.2.1,bk109.1.1.1.2.2.1⟩,⟨(R u96 Z1605 96),(R (R (R (zp true [22,28,61] [] 0 0 (by decide)) u62 62) u87 87) u126 126),(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨bk45.2.1.2.2.1,(R (R (zp false [3,15,57] [] 0 0 (by decide)) u16 16) u80 80),bk45.2.1.2.2.1,bk45.2.1.2.2.1⟩,⟨Z3322,(R (R (zp false [15,23,51] [] 0 0 (by decide)) u16 16) u80 80),Z3322,Z3322⟩⟩⟩,⟨⟨⟨bk65.1.2.2.1.1,(zb 38 5 (by decide)),(zp false [17,29,57] [] 0 0 (by decide)),bk65.1.2.2.1.1⟩,⟨(R (R Z1090 u86 86) u87 87),(zp true [11,28,35] [] 0 0 (by decide)),(R (R Z1090 u86 86) u87 87),(R (R Z1090 u86 86) u87 87)⟩,⟨Z1956,(zp true [35,38,47] [] 0 0 (by decide)),Z1956,Z1956⟩,⟨Z2647,(zp false [5,17,54] [] 0 0 (by decide)),Z2647,Z2647⟩⟩,⟨⟨(R Z296 u86 86),(R (zp true [11,21] [32] 0 1 (by decide)) u86 86),(zp false [20,29,30] [] 0 0 (by decide)),(R Z296 u86 86)⟩,⟨Z1292,(R (R (zp true [14,47,61] [] 0 0 (by decide)) u62 62) u126 126),Z1292,Z1292⟩,⟨Z2077,(R (R (zp false [15,17] [40] 0 0 (by decide)) u16 16) u80 80),Z2077,Z2077⟩,⟨(R u64 Z2842 64),(zp false [6,17,53] [] 0 0 (by decide)),(R u64 Z2842 64),(R u64 Z2842 64)⟩⟩,⟨⟨(R u78 Z486 78),(R (R (R (zp true [25,61] [16] 1 0 (by decide)) u62 62) u90 90) u126 126),(zp false [29,33,53] [] 0 0 (by decide)),(R u78 Z486 78)⟩,⟨(R u96 Z1445 96),(R (zp true [21,26,35] [] 0 0 (by decide)) u86 86),(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨bk107.2.1.1.2.1.2,(zp false [29,30] [40] 1 0 (by decide)),bk107.2.1.1.2.1.2,bk107.2.1.1.2.1.2⟩,⟨Z3052,(zp false [9,24,53] [] 0 0 (by decide)),Z3052,Z3052⟩⟩,⟨⟨(R Z747 u16 16),(R (zp true [7,22,37] [] 0 0 (by decide)) u87 87),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u49 bk1.2.1.2.2.1.2 49),(R (zp true [22,47,62] [] 0 0 (by decide)) u87 87),(R u49 bk1.2.1.2.2.1.2 49),(R u49 bk1.2.1.2.2.1.2 49)⟩,⟨(R Z2457 u16 16),(zp false [3,18,53] [] 0 0 (by decide)),(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3418,(R (R (zp false [15,29,33] [] 0 0 (by decide)) u16 16) u80 80),Z3418,Z3418⟩⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.2,(zb 47 2 (by decide)),(zp false [18,20,57] [] 0 0 (by decide)),bk65.2.1.1.1.2.2⟩,⟨Z1108,(R (R (zp true [11,55,61] [] 0 0 (by decide)) u62 62) u126 126),Z1108,Z1108⟩,⟨Z1984,(R (R (zp true [37,55,61] [] 0 0 (by decide)) u62 62) u126 126),Z1984,Z1984⟩,⟨(R Z2678 u84 84),(zp false [5,23,24] [] 0 0 (by decide)),(R Z2678 u84 84),(R Z2678 u84 84)⟩⟩,⟨⟨(R Z350 u87 87),(zp true [14,28] [32] 0 1 (by decide)),(zp false [20,53,57] [] 0 0 (by decide)),(R Z350 u87 87)⟩,⟨Z1317,(R (R (zp true [19,25,35] [] 0 0 (by decide)) u84 84) u90 90),Z1317,Z1317⟩,⟨Z2094,(zp false [17,23] [46] 0 1 (by decide)),Z2094,Z2094⟩,⟨Z2873,(zp false [6,29,39] [] 0 0 (by decide)),Z2873,Z2873⟩⟩,⟨⟨bk107.1.1.2.1.2.1,(R (R (zp true [28,61] [32] 0 1 (by decide)) u62 62) u126 126),bk107.1.1.2.1.2.1,bk107.1.1.2.1.2.1⟩,⟨Z1498,(R (R (R (zp true [21,35,61] [] 0 0 (by decide)) u62 62) u86 86) u126 126),Z1498,Z1498⟩,⟨bk107.2.1.2.1.1,(zp false [3,5,20] [] 0 0 (by decide)),bk107.2.1.2.1.1,bk107.2.1.2.1.1⟩,⟨(R Z3100 u128 128),(R (R (zp false [15,17,29] [] 0 0 (by decide)) u16 16) u80 80),(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨(R u113 bk65.1.2.2.2.2.2 113),(zp true [7,35,41] [] 0 0 (by decide)),(R u113 bk65.1.2.2.2.2.2 113),(R u113 bk65.1.2.2.2.2.2 113)⟩,⟨Z1780,(R (zp true [25,35,59] [] 0 0 (by decide)) u90 90),Z1780,Z1780⟩,⟨bk113.1.1.2.1.2.1,(zp false [3,27,53] [] 0 0 (by decide)),bk113.1.1.2.1.2.1,bk113.1.1.2.1.2.1⟩,⟨Z3493,(zp false [17,18,20] [] 0 0 (by decide)),Z3493,Z3493⟩⟩⟩,⟨⟨⟨Z178,(m.conC 3 (by decide)),(zp false [18,27,53] [] 0 0 (by decide)),Z178⟩,⟨Z1158,(R (zp true [14,21,38] [] 0 0 (by decide)) u86 86),Z1158,Z1158⟩,⟨Z2021,(R (R (zp true [47,59,61] [] 0 0 (by decide)) u62 62) u126 126),Z2021,Z2021⟩,⟨Z2731,(zp false [5,29,33] [] 0 0 (by decide)),Z2731,Z2731⟩⟩,⟨⟨(R Z379 u16 16),(R (zp true [19,47] [32] 0 1 (by decide)) u84 84),(zp false [23,29,54] [] 0 0 (by decide)),(R Z379 u16 16)⟩,⟨Z1365,(R (zp true [19,35,37] [] 0 0 (by decide)) u84 84),Z1365,Z1365⟩,⟨Z2176,(zp false [18,27] [46] 0 1 (by decide)),Z2176,Z2176⟩,⟨bk113.2.2.2.2.1.2,(R (R (zp false [9,15,33] [] 0 0 (by decide)) u16 16) u80 80),bk113.2.2.2.2.1.2,bk113.2.2.2.2.1.2⟩⟩,⟨⟨Z607,(R (R (zp true [41,61] [32] 0 1 (by decide)) u62 62) u126 126),Z607,Z607⟩,⟨(R u96 (R u78 Z1548 78) 96),(R (R (R (zp true [21,59,61] [] 0 0 (by decide)) u62 62) u86 86) u126 126),(R u96 (R u78 Z1548 78) 96),(R u96 (R u78 Z1548 78) 96)⟩,⟨bk109.1.2.2.2.1,(zp false [3,6,33] [] 0 0 (by decide)),bk109.1.2.2.2.1,bk109.1.2.2.2.1⟩,⟨Z3229,(R (R (zp false [15,18,54] [] 0 0 (by decide)) u16 16) u80 80),Z3229,Z3229⟩⟩,⟨⟨Z962,(R (R (zp true [7,59,61] [] 0 0 (by decide)) u62 62) u126 126),Z962,Z962⟩,⟨Z1850,(R (R (R (zp true [25,59,61] [] 0 0 (by decide)) u62 62) u90 90) u126 126),Z1850,Z1850⟩,⟨bk49.1.2.2.1.2.1,(zp false [5,6,29] [] 0 0 (by decide)),bk49.1.2.2.1.2.1,bk49.1.2.2.1.2.1⟩,⟨Z3570,(zp false [17,20,39] [] 0 0 (by decide)),Z3570,Z3570⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (splice4 (n:=217) (p:=part0) (a:=tab0) (depth:=6) (init4 good) check0) part1 check1)
