import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1_H1_R1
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
private def s40205 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1153058410315284712) (lf 7010609516003201613862) (lf 57349)) (node (lf 8412526037914533249156) (lf 13086605328) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 15503843527) (lf 918833291573428276) (lf 15503843527) (lf 15503843527)) (node (lf 7852597349) (lf 8560036922513145774088) (lf 7852597349) (lf 7852597349))) (node (node (lf 79791760605864921497911300) (lf 70927023841401) (lf 9002866889763781591090) (lf 79791760605864921497911300)) (node (lf 12684992653) (lf 92362064068624) (lf 12684992653) (lf 12684992653)) (node (lf 130305886871749) (lf 139651399532616) (lf 130305886871749) (lf 130305886871749)) (node (lf 136905372803241) (lf 8560090967907697573900) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 1140973581) (lf 3227943) (lf 8707800059272789360708) (lf 1140973581)) (node (lf 103915996995733) (lf 1134990677302951960) (lf 103915996995733) (lf 103915996995733)) (node (lf 1080978823360118984) (lf 950367283447365652) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 69826438094895) (lf 8707800029585975410702) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 972861642219094152) (lf 3359067) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 33539064504349) (lf 16107044892) (lf 33539064504349) (lf 33539064504349)) (node (lf 1007709) (lf 1071960072789844028) (lf 1007709) (lf 1007709)) (node (lf 68727597867093) (lf 8560036937906308562980) (lf 68727597867093) (lf 68727597867093)))) (node (node (node (lf 1204363) (lf 1144052860663513322) (lf 7674647268860702900266) (lf 1204363)) (node (lf 819747502366670982) (lf 112161730093132) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 114912455614661) (lf 17046683694) (lf 114912455614661) (lf 114912455614661)) (node (lf 16443547845) (lf 1098953083654176776) (lf 16443547845) (lf 16443547845))) (node (node (lf 1006739467) (lf 141304291885296) (lf 1071960072789655608) (lf 1006739467)) (node (lf 11142328842320922066958) (lf 819754091852234768) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 1695823) (lf 138555109113976) (lf 1695823) (lf 1695823)) (node (lf 15906726091) (lf 8781496932788888633356) (lf 15906726091) (lf 15906726091))) (node (node (lf 10403094675) (lf 3375413) (lf 10403094675) (lf 10403094675)) (node (lf 34638441930791) (lf 131951596797976) (lf 34638441930791) (lf 34638441930791)) (node (lf 134704738771141) (lf 1153044111160246308) (lf 134704738771141) (lf 134704738771141)) (node (lf 1144046262788341966) (lf 7674593213570546450452) (lf 1144046262788341966) (lf 1144046262788341966))) (node (node (lf 33537050976269) (lf 3211625) (lf 33537050976269) (lf 33537050976269)) (node (lf 34638576148527) (lf 11544018974) (lf 34638576148527) (lf 34638576148527)) (node (lf 2056395) (lf 1062977069569114216) (lf 2056395) (lf 2056395)) (node (lf 139104933028021) (lf 7231925407792333471780) (lf 139104933028021) (lf 139104933028021)))) (node (node (node (lf 4630814725) (lf 141304224653501) (lf 8781496949281563050026) (lf 4630814725)) (node (lf 10920940896786378440712) (lf 918844280247222307) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 8560262142083443769540) (lf 12214288438) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 16040911015) (lf 9445615746041636225032) (lf 16040911015) (lf 16040911015))) (node (node (lf 15944059559947) (lf 3178761) (lf 1153051255569743928) (lf 15944059559947)) (node (lf 133602945179827) (lf 927851479636181008) (lf 133602945179827) (lf 133602945179827)) (node (lf 8191291231262545068174) (lf 950352988990685192) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 13429788191944845590604) (lf 6567779558648170446862) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 117108257235091) (lf 3244349) (lf 117108257235091) (lf 117108257235091)) (node (lf 1107989974220161174) (lf 900812289282998300) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 12618104419557378146326) (lf 1098994318964588586) (lf 12618104419557378146326) (lf 12618104419557378146326)) (node (lf 13577380161132188991568) (lf 855765297222058004) (lf 13577380161132188991568) (lf 13577380161132188991568))) (node (node (lf 253981) (lf 3441009) (lf 253981) (lf 253981)) (node (lf 17047216286) (lf 11274666024) (lf 17047216286) (lf 17047216286)) (node (lf 16980353229) (lf 8707493781512778776584) (lf 16980353229) (lf 16980353229)) (node (lf 8523800631) (lf 7674692301558441803812) (lf 8523800631) (lf 8523800631)))) (node (node (node (lf 10134560903) (lf 14093884496544902529086) (lf 855781789896474674) (lf 10134560903)) (node (lf 10994736881380318601250) (lf 229392) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 15772246155) (lf 13690830906) (lf 15772246155) (lf 15772246155)) (node (lf 108807751488355205487820840) (lf 6936615359831718608908) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 1171471) (lf 3178773) (lf 9002947960054632546364) (lf 1171471)) (node (lf 29140480991253) (lf 1134990677302804504) (lf 29140480991253) (lf 29140480991253)) (node (lf 62127843418185) (lf 950362884863918092) (lf 62127843418185) (lf 62127843418185)) (node (lf 130307497500845) (lf 7674647253467540111374) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 10671562903) (lf 3457357) (lf 10671562903) (lf 10671562903)) (node (lf 94300641405253634983526424) (lf 12080021532) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 729173) (lf 122608297689144) (lf 729173) (lf 729173)) (node (lf 17248952529) (lf 9002947938064399990804) (lf 17248952529) (lf 17248952529))) (node (node (lf 10773348927599102173218) (lf 3539321) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 125907840344261) (lf 138549740404776) (lf 125907840344261) (lf 125907840344261)) (node (lf 1925349) (lf 7674512142180183867400) (lf 1925349) (lf 1925349)) (node (lf 66528305946681) (lf 9003056033251550101540) (lf 66528305946681) (lf 66528305946681))))) (node (node (node (node (lf 155655) (lf 1153058410180968664) (lf 8707709970787567370278) (lf 155655)) (node (lf 30239321546759) (lf 1597456) (lf 30239321546759) (lf 30239321546759)) (node (lf 1646665) (lf 136350985551930) (lf 1646665) (lf 1646665)) (node (lf 7315693637) (lf 7231889363602151653384) (lf 7315693637) (lf 7315693637))) (node (node (lf 92919001325703) (lf 8658083961) (lf 9445669812326908952626) (lf 92919001325703)) (node (lf 130303739076749) (lf 954855485616750608) (lf 130303739076749) (lf 130303739076749)) (node (lf 114912724033677) (lf 138552156323916) (lf 114912724033677) (lf 114912724033677)) (node (lf 8855486620552901755048) (lf 855760899175546892) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 5435957263) (lf 3457321) (lf 9445804930211334963268) (lf 5435957263)) (node (lf 134702322573461) (lf 9150395792063801491480) (lf 134702322573461) (lf 134702322573461)) (node (lf 1728595) (lf 950352990869733412) (lf 1728595) (lf 1728595)) (node (lf 110621361574202983892762670) (lf 9445777878926756741134) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 118757524668552) (lf 3318163) (lf 118757524668552) (lf 118757524668552)) (node (lf 1423171021246464028) (lf 918844280247222300) (lf 1423171021246464028) (lf 1423171021246464028)) (node (lf 12765696388744587329562) (lf 1153037515701092412) (lf 12765696388744587329562) (lf 12765696388744587329562)) (node (lf 68727329169461) (lf 765702100364902436) (lf 68727329169461) (lf 68727329169461)))) (node (node (node (lf 1597587) (lf 70926889492541) (lf 846770192461004842) (lf 1597587)) (node (lf 1035927981061849222) (lf 13087719478) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 114912455614601) (lf 7527091336166825705524) (lf 114912455614601) (lf 114912455614601)) (node (lf 1892455) (lf 7674692286165279014920) (lf 1892455) (lf 1892455))) (node (node (lf 5033517067) (lf 3187075) (lf 1044939574134423608) (lf 5033517067)) (node (lf 16107536552) (lf 918834384642424848) (lf 16107536552) (lf 16107536552)) (node (lf 12322920481182758551566) (lf 8855355999663247949896) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 16040943787) (lf 9445615748240659480588) (lf 16040943787) (lf 16040943787))) (node (node (lf 7748434236364146507923) (lf 3359031) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 93696104730989123407855654) (lf 9371864807339775852568) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 134704470204565) (lf 936839987528859686) (lf 134704470204565) (lf 134704470204565)) (node (lf 70926084202605) (lf 7674611227969055965204) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 4228112399) (lf 3342697) (lf 4228112399) (lf 4228112399)) (node (lf 69823216705583) (lf 10603675678) (lf 69823216705583) (lf 69823216705583)) (node (lf 1810525) (lf 1099008065611399276) (lf 1810525) (lf 1810525)) (node (lf 139104664461525) (lf 8781451909986754379812) (lf 139104664461525) (lf 139104664461525)))) (node (node (node (lf 13221568645) (lf 139104664395965) (lf 7674728333653995716650) (lf 13221568645)) (node (lf 11342766217) (lf 810731499300257808) (lf 11342766217) (lf 11342766217)) (node (lf 8560262142083443769480) (lf 112162400469046) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 1908841) (lf 9002947931467330224136) (lf 1908841) (lf 1908841))) (node (node (lf 81000833945388945089052676) (lf 3326217) (lf 8560145037491505184828) (lf 81000833945388945089052676)) (node (lf 1089971177462849698) (lf 1080977167783411728) (lf 1089971177462849698) (lf 1089971177462849698)) (node (lf 1712209) (lf 950367282642059272) (lf 1712209) (lf 1712209)) (node (lf 132507057873069) (lf 9445471634152094990350) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 810731505810817156) (lf 3547567) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 31339772813353) (lf 1134999473395925020) (lf 31339772813353) (lf 31339772813353)) (node (lf 2023641) (lf 950362887414054962) (lf 2023641) (lf 2023641)) (node (lf 141303419363561) (lf 1098959680723943444) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 237585) (lf 3178869) (lf 237585) (lf 237585)) (node (lf 581699) (lf 1116985074618056744) (lf 581699) (lf 581699)) (node (lf 1056849) (lf 6124958618387998687240) (lf 1056849) (lf 1056849)) (node (lf 16712130743) (lf 9002857874867945439268) (lf 16712130743) (lf 16712130743)))) (node (node (node (lf 11208351879) (lf 141304358953151) (lf 1071954575231483954) (lf 11208351879)) (node (lf 94569476931722) (lf 136347495137296) (lf 94569476931722) (lf 94569476931722)) (node (lf 44535388921869) (lf 16912449594) (lf 44535388921869) (lf 44535388921869)) (node (lf 108807751488355205353373736) (lf 9445372553860781031436) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 43433863667727) (lf 3293467) (lf 9003056046445689634876) (lf 43433863667727)) (node (lf 33538930286613) (lf 756688303369289752) (lf 33538930286613) (lf 33538930286613)) (node (lf 62127843418129) (lf 1062965519932293132) (lf 62127843418129) (lf 62127843418129)) (node (lf 8855504637150434525356) (lf 1098956382189060110) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 12282159251) (lf 3457359) (lf 12282159251) (lf 12282159251)) (node (lf 67624193466427) (lf 900819985864507420) (lf 67624193466427) (lf 67624193466427)) (node (lf 991321) (lf 129756532932664) (lf 991321) (lf 991321)) (node (lf 7852679219) (lf 9445777882225291624468) (lf 7852679219) (lf 7852679219))) (node (node (lf 99517413531813) (lf 3391869) (lf 99517413531813) (lf 99517413531813)) (node (lf 125908377247941) (lf 9150503887250951602216) (lf 125908377247941) (lf 125908377247941)) (node (lf 1925351) (lf 6272631650169745866760) (lf 1925351) (lf 1925351)) (node (lf 113643749955258445950812216) (lf 9445804912619148918820) (lf 113643749955258445950812216) (lf 113643749955258445950812216))))) (node (node (node (node (lf 1138821) (lf 8523833403) (lf 8560172046994641551398) (lf 1138821)) (node (lf 88859811120685952419553314) (lf 13086605340) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 44535120437257) (lf 12214255662) (lf 44535120437257) (lf 44535120437257)) (node (lf 6778560549) (lf 6936777487219280986120) (lf 6778560549) (lf 6778560549))) (node (node (lf 110512261243017) (lf 8658067569) (lf 9003074055346641010738) (lf 110512261243017)) (node (lf 61026049810471) (lf 1144006672784883728) (lf 61026049810471) (lf 61026049810471)) (node (lf 121509793800333) (lf 139651802185806) (lf 121509793800333) (lf 121509793800333)) (node (lf 1925227) (lf 1062926485121597452) (lf 1925227) (lf 1925227))) (node (node (lf 5435957257) (lf 3309867) (lf 9445795929609149972560) (lf 5435957257)) (node (lf 134702322458773) (lf 9297978751853001097240) (lf 134702322458773) (lf 134702322458773)) (node (lf 1990867) (lf 122606552809508) (lf 1990867) (lf 1990867)) (node (lf 132507192058063) (lf 738671706507608084) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 3959676955) (lf 3473761) (lf 3959676955) (lf 3959676955)) (node (lf 139100905971885) (lf 1080976068271767580) (lf 139100905971885) (lf 139100905971885)) (node (lf 2056413) (lf 1153044112905076798) (lf 2056413) (lf 2056413)) (node (lf 112434676557187076642734132) (lf 8560054952304818077732) (lf 112434676557187076642734132) (lf 112434676557187076642734132)))) (node (node (node (lf 1409359877) (lf 114852675792889672121417788) (lf 1071950177184972842) (lf 1409359877)) (node (lf 57727112241189) (lf 16107462768) (lf 57727112241189) (lf 57727112241189)) (node (lf 114912455598217) (lf 131953475846196) (lf 114912455598217) (lf 114912455598217)) (node (lf 7986798631) (lf 9002857859474782650376) (lf 7986798631) (lf 7986798631))) (node (node (lf 13624254603) (lf 3252619) (lf 1044949469739221048) (lf 13624254603)) (node (lf 16107536552) (lf 13690830864) (lf 16107536552) (lf 16107536552)) (node (lf 114912858300559) (lf 9150666036628746534988) (lf 114912858300559) (lf 114912858300559)) (node (lf 1941613) (lf 9003056020057410568204) (lf 1941613) (lf 1941613))) (node (node (lf 46732801155093) (lf 3211577) (lf 46732801155093) (lf 46732801155093)) (node (lf 105015642841239) (lf 86864505847836) (lf 105015642841239) (lf 105015642841239)) (node (lf 9002984002601856041108) (lf 116009885696042) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 70926084202577) (lf 9445498659048394145812) (lf 70926084202577) (lf 70926084202577))) (node (node (lf 105014031999119) (lf 3309933) (lf 105014031999119) (lf 105014031999119)) (node (lf 69823216672799) (lf 116558836432926) (lf 69823216672799) (lf 69823216672799)) (node (lf 761885) (lf 5239505895649074839560) (lf 761885) (lf 761885)) (node (lf 9298276040563618513076) (lf 855774093315080228) (lf 9298276040563618513076) (lf 9298276040563618513076)))) (node (node (node (lf 11074183301) (lf 9445872513899808129212) (lf 8707800044979138199594) (lf 11074183301)) (node (lf 15637749925) (lf 1116976278524854288) (lf 15637749925) (lf 15637749925)) (node (lf 7181279307) (lf 136351656640566) (lf 7181279307) (lf 7181279307)) (node (lf 62129454227529) (lf 9003074032256896827400) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 112711552835723) (lf 3260685) (lf 7674728343549600366652) (lf 112711552835723)) (node (lf 1482805) (lf 1135043453861691408) (lf 1482805) (lf 1482805)) (node (lf 44535523155985) (lf 1062965519663857672) (lf 44535523155985) (lf 44535523155985)) (node (lf 139104396091621) (lf 8560036925811680657422) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 954862087049461892) (lf 3260741) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 66524279136297) (lf 138550008840220) (lf 66524279136297) (lf 66524279136297)) (node (lf 1728663) (lf 1044951123972915250) (lf 1728663) (lf 1728663)) (node (lf 17248952559) (lf 8707709960891962720276) (lf 17248952559) (lf 17248952559))) (node (node (lf 352291) (lf 3309941) (lf 352291) (lf 352291)) (node (lf 1663171) (lf 819747495050919976) (lf 1663171) (lf 1663171)) (node (lf 942181) (lf 7674485120582419595272) (lf 942181) (lf 942181)) (node (lf 17114783927) (lf 7674728330355460833316) (lf 17114783927) (lf 17114783927)))) (node (node (node (lf 7305658333200028598407) (lf 140204578824383) (lf 7674692309255023198258) (lf 7305658333200028598407)) (node (lf 128654337392778) (lf 810734797835190288) (lf 128654337392778) (lf 128654337392778)) (node (lf 44535388872717) (lf 1135023662652096570) (lf 44535388872717) (lf 44535388872717)) (node (lf 136904835915945) (lf 9002749775282748817420) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 81605370723245044522893318) (lf 3178789) (lf 9445795918614033694780) (lf 81605370723245044522893318)) (node (lf 64325255864341) (lf 7600815246673852039192) (lf 64325255864341) (lf 64325255864341)) (node (lf 7583965201) (lf 950362884998135822) (lf 7583965201) (lf 7583965201)) (node (lf 1957999) (lf 7674692289463813898254) (lf 1957999) (lf 1957999))) (node (node (lf 6715326495144419672198) (lf 3391829) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 33539064422427) (lf 475164) (lf 33539064422427) (lf 33539064422427)) (node (lf 8120901657) (lf 140752454680632) (lf 8120901657) (lf 8120901657)) (node (lf 16846348531) (lf 9445804903823055896596) (lf 16846348531) (lf 16846348531))) (node (node (lf 125906229469349) (lf 3359103) (lf 125906229469349) (lf 125906229469349)) (node (lf 8412634141899923931268) (lf 9372026945722454507560) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1990891) (lf 7674584199774221926408) (lf 1990891) (lf 1990891)) (node (lf 141303956300021) (lf 6936777503711955402790) (lf 141303956300021) (lf 141303956300021))))) (node (node (node (node (lf 1138823) (lf 16980599027) (lf 9445777892120896274470) (lf 1138823)) (node (lf 100616656707719) (lf 10940039198) (lf 100616656707719) (lf 100616656707719)) (node (lf 99135754527527676485877828) (lf 13825065006) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 15638241445) (lf 9002812823478508863496) (lf 15638241445) (lf 15638241445))) (node (node (lf 7379454317793297612932) (lf 141304358969585) (lf 882808885621522488) (lf 7379454317793297612932)) (node (lf 34637770711055) (lf 109955994992656) (lf 34637770711055) (lf 34637770711055)) (node (lf 8707800064226900869260) (lf 139652204838996) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 7315742763) (lf 7231970430594467725324) (lf 7315742763) (lf 7315742763))) (node (node (lf 1812127763) (lf 3506479) (lf 9003083092232709718120) (lf 1812127763)) (node (lf 1098981675319459988) (lf 1134990677303050264) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 64327135043605) (lf 950373881590972452) (lf 64327135043605) (lf 64327135043605)) (node (lf 9372026984762366017742) (lf 9002749779680795328532) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 86871821664394) (lf 3162467) (lf 86871821664394) (lf 86871821664394)) (node (lf 16912982188) (lf 756691601904173086) (lf 16912982188) (lf 16912982188)) (node (lf 1826971) (lf 1098994320709419076) (lf 1826971) (lf 1826971)) (node (lf 139104664576213) (lf 9445498667844487168036) (lf 139104664576213) (lf 139104664576213)))) (node (node (node (lf 2483134469) (lf 139105067245757) (lf 7231970447087142141994) (lf 2483134469)) (node (lf 31338833158153) (lf 16644595832) (lf 31338833158153) (lf 31338833158153)) (node (lf 128107668971721) (lf 9150485879449511854132) (lf 128107668971721) (lf 128107668971721)) (node (lf 15638257863) (lf 8560145008904202862600) (lf 15638257863) (lf 15638257863))) (node (node (lf 11476885643) (lf 3350935) (lf 1153035862406725688) (lf 11476885643)) (node (lf 92484965266054652776169490) (lf 16643981328) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 113813078204559) (lf 9372081032898448162936) (lf 113813078204559) (lf 113813078204559)) (node (lf 110016824881924623630630988) (lf 6124985643284297842702) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 83418980840614172431630340) (lf 3440955) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 105015642742935) (lf 927828389891653660) (lf 105015642742935) (lf 105015642742935)) (node (lf 729111) (lf 950373881993625642) (lf 729111) (lf 729111)) (node (lf 70926084153425) (lf 7674647256766074994708) (lf 70926084153425) (lf 70926084153425))) (node (node (lf 999903581552427150) (lf 3285391) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 140200551833759) (lf 139648580960286) (lf 140200551833759) (lf 140200551833759)) (node (lf 8389369933) (lf 630578718380752904) (lf 8389369933) (lf 8389369933)) (node (lf 9298276040562678857908) (lf 1071946878650089508) (lf 9298276040562678857908) (lf 9298276040562678857908)))) (node (node (node (lf 1006706695) (lf 14093889002893577470062) (lf 8781713122063677227050) (lf 1006706695)) (node (lf 1400875) (lf 11542954000) (lf 1400875) (lf 1400875)) (node (lf 15772262603) (lf 9298059833138968330294) (lf 15772262603) (lf 15772262603)) (node (lf 66528037642281) (lf 6051171644292049518604) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 918828891447050372) (lf 3293455) (lf 9445615774628938547260) (lf 918828891447050372)) (node (lf 64325255864371) (lf 83566776254488) (lf 64325255864371) (lf 64325255864371)) (node (lf 7583965263) (lf 950350790235832332) (lf 7583965263) (lf 7583965263)) (node (lf 139104396091565) (lf 7674611224670521081870) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 3691175955) (lf 3424585) (lf 3691175955) (lf 3691175955)) (node (lf 66524279119897) (lf 131948911902748) (lf 66524279119897) (lf 66524279119897)) (node (lf 2023623) (lf 1153037515030003762) (lf 2023623) (lf 2023623)) (node (lf 17248952557) (lf 9445615752638705991700) (lf 17248952557) (lf 17248952557))) (node (node (lf 1400995) (lf 3424633) (lf 1400995) (lf 1400995)) (node (lf 97926681079912863791333380) (lf 109962437656616) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 942187) (lf 9445372551661757775880) (lf 942187) (lf 942187)) (node (lf 66528440393785) (lf 8781587017975575740452) (lf 66528440393785) (lf 66528440393785)))) (node (node (node (lf 40134926016521) (lf 9445881521099197104318) (lf 9002857882564526833714) (lf 40134926016521)) (node (lf 15906218155) (lf 1080950779503951888) (lf 15906218155) (lf 15906218155)) (node (lf 59928551661581) (lf 116561655005256) (lf 59928551661581) (lf 59928551661581)) (node (lf 136904835899593) (lf 6936741460621285212172) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 113259295359110) (lf 3309861) (lf 8560172060188781084734) (lf 113259295359110)) (node (lf 64324987297813) (lf 94568201011224) (lf 64324987297813) (lf 64324987297813)) (node (lf 132505178595529) (lf 950352989795991572) (lf 132505178595529) (lf 132505178595529)) (node (lf 69826572574767) (lf 9445579720543152078862) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 3825410057) (lf 3539285) (lf 3825410057) (lf 3825410057)) (node (lf 94905178124558541550665770) (lf 13422362652) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 16711885001) (lf 950373883201585212) (lf 16711885001) (lf 16711885001)) (node (lf 2007157) (lf 747687701855387684) (lf 2007157) (lf 2007157))) (node (node (lf 125906229436549) (lf 3473791) (lf 125906229436549) (lf 125906229436549)) (node (lf 5302198343) (lf 11543199790) (lf 5302198343) (lf 5302198343)) (node (lf 1990819) (lf 9445471630853560107016) (lf 1990819) (lf 1990819)) (node (lf 141303956283609) (lf 936839987327336486) (lf 141303956283609) (lf 141303956283609)))))) (node (node (node (node (node (lf 90117) (lf 1153058410315284696) (lf 7231970444888118886438) (lf 90117)) (node (lf 8412526040113556504708) (lf 286736) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 13893165191) (lf 100067101327414) (lf 13893165191) (lf 13893165191)) (node (lf 7047258181) (lf 8707610875103090622472) (lf 7047258181) (lf 7047258181))) (node (node (lf 79791760605869319544422404) (lf 70927023841393) (lf 9445588747533616136242) (lf 79791760605869319544422404)) (node (lf 15906349229) (lf 11274616848) (lf 15906349229) (lf 15906349229)) (node (lf 130305886871693) (lf 113263388508236) (lf 130305886871693) (lf 130305886871693)) (node (lf 136904835670185) (lf 9002812825677532119052) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 44531361898509) (lf 3260711) (lf 9445669822222513602628) (lf 44531361898509)) (node (lf 134702859460787) (lf 98966247473176) (lf 134702859460787) (lf 134702859460787)) (node (lf 131955422773452) (lf 1044951121959649300) (lf 131955422773452) (lf 131955422773452)) (node (lf 110621361578709332567834702) (lf 8781587005880947834894) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 118757524684948) (lf 3391835) (lf 118757524684948) (lf 118757524684948)) (node (lf 68723570860085) (lf 16643981340) (lf 68723570860085) (lf 68723570860085)) (node (lf 761883) (lf 1071972722408276028) (lf 761883) (lf 761883)) (node (lf 68727597867061) (lf 8781397866791225835556) (lf 68727597867061) (lf 68727597867061)))) (node (node (node (lf 1335435) (lf 2072701) (lf 8560090984400371990570) (lf 1335435)) (node (lf 1035927981128999074) (lf 1335342) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 128106595147973) (lf 1117024657037197358) (lf 128106595147973) (lf 128106595147973)) (node (lf 16443547813) (lf 1152996279987929096) (lf 16443547813) (lf 16443547813))) (node (node (lf 1812045835) (lf 141304291852528) (lf 1098981670956531768) (lf 1812045835)) (node (lf 11142328850567594819598) (lf 12080021520) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 61028331806735) (lf 139654620758136) (lf 61028331806735) (lf 61028331806735)) (node (lf 15906726059) (lf 9445579719443640451084) (lf 15906726059) (lf 15906726059))) (node (node (lf 12013707411) (lf 3391797) (lf 12013707411) (lf 12013707411)) (node (lf 31339772698647) (lf 136349643374616) (lf 31339772698647) (lf 31339772698647)) (node (lf 119311307415701) (lf 950352991003951142) (lf 119311307415701) (lf 119311307415701)) (node (lf 1144045712696983758) (lf 8781397857995132813332) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 51131384569869) (lf 3228009) (lf 51131384569869) (lf 51131384569869)) (node (lf 34638576148511) (lf 10603577374) (lf 34638576148511) (lf 34638576148511)) (node (lf 1663131) (lf 1062977070374420584) (lf 1663131) (lf 1663131)) (node (lf 136905641205973) (lf 7674647265562168016932) (lf 136905641205973) (lf 136905641205973)))) (node (node (node (lf 9463472261) (lf 141304224522429) (lf 9445579735936314867754) (lf 9463472261)) (node (lf 11342766245) (lf 83564762955792) (lf 11342766245) (lf 11342766245)) (node (lf 7969930299079227113608) (lf 918834384642457654) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 16577781927) (lf 8560226073697495678984) (lf 16577781927) (lf 16577781927))) (node (node (lf 42333143965709) (lf 3211529) (lf 1153052355081388088) (lf 42333143965709)) (node (lf 133602810945683) (lf 1080973869248479248) (lf 133602810945683) (lf 133602810945683)) (node (lf 8781650092566125297806) (lf 950357387037261832) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 13429788193594314358860) (lf 6936714440123032567822) (lf 13429788193594314358860) (lf 13429788193594314358860))) (node (node (lf 99516071190661) (lf 3162431) (lf 99516071190661) (lf 99516071190661)) (node (lf 1107986125593821334) (lf 918826688060915740) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1777875) (lf 1153037514493132842) (lf 1777875) (lf 1777875)) (node (lf 132507192107241) (lf 882786895388934164) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 253977) (lf 3457393) (lf 253977) (lf 253977)) (node (lf 139650796011678) (lf 900812289283047464) (lf 139650796011678) (lf 139650796011678)) (node (lf 1827023) (lf 8781280757807751200776) (lf 1827023) (lf 1827023)) (node (lf 16712130803) (lf 8560136017098110894116) (lf 16712130803) (lf 16712130803)))) (node (node (node (lf 11208302727) (lf 141304358985967) (lf 936846584397103154) (lf 11208302727)) (node (lf 10994736874783047434250) (lf 112155286536208) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 8634004080183119200394) (lf 13825065018) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 108807456308923179341512744) (lf 8559928838321111941132) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 25840603766799) (lf 3195157) (lf 9445669817824467091516) (lf 25840603766799)) (node (lf 64324987412517) (lf 86871619387416) (lf 64324987412517) (lf 64324987412517)) (node (lf 44535388905489) (lf 950367282910494732) (lf 44535388905489) (lf 44535388905489)) (node (lf 139104127393965) (lf 9002812826777043746830) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 10268893319) (lf 3359055) (lf 10268893319) (lf 10268893319)) (node (lf 11511308765289616048152) (lf 918833285130780700) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 5973385289) (lf 116011630624824) (lf 5973385289) (lf 5973385289)) (node (lf 9445818464107210014928) (lf 9445669795834234535956) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 10773348921001831055364) (lf 3187075) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 112713432342661) (lf 139649252048936) (lf 112713432342661) (lf 112713432342661)) (node (lf 1990885) (lf 8559955857719852957704) (lf 1990885) (lf 1990885)) (node (lf 70926621024313) (lf 9445777891021384646692) (lf 70926621024313) (lf 70926621024313))))) (node (node (node (node (lf 155659) (lf 2056315) (lf 8781496947082539794470) (lf 155659)) (node (lf 30239724199943) (lf 13087473688) (lf 30239724199943) (lf 30239724199943)) (node (lf 57729259987013) (lf 16644407416) (lf 57729259987013) (lf 57729259987013)) (node (lf 7315693605) (lf 7674611221371986198536) (lf 7315693605) (lf 7315693605))) (node (node (lf 110511187370119) (lf 8658083953) (lf 8781695112063214223410) (lf 110511187370119)) (node (lf 8707709974640019669132) (lf 1080956277062172688) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 121510062301325) (lf 139651667968076) (lf 121510062301325) (lf 121510062301325)) (node (lf 9150634525732254580904) (lf 882782497342423052) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 1140957193) (lf 3162411) (lf 9003056057440805912656) (lf 1140957193)) (node (lf 103915996881045) (lf 100065759117336) (lf 103915996881045) (lf 103915996881045)) (node (lf 696403) (lf 950357388916310052) (lf 696403) (lf 696403)) (node (lf 140203907735787) (lf 8781713106670514438158) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 2080612379) (lf 3375457) (lf 2080612379) (lf 2080612379)) (node (lf 1423205656064114740) (lf 1135017065582231580) (lf 1423205656064114740) (lf 1423205656064114740)) (node (lf 1827037) (lf 1153044112770859068) (lf 1827037) (lf 1827037)) (node (lf 112434676557187077582389300) (lf 6936741473815424745508) (lf 112434676557187077582389300) (lf 112434676557187077582389300)))) (node (node (node (lf 7158066364012550996100) (lf 68727329366077) (lf 855777391849963562) (lf 7158066364012550996100)) (node (lf 1384489) (lf 1335354) (lf 1384489) (lf 1384489)) (node (lf 128106595147913) (lf 12080070708) (lf 128106595147913) (lf 128106595147913)) (node (lf 7449944167) (lf 8560136001704948105224) (lf 7449944167) (lf 7449944167))) (node (node (lf 9597722763) (lf 3195139) (lf 1062953972912341048) (lf 9597722763)) (node (lf 16107536552) (lf 1080963973643681808) (lf 16107536552) (lf 16107536552)) (node (lf 12322920481182758518798) (lf 9150503904843137646664) (lf 12322920481182758518798) (lf 12322920481182758518798)) (node (lf 16846250155) (lf 8560226075896518934540) (lf 16846250155) (lf 16846250155))) (node (node (lf 1220629) (lf 3408183) (lf 1220629) (lf 1220629)) (node (lf 93696104730989123407855638) (lf 9298113859841822457880) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 9003002018649834406084) (lf 1062965521677123622) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 62129856946257) (lf 8560054943508725055508) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 87421577519247) (lf 3178861) (lf 87421577519247) (lf 87421577519247)) (node (lf 69823216705567) (lf 109961766567966) (lf 69823216705567) (lf 69823216705567)) (node (lf 761941) (lf 1153051261139943532) (lf 761941) (lf 761941)) (node (lf 139104664461493) (lf 9002812838871671652388) (lf 139104664461493) (lf 139104664461493)))) (node (node (node (lf 10000375941) (lf 9445872513900345131228) (lf 8560172049193664806954) (lf 10000375941)) (node (lf 15637749927) (lf 83566776221712) (lf 15637749927) (lf 15637749927)) (node (lf 8560262142083443753096) (lf 113261912113206) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 66528037642343) (lf 9445669789237164769288) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 9887797105876965343236) (lf 3178765) (lf 8707718990081450033212) (lf 9887797105876965343236)) (node (lf 8929043885775664726162) (lf 1117024657037197328) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 44535523156041) (lf 936823494854443016) (lf 44535523156041) (lf 44535523156041)) (node (lf 139104127639757) (lf 747675607227482126) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 954846693886673028) (lf 3178821) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 31339772813337) (lf 1409052) (lf 31339772813337) (lf 31339772813337)) (node (lf 1777815) (lf 950363986925699122) (lf 1777815) (lf 1777815)) (node (lf 132507192074449) (lf 1153002877057695764) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 204817) (lf 3195253) (lf 204817) (lf 204817)) (node (lf 614467) (lf 1134999473395974184) (lf 614467) (lf 614467)) (node (lf 1585337443753328720) (lf 6272532570977943535624) (lf 1585337443753328720) (lf 1585337443753328720)) (node (lf 17114783987) (lf 9445579732637779984420) (lf 17114783987) (lf 17114783987)))) (node (node (node (lf 13355835527) (lf 141304358887615) (lf 1098976173398360114) (lf 13355835527)) (node (lf 128654404575394) (lf 138546786828304) (lf 128654404575394) (lf 128654404575394)) (node (lf 42336231399437) (lf 17046683706) (lf 42336231399437) (lf 42336231399437)) (node (lf 136905372803303) (lf 9445399575458545303564) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 81604190059559036492267526) (lf 3391773) (lf 9445777904215524180028) (lf 81604190059559036492267526)) (node (lf 64325524332597) (lf 6641584554839210524696) (lf 64325524332597) (lf 64325524332597)) (node (lf 7583965257) (lf 1098994316951322636) (lf 7583965257) (lf 7583965257)) (node (lf 9298240007368015970476) (lf 1152999578522812430) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 10671546503) (lf 3490127) (lf 10671546503) (lf 10671546503)) (node (lf 33539064487979) (lf 954863182198259740) (lf 33539064487979) (lf 33539064487979)) (node (lf 729113) (lf 134154579509304) (lf 729113) (lf 729113)) (node (lf 16577896691) (lf 8781713109969049321492) (lf 16577896691) (lf 16577896691))) (node (node (lf 95119098552453) (lf 3416479) (lf 95119098552453) (lf 95119098552453)) (node (lf 117111747289221) (lf 8855364989270316662824) (lf 117111747289221) (lf 117111747289221)) (node (lf 1990887) (lf 6567779555349635563528) (lf 1990887) (lf 1990887)) (node (lf 113643491687329514818043960) (lf 9445831934216913190948) (lf 113643491687329514818043960) (lf 113643491687329514818043960))))) (node (node (node (node (lf 1204357) (lf 8255332411) (lf 8560226090190170095654) (lf 1204357)) (node (lf 88859811084653856798556166) (lf 100060054863900) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 57730333745221) (lf 475182) (lf 57730333745221) (lf 57730333745221)) (node (lf 15906709733) (lf 7010564463514253410312) (lf 15906709733) (lf 15906709733))) (node (node (lf 756688309476966532) (lf 8658034801) (lf 9445795913116475555890) (lf 756688309476966532)) (node (lf 34637770743823) (lf 1409040) (lf 34637770743823) (lf 34637770743823)) (node (lf 130305886822541) (lf 131955623329876) (lf 130305886822541) (lf 130305886822541)) (node (lf 7449976939) (lf 1098955282677432332) (lf 7449976939) (lf 7449976939))) (node (node (lf 10035389073414974177288) (lf 3326251) (lf 9445804936808404729936) (lf 10035389073414974177288)) (node (lf 846776247694688404) (lf 900803493190123544) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 1728659) (lf 950362886474530852) (lf 1728659) (lf 1728659)) (node (lf 140203907735759) (lf 6936714443421567451156) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 85231410240267290920763402) (lf 3490145) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 12685050028) (lf 1117004865827602460) (lf 12685050028) (lf 12685050028)) (node (lf 1810587) (lf 950373883738456132) (lf 1810587) (lf 1810587)) (node (lf 139104933028083) (lf 8707628904894762926116) (lf 139104933028083) (lf 139104933028083)))) (node (node (node (lf 2483101701) (lf 141304224768245) (lf 1098971775351849002) (lf 2483101701)) (node (lf 31338833174537) (lf 16107044931) (lf 31338833174537) (lf 31338833174537)) (node (lf 128107668906181) (lf 136351522422836) (lf 128107668906181) (lf 128107668906181)) (node (lf 6912794663) (lf 9445579717244617195528) (lf 6912794663) (lf 6912794663))) (node (node (lf 10403045515) (lf 3285391) (lf 1062963868517138488) (lf 10403045515)) (node (lf 1466419) (lf 13825064976) (lf 1466419) (lf 1466419)) (node (lf 131405666967751) (lf 9298276037806919712880) (lf 131405666967751) (lf 131405666967751)) (node (lf 68727060930667) (lf 9445777877827245113356) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 46731190509573) (lf 3277113) (lf 46731190509573) (lf 46731190509573)) (node (lf 135802505322675) (lf 810734797835190300) (lf 135802505322675) (lf 135802505322675)) (node (lf 9003002017000365523092) (lf 950362886877184042) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 70926084186217) (lf 801722101290909716) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 999886538786652302) (lf 3342701) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 69823216607263) (lf 131951999451166) (lf 69823216607263) (lf 69823216607263)) (node (lf 6241820749) (lf 6051162634893771505672) (lf 6241820749) (lf 6241820749)) (node (lf 9298276040563618382004) (lf 936838887815708708) (lf 9298276040563618382004) (lf 9298276040563618382004)))) (node (node (node (lf 13221666949) (lf 9335178535360133824700) (lf 8781587021274110623786) (lf 13221666949)) (node (lf 128104447385737) (lf 1134990677302771728) (lf 128104447385737) (lf 128104447385737)) (node (lf 5167996939) (lf 138550679928886) (lf 5167996939) (lf 5167996939)) (node (lf 66527500738633) (lf 9445795890026731372552) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 112711552835717) (lf 3293453) (lf 8560172059089269456956) (lf 112711552835717)) (node (lf 33538930286643) (lf 756688302966538264) (lf 33538930286643) (lf 33538930286643)) (node (lf 5436465225) (lf 1098994316682887176) (lf 5436465225) (lf 5436465225)) (node (lf 132507057823949) (lf 8707610878401625505806) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 954862087250813060) (lf 3293509) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 66524279136281) (lf 376860) (lf 66524279136281) (lf 66524279136281)) (node (lf 1827015) (lf 1062965522482430002) (lf 1827015) (lf 1827015)) (node (lf 16175194321) (lf 9002857866071852417044) (lf 16175194321) (lf 16175194321))) (node (node (lf 417827) (lf 3252619) (lf 417827) (lf 417827)) (node (lf 1613893) (lf 100066832859176) (lf 1613893) (lf 1613893)) (node (lf 827459) (lf 8559928836122088685576) (lf 827459) (lf 827459)) (node (lf 16577781943) (lf 8781532974780047196196) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 1122313) (lf 140204310388927) (lf 8560136024794692288562) (lf 1122313)) (node (lf 11611234469) (lf 819741997224149008) (lf 11611234469) (lf 11611234469)) (node (lf 59928820162573) (lf 1135043453861691450) (lf 59928820162573) (lf 59928820162573)) (node (lf 128108608430249) (lf 9445471633052583362572) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 113810124955787) (lf 3195173) (lf 9445804925813288452156) (lf 113810124955787)) (node (lf 33538661720085) (lf 7822176175558769311768) (lf 33538661720085) (lf 33538661720085)) (node (lf 101553901283135817486237712) (lf 1004417075643023374) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 62129856929871) (lf 8560136005003482988558) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 1253401) (lf 3424597) (lf 1253401) (lf 1253401)) (node (lf 67624059232299) (lf 112155286781980) (lf 67624059232299) (lf 67624059232299)) (node (lf 14564368585) (lf 950363987596787772) (lf 14564368585) (lf 14564368585)) (node (lf 16577880243) (lf 9445831925420820168724) (lf 16577880243) (lf 16577880243))) (node (node (lf 99517413499013) (lf 3383707) (lf 99517413499013) (lf 99517413499013)) (node (lf 8412670170696942895236) (lf 9298275998224501112872) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1925315) (lf 8560027915313891016712) (lf 1925315) (lf 1925315)) (node (lf 136905775554793) (lf 9002812839971183280166) (lf 136905775554793) (lf 136905775554793))))) (node (node (node (node (lf 1204359) (lf 16980599019) (lf 9445795906519405789222) (lf 1204359)) (node (lf 127005875314855) (lf 13087522846) (lf 127005875314855) (lf 127005875314855)) (node (lf 99135164195684672269221896) (lf 16107044910) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 16443613413) (lf 846751500763332616) (lf 16443613413) (lf 16443613413))) (node (node (lf 900812294652502150) (lf 141304224751857) (lf 936852081955274808) (lf 900812294652502150)) (node (lf 61027123585063) (lf 131948911902736) (lf 61027123585063) (lf 61027123585063)) (node (lf 8707854109071898132620) (lf 136355548954736) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 7449960491) (lf 7674692288364302270476) (lf 7449960491) (lf 7449960491))) (node (node (lf 3422740499) (lf 3162419) (lf 9445831971600308535400) (lf 3422740499)) (node (lf 1499191) (lf 109961363914776) (lf 1499191) (lf 1499191)) (node (lf 102762974726248130400632900) (lf 1004417077119418404) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 1144046262788374758) (lf 9445471637450629873684) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 1946329101) (lf 3309923) (lf 1946329101) (lf 1946329101)) (node (lf 138551150149804) (lf 92369580261406) (lf 138551150149804) (lf 138551150149804)) (node (lf 1728715) (lf 1153037516237963332) (lf 1728715) (lf 1728715)) (node (lf 139104664576181) (lf 801730897383931940) (lf 139104664576181) (lf 139104664576181)))) (node (node (node (lf 4630618117) (lf 141304224719085) (lf 7674692304856976687146) (lf 4630618117)) (node (lf 57728185999397) (lf 16912769148) (lf 57728185999397) (lf 57728185999397)) (node (lf 119311039013001) (lf 9150503893848021368884) (lf 119311039013001) (lf 119311039013001)) (node (lf 15638257831) (lf 9445588724443871952904) (lf 15638257831) (lf 15638257831))) (node (node (lf 13624500363) (lf 3449251) (lf 1099005860212703288) (lf 13624500363)) (node (lf 92487031319406406334308386) (lf 16912449552) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 131405532717199) (lf 950336496316022792) (lf 131405532717199) (lf 131405532717199)) (node (lf 13429788193594314408036) (lf 7674512145478718750734) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 83418980840616371454885892) (lf 3506491) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 135802505322663) (lf 94569274605596) (lf 135802505322663) (lf 135802505322663)) (node (lf 974919) (lf 1044951123436044330) (lf 974919) (lf 974919)) (node (lf 111225898279995991999184976) (lf 9002812830075578630164) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 8191210140077751713934) (lf 3342703) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 12819284126) (lf 94569274654760) (lf 12819284126) (lf 12819284126)) (node (lf 8389369885) (lf 6936606350433440595976) (lf 8389369885) (lf 8389369885)) (node (lf 2023543) (lf 1098968476816965668) (lf 2023543) (lf 2023543)))) (node (node (node (lf 2617319431) (lf 14093889002893577470014) (lf 9445795908718429044778) (lf 2617319431)) (node (lf 32438747488267) (lf 3087237136) (lf 32438747488267) (lf 32438747488267)) (node (lf 13758980235) (lf 9298077847537477845046) (lf 13758980235) (lf 13758980235)) (node (lf 62129453998121) (lf 6124958620587021942796) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 112161729912970) (lf 3375377) (lf 8560226102284798001212) (lf 112161729912970)) (node (lf 33538661834789) (lf 10200776728) (lf 33538661834789) (lf 33538661834789)) (node (lf 5436465169) (lf 950352989259120652) (lf 5436465169) (lf 5436465169)) (node (lf 132507057627309) (lf 8560054940210190172174) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 3691241495) (lf 3457353) (lf 3691241495) (lf 3691241495)) (node (lf 11511025036863824265240) (lf 136347495284764) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 1630359) (lf 1153044112099770418) (lf 1630359) (lf 1630359)) (node (lf 16175177937) (lf 8560226080294565445652) (lf 16175177937) (lf 16175177937))) (node (node (lf 1466531) (lf 3449251) (lf 1466531) (lf 1466531)) (node (lf 97926681115941660810297348) (lf 113260972589096) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 942147) (lf 6124985639985762959368) (lf 942147) (lf 942147)) (node (lf 70926621122665) (lf 9002947946860493013028) (lf 70926621122665) (lf 70926621122665)))) (node (node (node (lf 40134926082057) (lf 9445881518900173848766) (lf 9445579740334361378866) (lf 40134926082057)) (node (lf 12684992677) (lf 1116979577059786768) (lf 12684992677) (lf 12684992677)) (node (lf 100344827939109294114947140) (lf 131954818023496) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 136904835899561) (lf 7674611223571009454092) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 113260302033034) (lf 3326245) (lf 8560226103384309628990) (lf 113260302033034)) (node (lf 93089501971846011145191444) (lf 1080958478770372632) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 132505178579145) (lf 950357387842568212) (lf 132505178579145) (lf 132505178579145)) (node (lf 62129856700463) (lf 9445588727742406836238) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 84122774184073) (lf 3359063) (lf 84122774184073) (lf 84122774184073)) (node (lf 94905178124558541550665754) (lf 13690830876) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 14564270233) (lf 1044951124644003900) (lf 14564270233) (lf 14564270233)) (node (lf 68727597867123) (lf 6936723459416915230756) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 6641602578041397330052) (lf 3506559) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 13893181639) (lf 1409070) (lf 13893181639) (lf 13893181639)) (node (lf 8929278100447367282850) (lf 747672308692598792) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 136905641238745) (lf 1044926379994841126) (lf 136905641238745) (lf 136905641238745)))))) (node (node (node (node (node (lf 155653) (lf 1121531563521933528) (lf 7674692302657953431590) (lf 155653)) (node (lf 1368103) (lf 1335312) (lf 1368103) (lf 1368103)) (node (lf 15503777927) (lf 918834391085056054) (lf 15503777927) (lf 15503777927)) (node (lf 7047258149) (lf 9445480638052814864392) (lf 7047258149) (lf 7047258149))) (node (node (lf 79791760605869320014209030) (lf 8658083965) (lf 9002893911361545863218) (lf 79791760605869320014209030)) (node (lf 15906218125) (lf 900812289282998288) (lf 15906218125) (lf 15906218125)) (node (lf 121510062301381) (lf 131955086458956) (lf 121510062301381) (lf 121510062301381)) (node (lf 9150666052579048063176) (lf 9445534683447366664204) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 1140973577) (lf 3309863) (lf 9445777908613570691140) (lf 1140973577)) (node (lf 99517816152213) (lf 7379508360984463310872) (lf 99517816152213) (lf 99517816152213)) (node (lf 131955422773448) (lf 1062965520469164052) (lf 131955422773448) (lf 131955422773448)) (node (lf 110621361578709332567834670) (lf 8707908115977032499214) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 972861642219094152) (lf 3440987) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 68723570860061) (lf 16912449564) (lf 68723570860061) (lf 68723570860061)) (node (lf 1007691) (lf 1098994320172548156) (lf 1007691) (lf 1007691)) (node (lf 66528306044981) (lf 9445480653445977653284) (lf 66528306044981) (lf 66528306044981)))) (node (node (node (lf 1597579) (lf 70926889558125) (lf 9002812842170206535722) (lf 1597579)) (node (lf 1035920284480454790) (lf 548910) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 110514274869385) (lf 1144046255204073518) (lf 110514274869385) (lf 110514274869385)) (node (lf 15369543845) (lf 7010609499510527197192) (lf 15369543845) (lf 15369543845))) (node (node (lf 2885787659) (lf 141304157634800) (lf 1153024867290284088) (lf 2885787659)) (node (lf 16174653609) (lf 12214255632) (lf 16174653609) (lf 16174653609)) (node (lf 12322920481182758551622) (lf 139654889193596) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 16846282987) (lf 9445588726642895208460) (lf 16846282987) (lf 16846282987))) (node (node (lf 12013723795) (lf 3506485) (lf 12013723795) (lf 12013723795)) (node (lf 65424767508519) (lf 138548666662936) (lf 65424767508519) (lf 65424767508519)) (node (lf 134704738771093) (lf 950362886608748582) (lf 134704738771093) (lf 134704738771093)) (node (lf 1974385) (lf 9445480644649884631060) (lf 1974385) (lf 1974385))) (node (node (lf 85837127663780156267462668) (lf 3260777) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 69823216705591) (lf 98966650126366) (lf 69823216705591) (lf 69823216705591)) (node (lf 2056347) (lf 1099005866588143720) (lf 2056347) (lf 2056347)) (node (lf 136905641205941) (lf 8560090981101837107236) (lf 136905641205941) (lf 136905641205941)))) (node (node (node (lf 10000343173) (lf 139104664527069) (lf 8560145027595900534826) (lf 10000343173)) (node (lf 92919941079177) (lf 756688302966505488) (lf 92919941079177) (lf 92919941079177)) (node (lf 8560226109437932765320) (lf 1135007169977466934) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 15503777959) (lf 8707800026287440527368) (lf 15503777959) (lf 15503777959))) (node (node (lf 42333143932933) (lf 3227913) (lf 1153055653616320568) (lf 42333143932933)) (node (lf 133602945163411) (lf 927853678659469328) (lf 133602945163411) (lf 133602945163411)) (node (lf 8781650092566125265038) (lf 950362884595482632) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 139104396091627) (lf 8560027918612425900046) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 117108257235077) (lf 3211583) (lf 117108257235077) (lf 117108257235077)) (node (lf 1107989974220062870) (lf 1080956277062172700) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 1827033) (lf 116010422566962) (lf 1827033) (lf 1827033)) (node (lf 132507192107217) (lf 936830091722686484) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 253969) (lf 3482023) (lf 253969) (lf 253969)) (node (lf 139650796011678) (lf 927833887449923624) (lf 139650796011678) (lf 139650796011678)) (node (lf 2089183) (lf 9445363544462503018504) (lf 2089183) (lf 2089183)) (node (lf 17114800375) (lf 8707709969688055742500) (lf 17114800375) (lf 17114800375)))) (node (node (node (lf 13355786375) (lf 141304358985919) (lf 1044932977064607794) (lf 13355786375)) (node (lf 10994736881380117200906) (lf 113254932381712) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 1679437) (lf 14227767354) (lf 1679437) (lf 1679437)) (node (lf 108807751456828358694338600) (lf 8707502790911056789516) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 43432789811215) (lf 3277077) (lf 8707908141265799938108) (lf 43432789811215)) (node (lf 64324987412501) (lf 9150296712871999160344) (lf 64324987412501) (lf 64324987412501)) (node (lf 7583965261) (lf 950373879980359692) (lf 7583965261) (lf 7583965261)) (node (lf 9298240007368016167116) (lf 846754799298215950) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 12282175639) (lf 3408207) (lf 12282175639) (lf 12282175639)) (node (lf 34638710399027) (lf 1116991671687872540) (lf 34638710399027) (lf 34638710399027)) (node (lf 8120901717) (lf 116012436029496) (lf 8120901717) (lf 8120901717)) (node (lf 1990771) (lf 8781695095570539806740) (lf 1990771) (lf 1990771))) (node (node (lf 88255274414891845003001860) (lf 3219847) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 125908377215173) (lf 9150485872852442087464) (lf 125908377215173) (lf 125908377215173)) (node (lf 1876163) (lf 8781316786604770230280) (lf 1876163) (lf 1876163)) (node (lf 113643749955258445950943320) (lf 8781713118765142343716) (lf 113643749955258445950943320) (lf 113643749955258445950943320))))) (node (node (node (node (lf 77978150488493595035746308) (lf 8523849851) (lf 9445579733737291612198) (lf 77978150488493595035746308)) (node (lf 56628540203047) (lf 1134996726496591896) (lf 56628540203047) (lf 56628540203047)) (node (lf 57729259986953) (lf 1117004869317623884) (lf 57729259986953) (lf 57729259986953)) (node (lf 7852564549) (lf 8560054936911655288840) (lf 7852564549) (lf 7852564549))) (node (node (lf 92919001325701) (lf 70926889590897) (lf 9003056040948131495986) (lf 92919001325701)) (node (lf 34637770743847) (lf 1116985074618007568) (lf 34637770743847) (lf 34637770743847)) (node (lf 130306155323533) (lf 131955220676686) (lf 130306155323533) (lf 130306155323533)) (node (lf 9150666052579047833768) (lf 936825693676175372) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 44531361882121) (lf 3195179) (lf 9445777915210640457808) (lf 44531361882121)) (node (lf 134702859460773) (lf 7379517368183718068248) (lf 134702859460773) (lf 134702859460773)) (node (lf 1745107) (lf 1004400584444756004) (lf 1745107) (lf 1745107)) (node (lf 132507192090831) (lf 9445795893325266255886) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 1946378259) (lf 3408225) (lf 1946378259) (lf 1946378259)) (node (lf 11658900734477227950108) (lf 927853678659469340) (lf 11658900734477227950108) (lf 11658900734477227950108)) (node (lf 1810643) (lf 1099000917376532542) (lf 1810643) (lf 1810643)) (node (lf 112434528969722038816768052) (lf 7231889378995314442276) (lf 112434528969722038816768052) (lf 112434528969722038816768052)))) (node (node (node (lf 1089541) (lf 114852675792889672658419804) (lf 936842186350592042) (lf 1089541)) (node (lf 31338833174565) (lf 13423370312) (lf 31338833174565) (lf 31338833174565)) (node (lf 119311039013061) (lf 113261777895476) (lf 119311039013061) (lf 119311039013061)) (node (lf 7047274535) (lf 8707709954294892953608) (lf 7047274535) (lf 7047274535))) (node (node (lf 10403029131) (lf 3219847) (lf 1098982770468175928) (lf 10403029131)) (node (lf 1966252) (lf 475152) (lf 1966252) (lf 1966252)) (node (lf 114912858300615) (lf 8855365006862502707272) (lf 114912858300615) (lf 114912858300615)) (node (lf 15772246187) (lf 8781587004781436207116) (lf 15772246187) (lf 15772246187))) (node (node (lf 46731190509587) (lf 3424567) (lf 46731190509587) (lf 46731190509587)) (node (lf 93696104730989123407757334) (lf 9298275989428408090648) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 8117540287063797563540) (lf 1098994318696153126) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 70926084202601) (lf 8707628896098669903892) (lf 70926084202601) (lf 70926084202601))) (node (node (lf 105014032031895) (lf 3195245) (lf 105014032031895) (lf 105014032031895)) (node (lf 34638307647519) (lf 112160789856286) (lf 34638307647519) (lf 34638307647519)) (node (lf 761933) (lf 1153055659186454644) (lf 761933) (lf 761933)) (node (lf 139104664330421) (lf 9445534696641506197540) (lf 139104664330421) (lf 139104664330421)))) (node (node (node (lf 11074117765) (lf 9445872513900345131196) (lf 9445615764733333897258) (lf 11074117765)) (node (lf 128104447402121) (lf 10200743952) (lf 128104447402121) (lf 128104447402121)) (node (lf 1663051) (lf 116560447045686) (lf 1663051) (lf 1663051)) (node (lf 66527500754985) (lf 9003056017858387312648) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 9887797112474035109892) (lf 3195149) (lf 8781505966376422457404) (lf 9887797112474035109892)) (node (lf 1089970077883973778) (lf 1135039055815114768) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 5436465229) (lf 950373879711924232) (lf 5436465229) (lf 5436465229)) (node (lf 139104127639725) (lf 6936723447322287325198) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 954862087250813074) (lf 3195205) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 66524279136309) (lf 112161729380380) (lf 66524279136309) (lf 66524279136309)) (node (lf 1728711) (lf 950367285460631602) (lf 1728711) (lf 1728711)) (node (lf 16175194345) (lf 7674692292762348781588) (lf 16175194345) (lf 16175194345))) (node (node (lf 303139) (lf 3228021) (lf 303139) (lf 303139)) (node (lf 1614019) (lf 1144006672784932904) (lf 1614019) (lf 1614019)) (node (lf 843877) (lf 6936615357632695353352) (lf 843877) (lf 843877)) (node (lf 16577880247) (lf 7674701308757696561188) (lf 16577880247) (lf 16577880247)))) (node (node (node (lf 11208417415) (lf 140204578889967) (lf 1153019369732112434) (lf 11208417415)) (node (lf 1053936882281627786) (lf 139646432673808) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 59928551710733) (lf 1135017065582231610) (lf 59928551710733) (lf 59928551710733)) (node (lf 132506789404873) (lf 6567779557548658819084) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 81605370651179753903570950) (lf 3490077) (lf 8781713131959281877052) (lf 81605370651179753903570950)) (node (lf 31339638464533) (lf 756688304174596120) (lf 31339638464533) (lf 31339638464533)) (node (lf 5436416017) (lf 1153037512479866892) (lf 5436416017) (lf 5436416017)) (node (lf 9298226494919463764140) (lf 7010609502809062080526) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 12282224791) (lf 3211601) (lf 12282224791) (lf 12282224791)) (node (lf 33539064487963) (lf 1080963973643681820) (lf 33539064487963) (lf 33539064487963)) (node (lf 8120901705) (lf 134155384815672) (lf 8120901705) (lf 8120901705)) (node (lf 16846332147) (lf 9003074038853966594068) (lf 16846332147) (lf 16846332147))) (node (node (lf 125905692598437) (lf 3441021) (lf 125905692598437) (lf 125905692598437)) (node (lf 8412670172896167502018) (lf 9371873823335123632168) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1892547) (lf 738665109437841416) (lf 1892547) (lf 1892547)) (node (lf 113643749955258445145505848) (lf 6936741474914936373286) (lf 113643749955258445145505848) (lf 113643749955258445145505848))))) (node (node (node (node (lf 1335429) (lf 8255266875) (lf 8707800042780114944038) (lf 1335429)) (node (lf 88859811120682653817520134) (lf 1335324) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 57729259970569) (lf 13422362670) (lf 57729259970569) (lf 57729259970569)) (node (lf 16443580645) (lf 7674647250169005228040) (lf 16443580645) (lf 16443580645))) (node (node (lf 900803497552822404) (lf 141304359002361) (lf 9003083062545895768114) (lf 900803497552822404)) (node (lf 61027123585067) (lf 138550008840208) (lf 61027123585067) (lf 61027123585067)) (node (lf 8707854109071898132676) (lf 136353669906516) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 8255283307) (lf 1152998479011184652) (lf 8255283307) (lf 8255283307))) (node (node (lf 1204243) (lf 3359023) (lf 9445831958406169002064) (lf 1204243)) (node (lf 1098981675319574692) (lf 918817891968040984) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 1744981) (lf 950363985986175012) (lf 1744981) (lf 1744981)) (node (lf 140203773485263) (lf 7674584206371291693076) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 10671579283) (lf 3514795) (lf 10671579283) (lf 10671579283)) (node (lf 138551150149804) (lf 1135019264605519900) (lf 138551150149804) (lf 138551150149804)) (node (lf 1827019) (lf 1044951125180874820) (lf 1827019) (lf 1827019)) (node (lf 136905641320661) (lf 8781415881189735350308) (lf 136905641320661) (lf 136905641320661)))) (node (node (node (lf 4630585349) (lf 141304224768189) (lf 1153014971685601322) (lf 4630585349)) (node (lf 57728185999399) (lf 16107724912) (lf 57728185999399) (lf 57728185999399)) (node (lf 119310502109321) (lf 138550545711156) (lf 119310502109321) (lf 119310502109321)) (node (lf 16040927463) (lf 7231979435594699227144) (lf 16040927463) (lf 16040927463))) (node (node (lf 11476787339) (lf 3293443) (lf 1071971067906097208) (lf 11476787339)) (node (lf 32439284441139) (lf 14227767312) (lf 32439284441139) (lf 32439284441139)) (node (lf 114912858267791) (lf 9372063014101892137072) (lf 114912858267791) (lf 114912858267791)) (node (lf 68727060930661) (lf 9445795892225754628108) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 46732801187861) (lf 3359035) (lf 46732801187861) (lf 46732801187861)) (node (lf 100617327796375) (lf 86865311154204) (lf 100617327796375) (lf 100617327796375)) (node (lf 729159) (lf 950363986388828202) (lf 729159) (lf 729159)) (node (lf 62129722695761) (lf 6936777493816350752788) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 999903581552459926) (lf 3162479) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 11732412989545260630046) (lf 136350046027806) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 8389369941) (lf 6124949611188743929864) (lf 8389369941) (lf 8389369941)) (node (lf 9150688575524852891828) (lf 1044925280483213348) (lf 9150688575524852891828) (lf 9150688575524852891828)))) (node (node (node (lf 13221798021) (lf 9445872510601273245884) (lf 9445669807928862441514) (lf 13221798021)) (node (lf 15637749897) (lf 1143997876691730448) (lf 15637749897) (lf 15637749897)) (node (lf 99740291179273090748661770) (lf 139650191573046) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 66527500738601) (lf 9445804897225986129928) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 94567463469188) (lf 3326221) (lf 8707746011679214305340) (lf 94567463469188)) (node (lf 31339638579237) (lf 94568200765464) (lf 31339638579237) (lf 31339638579237)) (node (lf 62127843434569) (lf 1153037512211431432) (lf 62127843434569) (lf 62127843434569)) (node (lf 132507057823917) (lf 9445480641351349747726) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 1237015) (lf 3342661) (lf 1237015) (lf 1237015)) (node (lf 31339638497305) (lf 109955994992668) (lf 31339638497305) (lf 31339638497305)) (node (lf 2023647) (lf 1098994319501459506) (lf 2023647) (lf 2023647)) (node (lf 16175177961) (lf 9445579723841686962196) (lf 16175177961) (lf 16175177961))) (node (node (lf 1351843) (lf 3375481) (lf 1351843) (lf 1351843)) (node (lf 46734412161093) (lf 9150404808059149271080) (lf 46734412161093) (lf 46734412161093)) (node (lf 876647) (lf 8707502788712033533960) (lf 876647) (lf 876647)) (node (lf 9372063017957968363702) (lf 8560226089090658467876) (lf 9372063017957968363702) (lf 9372063017957968363702)))) (node (node (node (lf 22541666230281) (lf 9445881521099734106334) (lf 8707709977384637136946) (lf 22541666230281)) (node (lf 12684992683) (lf 86865311154192) (lf 12684992683) (lf 12684992683)) (node (lf 59929625468997) (lf 112163608428616) (lf 59929625468997) (lf 59929625468997)) (node (lf 136905372803301) (lf 6936723446222775697420) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 113810124955783) (lf 3227941) (lf 9445831947411052724284) (lf 113810124955783)) (node (lf 64325524299813) (lf 9371702677753190219800) (lf 64325524299813) (lf 64325524299813)) (node (lf 114912858317001) (lf 950349691261059092) (lf 114912858317001) (lf 114912858317001)) (node (lf 62129856929839) (lf 8707709957593427836942) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 3825410069) (lf 3473749) (lf 3825410069) (lf 3825410069)) (node (lf 34638576115755) (lf 116553870163996) (lf 34638576115755) (lf 34638576115755)) (node (lf 16711885013) (lf 950367286131720252) (lf 16711885013) (lf 16711885013)) (node (lf 16846315699) (lf 6272640672762163413028) (lf 16846315699) (lf 16846315699))) (node (node (lf 125906229502117) (lf 3408255) (lf 125906229502117) (lf 125906229502117)) (node (lf 8412670172895966150788) (lf 9372062974519473537064) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1925283) (lf 8781388844198808289288) (lf 1925283) (lf 1925283)) (node (lf 141303956300009) (lf 846767993437749286) (lf 141303956300009) (lf 141303956300009))))) (node (node (node (node (lf 1335431) (lf 17114816755) (lf 801734195918815274) (lf 1335431)) (node (lf 127004935774343) (lf 11275624488) (lf 127004935774343) (lf 127004935774343)) (node (lf 99135754527527676485877768) (lf 16643981358) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 15906676933) (lf 936823494652919816) (lf 15906676933) (lf 15906676933))) (node (node (lf 900812294652502148) (lf 1157564759124410608) (lf 1044938474622779448) (lf 900812294652502148)) (node (lf 61026049777679) (lf 138546786975760) (lf 61026049777679) (lf 61026049777679)) (node (lf 8707854107422429315212) (lf 138554572243056) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16040960235) (lf 8560136003903971360780) (lf 16040960235) (lf 16040960235))) (node (node (lf 3422773267) (lf 3195187) (lf 9445804952201567518828) (lf 3422773267)) (node (lf 34638441930803) (lf 112160387203096) (lf 34638441930803) (lf 34638441930803)) (node (lf 102762089264516544363790356) (lf 1098994318561935396) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 1080995317913796814) (lf 6272640663966070390804) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 4093878293) (lf 3342691) (lf 4093878293) (lf 4093878293)) (node (lf 138551150149804) (lf 7600815249972386922526) (lf 138551150149804) (lf 138551150149804)) (node (lf 2056403) (lf 1044951125986181200) (lf 2056403) (lf 2056403)) (node (lf 139104933028069) (lf 6936777502612443775012) (lf 139104933028069) (lf 139104933028069)))) (node (node (node (lf 2483200005) (lf 141304224719069) (lf 8560136020396645777450) (lf 2483200005)) (node (lf 57727112224777) (lf 17046986878) (lf 57727112224777) (lf 57727112224777)) (node (lf 128107132035209) (lf 9298077846437966217268) (lf 128107132035209) (lf 128107132035209)) (node (lf 16577847527) (lf 7674728314962298044424) (lf 16577847527) (lf 16577847527))) (node (node (lf 7453250302387237781643) (lf 3514795) (lf 1153049056546455608) (lf 7453250302387237781643)) (node (lf 92487031301390908245950482) (lf 17046683664) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 131405532684431) (lf 1004379691844468744) (lf 131405532684431) (lf 131405532684431)) (node (lf 13429734148749317144652) (lf 6125057700878335901710) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 83418980840616371656237060) (lf 3178813) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 855784546461073558) (lf 819747494782369820) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 581655) (lf 1062965521945559082) (lf 581655) (lf 581655)) (node (lf 13577380161132323242064) (lf 9445534687845413175316) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 2080612377) (lf 3375473) (lf 2080612377) (lf 2080612377)) (node (lf 17047216310) (lf 94569274753064) (lf 17047216310) (lf 17047216310)) (node (lf 14832804045) (lf 7674476113383164837896) (lf 14832804045) (lf 14832804045)) (node (lf 8523817079) (lf 1153011673150717988) (lf 8523817079) (lf 8523817079)))) (node (node (node (lf 2617368583) (lf 14093889002893577404478) (lf 9445804915917683802154) (lf 2617368583)) (node (lf 58827831894059) (lf 98959536390160) (lf 58827831894059) (lf 58827831894059)) (node (lf 15772278987) (lf 9298276005921082507318) (lf 15772278987) (lf 15772278987)) (node (lf 66527500509225) (lf 6272532573176966791180) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 918828891447050372) (lf 3440913) (lf 8707800054874742849596) (lf 918828891447050372)) (node (lf 33538661834773) (lf 918817891967795224) (lf 33538661834773) (lf 33538661834773)) (node (lf 62127843434513) (lf 950357387305697292) (lf 62127843434513) (lf 62127843434513)) (node (lf 139104127590605) (lf 8781415869095107444750) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 3691175943) (lf 3244363) (lf 3691175943) (lf 3691175943)) (node (lf 11511308765289750364200) (lf 139646432821276) (lf 11511308765289750364200) (lf 11511308765289750364200)) (node (lf 2023575) (lf 116011093688376) (lf 2023575) (lf 2023575)) (node (lf 17248952553) (lf 8707800032884510294036) (lf 17248952553) (lf 17248952553))) (node (node (lf 1351717) (lf 3473785) (lf 1351717) (lf 1351717)) (node (lf 97926681115943859833552900) (lf 131952670539816) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 106994141370981130044981282) (lf 6272559592575707807752) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 70926621122617) (lf 9445669804630327558180) (lf 70926621122617) (lf 70926621122617)))) (node (node (node (lf 79790579942186610048679940) (lf 9408965512754617893054) (lf 7674701316454277955634) (lf 79790579942186610048679940)) (node (lf 11611185293) (lf 1134993975837704208) (lf 11611185293) (lf 11611185293)) (node (lf 100344237589254090412032012) (lf 136352864600136) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 128108474212521) (lf 9445498654650347634700) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 113260302033030) (lf 3162407) (lf 9002947961154144174142) (lf 113260302033030)) (node (lf 93091568025198314593337364) (lf 10200924184) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1080978823360118984) (lf 116008409301012) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 69826438324271) (lf 7674728318260832927758) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 119307280490633) (lf 3424599) (lf 119307280490633) (lf 119307280490633)) (node (lf 94905178124558541550600218) (lf 13825064988) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 16711884953) (lf 1062965523153518652) (lf 16711884953) (lf 16711884953)) (node (lf 66528306159701) (lf 7231871364596804927524) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 8412526040113757855906) (lf 4496523280) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 15503794375) (lf 112161729380398) (lf 15503794375) (lf 15503794375)) (node (lf 1876069) (lf 6936723444023752441864) (lf 1876069) (lf 1876069)) (node (lf 141303956185305) (lf 1098969576328593446) (lf 141303956185305) (lf 141303956185305)))))) (node (node (node (node (node (lf 90119) (lf 1153058410315186392) (lf 8560136018197622521894) (lf 90119)) (node (lf 30239724216359) (lf 548880) (lf 30239724216359) (lf 30239724216359)) (node (lf 8486430125394151096454) (lf 1409082) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7852630117) (lf 6936741458422261956616) (lf 7852630117) (lf 7852630117))) (node (node (lf 79791760605869320014209028) (lf 70927023808625) (lf 9002947954557074407474) (lf 79791760605869320014209028)) (node (lf 103915460010125) (lf 927833887449874448) (lf 103915460010125) (lf 103915460010125)) (node (lf 130306155323589) (lf 136353133035596) (lf 130306155323589) (lf 130306155323589)) (node (lf 9150666052579048063144) (lf 846753699786588172) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 44531361898505) (lf 3326247) (lf 9445795923012080205892) (lf 44531361898505)) (node (lf 134702322573477) (lf 8855247886883911794712) (lf 134702322573477) (lf 134702322573477)) (node (lf 131955422757064) (lf 1098994317488193556) (lf 131955422757064) (lf 131955422757064)) (node (lf 110620845065368920025317422) (lf 8781695092272004923406) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 118757524684936) (lf 3490139) (lf 118757524684936) (lf 118757524684936)) (node (lf 68723570810909) (lf 17046683676) (lf 68723570810909) (lf 68723570810909)) (node (lf 1007643) (lf 1153024867290472508) (lf 1007643) (lf 1007643)) (node (lf 66528305913909) (lf 6567806592340562624548) (lf 66528305913909) (lf 66528305913909)))) (node (node (node (lf 1335443) (lf 70926889558077) (lf 9445534699940041080874) (lf 1335443)) (node (lf 8486322021408760414342) (lf 12215148598) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 128107132035271) (lf 1144050653250650158) (lf 128107132035271) (lf 128107132035271)) (node (lf 9003074085041038983332) (lf 7231970428395444469768) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 2885804043) (lf 3162371) (lf 882809985133166648) (lf 2885804043)) (node (lf 1409192) (lf 900819985864507408) (lf 1409192) (lf 1409192)) (node (lf 12322785372643846045710) (lf 7600977402648716738632) (lf 12322785372643846045710) (lf 12322785372643846045710)) (node (lf 16040943819) (lf 7674728317161321299980) (lf 16040943819) (lf 16040943819))) (node (node (lf 12013756563) (lf 3522869) (lf 12013756563) (lf 12013756563)) (node (lf 93694038668630720082395158) (lf 7527172385566955733016) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 121510330671253) (lf 950367284655325222) (lf 121510330671253) (lf 121510330671253)) (node (lf 62129856946281) (lf 7231889370199221420052) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1302559) (lf 3309929) (lf 1302559) (lf 1302559)) (node (lf 34638576082975) (lf 100066161770526) (lf 34638576082975) (lf 34638576082975)) (node (lf 9224371956932425629850) (lf 1153049062116687976) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 136905641074869) (lf 8707664933691781955620) (lf 136905641074869) (lf 136905641074869)))) (node (node (node (lf 11074084997) (lf 139104664527037) (lf 9445588743135569625130) (lf 11074084997)) (node (lf 128104447402149) (lf 83565970915344) (lf 128104447402149) (lf 128104447402149)) (node (lf 8560262138234951729288) (lf 109963377180726) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 9076870068535266164902) (lf 8781587002582412951560) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 9887580933094851559428) (lf 3293449) (lf 7674701321951836094524) (lf 9887580933094851559428)) (node (lf 819754100241744018) (lf 1080976068271767568) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 8781650092016033906830) (lf 1004406080123928584) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 132507057873101) (lf 8781388847497343172622) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 117110136316053) (lf 3350935) (lf 117110136316053) (lf 117110136316053)) (node (lf 9076653868811560468630) (lf 1116985074618007580) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1777863) (lf 122607492333618) (lf 1777863) (lf 1777863)) (node (lf 16175194349) (lf 1044916484390191124) (lf 16175194349) (lf 16175194349))) (node (node (lf 237593) (lf 3506545) (lf 237593) (lf 237593)) (node (lf 565315) (lf 1080956277062221864) (lf 565315) (lf 565315)) (node (lf 1826975) (lf 6051171642093026263048) (lf 1826975) (lf 1826975)) (node (lf 16712130791) (lf 8781496945983028166692) (lf 16712130791) (lf 16712130791)))) (node (node (node (lf 10134610055) (lf 141304358953199) (lf 1062947375842525234) (lf 10134610055)) (node (lf 129204227498123) (lf 131948911755280) (lf 129204227498123) (lf 129204227498123)) (node (lf 44535388921925) (lf 16107044922) (lf 44535388921925) (lf 44535388921925)) (node (lf 108807751488355205487591464) (lf 8781289767206029213708) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 43433863553039) (lf 3293461) (lf 8781695117560772362300) (lf 43433863553039)) (node (lf 33538930286629) (lf 9297870665461944008728) (lf 33538930286629) (lf 33538930286629)) (node (lf 5436448785) (lf 1044951121422778380) (lf 5436448785) (lf 5436448785)) (node (lf 9298240007368016167084) (lf 936826793187803150) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 10671546515) (lf 3440975) (lf 10671546515) (lf 10671546515)) (node (lf 34638710399019) (lf 12214255644) (lf 34638710399019) (lf 34638710399019)) (node (lf 729161) (lf 127557509644344) (lf 729161) (lf 729161)) (node (lf 8255348851) (lf 9003056024455457079316) (lf 8255348851) (lf 8255348851))) (node (node (lf 10773348927598900822020) (lf 3375485) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 125907571875973) (lf 9371846801737359360040) (lf 125907571875973) (lf 125907571875973)) (node (lf 1876131) (lf 6125057697579801018376) (lf 1876131) (lf 1876131)) (node (lf 113643749955258445950943288) (lf 9003074047650059616292) (lf 113643749955258445950943288) (lf 113643749955258445950943288))))) (node (node (node (node (lf 1106053) (lf 8389615675) (lf 9445588740936546369574) (lf 1106053)) (node (lf 88858040197222780681601030) (lf 1135014318682636312) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 57729796874309) (lf 12080021550) (lf 57729796874309) (lf 57729796874309)) (node (lf 7852564517) (lf 9445498652451324379144) (lf 7852564517) (lf 7852564517))) (node (node (lf 110511187370117) (lf 8658067577) (lf 9445777898717966041138) (lf 110511187370117)) (node (lf 25841409253391) (lf 1134999473395925008) (lf 25841409253391) (lf 25841409253391)) (node (lf 130306960629957) (lf 136353267253326) (lf 130306960629957) (lf 130306960629957)) (node (lf 9150666052578913616040) (lf 1044912086343680012) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 5435957261) (lf 3244331) (lf 8781713142954398154832) (lf 5435957261)) (node (lf 134702859460757) (lf 7527091320773662916632) (lf 134702859460757) (lf 134702859460757)) (node (lf 1728707) (lf 116009483042852) (lf 1728707) (lf 1728707)) (node (lf 140203907735783) (lf 6567779561946705330196) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 3959660571) (lf 3440993) (lf 3959660571) (lf 3959660571)) (node (lf 1423205656064065564) (lf 954875276826345500) (lf 1423205656064065564) (lf 1423205656064065564)) (node (lf 1810635) (lf 1153037515835310142) (lf 1810635) (lf 1810635)) (node (lf 112434676543674628493180980) (lf 7674611236765148987428) (lf 112434676543674628493180980) (lf 112434676543674628493180980)))) (node (node (node (lf 872488965) (lf 114852675792889672658288700) (lf 1062942977796014122) (lf 872488965)) (node (lf 22542605918217) (lf 13825065027) (lf 22542605918217) (lf 22542605918217)) (node (lf 128107132035269) (lf 116560312827956) (lf 128107132035269) (lf 128107132035269)) (node (lf 7449927719) (lf 8781496930589865377800) (lf 7449927719) (lf 7449927719))) (node (node (lf 11476770955) (lf 3227907) (lf 1153029265336860728) (lf 11476770955)) (node (lf 1966248) (lf 13422362640) (lf 1966248) (lf 1966248)) (node (lf 131405666967755) (lf 8855365009061525962828) (lf 131405666967755) (lf 131405666967755)) (node (lf 9224444023324234301610) (lf 9445669791436188024844) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 29139004497941) (lf 3178809) (lf 29139004497941) (lf 29139004497941)) (node (lf 105015642841255) (lf 756691601501437980) (lf 105015642841255) (lf 105015642841255)) (node (lf 9003002018649834406036) (lf 950357389318963242) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 62129856913489) (lf 8781415872393642328084) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 105014032031887) (lf 3244397) (lf 105014032031887) (lf 105014032031887)) (node (lf 69823216672815) (lf 113260301500446) (lf 69823216672815) (lf 69823216672815)) (node (lf 1024093) (lf 1153055659991761012) (lf 1024093) (lf 1024093)) (node (lf 9298276040563618513108) (lf 846766893926121508) (lf 9298276040563618513108) (lf 9298276040563618513108)))) (node (node (node (lf 13221601413) (lf 9445872513900345000124) (lf 8560226092389193351210) (lf 13221601413)) (node (lf 11342749833) (lf 1080947480969019408) (lf 11342749833) (lf 11342749833)) (node (lf 5302231115) (lf 131953610063926) (lf 5302231115) (lf 5302231115)) (node (lf 66528037642341) (lf 9445777875628221857800) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 9887797112474236461060) (lf 3244301) (lf 9445588753031174275132) (lf 9887797112474236461060)) (node (lf 1089971177395601554) (lf 1144046255204073488) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 62127843434573) (lf 1004417075240370184) (lf 62127843434573) (lf 62127843434573)) (node (lf 130307900154029) (lf 7674593210272011567118) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 7822230218758660702340) (lf 3227973) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 31339772715033) (lf 131952938975260) (lf 31339772715033) (lf 31339772715033)) (node (lf 2023635) (lf 950373882530496562) (lf 2023635) (lf 2023635)) (node (lf 141303419363537) (lf 8560136008302017871892) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 319523) (lf 3277173) (lf 319523) (lf 319523)) (node (lf 1630403) (lf 98967321215016) (lf 1630403) (lf 1630403)) (node (lf 876645) (lf 7231763262812585050120) (lf 876645) (lf 876645)) (node (lf 17114783975) (lf 9002866882067200196644) (lf 17114783975) (lf 17114783975)))) (node (node (node (lf 13356032135) (lf 140204578889919) (lf 7010609522600271380530) (lf 13356032135)) (node (lf 1053936882281627786) (lf 756691601501437968) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 59928820162629) (lf 1135019264605519930) (lf 59928820162629) (lf 59928820162629)) (node (lf 136904835915977) (lf 6936714439023520940044) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 81605370723237347941498886) (lf 3522845) (lf 9003074060844199149628) (lf 81605370723237347941498886)) (node (lf 64325255864357) (lf 92369177608216) (lf 64325255864357) (lf 64325255864357)) (node (lf 62127843385361) (lf 950352989393338382) (lf 62127843385361) (lf 62127843385361)) (node (lf 9298240007367613317292) (lf 7231970431693979353102) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 12282159239) (lf 3375445) (lf 12282159239) (lf 12282159239)) (node (lf 67624059232307) (lf 1116992771199516700) (lf 67624059232307) (lf 67624059232307)) (node (lf 5973286937) (lf 140751649374264) (lf 5973286937) (lf 5973286937)) (node (lf 16443662515) (lf 9445795896623801139220) (lf 16443662515) (lf 16443662515))) (node (node (lf 99517145063557) (lf 3506557) (lf 99517145063557) (lf 99517145063557)) (node (lf 7822338331541218279556) (lf 9150539916047970631720) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1892515) (lf 6936714436824497684488) (lf 1892515) (lf 1892515)) (node (lf 113643749955257345633878072) (lf 801731996895559718) (lf 113643749955257345633878072) (lf 113643749955257345633878072))))) (node (node (node (node (lf 1597573) (lf 17114833147) (lf 9445669805729839185958) (lf 1597573)) (node (lf 88859811120685952352403462) (lf 1597468) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 57729796874249) (lf 13690830894) (lf 57729796874249) (lf 57729796874249)) (node (lf 15638241477) (lf 8781451894593591590920) (lf 15638241477) (lf 15638241477))) (node (node (lf 900812293645844612) (lf 141304359002353) (lf 9445831941913494585394) (lf 900812293645844612)) (node (lf 61026049810447) (lf 376848) (lf 61026049810447) (lf 61026049810447)) (node (lf 8117504253868195217548) (lf 138552693194836) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 7315742795) (lf 7010609501709550452748) (lf 7315742795) (lf 7315742795))) (node (node (lf 3422724115) (lf 3440943) (lf 9445795942803289505896) (lf 3422724115)) (node (lf 1098981675319574676) (lf 954846689523875864) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 64327403610181) (lf 1004407181514620964) (lf 64327403610181) (lf 64327403610181)) (node (lf 140203773452495) (lf 8560027921910960783380) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 10671579275) (lf 3539297) (lf 10671579275) (lf 10671579275)) (node (lf 16912982196) (lf 1135023662652096540) (lf 16912982196) (lf 16912982196)) (node (lf 2056415) (lf 1062965523690389572) (lf 2056415) (lf 2056415)) (node (lf 136905641320629) (lf 9002776810074652622884) (lf 136905641320629) (lf 136905641320629)))) (node (node (node (lf 1409392645) (lf 139105067245805) (lf 7010609518202224869418) (lf 1409392645)) (node (lf 57727112241161) (lf 16643981379) (lf 57727112241161) (lf 57727112241161)) (node (lf 128106595131529) (lf 139650057355316) (lf 128106595131529) (lf 128106595131529)) (node (lf 16577798375) (lf 7674701293364533772296) (lf 16577798375) (lf 16577798375))) (node (node (lf 13624270987) (lf 3318163) (lf 1098992666072973368) (lf 13624270987)) (node (lf 63225878470707) (lf 16107044880) (lf 63225878470707) (lf 63225878470707)) (node (lf 131405666967695) (lf 9372081028500401651824) (lf 131405666967695) (lf 131405666967695)) (node (lf 68727060930637) (lf 9445831921022773657612) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 83417800140907063963435012) (lf 3391803) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 135801968418983) (lf 10603446300) (lf 135801968418983) (lf 135801968418983)) (node (lf 974937) (lf 950367284923760682) (lf 974937) (lf 974937)) (node (lf 70926084186193) (lf 7010564470111323176980) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 999903581552459918) (lf 3244399) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 11732696719070832541726) (lf 138549069316126) (lf 11732696719070832541726) (lf 11732696719070832541726)) (node (lf 6241820701) (lf 6272523563778688778248) (lf 6241820701) (lf 6241820701)) (node (lf 9298262528114529304756) (lf 1062939679261130788) (lf 9298262528114529304756) (lf 9298262528114529304756)))) (node (node (node (lf 1105927) (lf 2089087) (lf 9445777894319919530026) (lf 1105927)) (node (lf 1044928033423917192) (lf 92361661317136) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 13893214411) (lf 7527172402059630149686) (lf 13893214411) (lf 13893214411)) (node (lf 66528037642313) (lf 9445831918823750402056) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 112159649513604) (lf 3162383) (lf 8781532987974186729532) (lf 112159649513604)) (node (lf 31339638579221) (lf 810731499300290584) (lf 31339638579221) (lf 31339638579221)) (node (lf 44535523123217) (lf 950340894631034892) (lf 44535523123217) (lf 44535523123217)) (node (lf 139104396091597) (lf 6936741461720796839950) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 3691192343) (lf 3408201) (lf 3691192343) (lf 3691192343)) (node (lf 66524279119913) (lf 113254932529180) (lf 66524279119913) (lf 66524279119913)) (node (lf 1826967) (lf 1099000916571226162) (lf 1826967) (lf 1826967)) (node (lf 141303419347153) (lf 8781532965983954173972) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 1368227) (lf 3408249) (lf 1368227) (lf 1368227)) (node (lf 46734143692805) (lf 11274764328) (lf 46734143692805) (lf 46734143692805)) (node (lf 942183) (lf 8781289765007005958152) (lf 942183) (lf 942183)) (node (lf 2039929) (lf 8707800041680603316260) (lf 2039929) (lf 2039929)))) (node (node (node (lf 40133852274697) (lf 9445881521099733975230) (lf 8781496953679609561138) (lf 40133852274697)) (node (lf 11611234445) (lf 10603446288) (lf 11611234445) (lf 11611234445)) (node (lf 51132458639373) (lf 113263120072776) (lf 51132458639373) (lf 51132458639373)) (node (lf 132506789388489) (lf 9445480640251838119948) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 86871016292486) (lf 3260709) (lf 7674728344649111994430) (lf 86871016292486)) (node (lf 64325524299797) (lf 810742501127651352) (lf 64325524299797) (lf 64325524299797)) (node (lf 132505178595533) (lf 950350790772703252) (lf 132505178595533) (lf 132505178595533)) (node (lf 69826572574799) (lf 8781496933888400261134) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 31337759285257) (lf 3490133) (lf 31337759285257) (lf 31337759285257)) (node (lf 94902964506261946789871642) (lf 136347495383068) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 14564368537) (lf 936852082156765244) (lf 14564368537) (lf 14564368537)) (node (lf 9224480056519836713138) (lf 6567788577942053109796) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 125905692565637) (lf 3441023) (lf 125905692565637) (lf 125905692565637)) (node (lf 1630279) (lf 98967589650478) (lf 1630279) (lf 1630279)) (node (lf 1990851) (lf 9002749773083725561864) (lf 1990851) (lf 1990851)) (node (lf 141303956283625) (lf 855775192826708006) (lf 141303956283625) (lf 141303956283625))))) (node (node (node (node (lf 1597575) (lf 17114816747) (lf 6936777505910978658346) (lf 1597575)) (node (lf 127005875298439) (lf 1597612) (lf 127005875298439) (lf 127005875298439)) (node (lf 99135754527527676485861384) (lf 16912449582) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 15906676901) (lf 1044909887320424456) (lf 15906676901) (lf 15906676901))) (node (node (lf 1138699) (lf 141304291885304) (lf 1062952873400696888) (lf 1138699)) (node (lf 11142112669538808283150) (lf 139646432821264) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 8707854109071898083468) (lf 139654083887216) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16846266603) (lf 8707709956493916209164) (lf 16846266603) (lf 16846266603))) (node (node (lf 10134659219) (lf 3227955) (lf 9445831973799331790956) (lf 10134659219)) (node (lf 31339772796967) (lf 116558433779736) (lf 31339772796967) (lf 31339772796967)) (node (lf 102762974726248130400632852) (lf 1099000915631702052) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1144046262788374734) (lf 6936723450620822208532) (lf 1144046262788374734) (lf 1144046262788374734))) (node (node (lf 4093878285) (lf 3178857) (lf 4093878285) (lf 4093878285)) (node (lf 1564735) (lf 8855193846986918133790) (lf 1564735) (lf 1564735)) (node (lf 1728667) (lf 1062965524495695952) (lf 1728667) (lf 1728667)) (node (lf 139104933028053) (lf 7010564478907416199204) (lf 139104933028053) (lf 139104933028053)))) (node (node (node (lf 4630683653) (lf 141304224719037) (lf 8707709972986590625834) (lf 4630683653)) (node (lf 57728185999369) (lf 17047249022) (lf 57728185999369) (lf 57728185999369)) (node (lf 128107668906121) (lf 9298276004821570879540) (lf 128107668906121) (lf 128107668906121)) (node (lf 16040911047) (lf 8781532959386884407304) (lf 16040911047) (lf 16040911047))) (node (node (lf 1155085) (lf 3383707) (lf 1099008059235991608) (lf 1155085)) (node (lf 100617462112403) (lf 918844280247222288) (lf 100617462112403) (lf 100617462112403)) (node (lf 8781650092566125297862) (lf 950340894362599432) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 13429788193594314408012) (lf 6272631653468280750094) (lf 13429788193594314408012) (lf 13429788193594314408012))) (node (node (lf 99516071190675) (lf 3195197) (lf 99516071190675) (lf 99516071190675)) (node (lf 1107989974220161190) (lf 11274616860) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 974871) (lf 1071972721200316458) (lf 974871) (lf 974871)) (node (lf 13577380161132323209296) (lf 846758097833099284) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 2080612369) (lf 3408241) (lf 2080612369) (lf 2080612369)) (node (lf 139650796011678) (lf 918828893258481704) (lf 139650796011678) (lf 139650796011678)) (node (lf 16980353237) (lf 8559919828922833928200) (lf 16980353237) (lf 16980353237)) (node (lf 8121147447) (lf 7231970443788607258660) (lf 8121147447) (lf 8121147447)))) (node (node (node (lf 9597689991) (lf 14093889002893308969022) (lf 846774590507515954) (lf 9597689991)) (node (lf 10994520702000933650442) (lf 3892543504) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 13893197963) (lf 13422362682) (lf 13893197963) (lf 13893197963)) (node (lf 108807751488355205487820872) (lf 639588116658765836) (lf 108807751488355205487820872) (lf 108807751488355205487820872))) (node (node (lf 112161729912964) (lf 3522833) (lf 8781587031169715273788) (lf 112161729912964)) (node (lf 64325524299827) (lf 1080947480969052184) (lf 64325524299827) (lf 64325524299827)) (node (lf 5436448841) (lf 116007872430092) (lf 5436448841) (lf 5436448841)) (node (lf 139104127590573) (lf 6936777490517815869454) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 10268893331) (lf 3375437) (lf 10268893331) (lf 10268893331)) (node (lf 11511308765289750364184) (lf 819754091852234780) (lf 11511308765289750364184) (lf 11511308765289750364184)) (node (lf 9076798002143725928598) (lf 116011227922488) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 16175145169) (lf 8781587009179482718228) (lf 16175145169) (lf 16175145169))) (node (node (lf 10773132748219717271556) (lf 3506553) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 117111747322053) (lf 136350717116456) (lf 117111747322053) (lf 117111747322053)) (node (lf 1892581) (lf 6936642379230459625480) (lf 1892581) (lf 1892581)) (node (lf 66528306077753) (lf 8781695104366632828964) (lf 66528306077753) (lf 66528306077753)))) (node (node (node (lf 79791760533807327459983364) (lf 2105473) (lf 8560145031993947045938) (lf 79791760533807327459983364)) (node (lf 15906218149) (lf 94569274605584) (lf 15906218149) (lf 15906218149)) (node (lf 114912724082885) (lf 138551887888456) (lf 114912724082885) (lf 114912724082885)) (node (lf 136905372803273) (lf 801717703244398604) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 9346855575561) (lf 3211559) (lf 8560226106682844512324) (lf 9346855575561)) (node (lf 103915996995749) (lf 900803493190025240) (lf 103915996995749) (lf 103915996995749)) (node (lf 114912791199944) (lf 950362885400789012) (lf 114912791199944) (lf 114912791199944)) (node (lf 61029808201775) (lf 8560226076996030562318) (lf 61029808201775) (lf 61029808201775))) (node (node (lf 84122707067016) (lf 3490135) (lf 84122707067016) (lf 84122707067016)) (node (lf 1548349) (lf 14227767324) (lf 1548349) (lf 1548349)) (node (lf 761931) (lf 1062972120223285308) (lf 761931) (lf 761931)) (node (lf 66528306159669) (lf 7674593222366639472676) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 8412490009117514285188) (lf 86865915133968) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 13490512007) (lf 12081004596) (lf 13490512007) (lf 13490512007)) (node (lf 7315726437) (lf 7674593206973476683784) (lf 7315726437) (lf 7315726437)) (node (lf 9445854497302812360920) (lf 1153012772662345766) (lf 9445854497302812360920) (lf 9445854497302812360920)))))))
set_option maxRecDepth 524288 in
private def p40205 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xc2c18283111bfe390c7148e151c92073c316831f0c021da46068823104e392c3ac86e70d3a1a8c7238e0b05220dac10882bb11fe279448e41f180a207cc70e81d503e236f45df82d106160c141888e291c2a392441581d30ed2181c60681ff0bbe178430c8e430fbe1e2c4e488a911fa246c6028dff18520aec1b58ae11c1530a618d8222980b074c11a831f180930363b481d3181a38725dfc1f11b7a01440f98e1d03aa080c0fd85e30c46090c7248dff177e382c61482d91c2a048c8918151029205942bb8186985303540558dd1051e2fda5dfc1f303aa449c0f88dbd15c302bc13641f18d6201440f981d5017e07c410181fb22e6178c30c86250c46090c71e849f08f245bc7248e1d1c861f7c61d8dff1c2a0c7c5df8c2883e32b84705805103e63874168830b060a0c447148e151c9220ac0e987690c0e07c48c28c0d8456090c1288dff1c860c7c3ef878b139222a447e891b180b112c00482bc83e3392470a80bf0d6207cc70e81d51c7a127c23c81f103fe090c1288dff1c860c7c3ef8c05181a2efe3e483430a9620120f8c1f31c3a07542ef85e10c3207c47218bbf046a37fc1128b63803209b2570c0a515c246441858e2895c302fc358805103e638740ea82030bc618943118e3d1c9211e424f91711801127e24f858f093107ce0ea827f04f609f41398e451c5236f47058699014a07cc5b18e3d0c4a2b84100822b048609446ff8e1d1c8618b48c98de1234205442ff83cd0a2a14a4724882b05d61f7c3c889cb139a22b445889a1135e1994360840908ca0fc28d0c1d1022a048c70a836b063e099448789d305a6247c15c519f88b6126a8cec57b0891464e70e8dbd1c5206841748b6095c32d8c71e862504fe391413d8e2904fa36f41398e0b03e6029434c82d1232237848c98e15060e39243038e491056378401b81a1014a1a646668ae123371b048ccc0cd232f26c48cac98911a52b860d083cd08ca0fc41fa85730a5e16fc53581cb02fe2b828c9c03703420f3405281d106d6045c132890b1152232c47080cd0276119428a83f4a3230b4434c81d1060a0c4470a8e4906d620ac132918f921622a449e838a96c709f46de82731c16029413f8e450d32074413d8e290c1211e401d8b63231a38541b58265121622a446589ab019a1b040d0882b1bc20c44724518d80760f1c18283071bc239240d08519019a0f748c5c8cf2313274c4a74b6384fa36f401d827f1c8a11e430483c704f638a41398e0b03e6029434c81d103aa2d8c10085e30c46392441586c1135626bc45488b11216253c13283dd06d6146470a916f1bc12d8e13e8dbd007609fc72284790c120f1c13d8e2904e6382c0f980a50d320754115824304a237fc70e8e430c5a2d8c45488cb125e252c4d580cd07ba0f6436086bd034214541c386571bc20d8c0b9815296c739146de84790c120f4c1e380a50d32074471488fd12162664270826304ca17746e8829106d61d947238e15059a006c010812301f2378425d81a105d212645b141f3814a1a640e881d5002600b402a81f300a238f46f083c70c1211e40d080cd1196233c45488b11216253c13283dd06d6146470a9187a2f239220fcc0511bc201346de802d00220f1c0ea85e10bfa187c31181f91c8a392423c851907ba253c45888cf135e09b47058699014a033436081a110460e6c714518583aa015431281fea30702946de809f17fb09f402680d494432ff45108291053a382c6e880b504d146064d7917f93a623d28bec60b007a079a8bdc6ad017609ba8bcc76f059945ce8b98de11c3a45de16b82f11c2a39248bac6230ede0b340098202a2e7014410185e30c463874724917185b238548b7c123059945b66e88e47016a1aa41364cad8d7a329e48589e313552b0616382c90026178c10146eb8dd6178437744e183a20174147821281fb187442540fb81f6006407e44d58ede0c1c3da44cf899e45b426a84e109962b22267cca709aa2b0c2678ac0994f329c65484d11959329e27484dd194d45b627784e309ae32ba26acac5158e135455f4f17a2da3c5c17b8fc2a2db0bd417c8f4ea2d7392472291678fb6459a8b4c05b0c5a084a8b3c733104a32ca8b2c0bb0b4d458e3b786150f5d38868b18e230fb638828b1c7e30fbe395a8b0c5450a8602cc05b85a6a2bf02d435182709c7f27744adc9c512b51a3e34782911c8e103c71f468f9c16103c704468d8d1e177c346515d8ec20aba8a1c5c32285456e057827701a910ce21984230abd4566354871ca2af0b3c2f88270a2ab44e40dd9153832e00aa225c62d042911162258547088945461e685290c420fd2353c6a70d4a169a8a7c57b030945362bd8186a2972634334c9eb12e1199e33485cd0ccd45264f5898c88fb113c23e496b8b8a157c43785a6917b22f44b55147828e06128a2c5c307f6115c27a84c0a2870fec262514188ae1252390c6a904e11c7e39085e90e3d44fe2be81868313063c1c0837a82ff06242a5817e92db25344f2896ca27b1a6435d513b8c561a6c383513982ce06540dd51378e2a03e289ac6150d091b2e36586dd0bf544ce36686df0bf544c615a832aa25f15642a48091088d44b6397872b21c944ae5da81c5157144a66f081751c3902b605680b10b4d449e2fa85e100a2080a892c1d1052a0d9c130512382460b2a890c1cd03c5) (ReplayFast.packedGroup 6 0x382c15c8e3705fe07fc0078225044218ec18d832f1c863854301811706be0dac714830d1c9214643ef87690dde0af21afc1f3073a0e347058243057238dc0ea82ff03fe003c11286411c8e1a6c110832f1c2a01346de80a5063611d40f88de10896247c458890f04c90ae61ce8475048607e41af82b885ff07c46f086231c9207cc1ce8243230a186422291271c3a390c3ef85fd0bbe0e34705847503f238f401f83c703aa088c112805700d2374405388a905fe38dc1978e15022e1da4006878d0bb6229a454c31b03e237843118e4903e60e7412191850c3211148938e1d1c861f7c2fe847503f20ae471b832f11510e3612181d5071911d612181f303aa0744705838d871a07fc2f0826a871b003c00882250bd209b21afc24303f207cc0ea82ff1c1609ac13485e1002207fa17fc36706ea0bfa0fcc1f3230a38f40ea81fd03f207ea15cc1f3073a090c0ea82b9002200640ff85df04490bfe70a82ff1c510ae60f88de103e60e7412191851c7a0ae472485190c1a38740ea838d009a07fc30c861f1c8639143ef847506be38a417f88a99c2a1da422586ef8f1a246c2edc9e313910d7e6f085190c1a38744158791139622b4498912906bd11d62ef839d04860754614438d83e207cc1ce8243230a38740ea838d06360c7470a82ff1c522d3430f81ff001e08821c6cdbd03e237840f9839d0486461471e82b91c9214643068e1d08ea0bfc7148b4d0342187c377838d128222c44e687910fae1f7c721863b0eaa1a1a23acde11c92146401f8e15022e112c48d88a911c245ba15cc39d048607c46f081f31c3a075431181ff03fa0134183830d1b7a385471481a1022e0d9418e82b9123622a449e83888897045c15c440b851a382c14d829922d90e762058e491bfe073c0f88de103e638741ce8e4508ea38a42258e0b0bb600b402680551b7a38f424f81a1014a182423c8c01231a033470a88cb022e0c7c1b588a912360ae22edc40b1c920e7423a8e291c8a112c70586990c4637fc0e781f11bc207cc70e81d504060c1c70a8117063e0dac15c891f1162243c8c182648897102c724839d0c4637fc0e781f11bc207cc70e81d5116e07fc101822b04a20c1c7218e15022e0c7c134809f016a02bc6e88dbd00ba00dc22588ff115a22ac48e800d0bb60af245bce4503aa0044026805504da36f471e849f0d5211e45108e4688eb391431181f303aa0c34101804d00aa36f471e849f08f230021cec40b1c9207cc23a8e29061a211c1ce48b3a25204da3b3c91b13c624ba23ac1f303aa11d470587098d4609aa23ac40b1c9207c40f9912902fe2bdc1838e1506d62be2205cdff03e207cc0ea8bbf1c2a238c18d84751c52102c72182510c3246140ff804d169a1a3e3aa82a8881707cc5df8e15063611d4714840b1056209c7228ae11c95102e0f98e1d046a18b43ef8601177e385418d847503e2378449f86650812449c3c889c9115223f4205447583aa0bfc560440b9c3a1f7c30081f11bc208d4316893f0cca1024893879113a222dc47389cf11662544330832506460c843bc91930826102c71e4413879a015431283f0881707c46f08409224e07cc70e82350c02332c1e383d3007e104c20583dd0a8225ec4be88bf1176262c4b389f70d1e391423a87330b951a3e4da89990e4a18b430081cf0c3e1ba4348869d0d4617747238e0b0d1e1d9c39684e110b61c248d0c44f094d464e0f88de108ca464c71e83c7007e0f728c9ce291c3a0c8471b81f11bc233341e680550c4a0fcc2de852f0aea45cc72284931b7a00dc0d09191a25204f28b9c7250e661c9c7258e4722e321ac45151278a2a146471e8c05879a015431283f2927f07cc70e87df0c022efc70a81f11bc207544d088ad127e26b44e587910f16145428c85d91c7a0f3402a862507ea080c23282ff180a1b047224c059c52124c6de81a1071d2b863ac82ac91c737fc0f88de11c3a301411582511c8618043ef862d11c6145428c8e3d079a015431283f3081219944d288b312662b82471cdff180a09447218e1d0fbe08ac0e781f11bc20d744978931115222b447e88e308960004004916e95c32b8470e4c0583e237840f98e1d230a38f41e3860d007e14646028e430fbe18b411a91270f22208c8b888fd1152252c4cf83dd0cc2119439286b70dd639128b8ce1d046a18b40e78de10896002415487250cc2268445688e322df44a409c5127846a18b44e588ad1342198439282a88ddf36f430f8e3d0c1a07cc0ea8823104e392c3ac8c0d0dde382c23280a5231930160f88de103e6461471e860d177e38540ea861903fe07f4008804d05fe36f471481a1180a2d3460691271c16208c05286ef08ca46325a6cdbd1bc206845a68e3ca24f07cc8c28e3d03e2378428c8619177e38540ea81fd05fe07fc0268dbd1c52068460280110c1a073c6068e0b014a463423286e90bd21a4434e86871c8e1f5c148879104c6272461dc9e312153036351826e980b36f471e8755169b391424f847916992efe0e781f11bc207cc70e81170ed20c7c15e891b1152252c4e48bbf230a38f41e3860d007e14643c683db0fae1f7c3ee84091c86392c3ae868c977f387418f81cf0ed207c46f08117057a246c454892f0456094472187df15c344a41b041f183e638740ea805103e2391430f81ff040608ac121825105a2)) (q (ReplayFast.packedGroup 6 0x1af441188290e4e1ebc72587f71c850fd6232847915ed0da60d081f11be2073430580391c3a0b9c0f388f71372273c47a89d3119e076c2f185f10bee1d943b782711c92004404f882b0f1e2154066435f863609dc6de82751c5237840d081f11be2073413c8e450c1600e470e82e703ce23d44e988cf11e2278c47e81db199a333c1b48011004a027c133835f019a0c6423284791c7a18841fa83f10bf6148431487d307fa11242af863b0c6a0cc46ff8e4723f238da1b4c31b04ee36f413a8e291bc2068470e81f11be2073413c8e450c1600e417381e711e6279449881db04e217842f48369105620a47248e4b0bb208ac11d8e430eba22722ecd1931c390ed618d8de103e237c401c8e1d039a0cbc6ff822d0c5e085400488b286d307c46f881cd0c1600e470e8e2905ce079c47a89d312820e3a0d1ce1d03e237c40e682791c8a182c13b8dbd007209d471482e703ce23c44f188fd11ee26e44e788f513a626bc0ed812323ea0c24724882b23ee068c71b83691bfe08b41da831b0582176413887210be6391c015862f00ae08522ecce1d03e237c411681cd04f2391430582771b7a00e413a8e2905ce079c47a89d3135e23c44f188fd03b6009413391d30c52175431685fb0d82390c23c86171c790ed60918e1d03e237c417381db059e1d943c7851502950da60ed832f059e455c2f580190451068e415812303e237c40e6860b0072387417381e711f226244a988f71372273c47a89d3128226bc47889e311fa076c6668ccb199e0e2c1c78369031e068c0a58515076a1e443c78e3d0fba1f7c3b285d90bae0f342918e43059e1b0435d86170636119423683f10b12108c4c189eb137e1cfc8fc8dff066a0cdc2af51f9839a08b414d8210a3ef07c46f8860b0022014c71e84790d821a4413851f5824609d471482791c8a09dc6de81f11be2073430580391c3a0b9c0f388f71372273c0ed82cd22f217c43b28e4910561e3c28a814f002209c28f9c8fd121647628f8c05302a10ed61e3847907b906a60d483b4a3df30ec47851ed9312254a8e5c8230dca177c30d871b1c9221ac8e551eb8c1e39228f4c8bb11e1479e0cf80c691cf239c0f3898911f147960ce8136a3c708c46ff51e18d32029415d8c3b04c5477e09191dd809605228edc0af0d4609ba8ecc28d06ce098412f85d5000e085a8ebc6990d81475631b85faa3a7076c0f88df1039a09c401080b5059e374418d805d042947464358e46923f146448f426f84ee09ba458c727116147260f88df10c1e1c943a887592391473e1ff802aa39b029406651cb904e392a8e4ce471c8a20ac45851c7878e14641ed51c58e3a069c25080f0a387076c2f485f10452470600d82cea37f391c71b91258d3644928dec019004208a48ddc5eb059d46c609191ad83b60b32656c61b03e237c40168041007a00e471e8de11b7a0f342948caca2db073430782f503c1247e71e804f22d922c634986ba915b1c9437242bb814a07c46f88e37039a0aec131825f0d320d9c72282831c510aee48788b1123e0aec6ff890d115a23fc47881f11be200e471b81f11be207348d691210b9a08441908e1ca35b07c46f8822d1c3946a62b9855e8577252c47881f11be200e471b81d72352390c31d82bb1c2a174416891ad224246c471e91bb1c8a46cc71e822b0ede1d5430983c70d0e1a243fd840908860f6c1e7851522661eda8ddc3c703e237c44788039224208ac4d5894b0d32240423c88a90e4a0f6472484092373185434451b185a207c46f891b11c9238741768de1236f048c8dac0530a5205428d8c1f1236237c28d9ce4923630bbc70e51af8e861a228d6c2d103e237c42fe860b0c1e18447228e491c7a1dbc1e691330f6e14a470e82ed1bc1174631d81d703e237c40e68ccd199e079c0ef85fd0c16183c308822b1c8a392471e876f079a17ec36486870d121fcc219833500da089a15dc8f103e237c401c81cd06ea46ac0f385d105760c7470e51ab83e237c416a8e1ca35323c40f88df100721814890823b1c3945460299150900320042a488089347274c4d151a78d3a1b9a8d2c1d111fa242c109800704c523364f288cca347243c37784e0a32744a41ad48a7914e00323a4c6350e9228828c6c1cf063e0aea455c8ab0019460e3b78e48a2ef06c407b51758d56169a8b7c9d3135d45b628a85191c7a449e1e68cad89260fd2614c3c70c1a14641ee4c0183aa014418582028903123c24085a69237278c48d4bbf90d60ef25a6c5a1093521562328b4c909b21342c88854969b145428c8af787ea38f2570c3cd07e92b06037855e944321ac38d49d18c6a1a224e5c19f071d272631a8686936725444cec9b9139d240634c81d1014a11e4480497b80d2089249fc221044600642f48270923b18ec7214901995a098a471c6411c8d238600d8150917f07548ba48b9917226ca45dc9e311f922de0ea80550c4a0802454c607078e00ec23c83dd0f121b0244ec7f70d0d1bbe45889008d43177445c899c8bb70f3c03584bd0c7e101a23ac69f0d42169a225c89d1c950e762fd802b043e17ec01587d302de0d121afc02105990bfe0ea86230ede080c00982ca83f31dbc3d841f3907e1fdc3d841f183aa07cc70e81f11bc207e41689176857323fc4f2890c83f307c46f081f31c3a07541ce8243230a38f40fc8475071a) (q (ReplayFast.packedGroup 6 0xcbc8df51838c76092c4bd491d9c3a076c0f88df1045608ec48e82248be7068c70582811b7a02940f88df100720a0c72286990c16000c6ff916b00d238740ed81cd03c623c447989e313ca242c4988265230638dc1d082951c8e1904114897b066a092c72191cb23f645e472482ef0be547ee70e82d106060d743ef8e48a397333c0108127036a03da8c1c1a31c160a0c7228699136a000c6ff916b00d2076c197822104520ef412585eb0c52190442b8e43059e391c39380210e06128407c516b800637fc1b481a31c16076c6678dd123060a4c14b8e371c8e0cbc3208855045208ac152824b003601bc38d871d1c86130443588710b1e115c72591cb1c520a0c16782c70ede0e44400916aa397387472587e306fe472c7228851105247de3998c9ca39738740f88df105ce1d2447a89d312820a148e58dbd071e06848f28de0a307068c70580a7000637fc1b48e1d03b607c46f881cd23e638a4173918323ea0cbc3a488f113c6242c46b82630d321a6c7228e470e8e190438e82290942015c07881a707751d260f88df1039a1d228fac1f11be2073471b836704be243c48589d313c623d415d81e11b7a182c1428e44a30738740f88df123e638a417380031bfe0da40d18e0b03b60734115823b1c8618ec42a8e3706ce097c487890b13a6278c47a893d05760fd41c58dbd00820a1471e8e45079a185c41591830bf547ce0018dff0346382c70e81f11be207341418281089639146de832f0c161a6401c8263121e274c47a81e703c60d2460840038346382c70e81f11be208b460780031ba245b48f0c2d105da0bbc6f08e49230f1dbc8d8516d80ba0a3c0e6916d042617342ea81e123de464a8b6c1cd11fa23fc4f189e511e224340f085cf2325303e0f88df1045a073471b828d0642112c71482e723e6278c478874983c245b40ef860b1c9232b4722444b83e237c40e68283050239148f08dbc800738740f88df1045a08141b481a31c16076c0e68c0f0006391c3a48e4b08960a0c1408e451b7a182c01c81e311e6279449891d92252332c091830105de461a225ce4b06d238740f88df1039a38a4173844b1c861d3431a871b23ea0a14722860b03c223cc4f28931199547d60f88df11c3a38a4173844b1c860da40d181db1b7a0a2c01c861307ea23cc4f2893106ba1f74724876f0bf6007c0128a29077203da001ce1d03e237c411681cd0d360a4431788e70422278c47f88f113ca24341318003014a0fd46de82e7050238a2607c20506d207c48fa8c0f1c8e1d263a491eb84ae22ca607ce1d03e237c411681a31c161a6c14888e713c623c457e8e1d03e237c40e6834b22520784607830923d547d6725831b1c3a07c46f8822d23b20d2c1a9912923cb048c0ed81f11be20b3c16387650ede0c047248e290c1e45b441388f7133a1e2a8ecca4d23a7072456d51a5835e0eea522ca4503922b4a8c8c6350e35332e70e81db06ba0d6c3ee91291c922276091830922f1112e0e686050fc607841ae88f313ca24c21b4c1a31c1638740f88df1039a1a441b48dbd050a0a047228e290c160b9c2258dff045a078447889e311fa242c44e8e3711ce391c665831b0be246428c9c0a7051e098a8c8c1f11be207343058e1d05ce078447a89d3135e23cc4f2893103b60d741ad87d72252048c16683091c9220ac3ee913d1c961c948b84ccb889637fc1b48dbd050a39141408cca91cf0a444734ccb83e237c40e68e1d1c52182c173822d03c223dc4dc88e50be22bde0ed82cf022a048c46948e78c5e4692469c1f11be2378401e8e1d05ce44a48f248b38ea20aba44ec32123b1112e70e81f11be20da46de82811c520b9c1428e450c161a442f481a31c16073422581e722fa078401680031bc208ac09188551c6e0d9c132890b13c624f41c5882b1c920c240a4485583b60cbc111444b850238a447889e31216174447a89d3128223cc4f2893111e2278c4858e1d03e237c41408e2905ce0a1472285e903b6027c0538dd100d20894114822b054a0c6c1978e37224a0d9c1c5835d1c8e208c41487d7226e112a2e8c69103e237c40e6826506ce174471b43698d22068c7058e1d03e237c40e68039014a0da472282830d3a38a472382e707ea23c44f1890b04c644941488e371bfe174619791c287eb38740f88df1039a079c0ef8605045a390c2e88dfe876b37444bd8dfe86d3068c0f880bf0d620a2c1b483f50be2076c1668301076917ce3ef835c87eb048c1dac19b1bc10da60f880bf03461ac41458df10c1600e42f88e1d03b607341b48515076a0b3408a81231bc20bb4473813a876b14540f88df100720734168830103ce378447b89b911ca46421b4c1f1017e068c358828b1be2182c70580a500721a442f985f10bc238740ed81cd06d211e41fa8e3d0026014c6f082ed03ce23c447b89e3137223f448588e504c60b34167830307220ed47238b851c92209435b8e4b0ea22e022ecc5790d0620121dace1d03e237c46f082ed052a0ed471b436983e237c430580390d2217c42f081cd019a233c46989d3131223d44d881e70d820b4417788230f6e39220d1ce1d03b607c46f881cd04ea09e413b8e291c8a36f4173860b0072079c47a88f713a626e44d788e5034637840d0836906be0b3c1648021002600a408a831904e21c8409d85e10d22391c28a83f50d82) (ReplayFast.packedGroup 6 0x89c1a8801b00de01b460482cf0afa1dcc2af41a383b60d7c7148e1d1c6e05cc014800304561d2447888f313c62794485893106b6068c18d83211c1637fc1b3912517f2391c14986411ba201a411448098e9223cc4f28931034517ce116826b1bfe17a42f9435f9c6e38740f88df106be39144978dff101208ac11d8e430eaa184c31d868903b605fc8a68123060205941634809800624bc6ff89531c9605cc01489cb126626e447b800312a600a4607857d1012092c5e783030602200c2ae8184901307c46f881cd1c8620243028cad03c9303e014800303e237c40e68af71c8618141b481e5186600f41808de095ef1d54309863b04961a1a4e5ce1d06c61f5c3f187dd1c86392430983030ede211c3d8495390820e54180817e928715f43e28804925f05cc01480031c3a076c0f88df1045a0c84205835b08970734497893313c626e447e88f70422083c2e6800103c90d7e0148e3703e237c40e6860b06be390c49e844b126626e447b81e0927b07c46f88029000638740ed81cd045608b46ff863b230637442f98e0b0d32029c1498263121e274c47a917d1bc2227618083928be709a400c822488970d7c7218173005238dc70e81db06b60c6c190844b1bfd068e0b98029000638740ed826904d600842f881a3059d0e2e057826886bf38740f88df10476182c0b98029039a078447989e512620d7c0bf43699c3a1f8c3ef8e4b1c920c0c41f839486bf38740f88df1047600a40ed812306020fd41638e4906361f7c1b040299c3a07c48f08df0800738740f88df1039a000c0b9802904ea0a0c1408e0b1c8a36f43058699007202941af8e430476078c47888f313c62794485893104c609941b48e37074247841ad4369805209d470582811b7a07c46f881cd0506391401c860b1c3a0d7c721823b03c623d44e989af06d20e2c458913d1c8e1ccc725886b077a0cbc8f5438b90460e5a1b4c003005209d470582811b7a07c46f881cd0506391401c860b1c3a0d7c721823b03c6227447a89d3135e23cc4f289a1126205cc1688303060239240c287df0afa0d848b9831b227a19841de88250c564744725435f86be00a413a8e0b050236f40f88df100720a0c72286990c16000c70e81cd199a333c1b4891d1bfe08b40f188f111ea23e44f189d313120e2c4d789531c8e1d3431a889d0be638f423c86c110460e5c18183011c9230a46f045f38c2e17cc21984650d82208c34283970afa0c040c2491d83b60cbc225c63b0496088a1b4c02904ea382c70e81db1c6e303c2258dff05260da21afc0290006076c2a4855d0ee606140918301059900a670e81f11be2073471482e70052382c13c82771c8a36f4305803903ce23d44e9894106be392441589ca913b058419883ba8be7185c1e6843307da0fc42bb805303090d7e3b781f11be2073470e8e2905ce00a470582791c8a182c13b8dbd0072079c47b89b911ca000c0b981db07ea37841af81a1026e045416743f583b622721b4d1831ba10aee31087b0837b1f743c540299c3a07c46f88e2905ce000c0b98ccd199e06f46ff822d181e45b43a48dd111e223cc4f189e512620aec15282570716391c31a83691c960d6c1b1831b0fae1f748d28e4900521a4434c871b0e3a391443884bb0be6169a014c1bd03e20aec12b8dff1c3a37c41168e2905ce1d2447889e30716391c1b48e4b000605cc47989e512620d8c3ee8e490c2a1dbc1ad831b0c6a23d44e989af22da374412c81db07ea0a2c34e85fb00520b3a2f9c615108a1b942de916287eb07c46f881db050a02ac722860b10521b0423280d700260b3a1c5c69b11cd0da615d82a51c5238740f88df105ce06f46ff822d0e9223cc4f28931181e000c0b9886b06c61f5c45142bb9c5238740f88df105ce06f46ff822d0e9223cc4f28931000605cc15d82911c8e0da44598e4a86d307c46f882e706c61f5c3ee87e31c92390c30a86350e9a1a1a15dc1f11be238741168bc0837b38740f88df11c520b9c0ed81cd06d206f411d8e430c76460c42a8dd11c6e029c149836704be243c48589d313c623d449e82bb07ea0e2c6de8041007a208c1428e3d1bc2391430b88291056392c72487f70ede0c243d841bd9c3a07c46f882e7000605cc3a488f313ca24c40de81db237e088c00d91ba86d338740f88df11c520b9c0e6822b0e9223c44f1890b06d2190457b8e471ba20ede34d8297014e098a1b4c00302e638a41158e1d03e237c4173874911e6279449881bd11e2278c46b890b0496390c15281db0452006c02b80691ba20da471b83b7052e391c70e81f11be238a417381db059e0ef4163876f10d60c647258e2123c90ede05381f11be2073413186910d360eec8e28e4686d3029c1cf829323e906f670e81f11be20b9c0d1c31b06b5000e0ed81a31c16000c6ff916b00d206f4714836907132bdc11441bd837a068c705828123e602946de4369837a000c6ff81a31c160cbc71b844b1c520d9c60941bd83b6000c6ff916b00d224741b481a31c1638740f88df10be638a4173874911e223cc47a89e313ca274c4a18931128246fc1528af704520c6c1978e3706ce0a541ad83891c8e1c6c42b81bd076d2bde03491bf123a38740f88df105ce1d2447b89b911ca17ac10d8af6a397076c16751bf923a38740f88df105ce1d2447889e31216076c11282210c82)))) (q (q (ReplayFast.packedGroup 6 0x17ea19fc9eb13ad0cf619e855d067d47d6407878323e70e0c4174dff9bfe1f928f5c16523cb15dc0c151e18a161e0428f51d188ae141a8e4c4b701f547162bb8c02a38719a44eb51c18f0e1fa28dfc57b030546f6195892b86f624ac8ddc9eb126d46be28583d50a3524a64f98928a3571f2c3e785fa8a5f15dc29751a593f225a64e28968a2e71eb42df884e82af0acc0ab832aa2631efc1a69130a2d70ad40c45149828e14ba894c56d224b195c3f64e498ace13ac2e54e3d8c761a22710c0ad0055387640c884e9bff14ec20e4de18f92200a667c6750bf61b1440d884a999718640fe44998a1615842e5851d09920f4c24c4cad8b7e14ba607c5a5109d24b64ed892c98171f1c3e185fa939b274c4e64c098e2612fa603c81f103a17ea601c50d0b7a14ba5ffc50d0a5d2fee1ef852a97f314342954993932a264a04ec123058d026e04d800f0139242e33a890a97ef18d430991ae979f1bc439f4bbd8f2e1e942fd4bbb91321f142e287930f3a205c43a8ba18e161c3c2fd4b638afa060a42ec6f910b92cee2be88fc94ff2cec0e48a7e95f315e433f8806943f27cc4f849ed8b821b5c42849cf87f611224e5c9eb13d125ce4f689450a3d25c64b9882f13b627b24abc41f12e227ac4ab49538afa247a4a2c9db12e524f64f4892f93d627d248fc1610305247631a8874921b45244f4490b8f8a171433585fb103e1c2c43a48fd82ca060a47ac50d0f461a9c2fd48eb8f261e742fd48e793d623aa471c993132a277a469c1650fa20d0244ec80d105d20263d387498aea200a2f9c1970369078e02081e28ba316f41ef852c8907020447e89e31181112e32286430abd102e354871a876b1f4443b439b8c021f6c33042cd8be217d409382cc873317d42f4806304490e5600191ab1c290d7e31085290f710d3e3098686859f185434341a38af2200a014c3210c5e47e2001c02907360d7c714874911e6279449880031c96068c18d8cca83470e6c0ed835f1c521d240018e4b11ee26e44728e1d03461f74724876f07ea0b3c08a88d283470d7c714839b0e9223cc4f280031c9624c48f281a281bb1f8c396866080070e6c1af8e290e9223d44e989af01ba36f4001834f239239241fa8de103422d2a1c4c6410e350d7e001889d03e237c40e68de10712392c1ca8e4522fa23cc4f289a106be0d3a1b4c0b90b4d0d7e1cd80030eba390c1b4835e872b000c1cc438980060e4c1cd8e1d0606202472488f30fba279449881a39c3a44a41b140dd83b6000c0d1838b1c1600a41cd81f11be203747238389015637448b68dff065e0e5206ec00303e2037415682a70e9a095a06ec1a303b6000c1c58e0b01ba38a4014839b03e237c40e6832f123a19041de8e43045221ac30283690036392c0f091e5059e23dc6f085e30eca1dbc4dc8e49139e1e2c3c68825123e39121c4c1db00060e2c70580dd1c5200a41cd81f11be207341c48dd1076e0a5c4878bf713a623d4404438980060e2400780d48713068c0ed80030716382c06e8e29055a1c9434d8029073607c46f881cd01f212841c48e450c16078447889e3136a239c6ff832f077a215c381862904510e260018e1d0eb21d547258e430fc62ffc60583031001037606e8e45073600a43a488f113c6068c0ed83b50816391c34d88e71bfe0cbc03483888817000c3a382ac876b0374722839b00521d2447889e31216068c00181db03e237c40e68ccf1ba2029c8b68dff065e17441db8e470c821d1c114871d003601bc16784c10bc6120c374439583b646f206ec39b00521d2447889e31216068c0ed81f11be2073434c80dd0032027c055839504c5037600180dd0d3207c46f8860b073600a43a488f513a626bc00184650d7a1c94156439b834638740f88df1045a08ec6ff891d1c850e566e88297051e391c6ff8641065e08a206fc61b109d037606e804b1bc244a40bf819d15a9036e06d801101bd0cde2bc855e866b058412fc57d030906a632086a916c608a20d1ce370006076c0f88ccf0352097c12b81a31c52301c50f83671c1609ac1348bfb2386006400880b5074e0cd48aa8ba0834738dc0d4825f0456068c014800317fe387472183031c921f7c01481f11be2181419b88f313ca2684001834f06be2004605435f83e237c430287250ea219843158e46869f000c156433783e237c40e6880903ca00b401e8de10246052212fc22b0052000c70e81db03e237c41258dff0642102c225825f1996392a12fc0030eba0ab20d4c1a31c6e000c70e81db03e237c40e6835f045a08ec2f98dff1c86382c8c18dd10526029c19b8e2906ce2be412f834f121a27944a281a8866f38740f88df1045a37fc11d8e430c760cdc001893d1c8a2bdc3aa86130d1215e41ca830310060e664208398866f076c3b983372382089a1cac1db072a0e6c42388030ee60cdc164439590820e521afce3706be382c00181db125e102c14a83b511c637fa497c00317750ed6205829307690d7e1af8e36901307c46f881cd06060c047248de10c1e00f40f2435f8006076c5dd826904d6102c00c85e9044a37fa0d1c0291c6e0d7c71481a3125e382c40485f3800638740ed81f10be637c2497c1db1c3a000c0f88df1039a33346678367177a08b411d8dff1c8618ec8c18dd10526029c12f890d13ca2514497831b035124be5de81db1806) (q (ReplayFast.packedGroup 6 0x1f341608776a57b161442c52bb8bf64ae622e870d097d4ade4fa89cb23254ad634985ff0cc64ace35e92b1930e2682957c04501294a5e010814882d305a494b52ad8d5209b2915c3532455483e90792aba47e213a954c04907dd4a9e3c086571bfd257e0b7895ea54b452c28d496192c225d2947c5ab0f0e4a3a951c51d0cd226342e549c7917a271a950c16700554a7e3de929d901a216a94dc6b70e794a663248804a52f0afc094529593061982949c62107e11ee622b84be8f671ee42f187b2a5231814890528f8b96452c28f528d82ce04a2945c6a70e394a2607084a686df0dbc4ae525f902e21e2892c893224922d645a897ea49f1f4443b52198c2e0fc28c9c5bb101e0e144175157a2ae1f928bec6b70e7545a602a86250405455e29d8418a2ab1c4c667c81710e93026934887493e7113c2524247860a091c1a149eb8b0a20c24f2c7c91009278e1fd844093b70114024852c93b305bc4e9c0650abd27161f48bf892bf05a4015447b88f612944b1895e937719ac66748f58f2a23d24dcc57d249d221e4439218936b171c8aa490b9132242a4d6c1db22ad26a617b925e933713e460441e38c22078a384c1d70e1124fe0ec893e916317fc458438b84ee0e2a4ccc1d90e1109be0ec826e932b073c8c941a983b206a24c4c23722d109ae0eb826a929307348be42bd8aee451a107c1cf041d074e0e982bc8427073c1094217839e085a108c1cf0421098e0e8826284cb0744132426183a209821ecc3c707b10f6e1e383da87bb0f1c1ee41e1839a07820f3c1cd03cd147e285851e8a37142c28d41e5839a07920efc1cd03bd249e4a4892692fb26544be48af932a22ba476c99511d900364e9800c918b274c46248ab93ca22aa4a6c9e5129923ce4f288f2930f27944d64961938a2582484c9c5121115064ed8540930b276c4ec48e993d623a2491c9eb124525764f9895c926b27cc49a491593e624524a3c9471375260e4a389a892ab251c4aa41939312064a46cc98911b1231e4c488c6926726e449948e5937223922eec9e30bb9229e4f188a69303278c4da48d793c6235a2eec9990bb925fe4cd85dc8b1326142c4497d930e16224aec9810b1123a64c185888a8325f42a048af92fe150222ac95d08a9064e4748192801b22bc00652878c5a08560e7821483e718540f95285804246b25fdc5730b7a2fea941c161036914ae2df852a923b171448e52318afa48c22f9c5c70be502760ed809c985300fc61443b783a20eda4bdc1d712f5457e0ec915e89ab188c26a517983b645e245fc307117d0bfe18382fea50319048ac472183b21c82101c1d5040508060ea820087db0f341f643f3879a0fca3bbc5110eed04a6289812883fb07540fe41ff83aa07fa0fdc1d503f5089e0eb82268453075c114426983b209a2112c1d70449088e0eb82228443075c11045338a1a14ca296c50d0a5914c6286853088c70f4423143ef879a0fba1f8c3cd07e113062e184c0880f0f3c203427183b209c270ac1d904d509b60ec826c8987170c26144bf8b8612fa262c5c30989131e2e184c690fb171443e48758b8a21d243cc5c510f137c60f88df08007000c70a42cb83b60b2a163c1db058d0b260ed82c8a247076c891527f82ca44fa0dcc5c7037106ce2e381b2836b171c0da48778b8a21da43dc5c510f5482e40b920aa3b707648ed518383ae460a8bdc1d922f50e36139838ca273171c89c527d82be060293dc8031002483c3e18ccea4f315e433f8804a4ef2ef440041bb8b8e06ea93ac3fd0abd49ce1ea841aa4e3006c0a7526f88ae126a936c67f0ffd06de2e381b6a4d7010c049452b8a1a1ea4295491d8f9e2472934c7a90f322e82933c6c52355499631b868aa4c715740c152618b860fec2af525f85e20be47d7525d8856157a92dc16d068145be358849e92e71e244b9494fa2de253a92cc649100d25ce28585bb070e25ca92bc97713dd495630c8688a4a705940c24973905e04d44b95251840e4032927c7c51006201c3cb890aa49b470c3f5524b8ab61122924c3510f7e1fa2923c7bd110220342dd83870f0627a4417524593ae1f92921c14723d548a62699228a48313ac39f4ccb83aa332a91fc81b103217ea91ec5930b4a214a4acc9db12b148ee2fd88eb0f861ffa477c94911dd48e63f689d513e327cc4f8885aa46f1f243d08802a46b0fd4402493790220e943e0885a925f24bc49b523380e644fa918c7c9100d48be40883a522d548b61a8922b8f7e1fb28a4c57722910ed62e383b907691476285851ca4530fe420e52278e8227644ed89c0995b15d46565225900e18e42af5223912a48863e28802916b00344c488b4a2931eb48a4452f8a1a16fc297521f847e37e290ec50b0256147a604c3fb1811486e2ad818092ef26544bb48df9292237a4b1c9f312c548663de9218981b076460652198df21cfc42f8a1f137932b62868caca42f142c2b281350f0e16dc28f4bfb8a1a2fea2e8c50d0ba1485632e856d00f20fe426b841c938727144e152138a96157440152118b821b5c425520f8f8e19ac3ff520d8b82212a295c3e50a55482e2e288950f8a21da656c79f1959482680484731ce9452628685bf2291481e2e08850a40b13e48a152038a1a45224f4c7e9067f0cfc4f45201a3861fa28ffc5bf10a547f622b85a6a3f7168c24e51f98f32) (ReplayFast.packedGroup 6 0x221464e47198c6a170c2e2869d0e861c62a13c17900f950963178212a84707045c3542187820d02a0fc6cf0bf550762078aaea8371d3c38f5419816a1c827fdc7a71ff52f5e5f0838517ad505e4c18906a82b2cbc0e28a56a82705d456954118c8225eaa07c03903bd14fe2be880686530ba41768fc8864f0ca429f8326a81b15e42be809882e305ec0b8540b80760f648c580c8a81300cc890540780de01a426054058c164ffca01d1810d795006315860527164ffa3a2c69d0c821d1425b871ca7ff00e489053fd8862104a9fdc5cd0baa1af29fcd3f91e660bcc7cd53f985ba0b6c78853f78df6136425453f58ede0b2a79ccf391e8a3ecc1709062a74f010c9d34f39a7ea3ce41768fa2a7eb0b5416b8f14a7e71a7437253f19ec63f7417690b8a79b01840bd93cca7df15d42df879f17f14fb63888401097d4fae2de845709ee1b4c1f48494a53f220494f52c38b824b0a9f4c4370c2e01241f94ffb8afa051c6018ffb0a614f9e309861b0ffd4f9609080b300554f8e2b393e18b5e172a42ec81110b94e8603493a0a7bf1efc32e87eaa7bb15b432b915693f3136437b853510b214dc29d85cb25be129229ac9f913f625a44c984a50a6a172a9edc56709d6054a9ecc67b10094f5e3b4918c9ff71f240b28e1f900a0614700c0490c2e10dc1f84df39c023ed47c082331be5380670f822d0472380270fce1f045e3fea9eac9c313214f4e2df85c115c14f4630e862110994f3e00980d6a67f1aa499f53cd808a02629e5c3190246472a9e4c23103c1432600880210295411630f81fe96ef224c3f44b6f96de0dd41b2903c96df43241b5904483fb188c0fe40fd8b7e1ea407e8bf896db224c555cb6d03922aaa572cae50fd929d60e48a7496cb2d945bb82b516dd4f1e12781faa78b1aa470a53c3804205429e0c0ad272603525acc89315372a6c0e48b589e774f0479d8fab05e23c3a79dc2ef05da3cea9e0d06b1e660be47cd53bf8f0e49329dec61f03f94eee0258150a773005400b91aaa5eb190497a53b783922b5a9dac5bf0da21ea442553b3839629729d8c5ad0b954ebe2d684e50b954eb62d684df0b954eae07a80f300554ea602793a78156035a9d2c05100aa14b29d1c5e10e394e8611487cf0c8221f2604c8511812213a9cfcbf917fe014c0a4539da47e4c529cdc00f01ad44e6225822882d744e40b581bb136a168c9ccc403098105ae2ad816b0982117e22f802a8ba315cc2e853978ae611229cac5e90d094e4e025804f0a59302640b92671811454e9be81b9036e05ac8a95391a35621ea9c7c80f105d4e3605580f8a717198c9c4c98311f54e1e4088152a70b168424a5383a3d2084a9c0c1c514854dfe2f887b4a6fb06540b381b4a64f4c9c1ec537b80564a360ca928c82b706441c1880f02b54de62e093778dc621429a7d217026a0e0415a934ea6eb2c4415a8b18a6e7198c0409371918e269a9b7d22f125e24da9b6c88f21e94dae25b8502a6d313349b3c44f09514a8636c8850925705ac950415b856a0e8c495815aa6cb4d947b4524d8aca493428f5365833a43aa898c80f0d6e20c20adc15b2261118e23185a6a6c70ad41d1838320dd44c61d1913093d3223c2d789e8a69f4d3c17e5361a2fe233a4f4c78313d105c608f8170a6bf17ac3da5271801e49c29aec05126b7188c10148878cae221a21cc439084e157a9acc6390c6e157a9abc5ab0a3d470e8e1851ea6ab48fc9a1c6152685054e0a985ca878b171c2e283c494f716ac90049e194f627829a9c3d50a394d4692b889c8fd31fa4572c8e30b9529ee0e581c515c9278652881c314f5249e49389e0a69f25dc49249e993d247d29a6c09102ca45329a5c7ab109927c636b914082a727c44c5414d82a6004c0a65349a5be12aa9a3c7810fd14d1605a802aa687184c426534190220ea442d533b8f424cec426533f815e09b299ec4f7098549ae031926aa6771d5440053398e2612fa8f9c78923e54cde22b849ca66b18d460353338c6a18542fd485d87522172998cc0710e94cbe0268202a65b19cc33e85faa6571a742fd51f3901e47ca4bfc97f23da0f62994c683100d4c9e4aa88faa64b1c5c38a85faa6472ffc5fc884b028a4c8630e83f0a63f00ac98ec19701e606ca4b0c4070abd11f62d9847d12c2146a98dc615226a4c662f587b0a62f18841f653158eda1ec2989c163012d4c4605580d4a61f0d343f4530d87f612fa985c165030d455e4c2895922ad4c26044816304bd499e3689266a60f013c1f753058b46126a981c04f260318841f952ff87f227ca97ec57d25f71a0440352f98b56158426f83d525454bde1f9861d093549ee44d927aa5eb01a411452f38cba48b2978d2cb10a5450627b91409bff01e432e8dfea5df2264976c7c5100d2d2e358874095272a4c0e48b4aa5d7225440b92e98f8a21d290dc54724354a763e0929ca5cf19ec2fd52a792b2261495352e588ae131a971c62515c1458e189916306314b862ae8186a5bf25a44c852dd82c2061a96dc7c305914b661fd8502a5af0f4c3bc8bf8a5ab0ee40da52d38dae13ec24a92d18b42214a4abc3d50b66255c28e5201a402147a967c04f07e14b360b687d107720d02965c5a109394b260248094a58f1f441dc887ca58b017c04a52c3a47e169a90ec77924394b062ac8806a57f0124021849e8583))) (q (ReplayFast.packedGroup 6 0x55360b28091229d552e3d5879b0bf555262b685b307aa146c3ef8418aa8f247434255458dde233aaa1c6590fcd55064ac8418aa7f434423c8e9aaa7b195c22a553b84ee40a28e7c3cf239d2a265448781151d54be91f952ea5af233446147ef930a25643f792d7083131c61ea8c70aa731f4443a55378c261a12241c98900b6120aa9ac3190c36533aa99c781105d54c63d486df10a54a8640b8897254154be428884f0f3244caa96c96912e954ae02694faa633177c98c5529a1460bcc7dd53f9a7f23ebc82f82e11e7d549e11484010c82131a2f2c5e50bda1a1aa92d3590d0948062b292008e9f131c3a784c0aa4702aca90c05f01ed4b8e02a92e2aa3f197403c8e4e962f0f5458b45898a821622a8ed3d107d9546e0288200aa3310f4346551783d20c629e5d3cb0629545605580f6aa270884111806d089502ee05d8270a9af287ca6b55118cae443290cc42f243147862b291e0896312c42d3550f808218441ed91ed11f2078a88bc82b222d53d62a585490686537ca7a550d80be024aa61c80d29855236311827d2919542e0ba8f50aa1309fc37540af84ee02baa83c621009e2b82198c3330662157aa82c7d110f5530ea61929eaa0715142d35501899a4ec2a7fc61f040502be05780d8a9fb25142c454fb8c460802a7cc61b0f5d53de20184c6a353170c1fd91a8a9eb086401554f38ad216b43c392a4a9e30ea40a946c98d9217ea96cc44725b21112987c7bf261d53be12494ed80c6025a952c4df07aa4a942e554eb8986131c1fd8506a6ff17849bf4ac389be2b0aa74c7870a3d539e4ed8180a9cb003c00880f6a44f489c3f6502fa13e40bc1b59066985f53943c18781185d539661a8787192d49f62bb814124f90d3e1a7861328f9538e2a18551030104a60af8128a9c3150c2a88182a4c7152493154df83b6075c1a154dd8a9e14448d68342a9b7017c0218096a3834154844836b21c546962b291c0810f27d48dd837a810b021400080868fcf1f9c29b87ee90bf217c8d29366a9b30c64189876f239552ae0b1808b03014d4e2d99352a89b075ca2653df86a24f7a898c5b9226144962b39124a5a71704969528f8ad24a3a4abc56312ad26e644c89b8a7af1a8ca5543b187660ec29e4c2d927ad48ae0b381b28ae318149e4432985e20ca222ac57124550f2e1e58454a99b1714a66529b8b564a6a1bcc62106f149ae124926a82e301840b853c7808e4f1a96ac16d25a9266e2e2899a83c707340f1470984f21c224ccc27913314d76188935c8a5715cc29554d78f7a216a22fc4c50986100c22f54d59c9213ac4c889c30e81534e3e787cb180e2e8443c51a98a1a46a2252c4d307f21292a68c065084a101a23dc44f08f5533e18c83130ede1ebaa66c50f079e15f4a65c7c50abd27e640889f8a993427c7438479213142fe3d0884c9fcf3f9c85f82eb05ea3eda85fd09f21de0bbc7e24fe7a17e3f9c17390eea98f15542d349718f1225c2a62c5610b6a1e04447897192e2147aa61c9f5139620b2a60c17b0abd52fe3de9386a97b3cec7a482d51e3152ee12781fea973169442848ef91de0692a57c7d1295d52de51c8889147d52d636c83911099523e128948ea8f3222c2fd889328f152ce2ba852ca96315f428783cf0f9252be0b2855ea8f328e451f8a0b0b8a143c3e283cf0afa157c0b094789417282c0e38a16a95b05b41a254ab84f21ba2a54c7a10afa488a7dcd4a929563ee416d90a0a9570b541698fc6a9533ea483482e720ed529e850831f201509be057826ea94b226497446e5a7e61b9434f8874a53715842e549e389d24a6a2c3c4f913c50de629483f286ef0de42c38376a5cf19c497352ad816a4ab2a51c00f00320362893c04f0c3a449aa11d4231771309612a82aa93c30d8c0b989e098473094444888b1845528661088891839527e31d82430c3207fc0078224a70307040e19380a93b328ca4dc701191d52461348e15002252425a8c0b504d12a5654a81c916a152666598cb5910a32d21c5c1d90715525e35785fa9313073c4c4549580c6024aa49d3890cc141160269044a92317840ff548f8c32523602681fea91718ec11154898d022282a43c61904a6011c0ff4227849a089aa42c8f92907231c03e5481810251fe46388f8a8fb17a4374547b887a025aa3cca1b0382285aa3bcb8311122e1aa3ac1c715c5510ea218bb89203182448042278c76018c113546f8d32098aa24c1c1170950fe2e285c728de50fca244c278c82088a612cc2711263092a39c13f02d151c60348220a8df17142e3944918d72ea41d98c6aa8db08ac157546b8d261af21d8c3b1182151a6251913aa8cf22146105465808a025aa26c63b2899518e0318224a8c3018c110545f80c6517631d8224a8b7165c2c592a0978b1be437b8bc4978f2f1c3808beaa8b30404063545781fe016403e5455a3d250c21b7c36d06dd31e62b38c78a8a35144a29c1c1038a2982a28c5c714ef2cdc0e48a76a89f4d84063544d844a007c2fd544b87620e945d454498b8a171c6098ba307563082a23c1c11769511602d9424a8870e8c635544181960724066543f874e0ea45dc543d8492018ca1dc641044950e614980a704c550de02d8214a86b017c07c54338c56198aa18c05d053a5092a15c693285550be2e285c7078150b6031802aa8571ca441486baa853) (q (ReplayFast.packedGroup 6 0x2d1a989c183262605fab36c1c9149959ae0e48aa292a325441ee4f3d9e7a0bb4170906c9e7b3d2c16a8f3cacd3045c09b5667acba4b642835665acca599c78d82dd1f59599e17982db1e7959967e58f5505c241eab31ce33082a4362b30c3fd088d597e1849122acbb15e428347b18c2a1fcc3d8565b88ba131ab2cc01b004203e24bcc889193d23be4778978acaf04840cc565588f25012b29c5ab0b5a16c45c75651a8fe078a572c56915c9593e05a8270ac9b22ec48d94370bae074ab25d3e5036959262b486571c92238c3f2564793de264c94d53e5830e060c02f804527c9591602396438c320802b20c53d065958fe289850d02a1539e2bb814529cd58f63b782c8a76b205c44b83b4a3f316fc9da91f91095546e188951aac77016401780ff010158e62ff862d082e1cd433156378c0626241ec9635929a23fa901c05f012a428e00880f8a0d715dc9014fc99f923eac83c82e720d53f26b1a8fc905aa428ab1ac2d305b63eea6acd5ef1ab14af64b18a1f257919d63e387c30bf623ac33a56338afa200aa59c7b729661ec2b18c0370342031a788c0a101950266031824501310b9678882e51f7558be22589609c2b1aac70a562d872242fab15c5bf102e212a7b9cf73218a0bb47f556298a1a14443db5627877a5882b12c7d110f94af625584a90a764af2b11c7d104e21aac43a562182c206e2b0fcb6103822e92b0ec02f0bfe11e4b0dc41507b1586679f8f4905ea3c42b0bc7c511324bf24f4c56913d158560318249044955de3a68874a98716bc2b487bd111a4a7c0a994c313ee1cd4abb561382de0d02b08cc1f1122306a627cc4f1122314a513ca272c1f05943e494deac1b2eec908466f8cf219bc603560b89f619fc36b8762ac13226c57c560798fe221464054ab803a008c07b49c58f4615d44e253df8ada4f7a9abc56126ad146e2b0851aa6a7158c9a9522b8af652aa356c195245502ee35680ba893316ac24c53c18a1a4f026ffc56d1bfd4a9e2b192a6a64716fc99149bb913626ea9edc88b27b52dde2b48b7694f7159453d51578ada455a4fcc88b13f1581633787feac07116435756018ede1eda960c547258157fe55e888b156d57f612582aeabf74fa402483f30c422012afcc6db09f6126aafbc3fd088157d632d94d4abe71f1c40349718b5e15844b855f1901a20c2af7c5130a220b2aaf6cca11122326a61bcc37111630c2ad7cca31116326aa14d429194a224464f5429911650a265ccca3110a3282568cacb11222b4265ac401098132ce6598891196932ce659888b197153de22b94f681d32f040748bdaab3b56bcace8c7aab5f13acad74c038aea300a123c7c9062a200440186190a9615e41a182471c7919d633a8800aac3170c22b84f72ac21ee2a74c56929d157a633b95e89c7703fc71d55eb874e31021d9c3b3253d57a633685faabcf1b6c24d849f08b202ec14582a5116d0b06160879b0bf61eac160533d8e264cf2af2caaf18ef136c63b55dbabb62abc2788c7aabc718fc38e5269902e225c43a87130e1e1714286857724d2157c00e8406abc3127424f84570a09577e27684d3156557760b29420abb713b4aecc4eb156d575e2d7889cabab1b5c27d8494aba714443da55d19576452455a55cf8dc6214aae6c787261d53a62d594e8a5a3127c24d852925a1572e486883092a323944a8451b8b56146aae4c5130a22472aae3c4572ac2131aae2c4db1895570e22b84f709354cf622b933ca3fb170c8fe55c187d614b2adfd0e310564442adec94d134156ee03c841cab73115c27a930cab6f1e1caab55b588ae266aad9c4f70f715676275959c9c87390c7ea822f202556c632b94d4ab5f136463b55ad83822852710c55102c63882ad5c4010abd550e0298442a38715a42d587872386550a616cc2d0702318aad4c811247148b632c922cab4f057c09f8180ab4b205c44b89ecab4715044c754d3a9a621daad0c4eb2b3f139463a559d89a63232acdc61d15c15666019860b03c9565e0288150ab2b22ec10955938c1607821bcc05306f1564610c8070ab1f151c26052e18a924b82ac6c947120d535e0b283bea483195c9204bff8a5a4a4c5ff52398f7a48e2160c2c10d96214a58bcb17162916064ea858129ad562e47981e4ab134f5439f4133826622d2578cae901d22bc2ac3d3d115c147fe3d691fea423225c40b9210ab0b256c4c8524786ae491aac1c61d0c362fe2ac0c783261d271e37d89c6aaff012c0a5557d874e3082abdc6570cba2f72abcc1c116f155de4c287e4a55f0d5c95755758eba22929a3c05f00554bce2b2934698e315b49794b95806607925c5cb9717160f545ca4c6d98da31c463752f7a5ee125aab9c57123d24a1aab8c08d028605faab7c0cb2adb465c35e556b8ab6061a56acad503d22b4aab4c47915b945be05f916eaacf18440f3556580d203daa96c3d52a5a4bfaab1d39301ad4bfe26592fea3c316d48f052af8cba1f9a938d271255d55862a685a6aabf1ecc2d08591262a0fa430d84948fd315a43f449c78e7e271c255555d8966157a15dc52d05762ffaaadc5db0abd556623c84188fdf195c2b689850fde14ec89451a1899a4682aa1c3572a85554632c865717b154b6a969550aaaf0f54aa85555988e0d445ec555395460d3455255518aca16cc28d52758fa649d2aa7c61d07d9) (ReplayFast.packedGroup 6 0x3ac2364c6d50d9132964478ca4aedf251c489430b8f921f4445141fb80a20c2c0fd576d85de2e52bb5c111082e0212925d14d0af6492abb4d0c105a6424ab23c27329754e6e24480d6a3e716bcb2391f2a14702ac9cd938c9787054457fc00f21452ba657f8ae900ee2f0a57fc07500f22bfa95bc881253e1e0495b5767828e4792bb2c34d21491e263c49356a41f483c1e693eea41f15d490757638b8247f2bb0c79f109d4bee3e492faaebf12cc38f575d8b461252298c1470a6129ee3c387bf069a29eabadc05324315d660a38c02aeaf024489f575582c20ef40da51e9a3d25022a82c3b92a095d4e9d2935aac5f2b04b17492f83922ad2430c7c1102248bc4978860aea30934a2f49f18b8227c27fecffd1ef20b8c7f7574f87ea0d0ab2fc76f2cbd5d362c886aeae97058c0c3430d8f8e19ac40341fd861a07f2aa0c55d225e02448a8914ea4f716fc2ba879f24f54d3e3c3834d269d259e4b387db2a81002e01a800aae931c2c357466f8f8a15e43378806ae8f5afc6fe53358f8a5a6499a8876ae8b1f14b52853ea41f4fbc3cf85bf27a2483aba1c223184e1f3c6675741925a0c9ab9fc4f926195cf62f5868aa77f04d42db93be981316fc40b8c08ae77184c3a186e6ad070b64b4140eb851e017427080eb11b22412b9cc69d0e8e1ba2b9bc48924315cd624480daae671cd43ef8417047e199a77ec62d046a01741478efcae6305dc0188082a82f18b4a0b572f8c56198c4cf88bb05222622a0bc663282e1382b96c1512e5715dc5fc5729a4c614fab93c76111495c960219310ae4722ec4d388c9286e19941a98082ac9b045cb264e3d849638f2b90c5c5114552ee02394baae3f0124990571d88e2043455f571b8cca4dc40415719ab7a199ab8bc40901294c7eab8802a8a030584ab896e3030e060c2808089027e4c7ab8ac89525d94ca62bc87c926515c4e96a85a5258d46e6495855e89af1f242be92312372200a255c3f909ae12aab50d6a12535300e3d38c02ae23006406b570f8b7e169aae3c5c12b8d47468e884c6ae1b02340c2570b8f4e41aab84d3590d115c1e0458446ae0b15e440357038af24982b80c15f16c54bc62e086e325e15bfe2bc8448adfb12249d456fb896e1c7aa8dc6232a355be62af842b030d586e0ed81d70679002e301961a800f002c003831f03a6175c10a56f78216509a8f3c10b23cd59e6317869b052259e2b7ac8bb187613842ea8994ade740f4803828f1de55bc6b788f7f046e390ab78c1dd047a390a77ec213282e19826e8ceff1ba2105477e5049a092105470556ef8b7a0f7c24a56edad4a1d8ab75d0f320860a44806476785b21d9ab74c787240152263a4948910095b9e4428abcadcb1f242be923110061854b0056e381224532b70c15f027e2d8aaf6d5ed111e224c64e56df856a0d2c164905eadbb140c5fd8504a1230b5484856db803a008c07c56d98a2246b2b6bc25502fd485603194649c7f38fc90a56d582c206ca4e3c0e7138d5b4e05b80f8a317462c06656d1882a502aa57c5c5295d5b3e0b189d2ad9b30bc6508c950f1230cab65c42900ca101a5cac60f17290e8e6098ba307463042af1c55f0d4e578ab64c16502c20eea710c15f1c41495e3b082ac896306bc2584e159c2a4f1443a51e18c6e4d6421983f30aea1a3219bc6890d0e1f2419b512da3c244b486d872721b9478686f90e70e6a43b28c9c7812326495c8f056c7a14a3f2c116900cad8b1d34b5256c3832e06ca88bd11722355b06b6087e30fba43a2b60d0f50fbe43aab5fc23904663deab0cc6350d3a51e2a94d005045a3f024d4d619135254a2b5ec2f51f355aee16f8fc8a6974d2c16c82ef1f394d2e7d782e320bd332e1288cca8da31b449a556b98e1a4c32b5bc57d26511d9e1b087672d050f6e0188601082a14641ed95bd0cc9085e003825b042d5ad6019943723d244829e3c27b278d440630593fe9fa344047eb86091fa14406308860b22015ace4b18a1f13e614ec42c56b191161ef4b2456af82ca0d02b56c93d22615aae48693b0810f0ad40438936a01f499c3a38cce9b1f363ca89900e86f7203c1c2818f06f558b636c889b2c595aa61da964b8b4a4b52b10d64b2c415a9e0378224ad4b242c40e94a493d31efc4f456a3a4fe2cec0b2857d0f8a205c44a922325d248c43c9879d07ea18d42fd8343049a0e62b50d2bd13155a7e0b1808b229916062b487bd1116195cb2485810fc91b4e36985fa97ff276c5ff569d8c262002441c80d11062162b4dc0d101a600aaad4c3a92b5125fe1e3897e87371ccc1cd51a3a3462652b4cc7c510f55a5e435871ea92f143c288859b0b3a525a3c8c60d0f21471e30b83f2936700f4179942a8f2314648e389b30f215a563af84390d1956bead7889312f15a4e0b2857b24e950ae305942aad23251c383568f8d320992a15d42b2d1b46040f35671886e59c2b45cc1f111e3072a2ad45503c95a26a298a76ad0f006400880969eb3010401e8f58ad0b1caca3549518086456a09dc95102755a0e3b481d2ad03183c17c803d03c9594601a9651010159fe05383b701de2364488567d8c0a0792b26c31f2c9959ee11681e4acf3084c0038262acef05b4b1296758b4a06eab39c71323564cc2b38c6170d15473e2bd91cf0056022c221566f9316287c42e4b4780be4e32546ca8d0392))))) (q (q (q (ReplayFast.packedGroup 6 0x260c47c88c7045a077428685130642336c01c85d70b9a2a54660805b021625b403e83a719f12a56288850d27d234ec3168a951a72240c20486630cca1ce439a87d70fbe350c69e8d41107653e2481c59b0a1a16344814a959a661674286858d08620fbc98084871a8234f41458a2190a620ac54a45cd91f2231c1908cdb0bae23ec4c1802d045a14342e68b1519824fa421892a91a764c041f984870c5a35042ef85e11a7a1f7c1cd86611a861c943938a211a7d2c5601c822d14e7016cb7b45d78092014c6608cf900b6042c4b645cd8642336c01c822d1a7217340248053198233e402d810d12d9173669c8cdb11f6260c47c88c70b3614342c685cd1a7618b42eb840912074bdc1f745d78cc6199439287390e6a1cbc3ef8d431a7a34fc6a0883f0c360a0c8d345cd8a1a4fa48e38cc10812016cbd1432191f6260c47c88c7045a143402785cd1a720c8469d93e9238e3304204803300b605e404145cd809e1434b9b84891a76541c1f7862d1a8210243ef8664864314348938d3d009e18b439a86630cc210243ef93011a81074e11681e1045a1434190402d845a0814286854f0aa20d1410781d311fe23cc01683218c22182c69b8d3d224e503c66d402d83a6240c49988ff11e6153c2a88205068a083c69a8321045a1434289967b005a00f467c835b074f05cc0a541d38a9e15441028345041e34d4190822d0a1a074c48d88f1074e4a1c10a8d3b0b9a59ec02080331a6e4fa466043a7845a1434000805b2cf659f46608611042334ec9f48d36841f0b4416a95ef1a5d074e69a80291a7e0c842a78551040a0d14116859f0b3a166c2c681d3042250dc14c8cc119de2c54a9191c919b634e40878a7303820e9c52f41d39a6a0c842a78551040a0d1411685d72f7634bc0e9918d0012083c1d3859f0aa206d45d357bb8a9e154410283452b914d1e021850f0a2602ac9a357b999fe05dc66255038a86540a4b6c22f00660bb40bb94852cf513ce1ec896d09e55ede0b282bcab1b18bca18958d0e0d5936b2688c0af6b128ca18890511b203ba9c5c62b006608f420b938b224142461779090af671d842834d9388f2364abd8c61b2c515eb62ef85e10e355c762398d96995313b42788ca8a023081c32e9010994b1f5c4448ca4a35f158c8d751078ab221cc25f4f539ea63aa48818473220d5af6208971cad77170c2a684b90b4d3d4e7a9911108e23ad27a9c46f08f23aba748c0b501ed3a2e7468e8b1d2126a61dd953907810ca64d497ad06523c4c1778f52a69731fc1ea8c969f935aec9a58fc89d1711bc74556bbad765af2bd7d5e10a0d5eb64d4832905ce0bac78c547fa8fe020abd5c8b90d815ad631796b484c31a6c1488260af53078cbc990d485731a6c14882b8af4f1a6c14880a50573511415c8262af4b00bcbd1c10d01015e8645188a10fee214a8eac7cd23a95e7e091814aaedb103c99355cb8b5e572aba4cef1207640148b68fc0ae774c9497555578f02555a508c12b25f1280650081c914215ae61ae831b239559fe05584b700d203e2958c5ff0c5622c49588662a6d71d4c9b54791807e1e42807c897201d592614b967eac6f00d4b1b54c3901a530ab0dc8932c91470e44991c2a64f01049935457805e515a907c89b241d21861d28860ac1b207cba44e158fa23852b05d7852c1927a61a689e8abaf182c8eb55d59136582a79dc5ad1e75537628994dcab9b08e4bb655b18d3a5ceaa47c2f312914b4622e96b88133011c04c47b18ed61ec28aac89722a9411613e948e85130a2482249c58b7a2712160c5c105810e76b0d839ca54f16fc968488d911a4a9a991c5772645562e44995b0a9bb1544a6e49318aca57323b3c5c12ba90d8644295d6800b1f7c300876706c20014ac58930af3b1cfc9ea929a95830f14114806d15815e6e3e3863b0a7d5e660bb8082af2f1a64052894b23da255461d89b111aa0994360838501994c9e308932703c54e5e2be88a489c7138c27786bca643013c8938493272e4c82bc9c60b22415706ae093612201570601c84730206032a9dbc86b2df53eee1818f79824e45e2166c2cd0d4d2b7e7de8fb50fb63eea52ecfb5046e3de2527ca5d149e072456f4a5d83965e4a524d3b714ba29229dbd3b714bb072c0e38a5c965316f4ae04b158b8e169c2a881b4959313345644add961e2b7458a936f16515e563059408af27071c533579195222214547578f82ea0d6aa3acbb717621e045da5381a70251d459b578d902e225c43c56b38ac225ca8b1c1e922c5216688691110e4e444a2f2c4cd0b5a14dc29d85cb25be27ca29ac5ad089e14d4b598859131614dc2e543cf8af60f341e78441088602442f254f18f7a15a4408888929e15dce4449772af1715eca5757898f5a0522b3bc50f079e15dca57567589f61b6cb775245877259da417c82f13964912a5ec6fb1e054a961dc83b502da59d279dc56125490b96a5e8f3b05b20b8c17256bd9f925e1cb5e934aaf0f3f24175934aaf0b28240e48a16af071694425578182c25332298c7a70a615dfe2bb852c8a6315dc298577d826a5312a5ecf3b297a0b5c1708fbaac8b094cb22577b8b3a165c2af52298ace48a2bbcc6930c161aec8c09408a973164ca5c577799221bec610577583922af2652cca519714d569aa8850aee7224c5f857718b7e2fe236ace930fc6) (q (ReplayFast.packedGroup 6 0x92c8c1975119de131c6608187047205e4578402d9a8603740d3811d1a76181411d862b0fc61cb433089a5126600b206ec6f1000e348c2ce859b0a9a153c2a1811b01ba131c8c18d3b056e350c43a88070fc6328a15bc0071a4615342cd86f101ba131c8c18d3b0c5608ec25f85510a8645741248cc103a61c9c69e9257030e0a140bc8cdb037b042c52640dd8236037415b8303198208e40de8bed179a1bfc37d8bf103a61d7469d41bd8606330411c811b01ba0adc37880071a4616740de8d3b0eba522c9638b99173a1bec5cf41bd8606330411c80330236037415b811d039a181431581d32cfa23c447d898303790c0e08d80dd056e1bc400280071a461674031946328c218ec69d823b06064b1c5cd430383ba2fb45e686fb17e21d843ac8d39094629fc677938d05150ade37880071a4616742a785431a8621d415b94630c7634ec403823b0fc62fd215bc0051a66350c378859d0a9e21d408e8cc1006608e4a158bed179a34f437d8bf10eb62a4426d8d3881bb04740038d23045609241258cc11a7600cc302862b2cfa23ec4c182b701ba350a15bc0071a46092c69d822b023a092466080332cfa23ec4c188f10c56181408d81cd03a606f631586f10b3a1444289854f037a21f41818c19144a2e8c37985dd077230448e582b718250c0e378854f0b3a21f428885130dea1bec5178baf0bba0ee462591cb18c60ade15b8d2e83a7047466080332cfa23ec4c18605000a077428685510a86198433187df0812105c20a8d411a7234dc3b09301262e0de4027848719f20614145817715f506f63158c2119221bec64f86630ec2105c69c411b8de2001c691859b0a9a15442a1811b1a8606f425f876122ba0924660818702f22bf437c8b20837b046c6a180071a4606f469d823b0c56074c60c86f7060609245e043038476181408e8cc1006659f447d89830cc6105c69c87611835074e0de8d3b0c5608ec302811d000e348c38086fd0df2074c1248cc1006659f447d89830cc6105c69c87611919074e11d8605023a2fac3b087591a7234f40f088fb150e22e44c184e30cc506f60038d230c76092c3ae9463198208e45e28bc68237001c691811b037a18ec1259463198208e45e0870117b506f643f854f0a8634ec40387e32936307208dc87f0de204740038d230b3615342a78543098e460c69d88070c0a08ec3f1862b0e5a198455c89a5039624cc1b140d59a6a153c2a88d2f06820d9418e8c40800b06f40e9804b05021434289814b01aa00640b9811b061e350430783011a5e04740038d23054e0ab4115824904961c946608d3b2b9a1f7c00288fb0636260c11486290cc1074e0038d23037a538467c817524d6330411c803d050204742a78543054e092c69d967d11f2231cbb58d3924ae350c40387e3164506f608d85510a86336c0de8cc103a60c0c67c818502ee336c67c819b0216290a181cd3b1982153c2a88543061e350440287df030e042c0bc8a5083a706f4660823919b600e408d811d000e348c8c18cef00b202840e9820f82f2515a0e9c1cd1182230c47981e5172a174c6a088a706060c3c697811719f106f60038d2300c609240de80071a46046c124806303ae167c2cd850f0a26074c18780450056083c8c180bc841f35042a785431a7620143ef8a8c83a7336c67c94e10336504a09ec41517c9046e09e8cf902ea04f4a7080071a46046c6608063023a092457581bd8476517469d411b827a33e408e80071a4615442a18073047205dc0c28aeb0236092c6a0854f0a8634ec40287df1611046e08e8543027a1544039818519f205dc11c803d000e348c08d8d3d2b3223e446381bd19b6074c677805900fb041403e41d380e6075c28785130a9a150c03480ab0056013c69b91831a76111c20a8b04837b047411c811b1a7a566447c88c70a8604f42a88073030a33e40bb8aeb000e348c05f9457152633bc15281bd23062c1c3108d3b0e6658a441f8d42837b34dc308811d19b600e411c81e511f247b40038d231a7a58748c18d3a827b14340a685510a86144c0a88045030d047628882d105da0b5467c91b11a5d046e42397b0800f081400382d129ba083a003c22d0a1a074c47c88c7000e1844305860f0c0a34dc69e8d411a76449c9f48cdb198200e402d810b010201f4204817706f233e2003c5110a26001c18d831f239634ba016cd430a9e150c69d88070fc62782003c00719b6074c47b8933045a1434289978f06b633e40b9957e800f074c1908d37008223e48ca88f7133a24cc47288f1123622ec016822d03ba0e9c08d80071a5e047418d850d2f1e0d6c67c8173008a5e7a08ec1dd045a00b40e988f11176246c47c9195064234dc02083a711ee23944ce811b000e57246974007833e0c7c102854f0aa20acc1a1811d19f20114003850d0a26033459e8b6b029602441ea8b68823b0dfc289812b034253645af411ba3da34cc08d8d410b9a34bc08e8cf902ea066cb34411d808a0c3cb1f411b9a660e7c10285090a9e154409e8cf90bae0d0c697831f2d061da49e4811b0012047410a862f0c660f743188d3f0a2e22bc49d837d101e06f45df8d4287bb0f7423584770f1e1e3440787d90fc216222ebc5110a260c048d6413d82ea066c28c813c8b9b1444289830323590e9e0e983211a6e010447c88c7045a29cc660432191f6) (ReplayFast.packedGroup 6 0x6d40aa878d23791da63ac8817038e2834507886d10c617143b4878f8b4a16442ba8749100e18d447a47698eb2205c0e386f50ed24dd4588881d05922c64438814d165604d479b878d87422c023b4c8170b4a070496a8ae68eb3205c43885a52506070437fc1c914f91bf600980968deb205c61a46f388962b02337c623180d143e28790068c672014b228328857715dc15d4631916e2fe2300c5a52505175602896428ba720742be816511a646c40c145cd851e0a5c805458990ca06d228bc29d05223b7cb27901e89af207440f859d0b8a05942be92310cde5d14973935909ad143e11e8f7a8a13144cb6c44e3856a417a0fec1fd1b26367a23bc60b2d1a1af2235c60b280625221eec54f0aa20d021edc43125510e9eab680ce86bb0d746d0438f9a0a36a428c8d9686bb36a43ef8d6886b720ac6d243218b3614342c692e3180a10bc24d4099a9c20262181c5110a1e4cca17fc82b1b5908468f7946e83fb11c4b8e41fb848a518a09ec233057104764158cc481bb56f433140d58aa2150c0c340318a1a15342a1844708921224971400d830e053a002c0051a121444289800d198200c413e827b19b634cc06a824303d2348c69891ad29ba34bc169831f02162a8206ac0051a1200c413f8d3d04f634cc13e8cdb001a33042ce858d01ba3504429882b01aa042c54740d5800a3424018827f01ba34c40068cc103aa153c2a18233047e348c69d863b0c320354a4b86871166200a06ecd31001a33040028d09006209f466d802f04f634cc2a885432a3633e40c282e9034205dc56b8ad5060e08cc11f8d2f1a4634ecb34918311ca33bc46880ff023900c60068cc1000a34242a88543027a4d7467c803103fa52346998cdb034234c40c2817701ba2b4a018c00d19820014684813d26ba33e4018822b048609446918d311a76016c31681fb1a6e1054bcc88c11176085418d831f05fe34ba0fdc05b000a34249ae8cf900621434602916908120b4418397992c9a34ba09ec00d000a34242ce850d0a9a153c2c685431a8207ec09e822b048609446918d311a76201430087df04224b8c6028625089230042438d33144234f2108cd3b0c5a330402d80051a1215342a18d37088e00d420a8665133e269c45d88c7042a020c1a5831f18720c14697413d800a34240288d41198215342a78543230a07fc69b8d310c3234ec40284470fbe08fc09e41fb9a6200346608cf900620014684850d0aa2150c0bb818503f608ac12182511a4634ec02d862d0c021f7c1ed8d37180a1024b8d41fb801a33040bb80051a1214348c28d370a322bcc06ec233047e348ca4f8d3a801b003402f80051a12011c127809329c200146848047001a017c127809703aa4d1c66d8d310b3a1634a8d8d4103f609ec13f8d3310a634f4175882b033e58fc303838f14d60c144a0810f1a5e273469c8769087a03743c541fb800a3424127800d2a3635040ea934719b634c42cd854f0b1a150ca5d9487230a07ec30f8d3b100a34dc24e8d331a7a1f7c23c819f1725003669880051a12093c2ce854f0b1a150c006951b1a820844a5d948703f6177c30f8d3b100a34cc4298d3d0fbe20ac5f9823528c6348a108c0051a12093c006951b1a8234c402381d50b3e16742cd850f0a1a144c2c6827d04f609fc05e8d3310a634f401582eb1056018c1818d231a7a336c69880051a12166c2a785510b1a34dc24e8479187a0c141a18d2f063e316a006ccef1a6200146848047049e07542cf859b0a1e1434289854f0aa233e4190827d04f609fc66d80bd1a6634f40508037034200ac02b80631a46073c10894fb060e0d0c697831f022e2cf4509800d046a233c69d80cd27d211e469b42119a7a34cc2ce850d0b1a3504429882b16922e5c11a851904210c8667c8d31000a3424023824f0a1a153c2a194bb290e46143118d3b1a6e350440285190fbe2fbc11a8d2329c25252181d2e3180a10c424d42b78092566a0e9c605046218b4331411d814258c206ac7550e9a525a002c0051a6100b66528cb8800f1054b1b4005800e348c0168d3f287a330432081d70a22143c2a6854f0a86001434e85fb0c26186c30e8d3b1a82201469b84470fbe105463e4005800e348c0168d3f287a330411c8033000a34cc08e81dd1a7a077c54988f711f20a2c49988c7056e1d44afe8d3b0606074c39a8d392cfe33bc02c80d50cae0c76082808081ab1444289835d2d720c6c5df80d483a7001c691802d1a7e50f46608033023a08e40ef88fb1172182c0e985d50d750c0e2a681dd000a34cc549828b000e348c0168d3f287a330411c82b70ea257f469d8033023a077c47d88b911f247b469e850d0a8620ac6a0830303a64fec23295071a6e111c20a8c7a8607143439a86b71a72002c69b84892a0d0ade69e8d330b3a16346a1885110522f8412582a523ee34ea08dc74701d31a7438e40dd8fbe34ea016c59b0a9a1bc406e81a7005a046c074915d097e03ea074c11b01ba1bc40038d230b36153467784c7056e34ec31d9463198208e407442b78a9a166c37884c719de046c06e823b01d1046e01680dd034e0014699811d000e348c11582490496330469d80330c5659f40e988f90e5e1c9c8ca88c71a7234f408d8cef00b201f60bc807c8237495cab28285013e479c66d402d81ba1bc40038d230b3615342a88543005a))) (q (ReplayFast.packedGroup 6 0x2f8a625c7bf15c930f661e906d1f5a0bbc84b4c418bc65cf261ecac11f7a0b8c8624c39a9fe4d6c4264c3380b618b49b94c118a8e15243234c0185ce45b25fccbf50bf52c5e2d991ae96272c5c5894bf58b7e20643cc884e97e316849f6923e97df1434b8745f98bf21f3401582c50eed19d62be830d11d619d4b194bed82fa58fca604beb8036003c0a848ef826a16dc477921697cb2eecb2b4bdb817206ca5e3c5690b952f1622b93ec8e871a743a1919084230294108910089c73cf42718f1a97874d643454bbb80224f0a5d8c2d91a152eae7b98bab05de0bc478d4bab9e960be47de4ba1a15a3d0417c8fb0973f15f46f0458b8b16165c4254b9d8f7e586a5cbc63b28c62e5a5cdc7c52e092e662178378972f059493f914d0d192e564639456963f0cf43208b1e97271f440b683452e2650440dc4b6b89e21d025b4c14702fd2d7e40e876b10f92d262259462967b5dcc5464b2f80424f3a596c5a50b264dda595c5c12b9d2c962b4930e963f088c11287d12c252c663e28876962b1f140aa88769623168443884c6961716f42ba8bf8960f1b8c2e095e0960b24dc1c296ac94df2c1c5828a6e961346ec1bd4b07834e0704a0a4b05838a07245974b01acb22f0a57dc7811e752bce272917c952b2eec54a4af1902e22544284aeb912e52d2573c16103012b5e32b84ef0e7d2b563048a73129e1b02560c2d505b23faa1d6c14d2f3e0c521d1c3a315820e841d68ba8958357ac5d34aa18dba127254ac5790f8a22649364a9180be12dc5354a8f860e53ea53ec72728d529ce304803b07b129c639392b494d702d407c4a5f90fa1d4443b4a518c3e09fca5d848704fe30148c2825108912926302823d2241290e02d822f010128be34d829104c528962ef947c890708dc14884829443029411782b8943755e45d54a138b8a170c38f4a0f8f261dda506c5c10935120e017848293c315d41f949cd8f920ef238cc5bd23f912062ba855e816718d434e871b10e621c438c8617139a06c44a494e50166169c24093d327e5273630b84330abe1a142ba83f32a9e53940d78480934b16f4937496d8c320944344494980ce45da4a0c61904a21a1a486cb591839242e27888d19d5e042c72548b38af2110a431c8510b82035a3f0c22f2ca1135e44884d68f1f4e7c0a6478d865246c47e446019c6238cc4128e2c8ba73f245244375a19e0dd483d4517903a207c5d0939086eb0dd482144e39f7a0b5c7d644d789ca5aac898415b839229c20aac15b02aa1f8440e8817072e234445984d709c60c6c1648865070a0ad483783a10636169494183a289c7138c26b886511a2056c2e985a503824a0c5d344d79166138c468815b02aa145c51384d70c0207045d34601944e135c514857d0f8a207440f8817101616742c885c502c2180462796b3189a1e3491285fa8c031f1451384d7145220743c745179166138c468857d0f8a205c1cb815b02aa1f841c2881d103e16742e2831b056a0b24485978102c2218c300887120ee1bcc7f885171836288cba2490b82b605543f08385103a0c6c1648817072e22cc15a88d109c6242c1dd936292172074164907b0f8a286450d889117661e3e485853e89af1714a5884d68a1f143c6fe44d78f1e135c43888d291a3056c436c1c72cd9138e0ad886d09c6071c58144e389c621b40ad881d0b4a0b2418d88d089c721b440b839702b605543f083850b4a234415a84e320be0d34591412f826a04bc58f48d1a7024b540e38b0a90df004494b486d90da205c2bb88b3072e056c0aa87e12d120e1440f85a50b3a17140b092d5250606cc432887110de1bccb2781c91572223c4f496eb182121b64598817072e056c0aa87e1070a20742d2880b2d9a1ecc46892d525060b24432907921ea223c43648d1a88e0704bbe8bb0916759ac0ad486d98660ad462847e182b61f660e48aac8f1b15d43b487a30ffd0aee0e28a5e82b71e340aa85a516e22d8456d87e117060aec432886d16ce056c3ec486d857621b4432878d11a62b6a436c81d0b4a0b2496a968885772d840aa87e117061e0c5b883830f1a2b6c40b8397103a164443691b105761ecc9b6486d8f1a2b6c5b08b71102e05543f0886d056a2d9c46988af87725a22436cb6117062dc41c18397111e41ea3f0c78d15b6285c50a881d0afa1f843c7886d1702242c977478f8f8a207440b85c505925b943c784d690db1f845b0815516e20e0c3c68adb102e0e5c457887111a621b2457c7e10f1a2b6c5b0815516e20e0c50b8a15102e0e5c26b886d96ce218e15a889120f51f863c68adb16c205545b88817072e169443287e1103a174c16447e191a62d9c9b187d9a5062cda3c6d3b302aa2dc41c18817072e05cc40e85a527024b54b6f8b6689c70d2c2714759a3c21a2237fc1cb14bd1bd60988b7e8b132434416415582aa205c5c241558eb21bfc0b085a50b121bd440b8c6907020e5c3ac86ff02c2055440e881f101616742e295050592314c15a90770f1a0e7c4378189183e145c49c8ff1125a1bcc193857d069a32823c6c6ff0c021d6237fc1c10dfd1da630b861517f11bfe40b86fe8eb3071c40b8b2482ab205c0e3875902aa07045734155903a16940aa92d5059105563ac81c710da21c437a881724b62c449ba88170eb2071c3b48b2d1632063c37a838110e21694405834d0f7e) (q (ReplayFast.packedGroup 6 0x260c4c5898f0e061c1c3308a1f0f7a2034a7883b30a82257408c80a303251ae6349862b0bfe00bc23c84152c3a29044a591ed12fe26044d889a70e061ae4331865f0f7a16bc11f877b0fd10e9e0868473074e2afab55c23321490e9e239810d0e4a00bc20b841121d643643a6841321e63f2c349860b074d571e05280a12b8e410ab53c50721c6043423996a3958e13ac55f568d88e611c4878971f21b159ee3aa90eaacd3040477c564d821e298ab25c47308f2438c21890d8ab5756ac751563984764292b1bc10b1d452d068798a2120192b4e52b8ad300ee2d02af5c90f22fe57aab18d1950216031ab17ca63168601e45c45619a1b211e40858a62ac2743c4821869904560954127824921d60a2c80693a70c5a468c77c55ef814203fc06355ebaf2a578611c90a4ab9f02ac77c5523849e0944a914f4b8c0a3d2aae3d15f1df1570625b9158ab57042c71947a58f4a2b82acdcb71170e0e945b3559981ce2df2abccb7116a60e845b35523acc643aa54cc2af04fa0a141158fcb21e25e5439388f121d622ec61d95fd2a452a065268b1b00f22bba072ca9900f62a02071c0e301ca2d5aab6d43d2019553e351836981760da4138554196a62dc41d48b86aa5b26648215523acf24032a7fcb830f022dfa372c7c52cba1b92a7cc24b201929b653686f914b545d605d9174a9cb42947e596c7047250f471954dd97662c145d64b09926e0e9458443af875e4a72a69cfc505aa41d2957c12327752f6623c90d2815b1434056407580ea2a0c03d8aae80eb01dc03a8bd8a36746cc6f846f7a55e1be437b8c18a55f32343808c1a9c7f38fc95752bb89f24aec8d4485f8e021344073885ea9834dbc5524973901e25ca2ddc5bb113916de1a685b6a25f1924897521b8256486aa56c13f057e4a32a4fd34f125d4f0606d85bd2781297e3e88a5ea937170424e4bff8b7a41aa5cacb9511f12c3e5ff818092cf54b44b392fe961b081c193425d902a09741be420b8416057419648b5961a0f5458746538ca622d2a46c4dd0cae271a363c6c7092916de2db81352dd147fe91f91fea913195c85e548788ae4d449614535899a14d2958c727256151f6027939aa79f22649e7546bac1e5a8a043c811010d117ebc2845ea7b31e949ec4a7d8bfe29f25c9c3b917252a862e08aa0a8d30284ae053c38e5e4f0aa23c2372c7129260198a4894e711e45394a0f8f86283a594c577165150ae0279736a5a313e4968541f8e1e1c2ca0ad7850bf5504e975870b0e1e4feebc288eaa7ef15ecb7c51e18bbe47826c7cd911b1d4fce11b972ea79f5e14b764e218aae3882258c5c309614f263099618810f0e9404340eb814e03aa9e1c29728d14cee44d933aa0ef01ccb784ff18b86571a538c62b14e13b7e7f88edf053a41da9d9cf4f03363a729cfc7d3257502b60569562a6ef17441878bfaa57715643e692baa6eb0584bb35373af5623ea9b6d7130bb606e29b1c407003206629aed62f2e9d4d6e36b84fb239e5bba9a8c5c30fa656aa9a4c4b50abd473e22d85d107be13ec0a091cea01f5e148074c09912e30228ffc391226647fa856d0a120520a5c7725061a15a3ec41719060a62f15f43d381472eb214c40bf9263262d4cce3d393329653051459453478b7a580c8bb9752a667484c3d381470a625d6412f8e0110014c7e3a990e29c3f15d43d381471c3e14c298bce011009387ebac8e1ea6031f242ba94889a831adc6a052f78aea1e7c91148098f92202223ac4750dcd4ad62a581b2a55313e496893ed2a95479e8f38314a3df05842e3931d13d647bc01552998b3e06ea94bc7012d4149b686d8fc10462401292dc67f0af2161a92bc7c92d5d48960958b62a43b471c1a151f78d065504b5b4b97849a2e5a8f7cf1b2d9d479e90e8312a38f157c22596a6a37b4a643a051af8c2e1a2228fd3510a3d469e3098e3ca3230a0c4254a5f8772297a8c6c713240945f60208476a2ef1b84a0f5127ae864032862c1432e1941e63e883b92c96297a136c26d002207fa837c05f14d541b612589bf8fa20ee4a56487b8fa20ee443d89bf10f9417e2c786aea03f010cb4380d69ee7218c1454bdb8e4250645ed49618036057c4b04f4ba92607826d2c5eb1b493d0660392e89e7b4604aeb4f37889625ea78dc59f036537ee80387332011378607393f69b5315e43ff4da58be21c726cfc6e32419364e32d873e9867105c6194d438df612926a0c4e50e7927ae98e80f5005512ae37d80e7095526fe40b88a489531cf44de89bf12c6272c4f584a89a7f1a4c23549c787f2271a69ec45d0d5d238602288e1012d2c2658489f4916b031445a4d3b801e5c42372d3e70dc934e62c785a1109d34de27b89f127a22fc269ac44d1419145e28b94d2910f13bc4434d338df60fe49a493e28da70ee43e886d29a6316442d084969a5f0e44ad24d2380be53da359d23f13d91a8635986a09a130ee428b83b4993332644448c9499f326e4677c155294917ce0b085f3263d1b4e94185a514bd1b1e36386d299b71f1443e4cc19816157a5c7c92f171d32e614282aa994b08c46fd406b80d615342d396bb2da530d600a801d0afa28ae2bc80948deb28ac51d8385142904be09786f515b530ae6158c35070a2d82650ce331f9608f48754c9191d62132631d029051e3b92629c88517c5313e5ef8c4d9112) (ReplayFast.packedGroup 6 0x23e48ca8a4087673f2c01991830765084e30590f30d46410c35c900d2dd6016c117862f23d2084a35cd1831df257ac1db46a38c1609dc34f900d045e502447888bb28622d4477c469f84ee092caf08a7e8c1b5db486c4483a8625514064434fae4a3be219cc05f012d094e21e8252849b018c1268ac881bf00bc050963b25ae032206cd663001656f4a1940a38146036495680df21c60ce42048fcb0146036420d8ea30072571c9eb88cf22fe0d3c86c8e01079343ac302963927fd0d3e30884710c190ce605180d908363a8cb8f968d21b22e24275840f2cf62e4206fcfcb069e29647e5834f01b2028c3ad85070862436421d8429195243ac281841b1d46571c06f936b2cd1037e37590f30672131cb2d858f0b42037c3744339a2be0ce4821434f81b2028c3ad85070862436465490eb0876106c75180392b8e09e4821918b21e60ce477c83b712224654a2c40d9814638cc35c861f04fe5ce4879841b1d461a7c8719785021a0f24204834f21b24b8c8c2857304a2090c22490eb201a0ff424180d90d46410a34fc0a30d72187c13f875b2a121ba434f877b25c645cc8b4477b81461d6c35c861f04fe5ce43bd9509144a1e4487992d90a92333c4bf8a6d14cd25fe051841b2b551e46411825112da332c4a081ff230a102416887d70f42014486c90f50f223d5235cce3301463f2c4bf90e313023a8cae386b921d626dc2048a4321b2184438146b99c6625fc87189811d46043405195c70d723f2a4dbc755074d260620d80a292ff38cc7e580330146106c751877b14864364308897e8ef7028c3ad85068d7300cca278a4888370a1406d43c98826436423884111711036630f81d517f21bb2051c0d921e23a8c05190e308e65932051c0d91d4643c40518ca921d60f247e5824f008e4ff486c847914c6106c20492548837025c02f96688793028c65490eb01b23a8c87883c90812592c218925521b10f2665490eb0992141c392875321e658e43158693039a17fc039910128025014b2a88f111f6159c86c88b913064ec40249293116219844c790f512b21dec20d83c90bb9064e3a590ea814703647518e3321e2028c20481931df203fc531847921b210bc875874b005e58ec46188cd2bdd064e71986b921d6064c3a5c23f2149064e051840921e21ae487585ff26d643cca19899f130218ac393869303261d2c2818b4f168a128413982432dd61c1a3a5ce3301b23a8c3a5810b14b11d2e1528b3e8147036475190f10146141a35cce3301b23a8c878875f2d4e10bcb0c419381b23a8c71990f10326028cb5343b39df257bc467917f2bc244020c9c0d91d4643c420481930d724362129c74b04a5036687880db04ee09f48218fcb063a4e9c021961301ae407c05880af21c603641d990eb046255b44db43b3a1c6380421590d9098211bc5c684db14c5036652b84e7168502be06c80ae863b036c13e8fcb04ee410c71983b30066438ca5d979511e223e461d88c722763be402c83b721e61d4c2838409063944ee06d827d1f965e5447d898311e230ec45d860b04ee410c9d4936b21b243cc96796790a0e40342049183286643aa4dbc60521c63be4879872f09461a6c14b913b136e268cb1c862b2b1a198c806840904925a1a03fc8c500fd4f569ea93ae81b332a4b1c90ea815f010c05790430c161a6465490eb01b2102421890d92316078c87988fb130650ca06ccca921d6010c05790430a0e1d4c879862b01b2536c04b8ef900c6468c80640d9808602bc8218249054a403406c91a32b9d32a63af843d0a0d2b26021947a874f0e9c2738ca8958f2b24563408582f20212b0ec059063952ee7e595e11c6550ce3939432a59f1c943af875321d643cc20a943287673f2c71994bb21b2578402784c90c1638cc019979511f223ec46388b913060ecc96786170c4243ac87a973321494b3e0278e33259e2b8420485730102015c02c805b1df240348c189cf27190ece27384f1015e0ecc35e54bb9f9638cc208846f2bc24c9a9ebc0c709ce0332521cfcb1d4638cc017840914860434871897f085e18148755371ac764dc43314a439d46571c7e5802f018e233c8bf88c5149243ac9eb8ef92306290c80653d79f963a8caf0963a83a708c40e993892201064e7e58e33005e10240c990e3085e43ac6508a4911f24654af78ef926d643cc393940083273f2c3058e33005e04342398193019e43cc467917f29ca4482956c61f04fe52ea92aca7323da26c4304860d14fa0284879936b1df1465e13992ac867358e434d8d891b16078c47888bb187659e4131900d052a09244bd9471219e0ce4225518ba6d650f477c900d168308c4561d6f511e2078a306c03b23160f621a7c27f2b8e38cc1e9840921c61114381875504a2332c3069509069e1e8487a4a418216033a4bfd5c712fe43ac524963111f125fe3ad95c70c264f5c821897f018e233c8bf95e1281125fe07f85031df212dc8c18b408e070434238940a8d733f2c719803b08f229cc9938955194208bc46a900d2bde460c77c440d881e0f62129c63504a649521d9c69920850e9eb5184e51585064e06791972d09028e3928e33074e438c3af875321e6028c25084fe823317fc23c96d081471a4c875862b0bfe38cc6c386b921b2104c7e58ca12f2a5014bbc940111e223e447d85ad08da4f8c2b3840d1302)))) (q (q (ReplayFast.packedGroup 6 0x43c406790eb00023a8c01c8465220223e48ca877b019a410c04fc09f0e410006000874b000f38cca1e86ea800300047e5827d022e410c2ff80071c6650f4127900d230a436415587250ea6438c2079417069d001e0008fcb04fa0134232826d201a001c87184832149001e08b904308ca122486c8007051e4c4477c448380b618b4a238417133e26844d388bb129a231ca1b800b2e620c7c86c8f5520f60c148b4426d80e619041219411044a461477c805721b2598c005803512aa23240408107263e0aaa000c11720861a6423280dd1c6650f48068231287a4034316811720861a642ff91a31df2017c9c684b721c61cd435e89ab135e22ec8bf89a32f26078433080012eca4a1a06ec5ff08ca292447c88fb23da22e400586bd21b21cd424490e2819f01fc051874d0c6a037480681d1019e09b44b696ab0e0509b606794e500fd033e051807f01ba40340e88ea30c6a1d3487880cf1f961864128896d04da410c24187039c66094c21b849e8907028c232805b005e120c46791cc84db09cc354826c890710248c488c514e65e9486c842f21c5033e051807f01ba40340e88ea30c6a1d3487884650072440447c91950ef6033c06690430142456477c84b7134a438c24f810d27d238ca0e8d0f1208a53948228fcb022e410c30586350e9a074477c96f511e25e540f18e3321b2095421b91ae83a341147e5874d03a2438c85283c71c660f2612a82ae878f00cca0488f9118e09be02d82138222509a0e8d0451f9618d43a684651b12362c24496fb091612dc8e490d92f0a5b6c38e93270bc21a9c20481af266a1a1208bc6a904dd037603f86350e9a028c6c48d8b287a460c1258e33184e0894037806d066e178430c97ad0e3a1f4422b9407228a471cb4a857d29ca2b4a03fc0a308ca43cc10983c9255a38cc03f90eb022e403411b80dd1d46571c01781d11df2457cb758007288a436447f8487119a438c08680c883a300bc07f848281bb18ac7198465091a124c87190d92cc61cbc30180dd0015045e03f90eb04260f249568e3304fe090c14491851d464364b3195c70c061c0c3f090e280ff084c1e492ad1c66187c13f90f30146119482282511d4607fc8c295c7005e014486c8f551302410c03f900d2dd6016c08b88ff2d56511208bc1d1078e25344558c29022e43d445f907a80ff0f24109827f0c3e09440ff80511eaa4ab471990451d4600bcae38755014611948c18e3d1df2102402c8101214a03240bb807f119d26061e4821304fe187c12881ff00223032206c60508ca123424990e321b2010420647e18eb60aaa34fd0eb014611947198ca101fe037c20b9663090e438a306c059020e03ba1e4cfcb0426028c232869f21d618143f0904307924034118860d1d4625fe3bd936127fd1836232848d0926183487143c98426253c71983c9049258e453f494f8146119452488f9232a47b43bd800b129d1f867e5869f07921f84109494fa1b2124c75147e19f9643ac30280a308ca476c6068ea3013e00e406688cf22fe58e4890469f9f960f2410980a30d3e410c3f096c70426184c3aa90f3014611948c18e3d1df210241db890f122246248ca877b1d46124c86c80410c220f623f0d04321e629fc12a824b1c664034b758a21288a3a8c47f849311e6078c86c469f9f960f2434f975104aa5b1c53f469f84263f2c1e4915f1df243cc71980330d3e3a8caf788cf0dde1f84117870920191f8653f943129f11a7e109915f1df20164051848d09261a7c87190d9201a041c20887e08793084c87980a308ca0a1413c8ea32086571c34d877b119e232c8bf8c3b04c60edcb758ef923060f22375c95120191ae6a2a82d1214a0bbc16a82ed21ea41ec8c38f5481b338cc06c90d8842743cc87880a308ca084c8758a7d135630ec35c86eb1c66253c806897f20860edc5178ef9014a3a8c13e972492ff093c1398a7f12a308d4852494f808e093c6c48d8b071a018c82183b71df225eca86809728c205942bd844a8dd71ae487980a308ca29f44d89195135e46244d588bb00164364375900d046e2624a1896eb1df209cc5a846eb81461194121838d230a410c13e8ea3014a00bc06646b9a1e6028c2328a7d136246544d7917f135630ec45d8fcb149238cc35c9043076e3be43bd8ea30dd6403411896788ef700e48e646eb84921ba602f938d2b72536a35cc0a308ca29f44d7917f1f96292471989ab11761c9c34986b9201a08c488094311d463be413b97248d733f2c5248e3301461194124839904de3a8cb1c9404842743c487980a308ca084c822861904a23a8c35c8e332c8a591c82180a528be40345178911232a033401b803b1eaa4364a8d93e9086e16f4835809a8d73411475190f30146119401786e904a20e34139900d2d5629fa109d0f121e6028c2328fcb042638cc1d98ea300721ae4374d043014a03344658c3b076e51bc77c91832dd51ae67e580a321e643c41098e3307663a8c01c84652ea21a8c77c80a1019a233c8bf96c722011a8e12a805f016a548453595b928ca025c04d92bf0ebe254ca8c43b384aa3f2c305869308ca254482183b3201a18bc3518ef92d8e468a351c60b00be536c5648409086e438c86c96850082253c1ec43b3a306093477c90e3076e329cb4242139f96182c1098ea30d460ecc80646a38066028c232822f2812) (q (ReplayFast.packedGroup 6 0x38542228af518ea4c7c0f890daa63f103c2088e2a98c7318c7fa41f183e208dc80252b1a8324ac455852d9a5b2482492a823108e63f1296cd0e508e63a72967c1ff20de4ac660f925502063bcc1188ec2a4ab39bc1188e9ca06f17fc3028fc499e3436c7e0823d1c51314e0028cf1051e34925f0cc5317c140066e6828f1c0d3e767ce8ecd051a3b5a7cec29905263fb2789cf351f3a0b5c7894f3585aa0bb479a4eed9dda40041479036a34f3e2c7bd828f1d853efe8d38cb6916338b471788b11c5510367e28fc71f8637bc2068fbea3db47b47e18def047e3eba8f6d1ed047208ec7154c33909a1e74bc28b8d144630ca8f6d09d047a386a8f4d0e7207a0a5c77951b98b2e1674935946128c6018c04b8165087649d28d7c50f19962e32619cc331921469e11a82311f5d468e080810b1b993a867508e75052239e25e4c04703f6018ca06830c95eb38545e48af5201130a660690dd18523a7a8cbc4711d3d2f2670a87e1046e439423c8e9c8cdf2f244478bca87b31f1497488012582191c337407b80f65e441ec8be0a31718ac8664e998c5a1814330938927fd143e2878e99046208dc6f7517ba1da43947e2903f1c5a402430293f2a2d3302c40350cd8c0a08f4a498a4894a7381c1db8dcc80f74334529807b2c0d433603c9606a00f381c71782971b99400e1488dfc95df2bbc0e58a829d333f0c715822f200d120628684809c2b434c713823720050a5670a829520160a348204e15a06e433414890009997536c27c8b46996f401c7bd823b1fe90a5614d82951fd9329e34986bb1162182c7e14c339816191c1fe840109fd30a623890d4984b0a2c5494c1f9cea040c7664c0daa7e11cc2378e9897f3460c31d94631dea38b402c84a3020e59225fbc1111bf92f9e8028dfd020e3b325c6cb8d20163fb414b8ecc9723437c81d829705223bc48c19004971b2e342e682911ded2e36820829d1dad2e2686f829d1de12d4631686608ee31dc43ea4b4f8af62b9a5a2c7a129f52d0e0ec86a919212cc64488b8495eb11e473a4ad3a9fe2e1251ad47914692b3e31a863d100d2b36802846f2005272630c89c8953b2a7c4428a9c94ab1f1457c4a5394aa22145294acb8af20c32564c5c7237129feb738aba94cf18f439141a99c2a06a2531c0472929296e4af834294b32cc40718a5a94872f844478bde948311e458e4a25916e170442688512a564b2a4dbc04d00aa12724d3cacf110a2b324c4c54f0b3a21d24c0c81f180e4e4410d83ba92ab0c143bb494f805e02024a5c807100215d431183110f6d23362a385490c8e4cc2464d1510ffd22fe6448885191522aead78ccf2bd922065c1888f1709202605a89488fc336ec71684791c4d1e465c28b8311022e1a3a5c8eb1816201c2a386468e07025c04d857d2d9d1bae5c28885170d1a7ea4c888f111232da241cacd111e2b2a206c41525610f661ec8077110a2f9a1ecc88515e909be6c28d750a3233fa136cc3b2cf107fe55d888f1571064e71688251c61037ea338c1e819f182ca019794819b105499340c988120fc2051d23f10c501fe0f190d4806b05e477240259dee5de477a400780fe001c3a3869d004a4ab413f861f1c661b9c06690eb006a08ac11b81ff201a003ca1d403580fe001c3a3802504fe187c34e86e7019a43ac9568e330146119401a8ea32b8e00bc136900d00b6033c24390e3021a105c06492d70101033e051846500fe001c012827f255a38cc3a3861f0d3a1b9c06690eb006a3a8cae390d92cc6180c085940a819b18d43c84035a55a38cc2328493208a0a2486c90eb0486548c301803500164034852894b23da255402d862d2e45009603f94e51f96001c03f80a308ca009471980cf2086033475180390ef6233c8bf912103c6181486c90eb04aa10dc5fb40cda87a40347e58285019a3be406f90eb0c5a1034b1a84e081bf1d1c61240cd850a5c92012cfcb000e028c23280730066033480680df21c6009482181931d461dec46788c504de42920c9c05b0066119424990d90c2210441ec8955119204440404025800e01fc0518d891b16076413c915f23b630348bd8ef91d46009405c869f0c2618d496195b081bf3f2c00380a308ca121c24690d91d46184406790430ef64d84a0440cf9332001a066cfcb00e601fc00380a30c82046c22b80cd280e089412590eb0e12253c82140cd800e01fc320811b0e8e028c246874509ea3a8c77c91a70d3d001e03f80cf21d6033400380cd019e064a066c0cd014601fc87880cf21d600042ff846501be38cca1e824f008e4034316848321c6127c39a86252c8e410c34c91a30d7a3be44d7805f1346025c20486628907093c08c434f8d32468a08cc753055d037e051807f21e2033c87580011d4617fc01780df201a04648718735021a30ca08cc0cf21d6037c806862d014601fc87880011d4600bc066846502323be405080ff0192233c37784e1208609cc9e2411980fe1d4c05190f1019e43ac0008ea3005e03342328d891b164724b7d91972086473446786ef23122624005828d21b2433c23f8485035e21c42d340df814601fc87880cf21d60004751802f019a17fc23282432822309c1c68ef92086029c07f95ef0d32046406f88d521b2102445c88b7180a1af440486571519033606790eb00fe3f2c0668ca1046255b2066c0a300fe) (ReplayFast.packedGroup 6 0x2c400e8bcb03e21d34389850f259e49b20f8ca55016222fc0f88bcb03fe007424f87632d16282c351843715d24cf463b4a0bad122a3c8cc9505040e282c27695b5188d2f2ebc281d92d8a32da0f8c8bf14aa02c400e8c53182e07fc44081f101862f2c6148e751c02495260bd78503b25b149e7926d25b24ac245fc0b1181a29545f08c5314aa2f8445f874d196d22fe52a801d17c229fc45f82a7093e00b43b1867f2c0e305c9f4809b0b7a4cccaf34c1789da46625fbc593260922fe37588bf018639d492a875f0e9a2fda52ac0b114aa3036139949094ab542400e8c0d14aa569440b8ccf2f1a2144a9c858f18a6441c5fb8c831892305c558820709b640125fbcbf70ec530363a687530b9249b252ac01d1866314c3b18a550cfe30349fe8c7509da2ac2619c01d1866314e3af8cb698671d8c52a8a3117ef30a47008bcba33248245e5822f1f8a11cc7374bcb9c5a11cc6dd4a5593da16845064a2582c206ea0f8cc89111e321a058d509003a30940588a2503e2011c02f8097179629545f34bcd839207fa505c2072b8907c6512801d184a07545e58a0b0e9a1d4c385870f2f0a07c4101927717cd282e5e58a250162007461281d5179a0a54b4481b117ce4f3c3af83d9299a282a5f3c1ff039222025e6c1d514025a2cb6283d89797289457ac6eb039229fa0f8c49f03e12a3e73a8dfd021a4012512c0b1003a30940ea884d2972188ca8d8a25008e543402f94fb151e04a404b879b15ea507c9318cce95eb15ec3d08c2503aa52dc01580b72552247c07d4a31991622246434a25803a3094426951b0c460a9c0ea8a252b4a4a842c785bf2c1a4b8c5e5874d0ea62bd45bd8a3117ee2ac25e5cccf0a9215748d581811415289600e8c25109a546c31180b103aa28943a6875317961e841018201088a003c00880170bb603e495c871119212f2ea3b8a311cea37f4802810d15df2ae451dc889157928c69d982371b76066c6ef4a25803a3094426951b0c4625ac0588fbf146251dc3d08a2504060804007801101f228ec3b18af509f258ba51dc75f0cfe30a4b174a318b924fcc3af93b3046e39d40cd8f1e816300746128a3b14622bbc5e58b8d18a63bb43a6875310e65bcc5e680b103fd2f362e2804714aa1c0a5e5c5c5008e0754500968b2d8a1f1452a88070a861c0a577c01d1476037c5c6874d0ea629fcb7980b198c602c411a8c1e946330940ea8a311402037cb4596c5152e0f643a987131712306426d90db046e2f9a51dc01d184a21344b58b8d14621d343a980472de653ec63180b10f4208d43f18c1f157128c63928b8d0e9a1d4cb798a31201239d47f68be71bfa40142ff802f014a1a64239956e946308dc800496b96a6218e0e48a96803b007415746c7947628c234fccb30d3d00761c5801c881b2f2c4428bcc803b00741d9c27d054d02c6802909b046a436a00ec01d0e9a32dca8440658d6627b42e085e327a21684363401d803a5bac878900d1f9643cc5e0822f046238cc8758a970ebe0ecc87184e7182d00769d382a729761d7c00e87c52d32262457c94a50b4a16842c88cef00ca13dcbc28cb717822e34b6d89b915dd019680f84ff0a1e2f045c680ab096a25244b5857d15dd007600e80df235e2f8200ec7251046516c426879f003a13eca83840d0086332c06b8c330162206c357401d909a1e743cf88230e4a4c0c20680432d0e025c04d978510c6007403080650afa167440d8cc0a9774e9cbc2876329765b14a7c8a22a9771d8c33f94bb01be2f84b038b8d29b629fc03c8fbea97719fca5d901f2712542659f93b983922a0a9d3c725054e4e9c3b193b92a12208c950884d2b4a16fca83840d19962e3465b8bc0aa13290c8d7968aa77352848d78c4ea74f0a9c3af97852a12548c33b93b903fe5a2c5c693f302223efc5a395b5274d4ee695095a5102e333c2c786af23564ee401180d6aa47548c0ff968b171a4fcca6d81111f7d548e667934324c95426a5094f98b924fcaa5dc9ed109a1e7c2e085a126061252a4cc06d066d525628294f70a0d51ee320947b0449524ebcd88070af2026aa3dc0190e4151be30c89d0919359744649666981b32dc9c48ca91c0230349fe5433a86637ea659c8931965519e6928d5d063e3522a2cd40b288d513ebdc8d5ca88f439439490e6a8675bcc399903f051e3bd2a06d09f0e664272a05c72d0e6643b2a03c04329d9500e116909ea7fb54a484d5199a33238a2568c89315a12fde5fb9004a7e7401481d829121bd4f5e29f92c504ad28ee4488a3aa78b0bbc870539189de567a9c4d3892e8e3fd29c4d389045e5afc7d753899bde08b470d5361a6c2437439990daa6c31cdc39c90e4a66b4cd486f872921b94cd6398873721d94cc60348a6a8407189402a8201054a080a801ce07051a389263bc1ff09da31da7dfce07200638ba1ecc1d507b132de65b8fbf213a08b47e151999f8208bc8025197a33229f25c4ce291b76040c6e64ae997124012523c7e31df9039657480e5148d45ee4d589af187645fc529917b1f1640f411e81e2a2f745ec5248fc7076e3b0a8bdd0e7076e3bca529ca531c5d22c6034938c881b143c20688b121aa435cbbc8e269163143c0f1861111f622e4458919721ca10548bd5197994e44f48204f9da63e434c20b8e26981b303486a8c0d232d3bb67ce8eec83e3))) (q (ReplayFast.packedGroup 6 0x20c11584e12866028c872903f1d3e3bd4716862d01fe514c07540a3984a093c39980a31de63a7407f8a9689c300740788c25049e07c455b84e11d3e3bd407f8e2c89c307c455b801d01e2309412780830456028c54d96f318c618b42ff87e30cc226844c384e11cc23b5c34c8e7489c303fc1478e7881e303c40558bfd03e2020c00e822b09c23f14505936128b219f6b7e84b726d640a486a44e1803a020c0f880f10e6e02ac5fe90e504563f0c270936128b25bf49b584b72052434a270d03d0d3208ac54d829121ce138471580cf0b9211949b590da89c32d1c25b85c921b503c60f88083003a19f477a822b207e439431684e111fe2534078824f04fa38b406d846500164354b9a936121ba041c55b40f1845640fc872862d09c2241c4c1890511b20a3c02e903715364d84078840916b21992078d03f014e1414250945301e119f60f8867d04fa0ab2051ce2b0e66028a33ec1f101060074115867d148e1ccc31685ff055a2a6c8d39795219a23ec3eb8979130657b440b85c90cc64de48838a9f8812141a523d03d1de640047e1467d8cfa1cde3998a0a8cfb08ac715903d1de65bcc7e1804322da427416882ed05de0b544868f4f21d241ccb0881230f3e05420f8caab0039028e7158e071b9a291c70d40838106007412a81f10cfa028c15682770e6e3ebc6108a8f156d1cde00e80830cfa402439b901e8147007404181f10cfa09447bd82551bfa40241158c251fda2a4c34c8a9f01463084067846527522b3254fc01d04a2020c8048c250cfa322c39bc729201519f63af85c9200907c600e808304aa37f4766805904a23dec7fa9009045604140bc91988107007412a8251010638b484f8737184a3a7c54982a503e22a7c7d7867c953f007404182551c5a1cdc74f810b0106007412a8e2d0e6e3a7c54982a50cf6427c7168179149a2244aff92e1199e2aea33dc10b156d07c60ec8ef501fe07c455b8ef52f0a43b414e890d153e19c433d8f40841f231c1074a9f91162a7a39bc01d04aa020c716805b04a23f14019822b15260a9413b903f0e6e3bd42e490dd2856028cbd490ed11e218bc14895949157044486e47379f8a08ac8b696f5051e3f9c478890d2c221e7cbd48683260519f62e490dc80fb231c03e4083803a0954128822b1556330439b872911563094659805b1e3e020c7d78fc71f5e016c12a867c9f5f18d4ae040838456094412a8aab0e6e1ca46128cb300b6020a78fcc250e5200741158f1f18a600d47e38faf03e35a240bc81f1149900d6bca88f9118e46540199199010200d4204850708ca3c440bc8e869e3f1cdc0414cb39bde36ec7148e2f220218d48ac88f12b82128446b8dcd00ba02846299689034e03b2455ccc10e521cdc00e8a9315560954128822b04ee3c7c8d1805b1966028c7e3867d845622ac8d740a3815618d49b584b701a65e1428296db0d0619f405195ec91575a2485081791156474a8d7d79511f2231c01991990102102428284b702f24282659c05b0e6e2aac12a82510107426c7e0822b2f2a23e44638033266a18d4b4481792332020c20491d302c244fc65951a39bde38a4717942b26d612dc713902988ca141420493269e3f1cdc00e822b20523c7a8ccc033290a5e52814c22b0e6e441c02d9029045604147618ed7006a182c01997950d3223e447d88c71172020c204850708ca2244360502980b646640199795205223e401a9482a333469c54b502980b600ccbca88f111f25bd446394272051441e81d8ef11f824006b7a88f12f293c7e6f78dcd1c0e38a4b7a942b11e2078c7134cc1803a2aac12a8251045633046128ab71cde3c7c80f86352b82400280fc255149e5a24455d2e102c222aa800c5c902163a6a78fcab7184a37bc6dd860b220223ec45c8e750d22593a73ac6bd01862e02737cc53156d33be6778e9b01fe3bc2677c10d020e3982660c01d15262aac13b8c8b0c6a2aac12a8a4f2d12058489f96e3196757b489a884c99533bc4147903a9917007412a8c1b171a0a540558949149e4b84455d13f11552aae1528a9293a701844e94aa9808e53ea523c5ff148d2a9e3f190cc9513290c6678c4e94df1e6ca0f46b3a6865e143594a458fe61fec92e87029393066c743495183922aea123c5932eb902c602d894e803b02c400e824684a742947198007151a066c0858a6f02f23d54522951b25ba213487a85771511091e9dc8006803b0074058900d12a2272465496ab1c66429411a90eb04a63a8c87890e308e65914003819b021e3d54a8d830520f6091c18f8aab155213ac24f8437154d272600e80b11d4640344e490f092a300740588ea321e2254480689c9ad5638ccb638c8b2019254600e80b11d46403487896ab1c6632a44a886192a322724346964721c643cc21b90432dd61cac48090d8995302c4b634c8b991625464a890ea99171c94806875f0e9a186487190f32c8e18bc34990432dd602941318a971226136cb484c7783363d52629d1a31cc204146dd425384a632a25a2cb451099094e0238253087a141404b833929ed311e119909e986729544284c21a0121cdc8024c1789ce3a6a606c8b70f5a4b8a5e5c1111b752d362ba857918092ba62c88b4c94ab16449654a0b970222fe0e48ab68d4706cc9c0450f911630820f8c16117b502c615780b1181a542462988bf14aa) (q (ReplayFast.packedGroup 6 0x4d5491f905f2a95085600091832f0a009461286190c76090c0eb8dbb1c5e401c70387291202389c02a8215128225b45a28f41085e2e244d342158ebe2e2454b4025804a0004549827d1f8a0854115824b04920a94872909f1c5a29243f1803311f223ec46389830d72199cb3f8ef52c3a102420a850709124352333d0e526c2437420b86668d734394876945923151ace11d909e842b009481f8a93055e09f47e28001042a1d34320943d0ea6504487282251c5a437477a8057149200cc11e8417020e520210ac72504fa3f146be8d7f000243b410a90e50ec618ac34b8e2d24d6501c350d46328c2059421d844a8d2f08f486687d7189e2a2452186958fa25d0a10ac75f01cb2fe486e40838b824d5203ec0e51c51009601280010106085403e967f0d2901f610a8001010650f401282af0456090c5058733281a3f0c7158ef300665e5402c807d11f11a569b08a0a842b00040418641042a2aac4bd467b805a5bfcb0342159556020c3a98725000250f4320802503ae088c11282a7003e01bc69d827d08ca019410a827384e64a94b444273805a48c4b7f807a842b50f43208e071bde373434c860b0d7a26ac4d78c3b22fe50e4712885523da386c70882d52b25073e918979b0451020e012808328b2282a072cdcd1c0e38ac5298e2f2ede4f0a041caab004a1d8c04180ab19962ff406cd1ed2a11020e012876300020a9c13e808324d6501ca319461008646e40b2843b246254e4016945b019b21442c6844a81075e143b194590002075c04180d903a234ec232848909f6569407281cf21ce3f1c86b823d019903960728cf92d150746000822101e35414b4440d98106036469d8465091213ec07881cf21ce410486b85ff0d3245ec35e41cf8d26074414b8ef3039e3b0a0e8cf8b207a073e11e80ce81e32a5c5e080791829036604182250c52036407890e71f8e433411e8c4c81e303c47798ec3219a08f4447977881e30a5c7c5903d219a1f8ca9d40d9a3da2f02041ce071c56294c71790070d32244c31588b9128e329c382882310ae037a012c001049618eca31800104960094026c725055d0096000824b009a020c012874d17b9009682280010496460c0eb978501b23b0c0128bdd1046290cb528be08107411400091830106036476182391dc9020e000824b01050366000824b055e0004bc2824b0c76075c3af945d1a761acc06081071722037cb62968a818307fcb528a7e809b0004125804d01071d34157404da08a37bc3058e070d320004125918314a6244c45c86bd08ca34eca2e401d8bfe4cfc06d915b21e61194027804301b1000604190f1018243ac2ff900d0c5a073c00e822b00023a8c026824f1f9642948808a9311e223dc47d82a5051622ec4ce8a0b0e4e1cd487990e315223be402e821506360c7c83d872100420b1c8e582d10eca1dbc87a88012d8228dc350878a809b020c0008ea3201a0304875862d21e200741158e33009a429407887250e4e1cd487990e3037a410c1a78a931df207a48e484b72df659644df82c720f60c7c0858aa481e303c471941bd84e62a4a078ca93054a19ea026c08300023a8c06090eb000e43c400e822b1f96440454988fb054a0a2c45c818d1df25064879872714fa030c55b40018106030487590f1003a0134021915b15260a94b09800121e65bac3938a9a809b43ac2ff900d0456095c13e804d26223be407881bd0e4e43cc00080da837b18b4a0b86632086267c08b88bb286243ca078ce332cc6105cb9a90e28183007406086710d02020c80690f10456094412a80f11f9638cc8528ea32202016c54988f111f20a2c45d88c7031a3be405a867b03a2438cae090f3288a0a6c8678949227e05e40de40c1810640340e7800721e2361c00e822b04a209547e58e33214a182c02d80f11d46440454988f9054a0a2c46380c1031a3be405a81d121c63ebc87996b506360c7c83d89ad024631da0e8c4eb2f49063688088f9118e46540199469120e438a060d10111e200cc5198c9b156e16c42b480c3021a03042e580cf114e262c34b8695031a2572078c08301e21c940e8904304ee0ab20e8c01d0106403407886b90e4a43c41288fcb0c16429412a8e3304562a4c1e390e31532074489d46b984a23f2c12a8e33006643c4305822b1df2400482181170d7243ca0e8c1d121e51b0e0488a4e8d7f1afc2e786c28e6f2ac455c94c90fc643945ec8e9c8817071c526429990ea580c8d541f1882a5c64005409584fa4cba041c09503e2020c6fd8a0a814738ac9d9817915b5025605181f1010600740789459283251641568273022e4d841158737129a439474f8ef51f8a18b481b805d053200e49ff90cb11e223e447d88bb232a231c4c19287120e0c6c716909f0fc6199420487210a0e0ef400c801110e202549bc840b2bd92536a2c82ad04e6045c9b0822b0e663bcc74e8fc30142440401c88f9232a231c4838e2b129a0404065494d88ca11e4283843121a5241e05080ff2c76032c20484650a0d1cdea2c8a01121a58445a186290e6e439474f8ef51f8a40dc02e938327fd1cde3998ef31d3a3f0c02e93832201102e29f87c710e6102a051c1f10106028c078936128b212dc9b585050e3e2e6c15695ed09c3205c9bc40f183e2282a075c0eb051a39e4086903a81d7431c0868e96814700740788c25049e) (ReplayFast.packedGroup 6 0x636555806e81db5284b458a23201d03963e28257019e201c61a88cc81bb499c66740cf8c365a72051c48d083501ee50e8c4f23562a22037c2af00021d6c3aa85c927e649b45e0403591d64aaa00ecc1b121a5844975850e801f224455d4001800200d41c6800f1f9601bc00790f1006a007408b8ea300020924719822b155650640c68ef8803b003c000824b21d643c487987270d260924719822b006a2aac00e8ea3280a500423284092d4d01be000803528f601ba00ec277003901be00790f3000200d47e590f100f62f0403787270df243ac5f1945d29160064b11406fa1e243cc3498007152609dc7518a830186501201ac06f006a1c9400790f10002033c87982431b12362c05190eb287a38cc00382a904fa3a8c0cd8f552a364294400823f2d822f7a067c2430e4a362c6c48727014643aa037c00f1f96000406782491c66410c878824b21d61a64549806f051501ee0078fcb00f60002067c04d0069028e30c806580ca522a03dd0a5047208ec719945f21d500d60008035048600d400790f120861a640008fcb15260a2c125824921d638cc037c0dd063900d603d800f000200d4320943d282208941118ef900de01b48528e331b1636240728bdd0146033a072ce330e9a1d4c87590e3047e041c541403580f6003c8218035055d033e11f90ea806b003c85290f321e21a64003800107663a8c06787d7179238cc01a90eb0bfe18ac11f8a830cc2030c9594035a3061d7ca2e8ef921c6036402b8034819f003c1d98ea3214a362c6c48001019e43ac3b180e51c6608fc12940cfa1e618ec8c1875f0c321a2c77c90e322860a5c2518c18815f072455c407b801e43c4821869900023f2c549828b00f61904a1e82251c665394067407b801e410c8788fcb15260a2c3058699000201ec35e8465015e0aba067c0cf08ca34ea057c00f21e2000469d945d0ec602bc18e407ba1e626ac4d78c3b22fe0edc77c9183055e43ac3b18ccb149238ca01ac4a32c91007e0e08bb2801f000400f838d001e092c124807b0326045c94084a1283200d47e290e51c5a5a2474f8ef5149201640d380a101fe23c446b80ec806b003c000801f032601ec08b8249049608ac1c681d10e664d8474e8e2b1de63f0c02c80ff006907460078001003e064c03d8117049239ba0c9c001001e092ca2c807b141503666778b8881072fac984407b9556003a032c63b28ba01bca4c400f855e000400f947b001e43b43928001003e0e347e282a704ee019487287630c561a5c716807b00c6518c1cc86450c8607ea007c00f055d00962f08270801f000400f947b004a003c039801f04ee0194000838d01b1003e012801f04ee019403d872500020e340e89463044a36ec6f78cc71c5e38ac007801900de01b4b11808311f622e46538a7d1046064c23287e1005a188457087c909010746012801f04ee019403d8763000217a43228643043e07440fdc215012e024c0fd89892f150856008827083f7025c049843b24620594bbd802d10a2516c2c6927483a3009400f827700ca1c94000838d1b7637bc71781d1010623ec45c8ca7104603068f68be08107007c012827700ca00041c691ed220101ee000893f003d019600081d70c76460cba8875f28ba5e14007801b08be019467780c126864d5404193d318522ac2032ce291c5e37345c484a315650096000801f004a0004032801e804b009411240658bd209aa012c01904d1007e0008025184a007c0664037808e018c5319693012d007e01b903f00020094612824300f643940fd8641287a50446138753044a38b486e800f003e33bc20b806503fe199c3e48b4d100d07ee01b8001004a309481f807b21ca35f46bf82430ec60394716950901e308fc84f40e580c6298c02386a1012d01ee121874d0ebe03948764037804a30940008243055e01ec0008025184a090c01b8641044a01bc00f800f184e5044a1e874d0ea633bc13980658002075c4268b4500ca303439b407b800200dca1e8025184a090c703807b055d028e30c833680f71a64a1e8243282237346628cc71b761904112806d00de309c392874d0ea638ac5c48e290bfe2a5c23982930d7a38944d8833b232a386c2af8f110fc600ec55c8b4d1c4d00de0008025184a090c1578037042a00040128c25048607ec4bd9471014603c4565923100f641e4b4440f180020094612824301e251c2051c001004a30941218215006e07ec4bd864300e6208c4269509199e546c051823f08522d1402a90a11d0e4264a648693082a2b52214d51b28ee272479f40a382fe028c84e41fbaa1225ac8f4823f215900de01b8001004a3094066c243055d00de10a8001004a30941218763006e018c5318047012e2f240fd94610af6059421486432ef654e4a2880cd005900de10a8001004a30941218e2b1b761ae44bd94710bd6190c01b80f11296377c0cd96892a0a1baa078c0f1005900de0008025184a090c10a8e2b1b761ae44bd864328e2381c0528cc51c5e331c4268ccf2a36377cb448037033605b48cb947708962d343f046b99c5e294c8038913152e22e45a980c314f9199e2228cef1852127c55f4215804a3094000863b0d72199c0fd82148d73075c31d8619292e090ca2e948b00de01b4a2883368ccf00048c19785004a309430c863b0486075c3af945d19de003c0609643109a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x37c10d80350002460c0eb8801019e1e4c42280e525d60aa436682ac81cb075c34e8a3508e9037e00e80350002460c03492f50452190c66795af100e0ab4ad782850dc657fcb2e828a81b70074000827f04860a9a06ccf9d04e501f634e8388806b0074000807d00c600d4124943d255a518c1cc946128ba5e142ef8645055e0a9c3ad8279013601ec06c968a813748c404d8253012500d6000818d003a01f4124943d07b25e14031945d0732000495682ab04f200d459e8c2301b310a48f4823b215901f600e800101d6036c19d807d15ee037c3ad80e501b20f348ed828901da19bc54687e32159039607581ff00fb036c00080e50eb601f406c8285054d01f600e800101ca0cec07580db00fa1c24974881d0eaa1c94bc281d7054e2a5c13f86c9200e10a48f486290d2d01f63aa875b0e4a1f5c03e80d9079a476c144828501da103480381f1294608942ef843a81db33c408881091b9901f63aa875b2f222a74153827904fe01f48f4823d0851039606d82ae81bf07ec07240db81d60074000822b04960cec06f81930e4a0a943ad80ed03fe03641e691db200e42b43f180da8327037c07595ec81bf0cecbc2801d0496075c00080cf0326037c97492ef0b4a4ad44c040df832600043ad801d04964b0419d80eb01be19ec22591db2642401c8f484150639112e0c980eb00021d6c06c8a7e8327007412592c10002033c19d978501d6075c225819317364ba4b4c85e916221b9c282828501b2003a225c0eb28510cee07580010e8e0cecaf643cd9de638ac08390da8677000434e874701d6033c373828518a6003a075c001031a03aa0fdccb918a503ae00081fb01d5036e0f880da81d70cec00080eb031b1b6454940eb800207ec00e81d70002120c1e6978501b257fc975869d0c821c74075844b03190f36241801d03ae00041e682ac890757f400e447583ae1a74320811b264a1c6a1e6c6e30dbe1b34b33965d079a45a201ac1d7019e00d46059492889723ac69c418d831a130221dc5e90dd910a67e38ec3052e3e2a1ecc695199d07c6232849303e20c7686b8eef052e40e214acc81111231f20c9c0cf1e8106362a3855927cd00d64758800803b007401a8747000100d601a82ae81d75e1438e923b11d603aa01ac001003a1a7401a95ed03260a140c641d196622e020c9c1d1006a57b43e28001003a0a5418e800f03260a2a18ec69d096e1c7428286351735064e12a8192852b074401a95ed001e0a543e281938a7e0852007c00f156d00d600081fb03a20074000803503260ab413f86e30dbe4dac12b831d066e172486d8e9b21361f8c64380c317050c763e2971510022e6c29f8c350f264f5c90180172e750ac619b828b8516043c5e54193806a08ac0e8801d00020ab413c827f0dc61b7c0c9831d07b2243419b8c632de60ac48d387e3183e1ce474c8c1719610f66bc287c52e2a20045cd853f186a15d43c987a1264a49c42678f4d1f825d241e1c2ed21350c760c98001055a09e401a80d9152e0c7455b419380020ab4371803503a2141c0c980911736085419b4193803a000415686e30a06074438b803506761b8c28386df0f8a2324b338277195a0f345708793002a44ca075cd392b1d00d600e800104aa18d408d803522be12dc1e1890d066e2a3c075825503265a2410a854325b9064e31a9537023612ec25e84b70166064c2bd82148787000415686e3003a18d408d8035096e095430981d1102e1a743e2868307b2213c3fd87930786085420dd2dd2d110f0e55b83c328f24b74a5543d980022114b19821507870e9c714909b02f2293201ac001003a18d408d82550c260ab437183c303a2000400e869d01b25e1419b83d9140a00d21ecc58f108a13042a392208787141c341833b98a60cde55b889315710c76b798739056332a480242778f8a36a2134c125058d08560e591d283a30744a148001003a0ac415686e304fe57fc34e871b0c7a1c7c25d96fb0e86457c10a82691002201c12b8837108a15e48b095032a4206bc18e850f272209da18eca9b074e09da158c01d03a2000434e871b0c7a18fc38f8743042a50a415686e3100e14fc2a585790a0e13042d186a2855350a451a8034852b0954629428b9d36042c71440eb81d6400a13bd00520760a348634273a1b638a420a90d084d748fc3bb913284d3074415742538af201242204215ab5e074600087470039063606786e6803b00044cc801c80df10dc024868912064f348f0401d80de0074000818d04fe187c2e2898925d64ba42c885a508ea1d54bc283d8831b00040c694290eb653e406f418d80de00740c682511002000413f861f03aa1e8461c80170e961b14156418d803a0004956827f00de0774158868f230a4ef43ad84452676581c5f08e15263e37c420a90da81cb2b44241406f803a01bc000827f055901be000875b29f203b200ec1d1031a01bc00082ad003a53e410a86c72bda1b9497486e10d9e207450594790bda19c40724215831a0ab400e8b8d042a3a84a7c829503a226240378001102e333c37186cd0dbe54e42ae87cb0f9e140c283825328f2076ca5584b1108a5b8c9e585d284a72adc08586c31f7d08560c6800103f70a1415641d1831a01bc00082ad003a50a4ad786e3171a0a54a7c850726520f0c0d89757149e57fc44581c9170d064e12a84432a6d) (ReplayFast.packedGroup 6 0x2e7a0c9c0a903f61f240d488850b5e005c1bf88a103262d4c42e89f513f6272c4c9889d1c921de40d18b78832722142d781c7032615e458d8afd03ff59bc72441fb83f60ec2072c0e5038e072452541fb83f606a40548017248611ec0ff94ff2a82530a0ffd243110a16bc49791930f024adc09596b1075223f42bd8c1483f7476400b81a9101a16bc1bf856b09ae07ec0e38b8316f61ef49bb8b792a824f6a0fdc1c703f506a600b821881cb1bfc56c40a987625a2400b9429114206a4505837f0432203c2d780a92b362d9c94e87c113ea27ec9ed89cb13262de48988b7b26ee2dfc94d84f114c102a61c4818f101e16bc1bf87c1126e0e940e38b0513ea4f6c8dd81ff01521584497933301c902a62d789cb2be21a6433488e727b6054c26c966d266605844978b6306fa04ac05483cb034a14748c48a72835306a4129833b03820aea19dca751669094e00b81a901be1a7c2d7837f2702508c12989f513962274a298ba7166e0ceca6e41a987620e641fc80170876326c64f8b2117020e940b092b7035110ee1fc80170d3e0dfc10c83a5126e27d44fd89cb132644c421d85af0b964a6c2b48c9526ea2c8a21dc0170d3e0dfc27895db15722ac49bb80b284335dd45c3401788760eac10c857d2c2e1f1444c963315f20c3c9898015002e26e225dd5ad143112a62b08c7888775a241d582192f0205843e28e1f090615f4b708b63030e050c1879633100a21fc324896b0952072455b8a0523de10ec55944a9942a2e048f7843b16f9124e0e48a04890724bc5bf4219843211ee0578b8288eb14342ba91c6889721ac0db443b89b21becbce440d8aea27921fcc1cb038e2982120c35118e2197403c89dd1212090210cc21904e725445c24219ad120fe45b88a15142e10341398b67077226fca568b93043217ca139c80f111e0dfc3df8a6126ea2dfc05194c504e627bc0958351132605fc59f929b012210a62768b78881b0fe456d81cb14c1102e43581b887f31f640e381c9149a07241fc8161154a281450483b9137e52b40dc8b9300d217ca1fcc1c906fe0f669ba83cd8f7e203c44785af0ad22ad43c094c504e654cc417812b06a227bc0bf8a83132625dc048929b283a146a1d8c7d916e10eae10a840b14c10e665b3838983922a92104c7bf06a20824196437d8a1616d4474433f89da139c63a433b8ef22ffca3a431d8f7e16da15cc5df26bd0ac63c38b7e85570f542b183f912cd09e61ea85b304f10aa60958cad025d0a9e7208dc508f2394a144c2311c0909e61fc847a832306445b842738f0216d4979833f271d064e3e48193100507ee3c881fb1705094e94f929d18a1084ea6f942d14b507fe408837c825304fc09441fb970e20345bf80a313ce287caa0929e83e3195c5bc41cf954a48b454141a9aece24ba0c9c37f0ef216ec4f38a1f10ba2bf20c5c18b1751046e1d583a9174503be2f0939481db1bdcbbb40df81be510c62a40df8762037a075cb3f16f24d345b340e5963a4ddc58d40dfa8962e9a06dc3e5257502de2da851e81672aec55a880d253e24f4051c5b52a6502165be8a6109a22dea03ed49d183901ee03d8e67021a3c0a03dc10701fe3ab201ac0351cf6041c72e403581fe043476c400180020aba003c4e5156100060078e330002001c01a8ef900f601f487195db021a11147518493275101f600780011c66001c051963680f7003c719800700f60444871407b801e09447e58e33006a3be48c1900d0002457c82180a31d46288487984b7003900d6007807b0001001e115800f1c660004003824b048643ac7e590a500662adc156828514923a8c47c95c7232a231c065846509ca438c28384090109001e007900d000e438c03e90f3006a3f2c12890eb0e5e2ada01ac00f1c6608ac000803522be403403e96eb21e6511448288c7000e438c02d80332bb2020203ec00f000e438c719805b006a08ac000807d21d6105c55b82ad09ca0a1475195c7005e032c96b894e80fb000434e800f0456362430982510c6a1d0c7e5871d097a12ec5048ab7140a46ac60384eb09ca21dc99380b321b1001e0078e33000200d48af90430456001c0518ea32b8e16c403e82b921e501f655b84c901c21ac437884b726d60ab455986e309522aea01ac00f1c663be405b900d049643ac03e90f3006a438c3978417094631ec8a18c8c806b003c05b900d049643ac1218fcb0c0a00d477c407d801e02dc806824b21d6090c7e586051c6600cc8528ef900b208ac000869d0c8201f438e84a101b6410c053803521c6105c04088c11186235c47980ef2cfa573414982ed05aa43d48678f5520f60cbcb2f40db84f206a201ac00f045600d471940c1918e084a05bc00f1df20004a96828f152d026e5429205150d01ee08380ff21c6028c75140358066003c00080a31d464ffc47c9195118e241a00ec6350235003e000801d006a01a48c1800f049250f4a3194610c8a0a9c157875b0db2026c03d9505005901ee07d9565016e12fa007c01d006a460c00080db001e1d1cbc280e512f6177c2f4807b003a00d4072897b000251c4007875b0e8e037c06d918301825294a8285a127da03ea072caab001f037caf6801d006a460c03481cf042a003a03dd1ed00f5037e06f818d0001037e15780350002007406f80e52b5e205ca9c8745055a0a1415840e5803a)) (q (ReplayFast.packedGroup 6 0x272c8fa8923131624d40e78a0714062ac4aa98aa515760ad43df922d261e2b943bc87850efe192c297812b034a0bec062912111e22a5c2ee83a104b90e262b48bfb0ef24c3c1c44519879e073c05984b5925e0724551831d15490f3e37381fe86f7073cb35400789e2001c2e88b2902820dea1e6c397114a00020ffc1cf016615a43eb886d0b62576c2e5898f0a3212d432b83cd125e15dc1e7809d03fe16fc3f781c92aa507fe1cb86d1114a07fc83d800126365914b358ac121490f3e43683cd125e05848f243cd816616c42b495db0b96263433481cf242e59aa0ffc3970da2229487541cf917e21b40ff81612dc621b41e6813f028602cc3eb81ff0ad216c40e4837b079e172c47181ce879f21b41e6813f028602cc3eb81ff0ad216c4541865906f6172c4c889c30d8e19121bdca0509b2001c1bd8ab301ea45121e6c86d02c246fc0ff437b899213c426c8007079e2acc01580f32289001e2788006855b2aec5528385079907fe45f80b310da0ab40a3892f0256068caed85b10ad2172c4c6866926ae1de41bd84b525f226444e1865703fe205c0e486ed15610dee156812b016621b40a3892f23262542156c8bf016614641568779039216c45578b9d15490ab61bd861f0559146605987d703fe16c42b495db0b9626444e1887b0de216d425ac1c9155d0dee2d880b30ad2576c2e589911386263c4ac898503fe068c3eb886d0d1a0dec25a9149102e24bc45f86c70a321de43f287e70f7e55545528dff17a5146637685071eb6436c8858519034243fc9838eaa8ddb17045a588528d8f2f3c43d44b58d1a22949b244b3947e53c4500437baaa255ec63d40b3815e02cc36395db0de61bb44368161299a1f142be85c7039259ac55282b512a602741bd889525d63564844855f096614121bdc12b0b622adc5578e49131624d41c08a052bb621b40b085c7072e2aec6a49071101e25c41bd855f0a0a2ad41cf8403096a05144da46f38de61b1e43681610d8d1bce43681610f8a387ca5494cd0de604ac0a1813f0b62576c25485cb131a272c473886d0afa063c0b081c9030e281455b8abb2bf647bc1c2880f09ae20c428281a522de2ac2379c95310d91bb64368161299a15f41dc960f014502ce05986e50dce07fa375c50d0f3e4fbc219880488571f242e3857d02c2061c59d934d011e1344b1f842b246a4872373c86d269a0aba0ffc5b10392218c55b8abd03fe2aba372c1c92cd6530455e46d1870230aa364c7f524b91b0e55e8937154902ce43681610b6202cc36186c7aeae0aba362c1c914111b0e3d093172bb612a42e5898b143e1ae41de857d02c2061c5b181b90d86017c49b9465147a28fc2e446b98afa05840c38b630f92279412a8643808a171ca32870300be3c6a059c86d02c22d8c98b88a10166086435c975702c22d8c45080b30afa068c1de86c3074a190c6c78863040e2f5a361c57d144e28a405146b98b62576c25485cb1316287c49b8388816715f40b081870f922e7c91883f501651a8672484eb0cb6562234fd29b22964d5a34bc1830af6025c009804704111a5605d85a68d1f143438c467b872e003c61583870ceb0e04634466f96da3142333cc89070a3182322ca9729e22af2321c8a1077a433a31ec593181d132e74a87df1d6d07be0f783188557132c15540ed8e4a03b206ec89701b916d6449924087a30f442da45b3af0a16ca28fc51f13d90b360d182cc8c6b068c9e54209834653620b5d78502d505760ae820884f3132c13c4633845e4002314c2e71e6905be0b795908c3f068ca8b461b83464cea309c249280d17e60d186d08bef068c8b941f3834607ca18bc1a3062d0c660d18318862b068c18a431383460c4a1c9c1a307250e5e0d183968be7206450745ed83464f1a2e9c5e9268d17269be85f2878b0f1437945bb85a218ca2dbc1a322c50b060d182c08b6b2ca48e745b396524d6a2b1c1a323cd147ebc28d368a1f144c4b044d1808a2fb224cc89b0ce910ee0d19534802f005ca6744298a120b321ecc4ef138d0f2e2fb85f880d7154c035439194a24b8a1bec89115e50cee1a88b0c861f22446a0400f90fe003a180c55d2d9221da15dc16529bd094e4458bb88353225c40b89a92f19068e00b83911525054e22b973e81672e5c1a14017802e09ca054c3bd01470584b1040178762005c10c9689016622141d5880f002e0dfc0548b8314c2028c5c185690f7a221440785af06fe2d9cacd893702a627d427684e713962de45bd836126ee53fa051c5690b5e490c5bf80a3298a27bc095899311fa172c2bd842881530eac0598885101e16bc50a8a1714c215f40b080a9002e4c5cb7092dd16c62dfc0a1830f060215840d18b672b361f040a984ed09b6139c5bc8b7d16f627ac8a240b3ad120eac54980a906fe07240d480b3154a0f6455c40b381520eac54981a9039222141bf924301660ea44b541a9839205840c78885101e16bc1bf857d262e2d8c0c3812b061e0c040d18ab5154a142c49b89f513f60a0414188e70cd2272c4748993034a57c4226846d09322ac20d1c57d02c21f244f2927906861a0490a419389b6320a059c0b3157103962c991fa815309cc0c980e5035202a40d18c9b24862a6c63383a917024adc64941fb839229e20c9ca4f01cb02a40fd81a301ca02a40fd81930347005c59d830f1142) (q (ReplayFast.packedGroup 6 0x48bc49c893b128a23b44be851d26a6069422683d3156202fca4d40ad8afa4bec59d88e124fd02a60038337000e21fc05480ad10da1f14b5b82ae815b01f4003887f015205541da80ad0fae224c497866f269e30c2056c00710fe02a403e8155076a19ec4368ab9156a2a8c5578aa5162a1f141cf963325d61bc409a8a090ef21e743c993572e7625bc559893512c612942c2916a815357fc003407d839202a403e85690fae001c0d1800f15260e1443f886d0b6202b436c85f9296a52e43bc879b016602dc57793b52542507c2c78ccf2ba228245588aa5054a266c2ac87bb23562a0c559960d06a213342bd8161033a067c0d9924d08fa29ac32483d32e0d02de43680070346003c549807d0fae02a405680b310fe52d43cd85f9070a0fb451d93b5283e333cae88aaf15622a9454b82a507aa2a0cba19265202102ce6978aee815b224c55b40a980fa1f5c5e6800680fb072400381a3001e2a4c03e80a92c5a2ae2054c86d2bfe52a455c407d870a2aea003c4930392171c436800700fa02a43eb80b3016e03142bd85b114122a8c558812d154a554c4f487bf26de0ad455d8abd0b7e05546048897015a0e4c36c962b0ef258f43f48e8508e6424a096c5c710da001c03e80a90fae02cc05b80c515622824286857b02c216c493a812d157614ac9da92bb15661334322412d816e2a8c059850d015215a403e886d0b6247d44f78993269a54045418ab3248e0fecbc58abc818b15ec2d984fb0b7a0f7c5fd83d1092e557cb3a93c0816f02cc03e886d028e15ec12e40b3892602a405b84b5016e02a4003812d01664ed40e4818f0b622ad45518abd1562142c1c08135242e23bc408928f12de11a44ae40b3818a02ca096c0a900fa001c27d892f025a4ed436b81c90a16063c2d88aa3157a0e0490b88ef102225bc05f8d3512b904b6497856903922aec4b98aa2816f07240c480b7015201f4003818f10da16c455a8181156202a455287bf034601f4003886d02c216c4b718a8306a204b444b8a97040e449c549819d15d61de4900412d954a0d443df850b1406281c2b4818f0b622af43618811074a27d44fb88e9270e48e43348985125a114422984670caa1934924815d0a3a1df409681328303142c5528a09034615a42bd816109f6170436b95a5157a1b0c40889f513ee23a43348985089a5b8c24d876715060f4c1f092490a3a1de4095923d10a606040d98bf1168d062605b80a910da01f4003818f0b6207249da81a30ad215ec55a8abd0a1620443de8a970c8a4d044fa866911d223f409593570a3a1de41e9846725a62ac205bc1c9015221b403e857b156a2aec8c9812b11fa0ab2054c1c9015102be3e496088153001c43681610b8e281455c80a9156a02dc5528389015e57443d38147157a0c5c1598b08816f21b403e8ffb085502a655c80b70ac22814504807d000e21b40548aa30dca25cc54a8aba81532814504857b015e02a205bc561000e01f433f886d0af605843e492ef100a582455e877915760e1491280b680fb124c0e4818903fe01f4003886d02c216c45048aa3154a554c1bd936f13d21efc2bb8abd1576055444b8c0901fa0e4c36c962b0ef249a43f485592356132495c81ce8313072443683cf0aee14340b0818907724db4a574189879e21b45048a9700fa2a8c1c08aaf0aee14340ff8007031e05842e385b1157a191440887bd0752132426f81cf26822a4c5588457263a4fac4fa8b290b7a1b6c24d939f11ce46ec05f855f0312069420182b302564dea1e7c1ff00fa001c0e4837b8ad2063c5518aaf156a0e0447794f312e604d405f8ab115764a3c2e086d72b86073a0ffc07d000e21b40b085c706f607fc0e4838995462ae4552838126de2af4b0b889925ee1f1454b847515060e5c92841ff8392171c43681ff06f6001c55c927b0f9215dc28681610b8e2cec93f80a30282051432183b923de4d74980437b80fa001c1bd86e5039212a45518ab9155e2ad44b9813515764be4b058ab086f70724254807d000e21b40b08aa315722ad44b987c91576226c59d927f25fa190a03ec49310da01f42bb814704bb247c436407d800e01f412e837b03922abc55a8ab107123cec3bc83a195d62a4a1c4caaf156a2ac457d8aba86f707242d8825d00fa2abc55884df0c89097603e81c910da058455c8aaf156a2ac45088b62815f28244dc8ab880fb068c003807d04ba02bcad281c9055b0ab443640af84ba01f443681610b6202bc1bd83bd03724df407a89eb0b92050c34b817e86f709742d884a9039e172c4c58a1f03921b0a12ec00710da1b4c43694ad00fa001c0b085b1015e0e240a1837b08ae4c7427b825c871316c4003807d015e21b4a5687d702c223f40bf854706f6115c27b84c113d6011c02492bf13e210ea1bdc1cf0b62072432241cfabbe5792057ca09145a13b4259407d800e21b40b0807d015e53344dc407d925e01f405786c510da15f4054407d800e21b40b085c7295a01f422b931d09ee073c0a181ff04bb00ac4f5939883ff52c451c41cf90da05845b180ae80fb058403e8b6324fe1f2435c864307ea09241a1407d957231f46518c8f183a01f427680e72d4103160aa8a5e81670e5c36887d7185e1ecc44f90f4800f22fc0e4818f016607fc1e785190b6215a443687d7000e172c4c688e7131e26141bd83810712) (ReplayFast.packedGroup 6 0x5e141e743edaf0a0fb20c4d78503110696bc281a490c35e14b4d4855af0a4eaa051d7850145084ebc2821281b75e1406d426baf0a09aa06ed78501b90a66bc28298908b5e1452d4837af0a2b22418d785273d174ebc285d2905f5e148ff4829af0a521a40ed78522ed204ebc28c9089335e1424c4811af0a3422406d7851815145ebc2851690075e148ea4501af0a14023fdd78518111fbebc2954a8fd75e1449547e1af0a5b123c8d7851c411e2ebc2946a8f135e149f24785af0a59ca3bfd7852bd10b06bc282c08efb5e14a7a4777af0a257a3b4d78525cd1d96bc292c28eb75e149ce474baf0a454a3a4d78526591d1ebc293248e875e1491f4739af0a2ef239bd78513751c66bc288f48e135e148d54705af0a301a1ced78507391b2ebc286ca8e075e14899402baf0a00aa106c20d0e0608ec11e8e228e07487c7de46ff82be46d237ec86b2f591bde0a4814d00a65dc2379c34906ae3142376c6ed278a3f02376c2e705d63f6a373c2d105f9046e08d957d17710cf619e821b163d1b4e3698d708dcb1b646878d6b05c6351236cc6d91762347236cc2d505de355236bcd711a420b546ad46d39a420bbc6d746d182ca4e02363c57d10091b163628e9305c639fa362c2d505de3a0a361c7492c66053235cc6b920660b5481246b985de0b8c80e437b84fa461212dc37b0d7208cc12d46b99c4608bc7de469784960192348cd191a36169a33dcfa31fb60b647d9466f8cf619bc26d8ac70cf7136427284f1158919be56384e7195d195602295428ca71f144e6464da536452c3c444bb8976192e0038a148a6752cc299407d80fa2a4a1a3c7d103ae076c1dc816d068d19165968a928c871d6c612443b88763c4a318cfd71fb620ec7ee46298bbe4e8a313c591270917eebc281d9268917e61fa91b10eea214a2eec0f90d590c3e9ea830e8bb70e7c92783a28ba321ac26345cb8ace4eb22e4c40f1c7116c66328c5f07aa31822c2cc6b1825143e40b88952ec112962b494be866f15842d5833687271de441591bc859b109421a855e857708d45a840fd81fa1f4415d40fd915e1f4407e8165235259dc23a8585102e589423a91490b7e171438e842911a503f6b3b847501fa0b340b2850d0aee52bc2528585112a100cb44887b0772176c4da42cd8a1a15dca578475080e17143e889d9261503f6b3b84750b0a205c2df850d0aee52bc3e885c5076a333c1c986a70e2a03f4287936281fb205c2df87d1199e59dc2868577295e11d42c280fd072617142d882cd02ca4d3490e43938e3a0fec1c945b18b7e21445fa932a872715dc07e85fb17ea1e641c98d9f2645161640b93b5112e06a4604870b07261b648fc45358b7e1ea43b483e90c4d14662df953089bf4604a4744758a1a15dc0b2847524ea17142e387d30bd645248f591b12bb91336727822f203111d626687d30bd612940b285772292137c98584752625137e8d89312899b1f4c2f581652292086c1a191b123d512d625a8f75052e3af225ac29d05223afa259d0771c86478c6f844a99b8a39cc11e8eb2894b16fc0b294e68927203429a447d8e3e1aba23ad215068511a61ea8f4288cf16f4b9544538ad64f82228d63d1c3a0b2221dd3f90c520ba41698f0e81c7296407180e7167110ae8e4864687db16fca9743d1a68638f21e7c59d0b2e4d6491f41ef8aee07ba1d4c00714d10e9637c830e87133ffca308e2286f73ffc70282391f090cde35b8589275d0c5e8ba827085fb3f2404e8328856719c4af942ad81125d2a152c31902460c5212ec4ed27c5096e1168df8841b3f8c85e82391c9d07fe364970883df02cc31841cf9dd63b541168ec88393151cab541a58b3a48fc31f8ac8833b16b43f441898d9a44cc6059604830316ac5bb415d801e43aa0acd08306d6411a0a1c8291ca104ce26c84f114c904b62dc882c818b0b2c7e440b780361bf2059d51b155205fa056c65906a242f2054c14303dd001e0e48aad0926001a03ec6d91ee5001e0e480a9000e02b433d807d10fe05541da92f710da15dc07e85bf152602cc36c92a12c560dfc3bc8799283e5e34667839f0f7602dc5518ab92aa62a9454b8569056a0314096812b22a20bf449089231252275c19d87eb225e2a0a096c161237d0316054800710fe02b433d886d00fa15dc0aa80fd01662a4c36c962b0f32507c66783b525ee5e3450491ab0d222ae42b48a97154a554c5018a07154616fc9508779016e2ac43dd839f06fe05842d88aaf018a04ac58740c5856a063c17e8921124a248c494893511da275c1958327041645ac1bb81a50fd60564106881304b6194a05bc6d92f0a09d414c40b38152001c056867b00fa4bdc19b40ad80fa001c43f886d22924ccc5e640a990da01f40038a9310fe02a4056867b0db202cc0e48aee816716fc3cf8b9f10961694baa40ad90fe4524999802c815321b403e8007152650a4ad791490b7e1e7c61b8381001e56bc43f8b9f2eaa16948c8407d8392001c03e867b10fe21b405480ad276a02cc55c8ab515464d3c55240b38afa504c91040ad800e2bbc0038a9300fa19ec05486d910fe063c2d880ad0cfe02bc55a8abd15462a94285881110c248bc378893b2baa1d8c4be8ab109f2113c55940ad800e2a4c03e867b01521b6443f818f10da16c42548ab5157a2a8c557850b10220e0409a80ad154a)))) (q (q (ReplayFast.packedGroup 6 0x47f41f088310ee1180e04592bf00551806b2c839a88bf08c4ab9407580ea2a021adcd2b1a5a20ac69243498b3a166c1a4835b1af5050e300845f0286395a22fc8271056394a17ed143016e117a162c78d05fa0b147e445858dc6127a1edc007167d0e6e055806900550d3e65d8cbd0b4d0d266d18da10b4d0aeeb6a968884231f2436341d3869a071e0038b668197001c53040c7800e2e0a037d78700de0a04301406f818e5e1c1418fa704221ae40378fa501963ea43938a0b0c565e1c1418fa70e4e3eac3ef80a50c0e0b9455581d30cf61d8461e8825227a26ac4d78c3b134628bc1cd865f1eee08fc0e341d38c561c9c3ef80a50c0e11ccb4289ab135e30ec4d18a2f2e66197c7bb81c79bd6102490a40cb818e3eac0378fa50fbe5e1c14182110d723e9c30380cb0e4a1d443a98c3d0cf620940e9913c8197031c7d5806f1f4a1f7cbc382831f4e084435c86990c0e0b9416880cb038e3b044bb867b08e61af40e9c9af13465ccc15d8deb287a3dda0e3cefd1eee50f46f580ff156d032e063806f1f4a084435c978705063e9c17287350e6619ec7d680cb08ca11e49b58fa11d82071c48788c50a0e10242188deb047e58ea0e3c05326d63b0434c899528723ddc7cf943d10d61bf48b8975f07e22b84329894081975e1c063828304221ae40378fa51f4e1cd433d81c70d323eac30382e505a20f6c06541c79f4e00bc01d8deb1f4250f42188f770a0a08d431684b7069e3b02065c0a5019501bebc3828304221ae40638fa71f560b9436c82d1038e074c392806f06923ea42c2888486931c9405286990c0e1ca41a48fad121e244c377918911721b0445488231f425c9c30b842f0ffa38f47bb829110da37ac12a93cd03fd221605288851f4200ec065c0cb12ee04047604977896e5b7458048858c2e10bc4e882550a0a37ac25b802f1d8203fc065406f83a61c94063978705063e9c0e382110d72029405f82e50cf6043c2c280cb005e00ec6f58fa104aa185c0374585818e5e1c1418fa7038e084435c86991f56181c1edc8d5117225e436041d3818e5e1c1418fa704221ae434c80a503a60d247d483558e9a22fc3a68b80838f0b942328479038d074e7d5860705ca243c489918911721af445481d286930edc5178ec123063dda108c2752f0d074e23281c788e63e84bad867a818f5e1c17782d512ee074c06382752049031e30197870506424416a82ef05ca12ec0638e190422071c02296890d5a0eac0bd81b3032e00ac03180891fe608b4442421185aa0bbc0e381011dc5071e39281c728da08420e3c72505aa0bbc157825504920f6c2c28ff3212a1cd4399828d210e425c9db9080818f042c0528283212208e4bca88f9118e465401c82d505de031c065846508f211cc842908700a648642c28727212a4dac77181c728ad074e4bb86032f0e0a0c848860b05aa0bbc17286d904ea1ae434c83491dc60d540e98e1904725e5447d88b9227a25e6411839683a7074c5558ab683a7017c02282d505de5434a32817b02fa102479b8ff3045a074cb2a8a8b0b0a421433f866d2ce10d5616a82ef09760d521edc22b049208441488ff286ab5a241d5869902c2043c08590871c3205f41aa822b045a3cdc7f94355808a5954a02908508ca0f6c218814110aa13fa1a4c2832122040416a82ef12f20d5411d834906ae161455b8ab9149a2a943ae8b9e92f30844a348297210e42543a98ab692ef0a04bc346c58d8a0bbc16a8d568d8b347c16c8d0c8c071b1430149739ada0b8c6884971821e032a4b3cd4b1abe0b5468a49618b8a1a9c974495f82da09a2301ce6d05b239c2279c40f0076180c23884f28b0b0b54177908c89272e1c5c28b7b09262df208dc11b0b092576a1f8d9092a305541da48cf8a121b923bdc773236106262bc818884c700e413145cf8b865572131c0a50ef6233c465917f187644842e7826285e3254478a8fdb05e23eca4a8c9511ec20bbc7a2495185da0be485b494f808a024a4a6d0fd1f9a0b8c83e494b89ce139455b4949800e07045d644d989e213645594945828200aa49fc6212bf658a4166415b82b6069c49f49418aea20142948446927f068cb0f415b82b6068c432c00716c1056e0d1815b16651a564328694927b2b6c5b0834b16cd24ee30491d69257101449049238bd211643b24921901a120248fc647282924360078d8892131f0c3e387430e06214a483c57d0d8e279496d4905800e2e0228cc51915250fb61f68a92831306245494903abf22a4a430c861152509ae1358a9289c31384549461f8c3e2a4a417c82f1525207640e8a9292034de454948f5960e2a4a2dbc5b7152523b69788a9291d7579c54948e7a96a2a4a381c70315251b3e3678a928d9b1b34549427f84fe2a4a0f5c1eb15250a0e1418a9284f709ec5494287850e2a4a13ec27d15250a061408a92850b0a1454940d381a62a4a13ac2751525099e1338a9281a3034454941e983d22a4a36dc6db15251b863708a928dbf1b7c54941ed83da2a4a0fbc1f7152507d60fa8a9291c72cac54946e38dc62a4a46bc00f2085062636f818883f72e0400381fa91a75b0c01548cd8ed223264068804915f001c5b2489da13e1f7c872488f800e566a35cc6b91f0e3e5c16c8f88910b001c52b426d917609b2438c12704120b1a436c2332889218e00790f0879f) (q (ReplayFast.packedGroup 6 0x153c2a883430b361634286802d180a1274429802f023a35d44cf8d62823b153c2a88343007611e417f946718b500be2ce81bd0a1a00b460280050b36163424e885306ba02944bb835b023a00bc4b082ff064204f46ae4321805e16742c688530b3e06f4002802d082a104417f83491af2360c128875f28dd067e018859b0b1a14340168c0504fa12742ce85ed049e546c42985ed049e067ca8d850d005a30140de800506ba0f5c1ea832105fe33744a0836b18dd0c862a7855106860c8217fc0a50cce473446588d5187622e4b47893b06d620ac6aa419faa3601cc095854f0aa20d0c286802d180a338c6ba8d4d1b32349c6b1899d10560c7c3248c8918b211cc4ab40318b361634286802d180a09f424e819f0bda00c43119647000a0bfc6718d751a0226246a6434b86d62dc217fc54f0aa20d0c16b847905fe0c866ae8d4907ba349217fc54f0aa20d0c17f8cfd1a8a068419042ff96f606846248cf7063e33ea16bc50d19c23374119c36b0b61067e2cd858d0a1a00b4602827d093a167c2ce94e3037a09ec002819f19c6337c6708cd719ba0d3c1b581771625067e13e859b0b1a14340168c05093a09ec01881bd000a08cca27819f1a0233240bb8d62833f11e40cf8b7a84671634a71859b0a1a00b4602849d05ae2c0c0f48a411aea35346648d271ac60dac1198aec85af188c2c694e30a9e15441a1859b0a1a00b4602849d0b3a144416896290f6a2144578887f0fee2b7416b84791ac50b5e17f834b05ae0dec66e42d785ae0c7c67b437b8a1a00b46028d4d1986354423c8415164d0bfe286802d180a0bfc1bd813105ae22d46a6437b8a1a00b46028d011a0632fc23c841518ad0bfe286802d180a338c66b8131116900c62c6850d005a30142ce859b093a214c0de800500620bfc4bb897d1b0a23246aa832186d62dca17fc50d1afa25e46a9838f06d62dd2018c50d005a30146448c9718d24d2c137836b1a9900b6018802d0a1a4b8c2cd858d06f6240c15742878a9a153c4c040318062208c016850d25c61894288854d0a9e150c1c88251049e112427d827b03d21edc2ec88a52bda000417f8daa8063144c2868031034600b402a815125c60a1c2cd858d05061a8c24d4031805a0c84018802d0862154445483110fb522a60168513236a00b4351c4310aa21f6a190c50d25c6166c2a6858d0a860e441904031806222a42c6850d005a4b8c2cd8431064309f424d40318642153c2a18805115216742c688530a1a00b4971859b0a9a00c422486a312065c9caf6800119aa369c6d6823f0fbe0bac5f981e9187d0c86286802d0a9a150c1c88320915315342868543072200b2190c02d208a0c823edd14f07551a8e6b48d6b0a1a00b4971859b0a9e16342a18321120620146b39167114a35ba08ec11d19a500b646281f503d21a8c182831100a2068c454840903aa16742a785510b1a09f40de827f000a214c01687db06860d746be8d691aa633a4695836b063e310c5e881fd046610f466847db8a1a144c2a1863b292e50f4a45930b02950d762a7855106860d746ba8d5d1a923384692847907bb0c7c624435d8a9e15441a1835d07ba20ac4cf898719ba1f6c66c499f9a9a349c3edc36b063e31121eecd99130e33aa1aeccdf130e358a016c8c50d460c442ce858d034609fc4298305037a001413e81e91152102401687db06b900b62a685430882111c2a788c50d460c44402859d0b1a068c13f88530b3e0c140de827d03d201440ea859b0a1a144c031943d005602f4a38915d07ba21d44d4802d000e2b4c6d647db8a9e150c40287db133a261c6758cdd19be339c4a0836b0fbe31ca4cec54f0aa20d0c2a188051b32358c6a68d271b2a20ac18f87df18b91f6e2a78543100a35d46c28d5d1af6338469284790fbe08d45f4435d918a1a8c6b483051aa634ac18f854f0aa20d0c188854d0a86111c402835d1b42093c3ed8bd493130dac0d08b70930f00ec30484792f2e29ca4c0c647292d25f62868977105609bc5c7497999d235f40d08d0492ef250423c89619b3220ac6ba494199c220ac6754923837a0012464cd0719d606846c248c58a1a144cacb86a38a9a150c351844704a2150c2a68443088e1d7c15746a38b3e1544023824f29c2543435148a98b361634454827f093922a60ea851310c25a7c1d547dd95be1f747f587e31fc11f763ef87dd1fc5223e41882a502463f243b348899f363434037488581965a22436c1472efd20c618c83290ecd20a676e8edb0e5e3b6240fd37d10aa1d2a408c88f01bd1f6e6b482351a551f3684f8235201103c687280f11c591b5630994ed008e3092265c4cb1d623a3c3ee8eb28997132c3ed86d48f1b010c025817e8eff496c33f84f90af2273c024920f0a3e561a3b8c89b0a3d1d9eb358b6084f31ac413c475b912a13822c3c89525d6488c567871527f5036e968850d0ae646a49a887cd01b61dfc2c3452b87be2fec3b3852b0f321164a0a460183ae1802162c2a505891cce40f89608e53178449147118976232219bc891066d129644484a4861f224418746dd85a21e3229ac6dd0a691bf61a388108db312ec3ad46bd8082559a1cdc1d70735143e2df850e8beb076c3b794148ba717d42e946b98b8620a2135c6df04d500de10d803685870b0ca0a451da9fa147233dd59916a5197e388914124c2) (ReplayFast.packedGroup 6 0xeac09291be863b068c8d685eb18820b6409383ab0306453402296712e590b662bd83aa84d304849dd41ff83fe056c13d883f0dca037c188875d11460eac13482d90d0e1a3411986392f150b6613d80df03fe20fc3ae83ab04d2056c1c8806f0346092c21d838684d307fc41f875d02b609ec1c886e5062209a434b843a84d3037c3ae88a303fe056c13d883f05ca04ac1c886e510860c441348161063a5cac2bb9525086621a483082c7800e55e2134c1ff107e09ec0ad83bb074641820ffc0df2ae9059e2bd85730299037e3ae80de824f04940d1847304d2059437b40df81be5a240b083aa81bf0e5c06f81ff0fea1ff43fb827b108620d4b4486790d0619c40d185c70abe049c09191b1013a1bdc0b3806b0365059e16c819708060f2c0468186824f19e42e3855f0d0619c425d83ab26120614203808d02ce049c0cb802a82cf056c2d39763095a0e9c17840df83fe1fd43fb827b02ce0e5c44a815b01be001c1a0959b058e0ef483042d9855a101a163c15b07220b6403782d5077a0b1a1a0c24b06850b1e1a0959b1f9d037e1c89421077e037a0b3c7f702b609ec17287fd03465a240b38843072d07fe3fe87f704f6056c0d18397108622542ec81ff0aae047c0b3878f02ca16c416380df868a037c16c806f05aa3f3a0ffc27b0fee19e42ec83970fea1ff4188815b0346118c1c886330cce07fc8a6868888c71a8c13d87f70cf217641cb8895106a210c14183110346118c0ad83c10236345c6b082ef1b19118e8d885eb0d1217c43fa87fd03fe1bac219843917762f9495784628d4709ec3fb86790bb20c443fe87f5072e068c2e386330cce4fdc344467982b6068c467466782b6068c2f5935923621b92319c6f7029a004c28993ef0dd61d622ecc31104f61fdc3fe87f51416056c0d182e50a1211cc2ec85c7000e4d643449703087204cc17845d984f61fdc2398b63270111ce0ad82e5034611ca2d8c16129ad059e0b381610f1d118e24f88b30aa60fec231451d8a0a5d8c283447997060d6456d447384d2257c368446f82b611b41bf8b8316e22d9c2b487bf056a1fb449382fa88db2e0c1a68b6688770594185834287bb00ec304847923350e46362839087af228c45280fd09050e464b98d46870f5a240e988ae868b0efc06f906086230d1430a83ab0c2e0c44aba88432e5618642f1839102560c74b4443458c2a0eac30b83112aea210cb9581a30eba228c1c385df06160554b128165068a092cb0a943b0d1a2fac8a74311870e0eac3ae86170c2a18642f181a30cf20e5c44a83d702ca0c4492b43d7872e0a040ad81a3059223d4bd983a7102225321c3c3ab070e05943ae830b0bc6068c157825504960d0c8d8817e870f0f5c30a86190bc60e44095839707760c7444a83bc863b21fc18e838687af0eac30b86150aee5dc41cb420796ce081c5a9439182b6068c16482e4871f0e548168ff91f663b9c31990b285b30bbc16c8888817300ac05c9164871b1ea43cc847528290e1e0ad8b67018e29ec5bf431d82b624bc063831d038d0e0e449801e84a7222c1298b8686f715f4159435d8a1611e4236851c84a70704003825286b724043718a54869f12ec3ca87a312421014a0a434b880a0cc2171c39f2c4a0e8a16fc2e31bde37dc16f8dea85c70b8c70c82f51c210b8e16d82e31c610d26019947f28110c862ba89c52b06558c6124311a3622d8a182c13d06261d9a17fc76d0db20b8623a87b485af20cc4104085800e0212137ceb31ce608c473b40c5911e03143b342658e0a58343848874847f005c3d942378b1e5d3211ac3150ecd08ce3798bdf069a2f4a0fecfe31f0a08dc6fc41a1846a08fc6f3419f8122095a09ec43b27f1047608e813d19f60bcc685413d85ba0b6c67a411d9a92344c1708cfe81330e0c1c38b708063017c015402f901a1b1a006c00d038227f2006c9ff000e27f2002c27d005a1434602827f000a166c2c6849d171e0034283850d0b36163424e8b8f001a16742a785430ea61d843af8875100e00bc64c8dab08f2366a017c5430a9e201c2868c9919d900360fe8ce319d211bc672400584fe14342898005001a00bc002850d005a30142ce859b0b1a026408e830710a609bc13e849d006220ac09e8ce31a0206845c2413d98fe2e2c1ea8666806333ac46480311b3104762848004813300140d18508805f0014286802d180a144c017838f060e45e2017c50d0a260036028830502a1001613d800504fa248c6be8d530a1a00b46028d970b36163424e8232800b166c2c6850d005a301413e849d0b3a0034121838d000a09ec017951b10a60264052813d0daa047209ec6991aea35346b1896106d60b4c8c78264823b090ca8d838d000a00ec23c82ff198a32246c2802d0f0220946c4811d0c761d744b6411d8a9e150c4028d7b082a32aa04cc50d005a301409e402f871a001413d859b0b1a14340168c05093a026401782d719c502660168098805f14340168c0529c600bc08e8d75289e55a208ec03106963532018c47916f500be286802d180a00bc0d08d01046633ea017d4e31aea513c520400d8a1a144c2a88543006201440cf802f03460032017c19f0062166c2c6850d005a301413e849d0b3a06f4002811d10a600bc09ecce319c233744a0836b18d90476028850d0a2615442a18311001900be2ce81bd000a))) (q (ReplayFast.packedGroup 6 0x68c25d93fb01aa116424e837900a65adcb1f94c681ab21243cf883903462fac423806f06f612ec9fd815b23ee0cac128868104aa1fcc06a840709fa133c1ac83490d221ccc2eb8d4f05aa359206ac5c308ba03542d3435980de47dc1bd8407069209d423e43498afa166c2ca855f02c25a22195c06f10921e7c2be883906f6068c25d93fb2462201cb8a855d0a9e15542d3845d2d120ef458081ba85f7482c1cb920b001e1bd443f969905261c3c58c86a505f61ce458a42fb8f8a5a643a687ff05f315f41d542938526482c64e8c67072e003c1c281d08527482c4488293176e0ac60038b8485272244a24420b841638dc87b841521f5082e1058e35082e43e2105c4110b9107c63cc87a9282901a60349514834305142bb82ac8303170c9a440df814a1a641ee40db9be608ec0d0408790ce556a037c39701be056c1bf887f107e5a2403780db113622540038b8714162dc40758211038e566c49b87c1010e0ad44fb8583125a0cac065853909e24e1a075c2290396032a06dc3ab2d12001cb4480c701b6071c3df817300de069c1408275107e037c0ad81a306fe21fc5b88569056a03ac1158aab16a655e406588a303f613c40c0852f0256027417d81f10c9e195c5bc809117f62dec9d7898b125224d4193820b06ee0a441a48e1710d6384a0f8c5691d02489c8118ae5211a181c2d6897e81d75a2406d81c702b62dc415a80c700de069c13d883f01be068c59f80eb112e07ec32c8fb52176419417c809d1e8d03ae5b8887f170e566c49b89f7040e5d0206dd68902c2031c03784bb02b621fc1888b710ad203ac59f81f1170e228c3de80cb16a65504ad493410cba27dc5bc8985234a2dfc2d980db16f6217c5be41f181d6225c15740eb86225a24063806f0b8e069c140827b04ea210441a8843107e056c0d18aab16a6032c45183d703f64b344df84f1258e0e1c3c384290c8242dc819871d096e0a4c774406fad12069c13d883f01be056c43f806f018e074c1ac835704520f6c55588a303f603f4003815b056203ac09582ed2a9a07c47f0406fad1209ec41f80df02b6068c0038b710756171c1088907038e0ad403743879046056c0d180fd07723a248559061174240ac052869907ba048c0a88053214d06065bf82b103010bee5b88843107e056c1bf887f112a225c5c18b810ad203acb9580fd08da2d9c23782b50cae0bec5bc892507be264c9d78b7a81d72e0c0ad8b7f251e29ec8e184eb01d50d760038b7e8563056c158847a868b225c1e043418e9a0f22181c4fb0ae614ac1ef866d2bed08a60038ada83e71434ae9418f87b60d5c063413582ce0e5c09a828301be056c0d18c3d0da60274091877b2362178c2f58775109616fc0a6815102ca01140f9416788f60a0c06f8167072e068c18e8155123a58ac09a86492d12254404e815b034625440e98beb038e1efc0c782291ffa07fe555819187b6001c103418f82b606fc9df892e831706440c7818a8323064459b41bf91262e020d6c00728ed059e140839710920a0c0b385a3026a068c09091b5093a056c0d694772b5e28c4555875f15de313c0df80c31d160d5c0638bb4835b059c2cc859f072e20e430a813501be068c25d891d03fe0c0c3849415199e21dc3cc874d035a05349fb91348607059c09a839703fe065c0d180df12a220e448e827510920a0c2d18121236a12740ad937f2c1a1abc38a8525226a0b3c063824b04aa074c337850308860e3c1ff913683ff20e406f891d04ea168c30a8283034612ec5f296570f3221bca0a83012c1a44d4b7182ce82cf0e5c41c8849026a0fd430a828301be12ec0ad8275063a17140ff85db02ce259c43b88790d4e1c220b3c83901be24744248615034626a43a68303226a0b3c12a816683ff20e406f891d04ea212430a8283034612ec0ff9135059e09540b38303199e0a643848d3d0a050c0e2e2861509760d0438a84af0606169a1a0d28b1b4a14343da416782ce0d042e284bb0caa110cb1f91512ec64a2c14c43418b8a156c2ac854d07f6578c66741ff8c2a12ec06f8839123a09d4141874d15561d7c667826505321a2c2a4855d0ab21c248a884431a7a1184a1a81b283e714249fb81f315561a120a2c145128904d61cb81ff0506037c1a0962b090611ec0ff867908e60a0c06f8341102e483448e85c502b62eac17281a3097604d45bd889317025a24065895109ce0b2417885e30be21dcc21c878509fd04d60ad87870506037c0ff8341102e212c2d48823175604d478c87d90506056c3c381351eda182c7a483570aca0dfc0c788ef220223ec45c88930d7e1aec40a835c868307fc06f815b063a2eaa0ffc1a30c2a07fc3b7963d0f6a47ac1d541ff81be056c0ff84e3063b51dc188c0072d1107fe13a86150506037c0d184bb02b607fcb1e84e30622212441c891d063a1d34555851710ea09944d4868b075615242ae87cb0e121184946922b030a1ed44ed802a863b1854343913504aa5a245a783aa8623185406f81a3262a1ec4abb95ec83ff037c0d189512d1107ce8a6817f188246c2093c255227d037e0ff80df0ede07ca06fc0df2aea09ec0ff831d06220b6409396e307550c4606f8311068217ac3ae868486830c740ff81a323625b5c1d5431d908607fc06f827b063a048c1d58341016e05fa1a0c27b03fe037c421831d0246) (q (ReplayFast.packedGroup 6 0x341c5903f076e244c4a382970d36017471684a32786439404d87250e0e5d443179008813701ac02e8e2d001a0e2c81f8ef5076e244c4a393c321ca095448786ef22fe010c7e28d7d1afe282c39890f1013618ec11394ef24d6059421f84370d9243541678fe70d79026e0358ef520120206a01943080bb01ac0068ef51f8a01ac1c5903f014e0a5c1db890f122245fc46c8a4921ca01740f190d528564374251860c80bb01ac11b400d80d63bd47e28e9f184a017400680811c5a01ac07f875f2bfa402414e8a968103003402cc75f079100360358fc521ca1acc035800d21aa43947e28e9f010238b407f8059082a5942040c06b21ca18ac7e28e9f00720204124909f00d61814157915d25221c9487888fb0fc64a52040c06b1f8a439474f8039201250c447f88f3252100360358fc521ca181474f80390142427c11d809b1c5a03fc02c800d02ee3d440e680810812083c1bc90ee839b01ac7e2909f04763a7c01c81cd1182230c45388f3022a59f416891b51fcd05de11d803905da05dc5ca967c841f01ac872909f0476573410788f882cf10241bc409b80d6427c7e28049086253bc804945505da3f9c032c3791ea1017603581d91dea3a7c05086f121ba040c25180651c5a026c872912d09e64354024909f04760174804824905fa2a1a04dc06b00ca38b477a8e9f21ba040c0509751046a4022032c06b1dea43742518e9f02060284378826521ca026c30b80650812059c71e9009045e017204dc06b1dea3a7c86e810321aa127cb5e847122862b12032c06b21ba185c11b806b1dea128c3788d7d1afe0174804824b01360192132c6050c561cbc11e841726e108e6035800e846f08e484f4235a806017602e829d2f6908ce3e690e483a3311c80441c38c2a17d20d1c3bb2195062e3b0886282cf01ac3ae886281330264615415b80d6094c00782930f42053c0b3815b07762cdc0e1878b15b5059e03582530f4212ec43f881725d21e4c3ce8747001e0a4c0a78b7103160db41b883b92c7a01ac129887f09c2205c97483ab0a0605845ed902082b701ac3d0800f04a60a4c287814f16c22dc41dc81c7056a58f40ad814d055224f4799415b80d6003c129850f05261e8425d887f102e4ba43c9879d0e8e1384b29814f16f62d845c08b7116a62df41dc963d038e0ad42278b7f0a1605845ed88850a063784810896506e623a20a7c00703822ea41c08ba4826b07440e081d1000e2ecc4488bb6818701ac41840a380d63f2411a406b84f601aa042c57727261e42037c575029d01ae1e5806b063a10e4037823724220e5a037c167046e01ac037815b0346021405183492d122544119800711025d0c04e81911ff9028e11b806b07962bbca3b8a31026a030cb4483cb00de031c14084ca810b01ac1d580a3063a0e5c11b96890346056c172806f12a210e4141815504ea12ec42582c90b1e178c2f585f104ca1e143a9808505e110e60b382ae869301bc0d187c50d85059e03583490796059a1a4c28300d601bc11b8801155657b4129962b2d1201bc400806b04a6056c0d18951018e071c0df949f0761036e06d8348846f5a2411b83cb155601ac0638007037d08dea848439079601bc0ad82370de60d5cb54912a846f10e40d1806f02b65a244a88007072e08dc0e3819116e20ad4ba18fee88730f2c18e806a87bb3ec47fb823121510d266f98349194a37b21a4c23d14b90bbe20a9056854f4bfc96f85ca831f0524233815080d7221413d806b050201bc06a828307565a241cb8823031e0404087810b11a2394c6ec82a7135e45fc880822b055e1d7c10642a780d60a0c0378e530c1609d470786992bae1aec23282a70e4a4dac283842f1caa1c9c727418f82c20a0c035806f01aa09d46e28e7d1d6a041408886990c1639a4757818f2f2a23ec45c95d70d761194392914d0a0d063e6e284a9045e460c73b406b850217b4035806f1d2a056c0d18e7305de0bb416a8eb71cd6461c74240dfa2f2138a018c043015600c2035c06b0bda01bc0ad81a306921b5c271968901be18841bc8529084a0eac05184d10ed61ed206fc5ed00de0eac06f806b04ea02fc1418397000e212444282af021e08ac04897af1ea63f741ee905481bf056c55583ab01465a241cb80071046063c141827500de430481a80df215d0d26b44806b034658f40358fbb0bda068c0b681b5036614241fa91792cb201bc0ad8397110a212441c810f09624fc2035c2830bda01bc0ad81a3072e0d242c58bab187a5a2402291b102461dec4af81b30eea0eac0a884d10b7e01aa219c2ad005510a60df8b82880f2dec5c195b716fd0f767e8897e87af154c31f87188797028c1d543bf9ede3dc43938f688133026433a8b84874f17ac2f1874311c50e460c080f8871f2114022825685670acc9fd43878d26414a1bfcb3f06a22d9a1acd00f0657225c4264237834658f206ace73021637e2051c32b2d12254c0b085c7046e068c06a857d097601bc022963f014629143298806846f08dc1cb425384a6282a1a4c5932f0508de06a806f173e15f40d184bb02b64884b1988010f86498c2ea9123187a094c505873709320a0c13a874d046d035606a806f024f5b5cb9440d5824e03541cb412780de2004909812681ab068c3cf80d502420544022832b8afa106a06ac84910720a04423806f06f6) (ReplayFast.packedGroup 6 0x174039824904aa0e3c2ac87bb0fa61c6c3f784bf000e2d842648fb914da044c46d8a1f10b62e1a02ec06b1146213415780650e920172032c06b00022134505825304ae019410d800716c21c6cbb48fb90e4e3f8c17390bc80ff5a2403581230be6048401385130b8e1ca408f801b0dc6309406980d10b821ab49be938d0ca60ef422b970300fe0abc3b4838f043653bc3b293fb227e0c841d6407f80d61dc2034d789029501960eb821b0fdd017689a95fd0c6e0d0a02dc7430e0a227a02bc17d129d010e0358042807b01ac01e40439f9608c40ae404180d632da01ecb4700be29ac612403b80d60caa004c009110900de01c9290801b1d4cb7d400980d600340048e2c801b01ac006810b1d3d002603580371dea003400490ed00762a4408c824f184900ee035800d1d3e043c86e403780d600340808e9e801b01ac0069009001243b401b8e2d007643740848ef506824394316827d1f8a181401e909f010215c447d898309da01ac87290dd09e2198a01ec06b280500ee035827d1f8a00248768117207e00ec77a803d00825a1ca3e90d528062b0a020c06b087a10c48728b4121a900f60358fc504565bd48b6909f11e23f9c17681e31ea2435421883788077017c25b938c806f01ac13e8fc5001a402400490ed045e044408290dd1dea1d4c33e402988121412006c06b001243b4a1e8e2d001a1d4c0668029020a3bd2014c06b0c8259fcae08c24801b01ac00490ed287a22ac7164009801206f4035903f00d600a47168009001a090c8048291152e04140858ef51d3e02ac5fe400d80d60034004827d1d3e042c5414029801a00241279508801b01ac115800d1dea00240de903f052e0ecc74f8101152d0036035800d1c5a00a48c181d0805301ac078800d845600241d9806b045600246be8d7f005201ac74f8009001a08ac0de903f014a4374023805f012e40245178911232a1f34872843721aa00ec2388970801b01ac11580091afa35fc006802992f600dca38400d80d60024115805f008e025c21e8232801300f4004822b00510026006800900d618bc3158042801301ac0208e9f007a00347e2805721ca460c804909f001223fc479940f03c63f9c17690d517323d42004c06b213e00340208c25016a3a7c0048e2d286e0c6c18f9075135a048c085817902fe293202bc06b001a010461280b51d3e0024716803d1f8a35f46bf8605149223c447d88bb1306016c86686650e5a102420a90f121aa5ecc2428057062e01ac71681ab0756042c89f83a880af01ac05a8e912aca015c8049425250e0a6c18d81a280b701ac0048e2d1f8a292447c88c700d619240208c251d3e0024716803d001a1bc4431876100b6402408580b10cae282a02dc06b10c61f5cb9387611146205c05a8d7d2aca4cc443d889d274243bc41e84b0808301ac0048e2d007a00347e286f11afa01041c588f111f640fc4c1826d2012460c458806921ca181431580291556427c02d90f100ba19943eb889d21de5c9c451883d106621ec25893a080bb01ac20a96fd21a9016e035940b154d00a6035915d10c50026035803d031601ac006803d00b243943158029213e02047e28f4b00121f8c878402980d61c9401483c921c900a603587250de2502c878800980d63f14302800d213e020402f803d03c223c447b88bb123623941578249201209b4014903f219602d41c58e91101206bc74f805b007200247a8405b80d602d402f8d7d1afe01142fd8115024641d418f968321de0c5c41e97270ff21fc41c84009825605d40cd813716c20454004831308be0c6c4d6403d80d600347e2909f007a08ec1168043a1ca460c804403d80d6003402d8e2d213e020402f8fc500ca3d4425d803d0086017403f968103ca43bc30890d5086e4fa402492c90a4217ec04dc15f030501fe035805b1c5a00347e28f51007a020486e88f711ca542c03f80311d3e043c0cd825514ad01fe0358f51022a04dc0cd838b1d3d017603580431f8a01947a8803d001a016c716909f0102017c86e86f121ca44b4302862b2cfa1d9c47b88fb063223944c186630812103c86a80490c420fcc96485fb0a2a05cc08a8138808701ac7e280651ea200f425d800d00b638b484f808121ba1bc461280430062045402e90e5225a1814315967d0ece23dc47d831911ca260c3318409081e4b1486a81730c420fcc28a813880bb026c478805c80cb01ac006805b1c5a017c7e2804500ca439405088f104aa025c21b807e814301ac03290e500b638b4022800d213e020402f809b0bf61d9c022800d027e0954a86409b80d630ec45d800d207e460cb3c900880cb01ac006805b1c5a427c04090dd1f8a1924302862b0e5e026c47d89830cc2198c44e806521dd026e03581e11f890206035805f1f8a534c17684bb1ea2011409185fb00623092032c06b0812103c1bc90d480bb01ac84f8fc503c64a440ef90d521ca3f9c176843700c9016e03590dd001a3f14039803300ba460c804909f27120f1c308860f21aa43bc02d81df05a2534c17691b71ea1016e035805b1f8a00cc06088f880bb01ac86e86f121ca44b4302938a808301ac52481e321ca50ac86a400d80d6003477a8fc500ba38b4021838b207e0edc487917f0dde026c86e808120120934a7790e50862427c30290d504760104890408180d6020204dc06b1dea))))) (q (q (q (ReplayFast.packedGroup 6 0x1d2a018c3ab2d1205849be81b9097600c40bf406580d60ca202bc5df0bd60b82005c3ab00d6015c27086e300ea0ef41e08c25004e002c03685c110a2206c069954d00fe0f4419794ef00c901fe035802700ae13843718075077a12ecaa683c1184a002c0368a0b04a621343bc86450b8221441cf817f01120954430923102d2219400382ff2f5a0efc03f8b5d16b616045aa407f80d65bac17980aa80eb015c00582af00db01ac25d851e801701ac2e086e300ae214440d884d09c2309406980d10016299c39183c10e3e177c2f78753034a189c29082d92605002e035805709c20f04005800f800e2d4a005c06b00ae13841de83c10dc630940368489004e034c232882300fe002c14b82910102003c1298aab09f6029c05880751d7226cc769407580d6094c0078ccb018205fc03a40c19c0626cc6ed40b184a61d7c25a8f811efa332c6f38075082a49fc14a40a780d60cbc182408180d6309405380810156180476440819eb20202053d01b0c023c32040c06b0c16575c4d7917f2f26079c1159665055e0cbc3af80a7039d002e035848909c21b8c2328823001644247f4911d21e63dc426f893a8017122406986e308ca208c1298aab09f61d7c0408fd31fbe3f9449d8699135626bc61d9189001637d419c86131d8e26547c1408180d6094c0078823010202c47b54081abae26bc8bf948f1eca3d5c52481e31bca08c43098f2280ff01ac27080270dc6119441188d700fe41747978f9520b2094ca47872511f622e435f407f80d6235c3718c250912138401380d308ca208c03f8253155613ec3af80811f223e347c985ff0d261b044d79189001637a419c861309690206129882301023cb4058c2f310ca186c0d640818c161a4c36089b3135e3cac793917f03c629241188ddd0c263c7203fcf991e62413482d948f0c121a4c9b9406d80d61704371805710a2206440d884d09c2009c61284650c4e4f4403684d914162aac3b183c1289a02040d6807f01565bac0588f3120ba416c1798d3e8163030488e8f710d3202c2060c69b05223c9480d80b185e611aa055cfe91f0a0a447cc407f952e001c26d8b5680db01ac9e8884d184a208c036825315561d8c1de944d063601fc7ec8f8f1efe0a44a508081995a19fc981407f80d6003c411807f20a23d74887901505e60a443b3861b294101fe30580ab135626bc45d8c3b22fe523c7948f211ebe0984517862f042d01b6035905521c63f74888806d1ec5015e03580270dc63094040968900fe205c1dc8313041257240ca976300ad02aeaeb83870d8101feb44807f004e228c4a983aa81030204b4440a197520e0459b408180d612ec01386e3184a034c06887eb01022d8c1d5408180fe009c451806b102e0ee443288e32c7a04f203fc06b004e1b8c61285c10ea20d1403f8767065220cc09e9179032a558402b407f804e0c4c03595a50dc60ef4a17875d0ea2009c61281db057e0cbc1998861106220cc3d5960305820a1c608806880db3cf4a474069880a157c036864680bb1d44b4b405b80d6016c7d982e91f81016e03582f30785009e03586e3184a009c034805b00d612ec43080d302a21e7c02e88e280b701acb4480690dc63094013886501a605448ee85770a6a034425d87eb2c7e171c03f95a515560c0c5e1805b018e0f6c1ab808105fe0e344f687512c0502062e382c72a260ef41ee405b80d615dc29a84bb0dc6213447183a7018a11d402d407f80d601a43719689184a009c069815123ba12ec43080d10fd60abc044806b10ca15dc29a84bb0dc6170406580c7000e2e045a9842900fe228caa08b8710a221341f68887079e46d4b308b7880ff01ac2788007018e205c07e88e308da071c3bc87990f7e2c9405087e913aa2df42bf89631bc101a60359689004e1b8c612807f00d2192c03588610102034406988e30dc621343b086271032206c2ce875d247a2aac2e380a30c6a02ac1f48523105e0d2c1ce40abaafe0f6c05396d480d301ac03f861b2b4a5a240d6807f15565a241ed806b2d1201fc3718c2501a6009c3258861010201a40b080ab0c8a06cc4588b4704b502ae035968900fe1b8c612802710c20204069806902c203443b087510eba20ccb0187ef014e02ac30181b306f2091a055c06b080a5a243718c2501a6009c03481612b4a036c8ce821f06f2091c1de81ba814f22c45a380da810301ac22b851f080603d43a7407f80d65a240d3802702561b8c612807f0ef21eb43d5879b0102138443f81fb0c96218405084d9014b001c34f8b7e814303d43a394f68103192c03585c10dc61e8445188511036167432280d300d2058418485c701a221843f782af0112087412b93590efa5d5203fc06b0dc62134471881b102e206445183ab097618d41088769055d017640d859702a247742bb853502c624ac3a1405780360172013c06b0242144c3718c2501a2009c40b976300ae5a2202ed38d0d59015e00d85dc804f01ac00d86e3184a0344b4485dd00d617043718c2501a2006c09181212d1201fc01385130b8e1ca402e8aab00ae115c8fe851f09ee4fb4419875d044a0eac09f876700d60b7c442811109660f6a02bc11f0242144c013801b016e015c35684fb271a197c0a9405d80d6047c0918027003602fc1298a0b055e228c428884d101616843b686ad26fa03849c6839f077a) (q (ReplayFast.packedGroup 6 0xeccaed824101d6071c3df856d0cae168c0ca819702161ac441d922706a6074c25d822910ca02a4015840309821b8c283410b8b46164c018856d0cae007c17e87790fca27744e1873f0de2130ca7594950262002c4db802a81df037448295db048203ac1d882c7046e225406380310cae007c40b827913ba270c39f87410de21ac4077810b032a06bc17e887d16be1f3c8e59135049a41fa085c0ef102e037408585070a3a0014005410b81de037411b8895120a031c01880eb0482003c065801f291a0eccaed827913be264c085825100160812085c895018e241432b801f102e3674bb1820481df205c06e8237112a241406380310cae03ac120800f0196007ca4683b32bb609e44ee89c30e7e1bc43a086b10ada02ecb27838b01de06ac08584bf1d5628341fb955902b5042e01885070a3a23d467383d30216107a0d5c0dd046e2254b2780ef003e241400780c70062032ca4683b32bb6195c40b80eb048209e44ee89c30e821ac4163873f0de20e2c07a8593032a06ac0d785fb10fa43ec2a483ab2f5e014c0c14279803e24140078031019652341d981c70f7e15b432b845522521f9411481d30ef2219405484bb10aa07a4152424181d608dc44a80c7038e00c406e801f0482032a102c5cb02b503ae075800f01ba08dc44a887b0062031c482801f07620abc37880cb15ae26f448a948d07660ee41a3816d137e081437881b9103e038425b808d0f1a0a8c1508367051508de06e8817076200c41da827925ee16fc2fb823710ca0cbc00f81c7120a031c15a8657211d09e606e8297018e09e41ba815a84f3576c00f803108ca0a04283827922050a5e06e87d7046e007c40b8031120a195c14b83278dc60dc214bc0310502056c882827987aa0d7211bc817046e551a06ec0dd018e12eca09835881bb03740ffc4bb052d037600383b1006207fc06e8b7e83ff0a0c0ad40dd800e1f5c9da82c70506071c06e8865056a0d34203896f125207fc19340dd800e285444b80dd0de21c3c38587130fde0ecc13c821c81bb001c50a93b5038e0f5406e803b0ef2146c33489d727be2aac1ed43b3800e2df21d4c4ef2a210906a84819104810e0e05581a510d60f1418f899907160a541e4828a86db1f14435836d0b9d062e0b0857d0f8a062c0d185050b9e060466d85a51449079e37d81e685f71bec2698d930d4226f42bf89631a850b86b70885482df100c044816e806300c450d42cb8cb613bcadd42bf8f8a21ac38a8717075109de15f8184818b18d406242538e722002037c7670d8e0e1c032806f0e2106fe25d82f911321f143f088068327139c0c9418982ca057c165415b800e2dea09ac31916160b8200fc01f037d04c60ea81d90015007e09a801f06ea094a00fc4bb04a604c400f84290af20ecc00f842917022dec2728383026204d443f8da502b6062410e401f800e007c1298007037e09dc17d84a107820eea13bc1bf0706094c098813510fe36941e1838f0f424f2413b43c3829e08e21e0c1310af204d411c887f246e0ecc61641bf837e11ea1c1c1bf026a094c40b887f25d211ea0dfc1bf112622fa098c1310852001c1c1847b026304d4129813129520eaa098c3b710fe04d412992f705020bec40b83c127020ed40a683bb000e08a4432893d16f22dfc09884688783282cad0813504a61f1443f815b2c650ede4a48b7a876712ec2c38134875b0b3c891806487531ce4b1943a7a2b206ea1cbc14d0279029e00480a70e4e078a1c8c391072d00be3b4802e80d701ac1d340d980d603621acc06b06b10e760358c32873701ac321439780d6511a1c8c06b28150576035815c871f01ac85f411d80d604721c3c06b111d0c160358304818b01ac062435b80d60d6a1bac06b0eb50dce035877e828701ac0a142c580d60b121b8c06b240d0db6035890c80fb01ac03e434b80d624221a4c06b11d50d1603588ec868701ac471434180d617e219cc06b0dd90cce0358518865f01ac228432b80d61b72194c06b07d90c8603586e6863f01ac9f9431b80d618f2000c06b00010c4e0358eec851701ac145430980d6314a181c06b09c10bf6035923c85e301ac76f42ed80d63282172c06b10250b8603583ac85bf01ac57842d980d61732167c06b1f910b060358374857f01ac2dd42a980d65e8214dc06b29710a5e03587fa852b01ac896429380d64a9a143c06b2b7d0a0e03595a4827b01ac09e428180d6547213dc06b205d09d603591c084cb01ac7dc426180d6529a12dc06b27a109360358b6e846f01ac9a1423580d63c5a119c06b1aed08be0358f7a845b01ac870422780d6213a10fc06b10a50876035884c842f01ac428420f80d63bc20fdc06b1b01079e03590de83cb01ac87341e380d643ca0edc06b1ded074603590a0839f01ac80541cd80d63f1a0ddc06b184906b60359070834b01ac6bc41a380d6431a0cdc06b1e99062e0358d7282fb01ac6c4417980d6436a0bbc06b1c5505d603590e882e701ac84e416980d640120a9c06b1d35052e0358dba827301ac7e0413780d638a208cc06b1fe9045e035909a820b01ac76140fd80d63982078c06b207503060358dcc816301ac77240ab80d6438a053c06b21d50206035900c80ff01ac3a186cb240d01d606386570063001c5bc402788ae32d2005c06b0016009c3718031184901b69be81d70736) (ReplayFast.packedGroup 6 0x3ce203ecccf035215740d94015804600540ea81d900f903760c680b122aa1c4c4cd87d124be03741dd428f851e2f9a14bc57b00610a3e00f81bf15e90a3693e938085171fbc47342818cae11ea13cc4450062374420b840f1b9d082e10580ca814f0e4405340fd820e043407e4153826e054c1074277914200020a9c10701fe054a130c447006108a61148ae2849b1d0c2e0821e848313ec0184237902e087a08ec111110900160028509023908be3ab88a0844f336c45042218e12227a10bc16103f5081609f817e81b3111406c803083f71ab446941e7882a00c20f2c57d2d92157a0f0c27f093d077e13881ba83b7144c41b41d787f600c20cfc6490cae067c01841d3adc600c20e8c94b156213c464241cfa8a22d220e6c1e505d60b4c174911921160fd47b241ab8c42030a0d1c69322f9065e1439114831705042de814510c2467a08cc5290f6d02de2bc89e08167075ca898777238d00b6286802d180900f61d58aab016600f405b817f155602cc0c6803d016e542430d8885006201e42be889b043a1e7c3b3837917d60d6c19f830d072a08943af80da816f226c0c6821d0f3e186c05b88e11136063410e861b0ece45e409e403d8c36226c0c6821d09760a6c33f8373023200f415d411991365424918879f02fe2fac11080da81672aac30d889b031a02cc10e410b8c921a04add9508820b158495140eb91e2077a066ca6f0741032e2228030818f21fc00f818d053502c62c785a1042d02a69fd8226813b02440184059a31a016203ac457261a00c202cc0b12a12027405480310562071c00385af00b2031c440865d06a201d46254059837e0162058caab00b1027683c805880ef1c4cb89407589da032a036d5852451016600780a90562241402c807701d61ac435b815b00ea0ee492289bf019a01b203ac2af120a02a400f82b1016203acaed80cb0d6e056c03b80750f8a219402c83b1038e0b1c15a83ab02c2062c2be83830a0a115c1b694952a4e027432487c5031614fc4a1886b2c7a0bc204ec3b1055e02c443281c7056a0b1c48280a9003e576c065807700ea1f1402c803107f20f6411483b302c2062c2be838306da0bc404e963d04ed03ae03b80a905620ec401880cb101e007c07540b180ee0ec4054801f0562203c01880cb00ea02c40754075920a229403a83cd01e309540ae40b181520ac448286b702b607a4358807700b21f5c3e280b100da21ac00083ab04aa14fa036c1b7032e1c840dd831301a601b2058c0a90562241435b815b03d21ad4168822b00ee01641d88031248a071c16380f10216115ca7b83f72a4e068c1fc810503c223dc499836301620a7408c4105820a0a7411741a383f607440ed81cd04c2073c16c81e1064a0c8c1bb88f7127224cc2a0856f06c503c6aed8905076614140f34087838e0d4c1144077819600c4054801f056201641d88385010e2414275856727c226444e1898b12c616bc37a809909560ecc078810b0a8e156403b882b2b160e4c063410ba3a21312078c4eb0de21c5438b85b50e7e031c32487c50e722014400854b081501de01884eb01520ac42b393e11316258c25583b303d2263c4ac898d0cd216bc2a3855b0ab20fdc03b841d0c9201d49ec88050f4e1e5c5bf80a50ac604ac3a381e9248a21c40d940778ab6151c039807704520af40c280ef82560292043c01f120a13ac2b393e11322270c4c789590b5e5424afa8d9305f61adc37883b302b64b9406583f7059501661578031003e02a415883b1101e032c02c86b1120a576c04380ebab960972043c0870561016648280cb2bb60ec4054801f0562203c01880590012021e2d7825d2b1626344c880c71396270c3e2882d03960e4c2be822880b3241407580a905621adc0ad80870152007c15889050d6e056caed80cb0762001c50a81cb045203c402c80ef10ca05548f98cdb16fe06bc3474059920a007c4528075079a02ac02c815c81e3001c50a80a9056216bc4828031013220ac07780c710f6586c3df81c681df05842be90c505c1021e07580f3120a032caed80e10152007c15880310de2506404380990dea09740f48997132206ec46f89c3017e034c0e585b502261fac1149233018d021e07584b72832032caed801f0152171401880f101560694452886b03460b1c146816d02d2021ca1e857d026e01dc11440eb81c202a400f82b1120a00c4ace8d33076502a606e8237112a031c075824101de256c4ee8279046e2254063803101ba241432b80eb038e007c077895b13ba115411496d5046e225406380eb038e1efc06e801f006215b4482865701de256c4ee87e50ef2115411482412252074c43280a9097605844ac89c1001e168c0ca819705fa00ac3588089037207242e88905003e56741d986fb0e7503be0078031046e2254063856d01ba241432b801f0196576ca4683b301de042c0ec80bb035606540cb87210986131ca75949507ee218420c83d311e906ae40b81b710d63fc4a75410b81de037400f8905001e08dc44a80c70062032ca4683b32bb603ac32b88170b8a042c0d586b108963fc428394eb098a163c2cd85470ab6100c200821f227244d48279013051e3bfa0d5c0ef01ba007c4828237112a031c01895db01d6071c3df856d0cae489c1a996d50451042e07780dd003e24140078237112a031c01880cb291a))) (q (ReplayFast.packedGroup 6 0x8d40ba8f6705e63f82081c76f250a09c207ed3a5272606ea060c08f018103ae1c5827d00150306045802a80f7064c36340358b1e168410f403382c60d62003ca0b000e0a140848033079204440a58dd68067001c50580330e561cbc1428f048067001c5058f070e6a0a1478540078212132450584ef067e13740038033018213a401a8e67055e093c11582551d8e3c1c39a86051e1625fc4cc8828806b132450584ef067e1374003803301821cac3978731006a3c34782825506f100d6505872f099213bc19f84dd000e00cc06084e9055e08ac5058249049e266412a88291d8a398c1318ed08067282c26480fd021a041c03d82af0e561cbc1158e651cc6266413f824b006a396472f8e5b00660b9c13680ea8183282c06083850e561cbc14881031b8236fc157899904fe092c115836b1b6636e46008db48523282c397872b09d236c46ea8dd3055e266413f824b04560dac6e38dc904c70a4413143859b86040c6eb414b8e563752060c14b020603021b5cdb70206372a0a9c3b102a6000c666836b0b4e02ec705413b82a60e145a9867b297a2df201ec03d135204ea1d0c7c5128628ac402439da0620dac8344395847200c21c9c48701910e4611e89d30061026e09f809a870f506425f41cfa8c205940e742ab8556282a1c1c1d705c64ce203ec2fb00fa00c2122c45704890e0611c855e80c7018c04b43798eba0aba0cdc07703350dde16693ee86e7274c2af8097056d0d3650582ab0699051e2bb814686e300ac0af82bc86db15f492943638db6282a1aec62106090d6611e855e86a30fdc93981d6841306fc5054147828e569c104434d85c6075c17d43479556282a19fc1d709890c7611b81d700610c5612c82cd0a5909160eb84c083cb50bc0f241cf848a073a163cdd1019500be25d802e84f3192413c424d8dc60932082c5ab020904c616383a280af015c98c407f826201fa189c5c107390b5e3b682d685271b8c149400585a20012186d42f12b906363718a0c8077063401d40978812025a182c40907e50c0620483ee85ff10243464031889200c217dc44100610bc6221803085d713d401842e389f200c2170c42f00610b662188030859b0f7c01842cb87c600c215bc42500610ad621180308563108401842ab8cfe00c2151c67300610a863368030853f0f94018429d87c200c214dc3e700610a3e33b80308517109c0184289885a00c2045c08b0061023e047803084b315cc018423d87fe00c211cc3fd006108de2bc803083ff12eca0a41fd904e0e4a0f7c5f10ba5079e2e2869483a304c435c41c99f660b4c7d140e781ce392a0e3c1fd099a08f414441c1ab4e00aa0d4c7251149066e45296a883271a0c0184007800e07045d740e981d20e9a0bdc5c10dc608da0a2c57d0b0d04ee7528e3b1df503b66f88ff9205a42d4bd38e8c810b02141d540b981da282a042c07d010a05fa048c5c50f9e157a042d2e32292015431293d303de104c2b982ad03aa4b8c0a291512292015431293d303de104c2b9807d04fa021413f821e810b4b8496e81c903aa16842d2881b10321d0c3a4924b037a090c21580bc80fb01241d5807d0c4a4b8c20993d3229202440f7405b80b604ec78a82e7033501f61d58e01009201f43bc91510c424a4c9e98ae1012210c421a950901720214358818d1076003c0e881a90c6102e6656914905fe20cc1978304810b12ec04581830a1a155c042815f017206ea09dc05b1e8901f61d5807d22920adc09d858d0b3a087a09dc3ab00fa04ec0bd831882770eac024807d22920fbc04882b7084a10d457085e30bbe0bf4a2882cd055e0e8430d87d5062a0cc40da968880fb0eac70084bb03261b3436f818d056e5c7c286852f0aee0244218817b2a1204ec23d800f03a201f43ee81a9a17208ec886407dae4201f4451419389760eac02481930352022c1c3802a835301241f885e306561d9a0c9c0490042064c0a885bf0682028a0c9c0650ecd04ee3cf8710807f00fc09d415ba092103c20b8e08829f413c82584111c19046e00a847a81cf443420a910281bb0ea423d40cd8aa24a62063c4ed110902be2738b7a81433a9c6de8eab088a079a022c1612dc244fc5b1804510a901f638482cc807b0b8c08d401f801e2eaa00ac89b007a00543d087670f3e0e2c13e800b001e2cbc9dd80de802b226c0c6821c801f007c43f800f002a06fc14780c7007a01f41d596d52506194c1de92fd29b649fa03ec015051e031c00f800f037e0eac0579754802b00543b38885047207140504015803e003c30d828e801f0c74007887f051e007c14180dd03262212007c28f10fe007c18e8817002a03740c681ff050611ec058821d0472003c311807d2c1a1c2466786f1019a1d9c073838116fa2dfc5bd82ab0062053c33d8884829f205c00a818d043a188c058960d0e12333c06687670de207fc23d936912d225d4a74812b025e0c048df40e78472053c5b8407d837a003e147887f003e0c7423d80c700fa0964147887f003e205c06e828315562214a84828b24be333ca9c81a9073e1eec0e38191001e0ecc0ad8351089e039c14f8919122e22f44969641094d0a2e40b801503fe063410e870b0e1e1d4c390828b00421d9c8bc8bbb1e7101f640b801501ba07fc141818d01620874b0681bb21462cbc03e870f0ea60a2c3b391792776) (q (ReplayFast.packedGroup 6 0x206c4428769042a241c01781ed059d00ce075803300121b8c25d82930b0a06345dd814d17d6014c2cd859508b200d42be802b27f61fc40b3815f0701002e1888b6100120dd42e086e30976002c02382930b0a49bc5dd8beb116e014c01581230235011e188800b16c200242e086e3008e0d0c1a080910c4d011e188800b01a658fc0198b6106ea17043cf88332a564abc13491fd023500ce00486e309760c9c10e881b15d2189c3cf879d27f6034c9dd8167029a02dc406815f0311002e1888b610012282c2e086e30016161493788b70266016a005c0090dc60444a9588b70c4e0d0a004c311008e1de45b080092a12002c00482ae80170c44120888509ee003c00a847b1c7e2df2004caab062201fc0198b61008e002c03086e300120c9c18195af09c604240b3805c8213002403f83271032011c00586e302ee0b3402ec38b14a900261888a0b00fe00cc5b080470ef2002c03084c90b821b8c232883307160494451810905d600240a0805d16fa1bec5a9405d862221fc505847b0e7e09944e0805d22b2261419e846d0fcd0506188972104562d8453882650c521aa40f98368801300240a08fa705a63eda0a0c00905ce0b6c8334125862200cc5b08061027901fe03f889b024901fe18880470f3a01842f9879f00662d8403f837b072d0496188804706ea00cc5b0800b00c20e2c09e810905d6046e05c871f04c904262e086e30052059c99b4103813a085207ec2970aee0c12048c8b7059d011e1888b6100c20b3c019c1bd0017132437184bb00160244019806b02f60d0c10e83b11036011c0f6888501fa005423d831116fe2e1c2d594f116a503f60e888a2808f1704371800b006600d40924033862200cc00580610b821b8c07e951b2a5622dc24e835b0ec22d84a8484571416196c08183750fee02e4a0d81cd008d040e1888a0b2a12196c5b0951b08f60bfc1ab804681fb1b8c2e0800b0066024431181eb060a09f4555849d08ae00a2048c14b00161b8c048817b06860874bb8881b0c4a22dc55582510e22228a048c3110dc6170407e8033001653ec1d58b6100162aac127825106221e7c23d8a0b0cae061c0b0816507460eec23690a8808f3d1c83282dd02e500ce00586e3110a090402382cd006609f4189403386ee228cb90821504b20b34bb888330016170418a951b0a1a1b8c25d809d028202440f881ef08b2219c24e803310c1024611c82a304c101460bd88a30439011e048824105d6002c2e086e3008e014408186230212171416f87b5057207cc3b5811b0abe5b2c0c3814c8237047c0a84109808e002c17582410206188ca8d81c3064e1b8c25d88a30236011c00582eb0482040c311951b03860c9c45187f10b821b8c15482390211070e25d881b1032205c16b82b30f69040e00586e3097601ac0bd8343043a00d445181c3103612ec0f688cc808f0904442800b0dc612ec081804700d605ec1a180351146206c0e181ed03a300bc10a41c38b821b8c0058125936e080445b827d1541011e120800b008e07ac1574047808e002c44284c929f6093c1888b6108f60c440078b7f251e07140978ae7166d011e44281031066090417586e309760dd4023811ba7f61c7cb0140478fee002c11c811b00aa011c130411b84721fdc3f8837505d6002ca7d81098486506c3234103801617043718327043a02c440c8623136e01fc3da94fb06f60852030c5c10dc612ec084810300c20c9c1a091791036004c18a811b00161354a7d82370565046e084806122f20494193881b0b820cbc081876f0dc612ec08d81770f920b940c4c2392ef505de37180b10f6a096c1c58aa082eb0a5c10a406182060184048c29707550186030800b07161b8c2e08091093a01840aec0bb0015024e25d81250eee4fd2048c10902061dbc16682cb0c420ac416c87b50fe214243b79285097620dc2e086e3068258f41b6938080c3042413e80611ef205d2030c27d02ba0424311810304821dbc2e086e30976165423f845908b6505411c84bb037a018445184d5012203f429687772cbd01863b787f10fee157c1308189008e0184127809282eb057408486231066040c120876f0b821b8c25d89b7093a169ca7d82b105c2155412181bd1426580c48f415d8b821b8c2cd802d0939040e0848f790622046c08485c10dc612ec0ba859d1036205c16b83412c7a45e40928b6102ee14b40ae801509aa040c005415d801e282c014935103a24fec0e1862308f6195c0ae8f6905e63f8a0bbc31102ea2d840849179024a004c010963d1036205c16b85970b3a046c00784bb0c420c141e7879f071a11ec23c81772912282a0bbc5c1040605da0bac50902ea5d8c0144177862e002a0bac761064d046e084876f05f2046c3da814b8aee0eaa08dc1090a8a150c3b7862300164a147bc85c1062d04461c5800a82130c442e086e3097601ac0bd8341043a46b40098b610222046c0848761114602dc1a2827d0655046e11b82411145044625d806b235a049437183430b2e0b24284821d02f60444442824111460c2c2af828b04220852088c5c10dc60d0425d806b235a004c00d82c9110a04449298214822323f4b8b410986222d8400980210036042430c82c482130c445b0810903da5424442809700f204440bb8e4d05ee378a088c65b0cba046c50541098686206c138800a820f) (ReplayFast.packedGroup 6 0x25a01ec03d01a2026a01ec03d059a00b4312805501fa0f4c04580ad8032026a045c00f03aa569c015845b02fe04ac13f849b09920414241403d807a282c007862500aa07a418291492f6e5d6445282ff2a1211ec0568398807b189402a803d16d20c1201ec241007a015436d802d0c4a03f413e875d0936116c045403d80aa1b6c312803d16d20c14120827d15d100f602a86db001e00b431280fd110a09f4ae180cb25ba00f2065c02d00aa1b6c13e862501fa07543a9874d0936116c045830501960dc2045c1d5006208f40e0402d8c4a015407e81e90b1e16442428491091e16f42e0830501da22140de808b005a1d34017d56b006100b6007862500aa03f41d89451005a0754b0180e30ec60a6415a82a1097e505401e81610abe200c3b983bd005d00f607d803c81c707543ae80bd00620e542ad9415030a546c4aa40bd901a0882045c1e90c4a015407e80ed005a073c2de8305056e06f42c884850922123c2e0888504e6542400785930b1e0ec4a2881d5090625ac05e808b01f203ec02e816109b60dcc94d80e30f76262c3a88a1f2c064d04384821881f303cc0e28a768117022c06080f902524fb4ad9870d058502f605e824501820174037947309b6024476740ed83d20aba071c197060e06f413a409b8c4a015407e809b0c4a015407e81d50056058c0c380c12ece0c12065c0550c4a03f40b19146816f1d8450540b382fe0852057c0cb02b6053a04ac251055d00be01782c0807f0c4401f4093862202ba048c311040d020e188846c80ff0c441bf406f862219ea034c3110925019e188897e80cb0c44a7f40618622550202ec31116f900be01783b08097089c452404781760e1a020ce731bf204347ee402f82b20d9c1b29026804f430485e87272185002e2f585df001201043db85bd263215d43e380210ce258a40058a0b09762214025939301a200bc41b8027008e0b3417d4047862212ec3e38575106e038c2778046804f17a42ef85c3004e248403380f6808f12ec3e38575106e17a42ef805d01f624840238eff0eee059c0b88278805f0c4420284010c7e08e407c84ef005d012e18880210012002c50588850bd6177c02087b70b7a4c64338962909762fdc24f849b134a0fac16685290b2a116c2778047080a0f5c07c802f8cf600ba023c31116c215d43e385e90bbe12ec4908837012603ec0718ee1041e0b7475d40418622012c24f80d316c2018401085df012a01041888b61059e011c0324061862217ac01084bb0bd21da4151800b141600245b0827308f61e0c44284ef013208b2025c3110042002c50585eb0bd2002425d804b05461da40308b6104e611ec3c1888509de0ce485b406180960944010404b862200840058a0b0bd2177c004804b16c209cc030824f110a1c441ca84ef08f6195c3c1910a80b71ffc007805b08f501861398a0b169a11ec00788a500b71e0c0cb911b0e6a447a02bc1db0055012e1888b6100ca0c440108b610082014c16780478976048c0a481510316022412b40418bd6086c1d64021855e002e004800f110a002c150866b0eba4c6413984ed032d002e3b385eb0bbe00240058021012a010402385eb0bbe00242de85328083177c00580950042016c2de84950b2a116c02585df012a1d9c0048aab2a12015c04c850d059e4c6429287c70166010202bc04b0bd617a425d81232246477c0c7802b00ae1ddc1a7405b8bd6177c00487b700164abc051402180161d9c2f585df0012080c010805b0f6e4abc167405b8016013c010963f155654240048273040622140078bc50ece0b34291852909da01e40cb91b300ba1d4404b80690fa60c82010c203110a1d9c004802104061d9c2f585df008f1edc032400b910a1d9c2ef8009093e080c005813d004258040324021859a13b402d400b8016127c10185eb0bbe002408c85df00a61f1c2f4806e8017127c10181bb0ece17a4004931904e20d2403280210b7a47c2004c885001203ac0058015008e1b8c0c6803505720a4c2c282cd0ece13b4101805a808f00243718047068603ac57440478ece002425d804701d616140c6862102ce11642fa81f106ba01540638f3880bb0c442e380fb01c633ca023c00b0976011c14787430eba0c9a023c00b00122aac07588850b0a063410182cb053a166c2ca845908b607fc3b584bb2a12085414b80b3072200ac0af837301b5002e1888047110a002c23d8b61141600242e086e309760abc075822b0b0a0634937845908b600d4310805d03ba01540de8243049e018415c87b509aa1c743b58845052a0ec4236839d04f61cac07640618b0a0b34149865709de42c40bc82e91eb5017618886e3001203ac0c680350b0a011c442800b08f62d84505805d05720b34149865709de3f540bc82f31eb50176188800901d61614371818d006a188422c888516c2282c2fa805d09de059c79c405d86221b8c00480eb031a00d422c84bb03e2161431085f5055e2d8409e91b5029a047c0e9404780120abc075825102ba0632019c4ef02ce016a017cf031dfe1c9c780400b87560c44505800b006600bc3ce8cad16c200241ba85c10dc612ec041857d008e168422c80b105524fec02e806100b613bc442406183d60c1413e858480bb02741ca4047995a1704371818d092a034c430830502be027412f402f86222d8425d806b0686)))) (q (q (ReplayFast.packedGroup 6 0x13dc02d85df001e25ec03881f50c4607dc004827322ba01440a140718376457483781c680db016c00686e100d7178415781ed2c9e06ea02dc005001a1b840728011910a0aec10a400d801a0044a848885042a5a245558029002f0a5c04e92dc801b0044a848885042a5a240b0806b09ee00340469571227e02641e6400d800a01ac4429689042a12ec0089509001a0bac27b8a0b00b6058440f88550a2601b41de8071010a03c404c824f008a5d9c09f801680e321a49cb818080db058489f83cd040a026202dc1610b8e003c44296d50372164c2cf85a501ca553c04581fb08060224a7b8071177e092c121808101a900360089509110a0854b448161097601ac007806d001a13dc02d816f042e022e046957101320c2202dc161263a12dc07a805b295a022a02dc8a11416026402d81e2811755c4015400d910a5a2410a816100225424036806b000a022c07296d5001a41bc96e8297155600a2006c1bb1556003404a81e91416228404c80a6811701ac36d822f04fe022a036c0052e260ee496a89bf03721d1407240118456004400cc241055d0046115801109ee0aba008c88500f20854b44806b04e6001400784c900521b6c07296d5002206fc23d865d00d90046014807904560854b448161015a00640088097014502b60148079042a5a240b09435014744fc23d889f0cba1d7c727406b800a0d6c0358761014501ae14182af000a1b8c2e0849d001207a403540a39142228c00487a10689022e002800f08ca02e4014871f22124c9c7f440858c920bac27b8a0b0cae11ec2be92ec810701bc7844081910a119404180810ca2196c0338ea9082a3712040d04d05de383a036c00f00ba01b49f140438086020203dc02d03c101ae05d81ba80a3017c04b404f9fba405c118910c804725ac37d805c80371a74b2d4005ad12001444282d905124b7410a401382c20852002c00f000a11ec011801b0026121c2448485110a570c3af8aab0ec20144a84906f0cba3c240808eb280272214009804e80a32aac3b0951f2a11013e035802d0356032200dc00508f601ac0168a0b0cae014400d80c924321884027401b80a20014035802d010a11ec5058657001e132400d856d07a61de403d915704e6263c9f04051800a11ec505865700d6003c264802d07a62a7c24383eb00361de48ab898f003f4a6c241401b80a25c9c00f801a809f041c00d4023804600b4051804f0115006e18c8766800b008c01680050146013c1cd801a814702149cd81ba80370014016804f003606ea045c1bb0736006e2438a9e8027012403580b2800b008c03580050026144c04582710e42178435580c9060a12146018cad0132006c0008277051a012c0ca81e68037004c00d97012e2d022e00280130036008c007802d04e217a43af80ac800b0014024806b004b02cc4424005800a00b40358023004a076401581990fd62f6c04540258ec2009413885e1060a300c051876681172a7c01480f529ed0016011806b005a022c3b38005014602dc3928a9f005209c424286ab23f9028e00780df003d008e01188848117015418c402381160044042802d153e12240dd80b50046004400c80f90429022e00880850032003c01680d7091222140dd875f15561d8405a9509012e12a403c81011bb101ae00784c9005a0f4c095805302ce0214051808b003201ac442875f15561d84a848097043a03b4176406b8146022c0168053010a038c24481bb016a099c011801902ce04ac26483d3110a0abc07e8009043a05ec03588a30ed218d4108840d219103f607683092e2e03e610b968881db003c04c81050906072c83591d881c7028c0458053153e035e00c80c90bbe4864007802d015b2aac3b09509012e08940e340a380a612142938300811700b40298085004a12240dd81d904e21c842f086ab060a1434045802923fa0484b2b802b10aa53da045c02d00a622140428025091206ec13885e103b2059c2f4824d04e60c14291850d0be2003c55587612b8654241868079062e050cb2b906f29a21d2c05183310189009654f80c901ae00941cd40858c3a0e4a041ceb31e1203fc727407b8c420d7406487ad0011016e4b586f9043101563d3835c807b445c1298280805f1f243e8889e805b0eac01e802d005e022c89f86ff02fd00f601688b7155600b445b802f010a0944065402f805e132400780ad005a0214139876707a611ec3c1803d141615a49f0898d131e19a49ee851b059a120a01ec02d040500be01688b7015a189402a803d060a075413f802f238a062c07e82ac807b00b445b8251005a22dc04e803d04fe00bc3b3862500aa03f404280310ab22aac1398a0b114a016a01ec02f0c4a015407e802d116e00f404e819300f61564018403d805a22dc056827f005e189402a80fd03aa0c148e282ad031500be13f80ad005a1d9c312805501fa0214017835f0f660b3404592530106080c50588a5007900be01680ad116e015431281d5005e0c140b385bd0f2a4c24005970110c100be01688b70c4a015407e809d032600ba005c00b093611640ff40cb9002250c45040ad805a22dc31280550192027407e841a810b0024042409b85c6282a045c02d049e22da016c02d07564b8c9ba9688807b003c27590b8805b221410a827d007a022c01682d90136116c13f849a811707a401e8055015a) (q (ReplayFast.packedGroup 6 0x391c722800300721a4c16d8476804305840038363002e002403d81bb17ee008200cc009110a001c005968906c6000410a81610b8e005c1a3950900f606ec5fb8075052e00640188021a0de06ca00cc0070012005c1a3807b06c6127c00085590a9a0adc8e384b28017002401f8884800f0134115800b0032002400780210756001c03a87b9004a156c015400787562214010800701f6058400c800f09e200bc015d13f0351001e00c82730016005c00488850762001c09d40218756003c115800b013a0084012c88509de005c000800908ca2164757910d00f626643288fdd00ce4152010c009110a02740468089003209cc0078017000206a402883a107621de44078021093e1ac42d7858904b900860048885005a00cc02a87668017000400c800b005606a4028802110ce01341d5809d0d8e5a240b08b632506059c012402b8012003c0158001221a005c757846500f601347ee822b0072181401b806711f241548ca809f288100ae005888509de040c026400b801e005c0008009110a1194015800b0082010c0298dc51c9e181439a8e53009a2664707822b00cd014e08e8043801e002c017c885002e0024468400b8056002c00c88850352085419a96888057005c004807a8017005c00080190012002c01581a9046e0c741ca80e880570024007801712162212005c88509de003c00b800911a2002c00c8021005e00ac00b8053060a1874035402f80320084004802b00a60c142f380d502d65a22005c88509de003c05d801700020064004850d0b7a010c4e2857500b612ec02b879502ce002c24b802f01ce1b3c40e845b08ae03ec57f80bd0c7e20da02dc5bd110a5c2c10a4057910a000400c80cb0429010e442800f0002006400481a901b900be00b8001001222146988497058e02842d180ff02a500ae00b80010012127c10589990012000406c83b106ce02ba014c05701ed00864358050802f221410a9689002e00a4040802b005e008404a9626805f0d1ca84827d000251c437480da8057005c0148021010200640179689000208440b2834701a2034c89f8b630dd20fd43568212804311ec0148019113e005c0408347110a00ac01086e928c202b4b44819100fe01bc76540218056006400b83472a120a1413e80010012036c11185df0bd6008406281470f5d00ae0148019113e005c04083472a1209f4000802b01b65a249228077116100ae00b83470dd24914b444029802e0d1ca84828504fa006400780d100020024442806d2d120834a1e804f008600a437a809909da52b406040298002003ca848091041a01cc80c8f8504760e2200bc885002e13bcb44821502c2013400c800f01a2000425d802900a206a405c87c50d8e060c0d0877901dd00a6442801709de002425d82152d120134142801904e6003c068800107520a1c23d8127034203ba00bc885009a5a2400b8214804b164c0144001804a01341d58885004a13c4b448161003209cc2d7805b001e19240008099057a00ac0c9825f29aa04ac41580a480030eac0048885004a13c4b44816100b60064139800f034a045c119800101ae038c836824b0172064c006839902d2159c12e83f7064a0c8cad1405b81ca0096004888506aa009401fc4ed09b601d402e4025803209cc00783b1010a0d1c01f847b0b5e5a241aa8009004a42e430b807f12d60324a788218807f003c02d8085068e54241aa801904e6002444282ab00f2031c0128e4b0156065c95f8055013100ae139800f00ca03bc2db40258012016c24f9045010a003c23291111fba444c8818025034500a600485a3048e0a1424b40258032002416880250156045c09c833905aa18543fb81f9035900961688019001200a485c8fb305ea0b6c85b802520c500a6168801900120b9c19c8fdd0392009630a87f703f1006600486e30b8203ac24d845b08b201ec0ef4009801203ac007827d07560094a84848b01a6001426488850052006404b806300be00ac05180b70116010c04180990cba21b407c820908f500ae012804c8033009400c40298012003c13e80252a12013405b808b0419009600480fd04e6003c24580d1000a13244428025025600a410a9689097600ac4368065014900ae23d812b04e613243b3878303420292014c885042a00a425d8025001203440d04029ad120094095800901fa09cc00780d301a2001426484bb0906029432687790ece07a409a82a50afa10ca012d689004a221410a800901a6034425d87eb04fa030c1248885068e039403980fd04e6003c246848b017e00142648465013a5dfc0c1808916c600a411f80b9005607ec23d87b30bfa045407084b7033e0b4408983bf220a2374446803e81fb03ac00440f992d601bc241805d252e0862035c72500d503a639280e881971c9406540f18e4a2a7a014c725005103b61c18a0a80971c9402540078e4a001a072c725079101de03b8a0a81c71c9413b4015802a282a06fc10b1415035e39283cc80b30164505403b8076282a06ac7250c510006392800081931bf450540bb8e4a284a05cc725272d02d6392850081674ed450540ada67a282a053d2b91415028e27b8a0a812b2264505408b8ebe282a042c75d141502063a88a0a80e31c4c505406d8ec6282a02dc7551415014639288a0801b1714a654009910a01b4120800d0dc22aaca8480790ebe) (ReplayFast.packedGroup 6 0xa005c88501ea03cc00786f1096e08540b0801f052e002c3e2800d00521444047874705360bc2005c015004a16b4007847b000e2f1c139899100da270c324800a803f00542d680370ace264403489c304e6017c0a2847a80035a2400d8219110a005c1cc80130056007c0008215097e166c018857d001900c600a85ad001e11ec00387bf009209cc02786b10ef200d200fc01b04325a2400b8013003e00ae2ae81b110f9007e44281750732003c00d82192d12005c009801f25d611ec07a80f3097600ac0da80150f961f3c38192eb08f615a401285ad178e263c4c2804d2a121efc434821d01621de425f8041261e000c02a8766805700541cc800f0ad200942d68bc7131e26140269509131a19a400b801b0432171425d855f00521434ae481eb090624c42b18766803f0054012800f003608642e28273000e1f1466d8237076206c4407848109064a6c2b0806b132201644e1806480270054442800f0b3a168440b84bf04e6000400382370026003200bc015001e5a241cc801b043212ec2a3855907ee0ec401881d70056221425c84bd042a00bc00b881702aa09cc0228006802f00542d6800f006e26444e1898f12b226144c689cb0cd2009400d821910ea00e4139801f002d00e600a8025003608642e2889517de11ec24187bf2a9200e2017c5a5035e21f2015c0150b5a003cb44803103ae00dc4c78959130a2634334856700360864201855b080200941cc84bb037206cc0fd85930b4a00ec8ec805708f600ac38a886b015200ba01dc01503ae156ca73848306a24d4c039921a806300541d8803307ee009402e8031089e4a22019c015004a16b4007801b043225944b189cb13164a6c5e38053090611ec2b592f723b209cc98b8099007d00c600a805d07ee156c012800f097606cc2c9802313e60a9c4b1823d131607ec94d8053090615aca7391d8805f0054378802d80d209ca015c0151322270c4c689cb0ab2151c1d892eb04e6007e0138065007d001614b809d0009006eb448015076200b402e802f03ae170c01285ad001e00ac25d801b23b2215c0b0801f073220443e084a5270e11ec2b084830b7e1e7c9f78481053e0d2a00fc01b23b205844b58015076200b402e802f03ae170c01285ad001e00eca7889fb08f6264c3e48481003d00be00a83b10b5a003c01b898b143e00ec4b5402d802a16b42278046805725ac1398015005e018c03489bd0a6e287c028400580620014130401b802a003c012856b2762262c50f896b001e00ec1d840098036033c015400788f6208c00b8885005a00942dc8bc71322270c004804300c2012437883b10c9216e40128bc7131a272c016880f105a1de43c087df000e42e413f80050fba543c857400980660022013c80f002a00b40964007804e001a011c023000d00f601e80068003000407880068097012c003406d800201f2035c337000d01a6187800680cf364c003406583fa001a031c3a5000d01865b5800680bf16d4003405b86fa001a02cc4d7000d015ea9e800680ab001c00080b480a74ebc00340519106001a027d61b000d013691680068093562c003404793f2001a021c9e3000d01065bb8006807f44c4003403b90ba001a01cd125000d00de724800680671964003402f8df2001a016c6b7000d00ae00088ad000d0096272800680431cec00340198e7a001a00bc1a9000d005600083b680171cfc00340098e82001e003896b00c2000400382190012017438083b7001e22142f2885e8013221410a83b1000225ac007800b0012026c1db85cb131e25644c689cb0cd2262c50f85ad0ace001c10c8885126e4d04a7883990a7611ec06f8015042209cc3bc8361162e001404c85310905002e000809311090026000800704320edc007888512d6002402e806f0e024af44c580692a0200542b4847a801300044b583ab000e08641db800f110a00242e58567131626344c78a1f0cd2272c4ac800b002a09cc1d7839907624d0429d80df04221de41b08b1701321e9c241400b80020edc2d6896b000e002c10c400980020edc2d6896b000e0864004800b88f653c41d840098002003c1db83ab2d1205840eb80a700124ec44c58a1f052e25ac0038219002a002c13983af073100260eb85c3097615a42b0847b0906002414f8920801700040b281d70b8600541558009063a1f244f2804909021e9449f40078002082423d888501260edc007800b07321efc00b803b0ef206741a38006802f22141398215000200640058399001e5a24104847b0ad20edc44280932762262c49485ad12d617141d88297002e04c404d81d700e201640768347008e166c22695092a26064418f833b1a520dba00cc00100160e640079689041211ec2b483b7110a024c9d8898f130a56043b3898d0cd2069c0e5955704524dd424140178002002c1cc800f2d12082423d8569076e221404993b10f7e262c4b1892900de01748d0853d068e001c0c881310659002e000800f076e22140499689041211ec2b493b11316258c059819b00de01749b386f12e25002611b834c800f01fc23d4003a3b20d4c1cc4001ad120eac0038009002e0d1ca848003010201ec1b18bf7001e000444296d52822013c087826e8007002c003836300120d1c44295092d12085400c807900064afc04b8d230041000e1b18017001211946f88dbd026e))) (q (ReplayFast.packedGroup 4 0x1b7c3668709000611ec9758895004600741538237100d000e00a86b1000200942d6800f178e26444e180230031000600a80250b5a003c00186f1001211ec5e389911386000435880188003005425d8399001e006c10c80030e2a1c5c004847b0ad2001c13980250b5a2f1c4c7898500220034000968905fa06da008c7790fde4c3c3b3400d802a003c01285ad001211ec5e3898f130a262c494801b0432001c139881707321efc00187170e2a0004b4484bb073e21cc435800d090624c43b387ef0636087415d826b23b2021c0ab400d86660ca2004c01b0432000c38b87150002005c007968909761f1400481610afa5dec006858d019a21ac15f817d01520262004c0150036086400186f10002005c00791d90ad60024905802c8013005401291d90ad64ec44c889c3003608643e287170e2a1bc425d83b110d6002411b801104e6496402d4011a7f60b943ff86b10c920082004c015004a47642b593b11322270c4c686690036086425d80672a1200249fd92f709064d4c095812f0c3e1d9a004c015004a4ec44c889c3131a272c139805b00b2009c004864901321de401e4003802e000426385a30021000600a8017004a16b4b44801b043212ec0058013000200ac0d7802f10f2336c02585490f761f2c3e7847b0e060bf43bc80410f12) (q (ReplayFast.packedGroup 3 0x17140078025002e00040018273000e1f1400480052536114c24191d902c21202004c0150002003c02e8023054d001600a898d1322270c4e5801b0432003c00387c5046e00144028779004e0ec2002c0150c92008c02d4003802a005c01285ad001e5a241cc8003001211ec2b487bf178e263c4c2804d2a120eac00687790fca013c3248004801b0054b4483ab02c20e6400780170006002423d8569004a16b45e3898f130a0134a84801b0432205c10f85bf090624c43b3861f02564be40e94009802a009400d82190f8a225497b920b05be0e3c10e858d0ece1de40f2812f0149000e00a800100ba003c00d82190976) (ReplayFast.packedGroup 1 0xb4480150002006c10c84bb07620ee4b89816d037200cc37880e126d2017425e800a80030054b44801b0432)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40205 : (runProg 6 (evenMask 217) (s40205,get4 s40205 0) p40205).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1_H1_R1.H1 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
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
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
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
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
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
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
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
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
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
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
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
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1436 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1470 := (m.upC 28 0 [29, 30, 60] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1525 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1526 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1529 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1542 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1566 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1567 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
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
  have Z1593 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1595 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1746 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1773 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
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
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1851 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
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
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1944 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1947 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1960 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1961 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1980 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1984 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1987 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2050 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2051 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2052 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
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
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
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
  have Z2169 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2199 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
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
  have Z2233 := (m.upC 42 1 [40, 58] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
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
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2637 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2643 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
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
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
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
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2806 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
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
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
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
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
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
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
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
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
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
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4009 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4383 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4579 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4589 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [40] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [40] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 33] [40] 1 0 (by decide))
  have Z6005 := (m.poolC false [3, 39] [40] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 57] [40] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 18] [40] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 51] [40] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 24] [40] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6374 := (m.poolC false [18, 33] [40] 1 0 (by decide))
  have Z6377 := (m.poolC false [18, 39] [40] 0 0 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6394 := (m.poolC false [18, 57] [40] 1 0 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6502 := (m.poolC false [24, 30] [40] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6510 := (m.poolC false [24, 39] [40] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 51] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 30] [40] 1 0 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 39] [40] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6577 := (m.poolC false [29, 39] [40] 0 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6589 := (m.poolC false [29, 54] [40] 0 0 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [30, 57] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [30, 63] [40] 1 0 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6634 := (m.poolC false [33, 51] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 51] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6686 := (m.poolC false [51, 63] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 30] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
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
  have Z6866 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 29] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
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
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [17, 30, 57] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 27, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 29, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 30, 39] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 30, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 30, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 51, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 30, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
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
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [30, 39, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h16 h22 h32 h48 h72 h78 h87 h88 h92 h93 h96 h112
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u80 := (R u16 Z777 16)
  have u24 := (R u88 Z1201 88)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u47 := (R u48 (R u45 (R u43 Z2383 43) 45) 48)
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s40205 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z3100 u92 92),Z7531,(R u1 Z3 1)⟩,⟨Z933,(R (R Z3996 u72 72) u87 87),Z933,Z933⟩,⟨(R u107 Z1827 107),(R Z5435 u22 22),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u49 Z2524 49),Z6801,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z164,Z3265,Z7710,Z164⟩,⟨(R u88 Z1135 88),(R (R Z4785 u72 72) u87 87),(R u88 Z1135 88),(R u88 Z1135 88)⟩,⟨Z1975,(R (R Z5760 u32 32) u96 96),Z1975,Z1975⟩,⟨Z2672,Z6987,Z2672,Z2672⟩⟩,⟨⟨(R u16 Z355 16),Z3501,Z7819,(R u16 Z355 16)⟩,⟨Z1339,(R Z4977 u87 87),Z1339,Z1339⟩,⟨(R Z2098 u72 72),Z6206,(R Z2098 u72 72),(R Z2098 u72 72)⟩,⟨Z2807,Z7159,Z2807,Z2807⟩⟩,⟨⟨(R Z613 u80 80),Z3733,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1525,(R (R (R Z5153 u32 32) u78 78) u96 96),Z1525,Z1525⟩,⟨(R u45 Z2300 45),Z6589,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z2958,Z7406,Z2958,Z2958⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z3153 u93 93),Z7582,(R u65 Z28 65)⟩,⟨(R Z983 u87 87),(R Z4338 u22 22),(R Z983 u87 87),(R Z983 u87 87)⟩,⟨Z1864,(R (R (R Z5550 u32 32) u87 87) u96 96),Z1864,Z1864⟩,⟨(R u113 Z2556 113),(R Z6846 u92 92),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u1 Z195 1),(R (R Z3314 u96 96) u112 112),(R Z7738 u92 92),(R u1 Z195 1)⟩,⟨(R Z1171 u24 24),(R Z4826 u72 72),(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨Z1996,(R (R Z5786 u32 32) u96 96),Z1996,Z1996⟩,⟨(R u113 Z2713 113),Z7006,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u65 Z437 65),Z3563,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1365,(R (R Z5017 u32 32) u96 96),Z1365,Z1365⟩,⟨Z2195,Z6348,Z2195,Z2195⟩,⟨(R Z2838 u87 87),Z7209,(R Z2838 u87 87),(R Z2838 u87 87)⟩⟩,⟨⟨Z688,Z3794,Z688,Z688⟩,⟨Z1583,(R (R (R Z5212 u22 22) u32 32) u96 96),Z1583,Z1583⟩,⟨(R u109 Z2325 109),Z6674,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z2985,Z7437,Z2985,Z2985⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3199,Z7602,(R u1 Z45 1)⟩,⟨(R Z1014 u24 24),Z4589,(R Z1014 u24 24),(R Z1014 u24 24)⟩,⟨Z1884,(R (R (R Z5653 u32 32) u93 93) u96 96),Z1884,Z1884⟩,⟨(R u113 Z2614 113),Z6868,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z249,Z3351,(R Z7765 u92 92),Z249⟩,⟨Z1284,(R Z4869 u72 72),Z1284,Z1284⟩,⟨Z2044,Z5978,Z2044,Z2044⟩,⟨(R Z2759 u22 22),Z7071,(R Z2759 u22 22),(R Z2759 u22 22)⟩⟩,⟨⟨Z489,Z3601,Z489,Z489⟩,⟨(R Z1409 u92 92),(R Z5079 u78 78),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R (R u43 Z2225 43) u47 47),Z6442,(R (R u43 Z2225 43) u47 47),(R (R u43 Z2225 43) u47 47)⟩,⟨(R Z2866 u24 24),(R Z7249 u92 92),(R Z2866 u24 24),(R Z2866 u24 24)⟩⟩,⟨⟨(R u48 (R u16 Z781 16) 48),Z3828,(R u48 (R u16 Z781 16) 48),(R u48 (R u16 Z781 16) 48)⟩,⟨(R (R (R Z1622 u87 87) u93 93) u96 96),(R (R (R Z5330 u32 32) u87 87) u96 96),(R (R (R Z1622 u87 87) u93 93) u96 96),(R (R (R Z1622 u87 87) u93 93) u96 96)⟩,⟨(R u109 Z2363 109),Z6727,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R u43 Z3018 43),Z7455,(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z3237 u47 47),(R Z7689 u92 92),(R u65 Z116 65)⟩,⟨(R Z1064 u22 22),(R (R (R (R Z4758 u32 32) u72 72) u78 78) u96 96),(R Z1064 u22 22),(R Z1064 u22 22)⟩,⟨(R u109 Z1936 109),(R (R (R Z5709 u32 32) u93 93) u96 96),(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨Z2650,Z6892,Z2650,Z2650⟩⟩,⟨⟨Z300,Z3412,Z7785,Z300⟩,⟨Z1315,(R Z4919 u78 78),Z1315,Z1315⟩,⟨Z2061,Z6066,Z2061,Z2061⟩,⟨Z2779,Z7122,Z2779,Z2779⟩⟩,⟨⟨(R u107 Z545 107),Z3675,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1437,(R (R (R Z5117 u32 32) u78 78) u96 96),Z1437,Z1437⟩,⟨(R u48 (R u43 Z2243 43) 48),(R Z6540 u92 92),(R u48 (R u43 Z2243 43) 48),(R u48 (R u43 Z2243 43) 48)⟩,⟨(R u88 Z2886 88),Z7281,(R u88 Z2886 88),(R u88 Z2886 88)⟩⟩,⟨⟨(R Z905 u22 22),Z3864,(R Z905 u22 22),(R Z905 u22 22)⟩,⟨Z1769,(R (R Z5380 u32 32) u96 96),Z1769,Z1769⟩,⟨(R u113 Z2507 113),Z6758,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3068,Z7481,Z3068,Z3068⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z3104 u92 92),Z7535,(R u1 Z9 1)⟩,⟨Z944,(R (R (R Z4012 u32 32) u72 72) u96 96),Z944,Z944⟩,⟨Z1837,(R (R Z5461 u22 22) u93 93),Z1837,Z1837⟩,⟨(R u49 Z2528 49),Z6811,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z175,(R u48 Z3270 48),Z7722,Z175⟩,⟨Z1140,(R Z4793 u72 72),Z1140,Z1140⟩,⟨Z1982,(R (R Z5766 u32 32) u96 96),Z1982,Z1982⟩,⟨Z2677,(R Z6993 u92 92),Z2677,Z2677⟩⟩,⟨⟨(R u16 Z362 16),Z3512,Z7831,(R u16 Z362 16)⟩,⟨Z1343,Z4988,Z1343,Z1343⟩,⟨Z2102,Z6298,Z2102,Z2102⟩,⟨Z2813,Z7166,Z2813,Z2813⟩⟩,⟨⟨(R (R Z617 u80 80) u92 92),Z3756,(R (R Z617 u80 80) u92 92),(R (R Z617 u80 80) u92 92)⟩,⟨(R (R Z1540 u22 22) u32 32),(R Z5157 u78 78),(R (R Z1540 u22 22) u32 32),(R (R Z1540 u22 22) u32 32)⟩,⟨(R (R u45 Z2312 45) u47 47),Z6598,(R (R u45 Z2312 45) u47 47),(R (R u45 Z2312 45) u47 47)⟩,⟨Z2965,(R Z7413 u92 92),Z2965,Z2965⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3173,(R Z7588 u92 92),(R u65 Z32 65)⟩,⟨(R Z988 u87 87),(R (R Z4476 u32 32) u96 96),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1870,Z5590,Z1870,Z1870⟩,⟨Z2575,Z6850,Z2575,Z2575⟩⟩,⟨⟨(R u1 Z213 1),Z3318,(R Z7743 u92 92),(R u1 Z213 1)⟩,⟨(R (R u88 (R Z1249 u87 87) 88) u96 96),(R Z4841 u72 72),(R (R u88 (R Z1249 u87 87) 88) u96 96),(R (R u88 (R Z1249 u87 87) 88) u96 96)⟩,⟨(R Z2020 u47 47),Z5792,(R Z2020 u47 47),(R Z2020 u47 47)⟩,⟨(R u113 Z2720 113),Z7021,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z455,Z3572,Z455,Z455⟩,⟨Z1382,Z5035,Z1382,Z1382⟩,⟨Z2201,Z6377,Z2201,Z2201⟩,⟨Z2842,Z7221,Z2842,Z2842⟩⟩,⟨⟨(R u16 Z732 16),Z3800,(R u16 Z732 16),(R u16 Z732 16)⟩,⟨Z1587,(R (R (R Z5258 u32 32) u93 93) u96 96),Z1587,Z1587⟩,⟨Z2329,Z6694,Z2329,Z2329⟩,⟨Z2989,Z7441,Z2989,Z2989⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3203,Z7612,(R u65 Z65 65)⟩,⟨(R u88 Z1021 88),(R Z4738 u72 72),(R u88 Z1021 88),(R u88 Z1021 88)⟩,⟨Z1888,(R (R Z5664 u32 32) u96 96),Z1888,Z1888⟩,⟨Z2628,Z6872,Z2628,Z2628⟩⟩,⟨⟨Z269,Z3359,Z7771,Z269⟩,⟨(R Z1302 u93 93),(R Z4885 u72 72),(R Z1302 u93 93),(R Z1302 u93 93)⟩,⟨Z2049,Z6002,Z2049,Z2049⟩,⟨Z2764,Z7081,Z2764,Z2764⟩⟩,⟨⟨(R Z506 u78 78),Z3620,(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1415,(R Z5086 u78 78),Z1415,Z1415⟩,⟨(R u107 Z2229 107),Z6498,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z2871,(R Z7255 u92 92),Z2871,Z2871⟩⟩,⟨⟨(R u48 (R u16 Z792 16) 48),Z3842,(R u48 (R u16 Z792 16) 48),(R u48 (R u16 Z792 16) 48)⟩,⟨(R u49 (R u1 Z1694 1) 49),(R Z5337 u87 87),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u48 (R u16 Z2455 16) 48),Z6734,(R u48 (R u16 Z2455 16) 48),(R u48 (R u16 Z2455 16) 48)⟩,⟨(R u107 Z3035 107),Z7459,(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3244,(R Z7694 u92 92),(R u65 Z126 65)⟩,⟨(R (R Z1089 u87 87) u93 93),(R (R Z4765 u72 72) u78 78),(R (R Z1089 u87 87) u93 93),(R (R Z1089 u87 87) u93 93)⟩,⟨Z1947,(R (R (R Z5715 u32 32) u93 93) u96 96),Z1947,Z1947⟩,⟨Z2654,Z6900,Z2654,Z2654⟩⟩,⟨⟨Z320,Z3447,Z7789,Z320⟩,⟨Z1319,(R Z4938 u87 87),Z1319,Z1319⟩,⟨Z2065,Z6086,Z2065,Z2065⟩,⟨Z2783,(R Z7135 u92 92),Z2783,Z2783⟩⟩,⟨⟨(R u107 Z554 107),Z3684,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1470,(R Z5129 u78 78),Z1470,Z1470⟩,⟨(R u48 (R u43 Z2248 43) 48),(R Z6554 u92 92),(R u48 (R u43 Z2248 43) 48),(R u48 (R u43 Z2248 43) 48)⟩,⟨(R u49 Z2902 49),Z7286,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z920,Z3874,Z920,Z920⟩,⟨Z1774,Z5394,Z1774,Z1774⟩,⟨(R u113 Z2511 113),Z6780,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3075,Z7487,Z3075,Z3075⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u45 Z3121 45),Z7547,(R u65 Z20 65)⟩,⟨Z958,(R (R Z4136 u78 78) u87 87),Z958,Z958⟩,⟨Z1850,(R (R (R Z5522 u32 32) u87 87) u96 96),Z1850,Z1850⟩,⟨(R u49 Z2532 49),Z6830,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z187,(R u48 Z3278 48),Z7728,Z187⟩,⟨Z1161,(R Z4798 u72 72),Z1161,Z1161⟩,⟨Z1987,(R (R Z5773 u32 32) u96 96),Z1987,Z1987⟩,⟨Z2681,(R Z6997 u92 92),Z2681,Z2681⟩⟩,⟨⟨(R u16 Z371 16),Z3524,Z7839,(R u16 Z371 16)⟩,⟨Z1353,Z5000,Z1353,Z1353⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z6312 u92 92),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2819,(R Z7192 u92 92),Z2819,Z2819⟩⟩,⟨⟨(R u45 Z634 45),Z3761,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1563,(R Z5168 u78 78),Z1563,Z1563⟩,⟨(R u109 Z2316 109),Z6628,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z2972,Z7418,Z2972,Z2972⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3182,(R Z7594 u92 92),(R u1 Z37 1)⟩,⟨Z993,(R (R Z4574 u32 32) u96 96),Z993,Z993⟩,⟨Z1876,(R (R Z5613 u32 32) u96 96),Z1876,Z1876⟩,⟨(R u49 Z2590 49),Z6854,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3322,(R Z7754 u92 92),(R u65 Z227 65)⟩,⟨(R (R u88 (R Z1253 u72 72) 88) u96 96),(R (R (R Z4860 u32 32) u72 72) u96 96),(R (R u88 (R Z1253 u72 72) 88) u96 96),(R (R u88 (R Z1253 u72 72) 88) u96 96)⟩,⟨Z2026,Z5832,Z2026,Z2026⟩,⟨Z2734,Z7029,Z2734,Z2734⟩⟩,⟨⟨Z475,Z3582,Z475,Z475⟩,⟨Z1398,(R (R Z5059 u78 78) u87 87),Z1398,Z1398⟩,⟨Z2205,(R Z6410 u92 92),Z2205,Z2205⟩,⟨Z2848,Z7226,Z2848,Z2848⟩⟩,⟨⟨Z767,Z3816,Z767,Z767⟩,⟨Z1591,(R (R Z5271 u32 32) u96 96),Z1591,Z1591⟩,⟨(R u48 (R u45 Z2333 45) 48),Z6713,(R u48 (R u45 Z2333 45) 48),(R u48 (R u45 Z2333 45) 48)⟩,⟨Z2994,(R Z7445 u92 92),Z2994,Z2994⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3208,Z7619,(R u65 Z69 65)⟩,⟨(R u88 Z1028 88),(R Z4748 u72 72),(R u88 Z1028 88),(R u88 Z1028 88)⟩,⟨(R u45 Z1898 45),(R (R Z5669 u32 32) u96 96),(R u45 Z1898 45),(R u45 Z1898 45)⟩,⟨Z2640,Z6879,Z2640,Z2640⟩⟩,⟨⟨Z283,Z3376,Z7776,Z283⟩,⟨Z1307,(R Z4901 u72 72),Z1307,Z1307⟩,⟨Z2053,Z6014,Z2053,Z2053⟩,⟨Z2771,Z7090,Z2771,Z2771⟩⟩,⟨⟨(R Z510 u78 78),Z3637,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1422,(R (R Z5100 u22 22) u78 78),Z1422,Z1422⟩,⟨(R u107 Z2234 107),Z6514,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u88 Z2875 88),Z7261,(R u88 Z2875 88),(R u88 Z2875 88)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z3848,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z5352 u93 93),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u49 Z2492 49),Z6742,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨(R u107 Z3044 107),Z7468,(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩⟩,⟨⟨⟨Z139,Z3252,Z7699,Z139⟩,⟨(R (R Z1094 u87 87) u93 93),(R Z4771 u72 72),(R (R Z1094 u87 87) u93 93),(R (R Z1094 u87 87) u93 93)⟩,⟨Z1956,(R Z5741 u93 93),Z1956,Z1956⟩,⟨Z2663,Z6944,Z2663,Z2663⟩⟩,⟨⟨Z326,Z3488,Z7793,Z326⟩,⟨Z1323,Z4945,Z1323,Z1323⟩,⟨(R u48 Z2069 48),Z6134,(R u48 Z2069 48),(R u48 Z2069 48)⟩,⟨Z2787,Z7139,Z2787,Z2787⟩⟩,⟨⟨Z559,Z3708,Z559,Z559⟩,⟨Z1474,(R (R (R (R Z5138 u32 32) u78 78) u93 93) u96 96),Z1474,Z1474⟩,⟨(R u43 Z2252 43),(R Z6568 u92 92),(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨(R u113 Z2930 113),Z7291,(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨Z924,Z3880,Z924,Z924⟩,⟨Z1780,Z5414,Z1780,Z1780⟩,⟨(R u113 Z2515 113),Z6787,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3079,Z7513,Z3079,Z3079⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u109 Z3137 109),Z7560,(R u65 Z24 65)⟩,⟨Z970,(R (R Z4214 u32 32) u96 96),Z970,Z970⟩,⟨Z1858,(R (R (R Z5544 u32 32) u87 87) u96 96),Z1858,Z1858⟩,⟨(R u113 Z2552 113),Z6837,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z191,Z3295,(R Z7734 u92 92),Z191⟩,⟨Z1165,(R (R Z4817 u72 72) u87 87),Z1165,Z1165⟩,⟨Z1992,(R (R Z5778 u32 32) u96 96),Z1992,Z1992⟩,⟨(R u49 Z2688 49),Z7002,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R u1 Z417 1),Z3542,Z7846,(R u1 Z417 1)⟩,⟨(R Z1359 u92 92),(R Z5010 u93 93),(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨Z2175,Z6326,Z2175,Z2175⟩,⟨Z2834,Z7200,Z2834,Z2834⟩⟩,⟨⟨(R (R Z665 u78 78) u93 93),Z3765,(R (R Z665 u78 78) u93 93),(R (R Z665 u78 78) u93 93)⟩,⟨(R (R (R Z1569 u78 78) u93 93) u96 96),(R Z5194 u87 87),(R (R (R Z1569 u78 78) u93 93) u96 96),(R (R (R Z1569 u78 78) u93 93) u96 96)⟩,⟨(R u109 Z2321 109),Z6646,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z2978,Z7422,Z2978,Z2978⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3191,Z7598,(R u1 Z41 1)⟩,⟨Z1003,(R (R Z4580 u32 32) u96 96),Z1003,Z1003⟩,⟨Z1880,Z5622,Z1880,Z1880⟩,⟨(R u113 Z2604 113),Z6858,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3328,(R Z7758 u92 92),(R u65 Z237 65)⟩,⟨Z1275,(R (R (R Z4865 u32 32) u72 72) u96 96),Z1275,Z1275⟩,⟨Z2035,Z5872,Z2035,Z2035⟩,⟨Z2755,Z7039,Z2755,Z2755⟩⟩,⟨⟨Z483,Z3593,Z483,Z483⟩,⟨Z1403,(R Z5066 u78 78),Z1403,Z1403⟩,⟨(R u43 Z2214 43),Z6426,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z2857,Z7242,Z2857,Z2857⟩⟩,⟨⟨(R Z775 u80 80),Z3823,(R Z775 u80 80),(R Z775 u80 80)⟩,⟨Z1617,(R (R Z5276 u32 32) u96 96),Z1617,Z1617⟩,⟨(R u45 Z2337 45),(R Z6721 u92 92),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z2998,(R Z7450 u92 92),Z2998,Z2998⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z3232 u47 47),Z7627,(R u1 Z89 1)⟩,⟨Z1042,(R (R (R Z4753 u22 22) u72 72) u78 78),Z1042,Z1042⟩,⟨(R u109 Z1924 109),Z5678,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨Z2646,Z6886,Z2646,Z2646⟩⟩,⟨⟨(R Z296 u72 72),Z3388,Z7781,(R Z296 u72 72)⟩,⟨Z1311,(R (R Z4910 u78 78) u93 93),Z1311,Z1311⟩,⟨(R u48 Z2057 48),Z6046,(R u48 Z2057 48),(R u48 Z2057 48)⟩,⟨Z2775,Z7101,Z2775,Z2775⟩⟩,⟨⟨(R u43 Z528 43),Z3654,(R u43 Z528 43),(R u43 Z528 43)⟩,⟨Z1429,(R (R Z5111 u78 78) u87 87),Z1429,Z1429⟩,⟨(R u107 Z2238 107),Z6530,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u88 Z2881 88),Z7277,(R u88 Z2881 88),(R u88 Z2881 88)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z3860,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1754,(R (R Z5373 u32 32) u96 96),Z1754,Z1754⟩,⟨(R u49 Z2499 49),Z6747,(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3056,Z7476,Z3056,Z3056⟩⟩⟩,⟨⟨⟨Z160,Z3261,Z7703,Z160⟩,⟨(R u88 Z1125 88),(R Z4780 u72 72),(R u88 Z1125 88),(R u88 Z1125 88)⟩,⟨Z1962,(R (R Z5755 u32 32) u96 96),Z1962,Z1962⟩,⟨Z2668,Z6962,Z2668,Z2668⟩⟩,⟨⟨(R (R Z349 u72 72) u87 87),Z3495,Z7798,(R (R Z349 u72 72) u87 87)⟩,⟨Z1327,(R (R Z4955 u22 22) u93 93),Z1327,Z1327⟩,⟨Z2081,Z6182,Z2081,Z2081⟩,⟨Z2796,Z7144,Z2796,Z2796⟩⟩,⟨⟨(R u16 Z582 16),Z3715,(R u16 Z582 16),(R u16 Z582 16)⟩,⟨Z1488,(R (R (R Z5148 u32 32) u78 78) u96 96),Z1488,Z1488⟩,⟨(R u107 Z2276 107),Z6578,(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨Z2946,(R Z7401 u92 92),Z2946,Z2946⟩⟩,⟨⟨Z929,Z3884,Z929,Z929⟩,⟨(R u43 Z1789 43),(R (R (R Z5420 u22 22) u87 87) u93 93),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2519 113),Z6792,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3090,(R Z7525 u92 92),Z3090,Z3090⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z3101 u92 92),Z7532,(R u1 Z4 1)⟩,⟨Z934,(R (R (R Z4009 u32 32) u72 72) u96 96),Z934,Z934⟩,⟨(R u107 Z1828 107),(R (R Z5443 u22 22) u93 93),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u49 Z2525 49),Z6802,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z165,Z3266,Z7711,Z165⟩,⟨(R u88 Z1136 88),(R (R (R Z4789 u32 32) u72 72) u96 96),(R u88 Z1136 88),(R u88 Z1136 88)⟩,⟨Z1979,(R (R Z5761 u32 32) u96 96),Z1979,Z1979⟩,⟨Z2674,Z6990,Z2674,Z2674⟩⟩,⟨⟨Z357,Z3503,Z7822,Z357⟩,⟨Z1340,(R (R Z4981 u32 32) u96 96),Z1340,Z1340⟩,⟨(R (R Z2099 u72 72) u112 112),Z6214,(R (R Z2099 u72 72) u112 112),(R (R Z2099 u72 72) u112 112)⟩,⟨Z2808,Z7160,Z2808,Z2808⟩⟩,⟨⟨(R (R Z614 u80 80) u92 92),Z3735,(R (R Z614 u80 80) u92 92),(R (R Z614 u80 80) u92 92)⟩,⟨Z1526,(R (R (R Z5154 u32 32) u78 78) u96 96),Z1526,Z1526⟩,⟨(R u45 Z2301 45),Z6590,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z2959,Z7408,Z2959,Z2959⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3158,Z7583,(R u65 Z29 65)⟩,⟨(R Z984 u87 87),(R (R (R Z4382 u32 32) u87 87) u96 96),(R Z984 u87 87),(R Z984 u87 87)⟩,⟨Z1866,(R Z5581 u87 87),Z1866,Z1866⟩,⟨(R u113 Z2557 113),(R Z6847 u92 92),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u1 Z199 1),(R (R Z3315 u96 96) u112 112),(R Z7739 u92 92),(R u1 Z199 1)⟩,⟨(R Z1173 u24 24),(R (R (R Z4828 u32 32) u72 72) u96 96),(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨Z2006,(R (R Z5787 u32 32) u96 96),Z2006,Z2006⟩,⟨(R u113 Z2714 113),Z7008,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u65 Z440 65),Z3564,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1368,(R (R Z5018 u32 32) u96 96),Z1368,Z1368⟩,⟨Z2196,Z6350,Z2196,Z2196⟩,⟨(R Z2839 u87 87),Z7212,(R Z2839 u87 87),(R Z2839 u87 87)⟩⟩,⟨⟨Z691,Z3795,Z691,Z691⟩,⟨Z1584,(R (R (R Z5225 u32 32) u87 87) u96 96),Z1584,Z1584⟩,⟨(R u109 Z2326 109),Z6676,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z2986,Z7438,Z2986,Z2986⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3200,Z7604,(R u65 Z62 65)⟩,⟨(R u88 Z1016 88),(R (R Z4733 u72 72) u78 78),(R u88 Z1016 88),(R u88 Z1016 88)⟩,⟨Z1885,(R Z5655 u93 93),Z1885,Z1885⟩,⟨(R u113 Z2616 113),Z6869,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z262,Z3352,(R Z7767 u92 92),Z262⟩,⟨Z1290,(R Z4872 u72 72),Z1290,Z1290⟩,⟨Z2046,Z5986,Z2046,Z2046⟩,⟨(R Z2760 u22 22),Z7073,(R Z2760 u22 22),(R Z2760 u22 22)⟩⟩,⟨⟨Z499,Z3606,Z499,Z499⟩,⟨(R Z1410 u92 92),(R Z5080 u78 78),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u107 Z2226 107),Z6446,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z2867,(R Z7250 u92 92),Z2867,Z2867⟩⟩,⟨⟨(R u48 (R u16 Z784 16) 48),Z3829,(R u48 (R u16 Z784 16) 48),(R u48 (R u16 Z784 16) 48)⟩,⟨(R (R Z1623 u87 87) u96 96),(R Z5331 u87 87),(R (R Z1623 u87 87) u96 96),(R (R Z1623 u87 87) u96 96)⟩,⟨(R u109 (R u107 Z2419 107) 109),Z6728,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨(R u107 Z3028 107),Z7456,(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3239,(R Z7691 u92 92),(R u65 Z117 65)⟩,⟨(R Z1065 u22 22),(R (R Z4760 u72 72) u78 78),(R Z1065 u22 22),(R Z1065 u22 22)⟩,⟨Z1939,(R (R (R Z5710 u32 32) u93 93) u96 96),Z1939,Z1939⟩,⟨Z2651,Z6896,Z2651,Z2651⟩⟩,⟨⟨Z308,Z3413,Z7786,Z308⟩,⟨Z1316,(R (R Z4927 u32 32) u96 96),Z1316,Z1316⟩,⟨Z2062,Z6074,Z2062,Z2062⟩,⟨Z2780,Z7126,Z2780,Z2780⟩⟩,⟨⟨(R u107 Z547 107),Z3680,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R Z1439 u32 32),(R Z5119 u78 78),(R Z1439 u32 32),(R Z1439 u32 32)⟩,⟨(R u43 Z2244 43),(R Z6542 u92 92),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z2887,Z7282,Z2887,Z2887⟩⟩,⟨⟨(R Z906 u22 22),Z3866,(R Z906 u22 22),(R Z906 u22 22)⟩,⟨Z1770,(R (R Z5381 u32 32) u96 96),Z1770,Z1770⟩,⟨(R u113 Z2508 113),Z6759,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3070,Z7482,Z3070,Z3070⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3105,Z7536,(R u1 Z12 1)⟩,⟨Z953,(R (R Z4084 u32 32) u96 96),Z953,Z953⟩,⟨Z1840,(R (R (R Z5470 u22 22) u32 32) u96 96),Z1840,Z1840⟩,⟨(R u49 Z2529 49),Z6812,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z176,(R u48 Z3272 48),Z7724,Z176⟩,⟨Z1146,(R Z4795 u72 72),Z1146,Z1146⟩,⟨Z1984,(R (R Z5767 u32 32) u96 96),Z1984,Z1984⟩,⟨Z2678,(R Z6994 u92 92),Z2678,Z2678⟩⟩,⟨⟨(R u16 Z364 16),Z3517,Z7835,(R u16 Z364 16)⟩,⟨Z1350,(R (R Z4992 u32 32) u96 96),Z1350,Z1350⟩,⟨(R u45 (R u43 Z2103 43) 45),Z6306,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2815,Z7167,Z2815,Z2815⟩⟩,⟨⟨(R u45 Z622 45),Z3758,(R u45 Z622 45),(R u45 Z622 45)⟩,⟨(R (R Z1541 u22 22) u32 32),(R Z5163 u78 78),(R (R Z1541 u22 22) u32 32),(R (R Z1541 u22 22) u32 32)⟩,⟨(R u109 Z2313 109),Z6600,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z2968,Z7414,Z2968,Z2968⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3176,(R Z7589 u92 92),(R u65 Z34 65)⟩,⟨Z989,(R (R (R Z4514 u32 32) u93 93) u96 96),Z989,Z989⟩,⟨Z1873,(R (R (R Z5598 u32 32) u93 93) u96 96),Z1873,Z1873⟩,⟨(R u49 Z2576 49),Z6851,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3319,(R Z7744 u92 92),(R u65 Z221 65)⟩,⟨(R u88 (R (R Z1250 u72 72) u87 87) 88),(R Z4845 u72 72),(R u88 (R (R Z1250 u72 72) u87 87) 88),(R u88 (R (R Z1250 u72 72) u87 87) 88)⟩,⟨(R Z2021 u47 47),Z5793,(R Z2021 u47 47),(R Z2021 u47 47)⟩,⟨(R u113 Z2725 113),Z7022,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z459,Z3574,Z459,Z459⟩,⟨Z1383,Z5045,Z1383,Z1383⟩,⟨Z2202,Z6386,Z2202,Z2202⟩,⟨Z2843,Z7222,Z2843,Z2843⟩⟩,⟨⟨Z761,Z3810,Z761,Z761⟩,⟨Z1588,(R (R Z5268 u32 32) u96 96),Z1588,Z1588⟩,⟨(R u48 (R u45 Z2330 45) 48),Z6698,(R u48 (R u45 Z2330 45) 48),(R u48 (R u45 Z2330 45) 48)⟩,⟨Z2990,Z7442,Z2990,Z2990⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3205,Z7613,(R u65 Z66 65)⟩,⟨(R u88 Z1022 88),(R (R Z4740 u72 72) u93 93),(R u88 Z1022 88),(R u88 Z1022 88)⟩,⟨Z1889,(R (R Z5665 u32 32) u96 96),Z1889,Z1889⟩,⟨Z2633,Z6873,Z2633,Z2633⟩⟩,⟨⟨(R Z270 u22 22),Z3372,Z7772,(R Z270 u22 22)⟩,⟨Z1304,(R Z4898 u72 72),Z1304,Z1304⟩,⟨Z2050,Z6005,Z2050,Z2050⟩,⟨Z2768,(R Z7085 u92 92),Z2768,Z2768⟩⟩,⟨⟨(R Z507 u78 78),Z3632,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1416,(R (R (R (R Z5092 u22 22) u32 32) u78 78) u96 96),Z1416,Z1416⟩,⟨(R u107 Z2230 107),Z6502,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z2872,(R Z7256 u92 92),Z2872,Z2872⟩⟩,⟨⟨(R u48 (R u16 Z795 16) 48),Z3843,(R u48 (R u16 Z795 16) 48),(R u48 (R u16 Z795 16) 48)⟩,⟨(R u49 (R u1 Z1697 1) 49),(R Z5338 u87 87),(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u48 (R Z2456 u47 47) 48),Z6735,(R u48 (R Z2456 u47 47) 48),(R u48 (R Z2456 u47 47) 48)⟩,⟨(R u107 Z3037 107),Z7460,(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3246,(R Z7695 u92 92),(R u65 Z127 65)⟩,⟨(R (R Z1090 u87 87) u93 93),(R (R Z4766 u72 72) u78 78),(R (R Z1090 u87 87) u93 93),(R (R Z1090 u87 87) u93 93)⟩,⟨Z1950,(R (R (R Z5716 u32 32) u93 93) u96 96),Z1950,Z1950⟩,⟨Z2659,Z6916,Z2659,Z2659⟩⟩,⟨⟨Z321,Z3452,Z7790,Z321⟩,⟨Z1320,Z4939,Z1320,Z1320⟩,⟨(R u48 Z2066 48),Z6094,(R u48 Z2066 48),(R u48 Z2066 48)⟩,⟨Z2784,(R Z7136 u92 92),Z2784,Z2784⟩⟩,⟨⟨(R u107 Z556 107),Z3686,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1471,(R Z5132 u78 78),Z1471,Z1471⟩,⟨(R u48 (R u43 Z2249 43) 48),(R Z6562 u92 92),(R u48 (R u43 Z2249 43) 48),(R u48 (R u43 Z2249 43) 48)⟩,⟨(R u113 Z2921 113),Z7287,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z921,Z3875,Z921,Z921⟩,⟨Z1775,Z5399,Z1775,Z1775⟩,⟨(R u113 Z2512 113),Z6782,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3076,Z7488,Z3076,Z3076⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u45 Z3124 45),Z7552,(R u65 Z21 65)⟩,⟨Z959,(R Z4143 u78 78),Z959,Z959⟩,⟨Z1851,(R (R (R (R Z5532 u32 32) u87 87) u93 93) u96 96),Z1851,Z1851⟩,⟨(R u113 Z2549 113),Z6831,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R Z188 u72 72),(R u48 Z3281 48),Z7729,(R Z188 u72 72)⟩,⟨Z1162,(R (R (R (R Z4803 u22 22) u32 32) u72 72) u96 96),Z1162,Z1162⟩,⟨Z1988,(R (R Z5775 u32 32) u96 96),Z1988,Z1988⟩,⟨(R u49 Z2682 49),(R Z6999 u92 92),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R Z376 u24 24),Z3525,Z7841,(R Z376 u24 24)⟩,⟨(R Z1354 u92 92),(R Z5003 u93 93),(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨(R u109 (R u107 Z2141 107) 109),Z6314,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2821,Z7193,Z2821,Z2821⟩⟩,⟨⟨Z639,Z3762,Z639,Z639⟩,⟨(R (R (R Z1566 u78 78) u93 93) u96 96),(R Z5169 u78 78),(R (R (R Z1566 u78 78) u93 93) u96 96),(R (R (R Z1566 u78 78) u93 93) u96 96)⟩,⟨(R u109 Z2317 109),Z6630,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z2973,Z7419,Z2973,Z2973⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3185,(R Z7595 u92 92),(R u1 Z38 1)⟩,⟨Z997,(R (R Z4575 u32 32) u96 96),Z997,Z997⟩,⟨Z1877,(R (R Z5614 u32 32) u96 96),Z1877,Z1877⟩,⟨(R u49 Z2591 49),Z6855,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u65 Z231 65),Z3324,(R Z7755 u92 92),(R u65 Z231 65)⟩,⟨Z1254,(R (R (R Z4861 u32 32) u72 72) u96 96),Z1254,Z1254⟩,⟨Z2028,Z5869,Z2028,Z2028⟩,⟨Z2736,Z7030,Z2736,Z2736⟩⟩,⟨⟨Z477,Z3585,Z477,Z477⟩,⟨Z1399,(R Z5060 u78 78),Z1399,Z1399⟩,⟨Z2206,Z6414,Z2206,Z2206⟩,⟨Z2851,(R Z7238 u92 92),Z2851,Z2851⟩⟩,⟨⟨(R Z772 u80 80),Z3817,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1592,(R (R Z5273 u32 32) u96 96),Z1592,Z1592⟩,⟨(R u45 Z2334 45),Z6716,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z2995,(R Z7447 u92 92),Z2995,Z2995⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3209,Z7620,(R u65 Z70 65)⟩,⟨Z1031,(R Z4749 u72 72),Z1031,Z1031⟩,⟨(R u45 Z1899 45),(R (R Z5670 u32 32) u96 96),(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨Z2642,Z6880,Z2642,Z2642⟩⟩,⟨⟨Z292,Z3378,Z7777,Z292⟩,⟨Z1308,(R Z4905 u78 78),Z1308,Z1308⟩,⟨(R u48 Z2054 48),Z6022,(R u48 Z2054 48),(R u48 Z2054 48)⟩,⟨Z2772,Z7091,Z2772,Z2772⟩⟩,⟨⟨(R Z511 u78 78),Z3639,(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1423,(R (R (R (R Z5105 u32 32) u78 78) u87 87) u96 96),Z1423,Z1423⟩,⟨(R u107 Z2235 107),Z6518,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R u88 Z2876 88),Z7263,(R u88 Z2876 88),(R u88 Z2876 88)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z3854,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1731,(R (R Z5353 u32 32) u96 96),Z1731,Z1731⟩,⟨(R u49 Z2493 49),Z6743,(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨(R u107 Z3045 107),Z7471,(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩⟩,⟨⟨⟨Z141,Z3255,Z7700,Z141⟩,⟨(R u88 Z1122 88),(R Z4772 u72 72),(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨Z1959,(R Z5750 u93 93),Z1959,Z1959⟩,⟨Z2664,Z6945,Z2664,Z2664⟩⟩,⟨⟨Z341,Z3489,Z7795,Z341⟩,⟨Z1324,Z4946,Z1324,Z1324⟩,⟨Z2072,Z6148,Z2072,Z2072⟩,⟨Z2790,Z7140,Z2790,Z2790⟩⟩,⟨⟨Z565,Z3710,Z565,Z565⟩,⟨Z1475,(R (R Z5140 u78 78) u93 93),Z1475,Z1475⟩,⟨(R u107 Z2270 107),Z6570,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R u113 Z2934 113),Z7292,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z926,Z3881,Z926,Z926⟩,⟨Z1781,Z5415,Z1781,Z1781⟩,⟨(R u113 Z2516 113),Z6788,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3080,Z7520,Z3080,Z3080⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u109 Z3139 109),Z7563,(R u65 Z25 65)⟩,⟨Z971,(R (R Z4216 u32 32) u96 96),Z971,Z971⟩,⟨Z1859,(R (R (R Z5547 u32 32) u87 87) u96 96),Z1859,Z1859⟩,⟨(R u113 Z2553 113),(R Z6839 u92 92),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R Z192 u72 72),Z3301,(R Z7735 u92 92),(R Z192 u72 72)⟩,⟨Z1166,(R (R Z4822 u72 72) u87 87),Z1166,Z1166⟩,⟨Z1993,(R (R Z5783 u32 32) u96 96),Z1993,Z1993⟩,⟨(R u49 Z2694 49),Z7003,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R u1 Z420 1),Z3553,Z7848,(R u1 Z420 1)⟩,⟨Z1360,(R (R Z5012 u32 32) u96 96),Z1360,Z1360⟩,⟨Z2176,Z6328,Z2176,Z2176⟩,⟨(R Z2835 u87 87),Z7201,(R Z2835 u87 87),(R Z2835 u87 87)⟩⟩,⟨⟨(R u16 Z682 16),Z3773,(R u16 Z682 16),(R u16 Z682 16)⟩,⟨(R (R Z1570 u78 78) u93 93),(R (R Z5198 u32 32) u96 96),(R (R Z1570 u78 78) u93 93),(R (R Z1570 u78 78) u93 93)⟩,⟨(R u109 Z2322 109),Z6650,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z2979,(R Z7434 u92 92),Z2979,Z2979⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3195,Z7599,(R u1 Z42 1)⟩,⟨Z1004,(R (R Z4582 u32 32) u96 96),Z1004,Z1004⟩,⟨Z1881,Z5629,Z1881,Z1881⟩,⟨(R u113 Z2605 113),Z6862,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3333,(R Z7761 u92 92),(R u65 Z239 65)⟩,⟨Z1276,(R (R (R Z4866 u32 32) u72 72) u96 96),Z1276,Z1276⟩,⟨Z2038,Z5954,Z2038,Z2038⟩,⟨(R Z2756 u22 22),Z7047,(R Z2756 u22 22),(R Z2756 u22 22)⟩⟩,⟨⟨Z484,Z3595,Z484,Z484⟩,⟨Z1404,(R (R Z5073 u22 22) u78 78),Z1404,Z1404⟩,⟨(R u43 Z2222 43),Z6430,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z2861,Z7246,Z2861,Z2861⟩⟩,⟨⟨Z776,Z3825,Z776,Z776⟩,⟨(R (R (R Z1619 u87 87) u93 93) u96 96),(R (R Z5313 u22 22) u87 87),(R (R (R Z1619 u87 87) u93 93) u96 96),(R (R (R Z1619 u87 87) u93 93) u96 96)⟩,⟨(R u45 Z2339 45),Z6722,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z2999,(R Z7451 u92 92),Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z3234 u47 47),Z7629,(R u1 Z91 1)⟩,⟨Z1056,(R (R (R Z4754 u72 72) u78 78) u87 87),Z1056,Z1056⟩,⟨(R u109 Z1925 109),Z5685,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨Z2647,Z6887,Z2647,Z2647⟩⟩,⟨⟨(R (R Z297 u72 72) u78 78),Z3392,Z7782,(R (R Z297 u72 72) u78 78)⟩,⟨Z1312,(R (R (R Z4911 u32 32) u78 78) u96 96),Z1312,Z1312⟩,⟨(R u48 Z2058 48),Z6050,(R u48 Z2058 48),(R u48 Z2058 48)⟩,⟨Z2776,Z7102,Z2776,Z2776⟩⟩,⟨⟨(R u43 Z531 43),Z3656,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R Z1434 u32 32),(R (R Z5112 u78 78) u87 87),(R Z1434 u32 32),(R Z1434 u32 32)⟩,⟨(R u107 Z2239 107),Z6532,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u88 Z2882 88),Z7278,(R u88 Z2882 88),(R u88 Z2882 88)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z3861,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1755,(R (R Z5375 u32 32) u96 96),Z1755,Z1755⟩,⟨(R u49 Z2502 49),Z6750,(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨Z3063,Z7477,Z3063,Z3063⟩⟩⟩,⟨⟨⟨Z161,Z3262,Z7704,Z161⟩,⟨(R u88 Z1132 88),(R Z4781 u72 72),(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨Z1964,(R (R Z5757 u32 32) u96 96),Z1964,Z1964⟩,⟨Z2669,Z6965,Z2669,Z2669⟩⟩,⟨⟨(R (R Z350 u72 72) u87 87),Z3496,Z7803,(R (R Z350 u72 72) u87 87)⟩,⟨Z1328,(R Z4962 u22 22),Z1328,Z1328⟩,⟨Z2087,Z6190,Z2087,Z2087⟩,⟨Z2797,Z7151,Z2797,Z2797⟩⟩,⟨⟨Z593,Z3716,Z593,Z593⟩,⟨Z1489,(R (R (R Z5149 u32 32) u78 78) u96 96),Z1489,Z1489⟩,⟨(R u107 Z2277 107),Z6582,(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨Z2947,Z7402,Z2947,Z2947⟩⟩,⟨⟨Z930,Z3885,Z930,Z930⟩,⟨(R u107 Z1815 107),(R (R (R (R Z5421 u22 22) u32 32) u87 87) u96 96),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2521 113),(R Z6796 u92 92),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3092,(R Z7526 u92 92),Z3092,Z3092⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z3102 u92 92),Z7533,(R u1 Z5 1)⟩,⟨Z936,(R (R (R Z4010 u32 32) u72 72) u96 96),Z936,Z936⟩,⟨(R u107 Z1830 107),(R Z5446 u22 22),(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u49 Z2526 49),Z6805,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z166,(R u48 Z3267 48),Z7716,Z166⟩,⟨(R u88 Z1137 88),(R Z4790 u72 72),(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨Z1980,(R (R Z5764 u32 32) u96 96),Z1980,Z1980⟩,⟨Z2675,Z6991,Z2675,Z2675⟩⟩,⟨⟨(R u16 Z358 16),Z3505,Z7826,(R u16 Z358 16)⟩,⟨Z1341,Z4982,Z1341,Z1341⟩,⟨(R (R Z2100 u72 72) u112 112),Z6218,(R (R Z2100 u72 72) u112 112),(R (R Z2100 u72 72) u112 112)⟩,⟨Z2809,Z7163,Z2809,Z2809⟩⟩,⟨⟨(R Z615 u92 92),Z3737,(R Z615 u92 92),(R Z615 u92 92)⟩,⟨Z1529,(R (R (R Z5155 u32 32) u78 78) u96 96),Z1529,Z1529⟩,⟨(R u45 Z2309 45),Z6594,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z2961,Z7410,Z2961,Z2961⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3169,Z7586,(R u65 Z30 65)⟩,⟨(R Z985 u87 87),(R (R (R Z4383 u32 32) u87 87) u96 96),(R Z985 u87 87),(R Z985 u87 87)⟩,⟨Z1867,(R Z5583 u87 87),Z1867,Z1867⟩,⟨(R u113 Z2558 113),Z6848,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u1 Z200 1),(R (R Z3316 u96 96) u112 112),(R Z7740 u92 92),(R u1 Z200 1)⟩,⟨(R u88 Z1240 88),(R (R (R Z4839 u32 32) u72 72) u96 96),(R u88 Z1240 88),(R u88 Z1240 88)⟩,⟨(R Z2017 u47 47),(R (R Z5788 u32 32) u96 96),(R Z2017 u47 47),(R Z2017 u47 47)⟩,⟨(R u113 Z2718 113),Z7015,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R u65 Z446 65),Z3569,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1369,(R (R Z5019 u32 32) u96 96),Z1369,Z1369⟩,⟨Z2197,Z6366,Z2197,Z2197⟩,⟨Z2840,Z7214,Z2840,Z2840⟩⟩,⟨⟨Z696,Z3797,Z696,Z696⟩,⟨Z1585,(R (R Z5237 u32 32) u96 96),Z1585,Z1585⟩,⟨(R u109 Z2327 109),Z6682,(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨Z2987,Z7439,Z2987,Z2987⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3201,Z7607,(R u65 Z63 65)⟩,⟨Z1018,(R Z4735 u72 72),Z1018,Z1018⟩,⟨Z1886,(R Z5661 u93 93),Z1886,Z1886⟩,⟨(R u113 Z2617 113),Z6870,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z265,Z3353,(R Z7768 u92 92),Z265⟩,⟨Z1296,(R Z4876 u72 72),Z1296,Z1296⟩,⟨Z2047,Z5994,Z2047,Z2047⟩,⟨Z2762,Z7077,Z2762,Z2762⟩⟩,⟨⟨Z500,Z3608,Z500,Z500⟩,⟨(R Z1411 u92 92),(R Z5084 u78 78),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u107 Z2227 107),(R Z6494 u92 92),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨Z2869,(R Z7251 u92 92),Z2869,Z2869⟩⟩,⟨⟨(R u48 (R u16 Z786 16) 48),Z3830,(R u48 (R u16 Z786 16) 48),(R u48 (R u16 Z786 16) 48)⟩,⟨(R (R Z1624 u87 87) u93 93),(R Z5333 u87 87),(R (R Z1624 u87 87) u93 93),(R (R Z1624 u87 87) u93 93)⟩,⟨(R u109 (R u107 Z2420 107) 109),Z6730,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨(R u107 Z3031 107),Z7457,(R u107 Z3031 107),(R u107 Z3031 107)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3241,(R Z7692 u92 92),(R u65 Z118 65)⟩,⟨(R Z1067 u22 22),(R (R Z4761 u72 72) u78 78),(R Z1067 u22 22),(R Z1067 u22 22)⟩,⟨Z1943,(R (R (R Z5711 u32 32) u93 93) u96 96),Z1943,Z1943⟩,⟨Z2652,Z6897,Z2652,Z2652⟩⟩,⟨⟨Z309,Z3417,Z7787,Z309⟩,⟨Z1317,Z4934,Z1317,Z1317⟩,⟨(R u48 Z2063 48),Z6078,(R u48 Z2063 48),(R u48 Z2063 48)⟩,⟨Z2781,(R Z7128 u92 92),Z2781,Z2781⟩⟩,⟨⟨(R u107 Z548 107),Z3682,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1467,(R Z5124 u78 78),Z1467,Z1467⟩,⟨(R u43 Z2245 43),(R Z6546 u92 92),(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨Z2893,Z7284,Z2893,Z2893⟩⟩,⟨⟨Z907,Z3868,Z907,Z907⟩,⟨Z1771,Z5387,Z1771,Z1771⟩,⟨(R u113 Z2509 113),Z6761,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3073,Z7483,Z3073,Z3073⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u45 Z3108 45),Z7538,(R u1 Z18 1)⟩,⟨Z954,Z4114,Z954,Z954⟩,⟨Z1847,(R Z5485 u22 22),Z1847,Z1847⟩,⟨(R u49 Z2530 49),Z6813,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z181,Z3275,Z7725,Z181⟩,⟨Z1159,(R Z4796 u72 72),Z1159,Z1159⟩,⟨Z1985,(R (R Z5770 u32 32) u96 96),Z1985,Z1985⟩,⟨Z2679,(R Z6995 u92 92),Z2679,Z2679⟩⟩,⟨⟨Z366,Z3519,Z7836,Z366⟩,⟨Z1351,Z4993,Z1351,Z1351⟩,⟨(R u109 (R u107 Z2129 107) 109),Z6308,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2816,Z7169,Z2816,Z2816⟩⟩,⟨⟨(R u45 Z625 45),Z3759,(R u45 Z625 45),(R u45 Z625 45)⟩,⟨(R Z1542 u32 32),(R Z5165 u78 78),(R Z1542 u32 32),(R Z1542 u32 32)⟩,⟨(R u109 Z2314 109),Z6624,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z2970,Z7416,Z2970,Z2970⟩⟩⟩,⟨⟨⟨Z35,Z3179,(R Z7591 u92 92),Z35⟩,⟨Z991,(R (R Z4556 u32 32) u96 96),Z991,Z991⟩,⟨Z1874,(R (R Z5610 u32 32) u96 96),Z1874,Z1874⟩,⟨(R u49 Z2579 49),Z6852,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u65 Z225 65),Z3320,(R Z7746 u92 92),(R u65 Z225 65)⟩,⟨(R (R u88 (R (R Z1251 u72 72) u87 87) 88) u96 96),(R (R (R (R Z4849 u32 32) u72 72) u93 93) u96 96),(R (R u88 (R (R Z1251 u72 72) u87 87) 88) u96 96),(R (R u88 (R (R Z1251 u72 72) u87 87) 88) u96 96)⟩,⟨Z2023,Z5798,Z2023,Z2023⟩,⟨(R u113 Z2726 113),Z7024,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z466,Z3575,Z466,Z466⟩,⟨Z1385,Z5054,Z1385,Z1385⟩,⟨Z2203,Z6394,Z2203,Z2203⟩,⟨Z2845,Z7223,Z2845,Z2845⟩⟩,⟨⟨Z762,Z3811,Z762,Z762⟩,⟨Z1589,(R (R Z5269 u32 32) u96 96),Z1589,Z1589⟩,⟨(R u48 (R u45 Z2331 45) 48),Z6710,(R u48 (R u45 Z2331 45) 48),(R u48 (R u45 Z2331 45) 48)⟩,⟨Z2991,Z7443,Z2991,Z2991⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3206,Z7617,(R u65 Z67 65)⟩,⟨Z1025,(R (R (R Z4741 u32 32) u72 72) u96 96),Z1025,Z1025⟩,⟨Z1890,(R (R Z5666 u32 32) u96 96),Z1890,Z1890⟩,⟨Z2637,Z6876,Z2637,Z2637⟩⟩,⟨⟨(R Z272 u22 22),Z3373,Z7773,(R Z272 u22 22)⟩,⟨(R Z1305 u93 93),(R Z4899 u72 72),(R Z1305 u93 93),(R Z1305 u93 93)⟩,⟨(R u48 Z2051 48),Z6006,(R u48 Z2051 48),(R u48 Z2051 48)⟩,⟨Z2769,Z7086,Z2769,Z2769⟩⟩,⟨⟨(R Z508 u78 78),Z3633,(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1417,(R (R Z5094 u22 22) u78 78),Z1417,Z1417⟩,⟨(R u107 Z2232 107),Z6506,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u88 Z2873 88),Z7259,(R u88 Z2873 88),(R u88 Z2873 88)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z3845,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z5339 u87 87),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u49 Z2490 49),Z6739,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨(R u107 Z3041 107),Z7462,(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3248,(R Z7696 u92 92),(R u65 Z128 65)⟩,⟨(R Z1091 u87 87),(R (R Z4767 u72 72) u78 78),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z1953,(R Z5723 u93 93),Z1953,Z1953⟩,⟨Z2660,Z6935,Z2660,Z2660⟩⟩,⟨⟨Z322,Z3456,Z7791,Z322⟩,⟨Z1321,(R Z4941 u93 93),Z1321,Z1321⟩,⟨(R u48 Z2067 48),Z6098,(R u48 Z2067 48),(R u48 Z2067 48)⟩,⟨Z2785,Z7137,Z2785,Z2785⟩⟩,⟨⟨(R u107 Z557 107),Z3690,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1472,(R Z5134 u78 78),Z1472,Z1472⟩,⟨(R u43 Z2250 43),(R Z6564 u92 92),(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨(R u113 Z2924 113),Z7288,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z922,Z3876,Z922,Z922⟩,⟨Z1778,Z5402,Z1778,Z1778⟩,⟨(R u113 Z2513 113),(R Z6783 u92 92),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3077,Z7492,Z3077,Z3077⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u45 Z3125 45),Z7553,(R u65 Z22 65)⟩,⟨Z960,(R (R (R Z4150 u32 32) u78 78) u96 96),Z960,Z960⟩,⟨Z1853,(R (R (R Z5542 u32 32) u87 87) u96 96),Z1853,Z1853⟩,⟨(R u113 Z2550 113),Z6833,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R Z189 u72 72),Z3291,Z7730,(R Z189 u72 72)⟩,⟨Z1163,(R (R Z4811 u22 22) u72 72),Z1163,Z1163⟩,⟨Z1990,(R (R Z5776 u32 32) u96 96),Z1990,Z1990⟩,⟨(R u49 Z2686 49),(R Z7000 u92 92),(R u49 Z2686 49),(R u49 Z2686 49)⟩⟩,⟨⟨Z406,Z3536,Z7842,Z406⟩,⟨(R Z1355 u92 92),(R Z5004 u93 93),(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨Z2155,Z6318,Z2155,Z2155⟩,⟨Z2827,Z7196,Z2827,Z2827⟩⟩,⟨⟨(R u109 Z657 109),Z3763,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R (R Z1567 u93 93) u96 96),(R Z5170 u78 78),(R (R Z1567 u93 93) u96 96),(R (R Z1567 u93 93) u96 96)⟩,⟨(R u109 Z2319 109),Z6634,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z2975,Z7420,Z2975,Z2975⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3188,(R Z7596 u92 92),(R u1 Z39 1)⟩,⟨Z998,(R (R Z4576 u32 32) u96 96),Z998,Z998⟩,⟨Z1878,(R (R Z5615 u32 32) u96 96),Z1878,Z1878⟩,⟨(R u113 Z2602 113),Z6856,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3325,(R Z7756 u92 92),(R u65 Z232 65)⟩,⟨Z1255,(R (R (R Z4862 u32 32) u72 72) u96 96),Z1255,Z1255⟩,⟨Z2029,Z5870,Z2029,Z2029⟩,⟨Z2745,Z7033,Z2745,Z2745⟩⟩,⟨⟨Z478,Z3589,Z478,Z478⟩,⟨Z1400,(R (R Z5062 u78 78) u93 93),Z1400,Z1400⟩,⟨(R u43 Z2212 43),Z6418,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z2852,Z7239,Z2852,Z2852⟩⟩,⟨⟨(R Z773 u80 80),Z3818,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R Z1593 u32 32),(R (R Z5274 u32 32) u96 96),(R Z1593 u32 32),(R Z1593 u32 32)⟩,⟨(R u45 Z2335 45),Z6717,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z2996,(R Z7448 u92 92),Z2996,Z2996⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3210,Z7622,(R u65 Z71 65)⟩,⟨(R u88 Z1034 88),(R Z4750 u72 72),(R u88 Z1034 88),(R u88 Z1034 88)⟩,⟨Z1913,(R (R Z5671 u32 32) u96 96),Z1913,Z1913⟩,⟨Z2643,Z6882,Z2643,Z2643⟩⟩,⟨⟨(R (R Z294 u72 72) u78 78),Z3380,Z7778,(R (R Z294 u72 72) u78 78)⟩,⟨Z1309,(R (R Z4906 u22 22) u78 78),Z1309,Z1309⟩,⟨Z2055,Z6026,Z2055,Z2055⟩,⟨Z2773,Z7094,Z2773,Z2773⟩⟩,⟨⟨Z512,Z3641,Z512,Z512⟩,⟨Z1427,(R (R Z5106 u78 78) u87 87),Z1427,Z1427⟩,⟨(R u107 Z2236 107),Z6526,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u88 Z2879 88),Z7264,(R u88 Z2879 88),(R u88 Z2879 88)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z3858,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1742,Z5360,Z1742,Z1742⟩,⟨(R u49 Z2495 49),Z6744,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3047,Z7474,Z3047,Z3047⟩⟩⟩,⟨⟨⟨Z158,Z3258,Z7701,Z158⟩,⟨(R u88 Z1123 88),(R (R Z4773 u72 72) u93 93),(R u88 Z1123 88),(R u88 Z1123 88)⟩,⟨Z1960,(R (R Z5753 u32 32) u96 96),Z1960,Z1960⟩,⟨Z2665,Z6950,Z2665,Z2665⟩⟩,⟨⟨Z344,Z3491,Z7796,Z344⟩,⟨Z1325,Z4951,Z1325,Z1325⟩,⟨Z2076,Z6174,Z2076,Z2076⟩,⟨Z2791,Z7141,Z2791,Z2791⟩⟩,⟨⟨(R u16 Z577 16),Z3712,(R u16 Z577 16),(R u16 Z577 16)⟩,⟨Z1477,(R (R Z5142 u78 78) u93 93),Z1477,Z1477⟩,⟨(R u107 Z2271 107),Z6574,(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨(R u113 Z2937 113),Z7398,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨Z927,Z3882,Z927,Z927⟩,⟨Z1782,Z5416,Z1782,Z1782⟩,⟨(R u113 Z2517 113),Z6790,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3083,(R Z7522 u92 92),Z3083,Z3083⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u109 Z3143 109),(R Z7578 u92 92),(R u65 Z26 65)⟩,⟨Z972,(R (R Z4274 u32 32) u96 96),Z972,Z972⟩,⟨Z1862,(R (R (R Z5548 u32 32) u87 87) u96 96),Z1862,Z1862⟩,⟨(R u113 Z2554 113),(R Z6842 u92 92),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R Z193 u72 72),(R Z3312 u96 96),(R Z7736 u92 92),(R Z193 u72 72)⟩,⟨Z1167,(R (R Z4824 u72 72) u87 87),Z1167,Z1167⟩,⟨Z1994,(R (R Z5784 u32 32) u96 96),Z1994,Z1994⟩,⟨(R u113 Z2708 113),Z7004,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u1 Z423 1),Z3555,Z7850,(R u1 Z423 1)⟩,⟨Z1361,(R (R Z5013 u32 32) u96 96),Z1361,Z1361⟩,⟨Z2177,Z6342,Z2177,Z2177⟩,⟨(R Z2836 u87 87),Z7202,(R Z2836 u87 87),(R Z2836 u87 87)⟩⟩,⟨⟨(R u16 Z683 16),Z3774,(R u16 Z683 16),(R u16 Z683 16)⟩,⟨(R (R Z1571 u78 78) u96 96),Z5201,(R (R Z1571 u78 78) u96 96),(R (R Z1571 u78 78) u96 96)⟩,⟨(R u109 Z2323 109),Z6654,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z2983,Z7435,Z2983,Z2983⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3196,Z7600,(R u1 Z43 1)⟩,⟨Z1005,(R (R Z4586 u32 32) u96 96),Z1005,Z1005⟩,⟨Z1882,Z5630,Z1882,Z1882⟩,⟨(R u113 Z2612 113),Z6863,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z244,Z3337,(R Z7762 u92 92),Z244⟩,⟨Z1278,(R (R (R Z4867 u32 32) u72 72) u96 96),Z1278,Z1278⟩,⟨Z2041,Z5956,Z2041,Z2041⟩,⟨(R Z2757 u22 22),Z7068,(R Z2757 u22 22),(R Z2757 u22 22)⟩⟩,⟨⟨Z485,Z3598,Z485,Z485⟩,⟨(R Z1407 u92 92),(R Z5076 u78 78),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u43 Z2223 43),Z6434,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R Z2864 u24 24),Z7247,(R Z2864 u24 24),(R Z2864 u24 24)⟩⟩,⟨⟨(R u16 Z778 16),Z3826,(R u16 Z778 16),(R u16 Z778 16)⟩,⟨(R (R (R Z1620 u87 87) u93 93) u96 96),(R (R Z5316 u22 22) u93 93),(R (R (R Z1620 u87 87) u93 93) u96 96),(R (R (R Z1620 u87 87) u93 93) u96 96)⟩,⟨(R u109 Z2360 109),Z6725,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R u43 Z3005 43),(R Z7452 u92 92),(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z3235 u47 47),Z7631,(R u1 Z100 1)⟩,⟨Z1057,(R (R Z4755 u72 72) u78 78),Z1057,Z1057⟩,⟨(R u109 Z1930 109),Z5705,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2648,Z6888,Z2648,Z2648⟩⟩,⟨⟨(R Z298 u78 78),Z3394,Z7783,(R Z298 u78 78)⟩,⟨Z1313,(R Z4913 u78 78),Z1313,Z1313⟩,⟨Z2059,Z6058,Z2059,Z2059⟩,⟨Z2777,Z7104,Z2777,Z2777⟩⟩,⟨⟨(R u43 Z532 43),Z3665,(R u43 Z532 43),(R u43 Z532 43)⟩,⟨(R Z1435 u32 32),(R (R Z5114 u78 78) u87 87),(R Z1435 u32 32),(R Z1435 u32 32)⟩,⟨(R u107 Z2240 107),(R Z6534 u92 92),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u88 Z2884 88),Z7279,(R u88 Z2884 88),(R u88 Z2884 88)⟩⟩,⟨⟨Z883,Z3862,Z883,Z883⟩,⟨Z1756,(R (R Z5378 u32 32) u96 96),Z1756,Z1756⟩,⟨(R u49 Z2505 49),Z6751,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3065,Z7478,Z3065,Z3065⟩⟩⟩,⟨⟨⟨Z162,Z3263,Z7706,Z162⟩,⟨(R u88 Z1133 88),(R Z4782 u72 72),(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨Z1965,(R (R Z5758 u32 32) u96 96),Z1965,Z1965⟩,⟨Z2670,Z6970,Z2670,Z2670⟩⟩,⟨⟨(R (R Z351 u72 72) u87 87),Z3498,Z7806,(R (R Z351 u72 72) u87 87)⟩,⟨Z1330,(R (R (R Z4969 u32 32) u87 87) u96 96),Z1330,Z1330⟩,⟨(R Z2096 u112 112),(R Z6194 u92 92),(R Z2096 u112 112),(R Z2096 u112 112)⟩,⟨Z2802,Z7152,Z2802,Z2802⟩⟩,⟨⟨Z606,Z3719,Z606,Z606⟩,⟨Z1490,(R (R (R Z5150 u32 32) u78 78) u96 96),Z1490,Z1490⟩,⟨(R u107 Z2278 107),Z6586,(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨Z2949,Z7404,Z2949,Z2949⟩⟩,⟨⟨Z931,(R (R Z3979 u72 72) u78 78),Z931,Z931⟩,⟨(R u107 Z1818 107),(R (R Z5423 u22 22) u87 87),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨Z2522,Z6797,Z2522,Z2522⟩,⟨Z3095,(R Z7529 u92 92),Z3095,Z3095⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z3103 u92 92),Z7534,(R u1 Z8 1)⟩,⟨Z941,(R (R (R Z4011 u32 32) u72 72) u96 96),Z941,Z941⟩,⟨Z1833,(R (R (R (R Z5454 u22 22) u32 32) u93 93) u96 96),Z1833,Z1833⟩,⟨(R u49 Z2527 49),Z6809,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z167,Z3269,Z7721,Z167⟩,⟨Z1138,(R Z4792 u72 72),Z1138,Z1138⟩,⟨Z1981,(R (R Z5765 u32 32) u96 96),Z1981,Z1981⟩,⟨Z2676,(R Z6992 u92 92),Z2676,Z2676⟩⟩,⟨⟨Z360,Z3506,Z7829,Z360⟩,⟨Z1342,Z4987,Z1342,Z1342⟩,⟨(R (R Z2101 u72 72) u112 112),Z6226,(R (R Z2101 u72 72) u112 112),(R (R Z2101 u72 72) u112 112)⟩,⟨Z2810,Z7164,Z2810,Z2810⟩⟩,⟨⟨(R (R Z616 u80 80) u92 92),Z3739,(R (R Z616 u80 80) u92 92),(R (R Z616 u80 80) u92 92)⟩,⟨Z1538,(R (R (R Z5156 u32 32) u78 78) u96 96),Z1538,Z1538⟩,⟨(R u45 Z2311 45),Z6597,(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨Z2962,Z7412,Z2962,Z2962⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3171,Z7587,(R u65 Z31 65)⟩,⟨Z986,(R (R Z4474 u32 32) u96 96),Z986,Z986⟩,⟨Z1869,(R Z5585 u87 87),Z1869,Z1869⟩,⟨Z2574,Z6849,Z2574,Z2574⟩⟩,⟨⟨(R u1 Z206 1),Z3317,(R Z7741 u92 92),(R u1 Z206 1)⟩,⟨(R (R u88 (R (R Z1248 u72 72) u87 87) 88) u96 96),(R Z4840 u72 72),(R (R u88 (R (R Z1248 u72 72) u87 87) 88) u96 96),(R (R u88 (R (R Z1248 u72 72) u87 87) 88) u96 96)⟩,⟨(R Z2018 u47 47),Z5789,(R Z2018 u47 47),(R Z2018 u47 47)⟩,⟨(R u113 Z2719 113),Z7016,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u65 Z449 65),Z3570,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1381,Z5021,Z1381,Z1381⟩,⟨Z2199,Z6374,Z2199,Z2199⟩,⟨Z2841,Z7220,Z2841,Z2841⟩⟩,⟨⟨Z724,Z3799,Z724,Z724⟩,⟨Z1586,(R (R Z5248 u32 32) u96 96),Z1586,Z1586⟩,⟨(R u109 Z2328 109),Z6686,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z2988,Z7440,Z2988,Z2988⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3202,Z7611,(R u65 Z64 65)⟩,⟨Z1019,(R (R Z4737 u72 72) u87 87),Z1019,Z1019⟩,⟨Z1887,(R (R Z5663 u32 32) u96 96),Z1887,Z1887⟩,⟨Z2626,Z6871,Z2626,Z2626⟩⟩,⟨⟨(R Z268 u22 22),Z3357,Z7770,(R Z268 u22 22)⟩,⟨(R Z1301 u93 93),(R Z4879 u72 72),(R Z1301 u93 93),(R Z1301 u93 93)⟩,⟨Z2048,Z5996,Z2048,Z2048⟩,⟨Z2763,Z7079,Z2763,Z2763⟩⟩,⟨⟨Z501,Z3613,Z501,Z501⟩,⟨Z1412,(R Z5085 u78 78),Z1412,Z1412⟩,⟨(R u107 Z2228 107),(R Z6496 u92 92),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u88 Z2870 88),(R Z7252 u92 92),(R u88 Z2870 88),(R u88 Z2870 88)⟩⟩,⟨⟨(R u48 (R u16 Z790 16) 48),Z3831,(R u48 (R u16 Z790 16) 48),(R u48 (R u16 Z790 16) 48)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z5336 u87 87),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u109 (R u107 Z2421 107) 109),Z6733,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨(R u107 Z3033 107),Z7458,(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3242,(R Z7693 u92 92),(R u65 Z125 65)⟩,⟨Z1078,(R (R Z4764 u72 72) u78 78),Z1078,Z1078⟩,⟨Z1944,(R (R (R Z5713 u32 32) u93 93) u96 96),Z1944,Z1944⟩,⟨Z2653,Z6898,Z2653,Z2653⟩⟩,⟨⟨Z310,Z3418,Z7788,Z310⟩,⟨Z1318,Z4935,Z1318,Z1318⟩,⟨(R u48 Z2064 48),Z6082,(R u48 Z2064 48),(R u48 Z2064 48)⟩,⟨Z2782,(R Z7131 u92 92),Z2782,Z2782⟩⟩,⟨⟨(R u107 Z551 107),Z3683,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1468,(R (R (R Z5128 u32 32) u78 78) u96 96),Z1468,Z1468⟩,⟨(R u48 (R u43 Z2247 43) 48),(R Z6550 u92 92),(R u48 (R u43 Z2247 43) 48),(R u48 (R u43 Z2247 43) 48)⟩,⟨(R u49 Z2898 49),Z7285,(R u49 Z2898 49),(R u49 Z2898 49)⟩⟩,⟨⟨(R Z908 u22 22),Z3873,(R Z908 u22 22),(R Z908 u22 22)⟩,⟨Z1773,Z5389,Z1773,Z1773⟩,⟨(R u113 Z2510 113),Z6779,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3074,Z7484,Z3074,Z3074⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u45 Z3115 45),Z7545,(R u65 Z19 65)⟩,⟨Z957,Z4116,Z957,Z957⟩,⟨Z1849,(R (R (R Z5511 u32 32) u87 87) u96 96),Z1849,Z1849⟩,⟨(R u49 Z2531 49),Z6817,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z182,(R u48 Z3276 48),Z7726,Z182⟩,⟨Z1160,(R Z4797 u72 72),Z1160,Z1160⟩,⟨Z1986,(R (R Z5771 u32 32) u96 96),Z1986,Z1986⟩,⟨Z2680,(R Z6996 u92 92),Z2680,Z2680⟩⟩,⟨⟨(R u16 Z368 16),Z3521,Z7837,(R u16 Z368 16)⟩,⟨Z1352,Z4994,Z1352,Z1352⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z6310 u92 92),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2818,Z7191,Z2818,Z2818⟩⟩,⟨⟨(R u45 Z628 45),Z3760,(R u45 Z628 45),(R u45 Z628 45)⟩,⟨(R (R Z1545 u22 22) u32 32),(R Z5166 u78 78),(R (R Z1545 u22 22) u32 32),(R (R Z1545 u22 22) u32 32)⟩,⟨(R u109 Z2315 109),Z6626,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z2971,Z7417,Z2971,Z2971⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3181,(R Z7593 u92 92),(R u1 Z36 1)⟩,⟨Z992,(R (R Z4563 u32 32) u96 96),Z992,Z992⟩,⟨Z1875,(R (R Z5611 u32 32) u96 96),Z1875,Z1875⟩,⟨(R u49 Z2588 49),Z6853,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3321,(R Z7753 u92 92),(R u65 Z226 65)⟩,⟨(R (R u88 (R (R Z1252 u72 72) u87 87) 88) u96 96),(R (R (R Z4859 u32 32) u72 72) u96 96),(R (R u88 (R (R Z1252 u72 72) u87 87) 88) u96 96),(R (R u88 (R (R Z1252 u72 72) u87 87) 88) u96 96)⟩,⟨Z2025,Z5819,Z2025,Z2025⟩,⟨Z2731,Z7026,Z2731,Z2731⟩⟩,⟨⟨Z471,Z3581,Z471,Z471⟩,⟨Z1397,(R Z5057 u78 78),Z1397,Z1397⟩,⟨Z2204,Z6406,Z2204,Z2204⟩,⟨Z2846,Z7224,Z2846,Z2846⟩⟩,⟨⟨Z764,Z3813,Z764,Z764⟩,⟨Z1590,(R (R Z5270 u32 32) u96 96),Z1590,Z1590⟩,⟨(R u48 (R u45 Z2332 45) 48),Z6712,(R u48 (R u45 Z2332 45) 48),(R u48 (R u45 Z2332 45) 48)⟩,⟨Z2993,(R Z7444 u92 92),Z2993,Z2993⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3207,Z7618,(R u65 Z68 65)⟩,⟨(R u88 Z1027 88),(R Z4747 u72 72),(R u88 Z1027 88),(R u88 Z1027 88)⟩,⟨(R u45 Z1892 45),(R (R Z5668 u32 32) u96 96),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2639,Z6877,Z2639,Z2639⟩⟩,⟨⟨(R Z273 u22 22),Z3375,Z7775,(R Z273 u22 22)⟩,⟨(R Z1306 u93 93),(R Z4900 u72 72),(R Z1306 u93 93),(R Z1306 u93 93)⟩,⟨Z2052,Z6008,Z2052,Z2052⟩,⟨Z2770,Z7089,Z2770,Z2770⟩⟩,⟨⟨Z509,Z3635,Z509,Z509⟩,⟨Z1421,(R (R Z5098 u22 22) u78 78),Z1421,Z1421⟩,⟨(R u107 Z2233 107),Z6510,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z2874,Z7260,Z2874,Z2874⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z3847,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R (R Z5342 u32 32) u96 96),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u49 Z2491 49),Z6741,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨(R u107 Z3042 107),Z7466,(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3250,Z7697,(R u65 Z130 65)⟩,⟨(R Z1093 u93 93),(R Z4768 u72 72),(R Z1093 u93 93),(R Z1093 u93 93)⟩,⟨Z1955,(R Z5730 u93 93),Z1955,Z1955⟩,⟨Z2662,Z6937,Z2662,Z2662⟩⟩,⟨⟨Z323,Z3458,Z7792,Z323⟩,⟨Z1322,(R (R Z4942 u32 32) u96 96),Z1322,Z1322⟩,⟨Z2068,Z6118,Z2068,Z2068⟩,⟨Z2786,Z7138,Z2786,Z2786⟩⟩,⟨⟨(R u107 Z558 107),Z3707,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1473,(R Z5135 u78 78),Z1473,Z1473⟩,⟨(R u43 Z2251 43),(R Z6566 u92 92),(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨(R u113 Z2928 113),Z7289,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z923,Z3878,Z923,Z923⟩,⟨Z1779,Z5405,Z1779,Z1779⟩,⟨(R u113 Z2514 113),Z6784,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3078,(R Z7512 u92 92),Z3078,Z3078⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u109 Z3134 109),Z7556,(R u65 Z23 65)⟩,⟨Z962,(R (R (R Z4152 u32 32) u78 78) u96 96),Z962,Z962⟩,⟨Z1856,(R (R (R Z5543 u32 32) u87 87) u96 96),Z1856,Z1856⟩,⟨(R u113 Z2551 113),Z6836,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R Z190 u72 72),Z3292,Z7732,(R Z190 u72 72)⟩,⟨Z1164,(R (R (R (R Z4816 u32 32) u72 72) u87 87) u96 96),Z1164,Z1164⟩,⟨Z1991,(R (R Z5777 u32 32) u96 96),Z1991,Z1991⟩,⟨(R u49 Z2687 49),Z7001,(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨(R u1 Z414 1),Z3539,Z7845,(R u1 Z414 1)⟩,⟨(R Z1356 u92 92),(R Z5006 u93 93),(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨Z2169,Z6320,Z2169,Z2169⟩,⟨Z2830,Z7197,Z2830,Z2830⟩⟩,⟨⟨(R u109 Z659 109),Z3764,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R (R (R Z1568 u78 78) u93 93) u96 96),(R Z5181 u78 78),(R (R (R Z1568 u78 78) u93 93) u96 96),(R (R (R Z1568 u78 78) u93 93) u96 96)⟩,⟨(R u109 Z2320 109),Z6638,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z2976,Z7421,Z2976,Z2976⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3189,Z7597,(R u1 Z40 1)⟩,⟨Z999,(R (R Z4579 u32 32) u96 96),Z999,Z999⟩,⟨Z1879,(R (R Z5616 u32 32) u96 96),Z1879,Z1879⟩,⟨(R u113 Z2603 113),Z6857,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3326,(R Z7757 u92 92),(R u65 Z233 65)⟩,⟨Z1267,(R (R (R Z4864 u32 32) u72 72) u96 96),Z1267,Z1267⟩,⟨Z2032,Z5871,Z2032,Z2032⟩,⟨Z2748,Z7036,Z2748,Z2748⟩⟩,⟨⟨Z480,Z3591,Z480,Z480⟩,⟨Z1401,(R (R (R Z5063 u32 32) u78 78) u96 96),Z1401,Z1401⟩,⟨(R u43 Z2213 43),Z6422,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z2854,Z7240,Z2854,Z2854⟩⟩,⟨⟨(R Z774 u80 80),Z3821,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R Z1595 u32 32),(R (R Z5275 u32 32) u96 96),(R Z1595 u32 32),(R Z1595 u32 32)⟩,⟨(R u45 Z2336 45),Z6718,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z2997,(R Z7449 u92 92),Z2997,Z2997⟩⟩⟩,⟨⟨⟨Z88,Z3211,Z7626,Z88⟩,⟨(R Z1039 u92 92),(R (R Z4752 u72 72) u78 78),(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨(R u109 Z1918 109),Z5672,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2645,Z6883,Z2645,Z2645⟩⟩,⟨⟨(R (R Z295 u72 72) u78 78),Z3382,Z7779,(R (R Z295 u72 72) u78 78)⟩,⟨Z1310,(R Z4908 u78 78),Z1310,Z1310⟩,⟨Z2056,Z6034,Z2056,Z2056⟩,⟨Z2774,Z7098,Z2774,Z2774⟩⟩,⟨⟨(R u43 Z522 43),Z3653,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1428,(R (R Z5108 u78 78) u87 87),Z1428,Z1428⟩,⟨(R u107 Z2237 107),Z6528,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨Z2880,Z7275,Z2880,Z2880⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z3859,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1746,(R (R (R Z5363 u32 32) u93 93) u96 96),Z1746,Z1746⟩,⟨(R u49 Z2496 49),Z6745,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3052,Z7475,Z3052,Z3052⟩⟩⟩,⟨⟨⟨Z159,Z3260,Z7702,Z159⟩,⟨(R u88 Z1124 88),(R (R (R Z4774 u32 32) u72 72) u96 96),(R u88 Z1124 88),(R u88 Z1124 88)⟩,⟨Z1961,(R (R Z5754 u32 32) u96 96),Z1961,Z1961⟩,⟨Z2666,Z6958,Z2666,Z2666⟩⟩,⟨⟨(R (R Z347 u72 72) u87 87),Z3493,Z7797,(R (R Z347 u72 72) u87 87)⟩,⟨Z1326,(R Z4953 u22 22),Z1326,Z1326⟩,⟨Z2078,Z6178,Z2078,Z2078⟩,⟨Z2795,Z7142,Z2795,Z2795⟩⟩,⟨⟨Z579,Z3713,Z579,Z579⟩,⟨Z1487,(R (R Z5145 u78 78) u93 93),Z1487,Z1487⟩,⟨(R u107 Z2272 107),Z6577,(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨Z2942,Z7400,Z2942,Z2942⟩⟩,⟨⟨Z928,Z3883,Z928,Z928⟩,⟨Z1784,(R (R Z5418 u22 22) u87 87),Z1784,Z1784⟩,⟨(R u113 Z2518 113),Z6791,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3089,(R Z7523 u92 92),Z3089,Z3089⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u109 Z3145 109),Z7579,(R u65 Z27 65)⟩,⟨Z982,(R (R (R Z4332 u22 22) u32 32) u96 96),Z982,Z982⟩,⟨Z1863,(R (R (R Z5549 u32 32) u87 87) u96 96),Z1863,Z1863⟩,⟨(R u113 Z2555 113),(R Z6843 u92 92),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z194,(R (R Z3313 u96 96) u112 112),(R Z7737 u92 92),Z194⟩,⟨(R Z1169 u24 24),(R (R Z4825 u72 72) u87 87),(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z1995,(R (R Z5785 u32 32) u96 96),Z1995,Z1995⟩,⟨(R u113 Z2712 113),Z7005,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R u65 Z434 65),Z3557,Z7851,(R u65 Z434 65)⟩,⟨Z1362,(R (R Z5015 u32 32) u96 96),Z1362,Z1362⟩,⟨Z2178,Z6344,Z2178,Z2178⟩,⟨(R Z2837 u87 87),Z7206,(R Z2837 u87 87),(R Z2837 u87 87)⟩⟩,⟨⟨(R u16 Z685 16),Z3793,(R u16 Z685 16),(R u16 Z685 16)⟩,⟨Z1572,Z5204,Z1572,Z1572⟩,⟨(R u109 Z2324 109),Z6658,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z2984,Z7436,Z2984,Z2984⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3197,Z7601,(R u1 Z44 1)⟩,⟨Z1009,(R (R Z4588 u32 32) u96 96),Z1009,Z1009⟩,⟨Z1883,Z5650,Z1883,Z1883⟩,⟨(R u113 Z2613 113),Z6866,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z247,Z3341,(R Z7764 u92 92),Z247⟩,⟨Z1283,(R Z4868 u72 72),Z1283,Z1283⟩,⟨Z2043,Z5962,Z2043,Z2043⟩,⟨(R Z2758 u22 22),Z7069,(R Z2758 u22 22),(R Z2758 u22 22)⟩⟩,⟨⟨Z488,Z3599,Z488,Z488⟩,⟨(R Z1408 u92 92),(R (R (R Z5078 u32 32) u78 78) u96 96),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u43 Z2224 43),Z6438,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R Z2865 u24 24),(R Z7248 u92 92),(R Z2865 u24 24),(R Z2865 u24 24)⟩⟩,⟨⟨(R u16 Z779 16),Z3827,(R u16 Z779 16),(R u16 Z779 16)⟩,⟨(R (R Z1621 u93 93) u96 96),(R Z5319 u22 22),(R (R Z1621 u93 93) u96 96),(R (R Z1621 u93 93) u96 96)⟩,⟨(R u109 Z2361 109),Z6726,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R u43 Z3009 43),Z7454,(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z3236 u47 47),(R Z7688 u92 92),(R u65 Z115 65)⟩,⟨(R Z1063 u22 22),(R (R (R Z4757 u72 72) u78 78) u93 93),(R Z1063 u22 22),(R Z1063 u22 22)⟩,⟨(R u109 Z1931 109),(R (R (R Z5708 u32 32) u93 93) u96 96),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2649,(R Z6891 u92 92),Z2649,Z2649⟩⟩,⟨⟨(R (R Z299 u72 72) u78 78),Z3399,Z7784,(R (R Z299 u72 72) u78 78)⟩,⟨Z1314,(R Z4917 u78 78),Z1314,Z1314⟩,⟨(R u48 Z2060 48),(R Z6062 u92 92),(R u48 Z2060 48),(R u48 Z2060 48)⟩,⟨Z2778,Z7119,Z2778,Z2778⟩⟩,⟨⟨(R u107 Z542 107),Z3671,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R Z1436 u32 32),(R Z5115 u78 78),(R Z1436 u32 32),(R Z1436 u32 32)⟩,⟨(R u107 Z2241 107),(R Z6538 u92 92),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u88 Z2885 88),Z7280,(R u88 Z2885 88),(R u88 Z2885 88)⟩⟩,⟨⟨(R Z904 u22 22),Z3863,(R Z904 u22 22),(R Z904 u22 22)⟩,⟨Z1768,(R (R Z5379 u32 32) u96 96),Z1768,Z1768⟩,⟨(R u113 Z2506 113),Z6755,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3067,Z7480,Z3067,Z3067⟩⟩⟩,⟨⟨⟨Z163,Z3264,Z7707,Z163⟩,⟨(R u88 Z1134 88),(R (R Z4784 u22 22) u72 72),(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨Z1970,(R (R Z5759 u32 32) u96 96),Z1970,Z1970⟩,⟨Z2671,(R Z6982 u92 92),Z2671,Z2671⟩⟩,⟨⟨Z354,Z3500,Z7818,Z354⟩,⟨Z1338,(R Z4970 u87 87),Z1338,Z1338⟩,⟨(R (R Z2097 u72 72) u112 112),Z6198,(R (R Z2097 u72 72) u112 112),(R (R Z2097 u72 72) u112 112)⟩,⟨Z2806,Z7158,Z2806,Z2806⟩⟩,⟨⟨(R (R Z612 u80 80) u92 92),Z3722,(R (R Z612 u80 80) u92 92),(R (R Z612 u80 80) u92 92)⟩,⟨Z1519,(R (R (R Z5151 u32 32) u78 78) u96 96),Z1519,Z1519⟩,⟨(R u45 Z2299 45),Z6588,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z2950,Z7405,Z2950,Z2950⟩⟩,⟨⟨Z932,(R Z3983 u72 72),Z932,Z932⟩,⟨(R u107 Z1819 107),(R (R (R Z5433 u22 22) u32 32) u96 96),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u49 Z2523 49),Z6800,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3099,(R Z7530 u92 92),Z3099,Z3099⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40205 ok40205)
