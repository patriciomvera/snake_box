import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H3_R1_H1_R1_H3_R1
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
private def s36146 : Store4 := (node (node (node (node (node (node (lf 3589) (lf 8953285932850350) (lf 8174201649253396) (lf 3589)) (node (lf 16530959) (lf 207203) (lf 16530959) (lf 16530959)) (node (lf 48058007) (lf 6556271619103774) (lf 48058007) (lf 48058007)) (node (lf 15187877449) (lf 15346762271764) (lf 15187877449) (lf 15187877449))) (node (node (lf 9808654857) (lf 66973367) (lf 8598065532402724) (lf 9808654857)) (node (lf 5513169417) (lf 99880) (lf 5513169417) (lf 5513169417)) (node (lf 5696916990821685276) (lf 12392622745644) (lf 5696916990821685276) (lf 5696916990821685276)) (node (lf 126663) (lf 32804497456) (lf 126663) (lf 126663))) (node (node (lf 10615537167) (lf 199949) (lf 8317003675764778) (lf 10615537167)) (node (lf 16241060825228) (lf 8456088408053776) (lf 16241060825228) (lf 16241060825228)) (node (lf 17071677) (lf 16516866170932) (lf 17071677) (lf 17071677)) (node (lf 124651) (lf 11700577260552) (lf 124651) (lf 124651))) (node (node (lf 11416121877) (lf 219445) (lf 8600957656027216) (lf 11416121877)) (node (lf 7933291059) (lf 20508) (lf 7933291059) (lf 7933291059)) (node (lf 31329718921) (lf 54063182) (lf 31329718921) (lf 31329718921)) (node (lf 29153899) (lf 12250870472716) (lf 29153899) (lf 29153899)))) (node (node (node (lf 99975) (lf 29678129) (lf 6909076073117716) (lf 99975)) (node (lf 17054233) (lf 204143) (lf 17054233) (lf 17054233)) (node (lf 8471737907) (lf 25811255326) (lf 8471737907) (lf 8471737907)) (node (lf 32401365705) (lf 15348377084964) (lf 32401365705) (lf 32401365705))) (node (node (lf 13764334260868) (lf 17488499299514) (lf 15965226033190) (lf 13764334260868)) (node (lf 5372023466279846922) (lf 51213370) (lf 5372023466279846922) (lf 5372023466279846922)) (node (lf 17062723131) (lf 16515792429100) (lf 17062723131) (lf 17062723131)) (node (lf 63059) (lf 16243057802812) (lf 63059) (lf 63059))) (node (node (lf 6132957785691270) (lf 220441) (lf 15968178829360) (lf 6132957785691270)) (node (lf 6319525391) (lf 8458012553416720) (lf 6319525391) (lf 6319525391)) (node (lf 13578312261) (lf 34139077686) (lf 13578312261) (lf 13578312261)) (node (lf 30722597) (lf 8175711867140104) (lf 30722597) (lf 30722597))) (node (node (lf 12389946041476) (lf 205117) (lf 12389946041476) (lf 12389946041476)) (node (lf 32664020627) (lf 47212572) (lf 32664020627) (lf 32664020627)) (node (lf 105037) (lf 32244822128) (lf 105037) (lf 105037)) (node (lf 16805844557) (lf 8386818638116876) (lf 16805844557) (lf 16805844557)))) (node (node (node (lf 18106885) (lf 30729779) (lf 8596416264948772) (lf 18106885)) (node (lf 13566757381) (lf 199555) (lf 13566757381) (lf 13566757381)) (node (lf 33738290859) (lf 14042147085352) (lf 33738290859) (lf 33738290859)) (node (lf 15725791765) (lf 15349719791654) (lf 15725791765) (lf 15725791765))) (node (node (lf 72205) (lf 17557083503806) (lf 8176265649489958) (lf 72205)) (node (lf 8200149547) (lf 61507) (lf 8200149547) (lf 8200149547)) (node (lf 17062190623) (lf 27426068526) (lf 17062190623) (lf 17062190623)) (node (lf 128667) (lf 16248993536104) (lf 128667) (lf 128667))) (node (node (lf 10884489743) (lf 202021) (lf 16386939738160) (lf 10884489743)) (node (lf 32123999887) (lf 19359920144) (lf 32123999887) (lf 32123999887)) (node (lf 101959) (lf 26893914176) (lf 101959) (lf 101959)) (node (lf 27577927) (lf 5780426305054732) (lf 27577927) (lf 27577927))) (node (node (lf 48050839) (lf 218441) (lf 48050839) (lf 48050839)) (node (lf 15717386773) (lf 16518473613340) (lf 15717386773) (lf 15717386773)) (node (lf 31867642573) (lf 14527762571272) (lf 31867642573) (lf 31867642573)) (node (lf 16524545476812) (lf 8596275873204238) (lf 16524545476812) (lf 16524545476812)))) (node (node (node (lf 10235399) (lf 32947153589) (lf 16239836553252) (lf 10235399)) (node (lf 13838864935) (lf 42807320) (lf 13838864935) (lf 13838864935)) (node (lf 8202775085) (lf 17480549957672) (lf 8202775085) (lf 8202775085)) (node (lf 42567) (lf 15971283161130) (lf 42567) (lf 42567))) (node (node (lf 27560059533) (lf 199939) (lf 16790399770666) (lf 27560059533)) (node (lf 14645746213) (lf 37763088) (lf 14645746213) (lf 14645746213)) (node (lf 25684700831) (lf 13218330214452) (lf 25684700831) (lf 25684700831)) (node (lf 54885) (lf 6624438387743752) (lf 54885) (lf 54885))) (node (node (lf 14313150027912) (lf 208171) (lf 8176268602279996) (lf 14313150027912)) (node (lf 15179472425) (lf 27420301336) (lf 15179472425) (lf 15179472425)) (node (lf 14114132489) (lf 8458432386473032) (lf 14114132489) (lf 14114132489)) (node (lf 16270021161) (lf 8385169370662924) (lf 16270021161) (lf 16270021161))) (node (node (lf 79387) (lf 218453) (lf 79387) (lf 79387)) (node (lf 32932981413) (lf 66649116) (lf 32932981413) (lf 32932981413)) (node (lf 6020121941324106766) (lf 15349712975884) (lf 6020121941324106766) (lf 6020121941324106766)) (node (lf 34288819947) (lf 8316450161850382) (lf 34288819947) (lf 34288819947))))) (node (node (node (node (lf 9735) (lf 15195757137) (lf 7330051590738964) (lf 9735)) (node (lf 15277104901262) (lf 202089) (lf 15277104901262) (lf 15277104901262)) (node (lf 8668436843023510) (lf 8948808938970142) (lf 8668436843023510) (lf 8668436843023510)) (node (lf 10891858449) (lf 29969375252) (lf 10891858449) (lf 10891858449))) (node (node (lf 4758337233298133510) (lf 31779433) (lf 8601226628356132) (lf 4758337233298133510)) (node (lf 14103629321) (lf 12530341407790) (lf 14103629321) (lf 14103629321)) (node (lf 25416264365) (lf 12804939609132) (lf 25416264365) (lf 25416264365)) (node (lf 23374409) (lf 15971285258290) (lf 23374409) (lf 23374409))) (node (node (lf 27821153931) (lf 208141) (lf 8389846321647658) (lf 27821153931)) (node (lf 89647) (lf 11976548834320) (lf 89647) (lf 89647)) (node (lf 17070641) (lf 12806282834998) (lf 17070641) (lf 17070641)) (node (lf 124579) (lf 8315212405953544) (lf 124579) (lf 124579))) (node (node (lf 11422415381) (lf 214327) (lf 11422415381) (lf 11422415381)) (node (lf 15450533427) (lf 12392604915740) (lf 15450533427) (lf 15450533427)) (node (lf 8177644761352328) (lf 32267886676) (lf 8177644761352328) (lf 8177644761352328)) (node (lf 28087851) (lf 14312462639116) (lf 28087851) (lf 28087851)))) (node (node (node (lf 83603) (lf 15194169905) (lf 8386819711858708) (lf 83603)) (node (lf 18979) (lf 199029) (lf 18979) (lf 18979)) (node (lf 16524801579) (lf 26885001246) (lf 16524801579) (lf 16524801579)) (node (lf 16520780028104) (lf 15350793013284) (lf 16520780028104) (lf 16520780028104))) (node (node (lf 19667467) (lf 32823869) (lf 6697285060158502) (lf 19667467)) (node (lf 31587130027) (lf 51216448) (lf 31587130027) (lf 31587130027)) (node (lf 8740691487) (lf 6556823522405422) (lf 8740691487) (lf 8740691487)) (node (lf 113363) (lf 16792815707708) (lf 113363) (lf 113363))) (node (node (lf 7259959083474566) (lf 217373) (lf 16243326221360) (lf 7259959083474566)) (node (lf 14910510607) (lf 14038133151760) (lf 14910510607) (lf 14910510607)) (node (lf 5840189336935760900) (lf 25818595386) (lf 5840189336935760900) (lf 5840189336935760900)) (node (lf 61196997) (lf 7331424369671176) (lf 61196997) (lf 61196997))) (node (node (lf 14592727393412) (lf 207167) (lf 14592727393412) (lf 14592727393412)) (node (lf 8527424074368146) (lf 14043220831260) (lf 8527424074368146) (lf 8527424074368146)) (node (lf 14651005453) (lf 15344343197704) (lf 14651005453) (lf 14651005453)) (node (lf 16805829165) (lf 8316999649232908) (lf 16805829165) (lf 16805829165)))) (node (node (node (lf 51712645) (lf 65924851) (lf 6696735035905060) (lf 51712645)) (node (lf 5263726380768838660) (lf 213919) (lf 5263726380768838660) (lf 5263726380768838660)) (node (lf 25145726619) (lf 13768073439272) (lf 25145726619) (lf 25145726619)) (node (lf 6128982939130169364) (lf 16385209588774) (lf 6128982939130169364) (lf 6128982939130169364))) (node (node (lf 10342373893) (lf 33356401) (lf 8319477040074790) (lf 10342373893)) (node (lf 6051088909) (lf 99964) (lf 6051088909) (lf 6051088909)) (node (lf 5733016363414871070) (lf 28499814446) (lf 5733016363414871070) (lf 5733016363414871070)) (node (lf 24422941) (lf 16799286225004) (lf 24422941) (lf 24422941))) (node (node (lf 12853773) (lf 197927) (lf 8386823738390578) (lf 12853773)) (node (lf 32128196239) (lf 20433614872) (lf 32128196239) (lf 32128196239)) (node (lf 52792967) (lf 14594330372160) (lf 52792967) (lf 52792967)) (node (lf 62771943) (lf 7328538688497676) (lf 62771943) (lf 62771943))) (node (node (lf 48053911) (lf 210255) (lf 48053911) (lf 48053911)) (node (lf 49638067) (lf 16519547359260) (lf 49638067) (lf 49638067)) (node (lf 29715958413) (lf 15972884860936) (lf 29715958413) (lf 29715958413)) (node (lf 16317982808236) (lf 11701382566926) (lf 16317982808236) (lf 16317982808236)))) (node (node (node (lf 52236935) (lf 32946890932) (lf 6697284791723044) (lf 52236935)) (node (lf 5299825134215644166) (lf 27431573532) (lf 5299825134215644166) (lf 5299825134215644166)) (node (lf 16793237037) (lf 53516328) (lf 16793237037) (lf 16793237037)) (node (lf 6165082517612825622) (lf 16383600024618) (lf 6165082517612825622) (lf 6165082517612825622))) (node (node (lf 7189451020506244) (lf 205711) (lf 8175029235770410) (lf 7189451020506244)) (node (lf 25412589221) (lf 10877015178256) (lf 25412589221) (lf 25412589221)) (node (lf 34275686047) (lf 13768086032436) (lf 34275686047) (lf 34275686047)) (node (lf 58983) (lf 7328538151626760) (lf 58983) (lf 58983))) (node (node (lf 27955370120) (lf 216367) (lf 8177093236006972) (lf 27955370120)) (node (lf 6588486161) (lf 39907352) (lf 6588486161) (lf 6588486161)) (node (lf 5912387943877871624) (lf 52492360) (lf 5912387943877871624) (lf 5912387943877871624)) (node (lf 6489131342348980264) (lf 6626088192068620) (lf 6489131342348980264) (lf 6489131342348980264))) (node (node (lf 41760403) (lf 214359) (lf 41760403) (lf 41760403)) (node (lf 93751) (lf 32567324) (lf 93751) (lf 93751)) (node (lf 28105870991) (lf 15346492262414) (lf 28105870991) (lf 28105870991)) (node (lf 34288819919) (lf 8598062579612686) (lf 34288819919) (lf 34288819919))))) (node (node (node (node (lf 69253) (lf 15195755057) (lf 12939141603348) (lf 69253)) (node (lf 7824008685366414) (lf 200045) (lf 7824008685366414) (lf 7824008685366414)) (node (lf 50686617) (lf 24469072926) (lf 50686617) (lf 50686617)) (node (lf 11829656495362064) (lf 15972888006676) (lf 11829656495362064) (lf 11829656495362064))) (node (node (lf 20573393541) (lf 32831035) (lf 6696735304340518) (lf 20573393541)) (node (lf 14105727497) (lf 47269428) (lf 14105727497) (lf 14105727497)) (node (lf 25819444404) (lf 27425544236) (lf 25819444404) (lf 25819444404)) (node (lf 23368217) (lf 14526165583932) (lf 23368217) (lf 23368217))) (node (node (lf 23529857679) (lf 202005) (lf 13080607614000) (lf 23529857679)) (node (lf 14911036971) (lf 8456638163871760) (lf 14911036971) (lf 14911036971)) (node (lf 50691260) (lf 8950049110786102) (lf 50691260) (lf 50691260)) (node (lf 28627557) (lf 15961199501320) (lf 28627557) (lf 28627557))) (node (node (lf 4974933053048890372) (lf 210235) (lf 4974933053048890372) (lf 4974933053048890372)) (node (lf 5516420955041973266) (lf 45636636) (lf 5516420955041973266) (lf 5516420955041973266)) (node (lf 28089931) (lf 16521160089684) (lf 28089931) (lf 28089931)) (node (lf 65920747) (lf 7330600272815116) (lf 65920747) (lf 65920747)))) (node (node (node (lf 3412485) (lf 32409244369) (lf 8601224480872468) (lf 3412485)) (node (lf 84643) (lf 203659) (lf 84643) (lf 84643)) (node (lf 25685227187) (lf 41480222) (lf 25685227187) (lf 25685227187)) (node (lf 108115) (lf 16247770109988) (lf 108115) (lf 108115))) (node (node (lf 44898955) (lf 33349183) (lf 7331290957248550) (lf 44898955)) (node (lf 31590276779) (lf 53577292) (lf 31590276779) (lf 31590276779)) (node (lf 8471211551) (lf 8949360842271790) (lf 8471211551) (lf 8471211551)) (node (lf 114379) (lf 15972899016766) (lf 114379) (lf 114379))) (node (node (lf 4464141) (lf 213279) (lf 16244131530800) (lf 4464141)) (node (lf 14914706959) (lf 28491950096) (lf 14914706959) (lf 14914706959)) (node (lf 28641168005) (lf 27429214266) (lf 28641168005) (lf 28641168005)) (node (lf 62245541) (lf 8317823746088968) (lf 62245541) (lf 62245541))) (node (node (lf 6565383) (lf 198981) (lf 6565383) (lf 6565383)) (node (lf 8201201173) (lf 24460160028) (lf 8201201173) (lf 8201201173)) (node (lf 5984586549879670796) (lf 14522662278152) (lf 5984586549879670796) (lf 5984586549879670796)) (node (lf 6561611630827837484) (lf 5780426573490190) (lf 6561611630827837484) (lf 6561611630827837484)))) (node (node (node (lf 43330181) (lf 125557) (lf 8385584908751908) (lf 43330181)) (node (lf 30781295237) (lf 211867) (lf 30781295237) (lf 30781295237)) (node (lf 8809175004832922) (lf 24190674984) (lf 8809175004832922) (lf 8809175004832922)) (node (lf 32939281045) (lf 29975142442) (lf 32939281045) (lf 32939281045))) (node (node (lf 4830535840239196682) (lf 33350209) (lf 12254897004586) (lf 4830535840239196682)) (node (lf 14641550861) (lf 20438855696) (lf 14641550861) (lf 14641550861)) (node (lf 34276212411) (lf 45676590) (lf 34276212411) (lf 34276212411)) (node (lf 58042572) (lf 5990982246471688) (lf 58042572) (lf 58042572))) (node (node (lf 21242377) (lf 207143) (lf 8600953629495346) (lf 21242377)) (node (lf 16380782793870) (lf 23125317656) (lf 16380782793870) (lf 16380782793870)) (node (lf 102985) (lf 50395200) (lf 102985) (lf 102985)) (node (lf 62770887) (lf 5992632050796556) (lf 62770887) (lf 62770887))) (node (node (lf 9857674860046344) (lf 221519) (lf 9857674860046344) (lf 9857674860046344)) (node (lf 32930883237) (lf 16520084232220) (lf 32930883237) (lf 32930883237)) (node (lf 7754883078391948) (lf 15344344246284) (lf 7754883078391948) (lf 7754883078391948)) (node (lf 15195741743) (lf 13075775774734) (lf 15195741743) (lf 15195741743)))) (node (node (node (lf 43855495) (lf 126583) (lf 6697971986495524) (lf 43855495)) (node (lf 31052357287) (lf 42792988) (lf 31052357287) (lf 31052357287)) (node (lf 8740166173) (lf 62971944) (lf 8740166173) (lf 8740166173)) (node (lf 126681) (lf 28369254448) (lf 126681) (lf 126681))) (node (node (lf 73231) (lf 218023) (lf 7331291494119466) (lf 73231)) (node (lf 31859235499) (lf 21244165136) (lf 31859235499) (lf 31859235499)) (node (lf 34275679903) (lf 28501387316) (lf 34275679903) (lf 34275679903)) (node (lf 120549) (lf 6625950216243208) (lf 120549) (lf 120549))) (node (node (lf 40708755) (lf 208177) (lf 8389848737566780) (lf 40708755)) (node (lf 15179469329) (lf 13215362726940) (lf 15179469329) (lf 15179469329)) (node (lf 31325523593) (lf 28507678796) (lf 31325523593) (lf 31325523593)) (node (lf 32407669449) (lf 11701114131468) (lf 32407669449) (lf 32407669449))) (node (node (lf 49100427) (lf 212315) (lf 49100427) (lf 49100427)) (node (lf 10915272581735462) (lf 13215362732062) (lf 10915272581735462) (lf 10915272581735462)) (node (lf 7825252091006094) (lf 29967802382) (lf 7825252091006094) (lf 7825252091006094)) (node (lf 34288291535) (lf 11289871009812) (lf 34288291535) (lf 34288291535))))) (node (node (node (node (lf 99973) (lf 29678185) (lf 6626913899537428) (lf 99973)) (node (lf 8139281) (lf 209261) (lf 8139281) (lf 8139281)) (node (lf 47802520) (lf 25005945886) (lf 47802520) (lf 47802520)) (node (lf 28105874065) (lf 14522669618212) (lf 28105874065) (lf 28105874065))) (node (node (lf 10464723799172) (lf 66975467) (lf 12254360133670) (lf 10464723799172)) (node (lf 7931188747) (lf 47793718) (lf 7931188747) (lf 7931188747)) (node (lf 97855) (lf 32257400876) (lf 97855) (lf 97855)) (node (lf 56988313) (lf 15971287879740) (lf 56988313) (lf 56988313))) (node (node (lf 27824823947) (lf 213273) (lf 16791473513520) (lf 27824823947)) (node (lf 8468585999) (lf 25002275856) (lf 8468585999) (lf 8468585999)) (node (lf 104131) (lf 28501911606) (lf 104131) (lf 104131)) (node (lf 30726757) (lf 7330599735944200) (lf 30726757) (lf 30726757))) (node (node (lf 24333593221) (lf 219451) (lf 24333593221) (lf 24333593221)) (node (lf 25146254995) (lf 17478134029340) (lf 25146254995) (lf 25146254995)) (node (lf 53843595) (lf 34154282096) (lf 53843595) (lf 53843595)) (node (lf 61707947) (lf 6909074999375884) (lf 61707947) (lf 61707947)))) (node (node (node (lf 9705989) (lf 32408983760) (lf 6626091413294116) (lf 9705989)) (node (lf 84517) (lf 215971) (lf 84517) (lf 84517)) (node (lf 25416263339) (lf 14041878648872) (lf 25416263339) (lf 25416263339)) (node (lf 124627) (lf 14522670142502) (lf 124627) (lf 124627))) (node (node (lf 53288587) (lf 34291441343) (lf 8597928361883686) (lf 53288587)) (node (lf 8245948021818506) (lf 62998128) (lf 8245948021818506) (lf 8245948021818506)) (node (lf 17062196767) (lf 8949635720180782) (lf 17062196767) (lf 17062196767)) (node (lf 128723) (lf 16797532743742) (lf 128723) (lf 128723))) (node (node (lf 6581132809) (lf 220447) (lf 16795500060720) (lf 6581132809)) (node (lf 23533014671) (lf 37812240) (lf 23533014671) (lf 23533014671)) (node (lf 7473132551373956) (lf 48820282) (lf 7473132551373956) (lf 7473132551373956)) (node (lf 8601235784829092) (lf 8601222870259720) (lf 8601235784829092) (lf 8601235784829092))) (node (node (lf 14429703) (lf 206149) (lf 14429703) (lf 14429703)) (node (lf 15717393941) (lf 24995984412) (lf 15717393941) (lf 15717393941)) (node (lf 27567950477) (lf 12937537026056) (lf 27567950477) (lf 27567950477)) (node (lf 32408718029) (lf 6274107298039822) (lf 32408718029) (lf 32408718029)))) (node (node (node (lf 69127) (lf 16271059509) (lf 13078728564772) (lf 69127)) (node (lf 15692243223684) (lf 205185) (lf 15692243223684) (lf 15692243223684)) (node (lf 96829) (lf 17479744648232) (lf 96829) (lf 96829)) (node (lf 8599858840176788) (lf 14525355555882) (lf 8599858840176788) (lf 8599858840176788))) (node (node (lf 27552717451) (lf 31777345) (lf 14316489170986) (lf 27552717451)) (node (lf 8200149517) (lf 11976528377872) (lf 8200149517) (lf 8200149517)) (node (lf 25954180767) (lf 25011713076) (lf 25954180767) (lf 25954180767)) (node (lf 114383) (lf 8172413332232200) (lf 114383) (lf 114383))) (node (node (lf 28089589389) (lf 199979) (lf 8316593774820412) (lf 28089589389)) (node (lf 6589012497) (lf 25004373016) (lf 6589012497) (lf 6589012497)) (node (lf 14114132549) (lf 7262026287585352) (lf 14114132549) (lf 14114132549)) (node (lf 8671741968485542) (lf 6696319497816076) (lf 8671741968485542) (lf 8671741968485542))) (node (node (lf 29165431433) (lf 211285) (lf 29165431433) (lf 29165431433)) (node (lf 47532693) (lf 16521157978140) (lf 47532693) (lf 47532693)) (node (lf 8318658068973708) (lf 15346760174604) (lf 8318658068973708) (lf 8318658068973708)) (node (lf 6597710796861000750) (lf 6697969033705486) (lf 6597710796861000750) (lf 6597710796861000750)))) (node (node (node (lf 9808646661) (lf 33353271) (lf 8316453114640420) (lf 9808646661)) (node (lf 15828877395078) (lf 42810398) (lf 15828877395078) (lf 15828877395078)) (node (lf 16793233949) (lf 6345167264046124) (lf 16793233949) (lf 16793233949)) (node (lf 108183) (lf 29985120304) (lf 108183) (lf 108183))) (node (node (lf 10611335695) (lf 201993) (lf 8597928898754602) (lf 10611335695)) (node (lf 31855037069) (lf 13213483683856) (lf 31855037069) (lf 31855037069)) (node (lf 8950050333482142) (lf 47247412) (lf 8950050333482142) (lf 8950050333482142)) (node (lf 120551) (lf 6626087655197704) (lf 120551) (lf 120551))) (node (node (lf 7400970914441363) (lf 205107) (lf 8598481338927166) (lf 7400970914441363)) (node (lf 5480322201191733264) (lf 23365963804) (lf 5480322201191733264) (lf 5480322201191733264)) (node (lf 31325522569) (lf 34144844876) (lf 31325522569) (lf 31325522569)) (node (lf 31333140680) (lf 6907838048785420) (lf 31333140680) (lf 31333140680))) (node (node (lf 16005645) (lf 220075) (lf 16005645) (lf 16005645)) (node (lf 48064167) (lf 6345027946043422) (lf 48064167) (lf 48064167)) (node (lf 107089) (lf 15972886433806) (lf 107089) (lf 107089)) (node (lf 8953355324476590) (lf 8174064210298900) (lf 8953355324476590) (lf 8953355324476590)))))) (node (node (node (node (node (lf 5637) (lf 123505) (lf 8596414117465108) (lf 5637)) (node (lf 5155429569463331854) (lf 209251) (lf 5155429569463331854) (lf 5155429569463331854)) (node (lf 64843431) (lf 6767377853209630) (lf 64843431) (lf 64843431)) (node (lf 10892382737) (lf 14522665423892) (lf 10892382737) (lf 10892382737))) (node (node (lf 4757210232804084740) (lf 64868023) (lf 8599302482993188) (lf 4757210232804084740)) (node (lf 14103629349) (lf 45172268) (lf 14103629349) (lf 14103629349)) (node (lf 5696917197382768668) (lf 8949223134881836) (lf 5696917197382768668) (lf 5696917197382768668)) (node (lf 102039) (lf 32807643184) (lf 102039) (lf 102039))) (node (node (lf 4865508142411944966) (lf 203021) (lf 8177090820087850) (lf 4865508142411944966)) (node (lf 16243074880652) (lf 7259957187075088) (lf 16243074880652) (lf 16243074880652)) (node (lf 17071665) (lf 6768205708162102) (lf 17071665) (lf 17071665)) (node (lf 120515) (lf 6626362533106696) (lf 120515) (lf 120515))) (node (node (lf 11422413333) (lf 220469) (lf 8601235755161704) (lf 11422413333)) (node (lf 7932765715) (lf 32241635356) (lf 7932765715) (lf 7932765715)) (node (lf 8177645701663940) (lf 54065230) (lf 8177645701663940) (lf 8177645701663940)) (node (lf 28628555) (lf 12938067861516) (lf 28628555) (lf 28628555)))) (node (node (node (lf 75403) (lf 15195218481) (lf 7331288541329428) (lf 75403)) (node (lf 17054225) (lf 205711) (lf 17054225) (lf 17054225)) (node (lf 8471737899) (lf 13215377424414) (lf 8471737899) (lf 8471737899)) (node (lf 28105347729) (lf 14525085546532) (lf 28105347729) (lf 28105347729))) (node (node (lf 71179) (lf 32831085) (lf 16240104988710) (lf 71179)) (node (lf 5372024290913567754) (lf 50364451) (lf 5372024290913567754) (lf 5372024290913567754)) (node (lf 8740695599) (lf 7471479764576302) (lf 8740695599) (lf 8740695599)) (node (lf 42523) (lf 16247776401468) (lf 42523) (lf 42523))) (node (node (lf 7258857692533894) (lf 211229) (lf 16243057784880) (lf 7258857692533894)) (node (lf 14910510631) (lf 7262018771392528) (lf 14910510631) (lf 14910510631)) (node (lf 11428727301) (lf 16517133557814) (lf 11428727301) (lf 11428727301)) (node (lf 26511909) (lf 8316449356544008) (lf 26511909) (lf 26511909))) (node (node (lf 14588969297028) (lf 208189) (lf 14588969297028) (lf 14588969297028)) (node (lf 6556824359486610) (lf 24190674972) (lf 6556824359486610) (lf 6556824359486610)) (node (lf 14649955853) (lf 28364553770) (lf 14649955853) (lf 14649955853)) (node (lf 16806894157) (lf 8597924872222732) (lf 16806894157) (lf 16806894157)))) (node (node (node (lf 37032581) (lf 64875251) (lf 11704335356964) (lf 37032581)) (node (lf 5262036981152760836) (lf 201607) (lf 5262036981152760836) (lf 5262036981152760836)) (node (lf 25684698795) (lf 14179586563112) (lf 25684698795) (lf 25684698795)) (node (lf 6128983214411523140) (lf 15349988228134) (lf 6128983214411523140) (lf 6128983214411523140))) (node (node (lf 6047408653) (lf 17556546632894) (lf 8177090283216934) (lf 6047408653)) (node (lf 6588487181) (lf 99960) (lf 6588487181) (lf 6588487181)) (node (lf 5730834862954798110) (lf 27694505006) (lf 5730834862954798110) (lf 5730834862954798110)) (node (lf 8811378329097370) (lf 16386432490600) (lf 8811378329097370) (lf 8811378329097370))) (node (node (lf 4463113) (lf 204069) (lf 16799258171440) (lf 4463113)) (node (lf 25681546895) (lf 17474107535376) (lf 25681546895) (lf 25681546895)) (node (lf 20746823) (lf 27430787136) (lf 20746823) (lf 20746823)) (node (lf 27577895) (lf 5991532539160588) (lf 27577895) (lf 27577895))) (node (node (lf 41758355) (lf 211277) (lf 41758355) (lf 41758355)) (node (lf 10840916898629652) (lf 17480549957660) (lf 10840916898629652) (lf 10840916898629652)) (node (lf 29717011085) (lf 14311929716744) (lf 29717011085) (lf 29717011085)) (node (lf 16524545476780) (lf 6626088460504078) (lf 16524545476780) (lf 16524545476780)))) (node (node (node (lf 37556871) (lf 32943483573) (lf 16377276031012) (lf 37556871)) (node (lf 7394315783) (lf 51195928) (lf 7394315783) (lf 7394315783)) (node (lf 8202775069) (lf 14595394670632) (lf 8202775069) (lf 8202775069)) (node (lf 42519) (lf 15972893773866) (lf 42519) (lf 42519))) (node (node (lf 27560057477) (lf 201987) (lf 6626916852327466) (lf 27560057477)) (node (lf 14641547789) (lf 16512031143952) (lf 14641547789) (lf 14641547789)) (node (lf 34275686071) (lf 13218331263028) (lf 34275686071) (lf 34275686071)) (node (lf 58981) (lf 6694807132445704) (lf 58981) (lf 58981))) (node (node (lf 14313150027912) (lf 212269) (lf 8317006091683900) (lf 14313150027912)) (node (lf 8737021457) (lf 27688737816) (lf 8737021457) (lf 8737021457)) (node (lf 5912387943877872708) (lf 28506630216) (lf 5912387943877872708) (lf 5912387943877872708)) (node (lf 15194165801) (lf 8596275604768780) (lf 15194165801) (lf 15194165801))) (node (node (lf 8141339) (lf 221525) (lf 8141339) (lf 8141339)) (node (lf 32932981397) (lf 32243769372) (lf 32932981397) (lf 32932981397)) (node (lf 6020685853485732878) (lf 15972885909516) (lf 6020685853485732878) (lf 6020685853485732878)) (node (lf 32409245359) (lf 8386818906552334) (lf 32409245359) (lf 32409245359))))) (node (node (node (node (lf 9739) (lf 15195757105) (lf 8315214016566292) (lf 9739)) (node (lf 15281266963606) (lf 207209) (lf 15281266963606) (lf 15281266963606)) (node (lf 50687669) (lf 24200636446) (lf 50687669) (lf 50687669)) (node (lf 15187876369) (lf 14525081352212) (lf 15187876369) (lf 15187876369))) (node (node (lf 4758337233298133508) (lf 13237654830239832) (lf 11704603792422) (lf 4758337233298133508)) (node (lf 6587435529) (lf 45696558) (lf 6587435529) (lf 6587435529)) (node (lf 25953659565) (lf 25814925356) (lf 25953659565) (lf 25953659565)) (node (lf 31765077) (lf 15972895871026) (lf 31765077) (lf 31765077))) (node (node (lf 21378702983) (lf 197903) (lf 8600952555753514) (lf 21378702983)) (node (lf 6589011495) (lf 8948807059921936) (lf 6589011495) (lf 6589011495)) (node (lf 17070641) (lf 8949636793922614) (lf 17070641) (lf 17070641)) (node (lf 100003) (lf 12937530990600) (lf 100003) (lf 100003))) (node (node (lf 4973805503337735172) (lf 217399) (lf 4973805503337735172) (lf 4973805503337735172)) (node (lf 5514450355327091730) (lf 45111324) (lf 5514450355327091730) (lf 5514450355327091730)) (node (lf 8177645701663880) (lf 55636052) (lf 8177645701663880) (lf 8177645701663880)) (node (lf 62773995) (lf 15961736372236) (lf 62773995) (lf 62773995)))) (node (node (node (lf 99987) (lf 29663793) (lf 8597925945964564) (lf 99987)) (node (lf 20003) (lf 202101) (lf 20003) (lf 20003)) (node (lf 8471209515) (lf 27421874206) (lf 8471209515) (lf 8471209515)) (node (lf 14390073069712) (lf 15352403632164) (lf 14390073069712) (lf 14390073069712))) (node (node (lf 11279883) (lf 16807942717) (lf 8175028698899494) (lf 11279883)) (node (lf 25144153739) (lf 25802344000) (lf 25144153739) (lf 25144153739)) (node (lf 17062723119) (lf 6767929756511278) (lf 17062723119) (lf 17062723119)) (node (lf 113355) (lf 16795921606716) (lf 113355) (lf 113355))) (node (node (lf 7259959083209862) (lf 218397) (lf 16380765699120) (lf 7259959083209862)) (node (lf 8468057615) (lf 8950868644239376) (lf 8468057615) (lf 8468057615)) (node (lf 28642218693) (lf 13219136569402) (lf 28642218693) (lf 28642218693)) (node (lf 61196965) (lf 8598061774306312) (lf 61196965) (lf 61196965))) (node (node (lf 14592728181380) (lf 208191) (lf 14592728181380) (lf 14592728181380)) (node (lf 8527424342803602) (lf 14180660309020) (lf 8527424342803602) (lf 8527424342803602)) (node (lf 14649952781) (lf 14521856968712) (lf 14649952781) (lf 14649952781)) (node (lf 6561611630829422636) (lf 8319473550413836) (lf 6561611630829422636) (lf 6561611630829422636)))) (node (node (node (lf 39131781) (lf 64874163) (lf 7330053738222628) (lf 39131781)) (node (lf 5263726381305709572) (lf 215421) (lf 5263726381305709572) (lf 5263726381305709572)) (node (lf 33737762475) (lf 14592710305832) (lf 33737762475) (lf 33737762475)) (node (lf 32940337813) (lf 16797526452262) (lf 32940337813) (lf 32940337813))) (node (node (lf 10346576397) (lf 33356353) (lf 8389845784776742) (lf 10346576397)) (node (lf 14641550885) (lf 66668158) (lf 14641550885) (lf 14641550885)) (node (lf 25954186935) (lf 14591915501614) (lf 25954186935) (lf 25954186935)) (node (lf 24418845) (lf 16799554660462) (lf 24418845) (lf 24418845))) (node (node (lf 21242381) (lf 200999) (lf 8597929972496434) (lf 21242381)) (node (lf 13080233331854) (lf 21246262296) (lf 13080233331854) (lf 13080233331854)) (node (lf 60661447) (lf 14594331420736) (lf 60661447) (lf 60661447)) (node (lf 64869095) (lf 8313701114325004) (lf 64869095) (lf 64869095))) (node (node (lf 48049799) (lf 213327) (lf 48049799) (lf 48049799)) (node (lf 47539877) (lf 26875039772) (lf 47539877) (lf 47539877)) (node (lf 31863442061) (lf 16247762769928) (lf 31863442061) (lf 31863442061)) (node (lf 16524543891628) (lf 6626363338413070) (lf 16524543891628) (lf 16524543891628)))) (node (node (node (lf 39657095) (lf 16868812368052) (lf 8175028430464036) (lf 39657095)) (node (lf 5299825683971458054) (lf 28505319452) (lf 5299825683971458054) (lf 5299825683971458054)) (node (lf 16793237021) (lf 16520084232232) (lf 16793237021) (lf 16793237021)) (node (lf 111315) (lf 16385210637354) (lf 111315) (lf 111315))) (node (node (lf 14041896524426) (lf 206083) (lf 8315766725174314) (lf 14041896524426)) (node (lf 23264578189) (lf 6062589015505936) (lf 23264578189) (lf 23264578189)) (node (lf 25683648159) (lf 7473129837336628) (lf 25683648159) (lf 25683648159)) (node (lf 58987) (lf 5851894024521736) (lf 58987) (lf 58987))) (node (node (lf 75283) (lf 198961) (lf 8317830725410876) (lf 75283)) (node (lf 15179471401) (lf 39909400) (lf 15179471401) (lf 15179471401)) (node (lf 31325523653) (lf 34143796296) (lf 31325523653) (lf 31325523653)) (node (lf 6489413298765205544) (lf 8174200575511564) (lf 6489413298765205544) (lf 6489413298765205544))) (node (node (lf 41760395) (lf 217431) (lf 41760395) (lf 41760395)) (node (lf 8470160935) (lf 11978407432222) (lf 8470160935) (lf 8470160935)) (node (lf 32132931215) (lf 15346760698894) (lf 32132931215) (lf 32132931215)) (node (lf 34288819887) (lf 8390117441460238) (lf 34288819887) (lf 34288819887))))) (node (node (node (node (lf 71301) (lf 29679185) (lf 14313536380948) (lf 71301)) (node (lf 8141337) (lf 203117) (lf 8141337) (lf 8141337)) (node (lf 25817606296) (lf 12528183700510) (lf 25817606296) (lf 25817606296)) (node (lf 11829656494837776) (lf 16247765915668) (lf 11829656494837776) (lf 11829656494837776))) (node (node (lf 27015844485) (lf 33355323) (lf 7330054006658086) (lf 27015844485)) (node (lf 10421726476781576) (lf 51210292) (lf 10421726476781576) (lf 10421726476781576)) (node (lf 25819444396) (lf 8458291189422124) (lf 25819444396) (lf 25819444396)) (node (lf 31765017) (lf 15350799304764) (lf 31765017) (lf 31765017))) (node (node (lf 27824824975) (lf 205077) (lf 14317562913840) (lf 27824824975)) (node (lf 8468586023) (lf 12388864649232) (lf 8468586023) (lf 8468586023)) (node (lf 35395) (lf 26891292726) (lf 35395) (lf 35395)) (node (lf 30724709) (lf 16236078456840) (lf 30724709) (lf 30724709))) (node (node (lf 4974933053049678340) (lf 212283) (lf 4974933053049678340) (lf 4974933053049678340)) (node (lf 5516420955310408722) (lf 16516057685020) (lf 5516420955310408722) (lf 5516420955310408722)) (node (lf 20747787) (lf 16521161138260) (lf 20747787) (lf 20747787)) (node (lf 62772939) (lf 8175025209238540) (lf 62772939) (lf 62772939)))) (node (node (node (lf 9703941) (lf 32408720081) (lf 5992772710976548) (lf 9703941)) (node (lf 85667) (lf 211321) (lf 85667) (lf 85667)) (node (lf 25685227179) (lf 41482270) (lf 25685227179) (lf 25685227179)) (node (lf 43603) (lf 16383598451748) (lf 43603) (lf 43603))) (node (node (lf 53287563) (lf 6885977045520137278) (lf 8175715893671974) (lf 53287563)) (node (lf 6556273527833738) (lf 54101582) (lf 6556273527833738) (lf 6556273527833738)) (node (lf 17062196791) (lf 6768204634420270) (lf 17062196791) (lf 17062196791)) (node (lf 128735) (lf 16247776925758) (lf 128735) (lf 128735))) (node (node (lf 6581132813) (lf 215327) (lf 15970863194160) (lf 6581132813)) (node (lf 5444222897855681550) (lf 14587887921168) (lf 5444222897855681550) (lf 5444222897855681550)) (node (lf 30791801541) (lf 27697650746) (lf 30791801541) (lf 30791801541)) (node (lf 64342725) (lf 8388192490790920) (lf 64342725) (lf 64342725))) (node (node (lf 14430743) (lf 200005) (lf 14430743) (lf 14430743)) (node (lf 15719492147) (lf 14593515615260) (lf 15719492147) (lf 15719492147)) (node (lf 31864494795) (lf 15347295998984) (lf 31864494795) (lf 31864494795)) (node (lf 32408721101) (lf 8595176361568270) (lf 32408721101) (lf 32408721101)))) (node (node (node (lf 51718789) (lf 15733664309) (lf 8596691142857764) (lf 51718789)) (node (lf 12392634598532) (lf 213375) (lf 12392634598532) (lf 12392634598532)) (node (lf 8809175004828826) (lf 47737896) (lf 8809175004828826) (lf 8809175004828826)) (node (lf 8600134121530564) (lf 14523744937002) (lf 8600134121530564) (lf 8600134121530564))) (node (node (lf 4830535840238408708) (lf 32830065) (lf 12942094393386) (lf 4830535840238408708)) (node (lf 8200149541) (lf 8454714018508816) (lf 8200149541) (lf 8200149541)) (node (lf 25954184879) (lf 34136980526) (lf 25954184879) (lf 25954184879)) (node (lf 48719) (lf 9638992943112) (lf 48719) (lf 48719))) (node (node (lf 10884489737) (lf 208167) (lf 8601228507404338) (lf 10884489737)) (node (lf 16380782791822) (lf 23393754136) (lf 16380782791822) (lf 16380782791822)) (node (lf 14112034373) (lf 34141699136) (lf 14112034373) (lf 14112034373)) (node (lf 62770855) (lf 11288797267980) (lf 62770855) (lf 62770855))) (node (node (lf 40185493) (lf 201041) (lf 40185493) (lf 40185493)) (node (lf 49638053) (lf 54041628) (lf 49638053) (lf 49638053)) (node (lf 8317833031813260) (lf 14521858017292) (lf 8317833031813260) (lf 8317833031813260)) (node (lf 17074804303) (lf 14312731074574) (lf 17074804303) (lf 17074804303)))) (node (node (node (lf 52252295) (lf 33354359) (lf 6909078220601380) (lf 52252295)) (node (lf 31050256007) (lf 51181596) (lf 31050256007) (lf 31050256007)) (node (lf 16794286621) (lf 61480) (lf 16794286621) (lf 16794286621)) (node (lf 111255) (lf 29979867184) (lf 111255) (lf 111255))) (node (node (lf 10607664651) (lf 220075) (lf 8175716430542890) (lf 10607664651)) (node (lf 31855040141) (lf 8455126335372304) (lf 31855040141) (lf 31855040141)) (node (lf 6768549873409182) (lf 8458842018981940) (lf 6768549873409182) (lf 6768549873409182)) (node (lf 124645) (lf 7329637663262728) (lf 124645) (lf 124645))) (node (node (lf 47000211) (lf 197939) (lf 8600954971672636) (lf 47000211)) (node (lf 5478632320136138768) (lf 41434140) (lf 5478632320136138768) (lf 5478632320136138768)) (node (lf 31327621829) (lf 32265789516) (lf 31327621829) (lf 31327621829)) (node (lf 16524007557320) (lf 6274519346467852) (lf 16524007557320) (lf 16524007557320))) (node (node (lf 12803069781130) (lf 215387) (lf 12803069781130) (lf 12803069781130)) (node (lf 10915272581735446) (lf 14177439076382) (lf 10915272581735446) (lf 10915272581735446)) (node (lf 8389164252632206) (lf 14525079779342) (lf 8389164252632206) (lf 8389164252632206)) (node (lf 34288291503) (lf 6274108103346196) (lf 34288291503) (lf 34288291503))))) (node (node (node (node (lf 71303) (lf 15195230801) (lf 6697282644239380) (lf 71303)) (node (lf 17055257) (lf 197999) (lf 17055257) (lf 17055257)) (node (lf 50424984) (lf 12803061609502) (lf 50424984) (lf 50424984)) (node (lf 32401366729) (lf 15347303339044) (lf 32401366729) (lf 32401366729))) (node (node (lf 13763258682500) (lf 66975419) (lf 12941557522470) (lf 13763258682500)) (node (lf 14376787499) (lf 47744566) (lf 14376787499) (lf 14376787499)) (node (lf 8740697655) (lf 45150252) (lf 8740697655) (lf 8740697655)) (node (lf 29180924056) (lf 15972898492476) (lf 29180924056) (lf 29180924056))) (node (node (lf 23529856647) (lf 214297) (lf 13081949796400) (lf 23529856647)) (node (lf 14914708015) (lf 25807585296) (lf 14914708015) (lf 14914708015)) (node (lf 100933) (lf 32260022326) (lf 100933) (lf 100933)) (node (lf 28625477) (lf 6697968228399112) (lf 28625477) (lf 28625477))) (node (node (lf 28628560517) (lf 220475) (lf 28628560517) (lf 28628560517)) (node (lf 32664021683) (lf 12805997094940) (lf 32664021683) (lf 32664021683)) (node (lf 61710027) (lf 63608) (lf 61710027) (lf 61710027)) (node (lf 8812479994762410) (lf 7331287467587596) (lf 8812479994762410) (lf 8812479994762410)))) (node (node (node (lf 18094597) (lf 32408981712) (lf 6696460157996068) (lf 18094597)) (node (lf 7125357093) (lf 217465) (lf 7125357093) (lf 7125357093)) (node (lf 25416263323) (lf 14591636559912) (lf 25416263323) (lf 25416263323)) (node (lf 108179) (lf 15347303863334) (lf 108179) (lf 108179))) (node (node (lf 44906123) (lf 34290392767) (lf 8175853332626470) (lf 44906123)) (node (lf 8245948290253962) (lf 63014512) (lf 8245948290253962) (lf 8245948290253962)) (node (lf 8470158879) (lf 25815449646) (lf 8470158879) (lf 8470158879)) (node (lf 108187) (lf 16247778498628) (lf 108187) (lf 108187))) (node (node (lf 10876100105) (lf 206113) (lf 16248963387440) (lf 10876100105)) (node (lf 32123999911) (lf 34129116176) (lf 32123999911) (lf 32123999911)) (node (lf 8036082504795268) (lf 48822330) (lf 8036082504795268) (lf 8036082504795268)) (node (lf 118375) (lf 9776968768524) (lf 118375) (lf 118375))) (node (node (lf 40185491) (lf 209221) (lf 40185491) (lf 40185491)) (node (lf 8201194005) (lf 24997032988) (lf 8201194005) (lf 8201194005)) (node (lf 31863445133) (lf 15349711927304) (lf 31863445133) (lf 31863445133)) (node (lf 32408717997) (lf 6625951021549582) (lf 32408717997) (lf 32408717997)))) (node (node (node (lf 3936775) (lf 16807930421) (lf 13491046998052) (lf 3936775)) (node (lf 8034429470852228) (lf 42803216) (lf 8034429470852228) (lf 8034429470852228)) (node (lf 8740173365) (lf 14182002491432) (lf 8740173365) (lf 8740173365)) (node (lf 8600133718083732) (lf 15349989276714) (lf 8600133718083732) (lf 8600133718083732))) (node (node (lf 27560057483) (lf 26405223067712) (lf 15965762904106) (lf 27560057483)) (node (lf 14645748269) (lf 13213483677712) (lf 14645748269) (lf 14645748269)) (node (lf 34276212399) (lf 12806013350964) (lf 34276212399) (lf 34276212399)) (node (lf 130783) (lf 8313150821636104) (lf 130783) (lf 130783))) (node (node (lf 28089589385) (lf 203051) (lf 8386962519522364) (lf 28089589385)) (node (lf 15179472429) (lf 25809682456) (lf 15179472429) (lf 15179472429)) (node (lf 10890807817) (lf 27432884296) (lf 10890807817) (lf 10890807817)) (node (lf 119401) (lf 7329638200133644) (lf 119401) (lf 119401))) (node (node (lf 56963733) (lf 212309) (lf 56963733) (lf 56963733)) (node (lf 64318117) (lf 62971932) (lf 64318117) (lf 64318117)) (node (lf 106063) (lf 14522663326732) (lf 106063) (lf 106063)) (node (lf 6597218146260130862) (lf 6909075267811342) (lf 6597218146260130862) (lf 6597218146260130862)))) (node (node (node (lf 5509489161) (lf 66973427) (lf 8386821859342372) (lf 5509489161)) (node (lf 15829951136902) (lf 51199006) (lf 15829951136902) (lf 15829951136902)) (node (lf 16793229853) (lf 23398997036) (lf 16793229853) (lf 16793229853)) (node (lf 114375) (lf 31197024304) (lf 114375) (lf 114375))) (node (node (lf 10615529999) (lf 206089) (lf 8175853869497386) (lf 10615529999)) (node (lf 31859235469) (lf 37769232) (lf 31859235469) (lf 31859235469)) (node (lf 8949980942916766) (lf 47249460) (lf 8949980942916766) (lf 8949980942916766)) (node (lf 124647) (lf 7329775102217224) (lf 124647) (lf 124647))) (node (node (lf 76309) (lf 211253) (lf 8600955240108094) (lf 76309)) (node (lf 5480322201191731216) (lf 24172843036) (lf 5480322201191731216) (lf 5480322201191731216)) (node (lf 31329723081) (lf 27412983884) (lf 31329723081) (lf 31329723081)) (node (lf 32273452232) (lf 8174475453420556) (lf 32273452232) (lf 32273452232))) (node (node (lf 8194894349) (lf 197987) (lf 8194894349) (lf 8194894349)) (node (lf 48064151) (lf 23126890526) (lf 48064151) (lf 48064151)) (node (lf 10892384841) (lf 16247764342798) (lf 10892384841) (lf 10892384841)) (node (lf 8460704723606702) (lf 8314801699702804) (lf 8460704723606702) (lf 8460704723606702)))))) (node (node (node (node (node (lf 9733) (lf 15195757161) (lf 11702187873300) (lf 9733)) (node (lf 25677346447) (lf 199017) (lf 25677346447) (lf 25677346447)) (node (lf 25683650215) (lf 23395327006) (lf 25683650215) (lf 25683650215)) (node (lf 15187877393) (lf 19886006292) (lf 15187877393) (lf 15187877393))) (node (node (lf 4758337232222555140) (lf 17487962426550) (lf 8319476771639332) (lf 4758337232222555140)) (node (lf 6587436553) (lf 51206188) (lf 6587436553) (lf 6587436553)) (node (lf 25953662645) (lf 24472742956) (lf 25953662645) (lf 25953662645)) (node (lf 126615) (lf 15349722937394) (lf 126615) (lf 126615))) (node (node (lf 21378702987) (lf 204045) (lf 8599303288299562) (lf 21378702987)) (node (lf 8316454338906252) (lf 23391656976) (lf 8316454338906252) (lf 8316454338906252)) (node (lf 17071665) (lf 25012237366) (lf 17071665) (lf 17071665)) (node (lf 120483) (lf 6696731277808648) (lf 120483) (lf 120483))) (node (node (lf 7121152517) (lf 210231) (lf 8601373194116200) (lf 7121152517)) (node (lf 15450532403) (lf 32526364) (lf 15450532403) (lf 15450532403)) (node (lf 7614145052117128) (lf 34145369166) (lf 7614145052117128) (lf 7614145052117128)) (node (lf 28628523) (lf 13075507339276) (lf 28628523) (lf 28628523)))) (node (node (node (lf 83595) (lf 29676113) (lf 8175713477752852) (lf 83595)) (node (lf 17052177) (lf 209263) (lf 17052177) (lf 17052177)) (node (lf 8202774059) (lf 13215378472990) (lf 8202774059) (lf 8202774059)) (node (lf 32401365649) (lf 15349719267364) (lf 32401365649) (lf 32401365649))) (node (node (lf 3938827) (lf 32828013) (lf 16789862899750) (lf 3938827)) (node (lf 25144679083) (lf 50415168) (lf 25144679083) (lf 25144679083)) (node (lf 8740695583) (lf 24204830766) (lf 8740695583) (lf 8740695583)) (node (lf 6237280849675981850) (lf 16383604743228) (lf 6237280849675981850) (lf 6237280849675981850))) (node (node (lf 7259957204161670) (lf 212253) (lf 16380497262640) (lf 7259957204161670)) (node (lf 8468059663) (lf 27418204176) (lf 8468059663) (lf 8468059663)) (node (lf 5840188786643076100) (lf 16517134606390) (lf 5840188786643076100) (lf 5840188786643076100)) (node (lf 62247653) (lf 8386818101245960) (lf 62247653) (lf 62247653))) (node (node (lf 14592728181394) (lf 197951) (lf 14592728181394) (lf 14592728181394)) (node (lf 8527424343074466) (lf 17478939338780) (lf 8527424343074466) (lf 8527424343074466)) (node (lf 14651005509) (lf 15343269451784) (lf 14651005509) (lf 14651005509)) (node (lf 16806894125) (lf 8316587332369420) (lf 16806894125) (lf 16806894125)))) (node (node (node (lf 39129733) (lf 65923827) (lf 6274522567693348) (lf 39129733)) (node (lf 5263726381306497570) (lf 211325) (lf 5263726381306497570) (lf 5263726381306497570)) (node (lf 25684694683) (lf 45636648) (lf 25684694683) (lf 25684694683)) (node (lf 6128138514200037396) (lf 15972892725286) (lf 6128138514200037396) (lf 6128138514200037396))) (node (node (lf 10342375949) (lf 8989227831901374) (lf 8388196517322790) (lf 10342375949)) (node (lf 14642600491) (lf 83580) (lf 14642600491) (lf 14642600491)) (node (lf 5733016363415923758) (lf 8458428896812078) (lf 5733016363415923758) (lf 5733016363415923758)) (node (lf 24422989) (lf 16798746208360) (lf 24422989) (lf 24422989))) (node (node (lf 6581131785) (lf 207141) (lf 6697973865543730) (lf 6581131785)) (node (lf 32128196263) (lf 20411594776) (lf 32128196263) (lf 32128196263)) (node (lf 54366919) (lf 27699223616) (lf 54366919) (lf 54366919)) (node (lf 31252071) (lf 10189285632012) (lf 31252071) (lf 31252071))) (node (node (lf 48049811) (lf 212301) (lf 48049811) (lf 48049811)) (node (lf 10844766129644564) (lf 14045636759580) (lf 10844766129644564) (lf 10844766129644564)) (node (lf 31864494733) (lf 15352396292104) (lf 31864494733) (lf 31864494733)) (node (lf 8460567284127916) (lf 8314938333350926) (lf 8460567284127916) (lf 8460567284127916)))) (node (node (node (lf 39654023) (lf 32946899156) (lf 16789594464292) (lf 39654023)) (node (lf 5298136284355380230) (lf 20433634840) (lf 5298136284355380230) (lf 5298136284355380230)) (node (lf 16793237045) (lf 52465704) (lf 16793237045) (lf 16793237045)) (node (lf 36375) (lf 16246161070122) (lf 36375) (lf 36375))) (node (node (lf 11839114384516) (lf 203659) (lf 6697285597029418) (lf 11839114384516)) (node (lf 14645746189) (lf 19359873040) (lf 14645746189) (lf 14645746189)) (node (lf 25684696735) (lf 26890768436) (lf 25684696735) (lf 25684696735)) (node (lf 51779) (lf 7328125834763272) (lf 51779) (lf 51779))) (node (node (lf 27955371148) (lf 213295) (lf 8387374836385852) (lf 27955371148)) (node (lf 15179472401) (lf 28494047256) (lf 15179472401) (lf 15179472401)) (node (lf 5911824443228325896) (lf 32264740936) (lf 5911824443228325896) (lf 5911824443228325896)) (node (lf 16267907625) (lf 5992769489751052) (lf 16267907625) (lf 16267907625))) (node (node (lf 15481371) (lf 210263) (lf 15481371) (lf 15481371)) (node (lf 32930876053) (lf 32244817948) (lf 32930876053) (lf 32930876053)) (node (lf 6020685853485730830) (lf 16247763818508) (lf 6020685853485730830) (lf 6020685853485730830)) (node (lf 34288819943) (lf 8597925140658190) (lf 34288819943) (lf 34288819943))))) (node (node (node (node (lf 34315) (lf 29679209) (lf 8596688995374100) (lf 34315)) (node (lf 15281266963598) (lf 209257) (lf 15281266963598) (lf 15281266963598)) (node (lf 48065177) (lf 6556821374921758) (lf 48065177) (lf 48065177)) (node (lf 15187874321) (lf 15349715073044) (lf 15187874321) (lf 15187874321))) (node (node (lf 20573393543) (lf 128635) (lf 6274522836128806) (lf 20573393543)) (node (lf 14105727525) (lf 51207214) (lf 14105727525) (lf 14105727525)) (node (lf 13219555535020) (lf 7191378906877996) (lf 13219555535020) (lf 13219555535020)) (node (lf 23374361) (lf 16797529598002) (lf 23374361) (lf 23374361))) (node (node (lf 23526186631) (lf 203023) (lf 8601227433662506) (lf 23526186631)) (node (lf 8468586027) (lf 6767788291024912) (lf 8468586027) (lf 8468586027)) (node (lf 33329) (lf 25817546806) (lf 33329) (lf 33329)) (node (lf 8530729332999330) (lf 13074970468360) (lf 8530729332999330) (lf 8530729332999330))) (node (node (lf 4974931403244577796) (lf 219447) (lf 4974931403244577796) (lf 4974931403244577796)) (node (lf 5516420955310679586) (lf 12530312829980) (lf 5516420955310679586) (lf 5516420955310679586)) (node (lf 8177645701662856) (lf 55638100) (lf 8177645701662856) (lf 8177645701662856)) (node (lf 65919723) (lf 16236615327756) (lf 65919723) (lf 65919723)))) (node (node (node (lf 6836920372497540) (lf 32409246441) (lf 8598063384919060) (lf 6836920372497540)) (node (lf 22051) (lf 205173) (lf 22051) (lf 22051)) (node (lf 5660817894048293914) (lf 28495620126) (lf 5660817894048293914) (lf 5660817894048293914)) (node (lf 16520780028048) (lf 15971281588260) (lf 16520780028048) (lf 16520780028048))) (node (node (lf 37558923) (lf 6849877879488034876) (lf 6697972254930982) (lf 37558923)) (node (lf 31590275755) (lf 17480969944128) (lf 31590275755) (lf 31590275755)) (node (lf 17062723103) (lf 24473267246) (lf 17062723103) (lf 17062723103)) (node (lf 128733) (lf 16792815713852) (lf 128733) (lf 128733))) (node (node (lf 74257) (lf 220445) (lf 16793084132400) (lf 74257)) (node (lf 14914706983) (lf 27686640656) (lf 14914706983) (lf 14914706983)) (node (lf 30789702341) (lf 8950049647657018) (lf 30789702341) (lf 30789702341)) (node (lf 64346853) (lf 7331836686534664) (lf 64346853) (lf 64346853))) (node (node (lf 77335) (lf 209815) (lf 77335) (lf 77335)) (node (lf 92725) (lf 47737884) (lf 92725) (lf 92725)) (node (lf 5984022775292528652) (lf 15346490689544) (lf 5984022775292528652) (lf 5984022775292528652)) (node (lf 6561189211801688108) (lf 8600948529221644) (lf 6561189211801688108) (lf 6561189211801688108)))) (node (node (node (lf 43326085) (lf 65922739) (lf 8174478674646052) (lf 43326085)) (node (lf 24338844293) (lf 219517) (lf 24338844293) (lf 24338844293)) (node (lf 6697975103968410) (lf 47212584) (lf 6697975103968410) (lf 6697975103968410)) (node (lf 29718055573) (lf 22838796330) (lf 29718055573) (lf 29718055573))) (node (node (lf 4829408839209325572) (lf 33354353) (lf 8600952018882598) (lf 4829408839209325572)) (node (lf 8199099917) (lf 66684542) (lf 8199099917) (lf 8199099917)) (node (lf 25954186927) (lf 32257925166) (lf 25954186927) (lf 25954186927)) (node (lf 32815645) (lf 5005819820644360) (lf 32815645) (lf 32815645))) (node (node (lf 10884489741) (lf 202023) (lf 8177091893829682) (lf 10884489741)) (node (lf 16380782793894) (lf 12389920559128) (lf 16380782793894) (lf 16380782793894)) (node (lf 54365831) (lf 32262643776) (lf 54365831) (lf 54365831)) (node (lf 61198023) (lf 8595176093132812) (lf 61198023) (lf 61198023))) (node (node (lf 78361) (lf 215375) (lf 78361) (lf 78361)) (node (lf 47539861) (lf 14595931543580) (lf 47539861) (lf 47539861)) (node (lf 31867640461) (lf 16797518587912) (lf 31867640461) (lf 31867640461)) (node (lf 122479) (lf 8174475721856014) (lf 122479) (lf 122479)))) (node (node (node (lf 43851399) (lf 16868812368052) (lf 8315765919867940) (lf 43851399)) (node (lf 5299825684776764422) (lf 83484) (lf 5299825684776764422) (lf 5299825684776764422)) (node (lf 8740170269) (lf 54041640) (lf 8740170269) (lf 8740170269)) (node (lf 114393) (lf 16795916888106) (lf 114393) (lf 114393))) (node (node (lf 14041895736452) (lf 207763) (lf 6697972791801898) (lf 14041895736452)) (node (lf 31855040165) (lf 6344063994313744) (lf 31855040165) (lf 31855040165)) (node (lf 34275684015) (lf 27427641396) (lf 34275684015) (lf 34275684015)) (node (lf 6381115388755739682) (lf 5992631513925640) (lf 6381115388755739682) (lf 6381115388755739682))) (node (node (lf 13380115) (lf 201009) (lf 8388199470112828) (lf 13380115)) (node (lf 15179471377) (lf 34131213336) (lf 15179471377) (lf 15179471377)) (node (lf 31327621831) (lf 27702369356) (lf 31327621831) (lf 31327621831)) (node (lf 6489413298764681256) (lf 8314938064915468) (lf 6489413298764681256) (lf 6489413298764681256))) (node (node (lf 49102491) (lf 218455) (lf 49102491) (lf 49102491)) (node (lf 15988452903) (lf 12390725865502) (lf 15988452903) (lf 15988452903)) (node (lf 32132404879) (lf 14522663851022) (lf 32132404879) (lf 32132404879)) (node (lf 32409231023) (lf 5851895635134484) (lf 32409231023) (lf 32409231023))))) (node (node (node (node (lf 75397) (lf 29679153) (lf 16237689069588) (lf 75397)) (node (lf 8141329) (lf 204141) (lf 8141329) (lf 8141329)) (node (lf 50425012) (lf 8949358694788126) (lf 50425012) (lf 50425012)) (node (lf 28105874121) (lf 16797521733652) (lf 28105874121) (lf 28105874121))) (node (node (lf 27017941637) (lf 32298555) (lf 8174478943081510) (lf 27017941637)) (node (lf 87595) (lf 13426115510326) (lf 87595) (lf 87595)) (node (lf 25416001708) (lf 27693980716) (lf 25416001708) (lf 25416001708)) (node (lf 56994505) (lf 14527776202812) (lf 56994505) (lf 56994505))) (node (node (lf 27829019279) (lf 206101) (lf 15966836646960) (lf 27829019279)) (node (lf 6589009423) (lf 12388865697808) (lf 6589009423) (lf 6589009423)) (node (lf 101059) (lf 27428165686) (lf 101059) (lf 101059)) (node (lf 27576901) (lf 6626912288924680) (lf 27576901) (lf 27576901))) (node (node (lf 24333593235) (lf 215355) (lf 24333593235) (lf 24333593235)) (node (lf 25146780339) (lf 23385365532) (lf 25146780339) (lf 25146780339)) (node (lf 54368971) (lf 62976112) (lf 54368971) (lf 54368971)) (node (lf 62772907) (lf 8315762698642444) (lf 62772907) (lf 62772907)))) (node (node (node (lf 18092549) (lf 32408983784) (lf 11429457447972) (lf 18092549)) (node (lf 87715) (lf 213369) (lf 87715) (lf 87715)) (node (lf 25685227163) (lf 34132786206) (lf 25685227163) (lf 25685227163)) (node (lf 109267) (lf 16385209064484) (lf 109267) (lf 109267))) (node (node (lf 40705675) (lf 34291445487) (lf 8316453383075878) (lf 40705675)) (node (lf 8245948290520738) (lf 55658068) (lf 8245948290520738) (lf 8245948290520738)) (node (lf 8471207455) (lf 25010140206) (lf 8471207455) (lf 8471207455)) (node (lf 114331) (lf 16385215880254) (lf 114331) (lf 114331))) (node (node (lf 10876100109) (lf 217375) (lf 16245742149680) (lf 10876100109)) (node (lf 5444222897855679502) (lf 32250060816) (lf 5444222897855679502) (lf 5444222897855679502)) (node (lf 28642216581) (lf 28502960186) (lf 28642216581) (lf 28642216581)) (node (lf 64342693) (lf 8599298724896776) (lf 64342693) (lf 64342693))) (node (node (lf 14429715) (lf 202053) (lf 14429715) (lf 14429715)) (node (lf 7126927893) (lf 48788508) (lf 7126927893) (lf 7126927893)) (node (lf 28105348749) (lf 29966229512) (lf 28105348749) (lf 28105348749)) (node (lf 32408721069) (lf 5992632319232014) (lf 32408721069) (lf 32408721069)))) (node (node (node (lf 51726981) (lf 16808995413) (lf 12254091698212) (lf 51726981)) (node (lf 15692245060258) (lf 215423) (lf 15692245060258) (lf 15692245060258)) (node (lf 8809037429298330) (lf 13768878748712) (lf 8809037429298330) (lf 8809037429298330)) (node (lf 7755433910044820) (lf 14525087119402) (lf 7755433910044820) (lf 7755433910044820))) (node (node (lf 4830535840239196676) (lf 32830017) (lf 13079533871146) (lf 4830535840239196676)) (node (lf 6588484109) (lf 10464720334864) (lf 6588484109) (lf 6588484109)) (node (lf 25954184863) (lf 23386452014) (lf 25954184863) (lf 25954184863)) (node (lf 65119) (lf 6624300948789256) (lf 65119) (lf 65119))) (node (node (lf 21258769) (lf 216361) (lf 6909218880781372) (lf 21258769)) (node (lf 6589012521) (lf 24199063576) (lf 6589012521) (lf 6589012521)) (node (lf 9816541705) (lf 16518476783680) (lf 9816541705) (lf 9816541705)) (node (lf 64868007) (lf 6274107029604364) (lf 64868007) (lf 64868007))) (node (node (lf 40185481) (lf 203089) (lf 40185481) (lf 40185481)) (node (lf 49638037) (lf 16520352668700) (lf 49638037) (lf 49638037)) (node (lf 8318658068976780) (lf 15346491738124) (lf 8318658068976780) (lf 8318658068976780)) (node (lf 17074789935) (lf 16786641674254) (lf 17074789935) (lf 17074789935)))) (node (node (node (lf 6977933276680327) (lf 31780455) (lf 7331290688813092) (lf 6977933276680327)) (node (lf 12530342511750) (lf 12391424747550) (lf 12530342511750) (lf 12530342511750)) (node (lf 8201198109) (lf 63528) (lf 8201198109) (lf 8201198109)) (node (lf 108231) (lf 29980392496) (lf 108231) (lf 108231))) (node (node (lf 10607664647) (lf 222127) (lf 8316453919946794) (lf 10607664647)) (node (lf 25412586125) (lf 11839088906256) (lf 25412586125) (lf 25412586125)) (node (lf 8950050334534814) (lf 14592720807988) (lf 8950050334534814) (lf 8950050334534814)) (node (lf 117443) (lf 8174062599686152) (lf 117443) (lf 117443))) (node (node (lf 47001235) (lf 199987) (lf 8390123615475772) (lf 47001235)) (node (lf 5480322201191733288) (lf 16513910193180) (lf 5480322201191733288) (lf 5480322201191733288)) (node (lf 28104297097) (lf 53538892) (lf 28104297097) (lf 28104297097)) (node (lf 32273452260) (lf 6626363069977612) (lf 32273452260) (lf 32273452260))) (node (node (lf 7612941) (lf 218459) (lf 7612941) (lf 7612941)) (node (lf 10915272581729302) (lf 41439262) (lf 10915272581729302) (lf 10915272581729302)) (node (lf 8389164252630158) (lf 15349713500174) (lf 8389164252630158) (lf 8389164252630158)) (node (lf 34288279215) (lf 6625951826855956) (lf 34288279215) (lf 34288279215))))) (node (node (node (node (lf 75399) (lf 15195230769) (lf 8315763772384276) (lf 75399)) (node (lf 17055249) (lf 201071) (lf 17055249) (lf 17055249)) (node (lf 50423960) (lf 8949633572697118) (lf 50423960) (lf 50423960)) (node (lf 28105872017) (lf 28362956836) (lf 28105872017) (lf 28105872017))) (node (node (lf 13764332424324) (lf 65922747) (lf 13078997000230) (lf 13764332424324)) (node (lf 5370334616419582986) (lf 51211318) (lf 5370334616419582986) (lf 5370334616419582986)) (node (lf 8740697647) (lf 45152300) (lf 8740697647) (lf 8740697647)) (node (lf 48733) (lf 16243057796668) (lf 48733) (lf 48733))) (node (node (lf 27824823943) (lf 217369) (lf 13494268229680) (lf 27824823943)) (node (lf 14911036943) (lf 7191375148781584) (lf 14911036943) (lf 14911036943)) (node (lf 11428729413) (lf 47771702) (lf 11428729413) (lf 11428729413)) (node (lf 28625445) (lf 6909074462504968) (lf 28625445) (lf 28625445))) (node (node (lf 28635902613) (lf 198973) (lf 28635902613) (lf 28635902613)) (node (lf 25146779283) (lf 13218315528220) (lf 25146779283) (lf 25146779283)) (node (lf 54367883) (lf 66649208) (lf 54367883) (lf 54367883)) (node (lf 121453) (lf 8175712404011020) (lf 121453) (lf 121453)))) (node (node (node (lf 9710085) (lf 32408457424) (lf 8174203796737060) (lf 9710085)) (node (lf 7124306437) (lf 219513) (lf 7124306437) (lf 7124306437)) (node (lf 33738290867) (lf 45111336) (lf 33738290867) (lf 33738290867)) (node (lf 109141) (lf 29974093862) (lf 109141) (lf 109141))) (node (node (lf 53302923) (lf 17557085609182) (lf 8316590822030374) (lf 53302923)) (node (lf 88621) (lf 61475) (lf 88621) (lf 88621)) (node (lf 17062194735) (lf 13217525956654) (lf 17062194735) (lf 17062194735)) (node (lf 128715) (lf 16797534316612) (lf 128715) (lf 128715))) (node (node (lf 12853775) (lf 198949) (lf 16386402865200) (lf 12853775)) (node (lf 25681548943) (lf 16512033284112) (lf 25681548943) (lf 25681548943)) (node (lf 8036632260609156) (lf 34140126266) (lf 8036632260609156) (lf 8036632260609156)) (node (lf 29151847) (lf 6624438924614668) (lf 29151847) (lf 29151847))) (node (node (lf 41759383) (lf 213321) (lf 41759383) (lf 41759383)) (node (lf 15719492133) (lf 14594320924700) (lf 15719492133) (lf 15719492133)) (node (lf 31864494789) (lf 15349980363784) (lf 31864494789) (lf 31864494789)) (node (lf 32408705709) (lf 6696319766251534) (lf 32408705709) (lf 32408705709)))) (node (node (node (lf 10228231) (lf 6705727369736931380) (lf 14315683864612) (lf 10228231)) (node (lf 85543) (lf 51191824) (lf 85543) (lf 85543)) (node (lf 8740173341) (lf 50364456) (lf 8740173341) (lf 8740173341)) (node (lf 45651) (lf 14526160865322) (lf 45651) (lf 45651))) (node (node (lf 23257750149) (lf 197891) (lf 16240641859626) (lf 23257750149)) (node (lf 14642600461) (lf 13763241588752) (lf 14642600461) (lf 14642600461)) (node (lf 34276212383) (lf 7472305203609652) (lf 34276212383) (lf 34276212383)) (node (lf 114335) (lf 5991119685426184) (lf 114335) (lf 114335))) (node (node (lf 28089588361) (lf 204075) (lf 8598068753628220) (lf 28089588361)) (node (lf 8737021481) (lf 26883428376) (lf 8737021481) (lf 8737021481)) (node (lf 11964549641) (lf 8458294947518536) (lf 11964549641) (lf 11964549641)) (node (lf 16267922985) (lf 8174063136557068) (lf 16267922985) (lf 16267922985))) (node (node (lf 56963721) (lf 214357) (lf 56963721) (lf 56963721)) (node (lf 64318101) (lf 61468) (lf 64318101) (lf 64318101)) (node (lf 14919441935) (lf 15347297047564) (lf 14919441935) (lf 14919441935)) (node (lf 6597710796860988462) (lf 7331287736023054) (lf 6597710796860988462) (lf 6597710796860988462)))) (node (node (node (lf 9804456457) (lf 64874167) (lf 8597928093448228) (lf 9804456457)) (node (lf 8104935922943110) (lf 26213939230) (lf 8104935922943110) (lf 8104935922943110)) (node (lf 5694805928496355356) (lf 7190004517333036) (lf 5694805928496355356) (lf 5694805928496355356)) (node (lf 126687) (lf 31733897264) (lf 126687) (lf 126687))) (node (node (lf 10611334667) (lf 208137) (lf 8316591358901290) (lf 10611334667)) (node (lf 12942525941900) (lf 7189451003418640) (lf 12942525941900) (lf 12942525941900)) (node (lf 98881) (lf 34138553396) (lf 98881) (lf 98881)) (node (lf 118467) (lf 8174200038640648) (lf 118467) (lf 118467))) (node (node (lf 3898878469) (lf 212277) (lf 8601230118017086) (lf 3898878469)) (node (lf 5480322201191206928) (lf 25786601500) (lf 5480322201191206928) (lf 5480322201191206928)) (node (lf 29180138121) (lf 28508203086) (lf 29180138121) (lf 29180138121)) (node (lf 32273451208) (lf 8315212942824460) (lf 32273451208) (lf 32273451208))) (node (node (lf 5119330265992800268) (lf 200035) (lf 5119330265992800268) (lf 5119330265992800268)) (node (lf 64843443) (lf 6345165384997918) (lf 64843443) (lf 64843443)) (node (lf 15187877453) (lf 16385203297294) (lf 15187877453) (lf 15187877453)) (node (lf 8953355324464302) (lf 8596276678510612) (lf 8953355324464302) (lf 8953355324464302)))))) (node (node (node (node (node (lf 5639) (lf 29679213) (lf 6626364143719444) (lf 5639)) (node (lf 25677344399) (lf 201065) (lf 25677344399) (lf 25677344399)) (node (lf 25683644055) (lf 8456227726056478) (lf 25683644055) (lf 25683644055)) (node (lf 15187876425) (lf 28358762516) (lf 15187876425) (lf 15187876425))) (node (node (lf 4758337233296296964) (lf 31780457) (lf 8600951750447140) (lf 4758337233296296964)) (node (lf 14105727527) (lf 26217609260) (lf 14105727527) (lf 14105727527)) (node (lf 25953662637) (lf 25009615916) (lf 25953662637) (lf 25953662637)) (node (lf 8670640303869078) (lf 15349991373874) (lf 8670640303869078) (lf 8670640303869078))) (node (node (lf 23526186635) (lf 206093) (lf 8319477576945706) (lf 23526186635)) (node (lf 16243074877580) (lf 8456225847008272) (lf 16243074877580) (lf 16243074877580)) (node (lf 33343) (lf 12806281786422) (lf 33343) (lf 33343)) (node (lf 124611) (lf 7330049980126216) (lf 124611) (lf 124611))) (node (node (lf 11416119813) (lf 213303) (lf 8601373730987116) (lf 11416119813)) (node (lf 7933290003) (lf 34124353564) (lf 7933290003) (lf 7933290003)) (node (lf 8177095005538440) (lf 27681419342) (lf 8177095005538440) (lf 8177095005538440)) (node (lf 29152811) (lf 13487825772556) (lf 29152811) (lf 29152811)))) (node (node (node (lf 99979) (lf 29676081) (lf 8316450967156756) (lf 99979)) (node (lf 19799807111184) (lf 218023) (lf 19799807111184) (lf 19799807111184)) (node (lf 8202769947) (lf 8950045889560606) (lf 8202769947) (lf 8202769947)) (node (lf 32401363601) (lf 15349987703844) (lf 32401363601) (lf 32401363601))) (node (node (lf 11278859) (lf 32827965) (lf 6626916315456550) (lf 11278859)) (node (lf 23533541003) (lf 50366016) (lf 23533541003) (lf 23533541003)) (node (lf 17062723127) (lf 12392892229678) (lf 17062723127) (lf 17062723127)) (node (lf 114397) (lf 16385215355964) (lf 114397) (lf 114397))) (node (node (lf 7259959083474570) (lf 215325) (lf 16792815695920) (lf 7259959083474570)) (node (lf 14914706987) (lf 8458287431325712) (lf 14914706987) (lf 14914706987)) (node (lf 5840189336398889988) (lf 17479207811126) (lf 5840189336398889988) (lf 5840189336398889988)) (node (lf 64344805) (lf 8597924335351816) (lf 64344805) (lf 64344805))) (node (node (lf 7471476828873860) (lf 205119) (lf 7471476828873860) (lf 7471476828873860)) (node (lf 8527149196461202) (lf 12806265531420) (lf 8527149196461202) (lf 8527149196461202)) (node (lf 10891856397) (lf 15343537888264) (lf 10891856397) (lf 10891856397)) (node (lf 15195216429) (lf 8598062311177228) (lf 15195216429) (lf 15195216429)))) (node (node (node (lf 43324037) (lf 64349875) (lf 6626366291203108) (lf 43324037)) (node (lf 5263725831013024772) (lf 212349) (lf 5263725831013024772) (lf 5263725831013024772)) (node (lf 33738815147) (lf 12805997094952) (lf 33738815147) (lf 33738815147)) (node (lf 6128983214411523092) (lf 16247770634278) (lf 6128983214411523092) (lf 6128983214411523092))) (node (node (lf 10346570253) (lf 33356409) (lf 8599302751428646) (lf 10346570253)) (node (lf 8199099941) (lf 63555) (lf 8199099941) (lf 8199099941)) (node (lf 5733016363415919646) (lf 8951010109725742) (lf 5733016363415919646) (lf 5733016363415919646)) (node (lf 32815701) (lf 16798749354088) (lf 32815701) (lf 32815701))) (node (node (lf 10876099081) (lf 208165) (lf 8316454993688626) (lf 10876099081)) (node (lf 32123997839) (lf 39860248) (lf 32123997839) (lf 32123997839)) (node (lf 60658375) (lf 28504533056) (lf 60658375) (lf 60658375)) (node (lf 29150759) (lf 6624851241478156) (lf 29150759) (lf 29150759))) (node (node (lf 41758343) (lf 216397) (lf 41758343) (lf 41758343)) (node (lf 10844766129637396) (lf 52465692) (lf 10844766129637396) (lf 10844766129637396)) (node (lf 31867640517) (lf 15971274248200) (lf 31867640517) (lf 31867640517)) (node (lf 16524545464492) (lf 8385307078052878) (lf 16524545464492) (lf 16524545464492)))) (node (node (node (lf 43848327) (lf 32946899124) (lf 6626916047021092) (lf 43848327)) (node (lf 5299825684777029154) (lf 26212366360) (lf 5299825684777029154) (lf 5299825684777029154)) (node (lf 8202770973) (lf 14595931543592) (lf 8202770973) (lf 8202770973)) (node (lf 60951) (lf 16247771682858) (lf 60951) (lf 60951))) (node (node (lf 14038137640068) (lf 204035) (lf 7330604299346986) (lf 14038137640068)) (node (lf 5408123594653062156) (lf 17474107488272) (lf 5408123594653062156) (lf 5408123594653062156)) (node (lf 34275686063) (lf 8458017385254964) (lf 34275686063) (lf 34275686063)) (node (lf 54887) (lf 6624850704607240) (lf 54887) (lf 54887))) (node (node (lf 27955371144) (lf 215343) (lf 8598481070491708) (lf 27955371144)) (node (lf 8737020457) (lf 32252157976) (lf 8737020457) (lf 8737020457)) (node (lf 5912387943877872648) (lf 52490312) (lf 5912387943877872648) (lf 5912387943877872648)) (node (lf 6489413298765219880) (lf 11426236222476) (lf 6489413298765219880) (lf 6489413298765219880))) (node (node (lf 15482395) (lf 213335) (lf 15482395) (lf 15482395)) (node (lf 8597930391455892) (lf 17486992433180) (lf 8597930391455892) (lf 8597930391455892)) (node (lf 6020685853350202382) (lf 16797519636492) (lf 6020685853350202382) (lf 6020685853350202382)) (node (lf 32409243311) (lf 8175850111400974) (lf 32409243311) (lf 32409243311))))) (node (node (node (node (lf 4650039322884967428) (lf 15195755089) (lf 12251944214548) (lf 4650039322884967428)) (node (lf 15281266961550) (lf 199021) (lf 15281266961550) (lf 15281266961550)) (node (lf 50687641) (lf 6767927609027614) (lf 50687641) (lf 50687641)) (node (lf 6056784125626454032) (lf 15349983509524) (lf 6056784125626454032) (lf 6056784125626454032))) (node (node (lf 27017941639) (lf 33356411) (lf 6626366559638566) (lf 27017941639)) (node (lf 14103628297) (lf 17478143769646) (lf 14103628297) (lf 14103628297)) (node (lf 13219555535020) (lf 26888671276) (lf 13219555535020) (lf 13219555535020)) (node (lf 31765065) (lf 15349993995324) (lf 31765065) (lf 31765065))) (node (node (lf 27821153927) (lf 198933) (lf 12943168136240) (lf 27821153927)) (node (lf 6589011471) (lf 24196966416) (lf 6589011471) (lf 6589011471)) (node (lf 50691773) (lf 13218599698486) (lf 50691773) (lf 50691773)) (node (lf 117349) (lf 14311925768200) (lf 117349) (lf 117349))) (node (node (lf 4974933052512019460) (lf 220471) (lf 4974933052512019460) (lf 4974933052512019460)) (node (lf 5516420680164066322) (lf 14179586563100) (lf 5516420680164066322) (lf 5516420680164066322)) (node (lf 20748875) (lf 34146942036) (lf 20748875) (lf 20748875)) (node (lf 62248619) (lf 16786373238796) (lf 62248619) (lf 62248619)))) (node (node (node (lf 68101) (lf 32409246417) (lf 8177087867297812) (lf 68101)) (node (lf 26147) (lf 207221) (lf 26147) (lf 26147)) (node (lf 5660817894048289818) (lf 32253730846) (lf 5660817894048289818) (lf 5660817894048289818)) (node (lf 16520780026000) (lf 15972892200996) (lf 16520780026000) (lf 16520780026000))) (node (node (lf 40704651) (lf 130687) (lf 6909078489036838) (lf 40704651)) (node (lf 25144678027) (lf 52528712) (lf 25144678027) (lf 25144678027)) (node (lf 8471211567) (lf 12530330135598) (lf 8471211567) (lf 8471211567)) (node (lf 113307) (lf 16797532219452) (lf 113307) (lf 113307))) (node (node (lf 2285640201) (lf 210207) (lf 15969252575280) (lf 2285640201)) (node (lf 14910508559) (lf 8458424870280208) (lf 14910508559) (lf 14910508559)) (node (lf 30791799493) (lf 26892341306) (lf 30791799493) (lf 30791799493)) (node (lf 62245573) (lf 8177086256685064) (lf 62245573) (lf 62245573))) (node (node (lf 8139287) (lf 222127) (lf 8139287) (lf 8139287)) (node (lf 8201201189) (lf 16517131430940) (lf 8201201189) (lf 8201201189)) (node (lf 5984586550283113484) (lf 15346759126024) (lf 5984586550283113484) (lf 5984586550283113484)) (node (lf 6561611424266754092) (lf 8601223407130636) (lf 6561611424266754092) (lf 6561611424266754092)))) (node (node (node (lf 51714693) (lf 8813030826419378) (lf 8315216164049956) (lf 51714693)) (node (lf 30783396517) (lf 210303) (lf 30783396517) (lf 30783396517)) (node (lf 8809175004832938) (lf 16516862994472) (lf 8809175004832938) (lf 8809175004832938)) (node (lf 32941386389) (lf 28364529706) (lf 32941386389) (lf 32941386389))) (node (node (lf 4830535838627795972) (lf 33354305) (lf 8390120662685734) (lf 4830535838627795972)) (node (lf 14645746219) (lf 10464695169040) (lf 14645746219) (lf 14645746219)) (node (lf 25954186911) (lf 45674542) (lf 25954186911) (lf 25954186911)) (node (lf 58043085) (lf 5850244757067784) (lf 58043085) (lf 58043085))) (node (node (lf 12853769) (lf 204071) (lf 8389847395389490) (lf 12853769)) (node (lf 16378768215182) (lf 39866392) (lf 16378768215182) (lf 16378768215182)) (node (lf 8106588688450694) (lf 50393152) (lf 8106588688450694) (lf 8106588688450694)) (node (lf 61197991) (lf 5851894561392652) (lf 61197991) (lf 61197991))) (node (node (lf 6564361) (lf 216399) (lf 6564361) (lf 6564361)) (node (lf 64318131) (lf 53516316) (lf 64318131) (lf 64318131)) (node (lf 8318658068976836) (lf 15343538936844) (lf 8318658068976836) (lf 8318658068976836)) (node (lf 17075330639) (lf 12938336296974) (lf 17075330639) (lf 17075330639)))) (node (node (node (lf 52240007) (lf 32943220916) (lf 8597240898675748) (lf 52240007)) (node (lf 24607805063) (lf 99868) (lf 24607805063) (lf 24607805063)) (node (lf 16794286645) (lf 55617576) (lf 16794286645) (lf 16794286645)) (node (lf 111303) (lf 29977240624) (lf 111303) (lf 111303))) (node (node (lf 14041896524420) (lf 209815) (lf 6909079025907754) (lf 14041896524420)) (node (lf 25412589197) (lf 7188488930737168) (lf 25412589197) (lf 25412589197)) (node (lf 34275683999) (lf 27696077876) (lf 34275683999) (lf 34275683999)) (node (lf 118501) (lf 11288260397064) (lf 118501) (lf 118501))) (node (node (lf 39660179) (lf 203057) (lf 8319479992864828) (lf 39660179)) (node (lf 8737018385) (lf 11978407427100) (lf 8737018385) (lf 8737018385)) (node (lf 28104298121) (lf 8458432923343948) (lf 28104298121) (lf 28104298121)) (node (lf 32407670473) (lf 8385306809617420) (lf 32407670473) (lf 32407670473))) (node (node (lf 49100435) (lf 210267) (lf 49100435) (lf 49100435)) (node (lf 10911423350197270) (lf 12803044298782) (lf 10911423350197270) (lf 10911423350197270)) (node (lf 8389164252632262) (lf 15347297571854) (lf 8389164252632262) (lf 8389164252632262)) (node (lf 34288293551) (lf 5992633124538388) (lf 34288293551) (lf 34288293551))))) (node (node (node (node (lf 83589) (lf 15195742769) (lf 16787446980628) (lf 83589)) (node (lf 17055261) (lf 207213) (lf 17055261) (lf 17055261)) (node (lf 25817606296) (lf 6768202486936606) (lf 25817606296) (lf 25817606296)) (node (lf 32401366733) (lf 15346766466084) (lf 32401366733) (lf 32401366733))) (node (node (lf 27017945737) (lf 66975475) (lf 8315216432485414) (lf 27017945737)) (node (lf 7931189803) (lf 47737891) (lf 7931189803) (lf 7931189803)) (node (lf 25819441324) (lf 28499290156) (lf 25819441324) (lf 25819441324)) (node (lf 56994457) (lf 15352409923644) (lf 56994457) (lf 56994457))) (node (node (lf 23529856651) (lf 211225) (lf 16241715602480) (lf 23529856651)) (node (lf 14911036967) (lf 24465402896) (lf 14911036967) (lf 14911036967)) (node (lf 102083) (lf 27696602166) (lf 102083) (lf 102083)) (node (lf 27576869) (lf 6697281033626632) (lf 27576869) (lf 27576869))) (node (node (lf 28628560531) (lf 217403) (lf 28628560531) (lf 28628560531)) (node (lf 32662973107) (lf 23386414108) (lf 32662973107) (lf 32662973107)) (node (lf 61709003) (lf 62978160) (lf 61709003) (lf 61709003)) (node (lf 65918635) (lf 8597237677450252) (lf 65918635) (lf 65918635)))) (node (node (node (lf 5511685) (lf 16593399697616) (lf 6274247689784356) (lf 5511685)) (node (lf 91811) (lf 214393) (lf 91811) (lf 91811)) (node (lf 33738816187) (lf 17475986585630) (lf 33738816187) (lf 33738816187)) (node (lf 108227) (lf 16797525927972) (lf 108227) (lf 108227))) (node (node (lf 44899979) (lf 34291445439) (lf 8386822127777830) (lf 44899979)) (node (lf 8245123388097674) (lf 55674452) (lf 8245123388097674) (lf 8245123388097674)) (node (lf 17062196783) (lf 12805208044590) (lf 17062196783) (lf 17062196783)) (node (lf 108235) (lf 16795922131006) (lf 108235) (lf 108235))) (node (node (lf 4464137) (lf 218399) (lf 16383181627440) (lf 4464137)) (node (lf 25681548967) (lf 37810192) (lf 25681548967) (lf 25681548967)) (node (lf 8036632798268098) (lf 32261070906) (lf 8036632798268098) (lf 8036632798268098)) (node (lf 60132005) (lf 8600947992350728) (lf 60132005) (lf 60132005))) (node (node (lf 14433815) (lf 204101) (lf 14433815) (lf 14433815)) (node (lf 15717393957) (lf 16517668303900) (lf 15717393957) (lf 15717393957)) (node (lf 31863445189) (lf 15348369744904) (lf 31863445189) (lf 31863445189)) (node (lf 31871310509) (lf 11289065703438) (lf 31871310509) (lf 31871310509)))) (node (node (node (lf 6907426824589445) (lf 16808995381) (lf 12941289087012) (lf 6907426824589445)) (node (lf 15691169481860) (lf 217471) (lf 15691169481860) (lf 15691169481860)) (node (lf 8809174868251802) (lf 48788520) (lf 8809174868251802) (lf 8809174868251802)) (node (lf 8600134121530516) (lf 15349720840234) (lf 8600134121530516) (lf 8600134121530516))) (node (node (lf 23257750155) (lf 32825921) (lf 13491852304426) (lf 23257750155)) (node (lf 14642600485) (lf 19337852944) (lf 14642600485) (lf 14642600485)) (node (lf 34276212407) (lf 24474840116) (lf 34276212407) (lf 34276212407)) (node (lf 48671) (lf 7327988395808776) (lf 48671) (lf 48671))) (node (node (lf 19499129481) (lf 197931) (lf 7331431348993084) (lf 19499129481)) (node (lf 8737021485) (lf 24467500056) (lf 8737021485) (lf 8737021485)) (node (lf 14112034313) (lf 25802371136) (lf 14112034313) (lf 14112034313)) (node (lf 60657319) (lf 6625950753114124) (lf 60657319) (lf 60657319))) (node (node (lf 40184457) (lf 206161) (lf 40184457) (lf 40184457)) (node (lf 64322229) (lf 55617564) (lf 64322229) (lf 64322229)) (node (lf 8318657665534092) (lf 11426245397516) (lf 8318657665534092) (lf 8318657665534092)) (node (lf 6597710796861000782) (lf 6626913094231054) (lf 6597710796861000782) (lf 6597710796861000782)))) (node (node (node (lf 70153) (lf 31780407) (lf 8175715625236516) (lf 70153)) (node (lf 15829952974498) (lf 13426109218846) (lf 15829952974498) (lf 15829952974498)) (node (lf 16793233965) (lf 66649128) (lf 16793233965) (lf 16793233965)) (node (lf 126675) (lf 28371355696) (lf 126675) (lf 126675))) (node (node (lf 6316368399) (lf 198921) (lf 8386822664648746) (lf 6316368399)) (node (lf 31859235493) (lf 11976528384016) (lf 31859235493) (lf 31859235493)) (node (lf 8950050334530718) (lf 32259498036) (lf 8950050334530718) (lf 8950050334530718)) (node (lf 117411) (lf 11425699351560) (lf 117411) (lf 117411))) (node (node (lf 47003283) (lf 202035) (lf 8601229849581628) (lf 47003283)) (node (lf 5480321169996402704) (lf 21238922268) (lf 5480321169996402704) (lf 5480321169996402704)) (node (lf 31329718981) (lf 53540940) (lf 31329718981) (lf 31329718981)) (node (lf 16524007557320) (lf 6696731814679564) (lf 16524007557320) (lf 16524007557320))) (node (node (lf 16005653) (lf 207763) (lf 16005653) (lf 16005653)) (node (lf 50163379) (lf 17475986542622) (lf 50163379) (lf 50163379)) (node (lf 8389164117101710) (lf 15349981936654) (lf 8389164117101710) (lf 8389164117101710)) (node (lf 8953355324476622) (lf 7329639273875476) (lf 8953355324476622) (lf 8953355324476622))))) (node (node (node (node (lf 83591) (lf 29678161) (lf 8597238751192084) (lf 83591)) (node (lf 7614993) (lf 203119) (lf 7614993) (lf 7614993)) (node (lf 95803) (lf 7472302250819614) (lf 95803) (lf 95803)) (node (lf 32401366673) (lf 29973569572) (lf 32401366673) (lf 32401366673))) (node (node (lf 13764334260870) (lf 65918651) (lf 14315952300070) (lf 13764334260870)) (node (lf 5372024291182269986) (lf 48842298) (lf 5372024291182269986) (lf 5372024291182269986)) (node (lf 8740697631) (lf 34136456236) (lf 8740697631) (lf 8740697631)) (node (lf 42571) (lf 16246165788732) (lf 42571) (lf 42571))) (node (node (lf 27829026447) (lf 218393) (lf 14318905096240) (lf 27829026447)) (node (lf 8468059687) (lf 7261743893483536) (lf 8468059687) (lf 8468059687)) (node (lf 10353936901) (lf 47773750) (lf 10353936901) (lf 10353936901)) (node (lf 30722629) (lf 7331286930716680) (lf 30722629) (lf 30722629))) (node (node (lf 28635900549) (lf 203069) (lf 28635900549) (lf 28635900549)) (node (lf 32664022707) (lf 14042952394780) (lf 32664022707) (lf 32664022707)) (node (lf 8247326714725514) (lf 66649212) (lf 8247326714725514) (lf 8247326714725514)) (node (lf 16806894187) (lf 8316449893414924) (lf 16806894187) (lf 16806894187)))) (node (node (node (lf 18098693) (lf 124531) (lf 8314941286140964) (lf 18098693)) (node (lf 13569905189) (lf 221561) (lf 13569905189) (lf 13569905189)) (node (lf 25416259227) (lf 12392873352232) (lf 25416259227) (lf 25416259227)) (node (lf 15727897109) (lf 15348377609254) (lf 15727897109) (lf 15727897109))) (node (node (lf 7118946179815563) (lf 17557085600958) (lf 8598065800838182) (lf 7118946179815563)) (node (lf 6588487205) (lf 83576) (lf 6588487205) (lf 6588487205)) (node (lf 17062194719) (lf 8950048037044270) (lf 17062194719) (lf 17062194719)) (node (lf 104091) (lf 15972903735376) (lf 104091) (lf 104091))) (node (node (lf 21242383) (lf 199973) (lf 16798721298480) (lf 21242383)) (node (lf 32128196267) (lf 16512034332688) (lf 32128196267) (lf 32128196267)) (node (lf 8036632797480068) (lf 17479744682042) (lf 8036632797480068) (lf 8036632797480068)) (node (lf 31248999) (lf 7328126371634188) (lf 31248999) (lf 31248999))) (node (node (lf 40185479) (lf 216393) (lf 40185479) (lf 40185479)) (node (lf 15719492117) (lf 50364444) (lf 15719492117) (lf 15719492117)) (node (lf 28105345677) (lf 14311926571016) (lf 28105345677) (lf 28105345677)) (node (lf 31869737645) (lf 8314800894396430) (lf 31869737645) (lf 31869737645)))) (node (node (node (lf 10231303) (lf 6705727163172169780) (lf 15964957597732) (lf 10231303)) (node (lf 7394316839) (lf 12391423174680) (lf 7394316839) (lf 7394316839)) (node (lf 16794286651) (lf 16518473613352) (lf 16794286651) (lf 16794286651)) (node (lf 48729) (lf 14527771484202) (lf 48729) (lf 48729))) (node (node (lf 27552717445) (lf 199555) (lf 16378081337386) (lf 27552717445)) (node (lf 8199096845) (lf 14038120544272) (lf 8199096845) (lf 8199096845)) (node (lf 25684700847) (lf 25817022516) (lf 25684700847) (lf 25684700847)) (node (lf 52837) (lf 9776431897608) (lf 52837) (lf 52837))) (node (node (lf 19498866824) (lf 207147) (lf 7331843665856572) (lf 19498866824)) (node (lf 6589010449) (lf 7473126079240216) (lf 6589010449) (lf 6589010449)) (node (lf 14112033289) (lf 27701320776) (lf 14112033289) (lf 14112033289)) (node (lf 16270021193) (lf 8314800625960972) (lf 16270021193) (lf 16270021193))) (node (node (lf 14863981684872) (lf 217429) (lf 14863981684872) (lf 14863981684872)) (node (lf 25414683285) (lf 63516) (lf 25414683285) (lf 25414683285)) (node (lf 6020685853485732934) (lf 29967278092) (lf 6020685853485732934) (lf 6020685853485732934)) (node (lf 6597710796859939886) (lf 8175712672446478) (lf 6597710796859939886) (lf 6597710796859939886)))) (node (node (node (lf 9808650761) (lf 66973415) (lf 8316590553594916) (lf 9808650761)) (node (lf 6587436581) (lf 83496) (lf 6587436581) (lf 6587436581)) (node (lf 5696917197384345644) (lf 24204306476) (lf 5696917197384345644) (lf 5696917197384345644)) (node (lf 114327) (lf 32002333744) (lf 114327) (lf 114327))) (node (node (lf 10611334663) (lf 198925) (lf 8176266186360874) (lf 10611334663)) (node (lf 16243074880676) (lf 23123220496) (lf 16243074880676) (lf 16243074880676)) (node (lf 8740698673) (lf 16516865122356) (lf 8740698673) (lf 8740698673)) (node (lf 118435) (lf 8596412506852360) (lf 118435) (lf 118435))) (node (node (lf 7121154581) (lf 214325) (lf 8601367556971582) (lf 7121154581)) (node (lf 91699) (lf 26862440476) (lf 91699) (lf 91699)) (node (lf 31327621769) (lf 32266313806) (lf 31327621769) (lf 31327621769)) (node (lf 120427) (lf 8596687921632268) (lf 120427) (lf 120427))) (node (node (lf 81439) (lf 202083) (lf 81439) (lf 81439)) (node (lf 50163367) (lf 6415534129699870) (lf 50163367) (lf 50163367)) (node (lf 10892384785) (lf 15346493835284) (lf 10892384785) (lf 10892384785)) (node (lf 8953355323415726) (lf 6626089265810452) (lf 8953355323415726) (lf 8953355323415726)))))))
set_option maxRecDepth 524288 in
private def part0 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x57e9dae798854602a849a0289e5a2e99dd22d583f65cf51ff39a846247f47a339a84621e891ff1ed84a91e8ce6a11887a247f860602695fb1ed84b147fde0e1e89e623c28e6a8ee91da11687c217a966676b9e5a0538b5638d8f9757e85411e8de0e39a846217b9e3e3e5883e2129e321e89e1a00a84b13e5c7b63e551db7839e1e3be861e47680da7724f9717c9dae17b9e3e783845a39a8546787846212c80220289dd2476933a3e589fa27f988e61f9e5226f8829476de0e78784621848efa18884f23a99e653e5c5f276b85ee78f80a277483f6017814e1168546787a3924ce92ae1b791be47f8199151c4621d6a396151883e3e5857a62084b200a987279a91da78685da17b9e32783884a78f58731d6846262084b20289dd20269dae017802a3e5857a5999e5a289a396151883e38f87721df9e3278f874617485ee8e89e0e798a3be0538b56150a37661c58833e5857a8e585461188e626209e0e6499dae17a9e3e212a3c678c59273e5857a39898827839e1e3959e5e798903a39a9e6a8ef84a23878dde1d696667968a268e5846201d814e2d58f5a507942646f91ca4ab936a1508a521848efa31e8c8213c9dd200e83513e5c75a787846212a84a6398809a79899263e563c720f875a2119e521fb874a1d1908e0b99e6a1df9dd18f0caa229e51df47794318e6d4824a463971169e0e1d684628e5988239885da12a63971179e321169e0e118857a8e684a5620d1da3e5988279a45471d69e1e118854615e84aa1298e620269e62649c5ba76b45471d684621518e6212a84b217b80a278f9dd21df876279aa39678c45471d696667968a261189e624769e6a38ca3be3e59882783992612c805e02680a276b9dd20538b5661ca37615159274769e6a3e59882783a3be7988e321d696667969e1e1188de63959e5e40e992676b85ea78f87661df915678c9dd28cea31a507a3a246f92ae8e459270538b5657e8545599c46202a8e6e12c4f974769e6a798875a787846278284aa1299e5a3778e56008809a0289e5e76b8ba6774903a2d599263e58772599906e78c87f28cc63bf4769e6a798875a78784623bf8f023c29e66783988278284a67968026026856e76b8ba61a08b563e55883798875a787846217485d678f9dae1d9877e78c9dd202882e612c8de63958e6e8c687527979e5a2e987f21fb854a2d59df66209e51476de621d69e1e1188e6a12a84b200a8032017809a02a80a276b9e5a2e99dd22d5a3ba4768efe3c08f0a7999e0e1749e3e1d89e324239e1a1d38e1a221854a1fc8e927949df67979883143862662063bb7989e1e8edd00640ea32279796473a48ee9476de6238d8b562898e6a3d6942650b91ca476936a4838a5231e8312069814e78385d278f87625919e318ecde5a8ebcca243763ab4729299501cdda47794056acdab278363a73c2853d8e4c57a8e49e1d8e8de0e7878efa186880a794639f4a494824b5639b0269dae0099e1e11885b216e9e3e798a37b21ca3798e5d08e43363938e3853e76b8f0a17c9e618e3c14e16185398e2d4864ac63870b687154cec3f6053859a23e853a8dd93398e0ca2a02a8e6e29d637f28a80aa39b8a798decf1e15c522b47692298ddd4824ab637352192e92ecc03615b4ba72ec8d562e9630f4fb920d8c1d4624da5e1b4238751782c46202a8e6e12b5dc702681c976ed4266b7d4624a05ac338e807a1255abb3cc817a15c5ab321c9e3d599d66677d587347f93620698312294566714398714ffd1ca4ff8dd9597cf2a15b55fb3d692ae520941d3e5ddae77282c609995f93e3cf8e3788f95593d4a24974253334926651c93d1093c24e00d8251591d08e1e890d5590dde678f8776774563f58f9ade5918c0e2fd965d58fd64e59196422fe963d593d64e6ae8bfe6b0564f3058c0a6ac547751d964d589d62659990b65a05adf3068c123019add51dd476403a305593d4768c25647591964e30096394dfd1124df55d702e8e86134547b10095d551dd032406a30d4dfd0324529b4148fd23e4df9e0a1879dc54dfc6321869db948fde1a76f864a78051e705b8f1e15d51e33a98f164004ccb51d947a47891e64df923e2b38cca0e8636f51da36b513937d3beddf678786167834ef73be8dde3bd5deb14384fe77a634b36ca3498d9c456114845a81963632bb8ad6343635f3cb856d424cd0e36190923869132442635b44f913a38663570f580592c6d65e080960d2c3cb1a3378b0d3c9ca2a3288e6629f4f233c98f223614edb52493b53b5ceda36f8ed58d4da363d19a3d2d6cb1e2d6634f36c8a8a2ca8c2a2f8634b2a28be98d1d136460634344d909a1d44fff3ca85753fecffe37c8ff98cfc3ca23188594e9c87e05d8571227d36652193a5226c89e36088998cecf0a3d563370e183d210863331a384f98cbc3da105632b1c087e534ed01e404a2dd32fcc6632f8d3a32363273699b018c8de667989016787631f0578166361631b0b9874d8c5c452123631302581cd) (ReplayFast.packedGroup 6 0x52192da79a92ae77d9b8220f8f3e61f9e627838f1e22197f27948e5e27f9e5a1ba88fa32090060fd9dae179987563cd34a4ab929211b854677984521f4a43a1fb84ca39d8dbe3738e8e794800200380be7999dca63c848e150927e78394863ca868205b92da15d883e21c9e3e27f86ea26290064578ff163cc46e1519de615e85aa169857e76b9e3e783816221c86821594a7f77d9e1e11b85467798a7e1d1874e3798e024239e6a6ac85467798e4220f92ae114987e783888621c9e5278f89fe1de848a49f928252194624b6933e1ba86e63cf90067988f86179a3f561fd2ae4a4853e14e8dce00384d15fcc83e2219e5227f86ea23e90060fd8f861799dad3cfc83e1519de6114a3a6783888621c9e5278f89fe45588fd29fd2ae77d9e1e11b85467798452011802a01582d60bb82ea0b99dd201e8f3e61f874a3798e0241f909a425908e79a8e421e084924a0928651894465099226516a43e5fc857263c9e3e1789e6229f914a42f4a7f1519de63909b826e28c7a3209e5a29e8a7e8d88b42797903a3d658f31519de61e08e4263c9e62455a3ba3d758f31519de61e0807a6e09b8a1799dae0fd832231e8c827968b6e29f57f31519de601e84521e08e421249286511945a48992ae4a49e1e783a3fa14f85423a3800e053815679984ca76b9dca5fc98f278f85fe47490be235832163cc546779807a114878239084924a0946250985f67989042452a3395fcdb8a63c8692794896210597f190fc546779857a15f8572783587f1519de661f9ab3169857e6ac587f20f85467799dd201e845214f9e0e22188727949e3e59089fe1219282518933e0fb88f93cfc54677982e6774807a00a80464ab929277d9e1e1148dc237384ce134800e02f9dca61f883e6239e0e22188727949e3e59085a627f849249f928252194624b6933e1ba86e623e88fe09683f676b8f3e07285e6798588f114857e14e587f3708efe1519de60b99dd201e82ea0bb8046787846e1149b8a1d28de64239e6a1e0849249f928252194624b6920690f9e6261f988e0699e0e3c39e661a49e5225884165f6643f3bf8f0a90fa44315d9e0d069c546779807a19e85721799e5215e85e276b9e3e0fd89fe06986ea2d090063e0643f3c28f027838682799643b1519de611487d21fc9df613f84cd90dc79e1fd82ea1d364334018ee990bcd2a343642b3928ee9909c0a63288351908ce1a3da8ee9907e416796641b03984f5905c546779876a1db9dd279aa4130298f25903c75a11985467799e3e590875e1de9e3279a87f2423a319902d46250464070f883de016640341386e98ffc45a21189fe4ce63fb11692924ab84d200385418fdc29276b520352192018fcd15679a63ef26b8ff18fad15679851bb46e801d8f9c672036856e37c84f98f8c6361ba63df4a494824b586e58f6c2c609996218f3ce623e1639f27e882d103c40e0906393115861213384d21f580be794867a77259433cb8d85514d46250953430268b8f1188b8d490e39e1bd51eb09e9dc9474cc7a3209e5a472ca2a46fcb9629f4f972898e3e3208a512e3c7a612d4b6f2e38b6e36145477878462151857a3e584ae12a809a76b85b21e99e3d3e5c5467878e6279885ba16d9dae78f87a31e99e19151cf9678f87a279a91be00a805e0269dae02a9e5a0289dd24538545240d4824b945473208e3e0fd85467878462472890624089fe20f9e52474a3960b69e321e587ee1d151d3118907e4209e321e587ee1d351cb320933e4d091ca47492224828322005a3bd476d1ea49051bf3e59e3e1e89e6a1519e1e118a3ce77491da7988e324559042285a3da1e59e3211790820b6945246f92e61c8884a783994212b85d676b83f601b89068e59346477a391650ce56127907a65063db11884b26808e5641e639742f8322517d22a5176393476a3ce77487a279a8c7a3209e5a28aa391514c7a279a8f9678f91da798915638ca3ce7748546507945242f8c7a3209e5a28a8e6e8e4ca7e2d0a395476e3ce7748f9678f87a279a85461188e6212b84b2176879678391da78c845a21290820b687228e492ee51892b58eed0be2d0a3b98f5cdda50794824fd63cf11887b259984b23958e627978b0e41ea3cd8f4c68a79463cf7989e1e40e87b215199ce6278eca67f587761d8f8e3678cb58f2c68677263c73a78ee98efc29206663bb31e8c8229f9e598edca2a29f63a30398d0d8e5c7a279a8f9678f9e624558e32787a3b63d858fb2898a5242f936e511945957ecf561ba98725084f971e987a279a854678796667968e3e57e8e563989e5e798903a7869dae2e98b5663e85d278391da3e55e1b118809a17a84a53e5cf0a116814e2d58f9557ec7a279a96667968e3e289846212a84b217485ea17b805e0289e0e4769dae7989dd2116814e3c28b56320854229492ae52093611e8c46239a87a257e9e3e1f085d212a592703684f1620d20261cd4864b6573f13a84ee00d8df215d55fb1e891fe1758e6a1768462)) (q (ReplayFast.packedGroup 6 0x981dd8face4638e9e5a79880a62db8f252eccea63ca8bb213e63db39990cd6dfcf0e6df63d37999dca8decf0e194815615057f302f8642114a37a1348dbe373848a5fc9b858dec4524a49296520948649e92b21228dc26e1c15619085416dfc6463a3a3f96acc0e613c58f32898b56294587727e88295fecd868c78b7207657f38dd9279590c46e1e7908e1d3545b4fb9371474e39a49e4f5f3928f8a3cfcdf23ba4f1307688932dd8b9a361487702583411d0d1623ec47374029ab1069ca9201640c311b854677984526e09b8a78780c213f851a77d9e5e1fc8e9e13d803600e80e206987461d5875a1e6879e3798e024259dd279aa43e01e8e42125928a3bc93ee2a8a3624dc9e5a14eca263208a4d069de1e1519de603084fe77d87f211b851a7978e9e13d80da77280e2039804200e84ee18484526e09b8a20f81a61d3875a1e687921e79dd278f9e6a01e8e4214e85a67838496158927a4a08e1a520946239292ae4cf8f3e798453b114857e055853a4ad94624a08495069cde64258736343883234c8ef1030de1e11b80c21fc887620f874278381a613d85467798df63a98e9e7999e5e38b8891069c83e6e09b8a008803a03980e203681a6772909642387363438f5e79a474378780c221d87421848546779867619b88727999e5278f85a63c490068c8902279791bf392a3c51d0c7f211b874206984e9224c46e1519de6114857e1888f0e14f92b65189282122848e1d6807a8c69dd1069c83e1fc846e1519de6008803600e80da1d39dca1d687921e79e3e79a81a649e927e4a0948252194624ab92da4cf8892783861e42ec15662348931519de61698886794863227f8f3e1b99e62096826676b85e6072474320f87f211b9b826e28df61d09096423873613e9e6a00880e603880da3439dca3d79e0e21c8886224a40e794842218c84025fe4f5f1519de63908452187857e055853a4ad94624a0848a1e09dd20ed834121dc0c21fc846e21d8f5e37d84ed3d7c46e1fc875600e84e93bec46e37c8e0213e803a1d5487778780c23be87f221d846e47490ba00e80da1d1875677287923798e0278fa43e069927a52092ae46f9e0e19b8f5e794a4323c451d378780c23be87f221d846e1519de61148df237d8ea63a7a43e1d29e667978f5e1d687924088e2e783848a78f8f1249e9e5252086864ab9dca46fc15631f50bb03087f211b84f53d7de5e78780c23be87f221d8546779867619c866e7999e524088f5e78f85a63c44f5f7979e1e7999022772846e1519de61e4874a1d18e0242382e615c9e6a77485e2177878241ba3da76b4f1306989fe49f98721ba4efb1fc887611b8546779803601181461d187561e6879237d9dd278f84fa01e85a6069927a4a0948251892ae4818c7e78386720589dca76b8c9b0fd819931fc54677985a611485426238f0e211a3d2799487711b861221d8a7f00d804613e8df61d54877184846e21d84fa00e80da1d59dca380861e91048771848df23a98576799862278340c3787846e77d80c2184862a3be862e1899dca7999e5205b8f2a2218575030ddf6787846e1519de61149b826e280c2520927a0699e3e1e48c7e29f848e0178002001808201e80727969dd276b8a2a0b983420d483b60e98c9a3c48de642690968c78d0e0168a920378a762dc8d8621d83e61d187ee1074f130b9846e1519de6114a31a1d487d220f88721329e0e4a5a38a14e4a7f1e485467798e4279a908e29f4c7f11b8546779857a16a857e16b9dae7839e62058a37929fce1e43348530b98351069c546779845222c85a60699e6a1e7908e2149e6238e848a12396420209e5a3998ca2435485311b908e90d879e1519de61149b826e28e5a213848612396423918e2e8c69e5a79787fa28a80a6328a36229e484f3968546779805e020807a01c9e5a7749dae28a8ca246f41a71148e421de8489030ddf678786fe11b854677984524a492ae63c8a7e1d6879a1e4879e7749e3e79a807a16984864a0946250997f20699e0e61f8852211884e3d7914e1519de6114807a1219286511945a3909b866df91d21508dce3758f1213384d242e90be03090ee31f87e6352930e52493e1474c5467798e42114800e05384d276b8dd23a190be7978c823929e5a02791d13d7c5467798e4278785a67989156410a339069c54677984527879e3e169807a1219282518942639081a63ca8f1e8faa3b9069c54677984527879e3e169807a1219282518920649f94864b68f5e76b83f60669dca05b857215d987618386827949e6627f8e8e1ba84d2408800e7978e4a0694f5f1519de61149e1e169807a1219286511945a4a09462509927e52192da390816215c85761799e62455a3ba19f86827949dca27f80be1b984d20968dce3748f5e42f8b4232081ce0279e598eede62799a3226accf023d558771519de67879e3e169807a06083f6183819a772867a479419b052826606657f31519de61149e1e1699dd201e84864a094624cf927e) (ReplayFast.packedGroup 6 0x1b986f214690062b54aef1f584fe1b992de5188aee29f4dcb399a3ad2b5de5e46fa321081de1e184854677982061b986f213f851a4019df67978e9e410a42a79842072b58706787848279486121519de64b792d651894824a092164d2a43213f851a77d9e5e1198e9e100898e26191621f49e6613d867602c9e0e05582052b5c706787848279486120309e321519de61db9e6a1008ad64b594824ab934a263898645887d67999df619d90ba7834ad778786121519de61b986f213f851a401902a77d9e5e7998ea6246ce4e3ba4707787848279486120309e321519de621588427839e3e1c1867619c9e66772891a76b82c616a82662b5851a7978e9e372a3224248f2627e89161bc90724b58402458962252087024d289913c9c48279480c278c8856783870619d867224682c678785467799dae16a9dca0998ad61469e5e3a78dca7988e3a8c880722109e3e20f86121148f261bc92de5189282125875a2484f271519de6120870679480c278c8856783867224682c67879dae16a9dca0998ad61469e5e3a78dca7988e3a052807219d846a184845224f89423c984f620a80b21d682061259ade4864f277988e9e76b9b826e2880220191c27968ba62d595de3c99655470ce528d88ef1424d0725804f274628d821084dcb7729e520309e322159e0e11a884278f883e6e28f1e17893a615c803613d880210894792b5de1e1209e520309e322159e0e1c18672772891a76b82661519de601c85aa0b1884278f84522b5848e38e9e6217895e92b5de1e1209e520309e322159e0e1c18672772891a76b82660528546779807216a8676799884278f861249f928252194624b692061bb819e401a3224088b423c785e27978e4a3e2491b1209e520309e322159e0e1c1867219d846a2109e3e20f9e1e1519de68fe920e798a3223bf8e3a16b891a4a094625098f5a2d085de0b381d5246c48279480c278c8856783846a20fa3fa2109e3e4838df2378870619d891a7878546779851a3c99e5d246de1e1519de61209e520309e322159e0e11a883e8fe9e6216b8e3a2109e3e4838efe1c186768c885de18484522b5848a508875a52192da1ba89fa24647071209e520309e322159e0e11a884278f883e78786121519de61149df61f584fe1c19dca1a09e663a384ce4a49482507927a3729dae8fe920e7988efe38e85ae2b54dcb1519de613f80c278c845216a807290c848e1d6876a1db8e1e3919dd28ec9e691c1de1e1519de677d84fe0309e321209e521f5884278f8856783883e184845207880be1a984ca3ca92924a59482521927a470909290c87064839dae01c814a1238dca007520f11a81621778571424c46a1519de616aa43e0589dad2bbcdc636f84524a692ee133847e1c6486b4a69162518943e3ec44831519de621a9e0e907848121ac86a1519de619b9e1e13f9df5120c86a1519de6114848251892b678784fe77d868a1a1a3d1120c4824bb928221a8546779845278784fe1469df6797868a1a18e9e7999dca8de92c24d694322bb9e628ee914a79a8e4e3c9d0723ba4aef0309e321519de61148aee79a876e4208496002807a01c87227749dae2129e3e28787aa17d892d2bbc7fe1519de6114884e125875a9038a1e20a44834bb886a0309e321519de61148dc6390847e79a848277482da1c787221f4884a78f8a1e1eb8829120c5467798e4279a8e3a7988e46796886a1208dc218484520298f262d08b9676b814e15092be4fb920e0679e1e21a854677984fe099a3ca77d486b0309e321519de6114886a77d866e1a286867879e0e7999dca15f8f0e8de92b64b094624d6928250ca4321d6876a1db9dd279a8ad63878e468ec4ad70309e321519de690c876e79a876a7748452123805e020884e7969e628c88f2621bcb423d6486b18480c278c854677984528e49e0e21a9e6238e8f0a16597f21d6876a1db9dd279a886e1c08a7e51892b61508006003848e47484c929fc4524a0929a1238002132486f1519de61658e3a1149b826e2a3a661f92b6520946249e929a123805e000808201c84d21329e5a76b8e763a187d228a8e663288f262e49e5e29e83562dc83522bb8ad60e980520b8909121ae3927838546779a41e90d9e3e6df886e21a883e8e49e0e18480c278c854677984525fc987e1da876e5209dd279a927a29f884e12364378e49e0e0309e321519de61d7858e5fc5b7f90d97f21d68a1e24857f38e49e0e1519de690c97f249e9dca52086926df9e6590de3927838546779a41f15f9e1d8e4c0c278c8546779846a19f9e1e7998e8e8e49292520941e49ea41e16a85a616b9dae78f9e62219a3f9907de660309e321519de6114a4321d6875e78f8866287a436798a32238e8f023d6848e2d080829076437178891d90cc5467798452121848a017808201e807238e8e427969dd276b9e6279a8b963c963fb3c7816217985718fdc68e47a587361c927d8face5a3e44a7f1519de66e09b8a8fa41df11b8a7d075c1d6))) (q (q (ReplayFast.packedGroup 6 0x510cdba274a32d32bc33a32b51eb8d689be22888a61cf91e950fe31e016543330f8be950ace5612a53bb36e93b9504ccfa34293bb267a32d49cd35e49c531351c931148dd47248d53b751894554dccfd22f7535736d89ba45f8d82105533f44c912e386531f025834201181d94bccc7244b909d4bac65289252e731a8d9e32b52bb31a8cad329ca5632952b33928f854abcc6a329529b0b98745050cdb62788fd6461413f04f802205052933f78fe6386528339390d949bc72a228525f3f08fca386524b36e89aa0e4841548cc3d60828411486d35e4c752173c7856d47bd4a252751eb1588e19470d49252350bb1c08789424d3b63c9d4924de4dd351c93b9371c9c20e4a32d31fd3b652492312bbce9245e4a7f4fc926d281d49249248ff49794a249148fb0dea32d213c3d6105448f020848d1d0cd9e2958ca91c6c16219d965d1c1c10a4a4948247b46e73ab8eaa343453f3ca8ff1133d136132d10245f448338991123b34207590908e0158e19030c4663aba419005c46620a88063438eae6ac400b0309e321519de61149b826e29e1e1c1800a15e857e16b85aa1699e0e7989dae78f846a3c7a3fa05893a622088920049dd201e876a0b68016081849249e94824b98722420a3ea79a42076e29b827878546779800a16b9e6215f9e0e1699e3e15e846a3c793a616a9dae8fe88822248e1e3e440177878546779800a16b9e621469e5e15e9b8a6e0857e78385a678f846a3c793a616a9dae8fe88822248e4a3e4401302581d9002c70678786120309e321519de61148206132801277d800a797851a90c927a52092ae4b984821c880166238719120c4ca7878546779800a797851a90c9282518942649f94864b6927a52094364b992ae0049df61c1848279486120309e321148dd6374853e783867679990223ec86ea253a3862139dd1002c4ca1519de611486e60028e1e39484960209e59002c4ca1b987061d09dd213380c278c8546779845223e872200284963918e427969e6a1ee8dc923ec0c278c907e4209e6a21bc7ba43344cf787820613286e690c86e21339e3e0049df609686121519de611492f2511942a4ae884e3708496017800601c8c7e76b9e0e05881ca19d85e67998f02798484f132801277d8206096870678786121519de6114853e7838672772826676b809605881ca07385e62d09e6238e8f591d0de1e08184ca1b9a4321b8801277d8e9e1c1848279486120309e321519de6114807a0b69ac21259e6236f8dc237187224bc94463ba9442416874279946e7132801277d84827949e1e1339e3e27f8e9e1198206096870618480c278c8546779845249e928252094624ab92e64cf88fa23f86e62139dd20b683f68e1872276b87d241f8dd613d853e00880360109e0e0728552386484f1339e3e1c184ca1209e5278789fe4a094624cf88fe1b9928a4fb93720049df63a7854677991524539e6279a884e1ee8dca4378ef27968c7a2a88a263918a4d1c6de0e19c91e91b9ce4a393a3f279844cf0309e321339e6a42085467798e42132801277d8e9e11982061c19e1e2818e9e0309e321519de61149b826e287d220088061c691c24bc9e5a51180821b944cf132801277d8e9e1eb8e4e3ba84ca0049df6119820678784827949b8a0a4827a76b9dca1a380da799907213d916217d88064619905132c20678784ca77d846613387d221b8e9e281c4f603691e921bc0c278c8546779875e78f82060968706787848279486121149e5e1468e2e28192de4b5946252092824ab848e017800601c988e76b9e0e177872705881c9133c4ca77d80c278c8546779875e78f876e79a876a774875a1c19e1e1848452133884e396886e797851a38b848e49e928a52093ee4ab92e64dc8dca43390de7968e0241f8c7a289872629480162d0988e3e485e27834a07282a40121bce5a2138706787848279486121519de63a78eea3bc8dca437905a2a89e5a31e8a0a7998a263919162293898a4dd935a4d544cf1329df60309e321519de61db9e6a0819e1e1338e9e3938eea8fd9071133c5467799e6238e80c278c876e79a876a77487067878452797851a40e84ce51892824bb9412123805e00280821c99e5a3748a2a3998ca28f08ed1133de1e7989e5e40e8546779851a1209e5218492de28286e9132c0c278c8546779876e79a87067878482794861211487d613f84ca7978e2e3a18a7e13394624a492965099482521927a4ba848e002808221387267969e62375a41640e886d132c0c278c848279487d61519de61d79e3e1db9e6a1da9dd21d682060969e1e1849b826e28e4e28284ca79890de4338c9e422829276b85f6025a31e07244cb13f8e3a4108a7e1ba94624b7420778784827948a060814013787854677984fe0309e321209e521f58706184845290c927a52092924b984ca00487152b5c90249e46e74a18495081c706787848279486120309e321519de611482067728aee77d868e19c9e667838f0e14f92b252192da) (ReplayFast.packedGroup 6 0x4f664a73388d0a0ef64a3312907929cc09e29c51bb46e941d927cd7e2ea649b3998a79925ca8652864930878059923c42208bc22e08d8059459c0da459473f1cf909d922ce6e8ed64870808405920cd022fb647f277841591ec09e29d64773428415913cc369136473363830642d8c8d91bcd7a2eb646b44089de462646703b8b11918d38e494645f274a455916c03a0d0645744d917d914d39e49a636b02480862e94cd302581c92b3ccd28da8acd424c0460d04ad32b490923214f2357791792f6cf222f68b3d913ca8a2f8644b2cc8ba18ffca862f063f30248a718f9ce5a3e163a705681d952bc09e0764bbf52b8bbd4efd38e4ef63933628a3a8fc8c898e3c386016638735f8bed8ccc17e01650df3998a75434d0de37990d1796e31661c86f977ace2e8c55b870e182f16b0d1d64f94ad72b5871d63ed10245f58f33948a755cfc162076521f46e921d575cf2a15c54b302a8e6e12d54a32c78bbd524c08a0248ca9521c0d234354830288cb151ce3928e9533b38f98f9332cd22332445b116933951bd0f2796420711b8205518c61a8ff537330d937150ccdb250c448f391848d513c46a5cf544b11aa3e51cdce221cd54471159b8550dce3663c4bb311a8bb1508c50a77a445f117a385506c51257553f3116a38d4d7c4526b05167119a3311c7c45e1c7472311787211c5c45e1c544d311584d1136c45613645431168541292ca262924a4f2898a4d294ca262944c933198c91122c452122449711484952f0cda62f04c8f3198c8d321cc66321440736b840536acdaa4594bcf3698bcd2f2cda62f24bbf3698bbd2f1cda62f144931148491121c45212153374d793354c1d35e4c153df4fc93dd4f3d3f24f352574fc92554e0d3f24e051c751891c5488d46248851f351891f14f8d4864f85367521936549fd48649f540352194214e3d44e4e352ab51392a94f4d4724f453fb51c946d4bfd4724bf53d752493d54e2d4924e252fb52492f94b1d4924b153db52893d94c8d4a24c8535b4d694494fbd35a50653774d693754ebd3ee4eb52774fb927547dd3ee47d53f751194b14d3d4464d352275119225376d48237651bb52091b94fad48250d534b5209349376d3f637653e75008dd94f8d3fa3764d4b4f98d494f7d3ea35253db4f78d494f5d3e23524cd34f58cd14f4d3d233453cf4f68cd1473d3ce334401f473801d471d1c600764473a184d711584d51fdc79e42382ea1fd874d329cd2a3678ca5910c37a1054aef36d8aed8f0cd328f0484f36e884d4a6c46e4a64f9701f8f958dec45a8de592711999251c6c46a1c651e711a91e58d7c46a8d7634736da3458d0c46e8d04fff11a8ffd12dc46212d44b311884b129bca2a29b4a7b28a8a79427cc7242753a711a93a50bccc760bc44ab11884a912bc46212b44a711884a513dc46613d44fb11984f9159c46a15944f311984f113bc46613b44eb11984e932dcc6a32d4cab31a8ca932ccc6a32c4b3f28c8b3d29cca2a29c4a7728a8a752f8cdb22f84a9f28b8a9d15dc46a15d456b11a856915cc46a15c456f11a856d2f9cdb22f94bdf36c8bdd2facdb22fa4bef36c8bed462cdb6462517b36d9179460cdb6460475311b87511d5c46e1d5474f11b874d1d1c46e1d1474b11b87498c6c46e8c6441f36e841d104cdba104441736e841545fcdb645f518736d91854bcd0f64bc63fb11aa3f96aec46a6ae633736ea33590fc3760ef442336e842190eca8e3436437371882590cc222907c3da272841b36e8419906c08604c641703b83a1903c3661fa4aef43f8aed900ce963bc5d0376a9ed21449f3948ccdba48c54532b88d0d4dacc827404f273d694524da4acb2a18b5a2b28f264e263f73958eed8fcd0922b163d334990aa6e29ab36ac91158f2c20a08580596e2cd263669b8950ac46250a525b4d79259799cc4e79963c30de812e0ef63bb2789e1d4bbd4624bb63b3449896651563af0de8dba08882ce104811a04883d28d563a736d8fd245e91823409102279822a50c44cb36e89de132639336e8fd2089917a34094318d8c1be0164c8b3198c898cbca862b351d700793ee475632b3928e198c8c12e31382cd133cdb61335e6b0ef838220a53732a29371799cd3204b82d20b3815a076809e0258b0a798cd060ef523b8da92394f0d3f24f053935289391797c086072521711a9215796c97a7795e1f36d9e1d794cc66345831242c8d923234ca731a8ca51d0cc6a1d05e333b28d1e03f8a863018acd787cfd646048fb2748db623e5e0f36e88f977dcdba8cb5de712f87e9774cc368d252d351392d132bcc6a32b5b8b31983026e25dcb3568d5e2285daf3199b8b42a8c8d371cdba37144cf27184cd6e0c7aa20e5b7f2f5824d6acceda51a5907048811a016588f258987f0f397f31f9965f21696574c393275249325580c086074530b528930957acfde57753cb52893ca33455df43d90fe38654af52b939f513939d527cc4a2ea548f43ba32951ec61688854571c0a33d)) (q (ReplayFast.packedGroup 6 0xe489aa107675343b8eca445674f34b81220cd83bd9d2df0682b85c6891674715a8576058860d9bac0923948af229d66df175809a07665f3176a6c1846d86297c97b977bc46a119846e9b7a1ca846862686857935e48ec25bf4ebf5c18ebe5bf589f6278ebe6245dd777b851a14385227755def9ba851e1419ded9bae6ea777674383285be7c7673f39a87b6435673b9cea1e683b857e890673b9ce8582169a0999cee0be163a1b59cdcf2a94467339cca0ee7ce85aa89067339cc9f161699eb99ccc5be16ca0bd9cbcfd231590799cac08a04e4fdf43f84ee13d8fde9c76727141850e82b6723416a4299c7c03e01095dd9c6e71a9c7a0fe16da0e19c7c5a616ba2b19c6e0b289485c288d671739884ad9c4c67613b670f39a84a94c1d0b24c159036408702644670b3ca920d9c1c5ba87e530779483124f193061e36703829a112162a0c99bfdec684485ba83266fb652852e66c66f73ca85699bcc42a60566ef162a0659bac51281a66e767c9a721c09a39822e08a9b9a22e15fa0d99b9c58a165a0a99b8c0460d4608b875a1a216ba0899b7e6de186863e84c66df888861685466db8c7a66207266d74ab83519b4e6d27aa857e7c066d3164858682a66cf7b9a1a216aa0899b2e5ae0898ff59b1d0b26ac66c339884a99afc0960d466bb36581960fe51673a991653a5ce9644266b7460918643f933d9acc9ba8f24d3f34f93d108cc23a08c80599abc09e9aac15a07366a741e8bd641a66a30288cb59a7c0a202a8ca99a6cdee00b8e120d090ce4ae66973788ff59a4c4fa43f8ea6462668f3faa3459a2d08e9a1ce5a43340a74ab80a64ae66831d2909a425917d99fd0ce3998ca9029c0a60d0667b3f591864608ce243f8d5a32a92ba399933d99dcd060e38be299ccb3a016666f34a874199ac56e3ca8f1e41c666726e8a21995c9ba9956663025809e32a4bbf3ea8a862c78bbe36a63cb986a3c9997de020e7a0098f2e3ca8d5665b46399f58d5e61a107841a0e3a355995d9f646399f9994d5de461664f083821a0166543026a541992c9767f466470568249990d33e57ad17e57a918198fcc363f4907598ed136268917d8e4ced24e2d3ee4a3537b2a1a3922b1937a4e283ea2d6663735e8b9d98cc2ce0af8b7e3138a7198bc3da106662b25e9949989cce63418b11988ca9a0878be1987c5ae824661b0f4838610564df9378a49985cc4e0b466132688a21983d7be982d18e5f05b870f49b85981c3ce232912296d6603258836e52383ce97fd31a29f840597ec3864ee65f75b6918e5b5521b794921a52365f310996d197bc43e59b65eb61aa5e74639865978d0b2794831223187024f065df3b4810a976d1f6505541344d941245f65d72f58c59974c0860734bc72c78bc5973d66a4669675972c43e59865c735e91818e3c38e8e365c3267a5bf2438a2196ec22210665b71c08962597948d96cc99e28865af26c822210765ab3388ce64d565a73578d5a26ea476968c9ba45f659f26c841d966cce245f65973f59069964d0ee8f44acf3698a862b35ab33459ab2323548f0db948d963ca7e4c6658b0808bcb2f28405961d0b6816548f258948d960cc8e4f0d3c21e2657f7c78592870657b4f090b995dd0ae42a99e195cda764639a7995bda3e4639a417e3c63218d86267e3656b870911286d655f957a56e95aa1a616f9ee195bc57e16a85a67ba656b16385927c1655f957a0ae7a9859a821655f9579ea216ca08d959c57e16b85a687a65631638596891655f16185827ab655b15f85aa7bf65578939f1e166a1c1654ce6a12d547f51f9952260896e60659535ff8972654547f4f2896625f98014f2c976257897a60e4aaf5b6986a10c96752a9cc662a993b24f18eda4f291da51a83a22ab911532fc0a68ed4c9308a82cd2a9cc6632f8c9295583a248b91da4f2947e2a965572aa8abe4f2946644565533628c8d2bdcaf62b68d0d953ce9a3a58d0d952cd1a34496b9951c70258b6543398a541486d21a4f1654317c84b594fd9ee46699f994ecdba36d89f594ce53259b4c8b28e8c8958ad0b258a653743990ee69065335b48432618652f6c5918e6c7652b009856d746d6d610c98654efca3a4ef5d0b7469d5e712876e7425d1b94a9d1a1de9c4194ac7661d79c6d949c5e64856523266854a22953c34f0930142ec8ca42e56570d987e71c0896643ca3b259587e58e2e38a4b643573f591850d2c35600a8349947cc4a0b1651b05b8059512c16e51265173ca867615b63cf3c7a3cd2f2e4522f26513058856d943cc2e2f9650b268a5073f5a3452a9caa644565033f48bdd93fcd0a10844df137805993ed33e45e64f7396a4f33c58e194f9d3e65168a4993bc68e3fd64eb26b933e45f64e700884f5938d1a664e64df4dd928d936ce5e29d64d743b9115934e36e44564cf0f5823210464cb2a78d0d4efcd8a2d693be32164c744893d9930cdf643364bf2cc8bad92ed08a43364b705681c992cd13646264af2a28bdd92acb1e) (ReplayFast.packedGroup 6 0x280c95a2809bf23a7881613b4a031489b4e205a839256c0da20584e9211dbfa478895a5cc866228097fe21199263a78ea641d82b660089fe1c586369e158036de852275857ff5ff9cb69f9861665d57ff27f86261c5484735a8d662299c762119c85280c6622569bfa9e0816e9f7a82658348472118953280864b2548649280cdb636e871660b89826964663256973273a8db236da81e28099761989c2a72846636fea826198a80e73f57336fe8db636e89ee62185569e0a7dea0996175839c7a6da850270f560f58384fe1429b59583db5e1459c2d256c45e256988636e8db627c845e6f89bfa1ff9bd6a0984fe6f451e31178db236e824e6f88a126fe845e36e8db20939be265d86ba1af9635256dbe26fb89fe2568716189983a9e99bd51c5cdb636e997e659872a1c5495b6fb8d6a3599bde229861a659494f36d894e6cc8db646b9aa5253d1924659a99250d6162508f9e661494336c8dba583980e07c998924fcf023d647171c5980625397fd1c5c95a25f9955192cdb636e864a65c895a600464b36d8dba24f8942604445f1178d6a3599732229864a1c591e273a471711797321928d6a35988a61c591e3136884b36d8dba51f98129ed99611c5c45e6fe9d1e1c59c8613f9c4e1ed88491c5c45e5cc9cb67479bfa15e91e275aa37a4ad92ee1c5884b4539d711c5c75a1ed9c4e1ee879e14685167079d0ea0f82da21287d21c551e37479bfa36c8db6a0391e275991561ed9d71192c64a18c861e72d464b73a864a728573311781e26fea826a03983a285526f46599a5285cdb6669918e66744db205872a1369cea7398a02659472b35a8d6649b44db65d8a0a9f9445f6fe8db636e973227c89ee62187d220f872a1ffa826a02a7a2a06845e71e9c92285863a65d445f117862a2859975117c0be1d69cde73fa8061978e8e1ee84da70492968dc845da06dc4a73984fe720681372391567255d83760915676367e303384f15cce832a069bfa36d8dba205882227da836155a7e21ee97327399c1284683ee98257335cca526a1084fe1468516a0fa811a10dc4a4549c615cccdb636ea8426ea9c4a5cc9c69a10cdb636e84fe1468516a0f9c927209bb25ccc63a0fca11a4639731a0fc4ee13a8e9e0339b919f8dd96a01863a9f8683b03384e9a0dcd6a35985fa22a879ea0181e29f1a7e336d8dba846918e6695d97753914e76567c79f1a7e1a0ccd6a3598db636ea826a0bc8161e588aa27d445b2128459a09c5daa09682b033a8233a784f1757e822757914a7516827a099d4645287b675768271eda823454914e764681f4549cf9a06dbfa35a8d6636d8dba20589f6a0387961ed88aa176a7a29e9a812a05850ea01e806739681774d914e76368137209152723680fa0385fe9e8a7a6a02680f36c8db69ec91e2a02e80aa039c2e1469c89a03c50e13f9c5da02dc3e73d850671e68074539d055f9d8ea46398e55f5d7e65f567f370b862e71a658708098d95f9cdb236e81f607b97e570ac63e96191e271e5bfb70aa7fd685d1d29ef583b60e9a1618d8661685e7f273a583b6fe9d6a18c9cfd60acdba610581b11195e110ec43a10b95c1252cdba252895a2538942606494b36d8dba2529a1624f9829252cdb636e89362529839a00c04238667ff62e8dba5fa842e5c067fb25f896660b596736d8dba659980625c997d9e0c6729e0598f02e998d9fdc962696466318486621969be29e09c799fcc61218e862e6fba782721495725a896e613495336d8dba255895224e9839135c0ba13567ef36d919e9fad1aa6cf67e72859d1d9f8dcd61879bf99e5cdb236e815a9e567df36c8dba9f6c0c609567d73c385419e5c2ae9e567d303182499f3d0229f2ce7a3b467c736c8dba184862218b863a71d9bde036815a0954ca33288cbd9f0c7fe27c67bf02f865e663588736d8dba62189f19eec0ce01667b725899719ecce9236c8db63c5905a3fb67af2bf8c55663ce8e134588762189ed585cdb236d8dba604998e07c961551fcdb636e947d9eacf6e3865c2b2089c299e9cdb236d8f2a3a990019e8cdb236d8f2a3a490019e7c16e3ff588735a8d661ca88a95f5cdb236e97d607c98859e6ced24fb92a59e5c0c60915c2b70aa78f9e397019e4d7ea5a7843257d678f109969d70acdba5fa5c2770a9156709678b3a999259e0cdb236ea7819e1c61236c8dba18686327359bfa9e0c16e0368255961dcea728864e73f47e30c4a5851f7c7e233387dd9dfc16e19c856d9dec0668c5677738ea76e9dcddba3d6639339ea3918e2c14e8e2639338ba3929db64ef3c58ea64178bd693b676f01ca3159dacaea8e0638b3c386221bba38a15067671a0856d620d8820674dbf36f8dce3d651fb4dd91f99d8c14e185854196ec9b296e480f342917a45f8ea61a2880e13e675f423874d9aac0860aba6a96adcbfa3009ab59d6ca662e7605f2bc8e520248a7977ac57a809a04681785ee17d9fee7a480721469de905ac2e205a80599a4c0da9a46757)))) (q (q (q (ReplayFast.packedGroup 6 0x948875a7179d3675887b26139c2217685f2604581f255874220888161f1845e6fe981e11c851a60a584f76094d560ae80a03384f63a99d86288a81640a866e6cb85fa41d80860ae8131607dbfa1f187422058472146982a13f89562088dba2549c96453981e60ed86660dc4265b5582ba06895274d49571d088161f19bfa1ed982a739a81a7128952255582b6fe874220587b61ee982a60b83ee607582f6ff84fe1469c022549c21607c7422088dba607582b1ee87422088dba609dc120fb981f84697be36da609604dcc65189bc5603c2920fc95c1601d15653558032bf8135535cdb636e94d66849a7e25f9835535cdb636e94d6693896261b54d725c896660954d37098d4e3588a2a2eb94d67649bce75e8b560fd94d1535ca2a4559bca75d83f632094d55ccd5e6610474325687426a78db64639aa559fd82a5df95e710996b551fcdfa13980594f2dc3e6da851e73d51e3712914e71b4b1b9ec89ee1a78ad73a784f5285ccf63368e9e4198b0a3bc49ef03380c61a7495b36da7ee1d091966ce49571469d35137c54e13747c724589121f18a0e36d982a6a98972694494b36d8dba25289569fea7f661349572528db636e981e6888972681484b1e488111f1c916255884a2859bbe17d9cfa256884a6ef85de72885f673e87a670f845e6fe857a1d689ee74186861a287c66f89cfe70491e28de4a1725587a62448dba36d891627a9bfa2b58b1a28551e34ad9ade4d74b1b6fe84fe212891236e8db624589ea1ff9bb225685f67234ad7255884a1e989166ea85f6718895a25587a6244891636e8db627a8a166fe484b1e9891236e8db624589ea6fe884a285c7fe27b4a030fa8199212c7a62448dba36d891627a87d26fe857a1d687aa1e487fea028a0270f9c1273780723908849280d0a23538cda4ae89166fe857a1d6960e8178a0201c8e4213f849671f9c0249e90820b689021c74a034288d4e33692ba6ff9c5228683ea320977927bc7ae71b9d0613f9c95256d14a1d0495725587a671349576fe857a1d687aa1e487ae7079d0e75c807a42082da390849649e89021c787d273a851a13f85167589c866de89533a7894f03384f5136cf0a150445f11789162449bfa15e875a1e987aa1e487ae136997636e980a10b9721136cdba36d89ee13687d22119c4e75c9c1e7438e4201e884b42082da2b58495211cdba1928846260896e60b484736d8dba613896a69644db36e8db627b84da4f2947e1929a21136dc4e75c9c1e7438e4201e90820b6849649e89021c784be721855613a944e75a80da72d86526fb445f6fe8d6a359845e136884a21189521af86c21e5895615584ee13a894e3a780da033980294e88aa17585da0af906a59f495721287b225488461179bfa68f84be7209c020fb97bd253c636155a785211c816211484b1369bfa1c5960e21284fea039c92253895311799a1253c63a1889bd62809c75212dbfa1368716a03845e9fc99a11c5c71613b84ea3a780ce2129c5e250c5226d6484b1468516a0f471720587fe1ca8716713851a1459d62a0a9b79136c4da211c45e1d0daa29fb9b351c5cdb636e864a25489561c544db13688161179bfa73f855671e9a3e12f99a1155cea613b44db205845e6fe8f9a1369a3e668855612f9ca271e84ee13a8e9e0339cf641a9b6a176851e70f455719486462569c79136c8161368556406900e4099cf673e9cf23bd8e4a90a8c46198cdf23e0455736d9b321558faa666455736c9afd136cdb236e824e6f884da1979c7a13b84ea3a780ce73d9b6a406826e2c695e5136cdb2250445f6fe845e1368846155866225691e2336a806a078ef639387ba90a8df237d8f821d090c9155c45e6fe8556256884a253a832583a7969f7816e17e4a0305ba7dd253c84a6fe845e155895a6f584fea0c9bd1212dbfa11784da155895a36c8db62118ffa35a8d662058a022539bd67e384fe2129bd21e588a1280cdb236d8ffa7218a1675a494f6fe845e13685562568db236d88463fe98061559bfa117895a2058d6a359884a22888a605ba7de1e5960d155c4da211894d136c45e6fa9ce66039732747855628084d9603dce61179bea6fe8816155a832a0697ff03684e9155dbfa35a8d667478a0221288a222985561e5a7829f7960d280c6261869c829e09cad211c45e6fe8d6a35988462568a025ff9bd613f9bd22058796a0c9bee228862621257ff2809bfa11788462568d6a35997fea02980e2058796a0c88a2600884a1899b5e1489c89603dbfaa02849e1268dba36c824e9e5a7de03182b605b86063de8cf63538cda20887b61ec813a4aea3b62c157ff36e884635a8d6636d97fe9e5a7de05b85faa0b8a21601c62618d9c915ffdbfa11788462568a02583875a35a8d6620587961ed87b2a099d5e22aa7b217ca53a7658a1671d9c8670094626ec4a1718b8a15280dbfa11788462569c7a5ff9b6a1408a0270f57ff1179be29e5a7de05b8a0217e51e3a028a031eda805256ca022569be1) (ReplayFast.packedGroup 6 0x5a8494b8fe86a11cad4fa1ca85a61709cf91cadc3e16d9c611c5e7fe27a872a256997e33f8cda59f89560ef982e1c5a81a0fb977d1c5c00a256991665f8f9e33d967e3368cfe25583be0ae9812046a796021872a252982a9ff89ea6218db21c584f63a9947e058997253b9961255c3ae9ff800a256991665f872a25296161e689553e7c00a256991627aa7fe1b4963527ac00a256991665f8cf61d68db236d9ce670f858e1709ca273e8162949861227a866e19e867e71e9be273f8e8e02f955a6da961601998c262d84d23e78bba4a598be604927e419849238b9cf5556c00a256991665f8cf670f9ce61639ca205885c273ea52627a867e73f867a6f88db236e955a5f898b607c8bba57c82ba604555b002895a645997e33d9c3e739858e72881621709cfa94989ea19f9cfe19e9be219b8db2a02955a6048b8a0aea7ad556c95a36c94ef2ee9a8927ac00a256991665f8cf670f9ce61639ca2058872a252988635a8d66228998a1cc94ee27a967e33f8cda641879a0ef49eb002895a645997e1ca894a3598d6a2288cf670f9ce61639ca205889e9472c09e39791c927ac95a002991665f89ea33d8cfe336879a79783bd1cac00a256991665f8cf65569ce670f858e1709ca21ca9cf9556c00a256991665f8cf65569c4a16085b670d872a718555b002895a645997e33d85a615f94fa72b872b058a5268fe89be1ca552b3049a8127acdba610963610c96b5252cdb636e89ea252998953bcdb636e955a53b897e54a598b7139d1e1699ce9604d81271559873f38fc6386597f002895a1ed997e12b8e627579aa165fc7b2256808e33f8cda0ef967d658d9626f759737539cd61639c69658dbea163859e1669bd26fd94d66e75957008802609554d3159856a00994d1646c162949588735a8d6611b846a22a586f3cd8e19613dc3e73e8596728541b115941960acd6a33f87320bc582703381314f2ccfe33683bd250c9424f2581f37c856d255cd6a3598db636e88a222a87fe255581373c85a674b580f0ae81c9601c46a15c8e06016563f15f9c49583c02e07654fb7519ce616b9c49535c09a9c554d337884ad533c1621595463395809a12b495b27e8959480c4425a551e31ff8f8b3a784ed1c8d0821c84cf733d9bbe6f085a66ea4cf733d9c3e16c9c4933dc5aa16f9ce5326ce4e3bc4b1b54094fe6414a1728e8bf62d649f339587c5255c66e27c47c702384ad117cdf23e2445b161a3890fccb56646400b1f187422889bfa00287b60fc845a583874220589423a784f603680360088e4e3ba87c6117866e17f85fa3de90660b381cd116c00a1ee874220887c636e9826739400b1f18742208800aa019461002c3f21d087c61179bfa255800a17e960e083c66e288400b25583f21d088161f1845e6fe8d6a3598cfa33f8d4e3368462126849e1e587b242782f24ae820e6dd850a1489c8274d85523a7800a181420f35a8d4e25587c61ec8cda4ae8cfe1e582f233e8d66427849e126846211c83f21d08822205845e1849bfa1d6845a15486060028e9e534947e1a1820e60485226039b49002cdb233d8cda13d80420368e1a3da8f6e90aa3b62c482be314963e002852275f4553154854e51f8a15116c9fa11685da2c6850aa0494612c6db9a6e59156518445b2c6850a6d29b666db845a6d44b1b71d9bb271f845a700495725587c67579201285e80213d49570fc87422059bfa3598cfa3538cda17c960e11989423a78e4a13d8eea00880422858f6a3de8e1a8ed909e1e692b9250c9426e48516717494314689410fcc742208946225583f21f1a8050fcc9561d088222058d6a1f1845e33f981e326920275791e29ec85f2118849a1e587b217682f22c689ee04c820e01694de0fc9c1a0fa9bc10fcc3f20fb9ba1480c7422089461326c7422089462255874232694ce20580ce13d845e1a1920260787c675791e21ec94d3119845e35a8d6233f849a1e585f20bc817e51f54cf1f187422089bfa36ea11a518a816143911272554635ef8dba60e52031f18d661d088221179bfa33d8cfa36e846a154866e19fa80a3ac849e1e585da4279d5e38694ce539842653e4c9b60789561d08822205845e6fe8d6a33f981214394623269c4e4809c85518c74220888161f1845e35a8cfe7129c82480c46212687961ec80ce0bc84f660a854e51f4c9b60789561d088163598d6a1f1845e9488c9a9e592021a586a203392ef3a984f5480c5d61799c6e6019c61326dbfa255981e604850e1d0881627e87c6117861215e946211a854e534a80a6ea80ce9e0867613d9bd271a8dfa09990221bc92de4b692ee48094d61e6982e01b8c99535dc6e1d687ce710808a420884201682d61c854d3117854e11a89561d088163598d6a1f1a52233f8d4e336849a1e587b217692ba0bc94d6a0494d29ee54631d0882220587c6117875a35a8cfe17e846212687961ec82f260a9c026ec946271d582b03384f604c8ea651f820e1a858131d088163598d6a1f1845e)) (q (ReplayFast.packedGroup 6 0x30acb2a30aa4ada1fd10226b9185940cb2a30ba501a1ecee22c1687730fa50150fccf20df943da1ccf9a1a7686f4bc925da1ae5fe779686700b80520d068638c781d9a17db4e45f46674b48665a16ce5e8ed685762e847666f68530198e3a124684f0288351a12c67a0ab85f9a11d35a4a950df32a90de4ae543b50094391ccc32a1cc68430af82d230e8255a0fc54a1a5678734c83369e1683711b846620468330af82d20788bf22f0682f142998d9d9cc469d9682b3de860da09ce523ba681f06083f9a05c0da13d68137078059779c36e25d9de58cbce5e39692ad48ec3a248ea32da03c7aa1eb92b9a01c36e10168033c793a59ffc0c60b267fb4bf9329331ccc610167f703180599fccd323118b159fbc1ba6f367e76f4a7df3138b099f1c3ce0db964e4c2932210187ea21781e212e852a1a767bb31282d19edc54a17e47330f787319eccb7e29c67af0469c220b267a73128ba5430ca6632d509f430909d9e8cc4a0b253df4f793319e5c0da09067872989492998a69e02b67833409179925cbf69255d673639d659dde6065d6676707082d19d8cb2e1588f359cbc15a0b467234348d7a356a4ba2998e5a2e7671723697758f6ccaa8f692b99c4cc4e41e6707152860110dc4365a3670328e8d163628c8590ee67295d99f5441d10690e66df1759c95271d102271a4b129bce5e29b4a8b2a28c3a6f366731d6a57642c9b19985cf322cf65072ff8b598afccc64f55b278af8b567cd594742b90aa6515a03273a505679db266799a01069ca2e069660b3978e4a2c165b744089da0d565634409179949d3d64984ee73928ee5044cb1e044470750680ba1c146af62286ae61e652343f9189931caf63bc5c2b2fe820270a64532fe8202101a45270a54a32c793924f68cc25285c833f49c81930cde23dd85761806493377a4c1922cdea38390cd6c9d9e642c9b2591fc6e613d647337a8dfa3ba4663377866190fcdfa383910a5e4596337e8a2e3818a32658642f37b8dfe3ba638b3778cbd8dec15a8b363739819a318b3c0c609062af04ba6158aac0aa92262633c785757e3d05e45e4d4b4f48d493cfcde23cf5e631ec9e5f02884b177ecafe3bd4c9330e8c9176bc67a4795cc70289cc5336ccda4ab5d970b98751764e54e90a5d8713a84ee03886e51b6cf4e1b6818e7c65d8305e85752f6ca922f65d7f6ae8d8575ecf1e15c497f25f89722589a4125fda7a25f9a0975dd0063b0989d63ccae663c5d6b0b9879a1d35d673459dad757ce6212c5d1f393a4c23ba5d0f3788e024335d07031813163ec9ae63e5cff440918573eccda3615cf73968e5e32d5bcb36b9bc973ccd163479ac5737e60662b5cd73c78569731ce6212d5cb708782cd72bc22a8d25c9705881d1084c2129245c933748d49723c22a0b25c8b5998b0d721ce6a12c5c8330f8be52cdcfd22cd5c7f3f6822a2f9537326b8a213c8c16e1a94b374dca63e35e8b363b88f2171ec9a28d15c773da8e1971be72e41a44df1a984de1a85c6b0338135717db765085c5739a90cd679d0aa42b99e5714c8c2710c52e2175c2f52483bd70acfa22f15c2700880260905a978309b7a86e59c767190ae42a99b9671d9c642c9a955e4ca2e31b8d0d3afd7923b28ebd708c1ae06e8059707cd2e0cba43d706cbf65e95c1310e96e5700ca9a31447331cc82f16ffccd633c83bd6fee7026fe85ae15fa2196fee286165a1c16fddf1e3209e896fcdbf216e85868805bf389885a286b5bef3788df23bc42f30dd82f103ac37e03a5be3161a7056f7e23a8938c828085bd78aca2aa2d2a2ad6f4ccde7985a7f2a480e9688c12e69f9a216f3cb162c28e528ed565b031808604d41173058bfa59641133198d8a4f5400304480020455bcb0f3a4c56f1c37e04783bd6ecc9ca77d5ba344090f61d35b9f0e489d61075b9b35f8411322cd8a322444b11295c16e5c5c69dd59670f3a5b5579c42e579484721199656e4c5869d84fdf4408fdd504c9d25045b7b15fa561211c6122115b773a4a7216dbcea69c4480f038880d6dac1629b75b670e4a47d6d7cd1a91c537336d9371123c452123543701d94352ecc6762ec5b5b0de93b96d4cbea2f98a9a99c5b4f43f90f64cf925e4604bdb31aa42d05ccd8605c8bd96d2c3da1045a7f37e8dea3bc98863ba5a5b8b3a2ee2d59f45693ca2a3838dea34b8caa4ab833a43359633fc8bed621cc4e65854237759886508a07a1459df9688ca2a28b8d322c45a13537842a52e5a0741982ba775a739222c88a361598b49683f965fd4ee28859739d185fd60bd10260b596328a8a2e630c12e34c8b0962fcc3e62dca3228ba501621ddd6788a0be140a14160bc382343582b386967e5615813531842653757e72668a2159fd1a65644b3b0848b3a2f8563f273a45557cc16e3caa765556e7c67289cfe1949be153ed4fa5569cae1699c35556c58258f54fb7399c3e1639ca153bc162949899a8fe547f36d8f9f5f998ed27acdf23e1495b00d81c9255c426) (ReplayFast.packedGroup 6 0xaca86a2c590723daa89123fcc9204ba766707975606081ba06b81a670888460bd833a0df881e72d9de634ca93296f899a2689252313a3222c58b0a07880da3b88a3690488fd494c36ea419b0d3f7cfde1a8514768a99da6bba6064639a626bc8cbb243a6112d6c12e34c9a2e2c78b5a2d78a369f7a3512d8dde6324812e70797567089cb634c88460ce81ba06b81a60dfa93220782f6060a7662fc82ce2c58b0a078a64e0368a369048a5e23fc8fe6689a3e63a97be25da8ba0db83c697f48ff2d898a6622989a5c0836e25d83c636688f210188fe0fe4b633ad8dae31a96162f6a54e4388eea6d3975a68b99ae68a83c636688f22c790ae0fe924649392524fe938e4458b6232e91464f65b4f6d39af65c8994a24388f242ba172793850a8935b4f0db8976a2e931a29f840646383c65f0a9162689b4d779cc9204b9c1e5d59c2234c88460ce81ba06b81a60dfa9322078c6a9d99de6a4da88a2fc82ce2c280da9049822605980a61997ea12f90ae852a0821459dfda22c12e2118d325d38c4e8c88b0a036a412608981660298665fa90ae12fa18d72dcc3a72d5de796ba64e8c8974d324cd3204b9c1e5d59c22211833a06e81ae069837ea4c82f69d99de696b8c9299382ce8c88bf261881826cd9b025ee9aea67c9b2a0f18d9a2c788f23d18b5e918e4620fe5de72078c6a04b8d32a4d98627799d8613b8e9e25098e5779c37e04b9a7e07898e668e9616a22999e0db8976779931a29f84060f197b9a4dcdba0859d8603a691b76184ee3a789415d5c12e707a76634ca2ae0af82d230e8822a46a64ea4d88b22438a1e8f2a93e618881e2089a3a04b82d230e82be078a2ae9d9836e5d5693f20781e2a1a974da4ee90e1806937a26816e069a9321838f1e3e08a5e198a42a2c4693359984b23958b11a1ae926a4890eea4b83c6a1a91a66c3d9a225d9b0da1ad99a6388976a1a692f5efa92b46997b5a49c36ea48d9aa68f691f05b8575a46c12e34c8a629d3833632c9d1e989571b5c6a9160f19af625d9b0e469a45367ba60269b5b0f6cb9b069149aed6bdd96a652a606668571b656971a25a9a0966ad1a668d57575d5995e683896a5c657575d5996e66a975325897515d5c9765d59b0e5f49af66d0975f0f1a4515d5da725d4d1220f39e5e49893269b988595d3d866469985d5c6d71a0f1995a68b9a2a9149a355c6d7565c697525d7974e0f3a451a45d7429809769a44d8ee46698e1a43d61676494211abc6ae1ae86ce63d690b27483da915a34634295f210851fb38a8abe00091fa292690746391a66cc6903757860612968ff34599e1a3ed9ce67c68f3023a8eb39584b1995c0a2930617b46999f5673c81e673a656a3e98fe66b9b5a66c9522549837a1058d82357884e62699f699691a667e99eea178efa3dd994aa3c895e84ea17a1af914a587a17e085a8ea4346123257a121a3ec57a6d6a8f724a8a21a3cd9ae65284be6265d7705b8565673c81e75d99cda3bcc7631a835175dc0da4599b5a0de8dba13d84ea3a7a5ae1a1823e41d906a1058a2235d86e634c8c563de8929673c81e459837aa3b86861058d82460a53d627dd766278eca67368ef036881e13a5c2f34b833670b68eb34b9b5a0dea74e207805a0f4832e0bc92ba4238749a39c37a48c84120b383d26415e5f0f3836e25884051f2c7ca79768e338a941a29293664a54a4f391927e4d98a4e12464ff93f860e76b85f993fc0a275784b21818de205b867a15d5fa7009824916fc5be7e9417305ca4fda37d0aa4454f2315a8f2215c4caf34b8cada36cf2e15c667f34b8d9e99f92e5a35c03613c5c871ed9c85a34c51a9db68cf02f862a134674b033813916fe8ce16f85a616a9f3d16fe8ce7c685be9d268cf17085c616b9f057e9e8ce7e99ea6172a7497e9c5b67e968cf8309ebe16ca0f1a32cc821e099d5a31c6e693268c326689be20b521f3cb85690c6d21e0c668bf0b88341436cc6a31c90d9a2ed0ee77968b7133910215d8f2e45e68b33418411a2bce4a3bc4d473518405a2ac37a10768a744d91799d4ce4e9248ef1293c3062935e1f0188e222d59d832af8a49306da823069a993cccf3215b5bc700d857500fc03e0128241112c442112565b347a7513bec9b6787473b0f787391cfd0fa1cf4c8b3448c89221c2ae596484734c9bc5192c64a211480b3cc9d81077c80a19b88860778efa15d455311985512a9cd222a966db31aa6d99a6c0529a64bbf2fd8bbd99dc38699d4ad33448ad193ad10293a4acb2fd8ac9a28c9b67878fd60d5913241c8f7257764839209185a27cf7241e64b3273a4b1a26c60675785f97e9c5ba7ab50c339690d912dd95243084b579fde7e0a29fa5a25cc7631c874da20cc320b151eb26fa88247a68933b88ede386594f42c994da23d1024b98a66339a8364cf650f3f4a50da22d0e22f64b2b2eb8ba62ca8c5d1cec73a0bc68872ca8be54dbd2264db44e31388699943cb2a9434a6b29a8ca9a20c4e21a964af4d9940d))) (q (ReplayFast.packedGroup 6 0x2438a22268899a24c82ea0949b5a688881e2088b62154812e9d98d3206e81ae6ac8a8a0d488460e98fde0958c760b8a3223fe8a9221488aa35990d22d69d5e12c8e562b6986268e9b026ba97ba6679b2a0db975d2b6e43aa4b8ada51d88f26cb4b5ba4385fd214c55a2239b6a2cf8da22144a93a4498e5214cd864349d09211c02200e835221142eb02b890e688881e2088b62154812e9d98d320ba885221183be0dd874e3798df63808b5a599a3b617ea7b60099145214c12e1548b622089a220ba82d230e82be8ab80ae2439b5a207a76634c82e68c68de637d8eea32f8b122a4835200980a29ed82550bac1ba2149ab1094c0ae2439b5a2078822154812e9d98d32288989a66b99f2678a8fe605899a26890ee3198dae0db994aa2e931a4f38a8294f8c4e9fba2ad02bda222088b6215480ae06e9ab20e983520b882ea67c825260599ce104425320882ea04ba76615480ae06e881e66b99f243ba8fe094a17a67b425366b836e6788c6604b8d322a299de3698c4e8c89bce0788a8209497190bacd3204ba766154881e2d89a2202b9ab206e88220d4803a3f783a60bd818245082ea362a5ae8f28a1e46d975668e9a729b997ba4e3999d46dda2a5e79a625d49981362c81e154812e9d98d8a6ba9a2a5e79856698921a6b84d8b02b81ba20885522d89a226ac83520b582f604ba766060914234c8a8a20789fa662986268e957a6c0958269ca6e66c597ba4a683ce2c78c6636288c645783fa491924e5939bca4bf9e5e46d878607f81fa4fd847a007598b0bd8182662985a68c97ae69a83ce5238d9623183fa4959319662cd3204ba76606e835200e8fde0bd8a8a06b90b2345998a9548a224ec8eda78685de4c2939251a9dd668da4d6445869a68fa5363f599a96acc12e34c88460ef8376708598b42c8d169548eda51a93b24e4930a362812e34c8a8a0d4803a3f79a3626da5366ac8eb63b09dd66629d5e9c45a37095a3226628ec2935982268b9c2a656598b6179a6e5239a355d5cd3204b82ea8f0837a96ba6b20d4a53600e82e23f784120ac975636290b26ac8eb67229dd55d5da325eb9a6a66497531c0938f23184be853529b68e9a726ce8c925ee514320898de63498e65c0989a62b8d8a0c49e5223183ca66293c50bac7464a682ea0ef497f618985e466986902bc12e0b48c3a0af81e28ab9a2220788222d885529d98d3225fa3c22119bd20ef9bfe9298da233f83764e380ae599a932128a6260098b5a0f9a84237c8df63a48b3e361914226d91855c6d9ae79799b102bc0ae50884f613a8672198860102bcae649480ae94686014e3d7ea6c398e525fc12e0afa2ae688881e2088b62154a76634c83a625f821696b820a3f7938e287a3ca91080a235d971aa4e974f63898e646998e95c6d0d217885763ff8de237c8eea50898e2639a43a51d538f082a4fe8f280a217ea262183497f25f812e20882be93f8a213f7c4f68e28fdd2b6dd56793a24e148850a8b9a17295384f525fc12e0b48c3a0af81e28ab881e208a76622c938e5d3897ea49971925fc822207812e0af81e20b4a2ae22c938e9d9974e6c3855290e8a1e0e990d234c821a25f9752028a9322b6a9229148ec25d5a2f525fc0c213d8eaa3a9897d5d4c1e26c394222b997516c3d8a66269a7f98098ad5d4e43a43481e249486021a09752a48975791489624699a755d4e2fe8bea25a795a2f285f9f4e840900e3c0850a2d59b9525fd18625f9d6e75c8d0d4e3d8626cd9a3a5d49a71494c66290a514704ba8426d685753f7c0c213d8e9e2c44dff05ba899324c36e1f94b63154812e9d98d3237b8dfe00b80528ed88222d683520ef4b5b04b8d32341a6269f78ee9154cb5a8c881e2154846611b957e53f94da208881e54895322d894f26d6837a96b953e54588c61c084be77b8a1e8534b6311a846e98083c60db953e243889a268893226695961019516963946d2d6c12e15484621198dfe37b94fe3ba9421154da2215449f7550953a5619592549a60653d455304b9c1e5d59c2220788460ce81ba06b81a69d98d323249de62d885525d697be5d0970298190ae5da88fe5c8a92e12f8c4e8c88b0a036a41286348ff24397e5154dde60f1812e9d99c1e5d5818206e81ae0699c2221182f60ce881e72d8c922d89146365855268f99ae2d688f29184553779836e04ba7665d581827079c2221182f60ce881e3249cb64518d960f188fe27d85526bd897628888b20fe9246593930a101a8ba961455304ba7665d581827079c2221182f60ce837e2078c9277981ba06b81a672d8b6245183c623f89f60db90ee3658d32993a32203a84ba4948db62f685522978b1239392ae3568a2246088b23e683fa491930a4e487ea10089622f19a65154d0f61548fdd494c36e49449f704b9c1e5d59c22211833a779836e32481ba27da64e26da322494e572a41a53e1f99b3d27dc12e7079c220df83fe72d881e06e81ae0698c6a9d98d3294e89f62f69d8645d90f669f81e2) (ReplayFast.packedGroup 0 0x2eb0098dfd094c0ae))))
set_option maxRecDepth 524288 in
private def tab0 : List (Nat × Nat) := [(0,9293627408785417),(2,58550957),(4,14041897835146),(5,2051487104196291415702),(7,7172055114212445188),(15,11979107934351),(41,4403268670215762066),(43,7085346658792081),(48,52260007),(58,6977933679333511),(68,7516303142908893722),(69,14175569224269),(79,26883465353),(80,17556547395231),(90,3500503850672786564),(92,605631542721451687497252506),(102,4829585862192536068),(105,7085755747341444),(117,27425579149),(119,25682597543),(129,8636282449259699),(131,13288137905831),(132,3735817411837107844),(139,3500961729889246852),(140,3735817413582200452),(147,14179607584911),(148,7085344908714637),(186,6627054715738251),(188,12252776573075),(198,203411527983025379720301572),(210,28501422229),(213,17556547402927),(252,1885176834432374691853),(257,10066995192540174),(259,3446882592060413062),(260,21381065870),(261,25543128214),(262,25543128206),(263,25543126158),(264,13078081645710),(269,20418149916),(270,37782047),(274,37782041),(278,2021521471400058893),(279,8460566881474732),(288,12674429190720552),(289,10277415978813956),(290,10280715588489253),(291,20075359784997),(292,10280715587439108),(293,10280715588487684),(297,24204364420),(298,30648916133),(299,30646815364),(300,30648912516),(301,2032986140179483142276),(306,34291150495),(307,66942647),(308,10351220965264902),(309,10351222039006729),(310,10492439491008010),(311,576366584977731303340842116),(312,8389780305698474),(314,24473325190),(315,30917876903),(316,30915776134),(317,30917873286),(318,15829952974470),(334,5840788570236004868),(335,8953355323399339),(336,10492233332577802),(337,14315832778760),(340,7508109819196049),(341,32125836455),(345,12805221734026),(346,16105367754923),(347,16103756617354),(348,16105367230090),(349,16105367754378),(367,16243072505901),(402,15350261963839),(408,32274501324),(409,7659993914521965582),(427,23399006769),(438,8313147726518801),(441,8142874722520726),(449,969752721797568008708),(453,29980981429),(454,16447085301389),(455,10774259140945426),(456,10774465836246546),(457,11842739051140),(458,16247776430125),(460,25146241683),(461,12815647582245420),(462,12875144177811),(463,17212682106551),(464,114368),(465,12806297577106),(466,16655125670067),(467,16654588274322),(468,16655125145234),(469,16655125669522),(488,49629837),(497,30646815369),(498,32943196821),(503,21311373730854),(504,2253930728597795400221),(505,4472477100292630),(509,64317079),(514,27295046827),(515,34291142295),(529,14595554095751),(530,4438240076619926678),(531,25543126155),(538,5318195852086902318),(539,32946899093),(541,12389946041485),(545,26881104521),(546,2309849960702910756523),(548,4511953607518925965),(550,13081982624938),(551,172869),(574,34274623129),(575,25953132205),(576,199475),(582,32946377446),(591,6561189349643294764),(592,15972892217385),(594,4295778623152790669),(595,30917873289),(596,31320526473),(597,11840162643485),(598,11839114382980),(607,34154298398),(625,34288006839),(634,16524544690348),(635,16378768200327),(636,31317904009),(637,13425310263454),(640,4829585861253011972),(641,213789),(645,5984023119159136780),(658,11406618723912196),(659,3626084677652035414532),(660,11406619798702596),(666,7755433908709509),(667,16315023724741),(668,14595962014349),(669,15695473642116),(670,15696547383940),(671,219935),(679,15833181032070),(681,572496795310984970644500),(683,17475993411710),(690,850138279326084241416),(691,558200063828146558086152),(692,1071787896534284404744),(693,31320526470),(699,34291176167),(701,4439755275993715350),(707,15970888681608),(710,5393261471011368),(714,2217868441569631215756),(717,8988604112405666),(718,14321486209675),(719,16108059989642),(731,4511953607518947994),(739,15693453019780),(745,16245767637132),(748,16448427742887),(751,1173570162493812407343),(752,11757088458443790),(753,11759150178277902),(754,520199608483262426000398),(755,11759150042745870),(758,8670639898832007),(759,16383207118022),(760,14321487285390),(761,16383207117966),(762,16383207115918),(763,16383071587470),(774,8458018987737105),(778,31998188233),(799,174873),(801,11970670340647492),(802,23376050819604),(803,11970670340647444),(804,4472477100293661),(806,32944540872),(808,16866927020693),(809,32805067465),(810,15147331848340),(811,16797136153241),(812,16796599290004),(813,16797136160916),(814,34276210349),(815,15696548432533),(817,10068442463613966),(818,6795092920134543368),(820,11839786261130),(822,16797540657860),(829,15349719308333),(846,4259573757019726396),(847,7588219999860067350),(849,10068442463611918),(850,295536007888346133676176406),(874,13449173917031486),(879,12814822678501420),(881,49114783),(882,32935078037),(884,215893),(886,7011619336587609122),(933,17487962428086),(943,16519549735452),(949,12674635349135400),(950,213845),(953,16524545215688),(957,63034056),(958,17557084275375),(964,1182781566487173585507460),(968,4295673070035752614),(969,5858627669931890732),(972,13973452838538),(975,63035113),(983,16524545202348),(994,31320530087),(995,32274487468),(997,22280833894933),(999,130088),(1023,16448965138058),(1060,12389946037892),(1063,8813030684322482),(1070,5552840766824147476),(1072,16868814727348),(1076,64334004),(1078,32943220404),(1079,3970782161138690180),(1089,4169151857939541654),(1113,32125832847),(1118,34291182830),(1119,34291182782),(1120,34291178686),(1121,34290130110),(1122,17557085609150),(1134,6577579963399539716),(1135,32274502311),(1136,213885),(1137,7154040715702963204),(1138,31865277069),(1139,7498148007314492438),(1140,151333),(1141,7298155903778819076),(1142,221977),(1143,208749),(1144,31322889383),(1145,16311526184591),(1146,576527182422131912653485198),(1147,211839),(1148,203529),(1149,207625),(1150,969825588630150713860),(1151,64313509),(1152,10878095473693),(1155,16105773553293),(1157,16309915047562),(1159,17273598859435),(1160,203541),(1161,204565),(1162,207637),(1164,21380014731),(1165,215833),(1166,491939214894152359094280),(1167,6696732102516232),(1168,5318192614606393360),(1170,25952075418),(1172,32274502348),(1173,219933),(1174,221981),(1175,4602202831495201954),(1179,17478133776942),(1180,221983),(1181,207649),(1183,201509),(1184,16868813678772),(1188,4602202692570930850),(1194,217897),(1195,16797136956100),(1196,16524545479340),(1198,16797136956052),(1201,213805),(1204,217903),(1209,16796599294612),(1210,4294045636832810511),(1211,32125832838),(1212,34289608370),(1214,213813),(1215,215861),(1217,4263158245247005),(1218,211767),(1220,215863),(1223,7190004537305741),(1224,211771),(1225,213819),(1229,222011),(1230,1145809833996674426884),(1231,8989294401258658),(1232,15693453019789),(1234,199487),(1235,204607),(1237,17556534804118),(1238,208751),(1239,10281334063778325),(1241,201541),(1242,8599498025885717),(1243,166677),(1244,34276210871),(1245,208709),(1246,251891841387050181184489501),(1247,32242981481),(1248,219977),(1250,185125),(1252,211791),(1255,217935),(1257,16105769883291),(1259,207697),(1261,203637),(1262,25953123990),(1263,1071499419523797520908),(1264,12005850408576020),(1266,29970737288),(1267,7732335187937758230),(1268,7588219999861902358),(1269,7516303143849202714),(1270,7444245549811274778),(1271,5678834495882040346),(1272,7083676930625537058),(1273,276136600307386213720409092),(1274,199535),(1275,208745),(1276,10488935200871949),(1278,215929),(1279,7155734524663464994),(1280,201581),(1281,7335878509758284834),(1284,34276210335),(1286,20217631100425),(1288,15965241806889),(1290,31320004773),(1292,8495816743920270),(1293,22279762250253),(1294,188269),(1295,605513307808863470144264836),(1296,34274623126),(1297,10492233063878159),(1298,12530075127439),(1299,12806296000167),(1300,2273154701721233337481),(1301,5660817893913029149),(1302,207685),(1303,191253),(1304,31317904013),(1307,10915890115400214),(1308,4602484302167504017),(1309,8601373761398897),(1310,3429002802364175911),(1311,114216),(1312,8599858836490885),(1313,4439367835568378503),(1315,10915478337514015),(1316,15147331818117),(1319,4349788698450666124),(1320,1951464593711159725300250),(1323,14045259307658),(1324,26488166565),(1331,12805221734029),(1332,12805221734053),(1333,31854774925),(1339,16312470165133),(1342,15349720893485),(1354,7050079449153553),(1366,8389227854764591),(1397,16448964613770),(1399,8989020060222626),(1401,25809665565),(1402,4602483407068946082),(1404,32123213455),(1406,300343515571110536610863144),(1408,7189451020506249),(1411,14041901505162),(1413,15346766516265),(1417,7471475747514896),(1418,3247666818773723664),(1423,34290103983),(1424,32931145362),(1425,32275026660),(1429,4472477100292633),(1430,13237654550507049),(1431,5606774698519847962),(1433,51734693),(1439,51180145),(1484,13215385813021),(1487,14041903602308),(1491,122920),(1508,16934844335766),(1525,15347807691279),(1529,25953400495),(1532,577218187818277337052182),(1534,1182643179879544151153284),(1535,24473325199),(1536,8212340430670980),(1537,3356741605425482884),(1539,7365372477510276),(1540,51195935),(1542,10877021731869),(1543,15897598187146),(1545,11496591528580),(1546,8530729332982897),(1547,4601497422166322841),(1549,20433616413),(1550,21246310429),(1555,8318859116306477),(1563,605607921918219961953244322),(1564,156453),(1565,47802433),(1567,577218187818277337054742),(1568,5497068583478629380),(1569,16588422853265),(1571,1127379202644571078166),(1575,8458017387631156),(1581,17555867672259),(1583,17555867403921),(1584,7332188635869841),(1596,16039743163012),(1598,34291155639),(1600,3357023145610208812),(1601,3500503712831706249),(1606,31855302285),(1609,30915776143),(1616,4241209726855632538),(1617,3825397644984117806),(1619,3248722349936388654),(1620,16860476164740),(1621,14179607584389),(1624,8953351019256974),(1625,2202018058281445919),(1628,4259644135578360484),(1631,16312469378701),(1633,4367980327575576226),(1635,10351839440555529),(1642,16517134873142),(1649,7472305213336128),(1651,3483123046275674676),(1657,8458842021358192),(1664,34288793263),(1665,298917569017931142805918603817),(1668,51191839),(1669,20149715357199),(1683,29583836825),(1686,2254761084115815012924),(1695,3354939218481659406),(1701,4258024414541537325),(1709,14045646463567),(1710,27295045803),(1712,276136600307031751799606276),(1719,203557),(1725,3357023283183377439),(1737,1921998830070982023740),(1746,25140472974),(1748,2198916836179791387780),(1750,25953123993),(1751,23381421615641),(1753,34273574554),(1754,27425327757),(1755,32125834919),(1757,62773993),(1758,16243041261093),(1759,8423450695245967),(1760,25819426965),(1761,23932512403),(1762,11971292707437081),(1764,10492233734966797),(1766,27287956622),(1767,24607800974),(1768,17556665624210),(1772,25144671894),(1777,16105367754375),(1778,7444350964144305695),(1779,1996074744839839223940),(1780,26749511816),(1781,2180469704806582484028),(1783,4402422312391178288),(1784,4258094769580038669),(1787,61723336),(1788,8317003665267213),(1789,4400730155536113676),(1790,8601227446249517),(1792,8458639104904839),(1796,21244183068),(1798,14167104066076),(1799,28628559496),(1800,3500891359399975558),(1801,11978433175173),(1803,15146913442949),(1808,2898338761752725707290),(1812,2898338761683200924186),(1813,32946874533),(1815,8425373768421417),(1818,13766347526788),(1819,4602167302579916944),(1821,2236405857491958192802),(1822,34288009915),(1823,8493755160682129),(1824,8988604112642702),(1825,64309892),(1827,14321480180364),(1828,6147208857128571930),(1829,7189454645172868),(1835,8388202044153489),(1841,16310720350869),(1845,16311526185131),(1847,3355084491727327263),(1852,28506649177),(1853,16317309627028),(1854,8811240487490714),(1855,34288008375),(1856,2143214869714853450252),(1857,10464725373572),(1859,64345780),(1862,21246310417),(1863,32946377396),(1879,31856872068),(1881,23381431069204),(1882,32528492181),(1885,12805221734031),(1886,16311525660298),(1887,2309849960700758283930),(1888,5840366358307803652),(1889,7825802244218023),(1892,4331810379951875222),(1893,16655125145237),(1899,16312200418959),(1902,187173),(1905,11841933744778),(1906,15212555105970),(1908,16593392079502),(1914,1381121138841382933264404),(1915,25544123439),(1917,25550470806),(1918,32273441417),(1922,51730597),(1923,25550470809),(1926,25414421133),(1927,11407241090701833),(1932,11548799724179985),(1940,23380884744733),(1942,529828537933653616107524),(1943,19661703626254),(1944,59853461),(1945,8493479469593233),(1946,7613042710096008),(1951,3752000702277491721),(2019,8989227832695505),(2025,7259957204159621),(2071,31328406153),(2082,8315766739854381),(2118,41496696),(2120,1755508979416629531686),(2218,28507736741),(2219,16588411839116),(2223,7516303143847080983),(2227,6132957785691273),(2241,203589),(2243,207629),(2244,14038809516682),(2245,10280714513697284),(2247,8811378329066123),(2248,16588411839118),(2249,54063199),(2250,4367839247170372770),(2251,16317309628629),(2252,489323741118994167041690756),(2253,25543124622),(2254,6561611630827821099),(2255,5660817893912503325),(2256,17557202495122),(2257,34288008379),(2258,16383207117454),(2259,27836912270),(2261,6838846670838916),(2262,8847113526539938),(2263,17271987721866),(2264,1894291770786889143430),(2265,22860613667),(2266,16245767606917),(2267,193353),(2268,1958637898714795764255),(2269,199467),(2270,6132957785692809),(2271,28506688165),(2272,27432946341),(2273,16383070516878),(2275,6836922120737924),(2276,1035020965675075127821),(2277,300367173411734900641637380),(2278,199463),(2279,24474890305),(2280,4439367835572841607),(2281,14041896262276),(2282,203559),(2283,3753832705850946193),(2284,11056628142729757),(2285,15696548432516),(2286,17557084266143),(2287,4829585862192010244),(2288,13833995626641),(2289,32273451175),(2290,6838846670840452),(2291,16524529194661),(2292,2256065245587192345),(2293,6579273772360041506),(2294,8529765377337492),(2295,5316502733550800912),(2296,2805926621708730783784),(2297,16868546303148),(2298,16868142848172),(2299,2217922979063415008942),(2300,14595962014345),(2301,16524007542949),(2302,31858448013),(2303,11757088458445326),(2304,33212975304),(2305,6838640511356036),(2306,203625),(2307,10915272581729305),(2308,32936921749),(2309,9861050570910740),(2310,10464724849286),(2311,25144671886),(2312,2236333659160431909538),(2313,16862759955090),(2314,32274502374),(2315,63034019),(2316,25144671889),(2317,13219285515928),(2318,28501406325),(2319,8952115276639382),(2320,25543128217),(2321,10351428197436934),(2322,7754883076790411),(2323,16589230019214),(2325,34290105531),(2326,12389946035844),(2327,34290103967),(2329,8177644761352201),(2330,17557083483807),(2331,8847524772546700),(2332,63034051),(2333,33201667738),(2334,15695473642125),(2335,4006810749037784198),(2336,8988397954235534),(2337,5154901806030795798),(2338,64325300),(2339,917894696594268122326148),(2340,64343732),(2341,22967089928777),(2342,16864778488452),(2343,8318658068952716),(2344,16593130199697),(2345,33191962760),(2346,3811453721503374023194),(2347,185157),(2348,17556546614959),(2349,11839114910340),(2350,33752991924),(2351,8318657663932555),(2352,2226964514414332549258),(2353,2273154984022456771222),(2354,1163827537165161588665478),(2355,27824827531),(2356,11583989342064728),(2358,16313948932740),(2359,10315903189158404),(2360,23117226540),(2361,30917873285),(2362,4601779719627959970),(2363,16455819415183),(2364,4367909821669803170),(2365,4422058708693517474),(2366,4602343361617167522),(2368,17555867409094),(2369,5984022706571452940),(2370,17555863729839),(2371,17555867409038),(2372,16103756617357),(2373,16447085301386),(2375,8493540665006216),(2376,17557083508414),(2377,5174431337616544794),(2378,16103756617349),(2379,34146941524),(2380,21246320760),(2381,34139075191),(2382,15350127750318),(2384,31856872077),(2385,6413459257583120),(2386,26883437141),(2387,8213862748890262),(2389,4402139599398264877),(2390,4401504215877573157),(2391,12942121703469),(2392,34291178679),(2393,8316453904472613),(2394,8600952557035562),(2395,34139075126),(2396,34140123706),(2397,14592721089141),(2398,6147315917637052948),(2399,4401504215877311013),(2400,1071571583011992658964),(2402,520199608483264574796822),(2404,2256064280956516889),(2405,17555875025071),(2406,34291167934),(2407,13286388870286),(2408,17557085586079),(2409,34283553439),(2410,34282504863),(2411,13286388870289),(2412,25953400479),(2413,34288791215),(2414,13286388872337),(2416,25953131167),(2417,34288015038),(2418,14587878455833),(2419,17486997156368),(2420,14038137640073),(2421,8460701361315983),(2422,185097),(2423,271296174662301883736263684),(2424,4263158111562269),(2425,21239755294),(2426,34132783646),(2427,19358824985),(2428,31856875173),(2429,34131210776),(2430,25953123987),(2433,4406369501080095),(2434,8354461990884038),(2435,66646556),(2436,34276210875),(2437,14183645927050),(2438,49888915),(2439,1755508912484799240746),(2440,14321487258247),(2441,15969947823752),(2442,6345161227136564),(2443,25550470798),(2444,8494028681452680),(2445,8847524773337796),(2446,34290107067),(2447,17555873963721),(2448,4601779719627169442),(2449,7259957204163206),(2450,2253930516869057101326),(2451,3500961728144154244),(2452,4602061611485199522),(2453,1140205831380136251954309),(2454,24192545332),(2455,5991532003873817),(2456,15147331820165),(2457,34276210847),(2458,8493750723630730),(2459,28642218644),(2460,28485937717),(2461,1922197201079376878724),(2462,2356308847067133723796),(2463,8529282855940756),(2464,8985096595531955),(2465,32946903732),(2466,32945563827),(2467,17551299540655),(2468,4602480794114018959),(2469,8460704186473646),(2470,7755433902163608),(2471,15147331832453),(2472,8600133714397829),(2473,16593130200719),(2474,27417975433),(2475,14045251968653),(2476,4600510672747176580),(2477,8988400770710690),(2478,5118802502559740948),(2479,14592727393421),(2480,31856875685),(2481,2183901134749723156),(2482,1135576565280464180945551),(2483,3212555566740691498),(2484,6274107029609003),(2485,2254473557982238286980),(2486,2309849961116699009165),(2487,7189385120389764),(2488,14592727389828),(2489,12806297546803),(2490,31326309001),(2491,1570969414151919914020),(2492,12390725859857),(2493,16448965138603),(2494,6556686081874475),(2495,4403828036941666852),(2496,11971017158466121),(2497,8316385888651404),(2498,16449370936973),(2499,32930617509),(2500,16593130197649),(2501,6552823163810869),(2502,8316593789500461),(2503,17556679805063),(2504,17281526635188),(2505,6625946055496231),(2506,13764335571590),(2507,14313150289544),(2508,8175715634696237),(2509,16447354001037),(2510,8175716446294061),(2511,32946890917),(2512,4401293109648187437),(2513,4259644135578359460),(2514,13766349623940),(2515,14657823253125),(2516,32944525492),(2517,25952075406),(2518,4259470416373979850),(2519,16860746704530),(2520,4511989757319149231),(2521,14114515919496),(2522,14389802781321),(2523,10280714513697293),(2524,5282166917628467244),(2525,3283026898226265628),(2526,10280714513697289),(2527,16103487917711),(2528,34291178695),(2529,15146926027397),(2530,32123735695),(2531,39866399),(2532,21246320680),(2533,6133578140294794),(2534,5318195439232651304),(2535,16448965138063),(2536,16588946611340),(2537,8495679036007052),(2538,2236333553466789681826),(2539,984044684813380163542153),(2540,14596633102989),(2542,16588946610312),(2543,20218434833935),(2544,8950050331381406),(2545,999698266516625766193327647),(2546,6489131755068493864),(2547,6489096157701104168),(2548,7259957204161673),(2549,10492576929961482),(2550,7259959083209865),(2552,30915776137),(2553,2226730856508430557832),(2554,34124395073),(2556,4186567089708147336),(2557,3500503231390880388),(2558,161589),(2559,14313149502087),(2560,16311928313499),(2561,10066998415078414),(2562,15972892756009),(2563,15147331844789),(2564,1968078747561822850180),(2565,30917873295),(2566,7859056560601129),(2567,5121056503409947668),(2568,31318429318),(2569,32273452229),(2570,8493546444507276),(2571,10351839844781577),(2572,6021920475120964678),(2573,16930540701334),(2574,24473325193),(2575,6697904772566158),(2576,1857037853862400692358),(2577,188199),(2578,1765056935134679604873),(2579,14592731589266),(2580,10281334062729737),(2581,13218315524645),(2582,16315023723140),(2583,4602484304986602658),(2584,2309849960703174187652),(2585,24201998485),(2587,2356363878522562372770),(2588,12048769031279),(2589,8988604112669841),(2590,4349542133370555588),(2591,34288009911),(2592,7297272013985928),(2593,16383207119502),(2595,316282745161860195857632685716),(2596,4367979984651125922),(2597,28367743155),(2598,6627054722816132),(2599,16592592543949),(2600,2356308671901729119906),(2601,34290130107),(2602,25543127694),(2603,31870799048),(2604,26751087758),(2605,8988394725660298),(2606,10915477798539807),(2607,12390349482628),(2608,13150566047384),(2609,1163753641891093769170054),(2610,1959036150346520218133),(2611,10351221367918095),(2612,5263905602373962253),(2613,30915776139),(2614,17273598334602),(2615,6777820216998015061),(2616,969825696179090625028),(2617,3753831812093518478),(2618,31320001156),(2619,28367202948),(2620,31320001161),(2621,13288409229484),(2622,6802974699757108),(2624,6627054318852228),(2625,34154281593),(2626,17548610459295),(2628,34154279464),(2630,1996037799182989332521),(2631,16105367754383),(2632,32260026934),(2634,32245084700),(2635,62976540)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check0 : fits4 (runProg 6 (evenMask 217) (s36146,get4 s36146 0) part0).1 tab0 = true := by rfl
set_option maxRecDepth 524288 in
private def after0 : Store4 := carry4 6 s36146 tab0
set_option maxRecDepth 524288 in
private def part1 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xa3f86be644941226e990ea4e895e84e59135c5987a48d990aa3f9912287899e9b1882210f96a1644d90a63d993e25e987a1af84be541a93a84e414326e8efa0508d8291d565f59787dd640c4ee1558eaa4614957255971563fc1e207b820257f992a3f49c8250c8d7a9e0588f623990e98198fd623c36e64499026234957a3fa076a45a4e264b950a541895664c89b699e9a0228887aa24a495748d990aa45a8fea0389a226e97f664d993a643a60663f8822255680f541950a81d992e31aa91636d9236642a4e2a3f987aa0398f612fa90e5a8882234b9d865fd897664d993a63f993285da60642b990e85f9136393a85da03e07664ba916a3fa5a696aa936a038a21a4fc41e1068d0a360a5a1a4ec4ee5ff84ea37e80228d56937a3fa916504a8f5a4cc702a49c95e85466c763f993e64398f69b1a3b21c084bea39d32a4c487dd9b1c9322886077a3f9236642993a9b1a0765a866c7964993581dc822642993643b9b5e63f5f7b37d8ef16d7c312364a6c54b4c35a96b4c7f31f83a148de8e6645a4e2a45993a44089ae45f8d824468d5a73f8f9a133881e205987a6d9993663f96a264c990e5fd8d2696d8fd2232835e0f398f664a896a0808406498926649a93263b692364b4885e2169b5e64ba9267dea70e97a84a57dedf7a82ca78a185a075a49c76a0e88502145866961fc70261f691764d993e4639939938e4e264d690f10997f5a3fd916a39d93a46a993595ec30695e9b5da22ce4a4168f85a1ac8621e4874963ccb7e63c57fb02797f9a10ce5291e67ef343880691f4b633208e360b68c3a3d48b619f7cd2e4ab67b7144a7873a18abe01a8e36a38941a3d3a79914ec07e14e6757367a5e9293c0ca0ea81311c8c2da1c8410f503941629391f604366af024a4d958ecb4e0a396395afcb5632096bd9a8dd0e3e4665b3808f91992cc8201fa3970b690821dca395980cc8201f90821dc93396ffd4066ff65ff67ea65a67c65eb02aa6a1971c43e5aa646b6d98d8291a5b9f0889b9d96fcaee3bc659f25b9c41963d3929255493088a3ca99894920af658b0f68d85920e5c6920658700d81cd954cfaa36a6507365818a94153bf34790aa4ef5a4b0dea59d691da4a66a9a45450c37a48c914264165473fa918162cc5ba79157ef25b8faa4498da95f7d7de25a896e5fb57df5f7898262c47cb39a87c9760ce2a760400f3a38f0e191800d948c4ee155a52194fce4a3e0651b3678a562e764ff278823e4628d7a3608bee341842134fd26a4e7926636b8a860808d3e2f35b4395785fa6455b2308b867a9865aaf036867213a4c5f3168ca63175a9311b846a22b59c70de841160bc26e0989da5521cdb660b437f0df948558ac5a282149eb37789e9589d62658a9661670d9c66ab9a9242d99c1679c46611a869d665ddbe0a19e75653d9e66d099fe42d9b21651d946653999550fc37650f562b42a9629935c4ce487a6f645e608f31298f134ee08e34ea2d2402a2d5823e2da8b890368ba5b7b823a5666dea1a5823e0ae83c858a8236463089a755914d80a912c4265a9638b36d89ae4408d0e35c917d8d4c11a04b83aa93240177618802005631b18b8fb58bfc20299262f30228351898ca86962618f26c8a21351cd462f05c430f288ce710617b44888d271060df44888d60f28859833c4ca7f9cd826d94d4736b939a4e893d249c8d45795c6061ef860177fcf723865de752490dd775c1b607180594f9ca264f95d7315b899a15c5d6f40c8481746dcf632d92ba2e58d2a91e5d0b19c8e9e649586f31b8c7235b8d7261b5cb73948a79722cb4a2ad8a49214d0122ee8c1d154cce62009c110bac8520ba85524669aa5441c38234c9105514cb025145c2b3de8ba5704c0c213d80e2343535f1e0935d6ffd2120675b9776e84956d3d55256491aa56151b72bc91b56c3d9a266791aa65d5a3713f9a176858491581c2822ee960554ad52a58d581b606843a5df842a58d581b68d981a6105a3770496e1688c0360098135662c5da27c475f68d998a688877a1d7a03d6acc3ea0fb9ead68dda366aca0fa1dca0cd6acc7621dfa0dd68ddfe67fa87667fe5a23662a0321dba055662c7821dd876a8a5575f97a98615d5d6da5d4d6d65c6d18e5b44aaf2ab964f59d918e59c4aaf2ab918e746558300d802604c493f405893d55ee23a83984fe857545f404893d4fdc806254538f0ee8b0204f471f420871d4dbce421e0807a124529b38b8491003c4d20038541493e6ae9aa8b09486cd8210851b73948ef1047cd32069805a0478b09468c22630fa8e5451c0c699151430ad8ffb0f484113f7c12e34c8d9e295a66e311a7862c2832e06981b29124dff287882d362d5a211196b530ec2da32090820c7945e42f4b630c7936e29443170b683152d6d632951961d2b6ce6691e4a9339390cd2a2c03a0118249214da9e6ca91a26ce45536a682eb46791b26cc425362e98e646c98e102bc12e154882202b9b5a2438a2226682520af82ea211a841) (ReplayFast.packedGroup 6 0x1b8a01a38c06aa3851fb01a91f9a37cd16a3764df020a4dd992ce3e9924f3744c8f35a4fc9baa4f64d7440a4d5722ce3672268d316aa8d1a23ce46a5563cf176a3cd541c68a54147231dc8721a22cf16a22686b1fba8698dec2ae8de453b38f85399d2c08e9d24a934218a91658d96221b68030239c85985c5e2a0054d717c94d505ec17a9854f3305e8f3162dd8b621b58bf62f886d9f1c6726498df29df59e7258a7c528aca2aa2351eb67991e9137d9e6137523b3489239528cda652844b736784b5a0ac1c2a0a69570208a5194ee53a13e80e28e860773a7a07625469530dea74e8f2694b287841da51c08692d473f44e873d9e7e00a1649e89603c086058980d8f8ca0a8f864df391a4de123678b02887b2129468f1a3a789971ce3a8c5659359c843e5ef64ff59a96ce10f97b5922d61e971974129acd9e29a643f14184fe89da43e7c5648316b895586fc50e7aea1be84264670889d7590fc5c625563bf36e8d8633c84158e1cf1e8fa62ff7f89e827fda1bf16e8955867c46a009804e05ba3557f5c4aa1298de200985717e2dd7615983d61065ec310f9649724ce3a9de584b6fb906904acd3204a83bd611d5f660fd69e60ac43e5c0567f59fa19e18e9f8959fc62e18a9fd5590d642604967e255581381aa0c61979f6d59fc5ba7a7862e7b05643830a07e18a9f7d579c6829e755670faa3bd558d85a61990aa6185203612983e42a984510dd20257984365df52035b99202610555f267822698b423f2788fea08fa481531cfea0de89e208fa4fe1088d028e1486f21b94de531842e55454c7531964221b83fe56195663818e0e385804e37e8dea010982a47684ce268959254e95762089a029229526095951a42ba2fd531d81221b51db90f9591351cc4e3bc4aa70db8b1e0808a863478bf6351486f21b9542537967e53194f656195663699592558956e0c090aa6e293c647684425548d2628a8a2e37193ba54e8ce60d690ee9648aa60e88eb6919955d558d4de59f94c65588442554556359f956253d567f59f94f65909b5a621d586554919e566567f53d88fa590c86e55055634ee8ce6371899e28a8056543890a558890a28a8cb24ab879a772556355887ba32a55635909dc9543ca2a00c80560d0a48a32c550b9178d0a510486f561886e59f957521bdb4e559988653794c6109843e53d94ba54295623658b1e0f294c63699592448886e55b8c667249b8921bd592531842621b94f5542d4de0f2883e28a8e060139c2a5648572542950e86f886f21ba43f463959986fd4de5648d9a5318032383805637a834655b90ca42a9b8a0c093c6806a02e49685860fe486f28a8e0e37aa5a696a92ae21b8ca9543c8d6233950d693c37a96b5a1314ba1bd621db4e684883e55994de621a43e20889f5621c81e0dea5ae546953a62189ba9699a4ea4f882255ba5e2a3e588754e895e43b98865578a2a56691265fb8bbe52995624c99c2a710895590fc81e6d35a136849b4ea51837a36e803237e8dea010882220784b290f84f634c83ba3bca949a51c04e010a945a53c9ba910694b5089501a51c9ba050824aa4f61bf12f86aa84560a387ba1be169a0a1a50e1e286c85a6825693734c9485671c2226715c2b31281c270a69333108f7a946692727784ca0e49219a45c68e0925a1368494f55a1d68682ca0921619eb1a43cd2e32a64eb34ba4e9a3fcd723598d0d049c1260b45dbb3c08e3a3d59dba9de56875a185aa164a1a95a1df0a15f9eed3efcf1e9df4fbb5939685373cfba3738fbda31db3a9fa9aa59a7e69ea3a5c773dd9c751efc0a21ef84a5389ce262af85392d7cda62c793da2d74c7f3448c7e32268ab785a80f09e9dc17e9c3520089fa5949d95a94999a59e0c9b226ea6c7669999e46399a1501c4563a3940595ecf7a41c65275a9994a5959721704dde2142a071575cdba088a43296ea5ae5758d760f58ce63429c1237c8ea615c86a1575c22290ca5ba1a586a60f595d593dc46a119822226c869593ac33a32c64e3278a477088a8a92d7d3862d761f70de9bb17f3c3ce9499e5d2f2c36e2f25f9b7e6861e18ca1f57e6dfce1869f99654e69e654480f203a3138e8a8c5443c36e4434c8f3638c8d854c37e04d6077269a7e11f0c7c29c35d8341ea4f641d593b0d9946d64bc15a8c453c379488c60c493c164addba123591f01a9d813cdcfc23cd591326b9cfe3f2a4e948fc10248f590f42da579323cd1232358ff84d9f9e190a1a563dc4bea49588f12fa9315fdc68a15555071ff8555504c3ae9048b1148de61a1d1a151443c7020f388ca5fc4957a45987a25599363b09932a3f9412443923664289b63be9a0205097f6288911a64e971622c842662388225a8541361e895664d8ec264c923664298f650497f60dba8ba25d931a29fa91663f84060f19715504d87a48d895664d8ec264c8eca647950a541a8fe3ad990e57f8c4e41d8556a45941226ea6b2288812624a87a6508590f61e923664298f612f9506)) (q (ReplayFast.packedGroup 6 0x1e084964a2945a4a192260008c823e5853a2a88b4231a8c225984637000849215e8c6a8179cba0208e4629b877670186362e79cda32096621e084964a2945a48a8f9614e8b422a88c2304f9a220e68326062a5d26ed4b9f1eb891d1ddca6e0008d7633c83ae022813274180ce71c9c9e10484fe9e4463772a8a6e0008c6a8179cba3918082124857a1dd84964a1922618d9cbe2bf813e0e683ee0c583267298c82736879e247463772a8a6e18d800231aa05e72e849211c8c7272785fa2e79bda0a096623208d892e7c002021849215e8c6a8179cba0208e461dd84964a1922629b9cfa741846e0e69ca60fb831529bc49211c8c2617e8472124800239f9c0631aa05e72e8e460208b9e72f8afe0ad8a6e3089c9e6f690da3a78e927369c72734878268d4b9f0008c2639f9c066ed8c6a8179cba0fa8d6e3548bf22d38ba22e7979a1eba97d39fcc6a31d83ae0228345309c0021248c6a31d808607082ba72f8c2617d9caa39f9c060eb834539fc6360008c6a8179cba31c83ee3188d8b4329cd9318cc825eb4c270008c6a8179cba3918082124857a11c9cca17f8b4a8bc9c062e7875a1eb8496736928a5168f952e7c00231aa05e72e891ea329cd918dc00231aa05e72e849211c8d7635b8c6e31d8cf23548dee3928e4e7329cda18d8a6e72f8b9e2d28c260219c2273e85fe04683461049c0610d8916a324c2712484721804a6f0ae860118dce4e7368e4a732800231aa05e72e8e46020849215e86362bf813e68883ae701935e320928a51694362949bb62d0a5d118dce4e3929cca37b800231aa05e72e8d6e3549cbe2e78b4a18d8a6e2addbda73e82966ed4a6f0008c6a8179cba3928e4e3548d6e2e79cca72f8b4a09f86377369cca0008c6a5988c82701a2f272a915659440037279b62019849215e8516121927a4a3927e8e693ee4b68a6e72f82a60009cd240b83621bb9c72184863672c91e27308e2e2b0a7cd000db6229b9cbe0198516121928e4fb928a4eb91f66d18c622ad80027304ab76d88a6e72f82a60198516121928a47d8c6a3a48c2693c846600b9c7202e810a2a88ab672d9cb9309db6229b9cbe0a98066145848649f92da4a291f6516849215e847231a8c7633a8cd67328602722904672e86fa394809ea5d89fa29e9bce0e681c20d18d8929bdb623bb8aa229b9cc239f9b623bb8a6e7308aa20198516121927a8e69cd20d88c2671c82723a79bda3088e824059cc93bbdb620198516121928a47d849211ca97a6f68eee6ed86020a2810a02e9c724089cc239290668f14eef6d8851601984864a291f6a5e9bda0aca3927308eee93b8e82418a5d53a0dcc26d88e8273464ef401a5d640a9cd13bbc49215e8eed8e4c51601984864a291f6a5e9bda4a393ee49ea39a38ba7ce734a91671c80ba3a1941a04286ca3b45023727849215e84726ed860293b9cd2408a39129bc49211ca3be29b86013bbcb422dfa4de72e4ed71a39cd13a0c066145848649f92da49ea39a124857a0d8a3e271c9cb21a191e139fd0623bd4c270198516121927e4b6927a8e6849215e836271c8e9e3089cca40586ee184863a6499bd9308ce4a4198eed0d8c62ea0b40030a985160198e2e4148ac2a5e8ed23b58c2204280023098e7a3a08e7e3498b1e0d893d24e68bcd29bcc6a2a88abe72e8b7a29b67b31eb90d1121c49215ea3161218e4238b875a736891e73064833948b098efcc6a9ec62f331a8c761eaa2f160fc7aa9fd57dfa31a9626a751cb2afa8e1436c7ae4364d8b6d89c0633c8cd60ef839e362491f31c8c6a4a04493727a9861249cda1eb90da9209cc9124dc9e25585aa16b9bb6732849214684fe1459cc271c9b621198e9e254a7e273ea4f21c8c7fe1a84493a61891e31a91ca72ea9823908d7635c8d6e33b8d52124872249f89fa28792da72c917e8efa98a242882284697de60fa91240186f5a62cc6a625a7f666ecc82701491f1d687829fd9c051c8cc6a4729cbaa608e42a618c72124927a240a98a9fd891e701883e3208722a6399b9a62c7921ea9ca6a629c05a63dca6a1a8a0a72c698b1c8883e249698772a85a625564f331c8c6e392a4f1a60cc6a020807272e91ca6ed67b32a88abe2b09cba9ec9cbda5fcc82736697b02d8272042697731a809e72d98f22a89cbe0a980019fdc096a3b5cfb0218c6e31d815a9fd4c1f3359cf9227ca4a2278c1da56c2762d2a959a5cc5827cf45cba5c85ca7b8859e7c145cb17285a286969737c6a1ba166a2457a8dea216a85ba161a09d7a8dea27af857e7be5ea316285ae7a850db39690d9a5bc0420138241a31e8c6a58918e6a8696b34091762f7696743f90f671d563b2ad9639a58e8c646791966cd695f6bb91aa6a1488f123a5c68b1488b2238889a56dc8a2ada3064ea8851112c44a5ad963610f977d112c44a362cd8a5a35bf76fd9f0da55e95689e90328a06957403901a89d670342aa701a45c15a0ac8bd6036a915154cd0a154560718e9605a28d8b6a284a03) (ReplayFast.packedGroup 6 0x9c3205187a66d89c9e35b8c6a3548e562e7a8ea7369e1a50a966679880226ed85ee72e8bae7019cca2d58c8263399d6142877271c9ca61fc8ad50c5c00270c81461e99b627278d6e31a8d520c58e562e7a8ea7369e1a50a9666798805e6ed857a17b9cba2eb9c060a29cca2d58c825af8f9667593760bf921206a43170009c3205187a66d89c9e73085220679bb60a281b615e85ee7328e2240e831672e8abe7878b56516942e5058dbe3b443170009c3235b8c6a31d8d528aaa37e02a8baa0d38c423119c0656996220c1966106ddcc2067800270c81461e99b6233a8cd652c9cba2c48abe0c590da7319cda06d9c050c5dcba6ed9c9e35b8d527328bae16e83f106ddb620009c3205187a652c9cba2af9c9e1488c6a32098c5067c00270c87a2051c00270c81b61ec9c9e72a8a120009c3206d9caa1ed9cda1e59ca670183ee7279caa051800270c94d673285b6455895638c81b61d68c6a992890672e93468aa91de2d081c23d895ca1b89709051c1b672a9c9e0009c3235b8c6a3549bb6051819e1e587b67019ca673683f60c59cba8aaa37e8178aea7829cc272f8baa4148f7a5f197ca42a97b10c5d14e99241476d8800270c81b67279caa6ed85b2051831612786060a289fa11884227309b760d19cd271c836218b850a8f7442372a9bb60009c3206d87b270183f6051882272785220e796890d1cc7231b8e9e9084317727800270c987a148850a7309c723958e9e205a4e612b41477279caa6ed85b206d800270c8146008849a023987a6459b62148850a27f9cc271c9cb2066c7fe2b5414731a8c76051834672a9bb670183f635d8d5206d9c9e0009c3235c8d6e31a87961ed9ca622a9cda0669cba8aaa37e0c5a05e2ba9cc272f8baa78290523de97825f288be5db431731a800270c9caa7018d766ed83f606d87967298d7222a87b6736819a72ea2aa2d0806e72785b21d69b620a281aa48192220e78315066cc82992976622f9779051dc9e72a9bb616c81b61d6800270c8cf2335839a1089c0601b83f61e59ca60c59226482819a6f683be01b9c9e0009c321188c6e31d80c60168146559442306d80021ec9c3106dcd7635c8c7231d81b622988aa1fb874d06ddcaa31c8c761d49ca61089cb2210848606d9b620009c320269c9ea3a9cc212585228ef98a9121cc760009c3231aa84e6ed9caa31c8c761d49ca61089cb22109c060fd87625cd442331c8c761d49ca672a9c9e0009c3210884866ed87fe71c849202380a26d89c0614283f61d896f5124c002a409c31121dca606d9b620009c329509cca02687d2727a8ea1ff9cc271c852240e8e228ef80ba3a1a79a911442331c8c761d49ca672a800270c8c6a1248c7231d875272984226ed81b66d8800270c809a727a8ea7308522121449731a8cea3358b122c58b7e8aa41b772a800270ca54206d9cca72a800270c8c6aa00819e5999cda7019cba4558c8267a44230009c3206084226d8808ea4044230608c7231d87527299caa0009c321089c7206d8496028a89a9e244977279caa16c818270183f65c496f6a2685220088ad6730442372a8c7231d8752729800270c8c6a10884931d9a73e7364423727850a108848773080ee0009c3233a8cd65999cba2c48abe62444230009c3231a8e56108891e7989cba62599ba7364423000966670c41b70009c321d8876670187ca736419f0238c6a31d87b20eb834d000c19e7018e7e000419f18d9cc238b8002124847235d8c6e31d8cf201e819e73681b66f684127278422146827a021848649e928e8e693ee10e9c7211980ce0169c2268895d22a884029f39cb25419cd110ece86a3341b706d819e7368002124847231c8c6a10e87ae43686024358dee73e443b17e85fe2e2a6a906dc1b672e819e7368636730800235b8cea3548cd672f8b062ac843a0219bb62e883ea2d3978910ec472124800210e80c604d41b7000819e736807a31a80929268aa218d9cc238b9c9e14684864a381b64fb9c729f38ed510ec2ae108c5fa4368601067c07a18d9cc238b8002124857a11c8c6a1e084964a2a30e067825a10882ae6ed86020fa8c6206a9cba2d08092a164423067849215e807a18d9cc238b8782125928a516a30e0009bda727842272e853a2ac9cbe0ae8a026ed4423000849235d8d6e31b8c7602481b671c84660339c228cc419f124857a01e86367308e2e1e084964a393ee1dd9cba10e819e71c81b718d9cc23a1850600080924a393ee49ea39a124847231a9c9ea339bda06d8a7a2a88aea29b905272f41b737b8e5e73e8601067c002024846603381362ba9cbe067827e2ad419f31b8c76000809211980ce0168146124857a18d9cc238b84964a2a30e31a819e6ed9cfa06da3b6377842110ec00202486367308c6a2d0a3f28eda85a2a88aea3778dee7329cbe40d8b526ed9cfa6f6827e29b9c72108c0020338d7633c84f61ff8132207842220695da10e961929bce2e1418e863b44777124857a01e86367308e2e))) (q (q (ReplayFast.packedGroup 6 0x68e8472715a8ea4c1a5ea68c478724c8306354860a3a090223568d82a5388d60f2912e44d911a207874a40e8a120bd91a69b99a3a6188962216932a4bf931263987de1e184be13f999e26da22140ed0d240b90b60c491a6323c8d60f2a6e668e98628a5896210a892a216966e02b932a6b38dd2323502f6c5a3726165023360a94e2078c253b5c42a5874e8324c8d6f67b91a667c4c276ca9a46981985d182c60a2108d8230987d220b4c2710d9b66686491f0099091182ce82356912e284833644d9d960bd8d2e35b89220c1893235488d60f28d9a2109132446891e6a790ae610a60668691a66a6a5b665d896a309915a3ce8ed61e392f64c093224959c52217991614aa81ea4086093b5c472a1599726454c270f2948a52694964c892564bf9c5221783fa1e3991614a818211c85f9247c8d644c91363608d7236d837a6d9a44245c916e2788c2668699761c0a292247a14d3a0cd6e44d89220c1893235488d60f2884244b8d8235e911a35699c24349d5a7548e826d9874a8a587026864e836069a9e3669a8e46983127949a9a4ec93c637493da49694960fe915a0608f3a2d1949ea574d6f21099bd354d1362109a523a0913669b89320c18ed644d8d520e6842635b9831354d13635496b242b88f236691363608d7a4468d5aa53983236b83c64089a6a319831279493b24f18dd24f6925a525842a0fe915a58c81822d18f3a5279a61408d136360a94e60c83c6550953e34b881e682836e10a9632405996a25d902210192664c4a8ba62b502344d8d7a07882027209a65405d13235689b63f58a029944eef28b886e62fa96e3f48bed3b5d13666c4e833a089313a8d1a669c4e834698d5135dc4265ac4d5344d9a710c1d1365da8d823548306a538d765d089325eea7765b943070c1968d35dc3065a3881e35443075d0839a0c18d6f7f988310c1cd5224c912e44d97ba5b9976a0d7a6065d6830635ba4924338e4e35da92910cc4325704d7744d976a0f394de536912e35ea5b6a1f97223e68fd225a97a60808406498926a4c9939e85e97167608bf28988bc65e3a9325e74d6f0c18d5224c91365da97ba5b9a6065d689ae440835e42b94de536839a44b8db635b9d9646997b696d9912a1f97223778fd225a97a629782023399fd2649881135bc93244d976a5eea6065d6912e356a3da32d8d2a5e3a92a26b83ce53794da99e9912a1f97222998f9a3f4896a5e797a6706a2610c1cd5224c91365da97ba5b9a6065d689ae42b839a0d290d25eb830681691a625a97b696d9721354c8425df4bab6d9a119280e32e3a049335ef8d8235b8d76a5399f6210913669588c62488d76354912e44c911a91a874a68787028a48a0224c89e28cf8baa65e4a0335d8a0235b4d7735b884267d8d766a84e8341a8e7f3948e4e4ab4d6f35b983936fc4266194d6f35b8d826d9882d35bd9f65b59136360911a26e9a766cd88c60f2a59296e9b6610599a268f835a257870243b97f1354cd5235b96d5362c6022554d6f45c8d6e360a44267d8d7744d911a2079a766199b3668f88c66594d6f2109aa1354d13669d917267d884244b91363609aa29648426619a5ba6d9a93e668874a68f95e64598ceb1c08cd7257a1ca51e923531bd16a44b8d7a3568db68f68c6e8cb8a5e3728bad297cdde35c8d5a02992ae00e82de297a4c931bcd5a9a6950e45a912e433933e0298ea20b7a8fd318cd02461484321099f646a884267c4c271b9a539308c5fa2c1e55e25548df629870262b484321091aa44d89fa24888422838b065ee913644b8d826d9874a237913244691aa8e7a44245c89e26679a7268ea6e6515a2922eac91ea394b0721091aa2c18b9f10b98612c1c84246a97b92bad9060ef4ab70c1968d29bd1aa6ca4a1334ba3d9280cd8291048435ef842e2104643190865285b4843210986527fe136197a249210c84244d9a75210d7be44d912e3609b661d2884227e892227f870268f49ff3609b6668f913244d911a24d94568a2932a45c89e24c4a2921f799a2247c65e1919faea47a1c5241de16144a241210c8b69c54777272a48d1d9ce3a6e58f5918dd1220f293de21743270e7832514ec67275d449745e97dd124c63a1bb44871788955108d0163c08b563d643ef11a8c7231b83ed0fddc461469d310fcc3f214685166e343f36d5852271643ef3c7a3290d3c60e255419f01b819d0d1c7fe1a197fd0c5d35a3ec41b735c8cee45e419f4afa30e5594147188a7d5000c00270c814606d819e1e9a8f1067c00270c81b602381467278d6e31c8c6a31d8d52730831672e819e6eda802736a2f21e99c067578c827328bae2d598ce675850e1dc9c7272987f21d343170009c320518e6e0c585ea4d0431731a800270ca37e06d8aea8aa814635b8d522ea85ee1e994b106dc146727800270c8d6e31c8c6a3549b621e983160e6834673081b6148819e17b9bb6732828a40e834e72ea2aa8df8baa3108c469cf967a588966242c9cd90d3cb5647e4347) (ReplayFast.packedGroup 6 0x16b9fdd45ac2a609c9e7d455df4a16b9eb144cce563ba511b91a868e107424b031824e09283d6910958143ad7ea5c0842a57d50bb208813d42ccd7a45c8bed411d0465fa50934cd93c5411c3fe5c098e6411842e62e8426208969d411d89a62998ea73797e940ecd9e92f502f62698a669f97e9408d136a175017025a7369018f312a2ca8a7e94fef08982c93ccd13622b48db7a8a0c286e85927c648b73cc88da22d97713ccd74622e99b5237c8de62643e315b8f3215a83e23614f3b4e99d7d3c1cf063cea0921689eb13cec5c61659eed3c1df4a83f859287e4e835b484425ee417333b817139bc6820318bd60ad8d71374ce3601d8a4935cc16e0924d5338b851e8c541070e7810534dcf0e1918541117cdde11747071448646018c0621c1440f65d999a46c999d035c0d61034c8f21b8ff69908fed31bc5fe6de89552eac0a60d24b4735e8d5a9d64a5f44b91324a4a65124cc42653043971c0895e0e5a0310c1c3060c2815224c8a2b5b385d346996d10c1c306174830a21685d224c830610991a6618463318c981527dc95e602485b109985d215e4823bd484346999ed1f8c46611a86991f7d12e44c925e994430b0c285d37f985d11e1e4b6008a645182c70277b430b0c285d305488310e5ca1e80d438b1c084790c2c60a054830624c8d5244b8d5a44089ae96d830a37ba866a0d8ce69a690ce0e287e253c438b52f842653a430b18289ae44b91360c28d5a33987868f690d20e2875205483063548396288892a17485ea1f788120fa9f2e7d388567bf4813816a01a215a03d1f7e43a846439718289ae2888d7a96d8eee0c291360c181520e2839624a87de70887091f7c60a26b912e44d830a0e5a5b6a1f8fca35e8eee3568ce649787868f684f224a91320c18152341838a1d487dea24905a9308602009a91e04e82be1c2c74a1c247df43487de50888121d7892a3dd8e722108602a47a63261148437089845204d7da10996991f7c7de0098086930a8f51f7c13204ea712313a6091e1c60a96da87e3f4830a44b8d7a3bb925e4408ce635681520d28e7e0e283420228db62978e66989809631b83968cb891e09582be71b430b182a87e3f2a5b626b9102054912e44d830a765881213c847f008a4590c2e5b611f815235483060c2896a912474b10988590c2d12e182a87e3f48d7a96d8eee497847e1e187de1d28f9a0548306109830a210a722312885b10a95a1210c9320c1842636b815235483ca366911a5b196a65ae96c20808bf62f18b1e898a2be4e5430b3569cf6387860aa1f8fca26b815224c8d8232d8a2a39b8e520c290ae2ea430b401830624c8d52235884244da05a8aea2f6840830a24a857a8969c6e146825a796474b182a87e3f28fd211f87861f7874a0548d351f7c60aa1f8fca96d89ae44081520c18d5224c912e44d8d5a36d87de0d290d21f8c4265b287e225a96a51f7cbda34aa3da76584f2204478705486320c1474b26b910235c8db68e2a3122a7881200ea34118cc4265aa447f605860aa1f8fd23f2a5b6054847e5a5860a26b9102054830624c912e44c91363568db60bf980a5fa86321d288128d09d9600e804600aa3da15d825634a985204e923d1d2d7ea602992613ca7e200d8bda15d923e614463342b834a61690d280b87e21898632801868e7d9470b5a5843e578447f0548d822ea447b25784be5974153356860a0549526360a94e60595221e1830624c8d52235912e44c913644699f211e89b696d8fd60d599ae9948ce2438896228090d295da2ba24a8f7641aa892672989a59699e6519447b054860a67c8d82a5398161e183063548d7a652881e66b842a587847a79792664c4a8ba626447b078820272099dd054c60a3568d82a538d520c1893244b81520bd8312284881e40b41531e1860a354830624c8152360a94e618847a207982111ed0ae360a94e53c94f6446a5e261690ba34b92f64c89456257901660241531e1860a360a94e0c1893235488d644d8d7a44681521f49966258842a515933229f9e5e078847a34b89f655f966e72090166c08202667447b3548932054913644b87d21d2911a0c188d6659860a360a94e434902e42d8c8d054c60a207860a1e1830624c8d52235911a68e90ae054847e1c29a3211e878d1c2d0ae23583ca3668c66794842a4ec93c6374962e6f2925a52583fa4568f3a2d1907a3129a2911ecd5a44d8d82a5389f644b8a1211e98a511fc8d60f28d9a4bd93024bf939249594960fe915a060842a3ce962e8ab907a41a9a2630f8c4a3e69a2e9259a2911ecd2e54c8d7236d84724059d860eb9421054da3a42b952e54d953244d8d82a5389f6235911a3ad98a61f7847a11d847e054885a68c415342b88d60f28d9a3199e524f09b5e10a93b24f18dd21c290ea6f2925a52583fa45681523c18b466ff485b44b8d723568db634b8a1239f933e0e9a54d1f7cd5a44b9136360a94e27d95321f79a3a44c930668c8d2e39f95de433925e83e8a1e46147df)) (q (ReplayFast.packedGroup 6 0x80859532da8b8636158df00e83769324eef28c8eed616c6fe11e478b0c490b61e257af22e88e669d423b933823a01656cb05c9a8e11096c9335c4fe83a41735eb8172335902266d9a326d6985a2089b16434a43a6549a0298e8db626899923388cee25d9d8663799bb12fa17d66dc4ce65459879cb82cd65ecf4e2554cd73359a6955adc7641c4cd705c902255a8cd6654e52e6c64cd7050a94e0f4881e0de935643d875636089baa4fa69246083d63ff9a3266488223358702a3e556b55a9a6955bcc3e71f556b6c6985a05c9122235881e68c956a6c54153208815155ad966654550f26da5453b8cf763b8907934fc0229614bcb2a18bf60808bc9296cbf6898430b205856505cd7ae5b28a5a368830a6c6950e05ca52d33acd7a35f88a10c2c30a6c645670c198f90c2d7ae5b29b16469918e6c49b1e159830a109985a1328831159db164639b1e4699b125b2881668c8426616a5ca55b956a26e87de3779a6a288a93e05098de649891615999926848955296d9ba5eb8cea6d6985a0f19b1655b998666d8a5a6be9b126b19cf26c6918e6c784ce98e9c7a9429a324388f9a664836e34f89769214ceb6c699ba69a9b1646391a66c79b122079a3265e985a0dea94ea4f814226e935636083d20f5882267399929a490f646087563ff8ce965ed9ba207997a68c59bb5eb9b166c6918e6c796ca408956e55a842661689ba1f78f72972a6b231281be8daa7b9408db1666d9b11296d56a66d9b123109b1a4639b1e268a63a4088ce23408a5aa1e59b74699b19661db1a46391a66c79b122c5cfd271e48572158b151f7c7dea17597b981995320899e162acc4a07082d20eb98a9631cf7a3129c2a07098c679598ab3de8c4a70aa3c262a58cf3568d7a2e858ab62a98c70b482ca81795e641b58ab8df8601625c95e7105893312a3ad61ecf6677f585370a9666a0a584b2fb886d5f6c1b28d8417344d83da36e89d291781728d149ab26aa3c95ecc806442417b05e8d855e6cdba1d38746a25909a962578b95785fa61e4fdb026a8e92f8c46e118875d0b0c22630f97720b043975f091965ef42c30b08396089949a30f8fda0d097890b0c396089949a30f837a1048d7e2f882c23f682ce0eb978b1188e1237b846e433875e54842c3048a74e0b0a6be6f44397089949a30f951e0e58fda5dcc2ce02182c9557d8e65dc98b9547cfd254443970e59596552919e55f4397089949a30f82ce0b280863f695123f48395544c22630f8be650c8d7ea2c4fdb089805a99d9b9a988439708983960dea9490e5cc3e08982ca0b380860d08fda918955e1d188b25369522530839665a951e59595110e5d53e0bf839654c577346798ed5d9d49e13f850259448ab35788a9575d5d65d985a616a9f455d9e74289355d783ea0ca16c9ec51dfdfe21dfa0c9574e942575858e57455d7575a0e9442d08644257470eea3515c5c78288c52137a092127f857137aaa0aa16ea0d95bdcde67de56c79b4a6cd5aed7fea0e82bd497d25e5ae96be1629da67b39f0e7c594369e156bf7d787727ca56bb16185a288b87728a1533749793355a6c5ba8025243143843b18a924210e567b13d96630088036076565f02e8e869775653785858e780562b808857e803562387b863a7e5549b28c9499586de0687b8362847560f76a9f420d89ed1578ce9ea0555db5258699575e942160a0b9574e1e215fa23d569ca2e28c8bde21b5567255859f6de9566167858216da09d167e0c2167a085559db7a95985c26a545cb1728955550d65661a4edf3f38ede41d53c705893c554dc16e0b2552f0589d71543c42661654f7525907153ad0723a4907952fe06681a858281c549f527a11e15fa135527c5a6163a115526ca2e2f8886d525cfda21b9985012c04a5834113369811151ee55651e9f46161a1f151ec5b21609efd515d456143850a76c545776785227b554377699ece1449f15172c5ca50d9456161a971515d43687a85b27be543716d85ba1629ee94f7c04600a81d948fd23e7f853c702181d94f0c62a847463318c97414ebde1a129937702382bd483e4525c84567159920e9c2a3fa4dd45674f085660b293ae313802675e85723f198494f0c16e5799d7a4dd85714ebc5660b282be313813a00d80ce15c8fc61a94567533856675d82ca0af80360098c4e04e4be330f8be135dcd7660c43535b6805361a84265f0402f00b80520d453a700e80220d4539310996d908bc22e8d5522b6e795d5482d20a48a537741c935f41a8c4e6fb45977a885954d1c56675d8176104534316ea1a14cde01680285ba7a152f78709efe16ea2194a4c58a7d7525f4978586168a029497de8a1629e95496cce24ab48db65492ad165c8da16585c658a45977a985967b8522b48aa0b13c4dec6161a0a50bbc02a0bb8f1148fd16e1629ff548dc04600a81c9455d1567c2522b894859686a5223009a6e1484c5867f7520b482a0fe15fa1f9482c58a987520702384a547ec59680a516f805a00a) (ReplayFast.packedGroup 6 0x33895274280868fea40647a54f70319935414cafe41450fb0339b463a789529f8813604c8ae22c083823438eea43e94f55bfe8865bf5b530eba7296d1c0ce6005b337728ba1323c68a3235ae3647a4ae6575abf2ed8c55648cae68e05053418992110ed05210e45f317c94616aec06a38aa97a976a7cd6adc806343597b29381362b78afa9fb580302182ba60059732d2a4dd658c362a119ac5124c272124595f402a7c964dc2b604d59333a78ef1648ce928fd4e5f397a479642ce563bc56ff2ee97a95a2cf8294f995d03ed5ae5a280fa5bf55bf2d595bd631da1a65d84be62e58776a19a8e28e9a815ebc9e23f592195c7cfd242c917948fcf2ea474c0f6ad9abe3039ad947eda7a690895e66941ef07b81f25c7516f26d8a213d2da7264d999d202c5fe65c880a6504f473d19b2e65e9aed3d1cf4a64c8f466484e033798e023e14ceb48f916e15f91f92cbcb2e6ae9d7233a4f4b3d28f526b95793025808a9ee556b55a839a109a5e6846556b1099869520cdc610d543315e89294f9e70e52084a54f6cde6996415f072816205788a54dec42a59c48e767188e5467c42a59b514310a962d3b8c42a59d4e3f070a7a1364e36a0858139110d86a463986110bc44210b49379f882c5212c392277910221248b73b79569111cfd250c442f11188b610b91aa61948e338f93e5111c8b646784451ddc86e089949a65846af0f68775111c4466b888b646a98c69388935132cd5e70b44471119ae26cc84c9134cf0e02e8e8e19184d2a118fb1132dae215e86ae0de934623888b627e8926132a1a532fd98214b9a612d8c07e2d84b339d3a81122ec1864f6460f0758d9e9b644cb46a9b0e14b9a75111dae211184ca63144476cc9b46111912a22d44471119b5222e987662f951e183990a68b8cbe65698a61ae95320de8d2e0ce8b325e483be2baa3c236799ea4509b8668987922fda23d183c44661d895654798be1838cbf62a88b646a8d920de923263a958a6c69aee6c18b1a6b4a3c23138ee20cc832a32f811d2c6cd163b28a3a2fd9379183c8b627e860e46a8a1a6c3958a12f9791183cd2e0de833a0efa3c29d3923253f8b1a2cc83d26e18d9e104879e1e48796221a4ea936860d5e4cdba31a8d2e0ce9d865eb8aea84d8bef1e49b852f6cdba28b8a3221b97920898bee45d841d131cc6a2f69c02343444722d84461315b5322d91aa69d5b479fa88b56ccc8fa6315b2339f8ee944ad1b246a9b2d14dd12a14d885d131d1aa59c437313183716c7d50a10d5ae322d91aa5b54d97070a7b90dcc3721fa4d933648d966b85afb9eb82cd443c9624435ac73a3a31930ec07e30e5a975699b5144fd13e9d8522b01aa95933cc9b248a455333c8551354c0663544dd32d58dd16a4c2aea515a37178a38568cc06a72259e738ba8d15dec1725de59c734b9a3563cc09e63c58933f28fc23f4886e386587f13fa1bd50fc96261f410f01e810d504c3b6504510f448910d33fccfe50f4c3b38f8c39616c466a4e5493396a6a14efcbf64ef4e8311a9b2132be04a0fa9f392e7c7ae32b4a5708899e65244a170cf8a6922dc44622d48e73108a5694648b73a088b66c5966e28588e62e7957e56189faa5489de5f748e72e78e8222d9b1655f958668e88e669c999e22e83ca27e9b36448882a34b833a2ba98e66169b852cccd2e0ce8cae2ba879e6e14a172399a7222e966e22d9b163a08a162e783ca34b957e561837a6e7a3ae6248222671a4e268e8c4e4509aea9d38d5e6ce90de0af8d960bd833a06083fa67c9a3249148e72e78dc62399875295cb3299b8a56310832e0475a6b3f48c3ea29a96641c48e72e78e821cc958655f88b66c58d2e0ce88e62bac37a48c8ae947bd0f2449930a4c891ee1fa885e69a8da969fc9e23f5822248655eb28b8a3261244cb20684c9297ca5e57a593714b993569ac4ba14aa8712ced6ce2ce9b31699d0660b45a5721b8c3e5695a370cd8a6968cd3228ec49cb0f689ca6a48775298ca6232c4b3b69199ee5959a6d0b0cb3a0b05a1f9af82bd683c7921e59a0b9d18c6d67ad98268a84be634548352c9481679c46611a8695678c86e993596f369a4a93fecffa0b058ef6c08f9a54448b722d98c727ea9614f6c19659251a369098ee12f99a524dc44659c48b722d88e7111966d22dc8b62e788e6132c30613248b72e788e63a0a4e223e893622d9a729b999f26cd878a9fea0dd322d0b66cd4a6f3f49dd1285ca6e6cd49473dfa7a9239cb9e6cd8e820de89fa3648c7a31988e611188fa59b957e5619a7293883ca448894629b996e6319aea468a3266c08b1e4f692464e193b232282f60faa3c22859acd322cd920fe8c8a060a2ae6b3596f6679a7224989564d1852e869494766786ba639493724d9a0e251996d29bd1ae29b595f3978b0d24ec0c635c493724e8936657423f278823e986886e08b59d73a4a69659152eb7e792ea86949ff27f9f9d486d1864608d0a48659c30f688ad66dc08668881cd664c3ea)))) (q (q (q (ReplayFast.packedGroup 6 0xc9816201985ae74f9d4274ea2c6391810e85a836265892962ed93662928aaa2ae87860d8929e4d3862e07889560c9816219e886a9c68efe2c88fa628285728ff883e4e6898e262836e1f693d1043c53a9df98720f69941041c0b22d083262df8b6a2e181c2041857a5be97d5041c57a5be8c6e0c981620439c4a711a0f28398f0238d8f5a50791de8e692e20d884928f8a0727dd8106838410f15e96fa31b83260588066223927a4a3927e8e691de4b68362124a3e232680b674f9d4685aa2b2041d87219c888a038c40a20240b738e893d02cc32631b80e202c895604195a634e810e88fa0ae891a24a8908ac20198e3a657940e505936647d9a3288e809e725825a597810a2bd80b60d39f9d043cd3a5699b9a043a0f283ba0ea3c08e2239e8ac29f3940a503a39a4fa93660d89a322bda0e6027834e7dd863a2ee8fb50d3c46a14ea77e51280da9018f2e1fc87fe228410f01985ae8b5a2de0a98ac238ba7ce597940e5058af649f91f64a6a97a1d697b29df944a1fca28e743876e8bb410731b8326058810e82ba246892a2420198e3a07582b27e780b60d38106505434f39e995e75b8aa22af8736893410f2558c6e0c981625be9b9a043a0ee47c9f760d394ae839410f255832631b85ae8b78e2e39e810e7f0827218e834e8b18a1a1bd92de902a7ce1208aa22b6a2ed0d3cabe6ae410f38b85ae0ac9c96025809e813a2c62afa7ce04380ba9f18af502cc0e215e8ece5be834e1bea2ea8b6a2e283d8e3a72482a62b080664a2928e49f9e5a59791f64fb92da282a16e0428ed21bba2b602c8e7618487fe13e46fb5be857a354a0f283ba0ea38882a62b0a7ce4fb92e21be4d535be857a5f8a2d68b78ac238b8d524e2a7cd61cc6729e5434f038857a0d38ecf0c9a0ae891a24a890a95638e9dba724914a4a3a24e4fb995e2a88abe1cdcada88e434f15e80e20c996fa0d387368baa2e283d8e223eb47375be873683c9fc28b7849261c8d511cdd6fa3c0998e83b9f763888e7a18e84924b792d64b6a40a4fa94023b38fb24638735663d6fa38e9c924a3927e4fb92da1249fbe6d8995e2a88abe2b69fb55f5e2ea6d9a0f53ebc0665f5434f0c982b25be80e241a829e57140e331b832605880e241c998e3eb834e88fa24689290126de4faf02e90720c9857a6e5a23e82ba24689290120199c923c08e3a76e8e8e49e928a4a393ea51691f64779a32517a23aa108aa20428bfe3eb918e6ca5b9702e96fa6e5a2ea8b6a0f60a98066724928a51691f668c810a8b28aa2a105b970d8862e4a5a39a49f92d61bb82a683a9c928b5598f0c980e241c8c6e058834e88fa0ae891a24a84d9012663857a6dec1da5e8809e2d2a239663c06688f9c924a2945a47d9a3288ea8422a89d0a7e780b609d810959fc2a609c9fb90d3d6fa0c980e241c97050c9c5be0d340e331b816203880ba59fa0ae89280660c9998d081c75a1e0876a893a21e3939d0e92487ee081567f03898f26de96fa6e5967d6e6e2ea16ba0f56e5d8f26de91f1663d1f27e7a7be4a8810747d81d6004825a041a02121ace8e184867a663886a9c65b9311aa35aa36567f12e9b967f0967e8ba82726e4a7bd6e5c95616ba0f67dd836218b82726e4e39a4b58a1a1bd59632558c6e6e4a2ea0d8862e65892a63bf935a15b8dce19e91629c65b9316ba0f6432cf02658432763c857a6dea0ae88ea24689280662238e3a289900e3c092864a3940648991de41f9b8e39390ce432875a1ee8c7a0c9a0216dec57a6e4904215e9b7a6e4e2ea83c836201991d22235b7b15e97e2839a0f638d8f023a3836218b92964a9a39a500935a4b599373d591973ec91961ba57e315e9b65038c0e25f8a246892900e5c157e35be80e25c14af72bda0715f5c29e2869e595bed04240aa2e91b1d5c65c986c65e040e331b80e225597d682ba0f681ca7c67dd863a5bc866e9c68a0a28896f95f5c0e2255872a31b8af63a7a7c65ec97d619ba71a1548a22107840228397e15f5ce9e59884f15ecdf9e16b9fc147cc2b20754af784d85ae85a40e3401857a6de80e22bd4c9b7ed9f9e7f19fc2391893d2bde13681ca16a85b9f86724987212440e315e900663c8c6e11a8e9e038861219b8af682ba0f2839a0f67dda0e25ec8f0238d806a28292de57e91f2452a97a83e8aa23264af718480665f5888e4a3927e47792da5eca23a2bd8e463939b8d5ecc2721bb4af71848e9e88e9ce68919ce2892a236123855276e916249e914a4faa24e3738bb63bc886e2bd8a5e5ec57d77ed9f9e7f19fb212398728f840e3038a0ae83d9f7618e96f1038c57a401806647880e23878e4e9de9b624a3927e47792da64d9b8d038cf8a2018e9e13c80e26e497d63bc8c4e57d57d709c97d6738a4c56e4dbea6f9a4c56e3e246892a24e3c0914a3d55b637f09b624529fc96dec57a31b9d0a84da07285a9b67724927e4b6829e1beca1a1be5b637f19dba7f0593712482728ad8a0a7964dc33709b9147ace4a11a991a) (ReplayFast.packedGroup 6 0x21b8d723a08245054c9560c980e207096fa0198c6e01e8106742816a83d9de27dd8272571834e41c8c4283895ba4588a0a04095ce56d959e054918105add0a3ad8b425be84521459e467929b727708f0238e8f5a05a863a0d3941e509942e4778bf22df9e364d293ea8c192e278e9162282a88e28980823738fb21bc8a4a07a81e607c8e8a34491d6264836a2b340e325596fa0198c6e0c98162038848a83c836281ca72683ba6ea839832241c849283a436325580e2122a0f683c8f027119c4a0c996fa0d8a0ee39e848283aa6aa7dd863a2ee82823ed93ea4b58a1a1bc436331b9d0a0d8448b5be806631b8326058851a13f848a859a16a9baa15e0c8907285884932d297a1122c32601996fa9aa851a02180ce0d8906a8b89fbe0fd9d368b784828b48bba5e897aa2d28bea2f9a34a8b08cde3558a726d490dd120c0ce02182ba65e436303383260218c6e058846a9ba9b462548e9e56990729f8805a152866e8cd9cfe5e897ce5db96ea25c9bd5038c066038a0f61459e49038c06601e81063a78c6e74296fa038907205aa0f283a9de27dd922aa09a0e505add0a1459dc278f863a0a08bba0d39e364588a0a37385721bc41070419de2148a0ed041c51a1459e41038c06601e96fa0c98c6e038810605aa0f27789f763c0852209c863a83b98f23a7834e839a0e238d8a0a1bc92da5008f56452891a83e416b0418956038806601e96fa31b851a1459e42770863a0d39e364588a0a5c997825f3854a486a87e5db96ea2589a45041c0e2019807a5be832631b846a41a98f23a7810683c9de28399f763c08e3609c863a0d3a0e24588a0a1bc92d64b693ea5008dce3d58bb6452886e83e8e4e1f78ef23138fb9041c32641a80e2019807a31b816211a8516770834e78d916228281060739a568d5815f288810f10096e1041ce9e00880962b584f2773a5b61fc978678a88161da9749038c06601e8c6e0c981620ac867261c9aae03684f20e48df215d89c277d407b704851613f9df1019c066041a2468929e16403807a15e80e2057907288f8362043415f15e83266038c6d038c326021973e31b407b041a246892900e82b8e3a3c0806678583262558492569907288f815e2d081c23d694266b7848e971848a88e807a1d68b722e4a0220438326021a2464039ce27398c6e058846a03180e205aa23636191620c197cd057e246892900e82b8326057a2429baa23a2d298d5057e246892900e38e8e7a057a23a1b1940e120995e8938aa22b646c7891a24a4038e3a49f94029719b8e01ea41280844930c980660419e16021a246892900e3c0a0ae31b81620ae81ce38e8b422df8f5a64aa2390d8c57a6a48325038c88a03841075be8106077d0725ed415f2ac9971041d6fa01983260418b422df815e83d9b9a792a2ca9378aa20d89fc6077906a5c143632218325057c3260198c6e057857a0d8980e778436315e832631b85ae6039e45057c3260418b862da8b7e2d096fa0198c6e0588956070815e7129c4683c9de28398f0238d8f5a50791de8e692e28f8a0e222280e27dd863a9ef86ea81c89fa6d1866e41a86c5038c67a038a2cd057c1065be80665c18b420c98b7e1cd96fa41a8c426d1888614e83621248e8e38e80b6057941e123a39a9ef9fb51cdde4678e992a02d41070198c6e0c981620419e4a0c8c0860ae81cd077d8f26d1a2ca85b848e18a927e4b6827a1bb41075be80660c9810609682b20ae9dc27789e4618e8a1a16b8f0238e95fa796914a020807a7939e3a9049dcd041d6fa0198c6e0c981621cd857a073805e02580860279de27919dce78e888e3c08e3a49e92864a3927e4fa922647793ee4b680b63d5a3e278d810677c81de19b9e2a1da82da0c88a3a65791e279047372559c9602186fb77885ae79145734d692e114ec62e18e9f85124dfc28b1840b9ef91d212343638579f86123863a49f92da28686e90d3c66e478415f3c0927a4a3927e4fa91de4b69935041ce8e18b9195019c06641c810688fa24689290125ed410f5bf9f9d041c06641c80b35be97b5019c0b22d083262df810682ba246892a23a38e80668908abe6b84067041832602c8b6a2e1a24a2d0a0ae8918f02403834e0439f9e2dfa23a2898e3a0198452057a1363a3a7be68592961d693664f88a5241f90a631e9282893415f02c8106891a24a403840a31b832602c8b6a2e181067399ce22d0a0ae891a24a3c0900e0d3857a14e8e9e043815e2dfa23a0589236334a0220d8928a5168f968938e4e6e4849114ec66e22294cd124e71a46091625c34363a14936e1d6876a893a21e1fca75d057ca2e612410f15ea2464038f027389ce631b832605882b2043a13621aa35e5338d86222815e0f69c250d3ce3a9dc9c91041d6fa02c83262e18b6a2df8b42041834e12483627dd449325597b20d8c362102cc4a5c1436309c95ad0d3c9566e6872a5be8bf231b832605882b20d39c4683c810e3c0a07221a99622ed87850d3c9566e6872a5be8c6e)) (q (ReplayFast.packedGroup 6 0x683a86d28ec00a10897023f597221af95c1286cfd610846071b3860521ac422282886a0024a0f3678e7d282d77e5ee91aa5ef49c327084fe143a0ed270e072146a165264e1622d2a15d263e1e2185a161262c4ce579497326d9999228c2827e184fe7dd488f4699aa121ad16e31b8f2a9849a09203ce56591480b410904e8b747db175a735122c48a31b41530549b0d07cc1f258d47679358bb11cdcfd221b8fca3f08db662495de4cf8c7220346eb1c982661ba47277ce850e7b446fb09e86eb7ef850e7e146df1b79f961859f851b7c61e4f046cf0a9828a7cd44933a49909122c67e28843972aba53107bd67e78f8282770415307b86ba05441ef58d86be62e41ab0239825019c7b6715400b019800a891a24a40397b5068da9a44a9b29019c06641a8e5641c800a892a24611881aa30b8c42312886e0688ef23a7a13610883961f789b626e824e7e7865e07b43970029f060198e56798a02201ba2460e585723568d7a0c18bae1ed879602a8a7a893a21e31e8e3212241ef5b781ee56c41ab41a9072002a246019992288e81a27c18b565e741a363ca23a3959e62808807e38d809a3f69c861e5a24e124a21d02cc15262e400b02c806641a8e5600290723128c4230b84623bc8e9e068886e10881aa1f741a306895c106ac42226d89ba093853a5c841a35df86de0544007068800606a463b3bc8aee066457396f97dd148c36e50f400b0028571081c9da73f41df3378ce201aceb293e400b02c806601aa8f2023800a15490722bf82062088a22108813a6fb9c7a26d9bc501ac0b20778066002855241c8c4e695a38201a8e561188ef26fb84223a787de71e89b62bb94d2a478306126853a148406b01981de41c8c4e8e080690e5c3965df406b0198e563bc8e9e5f7977e2bb81520c186ce01a849a25545cb1728c8269645cb8139e8e2d5a04114ec53a85b862a7f1442398397b9081ca1a5df41df5be82061088ae607744230818aa218e800a15496fa1ba829e288834e10895ad081c066395a3820028ef63bc90723a7820657d842276a9e4678e8b5659244231429ed285a95be85742078e096fa6af85ca76a9e46792820678e9df23c08e366b1943a108467b85ca15e3209ffd18ed6fa18e806600285525be907219e8c562a88ae61ba829e57046eb76a9e46792820678e8dd23c08b5638d8f2519ece561188c363bca40237e8e9a5f787de45e971ea29867a48f46c776a9e462d59e39181ddaa0a68545172c28a7d09f3e4329ed1154c606172420762c9da9066d64e59b400b5be8066081800a41a819a0ab9b6a03897261a897ca154978226d97ce46397c5066c00a41a8206019809a5bea6de073a6aa571803603897261a786a25c195821b7978226984f6377882212c400b08196fa01989f2175800a0ae82ae41c80e25c989ee066869d002c20601989f2a3c800a1758e5602696fa11881ce9aa99b601180e22bf9a9641c97aa57197a25c98bfe1a79d2a43e463b094966a1b79a99081c20615cd06a02c455346a97c5081c20601996fa6da97b6019809a41ca08e0ac80e2154806a1a796f1154d07231380663959931081c06602696fa9b78206073815a1a780e25c9907241a98f2148c06a5bc44df148850a859406ba3a8e5601a9e3a7219e621e581e67939dce9929e2901ae8ea395850a85aa15e01a8e367219e621e5a1727ffa14e124cc82122d14a8e544536caa9066cb436b43d9179054c152639436330d886ea2443237559d223209c15003de067929df218586ea4b792d68eaa3760034207019809a5be81d60738036011804e056820641a81c657142073a78ad613c84de2698a1a07195b507cd67246a966d079de464529e4d066c19a1a841c70a7a80d05ae2ba452a2b1054d1aa63a410f3a78552201a4c5038d622188861e7f1406731b832601980e282ba246892900e05481c607981f284da72689081de0218a4e2d0a24a4038f022df816a6008afe88e857a031813e02083ae1d9a022081810d079c152038a246892900e079832507cc15203381c60c980860389ce27398c6e058846a04c813634c8c2a21b805a0dd86e69f8867219b810d071c0e2891a24a40381de0548c6e0c981620c841530389e160388c6e82b8066140a136147a2420d39ce63a78552742810f7e7a2361078a22283810d038c3265be80e215e815207181e70ae81dd071c326021872631b416b0218725057c5ae8b741530388c6e019807a04186fa145834e1ca8e9e154857a9f186ce9c69f76107815d038d6fa019832631b895603881c2071815205a81e609c8c6e0c980665be895603881c20718152079816a41ca88657197aa1af86de5c997821a9a7825ba81f20aa9fb909cc3262d096fa2df80b683ca0f67dda0e614e8e3609c893d02dd6fa13fa16e85a9f8614e80b609cd1de09e8a1a07ad2e21bc41e70338132079906a57186be1b797260839781079db46254907257186de207978105ac152255832603881c60708c6e05880c62218c2a) (ReplayFast.packedGroup 6 0x154a2467c182a2890907a41a8aae7e7a802893914a44482625a042a3891808e401800a39589f2275857a53aa23e46d8ef22d4a23a2a88e36374945a50b8f624529c86893413f032827202d808e29382a2143837e41e906a74c9d36a00a2e6288813e3108afa2b7a6aa34386fa45d819904fd9b6221813e42e8b7e1be83ba0eb8cb2589437f0238a525188e563f685d6a0090ba1e588222bfa41a741907201086dea1ba6c61a589b20e542a389182a2890a802893914a0cad1126cd42a38918e563f6a80279890ba1e5a24e8088afe2bca21e452a23e88e8b4a980427303280b6401800a006886a034d006006837e002401b115809a034850e1429e4679094623958fda721857a1759e621d687960799e4e7819dce78a8e321858f0a8ce82da420941e8dd8902150871e00684c237640d30268456002a246785851289094623958fda2089c8615e85d6798875a1e5a24e869a022887914a38c8f0a8ce82da420941e50989024ed871e42f84c20c094ca4ff40cb02d82720a885520ca8c3a032906a39b86ea07c40cb0238e562bf813690080ca034938ea3f857130ec2720ca85520029f06275a24241a8aae7e7826207c49d77389ce60238e562bf813e04d8ef2032a54e0ec99910cac00a10b94ea41e91b629e8ba66a142a302d82720ca89d630e82a241a4c3b518906260085d627b8f966c349d709c800a10ba246a00a24e4529aa10cac27253a907241e91b612482a241e9462175857a2a88fda0239006294a24688fa23a8698e362d28f0a3d6941e509a3768c194462929f9e01f815a741a0220ca811e62d988509cc00a09c837e21ac50e1429daa7908e567988e890dfde167c185128908e56798999109cc456401809a09c837e143850a7919e425188fda41898f2721879615e85d67929e3a0799e4e78a9e063a38f022898e3642093fe509a3390dfc09a8919e16144a2423958fda63c9c8679887961d6a23a893a022887914a07c80f630e427341c82720a8d7de3f5815109cc00a10b9e160a8a23d02dc32631b81620dfa1362bd807a02181ce02d832601e808609c89c102dc37e84d80b68588c6e41c8f2a21a437f0c98c6e058850202181ca15e81ce02da726a06837e82ba0ee09c80b631b90723caa0ea82b886b288867e0aaa74659b89a2593437f0c98c6e05880860738a4e9c984fe738a2424e3a54e46da23a0df8c4204f8ef20eb8e4e283a02221aa24d0dfc3260218a4e31b90723caa23e0c98a2219fa74626893ba066a37a2ae40b70c98c6e058800a10b837e84d8af681c807a27080860738b42275a16231094f641880b50dfe81a002842e140837e0c98c6e058850202181ca15e81ce9c9a0ae83b89d683a827331094f64188271275c2aa58d437f0c98c6e0588086073a72629484fe738a242293938e953981a3e98c4230b94f66008ef26fb813e21b9b4a8d584120df8de69d189d6360a3ba3a54fa7606800a10ba23e41c963609f97de7e79442579450301e850282b4cdf3379e7a09b9da9344ddfa2038d11190ce565918ef6193864230a89ba0934f9702390522bf94f61904f2f12a84a6378a5293c9cd5a91b4eff2d59a853b3dab27fa4eb3357a49d3a2c3ea7734e830fa9ffd0a8c2a258d4dcf3739999354cd5255c488f22381a139ee16a859937e85c4e6b39a845139dcea66db84f200d84ce3ff4e6b39a9b3a4649b3539ad19a4699b3d2b9dc7a2b94e2f59b91a659c4dcf66791a6668488f2239a9e46b9b35223d1b22234d73858a1e2191a2d9354d54a46b9589344cd128b6900e8b54d13409903e8ba4c0707c8d123018d3b6c09b0646a9a89344cd126a04b737818b727924d136b391aa6b44cdf09882867704c9b13b84ea377802212b4adb7d09ed21919ee929eca7a8b58ada7cf455b51384ea13b855aa298dde9c74c3713a84ee00d981d2f9e34648791812edcc5604d80d242c4bb365d926e6684b731919df1193cb72193a16e18fa1ed2dce1da8ad86468564b2306d8db673f91863389d85196c88630d9145193c65a193a11d2b9e8da4604adb2d3a2c52b3e95e6ba4a7b6c98b522d29f31286daf229e9ae9197e15204f4643190a16e84786527e1464319786421919fc5197e1ee1979f950c8d70a0c8972d21acc8205c432312f9761002c86a0028322286a2465ed9032203a241140c5027854a3b40ca241286c00a2868a3a28283228918a5200284223f4886e5c097222b699121558acd2b6ce5639aa242893911245297d12b3e13612f975928ec00a286800a2828a3a98484212aec27e7e74ab30a89e152abc68e39ba1361449e152aac2767e74a7b4639aed29cdf060989f9d294c46211a8c6d28ecc6e3ca9a091f6c796a1b4323002886a0c8880e20297b50c8ca3a282886a00284225c08db63f08fd63f48fca5c886aa25587da1548a2245d89a257985760af82ca38f8036009a8029da8c4e04e9b525d183ba32c832205c47db62f8fd63f0846202687da7219372288855626886de0ac907a3958fda))) (q (q (ReplayFast.packedGroup 6 0x3129b6a0ac9b46002842e19b97ae46191823388d5a39f9aa2079816a19f914a48084027f0467f893851683e41c7043801a41a90726d19d0a07181f118add0a57a8e9e119933e1f7a56219b8f89043c01a41a90723a78c6e3958d4641a801a31b809aa3a87161198e9e395986e41c862a04395e118ad06a00690726d1800a10b81c658d45d7262916514fce7614f45cb3a9a8d6945457302380ce06a910604d454fa4d8435150c022256450b26e8859122c97239a43970c191790dfc1621759dc50cadd722884177361888a05d8ffd071c1c6a2a42fb41a82db5f78fd66c3426f2aaa23d071c1c609b9f9d09cd38e293a54d098c6de63f41eb14e89fd072d16e02c413f2028a3a89140d326e9045006c01a02c8f9e02dca2226b89ba2689045020c99a269904501bd6fa02da245006c06e00680d284d8082270a80239e4083034a16a006806e3bd9dfa2bc89928578082395a8f2a009e621e5a1727ffa14e452a601020e16a38d8ef62a8a1364108af681c8082292945a50b893e3d8a16e4528e92246a171034c01a01b80d2072850e202a2de14389c2a00813e8b941cb891a2429c9a8024dfa24d034c01a01b80d2a3c8e56294888e203a47234488166918e6a12f89729ad40d3006806e0028326a0680d213fa0f2410888e3bd81ca0ab812e2889f7618a96ce9e08859072ddfa83a82aa59a40d30c9a0ae8919dfa88f903e034a24e04fd14a6cb413315e81c9034cef62a88af288ea24638e808277ea23e2d28a4a8c193aa516942e2c09ce20218e4e2469646953a24a293945e09682ae21497b1006c06e002801a84d9df201e84de3959e627ff888e04f8e56798a16a410809a5188fda0349c861d68796208a172853914a09c401b01b850200680cb241850e1429e41006c00a3959e62032850a77381ea1429e46410800a10b809a0069c860799aa9032ce56798800a80880ca04c41eb0fa9da9052c13280840cb891888e203801a02dd00e892406f00280b6032a1360b6806e41e89c29c482ba7b483ea0989ffd01bc2da032a13685a80b6401800a10b82fa0238e5627ca8f215e875aa0080d2798879685c9ed27ffa14e452814a01b908253a91b607a414b09690060ad90628239f8614ea15e05286f201d8b5662042fb85a800a10b832631b8af60ae82ae2558e3e41ca6ea3ca89926a1848a2889aee9d189a26bc918e6ba42db032a13602d9df201e84de3959e627ff800a401a16a034813d07ae172857867a2d59339034ce56798809a5188fda17581c2721857a1d68796847a1728538f0a4528e324208f5650993b642f8c7a8ed8679032c0b600280ca034850e07a82da41ea7120ae826232b42db07a80caa3c87961d689f215e8e56798a80202380b6034800a0b688220be832a7cf83ea813432b0969006002842e0ca82b63129062823853a1bc92de4b693b6500837e4529f460faa0550dfdaee6968e323d58dd63c090be172a2c90cac00a53a91b63bca7a629e8b0232c81726bb914a81583025b042fb07a80caa3c80b6034a80239589f279887960b68816208850e294800a0ae82ae17581c228894ea41c949a1b7a6ea3bca86e9e08b0232c8172846a53660e918e8f496d90b6ca526d397dea1b90720ae82b6313855214e85726c38d8296d854e20d82a30bc990507ac0b603280d213f832627082ae7dd862a0c982ba83a8c6e41c8f2a53a816283c800a10b91b68398b4a07a8a221229d72a0a9981034c00a034a24241ea7129c982ba7c183ea80882631ec9b520eb847d034c2a2a3c87968878e56798a0220b6a246a00a24e38c914a27c9006002826220883ea7c1958e5b582fa034426309880090a8cc6e0c982ba41c8f2a88f94ea058a246002842e46da23a2d281ea288867e75ca746a0a899667a41eb0589a86070a66a3f597dd04cc3ea7c140d315e845617582ae8699f9e8ce815602f91b9032c0b6401800a14080ca006886a14080b603480cb0968a52002842e032850e1429e4679082a207997de6d3955607a80aa026a7a604c41eb7938e323959006a3a84ae1e5857a78aa86e4209e4a18b8f0250181e90a8dc861ed80aa026942a61481331b19a85032c00a10ba24678585128908132893914a5f79b4e55582a202a809a9e980c90a8e2468938e3239584564018a52a3a84ae1e5857a887a86e420a24a6e38e8e3c0a3d504cc42e72187b602a809a50a9852032e23a3bf9f0502dc0ca85a80b604c9df2a00a172452800a09882a20caa1650a8e802395a8f24e39e6242e8af219e8cb26c6426310b9aa104cc0ca84d80b61378e567989ffe84da16a401800a04c8262a3a84ae721875a1e5882285ca14e452813e09ce1724208e3215e9ffe175a11e8ce94264ed90be0c0829e56a42637989ffe002809a04fc3ea7b4413384d829e07c40cb03280b609c813e1548262143813241e906a8b78e6ea0086ea7efa2e6066862a4528fd658441330238a52395a8f2a0090ba1e588222bf8af204c90722e98a7a010a86e2864263) (ReplayFast.packedGroup 5 0x3e7947e098864e09b81b605689ba8b382420358eee00f8b72037a71e34382a6077906635c43ab622826e1ac95f5091c13e073869a1a781e2184a782269899a9e498e6208902d073c1ce308807a09182ba0ab81ee098869e0eaa24a4159999091cc2201e808605a81ce04f800a293824605a807aa06a42e90a9dfa0f98e9a07b9cfa6f99ce27528bea581424727b980209143e790a8ef62c0a54d0ead026666434f5b6843e5f04253973966d073c13e308807a07382ae098869e288a782602a6c671ea87e667995a6bd882248341cf04f8c2201e816a00290660918086094815a221914630a81cd094c00a04f8c2201e816a419824607b826258288a22ae42471a7869a26c89ee05688860918b022b88c2a493413f04f8252308813e0ea815a002a81a01e816a021834e60095a60ab88867418b023549cfa016837676443ab098869e103434f03189ee098840d04fc0b204f807a0d39b0e098826e0ab86ba6d0434f04f9b0e054826f84da1a6191a24904fc0b21a6869e01e813ea1282ae2c141ef88f8cd6858416b270a1369c9a24104fc13e17e807a1a7800a3dea6a901ec50201ea13504fc69e1a68956957813e05680c622180860748c2a09189e25f7413f140976681c406f1ff8a21006c0ce0ea881e0eea47d002c01a002834e05a806e04f8ea644c416b0d3849200681ee05a8db6119832609b89b608186720f981b657a91860c1a6b63388d0a127a47e00d8ae5124c1ee002801a1248a21147c6a22c84493541834603884890d3cc6e07b801a0d381690f9c67626d91810d3d16e0c9c26e71ea87e513426f19d8e75038c0e24ba41ef002888d079ceaaa05416b0028e69041c10682b9e16147a241002c01a05a800a5418a2105ac01a41a90723a781e63958d46006906a002816a41a81e6395801a3a7907200285523f688162b58ef23108d3d079d06a002801a31b816b0d38a21002c16a41e801a0028ea61a397de3f584f213b8e76a49910231b8552606a7123129662079849e0c1950645f41e73a98fd613c80363f48fc22cf803a1a384eea4984ce0f99102008886e11984b2386933e1cd872e307909e36841c788e8abe890416b006800a1a384665f78fd6a088f8a39d80e6a498c6e395989231c854e124410f07b826e785400b006906a41c8e9e04383263958d4600685520c99d0a002842e05a8cde58d416b2bf808e71a410f5f7810e058906a006816aa2d8f8905ac1c641a907200697de02c810e18a8e4e)) (q (ReplayFast.packedGroup 1 0x3e7864e71ea87e03440831a7869a088808100fc1ce00f8246622826e62298e21b295f500fcc22073813e091800a0ea89563da8f7657d988a) (ReplayFast.packedGroup 0 0xfc03e073813e020988a)))))
set_option maxRecDepth 524288 in
private def tab1 : List (Nat × Nat) := [(0,55399466),(1,9434640312967181),(2,61962300),(3,151083565974492853865644104372232),(5,4006810750383381671),(6,7825387641713289),(11,28501427861),(15,8386822679382076),(18,27425588877),(20,34132786201),(24,969752721797568010761),(25,64349349),(26,1206476698258140052409506),(27,25953398439),(30,6626091433228329),(43,13838564274833),(44,98344),(45,34276210728),(50,8175711855596071),(56,8386822673037359),(62,7047339116083209),(65,8175715633625129),(67,7331287750703121),(68,14680278366460442),(71,984109663875323186975876),(73,14320667007109),(74,13833189533829),(76,9914565593133),(80,17555863723679),(81,10492577332614666),(82,6624851241492509),(84,25815490609),(87,2180901762968771123749),(90,8175715909400617),(92,55673428),(93,1182800013585708811639979),(94,2309849960703451027098),(102,66658320),(103,10523500420012554),(104,63012976),(106,11498338459785),(109,66968787),(113,4186249520204505097),(114,34274893352),(119,2356255474714766036130),(121,33199574671),(122,8386822136166447),(123,3753620981390800937),(124,50405392),(129,34288004783),(139,3501490389229839492),(142,1912738515754624294532),(143,17546997218948),(146,7261060742585993),(148,34154291216),(152,6626366581143599),(155,4294053211816353839),(156,4205497726609199748),(168,917783781660757141558409),(176,2226586952567652951185),(182,32409223214),(186,66707648),(187,1182781566487657039338122),(190,16593130192942),(193,66975412),(194,66945719),(197,7336301135749762094),(200,12530331176476),(201,17549416289959),(202,8246431205906058),(209,50155151),(211,34131213329),(212,34132799614),(216,4367979984653226658),(218,34291181294),(220,10915272581733895),(223,22994559117),(226,1126334332071501910554),(229,34290130100),(248,2310066204542032763051),(251,16317849118379),(252,8177296181584425),(253,4186777297999651369),(258,2002028985262557711),(264,130076),(267,33309),(268,19335493657),(269,50412696),(270,969915485321466486799),(272,34132785694),(273,8988604111594126),(274,50409616),(276,66707568),(279,16524544678060),(286,1126334332071099257370),(287,24199113351),(288,7825389789190793),(289,31859234348),(290,16518628565038),(293,33619041472),(301,3844292071432464516),(305,1163919770885736698555527),(306,14658092477573),(308,2273762495512464905),(311,4185966531651588617),(322,4602129157743196697),(327,8988395664133774),(328,2201912505165179423),(333,5660290128466959898),(334,4294052933717221935),(335,8460704172037799),(336,23123270279),(340,31724754060),(342,4602058030819137191),(345,34276208308),(348,2134605538298818797705),(357,16240656586797),(359,16243074091053),(370,16447354001063),(372,20433920536),(373,17555589516943),(380,31870765709),(385,1921853905645966746129),(386,6696239904877103),(387,4511425430014730381),(394,4602167440159364775),(396,24200687668),(397,302676207383063020954211357),(398,8812135314432016),(400,82904638191528096259121286502971439),(403,4294124818075777071),(406,4348835551105587849),(407,2272956331817722516100),(414,2254040225189696141350),(419,62738063),(427,1792709036090150429828),(435,3753619180717613577),(449,1025688344169342310921),(450,21246320669),(456,8386479754137230),(457,2143214869704650019340),(463,32812922551),(466,20438859293),(471,8597929985124405),(473,8988462236653223),(477,17480965242513),(479,4401293652019929124),(481,7259960962522765),(482,5552838636654060573),(495,25412323989),(496,32932976805),(498,64309909),(502,1206458305803551935646370),(503,8988606929140898),(504,31993716387),(516,2253931787229804394004),(528,16516866437684),(530,8985027473132703),(533,4331527734861073544),(534,16513910192665),(539,105667),(547,123072),(551,529828845200978394488836),(554,8811305308611754),(557,1145039816274369492900514),(558,14038112418317),(566,3970782160059717797),(567,12806297511464),(568,553570256028230254609412),(569,2227091567316015072409),(583,24199113355),(588,21917351453),(589,4150641986216729740),(590,7259960828305033),(593,4367838968524921506),(597,88108),(611,1921854083347017392687),(618,3501596492101919364),(626,2309344394049402512516),(634,32274501292),(637,6132946891992606),(640,8495819702513877),(642,98332),(643,16042430671565),(644,8529764966019732),(645,14872049183365),(646,66689100),(650,32252164632),(659,20304695940),(661,2033040465814479519377),(662,520190349187983817323542),(663,8987709011484322),(664,8599858837792901),(666,14872049166469),(667,17555867406990),(668,6624438924632081),(674,3826312857559310479),(676,33216123572),(681,572496128179279692062239),(684,6624018688925713),(685,10456782878741),(691,53575756),(694,2198555244460713729548),(698,1995748864086720455825),(709,17555867402939),(710,1117688337233120350749),(712,17555460283559),(715,1894454993979664586378),(716,1007656318752479142023302),(718,2347066509827741114397),(721,8847525982609613),(726,6556824350254608),(727,577126495305366597022732),(728,1081100529051486138389),(732,2198555244460176858632),(743,15146922896025),(746,4403268665779235474),(748,34141723694),(749,617739413357404177833726596),(754,520190349187984895262234),(758,8986884503841937),(760,16792828061749),(761,8988395665184939),(763,13012316268691),(769,14183106158673),(771,14183645110865),(775,17209454072986),(776,25277581452),(777,4329870072479774261),(781,12530343827111),(791,8601508107361424),(792,34288012990),(799,1533938089839831048),(802,16136841781),(803,1135576565282875677429410),(806,12530343825061),(811,4185965305452853277),(815,7190417102625323),(823,6624438944561169),(826,8315216174537236),(828,13286392282769),(831,2309813013807095421572),(845,10492576661261834),(846,54100046),(859,32259504692),(860,2198916166027973785647),(861,12803068949533),(866,16240656586796),(868,1116400651340417761353353),(869,16588953952904),(879,21238921753),(880,10491890137583117),(883,63003694),(895,13150835009688),(896,32677943980),(905,11407790846519817),(907,37806608),(911,16588953952910),(919,16313948932749),(922,130288),(927,16042431721685),(928,3392557704094956045),(936,24997323322),(940,16245767616140),(947,3392487346093967389),(949,12388846812701),(951,16592452817583),(952,17474107489821),(955,17555864247454),(961,4258094783294110765),(964,2253571004612508670500),(969,17280317884556),(971,12392904873637),(972,8985096728695962),(973,8988608013636778),(974,1182753896725522791618731),(977,32265820269),(978,12805221707819),(1003,2021134443441310217),(1007,16309646347919),(1015,7508385767961233),(1019,14321475986060),(1022,2226567985507007274122),(1029,161921789160684080065631732701830),(1032,63023188),(1038,8318176627595403),(1041,25012288552),(1060,174907),(1070,13769846890633),(1078,32945579709),(1082,41492520),(1090,17487963212982),(1091,4406163342649887),(1094,8985096188935830),(1103,8390129948653231),(1104,12526286290461),(1105,7259957204163209),(1109,4258094367735568908),(1114,7328126363509257),(1115,34276210863),(1127,19358826013),(1128,17479220395047),(1133,31333124745),(1138,3699591022661129),(1142,66684537),(1146,1126113366289273293970057),(1147,999400453145029292473463830),(1150,8949636806540351),(1153,24204364425),(1154,8316591373581357),(1155,23395381294),(1156,3068228172919359508),(1160,28501420683),(1165,23124058253),(1166,960674628298933282824),(1168,2021311396764721167),(1174,17006517660356),(1175,79332397540313202886400152291531307),(1188,2254759108830943270412),(1204,13286388867607),(1213,4403828449258527274),(1229,8315214024956436),(1232,3212551775088563213),(1233,6556273527832214),(1239,8495820645966481),(1245,11358212528261),(1246,19359874589),(1252,17475181231645),(1257,28501420679),(1259,6662238959379086),(1263,2256062974486942220),(1265,14041903602313),(1270,32677140652),(1271,27425580685),(1273,14872042625189),(1277,33212944009),(1284,4421704454950695573),(1292,25416001581),(1293,4185190698959524364),(1300,4439755275991592073),(1301,4185190698959786508),(1310,8597928905074733),(1312,25818918552),(1313,8986886527348377),(1316,16868134971564),(1317,8531211577286306),(1318,32397664910),(1319,6626366555704357),(1320,3811454284453059009050),(1327,3392699692494375972),(1329,17551295594137),(1333,62212749),(1341,14389251740292),(1345,62750375),(1346,66942623),(1347,17557075362479),(1348,16593392058001),(1351,17555867385489),(1354,7050087905925696),(1355,8246431608559245),(1357,14316640475275),(1360,2345584851990257089049),(1367,66682920),(1368,28495637022),(1369,16243074618532),(1370,34132736537),(1371,16589230005905),(1374,3537448199273871401),(1376,20438914697),(1385,62496963),(1396,7331291516149805),(1397,8597928099768365),(1398,2236405538076710489250),(1401,32126883471),(1402,62490254),(1411,1390574301065611674935820),(1414,1390574301208135869686314),(1418,3392698441585150484),(1422,3681984076846471689),(1424,1126103043052111775424036),(1428,3392697615340816904),(1431,529875304121149771747844),(1432,27425577607),(1438,8106448826486413),(1441,6696735056362541),(1442,4331810446789153416),(1446,3067662530154866701),(1454,12530342503052),(1455,2254760447494271019532),(1457,6274522591290413),(1458,28494047261),(1469,63820488),(1476,4257672155267357220),(1477,4401779703401171477),(1478,20434450968),(1489,2273100658112838574729),(1492,39910936),(1493,66662424),(1495,66665502),(1500,27955371141),(1502,28476211228),(1506,12942121703464),(1508,16588947661445),(1510,3970287446398942866),(1526,3699788614818142854),(1527,130240),(1531,13449173369910831),(1533,32128199847),(1534,2309849960702234670221),(1540,4293278740089167396),(1542,50412688),(1546,10498577),(1547,9638992945679),(1551,28369562253),(1553,39919656),(1558,13081173905055),(1565,7473132549999168),(1566,4367980190407951522),(1567,2180901204152723722791),(1571,1755653094604706962985),(1572,8988677405264034),(1573,5660817687215626781),(1578,2226658938967373460113),(1581,34288804035),(1583,34288797329),(1585,13218612805671),(1587,17276559788172),(1591,1163827537165161588667027),(1595,8490379563294286),(1596,31327619725),(1597,1755653094604706176553),(1600,17549015735463),(1603,4403895599917593),(1604,4602166747720937122),(1607,22279223282185),(1608,16039743163045),(1611,14038809517709),(1614,10915890115400217),(1617,7471479774308910),(1619,16521175820912),(1620,4511425017169654925),(1627,7444245411029359130),(1633,27955369608),(1634,16317833628297),(1637,5005819829559822),(1646,2253931361294928862761),(1648,8809174868251807),(1649,28642194053),(1653,16524813638830),(1656,3717134510257938052),(1657,20080192932365),(1658,14043246532647),(1668,3068292414222129705),(1671,3825395929822076040),(1672,26881365641),(1677,16868134976171),(1682,13286388871822),(1683,13286388871825),(1685,32408962705),(1689,8495751500208264),(1690,2356308635960498013329),(1695,17555858996881),(1700,23123008137),(1701,4294759441364491396),(1709,4006810751189470870),(1726,1921962275026133131918),(1731,50420782),(1735,34275948184),(1736,8460291867259093),(1740,984146665522159260886156),(1747,100032),(1751,4265431901956637),(1767,24607800977),(1789,4402419562538360844),(1802,16588959996561),(1821,4367980190405057186),(1862,8601302889474189),(1884,8246431608559242),(1888,2264094128876231427234),(1909,3699789372880132742),(1913,3970782161138690185),(1968,14038120544793),(2018,6697835918612127),(2022,4186037186293948975),(2035,576997368096435623181838),(2037,12806027040421),(2077,16037592256137),(2088,4294053211561024042),(2099,66940575),(2147,25953394335),(2151,25546276491),(2173,25144671897),(2200,520199608588817691063318),(2236,28369562249),(2239,4257461050132154388),(2291,32274470565),(2319,4259572661113605669),(2328,14250883759761),(2329,6556135951508111),(2333,13080230441617),(2338,24199110708),(2357,17548074113195),(2360,17546996429457),(2362,16796192172697),(2365,13286389923473),(2367,32252174448),(2369,11686650724760081),(2376,8989220301003943),(2377,4582073170028164654),(2383,16524545479372),(2388,6885977045511994415),(2398,16593392343725),(2403,28395928590921),(2404,37812249),(2407,5660997938939976221),(2426,16797136145029),(2431,66676788),(2437,31859234459),(2471,8213106028538021),(2475,16313948932745),(2481,66673710),(2496,11971292707461705),(2514,13766353039497),(2517,16796194523781),(2530,45173397),(2535,3067664660862093844),(2540,64334013),(2541,1967268544432590345),(2545,23130361487),(2551,16797136160921),(2560,64309897),(2586,32530856627),(2594,32140284588),(2600,4602165374807793314),(2615,13237930111324245),(2627,15146924716692),(2637,8986473002528409),(2639,34276195982),(2643,17549412349081),(2644,3843905729190507153),(2650,8989016565060799)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check1 : fits4 (runProg 6 (evenMask 217) (after0,get4 after0 0) part1).1 tab1 = true := by rfl
set_option maxRecDepth 524288 in
private def after1 : Store4 := carry4 6 after0 tab1
set_option maxRecDepth 524288 in
private def part2 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x4168f9e05a803e176808ea2684221ec8cae052850e3a0872504dc00a003905a535826d032c00a032813639887c504dc00a003905a09b40cb003800a41683a901ac40a79e400f002800e3c780ca07b9c7a09085da01a813647989b646190fe071d74e90a816904dc06a003800a03281ee11a95ea07a813601d999a12286a504dce4a071a6b501ec16a638406b003800a3c780ca07b9c7a09085da3dd806a13495a6419816a540406b002800e3c780ca07b9c7a11a82423dd95ea9ad89b615d802600d95de45e933e44b8f7a176857a8fe807a05a806a2a38a760ca853a622407b57a9066a2482ca04d807a33795f5090cf2226d856907bc88e003800a07b85da39880ca127802612b41ef223800a00384561798f7a02c816a01e8242419a6ea07b957a140cb4e2b344df6d384d33c7846a577a6b6a299dad115c00a00380ca127816205b845602c816a41982c9127d2166809d79115c956002800e032849e680991a115449f255800a003a3fa115c0b207c816a1b48242419840f7e7826a88f440b7c182827cd42736ec8435032c0ca003800a09c85da39884ae02383ab00f8f9d0cae13682ba24a7e7840a88e4273032826f05a8f9d032c00e00280ca09ba3ce002998a1768f1e41994d603497de066a51e05b9d7275ea5f278287962cb9b3109bc00a00380ca3c78e4a1768f91032c0ca39a42670a682667ee40cb003800a41980ca09b85e63dea6ea3e7824207b957a2d38a1909bc00a41997de003826e65f95363c7832909bc00a25597de003997e3e7819a1088186090df067b484fe7ab40df0589601032ce6a5f7800a003906603285e603482d206640d303480de88f86ce78f40df0a3829a78540cb003800a032997e0b440cb002800e06680ca28840d37c186ce76a40cb3c794ee75c816e337407709c845500fc0ca090a135003c00a00f80760ea94d603780d2103808e003a9022088dce193826e26e8272124d6ce21697b5115e24a406a241103c076003803e00294d690a8ef677e8af20378aee63392510eac00e2234077037807645783aa090800e5d343ab84da1a68929e1689080ca40684d109cd02a413a2e1090c0ca09040770038076002a42a3bd8df2198a7664ac41c726d8dcd037c00e39a40d738b966901dc00e002803e398846291c8e6a9ad888e49489b61908dcd003c00a00f8e6211880de01d80d20039a5603581c641d81de0ae82b631282629daa802798988a32c972205c8cae052850e19e41c700f80d6023846201d800a398800e69580de41989f2a3c94d63da8822577917a44ba8929ff8139035c00e0359076313803e312a3820378076118800a3989a561f789ba096a87e71e94d64119d0203281c6090c4de77c40d7002906600f800a00394d60b4400f002803e01d800e03590760238e6211884ae3de8f6a09094f6124a63e21b424357a87de577806a45e8ade2ed40d702381b636d8e62118906627c95a63da95de45e82724cf400f14080de01d80d245789fa4018242115849e03583aa0a29e06161800d0ead00601d915e03780d2002803e140824211580d6103907627e960a0ea864e25589ba3bb8491115c0ca181a16e847a1361889609103c2623379609090c5020378076034800a00f8e621189066569854e1f7960a26e82620938b361038d7a18e407700f85fa090807641d82b20ad8455071e136869a24a785a2420718705115c00a3988f9e798842274080ca3a0407703785fa0909a56002803e398846241985f2699808e27ca8f20318f7a3da8822108a6ea04e9e62a008aa22c0a89232c907e05c867a115867e0faa046810a00e814a0562d380763c38e8e238467f7a39f323209f450eac3aa1bd92de8ea960e161961917ec502037803e09085fa3e7819a181808e7418822a4046070329d0277c828a84d45fb002803e09085020379066066854e023a8f22089d05153c6067859f060a3a23d140c00a535803d127df427b49eea1349da9035c0d684d449339884623de8f6a577806a45e8bd24cf8a8e31540df5f7800a00f8e621189b4e1f780de12485023de8f6a577917a35e912e282842e6a1854e6c3849e0ad90761038d72a24813d127c03e5f7854e6c3826e02c84922dc849e137454f002803e5f78e626d3846203784921408f6a577917a0c1849a4cf81b636d821a993854e0ad90763b7813a0dd83ba953454f08184920029b4e3988462127806a7989bd220d449f1278009140c03e5f7800a12480b25358e6225584ae0238a0a10b849e41d9d0231281966a1449f5359a65124c4620028e626d387de02c94d607c84923de8f6a577917a35e912e282842e6a1818a7c18726419a8927cd840e30144935358e6225584ae1b4808e84d9e167c180ca0a3906688f43ab09b8ada16183a9103cbdea5a8a9693e43e70988dcd0eae11e18ba1ed091e11a55aa5f5090c2621a7a6c5073ca0a10b954904fda822fd9a89037c2621a79b0d01ad5de01a40d7869a24a1349e15034c9b61a640830aa8ab1) (ReplayFast.packedGroup 6 0x6c397de03881b6a2d9582a4d9a2102dc00e01b806a9f88ea6a0e803e002a87e9b18f9e06680e21af991a29c406f01b806a002813602d8cde043991a535906603880c502dc00a00f806a01b80b600381f2037960902de6c602d819904dc06e01a800e3738e6a22380df0c980e1034cdde054406f01a803e00384660028ea615584f20109b76034806e417810e57d81f20418e62644406f035806e5d340d33c58ff2066905e04340b7337991a038406b01a8612003800a03480de53580b204180b605a888e0b6848241d40df003846600f80d207c861233780ce6d3888e5f782da36da5b606d84f63778eaa1f7917a19b8d7a3608c2205f81aa023805a71a837634ca47d034c06a00f800e00281ca07a80ce03494d6021a41a71a8a4e04d8d3241d8b8a03786a226d89a63e780b605aa47d034c00e07a803e002820e03442432009ab5083c1aa023882275741eb072806a003800a07a94d60418f9e3f59a0226da3fa14741eb072806a00f800e119800a337819a57d8fd626d810657a8e621f741cb45b8e6905ac3f6738413720792ed032cce228040b774d9ce61469c4901bccde535810501ac03e003800a01a905a419806e07c810e254807b08197dd01bc00a01a905a57a9066392800e3a7803e3bc806e06681ea04391ea81d86a101bc62a26d851d01ac00a46f800d00fc00a00f94d601b807a01a991a03880b641d82ba031c10662240b701a800e01b800a4198e9e02d406b01e806e002803e535806a41d82ba04181ca3e7406b01e806e526800a00f800e031806a47a8721031d06625482cd01ec06e002800e3a9905e01e80b79f882cd01ec06e00386121a28a220b6406f002803e01e991a01b80e2373406f01e800a00f94d60038ea69f8806e041974d01ec00a00f8e6a01e888e71e89b6252407b003868a288888d01dd0f2449852101bcea690a403f01d803e003800a03280c641d8c4a01e806e02d8c229358c3502dce623268f923c6a56101bc0ca00f800e01e8b2201b80b6308406f002803e032806e17680e26c340cb01d803e57a800e119800a01ea5b603281361f7866e30884ae008808e13da51e054cdf23e441373778e6213d8c2200d849d032c07601ea5b6002800e119803e57a806e3dd8f6a1f795de19b917a3088d7a360933e05f84e679883061e5849a01682f220d407b5f7806f003807a01b96b9031ce9e419893501ec07a255807600f800e00280c641d8c4a0348e629b084ae3e488160088df213d40c73a78e4a41980c60b186a227c89524fd83ee33d88025148ef101ec07600f800e00280ca41d8c4e01e80d30838c2101ec5da01e88229d282bd032cf7a3da8f7640195ea09684663a790660318e1a0b186a231ca6ea25493f666288023bc8aa22c08ae23439c4a7539bea6f09d2e74980722ee8b4e391889d031d06681d82c502dc7fe1564077223803e003807639aa87e5ae407b3089376a404077003820e00f800e0028c221a88e6226c82be81d808e01d84aea268822124403f003800a3a9803e41782c6033a7e213d8fd619d8c22398808e12c88165f7403f00380820028f163088e6201e80b600f8ea63fda7e2a2040b70208242308403f00f82e9020cea619d853d01ec00e0028f162888ea65fd868a8fb406b41982cd00fcea61198fea323400f032800e01e8fd23f5803e01a8176002905e41680b60ca816a646988a04d808257d406b003800a01e905a0ca816a0328fd600f991a099403f02d80ca003807a3f48fd600f80d2308893a003800a01e905a034816a417806a03140d302d807a032800a003905e62d8fd23f5846239887de034824e26e81f20549f060a5a23d034c0ca003807a0028e62417803e02380b63f5806a12b85da098960900fc07a002800e417905a034803e031d5f602dc0ca003807a3f5800a41680b603194d664682ae05a82670989889031c0b6032800e01e8fd23f58266031832a09b8c210cac0b601e80ca002800e41798b61188e6202384b272187d902dc00e01e800a416803e02c80ca003807a002905a00f80b509bd5e605b950a095426701e800a00381ef41782c901ec07a22341eb01a8afe33741c731182d105dc2ae45140df17980dd052daca6b98bf66bf4137263a23d01ec00e002817604d9b76052807904dc176032800a0038e626dd814a63897b604d88225b3850a288417707a80ca002800e09981c62888b662e08b8a07b89ba6df826e05a978a622817603598e21b29ce1071c266002800e03281c6316417736d917205d426f8f383e5099c00a00381ea07b826605a974d099c00e0028f1607a826630c8ff637d8dde2e08b7a07b9e628f380663738cb609881720ad9bde00f98e2413a166185a1e5099c00a00381ea3c582661988ff5099c00a00380ca071cfe2071800a00382433c58e623e041ef3c58e923b98ff62f5a34e94f41eb45b80c9052c14a415904a890414b88f904e8b440cb0328e6901ac06a099840d04dc16a00f808e12c40cb04d800a032800e)) (q (ReplayFast.packedGroup 6 0x4f542630988186282426310b81866a7818615e892609888fa061842e610981a0f1842e061857a24982622069a1a0a59a0265d82da0bc9a8e0ce8d2e1eb92e50bcc97636b836e43b8c6634580b2a2e931a29f93ce1018a82080a5026a242db098829610b818615e89262069a1a680997625d83c60db90ee552873236d88b26a181963d482da31a8d2e76198c602c86aaa2e930e4c692c629f85ce101865207882026a28c3e3f49c826a59ede355a6610b6c42e6a183c636688b26a38c6634590aa0b68a063b6a6ba32182f628d987634c812e9f942db36b926247384062a081e208084466a24297061888d098c18615e9b1e249418720881432458956061891624282620bc94e253996ee5a4977626e82961f78dde050a6b269f8816008972e7e2976213e9a125c241435bb829626e890a5dd89165728142833972e7e2832a5d8429726e890a5dd89165f2a5920a5972e7e2852e1ad82da20597610bcc2f20988186245890a5da96e626e814283397227e2975a14b82da1aa97010cac52e1ac82d90c9c33e34a8a610bcc1865ee8186a4a42972458cf1098c1865a381865ef8186242976a09883fe061829684698be44883ce0d7891636d88b20bc972214b896a217933229f840607882025e98c3e3f4a50e72082ca5dc81b63558d7aa1842f353683fe242a5b626d828e297975a05c87ae1e9896242a82f24114297a4a97b9098c432061c1862458955061c2625b582620618296245890a5ac96d20c9969626e9a7e833a93e7e296a65ab97fe684969d0c9c90a5ac91220f298be22c83265a9852e25a885e4ca93120ca88165ab432ba2e969d0c9d4c224296b296d89b60a38a5e5ab81721eb87a625890aa5a782f3840a25a14685ae8bd8e4a8be429728a82630618262245890a69d82960bc99a214b842661989ba7e2a0ce68f98ea1aa82d90bcda7e36f42972429a762459b2e0a599a21ad852e109986626e9f8a0b6881668f42db257a1a90a5c9161098cf2619428f3f589b61f880c9098c186242828e0989a72109983269fa5a696a87ae1ea996a4ae98ae05c86aa0c090aa80b40cb3f58efa26d83562978d5a03242630a58f520a38d9a06188b20f2912209882da491948a9ae915a84682f60c090a20c981710b6d3220b6999e1099896618a0ce68e42db69f82b71099861098ca1e061828e0a584263d48196245890a20587ae1ea87920ad82620bc81720c999020b64327969a5aa4ae42db483982268497e90add8be69f82b605c95620c082f27a6a3fa81842b73f587e299e4297061828e62f891624282b66ba957e312829610982da61842b762f891624282b6698953e312829610998320b6c9ba9ac9f8a1f787a606f8f7216542b7245890a10982da2878c4a0a598be245890a09887ae1ea87920bc81720ad92e61f7a5aa53c42f30c090aa20442db61589ba69fa0cea4f9f8a6608cbe68a97fe67aa1210a5c9b60a542b73678f7229990c62d1a59a4ab4297a288fd61f8428f242829e245828e061890a44882962458b423e38f5224291a621689ba833a93e66a82229198dce14b895e87e428f242828e0a7cea269b428f061891624291220a382976caa11a833a93e68e81e208882266678f4a6c086b6625895e3e886664cb428f0a39122469957655c885a9aca0ce96aa93e66a8a160889b123739b8a42498950a3d1a66b9418724581860a796a1061c28e24581862d081d6242829606596b21c2814283389ba5a982620bc96ad0a5c28e5b5828e5b385d20a3c18606589162d081d6242828e10f870a050a0ce58c89ba58282620bc962d061c91606196a2245829e061c2da56882da0a596c2061891624296b21c289ba050a0cea4f82b65a982625ab87860bcc52e2579eed0b6c29610f9ec2245890a58c94ba52d870a26e8142833a93e0ad87de582826258b87863dc895e1e98f050adcfd2318a5010a7c43e57f429793f828e17496d50a3c43e035426f0e68831081cfea08142673408ce221542639bd8be503ec9ce9a340f70e680f603e422f65b9386941420f2768a5d07ad23a3328cce44541e7171a0b1072d96e4ec41ab9939af905fc17e60b999505fc29e09e8292766417b0408c7d05ade921da9f21054c76a8a64137986822d043d0ee90340e321283922779119037c88205e40c708882bd023e8320af93964e881e24f59272331407b0a0829a766406b0a39e7500fd6ca5de400f0b49819002c00e00f80da002868e01a807aa0880de023888e41d82b619680c6308408f64980daa0897fe1a3808e75787165f7888e06d90760ad857101ec00e00f80de1a1888e5f7a5b6079835501ac00e00f868e01e97fe01a80e25f7407b038800e00f868e01e800a04394d6003803e03880da2b5810602c410f003803e038868e01e800a00f800e19c8c2239886860388466a058dfa29797dd038c00e00f80df0d18a21031cfbe3dd97de17584dd02dd7de6d387dd01bc686288406b1ff8b2100fc06e01a803e003a7e2a0e8ea63ab80b6) (ReplayFast.packedGroup 6 0x4c693164c2842a29f92aa519819a10180ae07882026b49b063b2965a30f877a0b380ee1494533463853114fd392109975114edb3e23c99f90b6c2da5ee4537a0ea91914cc8f267c452f120942114ad82a57d451f5d696e6a2e972110cc43214745239e397e910cc74a10c968d147c70a5b9450b5ee97c246697b5139ccba10844dfa4b97b9136d89e62899fe3b199d1134c1a66c88b110c7c01e00241cb0708f7a70a831e38f966607244cb00288ea25544c315e81d50f5c84e9f4841d085c37a26e841e085a94e36091823f4886e3bea5aa0f583d26d6a6b22ba87de708a65512ec37a26e841ea538d82460916696890fe96a83d60f49a4e0898bda9b2974e6758de238299062ba9e6250844b339f9421127e95205c424b132813508ec136107823a092413726c8135126d00a89b448b70b8171120c7ca59980a29b5445733890f68f643870c198fa20c42c330f845634183860b0445708992323fe444743c897a9544413007a18d103c8d600240ff26ca5ae03fa5b9102c00a23d895503dc25a03d43f71dc8b61052cc0e05243ef19d87650f9c01e50c43cf00794910eac01e37f439319d85c90dcc01e1f3435f00789290d4c01e24b434700789210cfcb96397433b25991ed0bbc0460bb433331d98dd0cac512597430f00793ad0a5c8f21e241fb515943507dd49e52f40631448061043e55a3c440f3288801f04380f204381f6043801e2458cf2619812a5ef401f043801e07de59207d401f04397be007986604ac42607d401f043801e6cf890a69d912624589565ef99a29679326529812a06490e66cd419325b912636a97ee3e695126c1410f00781fa06481fa0079aa620881fa007835207e801e6a9882207e801e6a9810e0d39675043c822007891624281fa33c99a66ce97c269e912264f96da2059a4247e98964ca9312468810d07ec29607e42f33de81c23128eb10a5d18e0a588228464297242918e69c89160078422447812a0bc882246382950bcc95633ca6c625ba59e4c994a62059a3a43c8daa5fb98ed0b6d19e618429797b96d1098da1a10b975908fd75a08bd142608420f30f8fed081cf7a3658e3e3128d9107fcb925fe41fb00797dd06ec1ba04941e716e81e5049cc4e04941f720896d5064c42e5f0418b15e8925061d84210b96e5050d82210996ad04ace6a007c01e044c9fa023401f04488220074113050801d03fcd5e3398a55007c01e6a740e3083820621b409353c8932536401f061801e023c42e282401f007881a00781860388435007c18609899165df891269483ca6a89122007997636d88b268681fa63198ba11e86fe223808e60696360249a8e03f8f7a0449a8a3f48c2e41c411342a86be257954655388b207d81120649a8278ca36e59641133698d1642a83ca448847a1c4870e25790ee36692ca4b393263b691c20a593fa4c485363219d664568b26a37837238d830e04a40ff6a89a8e42a888e3669546553955255288b26a181126a28b366a39a8261d8eca03f8c122b441130628c660f2912211e87121c3895e43b8d9a369996e08b8bfe2c781125198a462908b5e18d930ea378f4214c837204a40930de98c66a8977e36695525528c6a34b833a2e783be7619b861eb8d5e367a4ea10480926a1408f061801e6a88262645891269481fa22398ba6319976686895e5df83ca448955255288b20239842279a8ba1f7930e4c68dde4c98a7e13b885e797861e84e409328d809208ea6aa0629a8a6eb822d07ec18620d41cb5798601064cc423de866a3e69071023c1862238262645977e2449a520f29aa24488d9a554954a02381925479a8e62a9a826a28c666a181ca9c041931eaa3c104aceba6b0408f34b833a2fb8ae9007c186023801e03cc32a6a8408f023842e5ef91aa023c9e2061954a6a8808e0de94c691d9a8a58da44208f8d5e360833204a8b9e45f98ba6a09cf26a390e23b29e3242aa4d1023c18600789e21128222106841e3608d0a45f401f1848262061915e22c888e46a89564699b4e96d9a023f598426949a1a5df8dae0f1912243b89620db8d9a606825a0bc831e6a190465fc870e0b69a8a2c7801e1bc92de4b593ea0239e5e7f39262499926a33093264c4939e1fa8bce1308fb23c3885d023d54655381e207f81fa8c891c66a0819203c8a3e3478ac9007cfd60c79a860b69a8a2c7a5b6686977e3669a02694896244883c636b88b200786363198cc27269a8e17785e21eb808e965a6ea93a42db68082d90c7cc4a95e401f6a29a02694a5b6686977e0f190ee44888b20db89625fc870e1bf8d9a36b954a3f58b1e0079e5e7f3926a330939e2f087ae2fc813e4bc88b5007da8a2c7852a0e68d9a0db90ee0f18dae551954e184875a22c81e207f81fa8c8869e6a0813e12e8d1e2c68eca2a187ea6a38d4a4c3931a0ce9c0a4709382007807e2b1401f475801e4af9226136831e42a91590bcd7325df426309882f20cac42e5ef42f309881866a842db51c8d7a55b42973198d8e))) (q (q (ReplayFast.packedGroup 6 0x6c29af242b82fe26a81ba6b58eca0408bf607a40c703b806603280ae03d814244883ca1738a1e15d8d9a07280c65ab99ae54c953a69082fe8f291922ce82c206e9a2e0819a2668a8102078995a96b80fe0d6817a05c41e32fd8d2225b8faa2ef94a2333922e0e840c744883ca019a61a03b81e20d9821693da5ae088838e089952667e80fe708833a05c80c648b8d1a0c0a415089d90e595817256680fd085e526175838a1b099fa67b946e0b0931267794aa11141e30f296aa5b6838a1f992d294941cb1738a1e9868746693837a078985a9b1841e95b98f61c099cd050c0ee02b83d503dc142007882203d4143072814220782b603c41430f581ca078814208584265509815085d6aa5a58c925b641e344883ca1738a1e15d824a9b99a3a11ea6c5072e57246399fa61a842698180f2207a56d02bc0ee032806602b98ae63a88d6072831e26e98ae159989a639950253f98a620ca5e212741cb411881e14840af02b801e99980ae20880ca60e80ae208801e03b80ca03dc00a2358d7502bc56603280f60c1806668f80ae61981ca20c40af03b9a7667d9a3e1c0857636b836e10996d602b9b366b490ee659948e3478d424c693ce2a19b06002950e28799a2948a68263d40f71598306032806603d89ba20c80ae0de841e089886e07299ae68e9532689a9523b281726d790e296841cb019a4e226e80ee12e82165489516182953d03dc30603b80ca0728efa20c85e20c189b603d917e67c9a7261890e244341cb0c180ee0328576019883207880ae66b9a3a68990ae3478eca00285e228781ca45f918268a90e23e68fd24459a2e9639465078c30603b80ca15d806620c80ae0028a1e948917e46082960f2912208e81e24488f9a469829e0728fd2176838a60599ca6768bca677429f30999ed0a5da5e66c983265a9a723b290ae25d84be85d8a92149423b67c838a66741e325889f5032c42208e801e999842208e881603b904600780ca5ef800a45397ba137916e5b9975a5c8851e4c6930a29f9466797965a07882025e38a6e5e9423b108838610880ee2079702019823a693a94e26e8d5e35f83d2616979a174423b03b881e17240cb03b9769019c0ca0198529032c06608d80ca01980ee15e97021f4900663a90465a794fe54098ae0de8822235989a23798e6978817234b800a3e780f69699356287988a70b8456986a6821f7895e08e8482387a22278b8fae83442375a7881e62940cb5d380670328066207830a0d340f35c696d9019c0ca01980ee03c8236007882206683d600288d6187423720c85761738a1e0f5824a6cf958a5649a3e67d9b3644987e697899660d6817208d9865092c3d6092a6e667c9a3a561957e6cea3b243c87e64ca910e0d692fe61884160a5829e04d424b476a56e463959667ea606978986a05c837a08dc24a91040f301989b603c806626d80ca03b83063be85e2035a68254391823f9823669d9b2e67d9b366c1a5e21b88ec21c08c0a05ca22a889891a317423726d830645f90f643891823f9950e21b80ee9a08efa20c80f69b99a7267c957e6ca9b024438a5e1b88c0a618a226692a61a04da5d608d86821289dd6251860103dc9b60c1917e342950e21b8efa469884269b9572309a5e204da5a612240cb10897ba53694de57097be01989b613783562978efa3f580ca43d8de23dd830641c906a05c801e2088e4e0d890aa002968e42e80f64549e710a7cd5e12240670198816207829e159834f066861e0d3843e5c643d795c9a710a7c06608bc8161598421019c0ee0a7855628785fa0078832019996a546a6c6545995a667994a97883061f79af605ca522460917e6028d2e3f48d0a986a5a60f5845639f852d019c0661398199019c83217e8306948918245f8fd23388d0a21b806654c87de08ba61aa4fa5a60f5a4a612084b22a2406743d8d0a9a084be18186be14ca13210a895e9b9983266c83d6019857242ba149019c0662a49421181d6322d698f517ed5c25d6972217e86be12f8531155c0ee1558a220028576208843226e819a181861f10f96d5181c8d617cda7a4639a71176daf660244e71af84e6175c4be14c897a47e45575ef95c25d6972217e97ba12f86be14c800a17c882246385d65f0453384e944e15597fe86aa2561949fa10a7c0ee176801e287853239a8dce178829e0c184be948a13917ed75a5c8895e5da45db03b85d917cd7be5da88ca5d045db1768e6a1758a210a7c5e23738572257829d178e92268e45db002882239a8a2226e857617245d726e8431174d75a5c8976a6239741173c57600245cb5b997be5d6976a5d0a6065ee457715d9a7623199f515dc8f223599b115cda76668895e68f453314c960a1b8999915ac68e717455b4199421153d5de915453f379874d14ed09675a45331af86c259a452725d99b9139e56e68e40ef97088fe32e80ee09184e5110c53e11040ef32e890e208881e1088f9e002a6c614e853268f99f661984be6cd8e6a0f18982a2e836e) (ReplayFast.packedGroup 6 0x556a6c50c8c4ea4bb899a1a8430300c81ea08180de00ba2ae0c08c4a9ee82ca046812290183221a3895241d432301989561658f7200b832237da5fe11d8a1e57682169b1432300c806625585963dc987aa2ba35a31ca80a2db8a1e22b908e0c8810d0c0c206019895603785968ab83ce034810e0c0a6ae0c8c3ae0ee8cb203d43030af82d2a058301081c0de07a9b5a0e6806625594b2129809a9b087c212a942a1ef830e1e89206008802600a8dde3798a1ea05a6a61d381fa0959bf2184a5fe49792f60e283ca0fd9699037c1ea01980de08182af5f98f2d081c0de07a8206288421b1dfa0ad081c06626689a230d821a53b81629cd820675c421b019895616f92169b1a5fe05b86aa11d82ca4179811037c1ea220887221f886600b80660379a0215785620a882ae1e8821a0b38c4a59883220d6942241886a50d6c3920cccad641a43230c080d213d421b00c82b29f1821a1a0907658590723928f922248c765f642af00c802e01989568ab82d20afa7c608686820c0906a0ab942a9d483a62cca5fe11d80f69bf43039b085590abc06641a942a9d4830297f42a300c83ae0a840df07a8872219883e0e68066255825a30d8f2e0ab80de57c82ca418905e0c8971211e806661fa0b27db87d610086560d64323019895690f83227b385c6851432316b851a8644303019895611da2fe9bf87725c440df01982ae8ab8f2e21f895671e8322485802605b82ca0af8c3e31290660eb83ba68da4daa028cb205c8da2037830211143230198f2e255906a6fba5fe9b1856e11d816e59042af0948162646a736081d35e99a41eb019835e01981ea7f5809907ac0662558a22002848226d89ba0819cd6957848a0ab833203484ee07d81ea67d88ea0c8433300c8db600b8c4a94381b23d98f720b3830657783ba641917a3f283310abc2ae5ff856a5088e4a9008395122c03200ba3222cd815a79982563f78845120c00a97f88c20f541eb23d81e9081c066081895511ee06a7a785ba81f446b1328421119da826a28c026a644573069635107c41e6ea40f700780f5113ccee33e8891111dcee4da9c0d107c58670f44136ee9c3616a9ca1103e61a10c43cb4d09ee50a1c03200b89a2743854d018dbf2161a2528519e2689d863e0a180610e2e1ba880a1fa84b9e12883838a7be40632af8061075c09228783ca075801e01992060f4ce6a915a4a60e143cb07583a301987bd0e2c2922af8626018436799c8c890d8e0fe45585aa89441d7075807700780750d6c9fa261935249d844d075c01e39a83860249b5a5d38e6a98e8d0a13789a2019895611d833a22c8f4683fa0c21b59ae66ca985e06593061009ebe05c9f7e8e9a74e019895607588ba7af434f0d385c68a185aa0d3435770d9c621629c3d0d3df5e16b9f1d0cec0663e341170459afe0ce8bfe6b9433b59a8117045833a30296490cec1166b6431f84585ba7b241cf6fc9ef1043c10e95fa0c900bc02e073430b17f956500bc02e5484093019835d00bc02e019830a024899a0d740930c2809253f87e2119846a1a58066255846211b84760ce9a92508a88a0c7a0890cec46a118846611b96865b187d681aa0661619e9d0c7c46a118846648287d681fa6ee81a430b019895611a8462119830a53f847608595150c2ca1e00b43031aaa6c5024d53200b881e019835e371809100bc46a1188066255a55e1678dee3828f922e59522384a6862f8a866064802d0b0cd5a98d421f10b99bd03aca9a08780e9026e6c2129809a15441d313a96ba32680da598859e2e282cd015c12e48184da3bda739013d9be010c42e5d04033564886e00c8a323818e0e0158e1628b804e37a804256191a66d395764768066a1da50262481d23e49c7a60182c10bcccea82287726fe42c3019895600c8dea1548b8e16542b782aa0ca1dc9fe10a7c5e65cf424305e82bd039c0e609042973718751094c5de944424b092a26689d901289e424b0929036407a281092c49a89a423b106843108ac5827a18c827bc422716c859a8028c8286b42171aaa0b2821863e81a420716f94ce16741eb23b88d25cd41e352c88d9072cd9e8cb41bb60e97bd064cd9e9f7417b08a99e1050c3c6a01412b094850a10a897d040c42a5ed40f790e99f23229b15031c0c65ef40f33b8986903bd9ae605897665240cb0c18ef9031d37a61940af44da406229407735b99f5019c0ae3e780ae03b80ca01980c669d9b3e01d80f2208881610496d668f9b3666890f2466993a6cb931252a819103cc0ee69d9b3e4499592562857617399f6287a3ca03c9a3e6e7a4624929b3639a99a26c182f243981ba25b9aee2ef9ad103cd1260f296560e296d669399a101dc0ee6cf986604a9a7615d99f601d9a3e2079835031c0ae03b80ca031801e10385f1031c06603b80ca02b80f636681420f29122031881e6e7a46249280f239a87769b182f205e99f26ce957e6c09aea0bf89aa06e9ace04081e105ed24a0bc9b9e1dda4624638d2667e9596)) (q (ReplayFast.packedGroup 6 0x696da019840a007835e0148dc620c40575e48a69006c056006974d015c03201680762078c4a006882200b805634b99c69ac904626887de3dc8a0e41e405701b8032006805a6398172208802e01d8c4a0e6806608d989a43b80566d78a1e3ada89e1f740770068f9d016c822016801a0e680662559e6605c98e65c0823663498ea632989a97881964ef8f9e62b8b16636405b00c806601b9e6634b801a208881e00b805a01da4da02693daa54a6864118cb29f783ae0cb9d6a3568d5e22b829e0af816e05e9215026c8220198a1e015407700c8d2e208802e207801a00a81220cd8aea929904698e8f9d016c03234b806620893e600b895601d859e16f81624f196624f781da0048b322ba809e998805a32c9d0e1fd81d2772407700c8066208802e01b9e66006839a287835ea54823663498ca5fa836e0f18f9e9429c7a6228f9a3f4897629698d901bc01a5c0405b006881e4114057132840a67d404700c80ad006c01a0118e69006c03201588220198046380a6869b0801a0758a1e22c802e0c1918245f8f1633895de072817201d84de019895611d93060d99b2a1b5a0c9015c8220118e6a0c1806625580460068822207805a015807611d8e6a16581d6287806e460917e02090f650883ae8bfa67e05c831213740570118822006805a01981d62879e0a1ef92063c9a4a6015405b00c805a04b8886046804600681d606c81be1e88066208881e287802e255835e01da40611d82a221c83220858696373405b00c882200b801a287804607581be1e88066207806e250805a2e18b6a0d7809a21f88823078cfe361983e0ef409b0198046208801a20781d6287806e1e89422030a7f206f894201682b22e18b6a0d780762df818222c832200e83d239a82f6a3ba6be44d819236190a20f0806625584761e393024be85e2137925651a83fa3669b365969ad1016c032011801a0758066208881e287806e1e8942206c81be00b89560b380da9f1a8161a3805a3778df60569c1e435994e6fe406f00c802e50a8ef634c812e3118fde0b4884602f97da2b58c760dd96169538eea39482660b0805745f8e69006c046019801a3bd812e01580be0718f5d015c0660158822006942a25585be0118f3e0748a21006c056208806600682ae7f5401b00c8056208802e011806625580ee058806e1ca810604b990631d801a05784da11d809a9c9a071057c21a83b815e890410703b806e019895604181ea086c21a16985c289d421b84285b682f41eb01980ee0159422207a7c60b380c20418162208804601989560268d3231194ae2c4409b13688ea02640ef01588220118066255a73203b94229f182bd03bc12e0eb84da11d809a23a8ecd026cebe5f18ec65e5406f00c8056208802e2078046019a3fa058806e0468122641a40631d82a2225809aa0282ed026c81e011806627a894d01bc066508a7c60b38b8a1179679015c8220118066026830a3e38822019809a255a55e0c294fa01581ea2078b8a03b806e0b341eb00c882200b881e0118066046801a2538c765f6845d055c58277640570198956208809a011a55e0c280be9ce81f6143805502fe42a3d78ef62a38b962e298c1015c822019809a25581f68d9830a957881e011839a9ce9422141a72604b83ae015888682188ea0cf9fe20869f6e82d876201f8e5a02f8156289a0aa9d7908e0b590d631e8319074c06654b415b1b5824903be83a07440df0d3a6fd011c81e2088032019895600b81ea6d680de0568db6268a50a98e91368d18fd228883020e5835a0e4811a9018f326e880469f6838a33b806625582ee03b92090e4c03207a9b5a056a50a98e89a28d18fd20e58066288830243d8ce200b87de64080de0e489550e5cd0a00a8122655a74e687a4a50d6c03201981ea6d6815a94289a28d18fd2288830298e90f6338802e1f7990203789560d68393508a4a6392906275a859666190160768a0e4e9435b00c806625589a26d6a50a8d18fd2288830211d821698e90f633b913636d802e046a4063cc9ba2011a7da0d6838b07b85950d6c3ae04b802e01989564f782ee0e2a67e33aa75205c9bfa0c499465ca430312999560c3415b0568207019846a97f415b08180de07a80662558302287835a79993de0e483f65bd874e111a08a0e5815a0048cea9d49bfa1dca5fd0e5c20607a8302287806625580de0d683920e54447034a8ad0fdc066799895650888860e5c6960e5439301996624bb84f62b5832203482b241b435b312835a0b383921a380da2b590750e4cc4a0d682ce0c081be0818a1e037802e01989560e5869a05e856a70790d20e4439797fa6c611d82150d6c30207a8206037802e046812e22183220e2839628783590e5c0662559b763a48ef246d8e4e064839303d9bf90e2c03206c990631d81be046a4063128066a0282a241e887a0bb435b04b8c4a41d835aa2b90710d6c03231281ea037811a0c0812e221832241d869600b81b2641837631d8dde9008e9a0ee8d0e) (ReplayFast.packedGroup 6 0x2ec92c245783150a9c6226c3428308884860a0a18684a905e865862209d4283088848609ac26a09dc00e0199b0d09ac61618ba206417a211048c122019801e0d18dc620a41230da90da088801e0198122924a6864348742421843634b981a30f974679a425f0a0826a769417b09d825d01ade7e0a98069048c0660d1806610d836a43682220d6801e01982f61ce981a0e0831a00b82d20b2a2ae046812205ea4929a190d22a7908634b9de63538d0d0dac2220bb801e00b80665f781d204f89c620a42b70ad82970a5a01e1dba02d0a5c76a5c5419f007a86a98682961d3416b370a76d052d0869a1400f088800e3f5812d003c00e019814a054c8620d1414b019800e0529096426918a5f7414b00382220078066a1a838620a41170e686a1038c07622b400f003801e00b822241782ee0c880660d1814a04b400f0388066045836a045835a019800d038c0e20d78092054845682e41530d780e208880660d1883e18484860d681527ada0967fb814e06793f1054c0e2024883e0bb832218484860d6801e00b806605a83be1daa1ce4fc92b66b7857605443bf20f82ee0c880e21848486007802e22c806680493f24ad9ade0ef8577416846705297dd115e2261daa025054c09222c99e605483bd0dac3ae10d436309098190bdc06606c42eb87f8ca28854223019888d06cc01e20a413f0198345045c13e019811504fc13e019a41e0d1413f0198222112411787d8345038c11204f806606c952a01980e204f81160c88bf205641b301980e204f81160c69a85045c1b2045845506cd6363058101045c1026a18c2a045413f038801e00b806604f81126a1831a0bd83620d1814a0ba413f0448bf20d6806606c9c8e04f41b30388bf201981b20408bfa72b9a8906cc0e22fc80660c8815b007802e41d815a5f7912e0da414b02ba4b1038c0e204bc0665f741176a28c0a58d40e33f58fea3c58bf2007806603882f615d814a045812e20e40e30198fea3f5801e00b846606c86920388bf20d6810234e8c0a07c82c604b8825119c11211945770bd968a05245730b495ed15bc35a0b14563007a43610d44e38209fda1dca06d0e6c7fe1a7409300780920134387007802e12184e20654093007856e15883865aa9b5a02443870e6801e97f801e0e1456f00783fe5d08632007801a3b5456b3dc8a0e92845630079815156ce223a185123b4425f45a9e7e0979f11155da5210b9769154c5525ef977e22f9769154c42e69488d66a8454f4bda2861689f1d152c8ce69d41a315e81a1150c57a47f453315e93d9111c57a11141e315e81e1019c06625540d315e80d107fc57a07f440b15e840914be70625541ab06a895514ac57a4f1452715e85410fbc57a0fb452315e8cd1147c57a183450ba0f895508dc23625544eb15ea3a5139c57a48144db15e93dd012c57a01244cb15e96610c3c57a0c343e315e83e112fc57a4d144bb15e9a9112dc57a48d44b315e8f3912bc57a4ac44ab15ea3e5129c57a75e44a315ea789127c57a33c41970658955126c57a1ef448b15e9429120c57a1f0447b15ea8890f3c57a0f3446b15ea3e9117c57a52c43fb15ea9090fdc57aa3643d315e84b50f0c57a73540ef03b89550efddea255439715e95f10e4c57a92d438f15ea6c10e2c57a4c7401315e80110ddc57a1c6436715e9e090d8cf6e255435f17b89550d6c5f6255435317a89550d3c57a12a433f15e84ad0ccc57a12943233da89550c6cf7a255430b15e8f8d0c0c57a3e441db15e81d90bdcf7e25542ef3dd89550b5c57a3e142c315e83510afc54a25541af06b8955070c1c225541a3334983e4888d9e8c741035ed9b2e06881020af8491015c05201542bf019840a39a950a0d741036cb81a2019801a040985e6d6835e10241030409669079d15607983610abe272809878282e42a31ec87b632c428f189a7b508acab65d0422751e82266f7867e161a00e320a1dd089c22608a9bf5091d0ea006852108cd2ee0cc422f10882fe5d5420b0199c7a9428fc215b41eb006801e20c8386049cdc6016c24608b405739a98626cd8c4a0068066255840a007835e00b8dc60f6899e4eea5fa90ca62e01580c20e381ea0828172049a7ba99aa54a481a36a5a1805a67ea62a66b405b23d8d9a0c490b6960810e1bf90c242288ad014c052463805900cc03208c413700c813509bc03215340ff00c80fd099c0320a341ab00c81a9077c032077424b00c88e508dc03269a421b00c8a55084c03227241eb00c97d9074c032a1b41c700c86ad06fc0321f741b300c8a5d065c03271d418300c9d8105ec032084415f00ca38d047c032047415b00ca891041c0322cd40ef00c9c21030c0328f240bf00ca35502bc032577409b00c933d01dc0328d6406f00c8e19016c01a5b597be016801e019895600288ce69da5b236f405b01687d2014801a463826e5b5405700c899e4eea3ca3398055016c052463801a01989565ef96d667d9a3e23a800a0d78dc636f40536cf97c2)))) (q (q (ReplayFast.packedGroup 6 0x12e852a006825a012812613289fa28894d6574813a913800a011805e01b85a67da8bba828847a541a73a49081f501bd5d27e4a0862eea0a211e9506060a73a07da56a14198e5017c06600295d227e858e1609f6e2eea0c611e9506060a73a05f91124539b35011db0610297a5010c06604984ca13094d60ce80d214c804239683023c78f1a3c5a686205879e13d806e9998046017917a41181da3388d025089a060278b0a111406f01985320108e5a0c08f1e9a187ba05140430ce806603484c2006812613684ca010887602580121e6881613a829e13d805e01b407b10888ce0f5406f53580660b39a063e7405f535806699980464119a0666140472688899010c33a019853203484c240194d6096804a04984da1328042042881613d806e07d81462689c7a01181be002847a417805e387807a9ce95d22b08329051c06613094d6049801a093975501bc06603484ca20584f61308532535804a6468f1e051806e392821d042c01a20c856608140430108816042404301087521d7407b01e85a6055417f832a10e820817e7e0425f84182ae15fa209093c26a097824e0e781570559ddd09ac26a09d839e58a4277594857e781426b7fa839e778425f169858e997424f7f885827f7412700084c200683e609384ce049424f0078002130801a20c422f80b857e80640cf0338431088ce5a9a1a4ba2248531087d42209141cf03190ae0b641b700680cd065c01e03d90d20434033986803202f415f43a9e0e611404f77da19e057403f308806627e803e8aa84a2089402b0cc834e00a853d010c04e010a6f25d0404f0138066010825a0249742863994a92286b26d6837a66c84be9be88ce869404301081960879739065d61e0068092288883226585ce5d0417f1438439046c2c200040eb04680e905ec596362416b12a8001056c3ce000415311a8001053c7fa14e414b11b908e01b41471278065048cd5a22a407b5949ddd01ac06a151807a0979dbd01ac17a01a410b1d5837101ec07a45a8545036d41a4a993ee4a891f63a180ba38a8abe4728ed21b68109033c05284640b308b809101ed16a01e407305f8199018c58a0c781ce7bb9ef60a39da100ec06286e401706884c1003c8820fd40073719e0e20b4003007806608880020bb802e02d4003019815200e800600384860d78066000801636e8db63598d6a9f088ae1929c4d000c07200e8006048822240184860d7835a007802e31c80028bc9b566e981960a28ea63a79c660fc8459005c03a019801e04882220bb801600b97de06f92f21ff819602c882d005c06600582220bb801e92e814a019849502cc3a60ed86e5005d7de00e822204882ee0c8800e007802e02b81be00581d101cc0060d7803a048800e0199c3e70e801e056403b00e8006048822240184860d7835a019834620f807282fa07a7aea09a18582924fca3764b586ee50883ae158407308880660d182ee0c8801e00b905a5f780aea29403b3ad81220d7806601c83ae00e40730bd813e019948100ed42202c4037093817d001c222019834600182ee0c8801e00b97de02b81d2a29401736d801e4348c9692490da03683aa13e83a68e8400705a801e04890da0018eb600384860d7806609d851a019811e00585363598d6a1ff88ae1929ce9001c12200384860078066001803600e807243680ce047801501cc09200780721db9d16744815901cc01e762a27e76385160059e6e0ec9b8100ec00600d82220038486024803a01c876e885a27e051a302417a30a1889889051c00600d835a00e809201c876e7d6a27e121a21608882ee401801e00b80660a6845a06da30901cc03a001803608882ee121835a007802e019a2a27c9a22a8748e4201c814e8c5927a8dd81468a781b707497dd00ec00600d803a048411f32590d1036c02e1ff81bd033cdba36d8d6635aa7c222b864a758403b436800e0078066033803a92484f1033cce233e801500ec2220bb801e43380ce03682220c6a412003806637d908a13b87fe00e9f8e557403b088831a00384860d6856e00e9f9a05f857100ecb0e8999f16897963a7884037088801e00b8e9e0659066048831a003806613b84f2008803600e81b6904802e9d4811e20e41b71cf8345056c0160ed9b81001c26a00182224168bf20488322019815a00797dea2b882a20e81b63a683b6521416b01980b1001c26a04882220c6835a0248066001a22a7c5876e89fa412140a25d001c26a04882220c690060d7835a024806605aa1567b5876e866a412860800609dd4220eb9b8105ac26a04882220bb831a401848602484fe09d829a001828218586ee4b792d66b7a37605a4283874876e0ba40070a680723918b4e1239e5a4a2842e8c3800509dc4860d69ef6185827509ac222121835a0a982827c5826a7b542a7088800e1218066419905a0b4831684982a6862431701984fe02c42d384fa1b289b86466c34283088900600384860198282899a14286d905e053a27a1918e8e3c38d36) (ReplayFast.packedGroup 6 0x58825201381ea04c84c26718431004c87e21980120e5a34610881ea010c19a10a843e5d7a4425d5401301c88660248012037a62e010401301c886621c809205880120ad811641085ae98b806e09e80d606d801a0828491004c162038888221f801e025801260f8522006847e0d28d9e329813a0b3995263c8cd9038c0e201c8866024a62e04880420374123219887e22080720498f2a007802e058801260f8522006812239a8db609b81fe39c41278d1906a39a40e301c886621c89fa02482b604585ba41085ae98b806e012827a452a10e7b19242058a08203583768d181b501cc11e019886600784e61228126038839604f801a929837e9158071038c066007906a03881d603da7560f4413f219887e047841a019830e10c41270e8811d035c0d60828199048c11e019887e219906a0e581ea08e411f06c84ce5f740b7007802e02d888d042ce5a3c782d503ccf7206f40db01988f62349769032c39202f40bb247819248840af21c84a502ac2b602a84e2143810902ac29614684fe04740a302a80ad01fc5aa15f9e8501bdf627dc87727e040630c4902100ec7d2007845e13987ee032803a018807e1689bf20c7a1b6780851201b407f7b381fa7c59f0e769806f02e806e911406316e806100ec01e117803a028945603c9efa7d59f5276d9eda186807e03640d34cd809204880d202896bd048d33604985a21628121049d2f61dc83c900ec03a7c641237c09f1e1dc9e89047e00285587728664117045811e8a9876a818411f1e0876e80e41178449ff61dca0d9042e10e7fc877283540ff0239a8d03ec1125ad40f36f89f4a1629eed01ac2c601a81f1013c06600b9b5a97e93ba01380fe21d8ce629a84c103bc01a0d240eb0068875039cd9e07840e371e947611440d38a1a02a1dca22d032c7f200a40a3024858616e80a102bc7829e740ab16a857e1e09e85028e21a028849a80540a31d6845e880877287584e6784848a00aa20e1f487f2389a12e4d88e86144a39a135407701d9b821ee807602890d20998a1e327811e108975610f8426066821a5d740a301d87ba4348c9e31a8dca743816a02880ae01981d61208f262eb817a3588e6a12c950a02a40af01d9b81028c7ba01d809600b80a20b0813602ac04a84691a612440a31ee807621d82de026806609c40771ee90d23278c6a9248dca743811e00b83ae0e9832e0cd809a071807605a80aa02882c260681c206b80ee06a9d1e02b8c5236c80ea03e84c6039910902bc7ba00b81a650440ab0d881d6006903a1348b2901dc7ba434809a0cd807672180aa0b0800214b40ab1ee90d20cb80760cd802e0eb824202683a6071826603180a70b6842246380f101dc7ba434809a0cda49201d80a30198a1e006881e14885260e4855e13d869501dc7ba434809a0cd802e0cb83a6071a4920b080020af80a63f58076028907a442880660689be0ac8509028c7ba434833602a806628780a200683921a840ab58f97dd01dcfc63f380961ee802e4188e4e434814a01d80aa21d83a608481aa60640ab0b8832ea3088ad029c7ba02980aa0ac907102ad92e41a913e1ee802e3938465029c11620a40a30288fce01987ba00b809604d8a1e047809a029801a20785260e482321a540a7025802e0d2838a21d8432a2f856a0b980e1028cfc63f387ba00b80023969496052908a02882c20258a1e02688ae35aa8be0068015028c7ba00b8e5a525908a3f38fc60528152417811a287809a22b8d5e35f83de9098ba1027e34645f8f1602b409b0f9813d01ecd563568aee0268f3602b917901bd2a64fb92964d98abe6478f4e156405f00f84c205e405b104841e164857e6ef404701988ba5e7818e5704043028801a073403f00f804601983e6219a6160078042783924a20c404300f804601980923c783023968e620c2804201680c609182da11d90ae7b1a0ca0a488ba570405b01983e6219801a06e805a1108421016c20a8d1816e07b404700f8f1e01983023968e620108a225758046002914e012c0c600681b9011c06626789b20f0403f01780420198046398806e0e38542208804a0c9803d012c066034805e011804a0e38816398806e00884f620885420d984620168042111803e00282a20778079011c05e011404b0178042308806614c805e0108e6201b809e01287b6433409f01987960e3404b048804901bc33e019405f019801e0e38066010815a043809201685320f99c7a017801a027405f10880660f98a1e007975610980f65d7819e98683da4ee88ae3398d5a029405b3c5806e05480920108066016801a017810e0f9809f6d681cd016cf1601b809200780420ce8066287805e03483e6027905e3c582ca1a3805a083950a90c9001016c0660918476085920e032805a20c40a384690ae06e409f10c950a066975610f8421017c05e019406f0108f160198c22017ce620c0404b308806697a80aa028822605c40473088043019830a019853203490060108086076816613082ba)) (q (ReplayFast.packedGroup 6 0xe802600890ee0db897623d823600a820205092664c480361fa4003000800900fc01a00284ce000402b00a842e5e94003000855100ec002098403700098c500cc0026c3402f000954900ac0026a240270008185008c0026a8401b00097dd003c1120034017005801a002401f0008a09006c00220f8551005c0025428555004c002606400f0009a9d001c88e000c006005800e01980120008049005c99e00340132688005000c4220008409003c002288400b0008009001c00200280da5ef854a01940030008e6a0018012019801e0e38016007800600480661208002075800e00a809a98e8ce203980f5000c0060068002007838d006c01a0278025006c01a01981860449a9e28283c60078006008a8f241a8f9a41e8bf211c802e02488b202697de0be84ce3f484260988d3a03e836e25d82024c184068989a8e49a9a82092939e2f19a85008c026026950a008907a0068066009809a13382fa023906a3f4a596001835200c8c4e3129a86020807100cc03658d4027006812d008c01e00e90d200680665f78006395801a0d48066003801e00b830606f8aeea3a8ef20088026041803201e809a3f59062274825601a403b001801a019847202488b200e8a0a03f930601c403b007800600ea756a3a403b0018e560068066003801e00b809a5f780b621881d241ca8a601e99224964033001801e34aa69d00ad2f615385864a4401b006849a001401b0078006122848200380164cd80d200e8029005c7a2001c016003809202a80660018cea05e803e0bf831205c801a00c84c1006c0aa024800e00580660018cea00f82fe018801a5d5403f0188421001c0aa28780621088006018956a02a803e010817200ccd9e02a80660058032018801e5d5809a0068a124f28d2e3e7913a147804d010c0aa00f8066005806200380920078c7a0c480425d590d201b4043484807e9e74017005800200c8062007805200f805e010809660f8b96016813224780ba20783b601d80463e785365854043005805200f803201880429ee8e69010c042018805604a405f005805200f80420008062017805604a805b01480420068059017c2e23608d6a00780ea0684057014801600f804200c80629ee80a601240530468015010c0520058007000800600f806202683fe0f684220158041001c01e0018189014c0160008a1e0b04017003801e00b80aa0198a1e05e809600580c2032401702a806206d80aa019800e014817a287806200780163608041014d84e0d585ae15f9ccd00cc0aa007802e00c808a0148a1e03083ae016c062033405300c808a0eb801e0148a1e1038341014c0320eb844900cc0625f7800e019803200f8cea017806202c40330198062003805a33a80b2007802e287800e016817a00c8066482805201880920068f9e06690d25d784761b4a66e10088867db405b28780660148062003801e436a6869a290d2421908a99b808601680a200683ba671865d028c00e02699c2033408700780524348d9e287806200b80322e5a90e033405302a8066014806203d808602c83ba4b9805d021c066003809233a803e3679d1a0289211014c062003809200780aa019810e6fe805200f8b9a2e29d1a097808602b819a00681720c4822902bc2aa09f9fa9021c4ba0194033021813602f803205d40ab01897dd01cc06601c409f5428099018c062019809a13381b1020c1860988d3a6a090ee25d8aa501cc1126a740630b08a1e01c800e007802e0248306026917e33890f6020803e03c809e9a184de072806203d8051020ca1e007830645f8ce2026807236d800e024817a07a84b61479ba243482f101cc00e00783060b08a1e45f809a33890f60538f3235783de01c801a2ea88769a1817901cc2c2287809a003801e0c1917e0538f323578ce236d802e005817a027a32e065405f00382c2006805d01bc2c2006800e024801e2e584b62e6a7de05c80f69af8312014c22e7fe404700790da088400f0038066004c11e026400f0b08012985803e01181628fe991a53b8b762e68b9602b800e1138c1e45f805201b807632a406f004803e011a616058800e8fe80ae53b844e45fa7b2014c03e2dd8b9a3078b96007a5424ab805201b8f9d014c0ee1484047004803e985801e00b8a1e01180520d2a44200682da031804246980f20404053004805236e8db6287a616033801a0104053004803e3678c6a0118a1e01ca6163c78b6e0f880769f792ae3388ce645f805101cc882026405310580cd011c09a01180520fe8245014c09a28798e6014815d011c09a004801e0e38a1e00f802e0118f7206f804f0248476108804e7f883ea7a9404f1aa86d29b1804e066406f28780920ad86aa010a6c6013e43206d404721c801e0e38f1e02484ae04280aa020a34639a401302681ea00484820138866079801e434888221f8872024804246084ce0fe83ee0a1804a0b68e664698246040823e11d820a5c4903a1f580467a740430108421013c0120079d0e4348866) (ReplayFast.packedGroup 1 0x20058019000c012001801a002800e007842e00f80160009a0200c802e))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H3_R1_H1_R1_H3_R1.H1 := by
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
  have Z87:=zl 1 1 [3,5,9,17,33] (by decide)
  have Z88:=m.sepC 2 (by decide)
  have Z139:=zl 2 1 [3,6,10,18,34] (by decide)
  have Z141:=m.sepC 3 (by decide)
  have Z157:=zu 3 0 [1,19,35] (by decide)
  have Z158:=zu 3 0 [7,11,19] (by decide)
  have Z159:=zu 3 0 [7,11,35] (by decide)
  have Z160:=zu 3 0 [7,19,35] (by decide)
  have Z161:=zu 3 0 [11,19,35] (by decide)
  have Z162:=zl 3 0 [2,1,7,11,19] (by decide)
  have Z164:=zl 3 0 [2,1,7,19,35] (by decide)
  have Z165:=zl 3 0 [2,1,11,19,35] (by decide)
  have Z166:=zl 3 0 [2,7,11,19,35] (by decide)
  have Z167:=zl 3 0 [1,7,11,19,35] (by decide)
  have Z172:=zu 3 1 [2,7,11] (by decide)
  have Z176:=zu 3 1 [2,11,35] (by decide)
  have Z178:=zu 3 1 [1,7,11] (by decide)
  have Z180:=zu 3 1 [1,7,35] (by decide)
  have Z182:=zu 3 1 [1,11,35] (by decide)
  have Z185:=zu 3 1 [7,11,35] (by decide)
  have Z188:=zl 3 1 [2,1,7,11,19] (by decide)
  have Z190:=zl 3 1 [2,1,7,19,35] (by decide)
  have Z191:=zl 3 1 [2,1,11,19,35] (by decide)
  have Z192:=zl 3 1 [2,7,11,19,35] (by decide)
  have Z193:=zl 3 1 [1,7,11,19,35] (by decide)
  have Z194:=m.sepC 4 (by decide)
  have Z244:=zl 4 1 [5,6,12,20,36] (by decide)
  have Z247:=m.sepC 5 (by decide)
  have Z261:=zu 5 0 [7,13,21] (by decide)
  have Z262:=zu 5 0 [7,13,37] (by decide)
  have Z263:=zu 5 0 [7,21,37] (by decide)
  have Z265:=zu 5 0 [1,13,37] (by decide)
  have Z267:=zu 5 0 [13,21,37] (by decide)
  have Z268:=zl 5 0 [4,7,1,13,21] (by decide)
  have Z270:=zl 5 0 [4,7,1,21,37] (by decide)
  have Z271:=zl 5 0 [4,7,13,21,37] (by decide)
  have Z272:=zl 5 0 [4,1,13,21,37] (by decide)
  have Z273:=zl 5 0 [7,1,13,21,37] (by decide)
  have Z276:=zu 5 1 [4,7,21] (by decide)
  have Z277:=zu 5 1 [4,7,37] (by decide)
  have Z283:=zu 5 1 [4,21,37] (by decide)
  have Z285:=zu 5 1 [7,1,21] (by decide)
  have Z286:=zu 5 1 [7,1,37] (by decide)
  have Z289:=zu 5 1 [7,21,37] (by decide)
  have Z292:=zu 5 1 [1,21,37] (by decide)
  have Z294:=zl 5 1 [4,7,1,13,21] (by decide)
  have Z295:=zl 5 1 [4,7,1,13,37] (by decide)
  have Z296:=zl 5 1 [4,7,1,21,37] (by decide)
  have Z297:=zl 5 1 [4,7,13,21,37] (by decide)
  have Z298:=zl 5 1 [4,1,13,21,37] (by decide)
  have Z299:=zl 5 1 [7,1,13,21,37] (by decide)
  have Z300:=m.sepC 6 (by decide)
  have Z304:=zu 6 0 [7,4,38] (by decide)
  have Z307:=zu 6 0 [7,2,38] (by decide)
  have Z308:=zu 6 0 [7,14,22] (by decide)
  have Z309:=zu 6 0 [7,14,38] (by decide)
  have Z310:=zu 6 0 [7,22,38] (by decide)
  have Z315:=zu 6 0 [4,14,38] (by decide)
  have Z318:=zu 6 0 [2,14,38] (by decide)
  have Z320:=zu 6 0 [14,22,38] (by decide)
  have Z321:=zl 6 0 [7,4,2,14,22] (by decide)
  have Z328:=zu 6 1 [7,4,14] (by decide)
  have Z329:=zu 6 1 [7,4,22] (by decide)
  have Z330:=zu 6 1 [7,4,38] (by decide)
  have Z331:=zu 6 1 [7,2,14] (by decide)
  have Z332:=zu 6 1 [7,2,22] (by decide)
  have Z333:=zu 6 1 [7,2,38] (by decide)
  have Z334:=zu 6 1 [7,14,22] (by decide)
  have Z335:=zu 6 1 [7,14,38] (by decide)
  have Z336:=zu 6 1 [7,22,38] (by decide)
  have Z340:=zu 6 1 [4,14,22] (by decide)
  have Z341:=zu 6 1 [4,14,38] (by decide)
  have Z343:=zu 6 1 [2,14,22] (by decide)
  have Z344:=zu 6 1 [2,14,38] (by decide)
  have Z346:=zu 6 1 [14,22,38] (by decide)
  have Z347:=zl 6 1 [7,4,2,14,22] (by decide)
  have Z348:=zl 6 1 [7,4,2,14,38] (by decide)
  have Z349:=zl 6 1 [7,4,2,22,38] (by decide)
  have Z350:=zl 6 1 [7,4,14,22,38] (by decide)
  have Z351:=zl 6 1 [7,2,14,22,38] (by decide)
  have Z352:=zl 6 1 [4,2,14,22,38] (by decide)
  have Z353:=m.sepC 7 (by decide)
  have Z354:=zu 7 0 [6,5,3] (by decide)
  have Z355:=zu 7 0 [6,5,15] (by decide)
  have Z356:=zu 7 0 [6,5,23] (by decide)
  have Z357:=zu 7 0 [6,5,39] (by decide)
  have Z358:=zu 7 0 [6,3,15] (by decide)
  have Z359:=zu 7 0 [6,3,23] (by decide)
  have Z360:=zu 7 0 [6,3,39] (by decide)
  have Z361:=zu 7 0 [6,15,23] (by decide)
  have Z362:=zu 7 0 [6,15,39] (by decide)
  have Z363:=zu 7 0 [6,23,39] (by decide)
  have Z364:=zu 7 0 [5,3,15] (by decide)
  have Z365:=zu 7 0 [5,3,23] (by decide)
  have Z366:=zu 7 0 [5,3,39] (by decide)
  have Z367:=zu 7 0 [5,15,23] (by decide)
  have Z368:=zu 7 0 [5,15,39] (by decide)
  have Z369:=zu 7 0 [5,23,39] (by decide)
  have Z370:=zu 7 0 [3,15,23] (by decide)
  have Z371:=zu 7 0 [3,15,39] (by decide)
  have Z372:=zu 7 0 [3,23,39] (by decide)
  have Z373:=zu 7 0 [15,23,39] (by decide)
  have Z380:=zu 7 1 [6,5,3] (by decide)
  have Z383:=zu 7 1 [6,5,39] (by decide)
  have Z386:=zu 7 1 [6,3,39] (by decide)
  have Z392:=zu 7 1 [5,3,39] (by decide)
  have Z400:=zl 7 1 [6,5,3,15,23] (by decide)
  have Z401:=zl 7 1 [6,5,3,15,39] (by decide)
  have Z402:=zl 7 1 [6,5,3,23,39] (by decide)
  have Z403:=zl 7 1 [6,5,15,23,39] (by decide)
  have Z404:=zl 7 1 [6,3,15,23,39] (by decide)
  have Z405:=zl 7 1 [5,3,15,23,39] (by decide)
  have Z406:=m.sepC 8 (by decide)
  have Z455:=zl 8 1 [9,10,12,24,40] (by decide)
  have Z459:=m.sepC 9 (by decide)
  have Z470:=zu 9 0 [11,13,1] (by decide)
  have Z471:=zu 9 0 [11,13,25] (by decide)
  have Z472:=zu 9 0 [11,13,41] (by decide)
  have Z475:=zu 9 0 [11,25,41] (by decide)
  have Z476:=zu 9 0 [13,1,25] (by decide)
  have Z477:=zu 9 0 [13,1,41] (by decide)
  have Z478:=zu 9 0 [13,25,41] (by decide)
  have Z480:=zl 9 0 [8,11,13,1,25] (by decide)
  have Z481:=zl 9 0 [8,11,13,1,41] (by decide)
  have Z483:=zl 9 0 [8,11,1,25,41] (by decide)
  have Z484:=zl 9 0 [8,13,1,25,41] (by decide)
  have Z485:=zl 9 0 [11,13,1,25,41] (by decide)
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
  have Z512:=m.sepC 10 (by decide)
  have Z565:=m.sepC 11 (by decide)
  have Z576:=zu 11 0 [9,15,3] (by decide)
  have Z589:=zl 11 0 [10,9,3,27,43] (by decide)
  have Z594:=zu 11 1 [10,9,27] (by decide)
  have Z599:=zu 11 1 [10,3,27] (by decide)
  have Z605:=zu 11 1 [9,3,27] (by decide)
  have Z606:=zu 11 1 [9,3,43] (by decide)
  have Z607:=zu 11 1 [9,27,43] (by decide)
  have Z611:=zu 11 1 [3,27,43] (by decide)
  have Z613:=zl 11 1 [10,9,15,3,43] (by decide)
  have Z618:=m.sepC 12 (by decide)
  have Z665:=zl 12 1 [13,14,8,4,28] (by decide)
  have Z682:=zu 13 0 [15,9,5] (by decide)
  have Z683:=zu 13 0 [15,9,29] (by decide)
  have Z685:=zu 13 0 [15,5,29] (by decide)
  have Z688:=zu 13 0 [9,5,29] (by decide)
  have Z696:=zl 13 0 [12,9,5,29,45] (by decide)
  have Z724:=m.sepC 14 (by decide)
  have Z732:=zu 14 0 [15,6,30] (by decide)
  have Z750:=zl 14 0 [12,10,6,30,46] (by decide)
  have Z764:=zu 14 1 [12,6,30] (by decide)
  have Z767:=zu 14 1 [10,6,30] (by decide)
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
  have Z785:=zu 15 0 [14,7,31] (by decide)
  have Z788:=zu 15 0 [13,11,7] (by decide)
  have Z789:=zu 15 0 [13,11,31] (by decide)
  have Z791:=zu 15 0 [13,7,31] (by decide)
  have Z794:=zu 15 0 [11,7,31] (by decide)
  have Z802:=zl 15 0 [14,11,7,31,47] (by decide)
  have Z883:=m.sepC 17 (by decide)
  have Z894:=zu 17 0 [19,21,25] (by decide)
  have Z897:=zu 17 0 [19,25,1] (by decide)
  have Z898:=zu 17 0 [19,25,49] (by decide)
  have Z899:=zu 17 0 [19,1,49] (by decide)
  have Z904:=zl 17 0 [16,19,21,25,1] (by decide)
  have Z905:=zl 17 0 [16,19,21,25,49] (by decide)
  have Z906:=zl 17 0 [16,19,21,1,49] (by decide)
  have Z907:=zl 17 0 [16,19,25,1,49] (by decide)
  have Z908:=zl 17 0 [16,21,25,1,49] (by decide)
  have Z926:=zu 17 1 [21,25,1] (by decide)
  have Z927:=zu 17 1 [21,25,49] (by decide)
  have Z928:=zu 17 1 [21,1,49] (by decide)
  have Z930:=zl 17 1 [16,19,21,25,1] (by decide)
  have Z931:=zl 17 1 [16,19,21,25,49] (by decide)
  have Z932:=zl 17 1 [16,19,21,1,49] (by decide)
  have Z933:=zl 17 1 [16,19,25,1,49] (by decide)
  have Z934:=zl 17 1 [16,21,25,1,49] (by decide)
  have Z936:=m.sepC 18 (by decide)
  have Z941:=zu 18 0 [19,22,26] (by decide)
  have Z945:=zu 18 0 [19,26,50] (by decide)
  have Z953:=zu 18 0 [22,26,2] (by decide)
  have Z957:=zl 18 0 [19,16,22,26,2] (by decide)
  have Z958:=zl 18 0 [19,16,22,26,50] (by decide)
  have Z959:=zl 18 0 [19,16,22,2,50] (by decide)
  have Z960:=zl 18 0 [19,16,26,2,50] (by decide)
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
  have Z992:=zu 19 0 [18,17,3] (by decide)
  have Z993:=zu 19 0 [18,17,51] (by decide)
  have Z995:=zu 19 0 [18,23,3] (by decide)
  have Z996:=zu 19 0 [18,23,51] (by decide)
  have Z999:=zu 19 0 [18,3,51] (by decide)
  have Z1001:=zu 19 0 [17,23,3] (by decide)
  have Z1002:=zu 19 0 [17,23,51] (by decide)
  have Z1005:=zu 19 0 [17,3,51] (by decide)
  have Z1008:=zu 19 0 [23,3,51] (by decide)
  have Z1013:=zl 19 0 [18,17,27,3,51] (by decide)
  have Z1042:=m.sepC 20 (by decide)
  have Z1044:=zu 20 0 [21,22,28] (by decide)
  have Z1056:=zu 20 0 [22,28,4] (by decide)
  have Z1057:=zu 20 0 [22,28,52] (by decide)
  have Z1063:=zl 20 0 [21,22,16,28,4] (by decide)
  have Z1064:=zl 20 0 [21,22,16,28,52] (by decide)
  have Z1065:=zl 20 0 [21,22,16,4,52] (by decide)
  have Z1067:=zl 20 0 [21,16,28,4,52] (by decide)
  have Z1070:=zu 20 1 [21,22,28] (by decide)
  have Z1071:=zu 20 1 [21,22,4] (by decide)
  have Z1072:=zu 20 1 [21,22,52] (by decide)
  have Z1076:=zu 20 1 [21,28,4] (by decide)
  have Z1077:=zu 20 1 [21,28,52] (by decide)
  have Z1082:=zu 20 1 [22,28,4] (by decide)
  have Z1083:=zu 20 1 [22,28,52] (by decide)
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
  have Z1126:=zu 21 1 [20,17,29] (by decide)
  have Z1127:=zu 21 1 [20,17,5] (by decide)
  have Z1128:=zu 21 1 [20,17,53] (by decide)
  have Z1129:=zu 21 1 [20,29,5] (by decide)
  have Z1130:=zu 21 1 [20,29,53] (by decide)
  have Z1131:=zu 21 1 [20,5,53] (by decide)
  have Z1138:=zu 21 1 [17,29,5] (by decide)
  have Z1139:=zu 21 1 [17,29,53] (by decide)
  have Z1140:=zu 21 1 [17,5,53] (by decide)
  have Z1141:=zu 21 1 [29,5,53] (by decide)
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
  have Z1156:=zu 22 0 [23,30,6] (by decide)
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
  have Z1168:=zu 22 0 [30,6,54] (by decide)
  have Z1172:=zl 22 0 [23,20,30,6,54] (by decide)
  have Z1173:=zl 22 0 [23,18,30,6,54] (by decide)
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
  have Z1202:=zu 23 0 [22,21,19] (by decide)
  have Z1203:=zu 23 0 [22,21,31] (by decide)
  have Z1204:=zu 23 0 [22,21,7] (by decide)
  have Z1205:=zu 23 0 [22,21,55] (by decide)
  have Z1206:=zu 23 0 [22,19,31] (by decide)
  have Z1207:=zu 23 0 [22,19,7] (by decide)
  have Z1208:=zu 23 0 [22,19,55] (by decide)
  have Z1209:=zu 23 0 [22,31,7] (by decide)
  have Z1211:=zu 23 0 [22,7,55] (by decide)
  have Z1212:=zu 23 0 [21,19,31] (by decide)
  have Z1213:=zu 23 0 [21,19,7] (by decide)
  have Z1214:=zu 23 0 [21,19,55] (by decide)
  have Z1217:=zu 23 0 [21,7,55] (by decide)
  have Z1218:=zu 23 0 [19,31,7] (by decide)
  have Z1220:=zu 23 0 [19,7,55] (by decide)
  have Z1222:=zl 23 0 [22,21,19,31,7] (by decide)
  have Z1223:=zl 23 0 [22,21,19,31,55] (by decide)
  have Z1224:=zl 23 0 [22,21,19,7,55] (by decide)
  have Z1225:=zl 23 0 [22,21,31,7,55] (by decide)
  have Z1226:=zl 23 0 [22,19,31,7,55] (by decide)
  have Z1227:=zl 23 0 [21,19,31,7,55] (by decide)
  have Z1254:=m.sepC 24 (by decide)
  have Z1255:=zu 24 0 [25,26,28] (by decide)
  have Z1260:=zu 24 0 [25,28,8] (by decide)
  have Z1261:=zu 24 0 [25,28,56] (by decide)
  have Z1266:=zu 24 0 [26,28,8] (by decide)
  have Z1267:=zu 24 0 [26,28,56] (by decide)
  have Z1275:=zl 24 0 [25,26,28,16,8] (by decide)
  have Z1276:=zl 24 0 [25,26,28,16,56] (by decide)
  have Z1278:=zl 24 0 [25,26,16,8,56] (by decide)
  have Z1279:=zl 24 0 [25,28,16,8,56] (by decide)
  have Z1280:=zl 24 0 [26,28,16,8,56] (by decide)
  have Z1281:=zu 24 1 [25,26,28] (by decide)
  have Z1284:=zu 24 1 [25,26,56] (by decide)
  have Z1286:=zu 24 1 [25,28,8] (by decide)
  have Z1287:=zu 24 1 [25,28,56] (by decide)
  have Z1292:=zu 24 1 [26,28,8] (by decide)
  have Z1293:=zu 24 1 [26,28,56] (by decide)
  have Z1299:=zu 24 1 [28,8,56] (by decide)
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
  have Z1328:=zl 25 0 [24,27,29,17,9] (by decide)
  have Z1330:=zl 25 0 [24,27,29,9,57] (by decide)
  have Z1333:=zl 25 0 [27,29,17,9,57] (by decide)
  have Z1334:=zu 25 1 [24,27,29] (by decide)
  have Z1335:=zu 25 1 [24,27,17] (by decide)
  have Z1336:=zu 25 1 [24,27,9] (by decide)
  have Z1337:=zu 25 1 [24,27,57] (by decide)
  have Z1342:=zu 25 1 [24,17,57] (by decide)
  have Z1344:=zu 25 1 [27,29,17] (by decide)
  have Z1345:=zu 25 1 [27,29,9] (by decide)
  have Z1346:=zu 25 1 [27,29,57] (by decide)
  have Z1347:=zu 25 1 [27,17,9] (by decide)
  have Z1348:=zu 25 1 [27,17,57] (by decide)
  have Z1349:=zu 25 1 [27,9,57] (by decide)
  have Z1350:=zu 25 1 [29,17,9] (by decide)
  have Z1351:=zu 25 1 [29,17,57] (by decide)
  have Z1352:=zu 25 1 [29,9,57] (by decide)
  have Z1353:=zu 25 1 [17,9,57] (by decide)
  have Z1358:=zl 25 1 [24,29,17,9,57] (by decide)
  have Z1360:=m.sepC 26 (by decide)
  have Z1371:=zu 26 0 [24,30,18] (by decide)
  have Z1378:=zu 26 0 [30,18,58] (by decide)
  have Z1381:=zl 26 0 [27,24,30,18,10] (by decide)
  have Z1382:=zl 26 0 [27,24,30,18,58] (by decide)
  have Z1383:=zl 26 0 [27,24,30,10,58] (by decide)
  have Z1385:=zl 26 0 [27,30,18,10,58] (by decide)
  have Z1387:=zu 26 1 [27,24,30] (by decide)
  have Z1388:=zu 26 1 [27,24,18] (by decide)
  have Z1389:=zu 26 1 [27,24,10] (by decide)
  have Z1390:=zu 26 1 [27,24,58] (by decide)
  have Z1391:=zu 26 1 [27,30,18] (by decide)
  have Z1394:=zu 26 1 [27,18,10] (by decide)
  have Z1395:=zu 26 1 [27,18,58] (by decide)
  have Z1397:=zu 26 1 [24,30,18] (by decide)
  have Z1403:=zu 26 1 [30,18,10] (by decide)
  have Z1412:=zl 26 1 [24,30,18,10,58] (by decide)
  have Z1440:=zu 27 1 [26,25,31] (by decide)
  have Z1442:=zu 27 1 [26,25,11] (by decide)
  have Z1445:=zu 27 1 [26,31,11] (by decide)
  have Z1451:=zu 27 1 [25,31,11] (by decide)
  have Z1460:=zl 27 1 [26,25,31,19,11] (by decide)
  have Z1461:=zl 27 1 [26,25,31,19,59] (by decide)
  have Z1462:=zl 27 1 [26,25,31,11,59] (by decide)
  have Z1463:=zl 27 1 [26,25,19,11,59] (by decide)
  have Z1464:=zl 27 1 [26,31,19,11,59] (by decide)
  have Z1465:=zl 27 1 [25,31,19,11,59] (by decide)
  have Z1466:=m.sepC 28 (by decide)
  have Z1467:=zu 28 0 [29,30,24] (by decide)
  have Z1468:=zu 28 0 [29,30,20] (by decide)
  have Z1471:=zu 28 0 [29,24,20] (by decide)
  have Z1474:=zu 28 0 [29,20,12] (by decide)
  have Z1475:=zu 28 0 [29,20,60] (by decide)
  have Z1477:=zu 28 0 [30,24,20] (by decide)
  have Z1489:=zl 28 0 [29,30,24,12,60] (by decide)
  have Z1490:=zl 28 0 [29,30,20,12,60] (by decide)
  have Z1493:=zu 28 1 [29,30,24] (by decide)
  have Z1494:=zu 28 1 [29,30,20] (by decide)
  have Z1495:=zu 28 1 [29,30,12] (by decide)
  have Z1496:=zu 28 1 [29,30,60] (by decide)
  have Z1497:=zu 28 1 [29,24,20] (by decide)
  have Z1498:=zu 28 1 [29,24,12] (by decide)
  have Z1499:=zu 28 1 [29,24,60] (by decide)
  have Z1500:=zu 28 1 [29,20,12] (by decide)
  have Z1501:=zu 28 1 [29,20,60] (by decide)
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
  have Z1519:=m.sepC 29 (by decide)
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
  have Z1535:=zu 29 0 [31,13,61] (by decide)
  have Z1536:=zu 29 0 [25,21,13] (by decide)
  have Z1537:=zu 29 0 [25,21,61] (by decide)
  have Z1538:=zu 29 0 [25,13,61] (by decide)
  have Z1539:=zu 29 0 [21,13,61] (by decide)
  have Z1540:=zl 29 0 [28,31,25,21,13] (by decide)
  have Z1541:=zl 29 0 [28,31,25,21,61] (by decide)
  have Z1544:=zl 29 0 [28,25,21,13,61] (by decide)
  have Z1545:=zl 29 0 [31,25,21,13,61] (by decide)
  have Z1546:=zu 29 1 [28,31,25] (by decide)
  have Z1547:=zu 29 1 [28,31,21] (by decide)
  have Z1550:=zu 29 1 [28,25,21] (by decide)
  have Z1556:=zu 29 1 [31,25,21] (by decide)
  have Z1566:=zl 29 1 [28,31,25,21,13] (by decide)
  have Z1567:=zl 29 1 [28,31,25,21,61] (by decide)
  have Z1568:=zl 29 1 [28,31,25,13,61] (by decide)
  have Z1569:=zl 29 1 [28,31,21,13,61] (by decide)
  have Z1570:=zl 29 1 [28,25,21,13,61] (by decide)
  have Z1571:=zl 29 1 [31,25,21,13,61] (by decide)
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
  have Z1594:=zl 30 0 [31,28,26,22,62] (by decide)
  have Z1596:=zl 30 0 [31,28,22,14,62] (by decide)
  have Z1597:=zl 30 0 [31,26,22,14,62] (by decide)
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
  have Z1621:=zl 30 1 [31,28,26,14,62] (by decide)
  have Z1622:=zl 30 1 [31,28,22,14,62] (by decide)
  have Z1623:=zl 30 1 [31,26,22,14,62] (by decide)
  have Z1624:=zl 30 1 [28,26,22,14,62] (by decide)
  have Z1625:=m.sepC 31 (by decide)
  have Z1627:=zu 31 0 [30,29,23] (by decide)
  have Z1629:=zu 31 0 [30,29,63] (by decide)
  have Z1633:=zu 31 0 [30,23,15] (by decide)
  have Z1634:=zu 31 0 [30,23,63] (by decide)
  have Z1635:=zu 31 0 [30,15,63] (by decide)
  have Z1639:=zu 31 0 [29,23,15] (by decide)
  have Z1640:=zu 31 0 [29,23,63] (by decide)
  have Z1645:=zu 31 0 [23,15,63] (by decide)
  have Z1652:=zu 31 1 [30,29,27] (by decide)
  have Z1675:=zl 31 1 [30,29,23,15,63] (by decide)
  have Z1731:=m.sepC 33 (by decide)
  have Z1742:=zu 33 0 [35,37,41] (by decide)
  have Z1744:=zu 33 0 [35,37,1] (by decide)
  have Z1748:=zu 33 0 [37,41,49] (by decide)
  have Z1749:=zu 33 0 [37,41,1] (by decide)
  have Z1754:=zl 33 0 [32,35,37,49,1] (by decide)
  have Z1755:=zl 33 0 [32,35,41,49,1] (by decide)
  have Z1756:=zl 33 0 [32,37,41,49,1] (by decide)
  have Z1768:=zu 33 1 [35,37,41] (by decide)
  have Z1769:=zu 33 1 [35,37,49] (by decide)
  have Z1771:=zu 33 1 [35,41,49] (by decide)
  have Z1772:=zu 33 1 [35,41,1] (by decide)
  have Z1774:=zu 33 1 [37,41,49] (by decide)
  have Z1775:=zu 33 1 [37,41,1] (by decide)
  have Z1778:=zl 33 1 [32,35,37,41,49] (by decide)
  have Z1779:=zl 33 1 [32,35,37,41,1] (by decide)
  have Z1780:=zl 33 1 [32,35,37,49,1] (by decide)
  have Z1781:=zl 33 1 [32,35,41,49,1] (by decide)
  have Z1782:=zl 33 1 [32,37,41,49,1] (by decide)
  have Z1784:=m.sepC 34 (by decide)
  have Z1833:=zl 34 1 [35,32,38,50,2] (by decide)
  have Z1837:=m.sepC 35 (by decide)
  have Z1840:=zu 35 0 [34,33,51] (by decide)
  have Z1841:=zu 35 0 [34,33,3] (by decide)
  have Z1847:=zu 35 0 [34,51,3] (by decide)
  have Z1849:=zu 35 0 [33,39,51] (by decide)
  have Z1850:=zu 35 0 [33,39,3] (by decide)
  have Z1852:=zu 35 0 [33,43,3] (by decide)
  have Z1853:=zu 35 0 [33,51,3] (by decide)
  have Z1856:=zu 35 0 [39,51,3] (by decide)
  have Z1858:=zl 35 0 [34,33,39,43,51] (by decide)
  have Z1859:=zl 35 0 [34,33,39,43,3] (by decide)
  have Z1862:=zl 35 0 [34,39,43,51,3] (by decide)
  have Z1863:=zl 35 0 [33,39,43,51,3] (by decide)
  have Z1866:=zu 35 1 [34,33,51] (by decide)
  have Z1869:=zu 35 1 [34,39,51] (by decide)
  have Z1870:=zu 35 1 [34,39,3] (by decide)
  have Z1873:=zu 35 1 [34,51,3] (by decide)
  have Z1875:=zu 35 1 [33,39,51] (by decide)
  have Z1876:=zu 35 1 [33,39,3] (by decide)
  have Z1877:=zu 35 1 [33,43,51] (by decide)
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
  have Z1939:=zl 36 1 [37,38,32,52,4] (by decide)
  have Z1943:=m.sepC 37 (by decide)
  have Z1953:=zu 37 0 [36,53,5] (by decide)
  have Z1955:=zu 37 0 [39,33,53] (by decide)
  have Z1956:=zu 37 0 [39,33,5] (by decide)
  have Z1959:=zu 37 0 [39,53,5] (by decide)
  have Z1962:=zu 37 0 [33,53,5] (by decide)
  have Z1965:=zl 37 0 [36,39,33,45,5] (by decide)
  have Z1967:=zl 37 0 [36,39,45,53,5] (by decide)
  have Z1968:=zl 37 0 [36,33,45,53,5] (by decide)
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
  have Z1987:=zu 37 1 [33,45,5] (by decide)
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
  have Z2029:=zu 38 1 [39,34,6] (by decide)
  have Z2032:=zu 38 1 [39,54,6] (by decide)
  have Z2038:=zu 38 1 [36,54,6] (by decide)
  have Z2043:=zl 38 1 [39,36,34,46,54] (by decide)
  have Z2044:=zl 38 1 [39,36,34,46,6] (by decide)
  have Z2046:=zl 38 1 [39,36,46,54,6] (by decide)
  have Z2047:=zl 38 1 [39,34,46,54,6] (by decide)
  have Z2048:=zl 38 1 [36,34,46,54,6] (by decide)
  have Z2049:=m.sepC 39 (by decide)
  have Z2050:=zu 39 0 [38,37,35] (by decide)
  have Z2052:=zu 39 0 [38,37,55] (by decide)
  have Z2053:=zu 39 0 [38,37,7] (by decide)
  have Z2055:=zu 39 0 [38,35,55] (by decide)
  have Z2056:=zu 39 0 [38,35,7] (by decide)
  have Z2059:=zu 39 0 [38,55,7] (by decide)
  have Z2061:=zu 39 0 [37,35,55] (by decide)
  have Z2062:=zu 39 0 [37,35,7] (by decide)
  have Z2065:=zu 39 0 [37,55,7] (by decide)
  have Z2068:=zu 39 0 [35,55,7] (by decide)
  have Z2072:=zl 39 0 [38,37,35,55,7] (by decide)
  have Z2074:=zl 39 0 [38,35,47,55,7] (by decide)
  have Z2075:=zl 39 0 [37,35,47,55,7] (by decide)
  have Z2076:=zu 39 1 [38,37,35] (by decide)
  have Z2078:=zu 39 1 [38,37,55] (by decide)
  have Z2079:=zu 39 1 [38,37,7] (by decide)
  have Z2081:=zu 39 1 [38,35,55] (by decide)
  have Z2082:=zu 39 1 [38,35,7] (by decide)
  have Z2085:=zu 39 1 [38,55,7] (by decide)
  have Z2087:=zu 39 1 [37,35,55] (by decide)
  have Z2088:=zu 39 1 [37,35,7] (by decide)
  have Z2091:=zu 39 1 [37,55,7] (by decide)
  have Z2094:=zu 39 1 [35,55,7] (by decide)
  have Z2096:=zl 39 1 [38,37,35,47,55] (by decide)
  have Z2097:=zl 39 1 [38,37,35,47,7] (by decide)
  have Z2099:=zl 39 1 [38,37,47,55,7] (by decide)
  have Z2100:=zl 39 1 [38,35,47,55,7] (by decide)
  have Z2102:=m.sepC 40 (by decide)
  have Z2155:=m.sepC 41 (by decide)
  have Z2174:=zu 41 0 [45,57,9] (by decide)
  have Z2175:=zu 41 0 [33,57,9] (by decide)
  have Z2176:=zl 41 0 [40,43,45,33,57] (by decide)
  have Z2177:=zl 41 0 [40,43,45,33,9] (by decide)
  have Z2178:=zl 41 0 [40,43,45,57,9] (by decide)
  have Z2179:=zl 41 0 [40,43,33,57,9] (by decide)
  have Z2197:=zu 41 1 [43,57,9] (by decide)
  have Z2199:=zu 41 1 [45,33,9] (by decide)
  have Z2200:=zu 41 1 [45,57,9] (by decide)
  have Z2201:=zu 41 1 [33,57,9] (by decide)
  have Z2202:=zl 41 1 [40,43,45,33,57] (by decide)
  have Z2203:=zl 41 1 [40,43,45,33,9] (by decide)
  have Z2204:=zl 41 1 [40,43,45,57,9] (by decide)
  have Z2205:=zl 41 1 [40,43,33,57,9] (by decide)
  have Z2206:=zl 41 1 [40,45,33,57,9] (by decide)
  have Z2225:=zl 42 0 [43,40,46,34,58,10] (by decide)
  have Z2241:=zl 42 1 [43,40,46,34,58,10] (by decide)
  have Z2294:=zl 43 1 [41,47,35,59,11] (by decide)
  have Z2312:=zl 44 0 [45,46,40,36,60,12] (by decide)
  have Z2328:=zl 44 1 [45,46,40,36,60,12] (by decide)
  have Z2381:=zl 45 1 [47,41,37,61,13] (by decide)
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
  have Z2650:=zl 51 0 [50,49,55,59,19] (by decide)
  have Z2651:=zl 51 0 [50,49,55,35,19] (by decide)
  have Z2653:=zl 51 0 [50,55,59,35,19] (by decide)
  have Z2654:=zl 51 0 [49,55,59,35,19] (by decide)
  have Z2660:=zu 51 1 [50,55,35] (by decide)
  have Z2666:=zu 51 1 [49,55,35] (by decide)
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
  have Z2742:=zu 53 0 [52,61,37] (by decide)
  have Z2748:=zu 53 0 [55,61,37] (by decide)
  have Z2749:=zu 53 0 [55,61,21] (by decide)
  have Z2750:=zu 53 0 [55,37,21] (by decide)
  have Z2754:=zu 53 0 [61,37,21] (by decide)
  have Z2756:=zl 53 0 [52,55,49,61,21] (by decide)
  have Z2757:=zl 53 0 [52,55,49,37,21] (by decide)
  have Z2759:=zl 53 0 [52,49,61,37,21] (by decide)
  have Z2760:=zl 53 0 [55,49,61,37,21] (by decide)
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
  have Z2795:=zu 54 0 [55,62,38] (by decide)
  have Z2797:=zu 54 0 [55,38,22] (by decide)
  have Z2801:=zu 54 0 [52,62,38] (by decide)
  have Z2807:=zu 54 0 [62,38,22] (by decide)
  have Z2808:=zl 54 0 [55,52,50,62,38] (by decide)
  have Z2809:=zl 54 0 [55,52,50,62,22] (by decide)
  have Z2810:=zl 54 0 [55,52,50,38,22] (by decide)
  have Z2811:=zl 54 0 [55,52,62,38,22] (by decide)
  have Z2812:=zl 54 0 [55,50,62,38,22] (by decide)
  have Z2815:=zu 54 1 [55,52,62] (by decide)
  have Z2817:=zu 54 1 [55,52,22] (by decide)
  have Z2818:=zu 54 1 [55,50,62] (by decide)
  have Z2820:=zu 54 1 [55,50,22] (by decide)
  have Z2821:=zu 54 1 [55,62,38] (by decide)
  have Z2822:=zu 54 1 [55,62,22] (by decide)
  have Z2823:=zu 54 1 [55,38,22] (by decide)
  have Z2828:=zu 54 1 [52,62,22] (by decide)
  have Z2830:=zu 54 1 [50,62,38] (by decide)
  have Z2831:=zu 54 1 [50,62,22] (by decide)
  have Z2833:=zu 54 1 [62,38,22] (by decide)
  have Z2834:=zl 54 1 [55,52,50,62,38] (by decide)
  have Z2835:=zl 54 1 [55,52,50,62,22] (by decide)
  have Z2836:=zl 54 1 [55,52,50,38,22] (by decide)
  have Z2837:=zl 54 1 [55,52,62,38,22] (by decide)
  have Z2838:=zl 54 1 [55,50,62,38,22] (by decide)
  intro h16 h48 h64 h78 h84 h88 h92 h112 h124 h126
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := (m.pinC 0 0 (by decide))
  have u65 := (m.pinC 0 1 (by decide))
  have u80 := (R u16 (m.sepC 15 (by decide)) 16)
  have u28 := (R u92 (m.sepC 27 (by decide)) 92)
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
  have good : Claims4 f s36146 := ⟨⟨⟨⟨⟨⟨bk1.1.1.1.1.2.1,(zl 54 1 [52,50,62,38,22] (by decide)),(zp false [9,18,51] [] 0 0 (by decide)),bk1.1.1.1.1.2.1⟩,⟨(R u16 Z732 16),(zb 48 4 (by decide)),(R u16 Z732 16),(R u16 Z732 16)⟩,⟨(R u92 Z1394 92),(zp true [14,22,28] [] 0 0 (by decide)),(R u92 Z1394 92),(R u92 Z1394 92)⟩,⟨Z2055,(zp false [9,18] [46] 0 1 (by decide)),Z2055,Z2055⟩⟩,⟨⟨Z161,bk107.2.2.2.2.2.1,(zp false [17,30,57] [] 0 0 (by decide)),Z161⟩,⟨Z992,(R (R (R (zp true [19,47] [32] 0 1 (by decide)) u48 48) u84 84) u112 112),Z992,Z992⟩,⟨Z1544,(R (zp true [21,25,59] [] 0 0 (by decide)) u124 124),Z1544,Z1544⟩,⟨bk107.1.2.1.2.2.2,(R (zp false [23,57] [40] 1 0 (by decide)) u88 88),bk107.1.2.1.2.2.2,bk107.1.2.1.2.2.2⟩⟩,⟨⟨Z320,(zb 5 1 (by decide)),(zp false [20,33,53] [] 0 0 (by decide)),Z320⟩,⟨(R Z1144 u88 88),(zp true [7,21,55] [] 0 0 (by decide)),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u64 Z1629 64),(R (zp true [25,55,61] [] 0 0 (by decide)) u126 126),(R u64 Z1629 64),(R u64 Z1629 64)⟩,⟨bk113.1.2.1.1.1,(R (zp false [3,20,23] [] 0 0 (by decide)) u88 88),bk113.1.2.1.1.1,bk113.1.2.1.1.1⟩⟩,⟨⟨Z472,(zb 25 4 (by decide)),(zp false [39,51,57] [] 0 0 (by decide)),Z472⟩,⟨Z1255,(R (R (R (R (zp true [13,19,47] [] 0 0 (by decide)) u48 48) u78 78) u84 84) u112 112),Z1255,Z1255⟩,⟨Z1883,(R (R (R (zp true [38,47,59] [] 0 0 (by decide)) u48 48) u112 112) u124 124),Z1883,Z1883⟩,⟨bk49.2.2.1.1.2.2,(R (zp false [5,23,24] [] 0 0 (by decide)) u88 88),bk49.2.2.1.1.2.2,bk49.2.2.1.1.2.2⟩⟩⟩,⟨⟨⟨bk65.1.1.2.1.1,(R u64 (zu 55 0 [53,63,23] (by decide)) 64),(zp false [9,29,33] [] 0 0 (by decide)),bk65.1.1.2.1.1⟩,⟨(R u16 Z789 16),(zb 54 3 (by decide)),(R u16 Z789 16),(R u16 Z789 16)⟩,⟨Z1467,(R (R (zp true [14,31,47] [] 0 0 (by decide)) u48 48) u112 112),Z1467,Z1467⟩,⟨Z2087,(zp false [17,24] [46] 0 1 (by decide)),Z2087,Z2087⟩⟩,⟨⟨(R Z193 u84 84),(R (zl 60 1 [61,62,56,52,28] (by decide)) u126 126),(R (zp false [18,23,51] [] 0 0 (by decide)) u88 88),(R Z193 u84 84)⟩,⟨Z1065,(R (R (zp true [28,47] [32] 0 1 (by decide)) u48 48) u112 112),Z1065,Z1065⟩,⟨Z1576,(R (zp true [21,55,61] [] 0 0 (by decide)) u126 126),Z1576,Z1576⟩,⟨bk45.1.2.2.1.2.1,(zp false [29,53] [46] 0 0 (by decide)),bk45.1.2.2.1.2.1,bk45.1.2.2.1.2.1⟩⟩,⟨⟨Z347,(zb 11 5 (by decide)),(R (zp false [23,29,51] [] 0 0 (by decide)) u88 88),Z347⟩,⟨Z1160,(zp true [7,35,55] [] 0 0 (by decide)),Z1160,Z1160⟩,⟨Z1748,(R (R (zp true [26,47,62] [] 0 0 (by decide)) u48 48) u112 112),Z1748,Z1748⟩,⟨bk49.1.2.2.2.2.1,(zp false [3,29,51] [] 0 0 (by decide)),bk49.1.2.2.2.2.1,bk49.1.2.2.2.2.1⟩⟩,⟨⟨(R Z506 u78 78),(zb 29 3 (by decide)),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1299,(R (R (R (zp true [13,25,47] [] 0 0 (by decide)) u48 48) u78 78) u112 112),Z1299,Z1299⟩,⟨Z1943,(R (R (zp true [55,59,61] [] 0 0 (by decide)) u124 124) u126 126),Z1943,Z1943⟩,⟨Z2742,(zp false [5,29,54] [] 0 0 (by decide)),Z2742,Z2742⟩⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.1,bk49.2.2.2.1.1,(zp false [17,18,57] [] 0 0 (by decide)),bk1.1.2.1.1.2.1⟩,⟨Z899,(m.conC 0 (by decide)),Z899,Z899⟩,⟨Z1501,(R (zp true [19,22,37] [] 0 0 (by decide)) u84 84),Z1501,Z1501⟩,⟨Z2175,(zp false [18,29] [46] 0 1 (by decide)),Z2175,Z2175⟩⟩,⟨⟨Z247,(R (zl 62 1 [63,60,54,46,30] (by decide)) u128 128),(zp false [18,33,51] [] 0 0 (by decide)),Z247⟩,⟨Z1097,(R (R (R (zp true [47,59] [32] 0 0 (by decide)) u48 48) u112 112) u124 124),Z1097,Z1097⟩,⟨Z1592,(R (R (zp true [22,37,47] [] 0 0 (by decide)) u48 48) u112 112),Z1592,Z1592⟩,⟨bk109.2.1.2.1.1,(zp false [51,53] [46] 0 1 (by decide)),bk109.2.1.2.1.1,bk109.2.1.2.1.1⟩⟩,⟨⟨Z363,(zb 17 2 (by decide)),(R (zp false [23,53,54] [] 0 0 (by decide)) u88 88),Z363⟩,⟨Z1190,(R (R (zp true [7,59,61] [] 0 0 (by decide)) u124 124) u126 126),Z1190,Z1190⟩,⟨Z1784,(R (R (zp true [31,35,47] [] 0 0 (by decide)) u48 48) u112 112),Z1784,Z1784⟩,⟨bk49.2.1.2.1.1,(zp false [5,9,17] [] 0 0 (by decide)),bk49.2.1.2.1.1,bk49.2.1.2.1.1⟩⟩,⟨⟨bk107.1.1.1.1.2.2,(zb 35 4 (by decide)),bk107.1.1.1.1.2.2,bk107.1.1.1.1.2.2⟩,⟨Z1327,(R (zp true [13,31,55] [] 0 0 (by decide)) u78 78),Z1327,Z1327⟩,⟨Z1983,(zp false [3,39] [40] 1 0 (by decide)),Z1983,Z1983⟩,⟨(R Z2781 u126 126),(zp false [6,17,57] [] 0 0 (by decide)),(R Z2781 u126 126),(R Z2781 u126 126)⟩⟩⟩,⟨⟨⟨bk1.2.1.1.1.2.1,(zu 57 1 [56,41,25] (by decide)),(R (zp false [17,23,53] [] 0 0 (by decide)) u88 88),bk1.2.1.1.1.2.1⟩,⟨Z945,(R (R (zp true [11,47] [16] 1 0 (by decide)) u48 48) u112 112),Z945,Z945⟩,⟨Z1524,(R (zp true [19,31,62] [] 0 0 (by decide)) u84 84),Z1524,Z1524⟩,⟨bk43.1.2.2.1.2.1,(zp false [20,51] [40] 1 0 (by decide)),bk43.1.2.2.1.2.1,bk43.1.2.2.1.2.1⟩⟩,⟨⟨Z289,(zb 0 1 (by decide)),(R (zp false [20,23,57] [] 0 0 (by decide)) u88 88),Z289⟩,⟨Z1113,(R (R (R (zp true [7,13,47] [] 0 0 (by decide)) u48 48) u78 78) u112 112),Z1113,Z1113⟩,⟨Z1610,(R (zp true [25,31,59] [] 0 0 (by decide)) u124 124),Z1610,Z1610⟩,⟨bk49.1.1.1.2.1,(zp false [3,6,29] [] 0 0 (by decide)),bk49.1.1.1.2.1,bk49.1.1.1.2.1⟩⟩,⟨⟨(R Z401 u80 80),(zb 20 5 (by decide)),(zp false [29,33,51] [] 0 0 (by decide)),(R Z401 u80 80)⟩,⟨Z1208,(R (R (zp true [11,37,47] [] 0 0 (by decide)) u48 48) u112 112),Z1208,Z1208⟩,⟨Z1856,(zp true [35,38,55] [] 0 0 (by decide)),Z1856,Z1856⟩,⟨Z2646,(zp false [5,17,54] [] 0 0 (by decide)),Z2646,Z2646⟩⟩,⟨⟨Z618,(zb 41 4 (by decide)),Z618,Z618⟩,⟨Z1351,(R (R (R (zp true [13,47,62] [] 0 0 (by decide)) u48 48) u78 78) u112 112),Z1351,Z1351⟩,⟨Z2018,(zp false [5,29] [46] 0 1 (by decide)),Z2018,Z2018⟩,⟨Z2815,(zp false [6,29,53] [] 0 0 (by decide)),Z2815,Z2815⟩⟩⟩⟩,⟨⟨⟨⟨bk1.1.1.2.1.2.2,(zu 55 0 [54,53,39] (by decide)),(zp false [9,20,39] [] 0 0 (by decide)),bk1.1.1.2.1.2.2⟩,⟨(R Z772 u80 80),(zb 51 2 (by decide)),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1412,(zp true [14,22,62] [] 0 0 (by decide)),Z1412,Z1412⟩,⟨Z2062,(R (zp false [9,23] [46] 0 1 (by decide)) u88 88),Z2062,Z2062⟩⟩,⟨⟨Z166,(R u64 (zu 59 0 [57,63,51] (by decide)) 64),(zp false [17,53,57] [] 0 0 (by decide)),Z166⟩,⟨Z999,(zp true [22,26] [16] 1 0 (by decide)),Z999,Z999⟩,⟨Z1550,(R (zp true [21,28,59] [] 0 0 (by decide)) u124 124),Z1550,Z1550⟩,⟨bk43.2.1.2.1.2.1,(zp false [24,51] [40] 1 0 (by decide)),bk43.2.1.2.1.2.1,bk43.2.1.2.1.2.1⟩⟩,⟨⟨Z330,(zb 5 5 (by decide)),(zp false [20,51,54] [] 0 0 (by decide)),Z330⟩,⟨Z1148,(R (zp true [7,22,61] [] 0 0 (by decide)) u126 126),Z1148,Z1148⟩,⟨(R u16 Z1639 16),(R (zp true [26,28,61] [] 0 0 (by decide)) u126 126),(R u16 Z1639 16),(R u16 Z1639 16)⟩,⟨bk113.1.2.1.1.2.1,(zp false [3,20,53] [] 0 0 (by decide)),bk113.1.2.1.1.2.1,bk113.1.2.1.1.2.1⟩⟩,⟨⟨Z478,(zb 26 2 (by decide)),Z478,Z478⟩,⟨Z1267,(R (zp true [13,21,25] [] 0 0 (by decide)) u78 78),Z1267,Z1267⟩,⟨Z1887,(R (R (zp true [41,47,55] [] 0 0 (by decide)) u48 48) u112 112),Z1887,Z1887⟩,⟨bk49.2.1.2.2.1,(R (zp false [5,23,39] [] 0 0 (by decide)) u88 88),bk49.2.1.2.2.1,bk49.2.1.2.2.1⟩⟩⟩,⟨⟨⟨bk65.1.1.2.2.2.2,(zu 55 0 [51,39,23] (by decide)),(zp false [9,29,54] [] 0 0 (by decide)),bk65.1.1.2.2.2.2⟩,⟨(R u49 bk1.1.2.2.2.1.2 49),(zb 57 0 (by decide)),(R u49 bk1.1.2.2.2.1.2 49),(R u49 bk1.1.2.2.2.1.2 49)⟩,⟨Z1475,(R (R (zp true [14,35,47] [] 0 0 (by decide)) u48 48) u112 112),Z1475,Z1475⟩,⟨(R Z2096 u112 112),(zp false [17,33] [46] 0 1 (by decide)),(R Z2096 u112 112),(R Z2096 u112 112)⟩⟩,⟨⟨bk1.2.2.1.2.1.1,(R u64 (zu 61 0 [63,53,29] (by decide)) 64),(zp false [18,24,30] [] 0 0 (by decide)),bk1.2.2.1.2.1.1⟩,⟨Z1072,(R (R (zp true [31,47] [32] 0 1 (by decide)) u48 48) u112 112),Z1072,Z1072⟩,⟨Z1580,(zp true [22,26,28] [] 0 0 (by decide)),Z1580,Z1580⟩,⟨bk109.1.2.2.2.2.1,(zp false [29,57] [40] 0 0 (by decide)),bk109.1.2.2.2.2.1,bk109.1.2.2.2.2.1⟩⟩,⟨⟨Z351,(zb 13 3 (by decide)),(R (zp false [23,30,53] [] 0 0 (by decide)) u88 88),Z351⟩,⟨Z1164,(R (zp true [7,37,61] [] 0 0 (by decide)) u126 126),Z1164,Z1164⟩,⟨Z1756,(R (R (zp true [28,31,47] [] 0 0 (by decide)) u48 48) u112 112),Z1756,Z1756⟩,⟨bk113.1.2.1.2.2.2,(zp false [3,30,39] [] 0 0 (by decide)),bk113.1.2.1.2.2.2,bk113.1.2.1.2.2.2⟩⟩,⟨⟨(R Z510 u78 78),(zb 30 4 (by decide)),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1305,(R (zp true [13,26,37] [] 0 0 (by decide)) u78 78),Z1305,Z1305⟩,⟨Z1959,(zp false [3,9] [46] 0 1 (by decide)),Z1959,Z1959⟩,⟨Z2754,(zp false [5,33,53] [] 0 0 (by decide)),Z2754,Z2754⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.1,bk113.2.2.2.2.2.1,(zp false [17,20,30] [] 0 0 (by decide)),bk65.1.2.1.2.1.1⟩,⟨Z907,(m.conC 7 (by decide)),Z907,Z907⟩,⟨Z1509,(R (zp true [19,25,35] [] 0 0 (by decide)) u84 84),Z1509,Z1509⟩,⟨Z2179,(zp false [18,54] [46] 0 1 (by decide)),Z2179,Z2179⟩⟩,⟨⟨Z265,(R u64 (zu 63 0 [62,61,55] (by decide)) 64),(zp false [18,51,53] [] 0 0 (by decide)),Z265⟩,⟨Z1101,(R (R (R (zp true [47,61] [32] 0 1 (by decide)) u48 48) u112 112) u126 126),Z1101,Z1101⟩,⟨Z1597,(R (R (zp true [22,41,47] [] 0 0 (by decide)) u48 48) u112 112),Z1597,Z1597⟩,⟨bk45.2.1.2.1.2.2,(zp false [53,57] [46] 0 1 (by decide)),bk45.2.1.2.1.2.2,bk45.2.1.2.1.2.2⟩⟩,⟨⟨(R u16 Z367 16),(zb 18 0 (by decide)),(zp false [24,29,54] [] 0 0 (by decide)),(R u16 Z367 16)⟩,⟨Z1194,(R (R (zp true [11,13,61] [] 0 0 (by decide)) u78 78) u126 126),Z1194,Z1194⟩,⟨bk107.1.1.2.2.1.1,(R (zp true [31,41,59] [] 0 0 (by decide)) u124 124),bk107.1.1.2.2.1.1,bk107.1.1.2.2.1.1⟩,⟨bk113.2.1.2.1.2.2,(zp false [5,9,39] [] 0 0 (by decide)),bk113.2.1.2.1.2.2,bk113.2.1.2.1.2.2⟩⟩,⟨⟨bk107.1.1.1.2.2.1,(zb 38 0 (by decide)),bk107.1.1.1.2.2.1,bk107.1.1.1.2.2.1⟩,⟨(R u92 Z1334 92),(R (zp true [13,35,55] [] 0 0 (by decide)) u78 78),(R u92 Z1334 92),(R u92 Z1334 92)⟩,⟨Z1987,(zp false [3,51] [46] 0 1 (by decide)),Z1987,Z1987⟩,⟨(R Z2785 u126 126),(R (zp false [6,20,23] [] 0 0 (by decide)) u88 88),(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.1,(R (R (zl 57 1 [56,59,61,41,25] (by decide)) u124 124) u126 126),(zp false [17,24,30] [] 0 0 (by decide)),bk65.2.1.2.1.2.1⟩,⟨Z959,(R (zp true [13,37] [32] 0 1 (by decide)) u78 78),Z959,Z959⟩,⟨Z1528,(R (R (R (zp true [19,37,47] [] 0 0 (by decide)) u48 48) u84 84) u112 112),Z1528,Z1528⟩,⟨(R u43 Z2225 43),(zp false [20,54] [40] 1 0 (by decide)),(R u43 Z2225 43),(R u43 Z2225 43)⟩⟩,⟨⟨Z296,(m.conC 3 (by decide)),(zp false [20,24,51] [] 0 0 (by decide)),Z296⟩,⟨Z1126,(R (zp true [7,14,19] [] 0 0 (by decide)) u84 84),Z1126,Z1126⟩,⟨Z1614,(R (zp true [25,35,59] [] 0 0 (by decide)) u124 124),Z1614,Z1614⟩,⟨bk49.1.1.2.1.2.2,(zp false [3,9,39] [] 0 0 (by decide)),bk49.1.1.2.1.2.2,bk49.1.1.2.1.2.2⟩⟩,⟨⟨(R (R Z405 u80 80) u88 88),(zb 22 3 (by decide)),(zp false [29,39,51] [] 0 0 (by decide)),(R (R Z405 u80 80) u88 88)⟩,⟨Z1213,(R (R (R (zp true [11,47,59] [] 0 0 (by decide)) u48 48) u112 112) u124 124),Z1213,Z1213⟩,⟨Z1863,(R (R (R (zp true [35,47,61] [] 0 0 (by decide)) u48 48) u112 112) u126 126),Z1863,Z1863⟩,⟨Z2651,(zp false [5,18,29] [] 0 0 (by decide)),Z2651,Z2651⟩⟩,⟨⟨bk109.1.1.1.2.1,(zb 42 2 (by decide)),bk109.1.1.1.2.1,bk109.1.1.1.2.1⟩,⟨Z1360,(R (R (R (zp true [13,59,61] [] 0 0 (by decide)) u78 78) u124 124) u126 126),Z1360,Z1360⟩,⟨Z2029,(zp false [6,17] [46] 0 1 (by decide)),Z2029,Z2029⟩,⟨Z2821,(zp false [6,30,57] [] 0 0 (by decide)),Z2821,Z2821⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.1,(zu 55 0 [54,51,23] (by decide)),(R (zp false [9,23,29] [] 0 0 (by decide)) u88 88),bk65.1.1.1.1.2.1⟩,⟨Z776,(zb 53 1 (by decide)),Z776,Z776⟩,⟨(R u92 Z1451 92),(R (R (zp true [14,26,47] [] 0 0 (by decide)) u48 48) u112 112),(R u92 Z1451 92),(R u92 Z1451 92)⟩,⟨(R Z2074 u48 48),(zp false [9,51] [46] 0 1 (by decide)),(R Z2074 u48 48),(R Z2074 u48 48)⟩⟩,⟨⟨Z178,bk45.2.2.2.1.1,(zp false [18,20,30] [] 0 0 (by decide)),Z178⟩,⟨Z1008,(R (R (zp true [25,47] [16] 1 0 (by decide)) u48 48) u112 112),Z1008,Z1008⟩,⟨(R (R Z1568 u78 78) u126 126),(R (R (zp true [21,37,47] [] 0 0 (by decide)) u48 48) u112 112),(R (R Z1568 u78 78) u126 126),(R (R Z1568 u78 78) u126 126)⟩,⟨bk43.2.1.1.2.2.1,(zp false [29,33] [40] 1 0 (by decide)),bk43.2.1.1.2.2.1,bk43.2.1.1.2.2.1⟩⟩,⟨⟨Z334,(zb 9 2 (by decide)),(R (zp false [23,24,30] [] 0 0 (by decide)) u88 88),Z334⟩,⟨Z1152,(zp true [7,25,55] [] 0 0 (by decide)),Z1152,Z1152⟩,⟨(R (R (R Z1675 u80 80) u88 88) u128 128),(zp true [26,31,62] [] 0 0 (by decide)),(R (R (R Z1675 u80 80) u88 88) u128 128),(R (R (R Z1675 u80 80) u88 88) u128 128)⟩,⟨bk49.1.2.1.2.2.2,(R (zp false [3,23,51] [] 0 0 (by decide)) u88 88),bk49.1.2.1.2.2.2,bk49.1.2.1.2.2.2⟩⟩,⟨⟨Z484,(zb 28 0 (by decide)),Z484,Z484⟩,⟨Z1279,(R (R (R (zp true [13,22,47] [] 0 0 (by decide)) u48 48) u78 78) u112 112),Z1279,Z1279⟩,⟨bk45.1.2.1.1.2.1,(R (zp true [41,55,59] [] 0 0 (by decide)) u124 124),bk45.1.2.1.1.2.1,bk45.1.2.1.1.2.1⟩,⟨bk113.2.2.2.1.1,(zp false [5,24,39] [] 0 0 (by decide)),bk113.2.2.2.1.1,bk113.2.2.2.1.1⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.2,(zu 55 1 [54,51,39] (by decide)),(zp false [9,53,57] [] 0 0 (by decide)),bk1.1.2.1.2.1.2⟩,⟨(R u113 bk65.1.2.2.2.1.2 113),(m.conC 2 (by decide)),(R u113 bk65.1.2.2.2.1.2 113),(R u113 bk65.1.2.2.2.1.2 113)⟩,⟨Z1493,(R (R (R (zp true [14,47,59] [] 0 0 (by decide)) u48 48) u112 112) u124 124),Z1493,Z1493⟩,⟨Z2102,(zp false [17,53] [46] 0 1 (by decide)),Z2102,Z2102⟩⟩,⟨⟨bk65.2.2.1.1.2.2,(R u64 (zu 62 0 [63,54,30] (by decide)) 64),(zp false [18,29,39] [] 0 0 (by decide)),bk65.2.2.1.1.2.2⟩,⟨Z1083,(R (R (zp true [37,47] [32] 0 1 (by decide)) u48 48) u112 112),Z1083,Z1083⟩,⟨Z1584,(zp true [22,26,62] [] 0 0 (by decide)),Z1584,Z1584⟩,⟨bk109.2.1.1.2.1,(zp false [30,51] [46] 0 1 (by decide)),bk109.2.1.1.2.1,bk109.2.1.1.2.1⟩⟩,⟨⟨(R u16 Z355 16),(zb 14 1 (by decide)),(R (zp false [23,33,53] [] 0 0 (by decide)) u88 88),(R u16 Z355 16)⟩,⟨Z1168,(R (R (zp true [7,41,47] [] 0 0 (by decide)) u48 48) u112 112),Z1168,Z1168⟩,⟨Z1772,(R (R (zp true [28,37,47] [] 0 0 (by decide)) u48 48) u112 112),Z1772,Z1772⟩,⟨bk113.1.2.2.1.2.2,(zp false [3,39,53] [] 0 0 (by decide)),bk113.1.2.2.1.2.2,bk113.1.2.2.1.2.2⟩⟩,⟨⟨bk43.1.1.1.1.2.1,(zb 33 0 (by decide)),bk43.1.1.1.1.2.1,bk43.1.1.1.1.2.1⟩,⟨Z1313,(R (R (zp true [13,26,61] [] 0 0 (by decide)) u78 78) u126 126),Z1313,Z1313⟩,⟨Z1968,(zp false [3,20] [40] 1 0 (by decide)),Z1968,Z1968⟩,⟨Z2760,(zp false [6,9,17] [] 0 0 (by decide)),Z2760,Z2760⟩⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.2,(m.sepC 57 (by decide)),(zp false [17,20,54] [] 0 0 (by decide)),bk65.1.2.2.1.2.2⟩,⟨Z928,(m.conC 6 (by decide)),Z928,Z928⟩,⟨Z1515,(R (R (zp true [19,25,59] [] 0 0 (by decide)) u84 84) u124 124),Z1515,Z1515⟩,⟨Z2201,(R (zp false [20,23] [46] 0 1 (by decide)) u88 88),Z2201,Z2201⟩⟩,⟨⟨Z271,(R u64 (zu 63 0 [62,55,31] (by decide)) 64),(R (zp false [20,23,24] [] 0 0 (by decide)) u88 88),Z271⟩,⟨Z1105,(R (R (zp true [7,11,47] [] 0 0 (by decide)) u48 48) u112 112),Z1105,Z1105⟩,⟨Z1602,(R (R (R (zp true [22,47,61] [] 0 0 (by decide)) u48 48) u112 112) u126 126),Z1602,Z1602⟩,⟨(R (R (R Z2381 u78 78) u112 112) u126 126),(zp false [3,5,20] [] 0 0 (by decide)),(R (R (R Z2381 u78 78) u112 112) u126 126),(R (R (R Z2381 u78 78) u112 112) u126 126)⟩⟩,⟨⟨(R u16 Z371 16),(zb 18 4 (by decide)),(zp false [24,51,57] [] 0 0 (by decide)),(R u16 Z371 16)⟩,⟨(R Z1198 u88 88),(R (R (zp true [11,21,47] [] 0 0 (by decide)) u48 48) u112 112),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z1837,(R (R (R (zp true [31,47,61] [] 0 0 (by decide)) u48 48) u112 112) u126 126),Z1837,Z1837⟩,⟨bk113.2.1.1.2.1,(zp false [5,17,20] [] 0 0 (by decide)),bk113.2.1.1.2.1,bk113.2.1.1.2.1⟩⟩,⟨⟨(R Z589 u28 28),(zb 38 5 (by decide)),(R Z589 u28 28),(R Z589 u28 28)⟩,⟨Z1342,(R (zp true [13,37,55] [] 0 0 (by decide)) u78 78),Z1342,Z1342⟩,⟨Z1991,(zp false [5,9] [46] 0 1 (by decide)),Z1991,Z1991⟩,⟨Z2797,(R (zp false [6,23,30] [] 0 0 (by decide)) u88 88),Z2797,Z2797⟩⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.1,(m.sepC 58 (by decide)),(zp false [17,29,30] [] 0 0 (by decide)),bk65.2.1.1.1.2.1⟩,⟨Z980,(R (R (zp true [13,61] [16] 1 0 (by decide)) u78 78) u126 126),Z980,Z980⟩,⟨Z1533,(R (R (R (zp true [19,47,55] [] 0 0 (by decide)) u48 48) u84 84) u112 112),Z1533,Z1533⟩,⟨bk107.2.1.1.1.1,(R (zp false [23,29] [40] 1 0 (by decide)) u88 88),bk107.2.1.1.1.1,bk107.2.1.1.1.1⟩⟩,⟨⟨Z300,(m.conC 9 (by decide)),(zp false [20,29,39] [] 0 0 (by decide)),Z300⟩,⟨Z1130,(R (R (zp true [7,14,47] [] 0 0 (by decide)) u48 48) u112 112),Z1130,Z1130⟩,⟨Z1618,(R (R (zp true [25,41,47] [] 0 0 (by decide)) u48 48) u112 112),Z1618,Z1618⟩,⟨bk113.1.1.1.2.2.1,(zp false [3,17,29] [] 0 0 (by decide)),bk113.1.1.1.2.2.1,bk113.1.1.1.2.2.1⟩⟩,⟨⟨bk65.2.2.2.2.2.2,(zb 23 5 (by decide)),(zp false [29,51,54] [] 0 0 (by decide)),bk65.2.2.2.2.2.2⟩,⟨Z1220,(R (zp true [13,14,31] [] 0 0 (by decide)) u78 78),Z1220,Z1220⟩,⟨Z1873,(R (R (zp true [37,41,47] [] 0 0 (by decide)) u48 48) u112 112),Z1873,Z1873⟩,⟨Z2666,(R (zp false [5,20,23] [] 0 0 (by decide)) u88 88),Z2666,Z2666⟩⟩,⟨⟨bk109.1.1.1.2.2.1,(zb 44 1 (by decide)),bk109.1.1.1.2.2.1,bk109.1.1.1.2.2.1⟩,⟨(R Z1382 u28 28),(R (zp true [14,19,31] [] 0 0 (by decide)) u84 84),(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨Z2044,(R (zp false [6,23] [46] 0 1 (by decide)) u88 88),Z2044,Z2044⟩,⟨Z2830,(R (zp false [9,17,23] [] 0 0 (by decide)) u88 88),Z2830,Z2830⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.2,(R u64 (zu 55 0 [53,51,63] (by decide)) 64),(zp false [9,24,29] [] 0 0 (by decide)),bk65.1.1.1.1.2.2⟩,⟨(R u16 Z782 16),(zb 53 5 (by decide)),(R u16 Z782 16),(R u16 Z782 16)⟩,⟨(R (R u92 (R Z1463 u84 84) 92) u124 124),(R (R (zp true [14,28,47] [] 0 0 (by decide)) u48 48) u112 112),(R (R u92 (R Z1463 u84 84) 92) u124 124),(R (R u92 (R Z1463 u84 84) 92) u124 124)⟩,⟨Z2079,(zp false [17,20] [40] 1 0 (by decide)),Z2079,Z2079⟩⟩,⟨⟨(R Z188 u84 84),bk109.2.2.2.2.2.1,(R (zp false [18,23,24] [] 0 0 (by decide)) u88 88),(R Z188 u84 84)⟩,⟨Z1056,(R (R (zp true [26,47] [16] 1 0 (by decide)) u48 48) u112 112),Z1056,Z1056⟩,⟨Z1572,(R (R (zp true [21,47,55] [] 0 0 (by decide)) u48 48) u112 112),Z1572,Z1572⟩,⟨bk107.2.1.1.2.2.1,(zp false [29,51] [40] 1 0 (by decide)),bk107.2.1.1.2.2.1,bk107.2.1.1.2.2.1⟩⟩,⟨⟨Z341,(zb 11 1 (by decide)),(R (zp false [23,24,57] [] 0 0 (by decide)) u88 88),Z341⟩,⟨Z1156,(R (R (zp true [7,28,47] [] 0 0 (by decide)) u48 48) u112 112),Z1156,Z1156⟩,⟨(R u113 bk65.2.1.2.2.2.1 113),(R (R (zp true [26,41,47] [] 0 0 (by decide)) u48 48) u112 112),(R u113 bk65.2.1.2.2.2.1 113),(R u113 bk65.2.1.2.2.2.1 113)⟩,⟨bk49.1.2.2.2.1,(zp false [3,24,39] [] 0 0 (by decide)),bk49.1.2.2.2.1,bk49.1.2.2.2.1⟩⟩,⟨⟨Z499,(zb 28 4 (by decide)),Z499,Z499⟩,⟨Z1286,(R (zp true [13,22,62] [] 0 0 (by decide)) u78 78),Z1286,Z1286⟩,⟨bk109.1.1.2.1.2,(R (R (zp true [47,55,62] [] 0 0 (by decide)) u48 48) u112 112),bk109.1.1.2.1.2,bk109.1.1.2.1.2⟩,⟨bk113.2.1.2.2.2.1,(zp false [5,29,33] [] 0 0 (by decide)),bk113.2.1.2.2.2.1,bk113.2.1.2.2.2.1⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.2,(R (R (zl 55 1 [54,53,63,39,23] (by decide)) u88 88) u128 128),(zp false [17,18,29] [] 0 0 (by decide)),bk1.1.2.1.2.2.2⟩,⟨Z883,(m.conC 8 (by decide)),Z883,Z883⟩,⟨Z1497,(R (zp true [19,21,37] [] 0 0 (by decide)) u84 84),Z1497,Z1497⟩,⟨(R u109 bk107.1.2.1.2.1.1 109),(zp false [18,20] [40] 1 0 (by decide)),(R u109 bk107.1.2.1.2.1.1 109),(R u109 bk107.1.2.1.2.1.1 109)⟩⟩,⟨⟨bk65.2.2.2.1.1,(zu 62 1 [60,54,30] (by decide)),(zp false [18,29,57] [] 0 0 (by decide)),bk65.2.2.2.1.1⟩,⟨Z1093,(R (R (zp true [47,55] [16] 1 0 (by decide)) u48 48) u112 112),Z1093,Z1093⟩,⟨Z1588,(zp true [22,28,62] [] 0 0 (by decide)),Z1588,Z1588⟩,⟨bk109.1.2.2.1.1,(zp false [30,57] [46] 0 1 (by decide)),bk109.1.2.2.1.1,bk109.1.2.2.1.1⟩⟩,⟨⟨Z359,(zb 14 5 (by decide)),(R (zp false [23,39,57] [] 0 0 (by decide)) u88 88),Z359⟩,⟨Z1186,(R (R (R (zp true [7,47,61] [] 0 0 (by decide)) u48 48) u112 112) u126 126),Z1186,Z1186⟩,⟨Z1779,(R (R (R (zp true [28,47,59] [] 0 0 (by decide)) u48 48) u112 112) u124 124),Z1779,Z1779⟩,⟨Z2574,(zp false [3,53,57] [] 0 0 (by decide)),Z2574,Z2574⟩⟩,⟨⟨bk43.1.1.1.2.2.2,(zb 33 4 (by decide)),bk43.1.1.1.2.2.2,bk43.1.1.1.2.2.2⟩,⟨Z1317,(R (R (zp true [13,28,59] [] 0 0 (by decide)) u78 78) u124 124),Z1317,Z1317⟩,⟨Z1976,(zp false [3,29] [40] 0 0 (by decide)),Z1976,Z1976⟩,⟨Z2772,(zp false [6,17,24] [] 0 0 (by decide)),Z2772,Z2772⟩⟩⟩,⟨⟨⟨Z88,(zu 57 0 [59,41,25] (by decide)),(R (zp false [17,23,30] [] 0 0 (by decide)) u88 88),Z88⟩,⟨(R Z933 u84 84),(zb 63 3 (by decide)),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1519,(R (zp true [19,28,62] [] 0 0 (by decide)) u84 84),Z1519,Z1519⟩,⟨Z2205,(zp false [20,30] [40] 1 0 (by decide)),Z2205,Z2205⟩⟩,⟨⟨Z277,(R u64 (zu 63 0 [59,55,31] (by decide)) 64),(R (zp false [20,23,39] [] 0 0 (by decide)) u88 88),Z277⟩,⟨Z1109,(R (zp true [7,13,22] [] 0 0 (by decide)) u78 78),Z1109,Z1109⟩,⟨Z1606,(R (R (zp true [25,28,47] [] 0 0 (by decide)) u48 48) u112 112),Z1606,Z1606⟩,⟨(R u109 bk107.2.2.1.1.2.2 109),(zp false [3,5,51] [] 0 0 (by decide)),(R u109 bk107.2.2.1.1.2.2 109),(R u109 bk107.2.2.1.1.2.2 109)⟩⟩,⟨⟨Z383,(zb 20 1 (by decide)),(zp false [29,30,53] [] 0 0 (by decide)),Z383⟩,⟨Z1204,(R (R (zp true [11,28,47] [] 0 0 (by decide)) u48 48) u112 112),Z1204,Z1204⟩,⟨Z1849,(zp true [35,37,38] [] 0 0 (by decide)),Z1849,Z1849⟩,⟨Z2626,(zp false [5,17,30] [] 0 0 (by decide)),Z2626,Z2626⟩⟩,⟨⟨Z606,(zb 41 0 (by decide)),Z606,Z606⟩,⟨(R u92 Z1347 92),(R (zp true [13,41,55] [] 0 0 (by decide)) u78 78),(R u92 Z1347 92),(R u92 Z1347 92)⟩,⟨Z1995,(zp false [5,18] [46] 0 1 (by decide)),Z1995,Z1995⟩,⟨Z2809,(zp false [6,29,30] [] 0 0 (by decide)),Z2809,Z2809⟩⟩⟩,⟨⟨⟨Z157,bk43.2.2.2.2.2.1,(zp false [17,29,53] [] 0 0 (by decide)),Z157⟩,⟨(R Z985 u84 84),(R (R (zp true [14,47] [16] 1 0 (by decide)) u48 48) u112 112),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1538,(zp true [21,22,25] [] 0 0 (by decide)),Z1538,Z1538⟩,⟨bk107.1.2.2.1.1,(R (zp false [23,39] [46] 0 1 (by decide)) u88 88),bk107.1.2.2.1.1,bk107.1.2.2.1.1⟩⟩,⟨⟨Z309,(zb 3 2 (by decide)),(zp false [20,29,57] [] 0 0 (by decide)),Z309⟩,⟨Z1140,(R (zp true [7,19,31] [] 0 0 (by decide)) u84 84),Z1140,Z1140⟩,⟨Z1623,(R (R (R (zp true [25,47,59] [] 0 0 (by decide)) u48 48) u112 112) u124 124),Z1623,Z1623⟩,⟨bk113.1.1.2.1.2.2,(zp false [3,18,29] [] 0 0 (by decide)),bk113.1.1.2.1.2.2,bk113.1.1.2.1.2.2⟩⟩,⟨⟨Z455,(zb 24 3 (by decide)),(zp false [30,33,57] [] 0 0 (by decide)),Z455⟩,⟨Z1225,(R (R (zp true [13,19,22] [] 0 0 (by decide)) u78 78) u84 84),Z1225,Z1225⟩,⟨Z1879,(R (R (zp true [37,47,62] [] 0 0 (by decide)) u48 48) u112 112),Z1879,Z1879⟩,⟨(R (R Z2678 u84 84) u124 124),(zp false [5,20,33] [] 0 0 (by decide)),(R (R Z2678 u84 84) u124 124),(R (R Z2678 u84 84) u124 124)⟩⟩,⟨⟨(R u16 Z685 16),(m.conC 10 (by decide)),(R u16 Z685 16),(R u16 Z685 16)⟩,⟨(R u92 Z1388 92),(zp true [14,21,25] [] 0 0 (by decide)),(R u92 Z1388 92),(R u92 Z1388 92)⟩,⟨Z2049,(zp false [6,51] [46] 0 1 (by decide)),Z2049,Z2049⟩,⟨Z2835,(zp false [9,17,51] [] 0 0 (by decide)),Z2835,Z2835⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.2.1,(m.sepC 55 (by decide)),(zp false [9,18,57] [] 0 0 (by decide)),bk1.1.1.1.2.1⟩,⟨Z750,(zb 48 5 (by decide)),Z750,Z750⟩,⟨(R u92 Z1395 92),(zp true [14,22,31] [] 0 0 (by decide)),(R u92 Z1395 92),(R u92 Z1395 92)⟩,⟨Z2056,(zp false [9,20] [40] 1 0 (by decide)),Z2056,Z2056⟩⟩,⟨⟨Z162,bk107.2.2.1.2.2.1,(zp false [17,39,57] [] 0 0 (by decide)),Z162⟩,⟨Z993,(R (R (zp true [21,47] [16] 1 0 (by decide)) u48 48) u112 112),Z993,Z993⟩,⟨Z1545,(zp true [21,25,62] [] 0 0 (by decide)),Z1545,Z1545⟩,⟨bk107.1.2.1.2.2.1,(R (zp false [23,57] [46] 0 1 (by decide)) u88 88),bk107.1.2.1.2.2.1,bk107.1.2.1.2.2.1⟩⟩,⟨⟨Z321,(zb 5 2 (by decide)),(zp false [20,39,51] [] 0 0 (by decide)),Z321⟩,⟨(R Z1145 u88 88),(zp true [7,22,38] [] 0 0 (by decide)),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u16 Z1633 16),(zp true [26,28,31] [] 0 0 (by decide)),(R u16 Z1633 16),(R u16 Z1633 16)⟩,⟨bk113.1.1.2.2.2.2,(zp false [3,20,29] [] 0 0 (by decide)),bk113.1.1.2.2.2.2,bk113.1.1.2.2.2.2⟩⟩,⟨⟨Z475,(zb 25 5 (by decide)),(zp false [51,53,57] [] 0 0 (by decide)),Z475⟩,⟨Z1260,(R (R (zp true [13,19,55] [] 0 0 (by decide)) u78 78) u84 84),Z1260,Z1260⟩,⟨Z1884,(R (R (R (zp true [38,47,61] [] 0 0 (by decide)) u48 48) u112 112) u126 126),Z1884,Z1884⟩,⟨bk49.2.2.1.1.1,(R (zp false [5,23,29] [] 0 0 (by decide)) u88 88),bk49.2.2.1.1.1,bk49.2.2.1.1.1⟩⟩⟩,⟨⟨⟨bk65.1.1.2.2.2.1,(zu 55 0 [53,39,23] (by decide)),(zp false [9,29,39] [] 0 0 (by decide)),bk65.1.1.2.2.2.1⟩,⟨(R u16 Z791 16),(m.conC 3 (by decide)),(R u16 Z791 16),(R u16 Z791 16)⟩,⟨Z1468,(R (zp true [14,31,59] [] 0 0 (by decide)) u124 124),Z1468,Z1468⟩,⟨Z2088,(zp false [17,29] [40] 1 0 (by decide)),Z2088,Z2088⟩⟩,⟨⟨Z194,(R u64 (zu 61 0 [60,63,53] (by decide)) 64),(R (zp false [18,23,53] [] 0 0 (by decide)) u88 88),Z194⟩,⟨Z1067,(R (R (zp true [31,47] [16] 0 0 (by decide)) u48 48) u112 112),Z1067,Z1067⟩,⟨Z1577,(zp true [22,25,41] [] 0 0 (by decide)),Z1577,Z1577⟩,⟨bk45.1.2.1.2.2.2,(zp false [29,53] [46] 0 1 (by decide)),bk45.1.2.1.2.2.2,bk45.1.2.1.2.2.2⟩⟩,⟨⟨Z348,(zb 13 0 (by decide)),(R (zp false [23,29,53] [] 0 0 (by decide)) u88 88),Z348⟩,⟨Z1161,(zp true [7,37,38] [] 0 0 (by decide)),Z1161,Z1161⟩,⟨Z1749,(R (zp true [26,55,59] [] 0 0 (by decide)) u124 124),Z1749,Z1749⟩,⟨bk49.1.2.1.1.2.2,(zp false [3,29,53] [] 0 0 (by decide)),bk49.1.2.1.1.2.2,bk49.1.2.1.1.2.2⟩⟩,⟨⟨(R Z507 u78 78),(zb 29 5 (by decide)),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1301,(R (R (zp true [13,25,59] [] 0 0 (by decide)) u78 78) u124 124),Z1301,Z1301⟩,⟨Z1953,(zp false [20] [40,46] 1 0 (by decide)),Z1953,Z1953⟩,⟨Z2748,(zp false [5,29,57] [] 0 0 (by decide)),Z2748,Z2748⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.2,bk113.2.2.2.1.2.2,(R (zp false [17,20,23] [] 0 0 (by decide)) u88 88),bk65.1.2.1.2.1.2⟩,⟨Z904,(m.conC 1 (by decide)),Z904,Z904⟩,⟨Z1503,(R (zp true [19,22,38] [] 0 0 (by decide)) u84 84),Z1503,Z1503⟩,⟨Z2176,(zp false [18,30] [46] 0 1 (by decide)),Z2176,Z2176⟩⟩,⟨⟨Z261,(R (zl 62 1 [63,58,54,46,30] (by decide)) u128 128),(zp false [18,39,51] [] 0 0 (by decide)),Z261⟩,⟨Z1098,(R (R (R (zp true [47,59] [32] 0 1 (by decide)) u48 48) u112 112) u124 124),Z1098,Z1098⟩,⟨Z1593,(R (R (zp true [22,38,47] [] 0 0 (by decide)) u48 48) u112 112),Z1593,Z1593⟩,⟨(R u109 Z2328 109),(zp false [51,54] [46] 0 1 (by decide)),(R u109 Z2328 109),(R u109 Z2328 109)⟩⟩,⟨⟨(R u16 Z364 16),(zb 17 3 (by decide)),(R (zp false [23,53,57] [] 0 0 (by decide)) u88 88),(R u16 Z364 16)⟩,⟨Z1191,(R (zp true [7,59,62] [] 0 0 (by decide)) u124 124),Z1191,Z1191⟩,⟨bk43.1.1.2.1.2.2,(R (R (zp true [31,37,47] [] 0 0 (by decide)) u48 48) u112 112),bk43.1.1.2.1.2.2,bk43.1.1.2.1.2.2⟩,⟨bk49.2.1.1.2.2.2,(zp false [5,9,20] [] 0 0 (by decide)),bk49.2.1.1.2.2.2,bk49.2.1.1.2.2.2⟩⟩,⟨⟨bk107.1.1.2.1.1,(zb 37 0 (by decide)),bk107.1.1.2.1.1,bk107.1.1.2.1.1⟩,⟨(R Z1328 u28 28),(R (zp true [13,31,62] [] 0 0 (by decide)) u78 78),(R Z1328 u28 28),(R Z1328 u28 28)⟩,⟨Z1984,(zp false [3,39] [46] 0 0 (by decide)),Z1984,Z1984⟩,⟨(R Z2782 u126 126),(zp false [6,18,29] [] 0 0 (by decide)),(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.2,(zu 57 1 [49,41,25] (by decide)),(R (zp false [17,23,54] [] 0 0 (by decide)) u88 88),bk65.2.1.2.1.2.2⟩,⟨Z953,(R (R (zp true [11,47] [32] 0 1 (by decide)) u48 48) u112 112),Z953,Z953⟩,⟨Z1525,(R (zp true [19,35,41] [] 0 0 (by decide)) u84 84),Z1525,Z1525⟩,⟨bk43.1.2.2.1.1,(zp false [20,51] [46] 0 1 (by decide)),bk43.1.2.2.1.1,bk43.1.2.2.1.1⟩⟩,⟨⟨Z292,(zb 0 2 (by decide)),(zp false [20,24,29] [] 0 0 (by decide)),Z292⟩,⟨Z1114,(R (zp true [7,13,55] [] 0 0 (by decide)) u78 78),Z1114,Z1114⟩,⟨Z1611,(R (zp true [25,31,61] [] 0 0 (by decide)) u126 126),Z1611,Z1611⟩,⟨bk49.1.1.1.2.2.1,(zp false [3,6,30] [] 0 0 (by decide)),bk49.1.1.1.2.2.1,bk49.1.1.1.2.2.1⟩⟩,⟨⟨(R Z402 u88 88),(zb 21 1 (by decide)),(zp false [29,33,53] [] 0 0 (by decide)),(R Z402 u88 88)⟩,⟨Z1209,(R (R (zp true [11,38,47] [] 0 0 (by decide)) u48 48) u112 112),Z1209,Z1209⟩,⟨Z1858,(R (R (zp true [35,41,47] [] 0 0 (by decide)) u48 48) u112 112),Z1858,Z1858⟩,⟨Z2647,(zp false [5,17,57] [] 0 0 (by decide)),Z2647,Z2647⟩⟩,⟨⟨bk45.1.1.1.1.1,(zb 41 5 (by decide)),bk45.1.1.1.1.1,bk45.1.1.1.1.1⟩,⟨Z1352,(R (R (zp true [13,55,59] [] 0 0 (by decide)) u78 78) u124 124),Z1352,Z1352⟩,⟨Z2020,(zp false [5,51] [46] 0 1 (by decide)),Z2020,Z2020⟩,⟨Z2817,(zp false [6,29,54] [] 0 0 (by decide)),Z2817,Z2817⟩⟩⟩⟩,⟨⟨⟨⟨bk1.1.1.2.2.2.1,(zu 55 0 [54,53,23] (by decide)),(zp false [9,20,53] [] 0 0 (by decide)),bk1.1.1.2.2.2.1⟩,⟨(R Z773 u80 80),(zb 51 4 (by decide)),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u92 Z1440 92),(R (R (zp true [14,25,47] [] 0 0 (by decide)) u48 48) u112 112),(R u92 Z1440 92),(R u92 Z1440 92)⟩,⟨Z2065,(zp false [9,29] [40] 1 0 (by decide)),Z2065,Z2065⟩⟩,⟨⟨Z167,(R (zl 59 0 [58,57,51,43,27] (by decide)) u28 28),(R (zp false [18,20,23] [] 0 0 (by decide)) u88 88),Z167⟩,⟨Z1001,(R (R (zp true [22,47] [16] 1 0 (by decide)) u48 48) u112 112),Z1001,Z1001⟩,⟨Z1556,(R (R (zp true [21,31,47] [] 0 0 (by decide)) u48 48) u112 112),Z1556,Z1556⟩,⟨bk43.2.1.2.2.1.1,(zp false [24,51] [46] 0 1 (by decide)),bk43.2.1.2.2.1.1,bk43.2.1.2.2.1.1⟩⟩,⟨⟨Z331,(zb 6 0 (by decide)),(zp false [20,51,57] [] 0 0 (by decide)),Z331⟩,⟨Z1149,(zp true [7,22,62] [] 0 0 (by decide)),Z1149,Z1149⟩,⟨(R u64 Z1640 64),(zp true [26,28,62] [] 0 0 (by decide)),(R u64 Z1640 64),(R u64 Z1640 64)⟩,⟨bk113.1.1.1.1.1,(R (zp false [3,23,29] [] 0 0 (by decide)) u88 88),bk113.1.1.1.1.1,bk113.1.1.1.1.1⟩⟩,⟨⟨Z480,(zb 26 3 (by decide)),Z480,Z480⟩,⟨Z1275,(R (R (R (zp true [13,21,47] [] 0 0 (by decide)) u48 48) u78 78) u112 112),Z1275,Z1275⟩,⟨Z1888,(R (R (R (zp true [41,47,59] [] 0 0 (by decide)) u48 48) u112 112) u124 124),Z1888,Z1888⟩,⟨bk113.2.2.1.2.1,(R (zp false [5,23,51] [] 0 0 (by decide)) u88 88),bk113.2.2.1.2.1,bk113.2.2.1.2.1⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.1,(R u64 (zu 55 0 [63,39,23] (by decide)) 64),(zp false [9,29,57] [] 0 0 (by decide)),bk65.1.2.1.1.1⟩,⟨(R u49 bk1.1.2.2.2.2.1 49),(zb 57 2 (by decide)),(R u49 bk1.1.2.2.2.2.1 49),(R u49 bk1.1.2.2.2.2.1 49)⟩,⟨Z1477,(R (R (zp true [14,37,47] [] 0 0 (by decide)) u48 48) u112 112),Z1477,Z1477⟩,⟨(R Z2097 u112 112),(zp false [17,39] [46] 0 1 (by decide)),(R Z2097 u112 112),(R Z2097 u112 112)⟩⟩,⟨⟨bk1.2.2.1.2.2.2,(zu 61 0 [57,53,29] (by decide)),(zp false [18,24,51] [] 0 0 (by decide)),bk1.2.2.1.2.2.2⟩,⟨Z1076,(R (zp true [31,61] [32] 0 0 (by decide)) u126 126),Z1076,Z1076⟩,⟨Z1581,(zp true [22,26,31] [] 0 0 (by decide)),Z1581,Z1581⟩,⟨bk109.1.2.2.2.1,(zp false [29,57] [40] 1 0 (by decide)),bk109.1.2.2.2.1,bk109.1.2.2.2.1⟩⟩,⟨⟨Z352,(zb 13 4 (by decide)),(R (zp false [23,30,54] [] 0 0 (by decide)) u88 88),Z352⟩,⟨Z1165,(zp true [7,37,62] [] 0 0 (by decide)),Z1165,Z1165⟩,⟨Z1768,(R (zp true [28,31,61] [] 0 0 (by decide)) u126 126),Z1768,Z1768⟩,⟨bk113.1.2.1.2.2.1,(zp false [3,30,57] [] 0 0 (by decide)),bk113.1.2.1.2.2.1,bk113.1.2.1.2.2.1⟩⟩,⟨⟨(R Z511 u78 78),(zb 30 5 (by decide)),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1306,(R (zp true [13,26,38] [] 0 0 (by decide)) u78 78),Z1306,Z1306⟩,⟨Z1962,(zp false [3,17] [40] 1 0 (by decide)),Z1962,Z1962⟩,⟨Z2756,(zp false [5,51,53] [] 0 0 (by decide)),Z2756,Z2756⟩⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.1,bk113.2.2.2.2.1.2,(zp false [17,20,39] [] 0 0 (by decide)),bk65.1.2.2.1.2.1⟩,⟨Z908,(zb 61 2 (by decide)),Z908,Z908⟩,⟨Z1510,(R (zp true [19,25,41] [] 0 0 (by decide)) u84 84),Z1510,Z1510⟩,⟨Z2197,(zp false [18,57] [46] 0 1 (by decide)),Z2197,Z2197⟩⟩,⟨⟨Z267,(R u64 (zu 63 0 [62,61,31] (by decide)) 64),(zp false [18,51,54] [] 0 0 (by decide)),Z267⟩,⟨Z1102,(R (R (zp true [47,62] [16] 1 0 (by decide)) u48 48) u112 112),Z1102,Z1102⟩,⟨Z1599,(R (zp true [22,41,61] [] 0 0 (by decide)) u126 126),Z1599,Z1599⟩,⟨bk45.2.1.2.1.1,(zp false [54,57] [46] 0 1 (by decide)),bk45.2.1.2.1.1,bk45.2.1.2.1.1⟩⟩,⟨⟨(R u16 Z368 16),(zb 18 1 (by decide)),(zp false [24,29,57] [] 0 0 (by decide)),(R u16 Z368 16)⟩,⟨(R Z1195 u88 88),(R (R (zp true [11,14,47] [] 0 0 (by decide)) u48 48) u112 112),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨bk107.1.1.2.2.2.2,(R (zp true [31,41,61] [] 0 0 (by decide)) u126 126),bk107.1.1.2.2.2.2,bk107.1.1.2.2.2.2⟩,⟨bk113.2.1.2.2.1,(zp false [5,9,53] [] 0 0 (by decide)),bk113.2.1.2.2.1,bk113.2.1.2.2.1⟩⟩,⟨⟨bk107.1.1.1.2.2.2,(zb 38 1 (by decide)),bk107.1.1.1.2.2.2,bk107.1.1.1.2.2.2⟩,⟨(R u92 Z1335 92),(R (R (zp true [13,35,59] [] 0 0 (by decide)) u78 78) u124 124),(R u92 Z1335 92),(R u92 Z1335 92)⟩,⟨Z1988,(zp false [3,53] [46] 0 1 (by decide)),Z1988,Z1988⟩,⟨(R Z2786 u126 126),(zp false [6,20,29] [] 0 0 (by decide)),(R Z2786 u126 126),(R Z2786 u126 126)⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.1,(R (zl 57 1 [56,59,49,41,25] (by decide)) u124 124),(zp false [17,24,51] [] 0 0 (by decide)),bk65.2.1.1.2.1.1⟩,⟨Z960,(R (zp true [13,41] [32] 0 1 (by decide)) u78 78),Z960,Z960⟩,⟨Z1529,(R (zp true [19,37,55] [] 0 0 (by decide)) u84 84),Z1529,Z1529⟩,⟨bk107.1.2.2.2.2.1,(zp false [20,54] [46] 0 1 (by decide)),bk107.1.2.2.2.2.1,bk107.1.2.2.2.2.1⟩⟩,⟨⟨(R Z297 u78 78),(zb 0 4 (by decide)),(zp false [20,24,53] [] 0 0 (by decide)),(R Z297 u78 78)⟩,⟨Z1127,(zp true [7,14,21] [] 0 0 (by decide)),Z1127,Z1127⟩,⟨Z1615,(zp true [25,37,41] [] 0 0 (by decide)),Z1615,Z1615⟩,⟨bk49.1.1.2.2.2.2,(zp false [3,17,18] [] 0 0 (by decide)),bk49.1.1.2.2.2.2,bk49.1.1.2.2.2.2⟩⟩,⟨⟨Z406,(zb 23 0 (by decide)),(zp false [29,39,53] [] 0 0 (by decide)),Z406⟩,⟨Z1214,(R (R (R (zp true [11,47,61] [] 0 0 (by decide)) u48 48) u112 112) u126 126),Z1214,Z1214⟩,⟨Z1866,(R (R (zp true [35,47,62] [] 0 0 (by decide)) u48 48) u112 112),Z1866,Z1866⟩,⟨Z2653,(zp false [5,18,51] [] 0 0 (by decide)),Z2653,Z2653⟩⟩,⟨⟨bk109.1.1.1.1.2,(zb 42 3 (by decide)),bk109.1.1.1.1.2,bk109.1.1.1.1.2⟩,⟨Z1371,(R (zp true [14,19,22] [] 0 0 (by decide)) u84 84),Z1371,Z1371⟩,⟨Z2032,(zp false [6,18] [46] 0 1 (by decide)),Z2032,Z2032⟩,⟨Z2822,(zp false [6,53,54] [] 0 0 (by decide)),Z2822,Z2822⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.1,(R u64 (zu 55 0 [54,63,39] (by decide)) 64),(R (zp false [9,23,39] [] 0 0 (by decide)) u88 88),bk65.1.1.1.2.1⟩,⟨(R u16 Z778 16),(zb 53 2 (by decide)),(R u16 Z778 16),(R u16 Z778 16)⟩,⟨(R u92 (R Z1460 u84 84) 92),(R (zp true [14,26,61] [] 0 0 (by decide)) u126 126),(R u92 (R Z1460 u84 84) 92),(R u92 (R Z1460 u84 84) 92)⟩,⟨(R Z2075 u48 48),(zp false [9,53] [46] 0 1 (by decide)),(R Z2075 u48 48),(R Z2075 u48 48)⟩⟩,⟨⟨Z180,bk45.2.2.2.2.1.2,(zp false [18,20,39] [] 0 0 (by decide)),Z180⟩,⟨(R Z1013 u28 28),(R (R (zp true [25,47] [32] 0 1 (by decide)) u48 48) u112 112),(R Z1013 u28 28),(R Z1013 u28 28)⟩,⟨(R (R Z1569 u78 78) u126 126),(zp true [21,37,55] [] 0 0 (by decide)),(R (R Z1569 u78 78) u126 126),(R (R Z1569 u78 78) u126 126)⟩,⟨bk43.2.2.1.1.1,(zp false [29,33] [46] 0 1 (by decide)),bk43.2.2.1.1.1,bk43.2.2.1.1.1⟩⟩,⟨⟨Z335,(zb 9 3 (by decide)),(R (zp false [23,24,39] [] 0 0 (by decide)) u88 88),Z335⟩,⟨Z1153,(R (zp true [7,25,59] [] 0 0 (by decide)) u124 124),Z1153,Z1153⟩,⟨(R u49 bk1.2.1.2.2.1.1 49),(R (R (zp true [26,35,47] [] 0 0 (by decide)) u48 48) u112 112),(R u49 bk1.2.1.2.2.1.1 49),(R u49 bk1.2.1.2.2.1.1 49)⟩,⟨bk49.1.2.2.1.1,(R (zp false [3,23,53] [] 0 0 (by decide)) u88 88),bk49.1.2.2.1.1,bk49.1.2.2.1.1⟩⟩,⟨⟨Z485,(zb 28 1 (by decide)),Z485,Z485⟩,⟨Z1280,(R (zp true [13,22,55] [] 0 0 (by decide)) u78 78),Z1280,Z1280⟩,⟨bk45.1.2.1.1.1,(R (zp true [41,55,61] [] 0 0 (by decide)) u126 126),bk45.1.2.1.1.1,bk45.1.2.1.1.1⟩,⟨bk113.2.2.1.2.2.2,(zp false [5,24,51] [] 0 0 (by decide)),bk113.2.2.1.2.2.2,bk113.2.2.1.2.2.2⟩⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.2,(zu 55 1 [53,51,39] (by decide)),(zp false [17,18,20] [] 0 0 (by decide)),bk1.1.2.1.1.2.2⟩,⟨(R u113 bk65.1.2.2.2.2.1 113),(zb 59 0 (by decide)),(R u113 bk65.1.2.2.2.2.1 113),(R u113 bk65.1.2.2.2.2.1 113)⟩,⟨Z1494,(R (R (R (zp true [14,47,61] [] 0 0 (by decide)) u48 48) u112 112) u126 126),Z1494,Z1494⟩,⟨(R u45 bk43.1.2.1.1.2.1 45),(zp false [17,54] [40] 1 0 (by decide)),(R u45 bk43.1.2.1.1.2.1 45),(R u45 bk43.1.2.1.1.2.1 45)⟩⟩,⟨⟨bk65.2.2.1.2.1.1,(zl 62 0 [60,58,54,46,30] (by decide)),(zp false [18,29,51] [] 0 0 (by decide)),bk65.2.2.1.2.1.1⟩,⟨Z1089,(R (R (zp true [38,47] [32] 0 1 (by decide)) u48 48) u112 112),Z1089,Z1089⟩,⟨Z1585,(zp true [22,28,31] [] 0 0 (by decide)),Z1585,Z1585⟩,⟨bk109.2.1.1.2.2.2,(zp false [30,53] [46] 0 1 (by decide)),bk109.2.1.1.2.2.2,bk109.2.1.1.2.2.2⟩⟩,⟨⟨Z356,(zb 14 2 (by decide)),(R (zp false [23,39,51] [] 0 0 (by decide)) u88 88),Z356⟩,⟨Z1172,(R (zp true [7,41,59] [] 0 0 (by decide)) u124 124),Z1172,Z1172⟩,⟨Z1774,(R (R (zp true [28,38,47] [] 0 0 (by decide)) u48 48) u112 112),Z1774,Z1774⟩,⟨bk113.2.1.1.1.1,(zp false [3,39,54] [] 0 0 (by decide)),bk113.2.1.1.1.1,bk113.2.1.1.1.1⟩⟩,⟨⟨bk43.1.1.1.1.2.2,(zb 33 1 (by decide)),bk43.1.1.1.1.2.2,bk43.1.1.1.1.2.2⟩,⟨Z1314,(R (zp true [13,28,41] [] 0 0 (by decide)) u78 78),Z1314,Z1314⟩,⟨Z1972,(zp false [3,20] [46] 0 1 (by decide)),Z1972,Z1972⟩,⟨Z2763,(zp false [6,9,57] [] 0 0 (by decide)),Z2763,Z2763⟩⟩⟩,⟨⟨⟨bk65.1.2.2.2.1.1,(zu 57 0 [56,41,25] (by decide)),(zp false [17,20,57] [] 0 0 (by decide)),bk65.1.2.2.2.1.1⟩,⟨(R Z930 u84 84),(zb 62 1 (by decide)),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z1516,(R (R (R (zp true [19,26,47] [] 0 0 (by decide)) u48 48) u84 84) u112 112),Z1516,Z1516⟩,⟨Z2202,(zp false [20,24] [40] 1 0 (by decide)),Z2202,Z2202⟩⟩,⟨⟨Z272,(R u64 (zu 63 0 [61,59,55] (by decide)) 64),(R (zp false [20,23,29] [] 0 0 (by decide)) u88 88),Z272⟩,⟨Z1106,(zp true [7,11,55] [] 0 0 (by decide)),Z1106,Z1106⟩,⟨Z1603,(R (R (zp true [22,47,62] [] 0 0 (by decide)) u48 48) u112 112),Z1603,Z1603⟩,⟨(R u45 bk43.2.2.1.1.2.2 45),(R (zp false [3,5,23] [] 0 0 (by decide)) u88 88),(R u45 bk43.2.2.1.1.2.2 45),(R u45 bk43.2.2.1.1.2.2 45)⟩⟩,⟨⟨Z372,(zb 18 5 (by decide)),(zp false [24,53,57] [] 0 0 (by decide)),Z372⟩,⟨(R Z1199 u88 88),(R (R (zp true [11,22,47] [] 0 0 (by decide)) u48 48) u112 112),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z1840,(R (R (zp true [31,47,62] [] 0 0 (by decide)) u48 48) u112 112),Z1840,Z1840⟩,⟨bk113.2.1.1.1.2.2,(R (zp false [5,17,23] [] 0 0 (by decide)) u88 88),bk113.2.1.1.1.2.2,bk113.2.1.1.1.2.2⟩⟩,⟨⟨(R u92 Z594 92),(zb 39 1 (by decide)),(R u92 Z594 92),(R u92 Z594 92)⟩,⟨(R u92 Z1344 92),(R (R (R (zp true [13,38,47] [] 0 0 (by decide)) u48 48) u78 78) u112 112),(R u92 Z1344 92),(R u92 Z1344 92)⟩,⟨Z1992,(zp false [5,17] [40] 1 0 (by decide)),Z1992,Z1992⟩,⟨Z2801,(R (zp false [6,23,39] [] 0 0 (by decide)) u88 88),Z2801,Z2801⟩⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.2,bk43.2.2.2.2.1.2,(zp false [17,29,33] [] 0 0 (by decide)),bk65.2.1.1.1.2.2⟩,⟨Z981,(R (R (zp true [13,61] [32] 0 1 (by decide)) u78 78) u126 126),Z981,Z981⟩,⟨Z1535,(R (R (R (R (zp true [19,47,59] [] 0 0 (by decide)) u48 48) u84 84) u112 112) u124 124),Z1535,Z1535⟩,⟨bk107.1.2.2.2.1.1,(R (zp false [23,29] [46] 0 1 (by decide)) u88 88),bk107.1.2.2.2.1.1,bk107.1.2.2.2.1.1⟩⟩,⟨⟨Z304,(m.conC 10 (by decide)),(zp false [20,29,51] [] 0 0 (by decide)),Z304⟩,⟨Z1131,(zp true [7,14,55] [] 0 0 (by decide)),Z1131,Z1131⟩,⟨Z1619,(zp true [25,41,55] [] 0 0 (by decide)),Z1619,Z1619⟩,⟨bk113.1.1.1.2.2.2,(zp false [3,17,39] [] 0 0 (by decide)),bk113.1.1.1.2.2.2,bk113.1.1.1.2.2.2⟩⟩,⟨⟨bk65.2.2.2.2.1.2,(zb 24 0 (by decide)),(zp false [29,51,57] [] 0 0 (by decide)),bk65.2.2.2.2.1.2⟩,⟨Z1222,(R (R (R (zp true [13,14,47] [] 0 0 (by decide)) u48 48) u78 78) u112 112),Z1222,Z1222⟩,⟨Z1875,(R (R (zp true [37,47,55] [] 0 0 (by decide)) u48 48) u112 112),Z1875,Z1875⟩,⟨(R Z2675 u124 124),(zp false [5,20,24] [] 0 0 (by decide)),(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨(R Z665 u78 78),(zb 44 2 (by decide)),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨(R Z1383 u28 28),(R (zp true [14,19,38] [] 0 0 (by decide)) u84 84),(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨Z2046,(zp false [6,29] [40] 1 0 (by decide)),Z2046,Z2046⟩,⟨Z2831,(zp false [9,17,24] [] 0 0 (by decide)),Z2831,Z2831⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.1,(zu 55 0 [53,51,39] (by decide)),(zp false [9,24,30] [] 0 0 (by decide)),bk65.1.1.2.1.2.1⟩,⟨(R u16 Z783 16),(zb 54 0 (by decide)),(R u16 Z783 16),(R u16 Z783 16)⟩,⟨(R (R u92 (R Z1464 u84 84) 92) u124 124),(R (zp true [14,28,61] [] 0 0 (by decide)) u126 126),(R (R u92 (R Z1464 u84 84) 92) u124 124),(R (R u92 (R Z1464 u84 84) 92) u124 124)⟩,⟨Z2081,(zp false [17,20] [46] 0 1 (by decide)),Z2081,Z2081⟩⟩,⟨⟨(R Z190 u84 84),bk109.2.2.2.2.1,(R (zp false [18,23,29] [] 0 0 (by decide)) u88 88),(R Z190 u84 84)⟩,⟨Z1057,(R (R (zp true [26,47] [32] 0 0 (by decide)) u48 48) u112 112),Z1057,Z1057⟩,⟨Z1573,(R (R (R (zp true [21,47,59] [] 0 0 (by decide)) u48 48) u112 112) u124 124),Z1573,Z1573⟩,⟨(R (R Z2294 u112 112) u124 124),(zp false [29,51] [46] 0 1 (by decide)),(R (R Z2294 u112 112) u124 124),(R (R Z2294 u112 112) u124 124)⟩⟩,⟨⟨Z343,(zb 11 2 (by decide)),(R (zp false [23,29,30] [] 0 0 (by decide)) u88 88),Z343⟩,⟨Z1157,(R (R (zp true [7,31,47] [] 0 0 (by decide)) u48 48) u112 112),Z1157,Z1157⟩,⟨Z1731,(R (R (zp true [26,47,55] [] 0 0 (by decide)) u48 48) u112 112),Z1731,Z1731⟩,⟨bk49.1.2.2.1.2.2,(zp false [3,29,30] [] 0 0 (by decide)),bk49.1.2.2.1.2.2,bk49.1.2.2.1.2.2⟩⟩,⟨⟨Z500,(zb 28 5 (by decide)),Z500,Z500⟩,⟨Z1287,(R (zp true [13,25,28] [] 0 0 (by decide)) u78 78),Z1287,Z1287⟩,⟨bk109.1.1.2.2.2.2,(R (R (R (R (zp true [47,59,61] [] 0 0 (by decide)) u48 48) u112 112) u124 124) u126 126),bk109.1.1.2.2.2.2,bk109.1.1.2.2.2.2⟩,⟨Z2731,(zp false [5,29,39] [] 0 0 (by decide)),Z2731,Z2731⟩⟩⟩,⟨⟨⟨bk1.1.2.2.1.1,(R (R (zl 55 1 [54,51,63,39,23] (by decide)) u88 88) u128 128),(zp false [17,18,30] [] 0 0 (by decide)),bk1.1.2.2.1.1⟩,⟨Z894,(zb 59 3 (by decide)),Z894,Z894⟩,⟨Z1498,(R (zp true [19,21,41] [] 0 0 (by decide)) u84 84),Z1498,Z1498⟩,⟨(R u109 bk107.1.2.1.2.1.2 109),(zp false [18,20] [46] 0 1 (by decide)),(R u109 bk107.1.2.1.2.1.2 109),(R u109 bk107.1.2.1.2.1.2 109)⟩⟩,⟨⟨bk65.2.1.2.2.2.2,(zu 62 1 [58,54,30] (by decide)),(zp false [18,30,51] [] 0 0 (by decide)),bk65.2.1.2.2.2.2⟩,⟨Z1094,(R (R (zp true [47,55] [32] 0 1 (by decide)) u48 48) u112 112),Z1094,Z1094⟩,⟨Z1589,(R (R (zp true [22,31,47] [] 0 0 (by decide)) u48 48) u112 112),Z1589,Z1589⟩,⟨bk109.1.2.1.2.2.1,(zp false [33,53] [46] 0 1 (by decide)),bk109.1.2.1.2.2.1,bk109.1.2.1.2.2.1⟩⟩,⟨⟨Z360,(zb 15 4 (by decide)),(R (zp false [23,51,53] [] 0 0 (by decide)) u88 88),Z360⟩,⟨Z1187,(R (R (zp true [7,47,62] [] 0 0 (by decide)) u48 48) u112 112),Z1187,Z1187⟩,⟨Z1780,(R (R (R (zp true [28,47,61] [] 0 0 (by decide)) u48 48) u112 112) u126 126),Z1780,Z1780⟩,⟨Z2575,(R (zp false [5,6,23] [] 0 0 (by decide)) u88 88),Z2575,Z2575⟩⟩,⟨⟨bk107.1.1.1.2.1.1,(zb 33 5 (by decide)),bk107.1.1.1.2.1.1,bk107.1.1.1.2.1.1⟩,⟨Z1324,(R (R (zp true [13,28,61] [] 0 0 (by decide)) u78 78) u126 126),Z1324,Z1324⟩,⟨Z1979,(zp false [3,29] [46] 0 1 (by decide)),Z1979,Z1979⟩,⟨Z2773,(zp false [6,17,29] [] 0 0 (by decide)),Z2773,Z2773⟩⟩⟩,⟨⟨⟨bk1.2.1.2.1.2.2,(zu 57 0 [61,41,25] (by decide)),(R (zp false [17,23,33] [] 0 0 (by decide)) u88 88),bk1.2.1.2.1.2.2⟩,⟨Z934,(R (R (zp true [7,47] [16] 1 0 (by decide)) u48 48) u112 112),Z934,Z934⟩,⟨Z1520,(R (zp true [19,31,38] [] 0 0 (by decide)) u84 84),Z1520,Z1520⟩,⟨Z2206,(zp false [20,30] [46] 0 1 (by decide)),Z2206,Z2206⟩⟩,⟨⟨Z283,(R u64 (R (zl 63 0 [62,61,59,47,31] (by decide)) u48 48) 64),(R (zp false [20,23,51] [] 0 0 (by decide)) u88 88),Z283⟩,⟨Z1110,(R (zp true [7,13,31] [] 0 0 (by decide)) u78 78),Z1110,Z1110⟩,⟨Z1607,(R (zp true [25,28,59] [] 0 0 (by decide)) u124 124),Z1607,Z1607⟩,⟨(R u109 bk107.2.2.1.2.1.1 109),(zp false [3,5,53] [] 0 0 (by decide)),(R u109 bk107.2.2.1.2.1.1 109),(R u109 bk107.2.2.1.2.1.1 109)⟩⟩,⟨⟨Z386,(zb 20 2 (by decide)),(zp false [29,30,54] [] 0 0 (by decide)),Z386⟩,⟨Z1205,(R (R (zp true [11,31,47] [] 0 0 (by decide)) u48 48) u112 112),Z1205,Z1205⟩,⟨Z1850,(R (R (zp true [35,37,47] [] 0 0 (by decide)) u48 48) u112 112),Z1850,Z1850⟩,⟨Z2628,(zp false [5,17,39] [] 0 0 (by decide)),Z2628,Z2628⟩⟩,⟨⟨(R u92 Z607 92),(zb 41 1 (by decide)),(R u92 Z607 92),(R u92 Z607 92)⟩,⟨(R u92 Z1348 92),(R (R (R (zp true [13,47,55] [] 0 0 (by decide)) u48 48) u78 78) u112 112),(R u92 Z1348 92),(R u92 Z1348 92)⟩,⟨Z1996,(zp false [5,20] [40] 1 0 (by decide)),Z1996,Z1996⟩,⟨Z2810,(zp false [6,29,33] [] 0 0 (by decide)),Z2810,Z2810⟩⟩⟩,⟨⟨⟨Z158,bk107.2.2.2.1.1,(zp false [17,29,54] [] 0 0 (by decide)),Z158⟩,⟨(R Z986 u84 84),(R (R (zp true [14,47] [32] 0 1 (by decide)) u48 48) u112 112),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1539,(R (R (zp true [21,22,47] [] 0 0 (by decide)) u48 48) u112 112),Z1539,Z1539⟩,⟨bk107.2.1.1.1.2.2,(R (zp false [23,51] [46] 0 1 (by decide)) u88 88),bk107.2.1.1.1.2.2,bk107.2.1.1.1.2.2⟩⟩,⟨⟨Z310,(zb 3 4 (by decide)),(zp false [20,30,51] [] 0 0 (by decide)),Z310⟩,⟨Z1141,(R (R (R (zp true [7,19,47] [] 0 0 (by decide)) u48 48) u84 84) u112 112),Z1141,Z1141⟩,⟨Z1624,(R (R (R (zp true [25,47,61] [] 0 0 (by decide)) u48 48) u112 112) u126 126),Z1624,Z1624⟩,⟨bk113.1.1.2.2.1,(zp false [3,18,39] [] 0 0 (by decide)),bk113.1.1.2.2.1,bk113.1.1.2.2.1⟩⟩,⟨⟨Z459,(zb 25 0 (by decide)),(zp false [30,51,57] [] 0 0 (by decide)),Z459⟩,⟨Z1226,(R (R (zp true [13,19,25] [] 0 0 (by decide)) u78 78) u84 84),Z1226,Z1226⟩,⟨Z1880,(R (R (zp true [37,59,61] [] 0 0 (by decide)) u124 124) u126 126),Z1880,Z1880⟩,⟨(R (R Z2679 u84 84) u124 124),(zp false [5,20,51] [] 0 0 (by decide)),(R (R Z2679 u84 84) u124 124),(R (R Z2679 u84 84) u124 124)⟩⟩,⟨⟨Z688,(zb 48 0 (by decide)),Z688,Z688⟩,⟨(R u92 Z1389 92),(R (R (zp true [14,21,47] [] 0 0 (by decide)) u48 48) u112 112),(R u92 Z1389 92),(R u92 Z1389 92)⟩,⟨Z2050,(zp false [6,53] [46] 0 1 (by decide)),Z2050,Z2050⟩,⟨Z2836,(zp false [9,17,53] [] 0 0 (by decide)),Z2836,Z2836⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.2.2.1,(zu 55 0 [54,53,51] (by decide)),(R (zp false [9,20,23] [] 0 0 (by decide)) u88 88),bk1.1.1.1.2.2.1⟩,⟨Z764,(zb 51 0 (by decide)),Z764,Z764⟩,⟨Z1397,(R (R (zp true [14,22,47] [] 0 0 (by decide)) u48 48) u112 112),Z1397,Z1397⟩,⟨Z2059,(R (zp false [9,23] [40] 0 0 (by decide)) u88 88),Z2059,Z2059⟩⟩,⟨⟨Z164,(R (zl 58 1 [59,56,62,50,26] (by decide)) u124 124),(zp false [17,51,53] [] 0 0 (by decide)),Z164⟩,⟨Z995,(R (R (zp true [21,47] [32] 0 1 (by decide)) u48 48) u112 112),Z995,Z995⟩,⟨Z1546,(R (R (zp true [21,26,47] [] 0 0 (by decide)) u48 48) u112 112),Z1546,Z1546⟩,⟨bk107.2.1.1.2.1.2,(zp false [24,29] [46] 0 1 (by decide)),bk107.2.1.1.2.1.2,bk107.2.1.1.2.1.2⟩⟩,⟨⟨Z328,(zb 5 3 (by decide)),(zp false [20,39,57] [] 0 0 (by decide)),Z328⟩,⟨Z1146,(R (R (zp true [7,22,47] [] 0 0 (by decide)) u48 48) u112 112),Z1146,Z1146⟩,⟨(R u64 Z1634 64),(R (R (zp true [26,28,47] [] 0 0 (by decide)) u48 48) u112 112),(R u64 Z1634 64),(R u64 Z1634 64)⟩,⟨bk113.1.1.2.2.2.1,(zp false [3,20,30] [] 0 0 (by decide)),bk113.1.1.2.2.2.1,bk113.1.1.2.2.2.1⟩⟩,⟨⟨Z476,(zb 26 0 (by decide)),(zp false [51,54,57] [] 0 0 (by decide)),Z476⟩,⟨Z1261,(R (R (R (zp true [13,19,61] [] 0 0 (by decide)) u78 78) u84 84) u126 126),Z1261,Z1261⟩,⟨Z1885,(R (R (zp true [38,47,62] [] 0 0 (by decide)) u48 48) u112 112),Z1885,Z1885⟩,⟨bk49.2.1.2.2.2.2,(R (zp false [5,23,30] [] 0 0 (by decide)) u88 88),bk49.2.1.2.2.2.2,bk49.2.1.2.2.2.2⟩⟩⟩,⟨⟨⟨bk65.1.1.2.2.1.1,(R u64 (zu 55 0 [51,63,39] (by decide)) 64),(zp false [9,29,51] [] 0 0 (by decide)),bk65.1.1.2.2.1.1⟩,⟨(R u16 Z794 16),(zb 54 5 (by decide)),(R u16 Z794 16),(R u16 Z794 16)⟩,⟨Z1471,(R (zp true [14,31,61] [] 0 0 (by decide)) u126 126),Z1471,Z1471⟩,⟨Z2091,(zp false [17,29] [46] 0 1 (by decide)),Z2091,Z2091⟩⟩,⟨⟨bk1.2.2.1.2.1.2,(R u64 (zu 61 0 [63,57,53] (by decide)) 64),(R (zp false [18,23,57] [] 0 0 (by decide)) u88 88),bk1.2.2.1.2.1.2⟩,⟨Z1070,(R (R (zp true [31,47] [16] 1 0 (by decide)) u48 48) u112 112),Z1070,Z1070⟩,⟨Z1578,(R (R (zp true [22,25,47] [] 0 0 (by decide)) u48 48) u112 112),Z1578,Z1578⟩,⟨(R u45 Z2312 45),(zp false [29,54] [40] 1 0 (by decide)),(R u45 Z2312 45),(R u45 Z2312 45)⟩⟩,⟨⟨Z349,(zb 13 1 (by decide)),(R (zp false [23,29,54] [] 0 0 (by decide)) u88 88),Z349⟩,⟨Z1162,(R (R (zp true [7,37,47] [] 0 0 (by decide)) u48 48) u112 112),Z1162,Z1162⟩,⟨Z1754,(R (zp true [26,55,61] [] 0 0 (by decide)) u126 126),Z1754,Z1754⟩,⟨bk113.1.2.2.1.1,(zp false [3,29,54] [] 0 0 (by decide)),bk113.1.2.2.1.1,bk113.1.2.2.1.1⟩⟩,⟨⟨(R Z508 u78 78),(zb 30 0 (by decide)),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1302,(R (zp true [13,25,62] [] 0 0 (by decide)) u78 78),Z1302,Z1302⟩,⟨Z1955,(zp false [3,5] [46] 0 1 (by decide)),Z1955,Z1955⟩,⟨Z2749,(zp false [5,30,53] [] 0 0 (by decide)),Z2749,Z2749⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.1,bk113.2.2.2.2.1.1,(zp false [17,20,24] [] 0 0 (by decide)),bk65.1.2.1.2.2.1⟩,⟨Z905,(zb 61 0 (by decide)),Z905,Z905⟩,⟨Z1506,(R (R (R (zp true [19,22,47] [] 0 0 (by decide)) u48 48) u84 84) u112 112),Z1506,Z1506⟩,⟨Z2177,(zp false [18,51] [46] 0 1 (by decide)),Z2177,Z2177⟩⟩,⟨⟨Z262,(zl 62 1 [60,58,54,46,30] (by decide)),(zp false [18,39,54] [] 0 0 (by decide)),Z262⟩,⟨Z1099,(R (R (R (zp true [47,61] [16] 1 0 (by decide)) u48 48) u112 112) u126 126),Z1099,Z1099⟩,⟨Z1594,(zp true [22,38,55] [] 0 0 (by decide)),Z1594,Z1594⟩,⟨bk45.2.1.2.2.1,(zp false [51,57] [40] 1 0 (by decide)),bk45.2.1.2.2.1,bk45.2.1.2.2.1⟩⟩,⟨⟨Z365,(zb 17 4 (by decide)),(zp false [24,29,30] [] 0 0 (by decide)),Z365⟩,⟨Z1192,(R (R (zp true [11,13,19] [] 0 0 (by decide)) u78 78) u84 84),Z1192,Z1192⟩,⟨bk107.1.1.2.1.2.2,(R (R (zp true [31,38,47] [] 0 0 (by decide)) u48 48) u112 112),bk107.1.1.2.1.2.2,bk107.1.1.2.1.2.2⟩,⟨bk49.2.1.1.2.1,(R (zp false [5,9,23] [] 0 0 (by decide)) u88 88),bk49.2.1.1.2.1,bk49.2.1.1.2.1⟩⟩,⟨⟨bk107.1.1.2.1.2.1,(zb 37 1 (by decide)),bk107.1.1.2.1.2.1,bk107.1.1.2.1.2.1⟩,⟨(R Z1330 u28 28),(R (zp true [13,35,37] [] 0 0 (by decide)) u78 78),(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨Z1985,(zp false [3,39] [46] 0 1 (by decide)),Z1985,Z1985⟩,⟨Z2783,(zp false [6,18,53] [] 0 0 (by decide)),Z2783,Z2783⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.2,(R (R (zl 57 1 [56,59,61,49,41] (by decide)) u124 124) u126 126),(R (zp false [17,23,57] [] 0 0 (by decide)) u88 88),bk65.2.1.1.2.2.2⟩,⟨Z957,(R (zp true [11,61] [32] 0 0 (by decide)) u126 126),Z957,Z957⟩,⟨Z1526,(R (R (R (zp true [19,35,47] [] 0 0 (by decide)) u48 48) u84 84) u112 112),Z1526,Z1526⟩,⟨bk43.1.2.1.2.2.1,(zp false [20,53] [40] 1 0 (by decide)),bk43.1.2.1.2.2.1,bk43.1.2.1.2.2.1⟩⟩,⟨⟨(R Z294 u78 78),(m.conC 2 (by decide)),(zp false [20,24,30] [] 0 0 (by decide)),(R Z294 u78 78)⟩,⟨Z1115,(R (R (zp true [7,13,61] [] 0 0 (by decide)) u78 78) u126 126),Z1115,Z1115⟩,⟨Z1612,(R (R (zp true [25,35,47] [] 0 0 (by decide)) u48 48) u112 112),Z1612,Z1612⟩,⟨bk49.1.1.1.1.2.1,(zp false [3,6,39] [] 0 0 (by decide)),bk49.1.1.1.1.2.1,bk49.1.1.1.1.2.1⟩⟩,⟨⟨(R (R Z403 u80 80) u88 88),(zb 22 1 (by decide)),(zp false [29,33,54] [] 0 0 (by decide)),(R (R Z403 u80 80) u88 88)⟩,⟨Z1211,(R (R (zp true [11,41,47] [] 0 0 (by decide)) u48 48) u112 112),Z1211,Z1211⟩,⟨Z1859,(R (R (zp true [35,47,55] [] 0 0 (by decide)) u48 48) u112 112),Z1859,Z1859⟩,⟨Z2648,(zp false [5,18,20] [] 0 0 (by decide)),Z2648,Z2648⟩⟩,⟨⟨bk45.1.1.1.1.2.1,(zb 42 0 (by decide)),bk45.1.1.1.1.2.1,bk45.1.1.1.1.2.1⟩,⟨Z1353,(R (R (zp true [13,55,61] [] 0 0 (by decide)) u78 78) u126 126),Z1353,Z1353⟩,⟨Z2021,(zp false [5,53] [46] 0 1 (by decide)),Z2021,Z2021⟩,⟨Z2818,(zp false [6,29,57] [] 0 0 (by decide)),Z2818,Z2818⟩⟩⟩⟩,⟨⟨⟨⟨bk1.1.1.2.2.1.2,(R u64 (zu 55 0 [54,51,63] (by decide)) 64),(zp false [9,20,57] [] 0 0 (by decide)),bk1.1.1.2.2.1.2⟩,⟨(R Z774 u80 80),(zb 51 5 (by decide)),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u92 Z1442 92),(zp true [14,26,28] [] 0 0 (by decide)),(R u92 Z1442 92),(R u92 Z1442 92)⟩,⟨Z2068,(zp false [9,29] [46] 0 1 (by decide)),Z2068,Z2068⟩⟩,⟨⟨Z172,(m.sepC 60 (by decide)),(zp false [18,20,24] [] 0 0 (by decide)),Z172⟩,⟨Z1002,(R (R (zp true [22,47] [32] 0 1 (by decide)) u48 48) u112 112),Z1002,Z1002⟩,⟨(R Z1566 u78 78),(zp true [21,35,37] [] 0 0 (by decide)),(R Z1566 u78 78),(R Z1566 u78 78)⟩,⟨bk43.2.1.2.1.1,(zp false [24,57] [46] 0 1 (by decide)),bk43.2.1.2.1.1,bk43.2.1.2.1.1⟩⟩,⟨⟨Z332,(zb 6 2 (by decide)),(zp false [20,53,57] [] 0 0 (by decide)),Z332⟩,⟨Z1150,(zp true [7,25,31] [] 0 0 (by decide)),Z1150,Z1150⟩,⟨(R u64 (R u16 Z1645 16) 64),(R (R (zp true [26,31,47] [] 0 0 (by decide)) u48 48) u112 112),(R u64 (R u16 Z1645 16) 64),(R u64 (R u16 Z1645 16) 64)⟩,⟨(R u113 Z2521 113),(R (zp false [3,23,30] [] 0 0 (by decide)) u88 88),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z481,(zb 26 4 (by decide)),Z481,Z481⟩,⟨Z1276,(R (zp true [13,22,26] [] 0 0 (by decide)) u78 78),Z1276,Z1276⟩,⟨Z1889,(R (R (R (zp true [41,47,61] [] 0 0 (by decide)) u48 48) u112 112) u126 126),Z1889,Z1889⟩,⟨bk113.2.2.1.1.2.2,(R (zp false [5,23,53] [] 0 0 (by decide)) u88 88),bk113.2.2.1.1.2.2,bk113.2.2.1.1.2.2⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(zu 55 1 [54,53,51] (by decide)),(zp false [9,30,57] [] 0 0 (by decide)),(R u65 Z34 65)⟩,⟨(R u49 bk1.1.2.2.2.2.2 49),(zb 57 3 (by decide)),(R u49 bk1.1.2.2.2.2.2 49),(R u49 bk1.1.2.2.2.2.2 49)⟩,⟨Z1489,(R (R (zp true [14,41,47] [] 0 0 (by decide)) u48 48) u112 112),Z1489,Z1489⟩,⟨(R Z2099 u112 112),(zp false [17,51] [40] 1 0 (by decide)),(R Z2099 u112 112),(R Z2099 u112 112)⟩⟩,⟨⟨bk65.2.2.1.2.1.2,(zl 61 0 [60,57,53,45,29] (by decide)),(zp false [18,29,30] [] 0 0 (by decide)),bk65.2.2.1.2.1.2⟩,⟨Z1077,(zp true [31,62] [32] 0 1 (by decide)),Z1077,Z1077⟩,⟨Z1582,(R (R (zp true [22,26,47] [] 0 0 (by decide)) u48 48) u112 112),Z1582,Z1582⟩,⟨bk109.2.1.1.1.1,(zp false [29,57] [46] 0 0 (by decide)),bk109.2.1.1.1.1,bk109.2.1.1.1.1⟩⟩,⟨⟨Z353,(zb 13 5 (by decide)),(R (zp false [23,30,57] [] 0 0 (by decide)) u88 88),Z353⟩,⟨Z1166,(R (R (zp true [7,38,47] [] 0 0 (by decide)) u48 48) u112 112),Z1166,Z1166⟩,⟨Z1769,(zp true [28,31,62] [] 0 0 (by decide)),Z1769,Z1769⟩,⟨bk113.1.2.2.2.2.1,(zp false [3,33,39] [] 0 0 (by decide)),bk113.1.2.2.2.2.1,bk113.1.2.2.2.2.1⟩⟩,⟨⟨Z512,(m.conC 5 (by decide)),Z512,Z512⟩,⟨Z1307,(R (R (R (zp true [13,26,47] [] 0 0 (by decide)) u48 48) u78 78) u112 112),Z1307,Z1307⟩,⟨Z1965,(zp false [3,17] [46] 0 1 (by decide)),Z1965,Z1965⟩,⟨Z2757,(zp false [5,51,57] [] 0 0 (by decide)),Z2757,Z2757⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.2,bk113.2.2.2.2.2.2,(zp false [17,20,51] [] 0 0 (by decide)),bk65.1.2.1.2.2.2⟩,⟨Z926,(zb 61 4 (by decide)),Z926,Z926⟩,⟨Z1513,(R (R (R (zp true [19,25,47] [] 0 0 (by decide)) u48 48) u84 84) u112 112),Z1513,Z1513⟩,⟨Z2199,(R (zp false [20,23] [40] 0 0 (by decide)) u88 88),Z2199,Z2199⟩⟩,⟨⟨Z268,(R u64 (zu 63 0 [62,59,55] (by decide)) 64),(zp false [18,51,57] [] 0 0 (by decide)),Z268⟩,⟨Z1103,(R (R (zp true [47,62] [32] 0 1 (by decide)) u48 48) u112 112),Z1103,Z1103⟩,⟨Z1600,(R (R (zp true [22,47,55] [] 0 0 (by decide)) u48 48) u112 112),Z1600,Z1600⟩,⟨bk45.2.2.1.2.1,(zp false [3,5,6] [] 0 0 (by decide)),bk45.2.2.1.2.1,bk45.2.2.1.2.1⟩⟩,⟨⟨Z369,(zb 18 2 (by decide)),(zp false [24,39,51] [] 0 0 (by decide)),Z369⟩,⟨(R Z1196 u88 88),(R (zp true [11,19,25] [] 0 0 (by decide)) u84 84),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨bk107.1.1.2.2.2.1,(R (R (zp true [31,47,55] [] 0 0 (by decide)) u48 48) u112 112),bk107.1.1.2.2.2.1,bk107.1.1.2.2.2.1⟩,⟨bk113.2.1.2.1.2.1,(zp false [5,9,57] [] 0 0 (by decide)),bk113.2.1.2.1.2.1,bk113.2.1.2.1.2.1⟩⟩,⟨⟨Z565,(zb 38 2 (by decide)),Z565,Z565⟩,⟨(R u92 Z1336 92),(R (zp true [13,37,41] [] 0 0 (by decide)) u78 78),(R u92 Z1336 92),(R u92 Z1336 92)⟩,⟨Z1989,(zp false [3,57] [46] 0 1 (by decide)),Z1989,Z1989⟩,⟨Z2787,(zp false [6,20,51] [] 0 0 (by decide)),Z2787,Z2787⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.2,(R (zl 57 1 [56,61,49,41,25] (by decide)) u126 126),(zp false [17,24,53] [] 0 0 (by decide)),bk65.2.1.1.2.1.2⟩,⟨Z962,(R (R (R (zp true [13,47] [16] 1 0 (by decide)) u48 48) u78 78) u112 112),Z962,Z962⟩,⟨Z1531,(R (R (R (zp true [19,38,47] [] 0 0 (by decide)) u48 48) u84 84) u112 112),Z1531,Z1531⟩,⟨bk107.1.2.2.2.2.2,(zp false [20,57] [40] 1 0 (by decide)),bk107.1.2.2.2.2.2,bk107.1.2.2.2.2.2⟩⟩,⟨⟨(R Z298 u78 78),(m.conC 4 (by decide)),(zp false [20,29,30] [] 0 0 (by decide)),(R Z298 u78 78)⟩,⟨Z1128,(zp true [7,14,25] [] 0 0 (by decide)),Z1128,Z1128⟩,⟨Z1616,(R (R (zp true [25,37,47] [] 0 0 (by decide)) u48 48) u112 112),Z1616,Z1616⟩,⟨(R u49 Z2505 49),(zp false [3,17,20] [] 0 0 (by decide)),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨bk1.2.2.2.2.1.2,(zb 23 1 (by decide)),(zp false [29,39,54] [] 0 0 (by decide)),bk1.2.2.2.2.1.2⟩,⟨Z1217,(R (R (zp true [11,47,62] [] 0 0 (by decide)) u48 48) u112 112),Z1217,Z1217⟩,⟨Z1869,(R (R (zp true [37,38,47] [] 0 0 (by decide)) u48 48) u112 112),Z1869,Z1869⟩,⟨Z2654,(zp false [5,18,53] [] 0 0 (by decide)),Z2654,Z2654⟩⟩,⟨⟨bk109.1.1.1.1.1,(zb 42 4 (by decide)),bk109.1.1.1.1.1,bk109.1.1.1.1.1⟩,⟨Z1378,(R (zp true [14,19,25] [] 0 0 (by decide)) u84 84),Z1378,Z1378⟩,⟨Z2038,(zp false [6,20] [40] 1 0 (by decide)),Z2038,Z2038⟩,⟨Z2823,(zp false [9,17,18] [] 0 0 (by decide)),Z2823,Z2823⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.1,(R u64 (zu 55 0 [54,63,23] (by decide)) 64),(R (zp false [9,23,53] [] 0 0 (by decide)) u88 88),bk65.1.1.1.2.2.1⟩,⟨(R u16 Z779 16),(zb 53 3 (by decide)),(R u16 Z779 16),(R u16 Z779 16)⟩,⟨(R (R u92 (R Z1461 u84 84) 92) u124 124),(zp true [14,26,62] [] 0 0 (by decide)),(R (R u92 (R Z1461 u84 84) 92) u124 124),(R (R u92 (R Z1461 u84 84) 92) u124 124)⟩,⟨Z2076,(zp false [9,57] [46] 0 1 (by decide)),Z2076,Z2076⟩⟩,⟨⟨Z182,bk45.2.2.1.2.2.1,(zp false [18,20,51] [] 0 0 (by decide)),Z182⟩,⟨Z1042,(zp true [26,31] [32] 0 1 (by decide)),Z1042,Z1042⟩,⟨(R (R Z1570 u78 78) u126 126),(R (R (zp true [21,38,47] [] 0 0 (by decide)) u48 48) u112 112),(R (R Z1570 u78 78) u126 126),(R (R Z1570 u78 78) u126 126)⟩,⟨bk107.2.1.2.1.2.1,(zp false [29,39] [40] 1 0 (by decide)),bk107.2.1.2.1.2.1,bk107.2.1.2.1.2.1⟩⟩,⟨⟨Z336,(zb 9 4 (by decide)),(R (zp false [23,24,51] [] 0 0 (by decide)) u88 88),Z336⟩,⟨Z1154,(R (zp true [7,25,61] [] 0 0 (by decide)) u126 126),Z1154,Z1154⟩,⟨(R u113 bk65.2.1.2.2.1.1 113),(R (R (zp true [26,37,47] [] 0 0 (by decide)) u48 48) u112 112),(R u113 bk65.2.1.2.2.1.1 113),(R u113 bk65.2.1.2.2.1.1 113)⟩,⟨bk49.1.2.1.2.2.1,(zp false [3,24,29] [] 0 0 (by decide)),bk49.1.2.1.2.2.1,bk49.1.2.1.2.2.1⟩⟩,⟨⟨Z488,(zb 28 2 (by decide)),Z488,Z488⟩,⟨Z1281,(R (R (zp true [13,22,59] [] 0 0 (by decide)) u78 78) u124 124),Z1281,Z1281⟩,⟨bk109.1.1.2.1.1,(R (R (R (zp true [47,55,59] [] 0 0 (by decide)) u48 48) u112 112) u124 124),bk109.1.1.2.1.1,bk109.1.1.2.1.1⟩,⟨bk113.2.2.1.2.2.1,(zp false [5,24,53] [] 0 0 (by decide)),bk113.2.2.1.2.2.1,bk113.2.2.1.2.2.1⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.1,(R (R (zl 55 1 [54,53,51,63,23] (by decide)) u88 88) u128 128),(R (zp false [17,18,23] [] 0 0 (by decide)) u88 88),bk1.1.2.1.2.1.1⟩,⟨(R u113 bk65.1.2.2.2.2.2 113),(zb 59 1 (by decide)),(R u113 bk65.1.2.2.2.2.2 113),(R u113 bk65.1.2.2.2.2.2 113)⟩,⟨Z1495,(R (R (zp true [14,47,62] [] 0 0 (by decide)) u48 48) u112 112),Z1495,Z1495⟩,⟨(R u109 bk107.1.2.1.1.2.1 109),(zp false [17,54] [46] 0 1 (by decide)),(R u109 bk107.1.2.1.1.2.1 109),(R u109 bk107.1.2.1.1.2.1 109)⟩⟩,⟨⟨bk65.2.2.1.2.2.1,(zu 62 1 [60,58,54] (by decide)),(zp false [18,29,53] [] 0 0 (by decide)),bk65.2.2.1.2.2.1⟩,⟨Z1090,(R (R (zp true [41,47] [16] 1 0 (by decide)) u48 48) u112 112),Z1090,Z1090⟩,⟨Z1586,(R (R (zp true [22,28,47] [] 0 0 (by decide)) u48 48) u112 112),Z1586,Z1586⟩,⟨bk109.2.1.1.1.2,(zp false [30,54] [46] 0 1 (by decide)),bk109.2.1.1.1.2,bk109.2.1.1.1.2⟩⟩,⟨⟨Z357,(zb 14 3 (by decide)),(R (zp false [23,39,53] [] 0 0 (by decide)) u88 88),Z357⟩,⟨Z1173,(R (R (zp true [7,47,55] [] 0 0 (by decide)) u48 48) u112 112),Z1173,Z1173⟩,⟨Z1775,(R (R (zp true [28,41,47] [] 0 0 (by decide)) u48 48) u112 112),Z1775,Z1775⟩,⟨bk113.1.2.2.2.2.2,(zp false [3,39,57] [] 0 0 (by decide)),bk113.1.2.2.2.2.2,bk113.1.2.2.2.2.2⟩⟩,⟨⟨bk43.1.1.2.1.2.1,(zb 33 2 (by decide)),bk43.1.1.2.1.2.1,bk43.1.1.2.1.2.1⟩,⟨Z1315,(R (R (R (zp true [13,28,47] [] 0 0 (by decide)) u48 48) u78 78) u112 112),Z1315,Z1315⟩,⟨Z1973,(R (zp false [3,23] [46] 0 1 (by decide)) u88 88),Z1973,Z1973⟩,⟨Z2764,(zp false [6,17,20] [] 0 0 (by decide)),Z2764,Z2764⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.1,(zu 57 0 [59,61,41] (by decide)),(R (zp false [17,23,24] [] 0 0 (by decide)) u88 88),bk65.1.2.1.1.2.1⟩,⟨(R Z931 u84 84),(zb 62 2 (by decide)),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z1517,(R (zp true [19,28,35] [] 0 0 (by decide)) u84 84),Z1517,Z1517⟩,⟨Z2203,(zp false [20,29] [40] 1 0 (by decide)),Z2203,Z2203⟩⟩,⟨⟨Z273,(R u64 (zu 63 0 [61,59,31] (by decide)) 64),(R (zp false [20,23,30] [] 0 0 (by decide)) u88 88),Z273⟩,⟨Z1107,(R (zp true [7,11,61] [] 0 0 (by decide)) u126 126),Z1107,Z1107⟩,⟨Z1604,(R (R (zp true [22,59,61] [] 0 0 (by decide)) u124 124) u126 126),Z1604,Z1604⟩,⟨(R u45 bk43.2.2.1.2.1.1 45),(zp false [3,5,29] [] 0 0 (by decide)),(R u45 bk43.2.2.1.2.1.1 45),(R u45 bk43.2.2.1.2.1.1 45)⟩⟩,⟨⟨(R u16 Z373 16),(zb 19 3 (by decide)),(zp false [29,30,33] [] 0 0 (by decide)),(R u16 Z373 16)⟩,⟨Z1202,(R (R (zp true [11,25,47] [] 0 0 (by decide)) u48 48) u112 112),Z1202,Z1202⟩,⟨Z1841,(R (zp true [31,55,61] [] 0 0 (by decide)) u126 126),Z1841,Z1841⟩,⟨bk113.2.1.1.2.2.2,(zp false [5,17,24] [] 0 0 (by decide)),bk113.2.1.1.2.2.2,bk113.2.1.1.2.2.2⟩⟩,⟨⟨(R u92 Z599 92),(zb 39 2 (by decide)),(R u92 Z599 92),(R u92 Z599 92)⟩,⟨(R u92 Z1345 92),(R (zp true [13,38,55] [] 0 0 (by decide)) u78 78),(R u92 Z1345 92),(R u92 Z1345 92)⟩,⟨Z1993,(zp false [5,17] [46] 0 1 (by decide)),Z1993,Z1993⟩,⟨Z2807,(R (zp false [6,23,57] [] 0 0 (by decide)) u88 88),Z2807,Z2807⟩⟩⟩,⟨⟨⟨Z139,bk43.2.2.2.1.2.2,(zp false [17,29,39] [] 0 0 (by decide)),Z139⟩,⟨(R Z983 u84 84),(zp true [14,25] [16] 1 0 (by decide)),(R Z983 u84 84),(R Z983 u84 84)⟩,⟨Z1536,(R (R (R (R (zp true [19,47,61] [] 0 0 (by decide)) u48 48) u84 84) u112 112) u126 126),Z1536,Z1536⟩,⟨bk107.1.2.2.1.2.1,(R (zp false [23,30] [46] 0 1 (by decide)) u88 88),bk107.1.2.2.1.2.1,bk107.1.2.2.1.2.1⟩⟩,⟨⟨Z307,(m.conC 11 (by decide)),(zp false [20,29,53] [] 0 0 (by decide)),Z307⟩,⟨Z1138,(R (zp true [7,19,21] [] 0 0 (by decide)) u84 84),Z1138,Z1138⟩,⟨Z1621,(R (zp true [25,41,61] [] 0 0 (by decide)) u126 126),Z1621,Z1621⟩,⟨bk113.1.1.1.1.2.2,(zp false [3,17,51] [] 0 0 (by decide)),bk113.1.1.1.1.2.2,bk113.1.1.1.1.2.2⟩⟩,⟨⟨bk65.2.2.2.1.2.1,(zb 24 1 (by decide)),(zp false [29,53,54] [] 0 0 (by decide)),bk65.2.2.2.1.2.1⟩,⟨Z1223,(R (zp true [13,14,55] [] 0 0 (by decide)) u78 78),Z1223,Z1223⟩,⟨Z1876,(R (R (R (zp true [37,47,59] [] 0 0 (by decide)) u48 48) u112 112) u124 124),Z1876,Z1876⟩,⟨(R (R Z2676 u84 84) u124 124),(zp false [5,20,29] [] 0 0 (by decide)),(R (R Z2676 u84 84) u124 124),(R (R Z2676 u84 84) u124 124)⟩⟩,⟨⟨(R u16 Z682 16),(zb 44 4 (by decide)),(R u16 Z682 16),(R u16 Z682 16)⟩,⟨(R Z1385 u28 28),(R (R (R (zp true [14,19,47] [] 0 0 (by decide)) u48 48) u84 84) u112 112),(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨Z2047,(zp false [6,29] [46] 0 1 (by decide)),Z2047,Z2047⟩,⟨Z2833,(zp false [9,17,29] [] 0 0 (by decide)),Z2833,Z2833⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.2,(zu 55 0 [53,51,23] (by decide)),(zp false [9,24,53] [] 0 0 (by decide)),bk65.1.1.2.1.2.2⟩,⟨(R u16 Z785 16),(zb 54 1 (by decide)),(R u16 Z785 16),(R u16 Z785 16)⟩,⟨(R (R u92 (R Z1465 u84 84) 92) u124 124),(zp true [14,28,62] [] 0 0 (by decide)),(R (R u92 (R Z1465 u84 84) 92) u124 124),(R (R u92 (R Z1465 u84 84) 92) u124 124)⟩,⟨Z2082,(R (zp false [17,23] [40] 1 0 (by decide)) u88 88),Z2082,Z2082⟩⟩,⟨⟨(R Z191 u84 84),bk109.2.2.1.2.2.1,(R (zp false [18,23,30] [] 0 0 (by decide)) u88 88),(R Z191 u84 84)⟩,⟨Z1063,(R (R (zp true [26,47] [32] 0 1 (by decide)) u48 48) u112 112),Z1063,Z1063⟩,⟨Z1574,(R (R (R (zp true [21,47,61] [] 0 0 (by decide)) u48 48) u112 112) u126 126),Z1574,Z1574⟩,⟨bk45.1.2.2.2.2.2,(zp false [29,53] [40] 0 0 (by decide)),bk45.1.2.2.2.2.2,bk45.1.2.2.2.2.2⟩⟩,⟨⟨Z344,(zb 11 3 (by decide)),(R (zp false [23,29,33] [] 0 0 (by decide)) u88 88),Z344⟩,⟨Z1158,(zp true [7,35,37] [] 0 0 (by decide)),Z1158,Z1158⟩,⟨Z1742,(R (R (R (zp true [26,47,59] [] 0 0 (by decide)) u48 48) u112 112) u124 124),Z1742,Z1742⟩,⟨bk49.1.2.2.1.2.1,(zp false [3,29,33] [] 0 0 (by decide)),bk49.1.2.2.1.2.1,bk49.1.2.2.1.2.1⟩⟩,⟨⟨Z501,(zb 29 0 (by decide)),Z501,Z501⟩,⟨Z1292,(R (zp true [13,25,31] [] 0 0 (by decide)) u78 78),Z1292,Z1292⟩,⟨bk109.1.1.2.2.2.1,(R (R (R (zp true [47,59,62] [] 0 0 (by decide)) u48 48) u112 112) u124 124),bk109.1.1.2.2.2.1,bk109.1.1.2.2.2.1⟩,⟨Z2734,(zp false [5,29,51] [] 0 0 (by decide)),Z2734,Z2734⟩⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.2,(R (R (zl 55 1 [53,51,63,39,23] (by decide)) u88 88) u128 128),(zp false [17,18,51] [] 0 0 (by decide)),bk1.1.2.2.1.2.2⟩,⟨Z897,(zb 59 4 (by decide)),Z897,Z897⟩,⟨Z1499,(R (R (R (zp true [19,21,47] [] 0 0 (by decide)) u48 48) u84 84) u112 112),Z1499,Z1499⟩,⟨Z2155,(R (zp false [18,23] [46] 0 1 (by decide)) u88 88),Z2155,Z2155⟩⟩,⟨⟨bk65.2.2.1.1.1,(R (zl 62 1 [63,60,58,54,46] (by decide)) u128 128),(zp false [18,30,53] [] 0 0 (by decide)),bk65.2.2.1.1.1⟩,⟨Z1095,(R (R (R (zp true [47,59] [16] 0 0 (by decide)) u48 48) u112 112) u124 124),Z1095,Z1095⟩,⟨Z1590,(R (zp true [22,31,61] [] 0 0 (by decide)) u126 126),Z1590,Z1590⟩,⟨bk109.1.2.1.2.1,(zp false [33,57] [46] 0 1 (by decide)),bk109.1.2.1.2.1,bk109.1.2.1.2.1⟩⟩,⟨⟨(R u16 Z361 16),(zb 17 0 (by decide)),(R (zp false [23,51,54] [] 0 0 (by decide)) u88 88),(R u16 Z361 16)⟩,⟨Z1188,(R (zp true [7,55,59] [] 0 0 (by decide)) u124 124),Z1188,Z1188⟩,⟨Z1781,(R (R (zp true [28,47,62] [] 0 0 (by decide)) u48 48) u112 112),Z1781,Z1781⟩,⟨bk49.2.1.2.1.2.1,(zp false [5,6,29] [] 0 0 (by decide)),bk49.2.1.2.1.2.1,bk49.2.1.2.1.2.1⟩⟩,⟨⟨bk107.1.1.1.1.1,(zb 35 1 (by decide)),bk107.1.1.1.1.1,bk107.1.1.1.1.1⟩,⟨Z1325,(R (zp true [13,31,41] [] 0 0 (by decide)) u78 78),Z1325,Z1325⟩,⟨Z1981,(zp false [3,30] [46] 0 1 (by decide)),Z1981,Z1981⟩,⟨Z2776,(zp false [6,17,30] [] 0 0 (by decide)),Z2776,Z2776⟩⟩⟩,⟨⟨⟨bk1.2.1.2.1.1,(zl 57 0 [56,59,61,49,25] (by decide)),(R (zp false [17,23,39] [] 0 0 (by decide)) u88 88),bk1.2.1.2.1.1⟩,⟨Z936,(R (R (zp true [7,47] [32] 0 1 (by decide)) u48 48) u112 112),Z936,Z936⟩,⟨Z1522,(R (R (R (zp true [19,31,47] [] 0 0 (by decide)) u48 48) u84 84) u112 112),Z1522,Z1522⟩,⟨bk43.1.2.2.2.2.1,(zp false [20,33] [40] 1 0 (by decide)),bk43.1.2.2.2.2.1,bk43.1.2.2.2.2.1⟩⟩,⟨⟨Z285,(zb 0 0 (by decide)),(R (zp false [20,23,53] [] 0 0 (by decide)) u88 88),Z285⟩,⟨Z1111,(R (zp true [7,13,35] [] 0 0 (by decide)) u78 78),Z1111,Z1111⟩,⟨Z1608,(zp true [25,31,41] [] 0 0 (by decide)),Z1608,Z1608⟩,⟨(R u109 bk107.2.2.1.1.2.1 109),(zp false [3,6,20] [] 0 0 (by decide)),(R u109 bk107.2.2.1.1.2.1 109),(R u109 bk107.2.2.1.1.2.1 109)⟩⟩,⟨⟨Z392,(zb 20 3 (by decide)),(zp false [29,30,57] [] 0 0 (by decide)),Z392⟩,⟨Z1206,(R (R (zp true [11,35,47] [] 0 0 (by decide)) u48 48) u112 112),Z1206,Z1206⟩,⟨Z1852,(zp true [35,37,55] [] 0 0 (by decide)),Z1852,Z1852⟩,⟨Z2637,(zp false [5,17,51] [] 0 0 (by decide)),Z2637,Z2637⟩⟩,⟨⟨(R u92 Z611 92),(zb 41 2 (by decide)),(R u92 Z611 92),(R u92 Z611 92)⟩,⟨(R u92 Z1349 92),(R (R (R (R (zp true [13,47,59] [] 0 0 (by decide)) u48 48) u78 78) u112 112) u124 124),(R u92 Z1349 92),(R u92 Z1349 92)⟩,⟨Z2006,(zp false [5,20] [46] 0 1 (by decide)),Z2006,Z2006⟩,⟨Z2811,(zp false [6,29,39] [] 0 0 (by decide)),Z2811,Z2811⟩⟩⟩,⟨⟨⟨Z159,bk107.2.2.1.2.2.2,(zp false [17,29,57] [] 0 0 (by decide)),Z159⟩,⟨Z988,(R (zp true [14,61] [32] 0 1 (by decide)) u126 126),Z988,Z988⟩,⟨Z1540,(zp true [21,25,37] [] 0 0 (by decide)),Z1540,Z1540⟩,⟨bk107.2.1.1.2.1.1,(R (zp false [23,53] [46] 0 1 (by decide)) u88 88),bk107.2.1.1.2.1.1,bk107.2.1.1.2.1.1⟩⟩,⟨⟨Z315,(zb 3 5 (by decide)),(zp false [20,30,53] [] 0 0 (by decide)),Z315⟩,⟨(R Z1142 u88 88),(zp true [7,21,37] [] 0 0 (by decide)),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1625,(R (R (zp true [25,47,62] [] 0 0 (by decide)) u48 48) u112 112),Z1625,Z1625⟩,⟨bk113.1.1.2.1.2.1,(zp false [3,18,51] [] 0 0 (by decide)),bk113.1.1.2.1.2.1,bk113.1.1.2.1.2.1⟩⟩,⟨⟨Z470,(zb 25 1 (by decide)),(zp false [30,53,57] [] 0 0 (by decide)),Z470⟩,⟨Z1227,(R (R (zp true [13,19,31] [] 0 0 (by decide)) u78 78) u84 84),Z1227,Z1227⟩,⟨Z1881,(R (R (zp true [38,41,47] [] 0 0 (by decide)) u48 48) u112 112),Z1881,Z1881⟩,⟨(R (R Z2680 u84 84) u124 124),(zp false [5,20,53] [] 0 0 (by decide)),(R (R Z2680 u84 84) u124 124),(R (R Z2680 u84 84) u124 124)⟩⟩,⟨⟨Z696,(zb 48 1 (by decide)),Z696,Z696⟩,⟨(R u92 Z1390 92),(zp true [14,22,25] [] 0 0 (by decide)),(R u92 Z1390 92),(R u92 Z1390 92)⟩,⟨Z2052,(zp false [6,54] [46] 0 1 (by decide)),Z2052,Z2052⟩,⟨Z2837,(zp false [9,17,57] [] 0 0 (by decide)),Z2837,Z2837⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.2.1.2.1,(R u64 (zu 55 0 [54,53,63] (by decide)) 64),(zp false [9,20,29] [] 0 0 (by decide)),bk1.1.1.2.1.2.1⟩,⟨Z767,(zb 51 1 (by decide)),Z767,Z767⟩,⟨Z1403,(zp true [14,22,55] [] 0 0 (by decide)),Z1403,Z1403⟩,⟨Z2061,(R (zp false [9,23] [40] 1 0 (by decide)) u88 88),Z2061,Z2061⟩⟩,⟨⟨Z165,(R u64 (zu 59 0 [58,63,51] (by decide)) 64),(zp false [17,51,57] [] 0 0 (by decide)),Z165⟩,⟨Z996,(R (zp true [21,61] [32] 0 1 (by decide)) u126 126),Z996,Z996⟩,⟨Z1547,(R (R (zp true [21,28,47] [] 0 0 (by decide)) u48 48) u112 112),Z1547,Z1547⟩,⟨(R u107 Z2241 107),(zp false [24,30] [46] 0 1 (by decide)),(R u107 Z2241 107),(R u107 Z2241 107)⟩⟩,⟨⟨Z329,(zb 5 4 (by decide)),(zp false [20,51,53] [] 0 0 (by decide)),Z329⟩,⟨(R Z1147 u88 88),(zp true [7,22,55] [] 0 0 (by decide)),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u64 (R u16 Z1635 16) 64),(R (zp true [26,28,59] [] 0 0 (by decide)) u124 124),(R u64 (R u16 Z1635 16) 64),(R u64 (R u16 Z1635 16) 64)⟩,⟨bk113.1.2.1.1.2.2,(zp false [3,20,39] [] 0 0 (by decide)),bk113.1.2.1.1.2.2,bk113.1.2.1.1.2.2⟩⟩,⟨⟨Z477,(zb 26 1 (by decide)),(zp false [53,54,57] [] 0 0 (by decide)),Z477⟩,⟨Z1266,(R (R (zp true [13,19,62] [] 0 0 (by decide)) u78 78) u84 84),Z1266,Z1266⟩,⟨Z1886,(R (R (zp true [38,59,61] [] 0 0 (by decide)) u124 124) u126 126),Z1886,Z1886⟩,⟨bk49.2.2.1.2.1,(R (zp false [5,23,33] [] 0 0 (by decide)) u88 88),bk49.2.2.1.2.1,bk49.2.2.1.2.1⟩⟩⟩,⟨⟨⟨bk65.1.1.2.2.1.2,(R u64 (zu 55 0 [51,63,23] (by decide)) 64),(zp false [9,29,53] [] 0 0 (by decide)),bk65.1.1.2.2.1.2⟩,⟨(R (R u16 Z802 16) u48 48),(m.conC 9 (by decide)),(R (R u16 Z802 16) u48 48),(R (R u16 Z802 16) u48 48)⟩,⟨Z1474,(zp true [14,31,62] [] 0 0 (by decide)),Z1474,Z1474⟩,⟨Z2094,(zp false [17,30] [46] 0 1 (by decide)),Z2094,Z2094⟩⟩,⟨⟨bk1.2.2.1.1.2.2,(R u64 (zu 61 0 [63,57,29] (by decide)) 64),(zp false [18,24,29] [] 0 0 (by decide)),bk1.2.2.1.1.2.2⟩,⟨Z1071,(R (R (zp true [31,47] [32] 0 0 (by decide)) u48 48) u112 112),Z1071,Z1071⟩,⟨Z1579,(R (zp true [22,25,61] [] 0 0 (by decide)) u126 126),Z1579,Z1579⟩,⟨bk109.1.2.2.2.2.2,(zp false [29,54] [46] 0 1 (by decide)),bk109.1.2.2.2.2.2,bk109.1.2.2.2.2.2⟩⟩,⟨⟨Z350,(zb 13 2 (by decide)),(R (zp false [23,29,57] [] 0 0 (by decide)) u88 88),Z350⟩,⟨Z1163,(zp true [7,37,55] [] 0 0 (by decide)),Z1163,Z1163⟩,⟨Z1755,(R (zp true [26,61,62] [] 0 0 (by decide)) u126 126),Z1755,Z1755⟩,⟨bk113.1.2.2.1.2.1,(zp false [3,29,57] [] 0 0 (by decide)),bk113.1.2.2.1.2.1,bk113.1.2.2.1.2.1⟩⟩,⟨⟨Z509,(zb 30 3 (by decide)),Z509,Z509⟩,⟨Z1304,(R (zp true [13,26,28] [] 0 0 (by decide)) u78 78),Z1304,Z1304⟩,⟨Z1956,(zp false [3,6] [46] 0 1 (by decide)),Z1956,Z1956⟩,⟨Z2750,(zp false [5,30,57] [] 0 0 (by decide)),Z2750,Z2750⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.2,bk113.2.2.2.1.2.1,(zp false [17,20,29] [] 0 0 (by decide)),bk65.1.2.1.1.2.2⟩,⟨Z906,(zb 61 1 (by decide)),Z906,Z906⟩,⟨Z1507,(R (zp true [19,25,28] [] 0 0 (by decide)) u84 84),Z1507,Z1507⟩,⟨Z2178,(zp false [18,53] [46] 0 1 (by decide)),Z2178,Z2178⟩⟩,⟨⟨Z263,(R u64 (zu 63 0 [62,61,59] (by decide)) 64),(zp false [18,39,57] [] 0 0 (by decide)),Z263⟩,⟨Z1100,(R (R (R (zp true [47,61] [32] 0 0 (by decide)) u48 48) u112 112) u126 126),Z1100,Z1100⟩,⟨Z1596,(zp true [22,38,62] [] 0 0 (by decide)),Z1596,Z1596⟩,⟨bk45.2.1.2.2.2.1,(zp false [51,57] [46] 0 1 (by decide)),bk45.2.1.2.2.2.1,bk45.2.1.2.2.2.1⟩⟩,⟨⟨Z366,(zb 17 5 (by decide)),(zp false [24,29,53] [] 0 0 (by decide)),Z366⟩,⟨Z1193,(R (R (R (zp true [11,13,47] [] 0 0 (by decide)) u48 48) u78 78) u112 112),Z1193,Z1193⟩,⟨bk107.1.1.2.2.1.2,(R (R (zp true [31,41,47] [] 0 0 (by decide)) u48 48) u112 112),bk107.1.1.2.2.1.2,bk107.1.1.2.2.1.2⟩,⟨bk49.2.1.1.1.2.1,(zp false [5,9,29] [] 0 0 (by decide)),bk49.2.1.1.1.2.1,bk49.2.1.1.1.2.1⟩⟩,⟨⟨bk107.1.1.1.2.1.2,(zb 37 3 (by decide)),bk107.1.1.1.2.1.2,bk107.1.1.1.2.1.2⟩,⟨(R Z1333 u28 28),(R (R (R (zp true [13,35,47] [] 0 0 (by decide)) u48 48) u78 78) u112 112),(R Z1333 u28 28),(R Z1333 u28 28)⟩,⟨Z1986,(zp false [3,51] [40] 1 0 (by decide)),Z1986,Z1986⟩,⟨(R Z2784 u126 126),(zp false [6,18,54] [] 0 0 (by decide)),(R Z2784 u126 126),(R Z2784 u126 126)⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.1,(R (R (zl 57 1 [56,59,61,49,25] (by decide)) u124 124) u126 126),(zp false [17,24,29] [] 0 0 (by decide)),bk65.2.1.2.1.1⟩,⟨Z958,(R (zp true [11,61] [32] 0 1 (by decide)) u126 126),Z958,Z958⟩,⟨Z1527,(R (zp true [19,37,41] [] 0 0 (by decide)) u84 84),Z1527,Z1527⟩,⟨bk43.2.1.1.2.1.2,(zp false [20,53] [46] 0 1 (by decide)),bk43.2.1.1.2.1.2,bk43.2.1.1.2.1.2⟩⟩,⟨⟨(R Z295 u78 78),(zb 0 3 (by decide)),(zp false [20,24,39] [] 0 0 (by decide)),(R Z295 u78 78)⟩,⟨Z1119,(R (zp true [7,13,62] [] 0 0 (by decide)) u78 78),Z1119,Z1119⟩,⟨Z1613,(zp true [25,35,55] [] 0 0 (by decide)),Z1613,Z1613⟩,⟨bk49.1.1.2.1.2.1,(zp false [3,9,29] [] 0 0 (by decide)),bk49.1.1.2.1.2.1,bk49.1.1.2.1.2.1⟩⟩,⟨⟨(R (R Z404 u80 80) u88 88),(zb 22 2 (by decide)),(zp false [29,33,57] [] 0 0 (by decide)),(R (R Z404 u80 80) u88 88)⟩,⟨Z1212,(R (R (zp true [11,47,55] [] 0 0 (by decide)) u48 48) u112 112),Z1212,Z1212⟩,⟨Z1862,(R (R (R (zp true [35,47,59] [] 0 0 (by decide)) u48 48) u112 112) u124 124),Z1862,Z1862⟩,⟨Z2650,(R (zp false [5,18,23] [] 0 0 (by decide)) u88 88),Z2650,Z2650⟩⟩,⟨⟨bk45.1.1.1.2.2.1,(zb 42 1 (by decide)),bk45.1.1.1.2.2.1,bk45.1.1.1.2.2.1⟩,⟨Z1358,(R (zp true [13,55,62] [] 0 0 (by decide)) u78 78),Z1358,Z1358⟩,⟨Z2022,(zp false [5,57] [46] 0 1 (by decide)),Z2022,Z2022⟩,⟨Z2820,(zp false [6,30,51] [] 0 0 (by decide)),Z2820,Z2820⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(zu 55 0 [54,51,39] (by decide)),(R (zp false [9,23,24] [] 0 0 (by decide)) u88 88),(R u1 Z18 1)⟩,⟨(R Z775 u80 80),(zb 53 0 (by decide)),(R Z775 u80 80),(R Z775 u80 80)⟩,⟨(R u92 Z1445 92),(zp true [14,26,31] [] 0 0 (by decide)),(R u92 Z1445 92),(R u92 Z1445 92)⟩,⟨Z2072,(zp false [9,30] [46] 0 1 (by decide)),Z2072,Z2072⟩⟩,⟨⟨Z176,bk45.2.2.2.2.1.1,(zp false [18,20,29] [] 0 0 (by decide)),Z176⟩,⟨Z1005,(zp true [22,62] [16] 1 0 (by decide)),Z1005,Z1005⟩,⟨(R Z1567 u126 126),(R (R (zp true [21,35,47] [] 0 0 (by decide)) u48 48) u112 112),(R Z1567 u126 126),(R Z1567 u126 126)⟩,⟨bk43.2.1.1.2.2.2,(zp false [29,30] [46] 0 1 (by decide)),bk43.2.1.1.2.2.2,bk43.2.1.1.2.2.2⟩⟩,⟨⟨Z333,(zb 9 0 (by decide)),(R (zp false [23,24,29] [] 0 0 (by decide)) u88 88),Z333⟩,⟨Z1151,(R (R (zp true [7,25,47] [] 0 0 (by decide)) u48 48) u112 112),Z1151,Z1151⟩,⟨(R u92 Z1652 92),(R (zp true [26,31,61] [] 0 0 (by decide)) u126 126),(R u92 Z1652 92),(R u92 Z1652 92)⟩,⟨Z2522,(R (zp false [3,23,39] [] 0 0 (by decide)) u88 88),Z2522,Z2522⟩⟩,⟨⟨Z483,(zb 26 5 (by decide)),Z483,Z483⟩,⟨Z1278,(R (zp true [13,22,38] [] 0 0 (by decide)) u78 78),Z1278,Z1278⟩,⟨bk45.1.1.2.2.1,(R (R (zp true [41,47,62] [] 0 0 (by decide)) u48 48) u112 112),bk45.1.1.2.2.1,bk45.1.1.2.2.1⟩,⟨bk113.2.2.1.1.1,(R (zp false [5,23,57] [] 0 0 (by decide)) u88 88),bk113.2.2.1.1.1,bk113.2.2.1.1.1⟩⟩⟩,⟨⟨⟨Z35,(zu 55 1 [54,53,39] (by decide)),(zp false [9,39,51] [] 0 0 (by decide)),Z35⟩,⟨(R u49 bk1.2.1.1.1.1 49),(zb 57 4 (by decide)),(R u49 bk1.2.1.1.1.1 49),(R u49 bk1.2.1.1.1.1 49)⟩,⟨Z1490,(R (R (zp true [14,47,55] [] 0 0 (by decide)) u48 48) u112 112),Z1490,Z1490⟩,⟨(R Z2100 u112 112),(zp false [17,51] [46] 0 1 (by decide)),(R Z2100 u112 112),(R Z2100 u112 112)⟩⟩,⟨⟨bk65.2.2.1.1.2.1,(m.sepC 62 (by decide)),(zp false [18,29,33] [] 0 0 (by decide)),bk65.2.2.1.1.2.1⟩,⟨Z1082,(R (R (zp true [35,47] [32] 0 1 (by decide)) u48 48) u112 112),Z1082,Z1082⟩,⟨Z1583,(R (zp true [22,26,59] [] 0 0 (by decide)) u124 124),Z1583,Z1583⟩,⟨bk109.1.2.2.1.2,(zp false [29,57] [46] 0 1 (by decide)),bk109.1.2.2.1.2,bk109.1.2.2.1.2⟩⟩,⟨⟨Z354,(zb 14 0 (by decide)),(R (zp false [23,33,51] [] 0 0 (by decide)) u88 88),Z354⟩,⟨Z1167,(zp true [7,38,55] [] 0 0 (by decide)),Z1167,Z1167⟩,⟨Z1771,(R (R (zp true [28,35,47] [] 0 0 (by decide)) u48 48) u112 112),Z1771,Z1771⟩,⟨bk113.1.2.2.2.1,(zp false [3,39,51] [] 0 0 (by decide)),bk113.1.2.2.2.1,bk113.1.2.2.2.1⟩⟩,⟨⟨bk43.1.1.1.1.1,(m.conC 11 (by decide)),bk43.1.1.1.1.1,bk43.1.1.1.1.1⟩,⟨Z1312,(R (zp true [13,26,55] [] 0 0 (by decide)) u78 78),Z1312,Z1312⟩,⟨Z1967,(zp false [3,18] [46] 0 1 (by decide)),Z1967,Z1967⟩,⟨Z2759,(zp false [5,53,57] [] 0 0 (by decide)),Z2759,Z2759⟩⟩⟩,⟨⟨⟨bk65.1.2.2.1.1,(zl 56 1 [57,58,60,40,24] (by decide)),(zp false [17,20,53] [] 0 0 (by decide)),bk65.1.2.2.1.1⟩,⟨Z927,(zb 62 0 (by decide)),Z927,Z927⟩,⟨Z1514,(R (zp true [19,25,55] [] 0 0 (by decide)) u84 84),Z1514,Z1514⟩,⟨Z2200,(R (zp false [20,23] [40] 1 0 (by decide)) u88 88),Z2200,Z2200⟩⟩,⟨⟨Z270,(R u64 (zu 63 0 [62,59,31] (by decide)) 64),(zp false [18,53,54] [] 0 0 (by decide)),Z270⟩,⟨Z1104,(R (zp true [7,11,13] [] 0 0 (by decide)) u78 78),Z1104,Z1104⟩,⟨Z1601,(R (R (R (zp true [22,47,59] [] 0 0 (by decide)) u48 48) u112 112) u124 124),Z1601,Z1601⟩,⟨bk109.2.1.2.2.1,(zp false [3,5,18] [] 0 0 (by decide)),bk109.2.1.2.2.1,bk109.2.1.2.2.1⟩⟩,⟨⟨(R u16 Z370 16),(zb 18 3 (by decide)),(zp false [24,51,54] [] 0 0 (by decide)),(R u16 Z370 16)⟩,⟨(R Z1197 u88 88),(R (R (R (zp true [11,19,47] [] 0 0 (by decide)) u48 48) u84 84) u112 112),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z1833,(R (R (R (zp true [31,47,59] [] 0 0 (by decide)) u48 48) u112 112) u124 124),Z1833,Z1833⟩,⟨bk113.2.1.2.1.1,(zp false [5,17,18] [] 0 0 (by decide)),bk113.2.1.2.1.1,bk113.2.1.2.1.1⟩⟩,⟨⟨(R u16 Z576 16),(zb 38 3 (by decide)),(R u16 Z576 16),(R u16 Z576 16)⟩,⟨(R u92 Z1337 92),(R (R (R (zp true [13,37,47] [] 0 0 (by decide)) u48 48) u78 78) u112 112),(R u92 Z1337 92),(R u92 Z1337 92)⟩,⟨Z1990,(zp false [5,6] [46] 0 1 (by decide)),Z1990,Z1990⟩,⟨Z2795,(R (zp false [6,23,29] [] 0 0 (by decide)) u88 88),Z2795,Z2795⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.1,(R (R (zl 57 1 [59,61,49,41,25] (by decide)) u124 124) u126 126),(zp false [17,24,57] [] 0 0 (by decide)),bk65.2.1.1.2.2.1⟩,⟨Z979,(R (R (R (zp true [13,47] [32] 0 1 (by decide)) u48 48) u78 78) u112 112),Z979,Z979⟩,⟨Z1532,(R (R (R (zp true [19,41,47] [] 0 0 (by decide)) u48 48) u84 84) u112 112),Z1532,Z1532⟩,⟨bk107.1.2.2.2.1.2,(R (zp false [23,24] [46] 0 1 (by decide)) u88 88),bk107.1.2.2.2.1.2,bk107.1.2.2.2.1.2⟩⟩,⟨⟨(R Z299 u78 78),(m.conC 5 (by decide)),(zp false [20,29,33] [] 0 0 (by decide)),(R Z299 u78 78)⟩,⟨Z1129,(zp true [7,14,37] [] 0 0 (by decide)),Z1129,Z1129⟩,⟨Z1617,(R (R (zp true [25,38,47] [] 0 0 (by decide)) u48 48) u112 112),Z1617,Z1617⟩,⟨bk113.1.1.1.2.1,(R (zp false [3,17,23] [] 0 0 (by decide)) u88 88),bk113.1.1.1.2.1,bk113.1.1.1.2.1⟩⟩,⟨⟨bk65.2.2.2.2.2.1,(zb 23 2 (by decide)),(zp false [29,51,53] [] 0 0 (by decide)),bk65.2.2.2.2.2.1⟩,⟨Z1218,(R (zp true [13,14,22] [] 0 0 (by decide)) u78 78),Z1218,Z1218⟩,⟨Z1870,(zp true [37,38,55] [] 0 0 (by decide)),Z1870,Z1870⟩,⟨Z2660,(zp false [5,18,54] [] 0 0 (by decide)),Z2660,Z2660⟩⟩,⟨⟨bk109.1.1.1.2.2.2,(zb 44 0 (by decide)),bk109.1.1.1.2.2.2,bk109.1.1.1.2.2.2⟩,⟨(R Z1381 u28 28),(R (zp true [14,19,28] [] 0 0 (by decide)) u84 84),(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨Z2043,(zp false [6,20] [46] 0 1 (by decide)),Z2043,Z2043⟩,⟨Z2828,(zp false [9,17,20] [] 0 0 (by decide)),Z2828,Z2828⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.1,(zu 55 0 [54,39,23] (by decide)),(R (zp false [9,23,57] [] 0 0 (by decide)) u88 88),bk65.1.1.1.1.1⟩,⟨(R u16 Z780 16),(zb 53 4 (by decide)),(R u16 Z780 16),(R u16 Z780 16)⟩,⟨(R (R u92 Z1462 92) u124 124),(zp true [14,28,31] [] 0 0 (by decide)),(R (R u92 Z1462 92) u124 124),(R (R u92 Z1462 92) u124 124)⟩,⟨Z2078,(zp false [17,18] [46] 0 1 (by decide)),Z2078,Z2078⟩⟩,⟨⟨Z185,bk109.2.2.2.2.2.2,(zp false [18,20,53] [] 0 0 (by decide)),Z185⟩,⟨Z1044,(R (R (zp true [26,47] [16] 0 0 (by decide)) u48 48) u112 112),Z1044,Z1044⟩,⟨(R (R Z1571 u78 78) u126 126),(R (R (zp true [21,41,47] [] 0 0 (by decide)) u48 48) u112 112),(R (R Z1571 u78 78) u126 126),(R (R Z1571 u78 78) u126 126)⟩,⟨bk107.2.1.2.1.1,(zp false [29,39] [46] 0 1 (by decide)),bk107.2.1.2.1.1,bk107.2.1.2.1.1⟩⟩,⟨⟨Z340,(zb 11 0 (by decide)),(R (zp false [23,24,53] [] 0 0 (by decide)) u88 88),Z340⟩,⟨Z1155,(R (R (zp true [7,26,47] [] 0 0 (by decide)) u48 48) u112 112),Z1155,Z1155⟩,⟨(R u113 bk65.2.1.2.2.1.2 113),(R (R (zp true [26,38,47] [] 0 0 (by decide)) u48 48) u112 112),(R u113 bk65.2.1.2.2.1.2 113),(R u113 bk65.2.1.2.2.1.2 113)⟩,⟨bk49.1.2.1.2.1,(zp false [3,24,30] [] 0 0 (by decide)),bk49.1.2.1.2.1,bk49.1.2.1.2.1⟩⟩,⟨⟨Z489,(zb 28 3 (by decide)),Z489,Z489⟩,⟨Z1284,(R (R (zp true [13,22,61] [] 0 0 (by decide)) u78 78) u126 126),Z1284,Z1284⟩,⟨bk109.1.1.2.2.1,(R (R (R (zp true [47,55,61] [] 0 0 (by decide)) u48 48) u112 112) u126 126),bk109.1.1.2.2.1,bk109.1.1.2.2.1⟩,⟨bk113.2.1.2.2.2.2,(zp false [5,24,57] [] 0 0 (by decide)),bk113.2.1.2.2.2.2,bk113.2.1.2.2.2.2⟩⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.1,(R (zl 55 1 [54,53,51,39,23] (by decide)) u88 88),(zp false [17,18,24] [] 0 0 (by decide)),bk1.1.2.2.1.2.1⟩,⟨(R u113 bk65.2.1.1.1.1 113),(zb 59 2 (by decide)),(R u113 bk65.2.1.1.1.1 113),(R u113 bk65.2.1.1.1.1 113)⟩,⟨Z1496,(R (zp true [14,61,62] [] 0 0 (by decide)) u126 126),Z1496,Z1496⟩,⟨(R u109 bk107.1.2.1.1.2.2 109),(zp false [17,57] [46] 0 1 (by decide)),(R u109 bk107.1.2.1.1.2.2 109),(R u109 bk107.1.2.1.1.2.2 109)⟩⟩,⟨⟨bk65.2.2.1.2.2.2,(zu 62 1 [60,58,30] (by decide)),(zp false [18,29,54] [] 0 0 (by decide)),bk65.2.2.1.2.2.2⟩,⟨Z1091,(R (R (zp true [41,47] [32] 0 1 (by decide)) u48 48) u112 112),Z1091,Z1091⟩,⟨Z1587,(R (zp true [22,28,59] [] 0 0 (by decide)) u124 124),Z1587,Z1587⟩,⟨bk109.1.2.1.2.2.2,(zp false [30,57] [40] 1 0 (by decide)),bk109.1.2.1.2.2.2,bk109.1.2.1.2.2.2⟩⟩,⟨⟨(R u16 Z358 16),(zb 14 4 (by decide)),(R (zp false [23,39,54] [] 0 0 (by decide)) u88 88),(R u16 Z358 16)⟩,⟨Z1185,(R (R (R (zp true [7,47,59] [] 0 0 (by decide)) u48 48) u112 112) u124 124),Z1185,Z1185⟩,⟨Z1778,(R (R (zp true [28,47,55] [] 0 0 (by decide)) u48 48) u112 112),Z1778,Z1778⟩,⟨bk113.1.2.1.2.1,(zp false [3,51,57] [] 0 0 (by decide)),bk113.1.2.1.2.1,bk113.1.2.1.2.1⟩⟩,⟨⟨bk43.1.1.1.2.2.1,(zb 33 3 (by decide)),bk43.1.1.1.2.2.1,bk43.1.1.1.2.2.1⟩,⟨Z1316,(R (zp true [13,28,55] [] 0 0 (by decide)) u78 78),Z1316,Z1316⟩,⟨Z1975,(zp false [3,24] [46] 0 1 (by decide)),Z1975,Z1975⟩,⟨Z2770,(R (zp false [6,17,23] [] 0 0 (by decide)) u88 88),Z2770,Z2770⟩⟩⟩,⟨⟨⟨Z87,(zu 57 0 [59,61,25] (by decide)),(R (zp false [17,23,29] [] 0 0 (by decide)) u88 88),Z87⟩,⟨(R Z932 u84 84),(zb 62 3 (by decide)),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1518,(R (R (R (zp true [19,28,47] [] 0 0 (by decide)) u48 48) u84 84) u112 112),Z1518,Z1518⟩,⟨Z2204,(zp false [20,29] [46] 0 1 (by decide)),Z2204,Z2204⟩⟩,⟨⟨Z276,(R u64 (zu 63 0 [61,55,31] (by decide)) 64),(R (zp false [20,23,33] [] 0 0 (by decide)) u88 88),Z276⟩,⟨Z1108,(R (R (zp true [7,13,19] [] 0 0 (by decide)) u78 78) u84 84),Z1108,Z1108⟩,⟨Z1605,(R (R (zp true [25,26,47] [] 0 0 (by decide)) u48 48) u112 112),Z1605,Z1605⟩,⟨(R u45 bk43.2.2.1.1.2.1 45),(zp false [3,5,39] [] 0 0 (by decide)),(R u45 bk43.2.2.1.1.2.1 45),(R u45 bk43.2.2.1.1.2.1 45)⟩⟩,⟨⟨Z380,(zb 20 0 (by decide)),(zp false [29,30,39] [] 0 0 (by decide)),Z380⟩,⟨Z1203,(R (R (zp true [11,26,47] [] 0 0 (by decide)) u48 48) u112 112),Z1203,Z1203⟩,⟨Z1847,(R (R (zp true [31,59,61] [] 0 0 (by decide)) u124 124) u126 126),Z1847,Z1847⟩,⟨bk113.2.1.1.1.2.1,(zp false [5,17,29] [] 0 0 (by decide)),bk113.2.1.1.1.2.1,bk113.2.1.1.1.2.1⟩⟩,⟨⟨(R u92 Z605 92),(zb 39 4 (by decide)),(R u92 Z605 92),(R u92 Z605 92)⟩,⟨(R u92 Z1346 92),(R (R (R (zp true [13,41,47] [] 0 0 (by decide)) u48 48) u78 78) u112 112),(R u92 Z1346 92),(R u92 Z1346 92)⟩,⟨Z1994,(zp false [5,18] [40] 0 0 (by decide)),Z1994,Z1994⟩,⟨Z2808,(zp false [6,24,29] [] 0 0 (by decide)),Z2808,Z2808⟩⟩⟩,⟨⟨⟨Z141,bk43.2.2.2.1.2.1,(zp false [17,29,51] [] 0 0 (by decide)),Z141⟩,⟨(R Z984 u84 84),(zp true [14,31] [32] 0 1 (by decide)),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨Z1537,(R (R (R (zp true [19,47,62] [] 0 0 (by decide)) u48 48) u84 84) u112 112),Z1537,Z1537⟩,⟨bk107.1.2.2.1.2.2,(R (zp false [23,33] [40] 1 0 (by decide)) u88 88),bk107.1.2.2.1.2.2,bk107.1.2.2.1.2.2⟩⟩,⟨⟨Z308,(zb 3 0 (by decide)),(zp false [20,29,54] [] 0 0 (by decide)),Z308⟩,⟨Z1139,(R (zp true [7,19,22] [] 0 0 (by decide)) u84 84),Z1139,Z1139⟩,⟨Z1622,(R (R (zp true [25,47,55] [] 0 0 (by decide)) u48 48) u112 112),Z1622,Z1622⟩,⟨bk113.1.1.1.1.2.1,(R (zp false [3,18,23] [] 0 0 (by decide)) u88 88),bk113.1.1.1.1.2.1,bk113.1.1.1.1.2.1⟩⟩,⟨⟨bk65.2.2.2.2.1.1,(zb 24 2 (by decide)),(zp false [29,53,57] [] 0 0 (by decide)),bk65.2.2.2.2.1.1⟩,⟨Z1224,(R (R (zp true [13,14,61] [] 0 0 (by decide)) u78 78) u126 126),Z1224,Z1224⟩,⟨Z1877,(R (R (R (zp true [37,47,61] [] 0 0 (by decide)) u48 48) u112 112) u126 126),Z1877,Z1877⟩,⟨(R Z2677 u84 84),(zp false [5,20,30] [] 0 0 (by decide)),(R Z2677 u84 84),(R Z2677 u84 84)⟩⟩,⟨⟨(R u16 Z683 16),(m.conC 4 (by decide)),(R u16 Z683 16),(R u16 Z683 16)⟩,⟨(R u92 Z1387 92),(R (zp true [14,19,62] [] 0 0 (by decide)) u84 84),(R u92 Z1387 92),(R u92 Z1387 92)⟩,⟨Z2048,(zp false [6,30] [46] 0 1 (by decide)),Z2048,Z2048⟩,⟨Z2834,(zp false [9,17,39] [] 0 0 (by decide)),Z2834,Z2834⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.2,(R u64 (zu 55 0 [53,63,39] (by decide)) 64),(zp false [9,24,57] [] 0 0 (by decide)),bk65.1.1.1.2.2.2⟩,⟨(R u16 Z788 16),(zb 54 2 (by decide)),(R u16 Z788 16),(R u16 Z788 16)⟩,⟨Z1466,(zp true [14,31,41] [] 0 0 (by decide)),Z1466,Z1466⟩,⟨Z2085,(R (zp false [17,23] [46] 0 1 (by decide)) u88 88),Z2085,Z2085⟩⟩,⟨⟨(R Z192 u84 84),bk109.2.2.1.2.1,(R (zp false [18,23,39] [] 0 0 (by decide)) u88 88),(R Z192 u84 84)⟩,⟨Z1064,(R (R (zp true [28,47] [16] 1 0 (by decide)) u48 48) u112 112),Z1064,Z1064⟩,⟨Z1575,(R (R (zp true [21,47,62] [] 0 0 (by decide)) u48 48) u112 112),Z1575,Z1575⟩,⟨bk45.1.2.2.1.1,(zp false [29,53] [40] 1 0 (by decide)),bk45.1.2.2.1.1,bk45.1.2.2.1.1⟩⟩,⟨⟨Z346,(zb 11 4 (by decide)),(R (zp false [23,29,39] [] 0 0 (by decide)) u88 88),Z346⟩,⟨Z1159,(zp true [7,35,38] [] 0 0 (by decide)),Z1159,Z1159⟩,⟨Z1744,(R (R (R (zp true [26,47,61] [] 0 0 (by decide)) u48 48) u112 112) u126 126),Z1744,Z1744⟩,⟨bk49.1.2.2.2.2.2,(zp false [3,29,39] [] 0 0 (by decide)),bk49.1.2.2.2.2.2,bk49.1.2.2.2.2.2⟩⟩,⟨⟨Z505,(zb 29 2 (by decide)),Z505,Z505⟩,⟨Z1293,(R (zp true [13,25,37] [] 0 0 (by decide)) u78 78),Z1293,Z1293⟩,⟨Z1939,(R (R (R (zp true [47,61,62] [] 0 0 (by decide)) u48 48) u112 112) u126 126),Z1939,Z1939⟩,⟨Z2736,(zp false [5,29,53] [] 0 0 (by decide)),Z2736,Z2736⟩⟩⟩,⟨⟨⟨bk1.1.2.2.2.1.1,(m.sepC 56 (by decide)),(zp false [17,18,53] [] 0 0 (by decide)),bk1.1.2.2.2.1.1⟩,⟨Z898,(zb 59 5 (by decide)),Z898,Z898⟩,⟨Z1500,(R (zp true [19,22,25] [] 0 0 (by decide)) u84 84),Z1500,Z1500⟩,⟨Z2174,(zp false [18,24] [46] 0 1 (by decide)),Z2174,Z2174⟩⟩,⟨⟨Z244,(R (zl 62 1 [63,60,58,46,30] (by decide)) u128 128),(zp false [18,30,57] [] 0 0 (by decide)),Z244⟩,⟨Z1096,(R (R (R (zp true [47,59] [16] 1 0 (by decide)) u48 48) u112 112) u124 124),Z1096,Z1096⟩,⟨Z1591,(zp true [22,31,62] [] 0 0 (by decide)),Z1591,Z1591⟩,⟨bk109.1.2.1.1.2,(zp false [39,51] [46] 0 1 (by decide)),bk109.1.2.1.1.2,bk109.1.2.1.1.2⟩⟩,⟨⟨(R u16 Z362 16),(zb 17 1 (by decide)),(R (zp false [23,51,57] [] 0 0 (by decide)) u88 88),(R u16 Z362 16)⟩,⟨Z1189,(R (zp true [7,55,61] [] 0 0 (by decide)) u126 126),Z1189,Z1189⟩,⟨Z1782,(R (zp true [28,61,62] [] 0 0 (by decide)) u126 126),Z1782,Z1782⟩,⟨bk49.2.1.2.1.2.2,(zp false [5,6,39] [] 0 0 (by decide)),bk49.2.1.2.1.2.2,bk49.2.1.2.1.2.2⟩⟩,⟨⟨bk107.1.1.1.1.2.1,(zb 35 3 (by decide)),bk107.1.1.1.1.2.1,bk107.1.1.1.1.2.1⟩,⟨Z1326,(R (R (R (zp true [13,31,47] [] 0 0 (by decide)) u48 48) u78 78) u112 112),Z1326,Z1326⟩,⟨Z1982,(zp false [3,39] [40] 0 0 (by decide)),Z1982,Z1982⟩,⟨Z2779,(zp false [6,17,53] [] 0 0 (by decide)),Z2779,Z2779⟩⟩⟩,⟨⟨⟨bk1.2.1.1.2.1.2,(zl 57 0 [56,61,49,41,25] (by decide)),(R (zp false [17,23,51] [] 0 0 (by decide)) u88 88),bk1.2.1.1.2.1.2⟩,⟨Z941,(zp true [11,25] [16] 1 0 (by decide)),Z941,Z941⟩,⟨Z1523,(R (zp true [19,31,55] [] 0 0 (by decide)) u84 84),Z1523,Z1523⟩,⟨bk43.1.2.2.2.2.2,(zp false [20,39] [40] 1 0 (by decide)),bk43.1.2.2.2.2.2,bk43.1.2.2.2.2.2⟩⟩,⟨⟨Z286,(m.conC 0 (by decide)),(R (zp false [20,23,54] [] 0 0 (by decide)) u88 88),Z286⟩,⟨Z1112,(R (zp true [7,13,37] [] 0 0 (by decide)) u78 78),Z1112,Z1112⟩,⟨Z1609,(R (R (zp true [25,31,47] [] 0 0 (by decide)) u48 48) u112 112),Z1609,Z1609⟩,⟨bk49.1.1.1.1.2.2,(R (zp false [3,6,23] [] 0 0 (by decide)) u88 88),bk49.1.1.1.1.2.2,bk49.1.1.1.1.2.2⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),(zb 20 4 (by decide)),(zp false [29,33,39] [] 0 0 (by decide)),(R (R Z400 u80 80) u88 88)⟩,⟨Z1207,(zp true [11,37,41] [] 0 0 (by decide)),Z1207,Z1207⟩,⟨Z1853,(R (R (zp true [35,38,47] [] 0 0 (by decide)) u48 48) u112 112),Z1853,Z1853⟩,⟨Z2645,(zp false [5,17,53] [] 0 0 (by decide)),Z2645,Z2645⟩⟩,⟨⟨(R Z613 u80 80),(zb 41 3 (by decide)),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1350,(R (R (R (R (zp true [13,47,61] [] 0 0 (by decide)) u48 48) u78 78) u112 112) u126 126),Z1350,Z1350⟩,⟨Z2017,(R (zp false [5,23] [46] 0 1 (by decide)) u88 88),Z2017,Z2017⟩,⟨Z2812,(zp false [6,29,51] [] 0 0 (by decide)),Z2812,Z2812⟩⟩⟩,⟨⟨⟨Z160,bk107.2.2.2.2.2.2,(zp false [17,30,53] [] 0 0 (by decide)),Z160⟩,⟨Z990,(R (R (R (zp true [19,47] [16] 1 0 (by decide)) u48 48) u84 84) u112 112),Z990,Z990⟩,⟨Z1541,(R (R (zp true [21,25,47] [] 0 0 (by decide)) u48 48) u112 112),Z1541,Z1541⟩,⟨bk107.2.1.1.1.2.1,(R (zp false [23,54] [46] 0 1 (by decide)) u88 88),bk107.2.1.1.1.2.1,bk107.2.1.1.1.2.1⟩⟩,⟨⟨Z318,(zb 5 0 (by decide)),(zp false [20,33,51] [] 0 0 (by decide)),Z318⟩,⟨(R Z1143 u88 88),(R (R (zp true [7,21,47] [] 0 0 (by decide)) u48 48) u112 112),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1627,(R (zp true [25,55,59] [] 0 0 (by decide)) u124 124),Z1627,Z1627⟩,⟨bk113.1.1.2.1.1,(zp false [3,18,57] [] 0 0 (by decide)),bk113.1.1.2.1.1,bk113.1.1.2.1.1⟩⟩,⟨⟨Z471,(zb 25 2 (by decide)),(zp false [30,54,57] [] 0 0 (by decide)),Z471⟩,⟨Z1254,(R (R (zp true [13,19,35] [] 0 0 (by decide)) u78 78) u84 84),Z1254,Z1254⟩,⟨Z1882,(R (R (zp true [38,47,55] [] 0 0 (by decide)) u48 48) u112 112),Z1882,Z1882⟩,⟨Z2681,(zp false [5,20,57] [] 0 0 (by decide)),Z2681,Z2681⟩⟩,⟨⟨Z724,(zb 48 2 (by decide)),Z724,Z724⟩,⟨(R u92 Z1391 92),(zp true [14,22,26] [] 0 0 (by decide)),(R u92 Z1391 92),(R u92 Z1391 92)⟩,⟨Z2053,(zp false [9,17] [46] 0 1 (by decide)),Z2053,Z2053⟩,⟨Z2838,(zp false [9,18,29] [] 0 0 (by decide)),Z2838,Z2838⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (splice4 (n:=217) (p:=part1) (a:=tab1) (depth:=6) (splice4 (n:=217) (p:=part0) (a:=tab0) (depth:=6) (init4 good) check0) check1) part2 check2)
