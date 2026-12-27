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
private def s26726 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3244331) (lf 57349) (lf 57349)) (node (lf 12148121765) (lf 11543707692) (lf 12148121765) (lf 12148121765)) (node (lf 34638576148511) (lf 6936714443421567451156) (lf 34638576148511) (lf 34638576148511)) (lf 1990851)) (node (node (lf 9740205143287027277830) (lf 3178861) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 130303739125925) (lf 113262583201856) (lf 130303739125925) (lf 130303739125925)) (node (lf 15503843527) (lf 9002857874867945439268) (lf 15503843527) (lf 15503843527)) (lf 68727060930667)) (node (node (lf 96217938911367) (lf 1597560) (lf 96217938911367) (lf 96217938911367)) (node (lf 92487031319406406267060242) (lf 1062965523153518652) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 43435743043599) (lf 7010609522600271380530) (lf 43435743043599) (lf 43435743043599)) (lf 132507192107241)) (node (node (lf 10671562903) (lf 864777994168942620) (lf 10671562903) (lf 10671562903)) (node (lf 1482905) (lf 6272631652368769122316) (lf 1482905) (lf 1482905)) (lf 1728711) (lf 140204578824383))) (node (node (node (lf 1204359) (lf 3408183) (lf 1204359) (lf 1204359)) (node (lf 11208532105) (lf 11677958190) (lf 11208532105) (lf 11208532105)) (node (lf 105015911309487) (lf 855765297221992468) (lf 105015911309487) (lf 105015911309487)) (lf 16443580645)) (node (node (lf 2885804043) (lf 3424633) (lf 2885804043) (lf 2885804043)) (node (lf 26941189349391) (lf 139651667968076) (lf 26941189349391) (lf 26941189349391)) (node (lf 128107132035269) (lf 7231970444888118886438) (lf 128107132035269) (lf 128107132035269)) (lf 1080994218402152620)) (node (node (lf 3288473615) (lf 6641602564839673528336) (lf 3288473615) (lf 3288473615)) (node (lf 64325524299813) (lf 6936642379230459625480) (lf 64325524299813) (lf 64325524299813)) (node (lf 44535523156041) (lf 8707800054874742849596) (lf 44535523156041) (lf 44535523156041)) (lf 16577880243)) (node (node (lf 2080612379) (lf 12214255644) (lf 2080612379) (lf 2080612379)) (node (lf 138001528627387) (lf 7231889365801174908940) (lf 138001528627387) (lf 138001528627387)) (lf 778333) (lf 8121098305))) (node (node (node (lf 2483200005) (lf 3342661) (lf 2483200005) (lf 2483200005)) (node (lf 96218878664843) (lf 116560312827956) (lf 96218878664843) (lf 96218878664843)) (node (lf 4362592305) (lf 6272640672762163413028) (lf 4362592305) (lf 4362592305)) (lf 15638257831)) (node (node (lf 42334217805837) (lf 1335324) (lf 42334217805837) (lf 42334217805837)) (node (lf 96218744414351) (lf 74772361117704) (lf 96218744414351) (lf 96218744414351)) (node (lf 13893197963) (lf 7010564482205951082538) (lf 13893197963) (lf 13893197963)) (lf 132507192090799)) (node (node (lf 936828446616682632) (lf 116557896908816) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 12685058197) (lf 8707628889501600137224) (lf 12685058197) (lf 12685058197)) (lf 941365585509941392) (lf 1103514964915290292)) (node (node (lf 87421577519247) (lf 1144046255204073500) (lf 87421577519247) (lf 87421577519247)) (node (lf 35738222026781) (lf 8707709956493916209164) (lf 35738222026781) (lf 35738222026781)) (lf 6241820701) (lf 3244301))) (node (node (node (lf 2617319431) (lf 3490135) (lf 2617319431) (lf 2617319431)) (node (lf 59926403964965) (lf 12214829110) (lf 59926403964965) (lf 59926403964965)) (node (lf 97926681079912863791333380) (lf 855774093315014692) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 1925227)) (node (node (lf 918828891648401540) (lf 12080930868) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 35737416622097) (lf 1004396186398179364) (lf 35737416622097) (lf 35737416622097)) (node (lf 114912724033677) (lf 1062947375842476080) (lf 114912724033677) (lf 114912724033677)) (lf 62129856946257)) (node (node (lf 46731190542357) (lf 98966247473176) (lf 46731190542357) (lf 46731190542357)) (node (lf 12282388647) (lf 7674728314962298044424) (lf 12282388647) (lf 12282388647)) (lf 134705007206597) (lf 8523833403)) (node (node (lf 4362313745) (lf 6641611587432091074604) (lf 4362313745) (lf 4362313745)) (node (lf 106115557187765) (lf 8707610878401625505806) (lf 106115557187765) (lf 106115557187765)) (lf 876647) (lf 3522847)))) (node (node (node (node (lf 90119) (lf 3244337) (lf 90119) (lf 90119)) (node (lf 15369281669) (lf 7822230230848925761582) (lf 15369281669) (lf 15369281669)) (node (lf 69823216672815) (lf 747678905225494548) (lf 69823216672815) (lf 69823216672815)) (lf 1876069)) (node (node (lf 110511187370119) (lf 3162479) (lf 110511187370119) (lf 110511187370119)) (node (lf 103915460010125) (lf 131954281152576) (lf 103915460010125) (lf 103915460010125)) (node (lf 57729259987013) (lf 9003056033251550101540) (lf 57729259987013) (lf 57729259987013)) (lf 68726792233005)) (node (node (lf 7600842263877932630150) (lf 17046986878) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 8929061901273753084066) (lf 1098981670956818492) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 100949364644900102929432590) (lf 7231979458684443410482) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 132507124990184)) (node (node (lf 10671546503) (lf 810742494416699420) (lf 10671546503) (lf 10671546503)) (node (lf 34638710399027) (lf 7010501415318493364236) (lf 34638710399027) (lf 34638710399027)) (lf 2023623) (lf 1148555359906676926))) (node (node (node (lf 1335435) (lf 3391803) (lf 1335435) (lf 1335435)) (node (lf 15637733513) (lf 102266661453876) (lf 15637733513) (lf 15637733513)) (node (lf 140200551866543) (lf 7010564470111323176980) (lf 140200551866543) (lf 140200551866543)) (lf 15906676933)) (node (node (lf 13624254603) (lf 3219847) (lf 13624254603) (lf 13624254603)) (node (lf 61026184060967) (lf 131955623329876) (lf 61026184060967) (lf 61026184060967)) (node (lf 7969930299079227113608) (lf 8781496947082539794470) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 1080994217999302828)) (node (node (lf 44531361882121) (lf 6862999522521609830416) (lf 44531361882121) (lf 44531361882121)) (node (lf 11363716796102272647188) (lf 6936714436824497684488) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 44535388905489) (lf 8781713131959281877052) (lf 44535388905489) (lf 44535388905489)) (lf 68727329415221)) (node (node (lf 10671579275) (lf 12885426204) (lf 10671579275) (lf 10671579275)) (node (lf 103916399583387) (lf 801717702841729036) (lf 103916399583387) (lf 103916399583387)) (lf 614427) (lf 3219847))) (node (node (node (lf 10000343173) (lf 3440975) (lf 10000343173) (lf 10000343173)) (node (lf 6862972516324592599178) (lf 139650057355316) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 532529) (lf 8707610890496253411364) (lf 532529) (lf 532529)) (lf 16577781927)) (node (node (lf 81000834017453136196747268) (lf 918828887084204067) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 131403384971407) (lf 1004417075240370184) (lf 131403384971407) (lf 131403384971407)) (node (lf 59928820162629) (lf 7674692304856976687146) (lf 59928820162629) (lf 59928820162629)) (lf 140203907735727)) (node (node (lf 114358941221000) (lf 9664692240) (lf 114358941221000) (lf 114358941221000)) (node (lf 16443154581) (lf 1062924286098276360) (lf 16443154581) (lf 16443154581)) (lf 696403) (lf 8523817079)) (node (node (lf 999903581552459926) (lf 95668115193886) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 68723570860085) (lf 8707745985290935238668) (lf 68723570860085) (lf 68723570860085)) (lf 14832804045) (lf 3227925))) (node (node (node (lf 9597689991) (lf 3318163) (lf 9597689991) (lf 9597689991)) (node (lf 33538393350181) (lf 105565599039546) (lf 33538393350181) (lf 33538393350181)) (node (lf 117111478853765) (lf 1062939679261065252) (lf 117111478853765) (lf 117111478853765)) (lf 7181262891)) (node (node (lf 43433863667727) (lf 13087719478) (lf 43433863667727) (lf 43433863667727)) (node (lf 11216124835161333678124) (lf 1062972118612672548) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 130306960629957) (lf 936852081955274800) (lf 130306960629957) (lf 130306960629957)) (lf 62129856913457)) (node (node (lf 83418980840616371454885892) (lf 819738703118647320) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 12282290327) (lf 9002947931467330224136) (lf 12282290327) (lf 12282290327)) (lf 9003002018649834406084) (lf 16846315707)) (node (node (lf 319523) (lf 6862999537914772619308) (lf 319523) (lf 319523)) (node (lf 864795044787683500) (lf 7231970431693979353102) (lf 864795044787683500) (lf 864795044787683500)) (lf 106994141370981130044981282) (lf 3227941)))) (node (node (node (node (lf 548875) (lf 3195187) (lf 548875) (lf 548875)) (node (lf 10847144912193109418018) (lf 819750798014988334) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 106115691405487) (lf 9002758786880050085908) (lf 106115691405487) (lf 106115691405487)) (lf 7047258149)) (node (node (lf 13490004101) (lf 3342703) (lf 13490004101) (lf 13490004101)) (node (lf 846771849111306380) (lf 1080969472007602240) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 44535120437257) (lf 8707628905994274553894) (lf 44535120437257) (lf 44535120437257)) (lf 110016824868412175078228012)) (node (node (lf 1187857) (lf 864770297587531792) (lf 1187857) (lf 1187857)) (node (lf 1482805) (lf 6936606350433440595976) (lf 1482805) (lf 1482805)) (node (lf 131405532717199) (lf 7231979464182001549372) (lf 131405532717199) (lf 131405532717199)) (lf 132506990739664)) (node (node (lf 1253401) (lf 810743593928343580) (lf 1253401) (lf 1253401)) (node (lf 67624059232299) (lf 6272640659568023879692) (lf 67624059232299) (lf 67624059232299)) (lf 8120901717) (lf 8523849841))) (node (node (node (lf 7158066364012550996100) (lf 3162431) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1908873) (lf 7822284277342989189172) (lf 1908873) (lf 1908873)) (node (lf 140200551768223) (lf 8560136008302017871892) (lf 140200551768223) (lf 140200551768223)) (lf 15369543845)) (node (node (lf 11476885643) (lf 3383707) (lf 11476885643) (lf 11476885643)) (node (lf 34637770743847) (lf 16107110512) (lf 34637770743847) (lf 34637770743847)) (node (lf 8560262142083443753096) (lf 846770192460939306) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 69826438094895)) (node (node (lf 5435957257) (lf 810727106085814288) (lf 5435957257) (lf 5435957257)) (node (lf 12148170901) (lf 747672308155727880) (lf 12148170901) (lf 12148170901)) (node (lf 132505178595529) (lf 9003083092232709718120) (lf 132505178595529) (lf 132505178595529)) (lf 68727597867061)) (node (node (lf 837756402512576650) (lf 13825064988) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 138001528610987) (lf 1044912086343614476) (lf 138001528610987) (lf 138001528610987)) (lf 2056413) (lf 3514795))) (node (node (node (lf 11074117765) (lf 3375445) (lf 11074117765) (lf 11074117765)) (node (lf 8633913991695749628042) (lf 105565330604086) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 581699) (lf 6936741473815424745508) (lf 581699) (lf 581699)) (lf 13282196226605860044900)) (node (node (lf 112709673787525) (lf 13087637548) (lf 112709673787525) (lf 112709673787525)) (node (lf 131404458745999) (lf 950362884998135822) (lf 131404458745999) (lf 131404458745999)) (node (lf 100344237589254090412032012) (lf 9002857878166480322602) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 140203773255855)) (node (node (lf 10134659219) (lf 83570937004056) (lf 10134659219) (lf 10134659219)) (node (lf 1499191) (lf 7010609499510527197192) (lf 1499191) (lf 1499191)) (lf 1728659) (lf 16577880247)) (node (node (lf 2080612377) (lf 100066161770526) (lf 2080612377) (lf 2080612377)) (node (lf 68723839311925) (lf 6936642382528994508814) (lf 68723839311925) (lf 68723839311925)) (lf 778271) (lf 3490073))) (node (node (node (lf 13355835527) (lf 3228003) (lf 13355835527) (lf 13355835527)) (node (lf 59927477755949) (lf 131953878499386) (lf 59927477755949) (lf 59927477755949)) (node (lf 8412634141899923931268) (lf 8707664933691781955620) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 15906726059)) (node (node (lf 113809185431691) (lf 12886237248) (lf 113809185431691) (lf 113809185431691)) (node (lf 1466419) (lf 1062972119015325738) (lf 1466419) (lf 1466419)) (node (lf 8707854109071898132676) (lf 1098981670956531760) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 62129722695761)) (node (node (lf 810731505810817156) (lf 116558433779736) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 12953510069) (lf 6567680478356856487948) (lf 12953510069) (lf 12953510069)) (lf 9003002017000365523092) (lf 8389566525)) (node (node (lf 1368227) (lf 8855247897879028072492) (lf 1368227) (lf 1368227)) (node (lf 105565801316524) (lf 8781496933888400261134) (lf 105565801316524) (lf 105565801316524)) (lf 1876163) (lf 3162407)))) (node (node (node (node (lf 1204357) (lf 3424565) (lf 1204357) (lf 1204357)) (node (lf 12282355879) (lf 8855301942174068244526) (lf 12282355879) (lf 12282355879)) (node (lf 140200686117047) (lf 8707628896098669903892) (lf 140200686117047) (lf 140200686117047)) (lf 7852564549)) (node (node (lf 7379382255801213173892) (lf 3277173) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 1062952877763625100) (lf 13422755912) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 99135164195684672269221896) (lf 6936777503711955402790) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (lf 132507057823949)) (node (node (lf 44531361898509) (lf 6420178585559972954128) (lf 44531361898509) (lf 44531361898509)) (node (lf 29140480991253) (lf 6936615357632695353352) (lf 29140480991253) (lf 29140480991253)) (node (lf 8781650092566125297806) (lf 8560172059089269456956) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 16577896691)) (node (node (lf 10268876937) (lf 864790088797028380) (lf 10268876937) (lf 10268876937)) (node (lf 94905178124557991190806554) (lf 765688905688498188) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (lf 8120901657) (lf 8523751489))) (node (node (node (lf 4630585349) (lf 3178821) (lf 4630585349) (lf 4630585349)) (node (lf 90067113590792198824411146) (lf 864790092823658548) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 9371810785588751483038) (lf 8707718968091217477652) (lf 9371810785588751483038) (lf 9371810785588751483038)) (lf 7047274567)) (node (node (lf 24740957921293) (lf 774698305241579536) (lf 24740957921293) (lf 24740957921293)) (node (lf 61026049810447) (lf 17046683768) (lf 61026049810447) (lf 61026049810447)) (node (lf 13893214411) (lf 1044928579018031146) (lf 13893214411) (lf 13893214411)) (lf 110621361578709332567638062)) (node (node (lf 114908697059469) (lf 7527136352371890192400) (lf 114908697059469) (lf 114908697059469)) (node (lf 134702859460787) (lf 765686706665242632) (lf 134702859460787) (lf 134702859460787)) (lf 114912724066449) (lf 112434676543674628493180980)) (node (node (lf 85837127663780156267462668) (lf 16107044892) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 9224218816401005428890) (lf 7010609501709550452748) (lf 9224218816401005428890) (lf 9224218816401005428890)) (lf 1663131) (lf 3293449))) (node (node (node (lf 13221798021) (lf 3539285) (lf 13221798021) (lf 13221798021)) (node (lf 26941055131661) (lf 113261912113206) (lf 26941055131661) (lf 26941055131661)) (node (lf 1613893) (lf 8707628904894762926116) (lf 1613893) (lf 1613893)) (lf 16175145191)) (node (node (lf 918813498284261508) (lf 819750800632234030) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 1071961176664260750) (lf 936830091924209684) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 130305886871749) (lf 8707908131370195288106) (lf 130305886871749) (lf 130305886871749)) (lf 9372022478413690945710)) (node (node (lf 12013756563) (lf 774702707113295896) (lf 12013756563) (lf 12013756563)) (node (lf 11437512784544503578662) (lf 8707709954294892953608) (lf 11437512784544503578662) (lf 11437512784544503578662)) (lf 102762974726248130400632852) (lf 8121131113)) (node (node (lf 4362330137) (lf 131951999451166) (lf 4362330137) (lf 4362330137)) (node (lf 68723570745373) (lf 6936714440123032567822) (lf 68723570745373) (lf 68723570745373)) (lf 843877) (lf 3359007))) (node (node (node (lf 1122313) (lf 3211625) (lf 1122313) (lf 1122313)) (node (lf 59926403915789) (lf 109964048269376) (lf 59926403915789) (lf 59926403915789)) (node (lf 5302198343) (lf 7674692301558441803812) (lf 5302198343) (lf 5302198343)) (lf 16846250155)) (node (node (lf 96217938927759) (lf 13826023502) (lf 96217938927759) (lf 96217938927759)) (node (lf 63225878454323) (lf 129757338239024) (lf 63225878454323) (lf 63225878454323)) (node (lf 8707854107422429315212) (lf 1062977062656868400) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 62129722499121)) (node (node (lf 954862087250813060) (lf 10201530392) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 12953510041) (lf 6272559594774731063308) (lf 12953510041) (lf 12953510041)) (lf 1827033) (lf 2089087)) (node (node (lf 10773132750418740527108) (lf 7527136367765052981292) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 35738356244511) (lf 6125057704176870785044) (lf 35738356244511) (lf 35738356244511)) (lf 1892547) (lf 3309863))))) (node (node (node (node (node (lf 90117) (lf 3326251) (lf 90117) (lf 90117)) (node (lf 11611185285) (lf 11543740460) (lf 11611185285) (lf 11611185285)) (node (lf 69823216705591) (lf 7010501419716539875348) (lf 69823216705591) (lf 69823216705591)) (lf 1990819)) (node (node (lf 9740205143287027277828) (lf 3195245) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 103915460059277) (lf 116561118134336) (lf 103915460059277) (lf 103915460059277)) (node (lf 13893165191) (lf 8707718976887310499876) (lf 13893165191) (lf 13893165191)) (lf 59930564993069)) (node (node (lf 113811198828687) (lf 1015843) (lf 113811198828687) (lf 113811198828687)) (node (lf 133603213615283) (lf 1062952873400983612) (lf 133603213615283) (lf 133603213615283)) (node (lf 100949364644900102929465414) (lf 8707709977384637136946) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 132507192107217)) (node (node (lf 10268893319) (lf 918821190502694940) (lf 10268893319) (lf 10268893319)) (node (lf 1581209) (lf 738667307924226060) (lf 1581209) (lf 1581209)) (lf 2023635) (lf 140204310388927))) (node (node (node (lf 1335431) (lf 3424567) (lf 1335431) (lf 1335431)) (node (lf 15637733541) (lf 139649654702126) (lf 15637733541) (lf 15637733541)) (node (lf 105015911309471) (lf 1062930883168043028) (lf 105015911309471) (lf 105015911309471)) (lf 15638241477)) (node (node (lf 9597722763) (lf 3449251) (lf 9597722763) (lf 9597722763)) (node (lf 61026184060971) (lf 13825409102) (lf 61026184060971) (lf 61026184060971)) (node (lf 114912455598217) (lf 7674692302657953431590) (lf 114912455598217) (lf 114912455598217)) (lf 8855504637150434525356)) (node (node (lf 44533509398543) (lf 7527046280379342618640) (lf 44533509398543) (lf 44533509398543)) (node (lf 64325524299797) (lf 7674512142180183867400) (lf 64325524299797) (lf 64325524299797)) (node (lf 62127843434573) (lf 8781587031169715273788) (lf 62127843434573) (lf 62127843434573)) (lf 16846315699)) (node (node (lf 3959660571) (lf 12482723868) (lf 3959660571) (lf 3959660571)) (node (lf 103916399648939) (lf 8560054939110678544396) (lf 103916399648939) (lf 103916399648939)) (lf 1007699) (lf 3162371))) (node (node (node (lf 4630683653) (lf 3408201) (lf 4630683653) (lf 4630683653)) (node (lf 102815948431499) (lf 131953475846196) (lf 102815948431499) (lf 102815948431499)) (node (lf 4362592305) (lf 747687701318516772) (lf 4362592305) (lf 4362592305)) (lf 16577847527)) (node (node (lf 80999653353768227677749252) (lf 1597468) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 131403384971431) (lf 936823494854443016) (lf 131403384971431) (lf 131403384971431)) (node (lf 8634004080183119200394) (lf 8707664936990316838954) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 140203907735783)) (node (node (lf 936828446616682632) (lf 954842293893496848) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 16443220149) (lf 846751500763267080) (lf 16443220149) (lf 16443220149)) (lf 1080978823360118928) (lf 1103514964915290292)) (node (node (lf 105014032031887) (lf 6641602572536254922782) (lf 105014032031887) (lf 105014032031887)) (node (lf 68723839311931) (lf 8781496932788888633356) (lf 68723839311931) (lf 68723839311931)) (lf 8389369933) (lf 3162383))) (node (node (node (lf 4764803079) (lf 3359067) (lf 4764803079) (lf 4764803079)) (node (lf 33538124898317) (lf 139650191573046) (lf 33538124898317) (lf 33538124898317)) (node (lf 97926681115941660810297348) (lf 882795691481890852) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 7449976939)) (node (node (lf 1171471) (lf 13087703092) (lf 1171471) (lf 1171471)) (node (lf 35737416605713) (lf 122606552743972) (lf 35737416605713) (lf 35737416605713)) (node (lf 130306960662733) (lf 1098976173398310960) (lf 130306960662733) (lf 130306960662733)) (lf 62129856946225)) (node (node (lf 46732801155093) (lf 7527091320773662916632) (lf 46732801155093) (lf 46732801155093)) (node (lf 12282388631) (lf 8560226073697495678984) (lf 12282388631) (lf 12282388631)) (lf 121510330671253) (lf 17114816755)) (node (node (lf 4362280977) (lf 6862972516317008347180) (lf 4362280977) (lf 4362280977)) (node (lf 106115557187757) (lf 6936741461720796839950) (lf 106115557187757) (lf 106115557187757)) (lf 942183) (lf 3277089)))) (node (node (node (node (lf 155655) (lf 3260721) (lf 155655) (lf 155655)) (node (lf 8412526040113556504708) (lf 98967723868206) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 96111964126363120197550110) (lf 6567788569145960087572) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (lf 7315726437)) (node (node (lf 13490004103) (lf 3211631) (lf 13490004103) (lf 13490004103)) (node (lf 130304812884133) (lf 12885884992) (lf 130304812884133) (lf 130304812884133)) (node (lf 40136939708425) (lf 9003074047650059616292) (lf 40136939708425) (lf 40136939708425)) (lf 110016824881924623630630988)) (node (node (lf 7600842271574581174410) (lf 17047249022) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 8929043885775664726162) (lf 5239505895649074839560) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 114912858300559) (lf 8707718984583891894322) (lf 114912858300559) (lf 114912858300559)) (lf 1085498367919587536)) (node (node (lf 12282224791) (lf 864785690750451740) (lf 12282224791) (lf 12282224791)) (node (lf 34638710399019) (lf 8560027917512914272268) (lf 34638710399019) (lf 34638710399019)) (lf 1630359) (lf 1148553160883421374))) (node (node (node (lf 1597579) (lf 3440955) (lf 1597579) (lf 1597579)) (node (lf 1351817) (lf 8855274923874838855732) (lf 1351817) (lf 1351817)) (node (lf 140200551866527) (lf 8707664924895688933396) (lf 140200551866527) (lf 140200551866527)) (lf 15906676901)) (node (node (lf 10403045515) (lf 3416479) (lf 10403045515) (lf 10403045515)) (node (lf 34637904994319) (lf 14228062292) (lf 34637904994319) (lf 34637904994319)) (node (lf 8560226109437932765320) (lf 9002857875967457067046) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 1957999)) (node (node (lf 3288473613) (lf 98965710602256) (lf 3288473613) (lf 3288473613)) (node (lf 11363716799950764670996) (lf 7674584199774221926408) (lf 11363716799950764670996) (lf 11363716799950764670996)) (node (lf 114912858317001) (lf 9003074060844199149628) (lf 114912858317001) (lf 114912858317001)) (lf 64329148440629)) (node (node (lf 12550660251) (lf 1080969471201902620) (lf 12550660251) (lf 12550660251)) (node (lf 138001394393259) (lf 846753699786522636) (lf 138001394393259) (lf 138001394393259)) (lf 1007643) (lf 3252619))) (node (node (node (lf 11074084997) (lf 3457359) (lf 11074084997) (lf 11074084997)) (node (lf 8633913991695816810658) (lf 1080962874937835572) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 12953575613) (lf 9002758795676143108132) (lf 12953575613) (lf 12953575613)) (lf 15503777959)) (node (node (lf 95117487743115) (lf 918828892922937388) (lf 95117487743115) (lf 95117487743115)) (node (lf 105015105872015) (lf 950362884863918092) (lf 105015105872015) (lf 105015105872015)) (node (lf 44535388872717) (lf 8560136020396645777450) (lf 44535388872717) (lf 44535388872717)) (lf 132507191861423)) (node (node (lf 1204243) (lf 139647641436176) (lf 1204243) (lf 1204243)) (node (lf 103915996881045) (lf 6936777487219280986120) (lf 103915996881045) (lf 103915996881045)) (lf 1745107) (lf 8121147447)) (node (node (lf 999903581552459918) (lf 6715425577628246376478) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 33539064438813) (lf 8707908114877520871436) (lf 33539064438813) (lf 33539064438813)) (lf 14832795852) (lf 3277077))) (node (node (node (lf 13355786375) (lf 3514795) (lf 13355786375) (lf 13355786375)) (node (lf 26941055082509) (lf 864793391358541882) (lf 26941055082509) (lf 26941055082509)) (node (lf 125908377247941) (lf 1098968476816900132) (lf 125908377247941) (lf 125908377247941)) (lf 16040960235)) (node (node (lf 81605370723245044522893318) (lf 864793393975787578) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 11216124826914795126800) (lf 950362886608748582) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 121509793800333) (lf 1044938474622779440) (lf 121509793800333) (lf 121509793800333)) (lf 7584211025)) (node (node (lf 83418980840616371656237060) (lf 819738703387082776) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 16577388711) (lf 5460875833932270125068) (lf 16577388711) (lf 16577388711)) (lf 8117540287063797563540) (lf 16846250171)) (node (node (lf 352291) (lf 7084360466799689891884) (lf 352291) (lf 352291)) (node (lf 105565801365684) (lf 7674692289463813898254) (lf 105565801365684) (lf 105565801365684)) (lf 1892581) (lf 3260709)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3227955) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 10847144907794593103878) (lf 102266258800686) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 106115691405471) (lf 765693303735009300) (lf 106115691405471) (lf 106115691405471)) (lf 7852630117)) (node (node (lf 10268844169) (lf 3482023) (lf 10268844169) (lf 10268844169)) (node (lf 1062952877763674276) (lf 105561438748736) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 48933166948361) (lf 846767993437683750) (lf 48933166948361) (lf 48933166948361)) (lf 110016824881924623227781164)) (node (node (lf 9346855575561) (lf 927820693310242832) (lf 9346855575561) (lf 9346855575561)) (node (lf 33538661834789) (lf 7674476113383164837896) (lf 33538661834789) (lf 33538661834789)) (node (lf 131405532684431) (lf 7674701321951836094524) (lf 131405532684431) (lf 131405532684431)) (lf 1990771)) (node (node (lf 1677893641) (lf 918829986595848220) (lf 1677893641) (lf 1677893641)) (node (lf 34638576115755) (lf 747674507178983436) (lf 34638576115755) (lf 34638576115755)) (lf 5973385241) (lf 8523849793))) (node (node (node (lf 1089541) (lf 3277119) (lf 1089541) (lf 1089541)) (node (lf 127554490237064) (lf 105565196386356) (lf 127554490237064) (lf 127554490237064)) (node (lf 7084410014100092207262) (lf 8707709960891962720276) (lf 7084410014100092207262) (lf 7084410014100092207262)) (lf 9003074085041038983332)) (node (node (lf 13624500363) (lf 3408255) (lf 13624500363) (lf 13624500363)) (node (lf 25841409253391) (lf 16107143280) (lf 25841409253391) (lf 25841409253391)) (node (lf 1663051) (lf 855777391849898026) (lf 1663051) (lf 1663051)) (lf 110621361578709332567834702)) (node (node (lf 44533509398537) (lf 100065222246416) (lf 44533509398537) (lf 44533509398537)) (node (lf 16443154611) (lf 6936723444023752441864) (lf 16443154611) (lf 16443154611)) (node (lf 114912858284177) (lf 9003083094431732973676) (lf 114912858284177) (lf 114912858284177)) (lf 66528305913909)) (node (node (lf 1946329101) (lf 1080977167783411740) (lf 1946329101) (lf 1946329101)) (node (lf 102816351084699) (lf 1062926485121531916) (lf 102816351084699) (lf 102816351084699)) (lf 1810587) (lf 3547567))) (node (node (node (lf 13221601413) (lf 3391829) (lf 13221601413) (lf 13221601413)) (node (lf 1417261) (lf 864791192335286326) (lf 1417261) (lf 1417261)) (node (lf 1614019) (lf 7010528450110397169700) (lf 1614019) (lf 1614019)) (lf 13282160193960349040712)) (node (node (lf 112711552868493) (lf 1080958476085649452) (lf 112711552868493) (lf 112711552868493)) (node (lf 855780147877691534) (lf 1004406080526581774) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 114912724082885) (lf 7674701312056231444522) (lf 114912724082885) (lf 114912724082885)) (lf 9372026984762366017742)) (node (node (lf 10403094675) (lf 86871619387416) (lf 10403094675) (lf 10403094675)) (node (lf 34638307680295) (lf 7231970428395444469768) (lf 34638307680295) (lf 34638307680295)) (lf 1744981) (lf 17114783975)) (node (node (lf 2080612369) (lf 102265185058846) (lf 2080612369) (lf 2080612369)) (node (lf 33538661785629) (lf 9002677718788222386190) (lf 33538661785629) (lf 33538661785629)) (lf 1827023) (lf 3522841))) (node (node (node (lf 11208417415) (lf 3260771) (lf 11208417415) (lf 11208417415)) (node (lf 59926672416781) (lf 12483231802) (lf 59926672416781) (lf 59926672416781)) (node (lf 8412670170696942895236) (lf 9002812838871671652388) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 16846282987)) (node (node (lf 87420906365063) (lf 13087801408) (lf 87420906365063) (lf 87420906365063)) (node (lf 32439284441139) (lf 103359663538224) (lf 32439284441139) (lf 32439284441139)) (node (lf 8117504253868195217548) (lf 1062953972912341040) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 62129722695729)) (node (node (lf 954846693886673028) (lf 954846691940007960) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 1499317) (lf 6936615359831718608908) (lf 1499317) (lf 1499317)) (lf 778329) (lf 8389500989)) (node (node (lf 1400995) (lf 810742498980167724) (lf 1400995) (lf 1400995)) (node (lf 1564735) (lf 9002857862773317533710) (lf 1564735) (lf 1564735)) (lf 1876131) (lf 3211559)))) (node (node (node (node (lf 1335429) (lf 3506485) (lf 1335429) (lf 1335429)) (node (lf 11745419399) (lf 864786794288775214) (lf 11745419399) (lf 11745419399)) (node (lf 106115691307167) (lf 9002776801278559600660) (lf 106115691307167) (lf 106115691307167)) (lf 7852564517)) (node (node (lf 1138699) (lf 3252619) (lf 1138699) (lf 1138699)) (node (lf 1433647) (lf 13422788680) (lf 1433647) (lf 1433647)) (node (lf 128106595147973) (lf 7010564480006927826982) (lf 128106595147973) (lf 128106595147973)) (lf 132507057823917)) (node (node (lf 1140973577) (lf 7084261372214724771856) (lf 1140973577) (lf 1140973577)) (node (lf 64324987412517) (lf 7674485120582419595272) (lf 64324987412517) (lf 64324987412517)) (node (lf 8781650092566125265038) (lf 8707746011679214305340) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 16846332147)) (node (node (lf 14563877013) (lf 12080021532) (lf 14563877013) (lf 14563877013)) (node (lf 105016045559987) (lf 6567806579146423091212) (lf 105016045559987) (lf 105016045559987)) (lf 14564368585) (lf 8389599345))) (node (node (node (lf 1409392645) (lf 3195205) (lf 1409392645) (lf 1409392645)) (node (lf 90068884532267570048622626) (lf 109963242962996) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 9371806279240076607646) (lf 9002866873271107174420) (lf 9371806279240076607646) (lf 9371806279240076607646)) (lf 7047274535)) (node (node (lf 42333143965709) (lf 13087408144) (lf 42333143965709) (lf 42333143965709)) (node (lf 61027123585063) (lf 17046683772) (lf 61027123585063) (lf 61027123585063)) (node (lf 15772262603) (lf 1062942977795948586) (lf 15772262603) (lf 15772262603)) (lf 110621361578709332299202606)) (node (node (lf 114908697059465) (lf 105562780467216) (lf 114908697059465) (lf 114908697059465)) (node (lf 99517816152213) (lf 6936741458422261956616) (lf 99517816152213) (lf 99517816152213)) (lf 132505178579089) (lf 134706416615636)) (node (node (lf 1302559) (lf 983068) (lf 1302559) (lf 1302559)) (node (lf 9224227823600260169882) (lf 7231970430594467725324) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 2056347) (lf 3326217))) (node (node (node (lf 7231862348606289805445) (lf 3359063) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 59926672416811) (lf 116560447045686) (lf 59926672416811) (lf 59926672416811)) (node (lf 46734412161093) (lf 9002776810074652622884) (lf 46734412161093) (lf 46734412161093)) (lf 16175145189)) (node (node (lf 7527046280383705464964) (lf 11678277678) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1071961176664227982) (lf 1098959680724164628) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 112713566560397) (lf 9003074050948594499626) (lf 112713566560397) (lf 112713566560397)) (lf 1974385)) (node (node (lf 7748434236364146507923) (lf 9371720692151699734552) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11437512784544503578646) (lf 8781496930589865377800) (lf 11437512784544503578646) (lf 11437512784544503578646)) (lf 102762974708232082422267924) (lf 13872496543863466164312)) (node (node (lf 4362330129) (lf 10604183582) (lf 4362330129) (lf 4362330129)) (node (lf 95507501207548606221221916) (lf 8707601871202370748430) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (lf 876645) (lf 3440927))) (node (node (node (lf 9739988966106397196292) (lf 3228009) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 59927477723149) (lf 900825486644019264) (lf 59927477723149) (lf 59927477723149)) (node (lf 13893181639) (lf 8560136017098110894116) (lf 13893181639) (lf 13893181639)) (lf 15772246187)) (node (node (lf 113810124972175) (lf 14228676692) (lf 113810124972175) (lf 113810124972175)) (node (lf 92484965266054652776169490) (lf 936852082156765244) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 8707854109071898083468) (lf 1071984262045827120) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 7584161873)) (node (node (lf 1237015) (lf 10201563160) (lf 1237015) (lf 1237015)) (node (lf 1499289) (lf 666609713886167052) (lf 1499289) (lf 1499289)) (lf 1777863) (lf 8523735103)) (node (node (lf 10773348927599370608674) (lf 105564659515436) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 35738356211759) (lf 6272631656766815633428) (lf 35738356211759) (lf 35738356211759)) (lf 1990891) (lf 3326247))))) (node (node (node (node (node (lf 155653) (lf 3178801) (lf 155653) (lf 155653)) (node (lf 15369347237) (lf 139649520484396) (lf 15369347237) (lf 15369347237)) (node (lf 34638576082975) (lf 8707601874500905631764) (lf 34638576082975) (lf 34638576082975)) (lf 1597603)) (node (node (lf 84122371432583) (lf 3244397) (lf 84122371432583) (lf 84122371432583)) (node (lf 130304812884139) (lf 954868682172563520) (lf 130304812884139) (lf 130304812884139)) (node (lf 8486430125394151096454) (lf 9002866882067200196644) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 62129722466349)) (node (node (lf 6420178585566483398790) (lf 1015875) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 133603213598867) (lf 1062972120223285308) (lf 133603213598867) (lf 133603213598867)) (node (lf 100948774286038799349235726) (lf 8781496953679609561138) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 132507192074449)) (node (node (lf 10671546515) (lf 10603446300) (lf 10671546515) (lf 10671546515)) (node (lf 105565331554456) (lf 6567779557548658819084) (lf 105565331554456) (lf 105565331554456)) (lf 1728663) (lf 1148555360443678942))) (node (node (node (lf 1597575) (lf 3506487) (lf 1597575) (lf 1597575)) (node (lf 1368201) (lf 95665834098734) (lf 1368201) (lf 1368201)) (node (lf 140200551866551) (lf 1098959680723877908) (lf 140200551866551) (lf 140200551866551)) (lf 15638241445)) (node (node (lf 10403029131) (lf 3539321) (lf 10403029131) (lf 10403029131)) (node (lf 34637904994343) (lf 13825441870) (lf 34637904994343) (lf 34637904994343)) (node (lf 128107668906181) (lf 8560136018197622521894) (lf 128107668906181) (lf 128107668906181)) (lf 1080994218401956012)) (node (node (lf 1140957193) (lf 6641611572038928285712) (lf 1140957193) (lf 1140957193)) (node (lf 64324987297813) (lf 9002677715489687502856) (lf 64324987297813) (lf 64324987297813)) (node (lf 44535523155985) (lf 8707908141265799938108) (lf 44535523155985) (lf 44535523155985)) (lf 9224480056519836713138)) (node (node (lf 3959676955) (lf 102262634922012) (lf 3959676955) (lf 3959676955)) (node (lf 103916399648923) (lf 8707628891700623392780) (lf 103916399648923) (lf 103916399648923)) (lf 679963) (lf 3187075))) (node (node (node (lf 4630814725) (lf 3391821) (lf 4630814725) (lf 4630814725)) (node (lf 129205167038635) (lf 12080578612) (lf 129205167038635) (lf 129205167038635)) (node (lf 532543) (lf 6567788577942053109796) (lf 532543) (lf 532543)) (lf 16040911047)) (node (node (lf 81000833945388945089052676) (lf 10940039198) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 105015105904783) (lf 950373879711924232) (lf 105015105904783) (lf 105015105904783)) (node (lf 1679437) (lf 7010609518202224869418) (lf 1679437) (lf 1679437)) (lf 132507192058031)) (node (node (lf 114358941237388) (lf 131951059927056) (lf 114358941237388) (lf 114358941237388)) (node (lf 12148056213) (lf 855758700152225800) (lf 12148056213) (lf 12148056213)) (lf 1080978823360086160) (lf 134705476960436)) (node (node (lf 105014031999119) (lf 94568603549726) (lf 105014031999119) (lf 105014031999119)) (node (lf 33539064504365) (lf 9002857861673805905932) (lf 33539064504365) (lf 33539064504365)) (lf 6241755165) (lf 3391763))) (node (node (node (lf 2617368583) (lf 3391835) (lf 2617368583) (lf 2617368583)) (node (lf 59927477723179) (lf 1080963974181027894) (lf 59927477723179) (lf 59927477723179)) (node (lf 97926681115943859833552900) (lf 936838887815643172) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 7315742763)) (node (node (lf 43433863553039) (lf 1080962874132160564) (lf 43433863553039) (lf 43433863553039)) (node (lf 62125695672337) (lf 950362886474530852) (lf 62125695672337) (lf 62125695672337)) (node (lf 121510062301325) (lf 855787287454646320) (lf 121510062301325) (lf 121510062301325)) (lf 7584211049)) (node (node (lf 46732801187861) (lf 7822239225953552613400) (lf 46732801187861) (lf 46732801187861)) (node (lf 16577388723) (lf 8707800026287440527368) (lf 16577388723) (lf 16577388723)) (lf 134705007206549) (lf 17114816747)) (node (node (lf 1297071879068254224) (lf 7527055302971760164908) (lf 1297071879068254224) (lf 1297071879068254224)) (node (lf 103916399665325) (lf 846754799298150414) (lf 103916399665325) (lf 103916399665325)) (lf 942187) (lf 3178789)))) (node (node (node (node (lf 548871) (lf 3326257) (lf 548871) (lf 548871)) (node (lf 1368103) (lf 8855247898978539700270) (lf 1368103) (lf 1368103)) (node (lf 96114251527134608856891438) (lf 6936723450620822208532) (lf 96114251527134608856891438) (lf 96114251527134608856891438)) (lf 7852597349)) (node (node (lf 84122371432581) (lf 3244399) (lf 84122371432581) (lf 84122371432581)) (node (lf 130303739076749) (lf 12885917760) (lf 130303739076749) (lf 130303739076749)) (node (lf 57729259986953) (lf 765703199339659302) (lf 57729259986953) (lf 57729259986953)) (lf 110016824881924623630630956)) (node (node (lf 7600842271574581174406) (lf 83572547584016) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 8929061900174174208146) (lf 6272523563778688778248) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 114912858267791) (lf 9002866889763781591090) (lf 114912858267791) (lf 114912858267791)) (lf 132507124990160)) (node (node (lf 12282159239) (lf 927836086473162780) (lf 12282159239) (lf 12282159239)) (node (lf 33539064487979) (lf 8707601870102859120652) (lf 33539064487979) (lf 33539064487979)) (lf 2023575) (lf 9408965512754617893054))) (node (node (node (lf 1335443) (lf 3178813) (lf 1335443) (lf 1335443)) (node (lf 1908901) (lf 837768494790950964) (lf 1908901) (lf 1908901)) (node (lf 140200551833775) (lf 9002812830075578630164) (lf 140200551833775) (lf 140200551833775)) (lf 16443547845)) (node (node (lf 11476787339) (lf 3441021) (lf 11476787339) (lf 11476787339)) (node (lf 61027123601455) (lf 14228095060) (lf 61027123601455) (lf 61027123601455)) (node (lf 8560262138234951729288) (lf 8781713119864653971494) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 62129856700463)) (node (node (lf 44533509398541) (lf 8855247882485865283600) (lf 44533509398541) (lf 44533509398541)) (node (lf 12685058227) (lf 9002749773083725561864) (lf 12685058227) (lf 12685058227)) (node (lf 132505178595533) (lf 9003083068043453907004) (lf 132505178595533) (lf 132505178595533)) (lf 68727597867109)) (node (node (lf 12550627475) (lf 927853678659469340) (lf 12550627475) (lf 12550627475)) (node (lf 105015911276715) (lf 855760899175481356) (lf 105015911276715) (lf 105015911276715)) (lf 104576584825608356753915930) (lf 3285391))) (node (node (node (lf 13221568645) (lf 3490127) (lf 13221568645) (lf 13221568645)) (node (lf 8633859947400709554314) (lf 102266795671606) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 12953567420) (lf 765702099828031524) (lf 12953567420) (lf 12953567420)) (lf 9076870068535266164902)) (node (node (lf 112709673787531) (lf 918828887084392492) (lf 112709673787531) (lf 112709673787531)) (node (lf 131404458746023) (lf 1062972117002059788) (lf 131404458746023) (lf 131404458746023)) (node (lf 59928551661581) (lf 8707709972986590625834) (lf 59928551661581) (lf 59928551661581)) (lf 140203773485231)) (node (node (lf 3422724115) (lf 79173159682064) (lf 3422724115) (lf 3422724115)) (node (lf 134702859460773) (lf 7674647250169005228040) (lf 134702859460773) (lf 134702859460773)) (lf 1728707) (lf 8523800631)) (node (node (lf 999903581552427150) (lf 98966650126366) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 68723570860061) (lf 9003074034455920082956) (lf 68723570860061) (lf 68723570860061)) (lf 778319) (lf 3375385))) (node (node (node (lf 10134610055) (lf 3162467) (lf 10134610055) (lf 10134610055)) (node (lf 59926672416805) (lf 109963645616186) (lf 59926672416805) (lf 59926672416805)) (node (lf 117111747289221) (lf 6936777502612443775012) (lf 117111747289221) (lf 117111747289221)) (lf 16846266603)) (node (node (lf 87420906365067) (lf 12483584058) (lf 87420906365067) (lf 87420906365067)) (node (lf 11216124835161333678096) (lf 122606955397162) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 130305886822541) (lf 1062952873400696880) (lf 130305886822541) (lf 130305886822541)) (lf 7584210993)) (node (node (lf 117108257235091) (lf 102264782405656) (lf 117108257235091) (lf 117108257235091)) (node (lf 105015642841255) (lf 6051171644292049518604) (lf 105015642841255) (lf 105015642841255)) (lf 9003002018649834406036) (lf 1144052310303654074)) (node (node (lf 417827) (lf 7527082324569524437036) (lf 417827) (lf 417827)) (node (lf 105565801365676) (lf 8560136005003482988558) (lf 105565801365676) (lf 105565801365676)) (lf 1925349) (lf 3309861)))) (node (node (node (node (lf 1106053) (lf 3277107) (lf 1106053) (lf 1106053)) (node (lf 10847144912192639614982) (lf 837765196256067630) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 140200686117051) (lf 6936741465019331723284) (lf 140200686117051) (lf 140200686117051)) (lf 7315693637)) (node (node (lf 13490069641) (lf 3391859) (lf 13490069641) (lf 13490069641)) (node (lf 1062944631225090188) (lf 112163608428616) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 57729259970569) (lf 1062940778772693030) (lf 57729259970569) (lf 57729259970569)) (lf 132507057873101)) (node (node (lf 1140973581) (lf 9663905808) (lf 1140973581) (lf 1140973581)) (node (lf 33538661834773) (lf 8707493781512778776584) (lf 33538661834773) (lf 33538661834773)) (node (lf 8781650092566125297862) (lf 8707718990081450033212) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 7852679219)) (node (node (lf 10330573011789929414664) (lf 11677319196) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 94905178124558541550665754) (lf 6936723446222775697420) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 8120901705) (lf 8523817073))) (node (node (node (lf 872488965) (lf 3350935) (lf 872488965) (lf 872488965)) (node (lf 1400875) (lf 8855301945472603127860) (lf 1400875) (lf 1400875)) (node (lf 9371810785588751548590) (lf 8781496937186935144468) (lf 9371810785588751548590) (lf 9371810785588751548590)) (lf 1892455)) (node (node (lf 1155085) (lf 3441023) (lf 1155085) (lf 1155085)) (node (lf 61026049810471) (lf 139654083887216) (lf 61026049810471) (lf 61026049810471)) (node (lf 5302231115) (lf 882798990016774186) (lf 5302231115) (lf 5302231115)) (lf 110621361578709332567834670)) (node (node (lf 5436219409) (lf 102264245534736) (lf 5436219409) (lf 5436219409)) (node (lf 103915996995749) (lf 7010510420318724866056) (lf 103915996995749) (lf 103915996995749)) (lf 132505178595473) (lf 68727329169461)) (node (node (lf 4093878293) (lf 14227767324) (lf 4093878293) (lf 4093878293)) (node (lf 9224227824150620029082) (lf 1098955282677366796) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 2056403) (lf 3178761))) (node (node (node (lf 11074183301) (lf 3424597) (lf 11074183301) (lf 11074183301)) (node (lf 26941055131685) (lf 109963377180726) (lf 26941055131685) (lf 26941055131685)) (node (lf 1630403) (lf 7674611236765148987428) (lf 1630403) (lf 1630403)) (lf 13282196226605860044872)) (node (node (lf 112711552835717) (lf 107213927448620) (lf 112711552835717) (lf 112711552835717)) (node (lf 1071961176664260774) (lf 738671708319547412) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 130306155323595) (lf 8707718980185845383210) (lf 130306155323595) (lf 130306155323595)) (lf 9372026984762366017710)) (node (node (lf 12013707411) (lf 711652312329994264) (lf 12013707411) (lf 12013707411)) (node (lf 65425170161703) (lf 7674692286165279014920) (lf 65425170161703) (lf 65425170161703)) (lf 64327672045589) (lf 17114783927)) (node (node (lf 4362330141) (lf 105563719991326) (lf 4362330141) (lf 4362330141)) (node (lf 68723570810925) (lf 738668407435853838) (lf 68723570810925) (lf 68723570810925)) (lf 2089183) (lf 3391773))) (node (node (node (lf 13356032135) (lf 3342691) (lf 13356032135) (lf 13356032135)) (node (lf 33538124849165) (lf 12483264570) (lf 33538124849165) (lf 33538124849165)) (node (lf 8412670172895966150788) (lf 7010609514903689986084) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 16040943819)) (node (node (lf 96216999387271) (lf 13423370312) (lf 96216999387271) (lf 96216999387271)) (node (lf 63225610018867) (lf 116011093688368) (lf 63225610018867) (lf 63225610018867)) (node (lf 8707800064226900869260) (lf 1062957271447273520) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 7584194641)) (node (node (lf 954862087250813074) (lf 954846692208443416) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 12282405017) (lf 9002650696090946486284) (lf 12282405017) (lf 12282405017)) (lf 974871) (lf 68727329366077)) (node (node (lf 1466531) (lf 100067101294636) (lf 1466531) (lf 1466531)) (node (lf 35738356244535) (lf 9002866869972572291086) (lf 35738356244535) (lf 35738356244535)) (lf 1925351) (lf 3227943)))) (node (node (node (node (lf 1597573) (lf 3522869) (lf 1597573) (lf 1597573)) (node (lf 8486322024707295297670) (lf 131953073193006) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 140200686117039) (lf 801722100888240148) (lf 140200686117039) (lf 140200686117039)) (lf 6778560549)) (node (node (lf 1006739467) (lf 3375481) (lf 1006739467) (lf 1006739467)) (node (lf 26941189349415) (lf 13691191372) (lf 26941189349415) (lf 26941189349415)) (node (lf 114912455614601) (lf 9002812839971183280166) (lf 114912455614601) (lf 114912455614601)) (lf 132507057627309)) (node (node (lf 26939175854089) (lf 86871082516496) (lf 26939175854089) (lf 26939175854089)) (node (lf 64324987412501) (lf 6051198663690790535176) (lf 64324987412501) (lf 64324987412501)) (node (lf 8781650092016033906830) (lf 8781532987974186729532) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 16443662515)) (node (node (lf 972861642219094152) (lf 1080962874132037660) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 105016045559979) (lf 6936741460621285212172) (lf 105016045559979) (lf 105016045559979)) (lf 14564368537) (lf 8389599297))) (node (node (node (lf 2483134469) (lf 3227973) (lf 2483134469) (lf 2483134469)) (node (lf 90068884478223274941366282) (lf 112162266251316) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1581121) (lf 9003074038853966594068) (lf 1581121) (lf 1581121)) (lf 7449927719)) (node (node (lf 42334217707533) (lf 10939990040) (lf 42334217707533) (lf 42334217707533)) (node (lf 61026049777679) (lf 131949717815408) (lf 61026049777679) (lf 61026049777679)) (node (lf 13758980235) (lf 1098971775351783466) (lf 13758980235) (lf 13758980235)) (lf 140203907735787)) (node (node (lf 114908697043081) (lf 8855301925681393827856) (lf 114908697043081) (lf 114908697043081)) (node (lf 134702322573477) (lf 7010528434717234380808) (lf 134702322573477) (lf 134702322573477)) (lf 132505178546321) (lf 134706416615604)) (node (node (lf 4228112399) (lf 1015836) (lf 4228112399) (lf 4228112399)) (node (lf 1548349) (lf 7674692288364302270476) (lf 1548349) (lf 1548349)) (lf 9224371956932425629850) (lf 3178765))) (node (node (node (lf 1105927) (lf 3424599) (lf 1105927) (lf 1105927)) (node (lf 33538124898341) (lf 131953610063926) (lf 33538124898341) (lf 33538124898341)) (node (lf 55530505183301) (lf 801730896981262372) (lf 55530505183301) (lf 55530505183301)) (lf 16175145161)) (node (node (lf 918828891648401546) (lf 13087653934) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 26941189365777) (lf 1098994317488193556) (lf 26941189365777) (lf 26941189365777)) (node (lf 130305886871693) (lf 846774590507466800) (lf 130305886871693) (lf 130305886871693)) (lf 62129856946281)) (node (node (lf 1220629) (lf 95667712540696) (lf 1220629) (lf 1220629)) (node (lf 11437512784544503480342) (lf 9002857859474782650376) (lf 11437512784544503480342) (lf 11437512784544503480342)) (lf 134705007239381) (lf 2056315)) (node (node (lf 1946361873) (lf 10604216350) (lf 1946361873) (lf 1946361873)) (node (lf 95509714830349899919687724) (lf 9002749776382260445198) (lf 95509714830349899919687724) (lf 95509714830349899919687724)) (lf 942181) (lf 3473695))) (node (node (node (lf 9740205138888510980100) (lf 3309929) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 103915460059301) (lf 112163071557696) (lf 103915460059301) (lf 103915460059301)) (node (lf 15503794375) (lf 8707709969688055742500) (lf 15503794375) (lf 15503794375)) (lf 9224444023324234301610)) (node (node (lf 113811198713999) (lf 16107724912) (lf 113811198713999) (lf 113811198713999)) (node (lf 92487031319406406334308386) (lf 1044951124644003900) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 1695823) (lf 1071986461069115440) (lf 1695823) (lf 1695823)) (lf 7584161841)) (node (node (lf 3691192343) (lf 139648178307096) (lf 3691192343) (lf 3691192343)) (node (lf 1581237) (lf 8707529812508821061644) (lf 1581237) (lf 1581237)) (lf 2023641) (lf 115457101795695841518534718)) (node (node (lf 10773348923200854310916) (lf 8855355984270085161004) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 69823350956087) (lf 738671705970737172) (lf 69823350956087) (lf 69823350956087)) (lf 1925315) (lf 3162411))))) (node (node (node (node (node (lf 548869) (lf 3211569) (lf 548869) (lf 548869)) (node (lf 15369412773) (lf 6862999539014284247086) (lf 15369412773) (lf 15369412773)) (node (lf 34638307647519) (lf 9002749779680795328532) (lf 34638307647519) (lf 34638307647519)) (lf 8929278100447367282850)) (node (node (lf 9731907719) (lf 3342701) (lf 9731907719) (lf 9731907719)) (node (lf 130303739125901) (lf 954868682440998976) (lf 130303739125901) (lf 130303739125901)) (node (lf 1646665) (lf 8707908128071660404772) (lf 1646665) (lf 1646665)) (lf 68726792429645)) (node (node (lf 7600770206283894702214) (lf 1597564) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 6863008549520194945170) (lf 1098981670956720188) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 100949364644900102929465358) (lf 9002857882564526833714) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 132507057856721)) (node (node (lf 12282159251) (lf 783720896249823260) (lf 12282159251) (lf 12282159251)) (node (lf 1531963) (lf 6936714439023520940044) (lf 1531963) (lf 1531963)) (lf 2023647) (lf 1148555360443547838))) (node (node (node (lf 1204363) (lf 3522871) (lf 1204363) (lf 1204363)) (node (lf 1908903) (lf 100067638165556) (lf 1908903) (lf 1908903)) (node (lf 105015911243935) (lf 6936777493816350752788) (lf 105015911243935) (lf 105015911243935)) (lf 16443613413)) (node (node (lf 11476770955) (lf 3187075) (lf 11476770955) (lf 11476770955)) (node (lf 26941189316623) (lf 113258020143182) (lf 26941189316623) (lf 26941189316623)) (node (lf 8560262142083443769540) (lf 8707709970787567370278) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 1067481769849749676)) (node (node (lf 26939175837705) (lf 95667175669776) (lf 26939175837705) (lf 26939175837705)) (node (lf 11363716799950764785684) (lf 6567779555349635563528) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 44535523123217) (lf 8781695117560772362300) (lf 44535523123217) (lf 44535523123217)) (lf 2007157)) (node (node (lf 10671579283) (lf 102262903357468) (lf 10671579283) (lf 10671579283)) (node (lf 138001394393267) (lf 9002776796880513089548) (lf 138001394393267) (lf 138001394393267)) (lf 1007691) (lf 3195139))) (node (node (node (lf 9463472261) (lf 3490125) (lf 9463472261) (lf 9463472261)) (node (lf 129205167055019) (lf 12080611380) (lf 129205167055019) (lf 129205167055019)) (node (lf 4362575921) (lf 6936723459416915230756) (lf 4362575921) (lf 4362575921)) (lf 16040911015)) (node (node (lf 81000834017446539126980612) (lf 13087522846) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 131404458746027) (lf 936823495659749384) (lf 131404458746027) (lf 131404458746027)) (node (lf 59928551710733) (lf 7231970447087142141994) (lf 59928551710733) (lf 59928551710733)) (lf 140203907735759)) (node (node (lf 114358941237384) (lf 9664659472) (lf 114358941237384) (lf 114358941237384)) (node (lf 16443154597) (lf 936823494652854280) (lf 16443154597) (lf 16443154597)) (lf 1080978823225868432) (lf 2023543)) (node (node (lf 999886538786652302) (lf 6641611579735509680158) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 33539064504349) (lf 8707718963693170966540) (lf 33539064504349) (lf 33539064504349)) (lf 8389369885) (lf 3178773))) (node (node (node (lf 2617434119) (lf 3440987) (lf 2617434119) (lf 2617434119)) (node (lf 59926403964941) (lf 1080963974449463350) (lf 59926403964941) (lf 59926403964941)) (node (lf 117111747322053) (lf 1044925280483147812) (lf 117111747322053) (lf 117111747322053)) (lf 7449960491)) (node (node (lf 25840603750411) (lf 12215148598) (lf 25840603750411) (lf 25840603750411)) (node (lf 11215908654132681342992) (lf 1004406082002976804) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 130306155323533) (lf 882808885621522480) (lf 130306155323533) (lf 130306155323533)) (lf 62129856913489)) (node (node (lf 83417800140907063963435012) (lf 100065759117336) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 12819292327) (lf 8781587002582412951560) (lf 12819292327) (lf 12819292327)) (lf 134704470204565) (lf 17114816699)) (node (node (lf 303139) (lf 95669054717996) (lf 303139) (lf 303139)) (node (lf 864795044787683500) (lf 6936777490517815869454) (lf 864795044787683500) (lf 864795044787683500)) (lf 876611) (lf 3195173)))) (node (node (node (node (lf 155659) (lf 3162419) (lf 155659) (lf 155659)) (node (lf 10846928735012479320070) (lf 819750797746552878) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 96114251527134608856825886) (lf 8707610881700160389140) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (lf 7047258181)) (node (node (lf 9731907717) (lf 3285391) (lf 9731907717) (lf 9731907717)) (node (lf 130304812884109) (lf 139650862661696) (lf 130304812884109) (lf 130304812884109)) (node (lf 57729796874309) (lf 6936741474914936373286) (lf 57729796874309) (lf 57729796874309)) (lf 110016382146554406048989228)) (node (node (lf 7600842271574514024582) (lf 711647907975233552) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 8929061901273685835922) (lf 630578717843881992) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 131405666967695) (lf 9003074055346641010738) (lf 131405666967695) (lf 131405666967695)) (lf 132507124957392)) (node (node (lf 6715326495144419672198) (lf 11543085084) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 33539064422427) (lf 9002749775282748817420) (lf 33539064422427) (lf 33539064422427)) (lf 9076798002143725928598) (lf 8523849849))) (node (node (node (lf 1597587) (lf 3244349) (lf 1597587) (lf 1597587)) (node (lf 15637717129) (lf 7527136372163099492404) (lf 15637717129) (lf 15637717129)) (node (lf 140200551833759) (lf 7231970434992514236436) (lf 140200551833759) (lf 140200551833759)) (lf 16443547813)) (node (node (lf 13624270987) (lf 3506557) (lf 13624270987) (lf 13624270987)) (node (lf 61026184060943) (lf 139652204838996) (lf 61026184060943) (lf 61026184060943)) (node (lf 8560262142083443769480) (lf 801734195516145706) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 69826438324303)) (node (node (lf 3288473609) (lf 810727105817378832) (lf 3288473609) (lf 3288473609)) (node (lf 12148170917) (lf 6272640657369000624136) (lf 12148170917) (lf 12148170917)) (node (lf 114912858316945) (lf 9003074085033454960744) (lf 114912858316945) (lf 114912858316945)) (lf 68727597867093)) (node (node (lf 12550627467) (lf 1080976068271767580) (lf 12550627467) (lf 12550627467)) (node (lf 105015911211163) (lf 882782497342357516) (lf 105015911211163) (lf 105015911211163)) (lf 1810635) (lf 3350935))) (node (node (node (lf 10000375941) (lf 3539279) (lf 10000375941) (lf 10000375941)) (node (lf 8633913990596238000266) (lf 837769594302578742) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 565315) (lf 6567806592340562624548) (lf 565315) (lf 565315)) (lf 1908841)) (node (node (lf 95117487743109) (lf 11544059948) (lf 95117487743109) (lf 95117487743109)) (node (lf 131403384938639) (lf 846754800841752590) (lf 131403384938639) (lf 131403384938639)) (node (lf 100344827939109294114947140) (lf 8781496949281563050026) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 140203773452463)) (node (node (lf 82814444134824463330082835) (lf 10200776728) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 134702322458773) (lf 9002812823478508863496) (lf 134702322458773) (lf 134702322458773)) (lf 1990867) (lf 17114783987)) (node (node (lf 8191210140077751713934) (lf 9371756724247253647390) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 35738221977629) (lf 6051198666989325418510) (lf 35738221977629) (lf 35738221977629)) (lf 1040479) (lf 3424537))) (node (node (node (lf 11208351879) (lf 3195235) (lf 11208351879) (lf 11208351879)) (node (lf 33538393350157) (lf 116560715481146) (lf 33538393350157) (lf 33538393350157)) (node (lf 125908377182341) (lf 7010564478907416199204) (lf 125908377182341) (lf 125908377182341)) (lf 15906726091)) (node (node (lf 96216999387275) (lf 13087752250) (lf 96216999387275) (lf 96216999387275)) (node (lf 11216124835161333661712) (lf 1004406082405629994) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 130306960629901) (lf 1071960072789655600) (lf 130306960629901) (lf 130306960629901)) (lf 7584194665)) (node (node (lf 117108257235077) (lf 105563317338136) (lf 117108257235077) (lf 117108257235077)) (node (lf 9076653868811560468630) (lf 639588116121894924) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 9002984002601856041108) (lf 8389566573)) (node (node (lf 1351843) (lf 98967589650476) (lf 1351843) (lf 1351843)) (node (lf 103916332548268) (lf 8707709957593427836942) (lf 103916332548268) (lf 103916332548268)) (lf 1990885) (lf 3326245)))) (node (node (node (node (lf 1138821) (lf 3391797) (lf 1138821) (lf 1138821)) (node (lf 88859811120685952352403462) (lf 105564793733166) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 106115691372703) (lf 7010528441314304147476) (lf 106115691372703) (lf 106115691372703)) (lf 7315693605)) (node (node (lf 13490135177) (lf 3178869) (lf 13490135177) (lf 13490135177)) (node (lf 1062952877763674252) (lf 131954818023496) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 57729796874249) (lf 1098969576328527910) (lf 57729796874249) (lf 57729796874249)) (lf 132507057873069)) (node (node (lf 26939175854093) (lf 1080943082922541072) (lf 26939175854093) (lf 26939175854093)) (node (lf 64325524299827) (lf 639585917098639368) (lf 64325524299827) (lf 64325524299827)) (node (lf 8191291231262545068174) (lf 8781505966376422457404) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 111830139851395719213236274)) (node (node (lf 10268893333) (lf 1080959575597105180) (lf 10268893333) (lf 10268893333)) (node (lf 94905178124558541550600218) (lf 8707610877302113878028) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (lf 5973286937) (lf 8523817025))) (node (node (node (lf 2483101701) (lf 3547567) (lf 2483101701) (lf 2483101701)) (node (lf 32438747504683) (lf 864790092555223092) (lf 32438747504683) (lf 32438747504683)) (node (lf 9371810785588751548574) (lf 9002857866071852417044) (lf 9371810785588751548574) (lf 9371810785588751548574)) (lf 7449944167)) (node (node (lf 42332338626571) (lf 3473791) (lf 42332338626571) (lf 42332338626571)) (node (lf 61027123585067) (lf 1015928) (lf 61027123585067) (lf 61027123585067)) (node (lf 7181295691) (lf 936842186350526506) (lf 7181295691) (lf 7181295691)) (lf 110620845065368920025317422)) (node (node (lf 79724190736521) (lf 7379562399781945344016) (lf 79724190736521) (lf 79724190736521)) (node (lf 103915996995733) (lf 7674593206973476683784) (lf 103915996995733) (lf 103915996995733)) (lf 132505178579145) (lf 112434676557187077582389300)) (node (node (lf 33537050976269) (lf 116556286296092) (lf 33537050976269) (lf 33537050976269)) (node (lf 9224227824150619963546) (lf 8707664920497642422284) (lf 9224227824150619963546) (lf 9224227824150619963546)) (lf 2056395) (lf 3227913))) (node (node (node (lf 13221666949) (lf 3490133) (lf 13221666949) (lf 13221666949)) (node (lf 33538393350187) (lf 112162400469046) (lf 33538393350187) (lf 33538393350187)) (node (lf 1663171) (lf 8560054952304818077732) (lf 1663171) (lf 1663171)) (lf 13282196226605860028488)) (node (node (lf 774698310208405636) (lf 810743594935025710) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 1071952929991475342) (lf 81369430884372) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 114912724082829) (lf 8707746001783609655338) (lf 114912724082829) (lf 114912724082829)) (lf 8855513644349823500462)) (node (node (lf 12013723795) (lf 94568200896536) (lf 12013723795) (lf 12013723795)) (node (lf 11437260579116744491030) (lf 8560136001704948105224) (lf 11437260579116744491030) (lf 11437260579116744491030)) (lf 64327135043605) (lf 1144050111280365750)) (node (node (lf 2080579601) (lf 116558836432926) (lf 2080579601) (lf 2080579601)) (node (lf 68723570810909) (lf 6567779558648170446862) (lf 68723570810909) (lf 68723570810909)) (lf 1826975) (lf 3522845))) (node (node (node (lf 7305658333200028598407) (lf 3178857) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 59927477723173) (lf 139650460008506) (lf 59927477723173) (lf 59927477723173)) (node (lf 1630279) (lf 7231970443788607258660) (lf 1630279) (lf 1630279)) (lf 16040943787)) (node (node (lf 113809185431687) (lf 13691805772) (lf 113809185431687) (lf 113809185431687)) (node (lf 32439150206995) (lf 122608163455024) (lf 32439150206995) (lf 32439150206995)) (node (lf 8707854109071898132620) (lf 1062963868517138480) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 7584194609)) (node (node (lf 954862087049461892) (lf 131951596797976) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 1581239) (lf 6051198665889813790732) (lf 1581239) (lf 1581239)) (lf 103367511432038938879508502) (lf 114852565098911132447113276)) (node (node (lf 1351717) (lf 102266124582956) (lf 1351717) (lf 1351717)) (node (lf 35738356244527) (lf 8781713106670514438158) (lf 35738356244527) (lf 35738356244527)) (lf 1990887) (lf 3260711)))) (node (node (node (node (lf 1138823) (lf 3359031) (lf 1138823) (lf 1138823)) (node (lf 1368229) (lf 11677925422) (lf 1368229) (lf 1368229)) (node (lf 140200686117023) (lf 846758097833033748) (lf 140200686117023) (lf 140200686117023)) (lf 15906709733)) (node (node (lf 2885787659) (lf 3408249) (lf 2885787659) (lf 2885787659)) (node (lf 34637904994347) (lf 13691224140) (lf 34637904994347) (lf 34637904994347)) (node (lf 119311039013061) (lf 7010609516003201613862) (lf 119311039013061) (lf 119311039013061)) (lf 1080994218402152652)) (node (node (lf 44531361898505) (lf 6420241635954756255760) (lf 44531361898505) (lf 44531361898505)) (node (lf 33538661720085) (lf 6567707497755597504520) (lf 33538661720085) (lf 33538661720085)) (node (lf 1712209) (lf 8560226102284798001212) (lf 1712209) (lf 1712209)) (lf 16846348531)) (node (node (lf 1269787) (lf 98964099989532) (lf 1269787) (lf 1269787)) (node (lf 105016045559963) (lf 7010528436916257636364) (lf 105016045559963) (lf 105016045559963)) (lf 14564270233) (lf 8389533761))) (node (node (node (lf 4630618117) (lf 3293509) (lf 4630618117) (lf 4630618117)) (node (lf 102816082665643) (lf 113261777895476) (lf 102816082665643) (lf 102816082665643)) (node (lf 35738356260913) (lf 9003083046053221351444) (lf 35738356260913) (lf 35738356260913)) (lf 16040927463)) (node (node (lf 42333143932933) (lf 13087473688) (lf 42333143932933) (lf 42333143932933)) (node (lf 105015105904807) (lf 738665111249780744) (lf 105015105904807) (lf 105015105904807)) (node (lf 15772278987) (lf 6936777505910978658346) (lf 15772278987) (lf 15772278987)) (lf 132507192090831)) (node (node (lf 79724123619464) (lf 109960827043856) (lf 79724123619464) (lf 79724123619464)) (node (lf 12685058213) (lf 7674611221371986198536) (lf 12685058213) (lf 12685058213)) (lf 1080978823360118984) (lf 134706416484532)) (node (node (lf 86441664369572064459407374) (lf 17046683676) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 35738222026805) (lf 8560136003903971360780) (lf 35738222026805) (lf 35738222026805)) (lf 8389369941) (lf 3195149))) (node (node (node (lf 1006706695) (lf 3473751) (lf 1006706695) (lf 1006706695)) (node (lf 24741897609229) (lf 12214796342) (lf 24741897609229) (lf 24741897609229)) (node (lf 97926090784102505085681668) (lf 846766893926055972) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 1080992019110461640)) (node (node (lf 918828891447050372) (lf 1144009973803499566) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 62125695688749) (lf 1098959680724262932) (lf 62125695688749) (lf 62125695688749)) (node (lf 130306155323589) (lf 855781789896425520) (lf 130306155323589) (lf 130306155323589)) (lf 7584211053)) (node (node (lf 29139004497941) (lf 783709906368053272) (lf 29139004497941) (lf 29139004497941)) (node (lf 12819292339) (lf 7674701293364533772296) (lf 12819292339) (lf 12819292339)) (lf 134704738771093) (lf 8389615675)) (node (node (lf 4362313753) (lf 139648580960286) (lf 4362313753) (lf 4362313753)) (node (lf 95509714816837451367415836) (lf 6936723447322287325198) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (lf 827459) (lf 3490079))) (node (node (node (lf 9740205143286557491204) (lf 3342697) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 95119232770189) (lf 918839885153534016) (lf 95119232770189) (lf 95119232770189)) (node (lf 13490512007) (lf 8781496945983028166692) (lf 13490512007) (lf 13490512007)) (lf 1941613)) (node (node (lf 96217938911371) (lf 1335416) (lf 96217938911371) (lf 96217938911371)) (node (lf 92487031319405306755432466) (lf 1062952873400885308) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 61028331806735) (lf 1099008059235991600) (lf 61028331806735) (lf 61028331806735)) (lf 7583965233)) (node (node (lf 3691241495) (lf 1143997876692549656) (lf 3691241495) (lf 3691241495)) (node (lf 12953493657) (lf 6125057699778824273932) (lf 12953493657) (lf 12953493657)) (lf 1777815) (lf 140204578889919)) (node (node (lf 10773348927598900822020) (lf 131952938975276) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 34638576148527) (lf 6567779561946705330196) (lf 34638576148527) (lf 34638576148527)) (lf 1925283) (lf 3195179))))))
set_option maxRecDepth 524288 in
private def p26726 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1ea41a987f3042136061888da504a608b45b1821f166e18ec6ca8235169a2d1c0f78051041201545898b2304e609bc18e814d16ca2d545b48671049e0e745af83530e7a084438987f71b020c02341c3111b4a094c10f8b371b2a08d45a681ef0cee093416482c716362d7c0328353041e1fc43f987a50f5220e443b87a7102221bc341820b0066014402c805516262d84591809d089e05340094683845a2d8c10f8b370c7608d45a68b470c1218ac318862f16ca2d845b486f3089e1c5432885e906021ccc341800508c936961298b4703de005c053820b162618ac1398b649b2b08d45a68773043e2c92548c68f0fc71314266867516c11dce14d8311168e07bc6ca8b5f043e08b459b82a9054e2d9c58d8677015a0944126839d040a09fc5aa8315062e2c8c5b48281090b2d545b18b47158a2b245b284850de6111c3b94485882a104c0a487110daa04142fb864300da12143a0477396ca2d5438887731521191644787e2890b157c2b3858f0956115403885130c8a12126cacb47054a262e10f8b36846b0c440f78235164601546ca820b0bde262c69c4da384b609c44f2c9e5167d262e0aa831113153686332823a9b3f0d7c5af4d95846a2c8c1888b4703de094c6ca8b3f043e08b46c88b37164a2d8c1a88d8f0c7634e43fe87ff10021c4c38e87a50f521eac5b488050fe621c43068213001a17a43328b6505162d5437e8d9d888e0ba26c7c2531b1e2d1a6c8cb3f04a636445a34d95846a2c8c0aa8055062207bc6ca898b060d36561408b6504fa2d54129815500aa2d1c0f783ad04862d7c21f8d950c0200c402e821f045a2cdc5b182a50c761bcc1098d9b85d2365e3f888a7100936560aa8055062207bc69c898b86f605c211ac311046a2cfc4c5827d040a365a4c5c31103de262c2f685ef0c5e2da41918b5507460c34013824e93170c440f7820b002e00644c5830d0bf6093a4c5c1ef0622082c6c6805116262d1c1d683a316be2d540db8323087e2da46cc8377131536360288b13002e2d1c0f7826f04e62d545b28d77874635da11ac311168e07bc6ca82351a5f096412d8b1316ca0144315820a846b0c446c683511b2a08b45b18235043e2c9459b8b4703de366c2f7862b0c620824697830b16ca2d8426280270cca1bcc266823b16261ff406d87a5022220141754d9b862236645b4860d0c7607bc10580190066014402c830b16262d842fd844f1ad2131426686a716c936660f7862f0e3a082c00c830a9b2b08d41888b4704a6081410f822d166e2c945b1863b1b322d94332860b0de608ec3fe87a510ee22043288d4b0e6236526ccc3110516365e5aa83231b2b2da46c9c71d0e79363611a8b471b1a094c6c8c21f045a2cdc5928b630c7608443f987a90ffe363e6c4823b162619941468b649b1b0c446c5c235168e07bc10f822d166e2c945b1863b04221fcc3d487ff1b122c4c028820b0c562d94332825b0475362604f82590471361e3f98d8591521ffa6c1c14d05f536063d688149aff08446becd7105f52cf60db809f04c60f6c11c8d7510590cd60f78335167935ee22980590c6211c26bcc5530aae2d8422980590c6211ca6bbc671049d35d645387fc9ae7084417e8d718fe622a440844fb803e093227ac4fb0b5e13d26b7c7c11adb226c41e4d6b8e3a0c326b3c05101ad27b644288cb91361fa2464c9ed11960c64595820b168e08b410f88c916c527f633d80b3049d27e60aa871d07460c324f2c3a316a92336056864f1196082c2f6862b049a2d9416486f30e1627f2464c9e5166e193c4fc89ed0c760a6c46488cb119a0064019805100b2015458986a916c22c8c3078d69167e0b246b34d69813e35a43d287f10ffa084411c835105e60e1c1838b4c9ad31ef441c80c902ca11926b3cb670dd21c3c4fe49f9867e0df45aa844713f1359640086670f5621c42f449e5966e232c4f28b251a670a9c1548b1b16ce02b4698c677049934be304862b16ca1994379823b168b1a3c3fe88a711012cf61cd8923860e0c2400c85ef04151aa65898b1b0286045c49146a58d4a17b43544b3183d6019415982128fb322c43ec410d8c46197a085c10b003e04324a6cb2b16aa0c7c591494396622cf2497c92f12861cd44a64b3196621b7c6974b3d966234c255ec75915792cd6030863b04252cc637786e51a652af6377876f15792cbe5988b2f16720a9459e4b31968a2cd414f8b30968b0ac414e8b449ac702cc2de4b2d815a19c412849e384ae0e344f14b25966e2d1c14e8b3e963b2c74592831916592c7618e831b16393586252849b0b1d357e33c824c8e3f163c2de871f0c0e1d943ab4d5d8772356e3b587690c0d35660d4803090a711f423f821c896318ec10a44ab896215ec255467588a6159c31684748ce719d433985bc8caf22ac42946558cae176432a44d1896a13423d8c7b1109914ae2e9847b097214ac28b4d578ece1e226aac4b909e1354e5a18b33054a2d426a8c67704a1353e0d183c7072935361d480b1049d352e332868c9a9306140d381ce9a8f0b3c10e4d458c42197a6a1c1ab03913506179835a812f16242be809709591b9e37386e11a491686049819c8ae715242b985a10ab134fe5b38b650dc62d1a054c0a5015216f269ec5ff0bda01541054d3b83d60adc1c5823a9a7305541854d3783ce07f269ac04f01b1) (q (ReplayFast.packedGroup 6 0x85c11a8b4703de183438a85e90cc2093413e828104fe2d545b28b130eea1bcc1ef869301760baa312c1e905360844109835300ca2d7c1628b1a842f08d45a381ef04a6085c2f686250c5618bc5b18b6516d209cc12d827116262cfc5aa80a7049a093c14d83871b460e745a68b5f03da1c5410f8b370c760d4c6b9421784a62d1c0f7821716aa09bc5898051041635e41a38b689af3094c10b8b55168e09c45b28257167e19c40f7826f1626014410580a7049e0e1c6d28b611b6608d430c821f045a0cbc1a28b3709562d3459181e91af21c540a682ff101e1e943e3889702d20f6439c4db380860d145914da580a213b406f421784a607bc10b80330f91085e1298b4703de085c5b282731b4936c633c85bc9b5b226c442421784a607bc10b8da5962601443e44d8d83de1f226bfcd9705d935f60908b1a9073154c2ab8b610f7b114c274c4ed08e9085e1298d95164608d45a381ef04b22cfc338883916d20d341058da50d4e3634126824f098a2d3414d8387073a07b40a68b5f042e13a408b8b1b05920b045b38b370c7a0d4c6bf44e99b2a2c8c1a68235036613a210bc1ed0536002404e8b1b05920b045b38b370c7a0d4c6be821689d305340f680c509d21ef42a987a50e86203c38982fe9b2b07bc02a834b041520e61298b4704b22cfc0f7867110721f2619f820a89d305a406287c911361f0226cc4e909b216f241ccb4704b22cfc129823503de005c02c8d8d049e2d845a68387089e18642ab81ed0e2a053417f880f0f4a1f1c41c8169018211923e9c33f16a91ece3d987d29b031ce42628d809b17198c31b868d0bd22204453886c9b0f0b345af4d818aa6155c23a8b609ad3114c23a4d3d80ea163a5a2c68d05d223263b9888285eb19940f5809f099a0bd23b9c8a9100d0be614d8b4703de0aa41538b67163602b46a842f5968a08f211ac77305ea08d41c3831103de0be4317820b003201546b58b23169a0c545aa88c9167e0e4c5af898b88960fa2464c1ef05ea08d41c383110c5e082c00c8d6b169a015459180511626016400b8b47049e19c45b2827311910be61168b630ee60bd411a81ef16d20be45a6898b16aa35a41918b3f1a7a2c8a17cc22d16c6183410f8b370c761dcc17a8235062207bc17c82f3063a2c8c02a820b0c5618c45b28b61089e34f459f8b250cca08442f487f3115221ba69ec3111a7a015417a8235070e07bc12780a71b4a1aa24c5c77305ea08d41c3831112460c443b982f5046a0e1c1bb83e6924707bc491477385ea08d41c38311168e07bc1298773167e262c5a6821f045a2cdc5928b630c7635a45aa828905162c4c5b2809f0cca182c37987e3047a0d443fe83090f4a1c7443b888116d219443988d4a9ad30e1c188838b16be0d7c18483070e3a05545b483231645262e3b98b3f04a60bd411a82f3071a2d54144828b16262d9404f86650fc72cfc10f822d166e2c945b1863b0422361c11e47738406094c17a8235168e0a0413e827f16ca2d5458983c913162d3418a8773062e0bcc5918b69043e08b43f18b3716c618ec108860b0de61fec34987af8f5e221a4c5c2f5046a0efc1c38311168e07bc6b4815516460c8c5b4871d043e08b41848b3716c60d441af898a9ad30bd411a83bf070e0c445a381ef060e0d4410f822d06be2cdc5b1898b96be18ec37982a51b020ba2341c8a70fe10bd60f4898a846b365411a8b4d06222d1c10f822d166e2d8c31d86831ad208141018d8b04fa0a0413f8b5516ca0c5418b860b0de62c8c5b482f51b5a003422785e704262d843f886750f4a36be26288810d1d0bd62f282f504221fc43d2880511020ba41e8868c9b5b2d1c1168b6316ca1bcc5aa821f166e18ec6d682110fe21e946ce4dad968e08b45b18b650de6182c5aa821f166e18ec1a98b5f1b3a1e943f8886d0bd219843318b671b56084c0328b1a9b5708b40f780ad058a12141284d9d900a36726c5cd690d0608b45b1821f166e18ec6ca8235169a2cfc6c88d8f05ea1ffc3d487f3042600346c58b650c1634ba6c5c21f166e08b45b1863b1b2a35a459f8d8f0ffe1ea43f98213001a002400088010f5621c43fe87a5046a2d346c882f5040a1a0c1888b4705160a345aa8b13062a0c5c5918b691b1636a65b08da78ace1d126c5c8050f7a183c2f486611b12362c09580c69b17131434f4d898db636726b4c683045a2d8c10f8b370c76365411a8b4d06222d1c0f78da7002e0064019805100b2082402a8b1316c22c8c227860f062a0c745aa8b691b522cfc6c58d891ad20bd440084c5099a1eac5b288710bd219843534da9829a2d84307844f0c762324338824f0d4e0e742628b5f06a608443f887f30f4a1ea441c881108ca0c042a987130e8123265b08b1316ca13d426688c89b4f1a0c1168b63043e2cdc31d8d95046a2d341888b4703de082c2f686090c5618c43178b6516c22da4379844f0e2a0c5c5aa8d2f167e1aa4053824f01ae0e740888b5f05d60d4c6c0c809042223363d587f48d5307bc105863116c218ac5b28b47162613d426688cd0d5134be6d08665100621d62f487af10e91a0e1888b4703de094c3418d2f167d1a0e129822d16c6087c59b863b1b2a08d45a68311168e07bc6d2868316ce360410585ed0c1218ac318862f049e2d945b08b6904e2198c227871516aa17a41ce886f16be) (ReplayFast.packedGroup 6 0x197434f48738402059c59f81eb03de1fcc3d487ff11711f8e3e38b368c27026c0138167164a2cfc0f5821705162d94332823d0ffe1ea43f9861306a21f8a309c28b16ca08040b38b25166e2cfc10b81ef060e0c2c1c387130e3a2da430987c703d6084c0068d2e8677026c0138167164a2cdc59f81eb042e08d40f7833b0402235c1168b630c7621cc44b8b5505162d94332860b047a1f8c40083510f560c2c43887130bd1225e439833b0402009c0b38b25167e07ac0f788971173363c1c3838b1b3e0c1a44bc22d16c6059c59282350676080410b8b470ffa1e944028d890dfa2832439cb37045a2d8c31d833b0402081404d802b02ce2c9459f81eb042e08d40f78b4d0fa62d541c68a07047206bc6ae87ff100217dc3d487ab0fe6204c109800b05fe20b638a873d16d11f4e1168b630402059c5928b3f03d6085c11a8b4705120a2c5898b650cca1bcc305823d0ffa1e94402888105d61a3c05d899086772cdc19d87c78c7608b45b143458eea2d9219dc09b02ce2cfc0f58217164a0cec1c382390ffe1ea43f9823513c22cdc5988b1b01460d1459187d31626059c59f81eb046a2d1c2238b3c8677059c592833b1636085c5a38121028e247a3d1c7a300250cee0b38b3f042e08d44f08b4701462c4c3e38b5513c62d3419d8b23036e261a3e3c217046a27841038d95164606cc4c346a9842e08d44f08167167e2d1c19f832f16aa278c5a642f9858201bc12685f50439090e15682e884832c4c10b8235168e2c6c0a181171241059e10b8b4703de087c1168b3716c607a431d8167070e0be412186770d5209f413f8b551626090412882c705922d7c58d843f00ca045c10987f1114e201417342418d5209fc1218677105a087c59b8241015a1f1a354c2430cee20b40b38387045a2d8c10b81ef049e005c05386a88487087c59b81e9045a2d8c10b8b4716ce1ba41218201067e0d1c1978b5516d22d343068715105a19c45b2870b0eea234c6c5482d867e2d540b3832f169a0e245af8345164605341008387045a2d8c10f8b370c7607a410b8b4703de092c1278625058a026c05387f31636050c58987a900ca045c45c803b090b1e9c0094243845a2d8c5a38b670dd2059c1c38217046a07bc12189f10e1618ac338820b002e093a121c22d16c62d1c5b386e9043e2cdc0b3838705f208d413e828104fe2d545b2882d0e162c4c1218b4d07122d7c1628b1b07bf050c08b892c848708d41168b63168e1ba447286630c160e1c10f8b3703d2085c0f78243078610fc6c58b5f0e260d7c1844243845a2d8c3058217046a2d1c0f78a35168a0ddc3ba83090e3a2da20b3c21f166e059c5a6832f07be090c24282811059090e0b38b4d065e0f7c1168b63168e2d9c374823504860a0411f870b1455090e1168b63168e0f7c5b386e902ce2d341978217046a07bc4f489f107461c2c5aa862b0416014402a8b1304862c8a1efc167169a0cbc1168b63043e2cdc31d81e9042e08d45a3867707be2c6c03282a704261fc43d2880510e60b1c5af889713d20e8c5aa843f05d21b6c3798b650c561a8244bcb1b046a2d1c13f823f1626050c08b892890e7121413f87c687bf19dc197821f166e08d45a381ef015a0b241268d5104fe0eb45898b5f054a0bf60a4812b1249059e1ef84b1043e2cdc1168b630c76059c3d287f10c4a1214140882d0cee09fc17e87c6905b2d1c1168b6316ca1bcc10f8b37046a2d9c38582a914191f1e5898235168e2c6c0a18117054e249217ec21f166e0f7c258822d16c618ec0b387a50fe2189424282810e222d1c1168b63043e2cdc1ef84b10c76059c3d287f10c4a12141408b650de609f45aa827f040a0bf41a98b5f046a1f1c6d58b690eea292a3e3cb1316aa2c8c0db899c890b085c11a8b4703de34cc4f0416787be12c410f8b3705fa0d4c5af822d16c6085c11a8b4703de059c2428051014e082c2f6862b049a2d9416386f30e1627c2258c21f166e07a411a8347068a2da45918715029a0bfa242cb1316c6085c11a86a913d201541ce8b2316aa090e0db898882cf225c10f8b3705fa0d4c5af835107be08b45b181e9042e08d45a38205040609f4140827f04022d545b28b130de6182c0b38b231b3a0a6c17c82a70552090c1228b1b16ce12145b487150eea0bfc39c814b0aa605da17ec3df045a2d8c10f8b370c7607a410b8235168e07bc17e8d8305f617742f287151646002c5b48055069e0854317820b0fe20a0413f87a516ca2c4c44086f315210f7e1168b63043e2cdc31d81e9168e20443d487f307be2d7c152835304210f7e10f8b37045a2d8c31d88110f521fcc31281e9168e07bc1ef8351042212c417c82a7055201742118b1b16ce02b433b8105049a09fc0a443df843e2cdc1168b630c7620443d487f30c4a203c3d2888110ee085c11a8b4703de0f7c17c82a705520e7458d8b6716aa02b433b824d040a0a0413f820116ca2c4c379860b0ca6121c0b38b231b562da43ba8693098a13346bd8b6082cf20b43e3814d036e00ec0b383db0322205621e838487bf087c59b822d16c618ec40887a90fe6189440787a5042e08d45a383df16d20d1c50389e1073a0a045aa8b650de636723d6c1c502090f7e10f8b3710221ea43f981e9045a2d8c31d821300ca2c6c056800d0c4a20543d68873101e1e94440882d100a))) (q (ReplayFast.packedGroup 6 0x1aa45b287751b021a42354c00d16560c940208ac515920a1c58981b702d2154c2ab8b6109b211d2340c00d165601040f383250c3607fc3f5888f11321f2c3fe87f1168e2cfc2ee823b047a18f4004809f01422d9c1078b1316361a043548b55052620e439c83cd02d11aa60068b2b0082079c192861b03fe1fa444d8885051e2d9437b876f1a951a0656489e105a22d7c20081c91385184e0068b2b04a609541278b3e8963003459584b10bcf09a412a89e489630e1c0068b2b164601040f3823b167e0eb41d18b5f16aa253421f81f90fd2226c41781b507b50d8e0068b2b02aa2c8c0208019004e1ff43f88b37168e079c2ed85e10422084c004806516360d8c1c3838d167e0eb41d18b5f16aa2534134843f03fe1f9c3f488a91136201c41782e905ce0f6c1ee8111036e2c4c34080d7050e2d921c6c1e704aa08e21b1c00d02aa2c8c0ab8159004e2d1c0fa83090bde17dc39187210e3a2da41b18b65071a08ca1b1c6610cca0d8c223c251167d0e360068b2b064a19845628ac9071a094459f866716ce1c0436b85130b1e197c6b0859b16c2155c504438d801a2cac02081e70bb607fc3f4889b0f821f9c45488070cc22b240648b3f0cce09545b3823905a22d7c20084030f0e07244e740c9801a2cac02082c5049e0a1c5af8253050a2c4c5aa81b7087e032417484c50db61a7a1b1c6650cc62cfc1648b66866b003459581e706a20d841088b3685fb0ccc1b1815706150bd62cd858e85172d8411ac00d16560c6418d8b2316d2085e02b867484070c440f8800d16562d544a6831306422d345b483610e3a34e2006c21f0019004611e80110bd1059e44d887a807706bc0d68030801b2d1c1018b55088e080c5aa821702ce2cfc59b8b25045a2d8c31d803b0bba1e944028b4705ce0ba437486f316ce2d9411a828d16260bf408b800d16360b445af4235845a2d8c5a3821702ce2cfc59b8b250c7600ec2ee87a5100a0ba43748b670de62d94335862b0db61a82101c21702ce2cfc59b8b25045a2d8c31d803b0bba1e944028b47046a080c120c6fd05d108d610b8167167e2cdc592822d16c618ec01d85dd0f4a220443b8b4705160a245b28b130de6182c17a86530d1e2d8424384c51af5080e1c6820306be0cd2101cb4708822d7a01dc38d065e059c5928217046a2d1c01d89e104822d7c101844313d5080e11a838d065e00ec10b822d16c60ddc4f98d990eb22da201dc167167e199c5b3866516ca179c1c68b37045a2d8c31d8b2503d60a2c1468b551626027c17e800d16be0b4458d806516621fcc43987a9029605543d3803a801b080c1c6832f166e08b45b1863b001a059c5928b3f03d608d45a381ef071610fc6c78d91167a1ffc1a88b230f52055469c87f30c02084c02e803085fb2c4c1c6832f02ce2c9411a82fd168d0e3659b822d16c618ec0b38b25167e07ac11a8b4d0c261ffc40087a90f561fcc409821104262cc41a9800900162c6c5af84b10bca199c17f8b67070e0e341688b550fa61aa2258cb37169a059c59f81eb164a08b45b1863b0c261ffc3d487f304220d4c5af8b3116361ff43d28805042e2d1c25887c705a22d9c37482e905d6111c09587be8f8f08041028167164a2cfc0f58b37045a2d8c31d8b4d0c261ffc3d487f30426002c00488010f56204c11a87d316aa0e3417f8713105912c630988010f56204c0b38b25042e08d43e389e10d520e1c25847c7966e059c59f81eb164a08b45b1863b0c261ffc3d487f304220d4c5af8b311636084c02e888b0ffa1e94402800d042e2d1c1688b670dd20ba417586b7087a044427e8107084e111c5aa833f07cd184e59b822d16c618ec0b38b25167e085c11a86130f8e0e1c1c6839316aa2d7c19f898a8483059c59f81ef0cca199c5b28b670c5609023e3c1eb047608e42f28009001e084c6b882fe8c27059c59f81eb1b1e184c1c6809f0f7f2d541448b128483082c1688051048117760f587f10ffa084c004823c886f04ac589433b91521efa01dc01300762c8a006c43706762d340068027002e059c5928b37167e07ac0f7822d065e2d8c105863b0bde08441a8830a886f0cec5a6800d0136005c0b38b25167e07ac10b81ef0fe61ea43ff823d0cca2d94315832f04150cee006809b002e059c5928b3f03d6085c0f7833b0fe61ea43ff8239047a0e343328b5516ca18ac3e4433b81361f8c006833b002e059c5928b37167e07ac10b8235168e07bc108821316620d441a9800b16362d7c07f822d05a22d8c5b386e90cce08f43fe87ff10021e943d487ab100a222c40982e90d6a10f43bc8437070e0bfc2588715041618bc5b4400d966e1f1c0b38b25013600345a6861310021eac40987ff0f52222c3f987fd0f4a21dc402833b166e2cfc0f58217046a2d1c108821316620d441a9800b16362d7c07f822d05a22d8c5b386e90cce1ad41748779087a10dc1c382ff0bba1e5c328461382ce2cfc0f582171b1e08f41c6866516aa0a2c5b2400d8136059c5928b37167e07ac10b86130fc600345b282970cca028c11e8b1b0ed320044668b30801b1f8c3098b550402081419d809b004e059c5928b37167e07ac10b81ef158a2b24439821104262cc41a8800d16360c1c18580ab070e1da41db85fb0e261c7411c82d116d220045b387ab0cce21c42f4860d0c322d8c5b084d91af6) (q (ReplayFast.packedGroup 6 0x1fa445388a911361ff4403882f04062cfc150830f81420e32101c00d165609a41d68b5f055610fc1b182e716ca044408b8b13050e035a075c38706c207d45628ac90bee0c14390871d060608745b4801500ea01cc037858f1636030c59f83a3075a0ecc1018b5f039e0aac0de89c681870034595861b03ce0a8412a80a10472200444d87e903f60c94591819b02e101c60338361168e07d40068b2b03ce01c40618345071e184c1288b3f061e17dc389871d043a2da4010805d00de089c30d830716362d8c188832d06fa02840fd8b550fca1f9c45388a90ffa1f0c4368807071a00441c58b6716be362421986d7037613f4075430f818607d41b0838f04a22cfc309807106120c3c196802116aa0874064822706fa18d432387e516c62d9c45386e90cce22240db86b516be1de421a438f83ea17d42fd821d00420c3a1a2c067068a086c1ed4345968e019c061836100e207d40068b2b03ce17d42fb86470c82184c1848b6716c60e3c188832d0dd2184459f81fb16aa06dc3f28b5f114e0b2c3fe8b1b01420d121edcb4700ce0d8403881f5001a2cac0f38ac9044e2d8c308838f167e09541c88b55065a0c2418387130e3a05640ab815516d22c8c020832503f21f943f388a711521ff4436880700222d9c16682cf16be073c58d80a1071a09041fc83f513950046333863700210e460068b2b04aa0d840fa80c90fca229c3fe834501422c6c6a382cb16ce2d7c3338d3a871f2d8c5a3806701860d84038800d16560b0c16082bf16ce2d7c374838f16aa09a40db438f96c62d1c5b386e9163607d40068b2b065a0c2418385fb0e3a05541278b6916460a1414183250e160f7c58941b7819210fc3f3877305d1030e1b0807103ea0034595801f004e026c183830f06620cb42fb8b2316aa0874020826901921f943f488a711361ff43e08345167e0b040538b1b162606dc0614345801a2cac13481e7047a0e34333838b1b0e2d9a038c1f5053601c419ac01f004e08742fb830e80e30a6c0fa8071043a0084037830f163617ec150844680e30a6c2fa864704a22d9c1518b3e80cf2d1c0fa8b3700ce0a6c1538b2505520a9458d8b6716be02b433b83ad04a1019e59b8b4703ea003459581e7158a2b2403388a70fca03245aa832d066a0bf40fe80330002000c0228041007a2d845918b1308a605540b881770336065c2b183450bde1c8c39080a90b1e00c423f807108e2136c2de83a503620c1c1af81cc868b05540fa800d1656079c69c830d06a20e1c1d1820f167e1fcc6c2823885fb0cb40068b2b0c362da438e82fc866b07d40068b2b04a609ac12a826d16262cfc5b280a71aed0bf6304873c8193003459581e7077a09a40648b6906661c7417e8b650c2e07ec0fe894d008a2d8431685670e810bf60fa871d05fa0ccc0068b2b03ce2b145648627029607e40fe894d0c3a184469c8b6116c60d9422980570ace3584239414b8c4e00345958033008a010401e8b6116462c4c229856709d103260f3861b064207ea033cb37168e0bc40fa800d1656079c3f887fd066a052c1888331065a0ccc5918b5516d2010413481f90fd2226c44283db01922cfc1ee839107160e3c1a28771001a2cac0f3804103f21fac44788990c362b1c5618475047a17842f286690422084c39b873900ce1d2c2aa835b0b5a2084455886488eb0034595861b03ce002404f82131626178c31d873916c6155c30f8b6100a620e21a2c00d1656186c5a3826916ca1dd437b8d4a8193003459581e7168e2d54134804103f21fa444d88850c36032433b8671068a179a064c00d1656079c5a38b5504d201040fc87e911361f043f388a9100e1a0458981b701862c6c056824f04a211d414c82c916be2d9c21f863d05d2084c374800916c6187c0644681801a2cac0f38b4704d201040fc87eb111e22643f4889b110a1f9c45488070c36029c1278251050e2d943ba85e7058e0b245af8b1b087e01941738213022217842f186910e7213142ab80d900a62d822f3cb6516ce34fc258c6630d1911d60068b2b168e2d541348041016a06dc14c80c316360b1459640c3813a045c06143db801a2cac0f38b4704d22c8c02081f90fd2226c41787e71152201c5b487fd166e0e1c1b183dd16ca2cfc33883db086f187c119433590621ff43f881f5001a2cac0f38351066a0d7c10786350bb2178431e8b5f000200240328b67163610dc0fe823d0fce2cfc4548677059202b44038251070e0e8c5aa843f05d2103436d87790da910de0fa800d1656094c135826904aa2c4c5aa8b3f014e0e8c164824882972cdc5a381f5001a2cac0a58307061617bc2fd871d16d2179c0068b2b0c360e1c3fe81e707ba2cfc1d683a316be2d5421f832103f61f9c3f488a91136201c41782e905ce0d8c36d8b650d420a1c21b43dd8ffa1fc411d82390bc2002410943db870e0eb45af843f05d20f6c36d81b70d420a1c5894363870e003459581e71b422cfc1d683a316be2d5421f877507b9052e3fe8b37168e07d40068b2b03ce009c00c802f029605640ab8155164601041b184b1061217bc2fd87130e461c8438e8b690c360c940ff87e90fd6226c44788850f9622643098681049e1aa45aa828516ca11d43b7873888eb0034595861b158a2b242a9855716c211cc23a8d61098a2d8c379868e8d53003459583250c36) (ReplayFast.packedGroup 6 0xa2c5af829b03ce2d8c308814b1012201444d88a70fd21ff40fe8033000600f41c68b13167e0a0c05380d68297110c120400580222d340068b2b06362da40098b4705162d7c14d81e706a60b9c5b186110c760e84108889b0fe21fcc44288a711521f9440881fd000a01140a5830116c22d942f282350de60b42173c011169a0a2c5af8353001a2cac1898b5506362da418c8b2306220ab40888b4705362b14564862108860b9c5b287450e7a159438d812b16260a3c02780a901ad0b9e30b86f707420ba444d8808855b2d1c1458b5f08820ab2005c00d165600445a6828b16be0d4c009829b03ce07e43f288a70fe2203c107800b05f50ab60098b4705162d7c14d8011169a003459581e7055a2c6c17e8b37059e0b045b38b3f0cce08ec3ff88a9100e0b9a17ec35305ce202444d83db07410bde3168da6855b004c5a3828b16be0a6c0088b4d001a2cac0de82ad100a229c3fe8831081e102c3bd835316ce2cdc161830f167d0ab65a3829b05cd004e5a3801305ee2c4c0068b2b007a09ac0f382fd03fa184415642fd968e0a2c5af8011169a0e4c59f801305822c6c17b8b13022e02740068b2b007a09ac1618b6707122d5414d87e70fd222a444d88070f820bac06386db1a7e1ba42628671050a2d8c30f86a285ef0a2c5af8011169a0e4c59f801305820b0c0f9838916aa0e1c5a3800d165610d41f48b651a7e198430b826d05ee1fa444d88850d1e1314141814701b90bde5a3800d16560a2c5af8011169a0e4c59f81f3070e10d45b2826d0c2e0e245aa83e90cc2004c1618d3f05060a6c0f382fd03f6220c18888a9100e0ba421e83e680270a2c5af8011169a0e4c59f81f307122d541c38b470536003459581e7166e0d4c0098b1b05922d9c31e82110fe2229c44087e505ee2c4c21a83e916ca198430b826d05f90bde0068b2b00222d340f3826b007a07e40fe831106320c6c304861d164636a45b44013968e00345958b3700222d341458b5f06a60e245aa8393167e0e1c14d81e701c6019416d820f0cee1fc43f988a711521f943d383dd03f20bdc1f48b13007a02740fe85df00250fa60f980a70506093a1eec1f3001a2cac1358613014e2c4a1edc5d903ce1fd410843338fea1dec44d888d0d690a2e0088b4d001a2cac0f3828b166e0afc16682cb168e2cfc5b38b1b04aa199c1b188011006226c41a87e9110e07e4188831906362c8c5b482fd0c1218746d442fd80222d340068b2b03f20c6c5b483191646079c0fe8033008a052c5b08b651a7e19d4168c4c50d1d0a2e14d8011169a003459581e705162cfc17e8b650c2e199413082d106220c6418d8b2316d20ccc17983a11136200411e8003001207f4075820e8743079c3f487f503fa00041074333801a2cac130861703ce2b145648da107ba2004453889b0fca1fd40fe80330002011401e8213041e2d8458986350c760d44229862d0ace19d42758b6308e605e426d8177094a126c0cb802d02a61c7a17ec28b167e003459583e906662d5417e83a1073e0e1c1458b3f053600445a6800d1656079c16883dd06320c6c4538b2316d21f941ed814b03f90cce1458b3f00222d340068b2b0626097416842fd887e0b44188844b07d50b461458b3f001a2cac0fc82fd0fca2c6c45382d106662d9a21fc28b167e003459583e984aa2d1a145c011169a003459581f3058e2d1c5b3863d0c4a1fc445388810fca0a2c135826904da2c4c5aa8b65073a10d2145cb6700222d340068b2b03ce07e4188831316aa0e7422583e916ca34fc30b86630d1e07f4262804505150fa614283e883f3003459581e703f207ec0198045008200f430b861b16c22c8c5898b6516d213b433a44358ce2029c143824e87f31dcc3f343918c820e421efc6270d4d0f6e0068b2b158a2b241ed4335816216f2070c1f50669037606e801701c10f6e30e861716c22d9402b84d90ce90e9e323867709f608721c8c06f04390e2e316873c8667199c19943638cce0ae4050823c85fb019415981e706c6084c2ec85e103f60bf41a2436383ce1fc43f988a711521f943ff81fb0bb60d1605082b304790cce15a863d0bb90c1622784cd08c90c0e2de80a909b6037a17ecd750fc908e600a8104840707d4199871d061506de434883e81d71a0c3f240c989ba13bc2de40c3809e05c2038c6dd0961019e23f803080232d1c0fa800d1656079c033836100e20e1c075829b036e2cfc12a80c301920e445aa8227065a0bf41d38b630406180438983050e3a2da411c87e5114e1ff4436838d002202845b382cf163508e60068b2b03ce2b1456481fb03fa0c940198045007a2c8c0188b61162602a42b18176840700345958255053607d40f38d3904062c8c5b38041059e07f458d87e50142229c3fe82388193003459585f70c8e19045b38b630c22080a061c387158a2b2400a802100ea01cc03780c916361c8438e83030b1e030c5b441b7968e019c03880eb0536003459582c3057e0e8c5b38b5f16aa09a40db86e9055b089c5b140eb870e0d840fa800d165603ac064821d044e191c5b18b670c221ba41018b3f07460eb45aa8b5f04d20ab40db420383ea003459581e704aa0a8c333823b1002226c3f481fb03fa0c440208d39164503261c3836103ea00345958015003e0084037830b16360c44196833316aa2da406487e50fce)))) (q (q (ReplayFast.packedGroup 6 0x18846a2887f8bee1cf243dc4bd09f121ce38d873c90e3028c06b486f8ece1e32436c57d10d716340ce4869839e040607f8101006108f6037823c90cf14b46aa48658c6235a223dc47b0a85218e2c4851c90c310bc0e4485f82fa065242ec05308e1216e2c681c890af16fc0b187350ab121563aa842f0f19214e03c84ac909b01a404c484b8856210a423c099108b00840b848438ece1e1a420c5e30fb920fe02780d68d7f024423484a8897f12fc35f8514907b009c0b847a38f461f92339c6730a22130a41dc4790a0920e631386a0831b025432e8149028e12ac02980a301bd061e0c681868bcb014c06f45038bca140a3a2c18500611cfe3a285ef0e7d20de69b83f905dd20d63088d36906706140ad4831919634da417c7550f0d20b631184709053029c06f482780b218c4105482389aa16f240fc049009a15aa0c3c187006100460fa80108a37174c28d41fd8c3a07f217cc1f305f101c63058070868b07a41a243058c2a0c12007c28f001d0e9e0f983a6866f0cdc4fc420f83d2083a11ec1f11a8d084e0f4821283d707ac11e4461889e1182231c44f08c5117e227845e88cb113c232455b8a92156a0fdc1e703f514162e685048ab315242ac41bf8ba206fa3bec5cf0ef914262e685088a07173428145078b9a141a0ffc1e703fd207641b881c8f8b21ac3e247b791361eda2f4c8a90bd112164548484903322a441d47e791521f9a40bc8a911051f8645187e09027228c45048119146206238bc8ab0e2d1f8e45587e2829f22ac0a7480f9156205a3f4c8b10fd1200641a88908fff20d443f47fd906a21023dcc8690f711fd644788328f97223c3e547a3914e1e8a3f8c8a711111c5e44a87168bd321bc2f445ad90ce16b23f4c8630b591f8e43285ac8aef217c2bb47e190ba15da3e2c8610aed053e3e2814e8fbf18ec10ac1e904291f5e0c081c885fb175417e440b83ea102a1c8c1f107210d8e0f58362851707cc14547d583e62cb23e9c1f51ad50cf619e8d988fa307c442947cf83e6357a3e4c5d51aad1f1e0f98d50841707bc10547258a9e1c923e1c1f31a99056e2a8815a843b07c410e424983e609222b8c54b0ae115ae2a5856a8adf152c2b744c388ae130a238c45308e1145e2e9851684a307cc128424b83e6092a127c1f3049d09360f9824c8a33174c28c45158ba6145228ec5d30a391e362ea878c8f0b17543c247898baa1e22186c1f506190c2e0fa830a860f07d4183430983ea0c220e6c5d70399071e2eb81c68393175c0e447878baa1e1a3c5c5d50f1511ce3a78472886b07cc21a47bf83e627f23dac5d71a91073e2eb81ce8f5703e40d584270397175c0e542fd8ea60bf21edc5d707b513463478dad10791266457886b108d0c3e23c84d109320c3c42247a98b321cbc21286cd8d9a1d6a3d3c0ed01e600c2212c5990b8e10923d2c8370fad1dd63b084030ad9052e2eb842f02951dce068803083f317540fc47398b16067239bc86b10ad0e360f9838c8e2b175438a471f8a9216440b287330b821562156c54b05591c56364878885a310ac2ea82d08e17175c16846f38bae350a2d3c5cf104a208c43588a3109a22d428385a70ef910962a4816108491b562d885b307691096397855885ff175c17f41f9884a07e2367c50f02151b3632b889e8d531d7c348c35b0d030e5433ac8210cd322ac41446259162207a30dc6cd0bcd184e458885b0aed179e3a787530c0d179645b85e39126212a2efc53b09ed17763a58d408bb70a7466f456d85e6353a2b4c5d70856350a2b1c54f0b79146e29a851a8aab175c2aa45578b0e16342aac4131a8513ee41b87e089d3228c41144b191461f3a252c5d5083e1e1c2dd81c889371d943b1860688eb013c0b8802701bd11ce2a787630e490ae615c8cee888f17543b3842b0f1911062a585c90ad910fe2a5856c8847152c2b4440b82aa0c1a1fec5d508621b243c543e98d9a1b3c30343e78c421d0a1eec6bd0d86181a1edc1a901da071a1d0c837104d0e36338824c87130bcc193430f9156210a180c8a310a90bfe211818b1a850bf631f878485f721ac3ef42e791561f52168c1811a8507f602281fc855b1724233856a8517029c1618d30847701f43f888a70f6908d632586490b1d084633b86d483f31d9c0a5c7550f0d004e30687590ca10046101871d005e181a007c4ef01bd000e0088b4d001a2cac0f38ac515922d1c009800304a60954136826b04d22cfc5b28b1316aa07cc3388435014e35341d580c900162c8c0208319029a003c0ff87e5114e203c17f871507be2da2007cac9158a2d1c0068b2b000609b45b28255167e09a45aa825303e619c46a6826b162610d41d580c90c121a9a005c04f01bd000e0098b47053600445a6800d1656079c156800300162cdc0fc87e5114e1ff4407821105fe003c1c6814a8423000c5a3800d165608445b181f90fd2226c44287e71152201c3f288a71112203c3fe800b166e004c1458b5f053600445a681e70bca178c11d8b3f05862d9c37486b505d20ff46c18235164509061a4873c846b000c0058b37055a04440098b470536003459581e704762cfc1608b1b022e2c4c02780a701ae036414384c516ca185c34742118006002c1138b3682972cfc1608d7c800b21ac3e84003800a2cdc1138011169a0034595831316aa0ab40888013168e) (q (ReplayFast.packedGroup 6 0x9c0d381c90896106c61b8c25043a09441e48c1118360a745104593834e20ca2c8c38300c6253a201ccbf04aa3372194c1a507921d7c340406386ee100c1c18063065216440e883a192fa1e3c4bd432983a225c44b3896d0e3e0e84194459186fa1cfc3b384150706100c031892506ee07444b8896712f6234c0b28c3b080e1e6c3c4895d0d9225da201c38300c60e260e8897880c724941c1837d06ee018c41083890b22112c4ed8a5f1556164c39f8ab70e6a215c0ee8c3b10b2251c40e8403133a155c55c459180c6276c1bb80630712164422644038806102453987a3143d16461f9841f0826297c55c817d0cea29ca1c4c063070625e2031c38306ee018c2c88389083e10544eb815f0e661c7c42c881d13a60f1c19382f313a10e261bb838300c616440af844b124a10f430984130c721ccc2e0871f10b21d2440e87a50712262c0af81a3078e06e460f832b03ba00f413586fd0c2220da31cca5b11ae29ba309c9df0b571e3c4ee45918b22104c4a9459192e21ccc38f816512ce21644b6881d0b2112ce399871f02ca0f1c179873680c70e0c492837d06ee11341de84b30e661c7c0b28859103a0c9c03186130b5618e232bc26b04f2308a31cc96705e625b2309c063089a0ef41bb837d07062494259873302ca1c7c42c881d064e259c179875b12d9018e22683bd06ee0df41c1892509660594399871f10b220741958657113e1ecc42885491312256c3a5817d10be221c0ee80370c221cfc56f8c2508a2184c37e863900c625ae329807d12bf1ee443e418d8a7a06322d5c3bd02ca1ccc38f8859103a0cac3d285c107c6155c39f89c513ba16ac612495b889a0ef41bb837d0706249425981650e661c7c42c881d06560c0445687a50b8222944e8855703ba256a2abc7670aae1e1a4adc3bd087a29340d181b9007a1cfc53083ef184a1e6c3af82530eee20c6177861710622022259c4b312b32abc3c78aac91af05f43ba8aae89671cfc25987670f0e155c4eb44b38baa25c40af89d714b62ab453789cb0ab61cc42e381a311ae1d7c6168adf15b62b7440885ad06120c1c2598723034e16f24aac50f0a85254602380d8926712d4283492183ba24ca482c9450f2a252a481c2050bcd21062db8788904320844db816312a120860af816512e51d160c487448fb3104c3e2c3e308991e8e0d5874d81f2072a33ac74d05e619d2340c2f308021a04194475b82ca1704399837707061c7c42c87a5103a24941be873f0eb60ef422583e3065630943d1878f12b616ae490826b0b5606e23d1cc3b12aa25fc4b5895903561dec2048255039630fc4af82c918351d6e61b83d712aa1b36209844c8b7f106c07c81cc894b15f42bf84a48b230bcc1e383268ab716cc2d8841f10b6156620f87868a031b2438444778e961ea21c4c5910d9a1562194c17f13c90bee0748841037d053e1678bd281cf1cd461d400582fe17443a5847307060df42a480050b7e1cbc2ac879b10a20c043ec861308ee039c514896114861d7c0d2840108a216b40df81d7147612cc28080e3125614f428b8a3e81cf1d2c39785bf0ab2195c44f875b0c9e21643d9881d0f360e0c46b896d11da23bc538845110be29b44ba80790a7a1c3c38884ab0c520f72002c54902fe17443a58a47120625ec4828a750e660bcc0d284010bba34344108825083a203c32b814f000a0bec3e28a2107120ca42ad885f037e039c0fe803900c61e8a4f2c4010bb9278e2df872f0ab221644e989cd103a235a39bc737064d27865da825f1979273e46587c0939729bc1798a5a938f08dc6298cb304d62e7a4e1c65d0a7a12aa4ceca4511ae29ca4c8c7310e5e29021ccc399131729d43c78a7687330e64452ca610f1e298a1ccc989114a291c55687330a921d2c4bd8abb13ba05f42018398914b26243c78a49155e25f439888d70e6e215a38bc7171316229465882751731262e12a826b04d22e72452c25d04be2eaa38bc71718be2e0c1318c4c8e2f1c5c5c0826f18a1227612a826d04d233323e6c25d04c233b238bc25904ae2e1a312c25504d62e9a2b9c0550a6718bc105448d92fa277c0eb894a891314cc51f44518a92122442888590cae184c3d9889f032a12343ad4399834a1d842e785dd05e62084412862509d21c5c407866905f61f1444e88b507120ca41cc81bf08a21d6c3be836303ce184431c8d64891315242b9855b131606543e687b30c262294244498b89161254309889d0eb526262c8859912e10e261e28388930f09b4681494d8c5625324bac9d312da075c49a43a1874221624a6c28d041524c65218795149110ee2eb85d5087524a64948946925b1ccc49847498e921d2c531492992f2075c4ed492587060df40ba492187aa1cc42c885bf0ab22164180881d115a0cac1368776923f25ec0eb89dc91cb0a1c1c6481b882208fc1db4245848a181a39bc7371035235e1e4838891a71ccc3988974917315fc0e448b182fa1dd617984030e9a19d63ba867506b522be17488ab9b0a201a0bcc6c90f1505d60bc801902e922a629d8142914f005c04c42f9815a0be2420c8410a11228e053824c9143105444dc6c90f911226244875a91331b1c28a4897883a1b443c5489589361e12449c051041522463b383b4911f106424d8786911b1e6c501488b8ffa1fba444c62908e1221e3a5875a9107) (ReplayFast.packedGroup 6 0x9ac62748b9809e05da11ec6470479129e2538231095122de3c4878b0ea6126a45ac41f0f4d22ce0298857814603623f1c5410f1b1c4428787088efb07c40f782328ec301542b8475b8b6622e42b746b180aa01642b546ad8be6006c30181710e7a10fa2e7c21d0ea6191c3c645a7811e08cc02881488b4714b442b45778da21f222a2c71d0a73189c39e40578846015c21f452386121c8c39087868a071cf4316856a80af015c0b844af8a7a197425744b1846a0872244c545055a150a1adc58b0312145c260803085cf16e40e742ad8b360ab20dec59b095d06d612686770ce21c320adc37d148a0e0c4b0846f02b6169c495808f133607444e681b5147a03440a4853b037906d61be800511c2238c0ad838312c211bc2d3892b133607444e682e71416023c5228377144e06d40a4835b0a7a06f62848930836b13141be800511c2238c0ad838312c211bc2d3892b133607444e682e71416023c1bb8a2702fa29143a58599019e014c4f78489028e06d407d8a3b147e06f452185230d0a0b7c3528cf689130d6c281848885cf106c07c85bf03960b9c4bf41b5828e052407180fb009e28fc2e68479096a14842bb8505036a212456c87e086b728ec0be874b0b32147c2588a3f0b9a11e425a8503027e038c28288490fc2168c1ad8a490a13107c226435b88120d6a281c74b009e014c09c85030ad616cc0e5841f12e9140e06789ef133617142bf875b0aaa071c1f9841f1452067c52483cb0b9d12c629a8931083e03ec0e681cb027e0b9e2bf85b3038b013c029856a82b70df41c1896106ee289c522874b0b320b9c2d3892b0fc60fcc4cd81d1139a104c20d841f1452282c524876102b604fc0a280950a3e28ec0e28a3d06b628fc29a893086b71ac423c84b50a061df20e2c53b1261056e1f9817d11c6238407180f301f603b40e281c3147e00c4358877d116a22dc25884e90bc60d6c178815b02ba065403c81490a3e1ab428484b508f228f429c8a3a8d5b147c28385050d5a11e4521853d14751f8e1be838312c2238c470899b03a227343d3c0630f4d0b9e1be838312c2256c1be838312c20b9c514841311ad0b9e1be82e713360f3452346698e8a071a1cbcb390326304a173c37d070625844a6899d07e611bc1be838312c20ddc513817d148a1d2c4cd81d1139a107c209841b149228a4505876103460b9c1cb89310efa1aac33486b10a6a28fa334c14704621c3a1cbc8b3116a19a4274839706ba0a741598be48b9f1d842e786b1096a1df445986690fc60e5c56782a115e50b9e0d1876107e602d447188e1014603cc07d81c5038600c451f86b10efa22cc1738669072a0e5c178823702b627bc0ae80d30372171451e4577896a148423c8afb0a0a178c2bb499d86fa0e0c4b0895b91ae238c47080631312028c01880f3129b24ac2d3c1dd133511be1be838312c229141bb8a2711c62384002844b133607440ee89cd1256018c23785a70f4f1e9c4c445a7809e014c3ad856b0b4e156c524475b819e27bc0688a3d002e15fc2cd86f30b7e073451d8a290492282c07d813907fe08dc51f852119a5169e3c78a4688df112c1be838312c2266c0e889cd00c6077449583bd06ee289c0be8a450e96238c4708005129a25fc505895b133a038c07980fb01da1d6c51f8031011e052428f89b5039215fc2c6846f14921ac42d3835d041a2cbc0c98c21053a305a237c55b0ab215ac21f876308de1cf24dac51f147e256c47188e10b66067c2dd81ab145226d452487890ab215f43a7856b08d211bc23683dd0a7d26d60be86b10ec2169c3be835d116608343348b2f072e064c14e8c20933b04fc04789888eb703b43ad498980c607340e581891ab125fe03185bf01f206240e5813f0352023c018494d80c624ac0b880170092015409f814901f2282c3ad894c92b710241ff8a490aae28a23adc0f912fe0f8c523875b04a219e43c4895a92ff25fc124494d929a28a44bfc55712eb291c4adc78f149125361ff89c713de0a5452388e311c21e3c3cd8a4914861c0c34d8697124b179c3c540ef81de03d401847a9811e021c01847a380a22532002c37d000a1e8c3d488d7939a07444cd48d3880e2fd23d4c00506fa24943d18a4514820ddc5138a470f1e2924397817d0e960e0c4c488e311c21cfc20f899b02c21e6c3d48adf1486193c0ee84510aae018c4958a3b060e113429e847307de1c44387869b07b9217e051810890af1b1c25c870f0a2a196432d85891129186e3c3861b0f1120ce3b384150f0d20863ff87ee8f470df4002838312c11d6e07c80ed0f8d1d0632e870e8c73104c0d583b48b8306ac0e54591890603dc28b43998bf61d020dec0951385018e0d381850391001603189bb00c600144da414f91161182002c063137a24941be873f0e6616440b1875b08960ef41bb838300c6170431c898910ae1e3c42c881d064e0bc40a789d3149a00141cc414f987626844c289bf06a6101c0de87c91822053c4ca475b8b220df449283770706018c2e08639137a1e3c4d1844d082a26fa39bc415089918e639f81630e66262431c8c37079226f231cc3870e66112c61d89a10802278c4ee45c180c60ddc4d085c100c618e422589a30aae19d64de878f137d18e636689a28b8316440b18733124a0df41bb838705e61cfc6168309060e055c2fb85fb0042))) (q (q (ReplayFast.packedGroup 6 0x17dc10e467b8cf60932340c005070903d604a80f48b2f077c340438f883a1c521b6c67b1ac903861b682bf075a03841c7825088a3165c22849318a9624c2356c02d0d590d6e0c2835a911f1d54447430f8a420c3a431c8630f1521be214886e970f09cc5c3446b8a6611ac10546a38c5608043514dd581fa14bc6e9c4b90a3111b6236856a9ba3139c26e85149b9f206443c4dcd8852186a2b1c6071ab6158a6e5c75508321e2a339cdb50ce537263278886913312e429688989b8f14d444c4dc588e60f726e1c01b005a05c26e0c0a901bd36fe33987869b7b20043fd4dbb847e0b4a6dcc0fd0d96146a6dbc69d053136d63148627084536ce0bf81be9b5b024c0a44dab8ce21f0a408c811105536a6047813e9b4f14ec0a44da5810a334c0a2446b88d615c26d1c53b0289368601081b088d301bc082405b88d2207c0e286b100b519f619489a0848f12ec123867c9b3f0f3c4d34d9d90220c9a1c5c56b071610fa6ccc53d0e2126460ec894e8e671ccc4c88a468e670c444c887331559130e33d84c2913710a444d406788aa019a216c755085a05e26c8c7550f09363e30f865e84772cd4030823a9b1717cc301873c90ff1a6c31782948bd717ac43f4d898be2180439e4d87843a1204323851c8beb17ac2fa454d8bf218043ab854c9b0b17c42fc865e9b0703f429f4d81814635f6034810490cb01644324d798ce209426bbc7030f0916b63f085ac9ae70b143ea4d7180aa351a6b7c0a3020935ae2bc84229ad3055418642e58d0a0b9405e8bb29acb02cc128447f88fe0bd2416c671049d1286250882c9ac70554198830a9ac305541da4d5f8e361db2045c47f011612b26aec5ed0bf61cf26accd4d0a7120be20c882e9aaf1d543c54d5584320b4a6a8c6270c5215c26a6c5ef0bf61a7a6a4c6710495351e315820a9a8b029c06d4d43860216b26a0c6cb01fa146269fc23f05a934ee05682da9a7310543e44d338d2e181a4e1c9c30e1111ee256847b095534c6317873c9a5f17543b38d63076d0e662f6839899ef005400b8104950f196432d849a947331a43e68cba946328e4398872f146128e651c8733150d153622a854d0b1d334e06580cf006132d654889849907120c29f499d933a320c136825519b5320e67f82611979086e10d827304b2335a10dccf504ce32d203bc18300ed03d607a847f0435319e5be8b7704da2dea40ec25910391ce66738ce9099233b2041c57b0e71020604080010105315e21386f2989f1d543a7830a987f16e40e3468183c624520edc95303b624320d2c1a50d01221e2cc888695b3075456c45578856155a3e6c2550f99206e1f1881a8d7f166c35f49e3814e278a430c18b10c107f60f381fc860b00fc18243a785860e9a19bc1f5066d305e0c085548ae70d3c2b946738ea61d3c24d83dd0f110bd62a582f4815f16f40578672875f0ebc2de4bf591ca11325e9c9e905252da66738be90542331a5b3c53516cb115c22a889896c7181c596890096c3112466e4b5f917e07444614b2d8f36241a260c0f10982145a4f9c9f30d3e19b43c24aef8852210a503c0ad0cee281a576caed165a2bbc1348ae0965b095c5964aed95ee2b8c12e8aec91cb029c472841108692d364e2895703a2263a595c015003e036a57ccb2b169a09a413b8af8969b2b8c1388ae88f7b014c31487bc968f1b143608606967f029c47247258e4a181a59ecae315f2098457647fd80ca1ff259ac1e91669086e10d8076966f04f406b4b2f83e6093c2fe8030965b09545734b2b960a2bdc1368ae6964b029c1244b2383be254a58dc7ed0f7201ea589c07d15f71ee43f64a0984b22822579c9bd0bae2b7e4ee8add83a225ea56dc9d515b307444b74acf8cca07aa2fac5f50d3d2b2619783b4958f198c3474ac58226017c03d4ac381d62902557c1e112392a460ed81d5122929be030891a94db018410a4a5b8f3a2aea51fc2c3147d293633381ea94971ba4521c6370ca5290603282bd123718f41094911923607444884a3f8ba6175433b86470db128f62e985d50cee18fc36c4a3b815a1f1a51ac7b7101128ae10985758ca60d663ff87fa81cf0594073435786b215d41ab4a27815a0b0412640c5807e11846b780c4941b00dc69b4a0b93da1a3a504c09f0cce0a8c17588ab03d527f603289fc940f0b2412649fd8c761ff615382eb1b2e084a2ecc5d90bc21a3a3ddc07d0ffa1eea3a6c41b0e9927e638e830a90af011c09b885693e719ac34f49f182a602ac01845cf80de173a20bc18b082e07324f7c59d011a05bc0ce49eb9756317c13c8cec93d3092c12880a705312796338862b05021a8a4f1c27f00a2037a1c4c9db071226ea4ebcc6b04ea2ed211cc23901b127364e68ccb18f6095467549cd939a095c1348c56939b319c12e8cb8939719dc45149c7938e31ec5df826b19d5271e4e38bb104d22e2a4e3c27504de319a4e1c6c70a821c424dbc023004a179a4dac9b5136e320c1388c74936f09a41368d14936b3184679827719c90cae399832a903b09cc66a432b8e3e059442c881d0655267662d8c8b04b631aa4bfcb8f191609cc63549758cee092a4b0ca4514e60bcc52f494d929a2584670825518e1258612d826118b9256e0138176929b330c657826d189d24c605481c501ad24ae4958b8504aa2ea2495c25f04b2317246bcb9b195e) (ReplayFast.packedGroup 6 0x214c47a433191861b5445f833103be23ca198c6d50662231a36ac6d5118e171460b890111e61e5c48546d5918e0b442e2c17311dd0d3e211834f0ad50f866c481710ae10cc62aa857f05fe104c229802f0a920f842e283e108a615bc21183310da917162e283490ad5171610186d48a93114c00e802f02e236242b744478a92111a2b4c84b0a9316342b4424186160eea0b9c90102e62cb447e4173863e23e462a88c3117e07440ee88c7117605cc47b85c5096a068c45f85cd120e1d7c12088fb064315246a184248483241c45f81d10482231a0b9c8c303460e1c22985fd00560c84483824f11a223540b98241848231863c7890a82e7230c48385c7117e0074300802f0be205cc47d873b0e5e10940b08859183630943d282590371090622986010be2156c2528423048215aa46ac3cd0796235262ac383063d314e20f87d68a0f332465b826918a90c8629d80d3064112a60728506831710bc0a5818b09512eb61678108951f2a3c6308c5304b22e224f6c6630c2e1a344f68a0c951f2a3c135825f19652a3e5d68255173d1aee3388a268d731ae42f086ba94b72ae452d8a8e969b1a6c6994b178262125c0404a059686280e0908b189403106c20f88759446287c3c78a2083d307a431e887493ff10c407c8ddc93ef060462b49f581d62832299c6b10a65211e024884693cf028c69a498f93da07f24abc039162d223e20c8d570d86223a159cc9317ca0acc65848cf8332085c256488d80c60c1c64d4775839a072c2c685bb0ab1155e41584e906ad148e3ba8957111a280446888cf13fe280c3ce89fb02b60df41bb800513ea263c2ab852313ee28141ff89e7071e1b24339c1790b622a1c384857d0ce528161e482f307de34024c7ca0114061e744fd838316991dd64c7815b07060ddc3ba4957940228143c78a028eeb38b43ba841316991dd64ab89f513ee28140be87749c5b105420f8a0113ea27144fb8329140522364468a00931f27ec501879d14011dd63ba898e9c57187c38086a09c53017c24a807d12be1952196c39b065a0c226f5cdeb0215128627084a08607014c1814e278c462172712c59d084515d631d8495007218545c38b350d0a15d2711c5c90ec128ae31d8065145501fe43c887d02c61ee403f4e218c760d62026c04d1111387e6ae86a69baf17ec353434d869a1cf265ac34d0a6531ce30e84631117222c0fe476180b21d8242ac8610b762152533c0f90f4e071440f813e90c71b44420c84110c5299600f80d894bb299c52e8a6496df1b443c44b3184e62d62459c4e111652c5e3078dd6958706ac3b3842b076d07ae31e8667056a07aa1a2c6831aea2cc42f0834486b3084c1ac8650956b187c34f4a858b92119c2784a3783ea07cc1dd49418236045458740c5899a0312497c267189924b6497892d128128c65188a93150a1cd451b4aaf962e04945b7492d8e5e24b2378c1f91bc625d43c246e78de21b9c68f86dd1a411bc66918d270de234a23e6caaf113a1f346584aaf98be31f412d8c50882f03ec20b4a9183ba249a536c9c903a225724c0c03714da03ac69b48d385521ada282c0e911a50bee23c82fa89f713ec282449989321dda427c75f079a068c1ca45d1829616962dd886089f71744424884f0fc213ec2d2479985d220244668a4088230934208824e8ed31bbc00944f58ed20d1221fcd510ae210fc276859b10b90c8e264849108c106763cc819d156a1e5454743218d3a13d218fc8f3120e1e7448043179442287c3ce8a1683ff2b0c0ff4315862a2a444d481d312750c5618a8aaf13a90c5665a898086270c5418f8e1f06420c4c6164315862e0c54640831d18d90c5618a832318e50c5e5ff8c01062e301a70fc31f184e0c6c61b431f864a0c7c18c8d068c27184c4ed4e1d92fa386e4bd8e198f1e25e2246c48d123f252c3c78948891b12343c7891e958f1b8c5634e178dc22b1a617ce17008201146174e179802010c63b4afb80722bec03e459f8c2207fa0f5c213001207aa254c5bb039d02262cf8067006202242544e1580d2217a0d3c1a7038d060e0c180f3038d384e48681e112dd38461af830683b7076c4b74e0f8052006c06d4e0d8c5a2172705c6210e793826010802702111e665458ab10f322ae255aca89033b1e5c3d08ab482af0c1c20581570339381e4ed89d90f2a277a702c1530361380e47788e91202241c4718329118d2bee57d81fc9c030f8c39b4dff937a37f63cd89b89bf702b41284a5d8f3629726fcc9dd1bef1e6c4ec4df587fe1a426f9c42b0356210c3e4858d140e073a6f8c78f0f362ad26f7c0ad049115462a8854b02ed2e1e3078b3508c220643f941638c3a1f9c40c816303fd09d613a8b869a77092c69d824e80b7166c02d4ded8cf2093a281c59d0883172428184409bd7145428c8483020937a62668de7813a031a4f5c065054e084a13acde704ea09a41358bc084eb379c5d9827513d5379e13b827904da2eaa5c3cde7170e2e0c13d89ea970f09c45c34de798d22e341378c7c9bcb104421083849bc719e4125474382a605c22a7c54b0a9e1d0a6f0c15b0709377e2c581c69bab1b2c6ea45a58b4a06fa6eec1810399376e3b38784890b01fc0b1c16308c502de22787f30ff2206424287b908c202dc03e4dd9806a182c2668dd7892a11826b2c3ad0f8d1c5618383090042)) (q (ReplayFast.packedGroup 6 0x20f2039c0b50b621d8c64d87671ad2167441283eb095205ec2d4823500e62a2c4ea832906f62942039c3cd0eca1d9c2dd85b50baa060443087d70f021dfc218807314a2285c1798d0518c2326205ac8250ece0fac254817b0b520f340d182350ec616ec2db875d0b6228c439f8b09160e02d443083091a0e0bcc52840b5862a2a2c2e38a830f36059438f8a8910a2216418087e90f4a22b40dc8777016a19fc26385df0871209611a8a328b531d9c11a8a690b521d9c53884a90ece20940c881d111de274c47689351437107c3b187650ece16ec2d888b510c21d3425280630eea113400a868100ae37ec1f78cd310fe1cf249ac1dd126920963b3838312d91ec63b285b1083a1b240d289248cfb11540b088d516461b1c28e45a982f61e6c2d445dd83a225b22d4c76714e512a63b389a30b76286c2548c530b52266c0bd89bb0cfa2612254c4a9129d16a6254894f06f2286a254c99b032216c450d8a6b095216941abc3570d0112a665687630e7a182431386210c5a34c40bd8767143629ac4d183c91376107c11a875d197e26e438887090a3e1aac36389b10b4a0c244d0817d05e61d2c1ff85dd1a161a446848c6f19be20942d4804504da20dc3d884a8997f26ec3cd817a995b1d8c39e86270c4205ec4dd89950a0237f2639c1d7122929ae50d817b0ece268c4dd89850652294e1bb89a0943708d44d4488d90c20e222abc5bb0b620724031857f00ad0d5e20f8063094a015a0d2cdb5111905ee4de85bb02f606946298a47046a1d9c53583c707d606941ab87630eca1d7442a830914a60bcc6828c7307e610c46a78557143531ce0d28c7302f506960bd8235148e06945464c559a0a337415182af18a9223638488158c46188421145db8d361c220bdc17b15bd11160e889dc82f705ec2dd8861070905ee523897b0ece16ec3ae841f14ea2adc1e381a30daa1d3443081c9144229840bd83ff05e61d2c348435786ae11144bd456d852a148a222c781088a16ec3eb8a47034b1d9c3ae837914ea277455b8a61078e0692222c23515190d5e3b38a750f02291c11a87630ece16ec54686d503a227743a688610eea28841848a6108a208f417983ff1982176c446423586ae291c3ce8357148901ce11a807287a30a4438b852286b3019431d82a706b10d5e1ab879d0ece10f41f58357088a32b44dd87670ec616ec430830907a21d943ae879d102a1f5c3c08431143e29cc52f89610ada34142abcc610aad32b61ab879d195a32de0ea89da995b0d5c3ce89ba993716741c54c738b761f5a1abc9bd03aa0d5c4ee4bf799260af467744378c5610da1abc3570ece29d21abc9bd0ece1d8c2dd886106122fdc21e83eb06ae0bcc53043578b76218453087650ece1d741fa856d1a0220ac3c0843109d234141ab8a2118c30af415a8c5597ce37ec65f4bf7877e367a434c42710d12f861c0842482d7064c0b54bad858237ba5c3c2af05d50a16142852285330a642914a4d803e1f1a401c647059a0872374c667149a1ba431b880310021ad25c0c5b50b061e12526c2a314992d9e31d89ea8137026c0634b658c76194a5b1c2a914dd2d361a08b4c94b7296c56c8a8a91f7125447d454f8686153a5afc05f023a01f25a6c04f0aa12cde31e8a411b7a1ada13dc2571781098e131827b173209945d5427b84f6099c6584263976632ec1318cec965b2cb4135827304b23162596cb2d171a09545d24b2d84b609b45c0454f8c4e153a591c0250056041252dca5b15b21e3c54647838b121e0c28a47538ea61d3c5a64ad994b61e5c3c98ab688732a7c3ce8a7c886710cc6c88438876307f41d28d1a875f0ec41d745978b2e25bc49d81dd1351165e2cb8e13129d2b165628cfb0dde33f2562c6df0dca33e2448c1ab112128ee24a84629323028c09c850f00de2eb2485c7671b9923ee01c8b8682c701040b1414f808a053a47cc03515891dd620f87748eab011463946f18eaa1bc2191c615064510ee30e843a8143096c05048f78cd638aa196c35f065922ce09c88b291eb04dc6c048e98e32382a471c2c71ac9130e1428daa816702cc261467b816619ea46ecb6502c123565b3816091a30b8416e89fa88d7172423548c7835e34ba45dc0d31b6d12be04a84ae86970d2c02a8170887701142324073887608740398d3c90a706044f787a68fa7112c0e647bd808e21c23d9cc1304be2dea397c047014e2cda121c4430485053e30e814f03f906f602987bd09da06f444443a58c2e34da050c2a101422b3a19cc339074a05643e946d5929207744de45f9928a25dc0ee89b888db172423645858bae16f42c281c88b8b2ff45bb8c0504e6148a2cac1f3002e00ac0568988835337bc12481a90395141630b8a0c89f733846348319184511de23b8cad055e2f8223bc2a9054e2fda228c2c9147510962128ad9132226a2212c985164627521bfc41301f61702198c4310da2040c420416182c2230c19881d511e50cc619885c502c206ec48088f90bfa1804302802b0bf217c40128b63032a07e420a890711d223f41bf889b1b12238c08788dd0e621412198cb5f02c10656630890682e705fc25a80e908f2165429084fa82c305cc47788c30daa22fc463890111f21734483833111f60584397842510b21ecc0ef88f30b32114c22a82ff0aaa23a42bf817b0e9611dc22881950c9e) (ReplayFast.packedGroup 6 0x14d46a04797883a2dba3b9c01514c914762db85b90769146e039882e8a332aac554879b15590f761ee8dbe8a0f14740b0443b819a1dca19fc233067e2b2220bcdf315850ee605983ae860302cc2de4277911610ea0a0c30b062502360fa81ef0625020e07d853506fe020c13b80fb10b614d418081710119020e13b80fb10b614d40c081c70b7220ac0418301028e0664046c1ef0c0617cc0fa873d06262382041c08d13de050445c808284ef03ec42d853506b609dc180837f828e011c0a2435b8d8e0d6a13bc277121223c43cb88fe84ef03ec42d8535028e0514023830106b61b1c13b435b81f614d428c851b0b72377a180c0fb00620d6c61f859084ef03ec13b81810fa509de29a80fb028a051c02381710d96105c1bf8307077a230447088bd04ee284c46f88b111b109de476815f0602239a137c5b3077109a6137827704d209ac5e2427793ae33c2137cc8118d609bc5c7425d84aa334212bc50704ae097413b425784ae31e23abc7190ead24ae053800a924b0c94671471f96ee1c7c5fe491d970a31741398c7091af24ac46b4911979a0c745db48ef892a18323d6c7770f59231e1be87a291570a9c45548ad9afe2cd2455cd7f16cd1836030863b12d50d66306875906b1100e4558319080522ae60f82551829227e3d48232913b333c1578be2912300e4714485b88ae216a446c7030291221e59d8ccf0f9b2d8c647451596222f0c5b18b9484af141c12b8c6484ef332412a8ce884e3115422b851502c109963e6827704ca095c1388c5884cb31a41328c4c84ef1f3444e82771471098e13185228a2f115422b81610a6a145a428c0a710a1145e28a8a070d9619ec28b487b93c604fa430c6590c0d216e22a882b02c109ee3658161168d098e131885b10c2096413d486190b633341378ba490b709c4139825b17392166013801901bd1d8e3b18bfc90a3011c06f4845854e323a41eca6d132920ae29a85168bbb17744e9482593be07444df4177803600b40bb481f83a225f2080c1011311203e07c8da883b72cb40ed47e98162071a3d8c273195d1eb660c8c1304e62de23d2ccbd174e09cc66d47778eee09641338c228eef2dec12d8b7c84c314cc21141db83b6098413c892e84c32e0c1308b988ecb2e3c12c8c5a8ec716d412d8c048ebb009c00c80d68e4b005c4ad471f84b22fea33fc62f1125193e1308c228b6b3064609826d17f516a62db87810a390efe2e4887a84bf1d9c6df41e38ece0eea0edcb2d18d232ec12f8bb283b307641e783bf134907664cf83c11459075e0ed81d903c6075c4ea41e383b6078c0ec41af849a19ec12581af0b79155e4bc81df1375073e12588c7049902be05781ce83b3076c48881d9123912a6215889087d30b24034850f02760d5e05681088663064c03d423b856a08d601a823a8373285c50e87a1143d05ee0f988e30e4901b603687ac81cf096c08e82a1014222ac175407382f612a41ab80e700e60cc40dc85570b6906e60738073066208d41c440738eee0d5c11a85a902f601cc1f481b90f360e22216c42d0aaf07446fb442d8f3625da1f4c17b095208d41ab80730b760fa43cd888c87d327640e8897687270a4c3e6852281ff015c0ba407381fe16ec0738073083a216c3c540ff80e6039c20e844d0ece10b422880e701fe1d8c1c9816107d20fbc327839300e6039c20e82350ec616ec2d881c90aae12943a28d310c4e0e2c02782948c9f08d42dd88610d0110b607385bb00e610740e544198ec61d941f489248727238411a88bd02f616a403982351b8612a4073841d03e617cc0fa876302be1cf41c9873111fd10160e888bc86030bcc1ff871f184d039e11a842d02ea1ddc1ab80730b5212a40bd864f01ce07441808965065225ca180c30114ba1e6c4b4430182ca1cd43ae830081cf074420c895d12e2101439f80e68c9f193c1ab817b0b7619fc2dd879b10c2276a33fc86113b1193e11a8681085b10b42dac357046a05ec2d2c9770f3625e2216c4a9085a0d5c1ca842d02f612a40e8879b13b510b6039841f046a1d8c2d285bb0b62072403185570afe06242f5873d1a6218841c5821d02e2207c11943f387fe27221cac1d113b10d5e11a80730ec616ec2d88395083e0fcc2d28357094a07240e5858d03121e2c36381611436042405a838b0d010fce11a842d07e61a021fec1f103e60b521f9c073072a0ff42be833102c208d42d886ad0f610f763b1876507ba24921abc76300e60e542d282350b6217cc39e835687c321c400a885e872b16d411a868107e616d411a84a90b5205ec3b18767072a37843bf81d113a21dfc0af8309079a0bcc61389c513b602d43988ded1a0e1cf469886270f990e5611a85b50b620f846f085b5046a16a4254839502f50fce2da82350b5212a40bd87670b620fbc33f83e10eee0e563bf81d113a2057c1e681a30eca1d74179817d13b62314398874b064e1a4440783f307fe227c4e488870d92193c1ca477f92a60e24194896687c300bc00e845307c11dde11a85b51bc11c7e2258c28872730ec60d83931859131e2ed84c68cff001403945df802a21122edc1d103a624322dac37700e5131e4a981dd12390e562ed892486030f340d182f308020e546ce882a846b0e0c03941b99562297419489d880e701cc11a85bb03720d441c241b9884a218452840b5802e))))) (q (q (q (ReplayFast.packedGroup 6 0x33a46768cef0dc226ba359c27502d60a64292852300c21c344d58a4316c61fe43dc8a0f04da198c63c842f0d662f62507cd2118fa04cc01b807d090e12447138d1a8d670aa429183930cc60ccc4cb452580c21c3413a825313fe33a462f8ced19de1b8401b85050cc6185c4f6863d0fca1fb43f787f1036e1ee43d783231c2e339c713848700fa1494359878f156127fe03089ab13fe34a46918c7f026600dc28287ed036e1ee4191807d1a3a121c71349ff96c60aa43f986830fce2014175813318f2141469042998532089c64949af81be26bc02984c919cd0a6614c89fe8dc704cc08e8bea8533094c4d5827502d6089c6238ca7194600dc30b8133141d09d613a829882d70e4c05386e300c228ec62f8cef006e05ac51c4a3b8dc6128451689ab147611da521cd2904da31fa51dc4a1145a27a251cc9e917ca28de52087f906631ee406e800b02220cc460f43338c7a0a6c1628a6f066626d2518c1f31ab637b23b5c9ab13d211de106876b17de11dc694811d0e7629023b5c52304da31fc5ec8b630552047439dc683100a1ae622482ec83d3148c1c981e91a522d8c154876b0ff61984400824d0d720b143bd89b483d309b463f86630ed505ae2508253145a317c6738ced19de00dc1d88617089e1b7c33187eb0fde07a43e587af0e2626cc310873d0e760c441a4855302d6307a516c25314621bdc1298a2d146334a463e8b63006e03ac1d84a2d84a6286c63b8c7f0c2a198c31e8b6305521fcc3fd8683102e20044028a2b8d1a288e35a879305d1286e12989ac942b110c15282e88dc71b8c4ffc523044e275e4eb8c468dc727fc1298037044e324c6538ca90dc6185c509c12f141f112441b49ab8dee1bb469442e1922e265c17089aa93ff089c62349ef97ca09b45f749e9827203724ebcc9304da329a4e9cbe917ca2fc45f7861d158d27160fe83f9048526ce6768cef19e2198c3b7868c91932fbc464876f17e526b628287e7100e04bc4d2c44905dd23265f889ed17dd141e24785068ffb045c4fe46f98df2048c15387fd05d623242ec499f84da185c70b82a91102221434188cb123600041d249319ba624c24c9c6470cee143c228823d03f21b624c6c9571b9e1b724c1c4d112ad257e01c860f16be257c525497386d6163a4b5c4c9029d1eee01c87bb06451f8e09c87e30a8d1dae5b18dbd0ed5259608e8b868dbb1b7452149398c522172498c4ff136524ae4c989ad01d2260a47fc0e5135a02f44c6453180d2011c42f85311099200e52688028b531b1c2d48784919f29dc53183ff144521a620e844c8ec719c41b68335866a0942149c29317a60db46d8464f8bde17ec35045b58ec616d412a864e8a3b05c43a18d60897712ec3df84110a39213e02780491b4d16ae427819103a216ac1c4484f83a2277a2cec25307dd0ede2f78dd6814b035c05380a5076d14ce2ce88270a663892333cb8d06362eda30dc1570172030449c40898c3602222c8c0d31b4512e64ef878f13b5077e29c818282af077c0ab40af8bae02ba0ecc2010465075625c852f0b2207620c0cb4319d21244673415782ae06040ea879d13b912ce0d58868879f199c030863d056a0c9e1098dbd0d69078606e85c91261055e4678157064e213a0abc8ff070206043ce8a4703c224ac0c0879d089229840c083cf087a12cc1798aad012616740ab83eb19b923662a5847f1906163a0f0c18103c22362495c1810f3a29d247fc2d1109d23b63d0879d156523663ce894891a715a421248cf83021e744bd486181a6369a19fcda5028d097e3b3884b088e20ac0fc842b0356097c476874f0d7a08f442d83e9067d1dae31e88d2848f1dac12348538c1e28ea41ac76711b11ef6141892a8f3300dc41a46b1826e1ef2191c0390645186e2ce896a8943014c25045578d861af436381610c0d02de01a80b680ff010403f419b8336233a2a6c2a70f310d36317834c8a0f184451544bd8c4e387a21dcc3103662efa217c4ff057a2cda205c43108310fd607c896514cd0f060c1817083b310ec0a1418183c20602044c53701122a120c0c55703b22aac4a38181196e23fc480843d10a610bc52d4181996e155c0ec8aab030229cc1e0859d087a0e0430d896107d6102c5b04181830232da0c1c1c50d620a520c0c2ff07ea32dc43087790aae141c2ce85d7030206ac1ed861b0a9a060c4f7816d11fe00c2044c4bd055a119c29b816d011121862ab8ab905a232da3a9c6c70a6a376c3a9870c8a0f0764555433f946e0cfc32d886086eb115422b8506864f0dd4193461b8302168220cc4190c3525c60b0853504e125ae0b7846c8f6b0b0c36c44c19c121ed2213c1ab084e28dc43440838982020a4b4c9e9072525960f881f305a5256e2be836e925f058407741a7834e020a0ecc1d9109f10f456c4811803e08721e7c3c1079e28a21fdc65d1b3107660ec83f583c2251a0ecc1d9196e0fec193c0730295076665b83fb0aae27fc16883f503b229cc4b08a45156e0c9c408884e8e6b1cd455b43fb8702155a1fac3f5149e0fec50a4091812208ca1fbc06906ad0fd61fb83f5141d23b61f28ac285732f9415c8cb091bf2fdc5f242d988620b6246cc42b117306ac1dd47e98f8e11443f4488b89ae13942de467d88ae19f237ac6f519d10c9e0b28735064d216e34d865b0e2120ae21585c08fa7) (q (ReplayFast.packedGroup 6 0x85c60f40e184ea00ec0388b43008e33b467786df0cc6317c1c980a7027a036430b84c509c21a3c4c78ce6814b094c358827480ff0ebc03f4071935601c438689b8800f123c4b540018c2e198c0f3863d0552267c0f484c9074a07ec5a98001000e010448d8b210fe6085c40b85e916ba1ca43464071935600ec13a80a5098a13840388d2918fe290c5ad8d1d0c2e07f40a782770fca1fbc24385530d061ebc2ec86930ede34b40708bf113d6089465440e184ea04f4023884d07021cfa038c27500760e4c038825301c21cbc59440e184a609d41c9826d0e5e2d62038c275014a139426b84e1098a26ac01d8393014e148c069807115ce2b9463e8b2918ee198c30a868f11021ebc341880d048631d41d7807f17b20abc52082e9188e10f411482bf0e120b8203fc2c500fe35f2038c0a504ea138426289ab00760e4c07082dd05c608940388bef03fe329a171c22500e2329c68d82a903fa265c3f382c5100e090c68a407180e222044428683119607f41d28ca100020aa448d42dd898a09d427080e102d308c438440e196b22d4c4c78070814b00ec1c98275014e02945ad8047027a0362052c9ab007609d40528111027204f458c8b2916b20abc224826d0cc6185c5a288370ede01140208b5d16a6085c59040a5935600ec1c98275014e0b7412980d90066013c023805316522d645908b530762198c30b87e50fd61fbc3f387f10f961ebc3ff880700e21a341218b51014a2ccc0708b4b063205340b4845b0dba089c5ab42dd8a4635140238299965209b45ac429385520abc5ef41ff9a3603ae52080eb03f905ae30b816b0c7a07a40fe83a51a2200041218d97123507a633187e50fde1f9c3f887af100e28aa0b5cca1138a327a052c63d0552288a01dc03b0e1a02946748ced19de1b844dc416392622f92052c03b0e1a02064d589b8807700ec262827509c2020462f8ced19de339c30b80a519d612544c640a5810209d401d84d709ca33bc2628c5f19da198c36f80e3014a2f942708ce7089e185c01b81e7044e324c31e8a4103fe1fcc18888190bd21194389872b0aa60f9c67840a584a633b436f866315ea2bdc1c98275014e04e41498c9306661f3c59285bd075e02940d58cf681c7185c5058504810300ec13a84e509ae1384262816b02c6148c0718a4303d231ec63b808117b107a613689ef1a4a020468d416384ea139426b84e1098a094c06981631a4e31fc68e8495029d05ae4d5803b04ea139426b84e1098a05ac2918a4301c607a463e8c7717b2198c30a811d055e089c623863d16c61fcc3fd8683102e2004402868b0d6a1e4c17641e98a4609b44f7811d055e089c653873b16c5038e2918a4315f226ac28f839304ea029c09c80e315ca31f41498663188e0ccc0f484fd07c1038e2918a4315f226ac1c98275014e00dc1368b0116062bfc68d861d0526329c5b181e90fe613f440c84610916124c1f08b630fee1fd415480e30a4609d405382c5066626d433084b70d5e110c127883b070e2124207840d02fe0d543f04293975a289c23481ab1b6105ae01d84c504ea138426b84e501a6058c12989ab0d65058e12989ab072609d4053816b15ce2b9463e8c770cc6185434788810f5e1a0c4068b6312ca090c6238bd902c631d20b5c25313560e4c13a80a7006e0ec43f287ef0fce1a0c3d7880716c6259412189d300e22c045828ca71a2a058e23482c1075e01fe0e1829280e3185c563403b84ea0e4c0b580710a4601fc13886e702c633a462f8ced19de33ac24b80370c2e1b7443c887d10321ee41918ce700a63514088860d00fa275c02f803b17c9058e37382711486058c63e8c7b18f2198c3058637092e292c43b88790d061fc440c8b630646275c63b805300762f6415784ff0d6d00ee0f98bad144e0be4037803b0cf20d841b383b482c700dc1368d211a4a04cc24b86111496183443c887d13ae1f9c3dc859f16be0c444f78a2705f20d846818d5d063634aa03fc39304ea029c03f8c5f19da33bc67580370c2e037409c8be500be058c198887c82c718dc36e8769090e125414c8cf080ff148c384839304ea029c4d58a4300fe31ec4f48bd90102179463b407f8a4609d41c9826d1a4a184431b807f17de047415780811a361124176880902ce292c00984871c1a34aa040c49512bd01fe308826d006e04e46a2804f00a630cc68d8495149621e443e807f1032058c3dc806108c602044eb855305c60b741608005143101c60b5825307f226ac03885251a52348c6938c7f0c2e14140998497006e1fb43f787e7106e18343dc87ff100e110c654807d0ca60bac68b805d0c6a0a6c1b3821c8a4b26ac129852518fa31ec63c860b0266125c52587ff101a2692292c9ab04a6286c6908d25092e18443cc8821149511a6160846880e305ac129807107f309d462f8ced19de33ac562861713da14143b787ef19e21ffc36e8487092a0a667068ce680e3094c0b5827513560a640388d291a4e31fc305852480e326ac0388c7d17de34944b283f90f3101c64d58663119231ec5ec860b0c6e0abc4b28809100a201c0b387f1102e194435a878f00e123264d586170a0a1fbc3f387ff100e25945f688c90dba121c24a8e0d17d11ace69489ad18fd149601b8a12853309d409c89ab02d61c24097891682d70e4c13a80a702d61c3414c85250d66) (ReplayFast.packedGroup 6 0x44405386db082221841298a0f146a0bba23bc2750db61c3409c84a1145a11da2f0c26d006e185c50688370fce04cc4038a151a2506de676861719de1c3429d813901be2f9412989f51481038e331877b05760a5a008cced18be185c0308af515ee09d41c980a70db6036406b84c504a6038c50686610bc2198c3f287ed0fde26046778683036e1ebc1a887050c7e084c3498ce905361dbc191833519e2339c31084db09d600441d78cdd06a633923c8c03710610b76594870d05ba2d6a3b4c27500a628b23a8c25301ad1b7e36f8cee8e7706cc61b472b836a1ca63648a5a8e2704bc0a74131826233a2378c13512750cce0308332822b04545b9811b1621071e0e384248dcf2e54599812919451b8e0d98c0c826304c449d46b18d62287227ec4fd064d1b866538ca5157a32aa367c6cf03d51b7600d80d88493192440882488d9f1b3c55c8791156d1b3e3ca879b15751ade4a3879b12911ac650f879b144113f627e8a8b0f3e2ada27ec7a109f913d66518cc9056a348a247c48f09e9149e0a786b10a4e1ace5518aa50f3a2a02358c61114f1119659d846516b5184654c879d153517a61b18bd889eb125c5a9448f891e12445ab4115822a049458c44b797862e5415a8b9c89031e146ed8de288cb0ad459942b788ca0adc65482b1199d11966628d17056a327a15bc2bb056e323a21cc4810a810efe21c8a9c840f2a843458a9c823f328c599811f17bd081602889e301ba036465882530146199427a8be481cb22445a14007896e17a40038ced13721bbc1168cea818b1bbc6754007800e184400382af0d8e1af4359859f0bd22bd46768af7077226542328bab04c608242278be50d6233ac38880c50d6e18c410282070c5e093467883bf01ca24b235bc6c702c21b0c35e85e70936223c419825106da25d401380b104020c1c2de8dc50d6b172439f40c58d7a1b1c2278be50d6233ac305809d0a82121c35a8631040a339c47f80c48d6b1b1c0b086c30d7a2bd457b85e709360f7444788330ab202cc12889751256172c0138201099a0c1c67385611b891ac636381610d7a196c3828a870bce33a42ac8119121e03a44894465845a1c44232821f0d61119623286b5043e0aca35ac0510d8e05843678871083e08141ee46b3800e1844003859f066a1cdc15746b188ca04e415940e58eb21dbc51280e5154d1abe0988b428d1f047c5f2468d8632307a345c78f153d19e608a8be48ceb09d409e8232877307bc0f98392866b0e4c33b8968816702cc1dc83348c3b20ac21245e9896e17a41168189137117a600385e90c231b2415745e98b3e12dc00385e904c61844157820987f619dc46a822d045600141c1837d0e2214ec6bd8209082a114409f420980e607bc1ee87870c5e0814104857d0ade1474125400d881a0032308c0070bd2098c33b84b7055e1b1c227822b023a24522f4c4b7000e11942f48995043e08b421781390e2117a600384b708ca01442cf82af0d7a1b1c10f822d06fa1c440398995085e21c4367885f040a26dc2ac44b7855e167c25b80068bcb172440a459f935226ec3ce89bc82f707cc039817a8b1f039c647457b83f211422aec44d0a4b1054228450b883a287227fc41d12d113f63cd8a8c896f21a4249c3930cee1cdc4b4447f8dee1bfc69041898dee1bf4692408b8cee0b241ab848d0db2062404585d70c8611fc432448b89163462246c2c90d9d122e5f489fd194111a65dd811717d1119613f89ca88c700141be846a807700ec63d417b8d8e058436186bd0bce05ec1ee4461865e0d1c6e2414f829e24ea22dc6f1074d113e0b081ef140e240c085884b08a110be2178be3053a2f7a221c117054e2e52217c2a11089103e58c82a116751036099812717790dbe1b7875104f50fe6163844c87cf2f645f3831917a10ed61d7844c874b123449443678dc62d540918b1886c32d9c63d4355988e2f6463d83591901020633b86470f69001e003808119da33bc36f89b8864f2a244768ab0800f001c1168708852f18f4193405980a2016427c4081852e0202199c03500f90cc65e182a917290be62bd857d05c7193444a42e1815a11a2149c29319520a9c5f842af8cea26ea151c5b11ab619e46af8570852f08b400341ff96222d642668b52801b2c44096800c823b04745888117163101b62e980ad0a1a0b140ff806d0aba163a131c29704c5090e5988b108453247c4a3411d823a049c5b94217824e2d6a0ffc5d3058a142c1d78dfa81031c2404041eb956237c455941e796762d6c599829d05d2202440288cd1aea07aa0b1cb630552366a0a7c9490f3a251a070cb590ede2d72052c12f140501fe59d8b5901422c62038c89d05460a845f8404199962d5c69280e717d900ee1368d24800f00ec0388ced19de2d0c36f800704a6010403f870d19d202940b1407f84a609d43978392808309d402388290725001e0388ced19de1b7c62f86170cc600ec5a182750a460384138870d19d2001c26280d30d1e221446581fd074a07ec67380410622136c2758c1f02c609d40238ced0dbe2bd457b8393014e07cc034807f13e233942de877b00e62702003cced19de1b7c3318c5f04ea215c5f2842f1926001c1148cea800f33b467786df0c2e18dc0038ce7029e21e400986dd19e2121c706414f99da33bc36f86170fce205c1d289b30082))) (q (ReplayFast.packedGroup 6 0x4bc477416380a21d740b8846a802308b400840d199da33a467381810f7501fe053827f1acd004632d865900821b6c089800702ae0ee41c980a7000a0e0c1be815b0a961724008811101a6034429d85230a2e1c340da829915f228c433b829b04f60b1c030824f136a147403f830307660f841768809119a083c1a9898718d901fe2e484f10ae21c7425d4011800a17242a5855306fa0e4c26286db000e055c03f825301aa00440b5870509420b740b18d1d04ee31fa0b5c3930cb61964386817b08a6136c0b5822906ce0b242288a3d076905ae32d83b9150e05aa008c011168505ee1c9870d0cee219c0f484f102c216dc0b582290db20b241b3416b87720e3c34983dc80ff029c06b883f00a615c46ae806d88221132020c6db000e055c03687110466278c0b5811107f604e46bd82b30f3e0bb40208809100a23346ba8b3500fd05ae4f1805101ba036412980a3040901b6116806c81c72a1c3c2406d8726029c03680e30e0a1cac12980cf036d038e03681110226056c1be83830726197471386db000e055c386867701c605ac12982ef1012232c6b6844d08ee0184191866282d70e4c33b80a702ae148c23a89cb08220a64617829b00c20bb440487b700f6283c0af85e11801038e39c8181152901b6089815b06fa00141c980a70cba389c32d86db0ee6037406c8019003a013c0bd87050a82038c0368313075a3842036c54b10e635744748785045201b405240e381c61da40b540e399da2d0c6778ce500c2038a0bdc2530226056c1be8377070600141c980a70cb619641dc80070e1a07a410a817b0ae20c4c11482a30b66238c183881b03fe21d210ac87311d227e410a836707ce08a448682a703a215641c789c8842b0b2422886391add07fe6a982a50266344a08dc22d018902c62de83af01621f1a052c0a51409044e27e811b04ea08ac08983fb0222046c13a81f704c61b6c00381570c3a1c44384853b0a6a19dc6bd879f093e090c50382c908a2094c10082ef101223346b687b703fe018401a807b03220e141a881f9042a18d436c41ff82ae2d640ff8b53060a29fc1958a2e8487127c0ab824309160bbc01f8809100e1edc19d861b066612546928de917d9186e5ab87fd1631090e1218273018234945f78d1b054e23ea24fcbbf17822c443c98bba823b0cc46bf8b1116c62f0a089c11b04ea08ac08d861d093e1c4429682630e1219dc13a8113029e186c08e41138e2214b413187090cee09d45a18bab029e044c5f2861b8592113c52d449f823618743788713000e1b6c13187090c36094c33b871104ea055c5888b570ffa2c643c682c9089e150453e808b093e07fa378c27517562d0c01a8ceb19da182c36d800702ae1bc4243860d017629f2378c6db000e055c6bd8a7d01761e7a30dc1570a46281c30d8b7317562efc588811d054e22b233ac7a11685187608d8491845a09d214bc061052d046e36d800702ae046c08883fb0de2094c069849104fe35ec30e87110fc604f4159879f00821e444fe8b188c3b08b4248c11b0cea046c37880d304a60fec08886db000e055c7138491026e04e4264c1e905de20244658d6d0f6e11dc0308a0f0647141463c832318ed124608d86f101a6033c06582530922024c09e870d0262296c14d861d066912461fd8e2702221b6c0038157036e1c140f482ef1012232c3db847700c2283c2828bd918f231dc26486f888ef1bd459441e999da317c5a18ce919ce12444b541b78e1a06dc23b8b5903d22ca20dbcc5f036e2d0a378c11b0e521f2c388853b0272278c37847cb845a1ca608d87290ceb19d4388472982360e4c28b80a70772176442c87290f521cae38681390726029c291829908ee1cac5f247298e52272a395c06101be00cc51b8cee8bb314ec395870c8237046c34687cb04a609fc11580510e221b6c00381570012081405188b301b2131429b834504260a746658cc7025e125449b421380c20ba44048807119a205c59a82130bb234921a2cced196233ac673860b0cca260a102c05100120acc3c88ced17ca32c467582050c160d143328dae8f231e44020420599da081431d8cea8f97046c346805101ae21c405386f185661a3e09887088d1b1c24388839304660fa452d86c9066a20ac18a411b845a046a098ca5b0d920c5a004cb4316b22cec14e82e91012201440388cd1aea205c03f8acf0146002406c8213098a176208dc65d07720e4c053811b12a20c7c52d85a30a4e05a452d87050d9233a418b8e15054e2faa08dc11b029e1a34382800702ae04bc098468d8236053c1dc831f14b62a1c3c2812f0022165c027886c8c7b1a3c67443e199ba1a3462f411b8236094c003815716862d6459481e90de22d520f4c6170db61c142508b5b16a60aa431e81e903f9046e1c980a70cb60ee429180dd01ae00740a78a5b07ba168c14c80a5058a0f82052c0a502362f9214cc29916851ed61c185f8857b0af471047af806e2c6c28246f583fa2d4a23fc91702ae24f2217c47f0dea33b2159c42f0565062614988de818b06240628cec807731ec01d8a0c8ef704bc14e87110ef62cea3d0c12517551e7e6768b4319d6339c3c9c60b092a00e430647919b362cd23bdc0a5089a123420984508dbf324c65389d70f22311a0b5cb5916520a645ad8d5302d51a4e20a83348d0726ac36f8cec8cc7) (q (ReplayFast.packedGroup 6 0x87204dc035008a1c44000839304c608844c880108117000410f839280ff339c24a8cea80a7103c5a14045844e0002020c3670c7a2d0a01ac0010027089c3844011814a053a004c57b047900060048275045600040298009092232946538c93172a09cc13a82630dee001c0ab8b33024e00141778809100e35b43db833b1bb232840088bdf00261b842b386e280271c44384878d01160b2433b844f0451004601a812704e6379c5af848700250026004822b000201fc00886e1194e3294305800900a6324c37b800702ae0e4c623804113ae029c4a88111012a20dc7068044802308c4004c07f00a600046538c930dee001c0ab8b33001208cc652838306fa182c04d81110142094c13f82ef191e0274404880702ce1edc40b844d1a96004409c8ca28023125c32a8b17002237c2050c67f0dc1026e37b85f880ff014c000807f008e08c4388813d0456026a04ecc93191e096c5ef82b3115e028204dc393188e275c053800501b2154c26284e104ee328203fc0530002329c64986f7166600241198ca50e2200142a9807f027214ec5ef89e30b1d01fe305805100fe323c12d866501ce2f7c05188b301b23284262803909a2214a029c053013608ac13a409b89fa014c04d8711027a08ac346409b80a6011c0008ca719261bdc0038157045e196c32e8c4713ae185c291809b0222034c41b8471008b0114650409b8002014c1178393014e197402383b901b205a418f8a5b0e0a168c2938ca280a700046538c930dee001c0ab8b33001208cc6528053172a13f409382730e220bbc4048d6d1bb232840a7808b8a760fec6bd405389fa002411980510002329c652860b1666324c37b871100a6323c12d866501ce2f7c05181391166036465084c51305014e05389e304fe176403f4013898a13346bd8ca0801300045998ca719261bdc0038157045a04bc36f4001800209d4115808b0002044c0038009018a0e0c00980530899004e1be8383018a044413a8263000e055c388870907f614ec29a86771af60344086849f015a0b2450384510412094c36686d905de043c31a85eb1012177c0b3843b00261cea045c00104ea046c04587b50225022e004800104ea098c08987110e1219dc045852d01360fa424682c908a20d5c1be8e09089e305c2ef837702b608a436c88750bee17ac185877b183e33c418e8cdc8137000413a822b00121c44045852d02c21314384800104ea098c089800702ae0ee408a800507060df40ad854b0b920274121863109a6209c12982ef100e0cec04d83dd0451026e16385db018e0a9c5698b1916e60ebc01a809b0f8d031e5008918813b045413a8b4319d62eac3cf8be50c7600d4413809d04a6031c3e081670f6e004c47c8cf102be0bdc60f408b8002098c00487090cee1c4413a811302c61e341648541089e00142cd808a82c7002400082750226001c11580d182ae04541be810d048635ec413848704a60bbc40481670f6e03441998b7313fa2efa086cced168633ac5d5879f0c1600d46bd84870c190026248800182260024000810d02c6010606283830bf204dc06980410899058e1188000821b00041158113000208c40628857008e002400381570726029c002895101be154c0888095027a094c226810d10ba17b4367841509fd043608682ef0916202446581fd18f627f45ec410d8e7207a2068cb5916ae033e3058b648003044c0048001018a0e0c226800700a71b3c4bb8011883e0e52000c0110012044c0008139089a08b4086868300a6034c0204053889a08b408686830726029c0ad837d06ee0e0c09c84a10222001c0ab83b901a2094c067805305de28b440488cb08ed04361c9863f058e124c108405399da317c5a1805300c2121c3d781d11b0a057c60f89d90e8619a2068c393014e148c42c800b08220a642fd867706161dac1f04001845a0002020c6cf01aa105420e8b250565000600881110012044c1dc8393000a0e0c1bb837d02b6000406985c90d9e01cc17e810d09e2115c33d87bf12162bbc2be85e4800310bc00381570772010412984c908a6188c42e848700a600043678493083a1062029cced18be2d0c01b850500c22c4a020c393014e10bc00381570a46216423a80df0532058c02980610082034452182a91afe2d8a008c0090226004406287b4802308b400840d58a161b3a008c00902260e4c002838306ee0df40ad854b002205ac2e480d5036a128426b81b70d9e175403984930b7a1b443a1848883d3317c13b8ce6836f135c2e4854b0726029c36785d500e61e143c48d390b7a15f420f8e050ad506d621785f8821b119c086417b80e61e120b5c3930022094c05380d90032014c027816302d6151c2a1805b0b3616c42b786cf11d21e143cb849282d7013c029842f03d2010400041638bde18840a040418c7e197c35f805b0d9e16242d88787083a124a000c9ff16b62d645aa80011651004605380dd01ae20fc2e4805300b6220c2b840098012004409e82310e2100460898009000e055c11887110e1208ac02386db0726029c39783e9000a0e0c1bb837d02b6254412985c90a6e138404c8847004230bc2b8820307c20f9c15382e91012232c46683b106c100260898041098a004438882330a761384028800507060df40b1825304fe1b6c003815700120d14109829d199a331c665860b0072) (ReplayFast.packedGroup 6 0xc115800303de01fc000862b014225c403587790db605ec387853b06fa1e8c0b3811c8143000c11580a0813f027c12c86e881430334035807f0ef210f436d80f301c602840938b3b04b2079a050c6db00fe1de403580d10002000c06680a101c6046c387843d124e01c415b8523083e19f4089411b8566045449340a1819a01fc00080030e0e09c40ac407f80d610f436d80030142044408d817b0e1e04e409d853d0a7635ec064807f00e2037e17781e71012233406f8ca9199e349c14e8b3480ff324c6588cef168633ac03f823a82f708b400140df94121f32038c07105da2024466851504b2221a050c0030456033403582290cea028443a84b7024e1192006c00d16862eac0948ce8819b01ac00088c7000501ae36d8001000618ac0f78a5b0ef201ac066897101be0564387813b0a76047410081678d2e179c0bd411d81e6038c29186a700e20964330811c82b31de436d862b03de08bc07080e30cc21a5c291807101e6096408ecc8f199e0a5c59d40f397862e545ce83cf1621037e00181ef14b6000431580cd12e201ac028828d0272028c38780e10d2a037a071c0e3192503360358a5b0ef20004001862b03de033418f814f01e61c3c089852300e20c5c2058314822718ac0f7869d0d2e179c04c87850a1a126c23e854081e71b6c1178707001a038c37340cd8c5607bc028828d01460c7c06d869509ce0384387407180e212dc12c816681932eac08e8b94818f04bc588400380060f440008113019217545c08d3901a2113420f837d02b603cc0c580d309ba139c06684ef0a4601cc2de81b11c0a0564063418b81e6044c1e880030192056c1be8383089a107c0688dcb1a7200040c58139026e028c1198437156a27cc6a68d590cde0c2418987830bbe043a063c3e104ae100c0638c4718fe0aa450e40f382260f4400180c906fa113420f8d3917021754000897101e606d429d869509ba0334277870f01c201cc2de802d036106d600083d1000603cc08989710192056c1be83831b96062c0b581390d2e1c3c0708d8b1b8602320c5c2b3022603240688775070620f2079c4370c3e04f438740c98d9e044c00183d10002046c226800507060ddc1be854b01e622ec34a852315da058c366841b1402070c03880c90eda1c8c62a8961131608dc0b3cc8f0552333a079c11307a2000c08d815b06fa0ddc1c18001026e10dc09c874112e21b6c21e811102ce21d403884f508ca05ac129869705de202c322816301e607d46c58dc3062503ce43a843d022206ec36680fb01e6079466981930316055462a896113160bcc52b8a550a4229620c5cc0d055230d20b5c3d10d4e17ec6ae816988ea21640a041678226000c08d80f90706058e15781338712047e2d583a082370acc16b8874822713f400183d1000225c452d806b027204dc387843701ce1a5408940e78e1e19744b883d1000224e408d85230d4e039c2ff866f0cda22dc3c18784823725c434b811381c204362cf815711e1039e12b83bf018a11240c08610818b29e42908a8080d70acc16b83168007000c06283d1000201ac06880e709ba139c35882b3056e028c20f8dea81cf031403580d100060f4435882b3056e028c20f823880d7000c27e402390ae08ca001c0c50006034400083d100d61a5434c84e70e1e09c407080230a1235bc15988da80d70314001800107a2039c086838310ae1c3c023837501ba1a5c34d806b093a026401489508133179c171406b8a820264420806b136e16a2086c23101cf031400180d100021b6c3bc83d1046610dc383827101ce028c06e86970dba0382073c2b3124e047c1b380e3996233bc1e78b4281a3107416a40038002000c068869d062e053c468807081a3000c1e88001062e053c159885700e208cc2328707026613d2001c3d10002000c34e84e7029e148c3878257046204d43574003818a0b541e882d710ae0004218831f01a21a6c34b814f0466197438380e1077e038c674812f0005038e47885290c2103862f380e281a3028c70780db1656011c0838233086e1c1c54386a70f0a162425f40c5818a1b3a063c6eb0dfe33ba062ca5b018a0f4443a822900e20acc09a812f09ea11941c18530818b296c050c2d50836026e1c183a4811725f40ee89be810324144a3407b85660b5c0dc4071992632c415a8cee806b0afc401400784921202000c007043e0002003c393000e000401a838306ee0df40ad807300e2124c1c9807300e234e43c289690e2a19243a785ed043a177c39e831280e30b0c20e8788808b01c415c403786fa01ca003c00709f900d63678007806e00d40038001043e0e4c16182270e2214d42498080806f000410f803680770b342264037800200d4323800704ea0e4c1618a3f066a089c388800506ee152c10e877309ae13941da4007800200d4022871114b61b2404d853b0116264c003822110f5001e01a8a5b0d920004045845b04a601143888993013614ec6cc81110c8e1b6c003815704ea0cd409e882b03f2087402e8275006e217470686090142031417788091196283401d8c7d19021dbc03d40c599da317c21281910f5d02865ab8b5d01c201ee3ac8a92806f0274177880911961edc23b8425032201ec01c803718ed027662f8b4319ce01fc57d409b806a296c36480450e220004323809b13260c540c5882b149a)))) (q (q (ReplayFast.packedGroup 6 0x1a8c3d1809881570004001866b156901fe05580010006003403580b90cd601fc26284df09ce138c26a80050aa6152c05d823307a20fa435880a10162073c12981e908d2110c13b8bd8816317543c080b0817708ac06380a080ff02ac0008003001a01ac05c866b0a8e25541be8383000a166c03f82330122128c34f8d4d0d6214e46da82b30ade16c405a87c7082a147203fc22b00fd02ae0068003000219ac03580bb0a5e1b5c321883309aa138c27385d5000a152c22687810ec616f41e8841f045604fc0558da1021d02ee0008003001a01ac05c80bb0466024c047813d06fa056c22683d1082a1f1c0138e1102e23534064c539062502ee335862b0d3d02e6335863f1b1e1b5c287852b156901fe35189e50f46046a035c869001901366c785130b36129a01ec023007a01aa023cc9317ca317c674850719cd008e01186ff0df633aa011cce90dfa347a006c6cf000200340018703008e008c026807f013308ac0a4407f809a00040018a5b001a011c011870104660a4404984510fb2058a034cc7b03fa3462026c0010006003402380230e0608a404f822b008e0004001870314b600340118229013e01a434e8291059211440568875020a104c157804d00fe04b465182a51a2501fe5ca82a5177101365d580bb040d008e34e8701051a008a023c001001a1a741298a5b087a000c38187010db6011c01b822900d6050c04a804d045600f601e82ef0916202446581fd188e31ec4558bd8806f00dc06f80f2808f00040068a5b050e0acc43a838305a6106c0b1400d94b60004006804700960df46a3406b97562e5403f8bbe808f148c00080030e06011c38b8a07028a296c00080030e0200141c18523008e1c5c503800d0e061b6c335806b0b92026433d824d09e6119c06840998006148c1fc871680d708a429186a70c4e01ac05c82ae808f00040068a5b0706011c09b844d11ca0acc08e404794b60004001800507060df4335800d0132011c06b80d1016a0ab204cc6a70bde189c1bb837d070605a40ad400d8a46296c21e800100061c0c38086db0cd6026431588c7001a1a9c262822906fa0014454820b104e154c2e48761140e00cc27985eb0a221b6414d80c9030203342478cc904b22ef2066cccb04b22efa064c0c905da20244668d6d08be2d4c6508b351a3103266498bab19d608d45a1409980060004380823280d703244e3406584aa331a01bc0cd16e5000e000800300d6019469c80370faa10743c587890afa16c41be8383000a15246da8118806f00dc001800100d601940f98375031202640388a1d01aa0b6a04cc61f022622da01bc003000219c403580651a72026434d803702321f540b088970afa00141be83830a9100de00080030ce201ac0328d3901321a6c0f983750bce00dc3c240999a761074125406589fa000c0008065050218ac035867103e6048c08b86a706ea029c094870f0a7603ac0a7406589fa01ac001800100ca02b4091869b022d0196000800300d619c40f9837502521c3c11980e30a7604f404980650d36179c04c87850b1616ec0e340658a461a9c03289c681c7000400181f30ce201ac1ba812904661c3c09d869b0d3a179c3c280e3093504ee0f9867106ea04a42918117014e271c09d80658c4e01943ac8268827704a4119870f0d4e179c29b878501a20e0403941298c3e0382091c31f023319c40f985e7116e376c6b94117871a226c41640f397ca046467440eb84560452035c06b0d9d01964e380710c12189c134811701d6324c6778be500ca0af2075c26b06a903365d581231779032608b826880db315c212406b8002000c035806d01921c3c29d8671050218ac35340c980d61c3c00080030ce201b4140862b0d4e139c114822b018f19d406480c680db01ac00080030ce2033434e870f0a7614dc1198a5b070601b4068c01f114d033603580010e1e08cc079825301a214f4049813b009a03ac1498a5b019a0476500816281d7324c62f8cef17ca03ac67340d1800203cc001828704a601ac11986db0452296c0018001089a034408e80ad058a1f542098d7c823b04ac33c40d194b610f40688bab06620b1443a411797562e541ac8b7281e7000c00086710d4e189c2f78a5b06fa0e0c0ad8377089a104400b8027061605c418940e38c9a127421c407f91562dca035c23100fd00f662f806b17ca339c01e81fd139e379a06fc12d022e2faa066c2db019a21d2068cbab17862e542a68b7280ff01fc36740cd8526033203fca5b0002000c383807f050e027c0a48228819b324c67782bb19c9027e04f80cd19d210345aa40cd825204b45a140c9825619d203fc003000201fc5fa814880ff0004001822900fe113204fcbab081a2c4203fc67111ca1044056811480e3037c038406b99ce132c6744003800608ac035407b92ee0e544dc407199de1b94675406b800600040bd80e30ef2047406f807b022201ac21e88c700e20322035c06b09f901ee0bd80e30ef2047406f806b0006000403d80d106fa1e8c07980cd0d6101ee0bd80e30ef2047406f806b0006000403d815908fe03cc03f812708ca2cec04f8b5682b301441468870823b324c6588cef168633ac37283ce81bf1bb437e8d268193037c064407180e21bb466782591785044e20e86b081c701ac36740cd88ca049c050c6b7128901fe10b8bc280d7) (q (ReplayFast.packedGroup 6 0x8c00f802700120f446b7885f14b61b1c42a8391043a1c3c3248d7714b601cc1c08596804f007c0118047001a000c003806f0002009c051822706ee0df40ad823d043a1c3c2fb84e70bd6036400c804f0281009e00f8047001a000c003800107a21f5436682e0803f008c023800d000e000c0f88001004e00241e880a30272296c18f801f0e1e187c03880e6803f01bc00f823c80131aec34d8a5b0012048a013c03507a204e4013403580de1aec3ea80ad0fb2043c29a8027844e0ddc11e870e804713f40138003000e01bc006802310be00041bb821d0c9608f46e885f4804713f40038027027204440068001167e011c001806f087a089c1bb8005004608742a9864b037a12ac01a804d152d00d601c880905de317c0c0875519cd009e023800d000e000c00083d10faa13f436780091a71007e2e886c7021d003600182250006001c16582cf058207c4000800d09fa089c10f8a5b063e1e2c20c857d0b1218a4313869b095a148c4e6804d00fe18443ac8a7a8023296c18f83dc801b000c00382cb0899001e0018225002200340008007167e007c02280a5124d007e0088001000e2cfc00680030cd6191c00f87010e0601040a7892700a600ec1bb821d00ea06f42558b69092a24fa00fc0a109fa0104273803d0d3e2ad4314847b0b360012003c011001a000c0f88001022a00d41ba814f045202844938dcb1a721754022806506da19c400382510e1e1a6c34e801f004e0f742f38d87043a107c1c180050a82192c0c782f4806b0454006814f022a00440068003000208a40508035006e148a01ac6c702c207c434d83dd111e105401a403788b600da01ac035043e0f4201dc03b19d501963208223043a0f4400f8d7880bf0da44b940118006017c112800d0021017e0018225000600340f8805f00ca029411440658d920e3c20e83750f1622dc2d880050afa069202fc00d000202843678041022a107427388630a85013602689cd092a0192026c06b168500f62738546804306ac212400d8006000401086db007a089c387853b0a7a013402f800d127201a459f84351136296a034c523044a087c1138111008a273403280690eb2296c18b82d900fe189c3538be11ab901fe678825d190101a603487ff101a1ae40728be480bf0134010803d0006089c387853b043e00041bb837d0706056c006844d11ca027c0b5404d804200f400182270e1e14f429d8225043e1b6c088800104a600341438939008a017c02640718c3e1a540708a5a80d72cec12a8b2880cb31dc0328ce680d3183c32a8651092a18dc5ad405f901220144658d7500be07f468e8be906c6331a02fcc7f0bd2314201ec02100060004381803c809b0bac5f28b4300be027201cc8cb1ada11dc034879918ee00e4429403b97da0a846654021800600043678021044e0894038803b143a0134022403b90d213f2010c4fd00060004112821f0c8e19ac0f8837d0706056c1bb803b0dae0874010802503aa35346ac830b0bbe0c4a01dc03b0005013659f813e808f087c001403d844a051a01bc21f0e2d00360018225027d000e0068003009a1b1c3648037007a01fc04c8000807b0004001804d001a1b2401b8b3f056604c4000804d00d600dc01e80030e02021c1bb837d0706056c04f800d0d922cfc381852304ae273415986db0cd6249c35384ed026a011a04fc5ef0c4e1a640b44087806e000c000804d001a1b2459f82b3026200040268003001a1b2401b8b3f05660e0c46d800d000601343648001006e2cfc159869b0e062374361866b0936179c2ac883c807b0034001804d000202e401bc06b001a000c02686c70d92021c04f83d107ee0004001804d013e0f44035800d0e061b243358037007a092c39b814e807b000c000804d0e02027c1e88703006e07cc035800d11ba1b0c36386c90baa19ac129869b0d3a02ac24d85e707ba02cc0a783d103e623741ee80370d9210f4419837d000a00f43e38561004e38446e2409f8456021e026800100061c04119800100060134381800d0d9207bc46e862b00d61b1c043809f07ba042c20f814e810f000c02680010e06027c035814f0006000402681ef001a19ac38188dd0c56179c03586c91066046c140897480d70034001804d0d9200040358087167e026409b82b3062d02e611580998e0623743808233086e1df423087a2810f0034001804d0d8e1b2400087010172026411983d1010e11440568569021d0266115804d00022234001406b80060004026870100d6231c1198093026e0004001804d001a1b2459f82b30eea20f2035c04d001a00040018703013201aa05cc04d0002000c058c7030289013602684fc81572bac5688af515962bf437e87fc80ff04dc70a406b819a0f42026c0ab00fe01ac006800300021ac405d80a10162031c00280d109da013405c8232809b19ac31f804d0dad03462ae83d0818f0004335862b0d420a34115809e817702ec0638b3f019b11342928144818f0acc1e8813701a623dc11940bb8cd618ac35080d3013102ae055807f00d6003400080030cd61a7c35880a10c5610dc05880b907a202b42848d7c8173142447a40b185662cfc01b40ab822201fc035843d001a0004001866b015602c4119808f012a22242fa86a50d621b5c12980b9026e03c41e8844d082a1f1a05cc2b3167e00f2058c0010cd6) (ReplayFast.packedGroup 6 0x49408240fd9976335c66a8c911682336407e8ba4820b125411a410199c22edc12c8cc281fb04ac24a82a5046903ee3bb8c1881ef2474670826b176d03ce367801b018a0e0c2b483891bf210b456e40f18aca172a077c65718cd0236046827919fe09ac04640ed95c22ba412d8ae281d709ac13c8cff06363382071c08d0cce0c6c06dc26d175102365e6826d1769020e09f80cc80ff00d4352403d991a09cc5c8402d84362e82014c07f13c231aa007c10d001e238200dc0350131003e01a85230c0607cc0f781f10be607d401e808d001e2a3c46b80db06a60c6c39e8625192d003e0418603003600a42f98383000a1cf4016800f1b8610fa06dc1f303de07c40fa8a8f11ae0d4c6218c4104b22dfa046c44b010500f6473808306f200d404c82ff007900b601a852303e607bc016801b03ea25344ce831d02e216d2041c1f303de00d4291871704ca17cc2ff86a709da23843018539011a370c041817680ef055c519402f890603dc03b402b946600960ab899a803b241c0b0801d08ae17f4300802f0c0a115401585f1004a24043cd831f11fa065401a8dc71132155c06d86a71a722cbc07140e58b6a253418e899c81c700d4291801d0be2098c6c681da81033174635831d17f901d6040813e80bf01d402f40e183e6091206fc2ff0619037614188a2818f072c06640bf904e098205cc5c91b6902be56f89bc81071724712408181fa24ba038c1a11b65013604080c703a6381a020c733148a1cd4555403781de26f201ac0bf006a00141bb837d02b60e0c05780b901ba00dc04180ab02c2010407588751c3a013452f88b1157101360d18749114a0bcc458817d01ca1aa455d403781ba380c2ee81a301be00dc0e889d113ba0bcc3a5817d0ebe01c434880390099037e3bf897a8173037c05582ae815f00d4002838306fa02fc07d80c501ba02bc00086cf094a156c3ba844b00e6152435683f501da018c3c48787116a1f1c02b874f03bd02be01b81d11bf101c64c5878f1492277c0e8832901e20de4452404d88020fca01ac0f3006a01341bb8920809b294c01ac0f3006a02fc057819106fa056c49a88b105e601c406e8073071e000422587870e8e068c0be81910daa01343af8df4815f03cc01a80bf000a0df40ad819113460334179817d055e268c4de875f01c226ec3a5854b11860d4420f807300721e1c3c480e30b1a1b1c34880b9033e156c05740f381e60ddc1c1896681e700d405f80f3000a0df40ad838312f203744bd88bd12da22fc1948953000203c4225807300720f7425280630ab61e1c3c4869b0b1a02cc3f483c0806b031401a80fb870616944bd40f38706253a078ce1912f903be53a8abb14c2291c458897a81d7262c53940e786e2146c15740e58812233a071c9a1132a0ffc4d140e1937a268c1e4899a81bf26144de89a11346266c19489ba81bb037453a83c7148d03761eb83cd145103662f3884281af1c846b140d5914a297a068c4b9103e074470d40cd819a176c639894e819b131c4c240c7937626fc3ca89b8817f02fc70082ae818b37fc4dd40bf817e1f1420984150c2502fe1c1815b07c600041eb8adc8177094c06e40078836001a05cc4c10e9e16342be85c90166015c2ef80b502e20bdc29c8109038a0b9c27c40b38afa1d3c1c540ab883e018c03988d5071e156c41785590eea1294340874f01da173c02b86ad1a6223a444f40838a6a02ac2c58185010502ae07d83db034d010620d85bf00821d32052c00107b2148a051c2c308b5027e00f859c813b007c25e4099803e0fba04ac01f07e1022e00f83ea810f13b449c407f8c4a1d9203cc5d31baa36e429a87d301fa16042d785b7028a0dfc6e040718116252a00fc37d003d01ae5288157134101a62758302803f007c52d406584a60fb2029c9d502ae2612026ca9112b9007e00f8047887a00ea022c1f503e620d4475401f86fa007a020c5b30afe0fd200fc01f151500f646284051181007e1be801f0077055c2cf401f86e60e041be803b13f6165c21284fd06b62a042e6896f13520f9453481a3151a1d7c2e388f311e2080401e8a7d096a007c1908a82803f0df401d89fb11e223cc1f2859709fa080401e8a7d084a25bc2cc8a510e962a340208047009a007a01ec0d3007a164434e84510529007e1ad8a8114f227ec4d483e514d21d7c2e383bd096a0314022868708ba007a022c343008901362cc8a510e9627ec1f28a690ebe26a42e387270e5a01164fd820107ca0d6c54080450a76034c34e85c9052a0db427b404593f6011453c84790b9a1b6c1008a1707ca29a452883ff077a26a40d1817d0d220bc447988f1062229f425a85ad068207742c9804d00a601e43d4830f07b611642bf856e80a7014c1778809119607ec56a8193157d014e56b8193158101360d980bf15ae20dc56a404789fa01162cd8095095e19743e881d8808301140ab8041137901161be8a8d00830e041be80410862165c07c81cb039a16ec2c6878680830df43ce838115b626a201ec53b0e1e01c4386403b87020df412988d307d900e6364841d07fa1b241c7841d0ce500de0e889da806b077405040278322154c3404023885215da00fc5c30932133a006c0ef067d00260048941155d0026097812102562c2a003c0630201000e1d583008003000c112800d0006001c0378001008e))) (q (q (ReplayFast.packedGroup 6 0xb458a8bc9172e2f2c09781f0805b096c01e802d173e2e8c0558b0c818306dc025801f036607040c480f703f6086c06d8267018232ca06dc10519750306133803d099a0e5c1a9896280f309cc03c4021804216cc05bc01f03be1cfa02dc5b3003e18bc0f7805b03be0e640798065073e03640ce405b8b6603cc19c801f0366087c1c280b7018215fc4ad81b70b66062405b805b0b720164079801f045a087c10e85bb009607041cf81d7027e169c29f82170a1e10ca05bc1b70b6616e402c80f3003e0e141a8822d043e087419c804b006606cc0e081890732045c0eb811101b603ec08081ed029a02dc11a8b1517922e5c0aa8bca846b096410d8cd9192205545a040b7836e012c00f81b3038203dc5a48cf5192a33e403087df0c1e125405b421d83560192010c02100c9055637e81f081ef007c0d98baf176618540db804b161e06245bd8033005608b410f8bb1172612543778061019e21e443e88190f721212054c0a9017500c6045801f001e05d405a85df066e05542b281830061038e17f870b0709022e00f8035043a022c071800f0021022e01a808b01ed08ce1c281990465042e0858008842b157c39f412386f6109207bc21d01c603dc1428123003e003c01a8a5b0252084441a8767084a0c546bb8dac8103020410a8c1d0636309210ac3191249084e10a821281bf007c196806301be0c2a037c06f0961088e271882281170e6c045420b8416296a110c0750629087601a84fc842f360c2a34215842a321418e8c6e842b0c9418c8d0c842730a4601831b1875084601a808a841f0b3c1b7420b825221ba104c03514b5036e02380db0d0a29f2103cc4b17f20c746224205963a2c9a015c01f08de00aa00dcc170035080e0948786840329a40ab89a283ff07fc4de89a90786268a0ffc15714d20f3454640a3814600d20fec7a519fe099c5da41fb995e04041338ba883e3183c47740a984a602a2060c253018107a6129841683cf094c1db401d803a148a05fc253017d00d601a852280d3094c03440a584a60292006c00d0a450796129864e83c3094c23141df84a614ca0ecc253107d075612981e0839f076429141cd9b76148a0c1c1830a45059e0b3852282c7058c29141c784a60e320e2c85b0a45070e12988588383094c33f41af84a606ba0dec2530eb906a612981a88373094c41c41b784a632d204ec253013906d612983de8367094c41341b184a6224a0d3c2531be5069669f85228347094c33d419f90fe148a0cac2531a8d064e1298d70831f094c6a44137826e148a0c6c253140d062e12988708313094c2b9418784a606320c2c25308e906061298d948017094c005417d84a60a2a0bdc253067905de129892282d7094c3e7415d84a6082a091c28f0a450476144852282370a0c291411784a61f0a07ec27d0a4503de34b852281e3094c35240ef84a61a9a075c2530499038e34d8522812b094c04a40dd847e148a065c0cb0a45034e0698522815320fc5a687250b9202a204cc4c501c2026206dc327070601ea060c34f017d02ae15285748147056c00083d307aa0f144d3407984b203f2001c0350a46028c0ed88590006057400f838300f2146c20a87671066313c1dd85b301661a02051c3a3073a000c0ae80f30db6007c0078383006a148c21e811100f2146c0558d390282228441980a31bc21a0436386bd140e196c06e80b30182247418e897f0ac2036c0718c4917b622ac64340e3806a148c21e811704e62db44558b8a81b705745c18bd518c613ec0d984cd1255030618c80f704f2036a03cc0030706056c009c2af02be3872001c0f3003e0e0c01a852302460e741d18377000a056c2a5801302d603bc05a800301c624744bf807901aa0abc06080e11539035601a8d3911421af41264079806a2e245bf8b83023a0d4c152876f01aa22845084003803e0e0c05a83a901e600d42918d5d01e209343d588a100f20e2415780030236030457986891599038e07580e282d700d4291801f02460e8c1ce800f01e6214423a82330cb6050406a816b02ee05ec1a98c0f04da30220bdcc3904da30820bbcc1d04da30aa0b5cc0317fe0d4c5fc4013874e004a099c2ff01cf04cc07340ef806a148c07785c48247076c23a85b4823b2e3423a8c0481331b3c4ed8ab7006a029400f8099001e047400240e18236009e091878f004d007600e80e0800f007400340d9803a036201cc01d0071003600e800c82d3007417c4089803a02220b3c01d04bd058e00e875282c300741fa4159803a109a0a2c01d1b89050e00e84b2828300741ee413d803a1d1209dc01d0ac504de00e8cd2826b00740c34131803a27c2096c01d0f4d04ae00e8988825300742f34125803a356a01bc01d0c0d00c600e8030804f0e0c4bd89bd004e007c01a852300020f2c53a86cd0889009e0928351001e048c1c1878f137a25ec01b80270d9e2564222811d803a104c2aa87a70afe0472092c1230f1e0e0c01a8523137a25ec5238a6107a6000404c82ff0889048e55d801d137e24241c1897d006a0294367801f0132209417f84130aaa1e9c2bf8681023b213c236411b8d162a8208cc44b07750236046897e822f2dfc1398c428083007c02041158b8216140e086f28227018c066410f8f622e6a086c035196a005c00f8d5d049d041610d825919e632545a48cf90562) (ReplayFast.packedGroup 6 0x31a00ec01d012a03f200ec01d03f2296a008c01f001e004427e401d812a0e8c1ce80350236037401e84fd14b6196432d801c807b00d400f83850322022c0158a5b062e1754421857d0b1a160c017821300ee020415582a5010e0894258806f00ce017401e802d024e1eba017c5d5003e0e140cc823300de00ba043c207010e0c9418c8c9c810f304418d8c0a80131c4408885410f1a0022036c699028101860c5812a8087388c002401b80c6006c1a5402f827e00240a74023804600ba01ecb6b16ea0c745b8402d979e2f5c18e8bdc802f059428c400d86a2007c0d9822b06be087c00680170086099c10d803d197200b459c404397262ec45d78b0f005b018404387de802f09cc016400d803e06cc056800d00da2e945e58bc9162a2e5c14f8043002d00de3d6802b015600dc006891081571eb4057826704b602aa057c7a5063a043a056c0db176502ae5d48bb5063a2dea03bc0770156343c18c8c3c81570c9418d8c2a80ef322c602831d18e101d6023896e80db20745e3825b173d019e1028b1d169e0c9458f401d803a0e8c239405f870605d201fc5c9017d00e669c894303d500de67f8c23063a3382018c01f03660084015800d00621ddc12d891117920e6c0218bc7053e08ac58a821f172e005c1168bca80630084006801f036600ac5d287a516f20c745cd839b045608b410f802c801b00ac12c8273001900be19287b2804709ac12a832516f100361888cdb0366335c30c822b168200fc116821f19b2324465d84950c76005c03b82df0ca5001e1a48215001e1cfc2b2800d000e008c1c28219013a177c05a80951bca022c06e81a5030600c416986cb02e204d4031820f020e071409c819e80470d2400680070e7e00e42258565042a0abc70e81dd03a208a40b08612800f03cc0068349070a08640038d5d016e1cfc2b285eb042a003c04e85df012a37940fc80dd034a030407081830da6144431781310ba604ea003c349001a013c0078023012a001c02b83890f3601ea011c349001a030c0a8809d006a01b2006c3490e7e152c2f58215001e06640cb816d02de02740a1803700ea0e0c04a831501a6032c09b800d0156019c29f85d3005e008c46c805f0ead019e1a4800f00ce066a055c0f5110501d60798220806f0d2439f816d00ea0e0c1a4873f013a05bc007816d032e050c2f580950116037405586c9006e02b4388875706d60c542108139039901d61a4873f02de02744fb8199001e01d41c18314815b0e0c5778a5a806f1b04362804f0692003c38286210e7e00dc09280ad0186065c0ac800d062902b60a9816d1bca0eea055c0ab015a04e438640ab81561c22056c9e70e12091c1a4800f0c42082a055c22705ad027e3e487870cd604a204ec09f0421024629d8002810f1fec3ff87f3103212544ab8685019d01de24a887910fa20643dc8957017a0cca02cc0550aa100661c18108802b005400c8035013e0e74261867101de187c31580f103e6021c02c8595039601dc0e3818d0582040c407870f0122150202cc015003200d4078808700b2023e1c180cc80b300d404f839d070602bc02c807f81a20aba02cc0d50f9202b40584019802a19c401a80ef0c4e18ac043844d04d20064000877100af0e0c0574019806a104c20d818e802b00540518015010e0f4401a81e7002a021c3158057003201641a3873c803318ac02b8019065e0ddc185405980b202ea02bc03506fa057200ac035003e112c02b819501920054002837700321d842fd866d0b660c2c1dd809e80af00d4043809d005201fc0f3809f1a720e0c1578035013e112c00f8e1d03a2010430980df00c606ac2aa83bb0afe16c402b407f870619ac07380ab010e01fc3818035019200a401a844b003e003c015809f020a0524047812d02130e2439880ae820b03342b482291c3a077415740c9819200d2073c0870cd600d41e880c98c5603ba05dc3d10ec20012043c03503ce231c1c1808703860df40ad8377030a0c2c0644087813a007c04583830386027c0f3808701be0c2c0fc80e6810f022c1c1809f010e07e40994087803e022c05d8383030a112c04f80f30d02061c21f80870b6216cc075856f07760e242be8b3f02f2047c1574101984a095460d405b80b6033207dc38300b503de0d181a90b2a05ac08a40eb8eb615c203bc6f30b2a04f2012c02502b601dc4cc40e18842355206bc1e10069021604a808a805f021401740c183b615b205bc1b90115027604e808a815706d4045407d86ca035a01bc1f50e3a00da02cc5b104dd008600a8094802f2cd43fd87ff0ff21ee431d80610c1e125447d865305ca01f200ac37702f6005400f81c1089608b40198021036e012c00b862f10e6357404f83bb01d6016416480798e1203ca02dc0e10711004e009802a80b304fc063403387060252010c021006602da010c0210067007c35a809c8043007c0e08015012a06dc025834d03ca079c6d3809f0e3618bc6c9854f002e008408c809f038e0e74116870f0592031a010c095003e088c2bc80bf000900560db804b002e005400f81b3038216cc2dc85bb0042130c1a6871903ce07942798d770e0614ec29680950896087c16a8109001208a2010c0210706008402d86db036e16cc2dc8059067200cc1d4810c806706dc0258033003e06cc0e0821f06ee08b422580c100f2)) (q (ReplayFast.packedGroup 6 0x4e00b80130001001600b8001000a004e0fc8002800b007400b801307020012009c0930025007600e8016800b004400240218042055c4d8400f8376003a001c00303fd00ae00180448053000c035402780060c5a011c00311e100860018a80803f000c4b7401d8006004418a401b8006014a00cc0031519005e0018a5a801b011c006401380060e12008c0110026000200ac0030b3d004e001838703fd004600185690401003e0018314801b000c5454009800613f2002c425000700140078009006a00340018056801f104c004400d882a0012001c2af00060292005c00309510026001844c800f000c0f4400180060002002c0a30007001400180f2800b13f4001c003000a022c010801f032a002452d8003003e00140458195009600843158193001e0504003806503f20e6c0a2822d043e376c0b4886b0709001e00180050c56007c007844b02810016002801b00150016002803500a6011c545859f0342007c0018007045e1c2435587110a3e07dc007802b077a027452d868f03f21b1c0e8806b0d6601d40bf840701d20cac0df82fb15061f7453c80890bc624cc53e4007801602742b480070e22001401a800b013a07e4347803b0e121b1c2808003023a003429e853b14fa005c008400d821624ea005c0050411001e1168002800b02540028003030217bc1bb8d630706112c0018055000e007c0b8874300c6027402b81e300fd0016225801f000608b401081b3000e00ac00587ad006e00340bb8005070600c4075810903f9002e22580030042007c0d980070362014400283770bde035c2b881c3013a16c42d98240800700640158007002600d400585b50006057c00a400380060aba005c0190896000c157800b000616ac00c801580060e0c70e4013803a022c00f80270026013c00a8751070602d200ac01d004e00542628023000603ea009c01d004e005400980030052369c36740298046000c0268027003a005401180130006369c04d4027810a0072011c023003a002e0458027002a000c04e81bb03560abc04c800a804f007c071806480470074045844b01290076003801f001e006401a844b0182013c00e812d00c100760038019006a0304001801f003a0e0c0c280270711007600c8035000e0074060844b0006007c05485bb0015007659e80ed04da095457840138032004c0cc8035003e00a40c284c5001e012400e844b025a008a014c01f001e004c024801d089604b40cc80070182005426280238006016a00ec0130092066400f801d0896044c0b8401d802606642cb40138006296c0038035003a00542da80330006004a00ec0350006001c00e85b50706004a00ec4c508960074001801f0a72151438d8383000e027445c805a803b006401a801d0006010401180330025008e01a8007005616d400a85c9087e008c38f401d800e006401a8029133a0054277843f000900660018a5a802300d400840038032000c01a8315003715a404e4019800600d400f807300320e140a581228033001c001808b0182034c01a801f001e13f404e803b14fa058c44d81f905a20c5c1fd8a8b002f014c03586b314f21d2c20381728023011c5454003812a112c00c8007003e003c0158073013a1e1c2be874f00060054036809f0a72031405c801700820042001c44b003e01cc3c3874f0afa027428d80190baa001c01580c1000606f40ea8c4f0e7e0392001c01f0706000c22086808033001c00f8073012a112c3c3809d0afa1d3c03e81e30b6606b41c180ff018614e406040118202301a004c0430029001e00f8007006a027400e839d0e7e152c06e80fd0116046c27e8a5b002207e442185ef0c4218b42be858d070a00bc04b85030b42270a003c095003e006402f8009000e175c2ea8383002a131402d4007801200542e4854b0032112c01e84c5098619c426c81af000e3894211857d0afe1e1c01640198896002401e801509860e0c002801b0f0e00e400c403d8756027201cc015098a175c02d40198ce2112c00a85c91aa200642a584c5098613642b5857f005b072402d401b8b92152c2be858709b215aa00cc01f001e01cc1014009813a0024010801f1aba1cfc1d583a9073a006400184c50b92006c07d81cb01f203da00dc54b003e17543c381af000e02ca00cc39d0752002c0d3808e80170064157400987520e74004800b031a1f2436782af0e1a024400cc22903a6077430987d71c39002e004839d0056002c04685c10031002e004839d074600ac053800b010201dc37b826d0b8200b402b81210d12017407d838301aa01ea005c0a700360eac1d4801f00162d340ec838302ea17241188147111612846b5401b803600241ce802b0b8200e400c808c80730e741d483ab001200e433b801f001e029c0058b4d070600f436785d501b201a431940398f921c24367401b80120e741d1843d0056020403b82730dee09b42e0802d00ae0484344876f19122e3c45580a7189601740be87c901f5002600e8035045a01e40c6838304560ea41ce81cb0012029c04140098036007400f8035045a08ac0d980050ade15c42cd85c901e6278c004813f00b9006e00e801f006a08b411583ab07520e7402c801b070600140668039031a04fc0a387bd111615e401f403980561c24084803880bb028406a8228807b007401a83a9073a1c24388818d0122) (ReplayFast.packedGroup 2 0xa011c00b80090006226c1c38001003600ac223800b0856212c00386c70982059c6274005801e00060048005002e0004006801502ae004c00880031136009c0118029003600643a5817f080e1dc41eb83d9004a058c01080e900e21f6c40984e906ba08341c081cf1b92007a001c0030001))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26726 : (runProg 6 (evenMask 217) (s26726,get4 s26726 0) p26726).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H3_R1_H1_R1_H3_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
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
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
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
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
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
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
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
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1495 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1496 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1525 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1526 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1527 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1529 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1536 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1537 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1538 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1539 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1550 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1566 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1567 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1583 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1585 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1586 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1589 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1590 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1593 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1594 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1596 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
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
  have Z1616 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1633 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1634 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1635 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1639 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1645 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1743 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1753 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1777 := (m.upC 33 1 [41, 49, 1] (by decide))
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
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1852 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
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
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1984 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1987 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1989 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2009 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2050 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2052 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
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
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2174 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2179 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2193 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2198 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2199 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2200 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2211 := (m.upC 42 0 [43, 46] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2227 := (m.upC 42 1 [43, 46] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2232 := (m.upC 42 1 [40, 34] (by decide))
  have Z2233 := (m.upC 42 1 [40, 58] (by decide))
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
  have Z2236 := (m.upC 42 1 [46, 58] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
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
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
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
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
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
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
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
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4337 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4338 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4339 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4371 := (m.poolC true [22, 25] [32] 0 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5969 := (m.poolC false [3, 17] [40] 0 0 (by decide))
  have Z5981 := (m.poolC false [3, 23] [40] 0 0 (by decide))
  have Z6005 := (m.poolC false [3, 39] [40] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6133 := (m.poolC false [6, 29] [40] 0 0 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6173 := (m.poolC false [9, 17] [40] 0 0 (by decide))
  have Z6185 := (m.poolC false [9, 23] [40] 0 0 (by decide))
  have Z6209 := (m.poolC false [9, 39] [40] 0 0 (by decide))
  have Z6225 := (m.poolC false [9, 57] [40] 0 0 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6227 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6457 := (m.poolC false [23, 29] [40] 0 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6577 := (m.poolC false [29, 39] [40] 0 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6585 := (m.poolC false [29, 53] [40] 0 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6587 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6593 := (m.poolC false [29, 57] [40] 0 0 (by decide))
  have Z6595 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 29] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 29, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 30, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 30, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 30, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [17, 30, 57] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [18, 24, 30] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 24, 30] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 24, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 29, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 30, 33] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 30, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [29, 54, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  intro h16 h48 h64 h78 h84 h88 h92 h112 h124 h126
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u80 := (R u16 Z777 16)
  have u20 := (R u84 Z989 84)
  have u28 := (R u92 Z1413 92)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s26726 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3521,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u84 Z920 84),(R (R (R Z5500 u48 48) u112 112) u124 124),(R u84 Z920 84),(R u84 Z920 84)⟩,⟨Z1584,Z7193,Z1584,Z1584⟩,(R u113 Z2518 113)⟩,⟨⟨(R Z166 u20 20),Z3810,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨Z1128,(R (R Z5769 u48 48) u112 112),Z1128,Z1128⟩,⟨(R u107 Z1827 107),Z7459,(R u107 Z1827 107),(R u107 Z1827 107)⟩,Z2736⟩,⟨⟨Z343,(R (R (R Z4700 u48 48) u112 112) u124 124),Z343,Z343⟩,⟨Z1280,Z6586,Z1280,Z1280⟩,⟨Z2009,Z7697,Z2009,Z2009⟩,Z2867⟩,⟨⟨(R u107 Z545 107),(R Z5063 u78 78),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R u92 (R u84 Z1453 84) 92),Z6933,(R u92 (R u84 Z1453 84) 92),(R u92 (R u84 Z1453 84) 92)⟩,(R u107 Z2232 107),Z3252⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3574,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u84 Z1018 84),(R (R (R Z5579 u48 48) u112 112) u126 126),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1609,(R Z7230 u88 88),Z1609,Z1609⟩,(R u113 Z2550 113)⟩,⟨⟨(R u1 Z206 1),Z3860,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1151,(R (R Z5831 u48 48) u112 112),Z1151,Z1151⟩,⟨Z1875,Z7532,Z1875,Z1875⟩,(R Z2782 u126 126)⟩,⟨⟨(R u16 Z361 16),Z4800,(R u16 Z361 16),(R u16 Z361 16)⟩,⟨Z1325,Z6755,Z1325,Z1325⟩,⟨Z2050,Z7783,Z2050,Z2050⟩,(R u113 Z2934 113)⟩,⟨⟨(R u45 Z622 45),(R (R (R Z5133 u48 48) u78 78) u112 112),(R u45 Z622 45),(R u45 Z622 45)⟩,⟨Z1496,Z6964,Z1496,Z1496⟩,(R u45 Z2297 45),(R u64 Z3282 64)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3641,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1071,(R (R Z5638 u48 48) u112 112),Z1071,Z1071⟩,⟨(R u16 Z1633 16),Z7398,(R u16 Z1633 16),(R u16 Z1633 16)⟩,(R u113 Z2605 113)⟩,⟨⟨Z267,(R (R (R Z4170 u48 48) u78 78) u112 112),Z267,Z267⟩,⟨Z1186,(R Z5981 u88 88),Z1186,Z1186⟩,⟨(R u109 Z1931 109),Z7580,(R u109 Z1931 109),(R u109 Z1931 109)⟩,Z2817⟩,⟨⟨(R Z401 u80 80),(R (R Z4889 u48 48) u112 112),(R Z401 u80 80),(R Z401 u80 80)⟩,⟨(R u92 Z1345 92),Z6814,(R u92 Z1345 92),(R u92 Z1345 92)⟩,(R Z2097 u112 112),(R Z2996 u124 124)⟩,⟨⟨Z761,(R Z5189 u78 78),Z761,Z761⟩,⟨Z1522,Z7005,Z1522,Z1522⟩,(R u45 Z2336 45),Z3375⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3722,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1102,(R (R (R Z5700 u48 48) u112 112) u126 126),Z1102,Z1102⟩,⟨Z1754,(R Z7426 u88 88),Z1754,Z1754⟩,Z2681⟩,⟨⟨(R Z299 u78 78),(R (R Z4450 u48 48) u112 112),(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1209,Z6300,Z1209,Z1209⟩,⟨Z1982,(R Z7639 u88 88),Z1982,Z1982⟩,Z2843⟩,⟨⟨Z472,(R (R Z4986 u48 48) u112 112),Z472,Z472⟩,⟨(R u92 Z1388 92),Z6863,(R u92 Z1388 92),(R u92 Z1388 92)⟩,Z2198,(R u45 Z3121 45)⟩,⟨⟨(R u16 Z791 16),Z5418,(R u16 Z791 16),(R u16 Z791 16)⟩,⟨Z1546,Z7091,Z1546,Z1546⟩,(R u49 Z2495 49),Z3467⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3547,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u84 Z925 84),Z5515,(R u84 Z925 84),(R u84 Z925 84)⟩,⟨Z1590,(R Z7203 u88 88),Z1590,Z1590⟩,Z2522⟩,⟨⟨Z176,Z3818,Z176,Z176⟩,⟨Z1138,(R (R Z5779 u48 48) u112 112),Z1138,Z1138⟩,⟨Z1840,Z7481,Z1840,Z1840⟩,Z2754⟩,⟨⟨Z349,(R (R Z4706 u48 48) u112 112),Z349,Z349⟩,⟨Z1302,Z6595,Z1302,Z1302⟩,⟨Z2021,Z7705,Z2021,Z2021⟩,(R (R Z2888 u88 88) u128 128)⟩,⟨⟨(R u107 Z556 107),(R Z5089 u78 78),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1467,Z6938,Z1467,Z1467⟩,(R u107 Z2238 107),(R Z3261 u128 128)⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3591,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u84 Z1025 84),(R (R Z5603 u48 48) u112 112),(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨Z1613,Z7240,Z1613,Z1613⟩,(R u113 Z2554 113)⟩,⟨⟨(R u65 Z227 65),Z3868,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1155,(R (R Z5853 u48 48) u112 112),Z1155,Z1155⟩,⟨Z1885,Z7536,Z1885,Z1885⟩,(R Z2786 u126 126)⟩,⟨⟨Z366,Z4827,Z366,Z366⟩,⟨(R Z1331 u28 28),Z6784,(R Z1331 u28 28),(R Z1331 u28 28)⟩,⟨Z2062,Z7791,Z2062,Z2062⟩,Z2953⟩,⟨⟨(R u109 Z659 109),(R (R (R Z5152 u48 48) u78 78) u112 112),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1500,(R Z6971 u88 88),Z1500,Z1500⟩,(R u45 Z2310 45),Z3320⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3683,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1089,(R (R Z5646 u48 48) u112 112),Z1089,Z1089⟩,⟨(R u64 (R u16 Z1645 16) 64),Z7407,(R u64 (R u16 Z1645 16) 64),(R u64 (R u16 Z1645 16) 64)⟩,(R u113 Z2616 113)⟩,⟨⟨Z272,Z4337,Z272,Z272⟩,⟨Z1190,Z6008,Z1190,Z1190⟩,⟨Z1955,Z7599,Z1955,Z1955⟩,Z2822⟩,⟨⟨(R (R Z405 u80 80) u88 88),(R (R (R Z4896 u48 48) u112 112) u126 126),(R (R Z405 u80 80) u88 88),(R (R Z405 u80 80) u88 88)⟩,⟨(R u92 Z1349 92),(R Z6825 u88 88),(R u92 Z1349 92),(R u92 Z1349 92)⟩,(R u45 (R u43 Z2103 43) 45),(R u43 Z3005 43)⟩,⟨⟨(R Z773 u80 80),(R (R Z5230 u48 48) u112 112),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1526,Z7018,Z1526,Z1526⟩,(R u109 Z2360 109),Z3415⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3756,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1106,(R (R Z5712 u48 48) u112 112),Z1106,Z1106⟩,⟨Z1772,(R Z7430 u88 88),Z1772,Z1772⟩,(R u49 Z2700 49)⟩,⟨⟨Z320,(R (R Z4496 u48 48) u112 112),Z320,Z320⟩,⟨(R Z1223 u20 20),Z6336,(R Z1223 u20 20),(R Z1223 u20 20)⟩,⟨Z1986,(R Z7654 u88 88),Z1986,Z1986⟩,Z2847⟩,⟨⟨Z484,(R Z4999 u124 124),Z484,Z484⟩,⟨(R u92 Z1394 92),Z6872,(R u92 Z1394 92),(R u92 Z1394 92)⟩,Z2202,(R u109 Z3150 109)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5432,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R Z1567 u126 126),Z7138,(R Z1567 u126 126),(R Z1567 u126 126)⟩,(R u49 Z2505 49),Z3491⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3555,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R Z958 u20 20),(R Z5530 u126 126),(R Z958 u20 20),(R Z958 u20 20)⟩,⟨Z1600,Z7213,Z1600,Z1600⟩,(R u49 Z2526 49)⟩,⟨⟨(R u84 Z183 84),Z3825,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R Z1142 u88 88),(R Z5784 u126 126),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1850,Z7497,Z1850,Z1850⟩,Z2759⟩,⟨⟨Z353,(R Z4758 u78 78),Z353,Z353⟩,⟨Z1307,Z6722,Z1307,Z1307⟩,⟨Z2038,Z7769,Z2038,Z2038⟩,(R (R Z2892 u88 88) u128 128)⟩,⟨⟨Z565,(R Z5102 u78 78),Z565,Z565⟩,⟨Z1475,Z6946,Z1475,Z1475⟩,(R u43 Z2245 43),(R u64 Z3266 64)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3606,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u92 (R u84 Z1035 84) 92),Z5611,(R u92 (R u84 Z1035 84) 92),(R u92 (R u84 Z1035 84) 92)⟩,⟨Z1618,Z7260,Z1618,Z1618⟩,(R u113 Z2558 113)⟩,⟨⟨(R u65 Z237 65),Z3881,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1159,(R (R (R Z5863 u48 48) u112 112) u124 124),Z1159,Z1159⟩,⟨Z1889,(R Z7569 u88 88),Z1889,Z1889⟩,Z2807⟩,⟨⟨(R u16 Z371 16),(R Z4836 u126 126),(R u16 Z371 16),(R u16 Z371 16)⟩,⟨(R u92 Z1336 92),(R Z6794 u88 88),(R u92 Z1336 92),(R u92 Z1336 92)⟩,⟨Z2081,Z7846,Z2081,Z2081⟩,Z2959⟩,⟨⟨(R Z665 u78 78),(R (R (R Z5173 u48 48) u78 78) u112 112),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨Z1507,(R Z6977 u88 88),Z1507,Z1507⟩,(R u109 Z2316 109),Z3337⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3707,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1094,(R (R Z5667 u48 48) u112 112),Z1094,Z1094⟩,⟨(R u49 (R u1 Z1694 1) 49),Z7414,(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,(R Z2650 u20 20)⟩,⟨⟨Z286,(R (R Z4352 u48 48) u112 112),Z286,Z286⟩,⟨Z1194,Z6134,Z1194,Z1194⟩,⟨Z1965,Z7603,Z1965,Z1965⟩,Z2833⟩,⟨⟨(R u65 Z434 65),(R (R Z4918 u78 78) u124 124),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1360,Z6848,Z1360,Z1360⟩,(R u109 (R u107 Z2141 107) 109),(R u107 Z3041 107)⟩,⟨⟨(R u16 Z778 16),(R (R Z5253 u48 48) u112 112),(R u16 Z778 16),(R u16 Z778 16)⟩,⟨Z1532,Z7044,Z1532,Z1532⟩,(R u45 (R u43 Z2395 43) 45),Z3437⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3769,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1110,(R (R Z5743 u48 48) u112 112),Z1110,Z1110⟩,⟨Z1780,Z7440,Z1780,Z1780⟩,(R u113 Z2714 113)⟩,⟨⟨Z330,(R (R Z4570 u48 48) u112 112),Z330,Z330⟩,⟨Z1254,Z6436,Z1254,Z1254⟩,⟨Z1990,(R Z7658 u88 88),Z1990,Z1990⟩,Z2852⟩,⟨⟨(R Z506 u78 78),(R (R Z5042 u48 48) u112 112),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨(R u92 Z1440 92),Z6890,(R u92 Z1440 92),(R u92 Z1440 92)⟩,Z2206,(R u64 Z3171 64)⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5439,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R (R Z1571 u78 78) u126 126),Z7142,(R (R Z1571 u78 78) u126 126),(R (R Z1571 u78 78) u126 126)⟩,(R u113 Z2509 113),Z3498⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3566,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u84 Z967 84),Z5547,(R u84 Z967 84),(R u84 Z967 84)⟩,⟨Z1605,Z7223,Z1605,Z1605⟩,(R u49 Z2530 49)⟩,⟨⟨Z189,Z3847,Z189,Z189⟩,⟨(R Z1147 u88 88),(R (R (R Z5808 u48 48) u112 112) u124 124),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z1859,Z7513,Z1859,Z1859⟩,Z2772⟩,⟨⟨Z357,Z4770,Z357,Z357⟩,⟨Z1315,Z6739,Z1315,Z1315⟩,⟨Z2046,Z7777,Z2046,Z2046⟩,(R u113 Z2921 113)⟩,⟨⟨(R u92 Z605 92),(R Z5117 u78 78),(R u92 Z605 92),(R u92 Z605 92)⟩,⟨Z1492,(R Z6959 u88 88),Z1492,Z1492⟩,(R u43 Z2252 43),(R u64 Z3273 64)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3632,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1063,(R Z5615 u126 126),Z1063,Z1063⟩,⟨Z1622,Z7268,Z1622,Z1622⟩,(R u49 Z2578 49)⟩,⟨⟨Z261,Z3991,Z261,Z261⟩,⟨Z1164,(R (R (R Z5867 u48 48) u112 112) u124 124),Z1164,Z1164⟩,⟨(R u109 Z1918 109),(R Z7573 u88 88),(R u109 Z1918 109),(R u109 Z1918 109)⟩,Z2811⟩,⟨⟨Z383,Z4860,Z383,Z383⟩,⟨Z1340,(R Z6806 u88 88),Z1340,Z1340⟩,Z2088,Z2971⟩,⟨⟨Z696,(R (R (R Z5183 u48 48) u78 78) u112 112),Z696,Z696⟩,⟨Z1517,Z7001,Z1517,Z1517⟩,(R u109 Z2326 109),Z3357⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3715,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1098,(R (R Z5688 u48 48) u112 112),Z1098,Z1098⟩,⟨Z1731,Z7419,Z1731,Z1731⟩,(R u84 Z2661 84)⟩,⟨⟨(R Z295 u78 78),Z4374,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R Z1198 u88 88),Z6209,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z1975,Z7623,Z1975,Z1975⟩,Z2839⟩,⟨⟨(R u65 Z449 65),(R Z4964 u126 126),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R Z1382 u28 28),Z6852,(R Z1382 u28 28),(R Z1382 u28 28)⟩,Z2178,(R u64 Z3063 64)⟩,⟨⟨(R u16 Z783 16),(R (R Z5303 u48 48) u112 112),(R u16 Z783 16),(R u16 Z783 16)⟩,⟨Z1539,Z7073,Z1539,Z1539⟩,(R u49 Z2490 49),Z3460⟩⟩,⟨⟨⟨Z141,Z3794,Z141,Z141⟩,⟨Z1114,(R (R Z5756 u48 48) u112 112),Z1114,Z1114⟩,⟨(R u43 Z1789 43),Z7455,(R u43 Z1789 43),(R u43 Z1789 43)⟩,(R u113 Z2725 113)⟩,⟨⟨Z334,(R (R Z4656 u48 48) u112 112),Z334,Z334⟩,⟨Z1261,(R Z6480 u88 88),Z1261,Z1261⟩,⟨Z1994,(R Z7678 u88 88),Z1994,Z1994⟩,Z2856⟩,⟨⟨(R Z511 u78 78),(R (R (R Z5048 u48 48) u112 112) u124 124),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨(R u92 Z1445 92),Z6904,(R u92 Z1445 92),(R u92 Z1445 92)⟩,(R u107 Z2227 107),Z3211⟩,⟨⟨(R Z904 u20 20),Z5465,(R Z904 u20 20),(R Z904 u20 20)⟩,⟨Z1575,Z7188,Z1575,Z1575⟩,(R u113 Z2513 113),Z3505⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3525,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u84 Z921 84),(R (R (R Z5501 u48 48) u112 112) u126 126),(R u84 Z921 84),(R u84 Z921 84)⟩,⟨Z1585,Z7194,Z1585,Z1585⟩,(R u113 Z2519 113)⟩,⟨⟨(R Z167 u20 20),Z3811,(R Z167 u20 20),(R Z167 u20 20)⟩,⟨Z1129,(R (R Z5774 u48 48) u112 112),Z1129,Z1129⟩,⟨(R u107 Z1828 107),Z7464,(R u107 Z1828 107),(R u107 Z1828 107)⟩,Z2744⟩,⟨⟨Z346,(R (R (R Z4701 u48 48) u112 112) u126 126),Z346,Z346⟩,⟨Z1287,Z6587,Z1287,Z1287⟩,⟨Z2017,Z7701,Z2017,Z2017⟩,Z2869⟩,⟨⟨(R u107 Z547 107),(R Z5065 u78 78),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R u92 (R u84 Z1456 84) 92),(R Z6934 u88 88),(R u92 (R u84 Z1456 84) 92),(R u92 (R u84 Z1456 84) 92)⟩,(R u107 Z2233 107),Z3255⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3575,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u84 Z1019 84),(R (R Z5580 u48 48) u112 112),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1610,(R Z7234 u88 88),Z1610,Z1610⟩,(R u113 Z2551 113)⟩,⟨⟨(R u65 Z221 65),Z3861,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1152,(R (R (R Z5844 u48 48) u112 112) u124 124),Z1152,Z1152⟩,⟨Z1876,Z7533,Z1876,Z1876⟩,Z2783⟩,⟨⟨Z363,Z4805,Z363,Z363⟩,⟨Z1326,Z6758,Z1326,Z1326⟩,⟨Z2052,Z7784,Z2052,Z2052⟩,(R u113 Z2937 113)⟩,⟨⟨(R u45 Z628 45),(R (R (R Z5143 u48 48) u78 78) u112 112),(R u45 Z628 45),(R u45 Z628 45)⟩,⟨Z1497,Z6966,Z1497,Z1497⟩,(R u45 Z2307 45),Z3317⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3653,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1076,(R (R Z5643 u48 48) u112 112),Z1076,Z1076⟩,⟨(R u64 Z1634 64),(R Z7399 u88 88),(R u64 Z1634 64),(R u64 Z1634 64)⟩,(R u113 Z2612 113)⟩,⟨⟨Z268,(R (R (R Z4172 u48 48) u78 78) u112 112),Z268,Z268⟩,⟨Z1187,Z6005,Z1187,Z1187⟩,⟨Z1939,Z7584,Z1939,Z1939⟩,Z2818⟩,⟨⟨(R Z402 u88 88),(R Z4891 u124 124),(R Z402 u88 88),(R Z402 u88 88)⟩,⟨(R u92 Z1346 92),(R Z6820 u88 88),(R u92 Z1346 92),(R u92 Z1346 92)⟩,(R Z2099 u112 112),(R Z2997 u126 126)⟩,⟨⟨Z764,Z5209,Z764,Z764⟩,⟨Z1523,Z7006,Z1523,Z1523⟩,(R u45 Z2337 45),Z3382⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3733,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1103,(R (R Z5701 u48 48) u112 112),Z1103,Z1103⟩,⟨Z1755,(R Z7427 u88 88),Z1755,Z1755⟩,(R u49 Z2682 49)⟩,⟨⟨Z300,(R (R Z4452 u48 48) u112 112),Z300,Z300⟩,⟨Z1215,(R Z6304 u88 88),Z1215,Z1215⟩,⟨Z1983,(R Z7641 u88 88),Z1983,Z1983⟩,Z2844⟩,⟨⟨Z475,Z4994,Z475,Z475⟩,⟨(R u92 Z1389 92),Z6869,(R u92 Z1389 92),(R u92 Z1389 92)⟩,Z2199,(R u109 Z3143 109)⟩,⟨⟨(R u16 Z794 16),Z5420,(R u16 Z794 16),(R u16 Z794 16)⟩,⟨Z1547,Z7098,Z1547,Z1547⟩,(R u49 Z2496 49),Z3472⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3548,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z934,(R (R Z5516 u48 48) u112 112),Z934,Z934⟩,⟨Z1593,Z7204,Z1593,Z1593⟩,(R u49 Z2523 49)⟩,⟨⟨(R u84 Z177 84),Z3820,(R u84 Z177 84),(R u84 Z177 84)⟩,⟨Z1139,(R (R (R Z5780 u48 48) u112 112) u124 124),Z1139,Z1139⟩,⟨Z1841,Z7484,Z1841,Z1841⟩,Z2755⟩,⟨⟨Z350,(R (R Z4708 u48 48) u112 112),Z350,Z350⟩,⟨Z1304,Z6713,Z1304,Z1304⟩,⟨Z2026,Z7708,Z2026,Z2026⟩,(R Z2889 u88 88)⟩,⟨⟨(R u107 Z557 107),(R Z5092 u78 78),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1468,Z6941,Z1468,Z1468⟩,(R u107 Z2239 107),(R Z3262 u128 128)⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3593,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u92 (R u84 Z1029 84) 92),Z5604,(R u92 (R u84 Z1029 84) 92),(R u92 (R u84 Z1029 84) 92)⟩,⟨Z1614,Z7244,Z1614,Z1614⟩,(R u113 Z2555 113)⟩,⟨⟨(R u65 Z231 65),Z3875,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1156,(R (R (R Z5854 u48 48) u112 112) u124 124),Z1156,Z1156⟩,⟨Z1886,Z7537,Z1886,Z1886⟩,Z2787⟩,⟨⟨(R u16 Z367 16),(R (R Z4833 u48 48) u112 112),(R u16 Z367 16),(R u16 Z367 16)⟩,⟨(R Z1333 u28 28),Z6787,(R Z1333 u28 28),(R Z1333 u28 28)⟩,⟨Z2076,Z7792,Z2076,Z2076⟩,Z2956⟩,⟨⟨(R u109 Z660 109),(R Z5153 u78 78),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1501,(R Z6973 u88 88),Z1501,Z1501⟩,(R u45 Z2311 45),Z3322⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3684,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1090,(R Z5648 u126 126),Z1090,Z1090⟩,⟨(R u92 Z1652 92),Z7409,(R u92 Z1652 92),(R u92 Z1652 92)⟩,(R u113 Z2617 113)⟩,⟨⟨Z276,Z4338,Z276,Z276⟩,⟨Z1191,Z6066,Z1191,Z1191⟩,⟨Z1956,Z7600,Z1956,Z1956⟩,Z2823⟩,⟨⟨Z406,(R (R Z4897 u48 48) u112 112),Z406,Z406⟩,⟨Z1350,Z6830,Z1350,Z1350⟩,(R u109 (R u107 Z2129 107) 109),(R u43 Z3009 43)⟩,⟨⟨(R Z774 u80 80),Z5235,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1527,Z7027,Z1527,Z1527⟩,(R (R (R Z2381 u78 78) u112 112) u126 126),Z3417⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3763,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1107,(R Z5715 u126 126),Z1107,Z1107⟩,⟨Z1774,(R Z7432 u88 88),Z1774,Z1774⟩,(R u113 Z2708 113)⟩,⟨⟨Z326,Z4514,Z326,Z326⟩,⟨(R Z1224 u20 20),Z6366,(R Z1224 u20 20),(R Z1224 u20 20)⟩,⟨Z1987,(R Z7655 u88 88),Z1987,Z1987⟩,(R u64 Z2848 64)⟩,⟨⟨Z485,(R Z5000 u126 126),Z485,Z485⟩,⟨(R u92 Z1395 92),Z6884,(R u92 Z1395 92),(R u92 Z1395 92)⟩,Z2203,(R u109 Z3151 109)⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z5433,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R (R Z1568 u78 78) u126 126),Z7139,(R (R Z1568 u78 78) u126 126),(R (R Z1568 u78 78) u126 126)⟩,(R u113 Z2506 113),Z3493⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3557,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z959 u20 20),(R (R Z5537 u48 48) u112 112),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1601,(R Z7215 u88 88),Z1601,Z1601⟩,(R u49 Z2527 49)⟩,⟨⟨(R u84 Z184 84),Z3830,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R Z1143 u88 88),(R (R Z5786 u124 124) u126 126),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1852,(R Z7503 u88 88),Z1852,Z1852⟩,Z2760⟩,⟨⟨Z354,(R Z4761 u78 78),Z354,Z354⟩,⟨Z1312,Z6725,Z1312,Z1312⟩,⟨Z2041,Z7770,Z2041,Z2041⟩,Z2893⟩,⟨⟨(R u16 Z576 16),(R Z5107 u78 78),(R u16 Z576 16),(R u16 Z576 16)⟩,⟨Z1477,(R Z6947 u88 88),Z1477,Z1477⟩,(R u43 Z2246 43),(R u64 Z3268 64)⟩⟩,⟨⟨⟨Z35,Z3610,Z35,Z35⟩,⟨(R (R u84 Z1038 84) u88 88),(R (R Z5612 u48 48) u112 112),(R (R u84 Z1038 84) u88 88),(R (R u84 Z1038 84) u88 88)⟩,⟨Z1619,Z7261,Z1619,Z1619⟩,Z2574⟩,⟨⟨(R u65 Z239 65),Z3882,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1160,(R (R (R Z5864 u48 48) u112 112) u126 126),Z1160,Z1160⟩,⟨Z1890,(R Z7570 u88 88),Z1890,Z1890⟩,Z2808⟩,⟨⟨Z372,(R (R Z4844 u48 48) u112 112),Z372,Z372⟩,⟨(R u92 Z1337 92),Z6797,(R u92 Z1337 92),(R u92 Z1337 92)⟩,⟨Z2082,Z7849,Z2082,Z2082⟩,Z2962⟩,⟨⟨(R u16 Z682 16),(R Z5174 u78 78),(R u16 Z682 16),(R u16 Z682 16)⟩,⟨Z1509,(R Z6978 u88 88),Z1509,Z1509⟩,(R u109 Z2317 109),Z3339⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3708,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1095,(R Z5670 u126 126),Z1095,Z1095⟩,⟨(R u113 (R u65 Z1714 65) 113),Z7415,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,(R Z2651 u20 20)⟩,⟨⟨Z289,Z4355,Z289,Z289⟩,⟨(R Z1195 u88 88),Z6136,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z1970,Z7606,Z1970,Z1970⟩,Z2834⟩,⟨⟨(R u65 Z437 65),(R (R Z4932 u48 48) u112 112),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1371,Z6849,Z1371,Z1371⟩,Z2155,(R u107 Z3042 107)⟩,⟨⟨(R u16 Z779 16),(R (R Z5263 u48 48) u112 112),(R u16 Z779 16),(R u16 Z779 16)⟩,⟨Z1536,Z7051,Z1536,Z1536⟩,(R u109 (R u107 Z2419 107) 109),Z3439⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3771,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1111,(R (R (R Z5744 u48 48) u112 112) u124 124),Z1111,Z1111⟩,⟨Z1781,Z7442,Z1781,Z1781⟩,(R u113 Z2718 113)⟩,⟨⟨Z331,(R (R Z4572 u48 48) u112 112),Z331,Z331⟩,⟨Z1255,(R Z6457 u88 88),Z1255,Z1255⟩,⟨Z1991,(R Z7663 u88 88),Z1991,Z1991⟩,Z2853⟩,⟨⟨(R Z507 u78 78),(R Z5044 u124 124),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R u92 (R u84 Z1441 84) 92),Z6892,(R u92 (R u84 Z1441 84) 92),(R u92 (R u84 Z1441 84) 92)⟩,(R u43 Z2211 43),(R u64 Z3173 64)⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z5440 u124 124),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1572,Z7143,Z1572,Z1572⟩,(R u113 Z2510 113),Z3500⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3569,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u84 Z968 84),(R Z5549 u126 126),(R u84 Z968 84),(R u84 Z968 84)⟩,⟨Z1606,Z7225,Z1606,Z1606⟩,(R u49 Z2531 49)⟩,⟨⟨Z194,Z3854,Z194,Z194⟩,⟨Z1148,(R (R (R Z5809 u48 48) u112 112) u126 126),Z1148,Z1148⟩,⟨Z1866,Z7514,Z1866,Z1866⟩,Z2773⟩,⟨⟨(R u16 Z358 16),Z4774,(R u16 Z358 16),(R u16 Z358 16)⟩,⟨Z1316,Z6742,Z1316,Z1316⟩,⟨Z2047,Z7778,Z2047,Z2047⟩,(R u113 Z2924 113)⟩,⟨⟨(R u92 Z607 92),(R (R (R Z5122 u48 48) u78 78) u112 112),(R u92 Z607 92),(R u92 Z607 92)⟩,⟨Z1493,Z6960,Z1493,Z1493⟩,(R u107 Z2270 107),(R u64 Z3275 64)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3633,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1064,(R (R Z5620 u48 48) u112 112),Z1064,Z1064⟩,⟨Z1624,Z7270,Z1624,Z1624⟩,(R u49 Z2579 49)⟩,⟨⟨Z262,(R (R Z4032 u48 48) u112 112),Z262,Z262⟩,⟨Z1166,(R (R (R Z5868 u48 48) u112 112) u126 126),Z1166,Z1166⟩,⟨(R u109 Z1924 109),(R Z7574 u88 88),(R u109 Z1924 109),(R u109 Z1924 109)⟩,Z2812⟩,⟨⟨Z386,(R (R Z4863 u48 48) u112 112),Z386,Z386⟩,⟨Z1341,Z6809,Z1341,Z1341⟩,Z2091,(R (R Z2993 u124 124) u126 126)⟩,⟨⟨Z724,(R (R (R (R Z5184 u48 48) u78 78) u112 112) u124 124),Z724,Z724⟩,⟨Z1518,Z7002,Z1518,Z1518⟩,(R u109 Z2327 109),Z3359⟩⟩,⟨⟨⟨Z87,Z3716,Z87,Z87⟩,⟨Z1099,(R (R Z5693 u48 48) u112 112),Z1099,Z1099⟩,⟨Z1742,Z7421,Z1742,Z1742⟩,(R u84 Z2667 84)⟩,⟨⟨Z296,(R (R Z4402 u48 48) u112 112),Z296,Z296⟩,⟨(R Z1199 u88 88),Z6225,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z1976,Z7628,Z1976,Z1976⟩,Z2840⟩,⟨⟨Z455,Z4965,Z455,Z455⟩,⟨(R Z1383 u28 28),Z6853,(R Z1383 u28 28),(R Z1383 u28 28)⟩,Z2179,(R Z3076 u28 28)⟩,⟨⟨(R u16 Z785 16),(R (R (R Z5304 u48 48) u112 112) u124 124),(R u16 Z785 16),(R u16 Z785 16)⟩,⟨Z1540,Z7078,Z1540,Z1540⟩,(R u49 Z2491 49),Z3463⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3795,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1115,(R Z5758 u124 124),Z1115,Z1115⟩,⟨(R u107 Z1815 107),Z7456,(R u107 Z1815 107),(R u107 Z1815 107)⟩,(R u113 Z2726 113)⟩,⟨⟨Z335,(R (R Z4676 u48 48) u112 112),Z335,Z335⟩,⟨Z1275,Z6577,Z1275,Z1275⟩,⟨Z1995,(R Z7679 u88 88),Z1995,Z1995⟩,(R u64 Z2857 64)⟩,⟨⟨Z512,(R (R (R Z5049 u48 48) u112 112) u126 126),Z512,Z512⟩,⟨(R u92 (R u84 Z1447 84) 92),(R Z6905 u88 88),(R u92 (R u84 Z1447 84) 92),(R u92 (R u84 Z1447 84) 92)⟩,(R u107 Z2228 107),(R u64 Z3220 64)⟩,⟨⟨(R Z905 u20 20),(R (R Z5468 u48 48) u112 112),(R Z905 u20 20),(R Z905 u20 20)⟩,⟨Z1577,Z7189,Z1577,Z1577⟩,(R u113 Z2515 113),Z3506⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3545,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u84 Z922 84),(R (R Z5502 u48 48) u112 112),(R u84 Z922 84),(R u84 Z922 84)⟩,⟨Z1586,Z7198,Z1586,Z1586⟩,(R u113 Z2520 113)⟩,⟨⟨Z172,Z3813,Z172,Z172⟩,⟨Z1130,(R Z5776 u124 124),Z1130,Z1130⟩,⟨Z1833,Z7466,Z1833,Z1833⟩,Z2750⟩,⟨⟨Z347,(R (R (R Z4703 u48 48) u112 112) u126 126),Z347,Z347⟩,⟨Z1299,Z6588,Z1299,Z1299⟩,⟨Z2018,Z7702,Z2018,Z2018⟩,Z2872⟩,⟨⟨(R u107 Z551 107),(R (R (R Z5068 u48 48) u78 78) u112 112),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R (R u92 Z1462 92) u124 124),Z6935,(R (R u92 Z1462 92) u124 124),(R (R u92 Z1462 92) u124 124)⟩,(R u107 Z2234 107),(R Z3258 u128 128)⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3578,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u92 (R u84 Z1023 84) 92),(R (R Z5584 u124 124) u126 126),(R u92 (R u84 Z1023 84) 92),(R u92 (R u84 Z1023 84) 92)⟩,⟨Z1611,(R Z7236 u88 88),Z1611,Z1611⟩,(R u113 Z2552 113)⟩,⟨⟨(R u65 Z225 65),Z3864,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1153,(R (R (R Z5845 u48 48) u112 112) u126 126),Z1153,Z1153⟩,⟨Z1877,Z7534,Z1877,Z1877⟩,(R Z2784 u126 126)⟩,⟨⟨(R u16 Z364 16),Z4813,(R u16 Z364 16),(R u16 Z364 16)⟩,⟨Z1327,Z6762,Z1327,Z1327⟩,⟨Z2053,Z7787,Z2053,Z2053⟩,Z2942⟩,⟨⟨(R u45 Z634 45),(R (R Z5145 u78 78) u124 124),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1498,Z6967,Z1498,Z1498⟩,(R u45 Z2308 45),Z3318⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3672,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1077,(R (R (R Z5644 u48 48) u112 112) u124 124),Z1077,Z1077⟩,⟨(R u64 (R u16 Z1635 16) 64),Z7400,(R u64 (R u16 Z1635 16) 64),(R u64 (R u16 Z1635 16) 64)⟩,(R u113 Z2613 113)⟩,⟨⟨Z269,(R (R Z4234 u48 48) u112 112),Z269,Z269⟩,⟨Z1188,Z6006,Z1188,Z1188⟩,⟨Z1943,Z7597,Z1943,Z1943⟩,Z2820⟩,⟨⟨(R (R Z403 u80 80) u88 88),(R (R Z4894 u48 48) u112 112),(R (R Z403 u80 80) u88 88),(R (R Z403 u80 80) u88 88)⟩,⟨(R u92 Z1347 92),(R Z6821 u88 88),(R u92 Z1347 92),(R u92 Z1347 92)⟩,(R Z2100 u112 112),(R (R Z2998 u124 124) u126 126)⟩,⟨⟨Z767,(R (R Z5217 u48 48) u112 112),Z767,Z767⟩,⟨Z1524,Z7007,Z1524,Z1524⟩,(R u45 Z2338 45),Z3403⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3735,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1104,(R Z5702 u124 124),Z1104,Z1104⟩,⟨Z1756,(R Z7428 u88 88),Z1756,Z1756⟩,(R u49 Z2688 49)⟩,⟨⟨Z310,Z4455,Z310,Z310⟩,⟨Z1217,Z6314,Z1217,Z1217⟩,⟨Z1984,(R Z7652 u88 88),Z1984,Z1984⟩,(R u64 Z2845 64)⟩,⟨⟨Z478,Z4996,Z478,Z478⟩,⟨(R u92 Z1390 92),Z6870,(R u92 Z1390 92),(R u92 Z1390 92)⟩,Z2200,(R u109 Z3145 109)⟩,⟨⟨(R (R u16 Z802 16) u48 48),Z5423,(R (R u16 Z802 16) u48 48),(R (R u16 Z802 16) u48 48)⟩,⟨Z1550,(R Z7109 u88 88),Z1550,Z1550⟩,(R u49 Z2499 49),Z3488⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3551,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z936,Z5517,Z936,Z936⟩,⟨Z1594,Z7206,Z1594,Z1594⟩,(R u49 Z2524 49)⟩,⟨⟨Z178,Z3821,Z178,Z178⟩,⟨Z1140,(R (R (R Z5781 u48 48) u112 112) u126 126),Z1140,Z1140⟩,⟨Z1847,(R Z7489 u88 88),Z1847,Z1847⟩,Z2756⟩,⟨⟨Z351,(R (R Z4746 u48 48) u112 112),Z351,Z351⟩,⟨Z1305,Z6718,Z1305,Z1305⟩,⟨Z2029,Z7710,Z2029,Z2029⟩,(R (R Z2890 u88 88) u128 128)⟩,⟨⟨(R u107 Z558 107),(R Z5095 u78 78),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1471,Z6942,Z1471,Z1471⟩,(R u107 Z2240 107),Z3263⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3598,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u92 (R u84 Z1030 84) 92),(R Z5605 u124 124),(R u92 (R u84 Z1030 84) 92),(R u92 (R u84 Z1030 84) 92)⟩,⟨Z1616,Z7246,Z1616,Z1616⟩,(R u113 Z2556 113)⟩,⟨⟨(R u65 Z232 65),Z3876,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1157,(R (R (R Z5855 u48 48) u112 112) u126 126),Z1157,Z1157⟩,⟨Z1887,Z7561,Z1887,Z1887⟩,Z2797⟩,⟨⟨Z369,Z4834,Z369,Z369⟩,⟨(R u92 Z1334 92),Z6791,(R u92 Z1334 92),(R u92 Z1334 92)⟩,⟨Z2078,Z7794,Z2078,Z2078⟩,Z2957⟩,⟨⟨(R u109 Z663 109),(R Z5165 u78 78),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1503,(R Z6974 u88 88),Z1503,Z1503⟩,(R u45 Z2312 45),Z3324⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3686,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1091,(R (R Z5658 u48 48) u112 112),Z1091,Z1091⟩,⟨(R (R (R Z1675 u80 80) u88 88) u128 128),(R Z7411 u88 88),(R (R (R Z1675 u80 80) u88 88) u128 128),(R (R (R Z1675 u80 80) u88 88) u128 128)⟩,Z2626⟩,⟨⟨Z277,Z4339,Z277,Z277⟩,⟨Z1192,Z6088,Z1192,Z1192⟩,⟨Z1962,Z7601,Z1962,Z1962⟩,Z2828⟩,⟨⟨(R u1 Z414 1),(R (R Z4901 u124 124) u126 126),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1351,Z6833,Z1351,Z1351⟩,(R u109 (R u107 Z2139 107) 109),(R u43 Z3018 43)⟩,⟨⟨(R Z775 u80 80),(R (R Z5242 u48 48) u112 112),(R Z775 u80 80),(R Z775 u80 80)⟩,⟨Z1529,Z7032,Z1529,Z1529⟩,(R u45 (R u43 Z2393 43) 45),Z3432⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3765,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1108,(R (R Z5720 u48 48) u112 112),Z1108,Z1108⟩,⟨Z1775,Z7435,Z1775,Z1775⟩,(R u113 Z2712 113)⟩,⟨⟨Z328,(R (R Z4534 u48 48) u112 112),Z328,Z328⟩,⟨(R Z1226 u20 20),(R Z6404 u88 88),(R Z1226 u20 20),(R Z1226 u20 20)⟩,⟨Z1988,(R Z7656 u88 88),Z1988,Z1988⟩,(R u64 Z2849 64)⟩,⟨⟨Z489,(R (R Z5007 u48 48) u112 112),Z489,Z489⟩,⟨Z1397,Z6886,Z1397,Z1397⟩,Z2204,(R Z3153 u126 126)⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z5435,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R (R Z1569 u78 78) u126 126),Z7140,(R (R Z1569 u78 78) u126 126),(R (R Z1569 u78 78) u126 126)⟩,(R u113 Z2507 113),Z3495⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3559,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z960 u20 20),(R Z5539 u124 124),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1602,Z7218,Z1602,Z1602⟩,(R u49 Z2528 49)⟩,⟨⟨(R u84 Z186 84),Z3835,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R Z1144 u88 88),(R (R Z5791 u48 48) u112 112),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1853,(R Z7508 u88 88),Z1853,Z1853⟩,Z2763⟩,⟨⟨(R u16 Z355 16),(R (R (R Z4763 u48 48) u78 78) u112 112),(R u16 Z355 16),(R u16 Z355 16)⟩,⟨Z1313,Z6727,Z1313,Z1313⟩,⟨Z2043,Z7772,Z2043,Z2043⟩,(R u49 Z2902 49)⟩,⟨⟨(R Z589 u28 28),(R (R (R Z5110 u48 48) u78 78) u112 112),(R Z589 u28 28),(R Z589 u28 28)⟩,⟨Z1489,Z6950,Z1489,Z1489⟩,(R u43 Z2250 43),(R u64 Z3269 64)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3613,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1042,Z5613,Z1042,Z1042⟩,⟨Z1620,Z7262,Z1620,Z1620⟩,Z2575⟩,⟨⟨Z247,Z3883,Z247,Z247⟩,⟨Z1161,(R (R Z5865 u48 48) u112 112),Z1161,Z1161⟩,⟨(R u45 Z1892 45),(R Z7571 u88 88),(R u45 Z1892 45),(R u45 Z1892 45)⟩,Z2809⟩,⟨⟨(R u16 Z373 16),(R (R Z4854 u48 48) u112 112),(R u16 Z373 16),(R u16 Z373 16)⟩,⟨Z1338,Z6798,Z1338,Z1338⟩,Z2085,Z2965⟩,⟨⟨(R u16 Z683 16),(R (R (R Z5178 u48 48) u78 78) u112 112),(R u16 Z683 16),(R u16 Z683 16)⟩,⟨Z1515,(R Z6980 u88 88),Z1515,Z1515⟩,(R u109 Z2323 109),Z3351⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3710,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1096,(R (R Z5675 u48 48) u112 112),Z1096,Z1096⟩,⟨(R u113 (R u65 Z1720 65) 113),Z7417,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,(R Z2653 u20 20)⟩,⟨⟨Z292,(R Z4364 u126 126),Z292,Z292⟩,⟨(R Z1196 u88 88),Z6173,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z1972,Z7608,Z1972,Z1972⟩,Z2835⟩,⟨⟨(R u65 Z440 65),(R Z4935 u126 126),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1378,Z6850,Z1378,Z1378⟩,Z2174,(R u107 Z3044 107)⟩,⟨⟨(R u16 Z780 16),(R (R Z5272 u48 48) u112 112),(R u16 Z780 16),(R u16 Z780 16)⟩,⟨Z1537,(R Z7070 u88 88),Z1537,Z1537⟩,(R u109 (R u107 Z2420 107) 109),Z3452⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3774,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1112,(R (R (R Z5745 u48 48) u112 112) u126 126),Z1112,Z1112⟩,⟨Z1782,Z7453,Z1782,Z1782⟩,(R u113 Z2719 113)⟩,⟨⟨Z332,(R (R Z4604 u48 48) u112 112),Z332,Z332⟩,⟨Z1258,(R Z6458 u88 88),Z1258,Z1258⟩,⟨Z1992,(R Z7669 u88 88),Z1992,Z1992⟩,(R u64 Z2854 64)⟩,⟨⟨(R Z508 u78 78),(R Z5045 u126 126),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨(R u92 Z1442 92),Z6899,(R u92 Z1442 92),(R u92 Z1442 92)⟩,(R u43 Z2224 43),Z3176⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z5449 u48 48) u112 112),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1573,Z7150,Z1573,Z1573⟩,(R u113 Z2511 113),Z3501⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3570,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z988,(R (R Z5577 u48 48) u112 112),Z988,Z988⟩,⟨Z1607,(R Z7227 u88 88),Z1607,Z1607⟩,(R u49 Z2532 49)⟩,⟨⟨(R u1 Z195 1),Z3858,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1149,(R (R (R Z5829 u48 48) u112 112) u124 124),Z1149,Z1149⟩,⟨Z1870,Z7520,Z1870,Z1870⟩,Z2776⟩,⟨⟨Z359,(R (R Z4779 u48 48) u112 112),Z359,Z359⟩,⟨Z1317,Z6749,Z1317,Z1317⟩,⟨Z2048,Z7779,Z2048,Z2048⟩,(R u113 Z2928 113)⟩,⟨⟨(R Z613 u80 80),(R Z5123 u78 78),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1494,Z6962,Z1494,Z1494⟩,(R u107 Z2272 107),(R u64 Z3277 64)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3635,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1065,(R (R Z5627 u48 48) u112 112),Z1065,Z1065⟩,⟨Z1625,Z7288,Z1625,Z1625⟩,(R u49 Z2588 49)⟩,⟨⟨Z263,(R (R Z4102 u48 48) u112 112),Z263,Z263⟩,⟨Z1167,(R (R Z5869 u124 124) u126 126),Z1167,Z1167⟩,⟨(R u109 Z1925 109),(R Z7576 u88 88),(R u109 Z1925 109),(R u109 Z1925 109)⟩,Z2815⟩,⟨⟨Z392,Z4864,Z392,Z392⟩,⟨Z1342,Z6810,Z1342,Z1342⟩,Z2094,(R (R Z2994 u124 124) u126 126)⟩,⟨⟨(R u16 Z732 16),(R (R (R (R Z5185 u48 48) u78 78) u112 112) u126 126),(R u16 Z732 16),(R u16 Z732 16)⟩,⟨Z1519,Z7003,Z1519,Z1519⟩,(R u109 Z2328 109),Z3372⟩⟩,⟨⟨⟨Z88,Z3719,Z88,Z88⟩,⟨Z1100,(R (R Z5698 u48 48) u112 112),Z1100,Z1100⟩,⟨Z1743,(R Z7423 u88 88),Z1743,Z1743⟩,(R u84 Z2673 84)⟩,⟨⟨(R Z297 u78 78),(R (R Z4404 u48 48) u112 112),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1204,Z6226,Z1204,Z1204⟩,⟨Z1979,(R Z7634 u88 88),Z1979,Z1979⟩,Z2841⟩,⟨⟨Z459,(R (R Z4974 u48 48) u112 112),Z459,Z459⟩,⟨(R Z1385 u28 28),Z6854,(R Z1385 u28 28),(R Z1385 u28 28)⟩,Z2193,Z3105⟩,⟨⟨(R u16 Z788 16),(R (R (R Z5305 u48 48) u112 112) u126 126),(R u16 Z788 16),(R u16 Z788 16)⟩,⟨Z1541,Z7080,Z1541,Z1541⟩,(R u49 Z2492 49),Z3464⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3799,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1126,(R (R Z5763 u48 48) u112 112),Z1126,Z1126⟩,⟨(R u107 Z1818 107),Z7457,(R u107 Z1818 107),(R u107 Z1818 107)⟩,Z2731⟩,⟨⟨Z336,(R (R Z4696 u48 48) u112 112),Z336,Z336⟩,⟨Z1276,Z6582,Z1276,Z1276⟩,⟨Z1996,(R Z7682 u88 88),Z1996,Z1996⟩,(R u64 Z2858 64)⟩,⟨⟨(R u43 Z522 43),(R (R Z5050 u48 48) u112 112),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R u92 (R u84 Z1450 84) 92),Z6913,(R u92 (R u84 Z1450 84) 92),(R u92 (R u84 Z1450 84) 92)⟩,(R u107 Z2229 107),Z3237⟩,⟨⟨(R Z906 u20 20),Z5484,(R Z906 u20 20),(R Z906 u20 20)⟩,⟨Z1579,(R Z7190 u88 88),Z1579,Z1579⟩,(R u113 Z2516 113),Z3517⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3546,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u84 Z924 84),Z5510,(R u84 Z924 84),(R u84 Z924 84)⟩,⟨Z1589,Z7200,Z1589,Z1589⟩,(R u113 Z2521 113)⟩,⟨⟨(R u84 Z173 84),Z3817,(R u84 Z173 84),(R u84 Z173 84)⟩,⟨Z1131,(R Z5777 u126 126),Z1131,Z1131⟩,⟨Z1837,Z7479,Z1837,Z1837⟩,Z2751⟩,⟨⟨Z348,(R (R (R Z4704 u48 48) u112 112) u126 126),Z348,Z348⟩,⟨Z1301,Z6593,Z1301,Z1301⟩,⟨Z2020,Z7703,Z2020,Z2020⟩,Z2878⟩,⟨⟨(R u107 Z554 107),(R Z5088 u78 78),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1466,Z6937,Z1466,Z1466⟩,(R u107 Z2236 107),(R Z3260 u128 128)⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3579,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u92 (R u84 Z1024 84) 92),(R (R Z5593 u48 48) u112 112),(R u92 (R u84 Z1024 84) 92),(R u92 (R u84 Z1024 84) 92)⟩,⟨Z1612,Z7239,Z1612,Z1612⟩,(R u113 Z2553 113)⟩,⟨⟨(R u65 Z226 65),Z3866,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1154,(R (R Z5850 u124 124) u126 126),Z1154,Z1154⟩,⟨Z1884,Z7535,Z1884,Z1884⟩,(R Z2785 u126 126)⟩,⟨⟨Z365,(R (R Z4821 u48 48) u112 112),Z365,Z365⟩,⟨(R Z1330 u28 28),Z6782,(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨Z2056,Z7788,Z2056,Z2056⟩,Z2946⟩,⟨⟨(R u109 Z657 109),(R (R Z5146 u78 78) u126 126),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1499,Z6969,Z1499,Z1499⟩,(R u45 Z2309 45),Z3319⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3677,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1083,(R (R (R Z5645 u48 48) u112 112) u126 126),Z1083,Z1083⟩,⟨(R u16 Z1639 16),Z7402,(R u16 Z1639 16),(R u16 Z1639 16)⟩,(R u113 Z2614 113)⟩,⟨⟨Z270,(R (R Z4236 u48 48) u112 112),Z270,Z270⟩,⟨Z1189,Z6007,Z1189,Z1189⟩,⟨Z1953,Z7598,Z1953,Z1953⟩,Z2821⟩,⟨⟨(R (R Z404 u80 80) u88 88),(R (R (R Z4895 u48 48) u112 112) u124 124),(R (R Z404 u80 80) u88 88),(R (R Z404 u80 80) u88 88)⟩,⟨(R u92 Z1348 92),(R Z6823 u88 88),(R u92 Z1348 92),(R u92 Z1348 92)⟩,(R Z2101 u112 112),Z2999⟩,⟨⟨(R Z772 u80 80),Z5222,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1525,Z7012,Z1525,Z1525⟩,(R u45 Z2339 45),Z3412⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3737,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1105,(R Z5703 u126 126),Z1105,Z1105⟩,⟨Z1768,(R Z7429 u88 88),Z1768,Z1768⟩,(R u49 Z2694 49)⟩,⟨⟨Z314,(R (R Z4494 u48 48) u112 112),Z314,Z314⟩,⟨(R Z1222 u20 20),Z6316,(R Z1222 u20 20),(R Z1222 u20 20)⟩,⟨Z1985,(R Z7653 u88 88),Z1985,Z1985⟩,Z2846⟩,⟨⟨Z480,(R (R Z4997 u48 48) u112 112),Z480,Z480⟩,⟨(R u92 Z1391 92),Z6871,(R u92 Z1391 92),(R u92 Z1391 92)⟩,Z2201,(R u109 Z3147 109)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z5426 u48 48) u112 112),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R Z1566 u78 78),Z7119,(R Z1566 u78 78),(R Z1566 u78 78)⟩,(R u49 Z2500 49),Z3489⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3553,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z957 u20 20),(R Z5529 u124 124),(R Z957 u20 20),(R Z957 u20 20)⟩,⟨Z1596,Z7211,Z1596,Z1596⟩,(R u49 Z2525 49)⟩,⟨⟨(R u84 Z179 84),Z3823,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨Z1141,(R (R Z5782 u48 48) u112 112),Z1141,Z1141⟩,⟨Z1849,Z7492,Z1849,Z1849⟩,Z2757⟩,⟨⟨Z352,(R Z4751 u78 78),Z352,Z352⟩,⟨Z1306,(R Z6719 u88 88),Z1306,Z1306⟩,⟨Z2032,Z7728,Z2032,Z2032⟩,(R (R Z2891 u88 88) u128 128)⟩,⟨⟨Z559,(R (R (R Z5097 u48 48) u78 78) u112 112),Z559,Z559⟩,⟨Z1474,Z6944,Z1474,Z1474⟩,(R u107 Z2241 107),(R u64 Z3265 64)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3601,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u84 Z1031 84),Z5609,(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨Z1617,Z7258,Z1617,Z1617⟩,(R u113 Z2557 113)⟩,⟨⟨(R u65 Z233 65),Z3878,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1158,(R (R Z5856 u48 48) u112 112),Z1158,Z1158⟩,⟨Z1888,(R Z7567 u88 88),Z1888,Z1888⟩,Z2801⟩,⟨⟨(R u16 Z370 16),(R Z4835 u124 124),(R u16 Z370 16),(R u16 Z370 16)⟩,⟨(R u92 Z1335 92),Z6793,(R u92 Z1335 92),(R u92 Z1335 92)⟩,⟨Z2079,Z7844,Z2079,Z2079⟩,Z2958⟩,⟨⟨(R u109 Z664 109),(R Z5168 u78 78),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1506,(R Z6975 u88 88),Z1506,Z1506⟩,(R u109 Z2315 109),Z3328⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3688,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1093,(R Z5660 u124 124),Z1093,Z1093⟩,⟨(R u49 (R u1 Z1688 1) 49),Z7412,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,Z2628⟩,⟨⟨Z285,(R (R Z4350 u48 48) u112 112),Z285,Z285⟩,⟨Z1193,Z6133,Z1193,Z1193⟩,⟨Z1964,Z7602,Z1964,Z1964⟩,Z2831⟩,⟨⟨Z429,(R (R (R Z4916 u48 48) u78 78) u112 112),Z429,Z429⟩,⟨Z1353,Z6837,Z1353,Z1353⟩,(R u109 (R u107 Z2140 107) 109),(R u107 Z3037 107)⟩,⟨⟨Z776,Z5246,Z776,Z776⟩,⟨Z1531,Z7038,Z1531,Z1531⟩,(R u45 (R u43 Z2394 43) 45),Z3434⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3767,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1109,(R (R Z5738 u48 48) u112 112),Z1109,Z1109⟩,⟨Z1777,Z7436,Z1777,Z1777⟩,(R u113 Z2713 113)⟩,⟨⟨Z329,(R (R Z4536 u48 48) u112 112),Z329,Z329⟩,⟨(R Z1227 u20 20),Z6416,(R Z1227 u20 20),(R Z1227 u20 20)⟩,⟨Z1989,(R Z7657 u88 88),Z1989,Z1989⟩,(R u64 Z2851 64)⟩,⟨⟨Z500,(R (R Z5016 u48 48) u112 112),Z500,Z500⟩,⟨Z1412,(R Z6889 u88 88),Z1412,Z1412⟩,Z2205,(R u64 Z3169 64)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z5438 u48 48) u112 112),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R (R Z1570 u78 78) u126 126),Z7141,(R (R Z1570 u78 78) u126 126),(R (R Z1570 u78 78) u126 126)⟩,(R u113 Z2508 113),Z3496⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3564,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z962,(R (R Z5546 u48 48) u112 112),Z962,Z962⟩,⟨Z1604,Z7219,Z1604,Z1604⟩,(R u49 Z2529 49)⟩,⟨⟨(R u84 Z187 84),Z3842,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R Z1145 u88 88),(R (R Z5807 u48 48) u112 112),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z1856,(R Z7510 u88 88),Z1856,Z1856⟩,Z2764⟩,⟨⟨Z356,(R Z4764 u78 78),Z356,Z356⟩,⟨Z1314,(R Z6736 u88 88),Z1314,Z1314⟩,⟨Z2044,Z7773,Z2044,Z2044⟩,Z2916⟩,⟨⟨(R u92 Z594 92),(R Z5111 u78 78),(R u92 Z594 92),(R u92 Z594 92)⟩,⟨Z1490,Z6955,Z1490,Z1490⟩,(R u43 Z2251 43),(R u64 Z3271 64)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3620,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1044,(R Z5614 u124 124),Z1044,Z1044⟩,⟨Z1621,Z7263,Z1621,Z1621⟩,(R u49 Z2576 49)⟩,⟨⟨Z251,Z3884,Z251,Z251⟩,⟨Z1163,(R (R (R (R Z5866 u48 48) u112 112) u124 124) u126 126),Z1163,Z1163⟩,⟨(R u45 Z1904 45),(R Z7572 u88 88),(R u45 Z1904 45),(R u45 Z1904 45)⟩,Z2810⟩,⟨⟨Z380,Z4859,Z380,Z380⟩,⟨Z1339,Z6800,Z1339,Z1339⟩,Z2087,Z2968⟩,⟨⟨Z688,(R (R Z5180 u78 78) u124 124),Z688,Z688⟩,⟨Z1516,Z6988,Z1516,Z1516⟩,(R u109 Z2325 109),Z3353⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3713,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1097,(R (R Z5682 u48 48) u112 112),Z1097,Z1097⟩,⟨(R u113 (R u65 Z1723 65) 113),Z7418,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,(R Z2654 u20 20)⟩,⟨⟨(R Z294 u78 78),Z4371,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R Z1197 u88 88),(R Z6185 u88 88),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z1973,Z7614,Z1973,Z1973⟩,Z2836⟩,⟨⟨(R u65 Z446 65),(R (R Z4961 u48 48) u112 112),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R Z1381 u28 28),Z6851,(R Z1381 u28 28),(R Z1381 u28 28)⟩,Z2175,(R Z3047 u124 124)⟩,⟨⟨(R u16 Z782 16),(R (R Z5298 u48 48) u112 112),(R u16 Z782 16),(R u16 Z782 16)⟩,⟨Z1538,Z7071,Z1538,Z1538⟩,(R u109 (R u107 Z2421 107) 109),Z3458⟩⟩,⟨⟨⟨Z139,Z3793,Z139,Z139⟩,⟨Z1113,(R (R Z5746 u48 48) u112 112),Z1113,Z1113⟩,⟨Z1784,Z7454,Z1784,Z1784⟩,(R u113 Z2720 113)⟩,⟨⟨Z333,(R (R Z4632 u48 48) u112 112),Z333,Z333⟩,⟨Z1260,(R Z6460 u88 88),Z1260,Z1260⟩,⟨Z1993,(R Z7674 u88 88),Z1993,Z1993⟩,(R u64 Z2855 64)⟩,⟨⟨(R Z510 u78 78),(R (R Z5047 u48 48) u112 112),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u92 (R u84 Z1444 84) 92),Z6902,(R u92 (R u84 Z1444 84) 92),(R u92 (R u84 Z1444 84) 92)⟩,(R u43 Z2225 43),Z3183⟩,⟨⟨Z883,(R (R Z5459 u48 48) u112 112),Z883,Z883⟩,⟨Z1574,Z7167,Z1574,Z1574⟩,(R u113 Z2512 113),Z3503⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3572,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u92 (R u84 Z1017 84) 92),(R (R (R Z5578 u48 48) u112 112) u124 124),(R u92 (R u84 Z1017 84) 92),(R u92 (R u84 Z1017 84) 92)⟩,⟨Z1608,(R Z7229 u88 88),Z1608,Z1608⟩,(R u113 Z2549 113)⟩,⟨⟨(R u1 Z200 1),Z3859,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1150,(R (R (R Z5830 u48 48) u112 112) u126 126),Z1150,Z1150⟩,⟨Z1874,Z7531,Z1874,Z1874⟩,(R Z2781 u126 126)⟩,⟨⟨Z360,Z4799,Z360,Z360⟩,⟨Z1324,Z6753,Z1324,Z1324⟩,⟨Z2049,Z7782,Z2049,Z2049⟩,(R u113 Z2930 113)⟩,⟨⟨Z618,(R (R Z5124 u78 78) u124 124),Z618,Z618⟩,⟨Z1495,Z6963,Z1495,Z1495⟩,(R u107 Z2277 107),(R u64 Z3279 64)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3639,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1070,(R (R Z5633 u48 48) u112 112),Z1070,Z1070⟩,⟨Z1627,Z7290,Z1627,Z1627⟩,(R u113 Z2602 113)⟩,⟨⟨Z265,(R (R Z4104 u48 48) u112 112),Z265,Z265⟩,⟨Z1185,Z5969,Z1185,Z1185⟩,⟨(R u109 Z1930 109),Z7579,(R u109 Z1930 109),(R u109 Z1930 109)⟩,Z2816⟩,⟨⟨(R (R Z400 u80 80) u88 88),(R (R Z4871 u48 48) u112 112),(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨(R u92 Z1344 92),Z6812,(R u92 Z1344 92),(R u92 Z1344 92)⟩,(R Z2096 u112 112),(R (R Z2995 u124 124) u126 126)⟩,⟨⟨Z750,(R (R (R Z5186 u48 48) u78 78) u112 112),Z750,Z750⟩,⟨Z1520,Z7004,Z1520,Z1520⟩,(R u45 Z2335 45),Z3373⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3721,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1101,(R (R (R Z5699 u48 48) u112 112) u124 124),Z1101,Z1101⟩,⟨Z1753,(R Z7425 u88 88),Z1753,Z1753⟩,(R Z2675 u124 124)⟩,⟨⟨(R Z298 u78 78),Z4418,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1205,Z6227,Z1205,Z1205⟩,⟨Z1981,(R Z7635 u88 88),Z1981,Z1981⟩,(R u64 Z2842 64)⟩,⟨⟨Z471,(R Z4977 u126 126),Z471,Z471⟩,⟨(R u92 Z1387 92),Z6857,(R u92 Z1387 92),(R u92 Z1387 92)⟩,Z2197,(R u45 Z3115 45)⟩,⟨⟨(R u16 Z789 16),(R (R Z5306 u48 48) u112 112),(R u16 Z789 16),(R u16 Z789 16)⟩,⟨Z1544,Z7086,Z1544,Z1544⟩,(R u49 Z2493 49),Z3465⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3800,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1127,(R Z5765 u124 124),Z1127,Z1127⟩,⟨(R u107 Z1819 107),Z7458,(R u107 Z1819 107),(R u107 Z1819 107)⟩,Z2734⟩,⟨⟨Z340,(R (R (R Z4698 u48 48) u112 112) u124 124),Z340,Z340⟩,⟨Z1279,Z6585,Z1279,Z1279⟩,⟨Z2006,(R Z7683 u88 88),Z2006,Z2006⟩,(R u64 Z2860 64)⟩,⟨⟨(R u43 Z531 43),(R Z5056 u126 126),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R u92 Z1451 92),Z6932,(R u92 Z1451 92),(R u92 Z1451 92)⟩,(R u107 Z2230 107),Z3250⟩,⟨⟨(R Z907 u20 20),(R (R Z5499 u48 48) u112 112),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨Z1583,Z7191,Z1583,Z1583⟩,(R u113 Z2517 113),Z3519⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26726 ok26726)
