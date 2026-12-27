import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H3_R1_H1_R1_H4_R1_H1_R1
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
private def s37694 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1144050111280365750) (lf 8560054952304818077732) (lf 57349)) (node (lf 2080612377) (lf 1335340) (lf 2080612377) (lf 2080612377)) (node (lf 138001260109995) (lf 116559507521576) (lf 138001260109995) (lf 138001260109995)) (node (lf 1777875) (lf 1004410481660166204) (lf 1777875) (lf 1777875))) (node (node (lf 79791760605869319544422404) (lf 3178765) (lf 9002866883166711824422) (lf 79791760605869319544422404)) (node (lf 11342766245) (lf 7600815242275805528080) (lf 11342766245) (lf 11342766245)) (node (lf 140200551768223) (lf 109959216431156) (lf 140200551768223) (lf 140200551768223)) (node (lf 942187) (lf 846751500763267080) (lf 942187) (lf 942187))) (node (node (lf 81605370723237347941498886) (lf 3440955) (lf 7231979458684443410482) (lf 81605370723237347941498886)) (node (lf 34637770743823) (lf 864777994168942620) (lf 34637770743823) (lf 34637770743823)) (node (lf 128107668906181) (lf 131955623329876) (lf 128107668906181) (lf 128107668906181)) (node (lf 132506789388457) (lf 9002776796880513089548) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 46732801155093) (lf 3211631) (lf 46732801155093) (lf 46732801155093)) (node (lf 8929061901273685835922) (lf 9371702681051725103134) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 131405532717199) (lf 1004406080929234964) (lf 131405532717199) (lf 131405532717199)) (node (lf 8855513644349823500462) (lf 7010501419716539875348) (lf 8855513644349823500462) (lf 8855513644349823500462)))) (node (node (node (lf 1597575) (lf 16846315707) (lf 8560090981101837107236) (lf 1597575)) (node (lf 417827) (lf 10939727924) (lf 417827) (lf 417827)) (node (lf 35738221912093) (lf 918836583665713196) (lf 35738221912093) (lf 35738221912093)) (node (lf 5973385289) (lf 5460866824533992112136) (lf 5973385289) (lf 5973385289))) (node (node (lf 110512261243017) (lf 3359007) (lf 9002812842170206535722) (lf 110512261243017)) (node (lf 90067113590792198824411146) (lf 8855301925681393827856) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 12953567420) (lf 113261912113206) (lf 12953567420) (lf 12953567420)) (node (lf 1597603) (lf 7674701293364533772296) (lf 1597603) (lf 1597603))) (node (node (lf 7600770206283894702214) (lf 3375433) (lf 8781695117560772362300) (lf 7600770206283894702214)) (node (lf 131404458746023) (lf 8053424156) (lf 131404458746023) (lf 131404458746023)) (node (lf 15772262603) (lf 950363984107126792) (lf 15772262603) (lf 15772262603)) (node (lf 16846282987) (lf 8560136003903971360780) (lf 16846282987) (lf 16846282987))) (node (node (lf 10268893331) (lf 3219847) (lf 10268893331) (lf 10268893331)) (node (lf 34638307680295) (lf 7822257243650597011486) (lf 34638307680295) (lf 34638307680295)) (node (lf 62127843418129) (lf 1004400584444756004) (lf 62127843418129) (lf 62127843418129)) (node (lf 62129722695761) (lf 8560054943508725055508) (lf 62129722695761) (lf 62129722695761)))) (node (node (node (lf 4630814725) (lf 8523833407) (lf 8707908128071660404772) (lf 4630814725)) (node (lf 1026913085091496068) (lf 14228414548) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 34638576148527) (lf 1144009971319865390) (lf 34638576148527) (lf 34638576148527)) (node (lf 104576584825608356753915930) (lf 6567707497755597504520) (lf 104576584825608356753915930) (lf 104576584825608356753915930))) (node (node (lf 11476787339) (lf 3260711) (lf 846774590507466800) (lf 11476787339)) (node (lf 24741897609229) (lf 1080943083460100112) (lf 24741897609229) (lf 24741897609229)) (node (lf 8412670172896167502018) (lf 1144016568390189114) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 16443613413) (lf 6567707499954620760076) (lf 16443613413) (lf 16443613413))) (node (node (lf 1140957193) (lf 3424597) (lf 1140957193) (lf 1140957193)) (node (lf 62125695688721) (lf 102262634922012) (lf 62125695688721) (lf 62125695688721)) (node (lf 114912724082829) (lf 116007872364556) (lf 114912724082829) (lf 114912724082829)) (node (lf 16175177957) (lf 666610813397794830) (lf 16175177957) (lf 16175177957))) (node (node (lf 10268876937) (lf 92369915805724) (lf 10268876937) (lf 10268876937)) (node (lf 9076653868811560468630) (lf 783718697629237288) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1080978823360118928) (lf 950362886608748582) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 132507124957392) (lf 8707709960891962720276) (lf 132507124957392) (lf 132507124957392)))) (node (node (node (lf 9597689991) (lf 211114689167424) (lf 1044926379994775590) (lf 9597689991)) (node (lf 6715398561535624495238) (lf 711647907975233552) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 140200686117051) (lf 131953073193006) (lf 140200686117051) (lf 140200686117051)) (node (lf 1810525) (lf 8707601867903835865096) (lf 1810525) (lf 1810525))) (node (node (lf 81000834017453136196747268) (lf 3326257) (lf 1071961172301299760) (lf 81000834017453136196747268)) (node (lf 90673421238057828838834188) (lf 7527091320773662916632) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 40136939708425) (lf 113263120072776) (lf 40136939708425) (lf 40136939708425)) (node (lf 16040911015) (lf 8781388846397831544844) (lf 16040911015) (lf 16040911015))) (node (node (lf 114358941237388) (lf 3162467) (lf 114358941237388) (lf 114358941237388)) (node (lf 32439284441139) (lf 13825064988) (lf 32439284441139) (lf 32439284441139)) (node (lf 8707854107422429315212) (lf 1004392886386851854) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 132507192090831) (lf 936826793187737614) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 1946329101) (lf 92369915904040) (lf 1946329101) (lf 1946329101)) (node (lf 94905178124558541550665770) (lf 8855256902879259574312) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 134704738771141) (lf 1062972119015325738) (lf 134704738771141) (lf 134704738771141)) (node (lf 13724918087124272316500) (lf 6272640672762163413028) (lf 13724918087124272316500) (lf 13724918087124272316500))))) (node (node (node (node (lf 155655) (lf 13872496543863466164312) (lf 801730896981262372) (lf 155655)) (node (lf 4362330137) (lf 95668450787374) (lf 4362330137) (lf 4362330137)) (node (lf 9224227824150619963546) (lf 1080956277599633448) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1777815) (lf 1062952873400885308) (lf 1777815) (lf 1777815))) (node (node (lf 92918464454791) (lf 3391763) (lf 846770192460939306) (lf 92918464454791)) (node (lf 15637749927) (lf 837748699420786704) (lf 15637749927) (lf 15637749927)) (node (lf 9371810785588751483038) (lf 14227767348) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 1990885) (lf 1062924286098276360) (lf 1990885) (lf 1990885))) (node (node (lf 87420906365063) (lf 3178813) (lf 9002947954557074407474) (lf 87420906365063)) (node (lf 61026049777679) (lf 10603446300) (lf 61026049777679) (lf 61026049777679)) (node (lf 128107132035209) (lf 139654083887216) (lf 128107132035209) (lf 128107132035209)) (node (lf 1080992019110461608) (lf 882782497342357516) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 117108257235091) (lf 3342703) (lf 117108257235091) (lf 117108257235091)) (node (lf 29140480991253) (lf 6715398556030482104350) (lf 29140480991253) (lf 29140480991253)) (node (lf 8781650092566125297806) (lf 1044951121959649300) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 1974385) (lf 8707601874500905631764) (lf 1974385) (lf 1974385)))) (node (node (node (lf 1335443) (lf 16846266557) (lf 7231970443788607258660) (lf 1335443)) (node (lf 1466531) (lf 107214598504502) (lf 1466531) (lf 1466531)) (node (lf 12953559227) (lf 954873077803057196) (lf 12953559227) (lf 12953559227)) (node (lf 8120901657) (lf 630578717843881992) (lf 8120901657) (lf 8120901657))) (node (node (lf 7379454317793297612932) (lf 3490079) (lf 8560136020396645777450) (lf 7379454317793297612932)) (node (lf 129205167055019) (lf 109960827043856) (lf 129205167055019) (lf 129205167055019)) (node (lf 1663171) (lf 139650191573046) (lf 1663171) (lf 1663171)) (node (lf 7852597349) (lf 8560226073697495678984) (lf 7852597349) (lf 7852597349))) (node (node (lf 7600842271574514024582) (lf 3457357) (lf 8707746012778725933118) (lf 7600842271574514024582)) (node (lf 1071961176664260774) (lf 918829986595848220) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 8634004080183119200394) (lf 1044957718224109576) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 15772246187) (lf 7231979437793722482700) (lf 15772246187) (lf 15772246187))) (node (node (lf 10671546515) (lf 3408255) (lf 10671546515) (lf 10671546515)) (node (lf 11437512784544503578646) (lf 105563719991326) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 114912858317001) (lf 1004407181514620964) (lf 114912858317001) (lf 114912858317001)) (node (lf 62129722499121) (lf 846758097833033748) (lf 62129722499121) (lf 62129722499121)))) (node (node (node (lf 13221568645) (lf 140204578889919) (lf 765703199339659302) (lf 13221568645)) (node (lf 30239724199943) (lf 16107724912) (lf 30239724199943) (lf 30239724199943)) (node (lf 69823216705583) (lf 9371765740242601426990) (lf 69823216705583) (lf 69823216705583)) (node (lf 2056413) (lf 8559955857719852957704) (lf 2056413) (lf 2056413))) (node (node (lf 1155085) (lf 3195179) (lf 1044932977064558640) (lf 1155085)) (node (lf 59926403964941) (lf 918817891967795224) (lf 59926403964941) (lf 59926403964941)) (node (lf 8412670172895966150788) (lf 112163071557696) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16443547813) (lf 8559955859918876213260) (lf 16443547813) (lf 16443547813))) (node (node (lf 5435957261) (lf 3359063) (lf 5435957261) (lf 5435957261)) (node (lf 35737416605713) (lf 927847081589604380) (lf 35737416605713) (lf 35737416605713)) (node (lf 130306155323589) (lf 1004406080392364044) (lf 130306155323589) (lf 130306155323589)) (node (lf 1080994218402152652) (lf 6125057700878335901710) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 1269787) (lf 1335324) (lf 1269787) (lf 1269787)) (node (lf 12953395353) (lf 9371729708147047514152) (lf 12953395353) (lf 12953395353)) (node (lf 942163) (lf 93464058789930) (lf 942163) (lf 942163)) (node (lf 111830139851395719213236274) (lf 8707718968091217477652) (lf 111830139851395719213236274) (lf 111830139851395719213236274)))) (node (node (node (lf 11208351879) (lf 3195139) (lf 6936777503711955402790) (lf 11208351879)) (node (lf 8486322024707295297670) (lf 864770297587531792) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 106115691307167) (lf 9372026949020989390894) (lf 106115691307167) (lf 106115691307167)) (node (lf 14832804045) (lf 747672308155727880) (lf 14832804045) (lf 14832804045))) (node (node (lf 79174300680324) (lf 3375413) (lf 1044949469739221040) (lf 79174300680324)) (node (lf 34637904994347) (lf 7822284261949826400280) (lf 34637904994347) (lf 34637904994347)) (node (lf 48933166948361) (lf 13422755912) (lf 48933166948361) (lf 48933166948361)) (node (lf 1908841) (lf 6936723446222775697420) (lf 1908841) (lf 1908841))) (node (node (lf 3422724115) (lf 3178857) (lf 3422724115) (lf 3422724115)) (node (lf 92484965266054652776169490) (lf 16107044892) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 61028331806735) (lf 950362884998135822) (lf 61028331806735) (lf 61028331806735)) (node (lf 132507192058031) (lf 7010609502809062080526) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 85837127663780156267462668) (lf 11275624488) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 105016045559979) (lf 7379562412976084877352) (lf 105016045559979) (lf 105016045559979)) (node (lf 9003002018649834406084) (lf 116011093688368) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 16443547861) (lf 7010510435711887654948) (lf 16443547861) (lf 16443547861))))) (node (node (node (node (lf 1106053) (lf 8255266875) (lf 936838887815643172) (lf 1106053)) (node (lf 4362313745) (lf 13087653934) (lf 4362313745) (lf 4362313745)) (node (lf 35738222026805) (lf 102258474123308) (lf 35738222026805) (lf 35738222026805)) (node (lf 1827015) (lf 1071972722408276028) (lf 1827015) (lf 1827015))) (node (node (lf 84122371432581) (lf 3490073) (lf 1044928579018031146) (lf 84122371432581)) (node (lf 128104447385737) (lf 7600842263873569800208) (lf 128104447385737) (lf 128104447385737)) (node (lf 35738356260913) (lf 131949449314356) (lf 35738356260913) (lf 35738356260913)) (node (lf 1990887) (lf 7674647250169005228040) (lf 1990887) (lf 1990887))) (node (node (lf 113810124972175) (lf 3350935) (lf 7674728343549600366652) (lf 113810124972175)) (node (lf 91277957943849737030778894) (lf 900812289282998300) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 8560226109437932765320) (lf 950340894362599432) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 1925227) (lf 1071933684510490636) (lf 1925227) (lf 1925227))) (node (node (lf 116558434312338) (lf 3277173) (lf 116558434312338) (lf 116558434312338)) (node (lf 64325524299813) (lf 9371729702649489375262) (lf 64325524299813) (lf 64325524299813)) (node (lf 44535523156041) (lf 1004393987374891044) (lf 44535523156041) (lf 44535523156041)) (node (lf 62129856946225) (lf 6567788569145960087572) (lf 62129856946225) (lf 62129856946225)))) (node (node (node (lf 872488965) (lf 15906611389) (lf 8781496945983028166692) (lf 872488965)) (node (lf 55528894341157) (lf 12886237248) (lf 55528894341157) (lf 55528894341157)) (node (lf 35738356244527) (lf 13825065004) (lf 35738356244527) (lf 35738356244527)) (node (lf 778333) (lf 8559919828922833928200) (lf 778333) (lf 778333))) (node (node (lf 1006739467) (lf 3178789) (lf 7674701312056231444522) (lf 1006739467)) (node (lf 1053937981793255562) (lf 8855355968876922372112) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 97926681115941660810297348) (lf 9371810782835944980538) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7315693605) (lf 6051171644292049518604) (lf 7315693605) (lf 7315693605))) (node (node (lf 26939175854093) (lf 3440975) (lf 9003083069142965534782) (lf 26939175854093)) (node (lf 26941189365801) (lf 105557411659804) (lf 26941189365801) (lf 26941189365801)) (node (lf 59928820162573) (lf 738667310273036300) (lf 59928820162573) (lf 59928820162573)) (node (lf 62129722466349) (lf 7674728317161321299980) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 12282159239) (lf 3277185) (lf 12282159239) (lf 12282159239)) (node (lf 12282388631) (lf 918821193455861790) (lf 12282388631) (lf 12282388631)) (node (lf 114912858284177) (lf 1062972118612672548) (lf 114912858284177) (lf 114912858284177)) (node (lf 7583965233) (lf 1044916484390125588) (lf 7583965233) (lf 7583965233)))) (node (node (node (lf 11074183301) (lf 1148555360443547838) (lf 7231889380094826070054) (lf 11074183301)) (node (lf 88859811084653856798556166) (lf 1597560) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 69823216672799) (lf 9371783754641110941742) (lf 69823216672799) (lf 69823216672799)) (node (lf 1826971) (lf 6272631650169745866760) (lf 1826971) (lf 1826971))) (node (node (lf 15944059559941) (lf 3457325) (lf 882808885621522480) (lf 15944059559941)) (node (lf 33538393350157) (lf 6420223625954293252120) (lf 33538393350157) (lf 33538393350157)) (node (lf 15503794375) (lf 116561118134336) (lf 15503794375) (lf 15503794375)) (node (lf 7047274535) (lf 6272631652368769122316) (lf 7047274535) (lf 7047274535))) (node (node (lf 44533509398537) (lf 3490135) (lf 44533509398537) (lf 44533509398537)) (node (lf 62126769446929) (lf 105561169854492) (lf 62126769446929) (lf 62126769446929)) (node (lf 130306155323533) (lf 1004410478438940684) (lf 130306155323533) (lf 130306155323533)) (node (lf 69826438324271) (lf 9002749776382260445198) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 3959660571) (lf 756694358199435294) (lf 3959660571) (lf 3959660571)) (node (lf 12886278296) (lf 11274715176) (lf 12886278296) (lf 12886278296)) (node (lf 1990867) (lf 950357389318963242) (lf 1990867) (lf 1990867)) (node (lf 16577880243) (lf 8707745989688981749780) (lf 16577880243) (lf 16577880243)))) (node (node (node (lf 7305658333200028598407) (lf 3326211) (lf 9002812839971183280166) (lf 7305658333200028598407)) (node (lf 57727112241189) (lf 79172890492944) (lf 57727112241189) (lf 57727112241189)) (node (lf 105015911309471) (lf 102262634922036) (lf 105015911309471) (lf 105015911309471)) (node (lf 1040479) (lf 8560036922513145774088) (lf 1040479) (lf 1040479))) (node (node (lf 112159649513604) (lf 3522869) (lf 1062977062656868400) (lf 112159649513604)) (node (lf 26941189316623) (lf 116558433779736) (lf 26941189316623) (lf 26941189316623)) (node (lf 99135164195684672269221896) (lf 116561923440716) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 62129453998121) (lf 8707610877302113878028) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 12013707411) (lf 3309929) (lf 12013707411) (lf 12013707411)) (node (lf 102816619585683) (lf 6420223629252828135454) (lf 102816619585683) (lf 102816619585683)) (node (lf 100949364644900102929465358) (lf 950349691261059092) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 140203773485263) (lf 8707709957593427836942) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 87421577519247) (lf 13086654508) (lf 87421577519247) (lf 87421577519247)) (node (lf 103916399648923) (lf 105564391079976) (lf 103916399648923) (lf 103916399648923)) (node (lf 9003002017000365523092) (lf 116011630624816) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 8121147447) (lf 8781397866791225835556) (lf 8121147447) (lf 8121147447))))) (node (node (node (node (lf 1597573) (lf 2056379) (lf 1098968476816900132) (lf 1597573)) (node (lf 1297071878934036496) (lf 102265520603188) (lf 1297071878934036496) (lf 1297071878934036496)) (node (lf 33539064504349) (lf 131948911951916) (lf 33539064504349) (lf 33539064504349)) (node (lf 1630359) (lf 1071972722542493758) (lf 1630359) (lf 1630359))) (node (node (lf 110512261111941) (lf 3440925) (lf 6936777505910978658346) (lf 110512261111941)) (node (lf 32438747504683) (lf 100065222246416) (lf 32438747504683) (lf 32438747504683)) (node (lf 4362575921) (lf 105565330604086) (lf 4362575921) (lf 4362575921)) (node (lf 1925315) (lf 7674692286165279014920) (lf 1925315) (lf 1925315))) (node (node (lf 96217938911367) (lf 3227973) (lf 8560226102284798001212) (lf 96217938911367)) (node (lf 105015105904783) (lf 102258474057756) (lf 105015105904783) (lf 105015105904783)) (node (lf 1663051) (lf 950352988990685192) (lf 1663051) (lf 1663051)) (node (lf 16040960235) (lf 8707664920497642422284) (lf 16040960235) (lf 16040960235))) (node (node (lf 3691192343) (lf 3424633) (lf 3691192343) (lf 3691192343)) (node (lf 11363716799950764785700) (lf 6863008537417445982238) (lf 11363716799950764785700) (lf 11363716799950764785700)) (node (lf 44535523123217) (lf 116009482977316) (lf 44535523123217) (lf 44535523123217)) (node (lf 7584211025) (lf 765693303735009300) (lf 7584211025) (lf 7584211025)))) (node (node (node (lf 2483134469) (lf 137454792966332) (lf 9002866882067200196644) (lf 2483134469)) (node (lf 88255274414891845003001860) (lf 109964249989192) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 35738356211743) (lf 983084) (lf 35738356211743) (lf 35738356211743)) (node (lf 679963) (lf 7674485120582419595272) (lf 679963) (lf 679963))) (node (node (lf 10403029131) (lf 3326245) (lf 9002947950159027896362) (lf 10403029131)) (node (lf 33538393350187) (lf 116557896908816) (lf 33538393350187) (lf 33538393350187)) (node (lf 117111478853765) (lf 131953878499386) (lf 117111478853765) (lf 117111478853765)) (node (lf 15906709733) (lf 6051198665889813790732) (lf 15906709733) (lf 15906709733))) (node (node (lf 44531361898505) (lf 3244369) (lf 8781713156148537688168) (lf 44531361898505)) (node (lf 35737416622121) (lf 12214255644) (lf 35737416622121) (lf 35737416622121)) (node (lf 100344827939109294114947084) (lf 1004393985764278284) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 13429734148748914294828) (lf 8707908114877520871436) (lf 13429734148748914294828) (lf 13429734148748914294828))) (node (node (lf 5972893705) (lf 13087408144) (lf 5972893705) (lf 5972893705)) (node (lf 12282290327) (lf 10604183582) (lf 12282290327) (lf 12282290327)) (node (lf 132505178579089) (lf 950352991003951142) (lf 132505178579089) (lf 132505178579089)) (node (lf 132507057856721) (lf 7010564470111323176980) (lf 132507057856721) (lf 132507057856721)))) (node (node (node (lf 1105927) (lf 8523817073) (lf 801731996492890150) (lf 1105927)) (node (lf 127005338443943) (lf 139651063988344) (lf 127005338443943) (lf 127005338443943)) (node (lf 96114251527134608588390430) (lf 9371810776238875213870) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 2056395) (lf 7010501413119470108680) (lf 2056395) (lf 2056395))) (node (node (lf 42333143932933) (lf 3178801) (lf 1071960072789655600) (lf 42333143932933)) (node (lf 59927477723173) (lf 10200907800) (lf 59927477723173) (lf 59927477723173)) (node (lf 15503777927) (lf 1080969471739166784) (lf 15503777927) (lf 15503777927)) (node (lf 15638257863) (lf 7010501415318493364236) (lf 15638257863) (lf 15638257863))) (node (node (lf 114908697059465) (lf 3490139) (lf 114908697059465) (lf 114908697059465)) (node (lf 91882494649641645491191824) (lf 927853678659469340) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 8707854109071898132676) (lf 1062972117002059788) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 110620845065368920025317422) (lf 6567806580245934718990) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 12550660251) (lf 10603749406) (lf 12550660251) (lf 12550660251)) (node (lf 34638576115755) (lf 6863008542915004121128) (lf 34638576115755) (lf 34638576115755)) (node (lf 102762974726248130400632900) (lf 950367284923760682) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 66528306159669) (lf 8707908119275567382548) (lf 66528306159669) (lf 66528306159669)))) (node (node (node (lf 40134926016521) (lf 3211529) (lf 8560136018197622521894) (lf 40134926016521)) (node (lf 26940786647049) (lf 86871082516496) (lf 26940786647049) (lf 26940786647049)) (node (lf 140200551866527) (lf 12885426228) (lf 140200551866527) (lf 140200551866527)) (node (lf 1826975) (lf 7674611221371986198536) (lf 1826975) (lf 1826975))) (node (node (lf 43432789811215) (lf 3506487) (lf 1099009158747635760) (lf 43432789811215)) (node (lf 61026184060943) (lf 10201530392) (lf 61026184060943) (lf 61026184060943)) (node (lf 128106595147913) (lf 116562057658446) (lf 128106595147913) (lf 128106595147913)) (node (lf 132506789404873) (lf 7010528436916257636364) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 1220629) (lf 3244397) (lf 1220629) (lf 1220629)) (node (lf 837769598262853778) (lf 7084306415907579953182) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 114912858300559) (lf 950352989795991572) (lf 114912858300559) (lf 114912858300559)) (node (lf 140203773452463) (lf 6272631656766815633428) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 999903581552459926) (lf 112161125400620) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 105015911276715) (lf 9371846801737359360040) (lf 105015911276715) (lf 105015911276715)) (node (lf 729111) (lf 129757338239024) (lf 729111) (lf 729111)) (node (lf 16577880247) (lf 6936741473815424745508) (lf 16577880247) (lf 16577880247)))))) (node (node (node (node (node (lf 90117) (lf 8121147497) (lf 8707628904894762926116) (lf 90117)) (node (lf 2080612369) (lf 1597484) (lf 2080612369) (lf 2080612369)) (node (lf 7010609527555859234970) (lf 131952670539816) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1827033) (lf 936852082156765244) (lf 1827033) (lf 1827033))) (node (node (lf 79791760605869320014209030) (lf 3195149) (lf 8707908129171172032550) (lf 79791760605869320014209030)) (node (lf 92919941079177) (lf 92368640737296) (lf 92919941079177) (lf 92919941079177)) (node (lf 7084410014100092207262) (lf 954875276826345524) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 106994141370981130044981282) (lf 855758700152225800) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 87420906365067) (lf 3473723) (lf 8560145031993947045938) (lf 87420906365067)) (node (lf 61027123585067) (lf 918821190502694940) (lf 61027123585067) (lf 61027123585067)) (node (lf 128106595131529) (lf 14228062292) (lf 128106595131529) (lf 128106595131529)) (node (lf 128108474212521) (lf 801717702841729036) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 46732801187861) (lf 3244399) (lf 46732801187861) (lf 46732801187861)) (node (lf 33538661834789) (lf 86864908615710) (lf 33538661834789) (lf 33538661834789)) (node (lf 131405532684431) (lf 855765299436699668) (lf 131405532684431) (lf 131405532684431)) (node (lf 9372026984762365821102) (lf 7231862348601457147924) (lf 9372026984762365821102) (lf 9372026984762365821102)))) (node (node (node (lf 1204363) (lf 16846250171) (lf 8707664933691781955620) (lf 1204363)) (node (lf 1351843) (lf 13087211572) (lf 1351843) (lf 1351843)) (node (lf 33538661785629) (lf 12482723884) (lf 33538661785629) (lf 33538661785629)) (node (lf 8120901717) (lf 6051162634893771505672) (lf 8120901717) (lf 8120901717))) (node (node (lf 6198790635083801870468) (lf 3408159) (lf 7010609518202224869418) (lf 6198790635083801870468)) (node (lf 90068884532267570048622626) (lf 864770301345923088) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 565315) (lf 116560447045686) (lf 565315) (lf 565315)) (node (lf 8929278100447367282850) (lf 8707718961494147710984) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 7600842263877932630150) (lf 3408201) (lf 8781713131959281877052) (lf 7600842263877932630150)) (node (lf 131403384938639) (lf 819750793317302300) (lf 131403384938639) (lf 131403384938639)) (node (lf 13758980235) (lf 950373879711924232) (lf 13758980235) (lf 13758980235)) (node (lf 16040943819) (lf 8707709956493916209164) (lf 16040943819) (lf 16040943819))) (node (node (lf 10671562903) (lf 3416479) (lf 10671562903) (lf 10671562903)) (node (lf 65425170161703) (lf 102265185058846) (lf 65425170161703) (lf 65425170161703)) (node (lf 62127843385361) (lf 950362886474530852) (lf 62127843385361) (lf 62127843385361)) (node (lf 62129722695729) (lf 8707628896098669903892) (lf 62129722695729) (lf 62129722695729)))) (node (node (node (lf 9463472261) (lf 8523800687) (lf 9003056033251550101540) (lf 9463472261)) (node (lf 125355399856260) (lf 14228676692) (lf 125355399856260) (lf 125355399856260)) (node (lf 34638576148511) (lf 6863008546213539004462) (lf 34638576148511) (lf 34638576148511)) (node (lf 1827037) (lf 6936642379230459625480) (lf 1827037) (lf 1827037))) (node (node (lf 13624270987) (lf 3309863) (lf 855781789896425520) (lf 13624270987)) (node (lf 59926403964965) (lf 9372026932528314974224) (lf 59926403964965) (lf 59926403964965)) (node (lf 7822338331541218279556) (lf 7822320312737077985344) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15906676933) (lf 6936642381429482881036) (lf 15906676933) (lf 15906676933))) (node (node (lf 26939175837705) (lf 3473749) (lf 26939175837705) (lf 26939175837705)) (node (lf 35737416605737) (lf 1144016568389681180) (lf 35737416605737) (lf 35737416605737)) (node (lf 130305886871749) (lf 122604942131212) (lf 130305886871749) (lf 130305886871749)) (node (lf 132507057823949) (lf 6567707501054132387854) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 14563877013) (lf 10939105308) (lf 14563877013) (lf 14563877013)) (node (lf 12953510057) (lf 6715398561528040243240) (lf 12953510057) (lf 12953510057)) (node (lf 1080978823360086160) (lf 1004406082137194534) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 132506990739664) (lf 9002857866071852417044) (lf 132506990739664) (lf 132506990739664)))) (node (node (node (lf 10134560903) (lf 211114286514240) (lf 1062940778772693030) (lf 10134560903)) (node (lf 8486322024707362447522) (lf 756683904920027152) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 106115691372719) (lf 11677925422) (lf 106115691372719) (lf 106115691372719)) (node (lf 6241820749) (lf 8781388844198808289288) (lf 6241820749) (lf 6241820749))) (node (node (lf 81000834017453136398098436) (lf 3162419) (lf 1098982770468175920) (lf 81000834017453136398098436)) (node (lf 90673421238059478307602444) (lf 100065759117336) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 57729259986953) (lf 8855365006862502707272) (lf 57729259986953) (lf 57729259986953)) (node (lf 16577781927) (lf 9002749775282748817420) (lf 16577781927) (lf 16577781927))) (node (node (lf 114358941237384) (lf 3195235) (lf 114358941237384) (lf 114358941237384)) (node (lf 30240126951443) (lf 1080977167783411740) (lf 30240126951443) (lf 30240126951443)) (node (lf 8707854109071898083468) (lf 1004396184921784334) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 132507192090799) (lf 1044913185855242254) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 4093878293) (lf 107213658423336) (lf 4093878293) (lf 4093878293)) (node (lf 94905178124558541550665754) (lf 9371765736944066543656) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 121510330671253) (lf 1071979318270083114) (lf 121510330671253) (lf 121510330671253)) (node (lf 13724904574675183108148) (lf 747687701318516772) (lf 13724904574675183108148) (lf 13724904574675183108148))))) (node (node (node (node (lf 155659) (lf 2056315) (lf 846766893926055972) (lf 155659)) (node (lf 4362330129) (lf 107214061076526) (lf 4362330129) (lf 4362330129)) (node (lf 9224218816401005428890) (lf 95661001654316) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1728711) (lf 1062965523153518652) (lf 1728711) (lf 1728711))) (node (node (lf 92919001325703) (lf 3178773) (lf 855777391849898026) (lf 92919001325703)) (node (lf 128104447402121) (lf 918813493921415184) (lf 128104447402121) (lf 128104447402121)) (node (lf 9371810785588483047582) (lf 16107044916) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 1876163) (lf 1071931485487235080) (lf 1876163) (lf 1876163))) (node (node (lf 96216999387271) (lf 3244349) (lf 7231979464182001549372) (lf 96216999387271)) (node (lf 61027123585039) (lf 1080950779503951900) (lf 61027123585039) (lf 61027123585039)) (node (lf 128107668906121) (lf 17046683768) (lf 128107668906121) (lf 128107668906121)) (node (lf 1049465172316979368) (lf 936825693676109836) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 117108257235077) (lf 3482023) (lf 117108257235077) (lf 117108257235077)) (node (lf 64324987412517) (lf 6862972508620426952734) (lf 64324987412517) (lf 64324987412517)) (node (lf 8781650092566125265038) (lf 1062972117538930708) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 62129856946281) (lf 8781388850795878055956) (lf 62129856946281) (lf 62129856946281)))) (node (node (node (lf 1597587) (lf 16443613405) (lf 7674692301558441803812) (lf 1597587)) (node (lf 1351717) (lf 12483584058) (lf 1351717) (lf 1351717)) (node (lf 12886450362) (lf 13422362668) (lf 12886450362) (lf 12886450362)) (node (lf 14564368585) (lf 6936606350433440595976) (lf 14564368585) (lf 14564368585))) (node (node (lf 7379454317793767399558) (lf 3522847) (lf 8707709972986590625834) (lf 7379454317793767399558)) (node (lf 129204361715851) (lf 8855337954478412857360) (lf 129204361715851) (lf 129204361715851)) (node (lf 1613893) (lf 1080963974181027894) (lf 1613893) (lf 1613893)) (node (lf 7047258181) (lf 8707800026287440527368) (lf 7047258181) (lf 7047258181))) (node (node (lf 1187857) (lf 3490125) (lf 8707908142365311565886) (lf 1187857)) (node (lf 1071952929991475342) (lf 927837185984806940) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 1679437) (lf 1062965519663857672) (lf 1679437) (lf 1679437)) (node (lf 9224444023324234301610) (lf 8560145011103226118156) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 12282159251) (lf 3441023) (lf 12282159251) (lf 12282159251)) (node (lf 11437512784544503480342) (lf 9371810767442782191646) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 132505178595533) (lf 1044951123033391140) (lf 132505178595533) (lf 132505178595533)) (node (lf 7584161873) (lf 855765297221992468) (lf 7584161873) (lf 7584161873)))) (node (node (node (lf 10000375941) (lf 140204578824383) (lf 6567806593440074252326) (lf 10000375941)) (node (lf 56628540203047) (lf 983075) (lf 56628540203047) (lf 56628540203047)) (node (lf 69823216705567) (lf 7084387489496965791790) (lf 69823216705567) (lf 69823216705567)) (node (lf 1810587) (lf 8707529810309797806088) (lf 1810587) (lf 1810587))) (node (node (lf 15944059559947) (lf 3244331) (lf 1062947375842476080) (lf 15944059559947)) (node (lf 33538393350181) (lf 10200776728) (lf 33538393350181) (lf 33538393350181)) (node (lf 1630279) (lf 8855355995265201438784) (lf 1630279) (lf 1630279)) (node (lf 15369543845) (lf 8707529812508821061644) (lf 15369543845) (lf 15369543845))) (node (node (lf 44533509398541) (lf 3408215) (lf 44533509398541) (lf 44533509398541)) (node (lf 62126769446957) (lf 954868679756480540) (lf 62126769446957) (lf 62126769446957)) (node (lf 114912724033677) (lf 950363984375562252) (lf 114912724033677) (lf 114912724033677)) (node (lf 1957999) (lf 6272631653468280750094) (lf 1957999) (lf 1957999))) (node (node (lf 2080612379) (lf 1597468) (lf 2080612379) (lf 2080612379)) (node (lf 12886393000) (lf 837761893560385576) (lf 12886393000) (lf 12886393000)) (node (lf 679955) (lf 116009885630506) (lf 679955) (lf 679955)) (node (lf 16577896691) (lf 8781505944386189901844) (lf 16577896691) (lf 16577896691)))) (node (node (node (lf 13355835527) (lf 3219847) (lf 7010564480006927826982) (lf 13355835527)) (node (lf 1384489) (lf 918813493921284112) (lf 1384489) (lf 1384489)) (node (lf 140200686117039) (lf 12214255668) (lf 140200686117039) (lf 140200686117039)) (node (lf 1810645) (lf 6936723444023752441864) (lf 1810645) (lf 1810645))) (node (node (lf 918813498284261508) (lf 3391797) (lf 1062963868517138480) (lf 918813498284261508)) (node (lf 26941189349391) (lf 105563317338136) (lf 26941189349391) (lf 26941189349391)) (node (lf 57729259970569) (lf 139651399532616) (lf 57729259970569) (lf 57729259970569)) (node (lf 66527500755017) (lf 7010510422517748121612) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 82814444134824463330082835) (lf 3211625) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 92487031319406406334308386) (lf 983068) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 61028197523471) (lf 950363984509779982) (lf 61028197523471) (lf 61028197523471)) (node (lf 140203907735759) (lf 7231970431693979353102) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 1302559) (lf 13087604776) (lf 1302559) (lf 1302559)) (node (lf 105016045559963) (lf 7527136365566029725736) (lf 105016045559963) (lf 105016045559963)) (node (lf 8117540287063797563540) (lf 122608163455024) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 134706416615636) (lf 7231871364596804927524) (lf 134706416615636) (lf 134706416615636))))) (node (node (node (node (lf 1138821) (lf 2089211) (lf 1044925280483147812) (lf 1138821)) (node (lf 4362280977) (lf 1080959579020197934) (lf 4362280977) (lf 4362280977)) (node (lf 35738222026797) (lf 105557411659820) (lf 35738222026797) (lf 35738222026797)) (node (lf 2023647) (lf 1098994320172548156) (lf 2023647) (lf 2023647))) (node (node (lf 92918464454789) (lf 3522841) (lf 1062942977795948586) (lf 92918464454789)) (node (lf 15637749897) (lf 95667175669776) (lf 15637749897) (lf 15637749897)) (node (lf 4362592305) (lf 102266795671606) (lf 4362592305) (lf 4362592305)) (node (lf 1892547) (lf 8707664918298619166728) (lf 1892547) (lf 1892547))) (node (node (lf 113811198713999) (lf 3547567) (lf 8560172059089269456956) (lf 113811198713999)) (node (lf 105015105904807) (lf 11274616860) (lf 105015105904807) (lf 105015105904807)) (node (lf 8560262138234951729288) (lf 950349690455752712) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 7449976939) (lf 1098955282677366796) (lf 7449976939) (lf 7449976939))) (node (node (lf 116558232961156) (lf 3252619) (lf 116558232961156) (lf 116558232961156)) (node (lf 64325524299797) (lf 819741997224329246) (lf 64325524299797) (lf 64325524299797)) (node (lf 62127843434573) (lf 950352990869733412) (lf 62127843434573) (lf 62127843434573)) (node (lf 7584211049) (lf 6936723450620822208532) (lf 7584211049) (lf 7584211049)))) (node (node (node (lf 2483101701) (lf 137455329968348) (lf 9002857874867945439268) (lf 2483101701)) (node (lf 88253503491431971867082756) (lf 12885450816) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 35738356244511) (lf 14227767340) (lf 35738356244511) (lf 35738356244511)) (node (lf 1007709) (lf 8707493781512778776584) (lf 1007709) (lf 1007709))) (node (node (lf 2885787659) (lf 3195173) (lf 8707718980185845383210) (lf 2885787659)) (node (lf 1053944578863022218) (lf 113259361976336) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 97926681115943859833552900) (lf 109963645616186) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7852564549) (lf 639588116121894924) (lf 7852564549) (lf 7852564549))) (node (node (lf 44531361898509) (lf 3457359) (lf 8707908152260916215888) (lf 44531361898509)) (node (lf 35737416622125) (lf 426012) (lf 35737416622125) (lf 35737416622125)) (node (lf 59928551661581) (lf 950349690724188172) (lf 59928551661581) (lf 59928551661581)) (node (lf 13429734148749317144652) (lf 8707745985290935238668) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 1253401) (lf 107212047810576) (lf 1253401) (lf 1253401)) (node (lf 16577388723) (lf 113260301500446) (lf 16577388723) (lf 16577388723)) (node (lf 132505178595473) (lf 1071979317867429924) (lf 132505178595473) (lf 132505178595473)) (node (lf 132507192107241) (lf 1062930883168043028) (lf 132507192107241) (lf 132507192107241)))) (node (node (node (lf 13221666949) (lf 1148555359906676926) (lf 8560054953404329705510) (lf 13221666949)) (node (lf 88859811120682653817520134) (lf 17046986878) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 69823216607263) (lf 105564793733166) (lf 69823216607263) (lf 69823216607263)) (node (lf 1728715) (lf 738665108900970504) (lf 1728715) (lf 1728715))) (node (node (lf 24740957921293) (lf 3506477) (lf 936852081955274800) (lf 24740957921293)) (node (lf 59927477755949) (lf 6715371531134182948888) (lf 59927477755949) (lf 59927477755949)) (node (lf 13490512007) (lf 131954281152576) (lf 13490512007) (lf 13490512007)) (node (lf 7449927719) (lf 738667307924226060) (lf 7449927719) (lf 7449927719))) (node (node (lf 5436219409) (lf 3359067) (lf 5436219409) (lf 5436219409)) (node (lf 91880723694654925561987088) (lf 13422362652) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 130306960629957) (lf 1044951121422778380) (lf 130306960629957) (lf 130306960629957)) (node (lf 69826438291503) (lf 6936723447322287325198) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 3959676955) (lf 89620801224734) (lf 3959676955) (lf 3959676955)) (node (lf 1531963) (lf 1080956277062271016) (lf 1531963) (lf 1531963)) (node (lf 1728659) (lf 950362886877184042) (lf 1728659) (lf 1728659)) (node (lf 16846315699) (lf 9002893894868871446548) (lf 16846315699) (lf 16846315699)))) (node (node (node (lf 1122313) (lf 3350935) (lf 7010609516003201613862) (lf 1122313)) (node (lf 26940786663433) (lf 1143993478645252112) (lf 26940786663433) (lf 26940786663433)) (node (lf 140200551866551) (lf 1144016568389681204) (lf 140200551866551) (lf 140200551866551)) (node (lf 778271) (lf 765686706665242632) (lf 778271) (lf 778271))) (node (node (lf 112159850864772) (lf 3359031) (lf 1071984262045827120) (lf 112159850864772)) (node (lf 61026184060967) (lf 954846691940007960) (lf 61026184060967) (lf 61026184060967)) (node (lf 99135754527527676485861384) (lf 131955086458956) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 66527500509225) (lf 765688905688498188) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 12013723795) (lf 3342697) (lf 12013723795) (lf 12013723795)) (node (lf 133603213631667) (lf 756691602306826270) (lf 133603213631667) (lf 133603213631667)) (node (lf 100949364644900102929432590) (lf 1004392886789505044) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 140203773485231) (lf 8781496933888400261134) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 105014032031887) (lf 100066497314860) (lf 105014032031887) (lf 105014032031887)) (node (lf 138001394393267) (lf 864783495485456424) (lf 138001394393267) (lf 138001394393267)) (node (lf 778329) (lf 122608700391472) (lf 778329) (lf 778329)) (node (lf 8523800631) (lf 9002758795676143108132) (lf 8523800631) (lf 8523800631))))) (node (node (node (node (lf 1138823) (lf 17114816755) (lf 6936777502612443775012) (lf 1138823)) (node (lf 303139) (lf 107214866432052) (lf 303139) (lf 303139)) (node (lf 33539064438813) (lf 8053489708) (lf 33539064438813) (lf 33539064438813)) (node (lf 2023575) (lf 1071979319612260414) (lf 2023575) (lf 2023575))) (node (node (lf 92919001391241) (lf 3473693) (lf 7010564482205951082538) (lf 92919001391241)) (node (lf 58827026571307) (lf 7527109330774125920272) (lf 58827026571307) (lf 58827026571307)) (node (lf 532541) (lf 864791192066850870) (lf 532541) (lf 532541)) (node (lf 1925283) (lf 8560136001704948105224) (lf 1925283) (lf 1925283))) (node (node (lf 113810124955783) (lf 3260741) (lf 8707800054874742849596) (lf 113810124955783)) (node (lf 131404458746027) (lf 105557411594268) (lf 131404458746027) (lf 131404458746027)) (node (lf 5302231115) (lf 116007603929096) (lf 5302231115) (lf 5302231115)) (node (lf 16846266603) (lf 9002812825677532119052) (lf 16846266603) (lf 16846266603))) (node (node (lf 3691175955) (lf 3449251) (lf 3691175955) (lf 3691175955)) (node (lf 11363716799950764785684) (lf 100066161770526) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 62127843434513) (lf 90166329212964) (lf 62127843434513) (lf 62127843434513)) (node (lf 7584210993) (lf 6567806583544469602324) (lf 7584210993) (lf 7584210993)))) (node (node (node (lf 4630618117) (lf 1126034063100707004) (lf 8707800041680603316260) (lf 4630618117)) (node (lf 125905424130181) (lf 13691805772) (lf 125905424130181) (lf 125905424130181)) (node (lf 35738356146207) (lf 17046683692) (lf 35738356146207) (lf 35738356146207)) (node (lf 1007691) (lf 8559928836122088685576) (lf 1007691) (lf 1007691))) (node (node (lf 11476770955) (lf 3162407) (lf 8707908131370195288106) (lf 11476770955)) (node (lf 26941055131661) (lf 131951059927056) (lf 26941055131661) (lf 26941055131661)) (node (lf 125908377247941) (lf 12483231802) (lf 125908377247941) (lf 125908377247941)) (node (lf 16443580645) (lf 6124985642184786214924) (lf 16443580645) (lf 16443580645))) (node (node (lf 3288473615) (lf 3293521) (lf 3288473615) (lf 3288473615)) (node (lf 26941189333009) (lf 100063611633692) (lf 26941189333009) (lf 26941189333009)) (node (lf 100344827939107644646129676) (lf 765688908037308428) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 16175177963) (lf 9003056020057410568204) (lf 16175177963) (lf 16175177963))) (node (node (lf 10330573011789929414664) (lf 756694357796782104) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 16577388711) (lf 139648580960286) (lf 16577388711) (lf 16577388711)) (node (lf 132505178546321) (lf 1004396186532397094) (lf 132505178546321) (lf 132505178546321)) (node (lf 132507124990184) (lf 7674647256766074994708) (lf 132507124990184) (lf 132507124990184)))) (node (node (node (lf 1006706695) (lf 8523817025) (lf 846767993437683750) (lf 1006706695)) (node (lf 127005875314855) (lf 684626310076760080) (lf 127005875314855) (lf 127005875314855)) (node (lf 106115691405495) (lf 112161863598126) (lf 106115691405495) (lf 106115691405495)) (node (lf 1663131) (lf 7231862342004387381256) (lf 1663131) (lf 1663131))) (node (node (lf 42334217805837) (lf 3211569) (lf 1098981670956531760) (lf 42334217805837)) (node (lf 59926403915789) (lf 95667712540696) (lf 59926403915789) (lf 59926403915789)) (node (lf 8486430125394151096454) (lf 7600977402648716738632) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15638257831) (lf 7674584201973245181964) (lf 15638257831) (lf 15638257831))) (node (node (lf 114908697043081) (lf 3539291) (lf 114908697043081) (lf 114908697043081)) (node (lf 91882494649641645491159056) (lf 13690830876) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 8117504253868195217548) (lf 1071979316256817164) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 110621361578709332567638062) (lf 6936741461720796839950) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 12550627475) (lf 13087522846) (lf 12550627475) (lf 12550627475)) (node (lf 67624193450035) (lf 7379517376979811090472) (lf 67624193450035) (lf 67624193450035)) (node (lf 102762089264516544363790356) (lf 950373881993625642) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 64329148440629) (lf 8781695095570539806740) (lf 64329148440629) (lf 64329148440629)))) (node (node (node (lf 40134926082057) (lf 3227913) (lf 8707709970787567370278) (lf 40134926082057)) (node (lf 57727649128485) (lf 9371657637358869921808) (lf 57727649128485) (lf 57727649128485)) (node (lf 105015642808479) (lf 1080969471201902644) (lf 105015642808479) (lf 105015642808479)) (node (lf 843877) (lf 8707628889501600137224) (lf 843877) (lf 843877))) (node (node (lf 43433863553039) (lf 3522871) (lf 8707709977384637136946) (lf 43433863553039)) (node (lf 34637770743847) (lf 139648178307096) (lf 34637770743847) (lf 34637770743847)) (node (lf 119311039013061) (lf 131955220676686) (lf 119311039013061) (lf 119311039013061)) (node (lf 132506789404841) (lf 7231889365801174908940) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 29139004465171) (lf 3309933) (lf 29139004465171) (lf 29139004465171)) (node (lf 1089973376620322978) (lf 7379454321087469649950) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 131405666967751) (lf 116008409235476) (lf 131405666967751) (lf 131405666967751)) (node (lf 140203773255855) (lf 738671705970737172) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 999903581552459918) (lf 112155286855724) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 105015911211163) (lf 7822338313941447966760) (lf 105015911211163) (lf 105015911211163)) (node (lf 679959) (lf 130856849883184) (lf 679959) (lf 679959)) (node (lf 17114783975) (lf 7010528450110397169700) (lf 17114783975) (lf 17114783975)))))) (node (node (node (node (node (lf 155653) (lf 8121131113) (lf 8781415881189735350308) (lf 155653)) (node (lf 4362330141) (lf 10939727916) (lf 4362330141) (lf 4362330141)) (node (lf 9224227824150620029098) (lf 11275272232) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1777863) (lf 1044951124644003900) (lf 1777863) (lf 1777863))) (node (node (lf 79791760605869320014209028) (lf 3293455) (lf 8781713119864653971494) (lf 79791760605869320014209028)) (node (lf 128104447402149) (lf 8855193839290336739344) (lf 128104447402149) (lf 128104447402149)) (node (lf 9371810785588751548590) (lf 13690830900) (lf 9371810785588751548590) (lf 9371810785588751548590)) (node (lf 1892581) (lf 936823494652854280) (lf 1892581) (lf 1892581))) (node (node (lf 96216999387275) (lf 3506491) (lf 8707718984583891894322) (lf 96216999387275)) (node (lf 61026049810447) (lf 927828389891653660) (lf 61026049810447) (lf 61026049810447)) (node (lf 128107668971721) (lf 139652204838996) (lf 128107668971721) (lf 128107668971721)) (node (lf 132506789159081) (lf 846753699786522636) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 83418980732527781374738436) (lf 3260783) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 33538661834773) (lf 10603560990) (lf 33538661834773) (lf 33538661834773)) (node (lf 8781650092566125297862) (lf 950367283447365652) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 9372026984762097385646) (lf 7674584206371291693076) (lf 9372026984762097385646) (lf 9372026984762097385646)))) (node (node (node (lf 1335435) (lf 16846332141) (lf 9002812838871671652388) (lf 1335435)) (node (lf 1368227) (lf 12215148598) (lf 1368227) (lf 1368227)) (node (lf 95507501207548606221221916) (lf 12885426220) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 5973385241) (lf 6124949611188743929864) (lf 5973385241) (lf 5973385241))) (node (node (lf 7379382255801213173892) (lf 3440927) (lf 7231970447087142141994) (lf 7379382255801213173892)) (node (lf 90068884478223274941366282) (lf 7527172381168909221904) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1614019) (lf 131953610063926) (lf 1614019) (lf 1614019)) (node (lf 1876069) (lf 8781505937789120135176) (lf 1876069) (lf 1876069))) (node (node (lf 7600842271574581174410) (lf 3375437) (lf 9003074060844199149628) (lf 7600842271574581174410)) (node (lf 131404458745999) (lf 837765192095219740) (lf 131404458745999) (lf 131404458745999)) (node (lf 15772278987) (lf 1004417075240370184) (lf 15772278987) (lf 15772278987)) (node (lf 16040943787) (lf 8781496932788888633356) (lf 16040943787) (lf 16040943787))) (node (node (lf 10268893319) (lf 3359103) (lf 10268893319) (lf 10268893319)) (node (lf 11437260579116744491030) (lf 9371783745845017919518) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 101553901283135817486237712) (lf 1004406082002976804) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 7584194641) (lf 9002776801278559600660) (lf 7584194641) (lf 7584194641)))) (node (node (node (lf 10000343173) (lf 8523735103) (lf 8781713118765142343716) (lf 10000343173)) (node (lf 1368103) (lf 116561319755860) (lf 1368103) (lf 1368103)) (node (lf 69823216705591) (lf 100067235512366) (lf 69823216705591) (lf 69823216705591)) (node (lf 1810643) (lf 7231790284410349322248) (lf 1810643) (lf 1810643))) (node (node (lf 11476885643) (lf 3326247) (lf 882803388063301680) (lf 11476885643)) (node (lf 33538124898317) (lf 864774695634042904) (lf 33538124898317) (lf 33538124898317)) (node (lf 8412634141899923931268) (lf 109964048269376) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15906676901) (lf 7010429357724455305228) (lf 15906676901) (lf 15906676901))) (node (node (lf 44531361882121) (lf 3490133) (lf 44531361882121) (lf 44531361882121)) (node (lf 26941055115281) (lf 900825483422728220) (lf 26941055115281) (lf 26941055115281)) (node (lf 112713566560397) (lf 950357387305697292) (lf 112713566560397) (lf 112713566560397)) (node (lf 16175177933) (lf 7010429358823966933006) (lf 16175177933) (lf 16175177933))) (node (node (lf 14563877001) (lf 13086588956) (lf 14563877001) (lf 14563877001)) (node (lf 12953510041) (lf 6862972514117985091624) (lf 12953510041) (lf 12953510041)) (node (lf 1080978823225868432) (lf 1004407181648838694) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 1990771) (lf 7674701299961603538964) (lf 1990771) (lf 1990771)))) (node (node (node (lf 11208302727) (lf 3162371) (lf 1071947978161651750) (lf 11208302727)) (node (lf 8486285992611741450374) (lf 783705503086903312) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 106115691372703) (lf 139649654702126) (lf 106115691372703) (lf 106115691372703)) (node (lf 6241820701) (lf 9002749773083725561864) (lf 6241820701) (lf 6241820701))) (node (node (lf 112709673787531) (lf 3195187) (lf 936856480001851440) (lf 112709673787531)) (node (lf 1433647) (lf 7822257240352062128152) (lf 1433647) (lf 1433647)) (node (lf 57729796874309) (lf 116561655005256) (lf 57729796874309) (lf 57729796874309)) (node (lf 15503777959) (lf 6272640659568023879692) (lf 15503777959) (lf 15503777959))) (node (node (lf 114358941221000) (lf 3309923) (lf 114358941221000) (lf 114358941221000)) (node (lf 63225610018867) (lf 14227767324) (lf 63225610018867) (lf 63225610018867)) (node (lf 1695823) (lf 122605076348942) (lf 1695823) (lf 1695823)) (node (lf 140203907735783) (lf 1098956382188994574) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 4093878285) (lf 819747502097350696) (lf 4093878285) (lf 4093878285)) (node (lf 94905178124558541550600218) (lf 102265856147496) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 134705007206549) (lf 1098994318964588586) (lf 134705007206549) (lf 134705007206549)) (node (lf 13724918087123332661300) (lf 6567788577942053109796) (lf 13724918087123332661300) (lf 13724918087123332661300))))) (node (node (node (node (lf 548875) (lf 8523833403) (lf 855774093315014692) (lf 548875)) (node (lf 1946361873) (lf 954858789453594670) (lf 1946361873) (lf 1946361873)) (node (lf 9224227823600260169882) (lf 918829986595848236) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 2023635) (lf 1062952873400983612) (lf 2023635) (lf 2023635))) (node (node (lf 110511187370119) (lf 3375385) (lf 882798990016774186) (lf 110511187370119)) (node (lf 11342749833) (lf 9664036880) (lf 11342749833) (lf 11342749833)) (node (lf 9371806279240076607646) (lf 983092) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 1876131) (lf 6936777487219280986120) (lf 1876131) (lf 1876131))) (node (node (lf 113809185431687) (lf 3162431) (lf 8707718990081450033212) (lf 113809185431687)) (node (lf 91277957943850287122169870) (lf 783718697226534940) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 8560262142083443769540) (lf 950336496316022792) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1080992019110232232) (lf 1044912086343614476) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 83572884127876) (lf 3359091) (lf 83572884127876) (lf 83572884127876)) (node (lf 64324987412501) (lf 7084333437505344225310) (lf 64324987412501) (lf 64324987412501)) (node (lf 8781650092016033906830) (lf 1098994317488193556) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7584211053) (lf 9002749779680795328532) (lf 7584211053) (lf 7584211053)))) (node (node (node (lf 7158066364012550996100) (lf 16443613373) (lf 8560136017098110894116) (lf 7158066364012550996100)) (node (lf 29140078370853) (lf 13087752250) (lf 29140078370853) (lf 29140078370853)) (node (lf 1564735) (lf 13690830892) (lf 1564735) (lf 1564735)) (node (lf 14564368537) (lf 7010393326728413020168) (lf 14564368537) (lf 14564368537))) (node (node (lf 7379454317793767399556) (lf 3277089) (lf 8781496949281563050026) (lf 7379454317793767399556)) (node (lf 837765199679471754) (lf 7600977371862391160848) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 46734412161093) (lf 105565599039546) (lf 46734412161093) (lf 46734412161093)) (node (lf 7047258149) (lf 8781587002582412951560) (lf 7047258149) (lf 7047258149))) (node (node (lf 9346855575561) (lf 3359055) (lf 8781695118660283990078) (lf 9346855575561)) (node (lf 1071961176664260750) (lf 11677319196) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 59928820162629) (lf 666609716234977292) (lf 59928820162629) (lf 59928820162629)) (node (lf 1941613) (lf 8707718963693170966540) (lf 1941613) (lf 1941613))) (node (node (lf 10671546503) (lf 3473791) (lf 10671546503) (lf 10671546503)) (node (lf 12819292339) (lf 109961766567966) (lf 12819292339) (lf 12819292339)) (node (lf 114912858316945) (lf 1044957720103157796) (lf 114912858316945) (lf 114912858316945)) (node (lf 7584161841) (lf 882786895388868628) (lf 7584161841) (lf 7584161841)))) (node (node (node (lf 11074117765) (lf 140204310388927) (lf 6936741474914936373286) (lf 11074117765)) (node (lf 88858040197222780681601030) (lf 1335416) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 34638307647519) (lf 102266258800686) (lf 34638307647519) (lf 34638307647519)) (node (lf 1827019) (lf 9002677715489687502856) (lf 1827019) (lf 1827019))) (node (node (lf 42332338626571) (lf 3326251) (lf 1098976173398310960) (lf 42332338626571)) (node (lf 26941055082509) (lf 83570937004056) (lf 26941055082509) (lf 26941055082509)) (node (lf 5302198343) (lf 918839885153534016) (lf 5302198343) (lf 5302198343)) (node (lf 1892455) (lf 9002677717688710758412) (lf 1892455) (lf 1892455))) (node (node (lf 3288473609) (lf 3424599) (lf 3288473609) (lf 3288473609)) (node (lf 62125695672337) (lf 12885426204) (lf 62125695672337) (lf 62125695672337)) (node (lf 130306960662733) (lf 1004407179904008204) (lf 130306960662733) (lf 130306960662733)) (node (lf 62129856700463) (lf 738668407435853838) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 1946378259) (lf 131954482479132) (lf 1946378259) (lf 1946378259)) (node (lf 12886392984) (lf 900812289283096616) (lf 12886392984) (lf 12886392984)) (node (lf 1745107) (lf 93464864096298) (lf 1745107) (lf 1745107)) (node (lf 16443662515) (lf 9002866873271107174420) (lf 16443662515) (lf 16443662515)))) (node (node (node (lf 11208417415) (lf 3252619) (lf 8560090982201348735014) (lf 11208417415)) (node (lf 26940786663461) (lf 9663905808) (lf 26940786663461) (lf 26940786663461)) (node (lf 140200686117023) (lf 1144014369366392884) (lf 140200686117023) (lf 140200686117023)) (node (lf 1810637) (lf 7010510420318724866056) (lf 1810637) (lf 1810637))) (node (node (lf 918813498284261508) (lf 3424565) (lf 1071971067906097200) (lf 918813498284261508)) (node (lf 61026184060971) (lf 109961363914776) (lf 61026184060971) (lf 61026184060971)) (node (lf 57729796874249) (lf 113263388508236) (lf 57729796874249) (lf 57729796874249)) (node (lf 66528037642313) (lf 7674593209172499939340) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 10134659219) (lf 3228009) (lf 10134659219) (lf 10134659219)) (node (lf 92487031319405306755432466) (lf 17046683676) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 100949364644900102929465414) (lf 1004407180038225934) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 140203907735727) (lf 7674692289463813898254) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 4228112399) (lf 1080956280485314600) (lf 4228112399) (lf 4228112399)) (node (lf 138001528627387) (lf 7600923341861002149928) (lf 138001528627387) (lf 138001528627387)) (node (lf 9003002018649834406036) (lf 116011227922480) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 2023543) (lf 8560036937906308562980) (lf 2023543) (lf 2023543))))) (node (node (node (node (lf 1204357) (lf 2056435) (lf 1062939679261065252) (lf 1204357)) (node (lf 10625612833327407104016) (lf 100066497314868) (lf 10625612833327407104016) (lf 10625612833327407104016)) (node (lf 35738222026781) (lf 112155286732844) (lf 35738222026781) (lf 35738222026781)) (node (lf 1826967) (lf 1099000917242314812) (lf 1826967) (lf 1826967))) (node (node (lf 110510650499205) (lf 3375389) (lf 1071950177184907306) (lf 110510650499205)) (node (lf 1044928033423917192) (lf 783705508053106704) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 4362592305) (lf 837769594302578742) (lf 4362592305) (lf 4362592305)) (node (lf 1892515) (lf 7010609499510527197192) (lf 1892515) (lf 1892515))) (node (node (lf 96217938911371) (lf 3178821) (lf 8707746011679214305340) (lf 96217938911371)) (node (lf 96218744414351) (lf 1080956277062172700) (lf 96218744414351) (lf 96218744414351)) (node (lf 8560262142083443769480) (lf 1004392885984198664) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 7315742763) (lf 7010564465713276665868) (lf 7315742763) (lf 7315742763))) (node (node (lf 116558434312324) (lf 3375481) (lf 116558434312324) (lf 116558434312324)) (node (lf 64324987297813) (lf 10603626526) (lf 64324987297813) (lf 64324987297813)) (node (lf 44535523155985) (lf 1004396186398179364) (lf 44535523155985) (lf 44535523155985)) (node (lf 62129856913489) (lf 8707610881700160389140) (lf 62129856913489) (lf 62129856913489)))) (node (node (node (lf 4630585349) (lf 137455329968316) (lf 8560145024297365651492) (lf 4630585349)) (node (lf 88255274414894044227608610) (lf 13087801408) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 69823350956091) (lf 1080980466318344236) (lf 69823350956091) (lf 69823350956091)) (node (lf 680011) (lf 639585917098639368) (lf 680011) (lf 680011))) (node (node (lf 2885804043) (lf 3227941) (lf 9002866885365735079978) (lf 2885804043)) (node (lf 8633913991695749628042) (lf 8855364976076177129488) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 117111747322053) (lf 112162668904506) (lf 117111747322053) (lf 117111747322053)) (node (lf 7852564517) (lf 6936615359831718608908) (lf 7852564517) (lf 7852564517))) (node (node (lf 1140973577) (lf 3490127) (lf 8781695128555888640080) (lf 1140973577)) (node (lf 26941189365777) (lf 8053489692) (lf 26941189365777) (lf 26941189365777)) (node (lf 100344827939109294114947140) (lf 1004392886252634124) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 13429734148749317144620) (lf 8560226075896518934540) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 1677910025) (lf 918841536031588368) (lf 1677910025) (lf 1677910025)) (node (lf 12819292327) (lf 116558836432926) (lf 12819292327) (lf 12819292327)) (node (lf 132505178579145) (lf 1098994318561935396) (lf 132505178579145) (lf 132505178579145)) (node (lf 132507192107217) (lf 1098959680723877908) (lf 132507192107217) (lf 132507192107217)))) (node (node (node (lf 13221798021) (lf 1148553160883421374) (lf 8707628905994274553894) (lf 13221798021)) (node (lf 100617059377319) (lf 17047249022) (lf 100617059377319) (lf 100617059377319)) (node (lf 96114251527134608856891438) (lf 8855301942174068244526) (lf 96114251527134608856891438) (lf 96114251527134608856891438)) (node (lf 2056403) (lf 6567779555349635563528) (lf 2056403) (lf 2056403))) (node (node (lf 42333143965709) (lf 3359023) (lf 1044938474622779440) (lf 42333143965709)) (node (lf 59926672416781) (lf 92369177608216) (lf 59926672416781) (lf 59926672416781)) (node (lf 15503843527) (lf 12885884992) (lf 15503843527) (lf 15503843527)) (node (lf 16040927463) (lf 6567779557548658819084) (lf 16040927463) (lf 16040927463))) (node (node (lf 79724190736521) (lf 3391835) (lf 79724190736521) (lf 79724190736521)) (node (lf 91882494649641645491191848) (lf 1080973869248479260) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 130305886822541) (lf 1044957718492545036) (lf 130305886822541) (lf 130305886822541)) (node (lf 69826438094895) (lf 8707610878401625505806) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 10671579283) (lf 10603487262) (lf 10671579283) (lf 10671579283)) (node (lf 34638710399019) (lf 92367030222888) (lf 34638710399019) (lf 34638710399019)) (node (lf 1744981) (lf 1004406082405629994) (lf 1744981) (lf 1744981)) (node (lf 9224480056519836713138) (lf 8707800032884510294036) (lf 9224480056519836713138) (lf 9224480056519836713138)))) (node (node (node (lf 22541666230281) (lf 3547567) (lf 7231970444888118886438) (lf 22541666230281)) (node (lf 57727649128487) (lf 6198817656675055681552) (lf 57727649128487) (lf 57727649128487)) (node (lf 105015911243935) (lf 900825483422728244) (lf 105015911243935) (lf 105015911243935)) (node (lf 1827023) (lf 6936741458422261956616) (lf 1827023) (lf 1827023))) (node (node (lf 1171471) (lf 3408183) (lf 1071986461069115440) (lf 1171471)) (node (lf 34637904994319) (lf 9371900836136794882072) (lf 34637904994319) (lf 34637904994319)) (node (lf 128106595147973) (lf 13691191372) (lf 128106595147973) (lf 128106595147973)) (node (lf 108807751488355205487820840) (lf 6567806579146423091212) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 12013756563) (lf 3178861) (lf 12013756563) (lf 12013756563)) (node (lf 133602945163411) (lf 6715371534432717832222) (lf 133602945163411) (lf 133602945163411)) (node (lf 100949364644899552838074382) (lf 950350790772703252) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 131407411798191) (lf 8781713106670514438158) (lf 131407411798191) (lf 131407411798191))) (node (node (lf 105014031999119) (lf 102265520603180) (lf 105014031999119) (lf 105014031999119)) (node (lf 103916399583387) (lf 7822320299542938452008) (lf 103916399583387) (lf 103916399583387)) (node (lf 729159) (lf 127558314950704) (lf 729159) (lf 729159)) (node (lf 7986798647) (lf 765702099828031524) (lf 7986798647) (lf 7986798647))))) (node (node (node (node (lf 1204359) (lf 17114816747) (lf 7010564478907416199204) (lf 1204359)) (node (lf 319523) (lf 1335348) (lf 319523) (lf 319523)) (node (lf 35738221977645) (lf 139646432870444) (lf 35738221977645) (lf 35738221977645)) (node (lf 9076798002143725928598) (lf 1071986468652433516) (lf 9076798002143725928598) (lf 9076798002143725928598))) (node (node (lf 110511187435657) (lf 3490077) (lf 8560090984400371990570) (lf 110511187435657)) (node (lf 58827831877675) (lf 102264245534736) (lf 58827831877675) (lf 58827831877675)) (node (lf 532529) (lf 109963377180726) (lf 532529) (lf 532529)) (node (lf 1990851) (lf 8707709954294892953608) (lf 1990851) (lf 1990851))) (node (node (lf 113811198828687) (lf 3293509) (lf 8781587031169715273788) (lf 113811198828687)) (node (lf 131403384971407) (lf 360476) (lf 131403384971407) (lf 131403384971407)) (node (lf 7181295691) (lf 122604673695752) (lf 7181295691) (lf 7181295691)) (node (lf 15906726091) (lf 7231970430594467725324) (lf 15906726091) (lf 15906726091))) (node (node (lf 3691241495) (lf 3539321) (lf 3691241495) (lf 3691241495)) (node (lf 11363716799950764670996) (lf 9371765731446508404766) (lf 11363716799950764670996) (lf 11363716799950764670996)) (node (lf 62127843418185) (lf 122606552743972) (lf 62127843418185) (lf 62127843418185)) (node (lf 62129856716849) (lf 6936741465019331723284) (lf 62129856716849) (lf 62129856716849)))) (node (node (node (lf 2483200005) (lf 134156258083004) (lf 8781587017975575740452) (lf 2483200005)) (node (lf 92370051022980) (lf 112163273244748) (lf 92370051022980) (lf 92370051022980)) (node (lf 69823350956079) (lf 954858784151732270) (lf 69823350956079) (lf 69823350956079)) (node (lf 614427) (lf 6051198663690790535176) (lf 614427) (lf 614427))) (node (node (lf 13624254603) (lf 3211559) (lf 9003074050948594499626) (lf 13624254603)) (node (lf 59926672416811) (lf 9664659472) (lf 59926672416811) (lf 59926672416811)) (node (lf 117111747289221) (lf 139650460008506) (lf 117111747289221) (lf 117111747289221)) (node (lf 15638241477) (lf 6272559594774731063308) (lf 15638241477) (lf 15638241477))) (node (node (lf 5435957263) (lf 3375445) (lf 5435957263) (lf 5435957263)) (node (lf 35737416622097) (lf 918836583665713180) (lf 35737416622097) (lf 35737416622097)) (node (lf 100344827939109294114897932) (lf 950352989259120652) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 132507057873101) (lf 8781713105571002810380) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 10268893333) (lf 13087473688) (lf 10268893333) (lf 10268893333)) (node (lf 105015642742935) (lf 1080950780041494558) (lf 105015642742935) (lf 105015642742935)) (node (lf 1080978823360118984) (lf 116009617195046) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 1085498367919587536) (lf 8707664924895688933396) (lf 1085498367919587536) (lf 1085498367919587536)))) (node (node (node (lf 2617319431) (lf 8523751489) (lf 855775192826642470) (lf 2617319431)) (node (lf 100617059360903) (lf 7526956208386795044880) (lf 100617059360903) (lf 100617059360903)) (node (lf 106115691405487) (lf 113261375242286) (lf 106115691405487) (lf 106115691405487)) (node (lf 2056347) (lf 7674584199774221926408) (lf 2056347) (lf 2056347))) (node (node (lf 80999653353768227677749252) (lf 3244337) (lf 1044939574134423600) (lf 80999653353768227677749252)) (node (lf 59927477723149) (lf 864774695634239512) (lf 59927477723149) (lf 59927477723149)) (node (lf 1646665) (lf 112163608428616) (lf 1646665) (lf 1646665)) (node (lf 16577847527) (lf 8560027917512914272268) (lf 16577847527) (lf 16577847527))) (node (node (lf 79724123619464) (lf 3318163) (lf 79724123619464) (lf 79724123619464)) (node (lf 91882494649641645356941328) (lf 1080976068271767580) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (node (lf 8707800064226900869260) (lf 1098994316951322636) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 110621361578709332299202606) (lf 801718802353356814) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 12550627467) (lf 107212987891742) (lf 12550627467) (lf 12550627467)) (node (lf 67623924949035) (lf 7527091329569755938856) (lf 67623924949035) (lf 67623924949035)) (node (lf 102762974726248130400632852) (lf 1044951123436044330) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 66528305913909) (lf 9003056024455457079316) (lf 66528305913909) (lf 66528305913909)))) (node (node (node (lf 79790579942186610048679940) (lf 3293449) (lf 8781496947082539794470) (lf 79790579942186610048679940)) (node (lf 57727112224777) (lf 6420223621556246741008) (lf 57727112224777) (lf 57727112224777)) (node (lf 140200551833775) (lf 13422362676) (lf 140200551833775) (lf 140200551833775)) (node (lf 876645) (lf 8781415865796572561416) (lf 876645) (lf 876645))) (node (node (lf 43433863667727) (lf 3359035) (lf 8781496953679609561138) (lf 43433863667727)) (node (lf 25841409253391) (lf 783713199668314140) (lf 25841409253391) (lf 25841409253391)) (node (lf 128107132035269) (lf 13825409102) (lf 128107132035269) (lf 128107132035269)) (node (lf 128108608430249) (lf 8560054939110678544396) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 29139004497941) (lf 3342701) (lf 29139004497941) (lf 29139004497941)) (node (lf 1089971177395601554) (lf 92369580261406) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 131405666967695) (lf 122605479002132) (lf 131405666967695) (lf 131405666967695)) (node (lf 9372026984762366017742) (lf 6567779561946705330196) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 999903581552427150) (lf 116559171977260) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 138001528610987) (lf 112161460944936) (lf 138001528610987) (lf 138001528610987)) (node (lf 974871) (lf 1004407183125233724) (lf 974871) (lf 974871)) (node (lf 17114783927) (lf 7231889378995314442276) (lf 17114783927) (lf 17114783927)))))) (node (node (node (node (node (lf 90119) (lf 8121032793) (lf 9002776810074652622884) (lf 90119)) (node (lf 2080579601) (lf 13087211564) (lf 2080579601) (lf 2080579601)) (node (lf 9224227824150620029082) (lf 139649252048936) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 2023641) (lf 1044957721713770556) (lf 2023641) (lf 2023641))) (node (node (lf 84122371432583) (lf 3326223) (lf 801734195516145706) (lf 84122371432583)) (node (lf 11342766217) (lf 79168327221264) (lf 11342766217) (lf 11342766217)) (node (lf 9371810785588751548574) (lf 13825065012) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 1925349) (lf 1044909887320358920) (lf 1925349) (lf 1925349))) (node (node (lf 113809185431691) (lf 3522875) (lf 9002866889763781591090) (lf 113809185431691)) (node (lf 61027123585063) (lf 954849988058529820) (lf 61027123585063) (lf 61027123585063)) (node (lf 119311039013001) (lf 16107110512) (lf 119311039013001) (lf 119311039013001)) (node (lf 1080992019110461640) (lf 855760899175481356) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 83418980840616371454885892) (lf 3285391) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 64325524299827) (lf 783713200071098398) (lf 64325524299827) (lf 64325524299827)) (node (lf 8191291231262545068174) (lf 936830091924209684) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 9372022478413690945710) (lf 8560027921910960783380) (lf 9372022478413690945710) (lf 9372022478413690945710)))) (node (node (node (lf 1597579) (lf 16846332093) (lf 7010609514903689986084) (lf 1597579)) (node (lf 1400995) (lf 13087719478) (lf 1400995) (lf 1400995)) (node (lf 11658630518499585720364) (lf 918844280247222316) (lf 11658630518499585720364) (lf 11658630518499585720364)) (node (lf 8120901705) (lf 6272523563778688778248) (lf 8120901705) (lf 8120901705))) (node (node (lf 7379454313395251101828) (lf 3473695) (lf 7674692304856976687146) (lf 7379454313395251101828)) (node (lf 102816082649227) (lf 7600959357463881646096) (lf 102816082649227) (lf 102816082649227)) (node (lf 1630403) (lf 12214796342) (lf 1630403) (lf 1630403)) (node (lf 7315726437) (lf 7674728314962298044424) (lf 7315726437) (lf 7315726437))) (node (node (lf 7600842271574581174406) (lf 3391821) (lf 8560172060188781084734) (lf 7600842271574581174406)) (node (lf 855780147877691534) (lf 864786790262095900) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 13893197963) (lf 1044951121154342920) (lf 13893197963) (lf 13893197963)) (node (lf 16846250155) (lf 9002857861673805905932) (lf 16846250155) (lf 16846250155))) (node (node (lf 12282175639) (lf 3383707) (lf 12282175639) (lf 12282175639)) (node (lf 11437512784544503578662) (lf 7822284265248361283614) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 12396716465226540187664) (lf 950363985986175012) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 7584194609) (lf 801722100888240148) (lf 7584194609) (lf 7584194609)))) (node (node (node (lf 11074084997) (lf 115457101795695841518534718) (lf 9003074047650059616292) (lf 11074084997)) (node (lf 30239724216359) (lf 16107462768) (lf 30239724216359) (lf 30239724216359)) (node (lf 34638576082975) (lf 819750797746552878) (lf 34638576082975) (lf 34638576082975)) (node (lf 1810635) (lf 7674512142180183867400) (lf 1810635) (lf 1810635))) (node (node (lf 13624500363) (lf 3162411) (lf 936846584397054000) (lf 13624500363)) (node (lf 59927477723179) (lf 900803493189877784) (lf 59927477723179) (lf 59927477723179)) (node (lf 8412670170696942895236) (lf 8855337980866691924032) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16443547845) (lf 7231790286609372577804) (lf 16443547845) (lf 16443547845))) (node (node (lf 3288473613) (lf 3539285) (lf 3288473613) (lf 3288473613)) (node (lf 62125695672361) (lf 918839882200645660) (lf 62125695672361) (lf 62125695672361)) (node (lf 130305886871693) (lf 950362884863918092) (lf 130305886871693) (lf 130305886871693)) (node (lf 15906676941) (lf 8707529813608332689422) (lf 15906676941) (lf 15906676941))) (node (node (lf 972861642219094152) (lf 13086654492) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 12282306713) (lf 95668786282536) (lf 12282306713) (lf 12282306713)) (node (lf 696403) (lf 1044957720237375526) (lf 696403) (lf 696403)) (node (lf 7852679219) (lf 8560145015501272629268) (lf 7852679219) (lf 7852679219)))) (node (node (node (lf 10134610055) (lf 3187075) (lf 1098969576328527910) (lf 10134610055)) (node (lf 8486322021408760414342) (lf 837748699420655632) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 140200686117047) (lf 1080959576134516782) (lf 140200686117047) (lf 140200686117047)) (node (lf 6241755165) (lf 6272640657369000624136) (lf 6241755165) (lf 6241755165))) (node (node (lf 112709673787525) (lf 3227955) (lf 1062957271447273520) (lf 112709673787525)) (node (lf 26941189349415) (lf 102264782405656) (lf 26941189349415) (lf 26941189349415)) (node (lf 44535120437257) (lf 131954818023496) (lf 44535120437257) (lf 44535120437257)) (node (lf 9076870068535266164902) (lf 747674507178983436) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 1204243) (lf 3342691) (lf 1204243) (lf 1204243)) (node (lf 63225878454323) (lf 116556286296092) (lf 63225878454323) (lf 63225878454323)) (node (lf 44535523106831) (lf 846754800841752590) (lf 44535523106831) (lf 44535523106831)) (node (lf 132507192058063) (lf 6936777490517815869454) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 33537050976269) (lf 878307491728326696) (lf 33537050976269) (lf 33537050976269)) (node (lf 105016045559987) (lf 9371783751342576058408) (lf 105016045559987) (lf 105016045559987)) (node (lf 134704470204565) (lf 103359663538224) (lf 134704470204565) (lf 134704470204565)) (node (lf 16443662549) (lf 6936723459416915230756) (lf 16443662549) (lf 16443662549))))) (node (node (node (node (lf 77978150488493595035746308) (lf 8255332411) (lf 882795691481890852) (lf 77978150488493595035746308)) (node (lf 4362313753) (lf 11678277678) (lf 4362313753) (lf 4362313753)) (node (lf 1548349) (lf 11677319212) (lf 1548349) (lf 1548349)) (node (lf 1728663) (lf 1062972120223285308) (lf 1728663) (lf 1728663))) (node (node (lf 110512261111943) (lf 3424537) (lf 936842186350526506) (lf 110512261111943)) (node (lf 15637749925) (lf 7084333429808762830864) (lf 15637749925) (lf 15637749925)) (node (lf 1581121) (lf 17046683700) (lf 1581121) (lf 1581121)) (node (lf 1925351) (lf 7231925392399170682888) (lf 1925351) (lf 1925351))) (node (node (lf 96217938927759) (lf 3277119) (lf 8781505966376422457404) (lf 96217938927759)) (node (lf 91277957943850287122137102) (lf 864783491727163420) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 7969930299079227113608) (lf 1004379691844468744) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 1080992018976014504) (lf 1062926485121531916) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 954846693886673028) (lf 3178869) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 33538661720085) (lf 95668115193886) (lf 33538661720085) (lf 33538661720085)) (node (lf 1712209) (lf 950350791846445092) (lf 1712209) (lf 1712209)) (node (lf 62129856946257) (lf 747678905225494548) (lf 62129856946257) (lf 62129856946257)))) (node (node (node (lf 1089541) (lf 16443482301) (lf 8707709969688055742500) (lf 1089541)) (node (lf 29140078338053) (lf 12885426211) (lf 29140078338053) (lf 29140078338053)) (node (lf 35738356244535) (lf 1080976068271767596) (lf 35738356244535) (lf 35738356244535)) (node (lf 14564270233) (lf 7674476113383164837896) (lf 14564270233) (lf 14564270233))) (node (node (lf 1138699) (lf 3293473) (lf 9002857878166480322602) (lf 1138699)) (node (lf 1053944579064422562) (lf 112159850332176) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 97926681079912863791333380) (lf 8855301948771138011194) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7315693637) (lf 9002947931467330224136) (lf 7315693637) (lf 7315693637))) (node (node (lf 1140973581) (lf 3408207) (lf 9003056047545201262654) (lf 1140973581)) (node (lf 1071961176664227982) (lf 1080959575597105180) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 44535388872717) (lf 950340894631034892) (lf 44535388872717) (lf 44535388872717)) (node (lf 59930564993069) (lf 9002866868873060663308) (lf 59930564993069) (lf 59930564993069))) (node (node (lf 12282224791) (lf 3244417) (lf 12282224791) (lf 12282224791)) (node (lf 12282388647) (lf 112160789856286) (lf 12282388647) (lf 12282388647)) (node (lf 132505178595529) (lf 1062965521542905892) (lf 132505178595529) (lf 132505178595529)) (node (lf 62129454063665) (lf 936830091722620948) (lf 62129454063665) (lf 62129454063665)))) (node (node (node (lf 13221601413) (lf 1148555360443678942) (lf 7010528451209908797478) (lf 13221601413)) (node (lf 88859811120685952419553314) (lf 983107) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 69823216672815) (lf 837765196256067630) (lf 69823216672815) (lf 69823216672815)) (node (lf 2056415) (lf 6125057697579801018376) (lf 2056415) (lf 2056415))) (node (node (lf 42333143932939) (lf 3375405) (lf 855787287454646320) (lf 42333143932939)) (node (lf 59926672416805) (lf 86871619387416) (lf 59926672416805) (lf 59926672416805)) (node (lf 13893181639) (lf 113262583201856) (lf 13893181639) (lf 13893181639)) (node (lf 7449944167) (lf 6125057699778824273932) (lf 7449944167) (lf 7449944167))) (node (node (lf 5435957257) (lf 3473751) (lf 5435957257) (lf 5435957257)) (node (lf 35737416572945) (lf 1080969471201902620) (lf 35737416572945) (lf 35737416572945)) (node (lf 121510062301325) (lf 950367282910494732) (lf 121510062301325) (lf 121510062301325)) (node (lf 69826438324303) (lf 6936714440123032567822) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 1946378251) (lf 13087211548) (lf 1946378251) (lf 1946378251)) (node (lf 12215189656) (lf 954855485616848936) (lf 12215189656) (lf 12215189656)) (node (lf 1728707) (lf 122606955397162) (lf 1728707) (lf 1728707)) (node (lf 16846348531) (lf 7674728321559367811092) (lf 16846348531) (lf 16846348531)))) (node (node (node (lf 13356032135) (lf 3293443) (lf 8707664934791293583398) (lf 13356032135)) (node (lf 22542605918217) (lf 1080943082922541072) (lf 22542605918217) (lf 22542605918217)) (node (lf 105015911309487) (lf 12482723892) (lf 105015911309487) (lf 105015911309487)) (node (lf 778319) (lf 7674593206973476683784) (lf 778319) (lf 778319))) (node (node (lf 112159850864778) (lf 3506485) (lf 1098992666072973360) (lf 112159850864778)) (node (lf 34637904994343) (lf 112160387203096) (lf 34637904994343) (lf 34637904994343)) (node (lf 99135754527527676485877828) (lf 8855365009061525962828) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 66528037642281) (lf 8560036924712169029644) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 10403094675) (lf 3260777) (lf 10403094675) (lf 10403094675)) (node (lf 92487031319406406267060242) (lf 131949449314332) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 100948774286038799349235726) (lf 1071979316391034894) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 132507191861423) (lf 8560136005003482988558) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 86441664369572064459407374) (lf 10939170860) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 103916399648939) (lf 7822284270745919422504) (lf 103916399648939) (lf 103916399648939)) (node (lf 9002984002601856041108) (lf 122608297689136) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 8523817079) (lf 8707610890496253411364) (lf 8523817079) (lf 8523817079))))) (node (node (node (node (lf 1335429) (lf 2056427) (lf 1071946878650023972) (lf 1335429)) (node (lf 1297071879068286992) (lf 107214597963828) (lf 1297071879068286992) (lf 1297071879068286992)) (node (lf 33539064504365) (lf 426028) (lf 33539064504365) (lf 33539064504365)) (node (lf 2023623) (lf 1044957721847988286) (lf 2023623) (lf 2023623))) (node (node (lf 110511187370117) (lf 3391773) (lf 1098971775351783466) (lf 110511187370117)) (node (lf 1400875) (lf 9664102416) (lf 1400875) (lf 1400875)) (node (lf 532543) (lf 9371783759039157452854) (lf 532543) (lf 532543)) (node (lf 1990891) (lf 7231970428395444469768) (lf 1990891) (lf 1990891))) (node (node (lf 113810124955787) (lf 3195205) (lf 8781532987974186729532) (lf 113810124955787)) (node (lf 131403384971431) (lf 3490021404) (lf 131403384971431) (lf 131403384971431)) (node (lf 8560262142083443753096) (lf 1004393985495842824) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 7449960491) (lf 8560090967907697573900) (lf 7449960491) (lf 7449960491))) (node (node (lf 2080579607) (lf 3408249) (lf 2080579607) (lf 2080579607)) (node (lf 11363464594523139899412) (lf 1144001175226843166) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 62127843434569) (lf 90165523906596) (lf 62127843434569) (lf 62127843434569)) (node (lf 62129856913457) (lf 9002758786880050085908) (lf 62129856913457) (lf 62129856913457)))) (node (node (node (lf 1409392645) (lf 137455329837244) (lf 8707718976887310499876) (lf 1409392645)) (node (lf 88255274378863047984037892) (lf 13423370312) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 35738356211759) (lf 16107044908) (lf 35738356211759) (lf 35738356211759)) (node (lf 1007699) (lf 6936615357632695353352) (lf 1007699) (lf 1007699))) (node (node (lf 9597722763) (lf 3260709) (lf 8707746001783609655338) (lf 9597722763)) (node (lf 26941055131685) (lf 9371873810140984098832) (lf 26941055131685) (lf 26941055131685)) (node (lf 125908377215173) (lf 116560715481146) (lf 125908377215173) (lf 125908377215173)) (node (lf 6778560549) (lf 7674485122781442850828) (lf 6778560549) (lf 6778560549))) (node (node (lf 26939175854089) (lf 3539279) (lf 8781713142954398154832) (lf 26939175854089)) (node (lf 62125695688749) (lf 918834384642424860) (lf 62125695688749) (lf 62125695688749)) (node (lf 100344237589254090412032012) (lf 950350790235832332) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 110016382146554406048989228) (lf 8707800028486463782924) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 1677893641) (lf 10939924496) (lf 1677893641) (lf 1677893641)) (node (lf 12819292311) (lf 131951999451166) (lf 12819292311) (lf 12819292311)) (node (lf 114912724066449) (lf 1099000915631702052) (lf 114912724066449) (lf 114912724066449)) (node (lf 132507192074449) (lf 6936777493816350752788) (lf 132507192074449) (lf 132507192074449)))) (node (node (node (lf 7231862348606289805445) (lf 9408965512754617893054) (lf 9002776811174164250662) (lf 7231862348606289805445)) (node (lf 96218610196615) (lf 131954482544752) (lf 96218610196615) (lf 96218610196615)) (node (lf 96114251527134608856825886) (lf 864786794020339758) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 1728667) (lf 6936714436824497684488) (lf 1728667) (lf 1728667))) (node (node (lf 42334217707533) (lf 3457327) (lf 1062952873400696880) (lf 42334217707533)) (node (lf 33538124849165) (lf 9371702677753190219800) (lf 33538124849165) (lf 33538124849165)) (node (lf 13893165191) (lf 139650862661696) (lf 13893165191) (lf 13893165191)) (node (lf 16577798375) (lf 6936714439023520940044) (lf 16577798375) (lf 16577798375))) (node (node (lf 114908697059469) (lf 3440987) (lf 114908697059469) (lf 114908697059469)) (node (lf 91882494582086001678942224) (lf 109959216431132) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 130306960629901) (lf 1062965519932293132) (lf 130306960629901) (lf 130306960629901)) (node (lf 110621361578709332567834670) (lf 765690005200125966) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 10671579275) (lf 10940039198) (lf 10671579275) (lf 10671579275)) (node (lf 33539064487979) (lf 1144006672784982056) (lf 33539064487979) (lf 33539064487979)) (node (lf 64327135043605) (lf 950363986388828202) (lf 64327135043605) (lf 64327135043605)) (node (lf 2007157) (lf 9002947938064399990804) (lf 2007157) (lf 2007157)))) (node (node (node (lf 40133852274697) (lf 3178761) (lf 7674692302657953431590) (lf 40133852274697)) (node (lf 57727112241161) (lf 7084261372214724771856) (lf 57727112241161) (lf 57727112241161)) (node (lf 140200551866543) (lf 954868679756480564) (lf 140200551866543) (lf 140200551866543)) (node (lf 2089183) (lf 7010528434717234380808) (lf 2089183) (lf 2089183))) (node (node (lf 25840603766799) (lf 3424567) (lf 1099008059235991600) (lf 25840603766799)) (node (lf 61027123601455) (lf 131951596797976) (lf 61027123601455) (lf 61027123601455)) (node (lf 128107132035271) (lf 139651667968076) (lf 128107132035271) (lf 128107132035271)) (node (lf 108807456308923179341512744) (lf 6936741460621285212172) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 7748434236364146507923) (lf 3195245) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 133603213598867) (lf 6862945487022662680606) (lf 133603213598867) (lf 133603213598867)) (node (lf 131405666967755) (lf 765693306083819540) (lf 131405666967755) (lf 131405666967755)) (node (lf 140203773452495) (lf 6125057704176870785044) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 999886538786652302) (lf 112155286667299) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 138001394393259) (lf 109962437656616) (lf 138001394393259) (lf 138001394393259)) (node (lf 974937) (lf 129756532932656) (lf 974937) (lf 974937)) (node (lf 17114783987) (lf 6567806592340562624548) (lf 17114783987) (lf 17114783987))))) (node (node (node (node (lf 1335431) (lf 17114816699) (lf 7674647265562168016932) (lf 1335431)) (node (lf 352291) (lf 1597492) (lf 352291) (lf 352291)) (node (lf 35738221977629) (lf 12214255660) (lf 35738221977629) (lf 35738221977629)) (node (lf 1777753) (lf 5239505895649074839560) (lf 1777753) (lf 1777753))) (node (node (lf 110512261177481) (lf 3522845) (lf 8707664936990316838954) (lf 110512261177481)) (node (lf 32438747488267) (lf 105562780467216) (lf 32438747488267) (lf 32438747488267)) (node (lf 12953575613) (lf 112162400469046) (lf 12953575613) (lf 12953575613)) (node (lf 1990819) (lf 8781496930589865377800) (lf 1990819) (lf 1990819))) (node (node (lf 6420178585566483398790) (lf 3342661) (lf 8707908141265799938108) (lf 6420178585566483398790)) (node (lf 105015105872015) (lf 131948911886364) (lf 105015105872015) (lf 105015105872015)) (node (lf 13893214411) (lf 950362884595482632) (lf 13893214411) (lf 13893214411)) (node (lf 15906726059) (lf 7674692288364302270476) (lf 15906726059) (lf 15906726059))) (node (node (lf 3691175943) (lf 3187075) (lf 3691175943) (lf 3691175943)) (node (lf 1499191) (lf 7084387480700872769566) (lf 1499191) (lf 1499191)) (node (lf 44535388905489) (lf 950357388916310052) (lf 44535388905489) (lf 44535388905489)) (node (lf 7584194665) (lf 7010528441314304147476) (lf 7584194665) (lf 7584194665)))) (node (node (node (lf 4630683653) (lf 2089087) (lf 9002947946860493013028) (lf 4630683653)) (node (lf 125355601207458) (lf 13826023502) (lf 125355601207458) (lf 125355601207458)) (node (lf 69823350956063) (lf 11677368366) (lf 69823350956063) (lf 69823350956063)) (node (lf 1007643) (lf 666607514862911496) (lf 1007643) (lf 1007643))) (node (node (lf 10403045515) (lf 3227943) (lf 9003083058147849257002) (lf 10403045515)) (node (lf 33538124898341) (lf 139647641436176) (lf 33538124898341) (lf 33538124898341)) (node (lf 125908377182341) (lf 1080966173204283450) (lf 125908377182341) (lf 125908377182341)) (node (lf 15638241445) (lf 666609713886167052) (lf 15638241445) (lf 15638241445))) (node (node (lf 44533509398543) (lf 3391829) (lf 44533509398543) (lf 44533509398543)) (node (lf 62126769446959) (lf 12482723868) (lf 62126769446959) (lf 62126769446959)) (node (lf 130306155323595) (lf 1004396184787566604) (lf 130306155323595) (lf 130306155323595)) (node (lf 15906726093) (lf 9003074034455920082956) (lf 15906726093) (lf 15906726093))) (node (node (lf 10268893321) (lf 107212585238552) (lf 10268893321) (lf 10268893321)) (node (lf 135802505322663) (lf 11274649640) (lf 135802505322663) (lf 135802505322663)) (node (lf 941365585509941392) (lf 122606686961702) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 132507124990160) (lf 9002812830075578630164) (lf 132507124990160) (lf 132507124990160)))) (node (node (node (lf 2617368583) (lf 8121098305) (lf 882796790993518630) (lf 2617368583)) (node (lf 127005875364007) (lf 83572547584016) (lf 127005875364007) (lf 127005875364007)) (node (lf 106115691405471) (lf 116559910174766) (lf 106115691405471) (lf 106115691405471)) (node (lf 9224371956932425629850) (lf 8560027915313891016712) (lf 9224371956932425629850) (lf 9224371956932425629850))) (node (node (lf 81000834017446539126980612) (lf 3260721) (lf 1062953972912341040) (lf 81000834017446539126980612)) (node (lf 90673421238059478307651596) (lf 10200973336) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 57729259987013) (lf 8855355999663247949896) (lf 57729259987013) (lf 57729259987013)) (node (lf 16040911047) (lf 8707601870102859120652) (lf 16040911047) (lf 16040911047))) (node (node (lf 936828446616682632) (lf 3514795) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 1466419) (lf 1144026463994478620) (lf 1466419) (lf 1466419)) (node (lf 8707854109071898132620) (lf 950349690858405902) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 140203907735787) (lf 846754799298150414) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 837756402512576650) (lf 783718705078321192) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 94902964506261946789871642) (lf 100066832859176) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 102762974708232082422267924) (lf 1062965521945559082) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 64328208916533) (lf 9003074038853966594068) (lf 64328208916533) (lf 64328208916533)))) (node (node (node (lf 79791760605864921497911300) (lf 3326217) (lf 8707718977986822127654) (lf 79791760605864921497911300)) (node (lf 57727649128457) (lf 7084306408210998558736) (lf 57727649128457) (lf 57727649128457)) (node (lf 140200551833759) (lf 1080973869248479284) (lf 140200551833759) (lf 140200551833759)) (node (lf 876647) (lf 801715503818473480) (lf 876647) (lf 876647))) (node (node (lf 81604190059559036492267526) (lf 3391803) (lf 9002857882564526833714) (lf 81604190059559036492267526)) (node (lf 61026049810471) (lf 819741997224149020) (lf 61026049810471) (lf 61026049810471)) (node (lf 114912455598217) (lf 139651802185806) (lf 114912455598217) (lf 114912455598217)) (node (lf 132506789388489) (lf 8707628891700623392780) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 46731190542357) (lf 3162479) (lf 46731190542357) (lf 46731190542357)) (node (lf 1089973376418857106) (lf 756691606870229022) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 113813078204559) (lf 950362885400789012) (lf 113813078204559) (lf 113813078204559)) (node (lf 9372026984762366017710) (lf 6936714443421567451156) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 8191210140077751713934) (lf 116561319460908) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 102816351084699) (lf 113260972589096) (lf 102816351084699) (lf 102816351084699)) (node (lf 103367511432038938879508502) (lf 950367286131720252) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 16577781943) (lf 7674611236765148987428) (lf 16577781943) (lf 16577781943)))))))
set_option maxRecDepth 524288 in
private def p37694 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x263e1108e91043e39e41119195047900167428223000a263c11f823d0d8a01347558c2f85aa38ba4c7c0050446263c545c6c5047d263e00288818fc23abc7558e8504463a2c11f823d1d4e1a1435f8011009a01447548e2f0aba391c3d18533185e2a2c1c688810f7a3a441d791628fc3088c364823e84771b543844005800a1f84748898f009a015411d80511c8e0e141c68e9923463aba070c0e10a66469e4168eaaa34720b44fccea71c5e3aac2ae853313f1263e002828f1d520a0473786d123461f84748826b1d0a088c12186870d4a1b1436586c91d563a9c75787a309461f1c1c38e99131e39e44fb80bb056603a41f4812b1d420d5c1d088dd049e467e43688be93ef088c12186cb1d4e1b147558e851c5e157429989f71515263e8cf8715119a259e341887312cd00167428223000a263c73c4005851e3aa41408e6f0da2468c3f08e9104d63a1411191a5000a3ab48d382430d0e1a9436286cb0d920acc7558ea71d5e0b4c38984a30f8e3a6434183e912c63a8443583a1117a093a8d3c7e11d223a1402680511c5e391c16a82d1071a3aac74c836f905a3aba002d1a5050239bc8d187e11d2209ac111872505620c7418d8e391d42017c1d0824d117622f4433886b122a25a443488e512c60014121802f009a01540288e2f1d4e391c05884a302d2003a002c28f1d520a0473786d10fc23a441358e850d4a1b1436586c91d563a9c75787a309461f1c37a868306de1f743978005096546967428223002602ec1218e2f0d8a0b5475551a3a3460a0438751a385ca3a141118281156a39ba58dc8df115b261c45647e184461f84723805104861a2458d913ea3430af41698c0d981a39e258dc1711635467e38a82a2a33b1c6c38e865ea33722ec4cf88d896370f1c0c647e18fc239e41118b1b0d0e1a243648eaf07263a641f7837f00460aca58dc2230486004c00a8b1b06fe465e34b82b29637088c1219195009a38bc74283f907de3a8474c81e707261244757919907862c6a8cac04d1c5e004c742822305a20b5474c8eab231b0fbc8c647e19d0a088c3f0898f85760af47178eab009a25d636282428fc3465c1cf828f1d520a5c140870f04d63a1411187e10d121b14365823b12ea0df47558ea70a56008c38a87a30a660a8c71788c701da219c09588d906ad1f868cc8eaf0d523a141118243002a013402a837d1c5e3a9c3e291950bae231c433898f100a1f828ccc2230d921f34121801506f9465e14b826b1d0a088c140828f1cde1c3c75486d1049e22f443588c9232a38bc02682430d8a3aac38a82bd0545465605982bb0541464e4d088c8a323004400982650d1e0ac21b4c16906d12ab61118aaca31f129402a86cb0989463638f82b2a317267c4635189849e0dac8c3c8bd134223922b1c01b056115762b186470ab946163178514a307264c48c4ea58f9a0dfa745c22300aa1b2c1204e7d809a03a2677c97919c7264c45a49f9982a27e41c48e5d048608fc742828f050222047544cdf8e52031c1594cdb82e21f341f7837e981b0fbc74c49fb8d921f341bf8015048527de06086e913f2090c34386c505623aac18e87a30f7a30ba440cc0d1cde1ba413a8c150da20b944fb89f913f60054017804d00aa01447178a8b1d4e391c35580e11cf20c7466d40e18166038443388bb118e093c150839f06c20f4c1bc8e9081c3220448a80e1030612ca66dcead0f2e1f046174c0d9cde27e4606870f156b0bc41798e391d5a0304558c725056125d635286c51d561c543d182a30e6e231c4cf8974955b0f9c555c37906f600543448242951738bc71c815f02622a2a553c21f00be0bf412848a1934e2282552c6c31065049e2ff88a513362532092c1250036049a2d1c7cd0fd5167e72e8e99071e391a2ccc59f0b322a942ce85911569167e2cf8aa51556164c553459f8b3e337c2ca8ce28b3f16842cd8cda8b33168c2cf859919dd2a965568ab10b2e2a9273bc05d0da20942736ce6d1cee3a0c1818e8a9cef0bb41748ea49cdb39cc73e82f71ced399e7368e671ce60bbc73b4e6da30639b41748e68a3070bec1738e82a3031a8c3b38748a2ff180c30080bf0186197a8bec0c10e3e0ad2732c6e10e321e1a387ce6f1d0a0b9c73c470d8e1e1a143864e5f84ea09b472f4e3d9c7a39341c48e649c7b0e341c58e3c8a03087410d821f1fc113d628084f50c3945ee3928780a0bf1c9c1585051a0a20bf4178908ca0a3417c17590508f9f187432f87cf0d462074400517990462084351451783ae00b2288c5170c0a14428bbc4a50bce1b1c26451758e461c8432f5173934624fa8b8c9411336226229bc51b0a6d212633b861d1092197a8b7c675099e147c2d48586a2db207c429516b8a3e15623c2c72505691e0e3c2868f0f0545a60e8841907c5459e394865e880b0fd406282b28807101432e8402a2cb1c5439a5163864609a28b0c6bb0e0d457e39f915d8e8e1a8a209d15d167e104c58e515d882a1084611515b83b207e28acc42f22af0d841d4515586c210441cd4a219446288435151538f2a1e3c88f5151838e453e04d83ca8be7171c2f986310bb945360fc81d50319452e3378cfca2933ab475587911d093a4e72583891d25451e05c80bd0cbd451634d8687228701441215141843e0c0c1ea82a2a27f05c41be513d843608da89dc04b01d5) (ReplayFast.packedGroup 6 0x18ac75385d71879224e0028e5d04361c4469282b31cf21c5c15b8ead05420c947508443088a21440fc8b9690d71c543898e79063a3ab2434c0051cba086c1cf83af1cde09b41274867876205cc1be46818c5618721ebc6b90e110db602985e703250dae037826686d3014c8bb4187844a001472e8e990b3e0e0c1c88e911d5e0ebc3e6913e800b224c1408004801b0a94006868280b32374005c99312d900260ee81db0059001674280591d321264449828f1d5209ac0c383691cf239bc38786d10016220c43389090012001460983c310d22aaa02cc89304d6061c1b48e791cde1c3c1478ea90da2002c441886711b23a1402c82438f5a0d5202cc00900b20eb455640599d0a124c750400b86d21c3c0c380051d0a302c1218ea100161254609400b800a00240c38893051e3aa41e18c1b2332201475740099cde224c1478ea90da20da43878e79043e09ac748800b119221ac45e824f154e0e8471c8ea100121c5c75683252341002674883690e1e061c0028c0b1cde224c13583691cf2087c387828f1d521b4400588c910d622f412783a11d422a9c71c825100b22604463886711b200240c38e85064a3ab43cb835506ae1d64247812b0aca048423a849908563a62005ce6f11260a3c75486d106d21c3c73c818704d6001400583d307ae0f6474c8ea1093e10aa121c3691cf2088c38a87171d563ab436282428017087c15182a10d02001c0058251230e0db2121c243064a01341b54883843e22ec4638251000e0a92436c9a11105002643680091d22008c00983690e1e39bc73c821f112609ac111828f1d52090c3688689049e0e7c1be486d815e004c1b4870f1cf2087c0c3822310d90026057801306d21c3c73c821f030e088c004886d917a21ac46482a50e2a25d47554009815e2a1c4fb801306d21c3c7378e79043e061c449826b000a3a14111824f04a22a9c1cf83a1001238e47508115051e0c947548ead0f2e1c5c15288c71192232c433886b10da23644c088e706aa1d5c247883f090e0f4c1b687c704861b247574a879cde2a1c4494c119032102a58bc4670efd2ad634b877e950f1b441478ea893ef0da438791a090cb219400748e5862a01a4158868f04d121a60c3800507a610a42138e9886d738bc0c380051d0a38e40af8131150d0da61b5872506d20f4c449828f1d52061c11182b3002602ec4fb47bd90d2003a1b5c893051e3aa47428ead0f2e0da41e98187000a088c60c87bd0d8a1c7c121801305650da6449828f1d523a141b58ead0f2e0da47488187000a088c6088c1907de1ef474c86c5048601340288e2f03ce391a1b5c3691d22224c1478ea9050239bc368821d030e09ac0028e8511ca38e402f82f104a222ec433890906d60c6c7508c1107de3a64248842691cb1c9411180c1063a0ac21b5c187000a3a141118ab518150da644982811cde0da41d08ea1051e3aa40c380051d0a088c1b5804d0176090c34386c505623aac18d87a30f7a30621b5ce2f1d52061c00289f7182201441f48e471d32079e0f38b1686d3239444982811cde0874002822306d60da43e38e471d5e0144364824291cb224c13582811cde0a3c75486d111ca21ac45e91891d0a088c55a889304d60a04737828f1d521b44472886b117a46248d0c187000a302a8cac1f5023d462610e82e5049e09441d0805f1d420c6471c4187912609ac0028e850446061c34386bf0d8a1b247548eab1d5e0b5415e82d31c5e39e474c80bb05620acc17283d323420fa47488ea104421f1c1408e6f0da20e848c441879d0a088c0c38e9905a246520c3c223030e00bc12141879d0a088c0c38eab05aa46528d7c7270cbd46b64c98978830f088c0c391959c5e013412151438446090a4fcc8311052451a471d19b06b51326252836f8aaa13220c3c5531c8e061c1b745538446450a0c3ce85057639e4111871f030e090a2a1c5530a86197a0c3ce85057639e40028223002601548ca82b31d4e3a441e984a30d66175c11087c702d20db44718867111624540c380db0965224e111823f13f23a143628eab05aa263c717487590ea224a8d5c2230d8a090241ec3211d4120d641a8649107946a636d8708a34b051c06e51a3894a1322617c06f0c39305625184b30fc627ee48d8991930e264239ac73506aa258c4bb49f9800a3a2c75383670d8a3aac4c78e2f0aba14cc60a498f8446013411e497d80d209924b1c9a111b52206130826300361a3c15a4367844608fa002c0051d0a088c11f823d0d8a01347558c2f1101038611189fa800b09ac4c7800507a63a141118281051e39bc75486d106ce1b241218015005e013402a80511d4a38bc7538e471d22128c35583851d32258c73c870f057603824b1c223131e00141e986c9048600547528e9100a2391c0268e2f00aa004c74282b30e3e3aac16a89f886cf0a3c754898f000a088c75783671d22468c74c897d072639e48d28e4686cf0a3c75486a9050239bc368826b131e0014111836706c20e34723805104861b143658eab1d4e128c8d28e790e1e1c541278683117a26844b151a5a28a01444c7800507a6088c15980bb234a27da8d1c98f000a0f4c555898f000a0f4c1e1842a9557088c555497d87a60f5475083ad06f60de43e681711d5e0e4c723487390e625f2545c99f1175263e10e8e6f0502088c4c78a8b1101)) (q (ReplayFast.packedGroup 6 0x22a244bc9a3112d24260d1915a91cf075c0fc4237808208da465c669096a17aa45dc0bb062e2ac243bc07f1176267c43b48c98dca1b8c30e48c78e4a1dfa45fc81f116b1ff442848b18d52201437a489387aa1f3401586a286d70894372836a91231a5c34d817506fd220e02580f090d7257c4484869817603a2433c6db07ad20f635d87088f8b1ae43a44427844e109a387c8450f261d5a33ec8bf108a264c4c187568cf71c7c21345e392c622ca2cfc6e10efd158e062865e81e71b0441b40ef81de004c07945458dc21c942b18268884b08a421244f5823e019c30e44918daa1dfa212c1711d490ffe02589f901e10fce32f91470a8a03c21eac2290f9a0df21d9c95d12390dbe35c823a85471ae43a482a18d1e1c22127c0f10487151c2ab865e846b012c0c642338a8a197a0c3c6d70d4501ae269802c801b128c2eb84b080073a140028e5d000609b4737826b075e08a413d8ea90db6099c036806f003a348c692837d0d121f4430e83cf0c5e1c2a001ce850452001472e821b00060ebc03583d3030e0b941b78e79056e08cc121824f04ce3a6414483b307e63aa4150869d0f8a0ddc3e68eaf046a22c44cf88c712c2224c00680b51d5a0c8c71c4235800a397410d8d231a4a08d411b8395005e010401c8e47005a3a9c71791470bc6064a150c0051cba0adc1728229043644fc1518e471d5a00f419182371c7222c405a899f118e0a82121c0051cba1a4437086db1d5a3aa435682a284670f4c6918d2500220074037806d00d2090c71c87d10f9a18741198eae86df3a14001806b030e0b940028e5d062e0c4c1f78ead1d423a6416584250f1245243cb8ea90d720a248d4418787a60ebc11480051cba061c121826104d20a243708ea91d5a1ab43cb82a31cf20fbc1fc8e991d420b2c17b8424854708a40028e5d04360adc17687170546232c4c988b5046e00f489f8e4684870ebc114801d06f9061e1e983af0452348c692869106ee1f443e682691d5e0044037806d00d2187471c82331cf20fbc1fc83ff030e3a840ff82f503da2e1a119c0051cba1ad410d82eb056e02d415088cb132622d411a83951c8e070c0c6406b80060ebc114806b04661a441218268846708a41d7837a80d7000c1d78229046601ac121c01d06f108ce00183af04521a441bd406b9d0a000c1d7806b0452001472e821b1a4a099c1448ea90d5a0f5473c82b706f60de43e287cd02ea05cc0b88eaf1c8e00f41ca8233116222cc4cf89a1118e258446d800d1d5a0c841918ea103fe38e405a8893048610cc2178b92801b1c5c367800c849f001472e82b7075e08a41b788b1133e231c12780b51c72458c18f8ead1d421c5c8a043d580060f541d78229232e0dea212c36f092222cc4b1835487ab0ebc114802306f1093e0028e5d0596086c15288930e2e0f5441e8eac80d708a4172806b0036008c1348691070101ae172822900d609a400e8069070238e434b82eb119101ae172868f0dc20ad475682ed1cf1000e74282291cde000c17282f10e1e0bcc1778e391d5a3a84060872507f20ad2001ce6f1d0a08a40028e5d0436348c692824f133e22c41b78e99084a0ecc11b802f0002000c020803d00723a9c7238e2f094a05c40c68193038606f42f184f50d121f4c3e891470c3a00b4269806b098a151432f83f103be0de41d681fc89eb05c411480051cba086c89f837f073e0f4c1f7824d1cf222f48c982a08767001472e86b507663aba212c229000a397416682b7059e38bc73c8eab017646321d9c0051cba1ac48d3436f800a397410d840f0596109475787cd06de3aac3588235046e167c0208ea70d8e179c3f5436f84521f3443380051cba086c6918d250d820dbc11982370b3e1adc356913f1d4e3aa41d984a500a6179c27a84c686df1b040028e5d005e010401e80391d4e391c71784a50bce0dba212c21b0d6a0e4411a424f9cde3a14212824e884f02ec15940dd816204c406e4425921a231c45d8229000a397410d839f10d20eb412686cd0cf619fc3698ea10002001c02f8ead1c72109411b82a5116639e44d08725063a030446d82b507a60fbc74c849106aa11543c4883f0efd109611480051cba0b3416582b71c5e3a6473c80bb07de0c74156424f9cde3a1411480051cba093c1bc837d0f9a3abc33e80051cba1ad41e9821b084a39e41fc83ef1d423a642488391084e08d2212c8c711760a8c150867f000e0942127c8c71cde3a14114802302ea05cc0b88e47049e10941bd86970f9a3abc43582b3000a397410d8395118e22ec73c888305460a943698007016a3ab41268e391a4a302c1928ea1088607e45c1486b800a397415b82b31cf110960028e5d084a19f616582b7181910961e980051cba391c01e821b054639e41fc83ef1d423a642cf8491046622d44c9890b03c61092127c0051cba05c4723803d118e22ec7378e85043619f433f824f04a2001c02f8e3910d60f4c4498e7907f20fbc7508e990b3e0b2c2488239084f22d44c9890b084d224e10d82b7054121ae38880051cba05c4723817302ea008c74282291a4a0dec34486910fa61f443e68eaf072a21ac7558893052a2f045e582b31cf21c5c75683251d42110c0fc8b7290d71c4438a886b11930ad473c4893800a39741ca87111a46349444982b51cf21c5c75687b30f02160c30e870709ea) (q (ReplayFast.packedGroup 6 0xb24c4c7192301261e8f08e6e92ff1acc60a49778cf245324b9c7f32381224e11488928e1f1b3c38742378d6e08da440c2271101239611388e48a8b089c2a2496584e6397a4afc2771ced244e1139190849b087412642a5844a458a128c21d04a1087e10f82a4895f128c25744b1894612c2259c4a30965177e2e385de8adf19bc2b745dd8b8e17722ecc5c70bb107be33981ee908f19c442345758cde15d22b9c66f0ae515b6337856c8ae319bc2b84239843608e2483c913120d23c648988f092a3257c4a8488992be222244ec95f113921ee4c9887a8f7b26843de49179342245a459c9a1116525764d089769253262c49448d1931623424a5c99b1295256e4cd899891db266c476494d934625320b5c9a302d5249e4d1892691d7268c47547c9934e1f224a7c9a7129d23f64d388fc91ab269c46a4911922226224acc91112e5247e488891e9277257449d48af92ba22ba442c95d110921f64ae887c92af261c4d8490f930e243a432c99f10c925564cf897e8f9326343e4468392ca1a0a320c95b0c81254e4ab864092a32564320494f92a619024a6c9550c8117fe4a785fe929725342ff488992a217fa438c94b0bfd05ae444816a801f21c400752198da2094e10e8252a42f0fe41578697055a4856011837e87631f340b983b106f92e5e3158669172d484e0d181f8896f19ac25b490b8cee242a908c813239d239e33c88e6970708a45c1497d844a25f245dc227117545f6113917c8b471b242d14ea584523a9282fc22720bd45b633b916c8f0b089c3c244c1894a1302263c4a5098d1f562e887d4880b089c20241778ba605da120c223048108f6111823c84cf08941334269844a09a2156c22705590996112826484c708941314261844a09822f8c5cd0be117ae2e685ea8bdf17342f74529895214a2261c4a509853a4605c913a898b129426245878cea161a26dc4a709b50ad611382b4855f089c15742b3844e0aca158c2270561162633a85888b0b19d42c2458b8cea162a2c6c6750b19215e33b8856909f19dc42748538cee214a72ec0051cb9000e0018e9086ff08a41bf438184520e021bec22906f90de6114837886f708a41bd513f845244fa0fec67903f907de33c81f683f319e40fc48518cee214242ac67710a946e623391b8981b1fdc606467b844e19ea66fc22719bd483e0d081c683ff19e40ff520d89a21872905c4cf0b621452904c9f90059481e08781d908ea07ee33c81faa40b010c05152038d221c2225bc5cd0fd212da485c7fb121548063f487e7156147fe39d9186a3fb1b5c38551ad8cea133c30e48a3a32e228a4fcc67913f124ae39b8919a35a2462491c95f125513be49184eea36746cc40451fb82060424016423f844608fa8fcc817102a1a8a8fbc5ad0ab147d63a091f4913f244c44f51f58e761a8a8f9c5bb23ad47c61028b84a3df204c24091cea3db470c4098c25040a2e1445a83caa3d7204c8f4c42b12e9479e61c885b187524361b090c091ff243447f51e5901a111475551e3834619e4087816303ee021c04881d50a2d39be33b876b109e214c30b87fd0906044c73748b58cf211fc45a51e18cf21dac088884f0c2e39ba8efc0e70059176e2e385da90df003c4ae886ea3b720648ed45ed8b9a19ac2f651dd813a16ec0b151db88ee473a239c67708e547660e381a70795475e317809d02ca058c05b80f1009e012c28791d58c32071a4a2c95f128924b64d3892ca3a7010c07449f7844e27da8e0c44f2381473e33b91cea3a3171c31181830fba19942ee4b978b9a2e5a465c5cd1195473e3b68852a39b19b43a28832a397197c4198e470e8a14a28e4d06b21020e2c7f445e98cda20ca25bc4b70bd1242623c86771211470e8e18c38a38f3a0c82e826f2019471633c8908a2b719e48ad49358cda20e247bc67111f223dc4af899b126a26ac2b8863b108d470e61d885b1849470612383aa91af262c46b51bf8a3e197a8dec189005946ee3f386a2a3731ff48abc67722ad46de324864b080d247633c891c917f042c0b1447388e622fa8dac57d02492a1e3258643150d46ce8b98996a3630244043802ca353074c8d3c3a907c70f8c8d0c8f5232f268c47f518d808603b2479c9a711e546263b991869293269c4a485fea30f1fdc3fd86a28bdb18b42f65177935a24ce4c58932a2d31d142dc855ea2af204c42851498fe2455a8a0c46108521282756c2e721853aae1b091689d5319e423c915a9d4345e47504ea78ba2197a750c46f080e10241b989629cf3451c0164e6f8b66162a691c4291a45391e39d8817106508fe35f823e9c5f19e47174e398c26186c717c45f22b522ae48988aa9a4b266c47b488f9336223a691c819106d30f640e881b0d45304e025818d004603c2606c5d110361f52605c30521b12f2e2e686690bd92f062e685ec972f12d42f44b938b5a147c2ad4b878b9a17a23e2c7190f661f125c1c17106f102b633b84810eda2152055c0ab002202b25b9c7730ef21a8a558c75f0eca1a8a556c67908ca2a1e0d781f893f3075c08181f691f7244c47d49f78e3e0ac24d2c9a71349260e40c89758cda1d1441c496d83b219e48ad8407035206bc1be496385521a8a4b0c25f078124fe1b0839a89e713cc491c93f1346248a4a0c99b1281247623881af22b524364d189a892171b5442748a992be) (ReplayFast.packedGroup 6 0x4c860be81d1083207a47d4839d041a00e416687ad0d5a178a98acca3262a32da98ecbb507860f2498992fb02fa4b143ee8665254e2e6c5dd91b3033219c442c86e9041a138c5db8a79263a2eb297dd2fb08be2b3a97dcaf10fba47440c18ae3128e2b9c47892faa6331f748e8818308320d849725317859a0b6c7d95313a62e128420783c307924a8498987dd030647444a388f107362b8c1b0842915cd4c5e250840f07860f24950931303061f748e8894711e20e74115839b22e6265c43a92c5262e1fc40cc924b24d60d8410680730dd20a5498c842926414c9637b807f264721f44b85321997a2a74338885909c632e498fccb3263b4964912c5bb24494c6698c91411746455c30d87fb25fa07f40848268a6332a7498d8a78a62f128420783c307924a8498981830fba47444a388f1073a227c332931717364c6c98c9308a637207c71c8850a633103c64981d1263207a28b1c35d0d62458c46e5319a2ae204c30d8853183e239c97e82cd05821e147cc5317a3a2251c44f81830cca1f7420792a723664af43748429183e324c0e881e92612036c92c8c9ea6274c4c6518af1262a10a465b531583324a5c6825313a2ae10a43fb837b15e2455c30d817d176a328c65b92e11f7211045b392fd18bd4c462be85c0a61f02ec8c6530d8a3615c2985c3351e094c261068a98a60f2bec42c8af6a4ef2aec42c8abe96cf083455c4af3a2ae204c3fb883724ee20e2566caf316ce06045664af382fa060c579521d835a4872982c10f03f546863f98361234125463338950a6070d8422183e322914c0622f84a0a5e3204c9784aff8332065c57f52ff889e3f2a97ec469021e07f294fc809253e0e6a97dc36108320e6a97cc64b0c9211b492292f788da214255bc6710cde2ada97ac46903f94bce3b687baa367188c8d985dca5e320dc24f9156a5df04740fd5149833a4522976c6970e914bae294865ea5d303f47af453d8cc612b429e514988864522973c5dd25cb4a741cd52e39e260b0484b52e1996e0d8465152df85323fec84582cd1df1254628d8950a5bb110414c909aa5b71c142dd8510a5b34284402909ca5a74b4c96d92d921120b5c77952db856e0b341658ef6a5b30afc1608f04a5a74b4c8058ed3058a3fd2969d2d31da20b447fc52d7856e0b3c16590aaa5ab0afc16190d6a5a70aec15c8ed6a5a30adc1668f00a59f1a443f552cd80a22e66364914297134b345c4845308922e625c4cb890896310a966d2cb088a11445c552cb889a11042278ba4a59316c4643499d99461f7463544e38b8e137c49e894722e6252443a89970376138c40445f38226058a26fc5c70be6177c96481bb111a21d44a4899d09bd4b2627084eb1292265440452c790b232e2962c6230c522bc2282c6630bb913de28284f70c391b5e36c86d70c3924fe20b893ea5871b243f552af95ee4abc5db52c1a51a47e295fcca7257b32a442c8ca4a51b1aec94652bb86c22a6295cc74501d94ade73287c0a56b1b148a152b395c62e6c1038a98a5632e8c5738207153923ee47d8946a55f081c55d52ad9916216464752ab952e2e541038adea54b4a9455e52a9895a176a953c7ef0fe232a2952caf9040e2ee2951c01305614a861e48190a53f23c44ce529d928a23ba94dc44522914a660cc929786c211143f991a1a3ca46841d45193a326236a94ac4cf0b5e14520cac66d0e8a15620c8c195002a0642949d1cd18594a4600980a4a51f253c44a45358c4214d2065c0d5019612bc48f800e91cb0304472528d8d7220d2945c11d0b194a26392831705614a1e05d82b0a50b16ac2c452838952197a26fc4df10114a063e68406a4ff1dac2c25111895a444293ec61b03fd49ee42c8c3aa4f301348a147038dfa1c0c35152778d821faa93ac6c124e71c643515271923e22e23b8c7770ee21a8a937cbc1170e20cc0c5926d8d861312935c7f11011487e26d861c8a7b176490f853c924b253c4925269902619ac3168bc12402213c30d91ff038e499e14987baa4cb02dc0745263903e215a930c4cf0b09497e8af91f9106514e631d8538a4bb0c748bd51ff8e8247fa92dc6070c36071a92cc7450b721f0a92bc04f0985267e266899ea4ab04340165253822a046401642a580d20a928b5c5ab22d50dce1b987d48d971b2c8d152518956176a927c7190e91493623f81f889e712b433184f30bb5492e0cc81baa493013c2625247816e03b2922c61b03f1490e32c856084b7096c3ff86e6a48311e491e523f803a063291ec81f10a148ee49988a6a473032429e5237809603a23b0d15f0a421562292c5250ec2161291ac1d903fd48ce011818ca463006c052522fa2ea1604294522d899e161a915c5230ab548a6266856ea44f148432f5225813e1c140b281630a22013c911c0b701e1262e0d8898aa443013c07851779052197a2b6d1770ad914d625685db0a6a487e494894289df198c25684ef0bb548760d4802ca43707dc0ec8484a3c31b1c26251c18a3e16122f1d13d0bc60d728c8c51b0add46060d48176a2c7338c89e514d9026214a73bc86f0d0539be3fe88509cbf1af4262488b817603c2432c8651115305639282b2936301543659142934f1dac4d1c813109d2686900884e933f146c2b6499b80a613124ccc53f0cbd264e4c487c0931b011402485ea8bdf01442f7498b8356)))) (q (q (ReplayFast.packedGroup 6 0x1fdc2f584b9097e12f455885bca53706643aa880d11ee211c1d589a9048a465c73383e5036e0b9c7d5525182ba024c28b51898206462228bc4df03fa07ec0d68516a497137c97e810f035a07ec0ae81d7012600b27e7c4df152e0634009804500a205740878c3f23123f3a91cc44f0882323c98d8c6ea313043c21482ac9f9f3f3c7edc42918dd3f3e22092df182d3f2e8c388549f8b0414085802c9e8b024c044802c9e87013495a4e39972a08045994d83816e048a579cc3d135f21448c4885290eb26c414a48618d120dea2eec81f08c22142279c09f02c5132e1e4809909962b7a271c4292601132e04c8b3301320f2464692c5191219940bf84f304022e5426589a9134a45cc92885dc899713cc04c8c89078631ac0cc8c8d0fe2171c1e492c510ea177427191ef191e19c44a48e39099611a4435810f18fa07ec266865b190e1dbc2c645dd82fe199449e85dd0bb608343eb8a9710d631f42568c850cda1d148e685b90a3319642ac44e3813230fc2798c8902fe19941e18c6b033232343f885c707924b1495088f309c6323c3388fc5089e252464383a90756132c1af886108be31bc0e8880d129e211c28c874b0b0a16cc71c48619f560b9c17882f31f3e3d144238fcb0182202c3c284291e85138e2798789013232240bf83c318d6066464687f107924b1450f8a1d2542123c135883f1026450423692f710a631bc3fb91ff08822ac449f8d8307561a9438087d7049621847e384e3135e002c37b4875991205fc3328199143e287425585db127a251c4798875037608340398a9715e6043c0888c3f190e3f14647881308da4bdc4298e410ff61fdc3af86c70d453f163aa844f108e0ea4405880d06be31bc214845f1e8707642034af382c605742a585bb24ad13ce04c8c8d15e613cc1008b952536287c50e8e41255939360ec81fa9c83204c49f92f710a61c64361918689e702647208c8515e6322c644817f0cca32341e18c6b0fe20f2496292a1041a080454b8b951c9a492c7a18c7d095a167427985db1f5a3f3c03989430b7a24a4088815d0f4e48e27a1c09f1e8611a497e810f0c3646040b1915705121bf42d8832f064e1c943be4f43813e026464583c318d632349508c3f1fb60a3c7e286090c32186c28785b1190e1d3494d91571e853f166458e2f18de110494e81630222321c2c9929b1f894a764fc8a1f143a4a6c26f81fd0212055c02b802ca53711b49564fdb987e322c28891810b6238bc6438c6f0e9a11047ed8fc708da1e0a925c099100a32328c0c6090c32144a7a1cc8f187e1e0c97f4e4da3661eb47da4af38132322c644817f0cca0f0c6358c8d0fe24a843eb91b304024ab43d6879f172a11b497c8fb3105a2bca720c099191632240bf8665078631ac64687f11c821f5c8d9820d0dd21bb454b8c7d013e16dc2884e41943e28744b64e39841a2a5a4b6c66d255a204c97888330ff61fdc8af49458ab219648e6493f90264be4419410d89ae04342c348fb859e3fea450c6970fd521ae04f92da89bf07540d481f881a31e1c22787551f9502660688b6b01a22d941e492c501a20f0c3ee929b0302026426f886b10322ce45848aff0fe219cc10384e314da2d4c8a08b6d10b22da44ba922490d70f0c06883c9258a4a6c04c81810fba2cfc59c8b0915fe1fc43399149159a081c27188f501ea29b45a99173013e14140b185b716b5137e2148b3909be2cfa318c5bb02c90d4e23084a0813303441e18b39253606043ee83c9258a034495087f103320d4c59f89cb1392076471c8e2f08be23ec40c842903f606b48ab896d080e10245b687cd018219c47e6802d09c6113c5a98b2d0132043c7268fb50bbf0534536435387a64a6c0cc818107924b1406892a1078609ac26f83530fba19842ee893d11e64be445044df86c20f4c0cc87f103021f742e3840f093e4a7c1cd8b1d0dd223a4477893f11e621ac4a286311142492c26f85df1292455c0398b530956132c303851286a727244e5836107a64a747d38353028e04ec0a68ec11e86390405b804300c200b458dc1d523010d4e0f5848f042e2c6c1a9529d86f61f4c3e6883686a70d842478fa71f6e105c1a9835d088221647dc846d16d94a6e1e480d11595468684c82b721812b36221819d2292074c47c88a903dd23ee0d48e2e91432ce45b6929b167d03461e18acd0792034447d9141254e072c950820115f62bc4571845123a2060c0ce893d0852228447984a103de0eac22e8adb05e23ea42118ad891f708045788ae315ce474447d9148959b0f24068862584022be2068d2a107920f0c97d8acd01a24c4c207849f1772329c68186650c4a10a461c8cbb06c224fc3eb929d072e4c548d084451a154c56214915710264be4429861b0fee20cc38c81f906f610147d382b71f354a760e88a4d14a223a447788fd113a47940f48d0b01b6455c40992f910a633d43fd87f71066457638c915c927f177494e893ea6274bec5dc83c325f60344250842d08da117c65391a19a1606648d08cba81a34bec1e48af88197034406552fb87920f0c98992fb262a11b42308bb502fa1f748e8894711e22e8c20c839b263b0d845cd531587860f2498992fb02fa127c96292a1091e09ac98e845f262a1f7433291d1128e4a9c478889f23661ba49908c93197a06643388859041a138c65c931f1539) (ReplayFast.packedGroup 6 0x4574500888f13fd271616082bb201126ce418882d0c0e12945c38193142e26cc44789c4936727c44e380d31365285e76a8f031e363c5c76082b7100a0e5460d4a158e32090c07481df268207f2505c0290056461a4e1c61b0c0e220c07780f10122071a04cc4a10996494440988530e3245048ab861b11ce0acc0fe84df13860264504cef5210e0b347fb49fd8942132c928881310a61c648a091570c36239c15981fd09be20b48dc8ca10e92064c3b687b313fa282444789c29413282c8c38a15143227bc96e8a089417285c50d89f125ba282a4ffca1f143a461a4fed0a11fee3e6c96c83951919270e26f84a1105a27148d9801713fa28149a189c2938b00644ff8a07138a4d0e0c987dd03063efa8d9c4cb177e455c3f691ff163a30e46198c370fba19940c186ef23654d0697e81110f014cfe3ee91b29c83455c3038831105a2e1c2528a011c81223e14b8831105a181c04c88f5111e2e1c69dc5551105026604c8d3b05820aec16490092196494636283669a77026469d8f03131e402416190cb105a43341ca8fa71aef012c0c94d3ba3720f3c3fb82bd056e34ec49f92c3204534ee30d86070e3235dc36287471daa220c69d80ee9aef186c30383671daa32840c992651a7705540e34ca1802e00648c348f599423bd478182b7057a3b5447a8f189943328416082bb0592402447a90ca9943421c16a82cd213e3fdc47ac6c5263e450a1d4c19d03a6110c86183a91e2a0aec2b9c8f5232e0f7a1edc3d30cd6307c5128a2703a2103c0be866701b64cf444a82011736137c1bc93091c7215cc1ed8013188a0ab414c8f9b00963bd21edcc1f144a289c1e98e390ae6004c62282ad05320f6c650811103fa4944304857087b719bc28d8d3b009635dc1ed8f9e9a7734ec77c83db87b6253a99ec66701b607a2152c6e105494cee5168a272532272a99cc50d0526143a99bc18d005a4cd625285eaa5f3204c33592f9266719ac3a093318fd220ca997cf27100a3c82996c85310aa1fec61e52958e0a4a5231ac46d1c71046e31a894a822f046c08b802ca657013c9235329817603aa993c7c30afa1eea990c0510be14c7e02880550bd54c5634986990f014c4e13487fb0dc2215a97fc093052a01340b252fb8ed616cc3e049a1a40226843df52f9a592127c96fc839134220da96dc5b50e8a1f0a964c813258b455c429875f230d4a7e0fe865b0c3216328fdcb8723f62f0294dc8390df61c048fc524b86f61f4c3e88850a3f7014c0c651898cd6455c409860710a62f043b987e9230d42c612c86e68ae715cc71c4e03919209a26f3c5c30b82232e31588ca9b0f1c742944d678c56145247bc2b10e4a1c7c3df488f8cd64bc43038bc083eb32341e48adf11ee07d48c48a9701262ccc1008b95111e321407381650b72361a447c4cb143a287c0fa83c915be23dc8c48a97166608045ca8573187e024c64683c318d6359c0b2888f0b76361e85892ac9acf132c50e8a1f03ea0f2456f88f723122a5c5998201172a15cc61f8093078631ac0cc8c8d0fe218a4025804f1ace361c63e862b1f9d359e4478d67259115ce234810f25fa07ec2b9924a9b0f058c0b280f50222012c643866f099a146c2c88e030ade078c4988d871295223e63e81990fe218a42c7888f190e19bc266851b1ace057407a856f1262252c31b8de7191e42c623684a09bcf113c2b64d678fe2012c02781571f9e305c59986670c1242c471781f7085a11b463781c9191e106c6b3488f8b664ab4236811103fa07ec0ae85738c12192c2b8c04b009e17aa0fac3c915be0f0c6358c8d0fe218a46f39189152e47ec2168b3304022e5422f846908da31bc61f8c8f101a07d40ae8161013e163c63e8571190a15b464385b3255915b63aa84cd0a3615b442345718b724ab20fac42d0332287c50e80f50212044408181f503e6321c0168755108e26ac4d6888f1a4a24cc1d4835f02ee05e40dd807302ca163c2b885730a36133464285b718f915c62c785710ade1d342668c8b0b7631f28fdc3c915be287c50e8b3304022e5471cc4df23f5379e1e48adf25360f2456f8de718de117c71c4de79bce2ccc20d8c16a47339cc0db8f989343204c8ff89a09bcf0f2456f9239253e10b447b83c915be0f0c6358199191a1fc45998201172a11b422f8469191e31bc61f880d03a24b146f392ad108e1d2c96d87550b66321a96dc16305261f026f3c9a91356465c69283e507560b9c17e8f5e9acf203433887550a36211c4d49197129a0f946b382eb1bcd4b160e8880d085a04446438755108e26a48cb83e525430a6460b4e038a3616442668e030ade24cc2ff529f87922b7c94dd29b1c714a7635c8294a537287c50e84df0a2e02dc016810924732a5c8c4c20d166523de1e48adf078631ac50f8a1d0996127c5998201041a2e5454b84df11ee46248fdd1fb0a2d4626025804f1f9e42c660b80e7190a004c304862b22b64bf40fe8c7d18de0ab461f811102ae110414c8c870b2242c27e7c66b0bd523de24f83c915be2ccc1008b9509be083454b840f078631ac0cc8c8d0fe2287c50e84cb1f9e492c61f923924a203d4084811102064624643802d012605942c7929b03f2186c8ab8c8f0eaa23dc1d582451cce06dc7d582e71f3d4a6e2c78c872472287c50e864b039219740ec8c6f2536323c42992f70c0e)) (q (ReplayFast.packedGroup 6 0x46e43af83c9099619ac9998a0b194206342f584a5144a461a2b9c57303ea15cc50a89f30132455c21487fb1026214c8dc8677127e098c50d89e107422cec4e149e3a0c60b0c7f149c38c1a0f3c8248a051fc20b3c16690551dca20b4418914720ae270c402874507ae414a4f0c81310a610a449f8a1b2372455c3fd82630ae628543fb860d0cee2dfc5d883cf211628147fd826d059e0b344f189e121663be4418915d228e270a5d8c429167628525bfca1b209e2cee61f829918dd286e39282ae93ff2a5c4b6c203172924fe2b991571026214c3b691b9085202644f98a1519162f441a386ef143e31bc50e877313fe0f3c50d8b3b0d721aec4b6893f190a2e54398844321bd2cee83083a121b9286e3fd861b1026214c152866103fa0f5c5ca844321b928662b88164932f08b48068275206915ce04c8361142a27cc8ab86070852103c3fd860d0c36204c42991b90cee28ac59f8a2d0ae60f242658ae70cd6223c314820d02fa08043af91750e322a745d181c9106607f471c87d7054a15c44c6931f02ca0a54374916124d616dc4cb8cb5112e4cf22b9c42901320d8450a8be5045a15ca50bc203174515ce214915717ca28544f980990ff646e41e78a05142e098c62682470ae5285e5f28a2d1456204c429876d0ee632e48c383470dde403480983a10d7219847f1488f8cd6204c8c387e9111e20ca50ac429184602648dc89f5183d27f613b8fe293eb0d8460b49f3a37210a41d4809893e30cc47fa48f5966a2d041b08b3a8ae70cc47f143a9991a32ec1b08ca68133455c8dc84292496103c3f6860d0c36204c429867701320a5c66f87250566109c15784050026239c3b6865f0cd620c4417866d099608f42b988f513e227cc65d83a9194d27ce5bf89f3176127c66558cbf07522ef247ac8f513e227d45db8b7d13e62eba4fac23317ca32e465a89f3868e1cc486549f197be2674116902491eb2e5463783a918d515ce61c8c17170a308c60f823383a645242218572813308cc04c91570c0e46e4214924b102627c4265866b10661fa461c873524f223d24f8c2330132455c8dc842924960f3c5028c390e6b1cd44f890cb056e408a4f8c2bd058640224f7c02303251cd684f9087059e3fda330c7fb0c36181c409822504c6099c3b98011003a00840328735230d08ce04c91570ff6186c303881310a646e41198661044a098c1338773002200740108065230e0f3c39ac1c7032619ac9984661846602648dc84292496455c4f78a050cc23fdc84f908720960b3c4f84661a2ae28148dc84292496204c42989c70cc2432c8379023056e27c2330ca050ff6204c24789fd0cc227d439a89f30e1a1c2404e86bb106619b407789b3186d27d650b89f513e61e9c38685090f4a431a330ca050cc2285c50c82c3177d19863f68a050c0e186c0e38a1502f21cd44f9870d0e1212dc35d81931066008c330866d138626cc50d4a1582f2012c0c589b3177e28544f987090d7620cc3308a19143730d499f8c189433285c3d3905904de39fa50bc7a7201128563778734940b186c303823d008e01440e349fd8eda27f41618c0e93fb402415e8c0e8e6b1c5435389f520123f9415e82750e6927d61618bbf04f609c482c49f3a19241b481082bd13e309b45df49ef846646e41e742338132455c30391b90852492c40988530792132c33588330fd208cc84d909f210e27c482582ef13de23d4167857122863fda4f8c281054a3fdc7ac82cf05ea27ba119d1b91026214c214924b22ae026430d84cb0cd620cc3f483c904660b944e38225054a4c4c0fe801d0036183433b89f103be45d24e3c9c705d20bec82c49c7a1860b9c8354233a372204c42984292496455c3038099099619ac41987e90792183433b89c713de23d48a38233141e27c434c857113e6430c15e910493e738e45c78c45088631324f8c6071942282c8c38021266d08ce33b860d228e186c30392fd0ee6328450580f1031a077c11985ea93df1fa433586071402303c3b98ca11416461c0c6933493a7451c2b880e8938f46e440988530852492c8ab86070132132c33588330fd20f244e287731942282c0c685eb094a46240128a0101d223d24e2ca93165a083456d4099a2ae46e4214924b0ff6204c4298719105a20c404c89c525b21ecc4e383d6938b492c38c87fb138a271e1e4888f099527169288ff7138a1ecc843909d04f630124e2c3d7213a421c13d87ad1811223e303888e813320c4416881310a61c648ab860701320f24265888fa3f62e1c3618a0a813320c48dc84292496455c3fd87f70c1a204c429867724a2223c0128027228e45748ff89b30131223e92891b9079e20c440988530e3210a492591570c1a19dc44789c3136602643b587410a52282c32f81df1c8227f24d9c9c51daa0adc78140999026214c38c87490d7249448dc842924962efc4d98c17105a20c48ab86071026214c38c87490d862e1c8dc8429249602645c28c230886307a4d9d0c3203a09ec881488fa4a220c4416881310a61c648dc84292496455c3fd87f70c1a186c3038677239a1d1c3848ca11416285444781df0cbe150c254851f170e45743c08193044a285c19389c501ea27bc4fa89d3140a2b344f9488f8cee204c42991570c3618343fd8429105a473438c87471942282c50a91b924961fdc0fe93411366) (q (ReplayFast.packedGroup 6 0xb2c6f74d818ed21d8c3514c979b0238542eb8e00989300649c94bab8a06156a5cec1ed17552e2633b8679171231245ce92cb088e325a9cbc011002604a29cacc6518c621646304b9d8cee19e462492cb17122e729c9c6e70d454e4605d89f6a71f36746fc82c31b9d4e3610289da92bf08744af4df58c2a180c0e34c5198a237d29c5c68f05614e260ad80e8a70f089c159869900594e1615b8da4a707005c0784e0f9c1e37ac1678da4a70301348d5537f81760ab29bec6bf009a09029bdc20f159d4de65c2820915b14dde33c91f1a3e22c729bac3b526e71b6c13153719b8e2efc6a4d36f1a8635241658d34a6df4dbc6ce82d11b494dbe16682d71bd54db635d870aa6d71afc1489369808e09026b0c28b1ac14cc634787489b5b0aec9984c278a66309a694c313094131466288d2904f236b2628c27b18a14d9e19386e10ef94d9603293638dc2099a9b0c509014d4d561008aea9beb367468e827d1be936fe36d82669b230194030832a81bb078406e4d618db6345e032826699631c5410f4b9f8cf210cc658845308922e7a658c6770cf22eac2238cb09a2b4d846b04c5184fe34525c8c6e104c510ee0348260886710ec2194b8b971636fc68e826f1b392e2e5c5826d04e634525c5cd1704f2364221fc7130e6d10ce33b86790866314421f8b8a886719dc33c8433086a2e42624c6770cf22e245c8935518914d8633c8ca09b8736946f5826d1b854d7e03282649bc701941304d639ac6378a9a8c6db04c9371e9a8935f1b2209ec6e3535f84ea09b46d653519b3a37d41388dbe9c371b541324b7596ea2e042268be296eb114c2278b749b8b01242624d6f9ade35b66b682f71b8935b66b68dee9adf35bc70d82f51bf531661088a789897082c1028a6c971b19dc33c8c4b171a112c62c50b580ba4d426e2c2e506160c1c6b290b51b7d35b617282f905e635b485a8dc4974b1b84132443b8cee19e421e843b08622e92129c05d04a5378e6f182eb1add4d3618b934ca6bb1c5c10f535b8f2e36ee36786f69ac719d433c82e505da0bcc17c8dbb1ac601a405b8128a6b30c7c094535780be0c249a85355888631429a9cbc51792112c5b853518da609425c4c6770cf22e229a7ca77040229a29a6c6750cee1c943708786a69719d433b87250daa1e1a9a4c0c10f094d1e12893458dee44c64ac88c4a1f343e4589820115a943e633c8b7ca17f1b844be50b58cea19e4060806902510e9e1d390e3212e0c0c87c43a7874e44c417690b4874f0ba417b90be874b0e9c2fe83a4a687030418a82b0a68300cc89e533780de01a42c34cef99de1cda998c0b326614cd627f918ea6631c5c17683572326087a8cdc05f23354c4e18e82b0a3371b44178835723360942984c07f123e21fa982c46926094b8630d884f10a21b8419083bd04d1491e0218155248d33762c9859719b94b763b384d50b094b6625d85588a7b188429e51b382de02fc0165189835e11940fe515d8fe21bcc40451498c5a02440c581c6a27f3c1480582db21ad443602486bd0a061312864c71f20df1b143a4506d809a03c2312cbb90c4a2daa82cc24720c1412e335866d2345271e11382250452271c84d904b05de421a734c017004a19b40784b558d861b1c41a4b1196aa1bbc58846ed962a1bb45884bd397a61bb45e649fd93fa09ec13a827f1c9d27f64fe827d04e239a24fec9fd1ca5415e16b82711dcd414e80c82d71e25413e81a90a9205a0adc86a5035a06a0ae41659000a06b404c15f90909fbf1c949434f599eb240b479082cd21a93d667ac8f0d05963b727acc2d705a2404a720cf17227e3b2265fc66d0e8e20e2655c045015132860f68b8e986b19ac2654c2184e209d48054b198f660f5a544ca89163203546104c1b83be197a60cc01f0042461a5f0c6c5194209025d8cbb117c240dc169902697c30b2c167910c9763403486f82d9219d2cf602391aa954b09c413a900c95370c5c1314a05940a036c0698a9a94cf1f745f04a15a51a1c22502ca6701ae2cf24f9c4cb079d026604c84a0938707d41e7499d802e03a249fc725084d198616a90b28ae71c643628ca122850f6e33587e9154a2e1a04cd1b90ae631ac1ed8573142a46e404c822d17bd02668dc881310a6455c214809913e615cc20786610e3220b44188607144a289c8c386c3170e267460c4661a372204c42991570c1a10a404c89f3142a15cc1ed83cf140a24fc2078661176220cc3eb8a25144e30643f491870ee631144e18c9298332ce49708be1a3a2060c5eec94711e20e724e1d15707b646e41e78a05142a27cc3fd88130cee0a647fa8ffb05de270a5dec29913e12ec68dc91571026214c1ed83cf0c1a10a404c89f3142a15cc502893f0cd620bc4ce8b7fa00e411c15e9018927f204c33b87250566109c50d888f0026008c3b6866b106220bc3368193127e26744f0cee3208e0b5480c493f87120e2c1168fdf17c21cc45ee488f99be1c94202865e87b715cc50a9157085246e449f83db0792132c4098853194a28945138c93111e1c943b98c4505320cdc84543dba372455c2b981f5127e285404c84290c36204c42983c9099619ac6528a2515c6289c6498b3902fa223c1ec83db0e461c643928773193e311422383371736424c7cc81fd0f4a4c244bb8053211e055c2b0493f8ae6455c303881310a6) (ReplayFast.packedGroup 6 0x16e42ae544f8ffa11f442844bb897617c2a26c01d03bd512e034811e8bb312b42ec899ea89312e44c68571263e015a4cfc591133d511e305865ea88b08241028acaa887245c4c05441851a263aa1fc0b702c9215e3b68856a87b15ec30e543b8b761f0a1a7cb0d069e2992a13c20915951766a1386230cc6176294ac0a1252948363ff920c89831b0c2605439901a4b52a1bc965177d50d63948528a8671a143c0406b894e01aa42bc7fd08fa215aa18c7fd109d50be35c870690ef257c02e8876869750bc19f834b181d50be6308333186d50b63f48741107550ae23e9210a477164c07e81ef24764c32a14c09f0a29509e4998942a84b0a34a11c1650afa0572a10c04d27d9507e464826696231a4c34e88011621507636b8706a0c31a4c253869909524182346c68d0d2a1c22a0dc1130b79506605b8061023d18c604e86308d97015436554178f6a213aa0ac90b14290a8634382a0a827014412054118a121c322f9c5b10be5503e02892b4a81b02dc08f540b82e20dfaa04c26104c601b446454078e620d3406b8f0e8d03031c15a44d389a61a02976c68925d9501666f865ea8071c7c1595401a802112c2218ca8a80332f42288c92a7ff1e243778bd29cbf13f472f53fd8af2197a047c4d3011e144a737c4671cdd4fee363804f23454fe63fe8854a7ef180c32f53f584aa0c9a9f9c6c10d8617c29f8c71f055d4fbe3a5832ea4ab041c92a53ed8d9209029f5d3eb0896114c62653eb997a111c63253e9902620e29f3c0c1065d4f96230916c895712ac43553e380ca029a9f0c5890b1a133c2e248a18d0e22829efc46b01314f7614c83e4a7b726340e3530d8e9a4c329ecc0110026047a29cc6330a714f5e1bf83c0a7ab40542e59092a7a70acc34391429623129c2e7861c8ddb2c4437986eca41f19dc2e6866b1026451a897c62d0312483a881cc4b16113f1e8818fc7071a44ba9e8c6070c361ff48a853bd8eda4ef42d04bdd8c02183c0e34b7f96fe2f7416782b721792f7687b82c3212d14165ee8504a79f3c4c2eb8ebea79b4f3416a82bb216d4f3687382c921194f2e343868f0e154f260d08176a78f069403853c58b6617ca9e1d25106ce1b2441953c19d963ae41678ebe8cc30aec33053bf99be0cb43b787630a51475630291d4a77b1f043df86b923f94eee0308043014d1686409876d109d021631781c701420f2a041c5a10b262aca000c08300020212046c1a5011a071a9d6c47522b548b62d8922ca73f1ff43fb837ca6ab06bc23d81fca553198c954531b8d2a0894113869b0efa0ca2981c21314d94b86567820b14bd466e085808902b92a2613a919a940b2814544423386c208ca96ac1d3260513be31084ee973f08149aa4b8d973e2e320d4c1a903ed1f2623c931a8b970adc96a416b8b9605aa2e4c5c90f912e7e1728b9e96331b5458c4a9b8dc22a6a926c06d25c141b605d906c846f06bc926421b843608da2a2c3170a89336e1148cda9c5f068c71744b78c5612da340c5cd0d0148be32f80c3245d4c560ec81f6a26b027c2de49b581b626d2899d13321d21e4489a50618efe1632738c65d107101ee34e8693262a01ec1e28e71037e173c0e284a72772026c4f5868b013a1c2c00c82410042099c6e3861d100212844268a51273e289a4e6d3a1139901ee34e868b262a39c43498019005641840c9807aa0c31294335862d038217aa738d31507924ee498a80190d261a2c01089eb1ce209047f6870b12ca0f141334fed8b764eb2738c9eb262a0064349868b00421c241e28267048225964fe906112ca3fb413c8e70a773272c10189b8a76f1ee40ad89fd209d392600c802701d203c40cac5b903290fee1fd865e80f7287c03d8e48a677227c0f44e49943e272c52181830032280c8a18a43143e29443f587dd1f1a08b426589ea80f7272c21484a5003212a42e7802b004e008433585eb0be2294430186070c5a18ac41389bd146e197c0be81df25ee295499d83c313d61c2c05486f300f639229dac46309414ece9ce84a0a763206441c53a38ffa4e8a9d7c5ab032b12942548194a75b129425393ab813a18bc28753a98b664e929d3c4a5095219b43a28560a223164488853a58952129c93f506193fa3a1c809826f20c14e8e0d3861ca7431a8c60d8a50a71b26f410789caa70b4e344e55315937a08044e5505188ba128260dc02710be216452a8a35013211b4235846113b60ad45088c1b270a4e8260dc85914aa217c51a809908d6284401091b904d211b44ed87890952129c98a93a101ea03dc2c389b90b5a16c451d8a37013211842358a1108da204c33b84a50952173c015802720a212b4521866b18354e8642c8a5510be28d404c846d13b646e4513819d08c228b40e9842d03de22946928acd0fe211ac50881f50756091c4f5539f81321184516846b142211b44ed9385159a287a9c2c4a9094e03d407e858d147d149e08385270b0d4c4e3a586e90f750f8623b923c87bf0f8431f83de9bf71b5439086a29acb030439293129ac7358c6e78dfb060a35926ead39f270a37541658d94a70b0ae49c2539f9bd6367415f8dcea73b02ec4fb845d0cf54e6e00d80e8a733080458e5393963a2e14965c20115b13856008801b01d9383e7078e1505960b646fc4e159b3a0b4c6d84e01868a2a7a264c04f0d8613226fecda91bfa))))) (q (q (q (ReplayFast.packedGroup 6 0x316687f8c59175143fe8818b00a037006c00980a69f873f0c81281e103c63ba41368f049f873f0c75c81e51efd3f0e7e181e51f5209b47c94fc39d7e09b475d4391a03643fc7e1839107063efa812c1e103c63b5a80dd4fd204a40cc1c6901aa04b0e141c99024a9fb3df47bf83871f193f0e87f8fb707163f0a87fc395071e0e2487f54fb8036004c051443f8f2210faa7cd0d1205209b483a54f78f1e10faa7ac1c50a1602aaa79c6b5072a00f411c421f80260902003c251000e087aa78d32b248e143aa77c65d03fd53b635e870aa5df11a497754eb88da0262a68c1110b6653428d3c7f3033a074c20b880d06c2469aa74c76f0f7d51c60308d82a45705640ea81f6834b069408481f680d702743178669096a232c2db94710a1e062403580e52455539e52f821115d5539654b821118f125fe2eb87c712fd538e409922f109d53861d68378a5772a7495d8a96a5c34b8457540ed804e006407654df804a005c07654dd8d8e4922459c0411166245c10d8731095d217666a8d0710ba342aa6dccd329b3216c42f8d08a9af1b5c50a408d802200740c9808ca6770d8420c824720d14a8699d894682e70de45c18173038d45f65dc8bb710b22eea832c16f03bd31fe5668be498e71fac41a4c6d8e122592620c0c10569307623c81d9247a45b430d8d6503fd2f5e35f8240862331fc1e28311182e068c0fc865d0c96137c7178c1d143e28746378c6b166611140fa8bd127863104806905d17ae09bc97e92531d062a5c02180d31e0d31061988345187e4bf454b4c1d8132323a5ebcc6b187e091c5e8431188da11a42168c7f01ea0f147178c730e960c44636846908da310460e824703ea2f5a60ece2f08d211b40fa8c1d17ad0c463f78c6f18d630fc4068847135a235c83292a1062141961238dbd83ea2f42639c46d255a11a463f83c51c5e068c33c81f5093e31cc6378c6b187e2f4412394d720ca36f43aa8c8729b245f49509048a9b320d43dd87bf251a16bc38586910dae18b43f554d78662305a639cc6d17ae31041238c1d988231cc60e8299066241249ffc0c1055931fe1e28c7f03ea4ffaa6ac5d30b9a064a8bbc83122ed4ffe03482a5034619e413382610db64bf418f811d0f821eec0fc8657119218bc3a285be98ff0f1415281a329aa0c7c0fc865d10a64ab25e9d3ff17a61bcc63f54d580d20f140fa8260a7b718b40c593daa9a71f341bd54d1834627e40fb816303aa46c2a67c1d3033a110c0f754cd902622d28ddc66b266646ec419513f8d56257c257891711791ef635b88b3122e1ef411c4f61a27e3d8293ed22f24f94f9e15793e7056551263159448a9971c9c15954c9882e0d84116901aa98f1c7c38d840889af16142c484d7023d037e00d8264816314cc05880dea98b017c1788250a27f531489f82cb059a3c8a89fd4c51e1e0b5c89f54c585b20b6c1678f049ec353147b08ed305ba44fa7b0c2d31ec1531680a8edf05a240baa61c8c9243d530622e846f079952fe39382ae90cb36043dd418590ca0612a5ec66b102620ca4e1c16f031918e64e183cc8c6f18e40f741278c7e18dc09381eea977068c0fe54b9903e213aa14c3b5285152de04087bd830212c2066c4a3117a230c48b87bd10fa12bc066807ea96b005400983ef05661a5c1bf54b380621a9c29994b189d612baa14c31f05020982986c729056127ce4f983cc8b27164c9865303841e4c0a8aec62722b94eee2148982a39f11ac8e7437183b60dc2954c5bb2851188631092a8971b05549dd408d8c5e0232219c433171906a60ea81a88d031ca434051cba506472a4e9c5cd13a549be335926ea0af0b2c82b456d8b2215b260dc69318351cae290872aa95f1d0c3e1526388ee498a7b0c2d51dad12ee5cc84bb22853ade75b81431ec152b62e985d106f952562d6815e9be337c432f54478042009c253811f0b0d470633a851f0b56511c8e04ea188de525475054ab8dba2002a52c6ff294952a60269328a94f18241e054a58df21a8a941c5cf2505170e36f87808abb15842ae851f0b85528e3a285b50ab152862e887ea86e30dc49e4549f822616b4a4ec51f0b11526e12b93c6a50b147c94251bf8cea46faa4cc4bd0bd5525e2a885470b09525612f832ea4c3245c4b545a98a3e16a4930549388ee26ba753c6a322f23a9a233c7fd08ce215293fc51f0b5649faa48c839106e1d043f551698cda45a2a47c41b195947ae23991ea9cf3183c0d28e78a91b044c196548b89aa1872a44c4232679521e207933d18495216409933324022ac66068ab092c311bc4b05483902625d2a36c0c928d9520600b802903192e5e40989868ec3451c078470390264ccc96246fd8cda16dc04f8b97096a1f9c28886fd0ec21c0aa3fcbc10be218ac8c7547d8d86468aa3dc0330d6208e2a3cc17100a2064a038c4d900e151de48888c4a3c317ac8f08bc0a8eb014411e498192ba2602a39c105228e0572a38c62f03165122a37c229044a0f02a36c15d02ca03d42c7856ea8d71d142dc87be86e71f9c1b9546984e642d2201c229044e100aa33c3b510a15196086800889e313342c884f0a8c701a41335461a25e00b2a2fc6c30d822e1aa14c6170c0e1c14a14545d833a07baa2dc09b02c9516638f8404a8af0d7c1cd545581260572a29c0610059145631785b70a29495e2a59256a8a3) (ReplayFast.packedGroup 6 0xe92733d213079d30c61318b910ff6268a4b9c97316392b6661d8c232872305a4fec1fd03f6186c32e92f692ef098c21d82610d26004428b497392ee1b1c8f68075177e30cc2e6866b12e6127c2148099079e307c3168a0115b219e40d184df13fa4f6c58888e703fa502411e8e39005a2a340308c3b181e0cec22791c695b3305c61d8c23252e06745c249fd8c5a19e40d192f527b62c44929497398621b1c8f68075177e19ac56c8e67183e25cc7178937132b305c61d8c23181e27f48f28361048e240469283a492e701d460f927b0d8e47b45df8c39182e2e1461d819d252e308c69187d712e64144607497388a206740e5897311f223cc10188a9132a2a340f7915d01ea47746154e678d8e47b46188ad90c5a19ac2e68075177e19dc4098099228220dc23587e7181e50241bd8c1f182e4cec6114e65804e00ac0ef928298631b1c03a81b3079d27f621684a092ef01d460f8c390fe218a460b480984062ae2314c183235112e67168ed904f23c1a1d8d2510fc220d203ad101237230e48b283b1163a49ec5c28465150e46e461d91b9078a28043638bbf15b22e1423281af123a2ab4473865d278612e437486290e760acc404807300ea2a342dd92fd2a364adc4fe4809835e1194501820d151a16ec97e951b1c721f046078e65012a399a314d43b23cd12e660b891d184606bc2328ad90c5205f43f791a9186612e43eb91c3101112e63158b87178212e44bb43b1963a44048dc8c3b22ca44041e291b918721b1c5df87ef24f6305c56c8c2b170a05f431486f308ca46a461985cd0cd60ec461191c310121f5c61891e7841a2a32618c80d035e4bf4a8d8c0f155a30c4224865d0ada4a4a8e1c1af132a26941068a8d25fa546c607932b186146a6332933ea2cb4e6488083c515b144063638979a3da2c72478c36123511b1e8f3826b23e230948e18c3910be204c42887fd183e30dc9088c0f086e28045018703186647fc9628c390fee214c60b87dd0d8e2c740c1841f040a47445c2894703b23074478945708191b1e61c8c33182e1f743528c1f2496308c50d836121364414883916525861b1c4bc901d2202338c10d51c3a38647c68f381f507920f0c26585cd0cd64e4c04c927b2a960ec633c8429277620640ec8d231072531c204865f080e031c1d882b10a52047491a51e7a3ce07d41e483c30996127c8f893792a96117c9c9554b95b2307c6118c3b0332552a9bcca0314024b7a8f8d1f124f730e493d8c36a3e32b64a758b1d04022e128f3cc2523ce204c8f883c7116a4de28f8cc2523ce305c61c8a031402307c42f8c3723e211e4611954d18661f7458e91d10306251c4789154aa9b10ac96fc66b10264b7a8f8d1f11849552e94b8b1caa9313742609110954f0f9c1bd488587d60fb412140ff85fa017c55380ff110a230a26bc4d70249397e2a58e5e87e7013c1f955478d7a4922443c6d10dee44c455341018da615a408087591222221aaa2c62d170d4d1e13b93458da213ac01a86af227e257c3989344801b00fc006406380c606fc051491f84e21b4402f934692332464399487f923e21fc0404ac992d625c43de887d0101297636886f494b70fc444847d98fb2034c06d8a5c8fb3296c06b8ac88b931fc43ec83650b9149c635b84b124e2086aaa1cc8f10b23232a9cd5390c414c8602a9320aa83083456f5355821e4d52a9fd21d0c3951b6266851b28da14daa9ec0b7257154ee42d8c8caa7324f4496899e931b043c71c8571131a0572a9bc66b0cbd4bd60d192f4a457068c4fc922b236124964928536aa6b0b5474e47238e4614a2995c4490eaa20344234b818a3e45bc267855b02aa143a5bbc54b2655114e2be8782888f114c22384491701114e5bb845317cd54ce3649412a963216460148a78d5652c2452c1d9103e11e420440078da61c5c17f80068deb094489886f48ce719a425a85588237229c49988a50ce6133407e811b0ae954c69698c24aa5f494c18c84deaa5b461c2d0552b99be1c7c2b182b2aa5302e40754c678ba20dfa62bc1a303ed2a8e5518cd90682315a560cc67067a2b02833d0cd212e419c62190e2a1c34374870878b21bd549e09a812f1c514e8e33b93a2aa4b0b247fa5523844a089c19555219c6a05047594c4387b20bec1d08c428b8718748ba85c29cf3068473c551fa2ea15dc29453fd83e64ff2a8ec473297e286c4275153aa3a454c88c878b2235547688e91210f42448a2e5d51d25ae172c844551da01640bc15e8ff8aa3704448c4541590265052a8ccb8f04022b6aa8bc087013a06fc90f5515851236faa89c3ef06fd54461798758aa1f068c98a53dd808a064a49bc469094122ae0e8841b27b9049e33984cd01fa049c2b646378ce624c449b894b115618da913d2270d4554360378264aa170c943e052dd882e08ca8b5d187134514962d5916b0a4a4b743a1c7430d4554264c691e0aa0f06bc0fc55058562117415955038f3e22c2a80d3f30be22f042aa862b249153fe18a86db12f91f9635987e4a9fb14b427384ae93f71c3435d83b10f9a1c2436b862b0fd51f962eb800d13f61f922d2c78f0ad21692a6dc6090772486a42ec85d29b2536c42c8cd6a887510c257521b86d6099c036861ca207140ca764a91827e15a454850ffa436122a62cc79b0f621e9c89b4c4b98b2312c5a68203153d)) (q (ReplayFast.packedGroup 6 0x181c4d1407980f228b44a989bd139626fc4a989bd1396276c0ca8a4302fe0064015818f147e1a64349845f29d6295448e8a27041a26e490380d1142126fe1078a3492a726fc4ed89531c5e273e5288a3510b629524dfc9db1212254e03c8a2c92931fc40cc89488adb06342f841958cd646a2056d2410c363aa203cc69d0d421a2c056807914ae1a6434993a080f301e403d8079015a28fc4ee867929d629640ca81a3139e0f145148b11088a18bc3168a39148a15b41cc875511fe288a2b6c9cf094a281c72493a7147a036c5464195815a01e4a758a59101a28fc33780190d321a7401586930d1626fc4e781d1031a28840be8a071c924e9c51e851b0cce522406d88951a5a253a056c0ad0d32306c52440ad80f228fc33780ad139626f40e88201041a276c4dc81951476146c33394eb14aa20343f78a370ada290c2e389531282474450f4a37888a11245139355142115b684791c30c1228dc97e856d1421470e315908f8cd6129400c802b031a17aa82cc1a325f902b603c80ad147e272c8f883c503464bf450894eb144e11043f88a55101a4cac4d49197115601d2056d1e700f202b40d1867900321a4c345802107920f141208b1104ce18bc0e2870b20b102b60138021015941664b289ea815b11b4056812313f93f3e96994369ec7091c19890489c7742b484a82cb20092f86853908f05963ffa56dd4b1180d249e20b85ca80f301e451a856f271a272c7f691c2912f18bc9d140798d3a1a8434586990d2601e49d08a488adf292434c869d0d421a4c34593a08a6f043c62b4079946a0f4c51f86990d3a1a8401386930d16008403c8be114a2216c51b8a5523de53344e582b5142209a4513841503a2083c10889bd1372026c0d18195147615bc497889711d6249c8b9853703c21884521862d15b61f5c8aa8a1e8a6f199c2c881e90a6e05e425681c70c5a290a4cfc62d1f9d15be2c8851b099a267c908856e97c34e1451a4079947e006401386930d160084385905917c204ac053812114a228dc4f589db0de601e407c8e3a97c3294482c868b0d261c2c51a83d30d32009c010885b137228dc4f58a550de63d8c3b692f3285616845f093bd04ce0acc4b2815906553d8e51a89db13d628fc0138021142204a419c80fd1ec5416634586930e1628d40108a5110b628dc4f58a5523de53343798a1104ca289c19c9058a4230c2417c8305209111fe23f88b5035e53ba8f8c07b13b5479e9dc89daa0d341a48068ffb05763b628e7c65d1065470e10889b8a35320648d451b78c5a17aa8d4c67903b24a0a8b3c6550c9e18728aec6430c8a1b5a834d069059a0b0484550699e0e0adc77c4e718e3e4d0a61bc64b1ce11d7640c8c368eb731942188cbc8cff1d6c33f875c9d1b4b0441c4c5d8f321e6c3c690ea986f46dc41c4bd7a63e2f5a56dc66b1c8e2e1c25286a2938b19ac5c3400d8d5213ac006495b87de4f4a4a8c28d27d9248674085ff827638da1ccc45f08d231342ff845f08ca11a42368c6518c62cb42168c451242317c316866b187e47941b08419252e24042fc88ed12b634941d2824507321f5c5e0849f079230dc5e34399873249ac13883c9178d248698c8c3e90e331148b38c648bff17fc23489c48bff11a42368c6508be11a4626895108ca457462244f18b2213342e38663095a21c44a485ff124e248449984f08377078c0dd495192a211a456d4c3783822e0c74690c104e641a24a8c45f08ca11a42368c65188a283c5088c4d0ce2203459681d118c630fc8f2929710b224142fd8c61186e534462d895118b921864308240a2cf2b6c8aecc3f25322cb2880ce5704e63f9a840c679021e481c98292fd182a195c0eb86090c36486c34786e105660cb260ac10f240e4c14193832f03ae3052835c227044a043c2348326a0bb07ec0fe85170c96182404984cb0ae205726fdc66d237d30de3a2866d093e20e42dc87450cda196440a85590f861efc35e8dfa985f26b4499899e985b120408794ba9857068c9d644f189e201cca364c1f8e3250cc9274c17a63e2e62607c7eb10652b6661794c2951b12b479449738fba25ca501c5090b8923fe3f9880d23ca23fc42349f5a2ce10324b1c963065926ae4799158932b02dc89d4973a3a210640c192e4914f00d445346ff8dfe52ba3e4d05b1ebe0bf484446c786422e42261c3b5172112e602984c281ab137c1bc906a80eb2c7488087c91356459461180d508d22e1403a8c1f033a30ec94b8c1681ab26ac61d8075183e44043e486c7177e25cc61c86ef186e459461184450de630ac37492db185a280c50084a1132a2c741e78b8525ea484c8ae84df24a6192c32e8a8d01de025c9e180d5097126ae88093df0f912656207842915b11f263638bbf18721f245c289730dde30dc3798c2b0dd24b6c4ca8a8d04062c724cac5bb163a475c96547c98d8e2efc03a8c1f181e091c4b98c390dde30dc3798c2b1006201488086e90f922a342dd943b0f821d2c5c894eb1876113c4ca845f1846203442389ab1a4a27d41d24995894220b484047c98d8e2efc03a8c1f181e091c5009101067626543e4846d184625dc220905c932b2c743638bbf00ea307c88091a9093e117c4ca51a9983e303c61d844f177e0cec1238a0112ee41728b2c42920a1457608792f5079d02b623691cf015a197492243e387c6) (q (ReplayFast.packedGroup 6 0xbcca344ddb8b9a376a6ebc5cd0ba64f7263bc3b51bc529662758f48932317442e687ea916f17442e683fc8473372c92282391bca20b452c8dde8473372c03a82cd059e34f46ef823904d609ec13682791bba36e468c82250db635849af91c3246a1f1e1da832c84731f1c2e684c91bb208e426585cd179e47ac3f1c5d71af11f1e1ca91eb1af108e690d86b5248a08e445b89910b9a13246ec85d123d635e42eb87e318ee1f1c6e88aa7092a375a922cdd3059601d291ac5d10b9e1ae4939521b8b9a010401c8dd9099234f2908c7190f01480e021860b0c0202a4051815b0a19376e26e84eb09da376492b8ddaa3e3016c09b807ea3d7012ca6a51c38086173c2e980b728a5469e30093f6a34b1b4c9ab94770eb145d684190c51d9544fe15c8f22a18b0af42a98ebca17f389c15e8e32a10b3b9415e8ef085bb421416e8ef3058e3c1216ec2dd05924222842cf0f21260b1486b5083a1060b3416a82bb2005420e7688edf056e3bfa768c2bd059e3b426d7c2cd05aa36ba830c6850d0e1dfa08fc021004e047a7f7c617109a16122bfc6750c1615fc32f4489890650c424443fd8d761faa1fdc3fd07f5061e3fc81869fd73fac5758a9f041a2d327f5d30329ce2b2a7ead3cf1e113f467e890f30f3e43d27e8c78d0f2643c27c1c4eb09611f9601f87e49eeb186ca6d4f55903e524a548c2f915213d2601a913e91671adc45947bd807a1ef24bfc38d12fd3cde22191a6940f053c50348ff888a23fa4fec46d13f9022e045949a9e6b01049384f318ffa5472776c6af29f928a615e8a2892b752d44ad44c38642130a553c3ad154d2dde0ab8b769d870554a0c4ea9852653d260ac28926e920862548c1486e720841b94ea1a0c201e24a8c04712a13a4e06394349d1f031c9864e61a74a01e272dd3a900f1393e9d780789c8b0cf419a8c249acf0c544be868f268534b6a918ea0996310a4a4340cb8946032a62cd1b923d5198e316926e897719a425d45358cc614d260dc66d29453056a238078917f022445f43738ff20dca4b0c7ff12c1303e335942c981301440c64b9f8346452471c4ac380864992546cf9905823afa52dc04301764e2252bc48507321232521c04f099215546b3926c946f0c8c85f4a2985d602d4658498587e205d4752470f94b645d22cccabb15ee08345b444b38b3229aa22cca972a822cca055d0c3203a0b3478a40578cd2526201bc4b304d6127c4ee8119055a0acc343868f0e3e1c9419785e1006e010c4b280570e1100de24f89dd055a0acc392832f023a1c7c38886970d1e1a1c60a82e50232532c2598227091e28a438780ab006e295c22c8ef1059a01d222cca5914ad02ae00c849f135e09ac22c826f04da261403a82db1c523c1c78880ab108a1e3428487bf1a1126167448f0f21ea437c05588450a121efc62e90eb02922b0a22cc019135e0b9426f826b03d6123c22c827300ea26141a283471cc240dc82280ab108a14243df8ac2930b00644d7826b00ea1e9c1a282d51db23b844228057158511668069017202a1b4c3c688450eae26144878459073e0e841c090088e1f00bc1358965009202ac26e8a8d148628dc80690131da6405c80a900f0e1e1a9c2999442948709c413690f114863c32546c03714ae09ec8418a59859e01d252bd06314863b9a51bc2751dba288c8204a298032004424f826b0cf2068c9098a37144e195c4b284db038a28a2522c10f27fd00de7f18ff11eee3fbc76782d5006d290e16d80748233089c26f89dd270e0ab401081190a2d28fe33c865f0c1e07e251ecf7b1d723e24511c2d500e928861c68389207d27761138013004e030428b45e186ce08f434380130565075e9ff82ad03ae07ea259ccdf093e137c4ee8d6527fe030408e8119021e0b94a6582b3270e1a3c34b87110e3e12cc5104599841a2aba259c4df06fe02640178679091e07d41e483c3099620042ea85cd0cd6197c419944903e2136c30e85e10b321e243dd87bf051e0a4c2df852b096601d248cc6b1268112ce51184b3123228f48078f83029a06dc52f4a3d859e43141c48fac9233391472d83891d1d12ce35789190965288e3ec8a231d263982511c14d14be0d6c0db88dd1f123f448c1823109651f66865901507123eca2ccd44922c2379c2ac80ef0b32288c023800500ea28f47ea8f37036e1f6251eca3d1e6a3bb49a28f30947b1f6416a81b71f5d288e077807514462aec62e8c5921d928ee9e587ba94732b6c6044057821e1efc3dd870b0a1213f42da80ef06ce015a51bc1a3144e1c2a510c9dd01820acc38f86970d0e127c26f93ff02324e1ca658a210346484c32593db181d28a630e83c5135e2002513c62f012e071a511ca23028e404416d90ea94473c2c76d82cf1e6d28864ee93ff021e237a503c14d02823c2a4eec49f0cf207ec32586570cba075c44789bf865e0ab246fca83049b2b541068b12842b085484282f91ea9085617982f11ee9038e7f1901706123d3206ed19f049902be18e9348806f078401b81470f2207ac26f8fe905ee0d6446d88df10da22b406e89bf01c608547a480af0a6606dc7f58e4f094a0124a2949bf83c246924a9c953173e509c5a6495396124dec5d4407b8d12480a03cc95300f601e24decec31d7e0b2c75c407b80f628d24dac0d31369254e03c8205139505fe2dd870a81a3) (ReplayFast.packedGroup 6 0x50269f58ba295cb060c0be8ae4a4a7494c28b5405a6aa42040879454a69318b49de48fb91f64d229fbd0832a854f762d891d6a50b1efc3dd85bb2795420e24f8098943f127c8418a1f08b24d5431c50839fb610a494281d7187e0a64224908b1b7b0cc46de4411a106104250fc1a329d63f6c2149285143e0e640fe83111919287e50f83c518d5287e22481a305ca4f3c50f5285a9d6323a50fc7f3191a203414c8311255a2ccc50e8a1f1156465c4d4932b108e321c3a594d1250a2a5c077833501a63bca9e7c2ad27fe03140fb53bd8cd64e364d8938ca77319ac2f84af5830605f457a53af808e0a0c11e53a985aa421a9d3cfa3274b3e6416a8ebca747425c78082d521793b2e76582bb05923eca765cebf057a3b2a9ccc5530d12502a9c6cc17170d124638c87b309211046208938d05b654929c6ced305863bca9a4d34920194e263a280eea70b3b8c15d9006849f00540ba824ea6f72f6415e8f88a42b205490a94caa6f3012c83453759ef628f47c4893f057a3de29aec6d70e154d4e011801501d14d3e5e28f06a693437c161908aa20b441486149ef802627ba9a0c04503192f8e6338be2a67f0aec7bc533b8cda03ba998c6870d1248541595105a03a02ac16782b7220a19ec84d530d8d7e154a47dc8fb206e0adc85948fb857a23ea981c6c924f14bde023823ca5d70dec1bc869700460aca970c6430c9e20ca5f3c2c31f652f8e4c2865e97b33e8c7cc82cf1ef12f260a881371d6d2f1679682cf1db12f0e7b389c325d52b4656887911c5e113a5bac1d908112b6e56d8c04956b1a4455a4ad395a62df2223c44726a5113e2278bc3178a11145e4444f889e11242208be2889f2f642278be695af301404c8ada95a72c4c1018a828f232dd43c88bc295a32b44569844f15ad03565ef8be5178e082406a4c7f97a22f7c63f8b7ca41718bc9054a198c5602542dd8a18a3ef147c8fb4c71903e10325a0c22d166b3fd48048ed305921044416901923f60e340c88f7a8823420c80a909305823c3a109c213083e10445a04213966a105463842099ba22f42103d2e10412084c1038ba884274b841098208a5e7217c5b452e585623a3c15781dd0cbd4b669ef9141055d4b2e2029404a58b05bc0c952c195f2083c5b552b7a81250da94ed147110549f6306927ca52745c43104209a5c24d3c1048a78a5070c74030857d02b249d293dc6af007612ba93ac0c1024544f6356827d227901f60db807ca4e71a1499852718cee19d43c152578cda157a43bc03110ed46566298c6110be318a033c0672329156e336855aa32720e433680ea95e701e43c08af30ef90d5e15e813705d628a48c983569f97172c03a481d8cb2192496c481b903620745b98fca9f6f28941b0844124ae3eda56fcadf172948ce9198acea4df08045db526ba4ca00446c15257893e3ee278dcfbf03c23c6c79783d91e013efe7e68fa507b23efa91fc011247d492e10092338406297a56fc20115bd48261068a78a1fb060c97343e38882091c1f15099a1821e6c87e4ae9830605f45744f67802648ca756c1a3034a48226f2c2011745377e1068a9c9bbb129c03c8e5b023e1dac2c64ddb84022b9a6ecc20714d9375e0c08b4a9af343f486082ed05f235e2592c6bd0d762e1a11bc23707990356220909b1d5a035242ac61710a92c8e59183611649374e96980748deb017c36882f10de937465ef836117c9372e1028bb89b7308b414c8ff89b5706045654d938d8a4a726bccf671882426269ece8104ee4352633c5d318cd349e18c93fe96e30c549ff4791979211445b847378f221c4c29987369a33368c13d8e049a27344c13d82791a4d344e689827f1b55330e11385d10b9e1c7c36286a299071a149b44c75862e4d7a5e6c26d179930a600d8784984f1c648374bfb876a0c7c21d4bf58dc20c8413448cd8ba2173c93a42398e2e08e43cb86cf119a24443ab4bcf8caa18344274bcd84ea36aa11cc2ed26b9079e11c8d9303ce4dac11c8d9303ce011c6e586530ba217342e986451bba495c6ec8bcd1a7a25446f28dd7051a35e48d585d71bbe15842998bfb190609d41c68db91ba20ebc1be4bcd8472364ca2081e78472364c0f3883b851e08fa0f3cddd107608e46c981e71a32182c30089b11bb2144c2758bcf105a503c6f28bcd1af12f3e6ec8d3d1b96194c3228ddf0ac20b546134bcd9a3208e46c989b11bb213ac6e5827f0b9a175c0068bf51852245426582811516330c6dc833312bd20ee6e58d1904fe08e46c9804d1bb6263c7a191eb22862e644d882811bbe35e43528de51bb236e43d1800d0da21f8e93086f683cf195c32a85d10ba6079c204840b075a0df20f3c5d103ce34f411c8d931e8619542e68645258620ea0f3c2391b26079c68c8499808e0a3411e41e78ba2174c1bf8dd11ba608e46c984991b721f8c14094751b96374c16881e71af11f8e11c8d930502492a24ccdd30ba2174c1bf8dd10472364c2e68499070e4b0c6f244999b9609cc6e982391b2617343f18bcd099626c46ee8dcb00e6182c3008dd90a2613ac24c8c74979b377403982391b26182c3008e8b1bb2144c2758bcc8fc708e46c985cd0d7e495c14788b7282637645e787e31bc9495e11c89b11b25492e11c8d93070a0e1c6bc95331bc9491636894c4a46b0124a3e521b8d5a09c436886f69e93)))) (q (q (ReplayFast.packedGroup 6 0x6ae04a801509420f0c928882d1062041c2148a3b081e0ca42868609035e47ec0c8861127261894260822d0355025600c80170e821284414882d020e0f0c8fa87f90faa0ebc12e861902b2025438587c08c33041c2508429078628ec19492510e821d144168831237218444b287b906ea01d41948429098208b430c897706622ef480b8f7b15ca21145a14977937627041398977202d27067f88f77108a06dc57d49bb9cc625de4228c648c33471c72c82731fd1184625083c3085246e45df81870981097608384a108520f0c51d8829002e00648fa882d0ff21f541d783290026004492887410e8a20c48dc81911826011450c81650e1616cc4b28129177e287c0c3cbc7177e25dc5f2410789420974083876f0ed204140858079030e20b441487450f6a1844a408c1323ea0594022870e8c2318642508429078601d4083876904ba04143b78079030e49443a287230f6a1d04414882d1062042c260840f06ea112c11690f90c221c3c8fa89c113a208044dd470f8d3e1fe4387802c8c23005c00a91f503be17448bb444b835618921bad50117824ee40b2862b1b8906ae0d58b650fba36ac7c641878c32128403a84c104ba10a41e18a3b081e061c3e18157082208ac4d887e128ea18949dc81ab16ca1f749d18dab1d9506ae5338bb504022bc20c3c1070c32128403a84c104ba10a41e18a3b237208fc47d84110c4a061c336882f0cd6304c5bf87dd035608b460041aba6ea2d945728af502fa112c56741878c4a0f0c11f84110f6e1dbc03c81050ed21d8c2608429030e1964413881516fe1f740d58c1301e200541bf873503630e2c1c6937483571564a7684b5148252920c3c1550f6e1dbc03c81050ed21d8c51b8833116e1aec38581b101ce184401481ab030e36041ba83c08c233f140c6869f11961faa0d8c72301e2005402781df234e48bc308850e820f186403a825d0786128421491b9036216cc0838a8718d608fc3e14a878ece19d4418882d10521d143a08e65150e077c917860d18ce13c4307946e950f00a44c487f90e1f0dd43ea41b1a3720f0c03a86190e1e097451b84a108521e1c34286d506ce49646358831105206c4286801d004604a20d8c60f0c2a06c491780bf02511c3e343873b06ce31aa30cc0750786097451b84a1085228ec8dc867909be2ab454381af26aa546c32b80790a1a1e1c34d870f1c8e228471c83c10c0e1862286c6910ffe4f5a12ec4a1078646e48c4825d1f6e14347edd39318d712842148c6b09811436418882d10521d143a087b50f6605840b18c13008654048d180f1003602e405e80a92406469c32f86110a1931ae51d88fb281231ac79b4fb7931e08f47cfc04702b909762508429078628ec193876f0ed208941d783bb00f213c48c4939309420f0c2148a3b064e3edc1dd83af04ba0ee417284c1185e23ec20887351f3e0f640b187c303ce010c054850b09f2187487c822d1b293ede4c793af02b913c6416882909e13e7e2dc815702b6304c8c48f37065a0c9c3da83af0e6a23ec1ec8bd9071239447a581b703da2b3a79bd519165928ee51d8427127e19ec9424a3b9db227ac0b08ddb0b76004ca0182b30ec628ea76cc0c1015e500c94282b29bb727ac0b0815d0b7602a400d806505661d8c1974c6b85ca25dc4f5d37f055a4ffc0b0815d0036004c2dd80a892ef0a644bb844927d62bec5b68c07177605f4116833109be2ef46048f9892ef422c1988b1313d22b544f5817d04023e7c5be947526f238e206ac49f09be0264260842906f231ac0eb8871053225dc84d836116722b8c0be849f013231ac4388977053210a40eb84df06f2130420780d5022201e46ed8f9f0096302483449778892110465446198cd615c49de91fb105a104206ac09910e2075c26f837903fa07ec30c864b0cb619746de80791bb6005c82e8977278603541168bbc9bb7137c71c818d1f6d36f62d9858698d7043c97e906b21021824265908f20b930be59f8a2d15ce28ac1008ba326aa043c82e90809773376c5d14aef96123cdc59c49ff802e00a40c94905830647448b89488915322a41e483c524a224145d18cbb196a2f94a0080db045a3b646d48da714ce4a74a808cb6920b49444828b9b17722ebc5be844506c24c6406d822d220a2ed476c8b832a0124162258f37193e2f7c65380db045a3b646d48da714ce4a74a808ca291532b3c5778ae70896036c79b8ae30786189456a9251045a3b645338c132a022bc2278c7d523e91306214840f1fb6509c4068b3327ee27fca15844b191a1fbc2608c3f167622ac481919711a226a4423932b0e96321c2d987bf0e5a1d1464280db1b7a0b7a260d427166650ac9fb89ff143e32343f78fdb08962b7c0e8880d081e07d424f83c518d606742608c2f047e23ec14b83e5120224148cb8d25115226a41d594cf108e091407a93ee898350ac59993f713fe287c56f83c518d606740fa8bd1093e509c64687ef1fb6112c3388429105a20a43a2873b286632148eb80db18fa198c31386f31912130425684f1224e3ca464387b3084e5232a19cc8515be16ec2d98c7d0cc6321c31384f1191130be92c8c8528761f0c3dd8c7d0b661d2c6438c2f108d50b68fc91baa857287c5ca49ff9666287c4ff53f7a7ee322aa13d083191d506600e80110325502e05d9386a543060c33292a123a1) (q (ReplayFast.packedGroup 6 0x1ed452093bd0d46181430386e69c8f42b417c8f5a9c3326c441a940f1c31389652091f49c330ec4639d3b9099528362548a0c96831ed40b247e5900a1f92082cb4118e604126f2ce75215a36f67a4904c9abf38ac7928f491dd131ce9b58b4302c9041614b81051ba5308e4dd832894332f8415c9010820b2d049468c230e8a1cec3d9858518e604120f1d0a7056e434a082c29700ea308c3d98745168202540f184a11b7a28648058fe71ff20b9c1cc8f37065604140aa88831cae37947bf4a1994320adc71d904d05e609b41cc89769433422486c905b05fe0e6479b832b020a05544418e811f5209bc6af41e39682308c3a287b300ea286414b8095094236f451d8e191fea405c17f83991e6e0cac08281551106394c7bd81e3036e2b2a70cca3b0572401417983991e6e0cac0828155110639447bc8de584e6357e0db8ad494330a5c04a82bf059638ec2508dbd1bca28642718d5f12ed379615f8e3b059612846de8a191abe2c4c20d8be49b7b1b6c6b0946302c5357e122826f1ce6491c1958f5706120e6479b4c7389961bec52089930d45161625384a90b0a01e2611c2970b952d0614b87b916822d0c2e5c075058f172c61182c705720b4c80142c7a02a0b1c7fa4c238b964b5c16c93d496870a3c9be4b418f722c7614b8aef85ba01d214bcaef012a0a5c59a866b13e50a5e04a829713e52bbe39d8aef055e10a46394aef812a27cc8b28296959f129c25480790b66357a14bc66b012a0a5c56f83cf148a2b3c693831b18e6499c0ae4acf852e1282522c0bb0cf626fea6588388c7350045cd8ba3088a2eea1dcc3b90832105c58e43b98772308a14bc40f052e02544df8a450c722bbc5718ae7159e08cc57c4aef812a18e424f809915dd26fe24f8cdf0cd6358c04a8dbd105a209c3f387e918d62d0c1e785bb0f762d0414489be9b7b127c04c840f0cd6358c04a8e47080a0abc159930513d636f441981f510163714577caef1bca2cfa577caef1bb72e6c584929917752bbe100939315de2db26e2cae315ce2b3c96a8af89b7b004c05d80c11bb5369e05d8d6b8562459415941978176065a6b1d3bb0b721d1466f87bf127e45a26afc5851a2b35943b78e8f0b0d328652086a298e712843a2873b273a541406080c702c216ec63984cb0cd627ac4128b4098e754149ce801b00260304054815c98d71efc6b2893f02c12d0e11389bb14352d0600980c51ece469c8f04b3588524ec257ac0bb2a092b961008bb495bf4fc4a5f8838950f1efc36a87c2948319ac40a87e7106d28ee7f08fe305723f9a50fca19209a0adc82d4a1985960afc8244a0d894e36f403c49eb9ece008c009866b23f64ee4315926c93a3304ca8049c192ea49643a28815251a31ca0e9c1d303bd26ee3b780791b01264e0129382924f50249f58b8f08922eea451c5b31325186630c827504e638c230cce2504fe3bba223ce291dce09dc78642dd85ba111c30c82bb227d186622390ab05a23bfa223c2d305aa0af477b43e59e863e7c95a4101a34e2e1a04ac095093e04021c1c02303a7005407841aba6f63dea0cbc04301e1041e0b189650b764d72080c107078602541da83ad03a6116c2318465085a46e44f581ab0202172c39a8197124e0e0c626844717c9065e5e88c3f1676111c19882d9212504064f583e502022f1c0cb8be5082e0a643e4829d85e24132080d2d30f1204ac11693b7088e313420b902b1ff23f9c7a780b5053a308402f904f0f660404818444786623d347fa82fd1fc50f964f58bd1187e2cec6378331177a41247ab908904e20c2481a87b32129074e04a81070356116c693846308ca127c1da83c325a6055430c8446832f2f946038ad516fa2f1c20b81d3101a065c14c83e5114607ba30cc44b1e6e18644bbcb1315aa08045be461992ca08b43d98331202e3fd417f8fe2888f111c225cadf1665111e2e589270773108c59f430583225204a16425da4a208fc1b387bb264e1a1434387868357127c1e183b0820f0254232939282071734a9b4095894210a41e18a3b020e02543dd87bf047e040c0ab8187882201d2081c3c30942041c04a87bb047e10a451d91b923120cb47ed4095820e128421483c3147646e4418882d10521d14928809523120cb49c984c1020606ac223822d1a2a32846af8f4b1e9a061c15d8eb08357128426090690356061c87c822d1b5106ae0f38da7056e37b20c3c4a1085206aa081c4a109820cb4214810320d2358c0c381aba28e03c400a804303be058c2d991ca830f079c70c83051ad5040e223822d0662405c1858f4c812b1284414882d020e10a41e18a3b012a061c0818074830f0414089810b065201e4112825f0e1e47d2081c4a1078649442148a3b0e8a025491184c1105a20c420791b903561ee40b28061015244340c3850b045a27140c8844b09be546c0818079005a08a459a8331270a318c3ee8a0c835712842608095078649444148831020e10a451d91b90f8216ec2d9815702b201e40c3896518a208941dc83af077601a471c8129004645fc56c8d131681025625083c3020e10a451d8015012a1a441bf81ab04be1b6c3e0815700ea12841e19251105a10a48dc84c120d2061c116825d18c60cc45de9017108a330212ed06904ba31343089385100a40041ec90208c233fd41ec900884bb0cc41d388052025) (ReplayFast.packedGroup 6 0x132c24f87e90fce026447d80d50b72496407387bf150e0a4c0b181b50d36247c087940113ad247e3c38111124d06d671c8d81124d035614b818f01fe20b426080950852534c39a81b5093e23ec04c830509961f9c3f485cd105e209c724922513260e0ca6e85eb0c06451c48f81570f861efc1448d81245e077c49d81ab01aa2cfc0be8ae692770e245ec8c43056e278a48fd05d03be197c9df892691f32594227488d8876378c0ae48899c9200a41c191f923991f963f2837a90c701e4506867502223992421c16512ca1ed4194844e90173fdc85083951f351f961bc8815004600548e680f0860b02541e741b581fe20bc4138e490322304c2f393330b72156454385210609063e07f8429052e02542478789025626c4555818f036a1f8411f823d24a23edca3a80470f7628dc24f809904ba0b9403a84c1077206e49d1856b042e421c1c68f988ad7186477943b99d960ee422882bd1c523b9c7848f0d088e4d12228cf3f071a3c621dcc2bb0592432c1c690f6836b01d407f84cb051e0ee424f8281051a09ac0c789b1052e123c3c4812b036a06e21dcc66b256a20b499041b983724f3401d82172126424473990490d5e13ac0dd421785aa198485d90551cf60bbc43141b99de63bfc77e8e271dca3bec77c82ef268906d607f849f09960a04146828f031e10a404a8aab1362088c14b848f0f1204ac0da93b9105a1b243f387bb137606e410b90bf057a42144a48f38842f3b9c7818c431e0d06e615d82c921be418c62190ca836b063c07f828d02ba03d40b285b3093e02640fa84cb051e154ca078c09228a1a1499987bb09be1e1c40580ff0c4a127c04c8429081e02546178dc51bb62b341008b3883333b2c9d3418f9362263c93c93030d7e49646098c7281ff2c7407f8127809a041695a8b99106903fe58e810524b20a5c0938075209e066422880ff036a1f040c78f4d02aa28dc4b2418f852e06642288095020a2c74093807524b2413c07f81b50f823fd41638dd501ea247c506816309420e64021900b1b321d044c980f11e6e006c011876922ca360405491f90772290426e91470992063c415900f1ef61f9480c41b59b36365c14b82c70e8202542dd85b30f6a055c0ad93b72492405c2508f4d1ca60914807842d09d606d49ef8c30836b33ac5768c9d19c2210c0da81b90ad6222447c83aa81ff0a5c0cc8451020a2c740938075058e1d04827925901fe394c10b85bb24922234807421788a206640828b1d024e085c03a491f85ca0bf45c88a3a842f0a5c92c904f058e1d0407f8e53042e3fd425081632a162f1c56a8bf7053206dc2888be51ef6013c82583691a4503fe14b8ff5209e0254095815b02aa12843e08f4d0d8e02d456a8a3b0da203fc1008b1288a306640828297012a2c740938075209e123c3c4812b123e11440ad815509421f047a586c7147609d4457c2f1115d114648f8297020a496458e812700ea413c0cc848f0f1204ac728827f08a2218c1788f4b016e394456a81b711063de2431c27f127511460828297012a2c740938075209e247c0cc8e5104fe4964163874110c628ec1b5896f0f82290c3638b910a22026484084511ff5247e14b810524b22c7404a812700ea413c16387410332218c247878902560ae448f8e5704fe252451d895712df16ec5fb495786d61f043638b911486026484090270a2211465fc845117b5252613f82e71277238c4af491fa09e123c3c4812b02b6055425087c11f3a3d3c2618a3b184222be471924490c713749248863057240a427284eb2056056c72b48639ffa13942758be102b639420ccc297020a2c7403a82c70e82413c92c819905960adc43184dd2492429427284eb17c2056c73a4863812a041458e812700ea066415b82cb052e413c3c488630b761f044578a1f0d8e1282457c27b0d5a04ac90d8969151649147ad81551cea221e01981ba90c7041414b812700ea413c0cc827b17ed11462288b7a8333041414b8095163a049c03a904f058e1d0492c8a570332200c43185bb2492221c446c4eb17ed221e86882bf2119218e14b8095020a2c7409380750332200c019904f14ae1ab4163874124b21e2409587c1042e06ec50f86e10b4f099c2b3c011003603c210bc4dd09da13ac92490e48377017436893248333025414b904f14ae1ab4163874124b2123c3c4812b00e6056c0aa84a10f82130c50f86d1110e2f848448dcd1b923d5c56a8bdf0332303c37b891f12e225bc457893b12ae169c431856701fa201c4a48217111a06ea607c4dd09ca492484648878d5a0afc7af81e3110e1374272924921a1295e138827d143e200c0ad8de309420c843e048039d020afc73946f58d52201437a4127824e01d2271c38306f9049e58e8e49020a49644c9809509962904335829703ea396441c91f5181e228c39d8c1325f217346ea904f228e03c400a8043289215c41be82950c3e096437087c102ae12842168a5709c6189440181271e6e108c7ce8aff9d620e248d0412796a62d845658b5b16122db457f81271659295e52b8d7907723e767a7900b05d63fe26bcce631af20e24758cfa9056e3e72731c2bf05960e3c7cc4e59902a20641bd8c1300ea0e4441282c6963b0a5c58e8dd29c3320948fc87bb0dbe1b748b34b1d963a38643649143008e00641d88223020a1cec0b284cb0502))) (q (ReplayFast.packedGroup 6 0x2fdc5fe853d1801085e195815702b23f3a104d2fb01fe1cec9ef809500b2396ca7584a108c219dc3a0882b031e035410489a30c0e186c306861723fe282c012852903be2122104c3c509420c1410481c1038a06e4a8494a084131ed40b18165272e488a0d8ca19205503fe04a8059078a0f24250883501fe1f0c3dd85b3098601e40d882090c86191433588a1042e0c140dc815d064a1e1c23094eb18824e5c16e823d286d0c1642682978f96200210bc059106a0254104866b11420f24a1080751b4e0b1a104c09500b212841e280ff0f8616cc03c81b10f7620d41e4883927d219543278815102e1e1c400832503720574a1080ff0f76025402c84a10f8616cc41c8817078a01e40d893e90f0e0c6c2e541b9838a545a0d8c7bb106a1a1434886950ed21d943f5866b0c5a2cd441c848d0346386207fc059106a063c04a83c90942035494691fd0e164b3c36c866b0c5a2f5c59a883922ce06f40df91e10bd6013c07f8074831f02541e480d50b7249643a28a87031d016606a809500b216e492c8745150e1d141e4818e820f02ec44140ff82ba349c208405980ea025421480ff078a2e0c1e49475093e02640e081c3037a01640d883830ace012c44191eb1aee488c05d866b0e6a23ec10481b91b7e2c945c5810683731eec9b182168363057476c841080b303fc21480d5012a123c095873b105a20a4a07866313de35ac441849f07920f140de81c3038202645c1816502ba1ee403a84c120d20dd4421805928c608b462888c91a26366207fc095078a03fc3a2882d012a20a4214883110c606c43f280750ace0e0c4c983c924a220a44188429081e130424f8099037208241e49251036644145689059052d0bde1ca90cc852f494414b9104837308b418283a7228e46c40dc8e55201209fc13990211b7e3f920dcce3d03720e347bd827f04e63e1c6df8f768373406413f8273208636fc7f941b181fe1cec04a83c924a210a403a81b1093e026417b83c9077241640dc43b9855e113c83442f7812a0f2407f925100ea130439d882d0362127c4148831085208b418283a7259641a41ba82f720b222341dc838d096b3ae499f8f7a87734e1483343a79ae2367c1c68db4860b36846b9838d1b6d0bde03a84c1012a03fc3a2882d093e026441484291062103c0d98297a8022eec4548b08836301d421480ff106220a4431809507924944416874101aa08a497594ad06f61f441bc869125e2007400a81a102ea127c38582671c7241a442181c50362371c30e95170b6615fc0b041b18f22301419380f518fd03fe04a83c908520a5c3dd82f701fe286c82c80750852286c18d93df0e4a2a6c2f0893f25d613040dc822d1b8e09740d889e1104e20bc9658d8f179a366212eced520120b5481141b984124414a008b7c81ff0bdc14b87bb01fe16e404a83c90852127c04c81b9131e055c0ad856726c6259410b88fb177d085e19388f88373025414b87bb05ee127c04c83c90852123c3c4812b060a05741528075098210444d887e1047a2aac12e802f05ca0ee40dc856b2746085c9e6908721263e64299897e860b024411e818685ef0f1404a4297812a0f1404a83c901fe1edc21480d5052e0bdc24f93cb1db24f9c6b0815c85ef0f249e58426852f025421483c9047e035403a8297098203fc3db85b300f216e4208873513260e0c0ab815b23aa2f7424f88fb065a2e249b9893b278e06ac1c68b7f104e20bc35d91470e1600b4967862d0ae10a5e97594d30fca104207fc095079210a406a87c30f7e2a1c635823f0e161a2435d83c506f603fc03a41b5a9a241643c3418f8cda1c2ca7686bb128903560c780d50e8a16ec4ba89c10cb219ca0c7c18f0b7603543a287bf24b21be404a863101ce3fb40da94eb20b21e1c24f869b1c7106d60c780950c6203542dd86ff24f2358c3a287bf078a18bc04e93bb02e6477405b8297003e04a49ef8325036a280214bc18f012a18c406a85bb0dfe49e46b187450f7e0f14317809d277605cc8ee80b700d6023409493df064a01d40dac4c10e6a23eca00931d1745063e04a863101aa16ec37f92791ac61d143df92590df20f14317809d277605cc073866d23ba02dc7f6867523ee147c26784b51382063c0de8193258a47ac01487ce831f044433681c717ba06840ef9255237e209c50080ff89821cd40d88b7e81ab47cc04ac07501fe10a40c7829701aa1044418882910c60c143a29225105a1d0413584c1012a123c09584cb093e173404c9069036a2e0ca40837500b205940b0809301120a4c8d984c50f8248bc30189c480b310443c487b90f6a01641ec82f705820aec8099017074e406217bc3d905ee3b8c76e8ee1074f21144028cc085ef0e2c15b8f1280b301641c583a71e01016680390051fea400436782f706b6016445843a7859a0e2c84b4375936628220dac0ff031e0a5c06a84110e8a20b418284cb13d6173424f9225105220c43a0826b098210a404a878917824ee41ba86030c1249b42d987b5002a472c1bc81df25fa06d44d9880a836b04ac0da83a7189a3c6c59141b587160e3475c8f791ef636b47c540d5860a03fc06a81b50e8a20c44e884ca836b025407f842901aa1f9418284c1031e0a5c5bf873507160e340d584cb1826012c2dc91cd031a2a1c40e888881ab03fc7248305031e10a414b8095105a) (q (ReplayFast.packedGroup 6 0x10661b0915525ce23a42fc85f713550a7e681885b1a09066e6808d0310be106201cc41503a210dc1b091591d560e5c8aa83a507be066c0cf8633101e204435a824b053e07a401c8e768833025466843e3812a33441078af0822b09b4815409596ca025408a8e2f0a72045468087d11a050b7ea1f8162822b32dc04a82df078a045467894eb1a0a328c222880d0ce207440d18667099630046448419252e0d8475585fb07c6241c320839918be146c3c842df85be14e602c873c85bf340429c82df29d6341216fcd0105be14e642c8d0285bf32dc39e8d01176a34143e786ff022a33c462f8099085a46e4651819d247633e43a18c3301b6106c3988299066e0b7c46788d311fa248c29c869e8e87025408a8cf127ba1d0a3e7d3df1a091d0e2ce8ce48dff072c0e88ba08b1b4f842e042338b1a191c32c8836822b1d0c04a8b65196e074468182331a0a21644068d010e8a1f3c5da83c500ea328c20d8445191247941b088ff12021d2c69283a5048a045462f83e30dfd045697a8469022a1efc3dd84cb065216d49e582b28f9f340c1198d0510b2340402c8808846732dca7591b927be2ed4651807518be106c14c823319111d0e3e78d02812b2bc45b28743012a2d9a3a1cd031a0221643a18d048fa321648a08d048f9f45049dd8d0510b234023c8ccf9023a07f23a1d4eb15c91cf64048bb48dff132c60046f980260ad2379d1f912e91a7e22088aa8d3716e48f146738e7a1d0a306c58d00f115fe239885c8ad7012c2b0453d81ca477a271cc1d1149136e40f81d90cf211e4920927d22d9133e04e920a898b119471c448d95b2232440043b987ee0fd4749865e86230df41c84305a5a62efa16ecae91bae2b1207fcc0501fe2fc20f1cc8f2a7631e20dacc6510b6318a0c7c85b149903fe42d8c0681ab0e0c6bb4059812a035402c84a10792063c07f874124a206d43dc91fd0e161a4436c81e302ca551c9ce830500ea375416e8311072206f40e1915d22ce2e1ca484311991a016404a83c5079206d407f87b903c612840b2939d00ea1ecc06a874123fa268c182818f0e1649446ea82dd0772058caa38311091a31f408984cf2a8a32242628074899f01d43358c89098b2ccc6378c87190a106caa4440b943e09b4137880287732064691864b08150c1604a80ff036a1ee40f18165079203543a0870b0d22063c1e284e285bb1d04415882503ba4b3a0f1c1b5012a01641e480d501fe1d0438586d90d2247f40c78091038206fc0e2915d22ce4784a4841b580ea078c0da80ff012a01641e492510e7612841e28f5925a635ac060815d0382085c4028c8d07220fe49754217842e0b7416582cd1e4d0b7682990da842f40cc80c82d11dc5078e0da80ff012a01641e49251031e0f14250939d00ea413c0f1866b0706159c6bb821707220de4828826105ba0c1440283b92066406415c90068773398c86d82b7215d0c161e48c0485bb08b451d8c2104ea0a5e7bd83932031085e07f8059012a0f2492884a1273a01d482780d5042e2f42104cab122d5078e02c80ff012a0f2492884a1273a0f1403a904f01aa1d040c79249019206d43968d23106e20541bd954503c6070c0e28391052e163c646880504120b7214bc7c1098625945e841e380b206d441b8815102619746918095094203fc9ce83c924a20f1403a8dd50e82063c0f181bf02b605540fb8b110f82264c6c0848c83c701640da88371026348c04a83c50942078c2d993c502c6044424641e380b206d441b881501fe063c03c81e3132647d20f1c095036a035407f8741031e4924aa28059078a348c41b881506f6204c32e865507924944250939d00ea413c6ea81e312ca23240de8391042f3234104c6f318f9078e928904f1baa078c3e086dd0dbe2f4430e81bd0721078e06492510e5a163c3da815703c606f416e8391100a2f520f1c8c903ee085c24641b581fe025402c83c924a21cec3a0818f078a128406a882b104a06d434886930d2a1fac45181b903c631445df8dd5273a35220f1d12f0c5a173434a869303ba05940ae87b503c6062c7e292e525a64ada0f1c62d23c2475492d81c70022004c37381a326b106e631681e2836b03fc412882b012a01641e492510e761d040c780d5041206e43da82970cea06d43f5862d03ba05940f1c1c12a11077631681db8b9a15c43b041b58372025406a8059031e03fc3a0873b0792494441582090f6a0a5c3b786750942130c1e28893104a1a7c2e8869d148206d4972848d081607240ee81db2362259403a8bd1180a2ff45898905180106c65f081b1057e078a14bc3c5052e12843c3950b0636058c03a8087038206fc0e28dd509b65424a50861c837303fc412882b012a01641e492510e761d040c783c509421f042d980790372089c9ce8d6b1d261a8c00d80c50ba2099c9b8865e83731f042d980790b1e025402c83c504120a5c07f873b0e82224c412882b0fae0f24928872d031e03541dc830520a2102c13186570ca206e44b28bbf25a603244c986a314820b721dcc3c5079241641318dd3034627e42c780c902b6259407893db05b90c163e085b300f2163c104809500b20f1407f873b0e82224c3eb83c924a21cb40c784a101aa123410b822528c6099c3518087148205740648075209e0b7418286f319ea14f46814305993a31f4a648cb285bb) (ReplayFast.packedGroup 6 0x10f42179483086a036c24e90cf1e0a03c44418383009a538457f900a8eaf1c5c02e86d305fe094612894770ead248e24e90888aeb217c8ca8485853232e2217c42f086e313223ac48f085510f66228299192510d662d82991969107e6328333087a10d40d193cf091e107c1e38039180e10842478c8f085608b45338ff91a0a1f8411e862d08e9107e242908a883300e448494d9123e107c48481a313f207640d28a5314aa026c21d8d0500722474953950f01ea106467f8c8f23a218a449e86e9125a496467b92250aea33aa21dd14928c1107e48f891d2a1e10ec4848c0700721084647841f045a299c682491f842200e455f88fd1212533401c8211153a26dc4dc848f29ca4aec215897325be2ae2483c025133917f606985fc920303bc33489d291fb217c55d46238cca00e431188fc8493123c4a9803910b6092247ec7dd21f9092647e94cd15f5067e124819e91fb123c1e648f190b600e227bc4f70e0d0eae0568952833f067c1d548eb8cca199c67846738ce61562065c4eb01951e463c88aa291d31b4ca88475b8ca61d6a46bc685259d234e2009214919f0b5476848ab8d563e0a318c4690c61183e3078f74915301645cb43a5894e0e9235ac81f0d69228e019913c912b14cc93d489382aa2b0a444c0351dd9218e0349428909302545a540578c5a015a421c04f1cbd20763b2875f0ed601e435140cd80620332221c44311e1149628f8524903719dca71403d807a2b22408c6151cf1202633a93fc8eb7191ca8f47559cc226821ffd1eb07fd18c69aa9080886b10d43ad44158b622e021b8c2272a5d0c3e2b4830923490c3607a830c83d3043c187898c821314f40af40cf83120dc201cc211019e4b0401c8d0319762af420a81e90212372c0d38cbb18c618b424783c7191a30142158075277a4f3c6dc41099b964b0401c8d03149a29440678109091e2e7caa6848483d3033c65d8415157a00e468192c1021207a46e545f58db62e2a0f4c1d10c5a293452881a326aa478c34d810f0a6e30b465385bb245633d48a4864b1a1647840ae866702f203240f48c8d0bea2252067c0cf1b950f7e33a87ff2915033e48e80cf1b9618c441f92c107be18b42478679034607644fc87f5162206948a48189149a00b2318d2c11a1624246e545758a361d521efc0391a050e96345869d0c610e6e239954c85fb18f42ba41098072123c0cd82112582372c55e8a51149a341c31681a313f245245cf842d1022318c19f885d09365334484866b1026329c65d8c8d0fea0ea40bc8189170600b408482fd11d20e6c3eb880885fb23cc47e83a507be0bf47ae4811a582372c1088abd091e30b442e480f894e12a430647f5834645422c9c81b135d107e0d1914913f2076448491c5034a294c6328a55191e301c2c9802d0672107c0c48b1b07ce416a3efd17913ea1a8a3edd0e10f5a1e6c89645db95ee176c68447d180f216cc2c247cf9376258a3aac5912451015e0c580568ce314e4931463b862e1e1a2fac8fd23c917be8bc92268bb7329464592991971161e1578fca8957161c03c4475936217ba21eccbd18ca0a6461d430f844a089c19342478c0e0f02109c0791f8900e66e58c8d0fb6091c65d880d03a2060c5268a510ce2084c01c86650b8e123c10892c1157a217424e87df061e33d421e894f0a36534467e443d912a24f43e8430f98c632ec8f494bf187210ac3e742479b96323401c8d0b08ea10f420f818305ca1994247885d04224b0424e87f5123a2af40d190ff194e106407a8cfd1022091c40781e8848f1d543f988951132235449689a512820c3c42382470c7630142ba85f5099a176c2558ce890231d543f9863d0c7e211c4d489ad22e624cc46b8575061e17d426682470bb633a42558c04901f30e406480db19ea16e4a2d83ca901719b48e0447598c6372c23a87f5a38a4b023efca4d14a2171c8f1869b021e163c2d985bb245633d40ae8cfd19d2146c06484ad12491f6e01c8d0a8e8718bc94a4631937612a494580788c4314cc83a45fd81b62aba2c9cca9180e091c6324435887a10d4626447b8a8203ba20cc1112a1d092e336925e82e719b45c9416b8c3a2324a8640d988f6541a01ccdcb0072033e1088abc8073323440988b5194e2934528841f03064b04332848f185a242463187431976074420c87d70fb61f7c24e880b19ea033c0f480390192341c318880f0fa2261c67480f5127a33f42668591125a4642067c3a9197604ac6538a4b149e060c0d98895113223cc47e8941074a3aac310824b048e204467486830c5e027443e8173000239fa01cc48f10264b044848665191a107c45a8ca7030632ec20c87d7101633d43ef87db03a20ea4616874318c629345288a4b149e171c0f480c901b2033c40780f50222452c67e85930a3624bc498894d11d6465c692881100720e942fe87f5049205aa407c1a313f207dc0ea91b102b9202e3368809885620da3f2c705287505ae0b58e768bf317e48a647918f222b023e8c66503d21884064863119d11f3e14c908889df13342c884ee8e871d0c64a8437189d1e4619f83511529087e10f82b08e8710c42178c468e7b3d7c60590888dff3d047cc82fd1f1d1ad623c81d908191a7e0f08fa88c8315042a7865e8c6700740d0921e8bf712a46ee45f98ed601e22fbc7a521a514e63bd807916e5)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x383c4ab8fcb130e02ec01982cf1c16383470491150d6e01cc83d8f490cfe22f42b28917095e1384274926b1e92230448782f301ea01d44c380bb063219f45d887110a3a1d3c24a82b324520f4c498845708aa06741d1894a80e72dc49a188a903b246ba005c6b1087d00064c38fcb00e601d4000858522a6002c869900b21ae436486a84ed00661ac43fa896b12e2245c43e888921a2013c994812b037601fc4a1805b00fa3d7a005d1530b0a2634005902f205a40ac38986a70d9e13b49ad896912d62a2c4aa89171e9222244a19029009e01f47a782f90ad21d6203ec22716e24d0c472806900121c9c1d783b5080d002e01982cf2236447c0a884ed0d5a4d6c0dd8971128621f48f8894716e223941d783b50eb900067e589870176000480590d721b2435401986b101de055c7af805b001601f44b8400b8d9e1fd4a8184dd09d60c3c86d400180ea1eec7e589870176255c4c68001205a25147a7803d244240a2000c075130e3f2c167911f0d5a1b3c0008f71026e0be401e9115093a0d6c46e800b26b622c426e94dd224900f6275889080031ab4167803302ae4ca4025804f1f824454275935b12d625c401e89170f7a21f402e84b10002250c2ea8349066a359c18a84cb18a922a618a944a861f537486840739f96261c05d89490f7e22a44c3894900e601d402e87bf12ae26347a488c310fa26ac167871320560c3c4d48f4e9357446c8178151006601fc26e84e72a8e44524d4c2f300ea3f2c389867d165d01ce4c389490f7e3f2c05d80731153434c86b90d90f1e03c45ae804f0a5a4342039c98712923f2c03a8943115226744ab87bf00e60a240b18a8493430a2458a499d82a204dc7b649879ec201d24a4cfcb0176252402e899d201643640198986933b09144a4498da2460b3c8184987928a3d7c4bfd357118601f643e80ef110604ac03e8fa88cfb1b4c1728319216a19f45d8496f844e45e4a65424592ae251410ac24512de3dc410a9123026e24449ab496f80ea0b3c8188f4f1e920bcc09b89119516236424e835a8cff01d47e5896f22463d241798857118a1c4448882b10cfe0c644228bb092df0b3c81889638e26215a4a1c9431fcd255e3d3879b2245253e8fc9192929b29bc597833d169d25267e580751292402c8188fe70512359c7a782f9161a0c4c5d8849509422c3a4a4c0751c1e3f2c4a182890db6359c4a3894906262ec430784a103fa07b424b8b7892931b6c2b38264928f3d7c1678f70928b055c0774943a0b60b3c83d428b8daa0a2c63a49418d8a011c478493b8d72089c9c880651ac224ec021867b001234b249dc28b29fd24ce0988a888e5f0184397463da93a18f2497c1c1195524b6032828b110d24a61908af2924b1b84392857d015e0a94239878692470fec693491f914e49843fa48fd9256229a478c28d048123ae2b285be91ab1b141118ca0917f13f48c748a9851253fa44fc7af115d22763dc8a02912300d435591f126464d6a443c04302b64d8243ac0352612222242bcf4928ee23a23fac78b1b751cbe0ac80a68dd71b6c385469b8d864922337c6bf0e1518f62b48b628c472ca45ac80fd1605171e2998a6a8b3b14c40a28a6a8aeb027c435870510e9158e2be925c8abf332466884ad198914ee6148bf489ef1ab4443435189ee2c9c1a88a6489ef0d0419f8a6888831c9c620443d99ba33842ce8cec81f332f4654844118c903de07b80f9165510de23584a0886b1c7c3408563056910c6448865e88131024919442f99be15642af804f098e1a1c213442193ba500a0d5c1ab17b20adc5f3441f808648c40744409840248221eec91d12a50e6e07480bb017210221b1c89d29110c3631689b1182e5512124c5ad0a3e51948df42119dbe0e2c78c420f82e235da102ccc7095a332a0eec4491525000e72e8eaf0716000a086c46925de047494f4039841e00e2084c51f0b5a0434084408b9d02434c27390d0807323c41028039011610845c24039840a0774108808b00722eec53c88130492215c1b1424984920f1c0458b8f16fa00e45ca8363067200e4409808b13b6275c124848f08e60e6c4548ba318b250c45da8bb303a210c44b98baf11d61d2c2e3818323a219bc28d9539127a253c5d688d507ba0c348ee41dd840a022c5dd8b9b00722e540ee8ba326322ed41b189db13ae123caa641dd81162eec1088a7903ba00e442f841e83bb022c5ca8b9b0072276c4eb848f03ba120c5d19319176a1c0c1b1c85f176d0776124808b172a2e3c21b80390fe227644ea885f176e07745da86650c46060c8e88a670c520d941b1893d1286251c35686e911e624a444f9259033e2ebc5c291f3267a08bc06d8bad0c7a073c43784ad0dd614ec397868283bb204c33b89db13ae18b433592df0e060f9c1f48b85277a5214a3589a323fe0774208411b8c4e046a20fcbbb23b62eda045c03910b6022a20cc07902222834750434b9d02043e0968f5e81170d2c124808b042230b401c91ef11f9022e1088abf14aa068c4fc8a530a6e07548d8803926aa32a432e86570c9630ac65e810f0cf2123c64793191a0a0f2c316843b0fea4ef48cd88bf0116095c26c929d052a185c34d8b2509ed0d2e03a82490832107c1a5824903464f3c210803908ea42242478574883f247c20c841f03464f3c4fc8421091e533421589231676) (ReplayFast.packedGroup 6 0x23a45964949815e3f7c09b4945800206d436a877f118e1c84577892ba67620e20dac1b5125524c61d88fca925729b4589833b165906d60da8001121e29b43db891f05223f7c33e491f8b0e246661a8b34836b00043db928d0daa0d3c0da875f0ed6398453689191f962bbc1118291009a1c9c05b894e92334a3436a8227230e1d643938291130e02ec460c043129d06d64608b4d067a06d2488c8c7121f0a3c7e545879f961c942c3435186a22532054c01b002602a2475c7b726fa4dac33e48e19f96261c18b80bb231a01f21a7c8e1069e0cf419c8a6291d301347ef80eb016e0a721aac355012919f63a7867c91c32c9c587833b14d123065388a7310b629a245fc8bf04da09d481648bf9fce09ec83c48b9836a314a458c6bf051e08ea454d0770a5a41d2448d0a705ce41da445c461015d0d4e7e5872506a6161a269c7a70f62446a0d6c7a70f5a447a047c725063a49d44448787035a023c33c86dd09a61b2a439c8732225222618e91b490e73dac544907490d319e4a9f41ffa43a07fa3fac01b05611ef679885448eb3049492080ae853b0a747ad82e71ea50bae19284a0853b0bac14e474f82a2050c78f466f8daa19ba39bc31b09411cce1fd84a08e4f267474c813f1c6d1c4e7f38f4f205a1bd4819438188021f4c1c0463b8e4a1b8431d403d92a23a02000c001007a435c86c878d16d11ade2998f04896344c44af400180021eec35b828f09611b4e57e80f714c91ade3dd87bf007a435c00086b7117e43449be8f050d9f14cc5ad46b780020a3c3dd42518da60942258ce8b0cda20d441c9421248500f601e80010f7612c4147866d106a25d49f686590d5b013402a856088870674221467f806201fa270cf2505e63ba2258c4b109c1188623e93f88963000425885c792a220d227ec49d169912c627e8957000212c435f867f16ba2c54386870909ba1b6c74586cf04e63ba4310907a89fb13f402c85c68c7b060404a45c7800213f43df85bb231e19fc00086bf0e161a4441a95330d5913f6000867f1d1619fc31e84dd09fa12c457789570d9e053425083490b8e298a31ec0010d7e19fc8c784b10e1a1c2c3df86db0c7a2a0c2e38e2b1d3a3a5c2998aae8b8f09cc774907b0b8e41d231ed18f12ae23ac31e8e2b1d3a3a7c3068e971cd61c4c35788e913021cda27ec67f09fa177ea0a885c89fb19fc00084b112ae1efc35b85bf09ba13f42ef86cf9c563a7474f860d1d2e225438985330d5e24aa35bc6bf282616bc8c7870b0d2220d4356d2c3133e0f4233fc28f000119f6715814b000918f60a18f251e46258c7744137826e38ac0988e368c1b54d47154137826e050c75a45ff82863a7a258c4b109c31eec01e44b1800201341478457a7da20d222ac27f04e641e21aace131bfe175c6bf40079cea3a7c73582e706aa237446c919f2316001a21fcf69026e3a521cdc14d0bfd0bb673a8e9d145238da13cce4705da0bac7b941fda1523a6c88f83571edd029e85482ed224100064c3800104d609e486b90d90f1a0e6c0fe80a720b6308486a84b11bd237ac754804300c61b5c284928d0e1507f61cd827921ae43643c6843f130d029e1cd806508aa261c02182791bd237ac000826b1f9602ec11380a3014e18bc2d48079005a0684464935f062a0c4c0fe445584f2435c86c878d09620e6c7e58987017611521cdc2791d0209e47e5900b000209bc82d827d21aa0d241358deb0db6183ca7f81fd9ebe433c0fe84a1092e115a13cc98712ae09e41cd843f82b612c21cdc987008621a47e54359859e447a13cc0751f96000403e851d074609e41a4826b1c1e1b6c3078d6706862ec47a781fd09c1002e4c3852b12ae152c005902f20623d3c814839b0d5e0d6421f400b92ae09b483e907b1ea60e6c005835990e604ec24e88e106b1147628e8e5704fe40b228ec27b04f23a6a270c4a108af07b4580407da20209e41368e6a8003000422b90d721b23a043c6851d0c1a1efc86984e100f918364c3856994b63f2a28ec98709d3010c4458fca89c3224c4c3445792ae115c258c7bf16d1115e4c380011f9601d422b8a5b1cad115e4c38fcb059e296c74e44558086056c07543a39cae0b3c74e439b85e60be47a9434986263052039c84f0dc609a2000c0010f7e01cc86990d721b21e3c5b4407d8c7a3d7a039c0010f7e00f64ab8b688003000429589870a9600f480590d721b24344358807321aa13ac48f4073807a261c00085410a9e4364295900b21ae1c4c3c6807d00e63d7c358834920b611549ab4349800200f486b90d90f1a0e8c7e58987000200f4295900b21ae4364389878d0d6202ec9a992371f520d2445c88730e650d26a3d94f30712436c86083af07a90c3e253860c80e7435c3c687131bd237ac7e589870176055c039905b0cfa417c9bf865f07f60e6c0ec93d880fb1ac46778918807b00044c3854f0a82152c295830f00ea01f44c68349205a40a401e8f4e86930b3c4a3911f007a4452187c9570002261c2a785410a9614ac03a898d00fa0d2481790291e9e1c4c3578137061e3f9c7a48455917a2574399430f87460c3a1a4c075059e251c09b82f9069241ec4888f4886930d241d1c5b913410d2609b830f8512298a03ec075131a383c4ab858f1f96261c05d815700fa368c81780730e263f9c33e867f0aca49aa03ec075131a)) (q (ReplayFast.packedGroup 6 0x1c9454380bb205e000401c91030e5e40a24a4c00112921f0ca1d815b1e0a07847d4894b925e070491f49498b8e3f2c4c3815b0f7e1c948698a870176435c000803922064344397c52d0e5e2516a8284a08e5f02ec3af8cc88e430784782469f800209bc08787210d3e09ba005c72f001625142e38e6a928b1cbc82d800b123f115435f845711eb504c7c98001009a22560f08ee88e730ecc4bd87388d3f043c34f80008e5f002c2e38001021e1a7c390c27504e638ac74d86bf2826225234fce811e0a09dc86a86bf28261a7a005c9871f9602ec397905b128601f402180eb0e42261c03e8043001622fa390cdc3130e1cbc82d807d0086018c6e088bf1d521b5c83b8fcb130e02ec03e804301d623ac0a989b90e411cbe4c38fcb0176474c137400b8b6a1cbc3db800a84df01f4137900a8cff017433f45318a623ad409a8e2a91d3211463448c186ce08f434392a29167192492148b1a04a3dfa44ac1e11c8521e60f08f9290d300e462948498cda2cd4522484399a600e45b447a58902312a3afc9751306532a390c6f312ea19b43448b550cb219ca37ccc5300722cb2369cb130d9b00e45f846cb8dc22a6c132801b08e61e1235bc6b7223e1e3489046b78f261e7c8914623a0ee429c17f911c89eb21a427a459d8a3e4cda29cc5390b390c1e73a83071d3d16be29c91130b3b13b474b453989ca139c74d41ed892e07b45d44531825e050471b44fd84c609843428011048113ee7928ee905fe3bda1a8d0311e9e0c2c813434b84c2098c00d938a867f45b4a5f8852860f0bfc73540fb860e03ec83e82fb21590c1e851910f05fe41ca181c62f040d0c065c685af28e103ee1838303209901de8ed94cb10a5016e18d8592807b0b9418b905b1842017c52e400180ee435c000803d00b60c045b44081851e505202dc00100ee00f47e5805b0e6e3f2c86b858722822da407d88c680b720d40008fcb0e4a01dc8058987007a435c4758b6910ba1e7c3d2881321aa434c36a9415251a4584421856304d64e8426e850921a23d7c3fb88b31d020104428887900b60c6c0408587036615fc1e643018f3e22c486a426f84de3a0207dc6d5011f1e7c86a403d80ee000427e808f01f600f441a805914da24c49f69421063a011c1a58f04807b03ec04784fd000200f43af8835228224c437c93ec807b03ec047807700022c4c41a810f15de1c9418087870c761b5482d90d504ee00f2180c00109fa023c07d810f15de1c9403b8f05106a1b2486b88eb0ece0c0419f90d30cda14c45ad410fa84220d207dc08f09fa01dc47580011f96261c80580bb01f61da43b7831700f22c4c82d805904e209bc86a8e81251a230207dcfcb130e02ec03b900b011e13f40008587162601644c180eb0022010c740827d04de435470d905a811f13f40008539109213f403b90d711d60004047876b00f2520c02c94eb25be04943658f5f21a21b4c31186b7051e1f0c07d828106a103ee7ef80f705021f2207bc04d24c9023e42484fd0f1201dc86b8001165a016453680f71e0a2bbc39280fb0f860c043c386cd011e260c05781b4811f4354353826b0b7e137437b896b122e2254868933509f63a04047810e860301dc86b85af0b56463c36790d081f7000439288350d92016403b90d711d61b543db8291067e434c740866d0b3903de02c807711d600040268fdf0e4223a43e188f501d2422400d80b71ebe1f2418080f701f61b8413490cf08ca2c1247ac5ab01dd23a602688350d921b54142894f016e1f22424c4fd00023f2c42484cb106a1fa448848498002247c27ec077000220d4487948316b623ac3b5807924021db486b84fd0d921b2c868853324f23c1227ecfcb1fbe261a1a8cfdf02ae1f220a7c14f1d010d3e09c8f5e867b0e247d441b5825e3d7a03bc1b5035a01dc5b44339930e056c14a4077836a20d43eb80010e9601dca4188130eda1dac41c866b067a0ce48a083b10b0d0ce61a78b2d162650ec19c8350867b000403b88350ed6204c41c866b0eda520c3eb874b09960cf43f284fc867b2cb4536833d169901de000890f00b229b403b853916261dce1a280748a7320d44758539109101de487805914da2cb403b833b162501de487883500ee14e63f484ca80ef2cb4487805914da06d400085391f962bbc3b986e10ece23a414e92db28e2243c1e48b2d00ee39d41738e6a80ef2d4c03b8aca8ee701645778fcb009a1c8447586f301dd1c860138e4f01d514e6487805914da000448f8c35106a2cd44a88948867f20e459a91f9004e0ad20dac33f036a4a3400086d5106a23ac39093df0ef61dcc29c8b6900f22bcc3e687a71eaa11f487d88f510be2d32390c00111d61b54946833f0e4220e43358835107a132c42e47218e4220544e691f8867f06d4000876d067e0164487cb4d11c32dac42d8b6c867f23ac0da800114da0cfc4708b1291d7088c1138fca91c31dbc03c928d0daa1bcc47588e0867f00040da928d067e243c488c227109326ec21fca4109950cfe0da8001169a1254487831b063a0a4c21f41b5836a000436a8835107a212440988390cd6132c5b48b2d067e2d32424c1b5106a000436a8911107913f624e8351968a2d445a388490bb22d220dac1b500b213f20dac0010daa06d450a81b506a225149f4866d000245042c382850522161c536894915de) (q (ReplayFast.packedGroup 6 0x413415e871506ae3d4c05b815716ee03ac83a852b11f904de05d875f20d900ce0188e6b20f6416c3d380010072002c135828f029a00ca018c1fd130e002c14681fd15de04dc00584cb0062128418c866b107202c4220403183fa05740fe89870016085401881370bee002a058c66b166900c611d81fd15de1eec01880b1130602ba058c1fd130e002c146823b03fa261c000800b04d614c405885310d9a261a018c1fd15de08ec3dd8d65047607f44c3800100160a341358531006202c64d880b08063435c74090d51e0a0ecc3538031231e13740dd423b89a607f609b800b03fa08ec146824590923f2a11dc1fd00160a3427481fd801607f4093c127052907f609b800b03fa0a3c7e5884909420a3c0fa83c31f9602ec13580750706220ca8283a30d2e1c941be8245067907f6005828f03fa04ac09b800b1f96132c1e483c303ea21247e580bb053a000401c826b00ea0e0c60980f1074615a4027805d0976158c4c682f311c63d220fec1fd026e002c11d808f0bed08ee005828f047604da2b4c6890d760c4225dcfcb0e4a1b5400c88eb194107f60fe82ed0f8615a4146800a85db0a4c00541fd826e002c0fe82ed0f860a542dc84cb079201349a9818d0975158e86b90d321a2022c43a43fb817639f2176c00b03fa23ac38086fb1c9e1bca0fec789000200e4005826b07f61f0c14a906d01de04ac3f28157231e06b41d9835b03fa237446c919f2316257c17643f987f253821fdc00b026e0a3c02c88eb1f9602ec26580eb0cd6006494d4215851e023a0bdc65f07f603143c24137826e05ec4c3800b051a000442e88131072191c4c388350d922bbc01c88eb042a171c047829d0e4a1b542b1870727421f2c428831b22f648b42d1c531153d08564c3885d102620e43358001033608ac01c85a30d6104d609a892082f704dc0bd821502b60a744214215826e000442e8813107219ac0cd80390016085404782950d6208ac2d1ca6718f5085609b885d102620d4485928d024e0852178cc37102620e4336906d0cd620d42d18c110002066c06480390d6232bc0e892a118f508564758fcb1086171c39293a10f96214418d8fde82f704dc42e8813125504de10a898700160a3400581370fca04ac10a898715de1e24000826b0d3e1f0c3dd85b9231e0ecc6b280b182f600e4178887306ba00ec46e88db10f621b4306867f09d6447c0588f6e8c1b3a6c4998e3685e3183416a80db223e3dc488a82f114b105ee7908f231c5605ec78e472f89c2238c7158f491e4904de10a898700160a3410a869f00162bbc3dd80010e5e359409b86b68e5f261c3c4826b1e0a000403a80d30d9b0ecc02a81048d6f00e454f45d98bb23a0234fc21509a7002c1cdc28f130d094602e82508673134c72b4215824e0e6c005821506721f0a10ac39b1f962b3c05d88eb00161bec380875f07061adc7a287bf02ae3f2c05d807504d60e8c10a869f1ebd1ade05d896f0e4a3f7c15986a3063620d461b92808d3f0174078802f12fe43621cdc39b024e07fe3dd87c300163f2c14a80bb0086463494185ab00f23f2c4758c370d3e0c6c0ff8c4a8737002c147839a869f0d3c869433da1820cf4805439b9f9602ec3af80ee826b0e6c09a8f5e87470e8c74046b196d200e466c45f787921662184c30914b91696547803914c9134e10d8e96821f2cbc01c8c54819729bc01c8aa08017043c065800b09a6023c35844d3a822169414ec4d30bee435a0d6c29d0f91043e065810f0f7606b4000800b0d9a1db441a91410b0e011c9f641ad821e1eec065800b01fe20d402c84a1035a254434fc9871f96161c02180bb1032464a0d6c31b1261032e005869f0196300c047c1ad011e435a2ecc1411e090ece86b8e8121aa43440bdc6a709d600d40dd40cb8d3e1f0c35b874b001623ac0008039106a1f5c065943b00b216e42d98be913ce03fc5f98beb17da4b7c2ec8bee819720d400580010d9a032c1d986c911ea4fb2065c3b11f96000400586b70d9a1a7c06587c315060e6c250888908be02ba065c001106a1b3486b8e8121aa1a9c1d995331f52017410e8a8327da01540268bd121a23c140bd80ca847708ec7e546b78d3e1eec35b86b18016300a019d05b20f6250c0198fe68d3f002c08785a50b8e1b5450a45c792ae1cbc86b45a5a82a28e2296c9a301fd043e11f810e842b261c3c487bf02ae0852087c00b021e01641d9cfcb0476261a019c03322c508ee42480ee821f1b34000400b821e08ec82d852d047641ec087800b0e1a504428188a920ea4dac83d86af0e1a137482d87a712863f9c0208739095d08ee087823b076614b62e388be876743542e38c208477043c2e3810f001600044c38dc3047609b481787a70bbe1c341d98155013a12847a782f115ee0e6493743b38e1a142c6d1804300c6535a11dc987201620d438684dd0a06434486b86b100825044869852d095e460c49c83b312f6142c6f480430d7620f411d86d721b2018ca7b812b02aa16944a3410f80021a7c82d8e6b00fa115435f94131f26043c44a491f9a7a09d41398e9a8e431c847d4472f8f1a4362005c00100161cbc48f894d0f8650ec0ad8ee903c2252c7c9494d923e1cbc9b5894300e9247e397905b1cd6247c03e472f8e5e171c34f4949a79246c2397c00b0d3e252413688bf130e056c8158fcb0f7e) (ReplayFast.packedGroup 6 0xc1c1998cc509ce41d41799116881700046e980fb0616055c07a87c10e0a1bec3a287d10226264c1a0c0010e8a1a6c8fa8a41121e00e46648cc5199e4444668430b835a0cac45c40fb86820c2c6e9800108160fec17885470aa211040d680fb016e11b426b44418002374c2a8858513461cfc3a38075230e06c41d98a1288170d041858bcf0cee374c00082ed016e453440989a30c2e0bc439f87470486525c60c81f302410fee2358328868300043a28340829f054c0a743418616374c00089a329be03b48ff430b88160fec18580f5272a0a141e4833b06821662205c30b07f60ca4234845d01ea0f0c26583c903ea29041bd92a525624abc84c885906c232a21d1c3b307450fee185885c87671e643d890d88747434c3cd911c87374e246e943579c4a132a185c2831ba50bfe55d80d719e503ce2c682ff0c8e196407942ff8e921c742c6423b920e457c07740f58616374c11d82ff01ea2f1c0d6828502ae188c3d88c0286a7368c6f482b703cd08ee18580f5047601d21a7d1ff134508ee5e38a83066a0a1207ac23b06160ca419580f505ca0e64231845d18fe3012185c2ff1ba601f4185815b02aa04540d6832b069e43643d88c608617374c03e804304de0bfc11d800100c60c2c137807d1b861a341eb941106a61b6408a91c31ad237a4708858b15210c2e6c8888706150d4e1eb870d0a161b5a1a7c79918c10d26a088baa867749dc55e42ff84760bfc000430b86560ca42348d91016e2e34090850b09f216a4a7842ff8e8a0164178c0ef1ba508ee369823b0bbe09ba176c1ad0656465215ac1ad232908ee11d8305056a1f44000873b0e8209e64f48278853b0a7403a42b580021d1439d874101da537c13c429d9c8a0ccc53f427981fe461c296423b800209bc3dc858504f208ec0d688b90517268c50791fe850b416c84482ff21b109e613c86d285074e240004115a1a6045483b426f917e416c61090d480fb09bc03e905a84f30004195823b8e8a01d496980b7047605548c6423b84de102c7f340b1829229b2037c065037e0f140e2941e80170c4c29d400180de002c140800b016220d4037800127da0044009826504c21a3c1da83af0eba0ad2000c00b000234a4058c06f106a002c5778281284101be000806f00163f2c05885c704f20c5c1a940b19f96000400580b10476132c1e1881305060d4c7e58813050619dc4c380bb27ca213c42986810dc611b4134801d03be040a141c31708d6214a11dc437050502c67e5800100de002c13c827d0476132c33580b115bd09f651c808f02fe12841898c76811f1b6c50a400180de002c000808f04fa0a142ef427d801600042e3808f00de3f2c13c828904f9000603780010072334a141c27d27ca119c440427d862e1b2a13cc6e1062e231a122c2790e7908ee12c8225062a203c265866b106a20e43f491f8842b318451c8abb06761cf2050c065014248120bfc51d20163a0413e90d480df08540bf806f001608ec1408fcb062e0a243e185b306a618ea10ac00b042a0a0411dc00b02fe01bc26184a0842b002c0bf86e100de261c7e58317269a161c10a87c30476132c1e185cd04d238542a0854f0e6508ee18b86e104ca1b2c70a85ab0c7508563db8289062e4d443658e150b3a18ea0bfc00b0f7601bc0bf87bb042a002c142937d15dd08563dd806f00163f2c0bfc349094103ae18590ce80df05fc037876d00161ef4122406f81d601bc3e1800b02fe08ec2d9863b042908ee03787c3001605fc122823b124a03ac000803905160a0c1fd85a28517002c0bf88bb130d0916005821501d508ee075817f00160c5c10ac2811f9503ae005817f01d61db4365893081d7002c0bf8a3700de1f0c3708001007203ac57783170c764d7c2d985a281d701bc3e1800b02fe1b8407583170c7609942d585b31c2903ae7e5804d08ae3f2a037c06f0512002a037c17f0f6e000401c800b146e01bc577828b02be168a037c00b02fe28dc11282150eda4d449b986cb00de11fc7e586bf103a1744075866e842b05fc3db800b0dc2089410a83170c764d4499b80210c8e3a3210ad37d1f9507fe393834f1d0105fe00587bb0f7e1b6c0ff8987050a1afc0bf800b15de261c14294ff000200e42d182850a12011c9f141ff80161eec14487bb251a1efc0ff85bb0dd6002a0ffc00b0f760a2410a800b000200e43dd87bf29fe24b40ff42158f76002c7e5828526f907fe09a8a9e83fb1b2c4634137861623a206fc6e101be4a22093c6850d0e1fd413240eb912e254a050c3c51bc501063fe8c308067453442e403180224e6a005c00b0066261c146803100160284019839b20f241ec82d8ee905aa1e9c000803904d639ac0a184cb06ba23748c194b320ea20d42f388788067002c019828d006203ac41a907b20f21a9c01980a120b61e9c0008039001609ac7e58fe7048a250c05d918d0256027c2f194dd008103ae1768033801600cc09340a1801603ac050828d130d0286075803120f6416c3d380010072002c09b885d102620d441c866d0cd6332c0cd93fb20ea22a4102815b0142166209bc0eb001604dc3e1815b051a07fa09bc2ed01d50106020907481d700c483d905b01d6288c77440eb801600cc14a803120f6416c3d380eb05e22172075c00b00660a54026803120f641e43538e6b20b61e9c13587c3026e)))) (q (q (ReplayFast.packedGroup 6 0xa34000800700c61e24136834102561f042dc8059043209ac83684e684331b1403a93810482011c142821916250d06031826d087e143c1368007000210fc146834088b7332467b885b19e90d0607d8745295217641a084ba887f0004928826d80021d14136440b80364a421fdc01506f106d60a381b486933c1477486f51d690a2e0fa83c309425414009802306fa06341c8426d80c609b43e0800100ea001c38f834909960f249d985cd0cd63524145866b0b9a1c7c159952b104a27aa1a4c29504de01d43c483490256056c0ac8f59121e0bcc01c8f051dd222bc75a4349852a01d49878349121e0bcc78284e1189621a46158fea869303ec14a930f00ea1c7c9f38d2705e63c1409d8eb48517206482892e484db0004031826d00b2001c9d9807504de2a0c1458b1301a63c142709051178d0a2e00080070e3e4f9c157846915a509b6031825184de03fa10cc03904a22faa031c00100c60a3c9284097a4a20002031c28b0526018c00086b9000e1c7c3a4866d05160fec9d98097018e0d243864131829604c47b6406385160a4c031411588b6118c15740978e3e2512031c0010e8a00043dc858507f60a2c003840b000201d438f8059261e0bb46a4910d0f72089c21f84dd09f2142ca52809700c618743e58217022a2c4c54180d31e0a054c78f4115a9f209b408a803b0a5e1acc257891b115a09b40d9848f038205247e18218887f016480d8d6a8817016438f94fb1ad50fee14582930002217403a87450516001c07f819705e609b67828ee904da3b5a185c8252a5508ce11985bc85db368c6f482cd1a8d0a2e00086b905160c2c1fd840b00fa2b6c26585cd07f619ac00080070e3e01d43a48d490a7e10fc176445590324b9221fc4a112460572176c001000e0bb419d440b860e059419d43fb80024ecc003430b8516000435c80070e3e089c3dc858506161bec1b4c43f0d450c1e183836921a61d3c74c4369828a052c7404341828e1762185c00100fa0a2c003805915060bb617684a0860f3c143a78e2a85db1c7c9ce9505018214c2145c00110ba1ee403e80ff0df61c141458165000221740038227139e4e440b1811306810a2e000885d0e8a03bc23f42398a3a08e2142c91f08aa416a128c0db09ad021602391ab0001001e0428007008e000436288f0847343643c990d481ef2bdc040d26f16d1001e04280010102001c41f828508aa147407b812b0472123c7a1830b09f508e607b8081000e20fc142851d08aa0a2c042800105da3d0c2058369134620fc00080850d8a088c8ca811300f2461c128807481ef001c04280f70472132c4d18607277908e600380f707f6020441f828508aa0214000938106d22f1a07bc081000e20fc142851d08aa0a2c04282ed01ee032c20584e902860c1c73a82391d350a1682d908921b23a0486a891f0f261d5a003c08105160214000885d091e001c095828508aa3d0c18584fb0a3b1e6c3d6912089f7115427d84d688ab247c22a428590ba416c86c828521aa247c9ca879315b60ca4231845d0792176c5b44007851621740408001010a1b14111833b0a3a09ac2658f43148211042ec84e90f36001c39f93bd020a18143038c4881030a2c04280810a750c2e185879b215a0aec792453b8516021429d828f15b514ee0008085051614ec5a1826b0e1a158e0b285b705450da61b4807489d317fc792400790ba123c19d85c10aca13a40a182ff000d14ee042828f0516000404294150a3b4e0456d833b0ee6176222ac4551cd508e605982bb047113ee1ae800711ba467c27d907d215a4484173895e89f736b46de430b86d20d6c46e919f1abe0aec6f2428b89f60c2c14580850a1f0004265873b020a4ef400c86050c0e1b9c46a44fb86160a3c04244e99e4a3ba477b8e2b0e2e215a220c67d1d023c140a290d286170ec4042428b80020214111830b05161f441a7425185761c4482690ad04a239d2205cf251dd23bdc3ab8e2a85170004042830b0516110411189a300ea47fc1b48079142204748f3428b8616203c145430b810a0004185840b0256130c13584d309ce0a440ac87c086d30a1427d82bb06d1139e03a8789121e0bcc01c84d79e0a1cbc77444d38e8a013491144c3800201d43629381048203fc02382f31e0a3ba41398e2a88170214205828d00020214185844100ea1b142a9890f05e61adc39084bb829a38aa23fc075121e0bcc01c8f051c561d3c54f4441809a54f2205c001270203fc03a890f05e600e47008f0487674c1c57c42f3921e1d1401c80db199103ee54f80f58072243a042c0fb1ba603d40008085088219dc5e793e507f6128423681f5081611fc2a3855101ca155c03a88130cbe077c8328175067a06c457f83b31fce40c41798c6088ff03d40428dd30882132c4d1866b241e181c2b880f08883021407d8dd301ea102c220815707920f0c03a81b107662bdc5b4926f2602176a220c1ad06564e52205c08500b203ea1b4d04d05e642b2188cc1307060c42042c0fb1ba603d4000840b05da21740ab81550cee2f3c40989a3052a364ca1886070c36185ca0e850f0aaa013c8258837079a0da4042440b81f6102ca35844088af33142c88cce88831f446e980011346264c8ff428b800206b4195828a881703ec6e980f500021d1403a830b02ae05543e081b10e0a1a6c20588b9050a) (ReplayFast.packedGroup 6 0x1c38c881329d645048dc866d25b201d441b8175067a06c41e481f529a64ac495792b30f62243219ec063086e063ca75817506aa001c000871925b21d1c7a1817b88a604942c084e082eb0d540008075000e1c640c792d9228253ac40984370cee05ec1a992d301ca090c0ef906502ea0f240fa8aff067a3f9c7fc82e71e6d05ee031817b00010d560318001000e0d5458c843f09ba12461378c0288a706b40988a92886b06b49c8816086ab02fc003818f086e018c21f83550996173414a86770002204ca7591410cd610d46e98ec3060b06b4630417b9e8609b205fc0010f8a001a031c437031e000400380bf02f6018c250855109221c6423691b508a609bc96c830488a71b1496c8241035a011c1428bc680c705ec05f8001000e063c21b84910b821ddc26e826f00c611b45694355984e00020bdc0bf0002001c0c784370e320d542a8854d0a7e05ec96c8dd282f7132c2e6828d0cee204ca75809902f646d409a81ad15250d5605f8001000e063c21b84910e3217042e28577099618ac837829509fe173433b8813013219ac081817b0bd63a446e940bf8002001c0c7843709221c641aa85ad0aa21e0436e85dd017e114c13782af0609114e1d880bf831e001c0008719086e0d542d687810dba177429f854d0aa219dc26585cd0942212c21a865f1ba611b4146815d017e513409443558002001c21b8c1f0002001c0c78437092219dc3bb857d0af616c425d84dd04de018c2298bc7109a11840d693910f0a006c009926d02ba02a449781bf038a18742e688cd06a913760008c27000d12ee33b8c27052a056c26584a11ba6173442584610cd610d2248c6770e321b541eb942f0f0214242be85b11026450409a84cb1526173433584350359114e11381ad13bd10de21b818e8683374c18e813086231c6411186c515e50bae18e81551ba5063e1a0818f0002001c38c885d06220bac93884910f061dfc2c185810d261a5436e84bb08a6132c335942509b913864d8855b249d137626585cd1ba61ccc057445380020d040c7885d06220bac003927109221e0c2c187190efe1a4c34a86dd0976114c19d8307051a35946e944bb8976055426bcf43052912ee05b83c909963d0c2e6829500c2010c052862b09e90bae188818f10ba0bac0034311868212ec146818f10ba0d04003800109961734335831124e24e5422a81ac8623063c42e800706221cdc6e944d3a74229243514311831e21741a084d307920f0c00380010622154421f84a116d211742ed4311899629040fa83c90786493c360831089a712ec14983408977063c1a08007000212ec14a8f430a62130e0ae833a89771c6424886d50efa50bc09a85f3067511fe9568c8c887f10fc220c7b10f56435221fd0d30f5a44621a0c18f000e000458c8adb061709bc59e828484db0a340b2421ba05a086c889413184da04c4185418f800211044a0818e807b3d64969826f0682085c23f88050d5200f47af418f8002001c03a843f05da352496987b304de063c3a084bb1222132c33584548977016400087b51aca01d45418b1301a609b2205c04301d2102c7b388ca895f0f2418881f489571d1422bc05901dd110622b8001000e1ed43d9818f1e8611043628223050a1c643a280590956132c8a18a410022004c4dd82b1152606b400c8989024512ae02c8a8288af001c00087b3052a0a140c787b500b210fc1838a82887f063c02c8282831f063c00080071aca10fc4a08456894f035c98544579ba602dc0aa8043257110fe0008007031e10fc00084d30f6a11040b280fa887f1ecc1428349852a03fa0c7c18f09860a340c78001000e1ed40b1800101f64e24220418f8002001c3da8251031d0d0613783411eb10c2601c8a30835306a44a9428b856e4292128c4a7095212aa0c7c00100ea001c3d9826f0f12063c12893911a920bb47ac834908a909460d688b8831f00043a28741000e1ecc12887b50e321dbc3b4818f044e3a4c4dd85d10e82089c8fc80750e8a0a5413787890516024c04481971a923d64184834990560bcc1a04309844e54ac0048ea68517116c03a80fb261e035c136c43f1d69063e00380010f66094414a826d1462063c529426d80021d1422d80750f6a06c46e9876f0e8226ec5209235121e03bc01c886b08ad094600380010f660942031cad707ae09ba003c00700021c7c031826d27ca4f9c23582ae84db018c5e78677000e0004136828b229a4324336881308aa11dca95426d80c60004003914d06120304136430980c60004003834904d6203c38f822713461fdc3fd918700ea457c6c9928d0d82065c1848f5886930a2c2ef826f0da50c261848805042d0a2e00080070516018a18cc7b902c10c3e4fb91db28050c2e7af813321a50a2e113834f229a009c254830f04db0c644fb42198136254a031c001000e1c7c1368349043200041f2806284330004003826d0e3e0d240318219000249447a1833b051a14c2031c26d0002001c38f807500c60d24265866b148217341e4871f0976352422a832f08ba0c2c14544558e3e11549f8406380c609bc25744bba7224e7419744af84322b6a1a4c0c112890c267ac82390d4a1b0410b834908fe416c86c8f5f00be0c2223fc2cd0e2510fe782813f1e3d0d061a4821684db217410cc00100c61e24136834102561f042dc80590432)) (q (ReplayFast.packedGroup 6 0x2ad435140ad90ba02b403e8075000202bc38f873f0e3a1c6c196846908ba04446ea8353024a0e8c0d8858909e60d52092c15b099619ac081947303a504461408006815f001c056825500023d0c057810f850e058a057c5510e924bb436084ae815b01d40038001015a1c7c04440ad80fa203c0038259044a000414384cb02be290433584d322be517c36084b70c0a08ca044c28125a501f600383210942217201ec007050e0572003c001007a001c03e9388800f0004003803d0112374c0c7876d0cee1c6403a82af061e3a3c176881f018a02bc32f408980021b14044804704820a34044c03d0002001c3da87b3060e0a1404482951ba635940c78007007a1db403e8a7d0ed62a0400087191436138c96c829d25d229d2044c001000e00f43da818f0eda088c38c8e610d8a461c03e876b01121d6418392c9024a11b42d28341000e00f400087b500fa1ecc4d885110b5e2aa2044c0010d8a001c01e87b3050a1ed4183807d031e1db438c808914fa087c0d64089831e001c01e822300021b1440e85d10eca1ed47308c3d060e01f43b686770e3202242d281ad015e4b92044c007000200f4111818f0f6a398496f84ca80fb063c003803d0eda00043d9807d011202b49c0939102aa09bc0d68bc6815b02240c78007007a1dac3b6810f00c204440568dd28223022403e8084815f1db411387b51cc21d0441592c9242e2ac2044c07d0256063c003803d0ed61db400087b50f6604449c0939101120a143c4874500ea413c0d88bf1093a2ff45ff905b20163a042c884f68113016401e407d831e001c01e876d000201f40449391015e05540d686f8815f1ecc26b4089831e001c01e876b0eda00043d9810f02620a546e98089015b02bc06080ad025104c61468111807a00045a0800680fb001c000803d0f6601f47a18295013605540008007007a063c3b69391035a27f479b407d807a063c00080070f6a09b403e410f807a000400387b502c102fe09885090a61018e18489c8807b00f403180010bbe0c2c369405b8f56144429c8ce6807b063c0318001000e00f402d86d50eee1de49c89195035a135c033c15528e1016e0ba803d00023d0c02d939100ce10fc14a88930609019e05f866d007a063c33b8813000201d4003871900c63d0c02d939106a6451c1218781021e0444a1791950196391482d908905f6433c426806703e60c0c8d641118aaa04444a9942f0c5e1052087c001000e1c643c0916f285d016e000803d1e86043c14a8893007a00040038063031e3d0c0878295017e1d1c02d8327090208643d2410f807a02fc000818f1026001c2aa8175021e0c94428942f0c0e185c99c410f817e19b401e818f0cee204c0008075000e3d0c3a3805b06a6451c121832708ee12041b7800102ea13cca17405b8ef601e4113805a817f02fc01e810f00c605d40bd91950196491c0009391029e0d020bdc0bf00c600f40bd8000817f043c000803d1e8602fc14a9247007a0a549878063031e1e94193410f8002018c01e8f4302ea0a4405f843f052a055421a810e852304ac0008007031e00f47a1817504d61dec05f843f052a0bac04f835521a641dc88c8f6d093a22ba0dac03910be2daa0bac001007a1544031818f000e05d42e093110ef605ee9c882b482eb00040038719007a1544837815b0f8a0a5201ec1751ba6001c6b2803d02f6018c09880ca82eb00f40bd806301960c1c14883e4807b05ec01e818f1026018c33b8001000e1c6418d81752622032c298889d036a20dc360924e836b032c41581b51e0a4cbc3c8431b82f600f40c7881300c619dc00080070e32088c362924f0cda14fc19e8079230e214418d9195019606b472281251bd207cc32f433d831e204c0038001249e19b441b80630cee1c643bb857d119a4b9415a417b800e0cf46e9817b1aca058219ec17b007a018c00080070e320cf43c086d507cb10fc421435599ce33cc2c88cfa86832244869433d800e00040c78813007a018c8ca817b0eee0cf4088821902c90cf6111825102be06b404990c9198619b41248a1a82f700f40c788130cee0004003871902f61e0436a833d02ea44d414a433d831e204c00380010e3200f40bd87810dba21443488063232a19dc18d81ad183e19b429f88372586041408181f3272d0c6e4098719219219b4158883700262e620bdc03d00c646540c78001000e1ddc2d6857d0b6206b4a1790c9052a026c0319195035a063c79883cc82eb374c336807505da4b9201ec063031e001c000877b0ef200f406581750b820d040988325062105d63bc877b0e321d1c0ba831115e6089c6e94175864a0c6c29889411ba5032e0658a9f10be2af201ec007031e1dec3bc80010e3205d40bd83111ba6089c18e8af3251a1b0403a843f007905ee192816082eb001c0c787790ef6000438c81751ba6089c18d8af30e8e44d46c94175800e063c3bd877900020c4419283e480fb0cf46e9406382ea0d540318437031e0004003807d02f62c6421f849086df4d4c0ef417b8e324b643a394eb270205ea03ec18f10260d540008075000e1c6496c914129d605d403184370cee114c6e983530362039412181df003a01f47618435178e0dbc137407d80fa058c601812908821ddc1eb44538e8e4e04745824102e6011c9cb815e867b1284445816082eb0d54031818f0002) (q (ReplayFast.packedGroup 6 0x1c143800b81120004005873b0e8a1d0402d803d000e03ac047938101da38549a8826502fe1b8413c408f81d60224000807500b600f40038531011e010407d40eb81120004005874500b600f400380eb27224e0470a935104ca05fc3708245178d03ae0448001001601d439d805b007a001c298808f15062a4c19882451ebe436408780ea811f037c92892d28113002c01e8283001600f40038225000214c404780fb02f614c401e808f01f601d402d80070f7a0222047c531000201d402d803d000e023c549824527e227dc7478819018a0a0426580bf9a92040a047c0010016001c11286e10f6a09441ab400b800200f402d800b000e023c079853101ea02fc5c88adb23721b4a079c0cb067646e4618400b801600f407a80f3026a032a07ac05b00024e4401e824501ea2a4a079c05b0002002c01e80070e321b843c0877f237202645fa8e150aa21672005c05b007a00042988a9301960cec8a0800b27e20912005c007007a14c4065833b2372450404c800b0502374a042cce919d6216c662405b80b60004079814f27020214369817f007a4e24084414f8002001c112803d010a053c29880f302121d140d6807501fe116c1a280d71e090426000885d167a04220a7c0fb035a032a042c0f300b600f40038001029e05d40328085240a07f43e0855101dd0216003817501e602120bac05b000203cc0ba938102fe00f409a8a8282eb03cc02d803d0a620004541925102fd053e079805b007a001c00093df15b60cec05f806502ea4e04902814f00de34646f441fd878a4d8a0bac0070002016c07993df15b600f419d80bf010b02140fe40f3800e0a1c003803d044a00040798175035a04d407d41ad8eda05ee407834e82eb1cec3a2874104b208940ba80ed06d105d612c82250502132c6e98a41062e203c8fa40f3807a00040ba885d019607fc29885510b821dec0794175807a4f7c09a833a829f381c6f5827b1b4904de03e904f09d604da05fc531270205fa02dc03d000e089400086db0d72016c0a787b30f72203c0ba870b026202fc0ff93811276358428584f9065a0ef41df91f500ea17446ea861c82eb053c000805b000e00f43a281751c2a4ed46df4175a76a1ae439d8dbf0022006c1208d6b1ba5053e02d800110ce001a098c34f01f503d60ff855101e501f60a78e8080b70a24003403d800200f407a938100b601f40ba9391048a04c43e0815b02fe2f1a098c03d02ea001c02d80010f721b6c098417580fa016c5068001007a03d49c08007044a05d43e0815b02fe0d3c057417580fa016c506800101ea001c0bd817512761f1a0bdc7b91ac2058a03ec05b000200f400386e10f6a01f4098d35f02c502be02c80fe80fb001c18b805b0eda00043da87b30dc2283401e80f52702089402c91f500ea03fc520904f036205fc2648065026e4d8c9aa84e5121e254c01c91dd1989016e01e800700fa02bc020807d000200f407a9381000e1c64370935f02f605fc369805b15ad02be07a800100fa4e440038ea1015e04c203ec001007a03d49c0807d021319dc00393df102649340848bcf0c42268c36985df0c0e05fc032941e8213204c9ef800700021c64190810910a24a3436987fd26ca05fa03ec075000200f407a9381000e023c03e823910ba2b6c13e863102fe0d4c6ea806f01ed063e3f9880d088505ee37083d681eb063c07a880f000e0894000834f031e03d410f87c10b7601d410d803d000e00040bd8f5901fe05fc032892f121e0bcc0d6872082f7063c0008741007a05ea119c1d912a5087e0c783190001086e02c818e83fb34a46e9418f81ea00f400381fd031e010602089a283fb03d401e8007031e453431083131ba608f44d180110dc6099a0c7c85d01ea00f4003818f03fa119c44641fd831e03d401e800700022b6c9ca824503e6023c09241f38e3e1b1410f4125847205fc6f183b506a204947af827b1edd063e0038d29031d06b613d8ed6831f00f40008dd30d8a05ee9b4815c821f04541a540f5807a001c00086e101ea1ed40af935f062e2cf46e940f5800e00f408780010e32374c36280f5031e05ec370878126be52520c7c10f184e374a0bdc10910b9043e370831703f903d6003803d00021c64250805b8dc21b1c1908b16807b016c087800705121f042dd85b9000200f434d817b141a08943a0834f031e4e4433d825906261f3c9038a4101ea06b20e9c03911c106b688b8f6b21a2442c24e88451739063e0008007044a016c506810f069e0a243e085bb0b7200f434d817b00ea0a041228137117209648fa8a4101eb03d42af417b80b2016a0bac7b902c5053e73a82b71cad04de814828b21a1043e02d800700021ed408740ad99c6460c19c821b114640a401a88aa80b7016c00380ad051208e442140ad800202b402d93e527be53ac1e493f1048a3cda084c6e1044a1dec494405b800e0004056805b050e04249c8815c8213001c143828100021c6437080ad00b61e0440982251ba615bc08488510ffa1fdc134915f0acd042600382250ade374c1da8bf5003a04242b3405b9026001c37080010e3208943bd831706422bcc18888510d864a343a386070c2e01d482782870a2616f402d81b0815b000400380ad1d4202bc01e9391026309149ca4125824a436409b90ce824b0be417a910e815f089438c86e120c2) (ReplayFast.packedGroup 6 0x17b40e089650a5905ae0d385cd0c5a1ffc0dc861d0dbe1b5c1e2816b105a268c1a141b98cd60f1c18383c502d61a5434986910d1e0d3c31686790cee06e4416835106d21b5407f885d171652940e091e128d6312a1b4cdc706dd0d4633b86e10db60d0e3dd885c837319ac1e38307078a17b40e0834306dd05ae9a487ff034e18b42e683c5078e06e4464825f0db60ed41d7864f0ca2101c2198da902d637f470b827b177d06e61e383c5269218b4335835106d206e41cd8b8b1b8e070428185ea87370f141e3835106df19dc07f41b98cee4d2407f866b1716371c0dc87450e190da6707937718490d469a48351130e0d449a4866b06d2206452285ca86d30d441a783c5078e173431681a70ffe187426c93490d2a1a4c347866b228e00b406782b3058e25e21a8c34f078a0f1c2e6862d034e483436b87ff0c3a13641b786950d2619ac41283510472451c8de85ea86a30d3c1e283c70b9a18b40d3920d0dae1ffc30e84d906de20949a4866b06d20d440dc8fce86d34d2434a86930c5a19ac2e6874506d217ac2a180092a564b4ca9891ed1642217c58f436fa69217b41b4c1c112ca1b4a137c26f21d243c43c790f284df09bc3d0879521e909be13790ea86bb44cc3ce87a922710d5e3cb87af226d0d563cd87a722710d4e33b885c86a318b42e681a707be3a4c3ff86950d26483430e865f23c2136406291bc869f19ac0d393da868717d462843419ec20b1c99d8a44867f413c9bf8f5886630cc48068ff505f63f8a19ecf6126fe0b1a19cc9b10b7251443e1870124f10c86990856c831f063c685431f87660c6e100917c863319a4aa242138226084a18bc1cb28b90c2e19d830b05390c4610683b2861f0cec185c20322f90bd617a8cba8613379c04a43078c5a3a2c98f93ed2a890c161018b6882ef06240bb41dd83ba2afa07cc0f9088a1124622416b9bde37b40b5430387f62182180d4eb05390be62228b3885eb4b1c65e42f3a5322a6203dc07b07f90bc60f2829c85db461c91e42eb8d120df215ac3c5054b0a949258dd915950a962048b08853b2dac148cb6d10b22da2145cbd317aa32443788c80850b0004141c42300e906960ec81a313f224740d2914f087509f603c8e611012203a13cd539262613ba039c46900e509be3c590ec84db040c450425989820962132c4230001003e00787510ea6259a12cc41b000103d623492fd01ea4c12057c0af15b501be1e4806e84ab02e41b741e985aa07a2128c43d06a9093e18b87bc848719343ad413b8fd204ea045c0950115037e18b80de8483185430742398aaa1a6a10fc6a10749086ea6a8bc2842b11a4a0242098046093a0ffc03925e507f62e98632837709dc0dd41f3904627d20f4d0c5119d078e01c8cb0835b1a74387417b8c32111a0baca1f1475056613b8876829f4b449c2414ba5a6500c7b04149905a1d0439d8208828b234444d413b897e4ee209bc9cb007228d209acc99026300e459c41259bbe2b9a050c2d5014104465d480391611043e4fc8419236104267d990e70bae43da07ac64b0c1207a2079c51f01e9029e05380f300f103d63b580f51fde52e207ac76b10aa49fa079c77b0c4103ae14c92dc815b286c19f40a788fa164a050c2db2019025e9b3832c811f35041608d9881172e9c01c8b06811329dc01c8a60810b0214a939520810b053409d81471c3d01f66fb8daf1aad01ce26f925280cb11dc638405b876e0f32020ca071d0a0524714400b827e052c70f4007828a3aca000c0070016016c032800100fa01a49a88a3700821f040ac8d670602374a020c00700b6002c51b8001008201cc42e407d990625f2000c065000e002c02d8a3700020c5418f8073010a374c02180b702aa4ae40194065800e016c005808912fa1b8c034935100fa28dc00080652702022a032c00700b6002c51b8089008225f4342806926a201f4000808f1ce2218ca0980ff117239b448780650e41023e7388dd28113001c005805b146e023c310800101124e0418f807d01fe01d40f1822d201640c48138343108a335a047c00100b602249c08007001601f451b806928c636fc371808b82fe14b2044c00700160c546e9808580b6025a03ec0070016016c039cbfb0941019613f80a680b7001c143800700160004088805b00ca39c41cd406580160444000800700b601947388dd302ae1d1403a807d03620a243e0904f054a13b40398813011d01ce912808480cb39c46e9815705120f0c15287c080b7016c003800b00d20224045940d00ca217440988b500e50196003805b001601a4044808b281a0f24144800129d6019411c85988117022c42e805b000e002c0348813011e01ce1528072811f1ff4a33408b801602240ab812b00b600049c8811104d6001c034848f05120f0c265843f04d217543728a430a22022c09b8ce6811702b446e835d2016022c79a90d08113002c00081111ba639c400340658e32167a02dc05b000e002c18f8323062a0004032803305120a043e08dd30aa20bc2032c007007a002a02dc00700160c7c1918315007a0a241408dd302ae1f04019403d863e1282005c0070016019402d803d044a0004044935f26a21a4c370804101d61d1403a808f26be1a149b48de300ca02846e98913078a028a075c23915b608549ca81f30249023e098845b117209149c884a68113))))) (q (q (q (ReplayFast.packedGroup 6 0xb3c7838d411a8620bc04c888f1e2221143c68d0882c3006400d8075093e005c0b082b30d0e1c9499682250c6202bc116828584ba08a68be829d04020bd41d98361078a4afa112c0190792132c07a811282c301d4108849f19be0314060815d02c208a4112822d15ad08961088225015508a6265809f0b7a19d408142258036337c06280c1050a01d4106816102ba089451e82af0b7a19d411442af83c2027428384ff105e2b2c2f5863c850b01d41068d35045320bc32f422583823d9a108c8270155020e9f0858d01063b6c81d903d0f1a0bfa106cd991b5e34ca0a2c2cd05b643dc1c590ca81bf037c108838b021f0b3c78140df9e7e0b3c78940ab8036037c08380ab297a19ac41994cb1ece03040e08085098502ae06f801b25c227bc15994cb0d0e1a3c4198645093e0644a0c80ab038606f40e084cb078a507c63640df80ea006c24f8099021e09ac1168145012a037c10683c5043e18e47c0421f83060a7206fc0750036043c116826b093e337c0eb80370c62359c06f80ef27c2163412e8a3d01062882106c075045a127c04c8095076606047c48f7b0f4e02020a2c66b178217b441983cf0c56197440b94cb155a02a421380c102ba0a92087c49f0132043c3358bc10bda20cc30494cb11ce044a087c49f0157132c56b401f93ba02bc569401b8032005c03a9273085220a4418882d0982007c38f90c928b2337c33d93f128061d2496c91a70036004c35c933107b601cc04a89ef093e132c05583c5076606040a28d73074e54aa055c2670c7247240558fc7154a374200fc01f078a4bb4214801f210601d4260837b07924944087814f86ea0bd41b092bd0751043e00f927307920f5c928849f08524bb41bd908300ea1304416801701de0e0c2b38267029e18e40d18631021e23e20a7c0752392265c56b401fa106007c1d94145845a25da00fc01f06360a72089c31f0539007e1808145078605144168831003e044c265401f88524bb41bd801f00ea0514a7584c1105a20c439683b305ea05f40a784cb13a20dd41c58024829f006403a80db081e0744a448899113623b446882e3029e21c426585db072e03d41a692ba829f103c17182e1066e12120a2d2ed085249cc9288301029e0dec0a2414fa9d601d4260918908ca2b5c1d9822d041a0cec9aa939512fa0cc20a2c42929d60bd400f807524a20c0406d94eb0cf2130441888290e5a07440a28361029e2bec603817d045a3df46cf929d1da9051606d840f194a2b8c5ef817d045a0d1ca44814505c5053e20791e511fe4a644818af715aa23443cd822d05c5044ea07947e803f20a400f8cf3193e39bc67b885919e9007e5ad842925da0e7c1bd8cf300ea130400f83611969007e65a80750982007c9ef8cf711fe21143cd849f2185007e03a93f118b60cdc00f4083810633ec089859519e5044e55d80838106044c2cd8aae8227020c67640a3a0920b547724063a79a3bea014d0b72176296482a4025829e4b8c80c4017802e018a00fc299210d005e10f8075044e088c00b80250452127c04c801f06ea271c39a80e909564e5411382250225007e10f849f085201d42608227044600a400b801f050a28ac1b083d9014641a447d818d1cd220b4a8084cb13d10a161428075068e0d145238059136d007e1578285043e127c03a8227044608947fd8fe107420b1c135834704e6394400f80a3878a289200fc017003e028c02c8a46858f089c10f849f04460abc7fd82251fc20e841428075098200a400b8025058e06347bc838d200e20b4208900301d21e9c02c8ca5078627b2163c3c507922792157c285043e127c21480750982089c012822907160e2451582af105a4b447df899313fe520469d8318855f01d410f84c1045a127c1138223002e009420881ab01d2520402c83c915ad0a1610f849f013210a403a84c1044e088c00b8025055e08b41c58389050a425c7cc882d290210441e480af01d10abe1138223045240343088a2a850b127c21480750982089c111838b14560f6447d882d21c509f62608074843f287414289c882274c6c089832680db0abc01b93cf0d1e01b413442038c9214620cac03918f104de928823d009a2bba08fc261111a13f40348567058e15440b140ed813a026c97b828b0e1a413a03cc819297d00860108c8b00b200ae0138c7880432ccc0138c792a8601d4260914100420002013c0391665008620d8c6e803315bc09b80790cea1a742e786a10d1619ac00c89cf102620742fc827d0bf6476c73240199c9e04dc33580790032009c345807500b203b4010811f0ede1ed441091a90056450c0a5411f80b204dc4078203032a10a4828811e8407393c02c80ed00ea0064345802b22860da2015c1370cd601e433a84a5003212a42e7882d22ee55144e185f08043393c02c80ed026e19ac00c802b004e008459a938706ad04de2b78203026e53ac1b74203939615bc4e7809500b201d472789b513720e6c2148819043e080c4ed421f8d32009c10f82b108be2dd21cdca5100ea28b420d81d1254209621b7d3df0bf50da6013814a86af01d400c868b228610421a8d00920320e347bd434f89360002109c21302b90d0e25886f6860f0d5c1ae40f38b5603ca0dcccc900722d6a0d3c0e50a46495a0b5c62d0b9a069c3ff866b078a0f1c18381b90dae232430e86df02d6) (ReplayFast.packedGroup 6 0x10a404c866d00d610bc9bf893f25d617b43f38177065e527c328848c80d718e447d403d8032005c004849f00b2006c0738e3901ca09ac4c783c500d631444b2836b007a055c2a785ad0a820064135898f093e006c00b83c500ea1304214809900de20442f48be300f6109c3478697114220042e6862d0c3901ee03a82290e6901be04c8075102e532c47d8097124d00f600c80590012006c1e2806b04d6263c4b2836b0a2a0394073801702c601a4a31802d0d0a1a4489787eb098e00f2035c019002e09ac11f870d0c5e02742db806b02ca01ec04680ed0a7a54542e981a117161b5c38486bd007b080c2f4400980b209ac004870d013a00f40768562807b00f41358009047e01d47b0805905422bd42504009807a09ac004833d0bc1002600c803d002e01641358075012202ec0048e0f016a02748d885d300de047c145822d010e30847f3411f823e40b41ac90d4816b0244004807502fe02d408fc11f05960b64878411fa0820b4c80940b5812200f44b283c504d6359c0b1836b02fe02ec02c8075010e18bc2db92210a25021e135828b0846021a048c03d00b209ac03a8f59012225946b3815c812309ac04e81c1051608b404384231161021e13586ed16de1bc45ab4009803200f400b83c500b219ec05d80b5010e02448d880090ba60c7c2008377023e371c104411f813a08e40e281c1078a09ac03a81851a2e190c34285eb0fd6008404a822d192e36dc1c98d72816b09ac4b28d6702c6154493985a6807b0f1402c826b00ea04dc6ea92d30b9603b405a836b030a05fc0ba803d25da49cc010824104c6099c11693df003a3664400837d0c3a40240e183851ef500f6135813700ea4b4c2e58dd5016a06141e28551023e00f40b141858032005c1e2805904d6021c0378d170ba614f49394175a09e09fc13d817f02cf0ae472840b580ea09ac09b805925a6172c076904f02ea09d405a40ed87ae0a8c38684d10aaa15449d540b584d604dc03a81750a02172c96983c500b206cc827896504e2308404e81c101da2e347fa842304723dec14b8f4d201e0e1401f86c100be02d4251900907aa1f340b387eb0baa061208fcde3023d049e1898126867b41444604297852e402a190cdbf0f750c7e00c81c112910bfe19e807485c73314667859719a50abe1578d3483e3393451f81f122b50abe15d8d9c8523319c218428d89be0f9c58d40e19a7e36541668dce81033de415d8eb8803f4ac420b92aa80370b8c00d849f07920aba00dc01f05fe4c342a982e30522006c0d98c1303223024070839f093e0a3426f82a502ca10a425b94bd0b7a508c04086390fb5038617180e100ea0f0c6528731193d0bfe17184cb0522007c4d893b885c70a4400f89b128ea4ee4070801f131e51d414889b1003601d404a82e108521782170c2e12746018c2eb93a485c30af41648fd4858f137c1524291803e1f841e48291093e0abe04c83b285574ea477a4291803e10a4070801b03d34c0c9668b99008e1b2403a82911d96077c0f4923885232e6402392cd260601d40ef81b7044a48e416a8e26844b0af41648e2881c310a400f8225003603845cc804726061f844d88075093e0a3c1e1828103be0a4410a41df8fc20a042658b99002a004c9668cdf299600dc41793bd03be469a148c14704da3cb477883d90742324a136d3cd0576437c8318e8921e20bec0a08158828f424c85b90b320aa39ec85d81471dfd05662758158844b006c00f827d044a10a424f8099136201d49dc829d099602540c185e1131e0842112c429003e51d4028827d1362006c03a9399043e03c49e9849f09960f2410a80990cd60c8426f8228843f27bc9a48f66842b432c78c82bb213d051e0a384eb05de0562108cecb1f45043681b934f059a437a07ac25d21960b3478c40a783ae085408c401f84fa10a407a80a7003e006c1c1837f1d4a0de43e991b9106619ac04a80d500ea087c0d540f5814e007c21386970706544a056c2cf1b15029e03a801f021a4bac05680a7045a03d20b0d317278103d61e18ad6815b118c90b40a7802e043400f92eb2662029c66f835f003602b407a88d3052205843358973012905864198be3084a34d40f08d72814f029c798410d8036061a07ac01b00ea0a7467a8d0701b61cc476f40ab81ea401a00fc01b00ea007c055841081eb411c1648ee2815b026417a40ab803e006c03a8735015606ac24f809901de02b410f8094815b006424f8099002e0a74114817d173e0eca055c019093e005c60980d5110603bc5cf920f0451020e6ca8db1057a367200fc0ab0422007c21380bb0106180c32180f10ae22282041c0190176109c9bf8cdf01de0e0c13681df0c6203d4265401f8422127c0558cdf003601d404180ad055a0314417810d0cbe040c10684cb045a007a086ca1b27fe35bc9ca408380ea006c108849f01560584086825d00320894769807500363b7c3d38d35041a337c41780990b324b2c447865f0106228411481f127b60dc2112c0750036083411282d51b6220bc17f888f0f364112112c075003608346ce801b202a01d441782ff111e1e3480b410d80ea006c0b08211093e02ac66f822500fa0abc16687d91bf20bfc41792cb111e197c15590f520ca317408685c0855f01d4112807d1e1e2f146ac882f0132223c79e88450f363422112c07505b6)) (q (ReplayFast.packedGroup 6 0xc603a84c1085202e40188e8b24a2263c11f836725ee08f4a3a87e10bc20c0c34280110276099c04a82e10422042424f8451009f0aec0a34031817200c400483ce806302e402780750852127c04c8ad3006203e4975814480630a9400b842903a24d4c018806b084e502c343868f0d2e015c3f5824a80d701d41528099085201ac21481d1013201d4260840f105a12ac2aa831900f503e603a84c1045a026421480f90226043c0a2c63920d1044e12e863925760d14806410f905220b441894032a56004ca6a83a681f318e46d440b9809e0ad48dc804f001201b602c8112809f10a403681d10cda0514087898f29d6005c03a84c1081e013c0d7849f09be0de416980b901f220b42559501049903e647d873503560e2407c41d188ae006a0d7c017002200c424f80ec809f051403694eb002e2ab48c483c503aa013c0348ba526a206bc00d82d303b906be25587ba809f0744556864b231211940d7814500da005c1e086170ff208ec02c80ef006249946c1804f040508ee556865d0c9601b40ea8465035e10a428681d107821fe411d88332312224c4c7883d12ca2b5a11dc017095601bc00d41d180da46244498aad03aa1974325898f29d610a41bf8ea5075e1a4441984ab07ae07420a2c42908d2137c0a2823b075e0de211dc075098210a403681450c6203bc00b80730096013c008810f131e08ec25581ab0e6a0e345bf8261155a462412f865b0646306c9b687ba84c34d8c190423b88d201d4260842929d601b431880ef002e01cc4c7840f04760f1402b824d80f62b5a11dc075098210a4a75806d028a18c4077866d002e01cc025804f021e263c1e78aad23120eec12f83b30cb6197408e823b035615640c08308847720b43ea823a83bb0c04188833a828b01b431880ef08d2137c2148145049a0dfc75288150bd10516214806d021e11a4193811d0652051400b80730086263ca7584ab03b90936214806d021e11a4193811d0652051431880ef0cda005c03980430096013c4c794eb00ea13040d58735071a2dfc41381dd0ed2063c04a8183162625943db85590cb62ab473341dd8efa1b540e8c96515b50516214806d0c6203bc336801700e6012c027810f0d0e1a3c34b873f0a42205c125872b0ab21d8c3ba8de71141043e00b937f084e02ec03986310d1e48dc00881d1006d01b62148075098201b4745925106ce08f4a3a87e10bc24ee43448015012a0dfc1708109042a0844228838d05764e8a036c429028a043c9ff82ad279e4624009802303460634036410f80ea10a40a281dd19be005c260840f08d201cc31884df13ba004415994cb0d1e1a5c1bf810f150608b412e81d1006e05e4029824d03220f1495d424d8cf219ac08185611066072455787d7073a29b41b188ee83a3359c8c48266821f0744087824c83bb108423493f0821f005c0d193cf00e64bd418a810f006d074603a822d068a3b4c09781411e9a394c6938b710232011401b4145a9d601d421484c1028a098409581dd045a0d1476980d301ae01d4208882d105253ac2148301239a127c5028b3703a22d7a0eec07517be301c0ee8be484c3051403a94eb085209845418631089e127c8344261828a10a403a8261093e137c1bc92bb06e9098603a84c1045a0514a758017085218c424f906901da004407c41dd893e07462229068828b01d4a758429098211940e89069078a0514057822d04c201640ee812484c34e545de82f4815f02bc5414145878a01d4260824d045a05120e8c3c500ea130431881d1045a237a0e8d189023a18c423283c500ea41a455681c9082220b441494eb0982051455f8ab715660cec5368a5f108247340be84b30bfa5224333851b1a624a3a0a2c3c500ea10444168829049a0d1476980d301ae0c048e68b5a824b049459f40f984c2113c19880f91899043e589840f00ea2f9454181d101a609340c580952542301205cd353009648dc932818d0172315a07ac38901ea0b6c08740df828a037a1a6cf811efa0e847bb43478a8a0a243dd433d8e4a00b200cc0191d59045e00c811680e7006403942ed80320bb20d2c0190349052600c81488477006411d42498032092218fc0190bdd0c4e00c867285b300643ef42d3803214f2150c01909890a5e00c84f0851700649644285803247d2125c019049509ee00c8f4484e3006490e4241803254b2114c0191021082600c8f548407006429241bf803218d20d0c01910c9063e00c91ba830b0064a52417f80323a9a0bbc019290905d600c86fc826f0064381411f8032262a076c0191c7103ae00c8516816b006493440a7803247fa04bc0190ee1024600c91f8811b00648d840878032461a037c01922bd00b600c86a28043006401640098792002401080af29d601d48a093df23722df45f28bc717be03ac602403d853a096417a400980b209ac03a83c5002e0024207801b093e00f492884c1085220b404c822d00de01ec2f68319038215240b2407b853a01d4116809514ce329c17a8d071a160d1c222900c80df006414e80e70aaa38e418c917d012a299c653818f05e900f600483c500b200f424f801b04d601d42608429013219b4116806f1d1622cc9e1406f893e01d420892eb014e0a1201ec0190012127c02c801b002e0f141358075131e039c0728e39007a02740e081c5037e056c5c691b10ba6) (q (ReplayFast.packedGroup 6 0x59400d85790a564e5c17283b30c7207a47518f2d04da00a2065c72919be0b5c74740118fc20f24147882d009e2e6402389b126064b345ee8df524b6209c41793490cbe2284103842b008e004c4d880cb1bf6051c3dd94510022048e62b8c4a8023004c008812102460c949094147808e15740ae885d12120f849cb40cb8a52051c10a816510ba032c40d8084842b17142bc815c828f1f0c12187ba80172f24005404f905a1f8410a83c9042a051c3c48b990c96196c3568985009e0fd40ef404f9732011c01789b126061f8414083c3051e127c119804f05da38cc7998ef11e7205340dd42ed857a028c0318ef91dfa02e471342339732011c4d89303259a0c1c0ee93cd05660b24119908a856709b484942338592028c299923907422b82027c2d5009d085611981d9028e2e64325865b0d5a011c98187e10d920c3445087eb080a1f2c14787c3042a16cc0ae93970b424c0c13192cd0d92074c487845b01b60c1c8ba82478306334210ac1d91895051e5cc864b0cb61ab43648223028e0c34450801b08560fac176885c840f460451341479732192c32d86ad003626143f08281079a051c9c68609048e2e6432592cd028e512432d86ad00361f84147828103b21974023930307d6081c0ae92ff0b7a0acc2be8488828f2e64325865b0d5a006c1e6839f0fc20a3c14081d9130a011c01789b126064b344508405040e04ac0a38211042a08840b48323064e38cc7998ef106223ce2193c2bb279a42ec82a83111cf50c8e3f0826b1732011c4d89303060e3a24873906321e2017490c86ab09d603320ecc1d9085508ce119842a86433a8c894912b20fe0c463d681ba86131b5419e430793623c2478786af1732011c71492cd1d7e00bc3f0826b04c60a3c1408f0d1dce13ac3cf805d04ba25ac4b8891710fa52da17dc2fb25390c160a580ee860715dc391430187ee532a17ec8330bd20bee33580d485ef24748e283cc85e318b4aa2899b178105460de81c3119104fe04394b882730f2c1e681c1052904ce09f81331c5104b609c812c800f3adc0a88006855b0d441568fa707163ed2156c38905ed0a9e15682a680d301a470142e18cea50f216bc08707c10b4e2a68998858b0f9c24341b5836a0cb215ad011218e0e247d742b3a8361712156c2ad20720e3480e42ad872a0e2488342a79f723e041c58fcc84fb09f481f901f071a3e1213ec27d22120e247eb427d87160e547dd4279816a2d32130c2e3016a04541268597175909365d980b5199d084e5d780b51991082e92d83cc828f082c05a81470e623322105cbb70e622eba0ffd0011f420e2484e41ef9fe63ddc1c68fe483d70bec9a340b5816a0f4c23a41b5876a0caa098c813289d02d605a824d08e6074a05ac131016a01d209bc09b042502d605a81d308ea476c079c1b5022902d613c839f03d6123c09b848309160f9c1f4848f073e0f2c00b81eb0072123c37c8333041629b45b581ff02921fc4a228819033a10e404d87e516a6189c05a8b6501e64f444d389a316c21d2c08d80fd099a07bc31b82fc81e750644f782610b7203cc094816284c306e425c80d5095a4f3478440b58cee17349a4866b02ee02d4208946b253904dea22803916d610e41cf8039091e005c37c8b6d0666082c53683cb03fe026c8ab828b026e4aa48a68e8324b61c045b28b530ed605e492c90dd09da2d8413081b884df09bc243832e84f300e442d8b6a84df0cac1f4832e84c709f401542618a3614d4396827884bf021c428425d8d4e1b4413b86f6825b2f2475b812d1e15093601c8b3e8497437c83182fb212508ee0f992e4842f104ca478b4c84071c9415840b1816201d20f2d3a321ee0b2478941dda10e08541648f0283ab09bc18387a306b906ee35584eb037506bea7488f6821b0434585414ba46e47ac4f78669228d051e4218bb7021b03dc004810c828b07d409dc0571ba5045603a8c8b16d2108c0008843093e210c03a8c8b16d2108c04c8001085200c41e483c30bb504361828aba81434d3c050810c820b43bc7d78395202103e60f380f905720adc6d140f99bd20afc6cc40b985de4d1a058c4cb03ea0f0c555800101620454082866b002602e402680f9070a3e641628ebe822b4b34a0788348163000415c82d1020a19ac009804d00a202e407c83851d7902be05880750062015c06492d31ec21c7c96c8b1301a602ba058c0750062015c06492d31ec21c7c0588115094104be03a8059053a108c23f411388460a72084cdab166502c6018807500ae0324058810905ae0b449698f610e3e044c4b2813b028a07042508fc32a0a03047a6812f14d9051609d80750062015c0648f6125a61c7ca7d8944827700c403a8057019204249698f610e3e4b6402c82f08227015c03a803101924b4c694834a816301d402b803101924b4c05886db1a52098a058c07502120b5c02b82d1006203247b0811300b21ee480881e50161044e018805700ea03247b092d30e3e1ae43a4866d02120b5c1688fe31b324b649b7811302965414691900d13f640241d092be8227366403a92d31ec21c7c35c87490cda115496c8023018a031c153865f104a0e0410b900905ea0e1c12c829c821f189437780f6821300c400040f981f23c0c15c8ef481f30b4416290868173500c4df407b95a600244bb406b95f6111457140578762) (ReplayFast.packedGroup 6 0x38415782c1056e350a048c45f13b9008e054871f00ea008c048801b25b202f60fa80af84ca0a72048c0a90e3e008c3a4801b2192024438f92d90d72045403a84a1015e3d640938adb00021eb4099407b93ba0a92011c0a90e3e35ac06380c5017a034400987412286030411380e30046173452089eb0cd602fc1428c5705e217b432781850382054403d402381c600ac054871f1ad602f400987412286008c4f7839107f21282071c02b01521c7c6b580c7018a02f406880130e82450c0488075104a20ac05f89ef015e35244de865f00020e3c69940bf812202fc03a40d180261d048a1809100ea0f242658d4913d6209408140bd905a00c41e489eb099502a60548059017a024406883c91ba61284152845f013d034605e8091027502f605e849f002e02a40488075105a0094418803100b210a426583c307920a9406884df0df60de48fd8607052d034603a906904c6016421482a5024a137c1bc837507520f641c58805200102f641680b1a81e49444d88c728153006c05480b12282027a058c075003600040488113028902a600d80911ba5027e0588056812301d4077856703a2264c0488043032e224c0ad84ab24e6027c1508073037e03ac1cc8269022a075c12283371e8606c40718799057e38ea04fc07501de02440ad84ab032e00240e880bd0152027c9c0800101ee08543cc87b10f8a07a205ec0751e8606c2054c091008603c40778009015208e40ad84ab017a224c4c9838304a207c42c48605249e1b044e284ca812312ac7a1807501de00244c981d124e6043c2658c130cd64fcc0488749249e1c7c0008dd5025e03440ed410f83a24ecc0e88f43054603bc10e815724e600241c18567046a01d4827800902ce08848c4810e8443099c4b28ad4843b49cc1eb81d109423d0c03a80ef001207449ce82df042a220c0b38af6842b06c43d5904e84232134a554207a03202e68218ff301723d42082d03f020a0adc85c4167842a084410381b702ce394a10ac215043a06dc758421d90060adc73a42159efe06dc72b421185960afc91c42079ef60ae47bc41f99f6a0adc7d241f18b1e107c13d852701ca094203dc96500f507a671d82bf202d043e0878976822f137c08b80ea83af418492741bb9d1e075c4ee905f03e1069627588a7006a21fa0cad15b13ba09c20b4c027166104b611e8367002a0baa015c02b025a25b4599414793ee004c95a4143a7e20bfa015c02b00ea04b40958263166624dc61f8459066a38bc0d18c6f279e2cec20d90888267415c769412d804e04b40ca8b30825b016454b40cd88de4fd2065ce2f034902e613a889e816700249e8407f806a06ea03bc2270611018e0049150809f102c077400b8eda01da003c767009d00160038005001604cc71a4007825a001a027c4d50df6096a005c00b17920012017c95f118a2564461887d0da2017435584eb14b21bdca03807e802300a43f0828f05020044416804f04d62e64023802f00264c0c9668827105e07e403180b91f66418c10e80b312b60fa486590df074205a419140b3905a1b2496693031732004c01780470fc209ac027801105020a3c0148827105e07e403180b9044602cc3e69199154e15fc239824b184622e205cc0b9260620b49668b99002600bc02387e104d6013c0088281051e00a4413882f03f2018c18389b10592032c0599091209242348cc879f08e606ec069890e819702e496693031732004c01780470fc209ac027882d00220a041478029104e20bc0fc80631362256c1f480cd0196051c13140cd9af635f47d68f8f1f6207cc9a382e50561032e01c9303105a4b345cc8013005e011c3f0826b009e0044140828f0052209c41781f900c60c1c4d880cb0d5a1b3c06640cb8d92088c06581d281731b2496693031732004c01780470fc209ac027882d00220a041478029104e20bc0fc806304c6088c7448e87044a38fc0ef8e730f3e1ca474780cb022a1eec3b4890f031e060c1f140639362098c111806312b60fa405c814305aa07a47188e211c5a1e7c24a872904423a3a0a1cea30422392a05cc9b100c60fa413182230172081c0a18321042a0bbc119895f151623643d6849506b508ce13182111fb108561318f95042312540a3c2dd277a051c1e642079e5a3ccc7788f390f5a1aac27586d105de0d0a05cc2d5040e02e40f992e505ca08447958eeb268e3ca2108c2d504661e8c10a811504223b1a119cec90f4e1254110c11505ba1eec3b4818e842b0b9416a87a3268e045475d82118f761da424a818f05b902e616a8d531a9e34dc05c8d4a840f0b546a68d391aa202e46aa41f9805210aa0f4cd0d1a1e197a0efcd1d1a36197a066cdf31be102ce01487e1051e0a04416826b1732011c01789b12606018c18381dd279a02cc16480a30d5e14cc8488e730da2229c3cf84eb0fc502ce41689b126060c1c9e684a304421f84147828104d62e64023802f04c64b3410890931d12418c8788169016613ac02e86d10d560c8c43780cd06ca257c14d868280c7018c16a82bb064e050c73d406383be1e9c03141df9dfe38cc7998ef11e720b9c27586ab0da21eb41a14063857a028c0318efd1c4e4d1c72281ba828f181ca5340298fc20a3c1408011105a013c5cc804713624c0c265849f0786209c4178b35277a02640ef8609234e07e4152805902ba)))) (q (q (ReplayFast.packedGroup 6 0xfdc1f783e904c60f2c144810310ba243c45c86fb0e0247340a0845b01b6037c08382a7055a0bbc0b340df8142037c76782ef1da5040e74783f707ea0fbc1f4801704c619dc8a6923d0206080c392808713de1c0415382ad02ce0bbc8ca417ba47e3d9c0d683cc82cf07bc0b38395071241c20b3cf9707163e420a6c039198904b6215803904c62ea466882130396060c94981e2823b192c8e740e39e5e0e3478a40d790624672051c6c50446217439f881304bd02263f387e90059021693280ea81033d9c18c89ee80bb05740428088808309e4088403f8102035a001c003008100be0c1819a801b0e7c4d88499075a0474006802f00ba0b249e680a3212239cc13b803e80bb3b9c0bd8f0d1e1238a401fc05d01c64862017c2d505d900364d881b7001a18640b38eff1e723ccc7198ef105d200fc01741218332098c0968121001a1142096c199025a0b2415e81b4825b4e8c1c682aa821726c4215812d02160f9c24c811d036e05347798f0d1e123c1c71481eb1dcd053616493cd209242447cc8e730a6609dc02e814d034906de1598f0e836b3c0c789838d1d7d02d678b8ec9071a3cea045c08b016a3342096c263021607940ee838d025906c60d8842a806b00d401741b187ce062a0cbc42b07d2062a0c7c39507163e6a0c5cc4b238a3faa034c069027106261f7842a830b00e4123411387de337c089417f8e8a008a0b8c7bf28d616cc1dc416d84c62d34314819a82d702d4088416983a63352070c17107ce4e7c42840ab8156038416082db2179059e3308f2d057a3be20afd1f305e10536131817d03022d92001c153029a000a002c15f000a022604480b5153d05660158c8a828b476c40f8677105e04ca09bc009046904b67658f98824343dc7d9838d2195042e4d8801104c600340858ecb057a114479983e7007e3cb417484991c6604747788273005e20ec79c411d875e0a04096410b802200344d882631dfe4e8c75e838d1dea0f9c24c810b047e04b41d782ec82170a3c14082ec801b098c15d82d50019035e1ca8a8c81030b3415b83951d7900ee01282ad06ea0e2c1c68080801b42f40068fa3136242dc3599475136242dc24c803b1cf500364d890b70d660e3484f84991cf600ec11f812d21760e7c1d7800d20aa245436882771516094a01dc03b04d60a3c14090bb20aa424c27586d1005e035c19b86f681c33c041618f3e81b310ac62581d9121208da060c0c1016e061a038c1d502290196014807500e2179403240719026005c41c86c10002082410b4065a59a20ac33680d5130d00ce3f487e702d600b2014c021084a20bc4168263002e00cc032807100ea127c014803109960f241e185e70fd21f9c7b380d900360ecc17a92bf06c2080439a917d0232337c2b540d980620f2424f8059034226ec91b870505120cbc19482a5023a337c2b080e080e30084215406580420192019c021006601969ef842a806720b4487829d167e01d424f8029006201641e483c31ece48dc05082f916d9008601089ef01b20514966882d105e2cd403891eb0096083c06a9237258a042c019806510b900ce416882f166a209c1f483530c82058c6b2803282170484a3585b9063a058a038cc2b105a20bc59a807500e2476c0c3890f189605949e2815d0b72359422d87bb01b622dc1dc8d591a6a0b3c6a140719856005c2bf885d0796082435d8c4b02ba061c18a829480430364615882d105e2cd400b81890316059c1e58021026e312a010c82d105e2cd40b383cb002e1fa410480d9031606243f381bd028a056405d82a9004248dc0168257021601c20b3c0170fd208243f380d9259a20b44178b3502d600b4154818702b3048442e40d9905a20bc59a83cd01b2254a0a2c82d105e2cd4413801703824d040c8816d02e21fa43f38145079a0aa44b0802c82a3057404280c7953e02d4063411f823e0f020a2c16f031253042064121802e209c41681450f761efc090816702ae05440ac83d082cf06d419582890795056600b8151079606d40b589950e56063a0a8c7bb0df60a240c7832b0e562652090c82d028a1eec35d87bf104e47ac00b819113de50646bb88a111ae05bc12081512276202c32085b50cf21c2c09083c7051209ba0a8c53702ae06d4a8a826e828b20b441380170ed21d8c0c78191038235dc0b789ef041e10ac06a9237081a16e41928162811f079c04782b7057634ca0a0c3ef0e3e516400b8831052e184c0bf413ba6fe01e4099c3e907de0fd411d4127a2da214438c808681b3076406c411385224b2a063c0c714f5043e0638abe81ef0f9c21540e3918a256445e891709d6229c398825c81af13ac4b58971122e21f445380d70cfd01860308020818f031c01c8a6c818f2a7c06380e304c600c421483c314be29b41798a9c81c720fc19d802b00ea099453640e1804616fc3df40c780ea20fc19d802b14da099405fc3c9006101fe14f8cd080ab34bc6ae838d1a89009e2e684cb017e031c0288055009a01d4140828f004e34bc6c28d7b1aea36240a08159066e01fa013c6010c16144c2e681b7004e0b7401c841d158e03446ff84eb1c09034606283cc818f014402680750026195c32a86530b9a19146868d1103c205a40ef82dd09260b5415d82d11a4234ac0f38d1f07d2500a062c3dd0855009e0138adc817f2f7402894d48153) (q (ReplayFast.packedGroup 6 0x66c16081068143002c21586b518950226005826307961b4c098822d232a01a44f8407d875610aa03dc1f91f1901c63368819002e1904543831e80d3465414c8cac80b7068c02d4063830a098a029c66d1032005c0b9805329aa0922030d3031e8610ac07788190bd1017e1e1803080bb010c05b8060806f005c04d81a904f500ce7f5807503a600cc0d180fb0cf2002c487842b01a620640078cd10b9a18b44808187105a17b49d69315123a01a2007ccd5121e335c3f78a2f146610ac0d18263081e474453392a1127a08bc118863f039a073c47989a5275a471448e88b9085a326442385c9033e003a019c1d304c6103c115934919a2041c48740218166312a005c00b00e9004e9cf94e110a1002e009842b0016004401b882d004201f410682db059e3502010c00b105a0fa441783f70066017c010801300ba002c0088037006600a445c8d6d1b66356c16d8e1c80bf017c009800b07d200cc66d801100c618549a6802907824d2c09c4063801620bc1fb80210065017e005882f07ee00cc3098021804204ca02ec03300160044009801700ba0fa4239923d22da15143fd87f70e4a00b435d81388067004c215800b0022004c019882d006e098c02f8063147a083400b83e9247a45b40a287fb0e4a022401cc0f3005e2d32019c00b105a00cc01c805f0016004401b801304c6018c1068a3d00ba01c403bc185121d01c61fb800b0026005c42e9333105e1f9c099890f1376034c0b880fa80bb004c2154033802610ac00980370016004401c805f00ba3b4c4168eb91a66098c00b83e907ea0fdc0508495105e04cc0f9885d121e060c0be8cd115d61fa43f380890066068437d83ca80bb017c0058011006e098c02e806381ea058202fc01303110176416800a8073002c0088037007234d46a182cf105a356201cc00b00720b6c166882d1bf100e600580111b3a0b544168db08017004c0054037802600dc005c00b085500de01c8037114200a49434039802610ac1f48013007202ec02e885d0afe48f4303861b12a6071c03191d280bb004c60e885c807320b401b8011002610ac450928723b600e435d87bb0f8622ec52d8965069100e60098011006e20b421583ef07d2228494391db00e20b9441787890176005c3f589910f9600e4095805d035e1efc6b288bb0772039c08f826303a6243c668818319320d3402f8f8f1f560e847d3405f845a0b3c1ad8fbd1f923d1c7ca88dd0742017c06e407184c6074c4878cd1030635f40568d7280bb004c21583e914b616e40ab85b31c9a0ee46fa89528073004c0cb403781760c0400980170b9a00e441687e90fce20bc21583ef07d20fd401b85710c06469c09d82d913762a1c0b8847a806f02ec078803701d100e601c85cd00261fa43f3882f06a604ec2e680bb0602044c00b842b07d20fd416c83f30bd646dc3048961079900e62e680bb0602004c441923719b617943f487e708560fa41fa803706a607cc01492e4806f51ac03b92588027004c013c4cb0061004e0098027004619a405f8f67280620b46914027802620a401884cb004e008c301882d1795009e38f80230cd2173421492ca802710a4018849f0792132c335801300360164013883300f6532a013c42900620f0c009801b068e0164265866b0792127c1528037005206ea009c4290062132c33583c3093e026466f80130176109c49f937f06021a3c2f480291196009c2a585eb234e00e402c8347006e095201cd161022a00d67e887ad06a9009e3df916100e1004e335801319be02842b084bd023218e2009ccdf13621ab42b080bb27a5002e005805d07ee0fa42f491cd0145002e02e83f707ea0fbc00b800b281e494495a8147219220c40098047004e20ec0688df524b6475432f83b9052e42c41818d14801700d402e807507ee20cc335822b07d200e405a9145043e0ac406f800b018b03cc5a640b580ba01d424c83e901be11cc105923c806b01741fb88330cd641b41f783e904c6126441d8035016a0504071849705ba031492d923d121d05061f48ec51d9a125c4028cd4806b017403a906d107612641fb88330cd626c411583e9002e098c0bc9475228a154c028821f032209ac14083c70d12065415882e5006a05047208eef1e563cec1d0808b093a1f7464d41418f5a050435891db02d10506131840f100a201c0458505037100d67148f091e1a00d4773403984c6103c01c80db19e2299c66640df88b6036c48740c587de017411583e9007203141e5828119a200e4131840f0306299c7608ec51d760e8464d40c580720fbc131805d107602d424c8473078e334407f81831c4209fc0da405d84c601742398075018a0f1c07f822d121e074c207891d01be17b4045810794ce335206fc3e900ba11cc1fb857f239a243c03a845b01b6062c13180c5078e03fc11681070382388c0ae8ed31ace09cc76740c5818a017606f83f707d20f2c1e68141027207042a288e5238a453442e91cd020e01720a0c3f707ea0fa42f6814110ba243c8e69213189604b40a681670e8615d431d87c082cf312c2dd814c82830fa48a68c1d049e312c04d829481bf1ba41fb83ef07d2005c1e583cd01be0aa4081923d0412476c3f686b9297a03cc0b68cd482071ba400b826310ba1bec3828701239a243c0e9802d0cc633443ea87ed0c52335206fc0751d1e) (ReplayFast.packedGroup 6 0x72001c025003a01d401082630006192c0e4885d121e074c3a08745105a116c4a98c4b19aa24140af808a8007008442e801d106220a4416802500ea001c010800b04c61d043a2802902a2023c054865f0186361c2bc81650006031a014c0ef1826057c06a40258052009400e802d801601d4016805f09be0084131842906f205fc0a7402d85ee10aa014c01d00ea008400b849f10ba10ac0e987450e7611c41f383ed105a037c1e583cd0206003c66880cb0065009633c801d0042005c0258029093e21743a283fe803b002c00b801d093e061c0258025005303b404240258016007403a849f007623ea00ec075001600a42158021003a0f340c8837310ba206499985cd0016061c4a98c1303b201c200ec025004210ac40c885d000e002c0c3804b23d60bf4625882f003a058c2dc876100534e3c04182cf056e378200ec02108562064005818705fa20bc01491eb0096217400b80c12446055c124946b150e04a43c3801d0d2e14841b68312804b10ac01081d30016005c0ec8c57030e03240259265001e032c6684007804a07040218049004a010c010885d006e07041e8829324b2002c03a8007182602a2003c0210086217439d8741106220a44168025006e07041e8829324b20f34022801702f6086c003802c8087009400b8045006e127c07681c1004201b201fc00b00ea127c834803b804200fa01bc025008a070401b849f058e063201bc02503823faa012c0250042002c00b803b105a061c02180750356013c0aa815b034e00dc487842b009202341e580cf00c5013e01d8021009e0a4c0198c4a809f00ec01080fb00ea002c012882d030e209c417826301fe08b41a280831b32451c8e940438076002c0128021105a061c021885d248e012402795290245013e0ad87c301360274543936c80930084005818710ba0f4414987c302b63faa01dc49f00ea008400580170076061c47d805b007f10a401883c30c7100ee4168025804a10a4012849f0042005c01d80090062016404983b3053a03b418d403b804a01d400582630062132c1e483c30cd62f042f8804f0c56012401d80a5003a0de2012c075007e0084012800b04c610ac0e9890f1032014c0d58833030619ac668405384c620c4a808cd10fba335201fc0250042002c131803f096a074c487817d03062bac2f68cd0804b0084005826300a601d40128b7f00f6008c2ab85512a020414449805d021e002404a8183021101760a9813d1ec9016e021807301d6045c03340538016014c03a802503b210ac00b828d00ba07ec02d81f680a7019403a806f00d206c40aa821900a501be625826302b609f415687b1022a0554095849d00162dfc41887412a023344037809b05260a1c5758207030207e2037c26304fa04ac24e8021079603fc02983d1045a0edc1da81c5013a36dc05c83a726b901a601083ad05890196005802500e9014e010826301fe08b481c81ed1ea100860108074808305ac66a402180a6420c01087fd079a02cc06c40398072098a010d08300420194029800b085649040d58063008100be005826307120b6c7d140219026005c0348021014e505a010c8312106014c00b842b08e60f3401787f70ff601bc26d8020805f420c2158473079a0f2c03280f3169a066c131802f00d2204c029867722ae213c92083e107d6312c04d80a117ba0b4a050c82d04c6307c2bb8cd522ee1f746c64069a10610ac418801700d21fec3fb806f09b6420c3fe83cd00a60082034c82d00ca420c4098053002e098c8ab884f011203cc0348777014211cc92083e7018a312c1e68c0d04fa00bc0cd809700de1ae436184cf19aa1f747ee8fd30f560812051c00b04c63de40c78fa48113005c07b814880d3420c409884f22ae20b4029826301e601a404483cb014249041f083e71896484413e809b12161b7c8c282e28143420c215408981e6420c1e38473011101a607990831026213c8ab882d00a6002c13183cd026211cc1d6921100d209f448581ff0f560452032d0831026014c00b82630cd601942f68833178217c41e693f30c0e18ac45a943122ae0eb46068177012e493c130854904f9019684180a10ffa0f2c33580530c0e17ac3f4882d0b9a204c33b800b002e098c0c381ab0ae210ac06c806507e6076c1048249051623ec1f881750a964654079873505c60e2415a82e91ffd0286416866b2106014c0059157030e01962e688130cee10ac23983eb079a0fcc8db4053a106204c33b80170856014c8f582fb00ca0bf44428747024d0196409867700a60c148f582fb01ca005c336842b0096092423983cd0382002c07086b500ca02842dc875502c6506409440a180ca014c8f58017102619dc17d866d0856012c1828249019211cc00580e10d6a0f2c131840f01e603148ca8cd5022a044409a824d0396067422687f10e9a03f495083170336046c0ba8cc480a7002c029882d030d014e215881301c2002c00b80530292061a029c00b04c603cc66a8053297a02ac3ee819a80a7204c21580e1018a002c35a80f308e60f3466a81110396070c00b8263081e20c402992a103361734aa2945f01420fac09340a18cee005c8ce8543249e04fa029c831102610ac0708473079a028407980c5181a070c0de800b0cee005c131840f01b606e43a380530e7e049c09f80870ce20fac2e185cd03ce))) (q (ReplayFast.packedGroup 5 0xc4c340078006172a002c34f0007001c002885d000601d400880b1000601d400889b1000e006c00280170cda17a408a829d0cb2205c45986ad168649e401a868520c21df403991f7061d0016001800500ea004405888130006001403a8011000e17a400d400580ea000c0088005297a001c0798b4d033608ac131840f020d00160018005229a15cc8ab40058856000c3628677002e11dc23c83eb000a2f3c06b813e800b19dc003882d00ea204c00192b5002a00346069251050226c4a0793b9008e1b147a1800b002e098c9278097272e001416981e700aa465401c82bb0dfd00369cf801307ce455a003c003002e001c362817f001a0224145400d83a6000c00380751362503c00893b902fe01fc3a28f4304c633543ee801d01be3b32003c075000e0034001883b0f761f0c008800b08564b8408e8819239a20cc322866b021601442a9947528f206440c986850d1210341e381bd0386084417081fd23e6312c06c8032800f003400180111362005c026800f00c20e0c08e80072772008400c816b00823344001822b04c6103c5338b4c8043000c006883b0f8601842d9800f009a488c21592790d0e1a144c787bb001600843c380cd07990086006807c801f000c4c7800d06720182006c00d000651d41e4849f000601440c684df00b20a92006c00310760044005800f0332048400684291555003e0018011136231cc4c7400780060044215881905f9000e00180210016098c0038075093e003c0d588fb004a05f4013842900620f241e1806b0249009e00382630016000c03a800f035600940be8021001201641d940258016001c03a849f001e23ec0108b6d00be2ce42228429167d003e0038023093e000c00780270366017c01689f30aae0092013c007004600fc2ab8027000600964169500801f001c010803102fe0f241d940078006001c0108263081e243c0e9800f004a00a407f91d90c5a334403a822d14ce0102014c075004a008400180070016005c2158819005200bc00e866b0c5a071c0c3862d0ae208a2017c0290006002c0d54029804a003c010890f10ba000c3a2882d0bda04b46259225029900964a9800f801e0f3448e842a801f00840e98cd5121e000c0038263081e068c0e3861f0c5a018c66886650fba299c973835f00ea003c16080a3105a00ba00ec07704c5000e00e8003004600940258555005203a44168080805300740018023004a155c2aa8547006e00240c8882d10520402012c037003a000c0118075000e002c04780a9004a059441482d2804b00940108029061500de00e8003004600dc012803e806f05bc32e8651026e052a014c00302fe) (q (ReplayFast.packedGroup 4 0x4c09780030012117400040038002001c8a0800313ee05fc048830a8007001c00180110015000e03c9391000603ba003c0070046004400740078022001a009c4610001000e00189348023000c03a80012282015c008817f0179004602b89190001002600184a08003000c04f800300ea005400b800300262cfc0008075084600f4a758011142e002454e4015802605fc00a93df05e9005601193f1001d004e0018013002a015c0008075082e00f40bf801780b20d02009c003000201d420d801529d6015c009810d00064f7c0bf82fe8027000c00080750836005402b91b927be30c404c8789282a004c59c8299002e2c4c377833e802f000c03a8c0502863d8a00ac003000201d420b81f48027000c00080750836105c01e846b1659004603a82591771003e009800f0021004e001800f000e1d140578074802300ac23f400f8006005c03a866d2906204c00793e9228202642368cbf0e7e021c42780111ba600042a8801f022a0f2458c82148023000c007914100ea00040088265082e2cfa008c009013211b4225400f8006204ca4180750cda172c39f87470022000c6e980e7002e021c2e5855101f2213c00082170492003c3c0890b042a0564132841d169d0046625800300ea229410b800c801f000c23b84030411003600180008017) (ReplayFast.packedGroup 0 0x200140068b4d050631e2000c009001a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37694 : (runProg 6 (evenMask 217) (s37694,get4 s37694 0) p37694).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H3_R1_H1_R1_H4_R1_H1_R1.H1 := by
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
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
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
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
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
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
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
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
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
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
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1084 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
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
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1257 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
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
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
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
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1479 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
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
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1525 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1527 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1536 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1566 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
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
  have Z1594 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1596 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1597 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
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
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1633 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1634 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1635 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1639 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1641 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1645 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1777 := (m.upC 33 1 [41, 49, 1] (by decide))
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
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1852 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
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
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1989 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2003 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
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
  have Z2052 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2059 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2065 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2068 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2074 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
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
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2179 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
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
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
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
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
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
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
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
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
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
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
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
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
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
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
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
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3215 := (m.upC 62 0 [63, 60, 30] (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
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
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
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
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4233 := (m.poolC true [14, 47] [16] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4337 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4338 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4339 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4346 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4569 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4571 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4697 := (m.poolC true [47, 59] [16] 0 0 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [40] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 30] [40] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6033 := (m.poolC false [5, 9] [40] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6041 := (m.poolC false [5, 17] [40] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 18] [40] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6049 := (m.poolC false [5, 20] [40] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 51] [40] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6133 := (m.poolC false [6, 29] [40] 0 0 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 30] [40] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6181 := (m.poolC false [9, 20] [40] 0 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6203 := (m.poolC false [9, 30] [46] 0 0 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6209 := (m.poolC false [9, 39] [40] 0 0 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6294 := (m.poolC false [17, 18] [40] 1 0 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6301 := (m.poolC false [17, 23] [40] 0 0 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6303 := (m.poolC false [17, 23] [46] 0 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [18, 23] [40] 1 0 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6401 := (m.poolC false [20, 23] [40] 0 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6403 := (m.poolC false [20, 23] [46] 0 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6436 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6457 := (m.poolC false [23, 29] [40] 0 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 30] [40] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6576 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6577 := (m.poolC false [29, 39] [40] 0 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6585 := (m.poolC false [29, 53] [40] 0 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6587 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6596 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [30, 54] [40] 1 0 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [53, 54] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 30, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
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
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 30] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 30, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 24] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 29] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 30, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 30, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [17, 30, 57] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [18, 24, 30] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [18, 30, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [18, 30, 57] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 24, 30] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 30, 57] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 24, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 29, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 30, 33] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 30, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 30, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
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
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [30, 33, 53] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [30, 51, 53] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [30, 51, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [30, 54, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h16 h48 h64 h78 h86 h88 h90 h92 h112 h124 h126
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u80 := (R u16 Z777 16)
  have u28 := (R u92 Z1413 92)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u62 := (R u126 Z3158 126)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s37694 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z3047 u124 124),Z7418,(R u1 Z3 1)⟩,⟨(R u16 Z778 16),(R (R (R Z4350 u48 48) u86 86) u112 112),(R u16 Z778 16),(R u16 Z778 16)⟩,⟨Z1510,(R (R Z5403 u48 48) u112 112),Z1510,Z1510⟩,⟨(R u107 Z2226 107),Z6576,(R u107 Z2226 107),(R u107 Z2226 107)⟩⟩,⟨⟨Z165,Z3372,Z7544,Z165⟩,⟨(R u92 Z1017 92),Z4792,(R u92 Z1017 92),(R u92 Z1017 92)⟩,⟨Z1618,(R (R Z5622 u90 90) u124 124),Z1618,Z1618⟩,⟨(R u49 Z2499 49),(R Z6820 u88 88),(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨Z323,Z3593,Z7705,Z323⟩,⟨Z1162,(R Z5063 u78 78),Z1162,Z1162⟩,⟨Z1877,(R (R Z5853 u48 48) u112 112),Z1877,Z1877⟩,⟨Z2667,Z6969,Z2667,Z2667⟩⟩,⟨⟨Z475,Z3820,Z475,Z475⟩,⟨Z1306,Z5207,Z1306,Z1306⟩,⟨Z2038,Z6200,Z2038,Z2038⟩,⟨Z2836,Z7194,Z2836,Z2836⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u109 Z3150 109),Z7439,(R u65 Z27 65)⟩,⟨(R u49 (R u1 Z850 1) 49),(R (R Z4458 u90 90) u124 124),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1533,(R Z5456 u86 86),Z1533,Z1533⟩,⟨(R u43 Z2244 43),Z6714,(R u43 Z2244 43),(R u43 Z2244 43)⟩⟩,⟨⟨Z187,Z3460,Z7586,Z187⟩,⟨Z1063,Z4864,Z1063,Z1063⟩,⟨(R (R (R Z1675 u80 80) u88 88) u128 128),(R (R Z5688 u48 48) u112 112),(R (R (R Z1675 u80 80) u88 88) u128 128),(R (R (R Z1675 u80 80) u88 88) u128 128)⟩,⟨(R u113 Z2520 113),Z6857,(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨Z348,Z3652,Z7788,Z348⟩,⟨Z1192,(R (R (R Z5099 u78 78) u86 86) u124 124),Z1192,Z1192⟩,⟨(R u109 Z1924 109),Z5998,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u113 Z2718 113),Z7004,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R u107 Z542 107),Z3868,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1371,Z5262,Z1371,Z1371⟩,⟨Z2065,Z6308,Z2065,Z2065⟩,⟨Z2852,Z7222,Z2852,Z2852⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u64 Z3215 64),Z7479,(R u1 Z45 1)⟩,⟨(R Z932 u86 86),(R (R Z4674 u48 48) u112 112),(R Z932 u86 86),(R Z932 u86 86)⟩,⟨Z1583,(R Z5520 u90 90),Z1583,Z1583⟩,⟨(R u45 Z2312 45),Z6753,(R u45 Z2312 45),(R u45 Z2312 45)⟩⟩,⟨⟨(R u65 Z232 65),Z3503,(R Z7634 u88 88),(R u65 Z232 65)⟩,⟨Z1101,(R Z4898 u124 124),Z1101,Z1101⟩,⟨Z1778,(R Z5751 u124 124),Z1778,Z1778⟩,⟨(R u113 Z2553 113),Z6906,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u16 Z364 16),Z3710,(R u16 Z364 16),(R u16 Z364 16)⟩,⟨Z1211,(R (R Z5145 u78 78) u124 124),Z1211,Z1211⟩,⟨Z1973,(R Z6054 u88 88),Z1973,Z1973⟩,⟨(R u126 Z2771 126),(R Z7041 u88 88),(R u126 Z2771 126),(R u126 Z2771 126)⟩⟩,⟨⟨(R u92 Z605 92),(R Z4126 u78 78),(R u92 Z605 92),(R u92 Z605 92)⟩,⟨Z1412,(R Z5327 u90 90),Z1412,Z1412⟩,⟨(R Z2099 u112 112),Z6366,(R Z2099 u112 112),(R Z2099 u112 112)⟩,⟨(R (R Z2891 u88 88) u128 128),Z7261,(R (R Z2891 u88 88) u128 128),(R (R Z2891 u88 88) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u64 (R (R Z3288 u48 48) u62 62) 64),(R Z7507 u88 88),(R u65 Z115 65)⟩,⟨Z983,(R Z4751 u78 78),Z983,Z983⟩,⟨Z1602,(R (R Z5577 u48 48) u112 112),Z1602,Z1602⟩,⟨Z2329,Z6789,Z2329,Z2329⟩⟩,⟨⟨Z272,Z3551,(R Z7664 u88 88),Z272⟩,⟨Z1120,Z4994,Z1120,Z1120⟩,⟨Z1841,(R (R Z5797 u48 48) u112 112),Z1841,Z1841⟩,⟨(R u113 Z2614 113),Z6943,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R (R Z403 u80 80) u88 88),Z3765,(R (R Z403 u80 80) u88 88),(R (R Z403 u80 80) u88 88)⟩,⟨Z1255,(R (R (R Z5173 u48 48) u78 78) u112 112),Z1255,Z1255⟩,⟨Z1994,Z6112,Z1994,Z1994⟩,⟨Z2816,(R Z7112 u88 88),Z2816,Z2816⟩⟩,⟨⟨(R u16 Z682 16),(R Z4262 u90 90),(R u16 Z682 16),(R u16 Z682 16)⟩,⟨Z1488,Z5359,Z1488,Z1488⟩,⟨Z2195,Z6436,Z2195,Z2195⟩,⟨(R Z2967 u62 62),Z7398,(R Z2967 u62 62),(R Z2967 u62 62)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z3076 u28 28),(R Z7423 u88 88),(R u1 Z9 1)⟩,⟨(R u16 Z783 16),(R Z4370 u90 90),(R u16 Z783 16),(R u16 Z783 16)⟩,⟨Z1516,(R Z5412 u124 124),Z1516,Z1516⟩,⟨(R u107 Z2230 107),Z6585,(R u107 Z2230 107),(R u107 Z2230 107)⟩⟩,⟨⟨Z173,Z3403,(R Z7569 u88 88),Z173⟩,⟨(R u92 Z1024 92),(R Z4802 u86 86),(R u92 Z1024 92),(R u92 Z1024 92)⟩,⟨Z1622,(R (R (R Z5638 u48 48) u90 90) u112 112),Z1622,Z1622⟩,⟨(R u113 Z2508 113),(R Z6825 u88 88),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z331,Z3598,Z7721,Z331⟩,⟨Z1167,(R (R (R Z5068 u48 48) u78 78) u112 112),Z1167,Z1167⟩,⟨Z1882,(R (R Z5865 u48 48) u112 112),Z1882,Z1882⟩,⟨(R Z2676 u124 124),(R Z6975 u88 88),(R Z2676 u124 124),(R Z2676 u124 124)⟩⟩,⟨⟨Z489,Z3825,Z489,Z489⟩,⟨Z1315,Z5223,Z1315,Z1315⟩,⟨Z2046,Z6214,Z2046,Z2046⟩,⟨Z2840,Z7198,Z2840,Z2840⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u126 Z3193 126),Z7454,(R u65 Z31 65)⟩,⟨(R u113 (R u65 Z876 65) 113),(R Z4504 u124 124),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u126 Z1549 126),(R Z5475 u86 86),(R u126 Z1549 126),(R u126 Z1549 126)⟩,⟨(R u43 Z2252 43),(R Z6719 u88 88),(R u43 Z2252 43),(R u43 Z2252 43)⟩⟩,⟨⟨Z191,Z3465,Z7600,Z191⟩,⟨Z1083,(R (R Z4871 u48 48) u112 112),Z1083,Z1083⟩,⟨(R u113 (R u65 Z1723 65) 113),(R (R Z5701 u48 48) u112 112),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u49 Z2524 49),Z6869,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z352,Z3675,Z7799,Z352⟩,⟨(R Z1196 u88 88),(R Z5107 u78 78),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z1939,Z6012,Z1939,Z1939⟩,⟨(R u113 Z2726 113),Z7009,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u107 Z551 107),Z3882,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R Z1383 u28 28),(R (R Z5272 u48 48) u112 112),(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨Z2076,Z6320,Z2076,Z2076⟩,⟨Z2856,(R Z7229 u88 88),Z2856,Z2856⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3250,(R Z7489 u88 88),(R u65 Z65 65)⟩,⟨Z953,(R (R Z4696 u48 48) u112 112),Z953,Z953⟩,⟨Z1587,Z5531,Z1587,Z1587⟩,⟨(R u109 Z2316 109),Z6759,(R u109 Z2316 109),(R u109 Z2316 109)⟩⟩,⟨⟨Z247,Z3519,(R Z7638 u88 88),Z247⟩,⟨Z1105,(R Z4913 u78 78),Z1105,Z1105⟩,⟨Z1782,(R (R Z5763 u48 48) u112 112),Z1782,Z1782⟩,⟨(R u113 Z2557 113),Z6912,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u16 Z368 16),Z3716,(R u16 Z368 16),(R u16 Z368 16)⟩,⟨Z1215,(R Z5150 u78 78),Z1215,Z1215⟩,⟨Z1981,Z6068,Z1981,Z1981⟩,⟨(R Z2783 u86 86),Z7068,(R Z2783 u86 86),(R Z2783 u86 86)⟩⟩,⟨⟨Z618,(R (R (R Z4170 u48 48) u78 78) u112 112),Z618,Z618⟩,⟨(R u92 Z1456 92),Z5339,(R u92 Z1456 92),(R u92 Z1456 92)⟩,⟨(R u45 (R u43 Z2114 43) 45),(R Z6401 u88 88),(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨Z2916,Z7268,Z2916,Z2916⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3319,Z7513,(R u65 Z126 65)⟩,⟨Z988,(R Z4758 u78 78),Z988,Z988⟩,⟨Z1606,Z5583,Z1606,Z1606⟩,⟨(R u109 Z2360 109),(R Z6794 u88 88),(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨(R (R Z294 u78 78) u86 86),Z3563,(R Z7673 u88 88),(R (R Z294 u78 78) u86 86)⟩,⟨Z1150,Z5015,Z1150,Z1150⟩,⟨Z1852,(R (R (R Z5808 u48 48) u112 112) u124 124),Z1852,Z1852⟩,⟨Z2628,Z6950,Z2628,Z2628⟩⟩,⟨⟨(R u1 Z414 1),Z3793,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1275,(R (R (R Z5183 u48 48) u78 78) u112 112),Z1275,Z1275⟩,⟨Z2006,Z6134,Z2006,Z2006⟩,⟨Z2820,Z7137,Z2820,Z2820⟩⟩,⟨⟨Z696,(R (R Z4294 u48 48) u112 112),Z696,Z696⟩,⟨Z1494,Z5373,Z1494,Z1494⟩,⟨Z2202,(R Z6458 u88 88),Z2202,Z2202⟩,⟨(R u126 Z2989 126),Z7403,(R u126 Z2989 126),(R u126 Z2989 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u45 Z3125 45),(R Z7428 u88 88),(R u65 Z19 65)⟩,⟨(R u16 Z791 16),(R (R Z4404 u48 48) u112 112),(R u16 Z791 16),(R u16 Z791 16)⟩,⟨Z1520,(R (R Z5432 u86 86) u90 90),Z1520,Z1520⟩,⟨(R u107 Z2235 107),Z6590,(R u107 Z2235 107),(R u107 Z2235 107)⟩⟩,⟨⟨Z178,Z3437,(R Z7573 u88 88),Z178⟩,⟨Z1031,Z4819,Z1031,Z1031⟩,⟨Z1627,(R (R Z5647 u90 90) u124 124),Z1627,Z1627⟩,⟨(R u113 Z2512 113),Z6833,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z335,Z3613,Z7776,Z335⟩,⟨Z1174,(R Z5079 u78 78),Z1174,Z1174⟩,⟨Z1886,Z5962,Z1886,Z1886⟩,⟨Z2681,(R Z6979 u88 88),Z2681,Z2681⟩⟩,⟨⟨(R (R Z508 u78 78) u90 90),Z3847,(R (R Z508 u78 78) u90 90),(R (R Z508 u78 78) u90 90)⟩,⟨Z1325,Z5234,Z1325,Z1325⟩,⟨Z2050,Z6296,Z2050,Z2050⟩,⟨Z2844,Z7204,Z2844,Z2844⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u126 Z3204 126),Z7458,(R u1 Z36 1)⟩,⟨Z901,(R (R Z4570 u48 48) u112 112),Z901,Z901⟩,⟨Z1574,(R (R (R Z5489 u48 48) u86 86) u112 112),Z1574,Z1574⟩,⟨(R u45 Z2297 45),Z6726,(R u45 Z2297 45),(R u45 Z2297 45)⟩⟩,⟨⟨(R u1 Z195 1),Z3488,Z7606,(R u1 Z195 1)⟩,⟨(R Z1091 u86 86),Z4879,(R Z1091 u86 86),(R Z1091 u86 86)⟩,⟨Z1755,Z5716,Z1755,Z1755⟩,⟨(R u49 Z2529 49),Z6886,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z356,Z3683,Z7815,Z356⟩,⟨Z1202,(R (R Z5117 u78 78) u90 90),Z1202,Z1202⟩,⟨Z1959,Z6041,Z1959,Z1959⟩,⟨Z2750,Z7016,Z2750,Z2750⟩⟩,⟨⟨(R u107 Z558 107),Z3890,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R u92 Z1389 92),(R Z5289 u124 124),(R u92 Z1389 92),(R u92 Z1389 92)⟩,⟨Z2082,Z6336,Z2082,Z2082⟩,⟨(R u64 Z2860 64),(R Z7233 u88 88),(R u64 Z2860 64),(R u64 Z2860 64)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z3260 u128 128),Z7494,(R u65 Z69 65)⟩,⟨Z959,(R (R (R Z4700 u48 48) u112 112) u124 124),Z959,Z959⟩,⟨Z1591,Z5541,Z1591,Z1591⟩,⟨(R u109 Z2321 109),Z6780,(R u109 Z2321 109),(R u109 Z2321 109)⟩⟩,⟨⟨Z258,Z3531,(R Z7653 u88 88),Z258⟩,⟨Z1109,Z4938,Z1109,Z1109⟩,⟨(R u107 Z1818 107),(R (R Z5774 u48 48) u112 112),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u49 Z2579 49),Z6933,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z372,Z3722,Z372,Z372⟩,⟨Z1221,(R (R Z5154 u78 78) u124 124),Z1221,Z1221⟩,⟨Z1985,Z6076,Z1985,Z1985⟩,⟨Z2802,Z7080,Z2802,Z2802⟩⟩,⟨⟨(R u45 Z628 45),Z4190,(R u45 Z628 45),(R u45 Z628 45)⟩,⟨(R (R u92 (R Z1465 u90 90) 92) u124 124),(R (R (R Z5347 u48 48) u90 90) u112 112),(R (R u92 (R Z1465 u90 90) 92) u124 124),(R (R u92 (R Z1465 u90 90) 92) u124 124)⟩,⟨(R u109 (R u107 Z2140 107) 109),Z6406,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u113 Z2934 113),Z7274,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩⟩,⟨⟨⟨Z139,Z3327,Z7520,Z139⟩,⟨Z993,(R (R Z4765 u78 78) u124 124),Z993,Z993⟩,⟨Z1610,(R (R Z5605 u90 90) u124 124),Z1610,Z1610⟩,⟨(R u45 (R u43 Z2394 43) 45),Z6801,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩⟩,⟨⟨(R (R Z298 u78 78) u86 86),Z3570,(R Z7678 u88 88),(R (R Z298 u78 78) u86 86)⟩,⟨Z1154,(R (R Z5042 u48 48) u112 112),Z1154,Z1154⟩,⟨Z1859,(R (R Z5823 u48 48) u112 112),Z1859,Z1859⟩,⟨Z2647,Z6955,Z2647,Z2647⟩⟩,⟨⟨(R u65 Z440 65),Z3799,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1292,Z5194,Z1292,Z1292⟩,⟨Z2020,Z6174,Z2020,Z2020⟩,⟨Z2827,Z7141,Z2827,Z2827⟩⟩,⟨⟨Z761,(R (R Z4320 u86 86) u90 90),Z761,Z761⟩,⟨Z1498,(R (R Z5377 u48 48) u112 112),Z1498,Z1498⟩,⟨Z2206,(R Z6466 u88 88),Z2206,Z2206⟩,⟨(R u43 Z3009 43),Z7408,(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u126 (R u109 Z3141 109) 126),(R Z7432 u88 88),(R u65 Z23 65)⟩,⟨(R (R u16 Z803 16) u48 48),(R Z4426 u90 90),(R (R u16 Z803 16) u48 48),(R (R u16 Z803 16) u48 48)⟩,⟨Z1525,(R (R Z5439 u86 86) u90 90),Z1525,Z1525⟩,⟨(R u107 Z2239 107),Z6618,(R u107 Z2239 107),(R u107 Z2239 107)⟩⟩,⟨⟨Z183,Z3454,Z7579,Z183⟩,⟨Z1044,(R (R Z4844 u48 48) u112 112),Z1044,Z1044⟩,⟨(R u16 Z1639 16),(R (R Z5667 u48 48) u112 112),(R u16 Z1639 16),(R u16 Z1639 16)⟩,⟨(R u113 Z2516 113),Z6850,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z343,Z3635,Z7782,Z343⟩,⟨Z1188,(R (R Z5091 u78 78) u86 86),Z1188,Z1188⟩,⟨Z1890,Z5978,Z1890,Z1890⟩,⟨(R u113 Z2708 113),Z6988,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u43 Z522 43),Z3860,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R Z1329 u28 28),Z5247,(R Z1329 u28 28),(R Z1329 u28 28)⟩,⟨Z2056,(R Z6302 u88 88),Z2056,Z2056⟩,⟨(R u64 Z2848 64),(R Z7215 u88 88),(R u64 Z2848 64),(R u64 Z2848 64)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R u126 Z3208 126) u128 128),Z7466,(R u1 Z41 1)⟩,⟨Z907,(R Z4612 u124 124),Z907,Z907⟩,⟨Z1578,(R (R (R (R Z5500 u48 48) u86 86) u112 112) u124 124),Z1578,Z1578⟩,⟨(R u45 Z2308 45),Z6742,(R u45 Z2308 45),(R u45 Z2308 45)⟩⟩,⟨⟨(R u65 Z225 65),Z3496,Z7621,(R u65 Z225 65)⟩,⟨Z1097,(R (R Z4889 u48 48) u112 112),Z1097,Z1097⟩,⟨Z1772,(R (R Z5743 u48 48) u112 112),Z1772,Z1772⟩,⟨(R u113 Z2549 113),Z6902,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z360,Z3691,Z7843,Z360⟩,⟨Z1206,(R (R (R Z5133 u48 48) u78 78) u112 112),Z1206,Z1206⟩,⟨Z1967,Z6048,Z1967,Z1967⟩,⟨(R Z2760 u62 62),Z7027,(R Z2760 u62 62),(R Z2760 u62 62)⟩⟩,⟨⟨(R u16 Z583 16),(R (R Z4032 u48 48) u112 112),(R u16 Z583 16),(R u16 Z583 16)⟩,⟨(R u92 Z1394 92),(R (R (R Z5304 u48 48) u112 112) u124 124),(R u92 Z1394 92),(R u92 Z1394 92)⟩,⟨Z2091,Z6350,Z2091,Z2091⟩,⟨Z2878,Z7240,Z2878,Z2878⟩⟩⟩,⟨⟨⟨Z88,(R u64 Z3269 64),(R Z7501 u88 88),Z88⟩,⟨Z969,(R Z4728 u124 124),Z969,Z969⟩,⟨Z1597,Z5550,Z1597,Z1597⟩,⟨(R u109 Z2325 109),Z6785,(R u109 Z2325 109),(R u109 Z2325 109)⟩⟩,⟨⟨Z265,Z3545,(R Z7657 u88 88),Z265⟩,⟨Z1113,(R (R (R Z4961 u48 48) u86 86) u112 112),Z1113,Z1113⟩,⟨(R u107 Z1830 107),(R Z5783 u124 124),(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u113 Z2604 113),Z6938,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z386,Z3739,Z386,Z386⟩,⟨Z1225,(R Z5165 u78 78),Z1225,Z1225⟩,⟨Z1990,Z6088,Z1990,Z1990⟩,⟨Z2810,Z7096,Z2810,Z2810⟩⟩,⟨⟨(R u109 Z660 109),(R (R Z4235 u48 48) u112 112),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1477,Z5352,Z1477,Z1477⟩,⟨Z2176,Z6422,Z2176,Z2176⟩,⟨Z2950,Z7283,Z2950,Z2950⟩⟩⟩,⟨⟨⟨Z160,Z3352,Z7534,Z160⟩,⟨Z1001,(R (R Z4779 u48 48) u112 112),Z1001,Z1001⟩,⟨Z1614,(R (R (R Z5612 u48 48) u90 90) u112 112),Z1614,Z1614⟩,⟨(R u109 (R u107 Z2421 107) 109),Z6812,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩⟩,⟨⟨Z309,Z3578,(R Z7685 u88 88),Z309⟩,⟨Z1158,(R (R (R Z5048 u48 48) u112 112) u124 124),Z1158,Z1158⟩,⟨Z1873,(R (R Z5838 u48 48) u112 112),Z1873,Z1873⟩,⟨Z2660,Z6963,Z2660,Z2660⟩⟩,⟨⟨Z459,Z3813,Z459,Z459⟩,⟨(R Z1301 u90 90),Z5198,(R Z1301 u90 90),(R Z1301 u90 90)⟩,⟨Z2026,Z6182,Z2026,Z2026⟩,⟨Z2831,Z7189,Z2831,Z2831⟩⟩,⟨⟨(R Z773 u80 80),(R Z4338 u86 86),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1503,Z5389,Z1503,Z1503⟩,⟨(R u43 Z2214 43),(R Z6480 u88 88),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u107 Z3041 107),Z7414,(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R u64 Z3057 64),Z7419,(R u1 Z4 1)⟩,⟨(R u16 Z779 16),(R (R (R Z4352 u48 48) u86 86) u112 112),(R u16 Z779 16),(R u16 Z779 16)⟩,⟨Z1513,(R (R Z5408 u48 48) u112 112),Z1513,Z1513⟩,⟨(R u107 Z2227 107),Z6577,(R u107 Z2227 107),(R u107 Z2227 107)⟩⟩,⟨⟨Z166,Z3373,Z7557,Z166⟩,⟨Z1018,(R (R Z4794 u48 48) u112 112),Z1018,Z1018⟩,⟨Z1619,(R Z5626 u90 90),Z1619,Z1619⟩,⟨(R u49 Z2505 49),(R Z6821 u88 88),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z328,Z3594,Z7707,Z328⟩,⟨Z1163,(R Z5065 u78 78),Z1163,Z1163⟩,⟨Z1879,(R (R (R Z5854 u48 48) u112 112) u124 124),Z1879,Z1879⟩,⟨Z2670,(R Z6971 u88 88),Z2670,Z2670⟩⟩,⟨⟨Z478,Z3821,Z478,Z478⟩,⟨Z1312,(R (R Z5209 u86 86) u90 90),Z1312,Z1312⟩,⟨Z2041,Z6203,Z2041,Z2041⟩,⟨Z2837,Z7195,Z2837,Z2837⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u109 Z3151 109),Z7440,(R u65 Z28 65)⟩,⟨(R u113 (R u65 Z866 65) 113),(R (R Z4460 u90 90) u124 124),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1536,(R (R (R Z5459 u48 48) u86 86) u112 112),Z1536,Z1536⟩,⟨(R u43 Z2245 43),Z6716,(R u43 Z2245 43),(R u43 Z2245 43)⟩⟩,⟨⟨Z188,Z3462,Z7597,Z188⟩,⟨Z1064,(R Z4865 u124 124),Z1064,Z1064⟩,⟨(R u49 (R u1 Z1688 1) 49),(R (R Z5693 u48 48) u112 112),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2521 113),Z6859,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z349,Z3653,Z7791,Z349⟩,⟨Z1193,(R Z5103 u78 78),Z1193,Z1193⟩,⟨(R u109 Z1925 109),Z6006,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u113 Z2719 113),Z7005,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u107 Z545 107),Z3875,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1378,(R (R Z5263 u48 48) u112 112),Z1378,Z1378⟩,⟨Z2068,Z6314,Z2068,Z2068⟩,⟨Z2853,Z7223,Z2853,Z2853⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u64 Z3216 64),Z7481,(R u65 Z62 65)⟩,⟨(R (R Z934 u86 86) u90 90),(R (R Z4676 u48 48) u112 112),(R (R Z934 u86 86) u90 90),(R (R Z934 u86 86) u90 90)⟩,⟨Z1584,Z5521,Z1584,Z1584⟩,⟨(R u109 Z2313 109),Z6755,(R u109 Z2313 109),(R u109 Z2313 109)⟩⟩,⟨⟨(R u65 Z233 65),Z3505,(R Z7635 u88 88),(R u65 Z233 65)⟩,⟨Z1102,Z4900,Z1102,Z1102⟩,⟨Z1779,Z5755,Z1779,Z1779⟩,⟨(R u113 Z2554 113),Z6908,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z365,Z3712,Z365,Z365⟩,⟨Z1212,(R Z5147 u78 78),Z1212,Z1212⟩,⟨Z1975,(R Z6056 u88 88),Z1975,Z1975⟩,⟨Z2772,Z7042,Z2772,Z2772⟩⟩,⟨⟨(R u92 Z607 92),(R (R Z4130 u78 78) u86 86),(R u92 Z607 92),(R u92 Z607 92)⟩,⟨(R u92 Z1444 92),Z5328,(R u92 Z1444 92),(R u92 Z1444 92)⟩,⟨(R Z2100 u112 112),Z6368,(R Z2100 u112 112),(R Z2100 u112 112)⟩,⟨(R (R Z2892 u88 88) u128 128),Z7263,(R (R Z2892 u88 88) u128 128),(R (R Z2892 u88 88) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R u64 (R (R Z3290 u48 48) u62 62) 64),(R Z7508 u88 88),(R u65 Z116 65)⟩,⟨Z984,(R Z4752 u78 78),Z984,Z984⟩,⟨Z1603,(R (R (R Z5578 u48 48) u112 112) u124 124),Z1603,Z1603⟩,⟨(R u45 Z2334 45),Z6790,(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨Z273,Z3553,(R Z7665 u88 88),Z273⟩,⟨Z1121,(R (R Z4997 u48 48) u112 112),Z1121,Z1121⟩,⟨Z1847,Z5798,Z1847,Z1847⟩,⟨(R u113 Z2616 113),Z6944,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R (R Z404 u80 80) u88 88),Z3767,(R (R Z404 u80 80) u88 88),(R (R Z404 u80 80) u88 88)⟩,⟨Z1257,(R Z5174 u78 78),Z1257,Z1257⟩,⟨Z1995,Z6120,Z1995,Z1995⟩,⟨Z2817,(R Z7113 u88 88),Z2817,Z2817⟩⟩,⟨⟨(R u16 Z683 16),(R Z4264 u90 90),(R u16 Z683 16),(R u16 Z683 16)⟩,⟨Z1489,Z5362,Z1489,Z1489⟩,⟨Z2199,Z6440,Z2199,Z2199⟩,⟨(R Z2971 u62 62),(R Z7399 u88 88),(R Z2971 u62 62),(R Z2971 u62 62)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3105,(R Z7425 u88 88),(R u1 Z12 1)⟩,⟨(R u16 Z785 16),(R Z4372 u90 90),(R u16 Z785 16),(R u16 Z785 16)⟩,⟨Z1517,(R (R Z5418 u86 86) u90 90),Z1517,Z1517⟩,⟨(R u107 Z2232 107),Z6586,(R u107 Z2232 107),(R u107 Z2232 107)⟩⟩,⟨⟨Z175,Z3412,(R Z7570 u88 88),Z175⟩,⟨Z1025,(R Z4805 u86 86),Z1025,Z1025⟩,⟨Z1623,(R (R (R Z5643 u48 48) u90 90) u112 112),Z1623,Z1623⟩,⟨(R u113 Z2509 113),(R Z6826 u88 88),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z332,Z3601,Z7769,Z332⟩,⟨Z1168,(R Z5069 u78 78),Z1168,Z1168⟩,⟨Z1883,(R (R (R Z5867 u48 48) u112 112) u124 124),Z1883,Z1883⟩,⟨(R Z2678 u124 124),(R Z6976 u88 88),(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨Z500,Z3830,Z500,Z500⟩,⟨Z1316,Z5224,Z1316,Z1316⟩,⟨Z2047,Z6220,Z2047,Z2047⟩,⟨Z2841,Z7199,Z2841,Z2841⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u126 Z3201 126),Z7455,(R u65 Z32 65)⟩,⟨Z883,(R (R Z4534 u48 48) u112 112),Z883,Z883⟩,⟨(R (R (R Z1566 u78 78) u86 86) u90 90),(R (R (R Z5476 u48 48) u86 86) u112 112),(R (R (R Z1566 u78 78) u86 86) u90 90),(R (R (R Z1566 u78 78) u86 86) u90 90)⟩,⟨(R u107 Z2270 107),Z6722,(R u107 Z2270 107),(R u107 Z2270 107)⟩⟩,⟨⟨Z192,Z3467,Z7601,Z192⟩,⟨Z1084,Z4872,Z1084,Z1084⟩,⟨Z1731,(R Z5702 u124 124),Z1731,Z1731⟩,⟨(R u49 Z2525 49),Z6870,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z353,Z3677,Z7808,Z353⟩,⟨(R Z1197 u88 88),(R Z5108 u78 78),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z1943,Z6014,Z1943,Z1943⟩,⟨Z2731,Z7011,Z2731,Z2731⟩⟩,⟨⟨(R u107 Z554 107),Z3883,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R Z1385 u28 28),Z5276,(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨Z2078,Z6330,Z2078,Z2078⟩,⟨(R u64 Z2857 64),(R Z7230 u88 88),(R u64 Z2857 64),(R u64 Z2857 64)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3252,Z7490,(R u65 Z66 65)⟩,⟨Z954,(R (R (R Z4697 u48 48) u112 112) u124 124),Z954,Z954⟩,⟨Z1588,Z5532,Z1588,Z1588⟩,⟨(R u109 Z2317 109),Z6760,(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨Z249,Z3521,(R Z7639 u88 88),Z249⟩,⟨Z1106,(R (R (R Z4916 u48 48) u78 78) u112 112),Z1106,Z1106⟩,⟨Z1784,Z5764,Z1784,Z1784⟩,⟨(R u113 Z2558 113),Z6913,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z369,Z3718,Z369,Z369⟩,⟨Z1216,(R Z5151 u78 78),Z1216,Z1216⟩,⟨Z1982,Z6070,Z1982,Z1982⟩,⟨Z2787,Z7069,Z2787,Z2787⟩⟩,⟨⟨(R u45 Z622 45),(R (R (R Z4172 u48 48) u78 78) u112 112),(R u45 Z622 45),(R u45 Z622 45)⟩,⟨(R (R u92 (R Z1461 u90 90) 92) u124 124),(R Z5341 u90 90),(R (R u92 (R Z1461 u90 90) 92) u124 124),(R (R u92 (R Z1461 u90 90) 92) u124 124)⟩,⟨(R u45 (R u43 Z2115 43) 45),(R Z6402 u88 88),(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨(R u113 Z2921 113),Z7269,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3320,Z7514,(R u65 Z127 65)⟩,⟨Z989,(R Z4760 u78 78),Z989,Z989⟩,⟨Z1607,(R (R (R Z5593 u48 48) u90 90) u112 112),Z1607,Z1607⟩,⟨(R u126 (R u109 Z2361 109) 126),Z6797,(R u126 (R u109 Z2361 109) 126),(R u126 (R u109 Z2361 109) 126)⟩⟩,⟨⟨(R Z295 u78 78),Z3564,(R Z7674 u88 88),(R Z295 u78 78)⟩,⟨Z1151,(R (R Z5016 u48 48) u112 112),Z1151,Z1151⟩,⟨Z1853,(R (R Z5810 u48 48) u112 112),Z1853,Z1853⟩,⟨Z2636,Z6951,Z2636,Z2636⟩⟩,⟨⟨Z429,Z3794,Z429,Z429⟩,⟨Z1276,(R (R (R (R Z5184 u48 48) u78 78) u112 112) u124 124),Z1276,Z1276⟩,⟨Z2015,Z6138,Z2015,Z2015⟩,⟨Z2821,Z7138,Z2821,Z2821⟩⟩,⟨⟨Z724,(R (R Z4296 u48 48) u112 112),Z724,Z724⟩,⟨Z1495,Z5374,Z1495,Z1495⟩,⟨Z2203,(R Z6460 u88 88),Z2203,Z2203⟩,⟨(R (R Z2996 u90 90) u124 124),Z7404,(R (R Z2996 u90 90) u124 124),(R (R Z2996 u90 90) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u126 (R u109 Z3134 109) 126),(R Z7429 u88 88),(R u65 Z20 65)⟩,⟨(R u16 Z794 16),Z4406,(R u16 Z794 16),(R u16 Z794 16)⟩,⟨Z1521,(R (R Z5433 u86 86) u90 90),Z1521,Z1521⟩,⟨(R u107 Z2236 107),Z6594,(R u107 Z2236 107),(R u107 Z2236 107)⟩⟩,⟨⟨Z179,Z3439,(R Z7574 u88 88),Z179⟩,⟨(R u92 Z1035 92),(R (R Z4821 u48 48) u112 112),(R u92 Z1035 92),(R u92 Z1035 92)⟩,⟨(R u16 Z1633 16),(R (R Z5658 u48 48) u112 112),(R u16 Z1633 16),(R u16 Z1633 16)⟩,⟨(R u113 Z2513 113),Z6835,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z336,Z3620,Z7777,Z336⟩,⟨Z1185,(R (R (R Z5083 u48 48) u78 78) u112 112),Z1185,Z1185⟩,⟨Z1887,Z5970,Z1887,Z1887⟩,⟨(R u49 Z2682 49),(R Z6980 u88 88),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R (R Z510 u78 78) u90 90),Z3854,(R (R Z510 u78 78) u90 90),(R (R Z510 u78 78) u90 90)⟩,⟨Z1326,(R Z5235 u90 90),Z1326,Z1326⟩,⟨Z2052,Z6298,Z2052,Z2052⟩,⟨(R u64 Z2845 64),Z7206,(R u64 Z2845 64),(R u64 Z2845 64)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R u126 Z3205 126) u128 128),Z7459,(R u1 Z38 1)⟩,⟨Z904,(R (R Z4571 u48 48) u112 112),Z904,Z904⟩,⟨Z1575,(R (R (R Z5494 u48 48) u86 86) u112 112),Z1575,Z1575⟩,⟨(R u45 Z2300 45),Z6727,(R u45 Z2300 45),(R u45 Z2300 45)⟩⟩,⟨⟨(R u1 Z200 1),Z3489,Z7608,(R u1 Z200 1)⟩,⟨(R Z1093 u86 86),(R (R Z4884 u48 48) u112 112),(R Z1093 u86 86),(R Z1093 u86 86)⟩,⟨Z1756,(R (R Z5720 u48 48) u112 112),Z1756,Z1756⟩,⟨(R u49 Z2530 49),(R Z6889 u88 88),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z357,Z3684,Z7833,Z357⟩,⟨Z1203,(R (R (R (R Z5122 u48 48) u78 78) u90 90) u112 112),Z1203,Z1203⟩,⟨Z1962,Z6042,Z1962,Z1962⟩,⟨(R Z2755 u62 62),Z7018,(R Z2755 u62 62),(R Z2755 u62 62)⟩⟩,⟨⟨Z565,(R Z4000 u90 90),Z565,Z565⟩,⟨(R u92 Z1390 92),(R (R Z5293 u48 48) u112 112),(R u92 Z1390 92),(R u92 Z1390 92)⟩,⟨Z2085,Z6340,Z2085,Z2085⟩,⟨Z2867,(R Z7234 u88 88),Z2867,Z2867⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z3261 u128 128),Z7496,(R u65 Z70 65)⟩,⟨Z960,(R (R Z4706 u48 48) u112 112),Z960,Z960⟩,⟨Z1592,(R (R Z5546 u48 48) u112 112),Z1592,Z1592⟩,⟨(R u109 Z2322 109),(R Z6781 u88 88),(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨Z261,Z3533,(R Z7654 u88 88),Z261⟩,⟨Z1110,Z4940,Z1110,Z1110⟩,⟨(R u107 Z1819 107),(R (R Z5779 u48 48) u112 112),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u49 Z2588 49),(R Z6934 u88 88),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u16 Z373 16),Z3733,(R u16 Z373 16),(R u16 Z373 16)⟩,⟨Z1222,(R (R (R Z5160 u48 48) u78 78) u112 112),Z1222,Z1222⟩,⟨Z1986,Z6082,Z1986,Z1986⟩,⟨Z2805,Z7086,Z2805,Z2805⟩⟩,⟨⟨(R u45 Z634 45),(R Z4194 u86 86),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1466,(R Z5348 u90 90),Z1466,Z1466⟩,⟨(R u109 (R u107 Z2141 107) 109),Z6414,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R u113 Z2937 113),Z7276,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩⟩,⟨⟨⟨Z141,Z3328,Z7531,Z141⟩,⟨Z995,(R Z4767 u78 78),Z995,Z995⟩,⟨Z1611,(R Z5607 u90 90),Z1611,Z1611⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z6806 u88 88),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩⟩,⟨⟨(R (R Z299 u78 78) u86 86),Z3572,(R Z7679 u88 88),(R (R Z299 u78 78) u86 86)⟩,⟨Z1155,(R Z5044 u124 124),Z1155,Z1155⟩,⟨Z1863,(R (R Z5828 u48 48) u112 112),Z1863,Z1863⟩,⟨Z2648,(R Z6959 u88 88),Z2648,Z2648⟩⟩,⟨⟨(R u65 Z446 65),Z3800,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1293,(R Z5195 u90 90),Z1293,Z1293⟩,⟨Z2021,Z6176,Z2021,Z2021⟩,⟨Z2828,Z7142,Z2828,Z2828⟩⟩,⟨⟨Z764,(R Z4322 u86 86),Z764,Z764⟩,⟨Z1499,(R Z5379 u124 124),Z1499,Z1499⟩,⟨(R u43 Z2211 43),(R Z6468 u88 88),(R u43 Z2211 43),(R u43 Z2211 43)⟩,⟨(R u43 Z3018 43),Z7409,(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u109 Z3143 109),Z7435,(R u65 Z24 65)⟩,⟨(R u49 (R u1 Z840 1) 49),(R Z4428 u90 90),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1527,(R (R (R Z5440 u86 86) u90 90) u124 124),Z1527,Z1527⟩,⟨(R u107 Z2240 107),Z6620,(R u107 Z2240 107),(R u107 Z2240 107)⟩⟩,⟨⟨Z184,Z3455,Z7580,Z184⟩,⟨Z1046,Z4851,Z1046,Z1046⟩,⟨(R u64 (R u16 Z1641 16) 64),(R Z5669 u124 124),(R u64 (R u16 Z1641 16) 64),(R u64 (R u16 Z1641 16) 64)⟩,⟨(R u113 Z2517 113),Z6851,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z344,Z3637,Z7783,Z344⟩,⟨Z1189,(R (R Z5092 u78 78) u86 86),Z1189,Z1189⟩,⟨(R u45 Z1892 45),(R Z5982 u88 88),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u113 Z2712 113),Z6990,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R u43 Z528 43),Z3861,(R u43 Z528 43),(R u43 Z528 43)⟩,⟨(R Z1330 u28 28),(R (R Z5253 u48 48) u112 112),(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨Z2059,(R Z6303 u88 88),Z2059,Z2059⟩,⟨(R u64 Z2849 64),Z7216,(R u64 Z2849 64),(R u64 Z2849 64)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R u126 Z3209 126),Z7475,(R u1 Z42 1)⟩,⟨Z925,(R (R Z4632 u48 48) u112 112),Z925,Z925⟩,⟨Z1580,(R (R (R Z5502 u48 48) u86 86) u112 112),Z1580,Z1580⟩,⟨(R u45 Z2309 45),Z6743,(R u45 Z2309 45),(R u45 Z2309 45)⟩⟩,⟨⟨(R u65 Z226 65),Z3498,Z7623,(R u65 Z226 65)⟩,⟨Z1098,(R (R Z4894 u48 48) u112 112),Z1098,Z1098⟩,⟨Z1774,(R (R (R Z5744 u48 48) u112 112) u124 124),Z1774,Z1774⟩,⟨(R u113 Z2550 113),Z6903,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u16 Z361 16),Z3694,(R u16 Z361 16),(R u16 Z361 16)⟩,⟨Z1207,(R (R Z5135 u78 78) u124 124),Z1207,Z1207⟩,⟨Z1968,Z6049,Z1968,Z1968⟩,⟨(R u126 Z2762 126),Z7029,(R u126 Z2762 126),(R u126 Z2762 126)⟩⟩,⟨⟨(R Z589 u28 28),Z4058,(R Z589 u28 28),(R Z589 u28 28)⟩,⟨(R u92 Z1395 92),(R (R Z5306 u48 48) u112 112),(R u92 Z1395 92),(R u92 Z1395 92)⟩,⟨Z2094,Z6352,Z2094,Z2094⟩,⟨(R (R Z2888 u88 88) u128 128),Z7242,(R (R Z2888 u88 88) u128 128),(R (R Z2888 u88 88) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R u64 Z3271 64),(R Z7503 u88 88),(R u1 Z89 1)⟩,⟨Z971,(R Z4733 u78 78),Z971,Z971⟩,⟨Z1599,(R (R Z5561 u48 48) u112 112),Z1599,Z1599⟩,⟨(R u109 Z2326 109),Z6786,(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨Z267,Z3546,(R Z7658 u88 88),Z267⟩,⟨Z1114,(R (R Z4974 u48 48) u112 112),Z1114,Z1114⟩,⟨Z1833,Z5789,Z1833,Z1833⟩,⟨(R u113 Z2605 113),Z6940,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z392,Z3741,Z392,Z392⟩,⟨Z1226,(R (R (R Z5167 u48 48) u78 78) u112 112),Z1226,Z1226⟩,⟨Z1991,Z6092,Z1991,Z1991⟩,⟨Z2811,Z7098,Z2811,Z2811⟩⟩,⟨⟨(R u109 Z663 109),(R (R Z4236 u48 48) u112 112),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1479,Z5354,Z1479,Z1479⟩,⟨Z2177,Z6426,Z2177,Z2177⟩,⟨Z2956,Z7284,Z2956,Z2956⟩⟩⟩,⟨⟨⟨Z161,Z3353,Z7535,Z161⟩,⟨Z1002,Z4783,Z1002,Z1002⟩,⟨Z1615,(R Z5613 u90 90),Z1615,Z1615⟩,⟨(R u49 Z2490 49),Z6814,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z310,Z3579,Z7701,Z310⟩,⟨Z1159,(R (R Z5050 u48 48) u112 112),Z1159,Z1159⟩,⟨Z1874,(R (R Z5843 u48 48) u112 112),Z1874,Z1874⟩,⟨Z2661,Z6964,Z2661,Z2661⟩⟩,⟨⟨Z465,Z3816,Z465,Z465⟩,⟨(R Z1302 u90 90),Z5199,(R Z1302 u90 90),(R Z1302 u90 90)⟩,⟨Z2028,(R Z6186 u88 88),Z2028,Z2028⟩,⟨Z2833,(R Z7190 u88 88),Z2833,Z2833⟩⟩,⟨⟨(R Z774 u80 80),(R Z4339 u86 86),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1506,Z5391,Z1506,Z1506⟩,⟨(R u43 Z2218 43),(R Z6484 u88 88),(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨(R u107 Z3042 107),Z7415,(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u64 Z3063 64),Z7420,(R u1 Z5 1)⟩,⟨(R u16 Z780 16),(R (R Z4358 u86 86) u124 124),(R u16 Z780 16),(R u16 Z780 16)⟩,⟨Z1514,(R (R (R Z5409 u48 48) u112 112) u124 124),Z1514,Z1514⟩,⟨(R u107 Z2228 107),Z6582,(R u107 Z2228 107),(R u107 Z2228 107)⟩⟩,⟨⟨Z167,Z3388,Z7561,Z167⟩,⟨Z1019,Z4795,Z1019,Z1019⟩,⟨Z1620,(R (R (R Z5627 u48 48) u90 90) u112 112),Z1620,Z1620⟩,⟨(R u113 Z2506 113),(R Z6823 u88 88),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z329,Z3595,Z7708,Z329⟩,⟨Z1164,(R Z5066 u78 78),Z1164,Z1164⟩,⟨Z1880,(R (R Z5856 u48 48) u112 112),Z1880,Z1880⟩,⟨Z2673,(R Z6973 u88 88),Z2673,Z2673⟩⟩,⟨⟨Z481,Z3822,Z481,Z481⟩,⟨Z1313,(R (R (R Z5217 u48 48) u86 86) u112 112),Z1313,Z1313⟩,⟨Z2043,Z6206,Z2043,Z2043⟩,⟨Z2838,Z7196,Z2838,Z2838⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u126 Z3189 126),Z7442,(R u65 Z29 65)⟩,⟨(R u113 (R u65 Z872 65) 113),(R (R Z4494 u48 48) u112 112),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1540,(R (R (R Z5468 u48 48) u86 86) u112 112),Z1540,Z1540⟩,⟨(R u43 Z2246 43),Z6717,(R u43 Z2246 43),(R u43 Z2246 43)⟩⟩,⟨⟨Z189,Z3463,Z7598,Z189⟩,⟨Z1065,Z4868,Z1065,Z1065⟩,⟨(R u113 (R u65 Z1714 65) 113),(R (R Z5698 u48 48) u112 112),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨Z2522,Z6860,Z2522,Z2522⟩⟩,⟨⟨Z350,Z3671,Z7792,Z350⟩,⟨Z1194,(R Z5104 u78 78),Z1194,Z1194⟩,⟨(R u109 Z1930 109),Z6008,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u113 Z2720 113),Z7006,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u107 Z547 107),Z3880,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R Z1381 u28 28),Z5267,(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨Z2072,Z6316,Z2072,Z2072⟩,⟨(R u64 Z2854 64),Z7225,(R u64 Z2854 64),(R u64 Z2854 64)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u64 Z3220 64),Z7483,(R u65 Z63 65)⟩,⟨Z936,(R Z4684 u124 124),Z936,Z936⟩,⟨Z1585,(R (R Z5527 u48 48) u112 112),Z1585,Z1585⟩,⟨(R u109 Z2314 109),Z6757,(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨(R u65 Z237 65),Z3506,(R Z7636 u88 88),(R u65 Z237 65)⟩,⟨Z1103,(R Z4911 u78 78),Z1103,Z1103⟩,⟨Z1780,(R (R Z5756 u48 48) u112 112),Z1780,Z1780⟩,⟨(R u113 Z2555 113),Z6909,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z366,Z3713,Z366,Z366⟩,⟨Z1213,(R Z5148 u78 78),Z1213,Z1213⟩,⟨Z1976,Z6058,Z1976,Z1976⟩,⟨(R u126 Z2774 126),Z7045,(R u126 Z2774 126),(R u126 Z2774 126)⟩⟩,⟨⟨(R u92 Z611 92),(R (R Z4132 u78 78) u86 86),(R u92 Z611 92),(R u92 Z611 92)⟩,⟨(R u92 Z1445 92),Z5329,(R u92 Z1445 92),(R u92 Z1445 92)⟩,⟨(R Z2101 u112 112),Z6372,(R Z2101 u112 112),(R Z2101 u112 112)⟩,⟨Z2893,Z7266,Z2893,Z2893⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3317,(R Z7509 u88 88),(R u65 Z117 65)⟩,⟨Z985,(R Z4754 u78 78),Z985,Z985⟩,⟨Z1604,(R (R Z5580 u48 48) u112 112),Z1604,Z1604⟩,⟨(R u45 Z2336 45),Z6791,(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨Z277,Z3555,(R Z7667 u88 88),Z277⟩,⟨Z1148,Z5006,Z1148,Z1148⟩,⟨Z1849,(R (R Z5802 u48 48) u112 112),Z1849,Z1849⟩,⟨(R u113 Z2617 113),Z6946,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R (R Z405 u80 80) u88 88),Z3773,(R (R Z405 u80 80) u88 88),(R (R Z405 u80 80) u88 88)⟩,⟨Z1258,(R (R (R Z5178 u48 48) u78 78) u112 112),Z1258,Z1258⟩,⟨Z1996,(R Z6124 u88 88),Z1996,Z1996⟩,⟨Z2818,(R Z7116 u88 88),Z2818,Z2818⟩⟩,⟨⟨(R u16 Z685 16),Z4266,(R u16 Z685 16),(R u16 Z685 16)⟩,⟨Z1490,(R (R Z5368 u48 48) u112 112),Z1490,Z1490⟩,⟨Z2200,Z6442,Z2200,Z2200⟩,⟨(R Z2972 u62 62),Z7400,(R Z2972 u62 62),(R Z2972 u62 62)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R u45 Z3121 45),(R Z7426 u88 88),(R u1 Z14 1)⟩,⟨(R u16 Z788 16),Z4398,(R u16 Z788 16),(R u16 Z788 16)⟩,⟨Z1518,(R Z5423 u86 86),Z1518,Z1518⟩,⟨(R u107 Z2233 107),Z6587,(R u107 Z2233 107),(R u107 Z2233 107)⟩⟩,⟨⟨Z176,Z3432,(R Z7571 u88 88),Z176⟩,⟨(R u92 Z1029 92),(R (R (R Z4808 u48 48) u86 86) u112 112),(R u92 Z1029 92),(R u92 Z1029 92)⟩,⟨Z1624,(R (R (R (R Z5644 u48 48) u90 90) u112 112) u124 124),Z1624,Z1624⟩,⟨(R u113 Z2510 113),Z6830,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z333,Z3606,Z7772,Z333⟩,⟨Z1172,(R Z5074 u78 78),Z1172,Z1172⟩,⟨Z1884,Z5954,Z1884,Z1884⟩,⟨(R Z2679 u124 124),(R Z6977 u88 88),(R Z2679 u124 124),(R Z2679 u124 124)⟩⟩,⟨⟨(R (R Z506 u78 78) u90 90),Z3833,(R (R Z506 u78 78) u90 90),(R (R Z506 u78 78) u90 90)⟩,⟨Z1317,Z5225,Z1317,Z1317⟩,⟨Z2048,Z6226,Z2048,Z2048⟩,⟨(R u64 Z2842 64),Z7200,(R u64 Z2842 64),(R u64 Z2842 64)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R u126 Z3202 126),Z7456,(R u65 Z34 65)⟩,⟨Z894,(R (R Z4536 u48 48) u112 112),Z894,Z894⟩,⟨Z1572,(R (R (R Z5483 u48 48) u86 86) u112 112),Z1572,Z1572⟩,⟨(R u107 Z2272 107),Z6723,(R u107 Z2272 107),(R u107 Z2272 107)⟩⟩,⟨⟨Z193,Z3472,Z7602,Z193⟩,⟨(R Z1089 u86 86),Z4876,(R Z1089 u86 86),(R Z1089 u86 86)⟩,⟨Z1742,(R (R Z5712 u48 48) u112 112),Z1742,Z1742⟩,⟨(R u49 Z2526 49),Z6871,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z354,Z3680,Z7809,Z354⟩,⟨(R Z1198 u88 88),(R (R (R Z5110 u48 48) u78 78) u112 112),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z1955,Z6033,Z1955,Z1955⟩,⟨Z2734,Z7012,Z2734,Z2734⟩⟩,⟨⟨(R u107 Z556 107),Z3884,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R u92 Z1387 92),(R (R Z5280 u48 48) u112 112),(R u92 Z1387 92),(R u92 Z1387 92)⟩,⟨Z2079,Z6332,Z2079,Z2079⟩,⟨(R u64 Z2858 64),(R Z7231 u88 88),(R u64 Z2858 64),(R u64 Z2858 64)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3255,Z7492,(R u65 Z67 65)⟩,⟨Z957,(R (R (R Z4698 u48 48) u112 112) u124 124),Z957,Z957⟩,⟨Z1589,(R (R Z5537 u48 48) u112 112),Z1589,Z1589⟩,⟨(R u109 Z2319 109),Z6762,(R u109 Z2319 109),(R u109 Z2319 109)⟩⟩,⟨⟨Z251,Z3525,(R Z7641 u88 88),Z251⟩,⟨Z1107,(R (R Z4918 u78 78) u124 124),Z1107,Z1107⟩,⟨(R u43 Z1789 43),(R Z5765 u124 124),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨Z2575,Z6915,Z2575,Z2575⟩⟩,⟨⟨(R u16 Z370 16),Z3719,(R u16 Z370 16),(R u16 Z370 16)⟩,⟨Z1217,(R (R (R Z5152 u48 48) u78 78) u112 112),Z1217,Z1217⟩,⟨Z1983,Z6072,Z1983,Z1983⟩,⟨Z2797,(R Z7070 u88 88),Z2797,Z2797⟩⟩,⟨⟨(R u45 Z625 45),(R Z4176 u78 78),(R u45 Z625 45),(R u45 Z625 45)⟩,⟨(R (R u92 (R Z1462 u90 90) 92) u124 124),(R Z5343 u90 90),(R (R u92 (R Z1462 u90 90) 92) u124 124),(R (R u92 (R Z1462 u90 90) 92) u124 124)⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z6403 u88 88),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R u113 Z2928 113),Z7270,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3322,Z7517,(R u65 Z128 65)⟩,⟨Z990,(R (R (R Z4763 u48 48) u78 78) u112 112),Z990,Z990⟩,⟨Z1608,(R Z5597 u90 90),Z1608,Z1608⟩,⟨(R u126 (R u109 Z2363 109) 126),Z6798,(R u126 (R u109 Z2363 109) 126),(R u126 (R u109 Z2363 109) 126)⟩⟩,⟨⟨(R Z296 u86 86),Z3566,(R Z7675 u88 88),(R Z296 u86 86)⟩,⟨Z1152,(R (R Z5024 u48 48) u112 112),Z1152,Z1152⟩,⟨Z1856,(R (R Z5818 u48 48) u112 112),Z1856,Z1856⟩,⟨Z2645,Z6953,Z2645,Z2645⟩⟩,⟨⟨(R u65 Z434 65),Z3795,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1279,(R (R (R Z5186 u48 48) u78 78) u112 112),Z1279,Z1279⟩,⟨Z2017,Z6140,Z2017,Z2017⟩,⟨Z2822,Z7139,Z2822,Z2822⟩⟩,⟨⟨(R u16 Z732 16),Z4298,(R u16 Z732 16),(R u16 Z732 16)⟩,⟨Z1496,Z5375,Z1496,Z1496⟩,⟨Z2204,(R Z6462 u88 88),Z2204,Z2204⟩,⟨Z2999,Z7406,Z2999,Z2999⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u126 (R u109 Z3137 109) 126),(R Z7430 u88 88),(R u65 Z21 65)⟩,⟨(R u16 Z798 16),(R Z4422 u90 90),(R u16 Z798 16),(R u16 Z798 16)⟩,⟨Z1522,(R (R Z5435 u86 86) u90 90),Z1522,Z1522⟩,⟨(R u107 Z2237 107),Z6596,(R u107 Z2237 107),(R u107 Z2237 107)⟩⟩,⟨⟨Z180,Z3451,(R Z7575 u88 88),Z180⟩,⟨(R Z1038 u88 88),(R Z4823 u124 124),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R u64 Z1634 64),(R Z5660 u124 124),(R u64 Z1634 64),(R u64 Z1634 64)⟩,⟨(R u113 Z2514 113),Z6848,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z340,Z3632,Z7778,Z340⟩,⟨Z1186,(R Z5084 u78 78),Z1186,Z1186⟩,⟨Z1888,Z5972,Z1888,Z1888⟩,⟨(R u49 Z2688 49),Z6984,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R (R Z511 u78 78) u90 90),Z3858,(R (R Z511 u78 78) u90 90),(R (R Z511 u78 78) u90 90)⟩,⟨Z1327,(R (R (R Z5242 u48 48) u90 90) u112 112),Z1327,Z1327⟩,⟨Z2053,Z6300,Z2053,Z2053⟩,⟨Z2846,Z7211,Z2846,Z2846⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R u126 Z3206 126) u128 128),Z7463,(R u1 Z39 1)⟩,⟨Z905,(R (R Z4572 u48 48) u112 112),Z905,Z905⟩,⟨Z1576,(R Z5495 u86 86),Z1576,Z1576⟩,⟨(R u45 Z2306 45),(R Z6736 u88 88),(R u45 Z2306 45),(R u45 Z2306 45)⟩⟩,⟨⟨(R u1 Z206 1),Z3491,Z7610,(R u1 Z206 1)⟩,⟨Z1094,Z4885,Z1094,Z1094⟩,⟨Z1768,(R (R Z5727 u48 48) u112 112),Z1768,Z1768⟩,⟨(R u49 Z2531 49),Z6892,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u16 Z358 16),Z3686,Z7834,(R u16 Z358 16)⟩,⟨Z1204,(R (R (R Z5124 u78 78) u90 90) u124 124),Z1204,Z1204⟩,⟨Z1964,Z6044,Z1964,Z1964⟩,⟨(R Z2756 u62 62),Z7022,(R Z2756 u62 62),(R Z2756 u62 62)⟩⟩,⟨⟨(R u16 Z570 16),Z4020,(R u16 Z570 16),(R u16 Z570 16)⟩,⟨(R u92 Z1391 92),(R (R Z5298 u48 48) u112 112),(R u92 Z1391 92),(R u92 Z1391 92)⟩,⟨Z2087,Z6342,Z2087,Z2087⟩,⟨Z2869,(R Z7236 u88 88),Z2869,Z2869⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z3262 u128 128),Z7497,(R u65 Z71 65)⟩,⟨Z967,(R (R Z4708 u48 48) u112 112),Z967,Z967⟩,⟨Z1594,Z5547,Z1594,Z1594⟩,⟨(R u109 Z2323 109),Z6782,(R u109 Z2323 109),(R u109 Z2323 109)⟩⟩,⟨⟨Z262,Z3536,(R Z7655 u88 88),Z262⟩,⟨Z1111,(R (R Z4947 u48 48) u112 112),Z1111,Z1111⟩,⟨(R u107 Z1827 107),(R (R (R Z5780 u48 48) u112 112) u124 124),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2602 113),Z6935,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z380,Z3735,Z380,Z380⟩,⟨Z1223,(R Z5161 u78 78),Z1223,Z1223⟩,⟨Z1988,Z6084,Z1988,Z1988⟩,⟨Z2807,Z7091,Z2807,Z2807⟩⟩,⟨⟨(R u109 Z657 109),(R (R Z4233 u48 48) u112 112),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1468,(R (R Z5349 u90 90) u124 124),Z1468,Z1468⟩,⟨Z2155,Z6416,Z2155,Z2155⟩,⟨Z2942,Z7279,Z2942,Z2942⟩⟩⟩,⟨⟨⟨Z158,Z3339,Z7532,Z158⟩,⟨Z996,Z4768,Z996,Z996⟩,⟨Z1612,(R Z5608 u90 90),Z1612,Z1612⟩,⟨(R u109 (R u107 Z2419 107) 109),Z6809,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩⟩,⟨⟨Z300,Z3574,(R Z7682 u88 88),Z300⟩,⟨Z1156,Z5046,Z1156,Z1156⟩,⟨Z1866,(R (R (R Z5829 u48 48) u112 112) u124 124),Z1866,Z1866⟩,⟨Z2650,Z6960,Z2650,Z2650⟩⟩,⟨⟨(R u65 Z449 65),Z3810,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1296,Z5196,Z1296,Z1296⟩,⟨Z2022,Z6178,Z2022,Z2022⟩,⟨Z2829,Z7167,Z2829,Z2829⟩⟩,⟨⟨Z767,(R Z4326 u86 86),Z767,Z767⟩,⟨Z1500,Z5384,Z1500,Z1500⟩,⟨(R u43 Z2212 43),(R Z6476 u88 88),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u43 Z3019 43),(R Z7411 u88 88),(R u43 Z3019 43),(R u43 Z3019 43)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u109 Z3145 109),Z7436,(R u65 Z25 65)⟩,⟨(R u49 (R u1 Z846 1) 49),(R (R (R Z4450 u48 48) u90 90) u112 112),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1530,(R (R Z5442 u86 86) u90 90),Z1530,Z1530⟩,⟨(R u107 Z2241 107),Z6692,(R u107 Z2241 107),(R u107 Z2241 107)⟩⟩,⟨⟨Z185,Z3456,Z7583,Z185⟩,⟨Z1051,(R (R Z4854 u48 48) u112 112),Z1051,Z1051⟩,⟨(R u64 (R u16 Z1645 16) 64),(R (R Z5675 u48 48) u112 112),(R u64 (R u16 Z1645 16) 64),(R u64 (R u16 Z1645 16) 64)⟩,⟨(R u113 Z2518 113),Z6852,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z346,Z3639,Z7784,Z346⟩,⟨Z1190,(R (R (R (R Z5097 u48 48) u78 78) u86 86) u112 112),Z1190,Z1190⟩,⟨(R u45 Z1904 45),(R Z5984 u88 88),(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨(R u113 Z2713 113),Z7002,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u43 Z531 43),Z3864,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R Z1333 u28 28),Z5257,(R Z1333 u28 28),(R Z1333 u28 28)⟩,⟨Z2061,(R Z6304 u88 88),Z2061,Z2061⟩,⟨Z2850,Z7218,Z2850,Z2850⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R u126 Z3210 126) u128 128),Z7476,(R u1 Z43 1)⟩,⟨(R (R Z930 u86 86) u90 90),(R Z4640 u124 124),(R (R Z930 u86 86) u90 90),(R (R Z930 u86 86) u90 90)⟩,⟨Z1581,(R Z5515 u90 90),Z1581,Z1581⟩,⟨(R u45 Z2310 45),Z6749,(R u45 Z2310 45),(R u45 Z2310 45)⟩⟩,⟨⟨(R u65 Z227 65),Z3500,Z7628,(R u65 Z227 65)⟩,⟨Z1099,(R (R (R Z4895 u48 48) u112 112) u124 124),Z1099,Z1099⟩,⟨Z1775,(R (R Z5746 u48 48) u112 112),Z1775,Z1775⟩,⟨(R u113 Z2551 113),Z6904,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u16 Z362 16),Z3707,(R u16 Z362 16),(R u16 Z362 16)⟩,⟨Z1209,(R Z5140 u78 78),Z1209,Z1209⟩,⟨Z1969,Z6050,Z1969,Z1969⟩,⟨Z2763,Z7031,Z2763,Z2763⟩⟩,⟨⟨(R u92 Z594 92),(R (R Z4104 u48 48) u112 112),(R u92 Z594 92),(R u92 Z594 92)⟩,⟨Z1403,(R Z5307 u124 124),Z1403,Z1403⟩,⟨(R Z2096 u112 112),(R Z6354 u88 88),(R Z2096 u112 112),(R Z2096 u112 112)⟩,⟨(R Z2889 u88 88),Z7244,(R Z2889 u88 88),(R Z2889 u88 88)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R u64 Z3273 64),(R Z7504 u88 88),(R u1 Z91 1)⟩,⟨Z979,Z4743,Z979,Z979⟩,⟨Z1600,(R (R Z5567 u48 48) u112 112),Z1600,Z1600⟩,⟨(R u109 Z2327 109),Z6787,(R u109 Z2327 109),(R u109 Z2327 109)⟩⟩,⟨⟨Z268,Z3547,(R Z7662 u88 88),Z268⟩,⟨Z1115,(R Z4981 u90 90),Z1115,Z1115⟩,⟨Z1837,(R (R Z5791 u48 48) u112 112),Z1837,Z1837⟩,⟨(R u113 Z2612 113),Z6941,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),Z3756,(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨Z1227,(R Z5168 u78 78),Z1227,Z1227⟩,⟨Z1992,Z6094,Z1992,Z1992⟩,⟨Z2812,(R Z7107 u88 88),Z2812,Z2812⟩⟩,⟨⟨(R u109 Z664 109),(R Z4244 u124 124),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1484,Z5355,Z1484,Z1484⟩,⟨Z2178,Z6430,Z2178,Z2178⟩,⟨Z2962,Z7285,Z2962,Z2962⟩⟩⟩,⟨⟨⟨Z162,Z3357,Z7536,Z162⟩,⟨Z1005,Z4785,Z1005,Z1005⟩,⟨Z1616,(R (R (R Z5620 u48 48) u90 90) u112 112),Z1616,Z1616⟩,⟨(R u49 Z2491 49),Z6815,(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨Z320,Z3589,Z7702,Z320⟩,⟨Z1160,(R Z5059 u78 78),Z1160,Z1160⟩,⟨Z1875,(R (R (R Z5844 u48 48) u112 112) u124 124),Z1875,Z1875⟩,⟨Z2664,Z6966,Z2664,Z2664⟩⟩,⟨⟨Z471,Z3817,Z471,Z471⟩,⟨(R Z1304 u90 90),(R (R Z5203 u48 48) u112 112),(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨Z2032,(R Z6188 u88 88),Z2032,Z2032⟩,⟨Z2834,Z7191,Z2834,Z2834⟩⟩,⟨⟨(R Z775 u80 80),(R Z4346 u86 86),(R Z775 u80 80),(R Z775 u80 80)⟩,⟨Z1507,(R (R Z5392 u48 48) u112 112),Z1507,Z1507⟩,⟨(R u43 Z2224 43),Z6572,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u107 Z3044 107),Z7416,(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R u64 Z3069 64),Z7421,(R u1 Z8 1)⟩,⟨(R u16 Z782 16),(R (R Z4360 u86 86) u124 124),(R u16 Z782 16),(R u16 Z782 16)⟩,⟨Z1515,(R (R Z5411 u48 48) u112 112),Z1515,Z1515⟩,⟨(R u107 Z2229 107),Z6584,(R u107 Z2229 107),(R u107 Z2229 107)⟩⟩,⟨⟨Z172,Z3390,(R Z7567 u88 88),Z172⟩,⟨(R u92 Z1023 92),(R (R Z4800 u86 86) u90 90),(R u92 Z1023 92),(R u92 Z1023 92)⟩,⟨Z1621,(R (R (R Z5633 u48 48) u90 90) u112 112),Z1621,Z1621⟩,⟨(R u113 Z2507 113),(R Z6824 u88 88),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z330,Z3596,Z7710,Z330⟩,⟨Z1166,(R Z5067 u78 78),Z1166,Z1166⟩,⟨Z1881,(R (R (R Z5863 u48 48) u112 112) u124 124),Z1881,Z1881⟩,⟨(R Z2675 u124 124),(R Z6974 u88 88),(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨Z484,Z3823,Z484,Z484⟩,⟨Z1314,(R Z5222 u90 90),Z1314,Z1314⟩,⟨Z2044,Z6209,Z2044,Z2044⟩,⟨Z2839,Z7197,Z2839,Z2839⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u126 Z3191 126),Z7453,(R u65 Z30 65)⟩,⟨(R u113 (R u65 Z875 65) 113),(R (R Z4496 u48 48) u112 112),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R Z1541 u62 62),(R Z5473 u86 86),(R Z1541 u62 62),(R Z1541 u62 62)⟩,⟨(R u43 Z2250 43),Z6718,(R u43 Z2250 43),(R u43 Z2250 43)⟩⟩,⟨⟨Z190,Z3464,Z7599,Z190⟩,⟨Z1082,Z4869,Z1082,Z1082⟩,⟨(R u113 (R u65 Z1720 65) 113),(R (R (R Z5699 u48 48) u112 112) u124 124),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u49 Z2523 49),Z6863,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z351,Z3672,Z7798,Z351⟩,⟨(R Z1195 u88 88),(R Z5105 u78 78),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u109 Z1931 109),Z6010,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u113 Z2725 113),Z7007,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R u107 Z548 107),Z3881,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R Z1382 u28 28),Z5271,(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨(R Z2074 u48 48),Z6318,(R Z2074 u48 48),(R Z2074 u48 48)⟩,⟨(R u64 Z2855 64),(R Z7227 u88 88),(R u64 Z2855 64),(R u64 Z2855 64)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3237,Z7484,(R u65 Z64 65)⟩,⟨Z941,(R (R Z4694 u48 48) u112 112),Z941,Z941⟩,⟨Z1586,(R Z5529 u124 124),Z1586,Z1586⟩,⟨(R u109 Z2315 109),Z6758,(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨(R u65 Z239 65),Z3517,(R Z7637 u88 88),(R u65 Z239 65)⟩,⟨Z1104,(R Z4912 u78 78),Z1104,Z1104⟩,⟨Z1781,Z5757,Z1781,Z1781⟩,⟨(R u113 Z2556 113),Z6910,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u16 Z367 16),Z3715,(R u16 Z367 16),(R u16 Z367 16)⟩,⟨Z1214,(R Z5149 u78 78),Z1214,Z1214⟩,⟨Z1979,Z6066,Z1979,Z1979⟩,⟨(R u126 Z2777 126),Z7049,(R u126 Z2777 126),(R u126 Z2777 126)⟩⟩,⟨⟨(R Z613 u80 80),(R (R Z4140 u78 78) u90 90),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u92 Z1447 92),(R (R Z5335 u48 48) u112 112),(R u92 Z1447 92),(R u92 Z1447 92)⟩,⟨(R u45 (R u43 Z2103 43) 45),Z6384,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R u49 Z2902 49),Z7267,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3318,(R Z7510 u88 88),(R u65 Z125 65)⟩,⟨Z986,(R Z4757 u78 78),Z986,Z986⟩,⟨Z1605,(R Z5581 u124 124),Z1605,Z1605⟩,⟨(R u45 Z2338 45),Z6793,(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨Z286,Z3557,(R Z7669 u88 88),Z286⟩,⟨Z1149,(R (R Z5007 u48 48) u112 112),Z1149,Z1149⟩,⟨Z1850,(R (R Z5807 u48 48) u112 112),Z1850,Z1850⟩,⟨Z2626,(R Z6947 u88 88),Z2626,Z2626⟩⟩,⟨⟨Z406,Z3774,Z406,Z406⟩,⟨Z1261,(R (R Z5180 u78 78) u124 124),Z1261,Z1261⟩,⟨Z2003,Z6133,Z2003,Z2003⟩,⟨Z2819,Z7119,Z2819,Z2819⟩⟩,⟨⟨Z688,Z4276,Z688,Z688⟩,⟨Z1493,Z5372,Z1493,Z1493⟩,⟨Z2201,(R Z6457 u88 88),Z2201,Z2201⟩,⟨(R u126 Z2978 126),Z7402,(R u126 Z2978 126),(R u126 Z2978 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u45 Z3124 45),(R Z7427 u88 88),(R u1 Z18 1)⟩,⟨(R u16 Z789 16),(R (R Z4402 u48 48) u112 112),(R u16 Z789 16),(R u16 Z789 16)⟩,⟨Z1519,(R (R (R Z5426 u48 48) u86 86) u112 112),Z1519,Z1519⟩,⟨(R u107 Z2234 107),Z6588,(R u107 Z2234 107),(R u107 Z2234 107)⟩⟩,⟨⟨Z177,Z3434,(R Z7572 u88 88),Z177⟩,⟨(R u92 Z1030 92),Z4816,(R u92 Z1030 92),(R u92 Z1030 92)⟩,⟨Z1625,(R (R (R Z5646 u48 48) u90 90) u112 112),Z1625,Z1625⟩,⟨(R u113 Z2511 113),Z6832,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z334,Z3610,Z7773,Z334⟩,⟨Z1173,(R Z5078 u78 78),Z1173,Z1173⟩,⟨Z1885,Z5956,Z1885,Z1885⟩,⟨(R Z2680 u124 124),(R Z6978 u88 88),(R Z2680 u124 124),(R Z2680 u124 124)⟩⟩,⟨⟨(R Z507 u78 78),Z3842,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1324,(R (R Z5230 u48 48) u112 112),Z1324,Z1324⟩,⟨Z2049,Z6294,Z2049,Z2049⟩,⟨Z2843,(R Z7203 u88 88),Z2843,Z2843⟩⟩⟩,⟨⟨⟨Z35,(R u126 Z3203 126),Z7457,Z35⟩,⟨Z900,(R (R Z4569 u48 48) u112 112),Z900,Z900⟩,⟨Z1573,(R Z5484 u86 86),Z1573,Z1573⟩,⟨(R u107 Z2277 107),Z6725,(R u107 Z2277 107),(R u107 Z2277 107)⟩⟩,⟨⟨Z194,Z3473,Z7603,Z194⟩,⟨(R Z1090 u86 86),(R (R Z4878 u48 48) u112 112),(R Z1090 u86 86),(R Z1090 u86 86)⟩,⟨Z1754,Z5713,Z1754,Z1754⟩,⟨(R u49 Z2528 49),Z6872,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u16 Z355 16),Z3682,Z7810,(R u16 Z355 16)⟩,⟨(R Z1199 u88 88),(R Z5111 u78 78),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z1956,Z6034,Z1956,Z1956⟩,⟨Z2744,Z7014,Z2744,Z2744⟩⟩,⟨⟨(R u107 Z557 107),Z3889,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R u92 Z1388 92),(R (R Z5287 u48 48) u112 112),(R u92 Z1388 92),(R u92 Z1388 92)⟩,⟨Z2081,Z6334,Z2081,Z2081⟩,⟨Z2859,(R Z7232 u88 88),Z2859,Z2859⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z3258 u128 128),Z7493,(R u65 Z68 65)⟩,⟨Z958,(R (R (R Z4699 u48 48) u112 112) u124 124),Z958,Z958⟩,⟨Z1590,(R Z5539 u124 124),Z1590,Z1590⟩,⟨(R u109 Z2320 109),Z6779,(R u109 Z2320 109),(R u109 Z2320 109)⟩⟩,⟨⟨Z256,Z3527,(R Z7652 u88 88),Z256⟩,⟨Z1108,(R (R Z4932 u48 48) u112 112),Z1108,Z1108⟩,⟨(R u107 Z1815 107),(R (R Z5769 u48 48) u112 112),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u49 Z2576 49),Z6932,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u16 Z371 16),Z3721,(R u16 Z371 16),(R u16 Z371 16)⟩,⟨Z1218,(R Z5153 u78 78),Z1218,Z1218⟩,⟨Z1984,Z6074,Z1984,Z1984⟩,⟨Z2801,Z7073,Z2801,Z2801⟩⟩,⟨⟨(R u45 Z627 45),(R (R Z4180 u78 78) u124 124),(R u45 Z627 45),(R u45 Z627 45)⟩,⟨(R (R u92 (R Z1463 u90 90) 92) u124 124),(R Z5346 u90 90),(R (R u92 (R Z1463 u90 90) 92) u124 124),(R (R u92 (R Z1463 u90 90) 92) u124 124)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z6404 u88 88),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u113 Z2930 113),Z7272,(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3325,Z7518,(R u65 Z130 65)⟩,⟨Z992,(R Z4764 u78 78),Z992,Z992⟩,⟨Z1609,(R (R (R Z5603 u48 48) u90 90) u112 112),Z1609,Z1609⟩,⟨(R u45 (R u43 Z2393 43) 45),Z6800,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩⟩,⟨⟨(R (R Z297 u78 78) u86 86),Z3569,(R Z7676 u88 88),(R (R Z297 u78 78) u86 86)⟩,⟨Z1153,(R (R Z5031 u48 48) u112 112),Z1153,Z1153⟩,⟨Z1858,Z5819,Z1858,Z1858⟩,⟨Z2646,Z6954,Z2646,Z2646⟩⟩,⟨⟨(R u65 Z437 65),Z3797,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1280,(R (R Z5187 u78 78) u124 124),Z1280,Z1280⟩,⟨Z2018,Z6160,Z2018,Z2018⟩,⟨Z2823,Z7140,Z2823,Z2823⟩⟩,⟨⟨Z750,(R (R Z4318 u86 86) u90 90),Z750,Z750⟩,⟨Z1497,Z5376,Z1497,Z1497⟩,⟨Z2205,(R Z6464 u88 88),Z2205,Z2205⟩,⟨(R u43 Z3005 43),Z7407,(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u126 (R u109 Z3139 109) 126),(R Z7431 u88 88),(R u65 Z22 65)⟩,⟨(R (R u16 Z801 16) u48 48),(R Z4424 u90 90),(R (R u16 Z801 16) u48 48),(R (R u16 Z801 16) u48 48)⟩,⟨Z1524,(R (R (R (R Z5438 u48 48) u86 86) u90 90) u112 112),Z1524,Z1524⟩,⟨(R u107 Z2238 107),Z6612,(R u107 Z2238 107),(R u107 Z2238 107)⟩⟩,⟨⟨Z182,Z3452,(R Z7576 u88 88),Z182⟩,⟨Z1042,(R (R (R Z4833 u48 48) u90 90) u112 112),Z1042,Z1042⟩,⟨(R u64 (R u16 Z1635 16) 64),Z5662,(R u64 (R u16 Z1635 16) 64),(R u64 (R u16 Z1635 16) 64)⟩,⟨(R u113 Z2515 113),Z6849,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z341,Z3633,Z7779,Z341⟩,⟨Z1187,(R (R (R Z5089 u78 78) u86 86) u90 90),Z1187,Z1187⟩,⟨Z1889,Z5976,Z1889,Z1889⟩,⟨(R u49 Z2694 49),Z6987,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R u43 Z519 43),Z3859,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R Z1328 u28 28),(R Z5246 u90 90),(R Z1328 u28 28),(R Z1328 u28 28)⟩,⟨Z2055,(R Z6301 u88 88),Z2055,Z2055⟩,⟨Z2847,Z7213,Z2847,Z2847⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R u126 Z3207 126) u128 128),Z7464,(R u1 Z40 1)⟩,⟨Z906,(R (R Z4604 u48 48) u112 112),Z906,Z906⟩,⟨Z1577,(R (R (R Z5499 u48 48) u86 86) u112 112),Z1577,Z1577⟩,⟨(R u45 Z2307 45),Z6739,(R u45 Z2307 45),(R u45 Z2307 45)⟩⟩,⟨⟨(R u65 Z221 65),Z3493,Z7614,(R u65 Z221 65)⟩,⟨Z1096,Z4888,Z1096,Z1096⟩,⟨Z1771,(R (R Z5738 u48 48) u112 112),Z1771,Z1771⟩,⟨(R u49 Z2532 49),Z6895,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z359,Z3688,Z7837,Z359⟩,⟨Z1205,(R Z5130 u78 78),Z1205,Z1205⟩,⟨Z1965,Z6046,Z1965,Z1965⟩,⟨Z2757,Z7023,Z2757,Z2757⟩⟩,⟨⟨(R u16 Z576 16),(R (R Z4030 u48 48) u112 112),(R u16 Z576 16),(R u16 Z576 16)⟩,⟨(R u92 Z1392 92),(R (R Z5303 u48 48) u112 112),(R u92 Z1392 92),(R u92 Z1392 92)⟩,⟨Z2088,Z6344,Z2088,Z2088⟩,⟨Z2872,Z7239,Z2872,Z2872⟩⟩⟩,⟨⟨⟨Z87,Z3263,Z7499,Z87⟩,⟨Z968,(R Z4712 u124 124),Z968,Z968⟩,⟨Z1596,(R Z5548 u124 124),Z1596,Z1596⟩,⟨(R u109 Z2324 109),Z6784,(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨Z263,Z3540,(R Z7656 u88 88),Z263⟩,⟨Z1112,Z4951,Z1112,Z1112⟩,⟨(R u107 Z1828 107),(R (R Z5782 u48 48) u112 112),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2603 113),Z6937,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z383,Z3737,Z383,Z383⟩,⟨Z1224,(R (R Z5162 u78 78) u124 124),Z1224,Z1224⟩,⟨Z1989,Z6086,Z1989,Z1989⟩,⟨Z2809,(R Z7095 u88 88),Z2809,Z2809⟩⟩,⟨⟨(R u109 Z659 109),(R (R Z4234 u48 48) u112 112),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1471,(R Z5351 u90 90),Z1471,Z1471⟩,⟨Z2175,Z6418,Z2175,Z2175⟩,⟨Z2946,Z7281,Z2946,Z2946⟩⟩⟩,⟨⟨⟨Z159,Z3351,Z7533,Z159⟩,⟨Z999,Z4774,Z999,Z999⟩,⟨Z1613,(R Z5611 u90 90),Z1613,Z1613⟩,⟨(R u109 (R u107 Z2420 107) 109),Z6810,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩⟩,⟨⟨Z308,Z3575,(R Z7683 u88 88),Z308⟩,⟨Z1157,(R (R Z5047 u48 48) u112 112),Z1157,Z1157⟩,⟨Z1869,(R (R Z5831 u48 48) u112 112),Z1869,Z1869⟩,⟨Z2651,Z6962,Z2651,Z2651⟩⟩,⟨⟨Z455,Z3811,Z455,Z455⟩,⟨Z1299,Z5197,Z1299,Z1299⟩,⟨Z2025,Z6181,Z2025,Z2025⟩,⟨Z2830,Z7188,Z2830,Z2830⟩⟩,⟨⟨(R Z772 u80 80),(R Z4337 u86 86),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1501,(R (R Z5385 u48 48) u112 112),Z1501,Z1501⟩,⟨(R u43 Z2213 43),(R Z6478 u88 88),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R u107 Z3037 107),Z7412,(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u109 Z3147 109),Z7438,(R u65 Z26 65)⟩,⟨(R u49 (R u1 Z849 1) 49),(R (R (R Z4452 u48 48) u90 90) u112 112),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1531,(R (R (R Z5449 u48 48) u86 86) u112 112),Z1531,Z1531⟩,⟨Z2242,Z6713,Z2242,Z2242⟩⟩,⟨⟨Z186,Z3458,Z7584,Z186⟩,⟨Z1056,(R (R Z4863 u48 48) u112 112),Z1056,Z1056⟩,⟨(R u92 Z1652 92),(R (R Z5682 u48 48) u112 112),(R u92 Z1652 92),(R u92 Z1652 92)⟩,⟨(R u113 Z2519 113),Z6853,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z347,Z3641,Z7787,Z347⟩,⟨Z1191,(R (R Z5098 u78 78) u86 86),Z1191,Z1191⟩,⟨(R u109 Z1918 109),Z5994,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u113 Z2714 113),Z7003,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u43 Z532 43),Z3866,(R u43 Z532 43),(R u43 Z532 43)⟩,⟨Z1360,Z5258,Z1360,Z1360⟩,⟨Z2062,Z6306,Z2062,Z2062⟩,⟨(R u64 Z2851 64),Z7219,(R u64 Z2851 64),(R u64 Z2851 64)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3211,Z7477,(R u1 Z44 1)⟩,⟨(R (R Z931 u86 86) u90 90),(R (R Z4656 u48 48) u112 112),(R (R Z931 u86 86) u90 90),(R (R Z931 u86 86) u90 90)⟩,⟨Z1582,(R (R (R Z5516 u48 48) u90 90) u112 112),Z1582,Z1582⟩,⟨(R u45 Z2311 45),(R Z6752 u88 88),(R u45 Z2311 45),(R u45 Z2311 45)⟩⟩,⟨⟨(R u65 Z231 65),Z3501,Z7630,(R u65 Z231 65)⟩,⟨Z1100,(R (R Z4897 u48 48) u112 112),Z1100,Z1100⟩,⟨Z1777,(R Z5747 u124 124),Z1777,Z1777⟩,⟨(R u113 Z2552 113),(R Z6905 u88 88),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z363,Z3708,Z363,Z363⟩,⟨Z1210,(R (R (R Z5143 u48 48) u78 78) u112 112),Z1210,Z1210⟩,⟨Z1972,Z6052,Z1972,Z1972⟩,⟨(R u126 Z2768 126),Z7032,(R u126 Z2768 126),(R u126 Z2768 126)⟩⟩,⟨⟨(R u92 Z599 92),(R Z4112 u124 124),(R u92 Z599 92),(R u92 Z599 92)⟩,⟨Z1404,(R (R (R Z5322 u48 48) u86 86) u112 112),Z1404,Z1404⟩,⟨(R Z2097 u112 112),(R Z6356 u88 88),(R Z2097 u112 112),(R Z2097 u112 112)⟩,⟨(R (R Z2890 u88 88) u128 128),Z7246,(R (R Z2890 u88 88) u128 128),(R (R Z2890 u88 88) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u64 Z3282 64),(R Z7505 u88 88),(R u1 Z100 1)⟩,⟨Z980,(R (R Z4746 u48 48) u112 112),Z980,Z980⟩,⟨Z1601,(R (R Z5572 u48 48) u112 112),Z1601,Z1601⟩,⟨(R u109 Z2328 109),Z6788,(R u109 Z2328 109),(R u109 Z2328 109)⟩⟩,⟨⟨Z270,Z3548,(R Z7663 u88 88),Z270⟩,⟨Z1119,(R (R (R Z4986 u48 48) u90 90) u112 112),Z1119,Z1119⟩,⟨Z1840,Z5792,Z1840,Z1840⟩,⟨(R u113 Z2613 113),Z6942,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R Z402 u88 88),Z3763,(R Z402 u88 88),(R Z402 u88 88)⟩,⟨Z1254,(R Z5171 u78 78),Z1254,Z1254⟩,⟨Z1993,Z6110,Z1993,Z1993⟩,⟨Z2815,(R Z7109 u88 88),Z2815,Z2815⟩⟩,⟨⟨(R Z665 u78 78),Z4258,(R Z665 u78 78),(R Z665 u78 78)⟩,⟨Z1487,(R (R Z5358 u48 48) u112 112),Z1487,Z1487⟩,⟨Z2179,Z6434,Z2179,Z2179⟩,⟨Z2966,Z7288,Z2966,Z2966⟩⟩⟩,⟨⟨⟨Z164,Z3359,Z7542,Z164⟩,⟨Z1008,Z4789,Z1008,Z1008⟩,⟨Z1617,(R Z5621 u90 90),Z1617,Z1617⟩,⟨(R u49 Z2495 49),(R Z6818 u88 88),(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨Z321,Z3591,Z7703,Z321⟩,⟨Z1161,(R Z5061 u78 78),Z1161,Z1161⟩,⟨Z1876,(R (R Z5846 u48 48) u112 112),Z1876,Z1876⟩,⟨Z2666,Z6967,Z2666,Z2666⟩⟩,⟨⟨Z472,Z3818,Z472,Z472⟩,⟨(R Z1305 u90 90),(R Z5205 u124 124),(R Z1305 u90 90),(R Z1305 u90 90)⟩,⟨Z2035,Z6198,Z2035,Z2035⟩,⟨Z2835,Z7193,Z2835,Z2835⟩⟩,⟨⟨Z776,(R Z4348 u86 86),Z776,Z776⟩,⟨Z1509,(R (R Z5398 u48 48) u112 112),Z1509,Z1509⟩,⟨(R u43 Z2225 43),Z6574,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u107 Z3045 107),Z7417,(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37694 ok37694)
