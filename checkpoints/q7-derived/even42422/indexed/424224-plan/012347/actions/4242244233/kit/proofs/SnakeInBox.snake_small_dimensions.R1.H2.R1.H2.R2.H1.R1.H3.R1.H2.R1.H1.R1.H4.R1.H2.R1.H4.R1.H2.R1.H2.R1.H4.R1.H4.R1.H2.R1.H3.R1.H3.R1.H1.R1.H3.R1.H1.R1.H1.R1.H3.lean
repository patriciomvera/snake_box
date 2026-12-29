import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1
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
private def s31051 : Store4 := (node (node (node (node (node (node (lf 3589) (lf 206089) (lf 3589) (lf 3589)) (node (lf 12392634598532) (lf 34129116176) (lf 12392634598532) (lf 12392634598532)) (node (lf 35395) (lf 27430787136) (lf 35395) (lf 35395)) (node (lf 61196997) (lf 8600948529221644) (lf 61196997) (lf 61196997))) (node (node (lf 4758337233298133510) (lf 198973) (lf 4758337233298133510) (lf 4758337233298133510)) (node (lf 8468057615) (lf 25786604572) (lf 8468057615) (lf 8468057615)) (node (lf 61710027) (lf 29967806478) (lf 61710027) (lf 61710027)) (node (lf 62245581) (lf 14313536385044) (lf 62245581) (lf 62245581))) (node (node (lf 2285640201) (lf 200053) (lf 2285640201) (lf 2285640201)) (node (lf 16792832788628) (lf 8740314044999710) (lf 16792832788628) (lf 16792832788628)) (node (lf 109267) (lf 17622163324978) (lf 109267) (lf 109267)) (node (lf 34022484661) (lf 9021514951204900) (lf 34022484661) (lf 34022484661))) (node (node (lf 48049799) (lf 51211318) (lf 48049799) (lf 48049799)) (node (lf 16793237021) (lf 65099896) (lf 16793237021) (lf 16793237021)) (node (lf 113355) (lf 7329775102217224) (lf 113355) (lf 113355)) (node (lf 17346914925) (lf 7331292567861298) (lf 17346914925) (lf 17346914925)))) (node (node (node (lf 83595) (lf 212253) (lf 83595) (lf 83595)) (node (lf 30917873314) (lf 17062862802968) (lf 30917873314) (lf 30917873314)) (node (lf 30791801541) (lf 28507678796) (lf 30791801541) (lf 30791801541)) (node (lf 64869095) (lf 6626363338413070) (lf 64869095) (lf 64869095))) (node (node (lf 19667467) (lf 213321) (lf 19667467) (lf 19667467)) (node (lf 5514450355327091730) (lf 14182002491420) (lf 5514450355327091730) (lf 5514450355327091730)) (node (lf 31864494789) (lf 17620544847892) (lf 31864494789) (lf 31864494789)) (node (lf 66969323) (lf 8389843368857620) (lf 66969323) (lf 66969323))) (node (node (lf 28089588361) (lf 219517) (lf 28089588361) (lf 28089588361)) (node (lf 13081309170838) (lf 47212584) (lf 13081309170838) (lf 13081309170838)) (node (lf 7755433910044820) (lf 16792815707708) (lf 7755433910044820) (lf 7755433910044820)) (node (lf 33353271) (lf 16789862903846) (lf 33353271) (lf 33353271))) (node (node (lf 15481371) (lf 66668158) (lf 15481371) (lf 15481371)) (node (lf 33873296044) (lf 14182002491438) (lf 33873296044) (lf 33873296044)) (node (lf 24422941) (lf 17610473238536) (lf 24422941) (lf 24422941)) (node (lf 9024618898766012) (lf 16380497262648) (lf 9024618898766012) (lf 9024618898766012)))) (node (node (node (lf 37032581) (lf 204071) (lf 37032581) (lf 37032581)) (node (lf 10421728490834952) (lf 17337741767704) (lf 10421728490834952) (lf 10421728490834952)) (node (lf 102985) (lf 15343537888264) (lf 102985) (lf 102985)) (node (lf 65393383) (lf 9020275047824398) (lf 65393383) (lf 65393383))) (node (node (lf 9434636550935556) (lf 214357) (lf 9434636550935556) (lf 9434636550935556)) (node (lf 8201201173) (lf 13215362732062) (lf 8201201173) (lf 8201201173)) (node (lf 6020685853485732878) (lf 14525086070822) (lf 6020685853485732878) (lf 6020685853485732878)) (node (lf 121553) (lf 6907841270010916) (lf 121553) (lf 121553))) (node (node (lf 11416121877) (lf 42803216) (lf 11416121877) (lf 11416121877)) (node (lf 8739121705) (lf 17069305270312) (lf 8739121705) (lf 8739121705)) (node (lf 111303) (lf 16246171031632) (lf 111303) (lf 111303)) (node (lf 16271061561) (lf 12254898578474) (lf 16271061561) (lf 16271061561))) (node (node (lf 15281266963606) (lf 21244165136) (lf 15281266963606) (lf 15281266963606)) (node (lf 17062196791) (lf 7472305203609652) (lf 17062196791) (lf 17062196791)) (node (lf 51779) (lf 9021511193108488) (lf 51779) (lf 51779)) (node (lf 9024756340350174) (lf 8386962519522364) (lf 9024756340350174) (lf 9024756340350174)))) (node (node (node (lf 39654023) (lf 211253) (lf 39654023) (lf 39654023)) (node (lf 45438605) (lf 17063668104220) (lf 45438605) (lf 45438605)) (node (lf 31325522569) (lf 14519710525452) (lf 31325522569) (lf 31325522569)) (node (lf 65918635) (lf 9018626585676820) (lf 65918635) (lf 65918635))) (node (node (lf 6316368399) (lf 201065) (lf 6316368399) (lf 6316368399)) (node (lf 5552520258781471764) (lf 24200636446) (lf 5552520258781471764) (lf 5552520258781471764)) (node (lf 10892384785) (lf 15349989276714) (lf 10892384785) (lf 10892384785)) (node (lf 16808995413) (lf 15964957601828) (lf 16808995413) (lf 16808995413))) (node (node (lf 7471476828873860) (lf 42810398) (lf 7471476828873860) (lf 7471476828873860)) (node (lf 8471737899) (lf 13218343845940) (lf 8471737899) (lf 8471737899)) (node (lf 23374361) (lf 6624850704607240) (lf 23374361) (lf 23374361)) (node (lf 17144231350488) (lf 9020691122784298) (lf 17144231350488) (lf 17144231350488))) (node (node (lf 20003) (lf 12526287350800) (lf 20003) (lf 20003)) (node (lf 17480567057566) (lf 8738942876680246) (lf 17480567057566) (lf 17480567057566)) (node (lf 124611) (lf 12938067865612) (lf 124611) (lf 124611)) (node (lf 67501761) (lf 8390123615475772) (lf 67501761) (lf 67501761))))) (node (node (node (node (lf 9739) (lf 203021) (lf 9739) (lf 9739)) (node (lf 8034429470852228) (lf 13214557419544) (lf 8034429470852228) (lf 8034429470852228)) (node (lf 104131) (lf 8951012525644864) (lf 104131) (lf 104131)) (node (lf 62245541) (lf 5850795318192142) (lf 62245541) (lf 62245541))) (node (node (lf 20573393541) (lf 209815) (lf 20573393541) (lf 20573393541)) (node (lf 10629947297647630) (lf 13218315528220) (lf 10629947297647630) (lf 10629947297647630)) (node (lf 14651005515) (lf 15352397864974) (lf 14651005515) (lf 14651005515)) (node (lf 34019330765) (lf 7331288541329428) (lf 34019330765) (lf 34019330765))) (node (node (lf 10876100105) (lf 211321) (lf 10876100105) (lf 10876100105)) (node (lf 8470687271) (lf 34132786206) (lf 8470687271) (lf 8470687271)) (node (lf 109141) (lf 28369779768) (lf 109141) (lf 109141)) (node (lf 34021427925) (lf 8390120394250276) (lf 34021427925) (lf 34021427925))) (node (node (lf 14955017) (lf 50415168) (lf 14955017) (lf 14955017)) (node (lf 16793233949) (lf 13218315528238) (lf 16793233949) (lf 16793233949)) (node (lf 128735) (lf 6626362533106696) (lf 128735) (lf 128735)) (node (lf 6849983639570135100) (lf 9020142440708146) (lf 6849983639570135100) (lf 6849983639570135100)))) (node (node (node (lf 6836920372497540) (lf 217375) (lf 6836920372497540) (lf 6836920372497540)) (node (lf 7661178405) (lf 45166616) (lf 7661178405) (lf 7661178405)) (node (lf 8036082504795268) (lf 28508203086) (lf 8036082504795268) (lf 8036082504795268)) (node (lf 62770887) (lf 12938336301070) (lf 62770887) (lf 62770887))) (node (node (lf 44898955) (lf 206155) (lf 44898955) (lf 44898955)) (node (lf 32662973107) (lf 14045636759580) (lf 32662973107) (lf 32662973107)) (node (lf 31863442061) (lf 29973573668) (lf 31863442061) (lf 31863442061)) (node (lf 66969295) (lf 5992772710976548) (lf 66969295) (lf 66969295))) (node (node (lf 75283) (lf 213375) (lf 75283) (lf 75283)) (node (lf 16930540702870) (lf 47737896) (lf 16930540702870) (lf 16930540702870)) (node (lf 61017) (lf 17620555333692) (lf 61017) (lf 61017)) (node (lf 65400503) (lf 7331290957248550) (lf 65400503) (lf 65400503))) (node (node (lf 21247108234) (lf 20438855696) (lf 21247108234) (lf 21247108234)) (node (lf 8740697655) (lf 17480549957678) (lf 8740697655) (lf 8740697655)) (node (lf 58043085) (lf 8175711867140104) (lf 58043085) (lf 58043085)) (node (lf 17347436095) (lf 17617720998968) (lf 17347436095) (lf 17347436095)))) (node (node (node (lf 39131781) (lf 216361) (lf 39131781) (lf 39131781)) (node (lf 10488934797427722) (lf 27420301336) (lf 10488934797427722) (lf 10488934797427722)) (node (lf 14114132489) (lf 29966233608) (lf 14114132489) (lf 14114132489)) (node (lf 65393353) (lf 9023436143777806) (lf 65393353) (lf 65393353))) (node (node (lf 27552717451) (lf 210263) (lf 27552717451) (lf 27552717451)) (node (lf 15717393941) (lf 23126897694) (lf 15717393941) (lf 15717393941)) (node (lf 28105870991) (lf 15350793537574) (lf 28105870991) (lf 28105870991)) (node (lf 131793) (lf 8385584908751908) (lf 131793) (lf 131793))) (node (node (lf 4973805503337735172) (lf 21917359128) (lf 4973805503337735172) (lf 4973805503337735172)) (node (lf 16255314473) (lf 65073192) (lf 16255314473) (lf 16255314473)) (node (lf 126675) (lf 17623916806252) (lf 126675) (lf 126675)) (node (lf 6777925770117427256) (lf 12942094397482) (lf 6777925770117427256) (lf 6777925770117427256))) (node (node (lf 8141337) (lf 14175560028176) (lf 8141337) (lf 8141337)) (node (lf 8470158879) (lf 8880504731375668) (lf 8470158879) (lf 8470158879)) (node (lf 6381115388755739682) (lf 9023985094289416) (lf 6381115388755739682) (lf 6381115388755739682)) (node (lf 8989227831901374) (lf 8176268602279996) (lf 8989227831901374) (lf 8989227831901374)))) (node (node (node (lf 43851399) (lf 210231) (lf 43851399) (lf 43851399)) (node (lf 62216869) (lf 26862440476) (lf 62216869) (lf 62216869)) (node (lf 7614145052117128) (lf 28356669452) (lf 7614145052117128) (lf 7614145052117128)) (node (lf 16805844557) (lf 8315214016566292) (lf 16805844557) (lf 16805844557))) (node (node (lf 4866635141830415366) (lf 199021) (lf 4866635141830415366) (lf 4866635141830415366)) (node (lf 24340417173) (lf 8949358694788126) (lf 24340417173) (lf 24340417173)) (node (lf 28105874121) (lf 15972893773866) (lf 28105874121) (lf 28105874121)) (node (lf 16807930421) (lf 6909078220601380) (lf 16807930421) (lf 16807930421))) (node (node (lf 14430743) (lf 27425588812) (lf 14430743) (lf 14430743)) (node (lf 8471209515) (lf 47798326) (lf 8471209515) (lf 8471209515)) (node (lf 65385173) (lf 5992631513925640) (lf 65385173) (lf 65385173)) (node (lf 33356411) (lf 8319477576945706) (lf 33356411) (lf 33356411))) (node (node (lf 85667) (lf 7190825392963600) (lf 85667) (lf 85667)) (node (lf 17071677) (lf 33333768246) (lf 17071677) (lf 17071677)) (node (lf 28627557) (lf 16236615331852) (lf 28627557) (lf 28627557)) (node (lf 67498689) (lf 9023992073611324) (lf 67498689) (lf 67498689))))) (node (node (node (node (lf 75397) (lf 206095) (lf 75397) (lf 75397)) (node (lf 13838868007) (lf 21246262296) (lf 13838868007) (lf 13838868007)) (node (lf 11428727301) (lf 33336389696) (lf 11428727301) (lf 11428727301)) (node (lf 8601235784829092) (lf 6625951021549582) (lf 8601235784829092) (lf 8601235784829092))) (node (node (lf 7047339141565572) (lf 220481) (lf 7047339141565572) (lf 7047339141565572)) (node (lf 88721) (lf 24442858524) (lf 88721) (lf 88721)) (node (lf 10891856397) (lf 16797520160782) (lf 10891856397) (lf 10891856397)) (node (lf 122479) (lf 9020138414176276) (lf 122479) (lf 122479))) (node (node (lf 21242381) (lf 217465) (lf 21242381) (lf 21242381)) (node (lf 5588619561984085014) (lf 27425544232) (lf 5588619561984085014) (lf 5588619561984085014)) (node (lf 6128138514200037396) (lf 31730751544) (lf 6128138514200037396) (lf 6128138514200037396)) (node (lf 8883537143515316) (lf 6626366559638566) (lf 8883537143515316) (lf 8883537143515316))) (node (node (lf 20574709896) (lf 53577292) (lf 20574709896) (lf 20574709896)) (node (lf 11126791401138204) (lf 47737902) (lf 11126791401138204) (lf 11126791401138204)) (node (lf 108187) (lf 6626912288924680) (lf 108187) (lf 108187)) (node (lf 34023008957) (lf 8600953629495346) (lf 34023008957) (lf 34023008957)))) (node (node (node (lf 9703941) (lf 199973) (lf 9703941) (lf 9703941)) (node (lf 14107824679) (lf 24199063576) (lf 14107824679) (lf 14107824679)) (node (lf 20746823) (lf 33341632596) (lf 20746823) (lf 20746823)) (node (lf 8671741968485542) (lf 6697969033705486) (lf 8671741968485542) (lf 8671741968485542))) (node (node (lf 53288587) (lf 213327) (lf 53288587) (lf 53288587)) (node (lf 16654319568018) (lf 17344721098780) (lf 16654319568018) (lf 16654319568018)) (node (lf 8318658068976780) (lf 15972892200996) (lf 8318658068976780) (lf 8318658068976780)) (node (lf 67493609) (lf 6907566392101924) (lf 67493609) (lf 67493609))) (node (node (lf 39660179) (lf 221567) (lf 39660179) (lf 39660179)) (node (lf 7664855577) (lf 13769684058152) (lf 7664855577) (lf 7664855577)) (node (lf 42519) (lf 16247776925758) (lf 42519) (lf 42519)) (node (lf 66973367) (lf 8597928361883686) (lf 66973367) (lf 66973367))) (node (node (lf 8194894349) (lf 13213483677712) (lf 8194894349) (lf 8194894349)) (node (lf 8740695599) (lf 66649134) (lf 8740695599) (lf 8740695599)) (node (lf 65119) (lf 9020136803563528) (lf 65119) (lf 65119)) (node (lf 6885977045520137278) (lf 16795500060728) (lf 6885977045520137278) (lf 6885977045520137278)))) (node (node (node (lf 51718789) (lf 207147) (lf 51718789) (lf 51718789)) (node (lf 31586604683) (lf 33862776856) (lf 31586604683) (lf 31586604683)) (node (lf 31325523653) (lf 14527762571272) (lf 31325523653) (lf 31325523653)) (node (lf 28628523) (lf 6696320571557908) (lf 28628523) (lf 28628523))) (node (node (lf 27560057477) (lf 212315) (lf 27560057477) (lf 27560057477)) (node (lf 7664323093) (lf 17477874023454) (lf 7664323093) (lf 7664323093)) (node (lf 32132402831) (lf 16247770634278) (lf 32132402831) (lf 32132402831)) (node (lf 64875251) (lf 6626916047021092) (lf 64875251) (lf 64875251))) (node (node (lf 24333593235) (lf 51195928) (lf 24333593235) (lf 24333593235)) (node (lf 16257413657) (lf 17488066179112) (lf 16257413657) (lf 16257413657)) (node (lf 114327) (lf 7327988395808776) (lf 114327) (lf 114327)) (node (lf 34559356661) (lf 6697972791801898) (lf 34559356661) (lf 34559356661))) (node (node (lf 17055257) (lf 17474107494416) (lf 17055257) (lf 17055257)) (node (lf 5730834862954798110) (lf 34138553396) (lf 5730834862954798110) (lf 5730834862954798110)) (node (lf 117443) (lf 9017388561344524) (lf 117443) (lf 117443)) (node (lf 17347441217) (lf 8177093236006972) (lf 17347441217) (lf 17347441217)))) (node (node (node (lf 70153) (lf 219447) (lf 70153) (lf 70153)) (node (lf 31855037069) (lf 33855393820) (lf 31855037069) (lf 31855037069)) (node (lf 8177645701662856) (lf 15349981412364) (lf 8177645701662856) (lf 8177645701662856)) (node (lf 12815647313021004) (lf 6626913899537428) (lf 12815647313021004) (lf 12815647313021004))) (node (node (lf 27824823947) (lf 209261) (lf 27824823947) (lf 27824823947)) (node (lf 32932981413) (lf 41448478) (lf 32932981413) (lf 32932981413)) (node (lf 54894225) (lf 16795916888106) (lf 54894225) (lf 54894225)) (node (lf 6705727369733253172) (lf 8386821859342372) (lf 6705727369733253172) (lf 6705727369733253172))) (node (node (lf 40185491) (lf 100012) (lf 40185491) (lf 40185491)) (node (lf 5660817894048289818) (lf 50419776) (lf 5660817894048289818) (lf 5660817894048289818)) (node (lf 65385113) (lf 6696318960945160) (lf 65385113) (lf 65385113)) (node (lf 32302651) (lf 12943168139314) (lf 32302651) (lf 32302651))) (node (node (lf 10277415441155076) (lf 8879675265810448) (lf 10277415441155076) (lf 10277415441155076)) (node (lf 33849917) (lf 50364474) (lf 33849917) (lf 33849917)) (node (lf 30726757) (lf 7331287467587596) (lf 30726757) (lf 30726757)) (node (lf 201607) (lf 9023580830489668) (lf 201607) (lf 201607))))) (node (node (node (node (lf 75399) (lf 202005) (lf 75399) (lf 75399)) (node (lf 5299825683971458054) (lf 13214557425688) (lf 5299825683971458054) (lf 5299825683971458054)) (node (lf 30789702341) (lf 27432884296) (lf 30789702341) (lf 30789702341)) (node (lf 29150759) (lf 6626088460504078) (lf 29150759) (lf 29150759))) (node (node (lf 13764334260868) (lf 202053) (lf 13764334260868) (lf 13764334260868)) (node (lf 7933291059) (lf 25786610716) (lf 7933291059) (lf 7933291059)) (node (lf 5984586550283113540) (lf 15349983509524) (lf 5984586550283113540) (lf 5984586550283113540)) (node (lf 12886153764588590) (lf 8317825356701716) (lf 12886153764588590) (lf 12886153764588590))) (node (node (lf 38084233) (lf 211325) (lf 38084233) (lf 38084233)) (node (lf 33201942195) (lf 26862443560) (lf 33201942195) (lf 33201942195)) (node (lf 32940337813) (lf 15349993995324) (lf 32940337813) (lf 32940337813)) (node (lf 8883537139837108) (lf 12941557526566) (lf 8883537139837108) (lf 8883537139837108))) (node (node (lf 29031214216) (lf 65095288) (lf 29031214216) (lf 29031214216)) (node (lf 34006723245) (lf 29742) (lf 34006723245) (lf 34006723245)) (node (lf 8811378329097370) (lf 13074970472456) (lf 8811378329097370) (lf 8811378329097370)) (node (lf 34021423805) (lf 13494268229688) (lf 34021423805) (lf 34021423805)))) (node (node (node (lf 18094597) (lf 208165) (lf 18094597) (lf 18094597)) (node (lf 14103628297) (lf 24467500056) (lf 14103628297) (lf 14103628297)) (node (lf 60661447) (lf 34156379256) (lf 60661447) (lf 60661447)) (node (lf 12674634408839208) (lf 8316450161850382) (lf 12674634408839208) (lf 12674634408839208))) (node (node (lf 72205) (lf 201041) (lf 72205) (lf 72205)) (node (lf 7664330277) (lf 65073180) (lf 7664330277) (lf 7664330277)) (node (lf 14919441935) (lf 14522670142502) (lf 14919441935) (lf 14919441935)) (node (lf 122577) (lf 9018628733160484) (lf 122577) (lf 122577))) (node (node (lf 47003283) (lf 13420736819216) (lf 47003283) (lf 47003283)) (node (lf 16257413687) (lf 17068231524392) (lf 16257413687) (lf 16257413687)) (node (lf 60951) (lf 14527778299972) (lf 60951) (lf 60951)) (node (lf 16271600185) (lf 8317827772620838) (lf 16271600185) (lf 16271600185))) (node (node (lf 5155429569463331854) (lf 37763088) (lf 5155429569463331854) (lf 5155429569463331854)) (node (lf 17062723119) (lf 8738255413472308) (lf 17062723119) (lf 17062723119)) (node (lf 114335) (lf 8177086256685064) (lf 114335) (lf 114335)) (node (lf 34560925375) (lf 16799258171448) (lf 34560925375) (lf 34560925375)))) (node (node (node (lf 3936775) (lf 216367) (lf 3936775) (lf 3936775)) (node (lf 16103487915146) (lf 21221620764) (lf 16103487915146) (lf 16103487915146)) (node (lf 29180138181) (lf 16247762769928) (lf 29180138181) (lf 29180138181)) (node (lf 62248619) (lf 5992770563492884) (lf 62248619) (lf 62248619))) (node (node (lf 14041896524426) (lf 220075) (lf 14041896524426) (lf 14041896524426)) (node (lf 15719492133) (lf 41442334) (lf 15719492133) (lf 15719492133)) (node (lf 8389164252630158) (lf 28364533802) (lf 8389164252630158) (lf 8389164252630158)) (node (lf 64874163) (lf 9019453366887460) (lf 64874163) (lf 64874163))) (node (node (lf 28635902613) (lf 83484) (lf 28635902613) (lf 28635902613)) (node (lf 5624718865320142872) (lf 27693980718) (lf 5624718865320142872) (lf 5624718865320142872)) (node (lf 8670640303869078) (lf 8172550771186696) (lf 8670640303869078) (lf 8670640303869078)) (node (lf 33484559065) (lf 8316453919946794) (lf 33484559065) (lf 33484559065))) (node (node (lf 17054225) (lf 13213483686928) (lf 17054225) (lf 17054225)) (node (lf 34275683999) (lf 17066889344054) (lf 34275683999) (lf 34275683999)) (node (lf 118435) (lf 9018625511934988) (lf 118435) (lf 118435)) (node (lf 67501821) (lf 9021518172430396) (lf 67501821) (lf 67501821)))) (node (node (node (lf 9808654857) (lf 212283) (lf 9808654857) (lf 9808654857)) (node (lf 14910510631) (lf 28499290140) (lf 14910510631) (lf 14910510631)) (node (lf 5948486421909898250) (lf 15346492262414) (lf 5948486421909898250) (lf 5948486421909898250)) (node (lf 62248621) (lf 9019451219403796) (lf 62248621) (lf 62248621))) (node (node (lf 14177456430730) (lf 205711) (lf 14177456430730) (lf 14177456430730)) (node (lf 16792832795812) (lf 8950045889560606) (lf 16792832795812) (lf 16792832795812)) (node (lf 54891153) (lf 14525357653042) (lf 54891153) (lf 54891153)) (node (lf 34021435093) (lf 8387371615160356) (lf 34021435093) (lf 34021435093))) (node (node (lf 41758355) (lf 47269428) (lf 41758355) (lf 41758355)) (node (lf 8740173341) (lf 54089806) (lf 8740173341) (lf 8740173341)) (node (lf 63003) (lf 8596275067897864) (lf 63003) (lf 63003)) (node (lf 66451179) (lf 16241715605554) (lf 66451179) (lf 66451179))) (node (node (lf 10280715586651140) (lf 27686640656) (lf 10280715586651140) (lf 10280715586651140)) (node (lf 34544647869) (lf 65073210) (lf 34544647869) (lf 34544647869)) (node (lf 30722597) (lf 9020137340434444) (lf 30722597) (lf 30722597)) (node (lf 209815) (lf 9023582441102416) (lf 209815) (lf 209815)))))) (node (node (node (node (node (lf 5637) (lf 208137) (lf 5637) (lf 5637)) (node (lf 15692245060258) (lf 20411594776) (lf 15692245060258) (lf 15692245060258)) (node (lf 38467) (lf 8880506341988416) (lf 38467) (lf 38467)) (node (lf 61196965) (lf 9023160997433356) (lf 61196965) (lf 61196965))) (node (node (lf 4758337233298133508) (lf 199997) (lf 4758337233298133508) (lf 4758337233298133508)) (node (lf 14914706983) (lf 27669322780) (lf 14914706983) (lf 14914706983)) (node (lf 54367883) (lf 14525079779342) (lf 54367883) (lf 54367883)) (node (lf 66443981) (lf 15962810118164) (lf 66443981) (lf 66443981))) (node (node (lf 4464141) (lf 202101) (lf 4464141) (lf 4464141)) (node (lf 93751) (lf 8881051534403614) (lf 93751) (lf 93751)) (node (lf 108227) (lf 25254721592) (lf 108227) (lf 108227)) (node (lf 33484557013) (lf 8389845516341284) (lf 33484557013) (lf 33484557013))) (node (node (lf 78361) (lf 83514) (lf 78361) (lf 78361)) (node (lf 8740170269) (lf 66148476) (lf 8740170269) (lf 8740170269)) (node (lf 128733) (lf 8174200038640648) (lf 128733) (lf 128733)) (node (lf 17346914877) (lf 8316454993688626) (lf 17346914877) (lf 17346914877)))) (node (node (node (lf 99979) (lf 218397) (lf 99979) (lf 99979)) (node (lf 30913938566) (lf 12392631134232) (lf 30913938566) (lf 30913938566)) (node (lf 28642216581) (lf 33339535436) (lf 28642216581) (lf 28642216581)) (node (lf 61198023) (lf 12251140482062) (lf 61198023) (lf 61198023))) (node (node (lf 11279883) (lf 214345) (lf 11279883) (lf 11279883)) (node (lf 5516420955310679586) (lf 50364444) (lf 5516420955310679586) (lf 5516420955310679586)) (node (lf 28105345677) (lf 15346766466084) (lf 28105345677) (lf 28105345677)) (node (lf 62772943) (lf 8390118246766612) (lf 62772943) (lf 62772943))) (node (node (lf 54862477) (lf 221565) (lf 54862477) (lf 54862477)) (node (lf 16930540709030) (lf 17066620905512) (lf 16930540709030) (lf 16930540709030)) (node (lf 8600134121530516) (lf 16795921606716) (lf 8600134121530516) (lf 8600134121530516)) (node (lf 65400563) (lf 17614499770406) (lf 65400563) (lf 65400563))) (node (node (lf 15482395) (lf 66684542) (lf 15482395) (lf 15482395)) (node (lf 33872505004) (lf 50364462) (lf 33872505004) (lf 33872505004)) (node (lf 32815693) (lf 6697968228399112) (lf 32815693) (lf 32815693)) (node (lf 8918858818762940) (lf 16792815695928) (lf 8918858818762940) (lf 8918858818762940)))) (node (node (node (lf 39129733) (lf 207143) (lf 39129733) (lf 39129733)) (node (lf 87595) (lf 25809682456) (lf 87595) (lf 87595)) (node (lf 14114132549) (lf 15346490689544) (lf 14114132549) (lf 14114132549)) (node (lf 61198025) (lf 9021511998414862) (lf 61198025) (lf 61198025))) (node (node (lf 9434638162336266) (lf 217429) (lf 9434638162336266) (lf 9434638162336266)) (node (lf 15719492147) (lf 41439262) (lf 15719492147) (lf 15719492147)) (node (lf 6020685853485730830) (lf 15349719791654) (lf 6020685853485730830) (lf 6020685853485730830)) (node (lf 67490513) (lf 7330053738222628) (lf 67490513) (lf 67490513))) (node (node (lf 7121152517) (lf 37783056) (lf 7121152517) (lf 7121152517)) (node (lf 8739121689) (lf 53516328) (lf 8739121689) (lf 8739121689)) (node (lf 126681) (lf 17620560576592) (lf 126681) (lf 126681)) (node (lf 17345860153) (lf 6626916852327466) (lf 17345860153) (lf 17345860153))) (node (node (lf 15281266963598) (lf 19339431952) (lf 15281266963598) (lf 15281266963598)) (node (lf 8471207455) (lf 25817022516) (lf 8471207455) (lf 8471207455)) (node (lf 54887) (lf 9023160460562440) (lf 54887) (lf 54887)) (node (lf 9024756340341950) (lf 8598068753628220) (lf 9024756340341950) (lf 9024756340341950)))) (node (node (node (lf 43848327) (lf 212277) (lf 43848327) (lf 43848327)) (node (lf 62216875) (lf 24441802780) (lf 62216875) (lf 62216875)) (node (lf 29180138121) (lf 14522126453772) (lf 29180138121) (lf 29180138121)) (node (lf 61707947) (lf 6907839122527252) (lf 61707947) (lf 61707947))) (node (node (lf 10611335695) (lf 202089) (lf 10611335695) (lf 10611335695)) (node (lf 25414690469) (lf 12528166399006) (lf 25414690469) (lf 25414690469)) (node (lf 10892382737) (lf 14526160865322) (lf 10892382737) (lf 10892382737)) (node (lf 16808995381) (lf 16239836557348) (lf 16808995381) (lf 16808995381))) (node (node (lf 14592727393412) (lf 51199006) (lf 14592727393412) (lf 14592727393412)) (node (lf 8202774059) (lf 14042977572916) (lf 8202774059) (lf 8202774059)) (node (lf 31765065) (lf 7328538151626760) (lf 31765065) (lf 31765065)) (node (lf 17625670865112) (lf 8317828309491754) (lf 17625670865112) (lf 17625670865112))) (node (node (lf 22051) (lf 24465402896) (lf 22051) (lf 22051)) (node (lf 34141465758) (lf 8879680366084150) (lf 34141465758) (lf 34141465758)) (node (lf 124579) (lf 13487825776652) (lf 124579) (lf 124579)) (node (lf 67500793) (lf 8601229849581628) (lf 67500793) (lf 67500793))))) (node (node (node (node (lf 4650039322884967428) (lf 204045) (lf 4650039322884967428) (lf 4650039322884967428)) (node (lf 85543) (lf 13764315330584) (lf 85543) (lf 85543)) (node (lf 100933) (lf 28504533056) (lf 100933) (lf 100933)) (node (lf 64342725) (lf 10189556164622) (lf 64342725) (lf 64342725))) (node (node (lf 27017941637) (lf 211265) (lf 27017941637) (lf 27017941637)) (node (lf 10633247847107598) (lf 47212572) (lf 10633247847107598) (lf 10633247847107598)) (node (lf 10354461197) (lf 15972886433806) (lf 10354461197) (lf 10354461197)) (node (lf 34019330733) (lf 8175713477752852) (lf 34019330733) (lf 34019330733))) (node (node (lf 21242383) (lf 213369) (lf 21242383) (lf 21242383)) (node (lf 5586648824694721558) (lf 8883525435584542) (lf 5586648824694721558) (lf 5586648824694721558)) (node (lf 15726848581) (lf 29980392504) (lf 15726848581) (lf 15726848581)) (node (lf 34021427893) (lf 8601226628356132) (lf 34021427893) (lf 34021427893))) (node (node (lf 5047131659050690568) (lf 50366016) (lf 5047131659050690568) (lf 5047131659050690568)) (node (lf 11122667829094428) (lf 47212590) (lf 11122667829094428) (lf 11122667829094428)) (node (lf 114331) (lf 7330049980126216) (lf 114331) (lf 114331)) (node (lf 6849983639568037948) (lf 7331430006815794) (lf 6849983639568037948) (lf 6849983639568037948)))) (node (node (node (lf 68101) (lf 218399) (lf 68101) (lf 68101)) (node (lf 5513169417) (lf 13214557428760) (lf 5513169417) (lf 5513169417)) (node (lf 8036632260609156) (lf 33340059726) (lf 8036632260609156) (lf 8036632260609156)) (node (lf 62770855) (lf 15962004811790) (lf 62770855) (lf 62770855))) (node (node (lf 53287563) (lf 211277) (lf 53287563) (lf 53287563)) (node (lf 12531150963858) (lf 52465692) (lf 12531150963858) (lf 12531150963858)) (node (lf 8318658068976836) (lf 15349719267364) (lf 8318658068976836) (lf 8318658068976836)) (node (lf 17486886587598) (lf 11429459545124) (lf 17486886587598) (lf 17486886587598))) (node (node (lf 13380115) (lf 215423) (lf 13380115) (lf 13380115)) (node (lf 8668436843023510) (lf 17066889341992) (lf 8668436843023510) (lf 8668436843023510)) (node (lf 45591) (lf 17622165946428) (lf 45591) (lf 45591)) (node (lf 66973427) (lf 8175715893671974) (lf 66973427) (lf 66973427))) (node (node (lf 7612941) (lf 8736188997316624) (lf 7612941) (lf 7612941)) (node (lf 8740697647) (lf 55617582) (lf 8740697647) (lf 8740697647)) (node (lf 66435797) (lf 8316449356544008) (lf 66435797) (lf 66435797)) (node (lf 6886012574028577854) (lf 16244131530808) (lf 6886012574028577854) (lf 6886012574028577854)))) (node (node (node (lf 43326085) (lf 197931) (lf 43326085) (lf 43326085)) (node (lf 10492234943714850) (lf 27688737816) (lf 10492234943714850) (lf 10492234943714850)) (node (lf 5912387943877872708) (lf 14525078206472) (lf 5912387943877872708) (lf 5912387943877872708)) (node (lf 17073763371208) (lf 6274108103346196) (lf 17073763371208) (lf 17073763371208))) (node (node (lf 27560057483) (lf 214359) (lf 27560057483) (lf 27560057483)) (node (lf 8202250789) (lf 45169694) (lf 8202250789) (lf 8202250789)) (node (lf 32132931215) (lf 15352404156454) (lf 32132931215) (lf 32132931215)) (node (lf 17624191848656) (lf 8596691142857764) (lf 17624191848656) (lf 17624191848656))) (node (node (lf 4974933052512019460) (lf 12528862129176) (lf 4974933052512019460) (lf 4974933052512019460)) (node (lf 16255314457) (lf 66123816) (lf 16255314457) (lf 16255314457)) (node (lf 108183) (lf 17624188387438) (lf 108183) (lf 108183)) (node (lf 6777679273082794040) (lf 15965762908202) (lf 6777679273082794040) (lf 6777679273082794040))) (node (node (lf 8141329) (lf 14587878461456) (lf 8141329) (lf 8141329)) (node (lf 17062194735) (lf 28501387316) (lf 17062194735) (lf 17062194735)) (node (lf 118501) (lf 6624438924614668) (lf 118501) (lf 118501)) (node (lf 131713) (lf 8317006091683900) (lf 131713) (lf 131713)))) (node (node (node (lf 52240007) (lf 213303) (lf 52240007) (lf 52240007)) (node (lf 49633933) (lf 27400359964) (lf 49633933) (lf 49633933)) (node (lf 8177095005538440) (lf 29967282188) (lf 8177095005538440) (lf 8177095005538440)) (node (lf 25030561158244) (lf 8385582761268244) (lf 25030561158244) (lf 25030561158244))) (node (node (lf 21378702987) (lf 200045) (lf 21378702987) (lf 21378702987)) (node (lf 32930883237) (lf 13215362741278) (lf 32930883237) (lf 32930883237)) (node (lf 54894285) (lf 16246161070122) (lf 54894285) (lf 54894285)) (node (lf 6705727369736931380) (lf 7331290688813092) (lf 6705727369736931380) (lf 6705727369736931380))) (node (node (lf 14429715) (lf 88099) (lf 14429715) (lf 14429715)) (node (lf 5658706694147429402) (lf 88122) (lf 5658706694147429402) (lf 5658706694147429402)) (node (lf 56994457) (lf 6274106492733448) (lf 56994457) (lf 56994457)) (node (lf 32831035) (lf 8390121199556650) (lf 32831035) (lf 32831035))) (node (node (lf 87715) (lf 7261194137665552) (lf 87715) (lf 87715)) (node (lf 17071673) (lf 33870641206) (lf 17071673) (lf 17071673)) (node (lf 30724709) (lf 16786373242892) (lf 30724709) (lf 30724709)) (node (lf 17695063011520) (lf 9021519246172228) (lf 17695063011520) (lf 17695063011520))))) (node (node (node (node (lf 83589) (lf 208143) (lf 83589) (lf 83589)) (node (lf 5298136284355380230) (lf 20413173784) (lf 5298136284355380230) (lf 5298136284355380230)) (node (lf 5840188786643076100) (lf 33873262656) (lf 5840188786643076100) (lf 5840188786643076100)) (node (lf 118375) (lf 8385169639098382) (lf 118375) (lf 118375))) (node (node (lf 13763258682500) (lf 222127) (lf 13763258682500) (lf 13763258682500)) (node (lf 98961) (lf 13218583964700) (lf 98961) (lf 98961)) (node (lf 14651005453) (lf 17622153887758) (lf 14651005453) (lf 14651005453)) (node (lf 17074804271) (lf 8598063384919060) (lf 17074804271) (lf 17074804271))) (node (node (lf 21242377) (lf 221561) (lf 21242377) (lf 21242377)) (node (lf 5588619561848556566) (lf 88104) (lf 5588619561848556566) (lf 5588619561848556566)) (node (lf 6128983214411523092) (lf 31733897272) (lf 6128983214411523092) (lf 6128983214411523092)) (node (lf 8883537143507124) (lf 12254361707558) (lf 8883537143507124) (lf 8883537143507124))) (node (node (lf 14863981684872) (lf 54101582) (lf 14863981684872) (lf 14863981684872)) (node (lf 25953659565) (lf 17066889341998) (lf 25953659565) (lf 25953659565)) (node (lf 128715) (lf 7330599735944200) (lf 128715) (lf 128715)) (node (lf 34560404157) (lf 9023166097707058) (lf 34560404157) (lf 34560404157)))) (node (node (node (lf 18092549) (lf 202021) (lf 18092549) (lf 18092549)) (node (lf 14103629321) (lf 8738114216421400) (lf 14103629321) (lf 14103629321)) (node (lf 54366919) (lf 33878505556) (lf 54366919) (lf 54366919)) (node (lf 119401) (lf 6909075267811342) (lf 119401) (lf 119401))) (node (node (lf 44906123) (lf 215375) (lf 44906123) (lf 44906123)) (node (lf 16654588003474) (lf 54041628) (lf 16654588003474) (lf 16654588003474)) (node (lf 8318657665534092) (lf 16247770109988) (lf 8318657665534092) (lf 8318657665534092)) (node (lf 122601) (lf 7329778860313636) (lf 122601) (lf 122601))) (node (node (lf 40708755) (lf 199041) (lf 40708755) (lf 40708755)) (node (lf 16255315509) (lf 14044563013672) (lf 16255315509) (lf 16255315509)) (node (lf 48663) (lf 16385215880254) (lf 48663) (lf 48663)) (node (lf 64868023) (lf 9020140830095398) (lf 64868023) (lf 64868023))) (node (node (lf 5119330265992800268) (lf 13763241588752) (lf 5119330265992800268) (lf 5119330265992800268)) (node (lf 8740695583) (lf 12531119189044) (lf 8740695583) (lf 8740695583)) (node (lf 48671) (lf 7331424369671176) (lf 48671) (lf 48671)) (node (lf 34560931575) (lf 17620136927288) (lf 34560931575) (lf 34560931575)))) (node (node (node (lf 51726981) (lf 208171) (lf 51726981) (lf 51726981)) (node (lf 23130358922) (lf 34131213336) (lf 23130358922) (lf 23130358922)) (node (lf 27030030985) (lf 15352396292104) (lf 27030030985) (lf 27030030985)) (node (lf 29152811) (lf 7329639273875476) (lf 29152811) (lf 29152811))) (node (node (lf 11839114384516) (lf 215387) (lf 11839114384516) (lf 11839114384516)) (node (lf 15718443557) (lf 12528165346334) (lf 15718443557) (lf 15718443557)) (node (lf 8389164252632262) (lf 16385209588774) (lf 8389164252632262) (lf 8389164252632262)) (node (lf 65923827) (lf 6697284791723044) (lf 65923827) (lf 65923827))) (node (node (lf 28628560531) (lf 24445217820) (lf 28628560531) (lf 28628560531)) (node (lf 16255308313) (lf 24204306478) (lf 16255308313) (lf 16255308313)) (node (lf 126663) (lf 9016838268655624) (lf 126663) (lf 126663)) (node (lf 33485089513) (lf 6909079025907754) (lf 33485089513) (lf 33485089513))) (node (node (lf 17055249) (lf 23123221520) (lf 17055249) (lf 17055249)) (node (lf 25954184863) (lf 13218583966774) (lf 25954184863) (lf 25954184863)) (node (lf 120551) (lf 6625950753114124) (lf 120551) (lf 120551)) (node (lf 17346916929) (lf 8317830725410876) (lf 17346916929) (lf 17346916929)))) (node (node (node (lf 5509489161) (lf 201017) (lf 5509489161) (lf 5509489161)) (node (lf 8316454338906252) (lf 45112348) (lf 8316454338906252) (lf 8316454338906252)) (node (lf 104011) (lf 14526153000972) (lf 104011) (lf 104011)) (node (lf 25030561155148) (lf 6697282644239380) (lf 25030561155148) (lf 25030561155148))) (node (node (lf 27824823943) (lf 197999) (lf 27824823943) (lf 27824823943)) (node (lf 32932981397) (lf 17063668118558) (lf 32932981397) (lf 32932981397)) (node (lf 54893257) (lf 17620550615082) (lf 54893257) (lf 54893257)) (node (lf 34022484723) (lf 8597928093448228) (lf 34022484723) (lf 34022484723))) (node (node (lf 41759383) (lf 83502) (lf 41759383) (lf 41759383)) (node (lf 5660817893911712794) (lf 17068245184576) (lf 5660817893911712794) (lf 5660817893911712794)) (node (lf 63069) (lf 7329637663262728) (lf 63069) (lf 63069)) (node (lf 32298555) (lf 13080607617074) (lf 32298555) (lf 32298555))) (node (node (lf 10280715587439138) (lf 7191375148781584) (lf 10280715587439138) (lf 10280715587439138)) (node (lf 33849913) (lf 17343110479930) (lf 33849913) (lf 33849913)) (node (lf 28625477) (lf 8175712404011020) (lf 28625477) (lf 28625477)) (node (lf 201987) (lf 9023170124238928) (lf 201987) (lf 201987))))) (node (node (node (node (lf 83591) (lf 205077) (lf 83591) (lf 83591)) (node (lf 5299825684776764422) (lf 14176633770008) (lf 5299825684776764422) (lf 5299825684776764422)) (node (lf 27567426181) (lf 33338486856) (lf 27567426181) (lf 27567426181)) (node (lf 31247911) (lf 8314938333350926) (lf 31247911) (lf 31247911))) (node (node (lf 71179) (lf 206149) (lf 71179) (lf 71179)) (node (lf 15450532403) (lf 29724) (lf 15450532403) (lf 15450532403)) (node (lf 5984022775292528652) (lf 14526155098132) (lf 5984022775292528652) (lf 5984022775292528652)) (node (lf 12885122300288046) (lf 8388194101403668) (lf 12885122300288046) (lf 12885122300288046))) (node (node (lf 28089589385) (lf 212349) (lf 28089589385) (lf 28089589385)) (node (lf 24608853655) (lf 23592) (lf 24608853655) (lf 24608853655)) (node (lf 29718055573) (lf 14526165583932) (lf 29718055573) (lf 29718055573)) (node (lf 126583) (lf 13078997004326) (lf 126583) (lf 126583))) (node (node (lf 29031213192) (lf 65111672) (lf 29031213192) (lf 29031213192)) (node (lf 25819441324) (lf 33317483566) (lf 25819441324) (lf 25819441324)) (node (lf 113245) (lf 14311925772296) (lf 113245) (lf 113245)) (node (lf 9024618900871388) (lf 14318905096248) (lf 9024618900871388) (lf 9024618900871388)))) (node (node (node (lf 9710085) (lf 197927) (lf 9710085) (lf 9710085)) (node (lf 14107824649) (lf 8738251655375896) (lf 14107824649) (lf 14107824649)) (node (lf 54365831) (lf 34157427836) (lf 54365831) (lf 54365831)) (node (lf 12673603213496360) (lf 8386818906552334) (lf 12673603213496360) (lf 12673603213496360))) (node (node (lf 10342375949) (lf 206161) (lf 10342375949) (lf 10342375949)) (node (lf 7664330261) (lf 66123804) (lf 7664330261) (lf 7664330261)) (node (lf 10622897679) (lf 15347303863334) (lf 10622897679) (lf 10622897679)) (node (lf 67492585) (lf 6274522567693348) (lf 67492585) (lf 67492585))) (node (node (lf 7400970914441363) (lf 26210220048) (lf 7400970914441363) (lf 7400970914441363)) (node (lf 7664849433) (lf 17343110479912) (lf 7664849433) (lf 7664849433)) (node (lf 6165082517612825622) (lf 16246167885892) (lf 6165082517612825622) (lf 6165082517612825622)) (node (lf 17345866345) (lf 9021515219640358) (lf 17345866345) (lf 17345866345))) (node (node (lf 25677346447) (lf 17336668010512) (lf 25677346447) (lf 25677346447)) (node (lf 17062723103) (lf 13218315531316) (lf 17062723103) (lf 17062723103)) (node (lf 52837) (lf 8317823746088968) (lf 52837) (lf 52837)) (node (lf 34291445439) (lf 17623895038008) (lf 34291445439) (lf 34291445439)))) (node (node (node (lf 10228231) (lf 219439) (lf 10228231) (lf 10228231)) (node (lf 31451858058) (lf 13215362726940) (lf 31451858058) (lf 31451858058)) (node (lf 31327621829) (lf 16385201724424) (lf 31327621829) (lf 31327621829)) (node (lf 65920747) (lf 6626089265810452) (lf 65920747) (lf 65920747))) (node (node (lf 14041895736452) (lf 197987) (lf 14041895736452) (lf 14041895736452)) (node (lf 15719492117) (lf 17063668112414) (lf 15719492117) (lf 15719492117)) (node (lf 8389164117101710) (lf 29975146538) (lf 8389164117101710) (lf 8389164117101710)) (node (lf 65922739) (lf 12941289091108) (lf 65922739) (lf 65922739))) (node (node (lf 12389946041476) (lf 34332) (lf 12389946041476) (lf 12389946041476)) (node (lf 5624718383880622104) (lf 88110) (lf 5624718383880622104) (lf 5624718383880622104)) (node (lf 111193) (lf 9016975707610120) (lf 111193) (lf 111193)) (node (lf 9024343486091480) (lf 8386822664648746) (lf 9024343486091480) (lf 9024343486091480))) (node (node (lf 17052177) (lf 13763241597968) (lf 17052177) (lf 17052177)) (node (lf 25819966622) (lf 17341768299574) (lf 25819966622) (lf 25819966622)) (node (lf 124651) (lf 9018900389843980) (lf 124651) (lf 124651)) (node (lf 34560932545) (lf 8319479992864828) (lf 34560932545) (lf 34560932545)))) (node (node (node (lf 4757210232804084740) (lf 215355) (lf 4757210232804084740) (lf 4757210232804084740)) (node (lf 8468059663) (lf 88092) (lf 8468059663) (lf 8468059663)) (node (lf 54368971) (lf 15346760698894) (lf 54368971) (lf 54368971)) (node (lf 34019333837) (lf 12939141607444) (lf 34019333837) (lf 34019333837))) (node (node (lf 14177456430726) (lf 209263) (lf 14177456430726) (lf 14177456430726)) (node (lf 16792832795796) (lf 26885001246) (lf 16792832795796) (lf 16792832795796)) (node (lf 14390073069712) (lf 15349991373874) (lf 14390073069712) (lf 14390073069712)) (node (lf 34021435061) (lf 8177090014781476) (lf 34021435061) (lf 34021435061))) (node (node (lf 48049811) (lf 51210292) (lf 48049811) (lf 48049811)) (node (lf 16794286651) (lf 17070124232782) (lf 16794286651) (lf 16794286651)) (node (lf 6237280849675981850) (lf 9018487536109576) (lf 6237280849675981850) (lf 6237280849675981850)) (node (lf 66975475) (lf 16791473516594) (lf 66975475) (lf 66975475))) (node (node (lf 24338844293) (lf 28491950096) (lf 24338844293) (lf 24338844293)) (node (lf 67470015) (lf 66123834) (lf 67470015) (lf 67470015)) (node (lf 26511909) (lf 9020274779388940) (lf 26511909) (lf 26511909)) (node (lf 220075) (lf 9023994757965904) (lf 220075) (lf 220075)))))) (node (node (node (node (node (lf 5639) (lf 198925) (lf 5639) (lf 5639)) (node (lf 15691169481860) (lf 23125309464) (lf 15691169481860) (lf 15691169481860)) (node (lf 101059) (lf 27699223616) (lf 101059) (lf 101059)) (node (lf 64346853) (lf 9023435875342348) (lf 64346853) (lf 64346853))) (node (node (lf 20573393543) (lf 203069) (lf 20573393543) (lf 20573393543)) (node (lf 14910508559) (lf 23580) (lf 14910508559) (lf 14910508559)) (node (lf 61707915) (lf 15349713500174) (lf 61707915) (lf 61707915)) (node (lf 66443949) (lf 16787446984724) (lf 66443949) (lf 66443949))) (node (node (lf 10876100109) (lf 205173) (lf 10876100109) (lf 10876100109)) (node (lf 8470687283) (lf 33327476766) (lf 8470687283) (lf 8470687283)) (node (lf 124627) (lf 28369254456) (lf 124627) (lf 124627)) (node (lf 33484556981) (lf 8600951750447140) (lf 33484556981) (lf 33484556981))) (node (node (lf 14955029) (lf 99898) (lf 14955029) (lf 14955029)) (node (lf 16794286645) (lf 66672766) (lf 16794286645) (lf 16794286645)) (node (lf 113307) (lf 8314937528044552) (lf 113307) (lf 113307)) (node (lf 17346910781) (lf 8386823738390578) (lf 17346910781) (lf 17346910781)))) (node (node (node (lf 83603) (lf 220445) (lf 83603) (lf 83603)) (node (lf 15829951136902) (lf 23125324824) (lf 15829951136902) (lf 15829951136902)) (node (lf 8036632798268098) (lf 33876408396) (lf 8036632798268098) (lf 8036632798268098)) (node (lf 61197991) (lf 6626913094231054) (lf 61197991) (lf 61197991))) (node (node (lf 37558923) (lf 216393) (lf 37558923) (lf 37558923)) (node (lf 5516420680164066322) (lf 17068231524380) (lf 5516420680164066322) (lf 5516420680164066322)) (node (lf 31867640517) (lf 14522669618212) (lf 31867640517) (lf 31867640517)) (node (lf 66969319) (lf 9023574388038676) (lf 66969319) (lf 66969319))) (node (node (lf 54862473) (lf 210303) (lf 54862473) (lf 54862473)) (node (lf 16930540709014) (lf 24442858536) (lf 16930540709014) (lf 16930540709014)) (node (lf 8599858840176788) (lf 16792815713852) (lf 8599858840176788) (lf 8599858840176788)) (node (lf 66974455) (lf 6697972254930982) (lf 66974455) (lf 66974455))) (node (node (lf 41760403) (lf 10464695169040) (lf 41760403) (lf 41760403)) (node (lf 17343127578796) (lf 17068231524398) (lf 17343127578796) (lf 17343127578796)) (node (lf 24418845) (lf 6909074462504968) (lf 24418845) (lf 24418845)) (node (lf 9024618093459644) (lf 17617452562488) (lf 9024618093459644) (lf 9024618093459644)))) (node (node (node (lf 43324037) (lf 208167) (lf 43324037) (lf 43324037)) (node (lf 7931188747) (lf 8738938850148376) (lf 7931188747) (lf 7931188747)) (node (lf 10890807817) (lf 14522662278152) (lf 10890807817) (lf 10890807817)) (node (lf 65393381) (lf 9023161265868814) (lf 65393381) (lf 65393381))) (node (node (lf 9434638161548292) (lf 218453) (lf 9434638161548292) (lf 9434638161548292)) (node (lf 7126927893) (lf 17475986542622) (lf 7126927893) (lf 7126927893)) (node (lf 6020685853350202382) (lf 15349988228134) (lf 6020685853350202382) (lf 6020685853350202382)) (node (lf 131817) (lf 8174478674646052) (lf 131817) (lf 131817))) (node (node (lf 11416119813) (lf 51191824) (lf 11416119813) (lf 11416119813)) (node (lf 16257413685) (lf 17482429013032) (lf 16257413685) (lf 16257413685)) (node (lf 111255) (lf 16386432490600) (lf 111255) (lf 111255)) (node (lf 6777925770117435480) (lf 8597241703982122) (lf 6777925770117435480) (lf 6777925770117435480))) (node (node (lf 15281266961550) (lf 13213483683856) (lf 15281266961550) (lf 15281266961550)) (node (lf 17062196783) (lf 8738942608244788) (lf 17062196783) (lf 17062196783)) (node (lf 58983) (lf 8601222870259720) (lf 58983) (lf 58983)) (node (lf 9024756338244798) (lf 9020281221839932) (lf 9024756338244798) (lf 9024756338244798)))) (node (node (node (lf 52236935) (lf 214325) (lf 52236935) (lf 52236935)) (node (lf 49633957) (lf 15224860) (lf 49633957) (lf 49633957)) (node (lf 31327621769) (lf 14522663326732) (lf 31327621769) (lf 31327621769)) (node (lf 8812479994762410) (lf 7330051590738964) (lf 8812479994762410) (lf 8812479994762410))) (node (node (lf 10615529999) (lf 207209) (lf 10615529999) (lf 10615529999)) (node (lf 25414690453) (lf 6767927609027614) (lf 25414690453) (lf 25414690453)) (node (lf 10891858449) (lf 14527771484202) (lf 10891858449) (lf 10891858449)) (node (lf 16271067701) (lf 16789594468388) (lf 16271067701) (lf 16271067701))) (node (node (lf 14592728181380) (lf 83496) (lf 14592728181380) (lf 14592728181380)) (node (lf 8202774043) (lf 47274036) (lf 8202774043) (lf 8202774043)) (node (lf 31765017) (lf 8384069322156040) (lf 31765017) (lf 31765017)) (node (lf 17625670340824) (lf 8388197054193706) (lf 17625670340824) (lf 17625670340824))) (node (node (lf 26147) (lf 37778448) (lf 26147) (lf 26147)) (node (lf 98881) (lf 8880504999811126) (lf 98881) (lf 98881)) (node (lf 8530729332999330) (lf 14312462643212) (lf 8530729332999330) (lf 8530729332999330)) (node (lf 34560406209) (lf 9023442317793340) (lf 34560406209) (lf 34560406209))))) (node (node (node (node (lf 69253) (lf 206093) (lf 69253) (lf 69253)) (node (lf 7394316839) (lf 39860248) (lf 7394316839) (lf 7394316839)) (node (lf 11428729413) (lf 8740318608402496) (lf 11428729413) (lf 11428729413)) (node (lf 64342693) (lf 5851894829828110) (lf 64342693) (lf 64342693))) (node (node (lf 27017945737) (lf 213313) (lf 27017945737) (lf 27017945737)) (node (lf 50682513) (lf 17066620905500) (lf 50682513) (lf 50682513)) (node (lf 14649955853) (lf 16247764342798) (lf 14649955853) (lf 14649955853)) (node (lf 34019318445) (lf 8316450967156756) (lf 34019318445) (lf 34019318445))) (node (node (lf 4463113) (lf 214393) (lf 4463113) (lf 4463113)) (node (lf 5588619561984091174) (lf 45112360) (lf 5588619561984091174) (lf 5588619561984091174)) (node (lf 15725791765) (lf 28371355704) (lf 15725791765) (lf 15725791765)) (node (lf 34021419701) (lf 9023576535522340) (lf 34021419701) (lf 34021419701))) (node (node (lf 20574972553) (lf 51216448) (lf 20574972553) (lf 20574972553)) (node (lf 11126791401141300) (lf 24442858542) (lf 11126791401141300) (lf 11126791401141300)) (node (lf 108235) (lf 9018899852973064) (lf 108235) (lf 108235)) (node (lf 6849877879488034876) (lf 9020279879662642) (lf 6849877879488034876) (lf 6849877879488034876)))) (node (node (node (lf 3412485) (lf 206113) (lf 3412485) (lf 3412485)) (node (lf 14103629349) (lf 13764315339800) (lf 14103629349) (lf 14103629349)) (node (lf 8036632797480068) (lf 33876932686) (lf 8036632797480068) (lf 8036632797480068)) (node (lf 64868007) (lf 16374323245070) (lf 64868007) (lf 64868007))) (node (node (lf 40705675) (lf 216397) (lf 40705675) (lf 40705675)) (node (lf 16654588274338) (lf 53516316) (lf 16654588274338) (lf 16654588274338)) (node (lf 7754883078391948) (lf 14525353983012) (lf 7754883078391948) (lf 7754883078391948)) (node (lf 62773993) (lf 6626091413294116) (lf 62773993) (lf 62773993))) (node (node (lf 13381139) (lf 217471) (lf 13381139) (lf 13381139)) (node (lf 8739122741) (lf 29736) (lf 8739122741) (lf 8739122741)) (node (lf 42567) (lf 15352410447934) (lf 42567) (lf 42567)) (node (lf 64874167) (lf 8316453383075878) (lf 64874167) (lf 64874167))) (node (node (lf 16005653) (lf 19337852944) (lf 16005653) (lf 16005653)) (node (lf 8740697631) (lf 65073198) (lf 8740697631) (lf 8740697631)) (node (lf 66435789) (lf 8386818101245960) (lf 66435789) (lf 66435789)) (node (lf 6886012574026480702) (lf 17618526308408) (lf 6886012574026480702) (lf 6886012574026480702)))) (node (node (node (lf 51714693) (lf 199979) (lf 51714693) (lf 51714693)) (node (lf 10492233332311050) (lf 28494047256) (lf 10492233332311050) (lf 10492233332311050)) (node (lf 5912387943877872648) (lf 15349711927304) (lf 5912387943877872648) (lf 5912387943877872648)) (node (lf 120427) (lf 11289873106964) (lf 120427) (lf 120427))) (node (node (lf 27552717445) (lf 218455) (lf 27552717445) (lf 27552717445)) (node (lf 8202250773) (lf 17065557159966) (lf 8202250773) (lf 8202250773)) (node (lf 32132404935) (lf 15972892725286) (lf 32132404935) (lf 32132404935)) (node (lf 124531) (lf 9018903611069476) (lf 124531) (lf 124531))) (node (node (lf 4974933053048890372) (lf 13426107645976) (lf 4974933053048890372) (lf 4974933053048890372)) (node (lf 8739115545) (lf 66649128) (lf 8739115545) (lf 8739115545)) (node (lf 114375) (lf 17624990548084) (lf 114375) (lf 114375)) (node (lf 6777925770114281528) (lf 16790399774762) (lf 6777925770114281528) (lf 6777925770114281528))) (node (node (lf 17055261) (lf 37769232) (lf 17055261) (lf 17055261)) (node (lf 17062194719) (lf 33333243956) (lf 17062194719) (lf 17062194719)) (node (lf 120549) (lf 9016976244481036) (lf 120549) (lf 120549)) (node (lf 17347443321) (lf 8387374836385852) (lf 17347443321) (lf 17347443321)))) (node (node (node (lf 43855495) (lf 214327) (lf 43855495) (lf 43855495)) (node (lf 62225069) (lf 20508) (lf 62225069) (lf 62225069)) (node (lf 8177644761352328) (lf 14525079255052) (lf 8177644761352328) (lf 8177644761352328)) (node (lf 25028547102796) (lf 9018901463585812) (lf 25028547102796) (lf 25028547102796))) (node (node (lf 21378702983) (lf 203117) (lf 21378702983) (lf 21378702983)) (node (lf 32930883221) (lf 14177439085598) (lf 32930883221) (lf 32930883221)) (node (lf 54894281) (lf 16383600024618) (lf 54894281) (lf 54894281)) (node (lf 6705586425683814452) (lf 8175715625236516) (lf 6705586425683814452) (lf 6705586425683814452))) (node (node (lf 14433815) (lf 88227) (lf 14433815) (lf 14433815)) (node (lf 5660817894048293930) (lf 33331146810) (lf 5660817894048293930) (lf 5660817894048293930)) (node (lf 65385161) (lf 11288262494216) (lf 65385161) (lf 65385161)) (node (lf 33355379) (lf 9023439901874218) (lf 33355379) (lf 33355379))) (node (node (lf 91811) (lf 25807585296) (lf 91811) (lf 91811)) (node (lf 17070649) (lf 34139077686) (lf 17070649) (lf 17070649)) (node (lf 27576901) (lf 17611010109452) (lf 27576901) (lf 27576901)) (node (lf 197891) (lf 9023168513626180) (lf 197891) (lf 197891))))) (node (node (node (node (lf 99973) (lf 198933) (lf 99973) (lf 99973)) (node (lf 5299825684777029154) (lf 12389920559128) (lf 5299825684777029154) (lf 5299825684777029154)) (node (lf 5840189336935760900) (lf 34141699136) (lf 5840189336935760900) (lf 5840189336935760900)) (node (lf 29151847) (lf 9018488341415950) (lf 29151847) (lf 29151847))) (node (node (lf 13764332424324) (lf 198981) (lf 13764332424324) (lf 13764332424324)) (node (lf 50419856) (lf 47737884) (lf 50419856) (lf 50419856)) (node (lf 12502469133) (lf 14522665423892) (lf 12502469133) (lf 12502469133)) (node (lf 17074789935) (lf 8387369467676692) (lf 17074789935) (lf 17074789935))) (node (node (lf 19499129481) (lf 199555) (lf 19499129481) (lf 19499129481)) (node (lf 25683650215) (lf 15227944) (lf 25683650215) (lf 25683650215)) (node (lf 32940337861) (lf 32002333752) (lf 32940337861) (lf 32940337861)) (node (lf 8742593090398388) (lf 6626916315456550) (lf 8742593090398388) (lf 8742593090398388))) (node (node (lf 29031214228) (lf 55658068) (lf 29031214228) (lf 29031214228)) (node (lf 34007775925) (lf 25786610734) (lf 34007775925) (lf 34007775925)) (node (lf 104091) (lf 8597237140579336) (lf 104091) (lf 104091)) (node (lf 34560400061) (lf 9023990731434034) (lf 34560400061) (lf 34560400061)))) (node (node (node (lf 5511685) (lf 204069) (lf 5511685) (lf 5511685)) (node (lf 7661177353) (lf 12527361092632) (lf 7661177353) (lf 7661177353)) (node (lf 60658375) (lf 34146942036) (lf 60658375) (lf 60658375)) (node (lf 16267922985) (lf 7331287736023054) (lf 16267922985) (lf 16267922985))) (node (node (lf 53302923) (lf 216399) (lf 53302923) (lf 53302923)) (node (lf 92725) (lf 55617564) (lf 92725) (lf 92725)) (node (lf 8318658068973708) (lf 16385209064484) (lf 8318658068973708) (lf 8318658068973708)) (node (lf 67493585) (lf 8174203796737060) (lf 67493585) (lf 67493585))) (node (node (lf 47000211) (lf 203137) (lf 47000211) (lf 47000211)) (node (lf 8739122729) (lf 14182002491432) (lf 8739122729) (lf 8739122729)) (node (lf 60999) (lf 17620555857982) (lf 60999) (lf 60999)) (node (lf 8953906156129462) (lf 9020278269049894) (lf 8953906156129462) (lf 8953906156129462))) (node (node (lf 81439) (lf 14038120544272) (lf 81439) (lf 81439)) (node (lf 17062723127) (lf 6767930561817652) (lf 17062723127) (lf 17062723127)) (node (lf 114383) (lf 9020274242518024) (lf 114383) (lf 114383)) (node (lf 34560931567) (lf 16798721298488) (lf 34560931567) (lf 34560931567)))) (node (node (node (lf 6907426824589445) (lf 213295) (lf 6907426824589445) (lf 6907426824589445)) (node (lf 31452124834) (lf 21218475036) (lf 31452124834) (lf 31452124834)) (node (lf 28104298121) (lf 15972884860936) (lf 28104298121) (lf 28104298121)) (node (lf 62773995) (lf 8596276678510612) (lf 62773995) (lf 62773995))) (node (node (lf 14038137640068) (lf 218459) (lf 14038137640068) (lf 14038137640068)) (node (lf 15718443541) (lf 21221628958) (lf 15718443541) (lf 15718443541)) (node (lf 7825252091006094) (lf 17622160179238) (lf 7825252091006094) (lf 7825252091006094)) (node (lf 64349875) (lf 7330603494040612) (lf 64349875) (lf 64349875))) (node (node (lf 24333593221) (lf 26222821404) (lf 24333593221) (lf 24333593221)) (node (lf 5622748059043647512) (lf 45118510) (lf 5622748059043647512) (lf 5622748059043647512)) (node (lf 102039) (lf 6624438387743752) (lf 102039) (lf 102039)) (node (lf 34559355625) (lf 7331291494119466) (lf 34559355625) (lf 34559355625))) (node (node (lf 7614993) (lf 45162512) (lf 7614993) (lf 7614993)) (node (lf 34276212407) (lf 14043220833334) (lf 34276212407) (lf 34276212407)) (node (lf 124647) (lf 9018488072980492) (lf 124647) (lf 124647)) (node (lf 26405625720896) (lf 8388199470112828) (lf 26405625720896) (lf 26405625720896)))) (node (node (node (lf 9804456457) (lf 205113) (lf 9804456457) (lf 9804456457)) (node (lf 8468059687) (lf 25814925340) (lf 8468059687) (lf 8468059687)) (node (lf 20748875) (lf 16246153205772) (lf 20748875) (lf 20748875)) (node (lf 66444011) (lf 7330601346556948) (lf 66444011) (lf 66444011))) (node (node (lf 10877042234502) (lf 201071) (lf 10877042234502) (lf 10877042234502)) (node (lf 32930876053) (lf 17475986551838) (lf 32930876053) (lf 32930876053)) (node (lf 28105347729) (lf 17622161227818) (lf 28105347729) (lf 28105347729)) (node (lf 33484564181) (lf 9020140561659940) (lf 33484564181) (lf 33484564181))) (node (node (lf 40185479) (lf 99886) (lf 40185479) (lf 40185479)) (node (lf 96829) (lf 52516936) (lf 96829) (lf 96829)) (node (lf 47643) (lf 8174062599686152) (lf 47643) (lf 47643)) (node (lf 66976507) (lf 14317562916914) (lf 66976507) (lf 66976507))) (node (node (lf 10280713976038404) (lf 26881331216) (lf 10280713976038404) (lf 10280713976038404)) (node (lf 11267803901884472) (lf 17480549957690) (lf 11267803901884472) (lf 11267803901884472)) (node (lf 28625445) (lf 8316449893414924) (lf 28625445) (lf 28625445)) (node (lf 203659) (lf 8390126299830352) (lf 203659) (lf 203659))))) (node (node (node (node (lf 99975) (lf 206101) (lf 99975) (lf 99975)) (node (lf 31052353159) (lf 14588952203288) (lf 31052353159) (lf 31052353159)) (node (lf 30791799493) (lf 33875359816) (lf 30791799493) (lf 30791799493)) (node (lf 27037223) (lf 8385307078052878) (lf 27037223) (lf 27037223))) (node (node (lf 3938827) (lf 209221) (lf 3938827) (lf 3938827)) (node (lf 7933290003) (lf 33317483548) (lf 7933290003) (lf 7933290003)) (node (lf 5984586550283113484) (lf 16246155302932) (lf 5984586550283113484) (lf 5984586550283113484)) (node (lf 12886153764576302) (lf 8599300335509524) (lf 12886153764576302) (lf 12886153764576302))) (node (node (lf 54862479) (lf 213919) (lf 54862479) (lf 54862479)) (node (lf 25683644055) (lf 34124356648) (lf 25683644055) (lf 25683644055)) (node (lf 32939281045) (lf 16246165788732) (lf 32939281045) (lf 32939281045)) (node (lf 33354359) (lf 14315952304166) (lf 33354359) (lf 33354359))) (node (node (lf 79387) (lf 66143868) (lf 79387) (lf 79387)) (node (lf 17343127578796) (lf 34124362798) (lf 17343127578796) (lf 17343127578796)) (node (lf 24422989) (lf 15961199505416) (lf 24422989) (lf 24422989)) (node (lf 9024618900871356) (lf 15968178829368) (lf 9024618900871356) (lf 9024618900871356)))) (node (node (node (lf 18098693) (lf 200999) (lf 18098693) (lf 18098693)) (node (lf 10418427941898248) (lf 39875608) (lf 10418427941898248) (lf 10418427941898248)) (node (lf 60657287) (lf 28364553770) (lf 60657287) (lf 60657287)) (node (lf 12674634408824872) (lf 9020137608869902) (lf 12674634408824872) (lf 12674634408824872))) (node (node (lf 9431338016052228) (lf 211285) (lf 9431338016052228) (lf 9431338016052228)) (node (lf 15718443571) (lf 66649116) (lf 15718443571) (lf 15718443571)) (node (lf 6020685853485732934) (lf 22301929510) (lf 6020685853485732934) (lf 6020685853485732934)) (node (lf 121577) (lf 11704337454116) (lf 121577) (lf 121577))) (node (node (lf 76309) (lf 13426105548816) (lf 76309) (lf 76309)) (node (lf 16255315497) (lf 17480549957672) (lf 16255315497) (lf 16255315497)) (node (lf 111315) (lf 16795923703876) (lf 111315) (lf 111315)) (node (lf 17345866297) (lf 9023164487094310) (lf 17345866297) (lf 17345866297))) (node (node (lf 25677344399) (lf 17474107488272) (lf 25677344399) (lf 25677344399)) (node (lf 8471211567) (lf 47215668) (lf 8471211567) (lf 8471211567)) (node (lf 54885) (lf 8388192490790920) (lf 54885) (lf 54885)) (node (lf 34291441343) (lf 16799526607928) (lf 34291441343) (lf 34291441343)))) (node (node (node (lf 10231303) (lf 197939) (lf 10231303) (lf 10231303)) (node (lf 45438629) (lf 14177439071260) (lf 45438629) (lf 45438629)) (node (lf 28104297097) (lf 17622152314888) (lf 28104297097) (lf 28104297097)) (node (lf 62772939) (lf 7329776712829972) (lf 62772939) (lf 62772939))) (node (node (lf 14041896524420) (lf 207203) (lf 14041896524420) (lf 14041896524420)) (node (lf 15717386773) (lf 17475986545694) (lf 15717386773) (lf 15717386773)) (node (lf 107089) (lf 14525087119402) (lf 107089) (lf 107089)) (node (lf 8813030826419378) (lf 13078728568868) (lf 8813030826419378) (lf 8813030826419378))) (node (node (lf 14588969297028) (lf 99868) (lf 14588969297028) (lf 14588969297028)) (node (lf 5624718865319612440) (lf 33868019758) (lf 5624718865319612440) (lf 5624718865319612440)) (node (lf 23374409) (lf 5850794512885768) (lf 23374409) (lf 23374409)) (node (lf 17625670871272) (lf 9020141366966314) (lf 17625670871272) (lf 17625670871272))) (node (node (lf 19799807111184) (lf 37772304) (lf 19799807111184) (lf 19799807111184)) (node (lf 34141732534) (lf 7190830493237302) (lf 34141732534) (lf 34141732534)) (node (lf 120515) (lf 12250872046604) (lf 120515) (lf 120515)) (node (lf 67501817) (lf 8389848737566780) (lf 67501817) (lf 67501817)))) (node (node (node (lf 4758337232222555140) (lf 219451) (lf 4758337232222555140) (lf 4758337232222555140)) (node (lf 14914706987) (lf 24441805852) (lf 14914706987) (lf 14914706987)) (node (lf 61709003) (lf 14522663851022) (lf 61709003) (lf 61709003)) (node (lf 34019333805) (lf 13076581085204) (lf 34019333805) (lf 34019333805))) (node (node (lf 14177456166022) (lf 218023) (lf 14177456166022) (lf 14177456166022)) (node (lf 16791892478100) (lf 27690310686) (lf 16791892478100) (lf 16791892478100)) (node (lf 108115) (lf 14526162962482) (lf 108115) (lf 108115)) (node (lf 34022484709) (lf 8388196248887332) (lf 34022484709) (lf 34022484709))) (node (node (lf 41758343) (lf 13218609922102) (lf 41758343) (lf 41758343)) (node (lf 8202775069) (lf 17345002141774) (lf 8202775069) (lf 8202775069)) (node (lf 114397) (lf 11425701448712) (lf 114397) (lf 114397)) (node (lf 66975467) (lf 17616110383154) (lf 66975467) (lf 66975467))) (node (node (lf 30783396517) (lf 33323806736) (lf 30783396517) (lf 30783396517)) (node (lf 67470013) (lf 66649146) (lf 67470013) (lf 67470013)) (node (lf 62247653) (lf 9020687096252428) (lf 62247653) (lf 62247653)) (node (lf 198921) (lf 8390129521055848) (lf 198921) (lf 198921)))))) (node (node (node (node (node (lf 9735) (lf 199949) (lf 9735) (lf 9735)) (node (lf 15692243223684) (lf 12389920552984) (lf 15692243223684) (lf 15692243223684)) (node (lf 102083) (lf 8739906291539008) (lf 102083) (lf 102083)) (node (lf 62245573) (lf 9023985631160332) (lf 62245573) (lf 62245573))) (node (node (lf 27017941639) (lf 201023) (lf 27017941639) (lf 27017941639)) (node (lf 14914706959) (lf 24174422044) (lf 14914706959) (lf 14914706959)) (node (lf 105037) (lf 15349981936654) (lf 105037) (lf 105037)) (node (lf 62233261) (lf 17612083851284) (lf 62233261) (lf 62233261))) (node (node (lf 4464137) (lf 203659) (lf 4464137) (lf 4464137)) (node (lf 7664854567) (lf 33864349726) (lf 7664854567) (lf 7664854567)) (node (lf 108179) (lf 29979867192) (lf 108179) (lf 108179)) (node (lf 33484548789) (lf 9023164218658852) (lf 33484548789) (lf 33484548789))) (node (node (lf 7656974857) (lf 50364451) (lf 7656974857) (lf 7656974857)) (node (lf 16794286621) (lf 17488078240888) (lf 16794286621) (lf 16794286621)) (node (lf 114379) (lf 9018624975064072) (lf 114379) (lf 114379)) (node (lf 16807942717) (lf 8597929972496434) (lf 16807942717) (lf 16807942717)))) (node (node (node (lf 99987) (lf 210207) (lf 99987) (lf 99987)) (node (lf 15829951136902) (lf 13217264861208) (lf 15829951136902) (lf 15829951136902)) (node (lf 7473132551373956) (lf 34144844876) (lf 7473132551373956) (lf 7473132551373956)) (node (lf 64872167) (lf 8386131711779854) (lf 64872167) (lf 64872167))) (node (node (lf 40704651) (lf 197963) (lf 40704651) (lf 40704651)) (node (lf 24609384083) (lf 17343110479900) (lf 24609384083) (lf 24609384083)) (node (lf 29715958413) (lf 15347303339044) (lf 29715958413) (lf 29715958413)) (node (lf 62770895) (lf 9023986704902164) (lf 62770895) (lf 62770895))) (node (node (lf 14313150027912) (lf 211867) (lf 14313150027912) (lf 14313150027912)) (node (lf 16929599868054) (lf 13218583964712) (lf 16929599868054) (lf 16929599868054)) (node (lf 8600133718083732) (lf 17617452574268) (lf 8600133718083732) (lf 8600133718083732)) (node (lf 65400551) (lf 6909078489036838) (lf 65400551) (lf 65400551))) (node (node (lf 41760395) (lf 10464699887632) (lf 41760395) (lf 41760395)) (node (lf 97855) (lf 17343110479918) (lf 97855) (lf 97855)) (node (lf 32815645) (lf 7331286930716680) (lf 32815645) (lf 32815645)) (node (lf 130687) (lf 15968447265848) (lf 130687) (lf 130687)))) (node (node (node (lf 51712645) (lf 214313) (lf 51712645) (lf 51712645)) (node (lf 14376787499) (lf 26883428376) (lf 14376787499) (lf 14376787499)) (node (lf 14112033289) (lf 15347295998984) (lf 14112033289) (lf 14112033289)) (node (lf 61197001) (lf 8390117441460238) (lf 61197001) (lf 61197001))) (node (node (lf 9434638162336260) (lf 221525) (lf 9434638162336260) (lf 9434638162336260)) (node (lf 15717393957) (lf 23126891550) (lf 15717393957) (lf 15717393957)) (node (lf 28105873039) (lf 14526159816742) (lf 28105873039) (lf 28105873039)) (node (lf 119505) (lf 8315216164049956) (lf 119505) (lf 119505))) (node (node (lf 11422415381) (lf 21917356056) (lf 11422415381) (lf 11422415381)) (node (lf 7664325145) (lf 17070915889192) (lf 7664325145) (lf 7664325145)) (node (lf 108231) (lf 16799283079276) (lf 108231) (lf 108231)) (node (lf 6777925770117435448) (lf 9019454172193834) (lf 6777925770117435448) (lf 6777925770117435448))) (node (node (lf 7824008685366414) (lf 14038120550416) (lf 7824008685366414) (lf 7824008685366414)) (node (lf 17062196767) (lf 8879680097648692) (lf 17062196767) (lf 17062196767)) (node (lf 58987) (lf 9023435338471432) (lf 58987) (lf 58987)) (node (lf 9024755801373886) (lf 7331843665856572) (lf 9024755801373886) (lf 9024755801373886)))) (node (node (node (lf 39657095) (lf 219445) (lf 39657095) (lf 39657095)) (node (lf 45435533) (lf 25786601500) (lf 45435533) (lf 45435533)) (node (lf 8177645701663940) (lf 14523737072652) (lf 8177645701663940) (lf 8177645701663940)) (node (lf 121453) (lf 8174476527162388) (lf 121453) (lf 121453))) (node (node (lf 10615537167) (lf 209257) (lf 10615537167) (lf 10615537167)) (node (lf 32932981427) (lf 24469072926) (lf 32932981427) (lf 32932981427)) (node (lf 11827525788405776) (lf 15971283161130) (lf 11827525788405776) (lf 11827525788405776)) (node (lf 16271059509) (lf 17614231334948) (lf 16271059509) (lf 16271059509))) (node (node (lf 77335) (lf 99880) (lf 77335) (lf 77335)) (node (lf 16524801587) (lf 24472745014) (lf 16524801587) (lf 16524801587)) (node (lf 56994505) (lf 5851894024521736) (lf 56994505) (lf 56994505)) (node (lf 128635) (lf 9021515756511274) (lf 128635) (lf 128635))) (node (node (lf 84643) (lf 7050087903559696) (lf 84643) (lf 84643)) (node (lf 8740698681) (lf 28501911606) (lf 8740698681) (lf 8740698681)) (node (lf 117349) (lf 15961736376332) (lf 117349) (lf 117349)) (node (lf 67500737) (lf 9023579756747836) (lf 67500737) (lf 67500737))))) (node (node (node (node (lf 71301) (lf 208141) (lf 71301) (lf 71301)) (node (lf 7394315783) (lf 10878088920088) (lf 7394315783) (lf 7394315783)) (node (lf 13578312261) (lf 8881056097806400) (lf 13578312261) (lf 13578312261)) (node (lf 60132005) (lf 5992632319232014) (lf 60132005) (lf 60132005))) (node (node (lf 10464723799172) (lf 215361) (lf 10464723799172) (lf 10464723799172)) (node (lf 98989) (lf 17341499861020) (lf 98989) (lf 98989)) (node (lf 14651005509) (lf 16385203297294) (lf 14651005509) (lf 14651005509)) (node (lf 8882779749193900) (lf 8597925945964564) (lf 8882779749193900) (lf 8882779749193900))) (node (node (lf 10876099081) (lf 215971) (lf 10876099081) (lf 10876099081)) (node (lf 5588619561984091158) (lf 45118504) (lf 5588619561984091158) (lf 5588619561984091158)) (node (lf 6128983214411523140) (lf 31197024312) (lf 6128983214411523140) (lf 6128983214411523140)) (node (lf 8883537143515348) (lf 9023988852385828) (lf 8883537143515348) (lf 8883537143515348))) (node (node (lf 29165431433) (lf 52528712) (lf 29165431433) (lf 29165431433)) (node (lf 5696917197384345628) (lf 13218583964718) (lf 5696917197384345628) (lf 5696917197384345628)) (node (lf 128723) (lf 12250335175688) (lf 128723) (lf 128723)) (node (lf 34560407285) (lf 9021516830253106) (lf 34560407285) (lf 34560407285)))) (node (node (node (lf 5509637) (lf 198949) (lf 5509637) (lf 5509637)) (node (lf 7661178377) (lf 39869464) (lf 7661178377) (lf 7661178377)) (node (lf 101959) (lf 34145369166) (lf 101959) (lf 101959)) (node (lf 60657319) (lf 17611278544910) (lf 60657319) (lf 60657319))) (node (node (lf 44899979) (lf 210255) (lf 44899979) (lf 44899979)) (node (lf 8527149196461202) (lf 17069842143260) (lf 8527149196461202) (lf 8527149196461202)) (node (lf 8317833031813260) (lf 15349987703844) (lf 8317833031813260) (lf 8317833031813260)) (node (lf 122605) (lf 6696460157996068) (lf 122605) (lf 122605))) (node (node (lf 13383187) (lf 219519) (lf 13383187) (lf 13383187)) (node (lf 7664855593) (lf 34124362792) (lf 7664855593) (lf 7664855593)) (node (lf 61011) (lf 15972899016766) (lf 61011) (lf 61011)) (node (lf 66973415) (lf 8386822127777830) (lf 66973415) (lf 66973415))) (node (node (lf 16005645) (lf 19339425808) (lf 16005645) (lf 16005645)) (node (lf 17062723131) (lf 66123822) (lf 17062723131) (lf 17062723131)) (node (lf 48719) (lf 8597924335351816) (lf 48719) (lf 48719)) (node (lf 6886012573489609790) (lf 15970863194168) (lf 6886012573489609790) (lf 6886012573489609790)))) (node (node (node (lf 43330181) (lf 203051) (lf 43330181) (lf 43330181)) (node (lf 10492234942923786) (lf 33325903896) (lf 10492234942923786) (lf 10492234942923786)) (node (lf 5912387943877871624) (lf 15349980363784) (lf 5912387943877871624) (lf 5912387943877871624)) (node (lf 29153899) (lf 6625951826855956) (lf 29153899) (lf 29153899))) (node (node (lf 27560059533) (lf 210267) (lf 27560059533) (lf 27560059533)) (node (lf 15719494197) (lf 17340435068958) (lf 15719494197) (lf 15719494197)) (node (lf 27836386959) (lf 16246160021542) (lf 27836386959) (lf 27836386959)) (node (lf 30729779) (lf 12254093272100) (lf 30729779) (lf 30729779))) (node (node (lf 4974933053049678340) (lf 42807320) (lf 4974933053049678340) (lf 4974933053049678340)) (node (lf 16257413673) (lf 17350626701352) (lf 16257413673) (lf 16257413673)) (node (lf 126687) (lf 6624300948789256) (lf 126687) (lf 126687)) (node (lf 6777925769845846072) (lf 17615036641322) (lf 6777925769845846072) (lf 6777925769845846072))) (node (node (lf 8139281) (lf 17336668016656) (lf 8139281) (lf 8139281)) (node (lf 17062190623) (lf 33870116916) (lf 17062190623) (lf 17062190623)) (node (lf 124645) (lf 10189287729164) (lf 124645) (lf 124645)) (node (lf 17347443265) (lf 9020693538703420) (lf 17347443265) (lf 17347443265)))) (node (node (node (lf 52252295) (lf 217399) (lf 52252295) (lf 52252295)) (node (lf 62216845) (lf 33317474332) (lf 62216845) (lf 62216845)) (node (lf 8177645701663880) (lf 14525347691532) (lf 8177645701663880) (lf 8177645701663880)) (node (lf 25030561158220) (lf 12251945788436) (lf 25030561158220) (lf 25030561158220))) (node (node (lf 27824824975) (lf 207213) (lf 27824824975) (lf 27824824975)) (node (lf 25414683285) (lf 14589757518878) (lf 25414683285) (lf 25414683285)) (node (lf 28105872017) (lf 16385210637354) (lf 28105872017) (lf 28105872017)) (node (lf 6705727163172169780) (lf 8316453114640420) (lf 6705727163172169780) (lf 6705727163172169780))) (node (node (lf 14429703) (lf 88131) (lf 14429703) (lf 14429703)) (node (lf 5660817894048293914) (lf 34136456250) (lf 5660817894048293914) (lf 5660817894048293914)) (node (lf 56988313) (lf 6625950216243208) (lf 56988313) (lf 56988313)) (node (lf 33355323) (lf 9023577340828714) (lf 33355323) (lf 33355323))) (node (node (lf 84517) (lf 8738937776406544) (lf 84517) (lf 84517)) (node (lf 17331157561) (lf 8953897401511990) (lf 17331157561) (lf 17331157561)) (node (lf 27576869) (lf 6909074999375884) (lf 27576869) (lf 27576869)) (node (lf 199555) (lf 9023443391535172) (lf 199555) (lf 199555))))) (node (node (node (node (lf 71303) (lf 199957) (lf 71303) (lf 71303)) (node (lf 5299825134215644166) (lf 12527360036888) (lf 5299825134215644166) (lf 5299825134215644166)) (node (lf 28642218693) (lf 8883529998987328) (lf 28642218693) (lf 28642218693)) (node (lf 27577895) (lf 11426506755086) (lf 27577895) (lf 27577895))) (node (node (lf 13764334260870) (lf 200005) (lf 13764334260870) (lf 13764334260870)) (node (lf 91699) (lf 17066889341980) (lf 91699) (lf 91699)) (node (lf 14649952781) (lf 14525081352212) (lf 14649952781) (lf 14649952781)) (node (lf 12886153764588622) (lf 9020688169994260) (lf 12886153764588622) (lf 12886153764588622))) (node (node (lf 38084237) (lf 201607) (lf 38084237) (lf 38084237)) (node (lf 25683650199) (lf 25786604584) (lf 25683650199) (lf 25683650199)) (node (lf 29181184661) (lf 34418262072) (lf 29181184661) (lf 29181184661)) (node (lf 8883330578753716) (lf 6697285060158502) (lf 8883330578753716) (lf 8883330578753716))) (node (node (lf 14863981684872) (lf 55674452) (lf 14863981684872) (lf 14863981684872)) (node (lf 34007775917) (lf 27669328942) (lf 34007775917) (lf 34007775917)) (node (lf 128667) (lf 12937530994696) (lf 128667) (lf 128667)) (node (lf 34021431997) (lf 13081949796408) (lf 34021431997) (lf 34021431997)))) (node (node (node (lf 9705989) (lf 207141) (lf 9705989) (lf 9705989)) (node (lf 14107824677) (lf 6767926803721240) (lf 14107824677) (lf 14107824677)) (node (lf 52792967) (lf 33887942776) (lf 52792967) (lf 52792967)) (node (lf 16267907625) (lf 8175712672446478) (lf 16267907625) (lf 16267907625))) (node (node (lf 7118946179815563) (lf 218447) (lf 7118946179815563) (lf 7118946179815563)) (node (lf 8202250803) (lf 17345794844700) (lf 8202250803) (lf 8202250803)) (node (lf 106063) (lf 17622159654948) (lf 106063) (lf 106063)) (node (lf 131823) (lf 8385310030842916) (lf 131823) (lf 131823))) (node (node (lf 47001235) (lf 207233) (lf 47001235) (lf 47001235)) (node (lf 8739122713) (lf 50364456) (lf 8739122713) (lf 8739122713)) (node (lf 36375) (lf 17622166470718) (lf 36375) (lf 36375)) (node (lf 127609) (lf 8177090283216934) (lf 127609) (lf 127609))) (node (node (lf 16530959) (lf 14175560022032) (lf 16530959) (lf 16530959)) (node (lf 8740691487) (lf 24474840116) (lf 8740691487) (lf 8740691487)) (node (lf 130783) (lf 7331836686534664) (lf 130783) (lf 130783)) (node (lf 34560931519) (lf 17623358165048) (lf 34560931519) (lf 34560931519)))) (node (node (node (lf 69127) (lf 215343) (lf 69127) (lf 69127)) (node (lf 16103487915146) (lf 12390725860380) (lf 16103487915146) (lf 16103487915146)) (node (lf 31325523593) (lf 16246152157192) (lf 31325523593) (lf 31325523593)) (node (lf 65919723) (lf 9018489146722324) (lf 65919723) (lf 65919723))) (node (node (lf 7189451020506244) (lf 207763) (lf 7189451020506244) (lf 7189451020506244)) (node (lf 8201194005) (lf 13215362735134) (lf 8201194005) (lf 8201194005)) (node (lf 8389164252632206) (lf 14523744937002) (lf 8389164252632206) (lf 8389164252632206)) (node (lf 65924851) (lf 8597240898675748) (lf 65924851) (lf 65924851))) (node (node (lf 28628560517) (lf 17948) (lf 28628560517) (lf 28628560517)) (node (lf 5624718865320142888) (lf 27425544238) (lf 5624718865320142888) (lf 5624718865320142888)) (node (lf 126615) (lf 7328125834763272) (lf 126615) (lf 126615)) (node (lf 34559355609) (lf 8175716430542890) (lf 34559355609) (lf 34559355609))) (node (node (lf 17054233) (lf 19342580752) (lf 17054233) (lf 17054233)) (node (lf 34276212383) (lf 47739958) (lf 34276212383) (lf 34276212383)) (node (lf 118467) (lf 6626088192068620) (lf 118467) (lf 118467)) (node (lf 34560932601) (lf 8599305704218684) (lf 34560932601) (lf 34560932601)))) (node (node (node (lf 9808650761) (lf 210235) (lf 9808650761) (lf 9808650761)) (node (lf 6319525391) (lf 27425544220) (lf 6319525391) (lf 6319525391)) (node (lf 20747787) (lf 16795909023756) (lf 20747787) (lf 20747787)) (node (lf 62248653) (lf 8597238751192084) (lf 62248653) (lf 62248653))) (node (node (lf 14175577117830) (lf 203119) (lf 14175577117830) (lf 14175577117830)) (node (lf 12943601780884) (lf 25811255326) (lf 12943601780884) (lf 12943601780884)) (node (lf 54893201) (lf 14525089216562) (lf 54893201) (lf 54893201)) (node (lf 33484564149) (lf 9020278000614436) (lf 33484564149) (lf 33484564149))) (node (node (lf 48050839) (lf 24201950260) (lf 48050839) (lf 48050839)) (node (lf 8740173365) (lf 53565516) (lf 8740173365) (lf 8740173365)) (node (lf 63051) (lf 8385168833792008) (lf 63051) (lf 63051)) (node (lf 66451187) (lf 15966836650034) (lf 66451187) (lf 66451187))) (node (node (lf 5263726380768838660) (lf 27418204176) (lf 5263726380768838660) (lf 5263726380768838660)) (node (lf 50691773) (lf 52465722) (lf 50691773) (lf 50691773)) (node (lf 30722629) (lf 8386818638116876) (lf 30722629) (lf 30722629)) (node (lf 206083) (lf 9023445002147920) (lf 206083) (lf 206083))))) (node (node (node (node (lf 75403) (lf 218393) (lf 75403) (lf 75403)) (node (lf 24471487622) (lf 39866392) (lf 24471487622) (lf 24471487622)) (node (lf 28641168005) (lf 34143796296) (lf 28641168005) (lf 28641168005)) (node (lf 62771943) (lf 9018625780370446) (lf 62771943) (lf 62771943))) (node (node (lf 11278859) (lf 211273) (lf 11278859) (lf 11278859)) (node (lf 15450533427) (lf 33855403036) (lf 15450533427) (lf 15450533427)) (node (lf 29717011141) (lf 16795911120916) (lf 29717011141) (lf 29717011141)) (node (lf 12886153763527726) (lf 9021512803721236) (lf 12886153763527726) (lf 12886153763527726))) (node (node (lf 38083209) (lf 215421) (lf 38083209) (lf 38083209)) (node (lf 33201942183) (lf 13218315528232) (lf 33201942183) (lf 33201942183)) (node (lf 8600134121530564) (lf 16247776401468) (lf 8600134121530564) (lf 8600134121530564)) (node (lf 31780407) (lf 15965226037286) (lf 31780407) (lf 31780407))) (node (node (lf 8141339) (lf 66160252) (lf 8141339) (lf 8141339)) (node (lf 33873296052) (lf 13769684058158) (lf 33873296052) (lf 33873296052)) (node (lf 32815701) (lf 16785836371976) (lf 32815701) (lf 32815701)) (node (lf 9024618900863164) (lf 16243057784888) (lf 9024618900863164) (lf 9024618900863164)))) (node (node (node (lf 18106885) (lf 202023) (lf 18106885) (lf 18106885)) (node (lf 5335924987307509768) (lf 17062862812184) (lf 5335924987307509768) (lf 5335924987307509768)) (node (lf 8106588688450694) (lf 15343269451784) (lf 8106588688450694) (lf 8106588688450694)) (node (lf 12674634408300584) (lf 8598062579612686) (lf 12674634408300584) (lf 12674634408300584))) (node (node (lf 4830534739116168196) (lf 212309) (lf 4830534739116168196) (lf 4830534739116168196)) (node (lf 8201201189) (lf 21221625886) (lf 8201201189) (lf 8201201189)) (node (lf 6020121941324106766) (lf 29974097958) (lf 6020121941324106766) (lf 6020121941324106766)) (node (lf 131821) (lf 6626366291203108) (lf 131821) (lf 131821))) (node (node (lf 7121154581) (lf 37766672) (lf 7121154581) (lf 7121154581)) (node (lf 16255315481) (lf 52465704) (lf 16255315481) (lf 16255315481)) (node (lf 114393) (lf 17620557430852) (lf 114393) (lf 114393)) (node (lf 16271069753) (lf 9023439365003302) (lf 16271069753) (lf 16271069753))) (node (node (lf 15277104901262) (lf 6766276462525456) (lf 15277104901262) (lf 15277104901262)) (node (lf 8471211551) (lf 17341499864116) (lf 8471211551) (lf 8471211551)) (node (lf 58981) (lf 8599298724896776) (lf 58981) (lf 58981)) (node (lf 34290392767) (lf 17624968783928) (lf 34290392767) (lf 34290392767)))) (node (node (node (lf 37556871) (lf 202035) (lf 37556871) (lf 37556871)) (node (lf 49633963) (lf 41434140) (lf 49633963) (lf 49633963)) (node (lf 29178038921) (lf 15343538936844) (lf 29178038921) (lf 29178038921)) (node (lf 62772907) (lf 8385307883359252) (lf 62772907) (lf 62772907))) (node (node (lf 73231) (lf 199017) (lf 73231) (lf 73231)) (node (lf 5550549658663143444) (lf 12390727444510) (lf 5550549658663143444) (lf 5550549658663143444)) (node (lf 10892384841) (lf 14525355555882) (lf 10892384841) (lf 10892384841)) (node (lf 125557) (lf 14315683868708) (lf 125557) (lf 125557))) (node (node (lf 14592728181394) (lf 12528863702046) (lf 14592728181394) (lf 14592728181394)) (node (lf 8471737907) (lf 34136456238) (lf 8471737907) (lf 8471737907)) (node (lf 31765077) (lf 5991532002289672) (lf 31765077) (lf 31765077)) (node (lf 17625670871256) (lf 9020278805920810) (lf 17625670871256) (lf 17625670871256))) (node (node (lf 18979) (lf 24196966416) (lf 18979) (lf 18979)) (node (lf 34141732510) (lf 25817546806) (lf 34141732510) (lf 34141732510)) (node (lf 120483) (lf 9019450145661964) (lf 120483) (lf 120483)) (node (lf 34560930497) (lf 9023167439884348) (lf 34560930497) (lf 34560930497)))) (node (node (node (lf 4758337233296296964) (lf 220475) (lf 4758337233296296964) (lf 4758337233296296964)) (node (lf 14910510607) (lf 15227932) (lf 14910510607) (lf 14910510607)) (node (lf 53843595) (lf 15347297571854) (lf 53843595) (lf 53843595)) (node (lf 66444005) (lf 13488899518484) (lf 66444005) (lf 66444005))) (node (node (lf 74257) (lf 199029) (lf 74257) (lf 74257)) (node (lf 8597930391455892) (lf 28495620126) (lf 8597930391455892) (lf 8597930391455892)) (node (lf 43603) (lf 16246163167282) (lf 43603) (lf 43603)) (node (lf 34022484693) (lf 8599302482993188) (lf 34022484693) (lf 34022484693))) (node (node (lf 48053911) (lf 47793718) (lf 48053911) (lf 48053911)) (node (lf 16793237045) (lf 55662676) (lf 16793237045) (lf 16793237045)) (node (lf 113363) (lf 6626087655197704) (lf 113363) (lf 113363)) (node (lf 129661) (lf 6697973865543730) (lf 129661) (lf 129661))) (node (node (lf 30783392389) (lf 33860679696) (lf 30783392389) (lf 30783392389)) (node (lf 34410429628) (lf 26893914176) (lf 34410429628) (lf 34410429628)) (node (lf 64344805) (lf 9021511729979404) (lf 64344805) (lf 64344805)) (node (lf 200969) (lf 9023586199198828) (lf 200969) (lf 200969)))))))
set_option maxRecDepth 524288 in
private def part0 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x6df8c1a4b4c3ce02584093cbe0be440474b2389b7e6c083c25889ac681f9b361d29b763cb9b4e4b49b16511805602580a66a89b6e257836204f8be624b96c682d818a6c9900a095860e1b18fde42e8541511c8e26df874a3cb9b4e6dd92d26c58ca23069b020f096226b1a07e6cd83ce10485d66c9825618386c615090be3fa909e827849d4b4c8e26df874a3069b0281f83ce1029b760f3801e02580a612b9aa26db895e32f892e4b49b793cbdb76306a07e0f385e210480960299aa26db895e24b96c51d2c8e26dfa07e5119b4e1788f2e1fb8749820e00e0a4544781f83ce2f59b1640bccb212a4bd72389b7e588a07e803832251185d66c986c651248e36c0962281f83ce8209b26238860640b9b4e2f59b72301a0a2102809635e94ed2f5e07e8209b261819b361849b6640b9b4e5888bd63c19b821fd944f6cda00e0c887da513502f0f385c651b4bd76cd8e7e2f5846230b902e31c60e320280a63078851837e00e0a760ab2848a1a6db910720280a6307885540be07e6cd8e7e2f5a0826c996226b183ce4708fe244191d64808de23758a122868b8e6db880a0298c1e216841224385c640b8ce26dd502f6d389526a883621c88d7e81b48e36c096226b1a07e6cda0a26db8bee01e8a1a82a9b7239f8c2e11888e241d8fde46f8c71238db361188c2e0f09ac6238800e31c91c23f8902e836e00e0a560d73c18d7e6e060ab5889ac681fa0a28209b260f38c06102840602585c66a89b4e0d8a0a953bdaa26b1836253b9b6d82fd22a42560ab6a89b6e35e94ef6dd895e24b94ed820c3c25889ac681f9b360958d9e183854a42e8fde47fa0a26db8bee2868dda39f8e7a6dc8d8a6e0562381f83ce02796226dd8c121025623027a07e6cd83ce5889aa282f856a17785d217a9b4e6c99b7e3c383ca3678be21028b962e68c066dc8e7e37591fe3f7907642ea0aa6c0a0c215186c68209b15830c60611060ab0f28462183a0a982fc09e81fa0bb0f38401820c15212b56238209b16027a07e828962182ac8e20038549588c172333a07e0f39b6e257892e102a07e6cd83ce2e58b9a3019b7258884626c0844600b84ad820c13e820a0ba1779b4d820c172333809e81f9b360f384122e78c1e3069b6e6df892e257a0825b1496b2a28651257c96a2c0895d81fc3ce13484ca13384ba6dd9b4e6a89b1682aa07e6db8c1e103a07e6db8c1e1349b761329b4e1339aa212e9b1682a813e328856a82e9ac682f9b261759b7e2f89b7e3c39ac601a836204f8ca2628a0c2834cce2833c18a832d1de831d1ae40660c30d8880a24388522168ace2918b5655d60bf01a8362202813e0f186c6095849e4258fde402902a062829a2438a1221660bb15a8ca20f185d217a9b366c99b7e1b18be23c38d9e12790964278fde3fa910247f90be1c68dd619c854581fc4ce6a884ba6c5813e1349b7632883c61329b4e2f9892e01ca07e82d9b261b1849e4258fde40291d20628ce20d88f0e6b185ea6df60b701c880217485d66b19b7e0d88a1a062882a82cd01282bd20e44c607f1339aa201c84d26dd892e2f988021329b4e12e9b1682a813e32883c60f3840e2e78c1a6df8f0e33891d24768fde3fa909644c849e20a86c62869b2681f9ac582ac13e32883c60f3802201580a60fd809e6db9ac62008be624b8362062900a4048fde3fa909644c849e20a86c62869b26829e08a6df43ff0279ac60259aa2015801e20083ce2e68bce3048c1a0ff9b766df892e286882a44c8fea40491da12b9b16328813e0628ce20d88efe1d19b4d828c3ce0298c1e102609f0519aae04f9aa208b8136826c4ce5abc09606952d35ab92d213c850a6c59aae05784a5825d1da824d20e419608f2fa80760fc608b36a8561821c57616a9b266df8c1a36a85620088411820c57a6c9a07f09a856181edaae6de815e32f84ad81dccda81cd09648a91d151bc55615680222e78411413c3c602e84ee10b41f7493904d07cc1f200b81f550bcdaa1758e291a8c69e19c86a250b46a719e86a651b606f6d39b821f79b3581ac0b630b842d819c16a2cc60630578cb212d605f3158caa355605b486921e4476057488914b47e914980ecb6a80e605305484c206958df63798e22ac604f1598bb612d601f807838e812c34e01448e330b8431235c8e22a088d532ec80a28e8c162164cb732e8cb62cc60472b7833131fd23a45f4c7b31f8b7631e493723a893545bcb6e2ac8f762cc4ff73fd916d810c2b20cb603f2da886623d89d226a603b21989b180dc8f6255603336d856180bccbe12d602b2b883310cdc3421be86dd0c8c3362a2832145cd12e48b9171809cca2335602330a8ca634d601f0bc834a0e34cf733d8d122f24d1753d86f25b54cfb33e8d162f2601b1968752805c532187601314c86ee1705773608960a0e993f9519d4665dc97c21989789519d48a51d865a51957731a1866e5dc600f6b1830a6cd414f05381562cc600b0f184fa1b08495801c26a15760030ef83e9) (ReplayFast.packedGroup 6 0x2ac8c4a30f862e6c09b7a85d9b6583cc6061309aa212f9b4e6b183626cd83fe6b983be1319b762fa806e16583f2417922a41d906a47c9036418922e43983da12da02e3269b7a85c8f0a6e0a0826d987ce83c846e3629b7183ce0f26cd60831819ac60ff9ae601b9b360ef862a6c0845230c8432003a08185cc3fe6b983be2fa806e6cd9b4e16583f2419920e4768cd585bdb360ff9ae60ef84c66dd8bea1309aa201b84be6d385960fc906648391da0f6a16e1769b7e3c3a17285e604f0f6862a159a04e2ea802e113617b3c3826a0ff9ae60ef8bea01b9b3616583f241a91f2482906648391da0ae8a123778b8e33561770ef8452141842985cc3fe6b98bea00780a26db892e3388c9a12d616f09a84be6d384c66dd84c26a883fe6b983be2fa806e6cd85960fc906a47c920a0f685628228bb63669b7e3c38dde28482c200784b585ac15e12b613f41d909684f616702882c51e8c36e1e8616382f905d44dd1ae44d615f2fc9b7d856d07e417503b40e83f246b906d855c86a23761530d68291853c45a6c0614b328813e182a0be126614709aa14302482b532cc15232c84b184fc4ea1b084961248b86002843584ecca233861373108bc984ccf726de4fe32868fe112cc4c212c61270ff9ae62fc8d6e35fa12584bc86e014612b04f8189849db7a6dd8f0e33c61230f68ba62ed844e00c8565847db7a6d9a00b329a009846c02e00f844e83fcbaa15960c309aa0ab0f68561511cc0a0ff9ae6015807e01d806e6db9ac66a8880a28ea0a942fc3be2fc85b20f94feb2bd90d648e91a13f8db6e026a0c133ccc9e335460b04f83fe6b99b660ef860a126849232886c26dd84da6d3460b4278fea42f860a6c0909a3f8907a41783fe6b9806e6d983fe6b983be33ca0022dd842a1849b3533cc3fe6b984526cd4bcf2b38ab1182d05e0ff9ae601b9b660f4a0fe6dc8c4a1829b262df8bce33c9b6e511a11735e9b7533cc56a0ff9ae633c9b7e6cd85a26b1a11309aa10f0288a3a0b14cf30ff8cf26b9610b6df8cf31699b352f3c56a0ff9ae62f38bea2fc8bf66dd9b7e6db8daa2028cfa38b8a3a6cd85a26b14b7f31283d20ff9ae60ef83f22f38bea2fc8bf66dd9b7e6db8daa2028cf22f2460b41783fe6b9806e0ef86d284183f22df85461829b35841c3fe6b985726cd61033288bea33560ff41783fe6b9806e2f7a00211b9b353b2c0de1124cbb0288cb93aeceba2a18ec9471d20e47160fb0f19076425842e0028499403d22e40360f742789a241360f380386a93f6cfda00560ef0f0860e15160eb36a9b7d839c37a07a60db3308b31835d20e47660c32848a1a6dba0b7202a0ab254885942ed22a42e609f3dc87b9821cb26258607f243a07d3d2cc9e30a8cd62e491d248a91b53cecf3a2c18f4981fca12286a07b2169b6d81dc80a21656c70378ab1588d1f2482544732883c604f892e51154ef0348445539c43e110802e2e984b551bcc4a6dc544781d8499480cc566de51ff00c82c5478c3ce51b4ff33fc91e141fd22a41d4de30f380a6307840d2fbd1d233649a33fa907d238c80e03589a2314887d1d2cbca014843a2f28052399830219446b300f8561171cdaa38843ff0f3a07e6cd96226b183fe15aa085100d22e42643ff5889ac681f9b360f3874a8289b6e0ff88e21c79b161719b66100840a006844610f8c4a181862a6dc9b262f682561ac86c66d385e26df8a1a39f8d9e47f85491ace07e1d2871e6c585c66d983ce100840a00684463159b7a329843e18a9b260259aa204f860623896226b1944642f8fea427849d171c74a23883fe17186b1100d6226b18c1a6dfa07e1d2a0a230188d682a9b366dc8e7e2f38b961c79b1623883fe6db807a20083ce110844602b80d26ab81462fb84026d9862a6c9825636780163768de23f64bef18196226b18c1a6dfa07e1d2a0a230188d682a9b366dc8e7e2f388e20ff86b26d9862a480471f0f3871d238e07e0f383c66c5871f1c5840a2e684a91c5c01a00784462e984ad171c3fe81f83ce1009b1612a84a62e6801e10244031b086d217143ff81fa0a26db83ce10183fe10045c76c985c66d346b35889ac681fa0a26db87166df8a1a2fb9b360f3871e025840a3018c126dc9b7639f88e21ac9b4e17192036c98d9e51191ff37690ba378d22a47f46b36b18a1a2fb9b361f38f0e37892023f890e680386b1238cb961d283ce830471f588a07e1d2a0a26cd83ce1c786061829b261719b4e53b8c12102801a10f471f6a896226b1a07e8289b6e1c59b7e2868bee6cd88e21719b4e1f394ee0d8a0d61c7910a3fa92063788e7e3f7cd7a6dc48e36b19b7e286807a6c9825651190ba3f7902a83647175889ac681f9b360f38c1a102840602585d61789aa26c99b4e0d882561af860a1f3854242e8fde44087151d2e07e0f388e26df8c1a1d29b4e1788405511c2561504bd713a96c66c5474b81f9b021d28bd66c596226b194466a883620f39b6653996c7141850281e544781f88e2)) (q (ReplayFast.packedGroup 6 0xf687de3c287220d89ac609a910281e9b7d440ce7a3754b7f329a009182db4e6cd83fe6b985961829b0211490be418922e439829a0c18b7e13c9b7a82083fe6b985961f786ba3a1a1512dfdb4e6cd83fe6b9859611490be417922a2dfa00a83e9b7a30ba1512dfcca23299b76216cd5e6de460b6cd83fe6b99b4e16583da0ef885a11b9b72312a14a40e9aae6d9814613d87ce1b084924279096483922a41991021828b7e1c69aa201f80763bf84de6db9ac66dd8c023c28f0e6e09b7e3aa8daa1768e21216db360ff9ae6165829a0c190be418922e439885a0f6946e110803283f4c9b32984fe0518499216db360ff9ae6165860618a86aa1f39b650a6c85a6c58c9a6c0829a034a16283a885a6c584d684f813e6a8616351b9b4d857c0d251b611f0f6856551bd46e6cd83fe6b9859642f905e48a90960f6844610f8c5618aa11d852cc4a53b546f6cd83da0ff9ae611b946e11160eb2169b163269b020a683da83a9b6613e9b7a31594ed83acc9a6c0829a03483da18a843d0a6cc9a6c0885a6c59aae0a684f613fa14a6d9429b2169b160518c9a6c09b360ff9ae60efa13e6d385960a6a0ea42f905e48a90961268ca6852db7a315903942fc3fe6b983be42f60eb0ff9ae60ef9b661b084924279096483922a419860a0f99aa22fa84de6dd429b6cd83fe6b9a13e6d385963269b020a6885a6c583da0ef846e6dc8c4a40e9b661f386c2124909e425920e48a9066440860a2df871a6a8807e1379b6e6dd880a3008f0e83a8bc984fcc9a6c0885a6c59b360ff9ae60ef84da13594566dd9aa218a87ee2fa8ca201b849a427920e41983f20fa8682197971d83cc56a16885a66b19b7e829cdaa830571302e84ee0ef971210b8b762e183e6858a0dd5c4c3be41d907a48a922e417909a0f98b7a83754470ff9ae611483be6d984ea18494566d3859684f922a41790bf0f990be0f88bea6df94466dd54570ff9ae60ef84da1359b768529aa1326db360ff9ae6114885a6c583da0ef851e51597126de8d6e6e08c9a13684d66dd9aa22fa806e0fa906248b90e683c87e680386ae09a85ca169a0a5326db826cd83fe6b99b4e81b8596326a1533599b715c4db360ff9ae611483be32984f230ca00a10a922a41e905e48b909a126800604f8b7e6a885961359b4d515c51e854945635b9b79515db360ff9ae6114885a6c583be32984f2802922a417971251587da1969b4e0f984da2fa9b755c4db360ff9ae60ef866219ba00e0f99712176a15d854db8214786066cd83fe6b9845283c866219fa00e848c26a0f683fe6b985661558d9a36a85ca6df9b4e2fc90be3c1906a5888dd583cdb361f994851abdb360f686ae1aa8e7a8039b7e81fc26a81ec5da8224c9b0ef8bde3a183e61ab906248b90e50a6c85a6c59b360ff9ae60a69aa213784d66dd9b4e3269b02114a07a1818bb681f60df05184ee126607f0ff9ae60ef8bea6cd85960f9906648391da418922e43983da1f686aa803826a15885da6df8f0e809607b3269b020a69aa21379b76135a079802c4f2802607b0ff9ae60ef9b366d38bea16584520f9906a47c90362ed83da159825209a8ca9802cc3283e4cab0ff9ae66b180766cd8596803a151326db360ff9ae60a69aa21359b4e16584de6dd8bea3268ba62169b160ef8caa0fca08e01580066b1826a40e9b661f386c2127909648a91021c68f0e6df85da0ad503b0f6862a1104cab1359b4e417922a4258caa2e983da05194ee6ab4cab32683fe6b983be12786c240e9b650a6cc9a2169b166cd83fe6b983be01b813e0a69b761368caa6d39b7a1658b7e417922a425849a80284f26d99b0240ec62a8484b7f6cd83fe6b983be0fc83e22f784526dc8b7e6c0501b6ab94ee6c0429b21683fe05c8cce139829a40e8bb60f68562172901940ec26a406c3566b1429b0ff81722168cce1399ae62fa806e2ed9b360f683be4068a1281e8562094826a6b185a240e829981eca120ff9ae601b83be15a85ca0fc9ac641a91f240da0dd406c3fe05c885a33384e66b98bea6c5813e01b8c9a2ee8bb62e69b360f683be406892e81e9b6e00880a26b185a20fc905e419906a48a920e47c907642591da40d849a1588566173a07e6dea0266df8f02820cd6e6e0607f6cd83fe6b99ac616884fa8209b65406c3fe6b98bea01b8c9a2ed8b9a0ef818a404901a48391ae41991de0fc8ce215a85a63bf8e2e6df485b6cd83da0ff9ae60ef84be13184c26d39b766a885962fa806e0fc906641a920e47c91da40da16e6b1836221684a2159803e008804e09484b60a68b9a3268a12336a07b243892e81e485b0d883fe6b983be2fa806e6cd85960fc906a47c920a419920e40483da2e78bb62f08d9a36a84b66df801e04d8f0e377a07e06244a318184c26a884be6d39ac60d883fe6b983be1319b762fa806e6cd85960fc90664839012417922a41d83da62898a683c801e011813612886b20628602243892e6db8c1621688522f28a2a3098e6621a88de) (ReplayFast.packedGroup 6 0x6cd844a39e9b7e36aa07e159825232a444b1249b4e1ac90be417922a418922e41d829a6c581ba6e090e684885610a6c6b2112829a0f683fe6b983be12984aa00f815e2ed8cbe159a04e6ab9b7a1819b0214280ba10941bb11287f61ac84926d390be419920e476905e48a909606e9aa20a683fe6b983be04fa12635b860a6df9b7a81f8ca66b1849e0d886f653a460b0ff9ae635fa1026dd4493112829a1fb84921728735124c3fe6b983be6b1860a6e086ba6dda08e418922e470844a1fb86b20a68d8a6dc86b612446bb11287ee0a68bd5182c44a1fb829a1cd86b26cd85ce1829b7e4188e7a48b90e6158db3680387e61ae41bb0f6829a1128b7e6c584a21ac83fe6b981ba6de87a20529aae5c49b0218a856106ec44a0f6829a2df9b1606e9b4e1fb84a21ac83fe6b987ce6c097126ab885b08b85291f3c44a0f6829a2df9b1606e9b4e1fb84a21ac83fe6b983be18a944631587ba6dc844e3dc8bde1ad80326e083e6848856641a9ac62e78d9a36a91f26df920a3758dda3c08fe26dd47a30f6829a2df9b1606e9b4e12886b20ff9ae60ef87a26ab8c9a13f909e5a9920e41986091e8c29a08b87a200681a51e8c44a0f6829a2df9b1606e9b4e1fb822e32984a21ac83fe6b983be07b896e1e89b762fa83e6417922a479a00a6c0862a1ee8f4e34b8c2611347a311287ee0a69b3635f8d7a6e09b721f98e865b096e61738eb906ec1ba6dd86b212890be417922a1e88d5e6de8ca6802a15e6c047a306e9b761ac84a242f905e48a90960ff9ae60ef9aae3268859158c3da84641bb1ac84a242f905e48a909611283da0ff9ae60ef8ca206e802e04d814a158849906ec29a06e8ca20ff9ae62fa86b212890be419920e476844a0a6890e3388f0a3c39b826df87f681f944d1acc44a6cd83fe6b9845211b9b025119b71158daae13f84ee6de9b02315862a11341bb06d80926b1a00e0c8835a50241b306c801e06e450f2b8832d124c3fe6b98bde35b8c7230a9b79112c44a6d9829a6cd83da0ff9ae60ef850e114846e1ac9b026dc9b168529aae13d81461589b4e1f386c2512849219d909a48b910e1e845636cd83fe6b9846e6dc85628454bd73ca8741143db661439b160a683da4068bd613e8fde4809b01406c29a5864fdf2f584f6406450f1439b65182c3fe6b983be17385ca6df9ac62fc80760fb450f0a683da58684a612a8bd600b8ba61119b01112c4a26d9860a6d3844a6c5850e1acc29a6cd83da0ff86b26b9444b0f69b361f3829a0ff9ae60ef98a262986c2587845211b9b026dc8c4a8529aae13d8146124909a48b910e11286061e8444b58783da5b3844a19e803203780da5b685662b88db22ac450f42f906248b90e614346b311484aa6c08ba6515460b6cd83fe6b9860a6dd86b211b8fdd1acdb360a686b26e084a20f6832209a85ca81f85566df82ee80a8e7a59146b31fe8f2a1ce85ca0c8460b1289b660ff9ae60ef8bea1829b7215886b243a91f241a83e5158c3fe6b98bea33384a20a69b360f683be1149b02312a14a6ab94566c58ca205184f6126909e48390660fca08e015807e6b19b6e09a85ca81f85620b187361d18db628d87fa3cd5457129802e11146b31829b720c184a26d99b360f6945618186121ac9b01143c3061289b660a69b360f698a612984aa00b801e00f80460578bb632f85666ab9b7a18182ee14386aa80796aa1d6958d515c7d61aa4b7f05484a5182db360ff9ae611b8bea0c184a20ef83e6418922e439860a0c846b76cd8e8639f9b826df85ce3c98739182db360ff9ae611b84a20f6826a172a07e1559b7e1818e7e1ad44a36cd83fe83c9ae50a6db360ff9ae60ef829a0c184a212f84da1359b166dd9aa22fa8ca201b813e1829b7211b83ea417906248a922e42590e6126849e2df9b661de875683c86a92dfc4a212f9b161359aa20ff9ae60ef84da6dd806e2fa9b361829b7211b83ea419920e47687ee2dfa0263bf873d2dfc29a12884be6c584d66a883fe6b983be1369b7601b8bea6cd860a6dc846e0fa87ee419920e476906248b91c2439830615a85ce6df8e7e1ad86068098c721ee8f0230aa1326e0460b12884be6c584d66a883fe6b9806e1369b762fa9b360ef860a5119b0211483ea417922a2df8d666de54470f6862a1accc4a110460b12884be6c59b360f69b6651194566c084f651b44a36cd83fe6b983be6d385961829b1613184c26dd9aa22fa806e0fc906648391da1ac9b7a32784a281e9b7d128cdaa0ff9ae60ef9b366d385961829b161319b762fa84c26a8806e0fc906a47c90360a683060f6a07e6b184a20d88292094856581fc3da81f546f8529aad1acc60a6c584c66dd84c26a88cbe51ba0821ac9b7d83acc1638860830ff9ae60ef9b366d385962fa806e0fc906648391da81ecf0e335546f1829b166d384c66dd84c26a88b8e51ba0811accdaa1829b160f684b600f86b215985da128546f0ff9ae60ef9b361658bea01b83f241a91f24829066483910a))) (q (q (ReplayFast.packedGroup 6 0xa9a16151bcb7251b48af22b8ab1439cdd243960d733691338359131893c11a0b9a045439c9fe2d38712439624b4629241439cf120a390e5891ce4a88dcebe3b18dee406622b85b8e95075c1d6076805185dcaca2d3a175887c67a38f8e91886d2163a261bf0aca181816e05a1fa618f36687e9451cef23bb8bc91cdcb0a2cb8f45042d6e21cd810a2b8a1c544fd21e4514d5b3f18d5a3ae410b5b88736042a1c64b692e288d410b5b8a1c65b887365b58fc60ec915e4ea970a3b7875e4b892da88a96f25c282e658996b634a913e394a02a3b18ebe53a810a320a07e863513f5ad970a2d88b721ee96d20e28e4210681be86a8f612adce0286f47375b8873688796265b88736886a1c63ec8eea2a18a7e3e08d523488ab62b596ea5c092da4b896fe5bc8c6e2d7886289196ee26f88ea206897a44f8895891cfb23ba8b5a895621b886a21f2b7a1c5412d126412621b89196e91cdd6e287196e245796e21cd82e60eca1724ea515f0e695951cdd6ea8928fb23ba8b6e58996e20e683b256593aa5c082e6182915e1a78c6e5bc87365bb89be8938e5e887a2191cdcfb23ba8b5a34194463cd87361798329887c2e64b892da08e837e0d2834e887621b5b492da589a21a5ad624f3ec96f23ba860a5b492e24b68b6e5898f8235296b6110841a8938d7289489be5bba25734194463cd873637d8e165a962533599e6d893cafe2c28ab20df80d621f624b5ba96265b8a2475b597025c28c6e2b18fa21a7a24338e8ede1d7924b3a692124938b624928f5588fce5288ece023af50f33b78b621e08e423d5505741590f188dcfc62b88e4a5b08ebd88cce523b1622f3b7878283c622b0b98b72077837e0d2834e858a029889c67a38f8e99888cc6e03b881a227621f8588331820cad6820460b2dc87b2182621b110841a78e515f2dc8d520778f822a9a04d44fd15e44f419b0668051288c9fe288621721888996dbcad26db62130f385f1883cec63118ab1882cfae881ce4a3af61bf3f1a1bd87dc5f287d85f53fbc01646b8fed820ce1a8204a472808b56291620382888d5356cd5a3ce61ff11d9af587ec9fe09e8a2587dc09e1025b372199b35462d1b2462515f493915d87cc79686c61ef3ad9ac640661eb18890d24455b6f2809b6d879c9fe2af828e3738b4228958a328098a11acca021ac61e331b8ac603b88622718899877c41a5ad61db2a28aae3af61d72d68d063cd61d33938c823ad61cf2d68f3528fc83a28f61cb2db8fae3928f8586fcf3a86f8ebd6dbcdfe6db61c70eb9451870de5a2499bad820ca022d5a08186dc2e62dc837e0cc832a075a1b586fccfe33a9b6586ecb5a3d061b70a8a16186cc41a18861af276a03986ac51649690b347e90b1869ca0282052373a486471919235868d10e446619f85b8e9185dc9fe0a0a175866cb563d1619723d8b31864cb2a259618f111864d191d23a48546431908aae191618b3b58dc6861c6fe3c460fb398a0f9860c2ee85fcad60ca60fb2db8fb683e617b27fa1773708a25265c99607c561b2c28afa5866173046a04585bcc7e4856163044810a0145b7f0cc832a0219b7d857ce3a41961532b7832984fc61e84cc6de849d0d6848d23a43c611b27f881a28750d349390d1845d44a4845193218924e4648a75841ce563978bc9291cad629151234499121840d25a45ad1fa45a60ff27b896183eceea3e1601738f866680560f314c8335820c2b2291607b053805181bceee3cf604f27889b1807ce523af600f3228bca802ccea3bc8f356dfcb721e99b7e02f83896dfcb721e9961e1ad834a0145b6f2d58a45436d21e4365b673938e462f24d9b3669249481d20e4815b3735489a56c5cb6e1eb8f862cb83816c0cefa3bd8bc96b1ca0a3bd8db96abca022d48a45629ca0229158a320b8a3d5c4ca0228f413309a855504bc12e0068131406cc8a40656e737b8e0a2f256c33ee8e4a2db8de637e8eea5b056db3b586f63c456cf14c9efd5b0cf825a9cd423528bc9591cae20ca561f2dc87a6586c2fe0e054eb2b88fe151bc34e075837d2f5c70a2f5545709e85ed513cada3248ec545fd05645f544b4939249511cb5a3418f41482c70e2f552032d88e421da8f55460c866237510f48e9235439d23e41d8a2542fc532170509b45f923a45050972b8904141dd21e46050672d88ed23e78bd63d59236415d23a49450430b9832940fcc3e3e0501b3928b6e3208bca3be8d423e04fe30bb83293f7ca023818cb62f24f733798dfa2f24f2b46c90553b2d23a4104d9b493911532ac2ee39886492f5cf9e2efced23c447cf39287a338386bb2b48ebd1adc34e0e043eb01f83e91accb5220b8a411abcc5e3168ab1182ce623e145670f48c5e3b245632ef8ba60318445128d1b240f449306ea1066c9444b08b81a50a6c61230ca17506ec4a21ac84926d390be417906248a922e41d90e60a69b1606e9b8281b844a18186ad112c6b20f684926d390be417922a41d829a6c581ba6e0906a47c9036) (ReplayFast.packedGroup 6 0x2db87c58ede24a2ef5c7f0709c7d862ced28458f55849ce3a38f97d9433d18a43350bf1bf90bd48dd236862461f14c8782390a22e849861d8ecc86627688dd8ebc2ee81163ab3858f398e9cd062fb42cb2d68d0625542bf0b280220af63a33708e918a1ce4a3e1a2863e3639f20c8d02255639b05780518e5cbfa3ce50e73b490e5414d05226163933b7878a3d5638f27589ad89cc0c689c638b2048b318e1cd522696187374a1858e0ce523efa3721ea8ec63e18f8e3828c3e6c0637f6c08f818dec096104637738e8e918dccfbe88161873b5a1858dbd13a41c636b0d381e20df636721f8ab18d8c28e748616f85b8e898d7cbaa3885247305884943fc6de43f92458d6cda638863570ba81258cbcb5637fa32d8d4c14a069634f21989a58d2c2ee0cc634751b920d33accfe33a634323a91958cfc09a213633b2ca89618cdc09a8cccc16215632f2b8a28d8cac86225e63272158c0e258628f3f1a28d8c8c0d2113603731ba2252fbc9d680d4b932e48bed8c7cfba3928ec5486ce4a4864faf3eb8eea8c6ce4a3e06317390a2a58c4cc1e81d630f2ab83318c2c2e60cc63071ec83818c0cb263d1619f8678a258b2e2ca49662c3276a2c18bfc2fe39887b219262fb2c98965048c08e04862f739887b23e462f302f81218bbc0320ad505345a905187ecdbe87e62eb29c8e918b9caa63b162e302380822574553396855236e62df2f2a2db2408d4626962d7494910e83762d33278bd231da2cf33691af46b91c18b2d16a26062c72ea8e1d227c89e426d09a28762c321989a9874e1d24518f3d8afc8fe256522b0c092298aed0d280562b7261a1023d662b3099837d8abc2f201462ab38ea2a73b48f558a8d1a631c626b3058851895e16e2874e3323d89a5389ce322e78e25894cbde80062470bc82751b3c6ce465519f3ba8f893fbcfee46762373b78f55888ce623e161f33008851837cb4e3b587023c4606b81a8e89823c0a6307841181aca6a225604f354a0133ba8f81803e26a3e0497b23a89796cdce523b054e721988cd493c0860238a4148ec30248bc0ca2ac522b0bd8051487cc828034fdf37a8fdd486cfba88d520f2b5a251482cae289151fb2aea22147dce4287c501b3ee901947cc65a80451e716da255475c9da6cd51cf2daa04d0facbf60fa51bb2d3920946dc3d65394cf32f48cf12dfc4c22df502f0f5902d12cc3d612c51b30f0a0dd1a9c69e1a95127119a0691c5c3d61c544ab0f484a9209c3be823454b2b5a041109c3c210943cb0f28549151c3ca15145430f2854110bc3c210b44370f0843510ac3c210a449b0f18499127c3c612744970f18495200c802209482b20088290f9c3be0f943f30ef83f125fcb5e25f4a2727f8a25287c9fe2874f572d88f550dccb660dc4f5b2d88f593d8cb623d8498b2d78989261cb5e261497b2d78979260cb5e26043ef0ef83ed0f8c3be0f850ff44990fd466d1b2466514f46c914d411d1b24114017483801540cd20e40c512f48b912d418d22e41851af48b91d5456d1fa456509347e909129dd21e29d508f487908d46ad21e48650cb48790c9454d23a45450c748e90c5465d24e46550ef49390ed444d11247d51a744491cd44ed11244e4fe746b8fe545dd1ae45d505b46b9059408d1ae408500346b900143ad1f243a503747c90352e4d22a2e448f348a88f13f6d22a3f651a348a91e52e4d1b62e4519f46e8b912bdd1a62bd519b46a8af5465d19e2bd51534688af529dd19629d514f4668a7523cd14e23c4fe745488f1005cfe6005629f30b84330f084318a6c03e82a58a32b38b5262862970b983813d7cb623d74a3f2d58a3d40fcb6e40f62332b8a2311adcb721ad41330f68131326c3c6326616b0f5a16953bc3d253b60630f5a06150bcc1a50b608b0f6a08980cc3da80c602f0f5a02d104c3ce104440f0f3840d212c80a2124857202885536eca0a36e42772838275101c3ce101440b0f38409113c3d211344a70f584a5111c3d211144430f4844110fc3d210f4a4f2808a4d290ca022904a4b2808a49213c80a2134853202885126acb6a26a487f203887d12dc3d612d5b270f584a912bc3d612b49af2da89ad269cb6a26949b32da89b126dcb6a26d4f932db8f913e0cb6e3e04f8b2db8f896b9c3fe6b941bb06e9b25157c3da15745570f68555156c3da15660070f6a0058a4c2ee80a438b2dc83890dfcb720df43832dc83813e1cb6e3e14f8f2db8f8d872ceea87260fb1eaa0f96b1ce566b14cb30f58cb1852c3d2852471f12e871d888c9ca888628f3af8eba8748e46803628b2b68c923b062873be8ef6352901a8a0d6e63ae438f2dc838d7d5df722869f5589fc86a2ac49df21989de237627b23d896189dcc923ad43872dc8385845e1163a46273020811d586c7b2586626f0b4862128fca023848a3d40fce5e40f626b3848df25a94ceb33aa105899cc4232562632ab8329897cb6a2198ab1896cf963b48f123248dbe3b0625716a85ba76d62530ca8332)) (q (ReplayFast.packedGroup 6 0x6578f2f11b846a697a51a62747c314786ce2db8b721f0871a4df87d3685995e114846e11aa51d1c6c51e1f484ba13384d24df9a3268599c21f68a9e29f8a9a2a898de04f9a623289a3215a975267d86c61c68f2e12757532a78a7e2a68aa26379a322c48afa17585d23d199320d8954d4dfcb6e2dc87764dfa4f25d458f3315844162dda2a11b846a6a2a51a62d588364098f211b846a645a51a62058f763d850a13c98fd63dd8f613f997557aca9e2a8865156ec0d210f537f4df877757a87754dfcb6e2dc9752575879e5fa47d34df86ce2da8a9e2a88b72147852207c990a1f4991a3c38f0a64899263629916640847611b846262098f263d80c6175843e93086491f4cb722da852207c990a14784c6357a4c263f990e94087d25d4537f1479a5a93195ba68c85222da8b724df86f656b974207193b1696e4c656e9a322da8b6e69699c213f84ee699998a8178d6e9329a61696da3215a8a9a2a78aa229f84ba13184c26579a626378bea3c2806e69b83f23648d6e41c9a5a6998ff2249973b3278cd956ed5ba1478b725ce8772604c78a1e795d55cecb6e2dc973a57a95f15cecb6a2db876e073981156ec77614797511ddcb6e2dc95ba5ce877656a55bb2db8b721d6875e56e602325ca021947e51e662652b56c97460e69509949cf9e5d858ab3e69759621d88611d846a658588762a846e6216523021812593fcc4a93f5957655996d62cd8b262659ab0318445659d9aa68359576558f0a659651f110843e31280c662a58bb031843d62cd8b23c298b9946c0c6689cc4a11159ab6898f0a68b598766199aa3c299a1945cb122bea3cd944cf9a5a446cf14786cd943c20202c80f5940c4fa13d991d1b3e50259b46cb1b286cd942c3b24e065070e9839a4dc65032dca4f656164ff111803a2f264fb014843a19364f70e694d95d4cb6e2dc972a56b878e5d464f31e1878a57c64ef031a4eb3158445939cb6a2dc823207c64e313d814612655eb2db8b721dc876e1d595e9937c0b610c64db3e99875935c0be07b64d330a8c75933c1fe06a64af02e850a92b64cb3c29a6d931c51e93064bb327a4b9930cb6e2dc87bd92fc0c601464bb3c28cd592dc22e07c64b30c480f592bcc3210b572f1ef86494dfcb6a2dc95aa5cb81c64eb53634df83924d864ab057a02d929cec63af8c825b96457383a455928d1a6422649f561943e0e79399926c30a501649731594ed924c06e0f841fb2da8b7205780d207e648f2b88ec55f7c59a1689de5564c78a1e79591186c28e5f746171868a72185412b2b68ae204a417f01c880282c817d922c06280064872faa47e920e096336647f01ba001737e47e73785ae767647f160857e726647b3f2a23991dcd2a3d65ceb73a9d0276f858a7ba6423020822a9085ceb91d9cea1689da991dc57215d9ca591cdd3e78085a27d9646f2b48b5637f971191acd4e21c89a58aacf9a8aa64672308c020238855915cae20ac9aae9158a49056c26605680513d2cbd23d2646338f8c6e3a5645f2b581120ab8325916cd9e83b645739482ee3b0832e914c08e30088c221463eb106879678d5b3b582a3ea55c5b0731b96256badb067709d6a1179ae96c1db3a114846a6c15b3b6ce845678f644f2d58b5a81d644b3038c163ce644700881a9910c08604a643f180a43b09aa11d90dc22e09189a9906cc1210244073068405711cfb61ff872e5b59c461cb872a83e96d214c96c98c8d79a5fc85325f45c473ed872e3ba8f8a711a1cb32f9b25711dc461cba1ca5c05f2700f82c5711e0fa1ca8fb6906872e3ba8f8a7c99c45053c14e81281a5711dee67a096b613a84f6789a3227115f275b286665b45f237c89f2676b85aa7255f2716985a273b5f237bd9cde16e9d9d7bbdeee7be9f2a39f9f257bbe4367c88e7a7bb64373a18e767bd622b373a22990cc0920b1642f009802a8416323315a32188dce3a88d642b07981e20146427026a42305281a9907c09e0298a41803cf428038f3d906c55a36d8db23e16417451a359904c01a06a640f24180511accace1ac604b024809a29041d78fc81d5803ceea33aa00d075c1d60bee3f20e283860bea049902e1063e364073b58f11900c14a07b63ff31da3fb46990718fdcb2625563f30d282f20e0636f8db8801891c34a89163ef0d186fe3b597b18fac39252763e72d6a3e33468f418f7e1e60a386fa14c85c18f6cc7603ea3d740091c9415e22e41590f18f4c34a2cc498323a89818f3cd0a3d062af0bea2ad5ecc5321dfa1325ec63cb1eb8f85464cb5e464622b2afa22a28957b30b697b1749c5321df86fe7bf505307390520dc57df3749d255ecc77e80550cf28985c343385c15e5e092404523737192355cdcdc637097955c9cbaa38a44130278c1a1044c47311879e1e295c5311d5a61e397191e6cc461e0879a56a55b756d97b25f7878a5c955b731197361df95b5311c7921de879657a4c433118c422ac63c7451a3972ffa3958f0c5324f163bf077837d8eecb72) (ReplayFast.packedGroup 6 0x94bc09e103643f90f85f1947c14a07a61f310f844203686ad05ac16a12d48b722da1f185ecabe85e498f2638b31940c0be04764ff1eaa22193ccc1a13392d1939c30a74664c719086520bda0a992dcc16026a07518bc63218b8ab1918ce623e3645b306840d906e41a1e3879e5cc641b5fe87865d8640f21d89b58c1cc6e59662732da88662f359d331b8b3a20699d125aca8625a62371e3a235898cd523ba8f8233a8f41895c0c604960b749383257f6c6463a35f1f1c28dc63c457837c78dc637097817c7d78e373981d785c80e2818ab1674cabe6745dc794194bd09dc2e209d5a9729e8a960ca5a8b2a1a261699c81a31b9fd9697c3da0f4864d68cca92282a0aa1935a2b02f80820495a1f7b39f1e1b19fb1683d9863b786ee14c909b494a1221b74e9f27f8b3a45441072b18b462068dc24268895040c10200081053a3ce8e2948e9d67ace3a2d18dc61c29065677cf5e8408981674e2563a759c318085ee36aa11d66dc2ea0438325669c3b64dc59a350883a64d459970f4a4fd5f7c67a91857b30d197b1482cfba4824f2f0e68f2d3f9c57a91642f30bc837d311c5aa5f7479b3118f4e1e648072018fe523cc80623c59873e89985651cb6e651591f1ca991d2bccc162bc46db3b486d9664c08a82e598b0bfa305475cb6e47543eb0ef83e940bc4c640b441317a841128fcace28f59873b7875e65ace3a3d549b326c89ae21da40d659ce5e3959b025a98f892f3ca022f3595703288a621f594f0b9833251ba161651ca062038ae23928ab1649df3e6f0892e7cc591f3f2991b3808f39645d916646859e16c9dc5646df3e7f185a677759177dc9e161659fc5643d2524438bbd642ce4a3efa48d640c80a2f08ba22b58a425c482b238858f72b8a371638c31a2ac58d77c89d0a15c9ca962fcb2e3d058b714692e10b2d2ba0e59289069c02a01181a606d89ee0b258b34a883aa4ae56f739896f5627c9d60b2c80a20482c9623c9e261f588720288122d68d06259587f204880e8e1580f34287323ce575327c811d5c3cad229056fb2b88a062038e525bdc2ee2ac56df0bf86515afc3ae4ae56b368792b912cc41a789415305484b1539cfba8c6520327694e52bcca3a21546db3e792011b5c6da2bc86d55aacb6a2dc95965bc81ce5ad55eb0e594f5566d4520e494f5564c01a00b81ad502c09a303a0b51f4d3da60086cf27297fd07ec7d207e86ce502a41a564a2725668d5e6478d7a64999022da8a9e2db8a7e6458ec63a1975a61c8d2a615559b649990a2c48afa3d0991a3c29705564c6ce2a88a7e57a959262f98d6939959a61f55eb2a88a7e6429a0e939989a566c3320c49451564c6ce0d794f5502caa229f9a32685990e939a27262798e20cc835e50253a714993fd07ec1fa45786ce5b893a61fd96b606f8b6a2a78b6e29f959256684fe63d99b667a95ea3b199d23a196f634a970d57acc4a5688446589994e031846a623559b67784ee669959a568996a62d9625568cc4a301840a0068445566da2a6a58b6a2a78b7229f9a8a3b18e865bd81ce56655933578d723599626568959213b99b611899d1568d94693b9885564cafa2c48f4282895926689986665975266455932da8b6e56853a71b3915e5b881fa2da8b6e670959265793a613f84ee699998a568cc561118d560069a5d4e9cb6a2dc93a5564c6ce45796e22da8b720f795924e9d6b256381c614993a5564c6ce2da8b6e13f84ee699998a3158d66355962615898851f4c6ce2db8b721f4958e5af878e5aa47d31b38b6e2dc87d256495a11f4c6ce2db879e1e196dd07ec1fa1b387d257a84a66c9802e2e984451f4c1fa1b3980e58996fa1f4580f1b3959d5becb6e2dc96d25ad87921e595a15aecd2a603559f1299b260079a5d07ed15e1b3a4b607e87f65b841fb931871e1b38b122be8f4207e9956589996611a98b21589b2507ee4c61c781fa1b38b6a2dc96265ae959e5be81ce62064cb05784a5931c6ce931801e12964c72bea41a2c4a4b63d086ce589a4c65c19966655845266164c71b3840a2e69b2592dc6ce40b641b2db8b721fd87bd89ccb6a2dca4b5502c3125024b7f0f58b7d817ccca2f25a1f0e692c5449c3c2449599b08fa27165fc0c604759632e984ad654e3fa31c5947654994665884526665947118846e651595365f9a1e1169951698c0969065a5f2e68409696cc064b459770eb9421457c6ce2dc915e53d59333128441648cc06624c08a1025887621989265458ff41b900203d5893624847268758df03e900241b58133628ec15d4cb0e2be89ba247895661255f323281253cbc39252147c3312844d1ddcc4a031844d1c6cca212646cf1b38a9e2db8aa22dc871a1c987be1dd87c268584ca1f4995e3cb86511ddcb722db871a1c987be15a8a9a2a78aa229f97461dd84be13284d613699c265798de698813e328806e126909e8248bea0fc47c32dc87766048b6e2dc95f21e197e91c6c51e93087c214786ce2a78aa21c686524df9a16)))) (q (q (q (ReplayFast.packedGroup 6 0x981ad9aac5da8014e232ff8ea638866a700c803e07b66a3155813209b83259a7c2660d4669b05784b59a5c15a0e05b170b98fbe3929b159a4db169a3ca86056668b2b8815b0cc832a02f808605666870228c061034a6f29b86219a0ca0e28082c582dcad60aba0b599fcdaa15643470d182da1df837199eceea3ec860994bc5ea94b667702c805a08080f999ccbd230b889231d666f2f69126200912e41e666b3708e95869cad68695ef799a9dae7c385967bd666b99a9de615c9f4599ac56e15f9dc9999c65e106853278966631e987fd977ce4e3918bca3dca5dd997cd523eb665b2b88ebd5c3ce2e5c38e21995c06a0d88179994c13a0605c9b7268592772664f1aba365992ccc26c9591b1cc9919991cb563ba8f35753dd4e7df85a278766432808a0a38b663f1eea62d86cce3e19ea1b198ece623e4663739884b63308f8198ccaaa0df662f0b9838998ac05a2f4892e989c88e200662373d9d0a16c9c99987cae20bba61b8a494ea394a232807a07e946864d86de1b60d2994d419ca52419661766a8331984cd663e052fb4bea60f0bb8e526975a2b3f1944d669c3ae66957df2b197dd66dc22a68a4cc72b799b50bcc34a0bc416b3318169053ca02053521f3f1921d8a1cfba8a1489f2ae889d982c8fa33266032b4a601981cdaa38b66033f28dfe80762e72a0a2e597fcd5296265fb919808e2158c163b04d773b08d8635d895d97dcd0e279896197cc86a23346871a186625f165ef3b48f1597aca0e282855d881cfba88165e73b48f59903c8f690365e358b81ce59a625b5138ada8965aaf2b49aad977cc8a3ae658b2da88f6275a58a38c4dcb3728fed976cc8e9765b6b0809b695e9c7865e965db3218bc9975cd0e258895e23e816a37884e5277c9de37d8bca38589dd8e2ca068e265d3354a38d973cd062798955972c8f626b65c73468f458c0c95e2588a3a8c065c32838a0a84765bf23d89d6258638f23da38d865cb6a86548472118a4196edfb23c39fed96dd12e470489b03b8899274c8f6274a34d8e1ce621ea8f8d79bc8f6275a38577dc8f64755b736dc9df61159e6d85be16e289657325da59181eca960baa07993dc8722ac63a331b86923a6630f0b882a20c95a0f3ba8fb251159d30a08a25659d9663e1525f303a075492c09e0b14af32fa83e51dbc0a22bc47671d9876d422ca868c34cf7444908925de4f60e68cf61a7897631b8ac655e924a54d4cf70e6a3a21a7897631b888239b8fb233d9516674925e7db59d32d58b5a55a955a37399d1497cfb23ba903e3258cfe2ff8f3533de3a23ec869e25d8c6e39b9f6e3ec8eea220903e325a39629dc73253d49df1548cf63d140ab2b782ae02a46570f683d2195497796da3a22d9a5ba0468ade96f83461d6a5720e6957a38e8ede6619252495925e46a8f2a96b952a0b686726838372545a08255a89fe2af8a763a6885e31989de237956627a89763a7955995ce5b696e836a96ba3a285c8aae95c65bf0e6953596ec39a55565b70e88f2e506543750981ce50d65b3912a075866ce1a86661d73ec8eea87565af0bba17196ac1720d963a38e8a59186cc2da1e4a1b1969c0920ae659f0b68371964c5225b84e8f1a48e8d95ec0be01463a33f8a57980dcabe8e84fe33f8839a54a876619c839a80d87ea868c6f654d60370e694da0b6876619c8e3e44590d2188841a54256db2b1a0353f8e1a2963a1be0e696da3f88ade55a955637094da54d869e31b875a1bda5915b6e59e55a90762cf8dc248f96da54d65a301883ed8c9e326256659f09ea17a55a659b37096d9965c9ee25760cb060971b8328cd91dbc76e5c6658346690f9907caaa0cc483f03481e902ac83e493a04a90780a98cac9be8ca617b2cfa1793a3cc6e3a361a3960839a8689575962ca8e2cc61a3868a589964e05a3a3658b39b8e261c28dc61a287ca1cf9f45868e58e1c28dc61a2a1a2962a50627b839a54d94da1d6a05a3a38c6631b955620b811a235658f0e8839a506658b0e69559961ce262c98b068d68842302895554fc70654f62eb295a2e9868e5820e6868a54d95761d686f63b58b4683ae1a27c758a7290a0ea62965830e69515956ca56956657f0e89419854c27a854657b0e69575958c81a2af8b3a287573795897365e7627f399a27d95dc69e19c965181acac681a65733ba8fb21ed8f85868e1a21fa656f31b97fd95acede5ec65671a787e9958c56a5cd8dce619515b3858df62f24933456893181aca1e4618c7e452921681a49372708935957ca62454655b46aa2e9955df8e24b9be1954c4c27a4612f203a12d4e5d396370939d953ce623e057eb3b48ed65fa4e9338f86723a4654b23a8e9d951cdc23c463cf3ba8fb28f36543025a4598d7cb968d7653f7d185ae7725cdf7379db67b8858a73d47c71f187fd867cabe8674d6b26d8d6a26a653b052a5395f3e3ee5f3653b02f81e994dc6521908e5a82a6313029a31194ccc6e03b9b852bdca762bd524b38e8ede1e39249) (ReplayFast.packedGroup 6 0x3ae473b2b48ec51a3d2e24b68e4a3bf8f961a38b962ea873a38b8ad24068ec51cee7f6514a7c24b892da8a187ae565a7f6566468f4b892da3e5a80258996b63e596ca101868e5b896d61ce87fe1ea96d211091e11cecefe1d1468f589a7f651496ca1a392e24b68e4a3bf8f961f2870a51396ea03c873a76da7567ce845a78c99aa6cb68033828dee6c096a68c667ff9889afd9fde7f63928f96923a7fb4b892da9d55e63181841a19785327989e259fde7d25b88f964b692e29a295969fd95eb57a93a99fde7d214996e19c7ce4a9c7a48d798cb6e63ca1f22c7a319478c41a14c86fe78a855a04c91e236a9cb675685ba79867e7106a7e59fcc10a53d61d391b8dfe2d5a44a87467ef4ea83aa53d656b1ba872a95a613384c8615397c44263c8e5e804656b5c296d695a96c90e1c38a0e18aae2cba3c99fac44256e843e2eb801a0be67e71de9e2d8e2d0f643686150d4c04601383528e267e32ea8c9588ac28e88a673b2cea7399f7c3aa4ea622b2d0a2299f6c92692156cf1d496cd9f5d7025c28f9a5c1600f2d58eea80367d33e997019f3d7063e797099f2cdea5a967c39f096e19f1d4529f0c3ae53d67bf5c28fa25c04c7b02c888e03ea3d631e66f315ea6f19eec94622d405f0c3805e03f504f30b904d928cc2a31d91be41f84f2449504f31da4a2413502730c89720748d3644490259edcad65c46353020823e8d4444b052844996de5b631e67b38288a499ebcace04b67ab5e0a5219e9c3ae54567a36628b2e8bd679f8ab8ab19e6ce62194498721889c626162b734aa2b59e5cede3d661ef392a1ed11ec41a11e618b3708e3a8624a233bb85510a0c282288497b84089798dccad2383a371674cb4267467933839aad9e3c02e06a49372d2817624d678b2b8a1b59e1c2e68ac83299e0cc023ad565f1e28d2a3b78f61562cada237557f55f87861e2958955fd57e1e7965d94bcc1a94b46430f683d219066272f6a6259dfcb8a10c677b086a4b19b7cc3232984f29b767777ab9e5613b9c6d9dce77275984666dc67730f784726dc676f3e88e3a3d75c8779d850a721676b2d4882e25567679c78d959d8dfce7ae84f2799619f373a19d857cb3e370a15d3f8cefe3f84ebf3948ae288c8ebe2ffa605992c2e20a89645968c03601081ed956cca283d62bb282a0a982cc0c69485617815a1e148dc2e60df4aeb3b58dc61c2868a14c8e3e5858aea7c7923648c8a568ae561738f86de84fa55a43d560705881ed580d6065858dd258056073718dce58155a71d9a0b2571875656960b31d4876256a581b82c81895bdcb6e5bd57830ba922d1d9c75a1d9572b5e0982e6068dd25e2571f2fca5a156bd72a56b877e5c7607b0bb82e61ed498f0b8a0790ddc37626361cb992a1ca3e0675f08b837d892cdc2837a24a85e675b7d29dea1149e658acc2e60cc994e08ca2b19d5cd669c74d4717a8d45988c46a1179d5994fde521149dd5479e622479a53d9d4c5b2767674f1619ef59d2e74a15e85a6768674b76d858e7b867470e4945d9d0c51e5ad673f1ea8e6232aa0323e1673b272a3ab206889d351c322147989133fccfe8ea4437351a34d002c00a12284359cdc062937a15a800599313299919cccbea91f672f39486499a4d4ea8a480860b1505321890519a2c7ae0b9a2969a4838979ae68a0e2509b14c909a43c4ceb33a8d5e8044ab71ca8ab569ada6a87c9e699caced61c083421b767271fb87fa7d44ab72b88ab5646cd0a3f19919296c60a2cb9989262d15245a8a5a262669736f85f998be69698b672303784459c7d01a3bd94e59c6ca0a2ac50ff3b590fe3c467170ba810e8114d033408bc92fecbfa3ae671306581a2014670f0bf838183de0f646c670b3928f8d817ca062828b1a2c7a05d9c1cc02215670301d85ae77966cf0bb8ade89f5de72fa9de5942cd0e25764bb159844e0368ab1779e4ba771e0960fc5daf230a6cd73bd75e5d68fa65d146cf1b393d952dd7fe27198093f8cfa63f845b716da50655183964f645b716da50a57b45b777194b5164c02e0078125160c5829c0a70616c857e73b45839c285827798592768458316085b676b670b7259c9e1619ca99c1e702738858e747670316e85ae1629f0d9bfd4023e693fd9bec02e007811d74bc07e01d9d2d9bdc23e020a0519bccd9e0f266ef2fc85ba01d83ed9bac14632681d240890a19b9cbde0fb66e311483ed9b7c42e00284999b6e42690888d19b5c2fe98e838f2cb838d9b4cf9e97b637f354a1068df66cf3008c9584bcade84b805204388d19b2c0a225666c71eb9c459b0c0be900415b1e982fe8a5834a056a5362a194ee1928baa82a62bf0ba81da0df40ab0468ade2d4882e1ac89ea02a88d20a9a12e064a2bd8d5c32a8d583219afd3520ec94859aed3be0ec978573cdcf2168858a7be5cf3743857273c66b709582918f0d3ca8f093bd668d9a252166b39aca6b672b858276c66b716b857e73c66b377a9d221629f119abdb622239f9d06bc042)) (q (ReplayFast.packedGroup 6 0x4c792ce31b80ee07b92ea0729ab162cc9e6343a7694a6cdc280d8646837527b4a692794aac7b29b5529b4a683aa4aa4f133c4910e88650470bf83890e3c7b218282fe0e34bbb07f93262ee80462eb803a9d081ca34a8d5607b844e70e41a741198b206958b76359f2215e858e72641a7069931a5acc5264a25047411928a62da18a6c5804e2f096b2181a11e41193262ee80462eb803a9d0844e07b8d560729c3a34a934570edc4e716860e70e618b41182cb0b292c5814c1268c25e177bd9e169d4a749785def6167a74962dc1a64c65887011803a0b981ee0e256b35ac93015afcfbe9c256b32f0804e2eb803a0bb96fa39494ea111864e82a85ca07e519b3f48ae239494ea985a052807504706998b64c64e9f2cb8f35069c1a65ac461f09ea695069d6be4c9a2124a8a1d24d18ede2dc96fa4c08ae20b99e1638d8b5e4ae8342069932223a8b4a3a792f688b865a43e861e29891993a7d4564cb8e9e4948f561b6933e6468141069d2ba0d086f23b7880a41192f651596464cb827a2d081a64cf8f9e1b692523b2910e0d98f160ec8172333a5964a241a764681a662150470d086f288b905643e8f9e411933e86298862d0828e96a62131d7934687492a187dc66a1fa61d30b99945862c80a4cfa46e4cb617f3838f2b2b58f29635df2263585761629dc9856cb1e2c48ab178fcc9e2fa98bf335a0969224d3f2c298bd34ed7621d597f92e1cd3a2e18d3d61cde3e61c5e978f18f4178fe4da60a5c572d597116f5dbd63a19c015bcd112429502732790255bbc09e177a0b9040c22622481015b1c4ba62456330ac86b124ecb5e23a919624e545b052a4129005427516942603a9631516c0e603b945957acf9a8aa8dc28b554570aca17d49bc6667d2526b49a880a91b526b2b4a1d1499e21287d523b3e6a189416cb5a8654fab48e924e0474a2337d8a213d8cb2a2554f2b0ac8a493a5c2b29e4493b4558939351c2e62adc7ba0e048f33908f5d1f1e15a922468f1eca461189de3e71584ee7a545c35b1a64d0eeca0e8f4434703b8c669ce42db37385c1056d5ea56541430509702877868e05696d25bb8f960b6959695a87c50b6d4f63e5a1de47896b605696d21a3970a5b587823b781425c08e424b696ee0b696ca1caa08233f96fe2af8b42589867a10683463d892524958c7e43683ba14b86150d1c15a5b48f9687791e25ad96ee1a3970a05097020b982da5b29626106867a82096fe2d08abe1ca8cfe5b583421e08ede4b68d2234a96f20d1a12231f83ba14b86de18590de42486260ca83222b780e25ba8c6e120462705696d20509702877962619e8b422af96ee1498f9609ea07e2898f3a39d835e3418d7a06c9bcd0eed45687d434705696d2050970287796ee3e591e2589867a82096fe2af872a33f868e5c28e424b69216435861614ba1f636f8d465f78e9617b96ea3198ade48089d232e42db5b496d61e0866614ca22e43d90da185841a589414387787ca1a3970a05696d23908b624b892da5bb8efe478830639ba28e2ad8faa53d96fe5b2926a499926e2d0828e27f89a241696d63b7878283c83421be90fa848904646692520d98f6205082da0ee81765ad965e34988f10b6cede1e08e4283ca1224948f6243e8f2a43d90da14c82da0d1861e189865e92b61df9fc96ed056d1e20bb868e3e5815a5b8a7be2b8a619515cdbe3519456289415b9f094f60568396565415b47882ee4b892da5bb8f961e987fe0e2872a05661b72d6a3a55bbd626a03868e478a7d62b88f96a0496ee996a01e3919a8a42296d2648a1b65b2a006197a1de790de42755858e78961b7478868e9f58f965bba65a6a2908a021a812648a7ce5b88ae28078e468768c924b892daa06959686da43a04985f202fa81f1fb8389a06c68e53da7ce9aae7d25b8661f0e593a98fac9d625756ef1a3a7d6478a7ce5b896ee59182e6565852657a56ef5bba811814c2ee81f864d5bbc68e9f5970a324876e10496ea3199626a038f964788ae2a02a7ce5b885263638d7a359a61e5ad93aa5b480ee5bb96ca8fa8daa9aa56ef4ea8dbe4b892da38396e60aa96fe9ce96ee25788fa8148956a05cb063326813589a80e5c1868e5c2a7ce5b8a7d64788f96923a2323ae8e466a296d2104a6aa5ad841a8fa96ca17994f6a0496d61c09d5a11b9e55a04d6d258996b61069e321c096d58fac41a197a3ea7559e261fb857e78c680f3e5868e9f591e22b8a80aa03a6170bba615a03e8123e5868e9f591e22b8a80aa0368133e5868e9f591e22b8a80a923a2322ab844e0318331a03c44e1dd82ea0cc680b3938c823b1680717884059f1c41a1e58d2a0728515478d1e29f196e1a00d0d280667fb2ea8e6682a8649478d1e2514628f2d58ad237fa28d8f7cdce199a3dd170e1e61be828e17067f71fb9c451a3c68e5c1a7f69b1a7f1989c06698967f7565868e5c194f6042a7d30e5a7c314993a9566cd42332468f9fd868e514a7d25b891e3149a7ed1a3cf961a3a7fa) (ReplayFast.packedGroup 6 0x41790ba41f80561148612003825a66b829e1818a021f6825e1aa992a0c180868e8429f11480560a6905e41f90ba41b80fe671807e184906a40d9622003825a97099ad097c7da4c7425b0d7860e1058a922a5852e19394c5003d13666e800e678899666b825a64a830a0d5a6b5096c086179a681003d9ba1d3841661e89fa2a48a960a7992a2dd864e66b860e9bc8d9e3f9825a003825e10c8c3230e882a30d99da285914e43e86e23b5910267987f2827482b20a891624a8dde3768ed639c8e822bd4b772828a0e172a0a90a7c30a0d58a1a0a749972828a0e173a0a9184c29a03f99c601f906e4008452265988910ac88231d40ff41b900203f98ca18490724698452280842a2dd988a91988ba673a33230b99e239f8c712ddc06e114899702da779184c08e028988a64a80b6086a46d10ac0fe632806e11499ca10a808e028988a64a80b6087a46d10ad9ca6329072469906e4008b1a2808afe10a99ce30b8c76220a326213442b280a4669c1988a22080b68e940ff41c91a641b90021148a02026842a673a4669c1988a220806202d831203f442b280809a30b8c7631c888239fa332678429b11483e61148a0210a405711484162808a922a586520f2829a41e9062015842b2fd8bea67199d6502a49263240570a6908243a907a4188a922a5841619483ca66f86121148a02283a6e2015807664a87d61aa83060ae429b2a48a9610586520f299be1848452280829a42e905e10aa29e10c99ce2dda6e201f8062671a466622442b1148a0200080b69b8a6e66228bf6109d9ce91999c50f2c56a15ca5ea66b429b66f829a67686122a48a9610586521148b222c78b1a2bf83ca10aa4de140988a63e82325aca21626598ca67282224f143cb93699ba66f86122a48a9610586521148b222c78b1a2bf8b8a94299ae0f2a0ee00384261e287561e1a50e1fe8f865ac95d1943cb222a58382572650b2a48a96105865297064db66f86122a48a9610586521148a0a283859684799ae1af8542151800e9df64bb0208a06283814a95e646f1158062168830e63fa6e145cc80245c89cd409c20a409643b2d489618ffcc3292b8cf634d508725ca4ae4219022074611b30a806211c88928ffa00169cc92e69c5fdf2499a7561cce6e61c41eb00e804607a587361c9d1e3e698257bdcaba8465bfb2a98f7e2695bd36f49bfa7f589267f7499f2da8a8e2678b31747d8723e88f9e61b5bd36f49fee2489c096f4c91e24b9bfd6f2c15e07a5bc76f29bc66f45cab6128fa660051e71eda54e1ef4c474799caa3119c9e1699d1d785de169d29ef5904c2ee1935bc72479bc58f4c03200f81e9785e74e7855cab4798c46165859e72a63c73fc8ce18eecc329cd449732984f212563a708780f9409c0ba142813a4096137396a1358e8c26a0ae636f66994868cad3da0ea9545669d9a69af9419212c84a491a7818c0cdc295851af2f48c2a33c91ae31d4ceb3ec8ce98b5c4fe9ba55af56995ad2bacfa62ba6263019a66d890cabe99a5c9b01f9c9988bc05a94342cb2d382c949acfc649a559b3be95990e1c7ae0e14ac30bba7990a0cac20a061cb398a1c9886cbea84e5a332839a31885c22a94e59d32b099d1884c5ae20944372408435388cda2388604f3eca04d698c4ce69644e31389a6161fd87e041588f6238105627d89e041616b53b8ba685a49df2d689dd1d2c6421d2618b2d5a30185bcabe85b61873eca261840cac68e85a332a59a317c7cfa67c75f232d6a5cd772cb3e8615dc38408985755e3ba92e512b3938c4a923473b1ce8e2d075c2e691781d5407cca204f912a44d913a82f91de407849e33887020625c9b2fda36e0fa5c5b2728cd9713cbea8005c3b6c597969cc5b1701b8926082818165dc5ce09cc27282259037739dc239d9dc9635ddc21199d55621d3fe0ea9575211cb5221156b32dc8b322a58381586cbea922532704583254c8c2fe94d531f0c286a93cbd31e3cba57e551531f52f997657b52773ba8fb23e252732b8a309459d75e79896952f0e57216d410704193092eecd2a1dc8f5d2e8d2720eb92750b2c70e9b4410704182ca4ae92a20ea96b10b2c10614981062f0804e4a282ca45993462e8a11e2ee93012e8c2ca2e88105459c04600e8fc245952cf1eba295459c7ae07b83852e8c7a6621497725da599069cdc23c441074c6810606992ba0eb92a20e6a24e4b14977191a035225cade5bd480b38682b5041d31e20281064c881a64b889ee067a509069c8964c641070699326635931a04188974a283b24ae41074cd8ac62eb8ba232592ce1a78c6e25d92c6225a32a34881068909345041d3364b38c6e26f8ac621881069e8932e4c096da488914a88580e203c92a22b5a309225d33631b89be2b18862459916a46a913e496a2268858896661930203c881a4d1961a99e92a2640932d699ca062038ad65bd410731b880a69981063ec933d635c1a6635928a6acc52205058d74cd802a00e81fe0498ba22eb8c964c98046))) (q (q (ReplayFast.packedGroup 6 0x479a96003994a022801602f823204983ce92e98ca66c8b1e2bfa52e67881ae13284d266e8f46675859e3c387da0d7a6822f887224dd85d2442822266b92066728d9e232810237541af003994a005a52e67883ce92e98ca66c8b1a2a48afe29e9892648a0a25bb8c126738ec2671896666e99d639f892e0d7955d005d9b2003994a2c78a922bf8a7a005a52e67881ae62499225bb8b9630499ce3b099ba3d199d639f8f0e5a7846266a997106bc00e652801694b99e266c808a0f38b222c78b1a2818a022838afe13384ca134816e66e8f4667580521678f0e031830a65c99d663299b2003994a2c68a922a58afe671896624b9792174864e66b860e5f2401763e99b2003994a02283ce2c88b1a2818a022838a922a5992a06b84ce13284d2632816e66e99d604e806a0d8805202b80c665c83c20dba45a175864e66b860e09594c64a980161189012673818a919892e671436f67599ba2c78a022bf99e23d18f0e538956e1188a1a10941af64a99b2003994a0228a022a48a7a62499228288c1a67399c66788ec22868e7e5a3846265c9a9606b430b8c4910622e89610a7c08e497429b04ea655097cd7a359a05d003c00e66c41af2818a0e0f480c60148b222c6999a047823205b40f761c9d1e6084057223a261003c00e65c8056676a4ee622846a03d99ba2c78afe06b99e61f78d5e6758f420508f0a147967506bc05635b99d9040ce7e673405700399722c68a8e34880560da810206ba14a53b99ce309846e36489a607c82320a641af06b805634880f666e800e65c8b1a2a398fa26d829e6738c4a66a988a11a825d0a7ca8e2c68d2226d98fa06b805603d99ba11b825f1f6a5e106bc1020158d2200399722c78a921fd99be3e4836e63ea14a673846e0da957e58e878e58a41030158d2200399722c68a8e2a58a7a040a14a94698fa26d988a0cc846a0c49435040ca7a6798a920974057348800e65c8b1e2c68a8e2a48a7a06b805626da14a673846e04099e63e08ec60a741032a38b1a3488102015c1ae015830a36299cd0c2c30a622846a06b805630a82990c2c1ae0158d2203d99ba00399722c78a9203199aa62e8c4a673846e0c28f928bd87f61f695810c2c3de5a28d9235f99ca25c962663e852290084e5015cd2200399722c78a9229e99e63e0805666a8c4a6738ec611b829f3a196a1015c0f666e99e61f78d222c78a923e080562a38a7a622806211a9de659e968a67585263608d7a4e899ca23789c659f429b015988a018a6e641c91a62f78c762248d9267241af06b8d222c68a8e0a699e604081ae0a699e603d99ba36299ce11b829e1f6962d0a7cd8a6738c2a34a8d2611b8bde0158d9235f99ca67596260f9852241c93923fc91a67168c750a6c0f666e800e65c87de0a6829e31299aa622846a58b8d2a59a429f3e58a9229e99ce3b18e865ae97490a6c0f666e87de3e58d2200399722c68a8e2a48a7a26da14a6738ec6096ce8660841af348800e65c8b1a2a38a9229e81ae66f87f6679825a26da14a097d9ce3b1846e3a19691096c00e65c8b222a5825a0df961e56e425b9d08d2a57e41af2c88a961d38f52679838206b878a147958d06bcd222c68a8e56a8d2a576810336489a503dc1ae2808a0e04080920ae84d611280f617999e21728b222c78a922a5825a1fe87ee0df99e699699be3e1864a39e95b5096c10206b80921358a0228382ba14a8a9629e823e0cc41af040800e65c8b222a5992a6a5830a666988a11a81ae096a75e3cb425b00399720409a9664a830a666988a11a81ae135852906bcb222a587ee0e0a49e2c68a8e08ba43663e9436507410303d80562a58a7a632806e06b988a11a825a673a6e641b9002097992a0cb830e632a22e63e992a0d5821a040829a4d2425f673988a2a48a9629e85e66788ec239f825e63e8332086831204093560a6c23a672425b06b988a11a98ca01b80f6015800e65ca14a63e80b204e825a097c31288b425b0ef8ffa3ff90620fb971e2e099e23f685ce17999ae095992906bc00e65c80c606b800e65c80f603183d22c88b1a2818a0e09685e60218052097a14a05b425f6788a9229e99ce3b08e7e5a4425b632992a6a5835692640ff223968103dc0f664a830a03d9a96003997203f988a031805650a81af11b9a2667340ff03d992a0158a9629e80e211a830e0cb942903dca020af8a9629e8a0e0b180860cc4057282856a168857264aa0c266b400f105800e15a9a320f2400f1148a020a6906e400800e2fd8bea2fc8bde67199d667899ce502a466632988a01b80b608680fa03d88820c3876e64a400f2828a0e0038606183a11e66b400f00398ca0a6905e41f805611480fe66e81ae096988a9378c3235999d9096c7ee135823e14a41af2c88b1e2a48a962bf99ce30ba29e93780ae02e988a63e814a92e822a07b9a5e1fb84d61eea5fe06b40ff00398ca0a6906a43a84522808a0e1f6825e1aa992a0c1a5a5003c29a03f99c601f906e41a962243a9036) (ReplayFast.packedGroup 6 0x406a31d1a1ce4a3bd8eea2db855a3af8a069c746631988309192c03211143cb0f285cf14794f50f2c30e55143376629b390b3e3d21e19c7d08eceea55d8b2e0b3864a4b382ce19282e62cb85ce0f2830e3ba97e61be873e0b3864a0b9823a3bd8efa3b38b1e2db868e15697c614c9f0a1a1874e3dd83365d3842643d9e2a43687661858ae2199982d1a1c64a1f682cd192c2ce08e83ca0c38eea6098ef63ba8ece2c186863d98f6e3ef986e24a82ee192a0c21fd986638997360a39d0a1a496951a1cef63ba8ece8e1855a24a97d65fd8ae245943873008bfe5c442cf0b383863ba839258342cf0e183ca0c38eea0b3873e5f986fa3ba97e63bd8b2e662855a5f186860c242cf0f2823a0e18eea2cb8ece1eb96be5fd986e1be83421a5998a0e0975e5f582ce1de853238fa13d0e1ceea528423b3ba823a0e194a1281cb2e2c18ad21ae8ec630f8fdd0e1c3862858a052bdc5a27694a173599909281cece3ba83ca3de83862cba2963da899624ad7f6583986e24a97d5265cac29cf8caa09aa4ee0c8492b1be97b10e1c30e265423b3ba97f63da8f7a0f2830e3bd8eea2cb892a60998860e4960e66283865d7855a5f585321de823a7c5492b3ba8d52616830e24a89c63ba93a6609492b26e830e3ba899624a89c24e9492b61f8ef63ba8b262c1933a612892a60e49973ba982524ae39e5a9478f2a98f8d101c02204943cb3ba979d0c3ceea0c3979e0c39716285892a0c383be3ba87ca1cf83ca10189962cba2960b98a061e387ca3be8b2e3db837e9aea69a8af843e9d844070c395150f2cfa63e5830e24a8a062858ef615683be3ba87ca1cf8b2e2c78b6e54592f65db92f25e6901a2b8a1f2590a1ee1069e4a79587b681ea6ba0df82321489afe10183c9285c30e518830e9e94a071d587625d9492b2cb998a24a830e281951a3f894ad281c30e265c39a570492b28187ca2cb998a24a8f7a2658f2d24acb2e24a4a071f28b2e3db892b66287223cb47671ab9d551d6d28e3bd9019104cc1a6c0430f1d684121c28eea1f2873e0c38fa61a28a067cb430f3ba87ca1cf84121d6876624a8a163bd8b2e662855a54e830e54b4a173bd8b2e662855a1c28efa3b38a162bda2963de975a5fc97d28c8865a83c9f0a109a3892bdc7ca5199ee20eb947e14c9475285c70a2d38ece2854a073db9f4924ac75a104870a3b3892a2d38a06285cfa61a2a0e9281c76624a89fb0e6960924ac7661049572209cfe252f4767104870a3ba87ca1cf8ef61d9892a54d8f2e209872215696ce54a48274ae92b21f288263cb492b1d995363bd8b2e662855a1d984123ba87ca1cf830e54a47671048eea1f2873e27e836a1d9892927ec39a1d995e1265cb6e98396fa9c7492b0eb8b2e662870a2c78b6e5eb947a1968ae287c965a5cc841a78c49170f29e551d9c4121c28eea1f2873e3bd8b2e1d9998a15683ae24596ce8a59471245c3ae3bd8b2e662855a1c28f6e2459f121f99ee1245cf7a3db8b2e66285324bf94724c0a71d20ae1620c947671048eea1f2873e3cb92c24b187661c888273db8f7a9c747671c287ca3bd855a57387b65b3475b2cb8766662875a1fcc7ca3cb475b1d9874e104875a1c887f23f8839a54e47f31d387661c8875a2cb998a10494b22d38b2e66282ee3988ef63ba8ece2c195e67c79242462a1e657787f61f5e0c2192475b2cb876666284121c28eea1f2873e3bd8b061d687f283094ea1fd8e2658087d67d147f72b598a51fcc7661d38ca91f7cde25c447671d387661d58eea1f2873e104870a3bd855a5b397211d9c7661d897311d9c7661d3952257187da0eb94691f6cb2e8a547233bd8ae20bb8caa10ce0c20ca441310484321c8478f3de8f6a7e247233ba86111aac4ee13f9e5d184c39a583443310c8eea5fd44331048ef62cb998a1568eea0f087ca1cf843214c97d510ccb2e6628eea10c97d5173cf6e0e044333be8eea3b3865a1d4a0f27bf90f63de90da7c286165d7842714284f2712a69a7a144133ba95750f2c47275643c31bb953d0efc70e1bd950d0dbca0e8ae435f863a3150c3c65a1bd830b14c9ee10a6c2be8d840ff03f9a726a0425f2fa9dc633642572faa48220941af3b5834296086e1040d93a6a38a1a69d40ff2489fdd005d0329ad400f003994a03f84d267584ca66e84ce63280166228b1e2bf99b204099e23d18f0e06b821a4e7851a1f6967506bc00e65299b2005988a0f3845e11d99726738c4a301825d040d9b2005988a003994a03f84ce632805a13299ba2a58a7a94b992a0cb859a0d8830e5039406175845e11d99ae65c99ce9ada14a40d98fa40582020a640ff005988a003994a2a58a7a03f841264aa80693c99ba632836266c832e0c3810250140ff00599e206b800e652809e678988a2a38a9229ea0a210299c666c8c066738ec22368e7e11d80fd06bd9b2005992a2a58a7a0cb8016622830e003994a280a0a26718a1a50e8103117847665c95a2673401700580be003994a0228232)) (q (ReplayFast.packedGroup 5 0x73c23a0f283922d982ce28583422d38ece525945e523949207389be26088ea414a55e45843370c387aa0b3823a2cb87d637183351f5c30e0f2823a28587023ba89967e1461b0c387aa39882ce0f28a1608e8ef63ba8b061f582be3898392526861a1e1945d1f5cace1f598a524ac2ce0f287f70e494611b4c6d27ae47670c38fc28e18ef635287aa398a72e80c864a93147230c382ce0f2852650883aa4e044271de841a84c42cf109830e3f08b062cb92ce28583ca08e8ef63ba892a09e828e28187661fd8e261c898621ea85269cf8dc65d582ce4fd47673f08b2e4b38ef62c9990a2b8876607a901a0f692e679892c9281cb062cb92ce3bd8eea4b192c257f8a061fd492b0c38b2e4b38a160f2823a3bd8b824b192c22818fc22cb92ce5828c3624a95cd30dcdc62cb92ce3b3866642f90c243ba0f22e2c77a56c4b830c383ca08e8a161c08ece2e097b21df839683c90f64328b8a14993f92e2cb2e4b38ef62c998f664281ea36f901a42f865e4b24b830c38fc224a830e0f2839614993c52dddfda83747672cb92ce3bd8b2664281ea406a60e4bf472361897ce57f4687773857676c44270f2830e2cb92ce57083964ef851a5b2430f0f2823a2858ef63ba873e2dd8b82109830e181855a3db870214c9efe1de86062cba29656b430f1d984263db8b760c387225ef44271d98b760c384264be86865ef44272e087662dd8eea1cf83ca08e8a161c0830e3bd86061568b8a2b88e4a0b986062cba2963be8b1e2db8f7a1094b8b08e8a163bd86061568eea1cf8b820c395ee1ed9d251a1cb6e5be8685245c9166bf46871a1a71e3de8ca92ddcb8a0c38b2e2dd4b8b3bd860615683ca08e8a163ba873e2e0830e1c0866252147670c397862e287660c38ef62cb855a1818b752e2c7663ba873e0f2823a28587020c38b2e2dd85321989ee219994892ddcf2e66297bd1d9cb762c18eea3bd87f68308ad62e0873e0f2823a285830e1d9a59216d47671c08efa2cb8b1e2db82e6662a2963de8f76109c7665ef974614c9f0a1099e292ddcb823ba873e0f2823a28587020d0830e3bd8b2e2c98ece2c1972a3899a4a6908b8a662855a2dd9f0d2e2c5b660895ee2d3a572605828e879917a4639076465904a48f83663c68172333891a83f9ca92e0c30e5e14b7714c97bd285c30e5f883ca28585260ea93c9285d47a2cb92ce57885260e593c907ac80e041988e07a8d5226d4a074069909265c51e1d1492b1ea89968e147db) (ReplayFast.packedGroup 3 0xf2823a28587020e486622b48b2607a8ef64af87d909fc7f63bd81ce15682ce0f2823a28587020af876624a827e73885320e495cd24ac7020d08ece51c945e1c8943d1f5c7f607382ce0f28a1608e8ef60c087d60e495ce1f5855a1c086611fdc30e3ba89951f5d4226cea3ee51c47670b394620f28392570475b8c78ef63b3901a1d692924a58723197861b14c84250c0c7f657041cf398830e1ea8ef607383023f0a38635284469314337006a2ed073c7220b38a160f281ce1e1a745073ceea0c38fc28e18d521d9872224a861a34882ce0f283920cd81ce96189ee0e59351))))) (ReplayFast.packedGroup 1 0x8ecef63be96a690241cf0b383ca0c087d609f8ad22c981ea07382ce0f2823a28587020d0875a1f5827e1fd8ef6073855a))
set_option maxRecDepth 524288 in
private def tab0 : List (Nat × Nat) := [(2,5299826029448941067),(3,55399466),(5,7153549304070679044),(21,3699591022661129),(23,4758338403678032390),(42,7508385767961233),(61,17488635068545),(63,8318039591262733),(64,4403831274281687125),(65,105667),(66,34007504925),(72,7050432593597062),(74,17140310936708),(75,26883465353),(76,24474904213),(80,88193),(83,2309849961116699009165),(84,61429389),(86,45169808),(90,104107),(95,923708835992394799626),(102,1894291770786889143430),(105,310076433066993405409667644),(107,302676207383063020954211357),(108,27425579149),(110,14311925769224),(115,34291411102),(117,3843905729190507153),(122,34278573726),(124,27690344591),(125,211743),(126,58554549),(142,4620675312551296162),(149,3842391036414485),(150,8738935759208505),(151,3842391036414468),(156,32930621083),(157,12252776573075),(160,11969020128410137),(166,619972898578949994714262045),(167,16315023723145),(175,28501422229),(178,13378805572862493),(182,2182736953254110237),(188,41756302),(190,6838846670838916),(194,3392973869116583477),(195,34291417268),(200,40183944),(205,24199113351),(209,4201442091381051921),(212,17209723291294),(215,1182883851849729863735),(219,55404723),(220,10066995192540174),(221,1182643179880373492203151),(223,21381065870),(224,25543128214),(225,16042431721685),(226,25543126158),(227,17626459618958),(238,8811378326978195),(239,12386300099124),(240,17333968206389),(248,20073077033476),(249,20079522631717),(250,39209685029),(251,10280715587439108),(252,20079522630148),(255,14315832778760),(256,201515),(257,13763663172230),(258,30646815364),(259,30648912516),(260,4602519764505021090),(265,576683178055931193479706),(266,12680200686454824),(267,10351220965264902),(268,8529485658665622),(269,31595798217),(271,47795846),(272,60386471),(273,60378758),(274,23123008132),(275,30917873286),(286,5334236069533861896),(292,14311925770760),(293,20493317461543),(294,20492643227146),(295,20492646372874),(296,219929),(297,45176458),(298,31452124839),(299,31452124810),(300,3212407396140342825),(301,61429386),(312,62212749),(323,17131724417160),(336,10770410850248210),(337,10774259678341171),(338,14661582138504),(340,17212682104501),(341,24474904210),(342,32528492723),(343,16654588274322),(344,61689481),(345,52260007),(352,8597929985124405),(356,26881365641),(365,50412688),(368,2272956331818542517910),(369,8883537139820723),(371,98844),(386,17626477194911),(388,17338547077661),(389,10911423485731878),(390,576683178055931596132890),(391,12462159096341),(393,4185333223974268975),(395,4006810751191576243),(400,49901219),(401,195449),(402,60378771),(405,16930540701334),(417,4617960123847165973),(419,17626474049183),(424,12527377613369),(425,6767926818665001),(426,4294052922707957263),(427,8142874722520726),(428,28642218644),(429,25543126155),(430,17625670871253),(434,3810949247288091113011),(435,7050087905925696),(436,2364575938502424819251),(437,11052161512006698),(438,26267918565943),(453,23130361477),(454,20493045880330),(455,44912293),(456,1126334332071501910554),(461,17418838702235),(462,1211254603625369786501300),(466,1144975072032787807147140),(475,32935873173),(477,31320526473),(483,17626474057406),(486,24469110335),(488,17625670855349),(496,31320526470),(497,20285677914633),(499,17626476948149),(500,7191381609062976),(503,8600134121515173),(508,41496641),(512,11406618723912196),(513,14256965449455114),(514,4566277651749479556),(521,10874486293020),(522,1021823418201088482419338),(527,11497396838026),(529,14872049166469),(530,2365677496891132186821),(531,14595962014340),(532,15695473642116),(533,15696547383940),(534,25814965901),(543,15833181032070),(549,8986473002528409),(550,3027142627265470812689),(551,1071787896534284404744),(555,2273154701721233337481),(557,16039743163012),(565,15970888681608),(568,32130567823),(572,13449243305475127),(581,2143214871364120891942),(588,7659925611664938052),(589,11686650724760081),(590,577126495305366597022732),(599,16245767637132),(602,29175148198),(605,605618015212230605567544),(606,13483184410630726),(607,11757088458443790),(609,11759150042456590),(610,1029557300732077436670850062),(611,1182643179314186465122948),(613,33873558196),(615,8811239142405263),(616,203559),(617,16383207118022),(618,14321487285390),(619,16383207117966),(620,2198916836179791387780),(621,16383071587470),(628,31998188233),(631,612899218765314208040839842),(638,17063668122141),(647,11970670340647492),(648,34020880053),(649,11970670340647444),(655,34017225417),(656,15147331848340),(657,17418832654996),(658,16796599290004),(659,16797136160916),(662,34426678943),(667,5588620181264952870),(669,34006723100),(685,8950049119483030),(688,17549015993497),(698,2256061597810978357),(700,20080730591269),(701,1755653024442389652501),(733,1182847685825552740381),(735,87693),(737,25168269057070),(738,10866148535838),(740,1053431718205247751202),(744,13420736840208),(750,6886012573481468463),(751,6849983777411741756),(752,13215379550751),(755,8670639898856598),(757,6849948454386434613),(763,16247378778820),(766,17625670343397),(784,8213862748890262),(785,16792828323893),(798,1108698586738673324548),(799,213845),(806,40026002959),(812,62215821),(813,8425243860378778),(814,32936921749),(817,27017947271),(826,17557485880482),(828,25030561684073),(829,188199),(830,4566173758381447842),(831,17626203257013),(832,4367839246761165986),(837,45122109),(846,34124366399),(847,17626205091995),(849,8950049119483033),(854,17419511914172),(858,17688741645454),(861,2374900870852669442188),(870,196417),(878,17212950832818),(882,76837976435003962367519381523460),(888,51734693),(904,17350524261044),(908,16383207119558),(919,17626477980839),(931,6777925769837701673),(932,6777925769841639991),(933,17139791915673),(935,9024618093459611),(942,34425137384),(946,213789),(964,310076433066994231655051324),(970,16796192172697),(971,50412696),(974,17626207213756),(978,2237804076113101858),(981,13449243308649534),(982,13449243308645438),(983,13449243307596862),(984,8318658068973723),(988,4566420599288202402),(992,17626477227246),(993,17626477227198),(994,17626477223102),(995,17626476174526),(996,17557085609150),(1002,595841901650061528238465161),(1003,34291970798),(1018,5606776901844112410),(1019,276136600307031751799606276),(1020,208749),(1021,219983),(1024,207625),(1027,201485),(1030,8989158574228642),(1031,2999563005083423349252),(1032,207631),(1033,3912966606691853),(1035,121515),(1037,204565),(1038,30920238759),(1039,17626477220583),(1040,29032788628),(1041,25549422222),(1043,1895035234288684559),(1045,4512334934207005),(1046,8918854247750298),(1049,1173624136215558388796),(1055,199463),(1057,524930602805904386298886),(1058,64828040),(1059,215849),(1060,217897),(1061,33461973652),(1062,605636477998175472085530),(1068,217903),(1070,199475),(1073,213813),(1075,548644650502140644844564),(1076,211767),(1078,215863),(1081,2310320026237037085),(1083,211771),(1084,26268053304887),(1087,605617924223379442525210),(1089,28506688165),(1091,213885),(1092,208751),(1096,222017),(1097,20217631100425),(1098,17625666899609),(1099,201541),(1100,187205),(1102,208709),(1103,215881),(1105,8918925657080994),(1106,217929),(1108,7516303143849202714),(1110,4566279105339288226),(1111,58550849),(1114,217935),(1115,1206236493492571726492822),(1116,923799119578130554884),(1117,207697),(1119,196437),(1120,8177645703238280),(1122,219989),(1124,7444104398663094806),(1125,7444245549811274778),(1126,17142070472345),(1127,17626478009534),(1128,199535),(1129,208745),(1130,215929),(1131,4370504658227240),(1132,20492642438671),(1133,47797927),(1134,13378805574959645),(1137,203625),(1139,16383070511758),(1141,34279888073),(1144,88216),(1145,9024411118173854),(1148,5552520602782034452),(1149,5588935808879710742),(1150,5912985871642284561),(1151,14592727387780),(1152,15971963998916),(1154,8989152118129817),(1155,3843903803834835594),(1158,8989155074337442),(1159,2338007312201352840354),(1162,6838365632402564),(1163,4439367835568378503),(1165,21381067406),(1166,2292234984105475128),(1169,16864779538629),(1170,14592731589266),(1171,15147331818117),(1177,8600680110843052),(1178,17419503761570),(1179,4618309492729212469),(1180,33461973640),(1181,34291965118),(1182,13426107686976),(1190,1182847685960441557021),(1194,17555458440846),(1204,30646815373),(1224,6697630563909266),(1225,7613657560721541),(1240,6766276462522896),(1247,58556479),(1253,4547097423147978768),(1289,13764308509193),(1291,17075369240229),(1297,17626208770748),(1298,211839),(1299,34425138377),(1301,28635902614),(1302,14183630446221),(1307,21380014731),(1325,7261750336716817),(1337,34291184366),(1338,33468265108),(1339,60378767),(1378,8776879538801800),(1380,14041896524423),(1382,17555203658922),(1383,45176485),(1384,31317905061),(1385,24469078591),(1387,13218608610862),(1390,47795855),(1402,2292234983696791069),(1404,8212340430670980),(1409,14183496228486),(1413,13272833956532753),(1414,20080727443977),(1415,25952075418),(1420,14664815962777),(1425,33460399252),(1431,13449173369910831),(1449,8988677133927586),(1450,58546191),(1451,11841933744778),(1456,8989434394805410),(1457,30646553225),(1462,13238136257932841),(1463,16930540702879),(1465,4494221511301360290),(1468,188203),(1469,8986886527348377),(1470,17140997254809),(1475,2328711811237892155540),(1478,18500196812876),(1481,8742591614003380),(1483,4584325795690396822),(1486,25028816324684),(1492,7367366818466948),(1500,17068241526904),(1504,4439367835569164935),(1509,150285),(1513,3465172476057116191),(1527,13237654550507049),(1530,17480549725760),(1539,17626207185581),(1540,17694390347992),(1542,11440147370611716),(1567,66953411),(1568,7857613177377294),(1571,66946705),(1572,30646815369),(1575,66427587),(1576,32805067465),(1578,17059777673774),(1580,14664816235181),(1581,16791486146613),(1582,47795849),(1583,2237627809430260233),(1589,4185192337487710217),(1591,5280754788997532676),(1592,2272956331817456446089),(1596,62745767),(1597,17556950844057),(1599,5279627789579062276),(1600,4620286970179121188),(1602,17556947698329),(1603,6904026972940187708),(1605,8601229862164533),(1606,34022451885),(1607,17419509793461),(1608,31317904009),(1609,4258307123239483448),(1612,61172903),(1617,17556937978518),(1619,3897947000169374865),(1620,10317281478887464),(1621,15833180768905),(1624,31049471626),(1625,4620675243831819426),(1626,13449243308651070),(1629,32932980379),(1631,11496591528580),(1633,26267917517371),(1634,34273574554),(1636,25414421129),(1637,16661581514919),(1638,22454278793),(1640,13215385853976),(1641,25809723457),(1642,60378761),(1645,26881104521),(1648,6627193233942674),(1652,23380213643801),(1655,605636407630808374082574),(1658,2292234982623837237),(1667,34291948220),(1671,2364936863241665028155),(1673,61165190),(1674,34022485193),(1686,31317904013),(1687,33065617046),(1688,61164173),(1689,17552106155673),(1690,2365190050809460587558),(1698,64828052),(1701,55390868),(1707,17143954774676),(1708,74369),(1713,34289608370),(1721,14311925762056),(1722,8174203805159465),(1728,8989294401258658),(1729,23117222473),(1733,4831699468346464778),(1737,61429931),(1741,17143959761079),(1753,8777913827689634),(1754,2364610771030647250445),(1755,34022468244),(1756,2143575159334322085929),(1759,1995749956452733498006),(1777,4258729885460361228),(1778,11772274744966),(1780,4620003850234953805),(1781,4403685648710821900),(1790,8989016565060799),(1806,1966422125421795850),(1809,34291942078),(1811,20080727443972),(1813,17418833472196),(1825,2364936086705936310319),(1830,5232362016805),(1847,6626916070092853),(1850,7330603511881781),(1851,17350644531758),(1852,9019451219405349),(1867,9020688169978373),(1875,4620282295109085237),(1899,17073763355273),(1904,13483184274809358),(1906,13378874286306869),(1917,34279889609),(1925,16792832002101),(1935,4370504641169929),(1936,4401787484004968998),(1946,2300121126672312119958),(1947,34279889606),(1957,1211263592351795425933474),(1979,9023997992301106),(1981,11970670339856969),(1992,17413595304644),(1993,14592727389828),(2005,4403830231661834261),(2038,13414058129674296),(2048,20079519484420),(2049,16654588274325),(2050,17626207213276),(2051,4620675447976982690),(2052,17626478013678),(2053,5588725115503012374),(2054,5588619768545176086),(2055,17625670332599),(2056,6597182546201040399),(2057,25030561155115),(2058,33460399240),(2059,62740106),(2061,6777926045398510136),(2062,16383207117454),(2063,27836912270),(2064,7614485953326216),(2065,27017948296),(2066,15147331820165),(2067,34291969231),(2068,3898157899435805828),(2069,193353),(2070,13273313110947896),(2071,4295746193206367394),(2072,62215823),(2073,4511425704489727115),(2074,605581031159509433750084),(2075,9024618095294652),(2076,187179),(2077,15696548432516),(2079,64317077),(2080,34013014681),(2081,8847524773337740),(2082,32930621074),(2083,26488166565),(2084,203557),(2085,187173),(2086,22183746186),(2088,51730597),(2089,32930621077),(2091,203589),(2092,13766348841097),(2093,15146913442949),(2094,24204364420),(2095,199467),(2096,32527967893),(2097,207629),(2098,1007260601921215665156),(2099,12847522254164996),(2100,586580704477758832776196),(2101,22348487510092),(2102,4241209726855632538),(2103,13378874294433309),(2104,27432946341),(2105,6730611074864262),(2108,5660817893913029149),(2109,3736558609911311),(2110,34291942071),(2112,6777925770106137129),(2113,8989020060222626),(2114,4402840942308248072),(2115,16862759955090),(2116,16862759970453),(2117,6904026559683801144),(2118,3912694289943049),(2120,213819),(2121,34139075191),(2122,9434640178747908),(2123,984109663875323186975876),(2125,4457805617201508002),(2126,12815647311435819),(2127,295535712162958065967576086),(2128,12389946041485),(2129,12393570708109),(2130,61165199),(2131,1921456566119264700936),(2132,27017948181),(2133,8178677569393288),(2134,17281662946454),(2135,2292234983697579068),(2137,14595017222802),(2138,23130361487),(2139,1182775522678407211540),(2140,27017948305),(2141,11971292707437081),(2142,23381431069204),(2143,17139789556377),(2144,28636426900),(2145,4602588412175284386),(2146,2337772031964966103692),(2147,13484419343480888),(2148,8318657663940236),(2149,8811239547181722),(2150,8918857738975413),(2151,1182775521026580179476),(2152,16794286620),(2153,16797136153241),(2154,13483181986302990),(2155,31998186126),(2156,10915477798539807),(2157,34011454148),(2158,9024618898758332),(2159,28636441241),(2160,2180108357854895044646),(2161,23125328413),(2162,17626459625643),(2163,9024618900871373),(2164,17556937981593),(2165,34291968205),(2166,34425137303),(2167,50419841),(2168,11548799724179985),(2169,23380884744733),(2170,5786777945588386838),(2171,2365785690759984932002),(2172,15284770008231),(2173,5769115597764849193),(2174,11979542804607061),(2175,2364142396675182580260),(2176,8177094998706824),(2177,34290919640),(2178,17557489051864),(2179,2365677497923269665942),(2180,20080732949013),(2182,12815647305127461),(2183,6777925769841634857),(2184,17626477198519),(2185,6777925768231022121),(2186,2183901133802596893),(2188,17625667169945),(2189,13449243308357151),(2190,9024618767167669),(2191,9024618759286453),(2192,6777820216998013496),(2193,23932512403),(2194,2310249382205471252),(2195,27019522705),(2196,20080190573060),(2197,13766347526788),(2198,3509375628418902964284),(2199,8670227180917398),(2201,17075643205832),(2202,16863704746628),(2203,5588619561984085017),(2204,16933634019990),(2205,9024343486083273),(2206,8318658069502604),(2207,4169151857939541654),(2208,2365677075780592036514),(2209,8989152120498850),(2210,33484826825),(2211,17419503764642),(2212,33468265096),(2213,25543128217),(2214,32527967883),(2215,10351428197436934),(2216,14328299897014312),(2217,13449243309435966),(2218,26267918594622),(2219,6836922120737924),(2220,3897947000169376401),(2221,605636478632801317969422),(2224,27836125838),(2225,8883537140631764),(2226,13483184410629134),(2227,24822388672588),(2228,2003440560365408296),(2229,3910831196610054),(2230,31595798214),(2231,2236207380934359090338),(2232,16245767606917),(2233,34425131207),(2234,13238136269205527),(2236,7047339143139972),(2237,17557083483807),(2238,8847524772546700),(2239,34273584287),(2240,11971292707461705),(2241,16267907642),(2242,29032788616),(2243,14867740567176),(2244,28507736741),(2245,13449243309407287),(2246,17626477228782),(2248,17066905104435),(2249,2032968233056112547972),(2250,25807585305),(2251,8918785927496857),(2252,16864778488452),(2253,16864778488461),(2254,8318658068952716),(2255,14595962014349),(2256,3811453721503374023194),(2257,3843903804640930961),(2258,29039080072),(2259,16383207118025),(2260,23123008137),(2261,7613588840718468),(2262,8883743705385140),(2263,17350658477748),(2265,1163827537165161588665478),(2266,27824827531),(2267,50409616),(2268,17556942717621),(2269,6777926182836940856),(2270,15692245060237),(2271,2365785162033944954018),(2272,2356453067808730606242),(2273,17626474054327),(2275,31998188174),(2276,13449243307570735),(2277,17626204326588),(2278,3500820990655270020),(2280,14592593963652),(2282,1071787896534285455880),(2283,27025814152),(2284,15971963998856),(2285,6147422235541944380),(2286,2003120387992078857),(2287,14246312750225),(2288,12531141731856),(2289,14328575312840780),(2290,9024756340327071),(2291,17557481420973),(2293,185097),(2294,496791068624948602080260),(2295,4263158111562269),(2296,4620604874016782509),(2297,9024618890623149),(2298,16245633419404),(2299,4406369501080095),(2300,49888915),(2301,8847524773337796),(2302,185125),(2303,2003333144297623055),(2304,14175577119366),(2305,6849983638758520891),(2307,16383072345223),(2308,16929599868057),(2309,2319542588088194263202),(2310,66616863),(2311,29043274376),(2312,27417975433),(2313,14045251968653),(2314,3735817413582200452),(2315,17556679805061),(2316,14592727393421),(2318,8318177032639628),(2319,8601642183781028),(2320,13764335571590),(2321,14038541081226),(2322,17626203261628),(2323,17416687291012),(2324,31326309001),(2325,17139786148505),(2326,32930613892),(2327,14657823253125),(2328,17626474052791),(2329,31328406153),(2330,31058927306),(2332,4619015657713868853),(2333,6886012574018337839),(2334,8918790362464949),(2335,20079519484429),(2336,20149464254540),(2337,3842391033268749),(2338,20079519484425),(2339,17625670865049),(2341,62738063),(2344,1025689331325168799241),(2345,2365677498128617007778),(2346,62740111),(2347,20218434833935),(2348,4757809466641222660),(2349,16864779537037),(2351,3500680253165605508),(2352,58556607),(2354,45176463),(2355,14037734197265),(2356,12674015933009960),(2357,14175577117833),(2359,10351222039006729),(2360,20492647683599),(2361,4258022895184278041),(2362,62738054),(2363,62738057),(2364,64309901),(2365,4439684908055109270),(2366,595884162545024490019558532),(2367,17626477200055),(2368,10464725373572),(2369,37782047),(2372,17059777673768),(2373,17626201684141),(2374,61165193),(2375,10877042236038),(2376,13763931607686),(2377,17472093979182),(2378,50412590),(2379,64309909),(2380,2365367375775979033105),(2383,1921853942472090087977),(2384,32930613901),(2385,3507191623460580272700),(2386,7516303142908893722),(2387,17626477223095),(2388,6626569362632746),(2389,1921998830070982023740),(2390,3842111726177807),(2393,5769119446458726441),(2395,7050084825202729),(2396,13213634720287),(2397,24459379257),(2401,4548476777151961780),(2402,8812477839940250),(2403,39879199),(2404,50405952),(2406,3507191623387966636603),(2407,10066998415078414),(2408,27691655311),(2409,14588969297037),(2411,27025814161),(2412,4620602260527085700),(2413,22349963628584),(2414,2365441970768929155664),(2415,16247378778764),(2417,4566455713055209645),(2418,16383207119502),(2420,34279889550),(2421,3970500134253451916),(2422,8530729728574626),(2423,4620604808928789666),(2425,13449243309431870),(2427,6849983777409644604),(2428,8178677569393348),(2429,7754676517034636),(2430,4494255456308529801),(2432,17419503764151),(2433,8883328695494835),(2434,8812479994763946),(2435,33468270233),(2436,17626477227241),(2439,23123213853),(2440,3392558803611570697),(2441,22279223282185),(2442,11407241090701833),(2443,3897948924718953110),(2444,26751087758),(2445,9024754713187978),(2446,17557083487415),(2447,8950049119482510),(2448,17350251357876),(2449,9024756742478037),(2450,33467740819),(2452,9434636551461380),(2454,17625670871193),(2455,34291970767),(2456,17618139442847),(2457,3212407602299559465),(2460,6489025786398395913),(2461,9293627406424585),(2462,34291936927),(2463,32931145907),(2464,28367202948),(2465,31320001161),(2466,4620671390835097241),(2467,4456393353426447503),(2468,8775501788295826),(2470,61429391),(2471,21247109770),(2472,7612355522146952),(2473,27687461007),(2474,23102242333),(2475,2364720687567690043964),(2476,4618312934497517621),(2477,4973807084423358980),(2480,14175577119369),(2481,34291942047),(2482,3970500136124356741),(2483,8142873914863257),(2486,1996002546301737705101),(2487,10505161318092839),(2489,10281059184822788),(2491,20081801185813),(2493,44898953),(2494,20438914697),(2495,8954167179932176),(2496,4546426507119125),(2497,16040144767620),(2498,17626476960958),(2499,25549422234),(2500,3699789372880132742),(2501,52769415),(2502,8672084219759766),(2504,60395175),(2505,13288259746872),(2506,11056491107476509),(2507,17136699139222),(2508,20080727443981),(2512,98862),(2517,17556947960994),(2518,4618312109858519081),(2520,2365477294646656792623),(2521,2365785690350356104354),(2522,8318177032639689),(2523,13449173780693566),(2524,2143575159334315774473),(2525,2143215012239865051183),(2529,7613177734705809),(2530,4492423457056567953),(2531,14038137638532),(2533,13449243305475131),(2535,595841864647958121852769412),(2536,34288004767),(2538,1163753641890675139354761),(2539,14940754747529),(2540,8599858830199444),(2541,16797136160921),(2542,16039741299332),(2545,5444822201351819793),(2546,2356454091252603126946),(2548,25949126173),(2550,3842391704357389),(2551,23123212825),(2552,17075106334920),(2553,1755653094604706176553),(2554,13081172067487),(2555,45162521),(2557,34291942077),(2558,8140671262207122),(2559,1736990112672211292710),(2560,7444102815021820438),(2562,34425130712),(2565,8390129952855210),(2567,13288267918478)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check0 : fits4 (runProg 6 (evenMask 217) (s31051,get4 s31051 0) part0).1 tab0 = true := by rfl
set_option maxRecDepth 524288 in
private def after0 : Store4 := carry4 6 s31051 tab0
set_option maxRecDepth 524288 in
private def part1 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x87ca7e65a645c30b98b722b8994e170834a8ef54e309e9645531d47e19354b31bc87065de530b4c1930a9e253c30aa94b11dac76a1d793c152cc7320fd860152bd0c25e054932428cc9520e1fa17b547f2ac86ae9c854770ec940143ac3b24ff50670b98ae259190ea8ac45c30b98ae2394864a53aa6928938a0e09a85c1374cf9e1c38b423749066439546b08ca309519e3b62895303323a1054bbcd5286b52c301f825d486ce5e79941eb07a901b0ec93fa14897013f8ce621ec8fe13afc0be2654d5b39887b25b745fb020859206a41eb07a85f9295c3ca13946d70e692c10c3c6d615541eb07a87ca0c394e63ee8e4a359a48d1b5c0320b8a36507ac39a1b581ea4b092091b5cfba2b8a80a392944e874920a00d80261b5887e35491ce81446d70b98fba392a48e2b8a15a35994e517ec3b23ee85fa3af87ca1b587b23cb47f31bc870656f46d717e8b421b583ae1fc8dbe518947251e8d5a0a38a55356d46219694711fcc7ca0c394e63ee8d663ae46d71f2830e5398d5204186ea1bc870616f92ee5b08d5917ec5fa1fc41eb20481e917ec65617e86ea1b58a8b3eb8e0235646d70eb86d5195cfba39282fe1ec86561a39302354810517eca8a380a65e0418fba2848eba17ea7552e8d43e19a94712a2cba239283ae528945e4a7947251e921a0d08ed62a08a8a4068e0a37b8eb25a994e62cb9b020df95ba318501b4a78fba3ae901a50f9ac619a852e1094ba36238ba117ec3da009804a0f382ba17e544319a865a59051f3825a219458c6f21c397f5430cb220df4a5714c91f243390c22958a52a004ee356195b257887561f287b6573866a1069a1287c9e35372c7ca8db4ae722491611b5c6f21c3948116fc7061c3979d108e36a07980510b5d8623e898690a1c5be18586d63b88ee60b582de8ba8286108848a37245bf1bc83421d88532806a0f216f91f218586d60b582de2b98ee23b98bf2108848a0d9806e3fb543b4c8981550dcc9e09554332408cc947fc08647f812550ad6fa3894ddf3779251507c01a9e3498b2d888ea34aa476494898a496540f073a4fd502c51e05053a7275a1b691290f54e7d65e34a81ca770532314796fd08ec23a659419b0bb8199466cfd24664fff42592720218ae29e2939d192cb7298396fa9e2419b066989e2d68ae29838e523f190caa02a65a3bc88fa5118ffe193864a4c853a302fa40d4e7c2c6012804e8ac5377830864d4d8d146511519b2b8a80a4664a231ec823a182419b3948b5a6278fc688f8a223808a8a69781994d5d20a4d2c1ce5394d033f0a68933bccee34053232b8a80a11199aa00682c60cb49b726d8105066cfc64878eb9064c192066531f6d98ab14c0cfba8a18ebd267c45a6be40d70358a8e2cc899e58152fb0ef92f90f0c70a0f043bf0ef951e1bc977d4bed7765e3870254452cf6d89dea11c9fbd4afd57a3e795754a9cf723ce52970bf837d4a4de9213b9c514a3d692463d18e59b525f2499bc5162dcfa76e858a7b9523f5d88fa25d6520735491cf07789e226b91ce2caa631463cfa25a651673688e6926ac9aa7be9db21699f292e0cb9e9f849ab2e09dce1639f7d0d4c10626a8b6a077835106dc01a00b81b5458c0b630ba3d9453ca822a18c6131ec06631e49ab20489a944dc80e20489a6041510b5b586fa53d510314c9ef943fcb3a7bd4f3f2d58eee37c8f3d26ac80e26a810541ed07a90695b21e2961143ecb5e95250f72c9a46a45149ab27889a943ac02601282c5432cae2a028f72977a65942fc31e9a098e1420c03200682c541ee41a5785077414a69d418c8f691a468773c868672b4c433108c95414c01e7c94fff0db8ffd412dd4e41285a616a9cad412dd0e16e9dcd2bdd04a2bd9ce5412c57215d9ca140ccae28074afb2be8b123cd50177bc858e7dc4fff65d8b313fecb968b14fe714796252b0c7aa2b04fe30bf86529e8a4960e24fdf0ac83213f6c0be07c81ee0d3a2969be4f931ab99a93dec03e9114f772fc80763fb4f6f2cb8b0a8f84f6b3b4990e65a4f672d6a5c53a0ce825614f530d090fd3bee3f20bf838a4c8a7fa53b4ebf39281ce3e14e8353683964e64e73072a2b52e4cbe22e44e270b99e6a8a54ddf848a729292c8522924ddb156a67e36ca659375cfb260345c3170864d367cbe628191323384b8315c857a787439f6688b82367839e57b4d9f66883b62e04d7f0afa3a217c479356995ae35f877a1e495d535fd7a65724cab26086a232a4d2752783ae55c4cab1a6866a51d4c3f344896530ecada3928fba89d4c372b8a2392e0d9a24d883a24e04a17175a459281cbe601c8801265c15e07b498326094321a89441260c982593867e59c498319b86a2595492b3e48d6e3e147ff2f7847280047f732984f212647db2d689611f5c22e900476739487b91d6cad22ac46d32d4a279033c0ce83946636ff821a6e043cb3d08b5a06a4303311a0c278542cf6d79b623c09b5509fdf8a1b49f11073c30e3ba8fc207387ae26587fd) (ReplayFast.packedGroup 6 0x1f2a1265c297da5fe8d2650087ba19c86f2075986a8f789765e898761cc957e33e9e49483d2e65c5920e8f797554a7c41a1854ee73b9848e1b8441f1a286725db42df10782dd0a1c04e1a287561bc8e3e14ca0160a1a0f14a2c92e7f242df0b786214a0c6728168e9133bccee255417323981713adcb420a3a19d0c3d1460c349772cf8975374cfba3ad49b33b78dd10f0d13626c43bf0f083bd491cbd25ce4c3f2d68c3d32ac7ca32a523b04e9c39341cb3e34151cf2af923946ec46699c47ff01887fd281c92e28142832d08281211cad6211509b026a7b910dc9da10d411339b8111406cd4a3508d520418bc93ebcfae3508d4a99781063dc4fff69b9a6925dcfa625d4ee3119a4a13add1369d9498f2a8898d0ddcb6a0dd4dd31e0909934ec13a6c54d2754e8d39341cfa69664cfb0f4a7e933ac4fe8084c3b038a7712bacc2a8b44a4b1d48ae927edd160d59be526dce6620a46b31ac85e6628482b2a98e5a8b7480f25c850a8ff470f1d487624eb47070b9945519be3c641c404f0ec804d195cd0627986d69da4353891866d013c1124fe811227e865601381120d498611b7cb6a399a4f51b5c8fe1ac882e27982a684b466f0b9946e20a46570448d25186d1de33643af33a8d8261f43673eca00d0d4d3364cc82e68d1433b203881226d430f1cc8cfa86642cb7d09e9213f9c51044c39a01387ca0d981121b595fe3a582ca1ef830e5738e520bb94ea8a486520a9a7fa66a430f0e695b21b58e9657087060b296125788ede0d0865a18695850b2d2c62b89019044cae20ec8b720b983ae280830e04492824a293ba1dc93ca0d08ede0ce93c639494ea8a48ab28a382ae0a9978221790ea10880522d38f9e4fc834e91d837e49481be9008162443898a8ad82ca4fb89ba333a4390cecede0d087720ec8e964ef87064a292824268f9e8cb90e9044c30e3d38e960b98b721f2946e9178ee204494b21eea2968fc838a2c2833a2cb81da0d480524bc92fe4c192e64b28ede186430f3a58a022dc8ae20ec86de50092824a28e4a195934a30e866e3548d4a0c346df3a582e62dc8ae21f2946e9178ee204494b21b781d68748dd219b92f24ce93064b992ca0d08ed618692fd19bcfba3ada1ed075d3421ee934607543af4fd932e4ca8ffd0d9c3ae013949a4a8929e29283ae51787ca3cb91ba52987722b48a022dc99a61c38ed23e791ce494a12219b947239482fe51e83420d9466f0eb87ca3cb945e46e94a61c38f9e3b4877266991ce4989122181866e1fa51bb2b4929e4a8901b8818eb73ee8e4a3ad8e0e37a96a64d24a4b8a394a11b7ce962b8855a99fa6a204c8b9e0469aae29243670d986dd3d4cb4e3d44c3b3928fba4d28c3a3ada7c93a5cae238382b23a5a17e0c89a8a406515f04189e244d4eb72b48e063228eb52e8ce0e457466f19b8ba130dcc9230d48470ab8845457e1da4574fab2808fa9458d056518515f38382b285f8e96143a4523ae506735c9fb1406e4523b04ee398396fa483466f19b869a5944dd32b48dfe88247a339487a135dd44a8a947f32069f9d184cb5e8d0404f013901916fc9da10da46a45641eb52085f1013c61216f951e01381ea0e68dd21fc8fc640c8dbe3949a2a1f295860bb8d7614b972d374d5c2578949658347f356187f21f295c257895ce04483423b78532109a52935dcb4257095f60a387061a08aba4334c3704689f256246135478d763948c360e6861130dcfc630d46131f2804e5478d760bb8e5216f8ae22d0861216d94ea85c91623e7827a57d8aba5198dbe604903135dc39a013951e4578ae23b8434736f83451dac2aa0fd85ed16fc39a07a804e584435f6d9a4a5077d47e194417306f89ad013c1ea54781720ec804d044d44259486825db404f01381120778fc60b98ae22dc8a120d7819a394903268a8dbe4918b424ef94b24fb93ea4e6828e2ae881a1a090ce686836714b94c50d7c7ca1da8dda1eea3c24f193be1969ee5013c1de284804d044cae250093464d0a785013c2e62b8832a8c281120b1804e41941df3f18ae288f81dd05cd51e07a81720ec8a120d7933e41993fd0d7ca120d9953a37492f64bc93be170835d0d9ca124d193425d89402170950d05cc3b254781724cf933a9e293fd05cc5be547930a3b7834254e91620b98ae22dc81ea2d08a123e7a64a591a30a09e82aa0778e52983864a5be93ba10893f291d92523b2910e43e836646ea25a4fb817236fa5fa35d44230b98b728da842252b8051077c2e659182aa2b8a30a99287ca1ee838a1ad80be51a81de4a29282014546b51a81ed4c2d30a4f24d773948ae235d903116fc1ea54793464d0a78a51d435f16f8dd2590979e5db866a3e7835d51acae251a557f5f6969a1069761557dfa2775845a794491b246836554fcc922b69201525c75e37451cf3d6a47634891ce525551f1f2951e669553b1dc875e5cc551f148a1c5546d3be4f190564f2550f5fe97a22dc8ae21f287ba5f685328a5a3f22c88556)) (q (ReplayFast.packedGroup 6 0x824a75a9cc4ecb08c80be26589d20498d8e8b847c777a8bea327890e9bd9eba1f19e6630c8eca71ea75a83d4ecb2fa99b622088c27e7973a01f913220047c78529c7a326a0725ce442f77a8bea10b9bf23b287c67994ecb018810a2438456922906e8318fc91f1ddea018a14a483442f2fa9fce4b19eba3b29e669d880b61158c321f1842d3b2e14a71e8eca32652c71308eb658952a38d49c7908dc0be08d50e703190e54a2dfbe2f78f5291f52877ef927f11d9f49483dc7a05e90128248eb69cc516325b8ddd43ad072469a4d1439c08209095f1431c91e726508f99da3d631d4c1330484d26244f7704e820a3dd505701c981a2004fcb086818d05fc21e248817d08dc2360494f7722189222f6817d3dac45e7d24d9b04f813a3669eb93d7d35e4db8d2a4de4f5311b9f4903ad35a50180ea5344ecb427a0923b24f3f4da94d603b955105ec13a08081793b2d61a3adc46a7d24e9b5ef9746106966d377c88227d4d9b8189c79173d802605881a5ff410b042852253d410b53d95361739a52695851e542954653687567e28d9a1ec957a8db8dde042957135dce0a81d4cfb0398d75330c1ca5504763330876253f875253e4cc354c95021de95251d8c7561d895211fcdf9e4a29bf11e8ccc29a645cf52f85ce551955a146957233e8e52963a2322b88c927d294da555868254587a21fc95693a3d3b603c9385377cae2394a23253aa292324a7a9366d52a54294da1069e6663c95ba46d9fce71e84fe7ae4d7703a967d071d35203b948d070c1c20719505345c4ee799484b93b9e651fcc84a1fc4cfb1e487b67e24bc33709fd9299c16a8364a637d29dea9d6846a93b9b61069ce3a3b481a526cd0f21e08ddd262e1aa3d7491b77785727c1470f09aa43111ec2e66df419b06683921c3898a2469452466891a11e498b066891a5c296ca514970238e96d611ea23649591aa0e593aa96b96ea8409625246c51e1c3c19a013870e5b8472f930a7f91c3c36a170c52216d451b0da8bc10d3c92e7e443470d1938a03c93cd0d1c0ea03996610a6e10a6b9419b066829a0d195960ea8a610d1c34626284790d1c3460ea898a14695190d1d70a0ea851a500429b066804e5b8804e0ea870d066c34e26c829a066851e565885e11e419b26c834e0a6804e4c495ee4c68b721cb97be24685c24f6804e6058e523f1819a68aa48e40c980259b83465ff491b4c693128a3472f013982a24697850a6c04e52194625148fca1cb829a9808a6526cc9b233e851e5654cfb262851e11ed70a5b5834211e4bbf3cf855a7c449b326c834e01396e25e195ee60a982238e97e22ef9816879917a512a3925d14bbf0138bbe5e14cf75858e8d2efc04e60a97e241597be6088e3a5d1878a8e4925646a8b562b58a0238e82e62dc804e4c6931282d8bbe5ff8a3e89f8656600882a6028b921c3482b276882a89c4bbf38ea10259b4b9334a89c207299dd26cc34e5089452299947a01394861e994a61cb945e1e28fce7e2434f013834e5b8970a56596d60d0898a11e46f32d38bbd0d3c9b233d834e26295c2583961241e86f24669609262c7a63be485f1e986422dc94290d3c2ee01398265d197864c495ee4c6982a5f8873e2d38ed22dc83421e28b921bc98166088a022b48e522ac885e8a494ea02197820a9994e10880524f6980a0d381ca2628e720df980226ea4022d4a5d533dc04e52194a651e94a25189422517878a2e482fe1e986f24c8949e2b4a72e14b8f5236f8fd28074b934399dca2948d7648c49b314789b1299d4a651c916251e4a63146938126cc04e5e197be60a891b41597e11c3c5224f646f337186f10a6c29a4c846f32d38f69188c6663ad439b05d9665075ce3e19c8e99042d986366a565013c39a0ec804e4e0804e04241132b58325042c522565404f07586220138fa23d381121f28522345810a58987423f5869e7d2462307583b254e804e3e893ca1bc998649891229599399123c68a863998511ed6d25b289b25b5441f0a8854e891435332980b630c84f20a1c42e33d8d31053c1b22d4814d075d51e0758fe25c283b21489401075c3b2075841e0a185225b44287107988e013a57633e83421bc82861f28e3e14892da5ad810a5c196263b5897610996fe14b8ad60ac8351107ccfa0a183b24f1870e0ec93ba4f1939a106804e19c8e3e4ea86f20b9841e4fd897643a87323ec8e5e78c441f106804e19c8e3e0ec928649f83421bc8ad682082b243a83262d38fa63b580e29598426445911a447853a14f90d243b8eca443908e0b786221b8a4063c5848211e8a66298848a1238c6a4548f762468b910a1c286050852210742870b9841e51b8cfa01382865c892ea48342871f2828614881090a1c75601394b24a8a566445911a447852243490ee3b290c646a96d24b592de0a196c94a8d6965908a4a594441f33e804e10783b24f193be8f793f62808ad68f093ba4f182e62dc939a87c832a10681327894cfb0ec96d614893c9075c04e) (ReplayFast.packedGroup 6 0x13ac50270c84ea710450314084f678845774e19da215d9c9d4e1c5721689ce14e0dc6279284ee7a851c7471850533cdb566d68cf26d44cbf7779de27769ade32f9dd14b9d2e67769ade11d9db54b9d38211a846e6d448733ce8dfa0ce86aa4b988714e0df3a11c9b2d4dedfba7ab84fe71b536f2c48b1e66698ba66a80c604982ee231a27d4dac9164bf86a921cc8724a951c7118845a76d440b110843e2e5801a102412b02299aa031812aa024ae74c28ae64719e594bdc91e7e992f66fa532b2489be92b9d30a3c084667ed892e6f94413392a31a3aea2e63188411071c1c62b99399245d32a245534710f844200b99614cad32a11684666b74ee37f09fb67779eb26d59e5a2f78ee14d0d83a3e7983d4cfcbde11c99521ff533b6c48c9a6aa41c7071935203c93e9071c0e607153376c49b5a13f9aa94ccd746949975d4cbc4f26bf53074e6930650f532b7769b521159e551d6ca021d6530b7e49b4a1199e4d4c1c3b659b44fb4c184fa79784ea7ad53077a89f8213c9e493e3d04e2dba4623e38a8687c52ff66d89da9b045077959d5a11b9e3113ec50613e9e21335cc9e3358cf22fa9dd921cdb66318886a21c89f54bdc9227e552f313981414b7dbae0829c31247e556249891e6f752d78528c4a66a9c726d580b225c82128b552c70899afd4afde526bf821270c46ab1aa9e5e78884fe70c52a37ea9eaa13f84f271aa14a79446ab4a886aa13c9c754a8deb61429c414a2dfaa1429c6936bcdae39a4047011989e06a5287551926f55c8fa255e523f380a459472e0e21b49105471c92e6eb51c355195723e9957546fd23e5d14e0b696a0ba1028e0a3ae51af392944d44ecadaa0251332dca79d313cc4e35544af00b84ad1c6c71a4f6512f022997d449d22a1934fcb3f29801431d4aa070935d062c18a59b50674d1931a3e893350a1cc320a1418f3788b5a3ce8f42950a2f9061c0960298965001c186001818d413ca922c78f8136ec5d236e50133b18eba2b48c1a17a8e2d402c15e20f50074af95453f2d84e3e798493c0da9e6d5892e6d24ef79bf93f91ceceba8c68e4a3bd8739366c12604b8ae25e0480f327880d33ed76262a975d32fc88e46b418b06296912b9ccfa50f484b6919a36286992d1c6d3fe3e993f910adb563c09b5d062cfa65a5417f22190c504dcbea9209619042c88e72640fb2208851019c3ea7e5405f05f8d5e05f8cbe7ef8066017806632f9285019c066042817e7f28cbe7ef80022f4890e03e9b6293b808a7998c2e35c895e30796c67ae8ca283d8cda71e91da08c80be471842a04940fb042817e7f28cbe7ef80026fc8bd201680fa79981367ec821e2b9413735c817d03ec10a05f9fca32f9fbe0009bf201680662f4890e925871e71e9eba05e8ca25c6406732f9fbe05f9dea01992ce1168849019c10a05f9fca32f9fbe0009bf201b890e9cc906e8318fca0629eba04da02d000c00249f805f6d8a4ee1c640030009dea13381527ae8bd20179b6293b9e668289f9e35c9fb2221904e4a8405f0009dea1338096243806679980fa7ec805e7d240fb0549eba24389467e7805613b844a71e405f02d8c2e46e889246f91c2472907e44b9002937a626017860e7e79d227c485d282340670388c5692584468289c7a02b9f9e9aba626019913a40180fa0849065000c1527ae8ca22438d9a6d8a4ee799845a93b9e6630b81527ae8ca22f48cda47491da41fa0924719c4e0f98c72000926e8a74d9b2f4890e92087fd32fcd6605f449b018a48a41b900202d842f089a4b1054ccbe054417f4029fbe10b849a3049b6213484e28289bf27e7a6ae3668bda05f8d827ec41d302c8212074449b77a900a1269fbd3d4cfca5e5a47d126c49a3d49625402cd7a10b449b10b9fce042890e13784c66fc9eba3668ca63f29012402a09282f849a326a76271ea14a4a2471b4839e6510bdfce7f2810a243842e7ef9246474a0be1c691266d8913279992c67ae8c9a1fd9c7a04f9bf2133a3514b1c4ba589920f1189f4944cc08a6949a561c780c67ae8c9a71e823253ba50204998ba0bb8ade1ab51271c69fce042890e49191de83191da82b91d241fa6267e791327998466449a4ae9d89c7a12ea4c944cc10a243871e8289eba1339bf204f805a062471b7f3810a2439246477a0c6476a092474a0be77a87fe6d8871a7ae8c9a71e8fca1f19bf13f2c06e84a47c702f87d627499b51c6c10a2439246476a09277a87fe6d891d241f8c9e1c69e66116a73292b9bf271e84c28d4471b77a87fe6d8810a24385620549bf23d4a48510bdfca7f3810a243842e6988c066fc871a6d8a6865b19eba04fa51a79987f6428a0c6062818601a807207f9d227e7a52e91988c22d4a1a604b471b6989bf27f3810a243805a1c6871e12e9e663da962510bdfca7f3810a2439dea10b9b621f19bf201b8fca1c6deba04f818a402a0be326871a71ea14a9d84fcb77a810a7f39fca10b9b621f19bf201b890e9468eca71e813a0629012))) (q (q (ReplayFast.packedGroup 6 0x52340cf0338d95015c002063804e05580562229801063c156015888a55641573638505033d2f691480974d3a1c2025845677789266e940976d589266a740575118b261f6402b6ac802900dc04e5f8402b52380024bc803600a805602280be049809646b91c201380ce3598d5207c8d5a3a69e560969e31033d1c201385b69e88e9a60897be19e9e31025c03600092f2015808a94080be0498ade00a80f63248ec62ab8eba94b9645015c02a00d80024bc83ce02580563598d723508d4a354987e07c818e3078de2288a2821c691c205f804e3a64057025802a00d80024bc83ce05591c613e85b61ec837a0338dd236384126518055033c71a47083b203341570f392ea73ba756104409700a80024bc80f6401804e4f681563598d7205f809694b8eb9063c95e0ff417f6eb9afe0879e51055c04e03d933247180ee039932e5218c9288c80cf0868e9a6eb402b00d80024bc83ce3ce8d3e306a52e00a808a94080be9168a1609d812637d80ce4069a8a80440cf2b78e024bc83ce419805205885be41081f100ac0024bc8f3a94b8c1a14a83ce00a9a0e8f38b022d5959a8c480ce3598d722b9955a01380964b193d1033e0122a18aae8418326015cdca49e402b00092f23cea52e30680360f380563598d720338e02378840e235801a007802a23881ee8b68d4e4a940cf4a1804e0259bae6bf9e5208793d9025c9fa1199a9e0d59ac1015c0024bc8f3a94b8c1a51d803647180564a18e020638de2103801a00781ee0258d962b989da3cf40973638c924bd8f3d015c04e01593fa36389fa1199bae0d59cb5015c2264f6403700092f2015803603381561aa93aa13a8d6635c8f7e9dd817e025871905fcb6e02291ae36641572db808a0f392ea73ba75639291ae3b18a7a36640cf00080564cc90061aa804e3598d724f6a776025d29203384624b7403700d9475015c0024bc83ce3ce8c1a51d86aa00d8d6635c808a9dda45a4a480ce37d8e021188e8640692864b7804e4f740371aa8d6635ca77600d9e5a6eb9e224af9afe7948bd2016813e328892683240371198501000cb7e00d9a62133809611281560179e667ae9fbe71e804e13b800208f85266d8927e58b4003133a0a27e79a627ef9fca06c96ae24380020158d966d889e6164415700d84ce025a4f23ce844a8289a62055824608f85263ae88d673b818a9dd93fe4c2415700d84ce6988096112852a382a7429dd92923a19701033de527cd84627e8403700d8d6635c80ce7f29e667ae9dea7ef9fb23288c2e116800205f962683d9f9e148a42671e40cf5028036359850652340cb4d894462d68b9e9128b2633b403700d851e032a7625ad40cb502803700d805e9d8947100dd48251a852a5178d8e00d8e4a9c2904e51394e62cb8b262c1934a03289d6041850658d86aa968920a4c140cb17e89f624596361aa814a26480ce45b8ae24c1403700d93324da8f9d00dcefe9458f3a37f8036279a4b624780824bf81aa21c81563bc8cc900dcf3a37e8dfe3bfa3362478082164812604b80460f2803603080ca2b88b1e3bc931d517d46a44d8d96324945e4d2a75653980420098b062c981aa255a7062e8a36d517cd96324945e4cc90063e7932e1aa804e66d93da03b91c5517cc9251785fa4d0948f536804e59b546b51a948308b947b1aa94775429473013974551ac52a51a8d9651c94763bfa3ce3ce9a0e2d5a4b624792fe1aa950a013850658b5477062936a73b547346f936a4a3546b14a8d8e44d946a51c8c8e51d871a73b86aa4fe8226471a6c277da42151de3ce6838eea8048b02332a10690b804206a547351c871a73b86aa4fe99b608991c551ce0128e5a26551ad1be4a186aa4fe804e4f68226471946366da6c2274a421517d4463ce8dfe2d68b268cd8955509cc565098445510cec62b6812d50ae4ee8e198b9509c02e80b488b1419342363a4522229401508c23e020a255501c4527cf540394f9f354d3d34e6d352c74b19e514fede527aa84f27ea53831699fad4d0d3429ff9e314d0d342115a62276d53436b784526cb4fa71c693fa27198566168fa6602532f4d097fd471db124cb9b59104c3ce104450714191c67ce8452776534f7758456794533b2e584454cae0ce491528b6d39a9e0829aa93b8d28a7944e8f5098e8e4d34cf347491da82fa09232f8cf275f9eae11c83e933cccf21ff9de23269c2133cdfba3269c6d32fd33a6d647d703487d5247c91632f891e7e59f9a78f9b49247c9160fa8bf641c8ff233c891e7ed888e3b8491f335a0267ad488b2479f96247932913ac4ea4e043ff4c288d62b9983222283fe7e8488b221888a6d452934a49e314ffd3fe0ffc3fe1199e514ffc8864fed83a60d8fa65ff53f3272967d4fbd69694496994f1e4aa4f193ed4fad3ea87093b6116892677753eb7ed89266f94ebf1c68ebe4f1d2de4ed820a71b845a70853b76e9845a6f953af7e89dd611c9b4d4eac00e64184ee6604f9f5a5966e3e79699140daaa13b9b11) (ReplayFast.packedGroup 6 0x3c948500ec08a031912e9b38125001c0067ac800201192f20719fb6050851e148838e315a4ee92598f235c84466d59fa6006803a17e8892032871a2358e520258ec50e3c142148851e001800201192f27ac81c67ed9a3a68f8d960c49b56523834f11d9f3d0c4c0c644b808a33b8125071cd663638cde7f04007001814200080464bc81c63158446037803a00698f2925a4ee14785223598d7217e838e032c0020f48f3a0ec80ca4dc823e013834d001c14200080464bc81c693b9b12328a4ee9259aaa625989a6a78c5611180da03798f214785223598d726d4928a6d38bd21aa892613d8cda6d191de18fa0c66cb8ab299480063a1807201393de0259b49071dab212e8142339800214788aa53b95ba0c483fe44ea23207143ff00095ba1478b790c4c00205080464bc8ce612e851e22a94ee31680e23bf8f3a523a01294b831211d83fe0ec80a67d09bc27cc9926327888e36743ff94b92860ff9cf50c4c3220c49f3922ad48e51d937a11d82c912ec142339800201192f21478d9632f80c644b808a049812a66a98ba2b782ee22a8b96316a15a103a54e07e84ba03d4cbf050851e339800201192f26d49a9e32f94ee56e8baa3168d9a2de90126b0835616d868e4014b7b2de80f5366c00205080464bc851e3399b526a78cbe53b8c5a56e9b1204f98966d6989a3cea01294b9ac216d806a0d582fe4ca92861ab80963c04cbf6d68cbe4cd90a61aa8ff2542817649148d723585fa4bd895e4f94d5b6248b9666a4ce70008c4a3398d9a66a8d59366c00285280461478d8e285c5fa2854d5b000a14a33980464cd851e363928a1aa4ce701192f25688001011c0460508ce67ac4cf311b9f3d339c4ce77780023398d66315a4ee35ca4967ed84466d59fa671c80ae1ff806211c889208498dd339c51e1339dde68e9a3e0009fc23399fb63658c2a0629b56666942233bd9aa62e82ee23186ad062c4724cf8e6e4a384ee0628e623974ce73638cdf4b59fa52bccb5a7a5404750280452b9cae66d3410b82692d200b9339011c0020428c5653b9ab20428d72000a4ee31580460f48442111852a00e80de50784ce24380ca2bc838f337838e16d4cdf40180f6013a23256283470d194852bce4ee3159b126b79aaa3288bea33691d2476a0be824a4e26d1903a4b99b2e6c885722bc4ba388c912a1134ae76aa9b126d48cbe6d696f233a410b0118d96091810a05292fe8268a234b9948d042c04636582460008a22133810a666942266a98ba020936e0bb88c688ca54e03da51612ecf422bf86ad042c33a36580020f48ae612e8c26507890e25189e66838cde2e89fba7789f9a11c8109337ce8e4d59ced309c00210f8b7b1a385b512ecae612e941e24389462798b7a2e89fba7ad9f9a2f48ca233c8cd92e8cc9e30984fe71b8ba27084c2775f9eae2e8c47204d4b7b1aa963654280ee013973d12ecae61118c262de84ba7ee9de24cf847246344bb2e89c6e708933e11c84ba78f4ba313f9d7e7ab933e3a1a5512ded2e658d4ae76c49b5232f9b5a4cd8ca24298c2a3fc91123358d323bf8f4e4cc4a2301189fb365824614a4047502800231299aa05089fa5239a62000a14a3598046708846a71440471488002852833a31283d23639a26006941e0118a1608492a24cca75673b4a1716493d927ecd666989ade2fa9b123288142000a14a32f90a63fc8cda24385225079a2527dccde2de8ce5264c50a3278285247d61a02d98dd0d3d3d24f799263a19fb60d39be5238cf82982a10522bc88e96da6251f9c4ce8de43136d489fa0c487e6504488b3baa3e521cd61a8fe91b91ecc06263f96191aad3b2013935d17ec5fa6f8820271a45fb08782126e545930139371140c0c248b44fb022a45913bc18a804928d13acdf640640478e580464d844bb3e69699112cea63ac88ae36643ff0d59bc10f2cb0a3d8400300083ca0ff44137d29b6201796920d5821a3a08312748943e94ba30a3ce9fd22b593950ffc05e0139626147966d0f2c0027998f6a6d8a75a79983ca4839fbd0f2c05e0138d6630199225b1851e9d897450ecd23e3ce437b1179f3d09dc02a3d0425b6eb9bc21179a9d08fcde2386a31105fd3b66eb40035028001055c4761199e31033c2266a740972b48ada44140572c1a08500acb068be400300a818e5239ab205580ce015802a000823e0258d6635489163af955d025c05600a80ce025823e470804e1c680022578d9673b817e3b288c23b8a5d23e9417f16d817e1a38e9908fd87e0f5a7561414097033805600a8002055823e1c691c2013980205d80964bd9bae91493b508fd87e0f5a756374955e4fa93c5033c02a03384ba87740cf6ac80563e781560158f9e0338d6614140cf01580023e7900601393da033852a25780f63658c924cb823e096a46604b8b522e8a5d5096c0ee10a982508fc95e3ac8ea64d0940297e89c61b4980906acb0a8ce40cf4018fca05d9bae4ed8d8e35980cd015c02a015818f12e959d015c056)) (q (ReplayFast.packedGroup 6 0x5c944f70bb82aa4c940e703980ea03b941513bc45a6c340e70c180e603a44e3184915624d44c71488741130cdc22cfa036191a40512ece3a4e744af8aaa3165f0442f697a4be449440b3b786e10ecd3ce01393650e7ca8e269433b0c186a619d97c10c4cbc204b42cb38fa26d085c83a20a41a715394c5062cabe3708b3e51941631a9898104bcb3e951410b2af81a5037cbde43a87fd017c89263787fd011d00210b40031479626001800235e9fbe49f9b61001c0020018046034a14a017823293b99aa62e8c5e042852a3608d0a04b80de1a380f5042c006017804666a8c5e62e800293b823236080de1e98fda91a8b2a58740df07c883e05889a5017c006011a14a000818a5028d5e360913653b8b962e9805e001804653b800250280de56e8d8235784ee062a14a0ec810a539868e1488b2691a81f1017d2e6017418b0628001011c0060009ab201180c613ba4ee30499aa15898ba689833a2e58c5e0b2852a36084c604b805e0859ced04be23204b831204742cb0118006158800230484ee6ac942a0b28cfa4fb851e6c980c6689a4ee08542cb66a8c5a0319a262e89441085c4ba4de846e0b24047000839e12b8d7a360840a01184f632c84e208596365a48e860b2440b0009ab213b84ae0018d7a0e784c24e6871a147a38610292e5130d3ee3bd8d8208584e201144af00180020e79ab213b8d7a3608e6e159804613d8cb213884de08596364cd84ae56484462e584c1085d3ae08982166aa456735e8d824e693ba502852a13184d22b9937a11c84b913ddc6e6d482127e844ef0008d0a050410b3e3904e2dba31a3928b062c98cae13b862a042944e1ce87ce347a3269b285ed13bc56611098ba10fa1f22e5958a0068ad28c98d1d130cba634744bb7789c2213f9d7d12bc90e25488ae7e69c6613f9ea512ac04e49b44a72709809001c0060e7cd5e000412b04a92b1033c39e08880cd10ec5a27cd442b2b7a36d08ac22a9b04413521867e5ef43ff608804e55c426f09b85550e7dbe20869b4d0c4cada02388cd093c37e0e74007000902e001422f600984e3e89845071c04e60241b73248125001c002001818b134814105fd3da013928504ac04e4c4410b3028bf9001d40a001405f4b2928e84184ed001c05e01394da0008d8235e800655740df1378859001c05e013800235e947a245823214a84de001405f0008d8235e805e4fe955e58b405f51e800235e805e14884de59b800235e817e08893d9017c52a08c891659b400705f82224dc400300080de1c78002037942606280060379dea0429fca7f38c9e017804e5b884c21489bf24e28176921410b0019dea04a8001037c0020019fca7ae80de06d8ca2147852682895a2356810a7e79fbe6d89bf298a8be624ba0d506dc0de062c00677a80060008fe604adf4a11a846e6d8a51a7ef40df062800600080de93ba49671e9f4a6d8805e0138d6635c9fbe7ec847608488924e29662148a201037c18a0019eba0019f4a7f39fca328805e013800206d9bf25b885220718e6e04a9b620379fbe2f48c2a11d938a31c81768b340df8528d8e6899c7a7ec804602b80dd071c006017804e06d9bf25b885227d29a5669480020719fbe36583126d8847610441c77f3805e0138c4a8528d8e3018c9671e9fb280e84fe25c974106dda6213389f9062c0067f29eba328805e013800277a96e2139818a315a4ee1119b6229881c5062c006017804e7ae9fca77a96e21398bea32880020628cda24381b67d241c75b88136148890e50741b7001805e0138002148941e6899fbe11b966d062dfce47491da82fa0923269c7a08ba14a7ef8d964bf87fe6d840df25ca2d5032c3061ec40971e29829011c5fa4a2400700080065098002001871e0379dde02581fe149852285a87164d181b671ca1ca0119fb6365824a27c89ee6d5885211c80ca7e54047000800602585224d1a1ca85a915e03783d2312a51a3639a260119b55025c18a1478095062c0de7f08002001871e777852a13081c67ed8d9630a818a6d5824e03199aa1588c5e31684a50e3cb9a12d40df0008006509809603780e200184c2147852207180021c78a21037c096147852200184c2071824e000871e0ff99aa1119a9e6b7989a6d69b52006802e03780da98d838e41c8ff233592463bf842a2438f0203d8c1681d8e521d643ff025851e148800613081c60938d960008ba63178c5a10e83fe129c4aa049811e129904e22544ab00784b5129c12604788c688c82ee85680f63d0a5162bfa27d0ffc096147852200184c207180021c79a9e6b79b5a309838e41c8ff23358efe0ecd2e63e7438f0018096130851e14881c6000871e4b9a731093c00246d8005071c00200183d2852a51a3639a2664c801a00b803298d83c22859b4e6d69aaa4a289723d7804e4f541b72e58b9a12b8445032d28e39b8c79025c002001809600080ca00140970258445032cba612a409700b84a5011c24e14981b62bc80f63e79006324a292013932e) (ReplayFast.packedGroup 6 0x3be48234038d3911ecad66998479207d50a536951654da66654a48132d4a7b50bdc33e96741a728382f606947ef99fa06e156417b737817a166856e72541c343181c207294b91e1cad61e147274dc87264f2469737186961bf9f451f7de466c3846a75c47cf29984b51f2de1604c8c451ecda9a69f8a1a650479b179826a178478f1149af51e2de0e7db846a6e1478713e87dd1dfe4ee93a90820c8476b7179c3e1149c291d5cb1e4518c5244c47471068741190cc6e03b86411cfc0067ef47331cc95ce1e197211ccc77e2e2472b7c686c67af47271b586fa4ef471f3c29b891c6d57654d86fe54547171c597f61be979d1c5c7121c097791b5c00606646b31c48199157c55e78546a317985ee174a7b119fcb6e0bb8ac2398947d19dc67a1068e5e791440700c8405195c08a02185e513ee52e13e8321053d63205341e32b88c928ec8116043805207889068b044e33428522295414f2b784c62798b5220b98a2138895a96198b205343a32dc95ba430a1f106be47a6478e023918c1218f41075878b2a0b987a61ad838a06b8d6e364913604183a291a94ed194c6fa5f9464b14b81b5191dbda39f9c0d190cb3a8ea424309092fd138c81213844c762784c5130c4c2511463f042a43d187c10a670461304292650cec69a0ce460307fa36d05ec5964e1405b016817917fcbd293445fb042876917dc10a33f45f304285fd17bc10a17d45e70428601178c10a17c45c304285ed14fc10a1d1453b042873d145c10a66441fb04281f913dc10a27744e321186d5131c84619541eb04281e9130d89e4e944a302190bd11fcfc643243df393a20d035ca9a03542cb115a3b906dc67a4a741af042a661001cf96001410b0428a76042872a01387325b8418b2b784f5056cfb23ba91e649d410b042871a145810b06b810a138810a06b84c260a410b06d810a056847e05681ae06d810a03d84a1056c10a00d810a06d86ea0629572551875e857956a05687068db418b04281b6062804e51d878a1c183dd062c10a8db815b131810b0b28726149815a149872606d86ea14e82e61c193222cf818a53d9702191810a0ca8ade6c196e9062cb3e0b986ea5fc818a042827a0ca8ade8c197ed14ec7269fb945106dc1b614e85c216d453b06d853e2b881ae154853a1ee812a177c2e698b45cb2c6a46914ed4ea8a485e61728539170c1b613145534ae804e4c642ab5ef804e54a41b714f852606d82a914fc53e187a36d14fc61e131453b0b9864a394a28a143e0b219342ab1c981422b88fd246682aa1fb96261e6850d06dc2e63f481b6a07450f7d48ffe1149ded0aac5e21778eba876992214341b749c909614e80be0aa81b514ee48e3ae85e66a2410704181ee03483a1145c7265c144e30139579130c7265c244a30138676608447f1a99571109d5ee01394bd104cb0a86443df551981657a982100dc03654d43a3190a68e19441af0e8804e06b92b24ae920a50687ca0ed84c64dc41af0e8804e06b95710e8c63e0e881ae60893124c692090e8c61e52184c68ca43173838ad26cd42df37b85510b2c72605041af0b282de39b863e06b804e47086ea542957653695361a787561fa911a4438d0686f95690b7c1ae95d82ca39b863e01391c21ba950a55d952a53695361d88e3e9598976445956a434a1b21c194bd0b2ce6e18f81ae01391c20b2941a0e88fe252f42cb1a8804e1ba950a506952a53687620b48e3e959841a87a41af18f96e206b8fe217041af18f96e255197e260997465ef82ca3a6966e0c58f960f785b64f682e61c1981606b8d0e0b7980a23d85fa35489d66fe8f8213580550b7cdc21de930e4c5931a4c486ea07282de14597fe878a0565f742df2d78abe370867a0d08ed6109853e14e877a38f8b4e42a90ae8488c7e443871646a90da3b98a1e85e8f1a23ba2420b78be60a2871d06bd8266058dc23e58b4e4c393164c693121ba980206b980a354904e1048ade276843689784da4c08d95104d8165ff85ce31b80ee272889d06bc17627f867a0d08ed6109853e14e877a38f8b4e2d7861213889c223a90fa4848822207893a06b90d68908cd212282de1c743df18fa5910c5c6ea5ef966e19e8e3e14684c257b870660542cb18f97465f897be1de8e3e55183426098ed62db86ea5218f2e8db84122b282d284f852e481980a3a6966e0b290d643890de4348c7e1289092484a17660586b25ff80f231b97de0c583de11f45172798d0e1458512348848636584d619f474319e96da31b80ee488909212046b35d197e25ef877a1048b5e280948655183426098ed62d386b22b3980223a8e9a87c82ca65e8fe91ced122959471f31a8fed1c6d82601395751c5c9fe2cf91511a9c826551467f0158c8e2384677013851a57b463f1c9861e53d863e1c992da4b88d02565463f149863d191c27a0aca24a4c8463f1c9a61d187c72653d852618f43df0f7861d18fc726188e7de51445fb354878e79b45671ea86428e0456338f862114acb96)))) (q (q (q (ReplayFast.packedGroup 6 0x6e79d063dd9c1516ecdb283045ab16e9ca677f85aa76f45bb16e9d3a1699d0116ec5a216e9f61315c0865d4a441314c30a14e47a701387a50a9c2a60144c27148a505308d95a657a1f27574c0b305a5fa990872d301c10a1594bfb2f48c2e1198c751c6cbfa55da1a255147171c587192fec04e5f887026094bcb2f9a1391b5c87a25646af01386ae1b5495b27e87590eec04e60941932dc83ba0f3805206480a62564bc30019a51041e5f60414a5729581052efcdd6041488b222810517ec5fa041430f0c381052ebd3c20414ba362c81052e2e5d60414b7b8f381052cfd80e04144d313481050fdc3f604144db1368105132c4ca04144cf1338105135c4d604144df1378105068c1a204144bf12f8105065c1960414b1734381050fec3fa0414af33d981052b9cd1a041419f06781052b2c0067d24ac30019eb92a2c9c22e48a6a39c4a7727e8ec1299d53614c9529298df3e39f9fb51dfca822aa8aa6531457b1df9d76765857a75e47570019fc90cdc33691043930e48755295c3929c44a4f0e4a429078c39207845df0e485dd10bc39210b42170e48215238c3922384a230e491310d7c3920d749b70e489b50c3c3920c344230e4842116fc39216f41930e48191285c39243d447f0e4847d27ec3926d949df0e48e2508ec39208e49b30e4a1350d9c3920d9498f0e4915925ac3928ab49530e4a75524ec3929e249370e4898d247c3928df49070e4a5d913dc39213d48ef0e4a185235c39248a48c70e4994d22bc39290542fb0e482f922ac392451489f0e496e5217c39248748270e48f711f7c39284147cb0e49b011d2c3921d247af0e48bc9014c392014478b1e287ae11b84726d047af87f9dcd197c65e1a497c1167c59e4e09dd5167c5961679dfd1eac56a1f2478f68b996e15c9a011e0cae23b046bb1aea65a0af477f1df9e9a15c9e891dfc5a61639e81148c52204147775ff804e5554767133a0a11ccc062115891d1bcc7de1bc845e1e346f36d0845677346e339287651a8cd0a04146975c38a4d123c75e12344e3138810519fc30a04a46773db810515dcd8206b448f3e886ee123417b05e8575195cb068fd464b0e483d68e6462381fa0c236d8f45184c5525e1456715485630c29785154c04e545453f07b82f1149d17e8c0451f1dc9969139c74e888879111ed91a0414393154830b14781050bdc7e200141af1398105050c6ee3739281041c1ae53d804e5b881063ef92e25b5830a04283925c1870200081421eaa386159a4ee25a41430c2810a53d804e5b881063ef96d60e497061c080023b5a3722098b420d092da4b881425b4847a36fa40648c924207d90ee46299d2514a68a64295961cc96b61dd82f634586e111ee3720428fbe63d8eba19599221e68d7e18743930428a890c2c10653d804e5b896d63ef8e4a05081ce5b2940e8f2910a5b4959614c83925148dda7c4a7f614f41af53d814206b86225b241af53d804e5b8852604194f601396e25c281424788ae249c885e5b581ae5b490f25c192521c089b244386f214b8dbe17899223f48eb9041d4f6050810611e970619d810607394f60c2804e5b881425c096ca0e49452184882615896d21ea8ac21dfa639184c30a11e94f60418392514804e5b88a022b5861219f96d1184d6ca5c097068fb96d511ec10653d804e5b881425c096ca11e9c4683e8fb61d396d25b5910a199856214c8612209447b53d81065b28142188430b04194f601396e2050830a11e96d25b2a0fa188447b04194f61a8830a04196ca565970604194f601396e205087ae5b497024b68dc65b5853e8379242462a1e6209847a8fc94521a5a08a8bf430b5c0864a5c194f601396e204186061a896ca1c4866656587ae8fc96d614f85560c246a35c1814219dc6b25b2464b04194f601396e205096ca565a6c6188d10a06646139c98bbd041d70247881065b494f604196d6589867a01396e2042814218488262b5a0820ac97061a88b4e1c08dbe9019f4a48c944a43c8fc25c2461338f962619e81424a6970601396e23f386125c286765ad461301396e238f962619e81424a697063f385f62af90f21e0925646a90da8878dbe184864a9d045279f49595041d4f6227959601396e21498106188489f013a6a9209c82601394f1209d3225b8472f22988be2ac44c7600804e55643875e1869259b42332d58e120e1884230841b308c872e96b851e2808ad60bba27e2c58b0e2dc86de2ec8ba6209a0821319b2607c81b205ba1823998bb22eb8baa0bb82a6830a4f9225e096884450f6e1845679e423308c8e662ea88260bb8ad682088968d2850e8d54897830a3551abd7861be97e108cc2ee2b58a023998baa8208b561e1872e147a34a86082324dd86ae58996aa620472f860a0820bb8a022b582a62eaa0c21cb485b2169d5213f9c19216c50a13c9c1d1cbce661cb94c5211cc3a6dca14e6b9483b6e99dde2499dd520adaa66ea847270148272d582ee82d47a71a0868a53741071e98106) (ReplayFast.packedGroup 6 0x21fc30a212c5228db423b362810a301830a08e86ea319868612a92865f885220d091be4a3a36e608838660a8ede38e872288a82aa860981508ec4be2ff84da0c28d8a042867e212a67e21f8f323c8903e359852208e8f820fe91e6325a36e2a18aae39587de242a246331832e38a924e014487f2ff8d8a042a35a388a611212cbfe362810a212a35a359a54d212ce62362880f359a0111ede0460c88b8283047b32b78ace0af466721f954a19995251e4c0722f9892e83447670c287b51c4d52610695011bfc30a3cb439b0e69389059c052059a0651b3ce1237c81b21eb402b5118ae600a46c719f8dea381895a21e87ad161c87a18b43b31d3a63a1e443470d19ade6bc85866b543470d19b2a16c9b210d1c57e1639b5d03aca4e26b40e703983464d483b201380f203a469b03f85c2159460f36988ae17ac1b238a436308b836205f45d34f684a712984c5164dc066ea845a6ec455f1e6855e159449f52d93d90fec7ca56687de3e0436327084a66158fa2617435f05f89ca1b398363e8983d0d6c0067758d9277a42d76eb9bee2039be9093cb02a05424b3638d923ae41db1788565064c87e1979672199964d05ede0e75c84666bd410311884766b340ff05e9cdd027c6fe1c4953101ec0be014406b164830a4f640170b59815003c00e280a3122c68afe1d98105004ca8e2a48249003c1da0fe801217485ea027810a06488820f38b1e2a48a962bf84ce06384d20038f46005807a193806a68e9a2267f98ea66786c618397aa59280fe11788ca62b407b2808a0e29e8c4a817a4ee64ca34a0ae406b0c28a922a5864e01a9a3668299ee63699822f9813e24b860e415804e5ee406b2a48a96193806a01e8f0e093884a6338102631424f67e998e040c6c618397b501eda7a21298ed01ad8d22129a19005ca8e29e88ce076801217a8b1e2bf810a1348f460c28d921c68bc1004c24e3048b2222081da0428102306835e175a4f215a888200598ce63498c263986c601e835a0c28011005c30a15a813e1ec993669d9a1a67e836201a8ca21b1849e54c94ca427869a00547b3042830a15a807221287b264e9a2267f86c6004d532532869a19aa6b60049029212c0722f9892e4078a050d7d92e68d9a3a13396c62f998da003892e04f835641541031338101092cc6281741030938c12076810a0648b1e2808afe3d1830a040804e23687b20d7981e6018a1a2c78afe0428f46013817603f824a4f8435f280835e3c3884a61047b363a9a3a0d89939040c1da064810a2c78afe3d18a02040984255b835e63a9a3a6a380fe3c18d926a4435f0d7892e69e8f0e68d435f6368f0e63b410307688820408c222868b1e2bf81da0428f46064884a04088823088f0e55883fa0c283ce2c68a9229e80fe0638d723648cca3e0835e03d87b1308c10a2129a7a63b80722818be624b901e2c8c18e0034a1b6308a1a63949eb0c2a36d236d93e63b836269141db2808a0e49281da093ca7a2a388d236388d9076cb222a38a9629e808a9a188ce0c2824a6a5a50209341932c68afe06484d225941930f38a0e295a7160c28b222c78b1a2a58afe8db8f2e27a946e0df81da0644bef6408bee7878e867824bef39f8e7a783479b2e3879a09a9e161594b4b5a193f24e64b472d28b4655d458317c85821594b8f1798c4615949af35b89ad2ccdf3e1189e590d3dfb60d39b55191c6467009bce39e9c05191c64639d9bd52bdc5525444a9b54f8c922768ada460808e49a84c296c46df3f184c1085c4362808ace89c86de3968216241920128fc82e6289f2228f8df223e87ad1c7c3d21c7477f2a6877d29dc67e29d430315a8301070c1fe0704a9f0c28d4521fc68a21f451f3e8851d08ccd1208c48af19f88ad260c3da36a87ad0ced44a59741630588caa0ce898126dccc2540499b3538bee897a19620c89b636b40e707f834601380e50cec33a52246b315a86b11c7e6a626642cf0b38a9e1c79b912a7cf063c39b8d151c1766f143c380e84060f04527149a2a9150cae6257401382f90ba15085460048b8e127499b05280d2014487f013865a54b482748d85b51f0ce521e0458b1a286665ef453b14e84da785453b7bc9d9e78584d612f9bba15e806e249a21a04f91de831818308881810f7c3de1f0810a0c2853a37e8f263cc8dfe136867e9238a922a79a8a27e907632d85b60928d950f7c7c204284fa0c2853a3c88f263cc8dfe32ca67e2b884da3018ea61ed879232f858a0c6907616da17220997820f7482765799f615c9a150f7c31a2b8867e12883de2cc887e209816a26694311f0c10a13e830a14e8f2632ca67e2b8908a0cca48e0ba87c20c287b61e48af676e9b3278d84565234af73018af615c9e2e114948d2bdcc226b8845e523458b2bd858932fd9f268485726564cb30c2853a3798dfe3c9a232394810a53aa0c24209a26904426f0bf826d2f6c88601c8bda248917132bd8424fd89c26144c7b0c285b531ad37e69b460b0738609316dcfe)) (q (ReplayFast.packedGroup 6 0x5f821a0af8c7a18281ce4708e5e04c881d073c30a123804e4f698226008176073417f03c830a035843205f928608b82be05d830a10c80d612a848e60881cf1358645064c0f20c280d68db824e22b8c520c280f28db824e16d82be0428c0662d848e18284da135819207384be19fa6463cd855a1558b022e78baa2ed803200f80220fe891e9138d7207b85aa1748cae0138c5a7d5925e556421b123810a39286b9040c10208640f3148830a52380f210c830a1238c060a38682197869229697710a3c0f20c2810a1238c0616d860a31480361b882aa14c947639784b103cc9ea10c80f2136830a03584be042867e30186ea03d8f2212a92865f8834216d8b720b9982260a83863b791be4a387225ef83760ad832a021a07e9a094c61df8f92368844e1b38a3a0a397fe9488c6e02f86250a3c4be19fa716233828e35c9491113c08642082c638aa5220bc8c16480a6a50add82a38e8c062b58ade0ad437760a8e3a30183328118ad60add7fe6058c6e88a42a776e9e361169f4d086daea086899e6b6421b11c98d5035c522035420f0ad88120b140d701a84ca03584d612386661368c523bf820e088821a1989b8e0a991da824a7320dbcd8e1e242a703584da1239b8e2fa84be8099b19083c4da035848e19984be6a99bb6702820e3288bea6e698be6a9882a115a14a6ec40d71358516035848e6f68c060429baa16985a215c9c0e6e8a0a66ef426f822868501ec0820528079035c0d60c28522145848e301810a09b878e1a182a6305876e28e88a68db824e1288da238a42a7301848e09b830a148810a1baa36e09385b6314844e3bf82a613684be1239f767a785467d6426f1488c7a035810a99f80d665d8522145810a0bf83820df836e81fa08a9a9848e3018c5201a8f323c882220dda471035c4da0c28522145848e301810a314847e2be904a26a85b6021a0c209a85ba09b837e36da36e0b184a22d580d51edc4fe32689725bc8b85194c1925da963e19e9789027c09e194954d1eccbaa2e788aa2bc405f018805d0b7c2de1eb47933279ec91d7d4ce19e95250ebc3ae1bccfb23ce444b93aa01110cc5220f7c9ea093c3de042824e11282e62b88daa10c46e3042a67d199dbaa0869af5112c44a093867e3eb8c51112c44a2b8867e19983de2a788c6099a245199ccb2093444b1128ae28c283dd112c30a0f7844a42543df0f7824d112c2e62dc824e0428ae219f848e021a682177844a1b88ec5093c24e314447f2c28e9d093c48e19fa65a3ae8e46217847e13684be359824d196c71a001458b37c8e121eb454704f8ca21e4453b3d6a7965fa97e5040daea11b8101123cc5212387fa551810a1ba8f963ec8199123cfb2123852214e448f01387fa3c98d8a30186ea3e5803655e875e12395721f082aa196a18e43c448f013957a00d848e301453b1fea36d139cfb21ef4097349974602597e108ec9e608e42af1ee9f5108ecace28f882e321a5f103cc30a0ab84d612f82be2ff823a04280f23128c9668999aa36387b200c886e84388d103cc6ea0428c06362830a31480f208e82be81f844e3bf84da14e82a70a987a6139453b7739f767a79bda2fa813e32887927d68cba1db88c224386f23d4444f013819a608a2fe00d82aa16291010afc0f2314823a1368d8a301810a26a813209aa0c236d8f362d582be0b182ee02187b50a9cc061e9966d03cc30a1139822314830a113823a04282a636280f23bf8c060138c26530860a8c88132199853a3639ee9113c4da36282a6314810a03c81ce3cd8b3640fa64608e827a0c28c061ba83361828132162844e013895a3738abe29990cd113c30a301810a182858a420844e3a69e410cdc30a0abc52216d40f3314830a12a97e20a984da362867e319982260a8d8e0ab8f3680280f23bb8a16241852260297fe46f84ba05f42af12a982a38e9286301810a2d598160e1a22903ccc520c2928612a84da36282a63cd8eee042867e80289065ff823a830982260a8e3a3018c66300928e0e1a22a605a7b6521833603c9ada6cf858e6c742a71358c523cc84da0a98b2a08e810a099a10e259830a30182ae12a928608b8522363817e4a381766f184e71a498210abcc522ff8d8a19f82ae1f7880d0abc2a612f84da2ca95990a9cc523c88f3208ea07e2ff830a362867e30182a62db82ae139854632f8f863e28cb61f745473c88d8a35991e50abcbfe19f8d8a3c8903e12f84da1488d66363a0120fe88e23258a862ab8aa61f78cba2349432242a4d60df42a708e84da0c28c0631984aa4a18522363817e4a398221a4982a38ea22a6058a3a257854608b428f0ab82a508ecc522368c0608e98b60a38c260138d8a04294be182855a36c880d256c04e55a428f0c2823a1368d8a236a646605830a608830a551823a3018dce0a39d0a1a4892f0c2948d236c23a3628c06412830a22bc4aa5f882db0c280f64a184aa30198b614b810a21f8a4660898160e182d908ec10a2ff823a36aa67e38aa182) (ReplayFast.packedGroup 6 0x358062001807e3648d8a02281ae1e880b602bc0d6141408b0358d8a51880ca24540630358006022806201f8d9236280ae51880ca7569e5e7949e566bf889203740cb05295ba53b883e1f5a46a2c9a2f502bc0d600e81ae1e880ae02dd5ba8bd900902bc0d67569e5e794813e6eb407f0359e6656e80d21a3a51e6f281ad018c0d602280063d3803a02d806226e8d92363835a7f39b621cf8c9e5868136417907224391a2469807e4588bf9018c0d602d808a0018f4e00e81da3ee8d8a060813a32780ae0a184f2018835a6b79dda75f88922df8121018c0d6327828613c80626c48b7e05840630358bea327828613c830a105961a0b28136417860624391a201f821a7aa8b7e01880ce032421b27089be1cc41db0359dea7f39fb26d88c9e0d4a7da074deba2df9bf104ec0d602d808a3d3803a04ea4022df896e060807e47b91ea26884029b79eaa75f9eae21c9b11060c0d67789faa7ee88726d6413b03580b60228f4e00e81ae265896e02e813a41791a2058807e7ea88727ee407f327807d058c0d66d69b4e6a7813f327a7d904ec0d62faa7329229a9d02ec0d60d69ade77881da77640b7035808a001803a02f80ba0d69dea77889ba02d8d8a2209462776812320e8ae902ec0d602f808a001803a02e8d920909fce06b9bf2327899692189da1fc808e08d40bb03580be0228f4e00e80ba7ea8c9e30c946206b9be2265a73225b905e4688d2d02ec0d602f808a51881ae057899602d843612d40b7049a2e22d2408b035800600e8d5235b8d6635ca49677a873e7ec9e6621c9b62020c22a02f899606b407f30c8d2d01dc0d67f39c7a799807302e8991019c0d61bc406303581626f09e326cb9f3a7cd846608789264e34047013839900ec0d600e9fc235b875500ec92e03585220c2803a71c80460639eb213f84ce6fa82061aa403b035803a6d58062852828d018c0d60d3803b01184ce03580461489a3a68f803a0359bea0118062148818e7ac813e7e9808a02f812679687f6428a0c62cc9fb62309f9601c8922060406303580461489a3a68f806200ed4ee00e95b9018c0d6011852202f808a04988ca0ad4047035824e035807e7779f3e011846e1149fb68529e59011c0d601f80466d59f3e04e80be77785220199d1a19f8076018808202da6ee0fb9fc62fd9f96230a466023812228a864a051c2e20ca40b703580466d5807e7779d1a01d813a7e9852241a903693980b601e9bea08883564d640b70359d1a09482920d58b7e6fa408303580627778066746807601f80466d59f3e04e80be7e985227ed8bde30aa6e6159906a41c85e640d91a631d88822219f960238c1621581221928a120c182520a540630359dde0199d1a01d867e01f80466d59f3e04e9fa614881ae020807a09480627ed8bde30aa6e6159906a41c85e640d91a631d8882221a2f27e5830630588562848295018c1464178061019c0d601f80466d580be777852202180b67ed81d241781262308065074c0d602d9fb60119b56021807e7cf813a02f81461928566021807e14882a29404147035a0be41f807e7aca14a9b79e5902dc0d601f80466d59f3e04e9fa67778c662f78c2a05190724698c7231d8a6202d9fc5051c0d60f99ddd04ec0d602f9dde24685a219f9d1a021826a192807a06b40b70358882221876e7e540630359f3e77783ea89483e27e59fb664585a22308219011c0d67e9807e77780e2018813a8529e5a7cf93421268bf62fc9f967f180460f8856a24685a28449d19011c0d602d9dde018804641b413b0359fa67ed8bde846407f035813a71c9dde14881466d580822df9eb2326909e82489a20b09fa60749e5a439a2567ed88ba7cf8bde7e5846e01fa001074c0d607442c30359c7204e8b7e7ac8c9a429911213f8ca60519b5625c8cea7ed8d369468c3279641d3501a4ad051c0d604e9c7277780d62df9eb205184fe326909e428a09240887fe7ed82c20fa9f964269fa625c81d10b0c0d60b0413b0359dde06b813a36380d67779fb633c80d67ed8c2a7779bea01b9f3e0358bde364a2527f290723a1a2a10afc8821db421b1db9d1904ec0d60f59c726fa8d221489fa608289720869b5604e9fb62f69f960239f3e11b83c24e4413b035821a6d59c726fa9fa6082813a94682be796421b0359c727e99bea0bd821a7ed42f72f78c2a11c889242342db03580050b0c46a7cf42bf50180ba14290850adcb327ed428f0de9e59093cd921d5421b0358d8a1d5409f4be83be02741db035889226e8b7e40b9ba620e9dde0879246273917647741cf0358659064c0d62e3417f0359e1607641330bd80d713280d5042cad6812893503ccad20b040d714880f2136830a035848e04281320f7817e12a80f687397e23bb819283082d9064c3de035817e12a830a03d97e2136813203c848e8738efe0af84be301810a15e83c660884d60e193162fb9eee0159016163853635c9f6a3d29f7905fc13203ca1d6314413303c830a035848e0428192))) (q (q (ReplayFast.packedGroup 6 0x7f89e1a7ff9fce75288962f2406325181a22b9890e3bf89e6363806277c9e067848bca32891d2476a0be82ba6266bb82365089c2646c9d6d018c0d60c280063bf80627fe80ba751406388691da824a2127509d2a1ff83ea6b2845a5089cbd017c0d60118ae62438efe2b0805e7359d927b5a21241c8ff227d405f0358ac22b981ae251888a01181a22438efe01789e636380627629d827638bd23278ce2476a0ae9899ad208d942221640630c28efe0189cd27b480bb16b861211e84aa4a3a56e60840632fa8c9e338a7024769cce731a0920fa87fe1169abe5089cb1017dd9a7369ec27b6a2122f98c9e19b400b0358b5a2b980123d08eee3bc8f3a222804606b819e0c2890e195a44a0028d96665805e018947601fa76202e9cda7b79eda16b943502ec0ca7ff9d4a32880b9032cca613c9cc279f80bb16b825501fde1a75c84f2766406312a849e04a8905002c0d69128f3a06b830a3bf806236587ba66586060029dfa7619d6613c91be017db6e324a335002c0d6001830a3bf800a7b19d327fa9e7216b84f2159847a46f400b2fa805e47491da41fa0be824a2127329cba74d84961fd8c3200240630359ece7ec9e027fb806274f405f8868792338401303580462b981ae067830a2d68d6e13980121598c463c780fe822834a962805d004c04617080d60c29a0e2b987ba9308d8a35b804606b83da153862a18c8a562e38f1e385a60a13d80124538059018d1f2884405b21e8ab20368c61012c0d60129dbe1669dd5012c0d616b8439011c0d62b981ae012805a01180d619f8a5606882c637f80622bc4047035830a01c805a2b981ae012861206882c68508ad608c819619f896a9a08b72683823a310804601f982259b869202e860e1b3944635ba60902ecb7200ea1f21ee82a5011c0d62b5823219f8ae60c28f3a2bc87b215781b2011407f0359a0e34984aa0c286121e98ae6843807e3c7860e0ab407f0359a0e19f94463648d6e0f2a60a1b38ab5016c0d601c804a2b981ae0c2805a04a80d629580b206581a22bc8ae63ce8d921958eee3bc8b1e36287362dc830a05f863e01f884228b830e161874901fe5a652380b648d405b035847a683830a38685da0168f964a184aa00591be4c4982260a97e22d08abe1308e3a07a980a0ce9179016c0d63868ae606b81a2012805a36f847a683807209e830a04a8a5602c807d02dc7d608a810101fd47601f948d02cc0d623d84c221d81e635a407f01f804e55e956655a957238e8bba2af869e845407f608982a605954638e8b4285b8c6e9c597fd01dc0d60c28ae606b819e8db40730358ae606b819e31e40633bc8b120b1a1422b582320ba86d622a405f00c8061012c0d60998a0e2b981ae065819e0c2804a3ba905a01785b5018e4020bc405f00c853d012c0d600c8ae606b81960678c7a14f80d62d6830a2b981ae067803209a826631e805e0128a0e01888f686584c2275a46a3c78d8a111a36e0a885660d1948e1c9822630e40630988266283804a00c840602d82f2279a40226689d1017c0d62b981ae0678c7a035804a00c8ae606b819e0bca40203586dd016c80a0ae404722a87ca3f5403b1d8804e5ef94761de8035000cf4e00e806201c80020358d8a35b8d92011835a7089de21ed897202e9d7d011c0d6011805a6d69aaa6d38c9e30a87b625c9b1234b8b7e47a88226a7405b03584721ff9072469805a71d9c6a22485fd016c0d611c80b2016805e7ea405b1ff905e46884723278c2a34c8d2e0729399011c0d62fa9c6e7ee9fa232787b67ab8b7e6f98d3a2499719000c0d601c8062001803a77a9c7a6d8800201d9fce3ad80d63278bea9228136417906e243a0be8318c9a7ae8b7e6fc804601640770359b6202c9dea3598d724b39fbe7ec805f084805d01cc0d60018072032807e3ee8075032c0d63ec921a7998e62031844901fc07e03580720188f4e00e9d5a70c80d60019e663628d6e3649e567979e5230a8c9e1ed89727888d2e2df91ea2089bad01fcb6e62e99aa3988b962ea8c5e01f892a2c18b1e0328f925bd863605f8faa38740cb03580c602d80ca3fe8b8d032cad69eb40b7021831e047407f03580c618e862a1a6817e9488bce387407703580062db8bc2799a4ee62e80c666aa51a3e38d963988c5e18e862a2ac869a0c78c5501cc0ca035841601880063d3803a01f807277a9c7a01d9fbe35c8c2e7ec923a6fc81529568ac101cc0d601f84160188f4e00e8d6e36480b630b80d201c9c767ea923a0b58b7e9569eb501cc0d6327807271aa7da6e58b7e71084f258d40d30359c2201c9de1032c0d6001807e0228d6e035800601f808a0188f4e00e8d9202d845a0d69c2277887b64099d7e2df9ba502dc0d671b9fba7e890261ed9be62df9ead022c0d6022407f03580620018f4e00e8d8a3638d667f39c7a7ec90261ed81d1018c0d6018807e105800602d8d8a14140b703584169d640830358081022ddea116873d01fc0d6001807e9258d6e799407f) (ReplayFast.packedGroup 6 0xef90fe461914a47e8455117c8ea34a965e072a2c90d9c52201a425b07f8c79090cade0ef421f2638b3d086c1ce0f9421326f8151080cabe55a40db084821e0364157048821a084820204f4153071804e55940e722a8b5a08c40cb27983bd011c2da09680ca0398d8e36280b60878045039c0e611d845e09040cb03283660558d8a05444db1f78429135c9f20ef44cb134895d131c4b606b44c321983bd064cc16064430b32792c100ec30a00e44bf0c2a4c112cc30a1f440970c2809512bc30a14e44a70c28711128c30a1d743b30c283b10d8c30a0d8435f0c2835d005c30a005449f0c289b5126c30a5ef44970c28af5124c30a31a448f0c294710c7c30a0c7415b0c2815911fc30a1a9446b0c284ad08bc30a08b44670c29285118c30a3a644570c2928d114c30a479444f0c2a63d112c30a95c443f0c2931110ec30a5f844330c2954510ac30a3f544070c287bd0f4c30a1ee43870c295ed099c2667fd434b0d180062df80550a4ca3a38b40830f4a1f2235947d003ca02003910500dc87e0c28fc611e856624b80821a083660e18035020c52210a80820a483220c2842a1a880820a4892e11e93da0ef80ee2b88fc608a8dfe159876e420802a1f4a80a124844636381010a4cfc61a8822a37f847a10191fe3f186a208a847a159a08a03f408311e8fc61a8822a19f8292324834a10c80820c2882510ccfc624ba23237f8322420843e040442b11e8fc61a884fa08a44270c285cd100cc66226892d0ffc30a10943fb0c298290fcc30a60040f70c280f612a92865f886fa1598e1a2cf43c32279b350c4c4ea2ef42d33e586a20a442272c08b2608942ab3a889fa3078355053c0023eca04e10d85f61f740ab02a814d06cc8f68d383bd000c30a03583de0ef8fe224b800201383c239b8ac631b91c21c682aa1d4a2261ce9225000c002027c38a0f940030c280d61c682da3f897be24b83be2b18c6e38fa22619e9212000948606c82d2464a36e48181c5000c30a0f780d61c682da0eb95462d38ed60ef8ac63f897be24b8c6e88992164438f16333867a0c4981638f8f1236f809e8698f2a2d4a0e21488001027c30a3f880d60eb892e0f783be184809e0e286520b683e631b8dc62dd95450fbc30a013957629282a90fac30a0aa43e70c283fd0a3cd529e8412b0c28719035c30a04a83c2608867e3eb80d5050c67e0a3412b0c283be99e83de00e82623ec812a0aa84c60a3814255198168f797862cf8dbe43f8c7e48597de59b41430c2812a0a382621318ac63ec804e55a81421548b3e36f90fe31f92165f7892d050c1421bb82d9071c30a07195410f8c30a52143df0c280350f6c30a24b8e9a1d043c70c294750f0c04e0e295710efc30a1dd43bb0c297450ebc30a0ee954d0d3c63e0d340f315987820d5807203c8a750e6c30a180438b19f838a3ee8e4a2548ec50e4c30a129438b0c28ae221243871bb847a159437b0c284c5073c30a14641630c281cd039c0e6032846205840d703583ad09dc0d609d437703585750d9c0d62b2435b03589150d5c0d61e6435303586990d3c0d6157402b03580290d2c0d62a642cf03582cd055c0d6055434703594450cec0d686e432703584e10c7c0d61ab430f0358b89096c0d609643070358af10c0c0d62de42f703586210b5c0d616742cb03587ed0b0c0d60c042bb03587a9033c0d603342b703587350abc0d613042a703592cd0a5c0d6785427f035827d0a4c0d634f428f03583650a1c0d69d6427b035a189099c0d696e42630359a0d03fc0d603f425703588ed094c0d6687424f0359bad090c0d679542370359f8d08cc0d63d1422b0358f39089c0d63d0421b0359c6907ac0d671d41af03581ad076c0d67c041d30359d1106cc0d668141830359a4d058c0d66d441530359f39052c0d6794413f0359be104ec0d66a741370359dd5048c0d66d341130359c31039c0d66bf40df0359f35036c0d66e540d30359aa9032c0d66cb40bb0359bf102dc0d67ec407f0359e6501dc0d67d240470359b61004c0d67c4400b0359c79001c0d60048ae61cd800601181ae068819606785820f6800a31e40730358c45004c0d600480060118ae606b81a23648d6e01d80720b9a2960e283ca01f99b6044a33101fcade274822a0c9406306789e9017cb962ea85e9004c0d62b9867600181ae0688196067830a19f85b6002c96a0e040070048006035867e13040070358b5a2b980123d08ef23ce888a06b81a2065819e0c280063138d561ef8b962ec8d720e4865628a842a8cd40070c29476035830a004888a1ee8ae606b800a2518046068819e2438efe017806213f84f201f800627980b602e80ca704a70270d40cb035800609080ca0c880e5032db0a9c09ab902ec0d636380062169d6a75882426b3888e1f897fd02dc0d618a869901fc0d606b80ba02d807e1c79c2902ddd2e02d40bb79f871e72440b70358bea88691da8249c4e0fca6b218a8d8e02d8769018c0d6251888a2b9890e3bf8062)) (q (ReplayFast.packedGroup 6 0x44383de025812a0d0a0de97b840a3b980b606091522f8848a244880618641073b4828e005811102ac15a005800a05480020a386b2159804e0fe8ed219f82fe08580aa49481060f981130259969041c9da10d8e522b68c920f085ca89740ab0568ed22d3910e01e812a05c407b443804e50e815a00583e604a812d002c002013896e005852201a81ca044807a041874e00281f29688b720bf83fa34a83de3b7a7962a29252496837a31f910e45a89862c583be04c815a04a8b4e05c83e627a80aa04b943905cce52896413301380362d6823208e83e636f943a2af99d22d08a2685483e1002c1061d3807a044852201a81ca005804e19f83fa34a83de3b7a7962a29252495925a0de8c7e46a916a2618b160ef800a35b81ea723812a1c080362d6823208e89f60f98dbe50e91da38e8abe3a28b4282b8a262878bd20a28801002c0160d1812a00241071488c7a04190460004107044804e148896e07c83fa34a80020bf806a07280169c386b62ca83de02581ee3b7a7962a29252496837a31f916a2618b160ef89e62e883ca50e88160a0a7160f8407b2cb8b263b38b06044852201a81ca005896e000804e04c874e05ca6a696883fa34aa4762a29252496837a31f916a2618b160ef89e60418ba2195807a50e88160a0a3ae0f8417300092960cd413314880029c38c79044c52231e8fe2000c1e208b801605c8226013843e0ff80020fe8796074925649691aa42c892e9f1806a04483e600d893a08f41135b68131000c1e20ff852201a804e089822e098837a05d8172072801625b84620008fb23979bb25169c3d000c1e20ff852201a892e0138462089822e098837a05d817225b81ca0008ade0e283e62dc815a095943a280a1f204a8112516824d095c67a38f80160954263013843e0e283e638f80022dc801609880aa056943a24b867a095d29a0f741e30e58365074cd2a23c417307483be095817205441c707d815905cc226071836a05c81e20f941c708b81c60ff41e32198c3631e41c7089892e106886627684360058ade013867e0fe8522390879601a81c60de829e05d83e6324953e56281e202398ba00f8a0e3de8a220aa9bb1071c01627481c634889890a7ce6e089804e19f852201a83fa0b984362da8ade0de829e1a882ae3218906282a25e4598d8a08a42af480810a8ec429f05d892e19e8e6e1e5841a0058226013815a10a846a1ac91ce495856650e91aa4368a020ac861647da1f214ba2ea6ec8dbe13385f1095c22607483be2b78b6e05489da2199df64bb91d62c08b1a24ba1f208b841a148867e0de806a9b6825605d812a093422f0138499086c1720f941d308b81d2220829e005804e0e1838a086429f01380020fe423f05686b2159422f3d383d2005804e0cd849a089867e148806a0f689de0f942270898365071c04e06f81ca80f81c5089c04e0ea83e1074c04e0fe41676fd9b6a720411b134a3128388ace0298c1e91383ce042823e08a823222a8c86364a155042c08e21f810a307a312913a0821e1404b01282267298596074410b21f808e0468cba305a26a913a07622f81661a88109059db6e820860e3c782ca0d4410b19f810e0ca8a022a8810a0b8816606b42270129d01046c87e089a0820a7811a2bf8b1e08c411b21f8226046831a179411b21f808e089a082213829e04688a622fa0762e78b960ad81fa1cb8bbe11e8e6a178862e0e08c79089c6a219f887e023822608b810e0d5805108bc08e2148b9e0b08565089c08e00f82260b18b560bd817d089c07215941f700d83e5073c9ca0de417300581cd058c1f65128f5a3d58d2229c8a5e0dc8172465415b55d804e0eb413389383bd03dc3b241e40d7005904900dcfc600d80d6380856637f85222df84ce00180163dea43209b40d73f186a208a40170058132159815a0b640431be83dd005c01611e8161005c132010801610e89ba0588f961a8822608a82da119843e1be8566035822e03d85be148835d03dc5220d840d71a882262d6834a25840430058f96058826203581320e48365005c1320588f960058eea00986a2089822a0b6804230680f656687de8048312159815b10e86fa10c40f706380430588f9600583e60b4804212181623e58eea0358262148806a24b80f6467a012953874e38d849a11883ba071837a19e88ea072851242d90ae3fd90da29b897d03dceea00981421a8822a3508d4a35ca02e087803e159a08a4149ce9010ceea00980d605082621a8822608a959a06b85225168f7a0108d4a35c821e159a08a90c9ce9010e0120568aae0df402701080260f383d60c940d71a882268138d524758e6246780d61d940170d98f9605886a20b6846612a843a1be856603d80160f9843e08983fa0f1833a2c18456117822e0ab81c612e83be04189e60d2c4ce0d2445f38e8f96058822a36f822611781c616f86420ef433b0b6846612a843a1be85660588f960f9843e0f183fa38e80f600586a208a8dbe089833a08b845e07185be) (ReplayFast.packedGroup 6 0x1dc01604a80021a78075014cc1e02980620518c1e02980620f380520ba8332033945607241c30298c1e01882ea81041870c8839900fc03e09f4177077820104ec1de12940ff07784a103cc1de12740930778a65020c1de11f40730779569017c1de506405b0779579013c1de4ad404b07792ad00fc3de1ca86c21af9e8d001c00641880160d9803e04b8c82362a35e0568116099403f1598baa2e5800600f804a1f9805a0138baa2e580062d48695016cb9600f87e6012805a2d489562c388fe0248b961f98566001892e017871628082968d78a32393808202b405f0248baa2e9867e09aa006851820e014805e23586c5016cbaa2e5800638b803e1c3817d012c03e1598baa2e58006378804a0168e2e1c38295016c03e026804a9a0892e001815a37883660059062159817628b8a3a04580ee099829a0618d6e049805a39982b9012cde20d9906215980060128de21598baa2e5804f38b807100fc36641885662e580062578de200f80fe012a60601c404b05d8116012403f00f895e3788baa2e580060a48b960288e4e2e980f100fc95e37881ae1598ba6001a35e12d830e01c803e2d4a165001c366001816600d804e2b981d204e852a079854205d906215981163788049013c0062b9804e0c18166015404f15980062d68ae619f804e0598542074a27a30582be23e8982162823a0299cea0458365061c1de2dc81f20709911045c9c6054404f19f804e04488aa3628345013c006059836615081d237881720458b1a2c388fa23f804e368867e24b839a090808209280520b882460404007077800636f849624b80ca08689d600580360f98cf605440630908ad60724007077849601882960638b5a2b9800607a813a06141eb001a542378802b3648029061c1861038de21338c3d041c2420e64063032823209c806208c8b5a2b981ea3bc82f60988a4200d942e0418005098c1ea08ca08a00f8b122c78b5a37887ce00141eb3648345018c23236a806207a8e2a2b5839a08641eb08c8a7e29e8daa30680068a682722d687cd018cae63ab8dfe37e8ae28228022072806207a42332b9820b364822907dcc6e07d410736aa29a12d40cf0338105059cb7e1338005041c106014413b2c08b2608c40d304e820a03440f703d8452059409702581a5095c94203e40030f1800210c424f0f1841a0fa424b02c850206941470a88145066c6f60f7410b066810a06941c7005a76e97981c5031c0c604942471408ab2049816108bc13208b42372b5823508fc0520b8854908ecc1607242370aca30e187422f06084c206641ff01e84c2069412707f8125089c1fe377411f07f811d07bc1fe07b41f307f81f101ac4d601a419f0678069086c9ee01a42170918069039cae6039405f017a35d07acb5a09d41e72b98279078c4be12441df000848d074cae61f640671a88065049c88204941cb220885506fc88221341a723783bd066c8ce0ef418b23483bd060c9da0ef417b22e83bd05dc82e0ef417320d83bd058c8a60ef413f22883bd04ccc920ef412f32183bd045c8320ef411332383bd043c8b20ef410704383bd033c1160ef40b321b83bd025c86a0ef407b2b683bd013c67e1eb404776f856e76a404305e850e11c84ed000c04e01183860118c7a01380020fe8016112809d002e30e0144003013800202c82ee011821a0028042915943a2ae83be85c8c79010cf4e0c7400b3d38016013800a1588042066400b00080b20868ae2394879e3d3804e10f82ee0028b6a0cf8046915943a2d08036056810645e80ce36f90321f08d863208c8a358809601e839d041ced22d9801605889e231e40cf000821a01380b20bba45650e8b425388a2502cc0461bf400b0028151025c406077407b2c989020b74047000800a054828e011804e19f800a054801600083fa2d8852201a80360f98e3a0c783de0d08ede8e49252495913e01e89ea107a08250e89fe2d09152239a2c20ef80960fc80ab47e892d025c6a227580b229587d901ec04e0fe804600d83e638e8016000800a05485220c783de8e4925231fa1223b7809627a83de0d0804e19f841e820807a293943a0ef83f617e8bae14b8dbe1b990fe12180060de407b107818a2934047056800a054801600082fe0a386b215980aa01e8e520f7809604a8046848910e9caa0de14b8dbe148864e09285ee178806a82c84ce033404705680160028152000828e1ac856601e812a0258e5202a804e0fe8ed219f8b7245090aa4948f5612b8a5229a8d22041852201a81120dea38e38c81be0798a8204b84868188b7e14486d28fa841624ba5fa011412f0008e520698b16295a3ea47281ad044c90e0ef804e01a84b210081760c5813e109a33e08d410739483be01389ba278806a10083aa0f88d92923407b056804e0028152000828e0fe8ed200583e604189e201e9252044407b0a3815a00586b2159804e0fe8ed201ea1be27a41070028152000828e10a83e6056801601383fa3b48b622d38106494a122))))) (q (q (q (ReplayFast.packedGroup 6 0xe8002005802605080660c0817636f8b360de81520fa83c601c8b5e23a8e9227f92124a090d21b281b624b402700180020cd83de05686f621f824200482e600583660de8152270892e0e8824e0528d9201f40130f7801205683360f7887e0b980020fb83ea1598e3e19c89765158071004c0020cd80163ec8eea009a04e0538e56159855a1bb8092004402f001837a05482122188d2a00ac97a071401f01e822d003cbb62f18baa1bd86ee056821e15940070cd887e007800624b800e35b80822c581aa005802e0d9923692580420888591003c00e2c5801e0d9892e096839a00a80ee011a2e204993a200f40472c58006007890e6b99aa20489b7a6dd81ba01b8c9e15f825d00fc2e62c58006007808206b81aa00f836500ac01e0d9800e0968b1600b839a0b98b72001892e02081ae06a81b2090802a069803f015837d00ac01e00180822c5895e00b8aa62a3816251f8845003c3660968b16001801e06a895e0d9800e972811605c802a00c837d00ac366007800600a812a014400f007800624b802a2c5808206b802e0d9a69a05a8b9a2e9896253b8b5200381b20158095003c01e001892e0208b16257802e00a81ca04a808e0d640070d9839a0d9825a0038d6e00f80460018fba113404724b84ce00b95ba1f1810100fc00e0018d6e00a803e0cd802e1f082ee06581a280a96461f1a07e0bc842d001c3e6003802a10a8d6e24b84ce056802e0d9804600187c662ea5d202b83de1bd846203f80f270b4007011802a24b84de133802e00781021108b962ea80060d382363874047003802a10a8d6e24b84ce00b804604083364aa828e1f540470d987c64aa8259003c92e13784ce00a802e0078d96011802e005892e88c98f20228ae20cd8b723b18a9201884620039e7a11b9d71018c02a01a405f0ed805d014c15603680d100bc02a362892e00b804701d83e500bc01635e8d8a24b8d6600a815a007836604c80ee011802e6e080b6099a2e20188715011c0160118d8a24b8d6600a8366045812a8e3a14a0a140470079a62020402f0078d7a2579a6236280162439fee7809ff27f5830a00a801e15a802e02d80de04d82d615c8bfe3aa85c6076402f15a802a00780467d99dbe16c857e7d8802e7ba404715a802a00785960b59e02011802f2ff8eaa171402b0078ae62d6816625888fe23e8082131401f007816600584ce24b81a20d9802a03280c63648d8e04a808900ac01e00584ce24b8d920db401f24b80ca27583660e6825a00a801a0058b161049236007838a66283e60f187460fa401f03b839a09682e6014802e0078126026405303b839a09682e6014809b80a83e610a8c6e3639b8500ac01a00a408b022807d020c00a132406b0668159010de0279d845a7f9403303082e6047402336c8da205f401b00c801a008817a043a30a0e64033096802301a801b005801a0f980320088942251893e086a5be3638d92020892e0158c6e722820670140230d980220104083364a53224b4043028800a06480f900cc0a60028031006c0a6002801a00cc032026837500cc08206b8216251a4cd008c08e0288185006c01a0088032029801600284b62e68ba603e821a36380b9006c0a6005800a02c801a0238d8e12d8ba6364804224b40b3028800a02c8566364801609b80d502cc06217940a7007808200b801600280be251821a06b8d8e364815e24b812620a80ee0819ab5028c01600280a20af808202c80a600b80ce0868d8e364892e049822a04a82a5033c0b202980a202fc02e0d980fa2e588b6005800a02ecd9224b8126010c44601040b3028893e28d81bd029c00a028836602080a625181ae12d8b9a0f582be2e980e605681ca28b8a022ed8016364a5be24b81e203b87ce0b3a69e01599560be817e18b834d029c0fa933838e0dd409704a8359020cc0e09540633838239015c15e014c0be07b403f3948e6210a400b378800a8c4887e00f8e960f9403f046815a8c48706020400f24ba1f204e9e45002c3660e684ce002803e003817a01488fe134896100fc00e002803e067805223f8b16086896100fc0a6049802e014400b30780a60028fde072400b032803e0298b160038c1e01884ce362896223f800900fc0a62c58c1e00f8fde07280ca133805500fc0a62c580160038c1e0188366133a5be00fa30a033403f00380a62c584ce30780620f38d72359896223f800a07281c208f400b0f381a602c8009003cc1e02980622c08b0624f894e2528b522d681ca0d9818e02e800e359a41e069400f0058c1e02980620f781fa00383ce982809636588e204f812e26987ae03382e62ac89b236c83d200f40cf07c80f5025c3ce36281de06980962aa87ae0cba52e36e40bb0638b0624f894e2528b522d683660568c1e02981ca2c28b0201883de07e800e0f3a46605881d202ea60a36581e6077816e2ac82e203340bb0058d6e051822202e41e79828d9607789a62ac82e607c41df27e84d9074cb5a04a414709985d60638251) (ReplayFast.packedGroup 4 0x35d8c0900ac366090805d003c366041803200a8152130801a8b6801219f801600e80b600f811204b87ae00383dd00fc006004801a005802a05484c200c803a02d810a04a403b001842a362810900cc02a05484c2006807a04c801e07f808e005836619f801a096802a054803a2dc892e00c8ab23e48e520fa824e19a9e3900eca0e2c680ea6a1402b00183c6004805a1dc837a005802a0d9401b00183c6004805a1dc837a005836626e801a060815200acd2a2e48a6a00a401b0d9839a001801a0d9822626e80270f9803a009868224b403b0d9825a0b983e62b8867e004856680a964699285de02183d23948421009c0062b8801201680360568ed20de8b460f187720d980161c287ea445911a447944a443913e1b68f562f583ea2948a6a36f84026cd401b004805a2b1802601c801a66183dd006c0060f1801201687720de80160d9925646a801a21f8ad609682e600ea37636f9c563ca815a67a856500ec68a5158565009c0260018012016837a0f18772149815a2068b3a26e804e012801614781c62bb8eda00e90fe81a91863d2893100ec6a236f8209009c0060de8366495913e02a401302783363f880160d980120fa83c61d1892d004c00600483de)) (q (ReplayFast.packedGroup 3 0x4aa1f5002c00600783ea21f802a0de836600389c205484c2006a2da2da867e004801604c811204b83e624ba5761eb83a60938a0a0ff82e62ac91660028032159a6860ae400b001867e0de836600389c205484c2006a2da044812e1eb802a2828b6a21f83a60ff82e62ac818a002802100cc92e0f98c660389dae1208f2a424817648881d5007c00621f802a0de836600389c205484c2006a2da2da867e0bb801e044812e26ca71a1eb401f001801a0de836600389c2054802a21f801e0f984c2004810a10a807624b401f00182ee1308b6a00d813200781fe3949b36023875a) (ReplayFast.packedGroup 2 0x6837a0f1801603b8d8a6e08d6635ea4529469ff26f4a422721400f001836600281ce0f18012016877200b892e003869e009400f001892e006836600281ce0379f5e07d8129002c00600683c6004805a1dc837a0d9801600389c205484c200a801e0fa800a042815a1b6892e4989122))) (ReplayFast.packedGroup 1 0x20d9839a003892e001836600281ce)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1.H3 := by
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
  have Z141:=m.sepC 3 (by decide)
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
  have Z182:=zu 3 1 [1,11,35] (by decide)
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
  have Z262:=zu 5 0 [7,13,37] (by decide)
  have Z268:=zl 5 0 [4,7,1,13,21] (by decide)
  have Z269:=zl 5 0 [4,7,1,13,37] (by decide)
  have Z270:=zl 5 0 [4,7,1,21,37] (by decide)
  have Z271:=zl 5 0 [4,7,13,21,37] (by decide)
  have Z272:=zl 5 0 [4,1,13,21,37] (by decide)
  have Z273:=zl 5 0 [7,1,13,21,37] (by decide)
  have Z277:=zu 5 1 [4,7,37] (by decide)
  have Z283:=zu 5 1 [4,21,37] (by decide)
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
  have Z308:=zu 6 0 [7,14,22] (by decide)
  have Z309:=zu 6 0 [7,14,38] (by decide)
  have Z310:=zu 6 0 [7,22,38] (by decide)
  have Z320:=zu 6 0 [14,22,38] (by decide)
  have Z323:=zl 6 0 [7,4,2,22,38] (by decide)
  have Z328:=zu 6 1 [7,4,14] (by decide)
  have Z331:=zu 6 1 [7,2,14] (by decide)
  have Z335:=zu 6 1 [7,14,38] (by decide)
  have Z341:=zu 6 1 [4,14,38] (by decide)
  have Z344:=zu 6 1 [2,14,38] (by decide)
  have Z347:=zl 6 1 [7,4,2,14,22] (by decide)
  have Z349:=zl 6 1 [7,4,2,22,38] (by decide)
  have Z350:=zl 6 1 [7,4,14,22,38] (by decide)
  have Z351:=zl 6 1 [7,2,14,22,38] (by decide)
  have Z352:=zl 6 1 [4,2,14,22,38] (by decide)
  have Z353:=m.sepC 7 (by decide)
  have Z354:=zu 7 0 [6,5,3] (by decide)
  have Z355:=zu 7 0 [6,5,15] (by decide)
  have Z357:=zu 7 0 [6,5,39] (by decide)
  have Z358:=zu 7 0 [6,3,15] (by decide)
  have Z360:=zu 7 0 [6,3,39] (by decide)
  have Z362:=zu 7 0 [6,15,39] (by decide)
  have Z364:=zu 7 0 [5,3,15] (by decide)
  have Z366:=zu 7 0 [5,3,39] (by decide)
  have Z368:=zu 7 0 [5,15,39] (by decide)
  have Z371:=zu 7 0 [3,15,39] (by decide)
  have Z380:=zu 7 1 [6,5,3] (by decide)
  have Z382:=zu 7 1 [6,5,23] (by decide)
  have Z385:=zu 7 1 [6,3,23] (by decide)
  have Z386:=zu 7 1 [6,3,39] (by decide)
  have Z389:=zu 7 1 [6,23,39] (by decide)
  have Z391:=zu 7 1 [5,3,23] (by decide)
  have Z392:=zu 7 1 [5,3,39] (by decide)
  have Z395:=zu 7 1 [5,23,39] (by decide)
  have Z398:=zu 7 1 [3,23,39] (by decide)
  have Z401:=zl 7 1 [6,5,3,15,39] (by decide)
  have Z406:=m.sepC 8 (by decide)
  have Z455:=zl 8 1 [9,10,12,24,40] (by decide)
  have Z459:=m.sepC 9 (by decide)
  have Z471:=zu 9 0 [11,13,25] (by decide)
  have Z472:=zu 9 0 [11,13,41] (by decide)
  have Z476:=zu 9 0 [13,1,25] (by decide)
  have Z477:=zu 9 0 [13,1,41] (by decide)
  have Z478:=zu 9 0 [13,25,41] (by decide)
  have Z480:=zl 9 0 [8,11,13,1,25] (by decide)
  have Z483:=zl 9 0 [8,11,1,25,41] (by decide)
  have Z484:=zl 9 0 [8,13,1,25,41] (by decide)
  have Z485:=zl 9 0 [11,13,1,25,41] (by decide)
  have Z488:=zu 9 1 [8,11,25] (by decide)
  have Z489:=zu 9 1 [8,11,41] (by decide)
  have Z499:=zu 9 1 [11,1,25] (by decide)
  have Z500:=zu 9 1 [11,1,41] (by decide)
  have Z501:=zu 9 1 [11,25,41] (by decide)
  have Z506:=zl 9 1 [8,11,13,1,25] (by decide)
  have Z507:=zl 9 1 [8,11,13,1,41] (by decide)
  have Z508:=zl 9 1 [8,11,13,25,41] (by decide)
  have Z509:=zl 9 1 [8,11,1,25,41] (by decide)
  have Z510:=zl 9 1 [8,13,1,25,41] (by decide)
  have Z511:=zl 9 1 [11,13,1,25,41] (by decide)
  have Z512:=m.sepC 10 (by decide)
  have Z565:=m.sepC 11 (by decide)
  have Z577:=zu 11 0 [9,15,27] (by decide)
  have Z579:=zu 11 0 [9,3,27] (by decide)
  have Z582:=zu 11 0 [15,3,27] (by decide)
  have Z589:=zl 11 0 [10,9,3,27,43] (by decide)
  have Z593:=zu 11 1 [10,9,3] (by decide)
  have Z606:=zu 11 1 [9,3,43] (by decide)
  have Z612:=zl 11 1 [10,9,15,3,27] (by decide)
  have Z613:=zl 11 1 [10,9,15,3,43] (by decide)
  have Z614:=zl 11 1 [10,9,15,27,43] (by decide)
  have Z615:=zl 11 1 [10,9,3,27,43] (by decide)
  have Z616:=zl 11 1 [10,15,3,27,43] (by decide)
  have Z617:=zl 11 1 [9,15,3,27,43] (by decide)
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
  have Z904:=zl 17 0 [16,19,21,25,1] (by decide)
  have Z905:=zl 17 0 [16,19,21,25,49] (by decide)
  have Z906:=zl 17 0 [16,19,21,1,49] (by decide)
  have Z907:=zl 17 0 [16,19,25,1,49] (by decide)
  have Z908:=zl 17 0 [16,21,25,1,49] (by decide)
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
  have Z953:=zu 18 0 [22,26,2] (by decide)
  have Z954:=zu 18 0 [22,26,50] (by decide)
  have Z957:=zl 18 0 [19,16,22,26,2] (by decide)
  have Z958:=zl 18 0 [19,16,22,26,50] (by decide)
  have Z959:=zl 18 0 [19,16,22,2,50] (by decide)
  have Z960:=zl 18 0 [19,16,26,2,50] (by decide)
  have Z962:=zl 18 0 [16,22,26,2,50] (by decide)
  have Z982:=zu 18 1 [26,2,50] (by decide)
  have Z983:=zl 18 1 [19,16,22,26,2] (by decide)
  have Z984:=zl 18 1 [19,16,22,26,50] (by decide)
  have Z985:=zl 18 1 [19,16,22,2,50] (by decide)
  have Z986:=zl 18 1 [19,16,26,2,50] (by decide)
  have Z988:=zl 18 1 [16,22,26,2,50] (by decide)
  have Z991:=zu 19 0 [18,17,27] (by decide)
  have Z992:=zu 19 0 [18,17,3] (by decide)
  have Z993:=zu 19 0 [18,17,51] (by decide)
  have Z997:=zu 19 0 [18,27,3] (by decide)
  have Z998:=zu 19 0 [18,27,51] (by decide)
  have Z999:=zu 19 0 [18,3,51] (by decide)
  have Z1003:=zu 19 0 [17,27,3] (by decide)
  have Z1004:=zu 19 0 [17,27,51] (by decide)
  have Z1005:=zu 19 0 [17,3,51] (by decide)
  have Z1009:=zu 19 0 [27,3,51] (by decide)
  have Z1010:=zl 19 0 [18,17,23,27,3] (by decide)
  have Z1013:=zl 19 0 [18,17,27,3,51] (by decide)
  have Z1014:=zl 19 0 [18,23,27,3,51] (by decide)
  have Z1042:=m.sepC 20 (by decide)
  have Z1056:=zu 20 0 [22,28,4] (by decide)
  have Z1057:=zu 20 0 [22,28,52] (by decide)
  have Z1063:=zl 20 0 [21,22,16,28,4] (by decide)
  have Z1064:=zl 20 0 [21,22,16,28,52] (by decide)
  have Z1065:=zl 20 0 [21,22,16,4,52] (by decide)
  have Z1067:=zl 20 0 [21,16,28,4,52] (by decide)
  have Z1078:=zu 20 1 [21,4,52] (by decide)
  have Z1089:=zl 20 1 [21,22,16,28,4] (by decide)
  have Z1090:=zl 20 1 [21,22,16,28,52] (by decide)
  have Z1091:=zl 20 1 [21,22,16,4,52] (by decide)
  have Z1093:=zl 20 1 [21,16,28,4,52] (by decide)
  have Z1094:=zl 20 1 [22,16,28,4,52] (by decide)
  have Z1122:=zu 21 1 [20,23,17] (by decide)
  have Z1123:=zu 21 1 [20,23,29] (by decide)
  have Z1124:=zu 21 1 [20,23,5] (by decide)
  have Z1125:=zu 21 1 [20,23,53] (by decide)
  have Z1132:=zu 21 1 [23,17,29] (by decide)
  have Z1133:=zu 21 1 [23,17,5] (by decide)
  have Z1134:=zu 21 1 [23,17,53] (by decide)
  have Z1135:=zu 21 1 [23,29,5] (by decide)
  have Z1136:=zu 21 1 [23,29,53] (by decide)
  have Z1137:=zu 21 1 [23,5,53] (by decide)
  have Z1140:=zu 21 1 [17,5,53] (by decide)
  have Z1146:=zl 21 1 [20,17,29,5,53] (by decide)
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
  have Z1169:=zl 22 0 [23,20,18,30,6] (by decide)
  have Z1173:=zl 22 0 [23,18,30,6,54] (by decide)
  have Z1241:=zu 23 1 [21,31,7] (by decide)
  have Z1242:=zu 23 1 [21,31,55] (by decide)
  have Z1243:=zu 23 1 [21,7,55] (by decide)
  have Z1247:=zu 23 1 [31,7,55] (by decide)
  have Z1248:=zl 23 1 [22,21,19,31,7] (by decide)
  have Z1254:=m.sepC 24 (by decide)
  have Z1255:=zu 24 0 [25,26,28] (by decide)
  have Z1261:=zu 24 0 [25,28,56] (by decide)
  have Z1266:=zu 24 0 [26,28,8] (by decide)
  have Z1267:=zu 24 0 [26,28,56] (by decide)
  have Z1275:=zl 24 0 [25,26,28,16,8] (by decide)
  have Z1276:=zl 24 0 [25,26,28,16,56] (by decide)
  have Z1278:=zl 24 0 [25,26,16,8,56] (by decide)
  have Z1283:=zu 24 1 [25,26,8] (by decide)
  have Z1284:=zu 24 1 [25,26,56] (by decide)
  have Z1301:=zl 24 1 [25,26,28,16,8] (by decide)
  have Z1302:=zl 24 1 [25,26,28,16,56] (by decide)
  have Z1304:=zl 24 1 [25,26,16,8,56] (by decide)
  have Z1305:=zl 24 1 [25,28,16,8,56] (by decide)
  have Z1306:=zl 24 1 [26,28,16,8,56] (by decide)
  have Z1307:=m.sepC 25 (by decide)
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
  have Z1330:=zl 25 0 [24,27,29,9,57] (by decide)
  have Z1338:=zu 25 1 [24,29,17] (by decide)
  have Z1339:=zu 25 1 [24,29,9] (by decide)
  have Z1340:=zu 25 1 [24,29,57] (by decide)
  have Z1341:=zu 25 1 [24,17,9] (by decide)
  have Z1342:=zu 25 1 [24,17,57] (by decide)
  have Z1343:=zu 25 1 [24,9,57] (by decide)
  have Z1350:=zu 25 1 [29,17,9] (by decide)
  have Z1351:=zu 25 1 [29,17,57] (by decide)
  have Z1352:=zu 25 1 [29,9,57] (by decide)
  have Z1353:=zu 25 1 [17,9,57] (by decide)
  have Z1354:=zl 25 1 [24,27,29,17,9] (by decide)
  have Z1355:=zl 25 1 [24,27,29,17,57] (by decide)
  have Z1356:=zl 25 1 [24,27,29,9,57] (by decide)
  have Z1357:=zl 25 1 [24,27,17,9,57] (by decide)
  have Z1358:=zl 25 1 [24,29,17,9,57] (by decide)
  have Z1359:=zl 25 1 [27,29,17,9,57] (by decide)
  have Z1360:=m.sepC 26 (by decide)
  have Z1361:=zu 26 0 [27,24,30] (by decide)
  have Z1362:=zu 26 0 [27,24,18] (by decide)
  have Z1365:=zu 26 0 [27,30,18] (by decide)
  have Z1381:=zl 26 0 [27,24,30,18,10] (by decide)
  have Z1382:=zl 26 0 [27,24,30,18,58] (by decide)
  have Z1383:=zl 26 0 [27,24,30,10,58] (by decide)
  have Z1385:=zl 26 0 [27,30,18,10,58] (by decide)
  have Z1386:=zl 26 0 [24,30,18,10,58] (by decide)
  have Z1397:=zu 26 1 [24,30,18] (by decide)
  have Z1398:=zu 26 1 [24,30,10] (by decide)
  have Z1399:=zu 26 1 [24,30,58] (by decide)
  have Z1400:=zu 26 1 [24,18,10] (by decide)
  have Z1403:=zu 26 1 [30,18,10] (by decide)
  have Z1404:=zu 26 1 [30,18,58] (by decide)
  have Z1407:=zl 26 1 [27,24,30,18,10] (by decide)
  have Z1408:=zl 26 1 [27,24,30,18,58] (by decide)
  have Z1409:=zl 26 1 [27,24,30,10,58] (by decide)
  have Z1410:=zl 26 1 [27,24,18,10,58] (by decide)
  have Z1411:=zl 26 1 [27,30,18,10,58] (by decide)
  have Z1412:=zl 26 1 [24,30,18,10,58] (by decide)
  have Z1414:=zu 27 0 [26,25,31] (by decide)
  have Z1415:=zu 27 0 [26,25,19] (by decide)
  have Z1416:=zu 27 0 [26,25,11] (by decide)
  have Z1417:=zu 27 0 [26,25,59] (by decide)
  have Z1418:=zu 27 0 [26,31,19] (by decide)
  have Z1419:=zu 27 0 [26,31,11] (by decide)
  have Z1420:=zu 27 0 [26,31,59] (by decide)
  have Z1421:=zu 27 0 [26,19,11] (by decide)
  have Z1422:=zu 27 0 [26,19,59] (by decide)
  have Z1423:=zu 27 0 [26,11,59] (by decide)
  have Z1424:=zu 27 0 [25,31,19] (by decide)
  have Z1425:=zu 27 0 [25,31,11] (by decide)
  have Z1426:=zu 27 0 [25,31,59] (by decide)
  have Z1427:=zu 27 0 [25,19,11] (by decide)
  have Z1428:=zu 27 0 [25,19,59] (by decide)
  have Z1429:=zu 27 0 [25,11,59] (by decide)
  have Z1430:=zu 27 0 [31,19,11] (by decide)
  have Z1431:=zu 27 0 [31,19,59] (by decide)
  have Z1432:=zu 27 0 [31,11,59] (by decide)
  have Z1433:=zu 27 0 [19,11,59] (by decide)
  have Z1434:=zl 27 0 [26,25,31,19,11] (by decide)
  have Z1435:=zl 27 0 [26,25,31,19,59] (by decide)
  have Z1436:=zl 27 0 [26,25,31,11,59] (by decide)
  have Z1437:=zl 27 0 [26,25,19,11,59] (by decide)
  have Z1439:=zl 27 0 [25,31,19,11,59] (by decide)
  have Z1467:=zu 28 0 [29,30,24] (by decide)
  have Z1468:=zu 28 0 [29,30,20] (by decide)
  have Z1471:=zu 28 0 [29,24,20] (by decide)
  have Z1472:=zu 28 0 [29,24,12] (by decide)
  have Z1473:=zu 28 0 [29,24,60] (by decide)
  have Z1477:=zu 28 0 [30,24,20] (by decide)
  have Z1487:=zl 28 0 [29,30,24,20,12] (by decide)
  have Z1488:=zl 28 0 [29,30,24,20,60] (by decide)
  have Z1489:=zl 28 0 [29,30,24,12,60] (by decide)
  have Z1490:=zl 28 0 [29,30,20,12,60] (by decide)
  have Z1492:=zl 28 0 [30,24,20,12,60] (by decide)
  have Z1519:=m.sepC 29 (by decide)
  have Z1520:=zu 29 0 [28,31,25] (by decide)
  have Z1522:=zu 29 0 [28,31,13] (by decide)
  have Z1523:=zu 29 0 [28,31,61] (by decide)
  have Z1525:=zu 29 0 [28,25,13] (by decide)
  have Z1526:=zu 29 0 [28,25,61] (by decide)
  have Z1529:=zu 29 0 [28,13,61] (by decide)
  have Z1531:=zu 29 0 [31,25,13] (by decide)
  have Z1532:=zu 29 0 [31,25,61] (by decide)
  have Z1535:=zu 29 0 [31,13,61] (by decide)
  have Z1538:=zu 29 0 [25,13,61] (by decide)
  have Z1540:=zl 29 0 [28,31,25,21,13] (by decide)
  have Z1541:=zl 29 0 [28,31,25,21,61] (by decide)
  have Z1542:=zl 29 0 [28,31,25,13,61] (by decide)
  have Z1545:=zl 29 0 [31,25,21,13,61] (by decide)
  have Z1556:=zu 29 1 [31,25,21] (by decide)
  have Z1558:=zu 29 1 [31,25,61] (by decide)
  have Z1560:=zu 29 1 [31,21,61] (by decide)
  have Z1563:=zu 29 1 [25,21,61] (by decide)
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
  have Z1604:=zu 30 1 [31,26,14] (by decide)
  have Z1605:=zu 30 1 [31,26,62] (by decide)
  have Z1608:=zu 30 1 [31,14,62] (by decide)
  have Z1617:=zu 30 1 [26,14,62] (by decide)
  have Z1619:=zl 30 1 [31,28,26,22,14] (by decide)
  have Z1620:=zl 30 1 [31,28,26,22,62] (by decide)
  have Z1622:=zl 30 1 [31,28,22,14,62] (by decide)
  have Z1623:=zl 30 1 [31,26,22,14,62] (by decide)
  have Z1624:=zl 30 1 [28,26,22,14,62] (by decide)
  have Z1625:=m.sepC 31 (by decide)
  have Z1626:=zu 31 0 [30,29,27] (by decide)
  have Z1628:=zu 31 0 [30,29,15] (by decide)
  have Z1631:=zu 31 0 [30,27,15] (by decide)
  have Z1637:=zu 31 0 [29,27,15] (by decide)
  have Z1638:=zu 31 0 [29,27,63] (by decide)
  have Z1641:=zu 31 0 [29,15,63] (by decide)
  have Z1644:=zu 31 0 [27,15,63] (by decide)
  have Z1647:=zl 31 0 [30,29,27,23,63] (by decide)
  have Z1653:=zu 31 1 [30,29,23] (by decide)
  have Z1655:=zu 31 1 [30,29,63] (by decide)
  have Z1660:=zu 31 1 [30,23,63] (by decide)
  have Z1666:=zu 31 1 [29,23,63] (by decide)
  have Z1674:=zl 31 1 [30,29,27,15,63] (by decide)
  have Z1731:=m.sepC 33 (by decide)
  have Z1742:=zu 33 0 [35,37,41] (by decide)
  have Z1748:=zu 33 0 [37,41,49] (by decide)
  have Z1749:=zu 33 0 [37,41,1] (by decide)
  have Z1754:=zl 33 0 [32,35,37,49,1] (by decide)
  have Z1756:=zl 33 0 [32,37,41,49,1] (by decide)
  have Z1768:=zu 33 1 [35,37,41] (by decide)
  have Z1769:=zu 33 1 [35,37,49] (by decide)
  have Z1770:=zu 33 1 [35,37,1] (by decide)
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
  have Z1849:=zu 35 0 [33,39,51] (by decide)
  have Z1850:=zu 35 0 [33,39,3] (by decide)
  have Z1853:=zu 35 0 [33,51,3] (by decide)
  have Z1856:=zu 35 0 [39,51,3] (by decide)
  have Z1858:=zl 35 0 [34,33,39,43,51] (by decide)
  have Z1862:=zl 35 0 [34,39,43,51,3] (by decide)
  have Z1863:=zl 35 0 [33,39,43,51,3] (by decide)
  have Z1866:=zu 35 1 [34,33,51] (by decide)
  have Z1867:=zu 35 1 [34,33,3] (by decide)
  have Z1870:=zu 35 1 [34,39,3] (by decide)
  have Z1873:=zu 35 1 [34,51,3] (by decide)
  have Z1874:=zu 35 1 [33,39,43] (by decide)
  have Z1875:=zu 35 1 [33,39,51] (by decide)
  have Z1876:=zu 35 1 [33,39,3] (by decide)
  have Z1878:=zu 35 1 [33,43,3] (by decide)
  have Z1879:=zu 35 1 [33,51,3] (by decide)
  have Z1881:=zu 35 1 [39,43,3] (by decide)
  have Z1882:=zu 35 1 [39,51,3] (by decide)
  have Z1884:=zl 35 1 [34,33,39,43,51] (by decide)
  have Z1885:=zl 35 1 [34,33,39,43,3] (by decide)
  have Z1886:=zl 35 1 [34,33,39,51,3] (by decide)
  have Z1887:=zl 35 1 [34,33,43,51,3] (by decide)
  have Z1888:=zl 35 1 [34,39,43,51,3] (by decide)
  have Z1889:=zl 35 1 [33,39,43,51,3] (by decide)
  have Z1890:=m.sepC 36 (by decide)
  have Z1913:=zl 36 0 [37,38,32,52,4] (by decide)
  have Z1943:=m.sepC 37 (by decide)
  have Z1946:=zu 37 0 [36,39,53] (by decide)
  have Z1950:=zu 37 0 [36,33,5] (by decide)
  have Z1953:=zu 37 0 [36,53,5] (by decide)
  have Z1955:=zu 37 0 [39,33,53] (by decide)
  have Z1956:=zu 37 0 [39,33,5] (by decide)
  have Z1959:=zu 37 0 [39,53,5] (by decide)
  have Z1961:=zu 37 0 [33,45,5] (by decide)
  have Z1962:=zu 37 0 [33,53,5] (by decide)
  have Z1964:=zl 37 0 [36,39,33,45,53] (by decide)
  have Z1965:=zl 37 0 [36,39,33,45,5] (by decide)
  have Z1967:=zl 37 0 [36,39,45,53,5] (by decide)
  have Z1980:=zu 37 1 [39,33,45] (by decide)
  have Z1981:=zu 37 1 [39,33,53] (by decide)
  have Z1982:=zu 37 1 [39,33,5] (by decide)
  have Z1986:=zu 37 1 [33,45,53] (by decide)
  have Z1987:=zu 37 1 [33,45,5] (by decide)
  have Z1988:=zu 37 1 [33,53,5] (by decide)
  have Z1990:=zl 37 1 [36,39,33,45,53] (by decide)
  have Z1991:=zl 37 1 [36,39,33,45,5] (by decide)
  have Z1992:=zl 37 1 [36,39,33,53,5] (by decide)
  have Z1993:=zl 37 1 [36,39,45,53,5] (by decide)
  have Z1994:=zl 37 1 [36,33,45,53,5] (by decide)
  have Z1995:=zl 37 1 [39,33,45,53,5] (by decide)
  have Z1996:=m.sepC 38 (by decide)
  have Z2006:=zu 38 0 [39,54,6] (by decide)
  have Z2009:=zu 38 0 [36,34,6] (by decide)
  have Z2017:=zl 38 0 [39,36,34,46,54] (by decide)
  have Z2018:=zl 38 0 [39,36,34,46,6] (by decide)
  have Z2020:=zl 38 0 [39,36,46,54,6] (by decide)
  have Z2021:=zl 38 0 [39,34,46,54,6] (by decide)
  have Z2022:=zl 38 0 [36,34,46,54,6] (by decide)
  have Z2026:=zu 38 1 [39,36,6] (by decide)
  have Z2029:=zu 38 1 [39,34,6] (by decide)
  have Z2032:=zu 38 1 [39,54,6] (by decide)
  have Z2034:=zu 38 1 [36,34,54] (by decide)
  have Z2035:=zu 38 1 [36,34,6] (by decide)
  have Z2041:=zu 38 1 [34,54,6] (by decide)
  have Z2043:=zl 38 1 [39,36,34,46,54] (by decide)
  have Z2044:=zl 38 1 [39,36,34,46,6] (by decide)
  have Z2046:=zl 38 1 [39,36,46,54,6] (by decide)
  have Z2047:=zl 38 1 [39,34,46,54,6] (by decide)
  have Z2048:=zl 38 1 [36,34,46,54,6] (by decide)
  have Z2049:=m.sepC 39 (by decide)
  have Z2050:=zu 39 0 [38,37,35] (by decide)
  have Z2053:=zu 39 0 [38,37,7] (by decide)
  have Z2056:=zu 39 0 [38,35,7] (by decide)
  have Z2062:=zu 39 0 [37,35,7] (by decide)
  have Z2072:=zl 39 0 [38,37,35,55,7] (by decide)
  have Z2076:=zu 39 1 [38,37,35] (by decide)
  have Z2078:=zu 39 1 [38,37,55] (by decide)
  have Z2081:=zu 39 1 [38,35,55] (by decide)
  have Z2082:=zu 39 1 [38,35,7] (by decide)
  have Z2085:=zu 39 1 [38,55,7] (by decide)
  have Z2087:=zu 39 1 [37,35,55] (by decide)
  have Z2088:=zu 39 1 [37,35,7] (by decide)
  have Z2091:=zu 39 1 [37,55,7] (by decide)
  have Z2094:=zu 39 1 [35,55,7] (by decide)
  have Z2097:=zl 39 1 [38,37,35,47,7] (by decide)
  have Z2102:=m.sepC 40 (by decide)
  have Z2155:=m.sepC 41 (by decide)
  have Z2169:=zu 41 0 [43,33,57] (by decide)
  have Z2175:=zu 41 0 [33,57,9] (by decide)
  have Z2176:=zl 41 0 [40,43,45,33,57] (by decide)
  have Z2177:=zl 41 0 [40,43,45,33,9] (by decide)
  have Z2178:=zl 41 0 [40,43,45,57,9] (by decide)
  have Z2195:=zu 41 1 [43,33,57] (by decide)
  have Z2196:=zu 41 1 [43,33,9] (by decide)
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
  have Z2505:=zl 48 0 [49,50,52,56,32,16] (by decide)
  have Z2521:=zl 48 1 [49,50,52,56,32,16] (by decide)
  have Z2522:=m.sepC 49 (by decide)
  have Z2574:=zl 49 1 [51,53,57,33,17] (by decide)
  have Z2575:=m.sepC 50 (by decide)
  have Z2626:=zl 50 1 [51,54,58,34,18] (by decide)
  have Z2628:=m.sepC 51 (by decide)
  have Z2637:=zu 51 0 [50,59,19] (by decide)
  have Z2648:=zu 51 0 [59,35,19] (by decide)
  have Z2650:=zl 51 0 [50,49,55,59,19] (by decide)
  have Z2651:=zl 51 0 [50,49,55,35,19] (by decide)
  have Z2653:=zl 51 0 [50,55,59,35,19] (by decide)
  have Z2654:=zl 51 0 [49,55,59,35,19] (by decide)
  have Z2659:=zu 51 1 [50,55,59] (by decide)
  have Z2660:=zu 51 1 [50,55,35] (by decide)
  have Z2665:=zu 51 1 [49,55,59] (by decide)
  have Z2666:=zu 51 1 [49,55,35] (by decide)
  have Z2671:=zu 51 1 [55,59,35] (by decide)
  have Z2678:=zl 51 1 [50,49,59,35,19] (by decide)
  have Z2681:=m.sepC 52 (by decide)
  have Z2731:=zl 52 1 [53,54,60,36,20] (by decide)
  have Z2734:=m.sepC 53 (by decide)
  have Z2742:=zu 53 0 [52,61,37] (by decide)
  have Z2756:=zl 53 0 [52,55,49,61,21] (by decide)
  have Z2757:=zl 53 0 [52,55,49,37,21] (by decide)
  have Z2758:=zl 53 0 [52,55,61,37,21] (by decide)
  have Z2759:=zl 53 0 [52,49,61,37,21] (by decide)
  have Z2760:=zl 53 0 [55,49,61,37,21] (by decide)
  have Z2762:=zu 53 1 [52,55,61] (by decide)
  have Z2763:=zu 53 1 [52,55,37] (by decide)
  have Z2764:=zu 53 1 [52,55,21] (by decide)
  have Z2768:=zu 53 1 [52,61,37] (by decide)
  have Z2769:=zu 53 1 [52,61,21] (by decide)
  have Z2771:=zu 53 1 [55,49,61] (by decide)
  have Z2772:=zu 53 1 [55,49,37] (by decide)
  have Z2774:=zu 53 1 [55,61,37] (by decide)
  have Z2775:=zu 53 1 [55,61,21] (by decide)
  have Z2776:=zu 53 1 [55,37,21] (by decide)
  have Z2777:=zu 53 1 [49,61,37] (by decide)
  have Z2778:=zu 53 1 [49,61,21] (by decide)
  have Z2780:=zu 53 1 [61,37,21] (by decide)
  have Z2785:=zl 53 1 [52,49,61,37,21] (by decide)
  have Z2787:=m.sepC 54 (by decide)
  have Z2802:=zu 54 0 [52,62,22] (by decide)
  have Z2807:=zu 54 0 [62,38,22] (by decide)
  have Z2808:=zl 54 0 [55,52,50,62,38] (by decide)
  have Z2809:=zl 54 0 [55,52,50,62,22] (by decide)
  have Z2810:=zl 54 0 [55,52,50,38,22] (by decide)
  have Z2811:=zl 54 0 [55,52,62,38,22] (by decide)
  have Z2812:=zl 54 0 [55,50,62,38,22] (by decide)
  have Z2815:=zu 54 1 [55,52,62] (by decide)
  have Z2816:=zu 54 1 [55,52,38] (by decide)
  have Z2818:=zu 54 1 [55,50,62] (by decide)
  have Z2819:=zu 54 1 [55,50,38] (by decide)
  have Z2821:=zu 54 1 [55,62,38] (by decide)
  have Z2839:=zl 54 1 [52,50,62,38,22] (by decide)
  have Z2867:=zu 55 1 [54,53,51] (by decide)
  have Z2870:=zu 55 1 [54,53,23] (by decide)
  have Z2871:=zu 55 1 [54,51,63] (by decide)
  have Z2873:=zu 55 1 [54,51,23] (by decide)
  have Z2874:=zu 55 1 [54,63,39] (by decide)
  have Z2875:=zu 55 1 [54,63,23] (by decide)
  have Z2876:=zu 55 1 [54,39,23] (by decide)
  have Z2877:=zu 55 1 [53,51,63] (by decide)
  have Z2879:=zu 55 1 [53,51,23] (by decide)
  have Z2881:=zu 55 1 [53,63,23] (by decide)
  have Z2882:=zu 55 1 [53,39,23] (by decide)
  have Z2883:=zu 55 1 [51,63,39] (by decide)
  have Z2884:=zu 55 1 [51,63,23] (by decide)
  have Z2885:=zu 55 1 [51,39,23] (by decide)
  have Z2886:=zu 55 1 [63,39,23] (by decide)
  have Z2887:=zl 55 1 [54,53,51,63,39] (by decide)
  have Z2893:=m.sepC 56 (by decide)
  have Z2942:=zl 56 1 [57,58,60,40,24] (by decide)
  have Z2946:=m.sepC 57 (by decide)
  have Z2958:=zu 57 0 [59,61,41] (by decide)
  have Z2959:=zu 57 0 [59,61,25] (by decide)
  have Z2961:=zu 57 0 [59,49,25] (by decide)
  have Z2962:=zu 57 0 [59,41,25] (by decide)
  have Z2965:=zu 57 0 [61,41,25] (by decide)
  have Z2968:=zl 57 0 [56,59,61,49,25] (by decide)
  have Z2970:=zl 57 0 [56,59,49,41,25] (by decide)
  have Z2971:=zl 57 0 [56,61,49,41,25] (by decide)
  have Z2972:=zl 57 0 [59,61,49,41,25] (by decide)
  have Z2973:=zu 57 1 [56,59,61] (by decide)
  have Z2975:=zu 57 1 [56,59,41] (by decide)
  have Z2976:=zu 57 1 [56,59,25] (by decide)
  have Z2978:=zu 57 1 [56,61,41] (by decide)
  have Z2979:=zu 57 1 [56,61,25] (by decide)
  have Z2983:=zu 57 1 [59,61,49] (by decide)
  have Z2984:=zu 57 1 [59,61,41] (by decide)
  have Z2985:=zu 57 1 [59,61,25] (by decide)
  have Z2986:=zu 57 1 [59,49,41] (by decide)
  have Z2987:=zu 57 1 [59,49,25] (by decide)
  have Z2988:=zu 57 1 [59,41,25] (by decide)
  have Z2989:=zu 57 1 [61,49,41] (by decide)
  have Z2990:=zu 57 1 [61,49,25] (by decide)
  have Z2991:=zu 57 1 [61,41,25] (by decide)
  have Z2993:=zl 57 1 [56,59,61,49,41] (by decide)
  have Z2994:=zl 57 1 [56,59,61,49,25] (by decide)
  have Z2995:=zl 57 1 [56,59,61,41,25] (by decide)
  have Z2996:=zl 57 1 [56,59,49,41,25] (by decide)
  have Z2997:=zl 57 1 [56,61,49,41,25] (by decide)
  have Z2998:=zl 57 1 [59,61,49,41,25] (by decide)
  have Z2999:=m.sepC 58 (by decide)
  have Z3047:=zl 58 1 [59,56,62,50,26] (by decide)
  have Z3052:=m.sepC 59 (by decide)
  have Z3056:=zu 59 0 [58,57,27] (by decide)
  have Z3063:=zu 59 0 [57,63,51] (by decide)
  have Z3065:=zu 59 0 [57,63,27] (by decide)
  have Z3067:=zu 59 0 [57,51,27] (by decide)
  have Z3068:=zu 59 0 [57,43,27] (by decide)
  have Z3070:=zu 59 0 [63,51,27] (by decide)
  have Z3073:=zl 59 0 [58,57,63,51,43] (by decide)
  have Z3074:=zl 59 0 [58,57,63,51,27] (by decide)
  have Z3075:=zl 59 0 [58,57,63,43,27] (by decide)
  have Z3076:=zl 59 0 [58,57,51,43,27] (by decide)
  have Z3077:=zl 59 0 [58,63,51,43,27] (by decide)
  have Z3078:=zl 59 0 [57,63,51,43,27] (by decide)
  have Z3079:=zu 59 1 [58,57,63] (by decide)
  have Z3080:=zu 59 1 [58,57,51] (by decide)
  have Z3089:=zu 59 1 [57,63,51] (by decide)
  have Z3090:=zu 59 1 [57,63,43] (by decide)
  have Z3092:=zu 59 1 [57,51,43] (by decide)
  have Z3099:=zl 59 1 [58,57,63,51,43] (by decide)
  have Z3100:=zl 59 1 [58,57,63,51,27] (by decide)
  have Z3101:=zl 59 1 [58,57,63,43,27] (by decide)
  have Z3102:=zl 59 1 [58,57,51,43,27] (by decide)
  have Z3103:=zl 59 1 [58,63,51,43,27] (by decide)
  have Z3104:=zl 59 1 [57,63,51,43,27] (by decide)
  have Z3105:=m.sepC 60 (by decide)
  have Z3158:=m.sepC 61 (by decide)
  have Z3169:=zu 61 0 [63,57,53] (by decide)
  have Z3171:=zu 61 0 [63,57,29] (by decide)
  have Z3173:=zu 61 0 [63,53,29] (by decide)
  have Z3176:=zu 61 0 [57,53,29] (by decide)
  have Z3181:=zl 61 0 [60,63,57,45,29] (by decide)
  have Z3182:=zl 61 0 [60,63,53,45,29] (by decide)
  have Z3183:=zl 61 0 [60,57,53,45,29] (by decide)
  have Z3185:=zu 61 1 [60,63,57] (by decide)
  have Z3191:=zu 61 1 [60,57,29] (by decide)
  have Z3197:=zu 61 1 [63,57,29] (by decide)
  have Z3199:=zu 61 1 [63,53,29] (by decide)
  have Z3202:=zu 61 1 [57,53,29] (by decide)
  have Z3203:=zu 61 1 [57,45,29] (by decide)
  have Z3205:=zl 61 1 [60,63,57,53,45] (by decide)
  have Z3206:=zl 61 1 [60,63,57,53,29] (by decide)
  have Z3207:=zl 61 1 [60,63,57,45,29] (by decide)
  have Z3208:=zl 61 1 [60,63,53,45,29] (by decide)
  have Z3209:=zl 61 1 [60,57,53,45,29] (by decide)
  have Z3210:=zl 61 1 [63,57,53,45,29] (by decide)
  have Z3211:=m.sepC 62 (by decide)
  have Z3220:=zu 62 0 [63,54,30] (by decide)
  have Z3234:=zl 62 0 [63,60,58,46,30] (by decide)
  have Z3235:=zl 62 0 [63,60,54,46,30] (by decide)
  have Z3236:=zl 62 0 [63,58,54,46,30] (by decide)
  have Z3237:=zl 62 0 [60,58,54,46,30] (by decide)
  have Z3238:=zu 62 1 [63,60,58] (by decide)
  have Z3239:=zu 62 1 [63,60,54] (by decide)
  have Z3241:=zu 62 1 [63,60,30] (by decide)
  have Z3246:=zu 62 1 [63,54,30] (by decide)
  have Z3250:=zu 62 1 [60,58,30] (by decide)
  have Z3252:=zu 62 1 [60,54,30] (by decide)
  have Z3255:=zu 62 1 [58,54,30] (by decide)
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
  have Z3290:=zl 63 0 [61,59,55,47,31] (by decide)
  have Z3291:=zu 63 1 [62,61,59] (by decide)
  have Z3292:=zu 63 1 [62,61,55] (by decide)
  have Z3294:=zu 63 1 [62,61,31] (by decide)
  have Z3295:=zu 63 1 [62,59,55] (by decide)
  have Z3297:=zu 63 1 [62,59,31] (by decide)
  have Z3299:=zu 63 1 [62,55,31] (by decide)
  have Z3301:=zu 63 1 [61,59,55] (by decide)
  have Z3303:=zu 63 1 [61,59,31] (by decide)
  have Z3305:=zu 63 1 [61,55,31] (by decide)
  have Z3308:=zu 63 1 [59,55,31] (by decide)
  have Z3313:=zl 63 1 [62,61,59,47,31] (by decide)
  have Z3317:=zb 0 0 (by decide)
  have Z3318:=m.conC 0 (by decide)
  have Z3320:=m.conC 1 (by decide)
  have Z3321:=zb 0 2 (by decide)
  have Z3322:=m.conC 2 (by decide)
  have Z3325:=zb 0 4 (by decide)
  have Z3328:=m.conC 5 (by decide)
  have Z3337:=m.conC 10 (by decide)
  have Z3351:=zb 3 0 (by decide)
  have Z3352:=zb 3 1 (by decide)
  intro h16 h22 h48 h78 h84 h87 h88 h92 h93 h112 h120
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := (m.pinC 0 0 (by decide))
  have u65 := (m.pinC 0 1 (by decide))
  have u80 := (R u16 (m.sepC 15 (by decide)) 16)
  have u24 := (R u88 (m.sepC 23 (by decide)) 88)
  have u43 := (m.pinC 42 0 (by decide))
  have u107 := (m.pinC 42 1 (by decide))
  have u45 := (m.pinC 44 0 (by decide))
  have u109 := (m.pinC 44 1 (by decide))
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
  have good : Claims4 f s31051 := ⟨⟨⟨⟨⟨⟨bk1.1.1.1.1.2.1,(zb 3 4 (by decide)),bk1.1.1.1.1.2.1,bk1.1.1.1.1.2.1⟩,⟨(R Z930 u84 84),(R (R (zp true [7,47,62] [] 0 0 (by decide)) u48 48) u112 112),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R u49 bk1.2.1.2.2.1.1 49),(R (R (zp true [31,37,47] [] 0 0 (by decide)) u48 48) u112 112),(R u49 bk1.2.1.2.2.1.1 49),(R u49 bk1.2.1.2.2.1.1 49)⟩,⟨bk113.1.2.1.2.2.2,(zp false [5,51,57] [] 0 0 (by decide)),bk113.1.2.1.2.2.2,bk113.1.2.1.2.2.2⟩⟩,⟨⟨Z166,(zb 29 0 (by decide)),Z166,Z166⟩,⟨Z1165,(R (R (zp true [13,22,31] [] 0 0 (by decide)) u78 78) u87 87),Z1165,Z1165⟩,⟨bk109.1.1.2.2.2.2,(R (zp false [6,27] [46] 0 1 (by decide)) u92 92),bk109.1.1.2.2.2.2,bk109.1.1.2.2.2.2⟩,⟨(R u120 Z2772 120),(R (zp false [9,27,39] [] 0 0 (by decide)) u92 92),(R u120 Z2772 120),(R u120 Z2772 120)⟩⟩,⟨⟨Z354,(zb 57 1 (by decide)),Z354,Z354⟩,⟨(R Z1359 u92 92),(zp true [14,41,59] [] 0 0 (by decide)),(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨(R u109 bk107.1.2.1.1.2.1 109),(zp false [24,63] [46] 0 1 (by decide)),(R u109 bk107.1.2.1.1.2.1 109),(R u109 bk107.1.2.1.1.2.1 109)⟩,⟨Z2985,(zp false [17,39,63] [] 0 0 (by decide)),Z2985,Z2985⟩⟩,⟨⟨bk107.1.1.1.2.2.2,(R (R (zp true [26,47] [32] 0 1 (by decide)) u48 48) u112 112),bk107.1.1.1.2.2.2,bk107.1.1.1.2.2.2⟩,⟨Z1529,(R (R (R (zp true [21,47,59] [] 0 0 (by decide)) u22 22) u48 48) u112 112),Z1529,Z1529⟩,⟨bk109.1.2.2.2.1,(zp false [3,18,39] [] 0 0 (by decide)),bk109.1.2.2.2.1,bk109.1.2.2.2.1⟩,⟨Z3169,(zp false [24,29,39] [] 0 0 (by decide)),Z3169,Z3169⟩⟩⟩,⟨⟨⟨bk65.1.1.2.2.1.1,(zb 13 1 (by decide)),bk65.1.1.2.2.1.1,bk65.1.1.2.2.1.1⟩,⟨(R (R Z984 u84 84) u87 87),(R (zp true [11,19,59] [] 0 0 (by decide)) u84 84),(R (R Z984 u84 84) u87 87),(R (R Z984 u84 84) u87 87)⟩,⟨Z1774,(R (R (zp true [37,41,47] [] 0 0 (by decide)) u48 48) u112 112),Z1774,Z1774⟩,⟨bk113.2.1.2.2.1,(zp false [6,20,29] [] 0 0 (by decide)),bk113.2.1.2.2.1,bk113.2.1.2.2.1⟩⟩,⟨⟨bk1.2.2.1.2.1.1,(zb 35 1 (by decide)),bk1.2.2.1.2.1.1,bk1.2.2.1.2.1.1⟩,⟨Z1275,(R (zp true [13,31,38] [] 0 0 (by decide)) u78 78),Z1275,Z1275⟩,⟨Z1981,(zp false [9,63] [40] 1 0 (by decide)),Z1981,Z1981⟩,⟨(R u120 Z2815 120),(zp false [9,51,54] [] 0 0 (by decide)),(R u120 Z2815 120),(R u120 Z2815 120)⟩⟩,⟨⟨Z392,(zb 61 4 (by decide)),Z392,Z392⟩,⟨(R Z1407 u92 92),(R (R (R (zp true [19,25,47] [] 0 0 (by decide)) u48 48) u84 84) u112 112),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨Z2203,(zp false [29,57] [40] 0 0 (by decide)),Z2203,Z2203⟩,⟨bk43.2.2.2.2.2.1,(R (zp false [18,27,57] [] 0 0 (by decide)) u92 92),bk43.2.2.2.2.2.1,bk43.2.2.2.2.2.1⟩⟩,⟨⟨bk45.1.1.1.1.2.1,(R (R (zp true [47,62] [16] 1 0 (by decide)) u48 48) u112 112),bk45.1.1.1.1.2.1,bk45.1.1.1.1.2.1⟩,⟨(R (R Z1569 u78 78) u93 93),(R (zp true [22,31,38] [] 0 0 (by decide)) u87 87),(R (R Z1569 u78 78) u93 93),(R (R Z1569 u78 78) u93 93)⟩,⟨bk45.2.1.2.1.2.2,(R (zp false [3,27,63] [] 0 0 (by decide)) u92 92),bk45.2.1.2.1.2.2,bk45.2.1.2.1.2.2⟩,⟨Z3208,(R (zp false [27,29,54] [] 0 0 (by decide)) u92 92),Z3208,Z3208⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.2,(zb 18 3 (by decide)),bk65.1.2.1.2.1.2,bk65.1.2.1.2.1.2⟩,⟨(R Z1014 u24 24),(R (zp true [11,28,61] [] 0 0 (by decide)) u93 93),(R Z1014 u24 24),(R Z1014 u24 24)⟩,⟨Z1837,(zp false [3,6] [46] 0 1 (by decide)),Z1837,Z1837⟩,⟨(R u120 Z2659 120),(zp false [6,30,63] [] 0 0 (by decide)),(R u120 Z2659 120),(R u120 Z2659 120)⟩⟩,⟨⟨(R Z270 u22 22),(zb 41 2 (by decide)),(R Z270 u22 22),(R Z270 u22 22)⟩,⟨Z1313,(R (zp true [14,19,31] [] 0 0 (by decide)) u84 84),Z1313,Z1313⟩,⟨Z2020,(zp false [18,29] [40] 1 0 (by decide)),Z2020,Z2020⟩,⟨(R u120 (R u88 Z2882 88) 120),(zp false [17,20,33] [] 0 0 (by decide)),(R u120 (R u88 Z2882 88) 120),(R u120 (R u88 Z2882 88) 120)⟩⟩,⟨⟨Z472,(R (R (zp true [7,47] [16] 1 0 (by decide)) u48 48) u112 112),Z472,Z472⟩,⟨Z1424,(R (zp true [19,35,59] [] 0 0 (by decide)) u84 84),Z1424,Z1424⟩,⟨bk107.1.2.2.2.1.2,(zp false [39,53] [40] 1 0 (by decide)),bk107.1.2.2.2.1.2,bk107.1.2.2.2.1.2⟩,⟨Z3068,(R (zp false [20,24,27] [] 0 0 (by decide)) u92 92),Z3068,Z3068⟩⟩,⟨⟨(R Z773 u80 80),(R (R (zp true [7,14,47] [] 0 0 (by decide)) u48 48) u112 112),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1585,(zp true [25,31,41] [] 0 0 (by decide)),Z1585,Z1585⟩,⟨bk49.1.1.1.1.2.1,(zp false [3,39,63] [] 0 0 (by decide)),bk49.1.1.1.1.2.1,bk49.1.1.1.1.2.1⟩,⟨Z3258,(zp false [29,30,54] [] 0 0 (by decide)),Z3258,Z3258⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.2,(zb 25 0 (by decide)),bk65.2.1.1.2.2.2,bk65.2.1.1.2.2.2⟩,⟨(R u88 Z1124 88),(R (zp true [13,14,59] [] 0 0 (by decide)) u78 78),(R u88 Z1124 88),(R u88 Z1124 88)⟩,⟨Z1879,(zp false [5,9] [40] 1 0 (by decide)),Z1879,Z1879⟩,⟨bk113.2.1.2.2.2.2,(zp false [9,18,63] [] 0 0 (by decide)),bk113.2.1.2.2.2.2,bk113.2.1.2.2.2.2⟩⟩,⟨⟨Z308,(zb 51 1 (by decide)),Z308,Z308⟩,⟨Z1330,(R (R (zp true [14,25,47] [] 0 0 (by decide)) u48 48) u112 112),Z1330,Z1330⟩,⟨Z2053,(zp false [20,30] [46] 0 1 (by decide)),Z2053,Z2053⟩,⟨Z2958,(R (zp false [17,27,51] [] 0 0 (by decide)) u92 92),Z2958,Z2958⟩⟩,⟨⟨Z509,(R (R (zp true [14,47] [16] 1 0 (by decide)) u48 48) u112 112),Z509,Z509⟩,⟨Z1468,(R (zp true [21,25,31] [] 0 0 (by decide)) u22 22),Z1468,Z1468⟩,⟨bk43.2.1.2.1.1,(zp false [3,9,29] [] 0 0 (by decide)),bk43.2.1.2.1.1,bk43.2.1.2.1.1⟩,⟨(R Z3102 u92 92),(zp false [20,33,63] [] 0 0 (by decide)),(R Z3102 u92 92),(R Z3102 u92 92)⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.2.1 49),(R (zp true [7,26,28] [] 0 0 (by decide)) u93 93),(R u49 bk1.1.2.2.2.2.1 49),(R u49 bk1.1.2.2.2.2.1 49)⟩,⟨(R Z1623 u87 87),(zp true [26,31,59] [] 0 0 (by decide)),(R Z1623 u87 87),(R Z1623 u87 87)⟩,⟨bk113.1.2.1.1.2.2,(R (zp false [5,27,29] [] 0 0 (by decide)) u92 92),bk113.1.2.1.1.2.2,bk113.1.2.1.1.2.2⟩,⟨(R u120 Z3299 120),(zp false [29,53,54] [] 0 0 (by decide)),(R u120 Z3299 120),(R u120 Z3299 120)⟩⟩⟩⟩,⟨⟨⟨⟨bk1.1.1.2.2.2.1,(zb 5 2 (by decide)),bk1.1.1.2.2.2.1,bk1.1.1.2.2.2.1⟩,⟨Z934,(R (zp true [11,13,31] [] 0 0 (by decide)) u78 78),Z934,Z934⟩,⟨(R u113 bk65.2.1.2.2.2.1 113),(zp true [31,38,62] [] 0 0 (by decide)),(R u113 bk65.2.1.2.2.2.1 113),(R u113 bk65.2.1.2.2.2.1 113)⟩,⟨bk113.1.2.2.1.2.2,(zp false [6,9,18] [] 0 0 (by decide)),bk113.1.2.2.1.2.2,bk113.1.2.2.1.2.2⟩⟩,⟨⟨Z178,(m.conC 5 (by decide)),Z178,Z178⟩,⟨(R Z1169 u24 24),(R (zp true [13,25,31] [] 0 0 (by decide)) u78 78),(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z1946,(zp false [6,39] [46] 0 1 (by decide)),Z1946,Z1946⟩,⟨Z2777,(zp false [9,29,39] [] 0 0 (by decide)),Z2777,Z2777⟩⟩,⟨⟨Z360,(zb 59 0 (by decide)),Z360,Z360⟩,⟨Z1365,(R (R (zp true [14,47,62] [] 0 0 (by decide)) u48 48) u112 112),Z1365,Z1365⟩,⟨Z2155,(R (zp false [27,30] [40] 1 0 (by decide)) u92 92),Z2155,Z2155⟩,⟨Z2989,(zp false [17,53,54] [] 0 0 (by decide)),Z2989,Z2989⟩⟩,⟨⟨(R u16 Z582 16),(R (R (zp true [31,47] [16] 1 0 (by decide)) u48 48) u112 112),(R u16 Z582 16),(R u16 Z582 16)⟩,⟨Z1538,(R (zp true [22,25,31] [] 0 0 (by decide)) u87 87),Z1538,Z1538⟩,⟨bk109.2.1.1.2.2.2,(zp false [3,20,29] [] 0 0 (by decide)),bk109.2.1.1.2.2.2,bk109.2.1.1.2.2.2⟩,⟨Z3181,(zp false [24,29,63] [] 0 0 (by decide)),Z3181,Z3181⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(zb 14 3 (by decide)),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z991,(R (R (R (zp true [11,21,47] [] 0 0 (by decide)) u22 22) u48 48) u112 112),Z991,Z991⟩,⟨Z1780,(R (R (zp true [38,41,47] [] 0 0 (by decide)) u48 48) u112 112),Z1780,Z1780⟩,⟨bk113.2.1.1.2.1,(R (zp false [6,27,29] [] 0 0 (by decide)) u92 92),bk113.2.1.1.2.1,bk113.2.1.1.2.1⟩⟩,⟨⟨bk65.2.2.1.1.2.2,(zb 36 4 (by decide)),bk65.2.2.1.1.2.2,bk65.2.2.1.1.2.2⟩,⟨Z1284,(R (zp true [13,35,37] [] 0 0 (by decide)) u78 78),Z1284,Z1284⟩,⟨Z1988,(R (zp false [17,27] [46] 0 1 (by decide)) u92 92),Z1988,Z1988⟩,⟨(R u120 Z2821 120),(zp false [17,18,20] [] 0 0 (by decide)),(R u120 Z2821 120),(R u120 Z2821 120)⟩⟩,⟨⟨Z406,(zb 62 1 (by decide)),Z406,Z406⟩,⟨(R Z1411 u92 92),(R (R (R (zp true [19,26,47] [] 0 0 (by decide)) u48 48) u84 84) u112 112),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨bk43.2.1.1.1.1,(zp false [29,63] [40] 1 0 (by decide)),bk43.2.1.1.1.1,bk43.2.1.1.1.1⟩,⟨bk107.2.2.2.1.2.1,(zp false [18,29,39] [] 0 0 (by decide)),bk107.2.2.2.1.2.1,bk107.2.2.2.1.2.1⟩⟩,⟨⟨(R (R Z665 u78 78) u93 93),(R (R (zp true [7,11,47] [] 0 0 (by decide)) u48 48) u112 112),(R (R Z665 u78 78) u93 93),(R (R Z665 u78 78) u93 93)⟩,⟨Z1573,(R (zp true [22,31,62] [] 0 0 (by decide)) u87 87),Z1573,Z1573⟩,⟨bk109.2.1.2.2.1,(zp false [3,29,51] [] 0 0 (by decide)),bk109.2.1.2.2.1,bk109.2.1.2.2.1⟩,⟨Z3220,(R (zp false [27,30,63] [] 0 0 (by decide)) u92 92),Z3220,Z3220⟩⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.1,(zb 19 3 (by decide)),bk65.1.2.2.1.2.1,bk65.1.2.2.1.2.1⟩,⟨(R Z1063 u22 22),(R (R (zp true [11,37,47] [] 0 0 (by decide)) u48 48) u112 112),(R Z1063 u22 22),(R Z1063 u22 22)⟩,⟨Z1856,(R (zp false [3,27] [46] 0 1 (by decide)) u92 92),Z1856,Z1856⟩,⟨(R u120 Z2671 120),(zp false [6,53,63] [] 0 0 (by decide)),(R u120 Z2671 120),(R u120 Z2671 120)⟩⟩,⟨⟨Z277,(zb 42 0 (by decide)),Z277,Z277⟩,⟨Z1317,(R (R (zp true [14,21,28] [] 0 0 (by decide)) u22 22) u93 93),Z1317,Z1317⟩,⟨Z2029,(zp false [18,33] [46] 0 1 (by decide)),Z2029,Z2029⟩,⟨(R u120 (R u88 Z2886 88) 120),(zp false [17,20,54] [] 0 0 (by decide)),(R u120 (R u88 Z2886 88) 120),(R u120 (R u88 Z2886 88) 120)⟩⟩,⟨⟨Z480,(R (zp true [11,22] [16] 1 0 (by decide)) u87 87),Z480,Z480⟩,⟨Z1428,(R (R (R (zp true [19,47,59] [] 0 0 (by decide)) u48 48) u84 84) u112 112),Z1428,Z1428⟩,⟨bk107.1.2.2.1.2.2,(zp false [53,63] [40] 1 0 (by decide)),bk107.1.2.2.1.2.2,bk107.1.2.2.1.2.2⟩,⟨Z3075,(R (zp false [20,27,29] [] 0 0 (by decide)) u92 92),Z3075,Z3075⟩⟩,⟨⟨(R u16 Z778 16),(R (zp true [7,19,38] [] 0 0 (by decide)) u84 84),(R u16 Z778 16),(R u16 Z778 16)⟩,⟨Z1589,(zp true [25,37,61] [] 0 0 (by decide)),Z1589,Z1589⟩,⟨(R u49 Z2505 49),(zp false [3,57,63] [] 0 0 (by decide)),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3263,(zp false [29,33,51] [] 0 0 (by decide)),Z3263,Z3263⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.2,(zb 26 0 (by decide)),bk65.2.1.1.2.1.2,bk65.2.1.1.2.1.2⟩,⟨(R u88 Z1134 88),(R (R (zp true [13,19,35] [] 0 0 (by decide)) u78 78) u84 84),(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨Z1885,(R (zp false [5,27] [40] 1 0 (by decide)) u92 92),Z1885,Z1885⟩,⟨Z2742,(zp false [9,20,53] [] 0 0 (by decide)),Z2742,Z2742⟩⟩,⟨⟨Z323,(zb 53 0 (by decide)),Z323,Z323⟩,⟨Z1341,(zp true [14,26,62] [] 0 0 (by decide)),Z1341,Z1341⟩,⟨Z2076,(zp false [20,51] [46] 0 1 (by decide)),Z2076,Z2076⟩,⟨Z2965,(zp false [17,29,33] [] 0 0 (by decide)),Z2965,Z2965⟩⟩,⟨⟨bk43.1.1.1.1.2.2,(R (zp true [21,37] [16] 1 0 (by decide)) u22 22),bk43.1.1.1.1.2.2,bk43.1.1.1.1.2.2⟩,⟨Z1477,(R (R (R (zp true [21,26,47] [] 0 0 (by decide)) u22 22) u48 48) u112 112),Z1477,Z1477⟩,⟨bk107.2.1.2.2.1.1,(zp false [3,17,20] [] 0 0 (by decide)),bk107.2.1.2.2.1.1,bk107.2.1.2.2.1.1⟩,⟨bk45.2.2.2.2.1.1,(zp false [20,51,53] [] 0 0 (by decide)),bk45.2.2.2.2.1.1,bk45.2.2.2.2.1.1⟩⟩,⟨⟨(R u113 bk65.1.2.2.2.2.1 113),(zp true [7,31,37] [] 0 0 (by decide)),(R u113 bk65.1.2.2.2.2.1 113),(R u113 bk65.1.2.2.2.2.1 113)⟩,⟨(R u16 Z1628 16),(R (R (zp true [26,47,59] [] 0 0 (by decide)) u48 48) u112 112),(R u16 Z1628 16),(R u16 Z1628 16)⟩,⟨bk49.1.2.1.2.2.2,(R (zp false [5,27,53] [] 0 0 (by decide)) u92 92),bk49.1.2.1.2.2.2,bk49.1.2.1.2.2.2⟩,⟨(R u120 Z3308 120),(zp false [29,57,63] [] 0 0 (by decide)),(R u120 Z3308 120),(R u120 Z3308 120)⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.1,(zb 6 4 (by decide)),bk65.1.1.1.2.2.1,bk65.1.1.1.2.2.1⟩,⟨Z954,(R (R (zp true [11,14,47] [] 0 0 (by decide)) u48 48) u112 112),Z954,Z954⟩,⟨Z1749,(R (R (zp true [31,47,59] [] 0 0 (by decide)) u48 48) u112 112),Z1749,Z1749⟩,⟨Z2574,(zp false [6,17,29] [] 0 0 (by decide)),Z2574,Z2574⟩⟩,⟨⟨Z189,(zb 31 5 (by decide)),Z189,Z189⟩,⟨(R u120 (R u88 Z1243 88) 120),(R (R (zp true [13,26,28] [] 0 0 (by decide)) u78 78) u93 93),(R u120 (R u88 Z1243 88) 120),(R u120 (R u88 Z1243 88) 120)⟩,⟨Z1956,(zp false [6,57] [46] 0 1 (by decide)),Z1956,Z1956⟩,⟨Z2787,(zp false [9,29,63] [] 0 0 (by decide)),Z2787,Z2787⟩⟩,⟨⟨(R u16 Z368 16),(zb 59 3 (by decide)),(R u16 Z368 16),(R u16 Z368 16)⟩,⟨Z1385,(R (R (zp true [19,21,37] [] 0 0 (by decide)) u22 22) u84 84),Z1385,Z1385⟩,⟨Z2177,(R (zp false [27,53] [40] 1 0 (by decide)) u92 92),Z2177,Z2177⟩,⟨Z2994,(zp false [18,20,29] [] 0 0 (by decide)),Z2994,Z2994⟩⟩,⟨⟨(R (R Z612 u80 80) u92 92),(R (R (zp true [37,47] [32] 0 1 (by decide)) u48 48) u112 112),(R (R Z612 u80 80) u92 92),(R (R Z612 u80 80) u92 92)⟩,⟨(R Z1545 u22 22),(R (R (R (zp true [22,26,47] [] 0 0 (by decide)) u48 48) u87 87) u112 112),(R Z1545 u22 22),(R Z1545 u22 22)⟩,⟨bk109.1.2.1.2.2.1,(zp false [3,24,29] [] 0 0 (by decide)),bk109.1.2.1.2.2.1,bk109.1.2.1.2.2.1⟩,⟨Z3191,(zp false [24,51,57] [] 0 0 (by decide)),Z3191,Z3191⟩⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.2,(zb 17 1 (by decide)),bk1.1.2.1.1.2.2,bk1.1.2.1.1.2.2⟩,⟨Z998,(R (R (zp true [11,25,47] [] 0 0 (by decide)) u48 48) u112 112),Z998,Z998⟩,⟨bk43.1.1.2.1.2.2,(R (R (zp true [41,47,59] [] 0 0 (by decide)) u48 48) u112 112),bk43.1.1.2.1.2.2,bk43.1.1.2.1.2.2⟩,⟨Z2626,(zp false [6,29,30] [] 0 0 (by decide)),Z2626,Z2626⟩⟩,⟨⟨bk65.2.2.2.1.1,(zb 38 1 (by decide)),bk65.2.2.2.1.1,bk65.2.2.2.1.1⟩,⟨(R Z1305 u93 93),(R (zp true [13,37,61] [] 0 0 (by decide)) u78 78),(R Z1305 u93 93),(R Z1305 u93 93)⟩,⟨Z1993,(zp false [17,51] [46] 0 1 (by decide)),Z1993,Z1993⟩,⟨(R u120 Z2871 120),(zp false [17,18,33] [] 0 0 (by decide)),(R u120 Z2871 120),(R u120 Z2871 120)⟩⟩,⟨⟨bk65.2.2.2.2.2.1,(zb 62 5 (by decide)),bk65.2.2.2.2.2.1,bk65.2.2.2.2.2.1⟩,⟨Z1416,(R (zp true [19,31,35] [] 0 0 (by decide)) u84 84),Z1416,Z1416⟩,⟨bk43.1.2.2.1.1,(zp false [30,53] [46] 0 1 (by decide)),bk43.1.2.2.1.1,bk43.1.2.2.1.1⟩,⟨bk107.2.2.2.2.2.1,(zp false [18,29,57] [] 0 0 (by decide)),bk107.2.2.2.2.2.1,bk107.2.2.2.2.2.1⟩⟩,⟨⟨Z688,(R (zp true [7,13,31] [] 0 0 (by decide)) u78 78),Z688,Z688⟩,⟨Z1577,(R (R (R (zp true [22,47,62] [] 0 0 (by decide)) u48 48) u87 87) u112 112),Z1577,Z1577⟩,⟨(R u45 bk43.2.2.1.2.1.1 45),(zp false [3,29,63] [] 0 0 (by decide)),(R u45 bk43.2.2.1.2.1.1 45),(R u45 bk43.2.2.1.2.1.1 45)⟩,⟨Z3237,(R (zp false [27,39,57] [] 0 0 (by decide)) u92 92),Z3237,Z3237⟩⟩⟩,⟨⟨⟨bk65.1.2.2.2.1.1,(zb 20 4 (by decide)),bk65.1.2.2.2.1.1,bk65.1.2.2.2.1.1⟩,⟨Z1078,(R (R (zp true [11,47,61] [] 0 0 (by decide)) u48 48) u112 112),Z1078,Z1078⟩,⟨Z1866,(zp false [3,39] [40] 1 0 (by decide)),Z1866,Z1866⟩,⟨bk49.2.1.2.2.2.2,(zp false [9,17,30] [] 0 0 (by decide)),bk49.2.1.2.2.2.2,bk49.2.1.2.2.2.2⟩⟩,⟨⟨Z292,(zb 44 1 (by decide)),Z292,Z292⟩,⟨Z1321,(R (zp true [14,21,62] [] 0 0 (by decide)) u22 22),Z1321,Z1321⟩,⟨Z2041,(zp false [18,53] [46] 0 1 (by decide)),Z2041,Z2041⟩,⟨bk113.2.2.2.1.2.2,(zp false [17,24,29] [] 0 0 (by decide)),bk113.2.2.2.1.2.2,bk113.2.2.2.1.2.2⟩⟩,⟨⟨Z488,(R (R (zp true [11,47] [32] 0 1 (by decide)) u48 48) u112 112),Z488,Z488⟩,⟨Z1432,(R (zp true [19,59,62] [] 0 0 (by decide)) u84 84),Z1432,Z1432⟩,⟨bk107.2.1.1.1.2.1,(zp false [3,5,39] [] 0 0 (by decide)),bk107.2.1.1.1.2.1,bk107.2.1.1.1.2.1⟩,⟨Z3079,(zp false [20,29,30] [] 0 0 (by decide)),Z3079,Z3079⟩⟩,⟨⟨(R u16 Z783 16),(R (zp true [7,19,62] [] 0 0 (by decide)) u84 84),(R u16 Z783 16),(R u16 Z783 16)⟩,⟨Z1593,(R (R (zp true [25,47,62] [] 0 0 (by decide)) u48 48) u112 112),Z1593,Z1593⟩,⟨bk113.1.1.1.1.2.2,(zp false [5,9,63] [] 0 0 (by decide)),bk113.1.1.1.1.2.2,bk113.1.1.1.1.2.2⟩,⟨Z3271,(zp false [29,39,51] [] 0 0 (by decide)),Z3271,Z3271⟩⟩⟩,⟨⟨⟨Z141,(zb 26 4 (by decide)),Z141,Z141⟩,⟨Z1140,(R (R (zp true [13,19,61] [] 0 0 (by decide)) u78 78) u84 84),Z1140,Z1140⟩,⟨Z1889,(zp false [5,30] [46] 0 1 (by decide)),Z1889,Z1889⟩,⟨(R Z2759 u22 22),(zp false [9,24,29] [] 0 0 (by decide)),(R Z2759 u22 22),(R Z2759 u22 22)⟩⟩,⟨⟨Z341,(zb 53 5 (by decide)),Z341,Z341⟩,⟨Z1351,(R (R (R (zp true [14,28,47] [] 0 0 (by decide)) u48 48) u93 93) u112 112),Z1351,Z1351⟩,⟨(R u120 Z2085 120),(zp false [20,57] [40] 1 0 (by decide)),(R u120 Z2085 120),(R u120 Z2085 120)⟩,⟨Z2972,(zp false [17,29,54] [] 0 0 (by decide)),Z2972,Z2972⟩⟩,⟨⟨bk107.1.1.1.2.1.1,(R (R (R (zp true [21,47] [32] 0 1 (by decide)) u22 22) u48 48) u112 112),bk107.1.1.1.2.1.1,bk107.1.1.1.2.1.1⟩,⟨Z1490,(R (R (R (zp true [21,31,47] [] 0 0 (by decide)) u22 22) u48 48) u112 112),Z1490,Z1490⟩,⟨bk107.2.2.1.1.1,(zp false [3,17,30] [] 0 0 (by decide)),bk107.2.2.1.1.1,bk107.2.2.1.1.1⟩,⟨bk45.2.2.1.2.2.2,(R (zp false [24,27,29] [] 0 0 (by decide)) u92 92),bk45.2.2.1.2.2.2,bk45.2.2.1.2.2.2⟩⟩,⟨⟨(R Z904 u22 22),(zp true [7,31,61] [] 0 0 (by decide)),(R Z904 u22 22),(R Z904 u22 22)⟩,⟨(R u16 Z1641 16),(R (R (R (zp true [28,31,47] [] 0 0 (by decide)) u48 48) u93 93) u112 112),(R u16 Z1641 16),(R u16 Z1641 16)⟩,⟨bk49.1.2.2.2.1,(zp false [5,29,39] [] 0 0 (by decide)),bk49.1.2.2.2.1,bk49.1.2.2.2.1⟩,⟨Z3320,(zp false [33,54,63] [] 0 0 (by decide)),Z3320,Z3320⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.2,(zb 9 2 (by decide)),bk65.1.1.2.1.2.2,bk65.1.1.2.1.2.2⟩,⟨Z960,(R (zp true [11,19,31] [] 0 0 (by decide)) u84 84),Z960,Z960⟩,⟨Z1769,(R (R (zp true [35,37,47] [] 0 0 (by decide)) u48 48) u112 112),Z1769,Z1769⟩,⟨bk49.2.1.1.1.2.1,(zp false [6,18,29] [] 0 0 (by decide)),bk49.2.1.1.1.2.1,bk49.2.1.1.1.2.1⟩⟩,⟨⟨(R Z193 u84 84),(zb 33 2 (by decide)),(R Z193 u84 84),(R Z193 u84 84)⟩,⟨Z1255,(R (R (zp true [13,28,31] [] 0 0 (by decide)) u78 78) u93 93),Z1255,Z1255⟩,⟨Z1964,(zp false [9,30] [46] 0 1 (by decide)),Z1964,Z1964⟩,⟨(R Z2809 u56 56),(zp false [9,39,53] [] 0 0 (by decide)),(R Z2809 u56 56),(R Z2809 u56 56)⟩⟩,⟨⟨(R u88 Z385 88),(zb 61 0 (by decide)),(R u88 Z385 88),(R u88 Z385 88)⟩,⟨Z1399,(R (R (zp true [19,22,35] [] 0 0 (by decide)) u84 84) u87 87),Z1399,Z1399⟩,⟨Z2197,(zp false [29,30] [46] 0 1 (by decide)),Z2197,Z2197⟩,⟨Z2998,(R (zp false [18,27,29] [] 0 0 (by decide)) u92 92),Z2998,Z2998⟩⟩,⟨⟨(R (R Z616 u80 80) u92 92),(R (R (zp true [47,59] [16] 1 0 (by decide)) u48 48) u112 112),(R (R Z616 u80 80) u92 92),(R (R Z616 u80 80) u92 92)⟩,⟨Z1563,(R (R (R (R (zp true [22,28,47] [] 0 0 (by decide)) u48 48) u87 87) u93 93) u112 112),Z1563,Z1563⟩,⟨(R u109 Z2328 109),(R (zp false [3,27,30] [] 0 0 (by decide)) u92 92),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3203,(R (zp false [27,29,33] [] 0 0 (by decide)) u92 92),Z3203,Z3203⟩⟩⟩,⟨⟨⟨bk1.1.2.2.1.1,(zb 17 5 (by decide)),bk1.1.2.2.1.1,bk1.1.2.2.1.1⟩,⟨Z1005,(R (R (zp true [11,26,47] [] 0 0 (by decide)) u48 48) u112 112),Z1005,Z1005⟩,⟨bk107.1.1.2.2.2.2,(R (R (zp true [47,59,62] [] 0 0 (by decide)) u48 48) u112 112),bk107.1.1.2.2.2.2,bk107.1.1.2.2.2.2⟩,⟨(R Z2650 u56 56),(zp false [6,29,53] [] 0 0 (by decide)),(R Z2650 u56 56),(R Z2650 u56 56)⟩⟩,⟨⟨Z247,(zb 39 1 (by decide)),Z247,Z247⟩,⟨Z1309,(R (R (R (zp true [13,47,59] [] 0 0 (by decide)) u48 48) u78 78) u112 112),Z1309,Z1309⟩,⟨Z2006,(zp false [18,20] [40] 1 0 (by decide)),Z2006,Z2006⟩,⟨(R u120 (R u88 Z2876 88) 120),(zp false [17,18,63] [] 0 0 (by decide)),(R u120 (R u88 Z2876 88) 120),(R u120 (R u88 Z2876 88) 120)⟩⟩,⟨⟨bk65.2.2.2.2.1.1,(zp true [7,11] [32] 0 1 (by decide)),bk65.2.2.2.2.1.1,bk65.2.2.2.2.1.1⟩,⟨Z1420,(R (zp true [19,31,59] [] 0 0 (by decide)) u84 84),Z1420,Z1420⟩,⟨bk43.2.1.1.2.1.2,(zp false [33,39] [40] 1 0 (by decide)),bk43.2.1.1.2.1.2,bk43.2.1.1.2.1.2⟩,⟨Z3056,(zp false [18,39,53] [] 0 0 (by decide)),Z3056,Z3056⟩⟩,⟨⟨Z750,(R (R (R (zp true [7,13,47] [] 0 0 (by decide)) u48 48) u78 78) u112 112),Z750,Z750⟩,⟨Z1581,(zp true [25,26,59] [] 0 0 (by decide)),Z1581,Z1581⟩,⟨(R u109 bk107.2.2.1.1.2.1 109),(zp false [3,39,51] [] 0 0 (by decide)),(R u109 bk107.2.2.1.1.2.1 109),(R u109 bk107.2.2.1.1.2.1 109)⟩,⟨Z3246,(R (zp false [27,53,57] [] 0 0 (by decide)) u92 92),Z3246,Z3246⟩⟩⟩,⟨⟨⟨bk1.2.1.2.1.2.2,(zb 22 3 (by decide)),bk1.2.1.2.1.2.2,bk1.2.1.2.1.2.2⟩,⟨(R Z1093 u93 93),(R (R (zp true [13,14,28] [] 0 0 (by decide)) u78 78) u93 93),(R Z1093 u93 93),(R Z1093 u93 93)⟩,⟨Z1874,(zp false [3,53] [46] 0 1 (by decide)),Z1874,Z1874⟩,⟨bk113.2.2.1.1.1,(zp false [9,18,20] [] 0 0 (by decide)),bk113.2.2.1.1.1,bk113.2.2.1.1.1⟩⟩,⟨⟨(R Z297 u78 78),(m.conC 10 (by decide)),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1325,(R (R (R (zp true [14,22,47] [] 0 0 (by decide)) u48 48) u87 87) u112 112),Z1325,Z1325⟩,⟨Z2047,(R (zp false [20,27] [40] 1 0 (by decide)) u92 92),Z2047,Z2047⟩,⟨bk113.2.2.2.2.1.2,(zp false [17,24,63] [] 0 0 (by decide)),bk113.2.2.2.2.1.2,bk113.2.2.2.2.1.2⟩⟩,⟨⟨Z501,(R (R (R (zp true [13,47] [16] 1 0 (by decide)) u48 48) u78 78) u112 112),Z501,Z501⟩,⟨Z1436,(R (R (zp true [21,22,38] [] 0 0 (by decide)) u22 22) u87 87),Z1436,Z1436⟩,⟨(R u107 Z2241 107),(zp false [3,6,51] [] 0 0 (by decide)),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3092,(zp false [20,29,53] [] 0 0 (by decide)),Z3092,Z3092⟩⟩,⟨⟨(R u16 Z791 16),(R (zp true [7,22,31] [] 0 0 (by decide)) u87 87),(R u16 Z791 16),(R u16 Z791 16)⟩,⟨Z1617,(R (zp true [26,28,59] [] 0 0 (by decide)) u93 93),Z1617,Z1617⟩,⟨bk113.1.1.2.1.1,(zp false [5,18,63] [] 0 0 (by decide)),bk113.1.1.2.1.1,bk113.1.1.2.1.1⟩,⟨(R u120 Z3292 120),(zp false [29,39,63] [] 0 0 (by decide)),(R u120 Z3292 120),(R u120 Z3292 120)⟩⟩⟩,⟨⟨⟨Z161,(zb 28 1 (by decide)),Z161,Z161⟩,⟨Z1161,(R (R (zp true [13,21,41] [] 0 0 (by decide)) u22 22) u78 78),Z1161,Z1161⟩,⟨Z1913,(zp false [6,17] [46] 0 1 (by decide)),Z1913,Z1913⟩,⟨(R u120 Z2764 120),(zp false [9,24,63] [] 0 0 (by decide)),(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨(R Z350 u87 87),(m.conC 3 (by decide)),(R Z350 u87 87),(R Z350 u87 87)⟩,⟨(R Z1355 u92 92),(zp true [14,31,62] [] 0 0 (by decide)),(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R u120 Z2094 120),(zp false [24,30] [40] 1 0 (by decide)),(R u120 Z2094 120),(R u120 Z2094 120)⟩,⟨Z2978,(zp false [17,33,54] [] 0 0 (by decide)),Z2978,Z2978⟩⟩,⟨⟨bk107.1.1.2.1.1,(R (R (zp true [25,47] [16] 1 0 (by decide)) u48 48) u112 112),bk107.1.1.2.1.1,bk107.1.1.2.1.1⟩,⟨Z1522,(R (R (R (zp true [21,38,47] [] 0 0 (by decide)) u22 22) u48 48) u112 112),Z1522,Z1522⟩,⟨bk45.2.1.1.2.2.2,(zp false [3,17,57] [] 0 0 (by decide)),bk45.2.1.1.2.2.2,bk45.2.1.1.2.2.2⟩,⟨bk109.2.2.2.1.1,(R (zp false [24,27,53] [] 0 0 (by decide)) u92 92),bk109.2.2.2.1.1,bk109.2.2.2.1.1⟩⟩,⟨⟨(R Z908 u22 22),(R (R (zp true [7,38,47] [] 0 0 (by decide)) u48 48) u112 112),(R Z908 u22 22),(R Z908 u22 22)⟩,⟨Z1655,(R (R (R (zp true [28,47,59] [] 0 0 (by decide)) u48 48) u93 93) u112 112),Z1655,Z1655⟩,⟨bk49.1.2.2.2.2.1,(zp false [5,29,63] [] 0 0 (by decide)),bk49.1.2.2.2.2.1,bk49.1.2.2.2.2.1⟩,⟨Z3328,(zp false [39,54,63] [] 0 0 (by decide)),Z3328,Z3328⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.2.1,(zb 3 5 (by decide)),bk1.1.1.1.2.1,bk1.1.1.1.2.1⟩,⟨(R Z931 u84 84),(R (R (zp true [11,13,19] [] 0 0 (by decide)) u78 78) u84 84),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R u49 bk1.2.1.2.2.2.1 49),(zp true [31,37,61] [] 0 0 (by decide)),(R u49 bk1.2.1.2.2.2.1 49),(R u49 bk1.2.1.2.2.2.1 49)⟩,⟨bk113.1.2.1.2.2.1,(zp false [5,51,63] [] 0 0 (by decide)),bk113.1.2.1.2.2.1,bk113.1.2.1.2.2.1⟩⟩,⟨⟨Z167,(zb 29 1 (by decide)),Z167,Z167⟩,⟨Z1166,(R (R (zp true [13,22,38] [] 0 0 (by decide)) u78 78) u87 87),Z1166,Z1166⟩,⟨bk109.1.1.2.2.2.1,(zp false [6,29] [40] 1 0 (by decide)),bk109.1.1.2.2.2.1,bk109.1.1.2.2.2.1⟩,⟨(R u120 Z2774 120),(R (zp false [9,27,51] [] 0 0 (by decide)) u92 92),(R u120 Z2774 120),(R u120 Z2774 120)⟩⟩,⟨⟨(R u16 Z355 16),(zb 57 2 (by decide)),(R u16 Z355 16),(R u16 Z355 16)⟩,⟨Z1360,(zp true [14,41,61] [] 0 0 (by decide)),Z1360,Z1360⟩,⟨(R u109 bk107.1.2.1.1.2.2 109),(R (zp false [27,29] [40] 0 0 (by decide)) u92 92),(R u109 bk107.1.2.1.1.2.2 109),(R u109 bk107.1.2.1.1.2.2 109)⟩,⟨Z2986,(zp false [17,51,54] [] 0 0 (by decide)),Z2986,Z2986⟩⟩,⟨⟨Z565,(R (R (R (zp true [28,47] [16] 1 0 (by decide)) u48 48) u93 93) u112 112),Z565,Z565⟩,⟨Z1531,(R (R (R (zp true [21,47,61] [] 0 0 (by decide)) u22 22) u48 48) u112 112),Z1531,Z1531⟩,⟨bk109.2.1.1.1.1,(zp false [3,18,51] [] 0 0 (by decide)),bk109.2.1.1.1.1,bk109.2.1.1.1.1⟩,⟨Z3171,(zp false [24,29,53] [] 0 0 (by decide)),Z3171,Z3171⟩⟩⟩,⟨⟨⟨bk65.1.1.2.2.1.2,(zb 13 4 (by decide)),bk65.1.1.2.2.1.2,bk65.1.1.2.2.1.2⟩,⟨(R (R Z985 u84 84) u87 87),(R (zp true [11,21,25] [] 0 0 (by decide)) u22 22),(R (R Z985 u84 84) u87 87),(R (R Z985 u84 84) u87 87)⟩,⟨Z1775,(R (R (zp true [37,47,59] [] 0 0 (by decide)) u48 48) u112 112),Z1775,Z1775⟩,⟨bk113.2.1.2.1.2.1,(R (zp false [6,24,27] [] 0 0 (by decide)) u92 92),bk113.2.1.2.1.2.1,bk113.2.1.2.1.2.1⟩⟩,⟨⟨bk1.2.2.1.2.2.2,(zb 35 2 (by decide)),bk1.2.2.1.2.2.2,bk1.2.2.1.2.2.2⟩,⟨Z1276,(R (R (R (zp true [13,31,47] [] 0 0 (by decide)) u48 48) u78 78) u112 112),Z1276,Z1276⟩,⟨Z1982,(zp false [17,18] [46] 0 1 (by decide)),Z1982,Z1982⟩,⟨(R u120 Z2816 120),(zp false [9,53,54] [] 0 0 (by decide)),(R u120 Z2816 120),(R u120 Z2816 120)⟩⟩,⟨⟨(R u88 Z395 88),(zb 61 5 (by decide)),(R u88 Z395 88),(R u88 Z395 88)⟩,⟨(R Z1408 u92 92),(R (zp true [19,25,59] [] 0 0 (by decide)) u84 84),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨Z2204,(zp false [29,57] [40] 1 0 (by decide)),Z2204,Z2204⟩,⟨bk107.2.2.2.2.1.1,(R (zp false [18,27,63] [] 0 0 (by decide)) u92 92),bk107.2.2.2.2.1.1,bk107.2.2.2.2.1.1⟩⟩,⟨⟨bk45.1.1.1.2.2.1,(R (R (zp true [47,62] [32] 0 1 (by decide)) u48 48) u112 112),bk45.1.1.1.2.2.1,bk45.1.1.1.2.2.1⟩,⟨(R (R Z1570 u78 78) u93 93),(R (R (R (zp true [22,31,47] [] 0 0 (by decide)) u48 48) u87 87) u112 112),(R (R Z1570 u78 78) u93 93),(R (R Z1570 u78 78) u93 93)⟩,⟨bk45.2.1.2.1.2.1,(zp false [3,29,30] [] 0 0 (by decide)),bk45.2.1.2.1.2.1,bk45.2.1.2.1.2.1⟩,⟨Z3209,(R (zp false [27,29,57] [] 0 0 (by decide)) u92 92),Z3209,Z3209⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.1,(zb 18 4 (by decide)),bk65.1.2.1.2.2.1,bk65.1.2.1.2.2.1⟩,⟨Z1042,(R (R (zp true [11,31,47] [] 0 0 (by decide)) u48 48) u112 112),Z1042,Z1042⟩,⟨Z1849,(zp false [3,17] [46] 0 1 (by decide)),Z1849,Z1849⟩,⟨(R u120 Z2660 120),(zp false [6,39,63] [] 0 0 (by decide)),(R u120 Z2660 120),(R u120 Z2660 120)⟩⟩,⟨⟨(R Z271 u22 22),(zb 41 3 (by decide)),(R Z271 u22 22),(R Z271 u22 22)⟩,⟨Z1314,(R (R (R (zp true [14,19,47] [] 0 0 (by decide)) u48 48) u84 84) u112 112),Z1314,Z1314⟩,⟨Z2021,(zp false [18,29] [46] 0 1 (by decide)),Z2021,Z2021⟩,⟨(R u120 Z2883 120),(zp false [17,20,39] [] 0 0 (by decide)),(R u120 Z2883 120),(R u120 Z2883 120)⟩⟩,⟨⟨Z476,(R (R (zp true [7,47] [32] 0 0 (by decide)) u48 48) u112 112),Z476,Z476⟩,⟨Z1425,(R (R (R (zp true [19,37,47] [] 0 0 (by decide)) u48 48) u84 84) u112 112),Z1425,Z1425⟩,⟨bk107.2.1.1.1.1,(zp false [39,63] [40] 1 0 (by decide)),bk107.2.1.1.1.1,bk107.2.1.1.1.1⟩,⟨Z3070,(zp false [20,24,29] [] 0 0 (by decide)),Z3070,Z3070⟩⟩,⟨⟨(R Z774 u80 80),(R (R (zp true [7,19,22] [] 0 0 (by decide)) u84 84) u87 87),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1586,(R (R (zp true [25,31,47] [] 0 0 (by decide)) u48 48) u112 112),Z1586,Z1586⟩,⟨bk49.1.1.2.1.2.1,(zp false [3,51,63] [] 0 0 (by decide)),bk49.1.1.2.1.2.1,bk49.1.1.2.1.2.1⟩,⟨Z3260,(zp false [29,30,57] [] 0 0 (by decide)),Z3260,Z3260⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.1,(zb 25 1 (by decide)),bk65.2.1.2.1.1,bk65.2.1.2.1.1⟩,⟨(R u88 Z1125 88),(R (R (zp true [13,19,26] [] 0 0 (by decide)) u78 78) u84 84),(R u88 Z1125 88),(R u88 Z1125 88)⟩,⟨Z1881,(zp false [5,18] [40] 1 0 (by decide)),Z1881,Z1881⟩,⟨bk113.2.1.2.2.2.1,(zp false [9,20,33] [] 0 0 (by decide)),bk113.2.1.2.2.2.1,bk113.2.1.2.2.2.1⟩⟩,⟨⟨Z309,(zb 51 2 (by decide)),Z309,Z309⟩,⟨Z1338,(R (zp true [14,26,28] [] 0 0 (by decide)) u93 93),Z1338,Z1338⟩,⟨Z2056,(zp false [20,33] [40] 1 0 (by decide)),Z2056,Z2056⟩,⟨Z2959,(R (zp false [17,27,53] [] 0 0 (by decide)) u92 92),Z2959,Z2959⟩⟩,⟨⟨(R Z510 u78 78),(R (R (zp true [14,47] [32] 0 1 (by decide)) u48 48) u112 112),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1471,(R (zp true [21,25,37] [] 0 0 (by decide)) u22 22),Z1471,Z1471⟩,⟨bk43.2.1.1.2.2.2,(zp false [3,9,39] [] 0 0 (by decide)),bk43.2.1.1.2.2.2,bk43.2.1.1.2.2.2⟩,⟨(R Z3103 u92 92),(zp false [20,39,53] [] 0 0 (by decide)),(R Z3103 u92 92),(R Z3103 u92 92)⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.2.2 49),(R (R (zp true [7,26,47] [] 0 0 (by decide)) u48 48) u112 112),(R u49 bk1.1.2.2.2.2.2 49),(R u49 bk1.1.2.2.2.2.2 49)⟩,⟨(R (R Z1624 u87 87) u93 93),(zp true [26,31,61] [] 0 0 (by decide)),(R (R Z1624 u87 87) u93 93),(R (R Z1624 u87 87) u93 93)⟩,⟨bk113.1.2.1.1.2.1,(R (zp false [5,27,33] [] 0 0 (by decide)) u92 92),bk113.1.2.1.1.2.1,bk113.1.2.1.1.2.1⟩,⟨(R u120 Z3301 120),(zp false [29,53,57] [] 0 0 (by decide)),(R u120 Z3301 120),(R u120 Z3301 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(zb 5 3 (by decide)),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z936,(R (zp true [11,13,35] [] 0 0 (by decide)) u78 78),Z936,Z936⟩,⟨Z1731,(R (R (zp true [31,41,47] [] 0 0 (by decide)) u48 48) u112 112),Z1731,Z1731⟩,⟨bk113.2.1.1.1.1,(R (zp false [6,9,27] [] 0 0 (by decide)) u92 92),bk113.2.1.1.1.1,bk113.2.1.1.1.1⟩⟩,⟨⟨Z182,(zb 31 0 (by decide)),Z182,Z182⟩,⟨(R Z1173 u24 24),(R (R (R (zp true [13,25,47] [] 0 0 (by decide)) u48 48) u78 78) u112 112),(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨Z1950,(zp false [6,51] [46] 0 1 (by decide)),Z1950,Z1950⟩,⟨Z2778,(zp false [9,29,51] [] 0 0 (by decide)),Z2778,Z2778⟩⟩,⟨⟨(R u16 Z362 16),(zb 59 1 (by decide)),(R u16 Z362 16),(R u16 Z362 16)⟩,⟨Z1381,(zp true [14,59,61] [] 0 0 (by decide)),Z1381,Z1381⟩,⟨Z2169,(R (zp false [27,30] [46] 0 1 (by decide)) u92 92),Z2169,Z2169⟩,⟨Z2990,(zp false [17,53,57] [] 0 0 (by decide)),Z2990,Z2990⟩⟩,⟨⟨Z589,(R (R (zp true [31,47] [32] 0 0 (by decide)) u48 48) u112 112),Z589,Z589⟩,⟨(R Z1540 u22 22),(R (R (R (zp true [22,25,47] [] 0 0 (by decide)) u48 48) u87 87) u112 112),(R Z1540 u22 22),(R Z1540 u22 22)⟩,⟨bk109.2.1.1.1.2,(zp false [3,20,39] [] 0 0 (by decide)),bk109.2.1.1.1.2,bk109.2.1.1.1.2⟩,⟨Z3182,(zp false [24,30,39] [] 0 0 (by decide)),Z3182,Z3182⟩⟩⟩,⟨⟨⟨Z35,(zb 14 4 (by decide)),Z35,Z35⟩,⟨Z992,(R (zp true [11,22,31] [] 0 0 (by decide)) u87 87),Z992,Z992⟩,⟨Z1781,(R (R (zp true [38,47,59] [] 0 0 (by decide)) u48 48) u112 112),Z1781,Z1781⟩,⟨bk113.2.1.1.1.2.2,(R (zp false [6,27,51] [] 0 0 (by decide)) u92 92),bk113.2.1.1.1.2.2,bk113.2.1.1.1.2.2⟩⟩,⟨⟨bk65.2.2.1.2.1.1,(zb 37 0 (by decide)),bk65.2.2.1.2.1.1,bk65.2.2.1.2.1.1⟩,⟨(R Z1301 u93 93),(R (R (R (zp true [13,35,47] [] 0 0 (by decide)) u48 48) u78 78) u112 112),(R Z1301 u93 93),(R Z1301 u93 93)⟩,⟨Z1990,(zp false [17,29] [46] 0 1 (by decide)),Z1990,Z1990⟩,⟨(R Z2839 u87 87),(R (zp false [17,18,27] [] 0 0 (by decide)) u92 92),(R Z2839 u87 87),(R Z2839 u87 87)⟩⟩,⟨⟨bk1.2.2.2.2.1.2,(zb 62 2 (by decide)),bk1.2.2.2.2.1.2,bk1.2.2.2.2.1.2⟩,⟨Z1412,(R (zp true [19,26,59] [] 0 0 (by decide)) u84 84),Z1412,Z1412⟩,⟨bk43.1.2.2.2.1.1,(zp false [29,63] [46] 0 1 (by decide)),bk43.1.2.2.2.1.1,bk43.1.2.2.2.1.1⟩,⟨bk107.2.2.2.1.1,(zp false [18,29,51] [] 0 0 (by decide)),bk107.2.2.2.1.1,bk107.2.2.2.1.1⟩⟩,⟨⟨(R u16 Z682 16),(zp true [7,11,59] [] 0 0 (by decide)),(R u16 Z682 16),(R u16 Z682 16)⟩,⟨Z1574,(R (R (R (zp true [22,41,47] [] 0 0 (by decide)) u48 48) u87 87) u112 112),Z1574,Z1574⟩,⟨bk109.2.1.2.2.2.1,(zp false [3,29,53] [] 0 0 (by decide)),bk109.2.1.2.2.2.1,bk109.2.1.2.2.2.1⟩,⟨Z3234,(R (zp false [27,33,53] [] 0 0 (by decide)) u92 92),Z3234,Z3234⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.2,(zb 20 0 (by decide)),bk65.1.2.1.2.2.2,bk65.1.2.1.2.2.2⟩,⟨(R Z1064 u22 22),(R (R (zp true [11,38,47] [] 0 0 (by decide)) u48 48) u112 112),(R Z1064 u22 22),(R Z1064 u22 22)⟩,⟨Z1858,(zp false [3,29] [40] 1 0 (by decide)),Z1858,Z1858⟩,⟨(R Z2678 u84 84),(zp false [9,17,24] [] 0 0 (by decide)),(R Z2678 u84 84),(R Z2678 u84 84)⟩⟩,⟨⟨Z283,(zb 42 2 (by decide)),Z283,Z283⟩,⟨Z1318,(R (R (R (zp true [14,21,47] [] 0 0 (by decide)) u22 22) u48 48) u112 112),Z1318,Z1318⟩,⟨Z2032,(zp false [18,39] [46] 0 1 (by decide)),Z2032,Z2032⟩,⟨(R u120 Z2887 120),(zp false [17,20,57] [] 0 0 (by decide)),(R u120 Z2887 120),(R u120 Z2887 120)⟩⟩,⟨⟨Z483,(zp true [11,26] [16] 1 0 (by decide)),Z483,Z483⟩,⟨Z1429,(R (R (R (zp true [19,47,61] [] 0 0 (by decide)) u48 48) u84 84) u112 112),Z1429,Z1429⟩,⟨bk107.1.2.2.1.1,(zp false [54,63] [46] 0 1 (by decide)),bk107.1.2.2.1.1,bk107.1.2.2.1.1⟩,⟨Z3076,(R (zp false [20,27,51] [] 0 0 (by decide)) u92 92),Z3076,Z3076⟩⟩,⟨⟨(R u16 Z779 16),(R (zp true [7,19,41] [] 0 0 (by decide)) u84 84),(R u16 Z779 16),(R u16 Z779 16)⟩,⟨Z1590,(R (R (zp true [25,41,47] [] 0 0 (by decide)) u48 48) u112 112),Z1590,Z1590⟩,⟨bk113.1.1.1.2.1,(zp false [5,6,29] [] 0 0 (by decide)),bk113.1.1.1.2.1,bk113.1.1.1.2.1⟩,⟨Z3264,(zp false [29,33,53] [] 0 0 (by decide)),Z3264,Z3264⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.1,(zb 26 1 (by decide)),bk65.2.1.1.2.2.1,bk65.2.1.1.2.2.1⟩,⟨(R u88 Z1135 88),(R (R (zp true [13,19,37] [] 0 0 (by decide)) u78 78) u84 84),(R u88 Z1135 88),(R u88 Z1135 88)⟩,⟨Z1886,(R (zp false [5,27] [46] 0 1 (by decide)) u92 92),Z1886,Z1886⟩,⟨(R (R Z2756 u22 22) u56 56),(zp false [9,20,54] [] 0 0 (by decide)),(R (R Z2756 u22 22) u56 56),(R (R Z2756 u22 22) u56 56)⟩⟩,⟨⟨Z328,(zb 53 1 (by decide)),Z328,Z328⟩,⟨Z1342,(R (zp true [14,28,31] [] 0 0 (by decide)) u93 93),Z1342,Z1342⟩,⟨(R u120 Z2078 120),(zp false [20,53] [40] 1 0 (by decide)),(R u120 Z2078 120),(R u120 Z2078 120)⟩,⟨Z2968,(zp false [17,29,39] [] 0 0 (by decide)),Z2968,Z2968⟩⟩,⟨⟨bk43.1.1.2.1.2.1,(R (R (R (zp true [21,47] [16] 0 0 (by decide)) u22 22) u48 48) u112 112),bk43.1.1.2.1.2.1,bk43.1.1.2.1.2.1⟩,⟨Z1487,(R (R (R (R (zp true [21,28,47] [] 0 0 (by decide)) u22 22) u48 48) u93 93) u112 112),Z1487,Z1487⟩,⟨bk107.2.1.2.1.1,(zp false [3,17,24] [] 0 0 (by decide)),bk107.2.1.2.1.1,bk107.2.1.2.1.1⟩,⟨bk45.2.2.2.1.1,(zp false [20,53,54] [] 0 0 (by decide)),bk45.2.2.2.1.1,bk45.2.2.2.1.1⟩⟩,⟨⟨(R u113 bk65.1.2.2.2.2.2 113),(zp true [7,31,38] [] 0 0 (by decide)),(R u113 bk65.1.2.2.2.2.2 113),(R u113 bk65.1.2.2.2.2.2 113)⟩,⟨(R u16 Z1631 16),(R (R (zp true [26,47,61] [] 0 0 (by decide)) u48 48) u112 112),(R u16 Z1631 16),(R u16 Z1631 16)⟩,⟨bk49.1.2.2.1.1,(R (zp false [5,27,57] [] 0 0 (by decide)) u92 92),bk49.1.2.2.1.1,bk49.1.2.2.1.1⟩,⟨(R Z3313 u112 112),(zp false [33,39,63] [] 0 0 (by decide)),(R Z3313 u112 112),(R Z3313 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.1,(zb 6 5 (by decide)),bk65.1.1.1.1.1,bk65.1.1.1.1.1⟩,⟨Z957,(R (R (zp true [11,19,22] [] 0 0 (by decide)) u84 84) u87 87),Z957,Z957⟩,⟨Z1754,(R (R (zp true [31,47,61] [] 0 0 (by decide)) u48 48) u112 112),Z1754,Z1754⟩,⟨Z2575,(zp false [6,17,54] [] 0 0 (by decide)),Z2575,Z2575⟩⟩,⟨⟨(R Z190 u84 84),(m.conC 11 (by decide)),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u120 (R u88 Z1247 88) 120),(R (zp true [13,26,31] [] 0 0 (by decide)) u78 78),(R u120 (R u88 Z1247 88) 120),(R u120 (R u88 Z1247 88) 120)⟩,⟨Z1959,(zp false [6,63] [46] 0 1 (by decide)),Z1959,Z1959⟩,⟨Z2802,(zp false [9,30,57] [] 0 0 (by decide)),Z2802,Z2802⟩⟩,⟨⟨(R u16 Z371 16),(zb 59 5 (by decide)),(R u16 Z371 16),(R u16 Z371 16)⟩,⟨Z1386,(R (R (R (R (zp true [19,21,47] [] 0 0 (by decide)) u22 22) u48 48) u84 84) u112 112),Z1386,Z1386⟩,⟨Z2178,(R (zp false [27,53] [46] 0 1 (by decide)) u92 92),Z2178,Z2178⟩,⟨Z2995,(R (zp false [18,24,27] [] 0 0 (by decide)) u92 92),Z2995,Z2995⟩⟩,⟨⟨(R Z613 u80 80),(R (R (zp true [38,47] [32] 0 1 (by decide)) u48 48) u112 112),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1556,(R (zp true [22,26,59] [] 0 0 (by decide)) u87 87),Z1556,Z1556⟩,⟨bk109.1.2.1.2.1,(zp false [3,24,39] [] 0 0 (by decide)),bk109.1.2.1.2.1,bk109.1.2.1.2.1⟩,⟨Z3197,(zp false [24,51,63] [] 0 0 (by decide)),Z3197,Z3197⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.1,(zb 17 2 (by decide)),bk1.1.2.1.2.1.1,bk1.1.2.1.2.1.1⟩,⟨Z999,(zp true [11,25,59] [] 0 0 (by decide)),Z999,Z999⟩,⟨bk107.1.1.2.1.2.2,(R (R (zp true [41,47,61] [] 0 0 (by decide)) u48 48) u112 112),bk107.1.1.2.1.2.2,bk107.1.1.2.1.2.2⟩,⟨Z2628,(zp false [6,29,33] [] 0 0 (by decide)),Z2628,Z2628⟩⟩,⟨⟨bk65.2.1.2.2.2.2,(zb 38 2 (by decide)),bk65.2.1.2.2.2.2,bk65.2.1.2.2.2.2⟩,⟨(R Z1306 u93 93),(R (R (R (zp true [13,38,47] [] 0 0 (by decide)) u48 48) u78 78) u112 112),(R Z1306 u93 93),(R Z1306 u93 93)⟩,⟨Z1994,(zp false [17,53] [46] 0 1 (by decide)),Z1994,Z1994⟩,⟨(R u120 (R u88 Z2873 88) 120),(zp false [17,18,39] [] 0 0 (by decide)),(R u120 (R u88 Z2873 88) 120),(R u120 (R u88 Z2873 88) 120)⟩⟩,⟨⟨bk65.2.2.2.2.2.2,(zb 63 0 (by decide)),bk65.2.2.2.2.2.2,bk65.2.2.2.2.2.2⟩,⟨Z1417,(R (zp true [19,31,37] [] 0 0 (by decide)) u84 84),Z1417,Z1417⟩,⟨bk43.2.1.1.1.2.1,(zp false [30,54] [46] 0 1 (by decide)),bk43.2.1.1.1.2.1,bk43.2.1.1.1.2.1⟩,⟨bk107.2.2.1.2.2.1,(zp false [18,29,63] [] 0 0 (by decide)),bk107.2.2.1.2.2.1,bk107.2.2.1.2.2.1⟩⟩,⟨⟨Z696,(R (zp true [7,13,35] [] 0 0 (by decide)) u78 78),Z696,Z696⟩,⟨Z1578,(R (zp true [25,26,28] [] 0 0 (by decide)) u93 93),Z1578,Z1578⟩,⟨(R u45 bk43.2.2.1.1.2.1 45),(zp false [3,30,39] [] 0 0 (by decide)),(R u45 bk43.2.2.1.1.2.1 45),(R u45 bk43.2.2.1.1.2.1 45)⟩,⟨Z3238,(R (zp false [27,39,63] [] 0 0 (by decide)) u92 92),Z3238,Z3238⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.1,(zb 20 5 (by decide)),bk65.1.2.1.1.2.1,bk65.1.2.1.1.2.1⟩,⟨(R (R Z1089 u87 87) u93 93),(R (R (zp true [11,47,62] [] 0 0 (by decide)) u48 48) u112 112),(R (R Z1089 u87 87) u93 93),(R (R Z1089 u87 87) u93 93)⟩,⟨Z1867,(zp false [3,39] [46] 0 1 (by decide)),Z1867,Z1867⟩,⟨bk49.2.2.1.2.1,(zp false [9,17,39] [] 0 0 (by decide)),bk49.2.2.1.2.1,bk49.2.2.1.2.1⟩⟩,⟨⟨(R Z294 u78 78),(zb 44 2 (by decide)),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1322,(R (zp true [14,22,26] [] 0 0 (by decide)) u87 87),Z1322,Z1322⟩,⟨Z2043,(zp false [18,54] [46] 0 1 (by decide)),Z2043,Z2043⟩,⟨bk113.2.2.2.2.1.1,(zp false [17,24,30] [] 0 0 (by decide)),bk113.2.2.2.2.1.1,bk113.2.2.2.2.1.1⟩⟩,⟨⟨Z489,(R (zp true [13,26] [32] 0 0 (by decide)) u78 78),Z489,Z489⟩,⟨Z1433,(R (R (zp true [21,22,25] [] 0 0 (by decide)) u22 22) u87 87),Z1433,Z1433⟩,⟨bk107.1.2.1.2.2.2,(zp false [3,5,63] [] 0 0 (by decide)),bk107.1.2.1.2.2.2,bk107.1.2.1.2.2.2⟩,⟨Z3080,(zp false [20,29,33] [] 0 0 (by decide)),Z3080,Z3080⟩⟩,⟨⟨(R u16 Z785 16),(R (R (zp true [7,21,22] [] 0 0 (by decide)) u22 22) u87 87),(R u16 Z785 16),(R u16 Z785 16)⟩,⟨Z1604,(R (zp true [26,28,31] [] 0 0 (by decide)) u93 93),Z1604,Z1604⟩,⟨bk113.1.1.2.1.2.2,(zp false [5,17,29] [] 0 0 (by decide)),bk113.1.1.2.1.2.2,bk113.1.1.2.1.2.2⟩,⟨Z3277,(zp false [29,39,53] [] 0 0 (by decide)),Z3277,Z3277⟩⟩⟩,⟨⟨⟨Z158,(zb 27 1 (by decide)),Z158,Z158⟩,⟨Z1146,(R (R (R (zp true [13,21,22] [] 0 0 (by decide)) u22 22) u78 78) u87 87),Z1146,Z1146⟩,⟨Z1890,(zp false [5,33] [40] 1 0 (by decide)),Z1890,Z1890⟩,⟨(R (R Z2760 u22 22) u56 56),(zp false [9,24,30] [] 0 0 (by decide)),(R (R Z2760 u22 22) u56 56),(R (R Z2760 u22 22) u56 56)⟩⟩,⟨⟨Z344,(zb 54 0 (by decide)),Z344,Z344⟩,⟨Z1352,(R (zp true [14,28,59] [] 0 0 (by decide)) u93 93),Z1352,Z1352⟩,⟨(R u120 Z2087 120),(zp false [20,63] [40] 1 0 (by decide)),(R u120 Z2087 120),(R u120 Z2087 120)⟩,⟨Z2973,(zp false [17,29,57] [] 0 0 (by decide)),Z2973,Z2973⟩⟩,⟨⟨bk107.1.1.1.1.1,(R (R (R (zp true [22,47] [16] 1 0 (by decide)) u48 48) u87 87) u112 112),bk107.1.1.1.1.1,bk107.1.1.1.1.1⟩,⟨Z1492,(R (zp true [21,31,59] [] 0 0 (by decide)) u22 22),Z1492,Z1492⟩,⟨bk45.2.1.1.1.1,(zp false [3,17,39] [] 0 0 (by decide)),bk45.2.1.1.1.1,bk45.2.1.1.1.1⟩,⟨bk45.2.2.1.2.2.1,(R (zp false [24,27,30] [] 0 0 (by decide)) u92 92),bk45.2.2.1.2.2.1,bk45.2.2.1.2.2.1⟩⟩,⟨⟨(R Z905 u22 22),(zp true [7,35,37] [] 0 0 (by decide)),(R Z905 u22 22),(R Z905 u22 22)⟩,⟨(R u16 Z1644 16),(R (zp true [28,31,61] [] 0 0 (by decide)) u93 93),(R u16 Z1644 16),(R u16 Z1644 16)⟩,⟨bk49.1.2.2.1.2.2,(zp false [5,29,51] [] 0 0 (by decide)),bk49.1.2.2.1.2.2,bk49.1.2.2.1.2.2⟩,⟨Z3321,(zp false [39,51,63] [] 0 0 (by decide)),Z3321,Z3321⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.2,(zb 9 3 (by decide)),bk65.1.1.1.2.2.2,bk65.1.1.1.2.2.2⟩,⟨Z962,(R (zp true [11,19,38] [] 0 0 (by decide)) u84 84),Z962,Z962⟩,⟨Z1770,(R (R (zp true [35,47,59] [] 0 0 (by decide)) u48 48) u112 112),Z1770,Z1770⟩,⟨bk49.2.1.1.2.2.1,(zp false [6,18,53] [] 0 0 (by decide)),bk49.2.1.1.2.2.1,bk49.2.1.1.2.2.1⟩⟩,⟨⟨Z194,(zb 33 4 (by decide)),Z194,Z194⟩,⟨Z1261,(R (R (R (R (zp true [13,28,47] [] 0 0 (by decide)) u48 48) u78 78) u93 93) u112 112),Z1261,Z1261⟩,⟨Z1965,(zp false [9,33] [40] 1 0 (by decide)),Z1965,Z1965⟩,⟨(R Z2810 u56 56),(zp false [9,39,54] [] 0 0 (by decide)),(R Z2810 u56 56),(R Z2810 u56 56)⟩⟩,⟨⟨Z386,(zb 61 1 (by decide)),Z386,Z386⟩,⟨Z1400,(R (R (R (R (zp true [19,22,47] [] 0 0 (by decide)) u48 48) u84 84) u87 87) u112 112),Z1400,Z1400⟩,⟨Z2199,(zp false [29,33] [40] 1 0 (by decide)),Z2199,Z2199⟩,⟨Z2999,(R (zp false [18,27,30] [] 0 0 (by decide)) u92 92),Z2999,Z2999⟩⟩,⟨⟨(R (R Z617 u80 80) u92 92),(R (R (zp true [47,59] [32] 0 1 (by decide)) u48 48) u112 112),(R (R Z617 u80 80) u92 92),(R (R Z617 u80 80) u92 92)⟩,⟨(R (R Z1566 u78 78) u93 93),(R (R (zp true [22,28,59] [] 0 0 (by decide)) u87 87) u93 93),(R (R Z1566 u78 78) u93 93),(R (R Z1566 u78 78) u93 93)⟩,⟨Z2329,(R (zp false [3,27,39] [] 0 0 (by decide)) u92 92),Z2329,Z2329⟩,⟨Z3205,(R (zp false [27,29,39] [] 0 0 (by decide)) u92 92),Z3205,Z3205⟩⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.2,(zb 18 0 (by decide)),bk1.1.2.2.1.2.2,bk1.1.2.2.1.2.2⟩,⟨Z1009,(zp true [11,26,59] [] 0 0 (by decide)),Z1009,Z1009⟩,⟨bk107.1.1.2.2.2.1,(R (R (zp true [47,61,62] [] 0 0 (by decide)) u48 48) u112 112),bk107.1.1.2.2.2.1,bk107.1.1.2.2.2.1⟩,⟨(R Z2651 u56 56),(zp false [6,29,54] [] 0 0 (by decide)),(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨Z262,(zb 39 4 (by decide)),Z262,Z262⟩,⟨Z1310,(R (R (R (zp true [13,47,61] [] 0 0 (by decide)) u48 48) u78 78) u112 112),Z1310,Z1310⟩,⟨Z2009,(zp false [18,20] [46] 0 1 (by decide)),Z2009,Z2009⟩,⟨(R u120 Z2877 120),(zp false [17,20,24] [] 0 0 (by decide)),(R u120 Z2877 120),(R u120 Z2877 120)⟩⟩,⟨⟨Z455,(R (zp true [7,13] [32] 0 1 (by decide)) u78 78),Z455,Z455⟩,⟨Z1421,(R (zp true [19,31,61] [] 0 0 (by decide)) u84 84),Z1421,Z1421⟩,⟨(R u43 Z2225 43),(zp false [33,53] [40] 1 0 (by decide)),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z3063,(zp false [18,39,63] [] 0 0 (by decide)),Z3063,Z3063⟩⟩,⟨⟨Z764,(R (zp true [7,13,61] [] 0 0 (by decide)) u78 78),Z764,Z764⟩,⟨Z1582,(R (zp true [25,28,31] [] 0 0 (by decide)) u93 93),Z1582,Z1582⟩,⟨bk49.1.1.1.1.2.2,(zp false [3,39,53] [] 0 0 (by decide)),bk49.1.1.1.1.2.2,bk49.1.1.1.1.2.2⟩,⟨Z3250,(R (zp false [27,53,63] [] 0 0 (by decide)) u92 92),Z3250,Z3250⟩⟩⟩,⟨⟨⟨bk1.2.1.2.1.1,(zb 22 4 (by decide)),bk1.2.1.2.1.1,bk1.2.1.2.1.1⟩,⟨(R (R Z1094 u87 87) u93 93),(R (zp true [13,14,31] [] 0 0 (by decide)) u78 78),(R (R Z1094 u87 87) u93 93),(R (R Z1094 u87 87) u93 93)⟩,⟨Z1875,(zp false [3,54] [46] 0 1 (by decide)),Z1875,Z1875⟩,⟨bk113.2.2.2.1.1,(zp false [9,18,29] [] 0 0 (by decide)),bk113.2.2.2.1.1,bk113.2.2.2.1.1⟩⟩,⟨⟨(R Z298 u78 78),(zb 48 0 (by decide)),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1326,(R (zp true [14,22,59] [] 0 0 (by decide)) u87 87),Z1326,Z1326⟩,⟨Z2048,(R (zp false [20,27] [46] 0 1 (by decide)) u92 92),Z2048,Z2048⟩,⟨bk113.2.2.2.2.2.2,(R (zp false [17,27,29] [] 0 0 (by decide)) u92 92),bk113.2.2.2.2.2.2,bk113.2.2.2.2.2.2⟩⟩,⟨⟨(R Z506 u78 78),(R (R (R (zp true [13,47] [32] 0 0 (by decide)) u48 48) u78 78) u112 112),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1437,(R (R (R (R (zp true [21,22,47] [] 0 0 (by decide)) u22 22) u48 48) u87 87) u112 112),Z1437,Z1437⟩,⟨Z2242,(zp false [3,6,63] [] 0 0 (by decide)),Z2242,Z2242⟩,⟨Z3099,(zp false [20,29,54] [] 0 0 (by decide)),Z3099,Z3099⟩⟩,⟨⟨(R u16 Z794 16),(R (zp true [7,22,35] [] 0 0 (by decide)) u87 87),(R u16 Z794 16),(R u16 Z794 16)⟩,⟨(R (R Z1619 u87 87) u93 93),(R (zp true [26,28,61] [] 0 0 (by decide)) u93 93),(R (R Z1619 u87 87) u93 93),(R (R Z1619 u87 87) u93 93)⟩,⟨bk113.1.2.1.1.1,(zp false [5,20,63] [] 0 0 (by decide)),bk113.1.2.1.1.1,bk113.1.2.1.1.1⟩,⟨Z3294,(zp false [29,51,53] [] 0 0 (by decide)),Z3294,Z3294⟩⟩⟩,⟨⟨⟨Z162,(zb 28 2 (by decide)),Z162,Z162⟩,⟨Z1162,(R (R (R (R (zp true [13,21,47] [] 0 0 (by decide)) u22 22) u48 48) u78 78) u112 112),Z1162,Z1162⟩,⟨bk109.1.1.2.1.1,(zp false [6,18] [46] 0 1 (by decide)),bk109.1.1.2.1.1,bk109.1.1.2.1.1⟩,⟨Z2768,(R (zp false [9,27,29] [] 0 0 (by decide)) u92 92),Z2768,Z2768⟩⟩,⟨⟨(R Z351 u87 87),(zb 54 5 (by decide)),(R Z351 u87 87),(R Z351 u87 87)⟩,⟨(R Z1356 u92 92),(R (R (zp true [14,35,47] [] 0 0 (by decide)) u48 48) u112 112),(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨(R Z2097 u112 112),(zp false [24,30] [46] 0 1 (by decide)),(R Z2097 u112 112),(R Z2097 u112 112)⟩,⟨Z2979,(zp false [17,39,51] [] 0 0 (by decide)),Z2979,Z2979⟩⟩,⟨⟨bk107.1.1.2.1.2.1,(R (R (zp true [25,47] [32] 0 1 (by decide)) u48 48) u112 112),bk107.1.1.2.1.2.1,bk107.1.1.2.1.2.1⟩,⟨Z1523,(R (zp true [21,38,59] [] 0 0 (by decide)) u22 22),Z1523,Z1523⟩,⟨(R u45 Z2312 45),(zp false [3,17,63] [] 0 0 (by decide)),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨bk109.2.2.2.2.2.2,(R (zp false [24,27,57] [] 0 0 (by decide)) u92 92),bk109.2.2.2.2.2.2,bk109.2.2.2.2.2.2⟩⟩,⟨⟨Z926,(R (R (zp true [7,41,47] [] 0 0 (by decide)) u48 48) u112 112),Z926,Z926⟩,⟨(R u88 Z1660 88),(R (R (R (zp true [28,47,61] [] 0 0 (by decide)) u48 48) u93 93) u112 112),(R u88 Z1660 88),(R u88 Z1660 88)⟩,⟨bk49.1.2.1.1.2.2,(zp false [5,30,63] [] 0 0 (by decide)),bk49.1.2.1.1.2.2,bk49.1.2.1.1.2.2⟩,⟨Z3337,(zp false [39,57,63] [] 0 0 (by decide)),Z3337,Z3337⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.2.1.2.1,(zb 5 0 (by decide)),bk1.1.1.2.1.2.1,bk1.1.1.2.1.2.1⟩,⟨(R Z932 u84 84),(R (R (zp true [11,13,21] [] 0 0 (by decide)) u22 22) u78 78),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R u113 bk65.2.1.2.2.1.1 113),(R (R (zp true [31,38,47] [] 0 0 (by decide)) u48 48) u112 112),(R u113 bk65.2.1.2.2.1.1 113),(R u113 bk65.2.1.2.2.1.1 113)⟩,⟨bk113.1.2.2.2.2.1,(zp false [5,53,63] [] 0 0 (by decide)),bk113.1.2.2.2.2.1,bk113.1.2.2.2.2.1⟩⟩,⟨⟨Z172,(zb 29 2 (by decide)),Z172,Z172⟩,⟨Z1167,(R (R (R (R (zp true [13,22,47] [] 0 0 (by decide)) u48 48) u78 78) u87 87) u112 112),Z1167,Z1167⟩,⟨bk109.1.2.1.1.1,(zp false [6,29] [46] 0 1 (by decide)),bk109.1.2.1.1.1,bk109.1.2.1.1.1⟩,⟨(R u120 Z2775 120),(R (zp false [9,27,57] [] 0 0 (by decide)) u92 92),(R u120 Z2775 120),(R u120 Z2775 120)⟩⟩,⟨⟨Z357,(zb 57 3 (by decide)),Z357,Z357⟩,⟨Z1361,(R (R (zp true [14,47,59] [] 0 0 (by decide)) u48 48) u112 112),Z1361,Z1361⟩,⟨(R u109 bk107.1.2.1.2.1.1 109),(R (zp false [27,29] [40] 1 0 (by decide)) u92 92),(R u109 bk107.1.2.1.2.1.1 109),(R u109 bk107.1.2.1.2.1.1 109)⟩,⟨Z2987,(zp false [17,51,57] [] 0 0 (by decide)),Z2987,Z2987⟩⟩,⟨⟨(R u16 Z577 16),(R (R (R (zp true [28,47] [32] 0 1 (by decide)) u48 48) u93 93) u112 112),(R u16 Z577 16),(R u16 Z577 16)⟩,⟨Z1532,(R (R (R (zp true [21,47,62] [] 0 0 (by decide)) u22 22) u48 48) u112 112),Z1532,Z1532⟩,⟨bk109.1.2.2.1.2,(zp false [3,18,53] [] 0 0 (by decide)),bk109.1.2.2.1.2,bk109.1.2.2.1.2⟩,⟨Z3173,(zp false [24,29,54] [] 0 0 (by decide)),Z3173,Z3173⟩⟩⟩,⟨⟨⟨bk65.1.1.2.2.2.2,(zb 13 5 (by decide)),bk65.1.1.2.2.2.2,bk65.1.1.2.2.2.2⟩,⟨(R Z986 u84 84),(R (R (zp true [11,21,28] [] 0 0 (by decide)) u22 22) u93 93),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1778,(R (R (zp true [37,47,61] [] 0 0 (by decide)) u48 48) u112 112),Z1778,Z1778⟩,⟨bk113.2.1.2.1.1,(zp false [6,24,29] [] 0 0 (by decide)),bk113.2.1.2.1.1,bk113.2.1.2.1.1⟩⟩,⟨⟨bk65.2.2.1.2.1.2,(zb 35 3 (by decide)),bk65.2.2.1.2.1.2,bk65.2.2.1.2.1.2⟩,⟨Z1278,(R (zp true [13,31,59] [] 0 0 (by decide)) u78 78),Z1278,Z1278⟩,⟨Z1986,(zp false [17,20] [40] 1 0 (by decide)),Z1986,Z1986⟩,⟨(R u120 Z2818 120),(zp false [9,54,63] [] 0 0 (by decide)),(R u120 Z2818 120),(R u120 Z2818 120)⟩⟩,⟨⟨(R u88 Z398 88),(zb 62 0 (by decide)),(R u88 Z398 88),(R u88 Z398 88)⟩,⟨(R Z1409 u92 92),(R (R (zp true [19,26,28] [] 0 0 (by decide)) u84 84) u93 93),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨Z2205,(zp false [29,57] [46] 0 0 (by decide)),Z2205,Z2205⟩,⟨bk107.2.2.2.2.1.2,(zp false [18,29,30] [] 0 0 (by decide)),bk107.2.2.2.2.1.2,bk107.2.2.2.2.1.2⟩⟩,⟨⟨bk109.1.1.1.2.1,(R (zp true [7,11,13] [] 0 0 (by decide)) u78 78),bk109.1.1.1.2.1,bk109.1.1.1.2.1⟩,⟨(R Z1571 u78 78),(R (zp true [22,31,59] [] 0 0 (by decide)) u87 87),(R Z1571 u78 78),(R Z1571 u78 78)⟩,⟨bk45.2.1.2.1.1,(zp false [3,29,33] [] 0 0 (by decide)),bk45.2.1.2.1.1,bk45.2.1.2.1.1⟩,⟨Z3210,(R (zp false [27,29,63] [] 0 0 (by decide)) u92 92),Z3210,Z3210⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.2,(zb 18 5 (by decide)),bk65.1.2.1.1.2.2,bk65.1.2.1.1.2.2⟩,⟨Z1056,(zp true [11,31,59] [] 0 0 (by decide)),Z1056,Z1056⟩,⟨Z1850,(zp false [3,20] [40] 1 0 (by decide)),Z1850,Z1850⟩,⟨(R u120 Z2665 120),(zp false [6,51,63] [] 0 0 (by decide)),(R u120 Z2665 120),(R u120 Z2665 120)⟩⟩,⟨⟨(R Z272 u22 22),(zb 41 4 (by decide)),(R Z272 u22 22),(R Z272 u22 22)⟩,⟨Z1315,(R (zp true [14,19,62] [] 0 0 (by decide)) u84 84),Z1315,Z1315⟩,⟨Z2022,(zp false [18,30] [46] 0 1 (by decide)),Z2022,Z2022⟩,⟨(R u120 (R u88 Z2884 88) 120),(zp false [17,20,51] [] 0 0 (by decide)),(R u120 (R u88 Z2884 88) 120),(R u120 (R u88 Z2884 88) 120)⟩⟩,⟨⟨Z477,(R (R (zp true [7,47] [32] 0 1 (by decide)) u48 48) u112 112),Z477,Z477⟩,⟨Z1426,(R (zp true [19,38,62] [] 0 0 (by decide)) u84 84),Z1426,Z1426⟩,⟨bk107.1.2.2.2.1.1,(zp false [51,54] [46] 0 1 (by decide)),bk107.1.2.2.2.1.1,bk107.1.2.2.2.1.1⟩,⟨Z3073,(zp false [20,24,57] [] 0 0 (by decide)),Z3073,Z3073⟩⟩,⟨⟨(R Z775 u80 80),(R (zp true [7,19,31] [] 0 0 (by decide)) u84 84),(R Z775 u80 80),(R Z775 u80 80)⟩,⟨Z1587,(zp true [25,31,59] [] 0 0 (by decide)),Z1587,Z1587⟩,⟨bk49.1.1.2.1.2.2,(zp false [3,53,57] [] 0 0 (by decide)),bk49.1.1.2.1.2.2,bk49.1.1.2.1.2.2⟩,⟨Z3261,(zp false [29,30,63] [] 0 0 (by decide)),Z3261,Z3261⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.1,(zb 25 2 (by decide)),bk65.2.1.2.1.2.1,bk65.2.1.2.1.2.1⟩,⟨(R u88 Z1132 88),(R (R (R (zp true [13,19,28] [] 0 0 (by decide)) u78 78) u84 84) u93 93),(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨Z1882,(zp false [5,20] [40] 1 0 (by decide)),Z1882,Z1882⟩,⟨Z2731,(zp false [9,20,39] [] 0 0 (by decide)),Z2731,Z2731⟩⟩,⟨⟨Z310,(zb 51 4 (by decide)),Z310,Z310⟩,⟨Z1339,(zp true [14,26,31] [] 0 0 (by decide)),Z1339,Z1339⟩,⟨Z2062,(zp false [20,39] [40] 1 0 (by decide)),Z2062,Z2062⟩,⟨Z2961,(R (zp false [17,27,57] [] 0 0 (by decide)) u92 92),Z2961,Z2961⟩⟩,⟨⟨(R Z511 u78 78),(R (R (R (zp true [19,47] [16] 1 0 (by decide)) u48 48) u84 84) u112 112),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1472,(R (R (R (zp true [21,25,47] [] 0 0 (by decide)) u22 22) u48 48) u112 112),Z1472,Z1472⟩,⟨bk43.2.2.1.1.1,(zp false [3,9,54] [] 0 0 (by decide)),bk43.2.2.1.1.1,bk43.2.2.1.1.1⟩,⟨(R Z3104 u92 92),(zp false [20,39,54] [] 0 0 (by decide)),(R Z3104 u92 92),(R Z3104 u92 92)⟩⟩,⟨⟨(R u49 bk1.2.1.1.1.1 49),(R (R (R (zp true [7,28,47] [] 0 0 (by decide)) u48 48) u93 93) u112 112),(R u49 bk1.2.1.1.1.1 49),(R u49 bk1.2.1.1.1.1 49)⟩,⟨Z1625,(zp true [26,37,61] [] 0 0 (by decide)),Z1625,Z1625⟩,⟨(R u113 Z2521 113),(R (zp false [5,27,39] [] 0 0 (by decide)) u92 92),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3303,(zp false [29,53,63] [] 0 0 (by decide)),Z3303,Z3303⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.1,(zb 5 4 (by decide)),bk65.1.1.1.1.2.1,bk65.1.1.1.1.2.1⟩,⟨Z941,(R (R (R (zp true [11,13,47] [] 0 0 (by decide)) u48 48) u78 78) u112 112),Z941,Z941⟩,⟨Z1742,(zp true [31,41,59] [] 0 0 (by decide)),Z1742,Z1742⟩,⟨bk113.1.2.2.2.2.2,(zp false [6,17,18] [] 0 0 (by decide)),bk113.1.2.2.2.2.2,bk113.1.2.2.2.2.2⟩⟩,⟨⟨Z185,(zb 31 1 (by decide)),Z185,Z185⟩,⟨(R u88 Z1241 88),(R (zp true [13,25,59] [] 0 0 (by decide)) u78 78),(R u88 Z1241 88),(R u88 Z1241 88)⟩,⟨Z1953,(zp false [6,53] [46] 0 1 (by decide)),Z1953,Z1953⟩,⟨Z2780,(zp false [9,29,53] [] 0 0 (by decide)),Z2780,Z2780⟩⟩,⟨⟨(R u16 Z364 16),(zb 59 2 (by decide)),(R u16 Z364 16),(R u16 Z364 16)⟩,⟨Z1382,(R (R (R (zp true [19,21,22] [] 0 0 (by decide)) u22 22) u84 84) u87 87),Z1382,Z1382⟩,⟨Z2175,(R (zp false [27,33] [40] 1 0 (by decide)) u92 92),Z2175,Z2175⟩,⟨Z2991,(zp false [17,54,63] [] 0 0 (by decide)),Z2991,Z2991⟩⟩,⟨⟨Z593,(R (R (zp true [31,47] [32] 0 1 (by decide)) u48 48) u112 112),Z593,Z593⟩,⟨(R Z1541 u22 22),(R (R (zp true [22,26,28] [] 0 0 (by decide)) u87 87) u93 93),(R Z1541 u22 22),(R Z1541 u22 22)⟩,⟨bk109.1.2.1.2.2.2,(zp false [3,20,63] [] 0 0 (by decide)),bk109.1.2.1.2.2.2,bk109.1.2.1.2.2.2⟩,⟨Z3183,(zp false [24,30,63] [] 0 0 (by decide)),Z3183,Z3183⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.2,(zb 15 4 (by decide)),bk1.1.2.1.2.1.2,bk1.1.2.1.2.1.2⟩,⟨Z993,(R (zp true [11,22,35] [] 0 0 (by decide)) u87 87),Z993,Z993⟩,⟨Z1782,(R (R (zp true [38,47,61] [] 0 0 (by decide)) u48 48) u112 112),Z1782,Z1782⟩,⟨bk113.2.1.1.2.2.2,(R (zp false [6,27,54] [] 0 0 (by decide)) u92 92),bk113.2.1.1.2.2.2,bk113.2.1.1.2.2.2⟩⟩,⟨⟨bk65.2.2.1.2.2.1,(zb 37 3 (by decide)),bk65.2.2.1.2.2.1,bk65.2.2.1.2.2.1⟩,⟨(R Z1302 u93 93),(R (R (R (zp true [13,37,47] [] 0 0 (by decide)) u48 48) u78 78) u112 112),(R Z1302 u93 93),(R Z1302 u93 93)⟩,⟨Z1991,(zp false [17,30] [40] 1 0 (by decide)),Z1991,Z1991⟩,⟨(R u120 Z2867 120),(zp false [17,18,29] [] 0 0 (by decide)),(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨bk1.2.2.2.1.2.1,(zb 62 3 (by decide)),bk1.2.2.2.1.2.1,bk1.2.2.2.1.2.1⟩,⟨Z1414,(R (R (R (R (zp true [19,28,47] [] 0 0 (by decide)) u48 48) u84 84) u93 93) u112 112),Z1414,Z1414⟩,⟨bk43.1.2.2.1.2.1,(zp false [30,39] [46] 0 1 (by decide)),bk43.1.2.2.1.2.1,bk43.1.2.2.1.2.1⟩,⟨bk107.2.2.1.2.2.2,(zp false [18,29,53] [] 0 0 (by decide)),bk107.2.2.1.2.2.2,bk107.2.2.1.2.2.2⟩⟩,⟨⟨(R u16 Z683 16),(R (R (zp true [7,13,19] [] 0 0 (by decide)) u78 78) u84 84),(R u16 Z683 16),(R u16 Z683 16)⟩,⟨Z1575,(R (R (R (zp true [22,47,59] [] 0 0 (by decide)) u48 48) u87 87) u112 112),Z1575,Z1575⟩,⟨bk109.2.1.2.1.2,(zp false [3,29,54] [] 0 0 (by decide)),bk109.2.1.2.1.2,bk109.2.1.2.1.2⟩,⟨Z3235,(R (zp false [27,33,63] [] 0 0 (by decide)) u92 92),Z3235,Z3235⟩⟩⟩,⟨⟨⟨bk65.1.2.2.1.1,(zb 20 1 (by decide)),bk65.1.2.2.1.1,bk65.1.2.2.1.1⟩,⟨(R Z1065 u22 22),(R (R (zp true [11,41,47] [] 0 0 (by decide)) u48 48) u112 112),(R Z1065 u22 22),(R Z1065 u22 22)⟩,⟨Z1862,(zp false [3,29] [46] 0 1 (by decide)),Z1862,Z1862⟩,⟨Z2681,(R (zp false [9,17,27] [] 0 0 (by decide)) u92 92),Z2681,Z2681⟩⟩,⟨⟨Z286,(zb 42 4 (by decide)),Z286,Z286⟩,⟨Z1319,(R (zp true [14,21,59] [] 0 0 (by decide)) u22 22),Z1319,Z1319⟩,⟨Z2034,(zp false [18,51] [46] 0 1 (by decide)),Z2034,Z2034⟩,⟨Z2893,(zp false [17,20,63] [] 0 0 (by decide)),Z2893,Z2893⟩⟩,⟨⟨Z484,(zp true [11,31] [32] 0 1 (by decide)),Z484,Z484⟩,⟨Z1430,(R (R (R (zp true [19,47,62] [] 0 0 (by decide)) u48 48) u84 84) u112 112),Z1430,Z1430⟩,⟨bk107.2.1.1.1.2.2,(zp false [57,63] [40] 1 0 (by decide)),bk107.2.1.1.1.2.2,bk107.2.1.1.1.2.2⟩,⟨Z3077,(R (zp false [20,27,57] [] 0 0 (by decide)) u92 92),Z3077,Z3077⟩⟩,⟨⟨(R u16 Z780 16),(R (R (R (zp true [7,19,47] [] 0 0 (by decide)) u48 48) u84 84) u112 112),(R u16 Z780 16),(R u16 Z780 16)⟩,⟨Z1591,(R (R (zp true [25,47,59] [] 0 0 (by decide)) u48 48) u112 112),Z1591,Z1591⟩,⟨bk113.1.1.1.2.2.1,(zp false [5,6,63] [] 0 0 (by decide)),bk113.1.1.1.2.2.1,bk113.1.1.1.2.2.1⟩,⟨Z3265,(zp false [29,33,54] [] 0 0 (by decide)),Z3265,Z3265⟩⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.1,(zb 26 2 (by decide)),bk65.2.1.1.1.2.1,bk65.2.1.1.1.2.1⟩,⟨(R u88 Z1136 88),(R (R (R (R (zp true [13,19,47] [] 0 0 (by decide)) u48 48) u78 78) u84 84) u112 112),(R u88 Z1136 88),(R u88 Z1136 88)⟩,⟨Z1887,(zp false [5,29] [40] 1 0 (by decide)),Z1887,Z1887⟩,⟨(R (R Z2757 u22 22) u56 56),(zp false [9,20,63] [] 0 0 (by decide)),(R (R Z2757 u22 22) u56 56),(R (R Z2757 u22 22) u56 56)⟩⟩,⟨⟨Z331,(zb 53 2 (by decide)),Z331,Z331⟩,⟨Z1343,(R (zp true [14,28,38] [] 0 0 (by decide)) u93 93),Z1343,Z1343⟩,⟨(R u120 Z2081 120),(zp false [20,54] [40] 1 0 (by decide)),(R u120 Z2081 120),(R u120 Z2081 120)⟩,⟨Z2970,(zp false [17,29,51] [] 0 0 (by decide)),Z2970,Z2970⟩⟩,⟨⟨bk43.1.1.1.2.2.1,(R (R (R (zp true [21,47] [16] 1 0 (by decide)) u22 22) u48 48) u112 112),bk43.1.1.1.2.2.1,bk43.1.1.1.2.2.1⟩,⟨Z1488,(R (R (zp true [21,28,59] [] 0 0 (by decide)) u22 22) u93 93),Z1488,Z1488⟩,⟨bk107.2.1.1.2.2.2,(R (zp false [3,17,27] [] 0 0 (by decide)) u92 92),bk107.2.1.1.2.2.2,bk107.2.1.1.2.2.2⟩,⟨bk45.2.2.2.2.2.2,(zp false [20,53,63] [] 0 0 (by decide)),bk45.2.2.2.2.2.2,bk45.2.2.2.2.2.2⟩⟩,⟨⟨(R u113 bk65.2.1.1.1.1 113),(R (R (zp true [7,31,47] [] 0 0 (by decide)) u48 48) u112 112),(R u113 bk65.2.1.1.1.1 113),(R u113 bk65.2.1.1.1.1 113)⟩,⟨(R u16 Z1637 16),(R (R (zp true [26,47,62] [] 0 0 (by decide)) u48 48) u112 112),(R u16 Z1637 16),(R u16 Z1637 16)⟩,⟨bk49.1.2.1.2.2.1,(R (zp false [5,27,63] [] 0 0 (by decide)) u92 92),bk49.1.2.1.2.2.1,bk49.1.2.1.2.2.1⟩,⟨Z3317,(zp false [33,51,63] [] 0 0 (by decide)),Z3317,Z3317⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.2,(zb 9 0 (by decide)),bk65.1.1.1.1.2.2,bk65.1.1.1.1.2.2⟩,⟨Z958,(R (zp true [11,19,25] [] 0 0 (by decide)) u84 84),Z958,Z958⟩,⟨Z1756,(R (R (zp true [31,47,62] [] 0 0 (by decide)) u48 48) u112 112),Z1756,Z1756⟩,⟨bk49.2.1.2.1.2.1,(zp false [6,17,63] [] 0 0 (by decide)),bk49.2.1.2.1.2.1,bk49.2.1.2.1.2.1⟩⟩,⟨⟨(R Z191 u84 84),(zb 33 0 (by decide)),(R Z191 u84 84),(R Z191 u84 84)⟩,⟨(R u88 (R (R Z1248 u84 84) u87 87) 88),(R (R (R (zp true [13,26,47] [] 0 0 (by decide)) u48 48) u78 78) u112 112),(R u88 (R (R Z1248 u84 84) u87 87) 88),(R u88 (R (R Z1248 u84 84) u87 87) 88)⟩,⟨Z1961,(zp false [9,20] [40] 1 0 (by decide)),Z1961,Z1961⟩,⟨Z2807,(zp false [9,33,54] [] 0 0 (by decide)),Z2807,Z2807⟩⟩,⟨⟨Z380,(m.conC 0 (by decide)),Z380,Z380⟩,⟨Z1397,(R (R (R (zp true [19,22,28] [] 0 0 (by decide)) u84 84) u87 87) u93 93),Z1397,Z1397⟩,⟨Z2195,(R (zp false [27,54] [46] 0 1 (by decide)) u92 92),Z2195,Z2195⟩,⟨Z2996,(zp false [18,24,29] [] 0 0 (by decide)),Z2996,Z2996⟩⟩,⟨⟨(R (R Z614 u80 80) u92 92),(R (R (zp true [41,47] [16] 1 0 (by decide)) u48 48) u112 112),(R (R Z614 u80 80) u92 92),(R (R Z614 u80 80) u92 92)⟩,⟨Z1558,(R (R (zp true [22,28,31] [] 0 0 (by decide)) u87 87) u93 93),Z1558,Z1558⟩,⟨bk109.1.2.1.1.2,(zp false [3,24,57] [] 0 0 (by decide)),bk109.1.2.1.1.2,bk109.1.2.1.1.2⟩,⟨Z3199,(zp false [24,57,63] [] 0 0 (by decide)),Z3199,Z3199⟩⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.1,(zb 17 3 (by decide)),bk1.1.2.2.1.2.1,bk1.1.2.2.1.2.1⟩,⟨Z1003,(R (zp true [11,26,28] [] 0 0 (by decide)) u93 93),Z1003,Z1003⟩,⟨bk107.1.1.2.2.1.2,(R (R (zp true [41,47,62] [] 0 0 (by decide)) u48 48) u112 112),bk107.1.1.2.2.1.2,bk107.1.1.2.2.1.2⟩,⟨Z2637,(zp false [6,29,39] [] 0 0 (by decide)),Z2637,Z2637⟩⟩,⟨⟨bk65.2.2.1.1.1,(zb 38 3 (by decide)),bk65.2.2.1.1.1,bk65.2.2.1.1.1⟩,⟨Z1307,(R (R (R (zp true [13,41,47] [] 0 0 (by decide)) u48 48) u78 78) u112 112),Z1307,Z1307⟩,⟨Z1995,(zp false [17,54] [46] 0 1 (by decide)),Z1995,Z1995⟩,⟨(R u120 Z2874 120),(zp false [17,18,51] [] 0 0 (by decide)),(R u120 Z2874 120),(R u120 Z2874 120)⟩⟩,⟨⟨bk65.2.2.2.2.1.2,(zb 63 2 (by decide)),bk65.2.2.2.2.1.2,bk65.2.2.2.2.1.2⟩,⟨Z1418,(R (zp true [19,31,38] [] 0 0 (by decide)) u84 84),Z1418,Z1418⟩,⟨bk43.1.2.1.2.2.2,(zp false [30,63] [40] 1 0 (by decide)),bk43.1.2.1.2.2.2,bk43.1.2.1.2.2.2⟩,⟨Z3047,(zp false [18,30,63] [] 0 0 (by decide)),Z3047,Z3047⟩⟩,⟨⟨Z724,(R (zp true [7,13,37] [] 0 0 (by decide)) u78 78),Z724,Z724⟩,⟨Z1579,(zp true [25,26,31] [] 0 0 (by decide)),Z1579,Z1579⟩,⟨(R u109 bk107.2.2.1.1.2.2 109),(zp false [3,30,63] [] 0 0 (by decide)),(R u109 bk107.2.2.1.1.2.2 109),(R u109 bk107.2.2.1.1.2.2 109)⟩,⟨Z3239,(R (zp false [27,51,57] [] 0 0 (by decide)) u92 92),Z3239,Z3239⟩⟩⟩,⟨⟨⟨Z87,(zb 22 1 (by decide)),Z87,Z87⟩,⟨(R (R Z1090 u87 87) u93 93),(R (R (zp true [13,14,22] [] 0 0 (by decide)) u78 78) u87 87),(R (R Z1090 u87 87) u93 93),(R (R Z1090 u87 87) u93 93)⟩,⟨Z1870,(zp false [3,51] [46] 0 1 (by decide)),Z1870,Z1870⟩,⟨bk113.2.2.1.2.1,(zp false [9,17,57] [] 0 0 (by decide)),bk113.2.2.1.2.1,bk113.2.2.1.2.1⟩⟩,⟨⟨(R Z295 u78 78),(zb 44 4 (by decide)),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1323,(R (R (zp true [14,22,28] [] 0 0 (by decide)) u87 87) u93 93),Z1323,Z1323⟩,⟨Z2044,(zp false [18,63] [46] 0 1 (by decide)),Z2044,Z2044⟩,⟨bk113.2.2.2.1.2.1,(zp false [17,24,39] [] 0 0 (by decide)),bk113.2.2.2.1.2.1,bk113.2.2.2.1.2.1⟩⟩,⟨⟨Z499,(R (zp true [13,31] [32] 0 1 (by decide)) u78 78),Z499,Z499⟩,⟨Z1434,(R (R (R (zp true [21,22,28] [] 0 0 (by decide)) u22 22) u87 87) u93 93),Z1434,Z1434⟩,⟨bk107.1.2.1.2.2.1,(zp false [3,6,29] [] 0 0 (by decide)),bk107.1.2.1.2.2.1,bk107.1.2.1.2.2.1⟩,⟨Z3089,(zp false [20,29,39] [] 0 0 (by decide)),Z3089,Z3089⟩⟩,⟨⟨(R u16 Z788 16),(R (R (R (zp true [7,21,47] [] 0 0 (by decide)) u22 22) u48 48) u112 112),(R u16 Z788 16),(R u16 Z788 16)⟩,⟨Z1605,(R (zp true [26,28,37] [] 0 0 (by decide)) u93 93),Z1605,Z1605⟩,⟨bk113.1.1.2.2.1,(zp false [5,17,63] [] 0 0 (by decide)),bk113.1.1.2.2.1,bk113.1.1.2.2.1⟩,⟨(R (R Z3290 u48 48) u56 56),(zp false [29,39,54] [] 0 0 (by decide)),(R (R Z3290 u48 48) u56 56),(R (R Z3290 u48 48) u56 56)⟩⟩⟩,⟨⟨⟨Z159,(zb 27 3 (by decide)),Z159,Z159⟩,⟨Z1159,(R (R (zp true [13,21,31] [] 0 0 (by decide)) u22 22) u78 78),Z1159,Z1159⟩,⟨bk45.1.1.2.2.1,(zp false [5,53] [40] 1 0 (by decide)),bk45.1.1.2.2.1,bk45.1.1.2.2.1⟩,⟨(R u120 Z2762 120),(zp false [9,24,39] [] 0 0 (by decide)),(R u120 Z2762 120),(R u120 Z2762 120)⟩⟩,⟨⟨(R Z347 u87 87),(zb 54 1 (by decide)),(R Z347 u87 87),(R Z347 u87 87)⟩,⟨Z1353,(R (zp true [14,28,62] [] 0 0 (by decide)) u93 93),Z1353,Z1353⟩,⟨Z2088,(zp false [20,63] [46] 0 1 (by decide)),Z2088,Z2088⟩,⟨Z2975,(zp false [17,29,63] [] 0 0 (by decide)),Z2975,Z2975⟩⟩,⟨⟨bk107.1.1.1.1.2.1,(R (R (R (zp true [22,47] [32] 0 1 (by decide)) u48 48) u87 87) u112 112),bk107.1.1.1.1.2.1,bk107.1.1.1.1.2.1⟩,⟨Z1519,(R (R (R (zp true [21,35,47] [] 0 0 (by decide)) u22 22) u48 48) u112 112),Z1519,Z1519⟩,⟨bk45.1.2.2.1.2.2,(zp false [3,17,51] [] 0 0 (by decide)),bk45.1.2.2.1.2.2,bk45.1.2.2.1.2.2⟩,⟨bk109.2.2.2.1.2.2,(R (zp false [24,27,39] [] 0 0 (by decide)) u92 92),bk109.2.2.2.1.2.2,bk109.2.2.2.1.2.2⟩⟩,⟨⟨(R Z906 u22 22),(R (R (zp true [7,35,47] [] 0 0 (by decide)) u48 48) u112 112),(R Z906 u22 22),(R Z906 u22 22)⟩,⟨(R Z1647 u24 24),(R (zp true [28,31,62] [] 0 0 (by decide)) u93 93),(R Z1647 u24 24),(R Z1647 u24 24)⟩,⟨bk49.1.2.2.1.2.1,(zp false [5,29,53] [] 0 0 (by decide)),bk49.1.2.2.1.2.1,bk49.1.2.2.1.2.1⟩,⟨Z3322,(zp false [39,53,54] [] 0 0 (by decide)),Z3322,Z3322⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.1,(zb 9 4 (by decide)),bk65.1.1.2.1.1,bk65.1.1.2.1.1⟩,⟨Z982,(R (zp true [11,19,41] [] 0 0 (by decide)) u84 84),Z982,Z982⟩,⟨Z1771,(R (R (zp true [35,47,61] [] 0 0 (by decide)) u48 48) u112 112),Z1771,Z1771⟩,⟨bk49.2.1.1.1.1,(zp false [6,18,54] [] 0 0 (by decide)),bk49.2.1.1.1.1,bk49.2.1.1.1.1⟩⟩,⟨⟨bk1.2.2.1.2.1.2,(zb 33 5 (by decide)),bk1.2.2.1.2.1.2,bk1.2.2.1.2.1.2⟩,⟨Z1266,(R (R (zp true [13,28,59] [] 0 0 (by decide)) u78 78) u93 93),Z1266,Z1266⟩,⟨Z1967,(zp false [9,53] [40] 1 0 (by decide)),Z1967,Z1967⟩,⟨(R Z2811 u56 56),(zp false [9,39,57] [] 0 0 (by decide)),(R Z2811 u56 56),(R Z2811 u56 56)⟩⟩,⟨⟨(R u88 Z389 88),(m.conC 7 (by decide)),(R u88 Z389 88),(R u88 Z389 88)⟩,⟨Z1403,(R (R (zp true [19,22,62] [] 0 0 (by decide)) u84 84) u87 87),Z1403,Z1403⟩,⟨Z2201,(zp false [29,53] [40] 1 0 (by decide)),Z2201,Z2201⟩,⟨bk43.2.2.2.2.1.2,(R (zp false [18,27,39] [] 0 0 (by decide)) u92 92),bk43.2.2.2.2.1.2,bk43.2.2.2.2.1.2⟩⟩,⟨⟨Z618,(R (R (zp true [47,61] [16] 1 0 (by decide)) u48 48) u112 112),Z618,Z618⟩,⟨(R Z1567 u93 93),(R (R (zp true [22,28,62] [] 0 0 (by decide)) u87 87) u93 93),(R Z1567 u93 93),(R Z1567 u93 93)⟩,⟨bk45.2.1.2.2.1,(R (zp false [3,27,51] [] 0 0 (by decide)) u92 92),bk45.2.1.2.2.1,bk45.2.1.2.2.1⟩,⟨Z3206,(R (zp false [27,29,51] [] 0 0 (by decide)) u92 92),Z3206,Z3206⟩⟩⟩,⟨⟨⟨bk1.1.2.2.2.1.1,(zb 18 1 (by decide)),bk1.1.2.2.2.1.1,bk1.1.2.2.2.1.1⟩,⟨(R Z1010 u24 24),(R (R (R (zp true [11,28,47] [] 0 0 (by decide)) u48 48) u93 93) u112 112),(R Z1010 u24 24),(R Z1010 u24 24)⟩,⟨bk107.1.2.1.1.1,(zp false [20] [40,46] 1 0 (by decide)),bk107.1.2.1.1.1,bk107.1.2.1.1.1⟩,⟨(R Z2653 u56 56),(zp false [6,29,63] [] 0 0 (by decide)),(R Z2653 u56 56),(R Z2653 u56 56)⟩⟩,⟨⟨(R Z268 u22 22),(zb 41 0 (by decide)),(R Z268 u22 22),(R Z268 u22 22)⟩,⟨Z1311,(R (R (R (zp true [13,47,62] [] 0 0 (by decide)) u48 48) u78 78) u112 112),Z1311,Z1311⟩,⟨Z2017,(R (zp false [18,27] [40] 0 0 (by decide)) u92 92),Z2017,Z2017⟩,⟨(R u120 (R u88 Z2879 88) 120),(R (zp false [17,20,27] [] 0 0 (by decide)) u92 92),(R u120 (R u88 Z2879 88) 120),(R u120 (R u88 Z2879 88) 120)⟩⟩,⟨⟨Z459,(zp true [7,31] [32] 0 1 (by decide)),Z459,Z459⟩,⟨Z1422,(R (zp true [19,31,62] [] 0 0 (by decide)) u84 84),Z1422,Z1422⟩,⟨bk107.1.2.2.2.2.1,(zp false [33,57] [40] 1 0 (by decide)),bk107.1.2.2.2.2.1,bk107.1.2.2.2.2.1⟩,⟨Z3065,(zp false [18,51,63] [] 0 0 (by decide)),Z3065,Z3065⟩⟩,⟨⟨Z767,(R (zp true [7,13,62] [] 0 0 (by decide)) u78 78),Z767,Z767⟩,⟨Z1583,(R (R (R (zp true [25,28,47] [] 0 0 (by decide)) u48 48) u93 93) u112 112),Z1583,Z1583⟩,⟨bk49.1.1.1.2.1,(zp false [3,39,54] [] 0 0 (by decide)),bk49.1.1.1.2.1,bk49.1.1.1.2.1⟩,⟨Z3252,(R (zp false [27,54,57] [] 0 0 (by decide)) u92 92),Z3252,Z3252⟩⟩⟩,⟨⟨⟨bk1.2.1.1.2.1.2,(zb 24 0 (by decide)),bk1.2.1.1.2.1.2,bk1.2.1.1.2.1.2⟩,⟨(R u88 Z1122 88),(R (zp true [13,14,38] [] 0 0 (by decide)) u78 78),(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨Z1876,(zp false [3,63] [46] 0 1 (by decide)),Z1876,Z1876⟩,⟨bk113.2.2.1.2.2.2,(zp false [9,18,39] [] 0 0 (by decide)),bk113.2.2.1.2.2.2,bk113.2.2.1.2.2.2⟩⟩,⟨⟨(R Z299 u78 78),(zb 48 4 (by decide)),(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1327,(R (zp true [14,22,62] [] 0 0 (by decide)) u87 87),Z1327,Z1327⟩,⟨Z2049,(zp false [20,29] [40] 1 0 (by decide)),Z2049,Z2049⟩,⟨Z2942,(R (zp false [17,27,30] [] 0 0 (by decide)) u92 92),Z2942,Z2942⟩⟩,⟨⟨(R Z507 u78 78),(R (R (R (zp true [13,47] [32] 0 1 (by decide)) u48 48) u78 78) u112 112),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1439,(R (R (zp true [21,22,61] [] 0 0 (by decide)) u22 22) u87 87),Z1439,Z1439⟩,⟨bk43.2.1.2.1.2.1,(zp false [3,9,18] [] 0 0 (by decide)),bk43.2.1.2.1.2.1,bk43.2.1.2.1.2.1⟩,⟨(R Z3100 u92 92),(zp false [20,29,63] [] 0 0 (by decide)),(R Z3100 u92 92),(R Z3100 u92 92)⟩⟩,⟨⟨(R (R u16 Z802 16) u48 48),(R (R (R (zp true [7,22,47] [] 0 0 (by decide)) u48 48) u87 87) u112 112),(R (R u16 Z802 16) u48 48),(R (R u16 Z802 16) u48 48)⟩,⟨(R (R Z1620 u87 87) u93 93),(zp true [26,31,37] [] 0 0 (by decide)),(R (R Z1620 u87 87) u93 93),(R (R Z1620 u87 87) u93 93)⟩,⟨bk113.1.1.2.2.2.2,(R (zp false [5,24,27] [] 0 0 (by decide)) u92 92),bk113.1.1.2.2.2.2,bk113.1.1.2.2.2.2⟩,⟨(R u120 Z3295 120),(zp false [29,51,54] [] 0 0 (by decide)),(R u120 Z3295 120),(R u120 Z3295 120)⟩⟩⟩,⟨⟨⟨Z164,(zb 28 4 (by decide)),Z164,Z164⟩,⟨Z1163,(R (R (zp true [13,22,26] [] 0 0 (by decide)) u78 78) u87 87),Z1163,Z1163⟩,⟨bk109.1.1.2.2.1,(zp false [6,20] [40] 1 0 (by decide)),bk109.1.1.2.2.1,bk109.1.1.2.2.1⟩,⟨Z2769,(R (zp false [9,27,30] [] 0 0 (by decide)) u92 92),Z2769,Z2769⟩⟩,⟨⟨(R Z352 u87 87),(m.conC 9 (by decide)),(R Z352 u87 87),(R Z352 u87 87)⟩,⟨(R Z1357 u92 92),(R (R (zp true [14,38,47] [] 0 0 (by decide)) u48 48) u112 112),(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨Z2102,(zp false [24,33] [40] 1 0 (by decide)),Z2102,Z2102⟩,⟨Z2983,(zp false [17,39,54] [] 0 0 (by decide)),Z2983,Z2983⟩⟩,⟨⟨bk107.1.1.1.2.1.2,(zp true [26,31] [16] 1 0 (by decide)),bk107.1.1.1.2.1.2,bk107.1.1.1.2.1.2⟩,⟨Z1525,(R (zp true [21,38,61] [] 0 0 (by decide)) u22 22),Z1525,Z1525⟩,⟨bk109.1.2.2.2.2.2,(R (zp false [3,18,27] [] 0 0 (by decide)) u92 92),bk109.1.2.2.2.2.2,bk109.1.2.2.2.2.2⟩,⟨bk109.2.2.2.2.2.1,(R (zp false [24,27,63] [] 0 0 (by decide)) u92 92),bk109.2.2.2.2.2.1,bk109.2.2.2.2.2.1⟩⟩,⟨⟨Z927,(R (R (zp true [7,47,59] [] 0 0 (by decide)) u48 48) u112 112),Z927,Z927⟩,⟨(R u88 Z1666 88),(R (R (R (zp true [28,47,62] [] 0 0 (by decide)) u48 48) u93 93) u112 112),(R u88 Z1666 88),(R u88 Z1666 88)⟩,⟨bk113.1.2.2.1.1,(zp false [5,33,63] [] 0 0 (by decide)),bk113.1.2.2.1.1,bk113.1.2.2.1.1⟩,⟨Z3351,(zp false [51,53,54] [] 0 0 (by decide)),Z3351,Z3351⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.2.1.2.2,(zb 5 1 (by decide)),bk1.1.1.2.1.2.2,bk1.1.1.2.1.2.2⟩,⟨(R Z933 u84 84),(R (zp true [11,13,25] [] 0 0 (by decide)) u78 78),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R u113 bk65.2.1.2.2.1.2 113),(zp true [31,38,59] [] 0 0 (by decide)),(R u113 bk65.2.1.2.2.1.2 113),(R u113 bk65.2.1.2.2.1.2 113)⟩,⟨bk113.1.2.2.2.1,(zp false [5,57,63] [] 0 0 (by decide)),bk113.1.2.2.2.1,bk113.1.2.2.2.1⟩⟩,⟨⟨Z176,(zb 30 1 (by decide)),Z176,Z176⟩,⟨Z1168,(R (R (zp true [13,25,28] [] 0 0 (by decide)) u78 78) u93 93),Z1168,Z1168⟩,⟨Z1943,(zp false [6,30] [46] 0 1 (by decide)),Z1943,Z1943⟩,⟨(R u120 Z2776 120),(R (zp false [9,27,63] [] 0 0 (by decide)) u92 92),(R u120 Z2776 120),(R u120 Z2776 120)⟩⟩,⟨⟨(R u16 Z358 16),(m.conC 2 (by decide)),(R u16 Z358 16),(R u16 Z358 16)⟩,⟨Z1362,(R (R (zp true [14,47,61] [] 0 0 (by decide)) u48 48) u112 112),Z1362,Z1362⟩,⟨(R u109 bk107.1.2.1.2.1.2 109),(R (zp false [27,29] [46] 0 1 (by decide)) u92 92),(R u109 bk107.1.2.1.2.1.2 109),(R u109 bk107.1.2.1.2.1.2 109)⟩,⟨Z2988,(zp false [17,51,63] [] 0 0 (by decide)),Z2988,Z2988⟩⟩,⟨⟨Z579,(R (R (zp true [31,47] [16] 0 0 (by decide)) u48 48) u112 112),Z579,Z579⟩,⟨Z1535,(R (zp true [21,59,62] [] 0 0 (by decide)) u22 22),Z1535,Z1535⟩,⟨bk109.2.1.1.2.1,(zp false [3,18,63] [] 0 0 (by decide)),bk109.2.1.1.2.1,bk109.2.1.1.2.1⟩,⟨Z3176,(zp false [24,29,57] [] 0 0 (by decide)),Z3176,Z3176⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.1,(zb 14 0 (by decide)),bk65.1.2.1.1.1,bk65.1.2.1.1.1⟩,⟨(R Z988 u87 87),(R (zp true [11,21,31] [] 0 0 (by decide)) u22 22),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1779,(R (R (zp true [37,47,62] [] 0 0 (by decide)) u48 48) u112 112),Z1779,Z1779⟩,⟨bk113.2.1.1.2.2.1,(zp false [6,24,54] [] 0 0 (by decide)),bk113.2.1.1.2.2.1,bk113.2.1.1.2.2.1⟩⟩,⟨⟨bk65.2.2.1.1.2.1,(zb 36 0 (by decide)),bk65.2.2.1.1.2.1,bk65.2.2.1.1.2.1⟩,⟨Z1283,(R (zp true [13,31,61] [] 0 0 (by decide)) u78 78),Z1283,Z1283⟩,⟨Z1987,(zp false [17,20] [46] 0 1 (by decide)),Z1987,Z1987⟩,⟨(R u120 Z2819 120),(zp false [9,57,63] [] 0 0 (by decide)),(R u120 Z2819 120),(R u120 Z2819 120)⟩⟩,⟨⟨(R Z401 u80 80),(m.conC 6 (by decide)),(R Z401 u80 80),(R Z401 u80 80)⟩,⟨(R Z1410 u92 92),(R (zp true [19,26,31] [] 0 0 (by decide)) u84 84),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨Z2206,(zp false [29,63] [40] 0 0 (by decide)),Z2206,Z2206⟩,⟨bk107.2.2.2.1.2.2,(zp false [18,29,33] [] 0 0 (by decide)),bk107.2.2.2.1.2.2,bk107.2.2.2.1.2.2⟩⟩,⟨⟨bk109.1.1.1.1.2,(R (zp true [7,11,22] [] 0 0 (by decide)) u87 87),bk109.1.1.1.1.2,bk109.1.1.1.1.2⟩,⟨Z1572,(R (zp true [22,31,61] [] 0 0 (by decide)) u87 87),Z1572,Z1572⟩,⟨bk45.2.2.1.2.1,(zp false [3,29,39] [] 0 0 (by decide)),bk45.2.2.1.2.1,bk45.2.2.1.2.1⟩,⟨Z3211,(R (zp false [27,30,51] [] 0 0 (by decide)) u92 92),Z3211,Z3211⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.1,(zb 19 2 (by decide)),bk65.1.2.1.2.1.1,bk65.1.2.1.2.1.1⟩,⟨Z1057,(R (R (zp true [11,35,47] [] 0 0 (by decide)) u48 48) u112 112),Z1057,Z1057⟩,⟨Z1853,(zp false [3,20] [46] 0 1 (by decide)),Z1853,Z1853⟩,⟨(R u120 Z2666 120),(zp false [6,53,54] [] 0 0 (by decide)),(R u120 Z2666 120),(R u120 Z2666 120)⟩⟩,⟨⟨(R Z273 u22 22),(zb 41 5 (by decide)),(R Z273 u22 22),(R Z273 u22 22)⟩,⟨Z1316,(R (R (zp true [14,21,22] [] 0 0 (by decide)) u22 22) u87 87),Z1316,Z1316⟩,⟨Z2026,(zp false [18,33] [40] 1 0 (by decide)),Z2026,Z2026⟩,⟨(R u120 (R u88 Z2885 88) 120),(zp false [17,20,53] [] 0 0 (by decide)),(R u120 (R u88 Z2885 88) 120),(R u120 (R u88 Z2885 88) 120)⟩⟩,⟨⟨Z478,(R (zp true [11,19] [16] 1 0 (by decide)) u84 84),Z478,Z478⟩,⟨Z1427,(R (zp true [19,41,59] [] 0 0 (by decide)) u84 84),Z1427,Z1427⟩,⟨bk107.1.2.2.1.2.1,(zp false [53,57] [40] 1 0 (by decide)),bk107.1.2.2.1.2.1,bk107.1.2.2.1.2.1⟩,⟨Z3074,(zp false [20,24,63] [] 0 0 (by decide)),Z3074,Z3074⟩⟩,⟨⟨Z776,(R (zp true [7,19,37] [] 0 0 (by decide)) u84 84),Z776,Z776⟩,⟨Z1588,(zp true [25,31,61] [] 0 0 (by decide)),Z1588,Z1588⟩,⟨bk49.1.1.2.2.2.2,(zp false [3,53,63] [] 0 0 (by decide)),bk49.1.1.2.2.2.2,bk49.1.1.2.2.2.2⟩,⟨Z3262,(zp false [29,33,39] [] 0 0 (by decide)),Z3262,Z3262⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.1,(zb 25 4 (by decide)),bk65.2.1.1.2.1.1,bk65.2.1.1.2.1.1⟩,⟨(R u88 Z1133 88),(R (R (zp true [13,19,31] [] 0 0 (by decide)) u78 78) u84 84),(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨Z1884,(zp false [5,24] [40] 1 0 (by decide)),Z1884,Z1884⟩,⟨Z2734,(zp false [9,20,51] [] 0 0 (by decide)),Z2734,Z2734⟩⟩,⟨⟨Z320,(zb 51 5 (by decide)),Z320,Z320⟩,⟨Z1340,(R (R (zp true [14,26,47] [] 0 0 (by decide)) u48 48) u112 112),Z1340,Z1340⟩,⟨(R Z2072 u56 56),(zp false [20,51] [40] 1 0 (by decide)),(R Z2072 u56 56),(R Z2072 u56 56)⟩,⟨Z2962,(R (zp false [17,27,63] [] 0 0 (by decide)) u92 92),Z2962,Z2962⟩⟩,⟨⟨Z512,(R (R (R (zp true [19,47] [32] 0 1 (by decide)) u48 48) u84 84) u112 112),Z512,Z512⟩,⟨Z1473,(R (R (zp true [21,26,28] [] 0 0 (by decide)) u22 22) u93 93),Z1473,Z1473⟩,⟨bk107.2.1.2.1.2.1,(zp false [3,17,18] [] 0 0 (by decide)),bk107.2.1.2.1.2.1,bk107.2.1.2.1.2.1⟩,⟨Z3105,(zp false [20,39,63] [] 0 0 (by decide)),Z3105,Z3105⟩⟩,⟨⟨(R u113 bk65.1.2.2.2.1.2 113),(zp true [7,31,35] [] 0 0 (by decide)),(R u113 bk65.1.2.2.2.1.2 113),(R u113 bk65.1.2.2.2.1.2 113)⟩,⟨Z1626,(R (R (zp true [26,41,47] [] 0 0 (by decide)) u48 48) u112 112),Z1626,Z1626⟩,⟨Z2522,(R (zp false [5,27,51] [] 0 0 (by decide)) u92 92),Z2522,Z2522⟩,⟨(R u120 Z3305 120),(zp false [29,54,63] [] 0 0 (by decide)),(R u120 Z3305 120),(R u120 Z3305 120)⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.1,(zb 5 5 (by decide)),bk65.1.1.1.2.1,bk65.1.1.1.2.1⟩,⟨Z953,(R (zp true [11,14,19] [] 0 0 (by decide)) u84 84),Z953,Z953⟩,⟨Z1748,(zp true [31,41,61] [] 0 0 (by decide)),Z1748,Z1748⟩,⟨bk113.1.2.1.2.1,(zp false [6,17,20] [] 0 0 (by decide)),bk113.1.2.1.2.1,bk113.1.2.1.2.1⟩⟩,⟨⟨(R Z188 u84 84),(zb 31 2 (by decide)),(R Z188 u84 84),(R Z188 u84 84)⟩,⟨(R u120 (R u88 Z1242 88) 120),(R (zp true [13,25,61] [] 0 0 (by decide)) u78 78),(R u120 (R u88 Z1242 88) 120),(R u120 (R u88 Z1242 88) 120)⟩,⟨Z1955,(zp false [6,54] [46] 0 1 (by decide)),Z1955,Z1955⟩,⟨Z2785,(zp false [9,29,57] [] 0 0 (by decide)),Z2785,Z2785⟩⟩,⟨⟨Z366,(m.conC 8 (by decide)),Z366,Z366⟩,⟨Z1383,(R (R (R (zp true [19,21,28] [] 0 0 (by decide)) u22 22) u84 84) u93 93),Z1383,Z1383⟩,⟨Z2176,(R (zp false [27,51] [46] 0 1 (by decide)) u92 92),Z2176,Z2176⟩,⟨Z2993,(zp false [17,57,63] [] 0 0 (by decide)),Z2993,Z2993⟩⟩,⟨⟨Z606,(R (R (zp true [35,47] [32] 0 1 (by decide)) u48 48) u112 112),Z606,Z606⟩,⟨Z1542,(R (zp true [22,26,31] [] 0 0 (by decide)) u87 87),Z1542,Z1542⟩,⟨bk109.1.2.2.1.1,(R (zp false [3,24,27] [] 0 0 (by decide)) u92 92),bk109.1.2.2.1.1,bk109.1.2.2.1.1⟩,⟨Z3185,(zp false [24,39,63] [] 0 0 (by decide)),Z3185,Z3185⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.1,(zb 17 0 (by decide)),bk1.1.2.1.2.2.1,bk1.1.2.1.2.2.1⟩,⟨Z997,(R (R (R (zp true [11,22,47] [] 0 0 (by decide)) u48 48) u87 87) u112 112),Z997,Z997⟩,⟨Z1784,(R (R (zp true [38,47,62] [] 0 0 (by decide)) u48 48) u112 112),Z1784,Z1784⟩,⟨bk113.2.1.1.1.2.1,(R (zp false [6,27,63] [] 0 0 (by decide)) u92 92),bk113.2.1.1.1.2.1,bk113.2.1.1.1.2.1⟩⟩,⟨⟨bk65.2.2.1.2.2.2,(zb 38 0 (by decide)),bk65.2.2.1.2.2.2,bk65.2.2.1.2.2.2⟩,⟨Z1304,(R (zp true [13,37,59] [] 0 0 (by decide)) u78 78),Z1304,Z1304⟩,⟨Z1992,(zp false [17,30] [46] 0 1 (by decide)),Z1992,Z1992⟩,⟨(R u120 (R u88 Z2870 88) 120),(zp false [17,18,30] [] 0 0 (by decide)),(R u120 (R u88 Z2870 88) 120),(R u120 (R u88 Z2870 88) 120)⟩⟩,⟨⟨bk1.2.2.2.2.1.1,(zb 62 4 (by decide)),bk1.2.2.2.2.1.1,bk1.2.2.2.2.1.1⟩,⟨Z1415,(R (R (zp true [19,28,62] [] 0 0 (by decide)) u84 84) u93 93),Z1415,Z1415⟩,⟨bk43.1.2.2.1.2.2,(zp false [30,51] [46] 0 1 (by decide)),bk43.1.2.2.1.2.2,bk43.1.2.2.1.2.2⟩,⟨bk107.2.2.2.2.2.2,(zp false [18,29,54] [] 0 0 (by decide)),bk107.2.2.2.2.2.2,bk107.2.2.2.2.2.2⟩⟩,⟨⟨(R u16 Z685 16),(R (R (zp true [7,13,22] [] 0 0 (by decide)) u78 78) u87 87),(R u16 Z685 16),(R u16 Z685 16)⟩,⟨Z1576,(R (R (R (zp true [22,47,61] [] 0 0 (by decide)) u48 48) u87 87) u112 112),Z1576,Z1576⟩,⟨(R u45 bk43.2.2.1.1.2.2 45),(zp false [3,29,57] [] 0 0 (by decide)),(R u45 bk43.2.2.1.1.2.2 45),(R u45 bk43.2.2.1.1.2.2 45)⟩,⟨Z3236,(R (zp false [27,39,51] [] 0 0 (by decide)) u92 92),Z3236,Z3236⟩⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.2,(zb 20 2 (by decide)),bk65.1.2.2.1.2.2,bk65.1.2.2.1.2.2⟩,⟨(R Z1067 u22 22),(R (R (zp true [11,47,59] [] 0 0 (by decide)) u48 48) u112 112),(R Z1067 u22 22),(R Z1067 u22 22)⟩,⟨Z1863,(zp false [3,30] [46] 0 1 (by decide)),Z1863,Z1863⟩,⟨bk49.2.2.1.1.2.2,(zp false [9,17,29] [] 0 0 (by decide)),bk49.2.2.1.1.2.2,bk49.2.2.1.1.2.2⟩⟩,⟨⟨Z289,(zb 44 0 (by decide)),Z289,Z289⟩,⟨Z1320,(R (zp true [14,21,61] [] 0 0 (by decide)) u22 22),Z1320,Z1320⟩,⟨Z2035,(zp false [18,53] [40] 1 0 (by decide)),Z2035,Z2035⟩,⟨bk49.2.2.2.1.1,(R (zp false [17,24,27] [] 0 0 (by decide)) u92 92),bk49.2.2.2.1.1,bk49.2.2.2.1.1⟩⟩,⟨⟨Z485,(R (R (zp true [11,47] [16] 1 0 (by decide)) u48 48) u112 112),Z485,Z485⟩,⟨Z1431,(R (zp true [19,59,61] [] 0 0 (by decide)) u84 84),Z1431,Z1431⟩,⟨bk107.2.1.1.2.1.1,(zp false [3,5,29] [] 0 0 (by decide)),bk107.2.1.1.2.1.1,bk107.2.1.1.2.1.1⟩,⟨Z3078,(R (zp false [20,27,63] [] 0 0 (by decide)) u92 92),Z3078,Z3078⟩⟩,⟨⟨(R u16 Z782 16),(R (zp true [7,19,61] [] 0 0 (by decide)) u84 84),(R u16 Z782 16),(R u16 Z782 16)⟩,⟨Z1592,(R (R (zp true [25,47,61] [] 0 0 (by decide)) u48 48) u112 112),Z1592,Z1592⟩,⟨bk113.1.1.1.2.2.2,(R (zp false [5,9,27] [] 0 0 (by decide)) u92 92),bk113.1.1.1.2.2.2,bk113.1.1.1.2.2.2⟩,⟨Z3268,(zp false [29,33,63] [] 0 0 (by decide)),Z3268,Z3268⟩⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.2,(zb 26 3 (by decide)),bk65.2.1.1.1.2.2,bk65.2.1.1.1.2.2⟩,⟨(R u88 Z1137 88),(R (R (zp true [13,19,59] [] 0 0 (by decide)) u78 78) u84 84),(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨Z1888,(zp false [5,30] [40] 1 0 (by decide)),Z1888,Z1888⟩,⟨(R (R Z2758 u22 22) u56 56),(R (zp false [9,24,27] [] 0 0 (by decide)) u92 92),(R (R Z2758 u22 22) u56 56),(R (R Z2758 u22 22) u56 56)⟩⟩,⟨⟨Z335,(zb 53 4 (by decide)),Z335,Z335⟩,⟨Z1350,(R (zp true [14,28,41] [] 0 0 (by decide)) u93 93),Z1350,Z1350⟩,⟨Z2082,(zp false [20,54] [46] 0 1 (by decide)),Z2082,Z2082⟩,⟨Z2971,(zp false [17,29,53] [] 0 0 (by decide)),Z2971,Z2971⟩⟩,⟨⟨bk43.1.1.1.2.2.2,(R (R (R (zp true [21,47] [32] 0 0 (by decide)) u22 22) u48 48) u112 112),bk43.1.1.1.2.2.2,bk43.1.1.1.2.2.2⟩,⟨Z1489,(R (R (zp true [21,28,62] [] 0 0 (by decide)) u22 22) u93 93),Z1489,Z1489⟩,⟨bk107.2.1.1.2.2.1,(zp false [3,17,29] [] 0 0 (by decide)),bk107.2.1.1.2.2.1,bk107.2.1.1.2.2.1⟩,⟨bk45.2.2.2.2.1.2,(zp false [20,54,63] [] 0 0 (by decide)),bk45.2.2.2.2.1.2,bk45.2.2.2.2.1.2⟩⟩,⟨⟨Z883,(zp true [7,31,59] [] 0 0 (by decide)),Z883,Z883⟩,⟨Z1638,(zp true [26,59,62] [] 0 0 (by decide)),Z1638,Z1638⟩,⟨bk49.1.2.1.2.1,(zp false [5,29,33] [] 0 0 (by decide)),bk49.1.2.1.2.1,bk49.1.2.1.2.1⟩,⟨Z3318,(zp false [33,53,63] [] 0 0 (by decide)),Z3318,Z3318⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.1,(zb 9 1 (by decide)),bk65.1.1.2.1.2.1,bk65.1.1.2.1.2.1⟩,⟨Z959,(R (zp true [11,19,26] [] 0 0 (by decide)) u84 84),Z959,Z959⟩,⟨Z1768,(zp true [31,59,61] [] 0 0 (by decide)),Z1768,Z1768⟩,⟨bk49.2.1.1.2.2.2,(R (zp false [6,18,27] [] 0 0 (by decide)) u92 92),bk49.2.1.1.2.2.2,bk49.2.1.1.2.2.2⟩⟩,⟨⟨(R Z192 u84 84),(zb 33 1 (by decide)),(R Z192 u84 84),(R Z192 u84 84)⟩,⟨Z1254,(R (zp true [13,26,59] [] 0 0 (by decide)) u78 78),Z1254,Z1254⟩,⟨Z1962,(zp false [9,29] [40] 1 0 (by decide)),Z1962,Z1962⟩,⟨(R Z2808 u56 56),(zp false [9,33,63] [] 0 0 (by decide)),(R Z2808 u56 56),(R Z2808 u56 56)⟩⟩,⟨⟨(R u88 Z382 88),(m.conC 1 (by decide)),(R u88 Z382 88),(R u88 Z382 88)⟩,⟨Z1398,(R (R (zp true [19,22,31] [] 0 0 (by decide)) u84 84) u87 87),Z1398,Z1398⟩,⟨Z2196,(R (zp false [27,63] [46] 0 1 (by decide)) u92 92),Z2196,Z2196⟩,⟨Z2997,(zp false [18,24,30] [] 0 0 (by decide)),Z2997,Z2997⟩⟩,⟨⟨(R Z615 u92 92),(R (R (zp true [41,47] [32] 0 1 (by decide)) u48 48) u112 112),(R Z615 u92 92),(R Z615 u92 92)⟩,⟨Z1560,(R (R (zp true [22,28,38] [] 0 0 (by decide)) u87 87) u93 93),Z1560,Z1560⟩,⟨bk109.2.1.2.1.1,(R (zp false [3,27,29] [] 0 0 (by decide)) u92 92),bk109.2.1.2.1.1,bk109.2.1.2.1.1⟩,⟨Z3202,(R (zp false [27,29,30] [] 0 0 (by decide)) u92 92),Z3202,Z3202⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.2,(zb 17 4 (by decide)),bk1.1.2.1.2.2.2,bk1.1.2.1.2.2.2⟩,⟨Z1004,(zp true [11,26,31] [] 0 0 (by decide)),Z1004,Z1004⟩,⟨bk107.1.1.2.2.1.1,(R (R (zp true [47,59,61] [] 0 0 (by decide)) u48 48) u112 112),bk107.1.1.2.2.1.1,bk107.1.1.2.2.1.1⟩,⟨Z2648,(zp false [6,29,51] [] 0 0 (by decide)),Z2648,Z2648⟩⟩,⟨⟨Z244,(zb 38 4 (by decide)),Z244,Z244⟩,⟨Z1308,(R (zp true [13,41,61] [] 0 0 (by decide)) u78 78),Z1308,Z1308⟩,⟨Z1996,(zp false [17,63] [46] 0 1 (by decide)),Z1996,Z1996⟩,⟨(R u120 (R u88 Z2875 88) 120),(zp false [17,18,54] [] 0 0 (by decide)),(R u120 (R u88 Z2875 88) 120),(R u120 (R u88 Z2875 88) 120)⟩⟩,⟨⟨bk65.2.2.2.1.2.1,(zb 63 4 (by decide)),bk65.2.2.2.1.2.1,bk65.2.2.2.1.2.1⟩,⟨Z1419,(R (R (R (zp true [19,31,47] [] 0 0 (by decide)) u48 48) u84 84) u112 112),Z1419,Z1419⟩,⟨bk43.1.2.1.2.2.1,(zp false [30,63] [46] 0 1 (by decide)),bk43.1.2.1.2.2.1,bk43.1.2.1.2.2.1⟩,⟨Z3052,(zp false [18,39,51] [] 0 0 (by decide)),Z3052,Z3052⟩⟩,⟨⟨(R u16 Z732 16),(R (zp true [7,13,38] [] 0 0 (by decide)) u78 78),(R u16 Z732 16),(R u16 Z732 16)⟩,⟨Z1580,(R (R (zp true [25,26,47] [] 0 0 (by decide)) u48 48) u112 112),Z1580,Z1580⟩,⟨(R u109 bk107.2.2.1.2.1.1 109),(zp false [3,33,39] [] 0 0 (by decide)),(R u109 bk107.2.2.1.2.1.1 109),(R u109 bk107.2.2.1.2.1.1 109)⟩,⟨Z3241,(R (zp false [27,51,63] [] 0 0 (by decide)) u92 92),Z3241,Z3241⟩⟩⟩,⟨⟨⟨Z88,(zb 22 2 (by decide)),Z88,Z88⟩,⟨(R Z1091 u87 87),(R (zp true [13,14,25] [] 0 0 (by decide)) u78 78),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z1873,(zp false [3,53] [40] 1 0 (by decide)),Z1873,Z1873⟩,⟨bk113.2.2.1.1.2.2,(zp false [9,17,63] [] 0 0 (by decide)),bk113.2.2.1.1.2.2,bk113.2.2.1.1.2.2⟩⟩,⟨⟨Z296,(m.conC 4 (by decide)),Z296,Z296⟩,⟨Z1324,(R (zp true [14,22,31] [] 0 0 (by decide)) u87 87),Z1324,Z1324⟩,⟨Z2046,(zp false [20,24] [40] 1 0 (by decide)),Z2046,Z2046⟩,⟨bk113.2.2.2.2.2.1,(zp false [17,24,57] [] 0 0 (by decide)),bk113.2.2.2.2.2.1,bk113.2.2.2.2.2.1⟩⟩,⟨⟨Z500,(R (R (R (zp true [13,47] [16] 0 0 (by decide)) u48 48) u78 78) u112 112),Z500,Z500⟩,⟨Z1435,(R (R (zp true [21,22,37] [] 0 0 (by decide)) u22 22) u87 87),Z1435,Z1435⟩,⟨bk107.2.1.1.2.1.2,(zp false [3,6,39] [] 0 0 (by decide)),bk107.2.1.1.2.1.2,bk107.2.1.1.2.1.2⟩,⟨Z3090,(zp false [20,29,51] [] 0 0 (by decide)),Z3090,Z3090⟩⟩,⟨⟨(R u16 Z789 16),(R (R (zp true [7,22,28] [] 0 0 (by decide)) u87 87) u93 93),(R u16 Z789 16),(R u16 Z789 16)⟩,⟨Z1608,(R (R (R (zp true [26,28,47] [] 0 0 (by decide)) u48 48) u93 93) u112 112),Z1608,Z1608⟩,⟨bk113.1.1.2.1.2.1,(zp false [5,18,29] [] 0 0 (by decide)),bk113.1.1.2.1.2.1,bk113.1.1.2.1.2.1⟩,⟨Z3291,(zp false [29,39,57] [] 0 0 (by decide)),Z3291,Z3291⟩⟩⟩,⟨⟨⟨Z160,(zb 28 0 (by decide)),Z160,Z160⟩,⟨Z1160,(R (R (zp true [13,21,37] [] 0 0 (by decide)) u22 22) u78 78),Z1160,Z1160⟩,⟨bk45.1.2.1.1.1,(zp false [5,57] [40] 1 0 (by decide)),bk45.1.2.1.1.1,bk45.1.2.1.1.1⟩,⟨(R u120 Z2763 120),(zp false [9,24,57] [] 0 0 (by decide)),(R u120 Z2763 120),(R u120 Z2763 120)⟩⟩,⟨⟨(R Z349 u87 87),(zb 54 2 (by decide)),(R Z349 u87 87),(R Z349 u87 87)⟩,⟨(R Z1354 u92 92),(R (R (zp true [14,31,47] [] 0 0 (by decide)) u48 48) u112 112),(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨(R u120 Z2091 120),(zp false [24,29] [40] 1 0 (by decide)),(R u120 Z2091 120),(R u120 Z2091 120)⟩,⟨Z2976,(zp false [17,30,63] [] 0 0 (by decide)),Z2976,Z2976⟩⟩,⟨⟨bk107.1.1.1.1.2.2,(R (zp true [25,28] [16] 1 0 (by decide)) u93 93),bk107.1.1.1.1.2.2,bk107.1.1.1.1.2.2⟩,⟨Z1520,(R (R (R (zp true [21,37,47] [] 0 0 (by decide)) u22 22) u48 48) u112 112),Z1520,Z1520⟩,⟨bk45.1.2.1.2.2.1,(zp false [3,17,54] [] 0 0 (by decide)),bk45.1.2.1.2.2.1,bk45.1.2.1.2.2.1⟩,⟨bk109.2.2.2.1.2.1,(R (zp false [24,27,51] [] 0 0 (by decide)) u92 92),bk109.2.2.2.1.2.1,bk109.2.2.2.1.2.1⟩⟩,⟨⟨Z907,(R (R (zp true [7,37,47] [] 0 0 (by decide)) u48 48) u112 112),Z907,Z907⟩,⟨(R u88 Z1653 88),(R (R (R (zp true [28,35,47] [] 0 0 (by decide)) u48 48) u93 93) u112 112),(R u88 Z1653 88),(R u88 Z1653 88)⟩,⟨bk49.1.2.2.2.2.2,(zp false [5,29,54] [] 0 0 (by decide)),bk49.1.2.2.2.2.2,bk49.1.2.2.2.2.2⟩,⟨Z3325,(zp false [39,53,63] [] 0 0 (by decide)),Z3325,Z3325⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.2.1,(zb 11 4 (by decide)),bk65.1.1.2.2.2.1,bk65.1.1.2.2.2.1⟩,⟨(R (R Z983 u84 84) u87 87),(R (R (R (zp true [11,19,47] [] 0 0 (by decide)) u48 48) u84 84) u112 112),(R (R Z983 u84 84) u87 87),(R (R Z983 u84 84) u87 87)⟩,⟨Z1772,(R (R (zp true [35,47,62] [] 0 0 (by decide)) u48 48) u112 112),Z1772,Z1772⟩,⟨bk113.2.1.2.1.2.2,(zp false [6,18,63] [] 0 0 (by decide)),bk113.2.1.2.1.2.2,bk113.2.1.2.1.2.2⟩⟩,⟨⟨bk1.2.2.1.1.2.2,(zb 35 0 (by decide)),bk1.2.2.1.1.2.2,bk1.2.2.1.1.2.2⟩,⟨Z1267,(R (R (zp true [13,28,61] [] 0 0 (by decide)) u78 78) u93 93),Z1267,Z1267⟩,⟨Z1980,(zp false [9,57] [40] 1 0 (by decide)),Z1980,Z1980⟩,⟨(R Z2812 u56 56),(zp false [9,39,63] [] 0 0 (by decide)),(R Z2812 u56 56),(R Z2812 u56 56)⟩⟩,⟨⟨(R u88 Z391 88),(zb 61 2 (by decide)),(R u88 Z391 88),(R u88 Z391 88)⟩,⟨Z1404,(R (zp true [19,25,31] [] 0 0 (by decide)) u84 84),Z1404,Z1404⟩,⟨Z2202,(zp false [29,53] [46] 0 1 (by decide)),Z2202,Z2202⟩,⟨bk43.2.2.2.1.2.1,(R (zp false [18,27,51] [] 0 0 (by decide)) u92 92),bk43.2.2.2.1.2.1,bk43.2.2.2.1.2.1⟩⟩,⟨⟨bk45.1.1.1.1.1,(R (R (zp true [47,61] [32] 0 1 (by decide)) u48 48) u112 112),bk45.1.1.1.1.1,bk45.1.1.1.1.1⟩,⟨(R (R Z1568 u78 78) u93 93),(R (zp true [22,31,35] [] 0 0 (by decide)) u87 87),(R (R Z1568 u78 78) u93 93),(R (R Z1568 u78 78) u93 93)⟩,⟨bk45.2.1.2.2.2.1,(R (zp false [3,27,57] [] 0 0 (by decide)) u92 92),bk45.2.1.2.2.2.1,bk45.2.1.2.2.2.1⟩,⟨Z3207,(R (zp false [27,29,53] [] 0 0 (by decide)) u92 92),Z3207,Z3207⟩⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.1,(zb 18 2 (by decide)),bk1.1.2.1.1.2.1,bk1.1.2.1.1.2.1⟩,⟨Z1013,(R (zp true [11,28,59] [] 0 0 (by decide)) u93 93),Z1013,Z1013⟩,⟨Z1833,(zp false [3,5] [46] 0 1 (by decide)),Z1833,Z1833⟩,⟨(R Z2654 u56 56),(zp false [6,30,57] [] 0 0 (by decide)),(R Z2654 u56 56),(R Z2654 u56 56)⟩⟩,⟨⟨Z269,(zb 41 1 (by decide)),Z269,Z269⟩,⟨Z1312,(R (R (zp true [14,19,28] [] 0 0 (by decide)) u84 84) u93 93),Z1312,Z1312⟩,⟨Z2018,(R (zp false [18,27] [46] 0 1 (by decide)) u92 92),Z2018,Z2018⟩,⟨(R u120 (R u88 Z2881 88) 120),(zp false [17,20,29] [] 0 0 (by decide)),(R u120 (R u88 Z2881 88) 120),(R u120 (R u88 Z2881 88) 120)⟩⟩,⟨⟨Z471,(R (R (zp true [7,47] [16] 0 0 (by decide)) u48 48) u112 112),Z471,Z471⟩,⟨Z1423,(R (R (R (zp true [19,35,47] [] 0 0 (by decide)) u48 48) u84 84) u112 112),Z1423,Z1423⟩,⟨bk107.1.2.2.2.2.2,(zp false [33,63] [40] 1 0 (by decide)),bk107.1.2.2.2.2.2,bk107.1.2.2.2.2.2⟩,⟨Z3067,(zp false [18,53,63] [] 0 0 (by decide)),Z3067,Z3067⟩⟩,⟨⟨(R Z772 u80 80),(zp true [7,14,31] [] 0 0 (by decide)),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1584,(R (zp true [25,28,61] [] 0 0 (by decide)) u93 93),Z1584,Z1584⟩,⟨bk49.1.1.1.2.2.1,(zp false [3,39,57] [] 0 0 (by decide)),bk49.1.1.1.2.2.1,bk49.1.1.1.2.2.1⟩,⟨Z3255,(R (zp false [27,57,63] [] 0 0 (by decide)) u92 92),Z3255,Z3255⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.2,(zb 24 2 (by decide)),bk65.2.1.2.1.2.2,bk65.2.1.2.1.2.2⟩,⟨(R u88 Z1123 88),(R (R (R (zp true [13,14,47] [] 0 0 (by decide)) u48 48) u78 78) u112 112),(R u88 Z1123 88),(R u88 Z1123 88)⟩,⟨Z1878,(zp false [5,6] [46] 0 1 (by decide)),Z1878,Z1878⟩,⟨bk113.2.2.1.2.2.1,(zp false [9,18,54] [] 0 0 (by decide)),bk113.2.2.1.2.2.1,bk113.2.2.1.2.2.1⟩⟩,⟨⟨Z300,(zb 51 0 (by decide)),Z300,Z300⟩,⟨Z1328,(R (zp true [14,25,28] [] 0 0 (by decide)) u93 93),Z1328,Z1328⟩,⟨Z2050,(zp false [20,30] [40] 1 0 (by decide)),Z2050,Z2050⟩,⟨Z2946,(R (zp false [17,27,39] [] 0 0 (by decide)) u92 92),Z2946,Z2946⟩⟩,⟨⟨(R Z508 u78 78),(zp true [14,26] [16] 1 0 (by decide)),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1467,(R (R (zp true [21,22,62] [] 0 0 (by decide)) u22 22) u87 87),Z1467,Z1467⟩,⟨bk43.2.1.2.2.1.1,(zp false [3,9,20] [] 0 0 (by decide)),bk43.2.1.2.2.1.1,bk43.2.1.2.2.1.1⟩,⟨(R Z3101 u92 92),(zp false [20,30,63] [] 0 0 (by decide)),(R Z3101 u92 92),(R Z3101 u92 92)⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.1.2 49),(R (R (zp true [7,25,47] [] 0 0 (by decide)) u48 48) u112 112),(R u49 bk1.1.2.2.2.1.2 49),(R u49 bk1.1.2.2.2.1.2 49)⟩,⟨(R (R Z1622 u87 87) u93 93),(R (R (zp true [26,31,47] [] 0 0 (by decide)) u48 48) u112 112),(R (R Z1622 u87 87) u93 93),(R (R Z1622 u87 87) u93 93)⟩,⟨bk113.1.1.2.2.2.1,(zp false [5,24,63] [] 0 0 (by decide)),bk113.1.1.2.2.2.1,bk113.1.1.2.2.2.1⟩,⟨Z3297,(zp false [29,51,63] [] 0 0 (by decide)),Z3297,Z3297⟩⟩⟩,⟨⟨⟨Z165,(zb 28 5 (by decide)),Z165,Z165⟩,⟨Z1164,(R (R (R (zp true [13,22,28] [] 0 0 (by decide)) u78 78) u87 87) u93 93),Z1164,Z1164⟩,⟨bk109.1.1.2.1.2,(zp false [6,20] [46] 0 1 (by decide)),bk109.1.1.2.1.2,bk109.1.1.2.1.2⟩,⟨(R u120 Z2771 120),(R (zp false [9,27,33] [] 0 0 (by decide)) u92 92),(R u120 Z2771 120),(R u120 Z2771 120)⟩⟩,⟨⟨Z353,(zb 57 0 (by decide)),Z353,Z353⟩,⟨Z1358,(R (R (zp true [14,41,47] [] 0 0 (by decide)) u48 48) u112 112),Z1358,Z1358⟩,⟨(R u45 bk43.1.2.1.1.2.1 45),(zp false [24,53] [40] 1 0 (by decide)),(R u45 bk43.1.2.1.1.2.1 45),(R u45 bk43.1.2.1.1.2.1 45)⟩,⟨Z2984,(zp false [17,39,57] [] 0 0 (by decide)),Z2984,Z2984⟩⟩,⟨⟨bk107.1.1.1.2.2.1,(R (R (zp true [26,47] [16] 1 0 (by decide)) u48 48) u112 112),bk107.1.1.1.2.2.1,bk107.1.1.1.2.2.1⟩,⟨Z1526,(R (R (R (zp true [21,41,47] [] 0 0 (by decide)) u22 22) u48 48) u112 112),Z1526,Z1526⟩,⟨bk109.1.2.2.2.2.1,(zp false [3,18,29] [] 0 0 (by decide)),bk109.1.2.2.2.2.1,bk109.1.2.2.2.2.1⟩,⟨Z3158,(zp false [24,29,30] [] 0 0 (by decide)),Z3158,Z3158⟩⟩,⟨⟨Z929,(R (R (zp true [7,47,61] [] 0 0 (by decide)) u48 48) u112 112),Z929,Z929⟩,⟨(R (R Z1674 u80 80) u92 92),(R (R (zp true [31,35,47] [] 0 0 (by decide)) u48 48) u112 112),(R (R Z1674 u80 80) u92 92),(R (R Z1674 u80 80) u92 92)⟩,⟨bk113.1.2.2.1.2.1,(zp false [5,39,63] [] 0 0 (by decide)),bk113.1.2.2.1.2.1,bk113.1.2.2.1.2.1⟩,⟨Z3352,(zp false [53,54,63] [] 0 0 (by decide)),Z3352,Z3352⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (splice4 (n:=217) (p:=part0) (a:=tab0) (depth:=6) (init4 good) check0) part1 check1)
