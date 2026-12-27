import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1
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
private def s31683 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3449251) (lf 90117) (lf 90117)) (node (lf 11611234443) (lf 86867861372958) (lf 11611234443) (lf 11611234443)) (node (lf 59928820162573) (lf 1080977167783411788) (lf 59928820162573) (lf 59928820162573)) (node (lf 141303419363561) (lf 1062940782262845478) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 110511187370119) (lf 12482576419) (lf 110511187370119) (lf 110511187370119)) (node (lf 131954281685164) (lf 11543511080) (lf 131954281685164) (lf 131954281685164)) (node (lf 1630359) (lf 936836692550746120) (lf 1630359) (lf 1630359)) (node (lf 141303956283625) (lf 140753058922600) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 46730922074117) (lf 107215269625920) (lf 46730922074117) (lf 46730922074117)) (node (lf 21206925373) (lf 1080969475228827712) (lf 21206925373) (lf 21206925373)) (node (lf 7852564549) (lf 6051198665889813790732) (lf 7852564549) (lf 7852564549)) (node (lf 3375377) (lf 1153018273038991402) (lf 3375377) (lf 3375377))) (node (node (lf 10551960982613777399822) (lf 83569326489624) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 614467) (lf 136351925076052) (lf 614467) (lf 614467)) (node (lf 130857723322538) (lf 8707745986390446866446) (lf 130857723322538) (lf 130857723322538)) (node (lf 3227973) (lf 8781532987974186729532) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1335435) (lf 13087014947) (lf 1335435) (lf 1335435)) (node (lf 130304007577765) (lf 864793393640243230) (lf 130304007577765) (lf 130304007577765)) (node (lf 114363102445710) (lf 139646433460300) (lf 114363102445710) (lf 114363102445710)) (node (lf 8892402629997261095088) (lf 828759099197292592) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 9597722763) (lf 12483657763) (lf 9597722763) (lf 9597722763)) (node (lf 16443138197) (lf 105558217064488) (lf 16443138197) (lf 16443138197)) (node (lf 16711884953) (lf 7010510420318724866056) (lf 16711884953) (lf 16711884953)) (node (lf 8523849851) (lf 6789194542823244169252) (lf 8523849851) (lf 8523849851))) (node (node (lf 2080563207) (lf 131954482479180) (lf 2080563207) (lf 2080563207)) (node (lf 8523358271) (lf 113261241172046) (lf 8523358271) (lf 8523358271)) (node (lf 7986815079) (lf 7674593209172499939340) (lf 7986815079) (lf 7986815079)) (node (lf 3244315) (lf 7674674293757002055728) (lf 3244315) (lf 3244315))) (node (node (lf 319523) (lf 900822190256619544) (lf 319523) (lf 319523)) (node (lf 1630279) (lf 900825485033406528) (lf 1630279) (lf 1630279)) (node (lf 130307833233580) (lf 1098966279941685268) (lf 130307833233580) (lf 130307833233580)) (node (lf 3359063) (lf 1153035866567475262) (lf 3359063) (lf 3359063)))) (node (node (node (lf 10000343173) (lf 107212584943640) (lf 10000343173) (lf 10000343173)) (node (lf 12819243175) (lf 864777998195752990) (lf 12819243175) (lf 12819243175)) (node (lf 62127843418185) (lf 136347764326496) (lf 62127843418185) (lf 62127843418185)) (node (lf 66528306045013) (lf 1044936279357980728) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 113810124955787) (lf 139651064365182) (lf 113810124955787) (lf 113810124955787)) (node (lf 3825623079) (lf 139646433067048) (lf 3825623079) (lf 3825623079)) (node (lf 843877) (lf 6936804508817045258248) (lf 843877) (lf 843877)) (node (lf 141304358953151) (lf 8560226089090658467876) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 10330573028832560971784) (lf 131948912312355) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 35738356260913) (lf 1144050656337707128) (lf 35738356260913) (lf 35738356260913)) (node (lf 66528037642313) (lf 1153049057351761932) (lf 66528037642313) (lf 66528037642313)) (node (lf 3326247) (lf 1153035865627951152) (lf 3326247) (lf 3326247))) (node (node (lf 1026915284114751620) (lf 9371810764144247308312) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 57729796874249) (lf 1116998268757901376) (lf 57729796874249) (lf 57729796874249)) (node (lf 132507192090831) (lf 8707709960891962720276) (lf 132507192090831) (lf 132507192090831)) (node (lf 3228003) (lf 9003074071839315427408) (lf 3228003) (lf 3228003)))) (node (node (node (lf 9597689991) (lf 864777994370547742) (lf 9597689991) (lf 9597689991)) (node (lf 855780697633505422) (lf 1144001175227105310) (lf 855780697633505422) (lf 855780697633505422)) (node (lf 64327135043605) (lf 6493893499862860808200) (lf 64327135043605) (lf 64327135043605)) (node (lf 17114800375) (lf 1098982773421408318) (lf 17114800375) (lf 17114800375))) (node (node (lf 5436219401) (lf 131954483085424) (lf 5436219401) (lf 5436219401)) (node (lf 66524816023577) (lf 1144050653250650152) (lf 66524816023577) (lf 66524816023577)) (node (lf 1892515) (lf 1153029265873731592) (lf 1892515) (lf 1892515)) (node (lf 141303889133760) (lf 8560118003799113007142) (lf 141303889133760) (lf 141303889133760))) (node (node (lf 7969822186296669536392) (lf 711652306692849688) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 141300197728441) (lf 109963646042184) (lf 141300197728441) (lf 141300197728441)) (node (lf 136905372803273) (lf 936836692953399310) (lf 136905372803273) (lf 136905372803273)) (node (lf 3424567) (lf 8560226100085774745656) (lf 3424567) (lf 3424567))) (node (node (lf 26940786647049) (lf 83571205898264) (lf 26940786647049) (lf 26940786647049)) (node (lf 119311039013001) (lf 927851480844189768) (lf 119311039013001) (lf 119311039013001)) (node (lf 62129856946225) (lf 882795697656070180) (lf 62129856946225) (lf 62129856946225)) (lf 3285391)))) (node (node (node (node (lf 155659) (lf 3219847) (lf 155659) (lf 155659)) (node (lf 15772115115) (lf 1144001175226744862) (lf 15772115115) (lf 15772115115)) (node (lf 12249124497688531386380) (lf 131948912214092) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 132507191877809) (lf 792727003643379754) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 109960357789828) (lf 109964249595944) (lf 109960357789828) (lf 109960357789828)) (node (lf 16308986035) (lf 139649520484392) (lf 16308986035) (lf 16308986035)) (node (lf 6510288981) (lf 1098966279136378888) (lf 6510288981) (lf 6510288981)) (node (lf 136905641238713) (lf 140753461575790) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 1243039678052057092) (lf 109964249628744) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 12953559227) (lf 109962706124872) (lf 12953559227) (lf 12953559227)) (node (lf 16443580645) (lf 792721504743063564) (lf 16443580645) (lf 16443580645)) (node (lf 3522833) (lf 1153024870108856362) (lf 3522833) (lf 3522833))) (node (node (lf 105014166282383) (lf 102266125352984) (lf 105014166282383) (lf 105014166282383)) (node (lf 46734412161093) (lf 136351925076064) (lf 46734412161093) (lf 46734412161093)) (node (lf 68727060930637) (lf 8781587005880947834894) (lf 68727060930637) (lf 68727060930637)) (node (lf 3211591) (lf 8781587031169715273788) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1089541) (lf 94568200822808) (lf 1089541) (lf 1089541)) (node (lf 103915460010125) (lf 102265185370142) (lf 103915460010125) (lf 103915460010125)) (node (lf 1712209) (lf 113258019946574) (lf 1712209) (lf 1712209)) (node (lf 7852679219) (lf 936845490254381104) (lf 7852679219) (lf 7852679219))) (node (node (lf 1155085) (lf 105564659540032) (lf 1155085) (lf 1155085)) (node (lf 12416491669) (lf 1080969471201902632) (lf 12416491669) (lf 12416491669)) (node (lf 1007691) (lf 1153012773199069192) (lf 1007691) (lf 1007691)) (node (lf 68727329366077) (lf 7674674287159932289060) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 10268893319) (lf 139651063988300) (lf 10268893319) (lf 10268893319)) (node (lf 106115691405471) (lf 131952938975316) (lf 106115691405471) (lf 106115691405471)) (node (lf 7449927719) (lf 1153018271025725452) (lf 7449927719) (lf 7449927719)) (node (lf 3490079) (lf 7674692308155511570480) (lf 3490079) (lf 3490079))) (node (node (lf 1368227) (lf 102264782716952) (lf 1368227) (lf 1368227)) (node (lf 5302181895) (lf 105558754033728) (lf 5302181895) (lf 5302181895)) (node (lf 62129856929871) (lf 8707601874500905631764) (lf 62129856929871) (lf 62129856929871)) (node (lf 3391835) (lf 9002947964452679057476) (lf 3391835) (lf 3391835)))) (node (node (node (lf 11074117765) (lf 1080953530968047640) (lf 11074117765) (lf 11074117765)) (node (lf 16040583345) (lf 9150485867354883948574) (lf 16040583345) (lf 16040583345)) (node (lf 7583965261) (lf 1144050653250683000) (lf 7583965261) (lf 7583965261)) (node (lf 13724936103172250566740) (lf 140749837697080) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 13892706439) (lf 12482871331) (lf 13892706439) (lf 13892706439)) (node (lf 11437512781245633052694) (lf 6443139112) (lf 11437512781245633052694) (lf 11437512781245633052694)) (node (lf 876647) (lf 8560117987306438590472) (lf 876647) (lf 876647)) (node (lf 140754603065534) (lf 8707908128071660404772) (lf 140754603065534) (lf 140754603065534))) (node (node (lf 101715631349911) (lf 136350381572192) (lf 101715631349911) (lf 101715631349911)) (node (lf 1441187619047702584) (lf 927847088837476416) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 108807751488355205487820872) (lf 720657313769357326) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3260715) (lf 8781713125362212110384) (lf 3260715) (lf 3260715))) (node (node (lf 126455045701766) (lf 900803496679899160) (lf 126455045701766) (lf 126455045701766)) (node (lf 99135754527527676485861384) (lf 105561438552128) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 140203907735759) (lf 8781532965983954173972) (lf 140203907735759) (lf 140203907735759)) (node (lf 3228009) (lf 8781713156148537688168) (lf 3228009) (lf 3228009)))) (node (node (node (lf 10134610055) (lf 927848736225869854) (lf 10134610055) (lf 10134610055)) (node (lf 1071961176731336846) (lf 1144001175227203614) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 729159) (lf 720657313366704136) (lf 729159) (lf 729159)) (node (lf 1144050661371822310) (lf 1062957274937262148) (lf 1144050661371822310) (lf 1144050661371822310))) (node (node (lf 1225023082331226120) (lf 139650460311678) (lf 1225023082331226120) (lf 1225023082331226120)) (node (lf 16711622809) (lf 113262181318734) (lf 16711622809) (lf 16711622809)) (node (lf 1990851) (lf 9002947931467330224136) (lf 1990851) (lf 1990851)) (node (lf 3227907) (lf 8560145025396877279270) (lf 3227907) (lf 3227907))) (node (node (lf 2080595979) (lf 711652309645639704) (lf 2080595979) (lf 2080595979)) (node (lf 141300197695665) (lf 12483035212) (lf 141300197695665) (lf 141300197695665)) (node (lf 1117020816129425608) (lf 140748226936846) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3244349) (lf 8707908139066776682552) (lf 3244349) (lf 3244349))) (node (node (lf 57727112224777) (lf 83571205996568) (lf 57727112224777) (lf 57727112224777)) (node (lf 7969930299079227113608) (lf 1080973869248577608) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 62129722695761) (lf 1071946882005975076) (lf 62129722695761) (lf 62129722695761)) (lf 3482023)))) (node (node (node (node (lf 1204357) (lf 3506557) (lf 1204357) (lf 1204357)) (node (lf 130304007577771) (lf 94568603811870) (lf 130304007577771) (lf 130304007577771)) (node (lf 100949364644900102929465414) (lf 131948912312396) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 141303419347153) (lf 855777398426681386) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 1138699) (lf 10939531304) (lf 1138699) (lf 1138699)) (node (lf 12416606373) (lf 113262180548648) (lf 12416606373) (lf 12416606373)) (node (lf 6510288969) (lf 6789140484234552836104) (lf 6510288969) (lf 6510288969)) (node (lf 141303956054201) (lf 6789149506826970382372) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 1220755) (lf 1117002671837872200) (lf 1220755) (lf 1220755)) (node (lf 1548475) (lf 1144024268058640456) (lf 1548475) (lf 1548475)) (node (lf 15906676933) (lf 936836692819181580) (lf 15906676933) (lf 15906676933)) (node (lf 3277077) (lf 8781587021274110623786) (lf 3277077) (lf 3277077))) (node (node (lf 855771900802154638) (lf 927836091439497240) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 97926681115941660810297348) (lf 131953878597744) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 13429788191944845590604) (lf 747685509006147604) (lf 13429788191944845590604) (lf 13429788191944845590604)) (node (lf 3539273) (lf 1153049060572987452) (lf 3539273) (lf 3539273)))) (node (node (node (lf 4630585349) (lf 102265521373208) (lf 4630585349) (lf 4630585349)) (node (lf 8707709976289488486564) (lf 1144016570537721886) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 5436465229) (lf 8322285652) (lf 5436465229) (lf 5436465229)) (node (lf 16577880243) (lf 1098975076840013872) (lf 16577880243) (lf 16577880243))) (node (node (lf 11610988683) (lf 11544059988) (lf 11610988683) (lf 11610988683)) (node (lf 16443220133) (lf 109956263641128) (lf 16443220133) (lf 16443220133)) (node (lf 794719) (lf 6789194527430081380360) (lf 794719) (lf 794719)) (node (lf 1711436585663037500) (lf 8707709969688055742500) (lf 1711436585663037500) (lf 1711436585663037500))) (node (node (lf 1253401) (lf 1117005970372755534) (lf 1253401) (lf 1253401)) (node (lf 140200686117023) (lf 131952938975328) (lf 140200686117023) (lf 140200686117023)) (node (lf 15638257863) (lf 1153024868095590412) (lf 15638257863) (lf 15638257863)) (node (lf 3227941) (lf 8707718983484380266544) (lf 3227941) (lf 3227941))) (node (node (lf 1315073083908046852) (lf 1144016570135068696) (lf 1315073083908046852) (lf 1315073083908046852)) (node (lf 13490512007) (lf 105561438388288) (lf 13490512007) (lf 13490512007)) (node (lf 69826438324303) (lf 1153012774004375572) (lf 69826438324303) (lf 69826438324303)) (node (lf 3408225) (lf 9003074065242245660740) (lf 3408225) (lf 3408225)))) (node (node (node (lf 13221798021) (lf 107212585271320) (lf 13221798021) (lf 13221798021)) (node (lf 16040419495) (lf 86867861667870) (lf 16040419495) (lf 16040419495)) (node (lf 7584096337) (lf 140750105600060) (lf 7584096337) (lf 7584096337)) (node (lf 2023543) (lf 1062952876890751036) (lf 2023543) (lf 2023543))) (node (node (lf 3288457229) (lf 12482936867) (lf 3288457229) (lf 3288457229)) (node (lf 4362543145) (lf 131948912312360) (lf 4362543145) (lf 4362543145)) (node (lf 1892581) (lf 1153022668803866632) (lf 1892581) (lf 1892581)) (node (lf 141304358969537) (lf 9003083054849314373668) (lf 141304358969537) (lf 141304358969537))) (node (node (lf 101715094446217) (lf 139651063988320) (lf 101715094446217) (lf 101715094446217)) (node (lf 106115691421881) (lf 1116998273187381312) (lf 106115691421881) (lf 106115691421881)) (node (lf 108807751488355205487591464) (lf 738678309348737038) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (node (lf 3211569) (lf 8707709977384637136946) (lf 3211569) (lf 3211569))) (node (node (lf 57727112241189) (lf 83569326784536) (lf 57727112241189) (lf 57727112241189)) (node (lf 114912455614601) (lf 9372026958916594040896) (lf 114912455614601) (lf 114912455614601)) (node (lf 17114718443) (lf 8781713109969049321492) (lf 17114718443) (lf 17114718443)) (lf 3195245))) (node (node (node (lf 13356032135) (lf 1080971123556745246) (lf 13356032135) (lf 13356032135)) (node (lf 62126769446953) (lf 9372062969021915398174) (lf 62126769446953) (lf 62126769446953)) (node (lf 974919) (lf 738678308946083848) (lf 974919) (lf 974919)) (node (lf 13872496543863466164280) (lf 1044949473497514064) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 3422724115) (lf 107215269232704) (lf 3422724115) (lf 3422724115)) (node (lf 103916399648939) (lf 136351925502072) (lf 103916399648939) (lf 103916399648939)) (node (lf 1876069) (lf 1153049057083326472) (lf 1876069) (lf 1876069)) (node (lf 3293443) (lf 8781587019075087368230) (lf 3293443) (lf 3293443))) (node (node (lf 1319053) (lf 711652312329994264) (lf 1319053) (lf 1319053)) (node (lf 9445602264933595545776) (lf 113262180597838) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 7449976939) (lf 7231916388498450808846) (lf 7449976939) (lf 7449976939)) (node (lf 3408193) (lf 1153051259327840312) (lf 3408193) (lf 3408193))) (node (node (lf 57728185999369) (lf 1116976278794076184) (lf 57728185999369) (lf 57728185999369)) (node (lf 8560262142083443753096) (lf 1080973869248675912) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 13577312605488510992464) (lf 792724804620124198) (lf 13577312605488510992464) (lf 13577312605488510992464)) (lf 3178869)))) (node (node (node (node (lf 1204359) (lf 3441023) (lf 1204359) (lf 1204359)) (node (lf 103915460059277) (lf 1080958479173025822) (lf 103915460059277) (lf 103915460059277)) (node (lf 100949364644899552838074382) (lf 131949717749836) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 141303419314353) (lf 1062942981286101034) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 5033271307) (lf 136352529055784) (lf 5033271307) (lf 5033271307)) (node (lf 12685041813) (lf 136351925076008) (lf 12685041813) (lf 12685041813)) (node (lf 5973286937) (lf 8781388844198808289288) (lf 5973286937) (lf 5973286937)) (node (lf 9445854497302812229816) (lf 8781397866791225835556) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 1237015) (lf 10939433036) (lf 1237015) (lf 1237015)) (node (lf 12953559213) (lf 131952938975308) (lf 12953559213) (lf 12953559213)) (node (lf 15369543845) (lf 140748226920460) (lf 15369543845) (lf 15369543845)) (node (lf 3424537) (lf 1153051258388316202) (lf 3424537) (lf 3424537))) (node (node (lf 106113677910169) (lf 1116987275789402136) (lf 106113677910169) (lf 106113677910169)) (node (lf 109964384813188) (lf 139650460008572) (lf 109964384813188) (lf 109964384813188)) (node (lf 131957302051044) (lf 882793497827508244) (lf 131957302051044) (lf 131957302051044)) (node (lf 3359055) (lf 1153052359107919932) (lf 3359055) (lf 3359055)))) (node (node (node (lf 2483200005) (lf 864774695835664408) (lf 2483200005) (lf 2483200005)) (node (lf 11879669927) (lf 864777995511398430) (lf 11879669927) (lf 11879669927)) (node (lf 62128917192783) (lf 139646433460308) (lf 62128917192783) (lf 62128917192783)) (node (lf 66528306159701) (lf 846777895753318456) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 2080497675) (lf 11543511107) (lf 2080497675) (lf 2080497675)) (node (lf 1098981675520901268) (lf 5637767208) (lf 1098981675520901268) (lf 1098981675520901268)) (node (lf 1585320401457315920) (lf 9002803816279254106120) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 14093884496544902398014) (lf 1153025969217847332) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 10330573011789929414664) (lf 131954482479188) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 17114325151) (lf 1117024660526923888) (lf 17114325151) (lf 17114325151)) (node (lf 15503777959) (lf 8560226075896518934540) (lf 15503777959) (lf 15503777959)) (node (lf 3162407) (lf 8560226095687728234544) (lf 3162407) (lf 3162407))) (node (node (lf 1315106069256880132) (lf 864774697781821464) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 57729259987013) (lf 9150512907644345892928) (lf 57729259987013) (lf 57729259987013)) (node (lf 13503584177088541573198) (lf 7674638249566820237332) (lf 13503584177088541573198) (lf 13503584177088541573198)) (node (lf 3514795) (lf 8707908152260916215888) (lf 3514795) (lf 3514795)))) (node (node (node (lf 4764803079) (lf 102265184870430) (lf 4764803079) (lf 4764803079)) (node (lf 12819161231) (lf 927828392979054622) (lf 12819161231) (lf 12819161231)) (node (lf 131955422773448) (lf 6789032397843495747592) (lf 131955422773448) (lf 131955422773448)) (node (lf 991351) (lf 936853186835775550) (lf 991351) (lf 991351))) (node (node (lf 5436219407) (lf 12483584096) (lf 5436219407) (lf 5436219407)) (node (lf 8120639529) (lf 1117024657037197352) (lf 8120639529) (lf 8120639529)) (node (lf 1876131) (lf 7674701293364533772296) (lf 1876131) (lf 1876131)) (node (lf 1157564758855909568) (lf 7674638259462424887334) (lf 1157564758855909568) (lf 1157564758855909568))) (node (node (lf 119309428007049) (lf 1144046259834699888) (lf 119309428007049) (lf 119309428007049)) (node (lf 106115691323553) (lf 109963645714504) (lf 106115691323553) (lf 106115691323553)) (node (lf 136904835915977) (lf 828750301896310798) (lf 136904835915977) (lf 136904835915977)) (node (lf 3227955) (lf 1153024871048380472) (lf 3227955) (lf 3227955))) (node (node (lf 31338833174537) (lf 927825092565123096) (lf 31338833174537) (lf 31338833174537)) (node (lf 114912455598217) (lf 109956800544840) (lf 114912455598217) (lf 114912455598217)) (node (lf 9372026984762366017742) (lf 792723705108496420) (lf 9372026984762366017742) (lf 9372026984762366017742)) (lf 3342701))) (node (node (node (lf 2751668233) (lf 1144003926154002462) (lf 2751668233) (lf 2751668233)) (node (lf 12953460909) (lf 109962706092072) (lf 12953460909) (lf 12953460909)) (node (lf 1777863) (lf 828750301493657608) (lf 1777863) (lf 1777863)) (node (lf 136905775554793) (lf 140751448309840) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 12013723795) (lf 107215269396544) (lf 12013723795) (lf 12013723795)) (node (lf 104466222637226) (lf 105564659613760) (lf 104466222637226) (lf 104466222637226)) (node (lf 7047258149) (lf 6493893502061884063756) (lf 7047258149) (lf 7047258149)) (node (lf 3178765) (lf 1153049059096592422) (lf 3178765) (lf 3178765))) (node (node (lf 103364831641740) (lf 864774695634141208) (lf 103364831641740) (lf 103364831641740)) (node (lf 9445602263833815416992) (lf 113262180925518) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 7181262891) (lf 7674692289463813898254) (lf 7181262891) (lf 7181262891)) (node (lf 3522881) (lf 8707718990081450033212) (lf 3522881) (lf 3522881))) (node (node (lf 1342130965958639626) (lf 102265184911390) (lf 1342130965958639626) (lf 1342130965958639626)) (node (lf 59928551710789) (lf 9372026963314640552008) (lf 59928551710789) (lf 59928551710789)) (node (lf 132507192107241) (lf 855775199403425830) (lf 132507192107241) (lf 132507192107241)) (lf 3252619))))) (node (node (node (node (node (lf 155653) (lf 3506553) (lf 155653) (lf 155653)) (node (lf 15772000427) (lf 1080950779504033822) (lf 15772000427) (lf 15772000427)) (node (lf 59928551661581) (lf 113258019799116) (lf 59928551661581) (lf 59928551661581)) (node (lf 132507192074449) (lf 1071947981517602854) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 110511187370117) (lf 12482797608) (lf 110511187370117) (lf 110511187370117)) (node (lf 1466419) (lf 131952938975272) (lf 1466419) (lf 1466419)) (node (lf 2023575) (lf 1044923083607834632) (lf 2023575) (lf 2023575)) (node (lf 141303956283609) (lf 1071986464424575084) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 1243006692703223812) (lf 1144019866924613667) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 173731159212093) (lf 1116998272247857216) (lf 173731159212093) (lf 173731159212093)) (node (lf 7852564517) (lf 7231790286609372577804) (lf 7852564517) (lf 7852564517)) (node (lf 3408145) (lf 7231970447087142141994) (lf 3408145) (lf 3408145))) (node (node (lf 10551960982613777367054) (lf 1116976278524985368) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 1614019) (lf 12483264596) (lf 1614019) (lf 1614019)) (node (lf 1941613) (lf 1153029266276384782) (lf 1941613) (lf 1941613)) (node (lf 3260741) (lf 1153029269363392572) (lf 3260741) (lf 3260741)))) (node (node (node (lf 1597579) (lf 13087244323) (lf 1597579) (lf 1597579)) (node (lf 103915728511117) (lf 900822190659272734) (lf 103915728511117) (lf 103915728511117)) (node (lf 130855844044942) (lf 113258019848270) (lf 130855844044942) (lf 130855844044942)) (node (lf 9445818464107209818288) (lf 846773497706807344) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 11476770955) (lf 12483657795) (lf 11476770955) (lf 11476770955)) (node (lf 12685090981) (lf 927847081589604392) (lf 12685090981) (lf 12685090981)) (node (lf 778315) (lf 7674593206973476683784) (lf 778315) (lf 778315)) (node (lf 8389615731) (lf 7674638258362913259556) (lf 8389615731) (lf 8389615731))) (node (node (lf 253975) (lf 136352529055820) (lf 253975) (lf 253975)) (node (lf 69823350956063) (lf 1080977171810222158) (lf 69823350956063) (lf 69823350956063)) (node (lf 7047274567) (lf 7674611223571009454092) (lf 7047274567) (lf 7047274567)) (node (lf 3359007) (lf 8560118009296671146032) (lf 3359007) (lf 3359007))) (node (node (lf 352291) (lf 102264782553112) (lf 352291) (lf 352291)) (node (lf 5302198343) (lf 8855337980866691924032) (lf 5302198343) (lf 5302198343)) (node (lf 131957302001836) (lf 140748226986004) (lf 131957302001836) (lf 131957302001836)) (node (lf 3424599) (lf 1153051259730493502) (lf 3424599) (lf 3424599)))) (node (node (node (lf 11074084997) (lf 83569326448664) (lf 11074084997) (lf 11074084997)) (node (lf 11879637135) (lf 9371810767442782191646) (lf 11879637135) (lf 11879637135)) (node (lf 5436448841) (lf 1144050653250650208) (lf 5436448841) (lf 5436448841)) (node (lf 13724936103172250681444) (lf 1062950677867495480) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 13892706443) (lf 105565599850560) (lf 13892706443) (lf 13892706443)) (node (lf 4228325415) (lf 113256140750888) (lf 4228325415) (lf 4228325415)) (node (lf 876645) (lf 7010591485112017682440) (lf 876645) (lf 876645)) (node (lf 141304358887615) (lf 8707800041680603316260) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 88520954929301) (lf 131952334995552) (lf 88520954929301) (lf 88520954929301)) (node (lf 35738356228145) (lf 139649520484476) (lf 35738356228145) (lf 35738356228145)) (node (lf 66528037642281) (lf 1153051256375050252) (lf 66528037642281) (lf 66528037642281)) (node (lf 3162411) (lf 8707908134668730171440) (lf 3162411) (lf 3162411))) (node (node (lf 1368103) (lf 900803493995544600) (lf 1368103) (lf 1368103)) (node (lf 99135754527527676485877828) (lf 1144019866924777536) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 16175194347) (lf 1153024868632461332) (lf 16175194347) (lf 16175194347)) (node (lf 3309923) (lf 1153051260938453072) (lf 3309923) (lf 3309923)))) (node (node (node (lf 10134560903) (lf 878307491057238046) (lf 10134560903) (lf 10134560903)) (node (lf 1071961176731369638) (lf 1080950779504492574) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 12544308436063486623812) (lf 6789041405042750504968) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 16712130791) (lf 140750240350270) (lf 16712130791) (lf 16712130791))) (node (node (lf 1225005487863463944) (lf 136352529596536) (lf 1225005487863463944) (lf 1225005487863463944)) (node (lf 66524279021593) (lf 139646433460264) (lf 66524279021593) (lf 66524279021593)) (node (lf 1990891) (lf 8560226073697495678984) (lf 1990891) (lf 1990891)) (node (lf 3162371) (lf 7231970444888118886438) (lf 3162371) (lf 3162371))) (node (node (lf 7969822190145161576584) (lf 774706007527112728) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 141300197728433) (lf 1144024268998164552) (lf 141300197728433) (lf 141300197728433)) (node (lf 9150666052579048063176) (lf 1044923084010487822) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3506487) (lf 8707800052675719594040) (lf 3506487) (lf 3506487))) (node (node (lf 57727649128485) (lf 1143997876692221976) (lf 57727649128485) (lf 57727649128485)) (node (lf 128107132035209) (lf 927851482723237960) (lf 128107132035209) (lf 128107132035209)) (node (lf 62129856913489) (lf 936838893184614436) (lf 62129856913489) (lf 62129856913489)) (lf 3342703)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3375485) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 8633913990596238000266) (lf 102266125402142) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 12249124497688531337228) (lf 136347495596108) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 141303419347177) (lf 801734202898137130) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 900803497552822404) (lf 13086851112) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 133603213598867) (lf 105565599039528) (lf 133603213598867) (lf 133603213598867)) (node (lf 5973385289) (lf 140748226887688) (lf 5973385289) (lf 5973385289)) (node (lf 136905641107641) (lf 140753864228980) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 1243039678253408260) (lf 109964249694280) (lf 1243039678253408260) (lf 1243039678253408260)) (node (lf 106115557187757) (lf 109962706190408) (lf 106115557187757) (lf 106115557187757)) (node (lf 15638241477) (lf 828750301762093068) (lf 15638241477) (lf 15638241477)) (node (lf 3178773) (lf 8707746001783609655338) (lf 3178773) (lf 3178773))) (node (node (lf 87971601760398) (lf 864785696656195608) (lf 87971601760398) (lf 87971601760398)) (node (lf 55531042086981) (lf 12483264608) (lf 55531042086981) (lf 55531042086981)) (node (lf 110016824881924623630630988) (lf 1153035863346249742) (lf 110016824881924623630630988) (lf 110016824881924623630630988)) (node (lf 3293511) (lf 1153035866433257532) (lf 3293511) (lf 3293511)))) (node (node (node (lf 872488965) (lf 94568201084952) (lf 872488965) (lf 872488965)) (node (lf 130304812884133) (lf 1080966175754420254) (lf 130304812884133) (lf 130304812884133)) (node (lf 44535523156041) (lf 1144027563506270286) (lf 44535523156041) (lf 44535523156041)) (node (lf 111830139851395719213236274) (lf 1044931881311469616) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 5167489035) (lf 107215270019136) (lf 5167489035) (lf 5167489035)) (node (lf 16443187365) (lf 1116998268757737512) (lf 16443187365) (lf 16443187365)) (node (lf 614427) (lf 6789167505832317108232) (lf 614427) (lf 614427)) (node (lf 1711436586065756268) (lf 8560118002699601379364) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 10671546515) (lf 113262784577614) (lf 10671546515) (lf 10671546515)) (node (lf 140200686117051) (lf 136350985551956) (lf 140200686117051) (lf 140200686117051)) (node (lf 6912794663) (lf 1153022669072302092) (lf 6912794663) (lf 6912794663)) (node (lf 3522847) (lf 8707709976285125509168) (lf 3522847) (lf 3522847))) (node (node (lf 1400995) (lf 1080966175351767064) (lf 1400995) (lf 1400995)) (node (lf 98531217785703672605851654) (lf 105559559340096) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 69826572574823) (lf 8781388850795878055956) (lf 69826572574823) (lf 69826572574823)) (node (lf 3473755) (lf 1153035866970128452) (lf 3473755) (lf 3473755)))) (node (node (node (lf 13221601413) (lf 1080971123154092056) (lf 13221601413) (lf 13221601413)) (node (lf 16040468623) (lf 900806795214782494) (lf 16040468623) (lf 16040468623)) (node (lf 62128917192777) (lf 828737103797354504) (lf 62128917192777) (lf 62128917192777)) (node (lf 16712114419) (lf 855787294031331388) (lf 16712114419) (lf 16712114419))) (node (node (lf 13892837519) (lf 12482871363) (lf 13892837519) (lf 13892837519)) (node (lf 11437512784544570589206) (lf 131948912214056) (lf 11437512784544570589206) (lf 11437512784544570589206)) (node (lf 942183) (lf 8707691939896383438856) (lf 942183) (lf 942183)) (node (lf 1153061708850118846) (lf 8781695104366632828964) (lf 1153061708850118846) (lf 1153061708850118846))) (node (node (lf 101715094462601) (lf 136352529055840) (lf 101715094462601) (lf 101715094462601)) (node (lf 1441187619047702576) (lf 105565599203392) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 108807751488355205487820840) (lf 6493920524759159963662) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3309867) (lf 1153051258790969392) (lf 3309867) (lf 3309867))) (node (node (lf 26940786663461) (lf 9371846792941266337816) (lf 26940786663461) (lf 26940786663461)) (node (lf 114912455614661) (lf 1144019866924875840) (lf 114912455614661) (lf 114912455614661)) (node (lf 17114734831) (lf 1153029266679037972) (lf 17114734831) (lf 17114734831)) (node (lf 3309929) (lf 9003074085033454960744) (lf 3309929) (lf 3309929)))) (node (node (node (lf 11208351879) (lf 107212987596830) (lf 11208351879) (lf 11208351879)) (node (lf 1071961176328683662) (lf 1080950780309930014) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 974937) (lf 6493920521460625080328) (lf 974937) (lf 974937)) (node (lf 2039929) (lf 1071964474192019524) (lf 2039929) (lf 2039929))) (node (node (lf 1225023082331209736) (lf 139651064479870) (lf 1225023082331209736) (lf 1225023082331209736)) (node (lf 136902151184537) (lf 12483657812) (lf 136902151184537) (lf 136902151184537)) (node (lf 1990819) (lf 1153035862943596552) (lf 1990819) (lf 1990819)) (node (lf 3252619) (lf 1153025969352065062) (lf 3252619) (lf 3252619))) (node (node (lf 1270031589404983306) (lf 711652310450946072) (lf 1270031589404983306) (lf 1270031589404983306)) (node (lf 141300197695649) (lf 131953878499404) (lf 141300197695649) (lf 141300197695649)) (node (lf 1117024664621465800) (lf 7674593210272011567118) (lf 1117024664621465800) (lf 1117024664621465800)) (node (lf 3277117) (lf 1153049060304551992) (lf 3277117) (lf 3277117))) (node (node (lf 31339370061833) (lf 1143997876692320280) (lf 31339370061833) (lf 31339370061833)) (node (lf 8560226109437932765320) (lf 1117002666804412488) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 62129722695729) (lf 1098968479770247204) (lf 62129722695729) (lf 62129722695729)) (lf 3506545)))) (node (node (node (node (lf 1335429) (lf 3359103) (lf 1335429) (lf 1335429)) (node (lf 103915460059301) (lf 927836091842150430) (lf 103915460059301) (lf 103915460059301)) (node (lf 100948774286038799349235726) (lf 136347495694412) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 141303419347121) (lf 882798996190953514) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 1006739467) (lf 13087014952) (lf 1006739467) (lf 1006739467)) (node (lf 12416606357) (lf 12482936872) (lf 12416606357) (lf 12416606357)) (node (lf 8120967257) (lf 7010501413119470108680) (lf 8120967257) (lf 8120967257)) (node (lf 136904835801273) (lf 7010510435711887654948) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 10268876933) (lf 109964250021960) (lf 10268876933) (lf 10268876933)) (node (lf 12685107373) (lf 113261241024588) (lf 12685107373) (lf 12685107373)) (node (lf 15906676901) (lf 1044923083876270092) (lf 15906676901) (lf 15906676901)) (node (lf 3326229) (lf 1153035865225297962) (lf 3326229) (lf 3326229))) (node (node (lf 104464276177038) (lf 94568201224216) (lf 104464276177038) (lf 104464276177038)) (node (lf 97926681115943859833552900) (lf 1144046259230720112) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 13429788193594314358860) (lf 765699907515662356) (lf 13429788193594314358860) (lf 13429788193594314358860)) (node (lf 3375437) (lf 8781713131959281877052) (lf 3375437) (lf 3375437)))) (node (node (node (lf 1409392645) (lf 102264782479384) (lf 1409392645) (lf 1409392645)) (node (lf 8707709976289488486540) (lf 7379562407478526738462) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 53331750412361) (lf 139646433230932) (lf 53331750412361) (lf 53331750412361)) (node (lf 135256306770098) (lf 140749300826160) (lf 135256306770098) (lf 135256306770098))) (node (node (lf 11610988677) (lf 13087637588) (lf 11610988677) (lf 11610988677)) (node (lf 16443023509) (lf 109957605818408) (lf 16443023509) (lf 16443023509)) (node (lf 778319) (lf 7231916385199915925512) (lf 778319) (lf 778319)) (node (lf 2089087) (lf 9002857874867945439268) (lf 2089087) (lf 2089087))) (node (node (lf 31337759301653) (lf 113262784905294) (lf 31337759301653) (lf 31337759301653)) (node (lf 12819325087) (lf 136350985551968) (lf 12819325087) (lf 12819325087)) (node (lf 15638257831) (lf 1153025967607234572) (lf 15638257831) (lf 15638257831)) (node (lf 3260709) (lf 1153025970023153712) (lf 3260709) (lf 3260709))) (node (node (lf 1315106069458231330) (lf 7379562404179991855128) (lf 1315106069458231330) (lf 1315106069458231330)) (node (lf 13893165191) (lf 1144019866924712000) (lf 13893165191) (lf 13893165191)) (node (lf 110621361578709332567834702) (lf 7231889370199221420052) (lf 110621361578709332567834702) (lf 110621361578709332567834702)) (node (lf 3440993) (lf 1153051260133146692) (lf 3440993) (lf 3440993)))) (node (node (node (lf 1105927) (lf 1144021517937393688) (lf 1105927) (lf 1105927)) (node (lf 12819193999) (lf 1116979577060163614) (lf 12819193999) (lf 12819193999)) (node (lf 132505178595529) (lf 5239505895649074839560) (lf 132505178595529) (lf 132505178595529)) (node (lf 8121147507) (lf 1098981673909780540) (lf 8121147507) (lf 8121147507))) (node (node (lf 5435940877) (lf 12483584084) (lf 5435940877) (lf 5435940877)) (node (lf 4362543129) (lf 136347495694376) (lf 4362543129) (lf 4362543129)) (node (lf 1925349) (lf 7674692286165279014920) (lf 1925349) (lf 1925349)) (node (lf 141304358904001) (lf 1153055656032239652) (lf 141304358904001) (lf 141304358904001))) (node (node (lf 101715631349897) (lf 1117024659922944112) (lf 101715631349897) (lf 101715631349897)) (node (lf 106115691389105) (lf 105565599531072) (lf 106115691389105) (lf 106115691389105)) (node (lf 108807751488355205353373736) (lf 747685508603494414) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3244337) (lf 1153024870645727282) (lf 3244337) (lf 3244337))) (node (node (lf 31339370061863) (lf 1080947480969445400) (lf 31339370061863) (lf 31339370061863)) (node (lf 128106595147913) (lf 1116998269026631744) (lf 128106595147913) (lf 128106595147913)) (node (lf 140203773452495) (lf 1153051256911921172) (lf 140203773452495) (lf 140203773452495)) (lf 3244397))) (node (node (node (lf 1122313) (lf 1116999920575774750) (lf 1122313) (lf 1122313)) (node (lf 7583703081) (lf 1144001175227432990) (lf 7583703081) (lf 7583703081)) (node (lf 581655) (lf 747685508200841224) (lf 581655) (lf 581655)) (node (lf 13872496543863466033208) (lf 1062963872007028816) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 1812127763) (lf 927848738507571264) (lf 1812127763) (lf 1812127763)) (node (lf 105015911276715) (lf 12483657852) (lf 105015911276715) (lf 105015911276715)) (node (lf 7315726437) (lf 1153051256106614792) (lf 7315726437) (lf 7315726437)) (node (lf 3326211) (lf 1153035864956862502) (lf 3326211) (lf 3326211))) (node (node (lf 1548449) (lf 9371657641756916432920) (lf 1548449) (lf 1548449)) (node (lf 9445602264933595545760) (lf 113262180696142) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 7315742763) (lf 7674638246268285353998) (lf 7315742763) (lf 7315742763)) (node (lf 3440961) (lf 1153052358839484472) (lf 3440961) (lf 3440961))) (node (node (lf 1400875) (lf 9372062965723380514840) (lf 1400875) (lf 1400875)) (node (lf 5302231115) (lf 109959485063240) (lf 5302231115) (lf 5302231115)) (node (lf 13577312605488510795824) (lf 801732003874881574) (lf 13577312605488510795824) (lf 13577312605488510795824)) (lf 3195253)))) (node (node (node (node (lf 1335431) (lf 3473791) (lf 1335431) (lf 1335431)) (node (lf 130304812884139) (lf 1116987276192055326) (lf 130304812884139) (lf 130304812884139)) (node (lf 114912858267791) (lf 1144046255204073548) (lf 114912858267791) (lf 114912858267791)) (node (lf 132506789224625) (lf 1098971778305130538) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 2885804043) (lf 10939760680) (lf 2885804043) (lf 2885804043)) (node (lf 16443220147) (lf 12483264552) (lf 16443220147) (lf 16443220147)) (node (lf 8120901657) (lf 1153011673687425032) (lf 8120901657) (lf 8120901657)) (node (lf 9187586568371679461560) (lf 1153012775078117412) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 2080579607) (lf 13086916684) (lf 2080579607) (lf 2080579607)) (node (lf 1548461) (lf 136350985551948) (lf 1548461) (lf 1548461)) (node (lf 9003074085041038983332) (lf 7231862344203410636812) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3473689) (lf 1153052357899960362) (lf 3473689) (lf 3473689))) (node (node (lf 12953329817) (lf 94568201551896) (lf 12953329817) (lf 12953329817)) (node (lf 1026930679425286276) (lf 900825483691229248) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1080994218402152620) (lf 936836693356052500) (lf 1080994218402152620) (lf 1080994218402152620)) (node (lf 3457359) (lf 1153055657642852412) (lf 3457359) (lf 3457359)))) (node (node (node (lf 4630683653) (lf 878307490654584856) (lf 4630683653) (lf 4630683653)) (node (lf 12819243179) (lf 864777996316704798) (lf 12819243179) (lf 12819243179)) (node (lf 6510223439) (lf 1117024657037197408) (lf 6510223439) (lf 6510223439)) (node (lf 68727329415253) (lf 855785095008075832) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 2080497671) (lf 13087637600) (lf 2080497671) (lf 2080497671)) (node (lf 1098981675118133396) (lf 6443073576) (lf 1098981675118133396) (lf 1098981675118133396)) (node (lf 1585320401457315920) (lf 1153018270757289992) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 14093884496544365527102) (lf 7674728330355460833316) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 10330573028832560988180) (lf 136352529055828) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 1144019871287689374) (lf 131952939073648) (lf 1144019871287689374) (lf 1144019871287689374)) (node (lf 1908841) (lf 8707800028486463782924) (lf 1908841) (lf 1908841)) (node (lf 3211559) (lf 8707800048277673082928) (lf 3211559) (lf 3211559))) (node (node (lf 11611185285) (lf 8855301930079440338968) (lf 11611185285) (lf 11611185285)) (node (lf 57729796874309) (lf 9371873836529263165504) (lf 57729796874309) (lf 57729796874309)) (node (lf 13503584177088541540430) (lf 1153018271562596372) (lf 13503584177088541540430) (lf 13503584177088541540430)) (node (lf 3539297) (lf 8781695128555888640080) (lf 3539297) (lf 3539297)))) (node (node (node (lf 2617368583) (lf 102265185132574) (lf 2617368583) (lf 2617368583)) (node (lf 16040583335) (lf 86867861733406) (lf 16040583335) (lf 16040583335)) (node (lf 16107839688) (lf 7674476113383164837896) (lf 16107839688) (lf 16107839688)) (node (lf 8523800691) (lf 1044939577892864062) (lf 8523800691) (lf 8523800691))) (node (node (lf 3288440841) (lf 12483035203) (lf 3288440841) (lf 3288440841)) (node (lf 8120639513) (lf 131949717749800) (lf 8120639513) (lf 8120639513)) (node (lf 1925351) (lf 8560145008904202862600) (lf 1925351) (lf 1925351)) (node (lf 141304291852480) (lf 8560081975002093977638) (lf 141304291852480) (lf 141304291852480))) (node (node (lf 6789122479188201341064) (lf 136352529088632) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 141300197744817) (lf 109963645812808) (lf 141300197744817) (lf 141300197744817)) (node (lf 136905372803301) (lf 846764700405825550) (lf 136905372803301) (lf 136905372803301)) (node (lf 3277107) (lf 1153025970560024632) (lf 3277107) (lf 3277107))) (node (node (lf 57728185999399) (lf 83569326850072) (lf 57728185999399) (lf 57728185999399)) (node (lf 128107668906181) (lf 109957605851208) (lf 128107668906181) (lf 128107668906181)) (node (lf 1974385) (lf 801730904363253796) (lf 1974385) (lf 1974385)) (lf 3162479))) (node (node (node (lf 4899151881) (lf 1144021518340046878) (lf 4899151881) (lf 4899151881)) (node (lf 16174686381) (lf 11543347240) (lf 16174686381) (lf 16174686381)) (node (lf 2023641) (lf 846764700003172360) (lf 2023641) (lf 2023641)) (node (lf 141303956300009) (lf 1062977066146562152) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 97866602414227) (lf 1080969474624847936) (lf 97866602414227) (lf 97866602414227)) (node (lf 103366643826858) (lf 927847087897952320) (lf 103366643826858) (lf 103366643826858)) (node (lf 7852630117) (lf 7674485122781442850828) (lf 7852630117) (lf 7852630117)) (node (lf 3244301) (lf 9003074048749571244070) (lf 3244301) (lf 3244301))) (node (node (lf 1302559) (lf 83567984312344) (lf 1302559) (lf 1302559)) (node (lf 1597507) (lf 1144027567533047886) (lf 1597507) (lf 1597507)) (node (lf 16040960235) (lf 8707709957593427836942) (lf 16040960235) (lf 16040960235)) (node (lf 3547567) (lf 1153025970828460092) (lf 3547567) (lf 3547567))) (node (node (lf 1342130965958639626) (lf 864777994169024542) (lf 1342130965958639626) (lf 1342130965958639626)) (node (lf 42336231399437) (lf 9372062992111659581512) (lf 42336231399437) (lf 42336231399437)) (node (lf 141303419363565) (lf 882796797167697958) (lf 141303419363565) (lf 141303419363565)) (lf 3375481))))) (node (node (node (node (node (lf 548869) (lf 3539321) (lf 548869) (lf 548869)) (node (lf 129205167038635) (lf 1116979577059868702) (lf 129205167038635) (lf 129205167038635)) (node (lf 12249124497688531386436) (lf 1144027563506122828) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 132507192074417) (lf 1098969579281874982) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 83572078723204) (lf 13087752232) (lf 83572078723204) (lf 83572078723204)) (node (lf 1378164161560985618) (lf 136350985551912) (lf 1378164161560985618) (lf 1378164161560985618)) (node (lf 135254427353238) (lf 1062937482117349384) (lf 135254427353238) (lf 135254427353238)) (node (lf 141303956283577) (lf 1099008062188847212) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 10182981044251920580612) (lf 1144021520621748288) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 21207416893) (lf 105564660006976) (lf 21207416893) (lf 21207416893)) (node (lf 6778560549) (lf 738678309214519308) (lf 6778560549) (lf 6778560549)) (node (lf 3440913) (lf 7674692304856976687146) (lf 3440913) (lf 3440913))) (node (node (lf 88521357582479) (lf 83571205537816) (lf 88521357582479) (lf 88521357582479)) (node (lf 1630403) (lf 139650460008532) (lf 1630403) (lf 1630403)) (node (lf 62129722712141) (lf 8560226076996030562318) (lf 62129722712141) (lf 62129722712141)) (node (lf 3293509) (lf 8560226102284798001212) (lf 3293509) (lf 3293509)))) (node (node (node (lf 1597587) (lf 878288798956634136) (lf 1597587) (lf 1597587)) (node (lf 130304812916909) (lf 102265185206302) (lf 130304812916909) (lf 130304812916909)) (node (lf 1071971074416623758) (lf 1080977167783559246) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 9445818463007429755056) (lf 855780696961564720) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 11476787339) (lf 105564659515427) (lf 11476787339) (lf 11476787339)) (node (lf 12685090965) (lf 105558753935400) (lf 12685090965) (lf 12685090965)) (node (lf 680011) (lf 8560036922513145774088) (lf 680011) (lf 680011)) (node (lf 8389615723) (lf 8560081973902582349860) (lf 8389615723) (lf 8389615723))) (node (node (lf 10268893331) (lf 10939760716) (lf 10268893331) (lf 10268893331)) (node (lf 8523341855) (lf 113261241401422) (lf 8523341855) (lf 8523341855)) (node (lf 7047274535) (lf 1153014972490792972) (lf 7047274535) (lf 7047274535)) (node (lf 3440927) (lf 8707691961886615994416) (lf 3440927) (lf 3440927))) (node (node (lf 417827) (lf 927843788020891672) (lf 417827) (lf 417827)) (node (lf 6912811079) (lf 9371846814931498893376) (lf 6912811079) (lf 6912811079)) (node (lf 1957999) (lf 6936714443421567451156) (lf 1957999) (lf 1957999)) (node (lf 3490135) (lf 1153055657777070142) (lf 3490135) (lf 3490135)))) (node (node (node (lf 13221568645) (lf 83569326710808) (lf 13221568645) (lf 13221568645)) (node (lf 16040468647) (lf 900806792530427934) (lf 16040468647) (lf 16040468647)) (node (lf 62128917192781) (lf 139646433460320) (lf 62128917192781) (lf 62128917192781)) (node (lf 13724918087124272316500) (lf 1071957877122252856) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 10671480967) (lf 107215270133824) (lf 10671480967) (lf 10671480967)) (node (lf 4228276263) (lf 113258019799080) (lf 4228276263) (lf 4228276263)) (node (lf 942181) (lf 7231952413996934955016) (lf 942181) (lf 942181)) (node (lf 140754603131118) (lf 8781587017975575740452) (lf 140754603131118) (lf 140754603131118))) (node (node (lf 84122774184073) (lf 131948912312387) (lf 84122774184073) (lf 84122774184073)) (node (lf 35738222010417) (lf 900825491073204288) (lf 35738222010417) (lf 35738222010417)) (node (lf 62129453998121) (lf 1153052355886694412) (lf 62129453998121) (lf 62129453998121)) (node (lf 3195179) (lf 8781695110963702595632) (lf 3195179) (lf 3195179))) (node (node (lf 10847144904496058220550) (lf 900803494800850968) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 99135164195684672269221896) (lf 1080969471202164800) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 140203907735783) (lf 7674728321559367811092) (lf 140203907735783) (lf 140203907735783)) (node (lf 3178857) (lf 1153052360450097232) (lf 3178857) (lf 3178857)))) (node (node (node (lf 11208302727) (lf 900827138461597726) (lf 11208302727) (lf 11208302727)) (node (lf 1071953479747289230) (lf 1116979577060327454) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 12544182333624451366932) (lf 7674485120582419595272) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 17114783987) (lf 936856485370658884) (lf 17114783987) (lf 17114783987))) (node (node (lf 1225023080049508360) (lf 12483264547) (lf 1225023080049508360) (lf 1225023080049508360)) (node (lf 12953526425) (lf 105565599924288) (lf 12953526425) (lf 12953526425)) (node (lf 1925315) (lf 8707800026287440527368) (lf 1925315) (lf 1925315)) (node (lf 3187075) (lf 8707709970787567370278) (lf 3187075) (lf 3187075))) (node (node (lf 7969822190145161560200) (lf 837756402310299672) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 141300197728417) (lf 113262180548684) (lf 141300197728417) (lf 141300197728417)) (node (lf 1117024664621465828) (lf 1062937482520002574) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3178813) (lf 9002947957855609290808) (lf 3178813) (lf 3178813))) (node (node (lf 31338833158153) (lf 1080947480969609240) (lf 31338833158153) (lf 31338833158153)) (node (lf 128107668906121) (lf 9371873840927309676616) (lf 128107668906121) (lf 128107668906121)) (node (lf 62129856913457) (lf 1044925284241702948) (lf 62129856913457) (lf 62129856913457)) (lf 3375473)))) (node (node (node (node (lf 1106053) (lf 3391869) (lf 1106053) (lf 1106053)) (node (lf 97318390292645) (lf 864785697058848798) (lf 97318390292645) (lf 97318390292645)) (node (lf 1695823) (lf 8322187340) (lf 1695823) (lf 1695823)) (node (lf 132507057856721) (lf 828755800662409258) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 109961364447366) (lf 113262784528424) (lf 109961364447366) (lf 109961364447366)) (node (lf 1089973376418857106) (lf 109963645616168) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 8120901717) (lf 6125057697579801018376) (lf 8120901717) (lf 8120901717)) (node (lf 141303956185305) (lf 6272640672762163413028) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 10268876947) (lf 109964249792584) (lf 10268876947) (lf 10268876947)) (node (lf 12953559227) (lf 109962706288712) (lf 12953559227) (lf 12953559227)) (node (lf 15638241445) (lf 846764700271607820) (lf 15638241445) (lf 15638241445)) (node (lf 3195157) (lf 1153029268155433002) (lf 3195157) (lf 3195157))) (node (node (lf 104464343359638) (lf 900814493675225112) (lf 104464343359638) (lf 104464343359638)) (node (lf 46734412128261) (lf 139650460008544) (lf 46734412128261) (lf 46734412128261)) (node (lf 13429788193594314408036) (lf 1153055654555844622) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3424585) (lf 8707908141265799938108) (lf 3424585) (lf 3424585)))) (node (node (node (lf 1409359877) (lf 107213927677976) (lf 1409359877) (lf 1409359877)) (node (lf 130303739076749) (lf 1116994972773449758) (lf 130303739076749) (lf 130303739076749)) (node (lf 53331750412365) (lf 131948912312404) (lf 53331750412365) (lf 53331750412365)) (node (lf 16577896691) (lf 1062946279820984368) (lf 16577896691) (lf 16577896691))) (node (node (lf 5167489029) (lf 13087637580) (lf 5167489029) (lf 5167489029)) (node (lf 16443187349) (lf 105561438289960) (lf 16443187349) (lf 16443187349)) (node (lf 1007643) (lf 7674611221371986198536) (lf 1007643) (lf 1007643)) (node (lf 1711436586065756220) (lf 7231970443788607258660) (lf 1711436586065756220) (lf 1711436586065756220))) (node (node (lf 10671546503) (lf 113262784675918) (lf 10671546503) (lf 10671546503)) (node (lf 12953575583) (lf 11543740500) (lf 12953575583) (lf 12953575583)) (node (lf 16040927463) (lf 7674692288364302270476) (lf 16040927463) (lf 16040927463)) (node (lf 3178789) (lf 1153024870511509552) (lf 3178789) (lf 3178789))) (node (node (lf 1466531) (lf 1116994972370796568) (lf 1466531) (lf 1466531)) (node (lf 13893181639) (lf 1080969471202000960) (lf 13893181639) (lf 13893181639)) (node (lf 62129856897103) (lf 1153011674492731412) (lf 62129856897103) (lf 62129856897103)) (node (lf 3318163) (lf 1153049061109858372) (lf 3318163) (lf 3318163)))) (node (node (node (lf 11074183301) (lf 1116982327987077144) (lf 11074183301) (lf 11074183301)) (node (lf 12819194023) (lf 9371846796239801221150) (lf 12819194023) (lf 12819194023)) (node (lf 6510223433) (lf 828737104602660872) (lf 6510223433) (lf 6510223433)) (node (lf 16712114405) (lf 936852087324147772) (lf 16712114405) (lf 16712114405))) (node (node (lf 927828394254614662) (lf 13087752268) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 11437512784544167936022) (lf 8322187304) (lf 11437512784544167936022) (lf 11437512784544167936022)) (node (lf 942187) (lf 8781478916191355863048) (lf 942187) (lf 942187)) (node (lf 140204243271870) (lf 1153049058962374692) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 88520954912905) (lf 13087244384) (lf 88520954912905) (lf 88520954912905)) (node (lf 1441187619047669808) (lf 105565599301696) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 108807456308923179341512744) (lf 7231790287708884205582) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3326251) (lf 1153052358302613552) (lf 3326251) (lf 3326251))) (node (node (lf 31338833174565) (lf 927825091357147160) (lf 31338833174565) (lf 31338833174565)) (node (lf 128106595147973) (lf 9150666030031676768320) (lf 128106595147973) (lf 128106595147973)) (node (lf 16175194319) (lf 8707800032884510294036) (lf 16175194319) (lf 16175194319)) (node (lf 3342697) (lf 1153051262549065832) (lf 3342697) (lf 3342697)))) (node (node (node (lf 13355835527) (lf 89620801650718) (lf 13355835527) (lf 13355835527)) (node (lf 1450033) (lf 9372026940224896368670) (lf 1450033) (lf 1450033)) (node (lf 729111) (lf 6789068426640514777096) (lf 729111) (lf 729111)) (node (lf 66528306077753) (lf 1098986071956291652) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 1204243) (lf 900827140743299136) (lf 1204243) (lf 1204243)) (node (lf 136352328261784) (lf 12483657824) (lf 136352328261784) (lf 136352328261784)) (node (lf 1597603) (lf 8707908112678497615880) (lf 1597603) (lf 1597603)) (node (lf 3260675) (lf 8560226090190170095654) (lf 3260675) (lf 3260675))) (node (node (lf 10805747853) (lf 8855148807692109463576) (lf 10805747853) (lf 10805747853)) (node (lf 141300197630113) (lf 136351925076044) (lf 141300197630113) (lf 141300197630113)) (node (lf 1117024664621449416) (lf 7674611224670521081870) (lf 1117024664621449416) (lf 1117024664621449416)) (node (lf 3350935) (lf 8781713129760258621496) (lf 3350935) (lf 3350935))) (node (node (lf 57728186064937) (lf 1080947481775046680) (lf 57728186064937) (lf 57728186064937)) (node (lf 8560262138234951729288) (lf 109959484964936) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 62129722499121) (lf 140748495519780) (lf 62129722499121) (lf 62129722499121)) (lf 3539313)))) (node (node (node (node (lf 1597573) (lf 3383707) (lf 1597573) (lf 1597573)) (node (lf 95119232770189) (lf 94568603877406) (lf 95119232770189) (lf 95119232770189)) (node (lf 100949364644900102929465358) (lf 8322285644) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 132507057660081) (lf 936842191719497770) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 1812045835) (lf 131954482479144) (lf 1812045835) (lf 1812045835)) (node (lf 16443187379) (lf 12483035176) (lf 16443187379) (lf 16443187379)) (node (lf 6510288921) (lf 7674584199774221926408) (lf 6510288921) (lf 6510288921)) (node (lf 9445854497302812360920) (lf 7674593222366639472676) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 1253525) (lf 1144024269602144328) (lf 1253525) (lf 1253525)) (node (lf 12953559213) (lf 11543412812) (lf 12953559213) (lf 12953559213)) (node (lf 16443547845) (lf 1071944681640542220) (lf 16443547845) (lf 16443547845)) (node (lf 3375385) (lf 1153049059365027882) (lf 3375385) (lf 3375385))) (node (node (lf 10805829785) (lf 94568201322520) (lf 10805829785) (lf 10805829785)) (node (lf 125907571875973) (lf 136351925108856) (lf 125907571875973) (lf 125907571875973)) (node (lf 132507057873069) (lf 792721505279934484) (lf 132507057873069) (lf 132507057873069)) (node (lf 3391821) (lf 9003074060844199149628) (lf 3391821) (lf 3391821)))) (node (node (node (lf 2483134469) (lf 107214867202072) (lf 2483134469) (lf 2483134469)) (node (lf 8707709974640019669132) (lf 864777994974527518) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 62127843434569) (lf 1144046255204073556) (lf 62127843434569) (lf 62127843434569)) (node (lf 2007157) (lf 1044932980823097394) (lf 2007157) (lf 2007157))) (node (node (lf 94567463469188) (lf 11543511075) (lf 94567463469188) (lf 94567463469188)) (node (lf 846777896962130068) (lf 1144024264971190312) (lf 846777896962130068) (lf 846777896962130068)) (node (lf 1040479) (lf 7674638242969750470664) (lf 1040479) (lf 1040479)) (node (lf 69827243663423) (lf 1153024869706203172) (lf 69827243663423) (lf 69827243663423))) (node (node (lf 31337759285257) (lf 1144027568137027662) (lf 31337759285257) (lf 31337759285257)) (node (lf 17114325179) (lf 11543740512) (lf 17114325179) (lf 17114325179)) (node (lf 16040911015) (lf 7674728317161321299980) (lf 16040911015) (lf 16040911015)) (node (lf 3309861) (lf 7674728336952530599984) (lf 3309861) (lf 3309861))) (node (node (lf 10773348921001831055364) (lf 864774696439644184) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 8486430125394151096454) (lf 927847082797678656) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 13503584177088541573222) (lf 8707628896098669903892) (lf 13503584177088541573222) (lf 13503584177088541573222)) (node (lf 3473761) (lf 1153052359644790852) (lf 3473761) (lf 3473761)))) (node (node (node (lf 1006706695) (lf 94568940027934) (lf 1006706695) (lf 1006706695)) (node (lf 16040583339) (lf 86869740716062) (lf 16040583339) (lf 16040583339)) (node (lf 14027440328) (lf 720652915320127496) (lf 14027440328) (lf 14027440328)) (node (lf 8523817079) (lf 140750106132540) (lf 8523817079) (lf 8523817079))) (node (node (lf 3288457225) (lf 13087752276) (lf 3288457225) (lf 3288457225)) (node (lf 8120705081) (lf 8322285608) (lf 8120705081) (lf 8120705081)) (node (lf 1990885) (lf 8707709954294892953608) (lf 1990885) (lf 1990885)) (node (lf 141303956250817) (lf 1153014974235623462) (lf 141303956250817) (lf 141303956250817))) (node (node (lf 119307817394313) (lf 1117024662070427760) (lf 119307817394313) (lf 119307817394313)) (node (lf 106115691389089) (lf 1144019870951653440) (lf 106115691389089) (lf 106115691389089)) (node (lf 136905372803303) (lf 792721504877281294) (lf 136905372803303) (lf 136905372803303)) (node (lf 3162419) (lf 7010609525898806263864) (lf 3162419) (lf 3162419))) (node (node (lf 26940786663433) (lf 83571205832728) (lf 26940786663433) (lf 26940786663433)) (node (lf 119311039013061) (lf 9372062987713613070400) (lf 119311039013061) (lf 119311039013061)) (node (lf 17114718439) (lf 1153055654958497812) (lf 17114718439) (lf 17114718439)) (lf 3260781))) (node (node (node (lf 1677795335) (lf 89620801880094) (lf 1677795335) (lf 1677795335)) (node (lf 7583834161) (lf 12483657768) (lf 7583834161) (lf 7583834161)) (node (lf 974871) (lf 765699906710355976) (lf 974871) (lf 974871)) (node (lf 13872496543862660726840) (lf 1071971071261786192) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 10134659219) (lf 107215269298240) (lf 10134659219) (lf 10134659219)) (node (lf 855787295844221098) (lf 139650460385406) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 7852597349) (lf 720654015100207116) (lf 7852597349) (lf 7852597349)) (node (lf 3350935) (lf 8707908129171172032550) (lf 3350935) (lf 3350935))) (node (node (lf 12684796045) (lf 94568200863768) (lf 12684796045) (lf 12684796045)) (node (lf 9445602264933595480224) (lf 1080977172749746254) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 8255299691) (lf 9002803819577788989454) (lf 8255299691) (lf 8255299691)) (node (lf 3473729) (lf 1153055657374416952) (lf 3473729) (lf 3473729))) (node (node (lf 163830118498314) (lf 1143997876692549656) (lf 163830118498314) (lf 163830118498314)) (node (lf 7181279307) (lf 1144024264971386952) (lf 7181279307) (lf 7181279307)) (node (lf 13577312605488242360368) (lf 828753601639153702) (lf 13577312605488242360368) (lf 13577312605488242360368)) (lf 3228021)))) (node (node (node (node (lf 1597575) (lf 3506559) (lf 1597575) (lf 1597575)) (node (lf 130303739125901) (lf 94568604205086) (lf 130303739125901) (lf 130303739125901)) (node (lf 131405666967695) (lf 136347764326476) (lf 131405666967695) (lf 131405666967695)) (node (lf 141303419117745) (lf 140748898172970) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 2885902347) (lf 13087244328) (lf 2885902347) (lf 2885902347)) (node (lf 12013838485) (lf 139650460008488) (lf 12013838485) (lf 12013838485)) (node (lf 16711885001) (lf 6494001586253917896712) (lf 16711885001) (lf 16711885001)) (node (lf 9445854497302006923448) (lf 7674611236765148987428) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 204823) (lf 10939531340) (lf 204823) (lf 204823)) (node (lf 1564735) (lf 139649520484428) (lf 1564735) (lf 1564735)) (node (lf 1892455) (lf 7674584201973245181964) (lf 1892455) (lf 1892455)) (node (lf 3490073) (lf 1153055656434892842) (lf 3490073) (lf 3490073))) (node (node (lf 105563922088088) (lf 1144008873553674264) (lf 105563922088088) (lf 105563922088088)) (node (lf 1026930679425286276) (lf 7600959383852160712768) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1080994218402152620) (lf 1044923084413141012) (lf 1080994218402152620) (lf 1080994218402152620)) (node (lf 3391829) (lf 7674728344649111994430) (lf 3391829) (lf 3391829)))) (node (node (node (lf 4630814725) (lf 900827138058944536) (lf 4630814725) (lf 4630814725)) (node (lf 11879669903) (lf 8855301933377975222302) (lf 11879669903) (lf 11879669903)) (node (lf 7583965263) (lf 131949717749856) (lf 7583965263) (lf 7583965263)) (node (lf 68727597867109) (lf 882806692772347960) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 5301854223) (lf 131954482970736) (lf 5301854223) (lf 5301854223)) (node (lf 1098981675520786580) (lf 131948912148520) (lf 1098981675520786580) (lf 1098981675520786580)) (node (lf 193520556818520) (lf 6789203534629336137736) (lf 193520556818520) (lf 193520556818520)) (node (lf 14093884494345342271550) (lf 8707745998485074772004) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 84628054252196339615170568) (lf 13087244372) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 1581121) (lf 1144046258291196016) (lf 1581121) (lf 1581121)) (node (lf 66528037642343) (lf 8781587004781436207116) (lf 66528037642343) (lf 66528037642343)) (node (lf 3227943) (lf 8781587024572645507120) (lf 3227943) (lf 3227943))) (node (node (lf 15369347237) (lf 9150449835259330035736) (lf 15369347237) (lf 15369347237)) (node (lf 44535120437257) (lf 105559559405632) (lf 44535120437257) (lf 44535120437257)) (node (lf 13503584176538450182222) (lf 1153022669609173012) (lf 13503584176538450182222) (lf 13503584176538450182222)) (node (lf 3162467) (lf 1153049061915164752) (lf 3162467) (lf 3162467)))) (node (node (node (lf 4764852231) (lf 107214867251230) (lf 4764852231) (lf 4764852231)) (node (lf 16040386703) (lf 1080950779504394270) (lf 16040386703) (lf 16040386703)) (node (lf 696403) (lf 1152998479547695112) (lf 696403) (lf 696403)) (node (lf 1040503) (lf 1062953976402378814) (lf 1040503) (lf 1040503))) (node (node (lf 5435924489) (lf 13087752288) (lf 5435924489) (lf 5435924489)) (node (lf 35737953443865) (lf 1144046255204073512) (lf 35737953443865) (lf 35737953443865)) (node (lf 1990887) (lf 1153025967338799112) (lf 1990887) (lf 1990887)) (node (lf 141304291786944) (lf 1153018272770555942) (lf 141304291786944) (lf 141304291786944))) (node (node (lf 7969714099905612644488) (lf 1144050657881211000) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 141300197744801) (lf 1080973874214862920) (lf 141300197744801) (lf 141300197744801)) (node (lf 132506789388489) (lf 855771899660582926) (lf 132506789388489) (lf 132506789388489)) (node (lf 3359031) (lf 7674728341350577111096) (lf 3359031) (lf 3359031))) (node (node (lf 57727112241161) (lf 1080947480969510936) (lf 57727112241161) (lf 57727112241161)) (node (lf 128106595131529) (lf 1080973869248512072) (lf 128106595131529) (lf 128106595131529)) (node (lf 62129856946281) (lf 828752502127525924) (lf 62129856946281) (lf 62129856946281)) (lf 3211631))) (node (node (node (lf 4899282953) (lf 11544059944) (lf 4899282953) (lf 4899282953)) (node (lf 16174817457) (lf 113261241024552) (lf 16174817457) (lf 16174817457)) (node (lf 1777815) (lf 855771899257929736) (lf 1777815) (lf 1777815)) (node (lf 141303956299961) (lf 1071984265401319528) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 1220629) (lf 1080971125838446656) (lf 1220629) (lf 1220629)) (node (lf 104466155454634) (lf 105564659679296) (lf 104466155454634) (lf 104466155454634)) (node (lf 7315693637) (lf 8781289767206029213708) (lf 7315693637) (lf 7315693637)) (node (lf 3293453) (lf 1153051258119880742) (lf 3293453) (lf 3293453))) (node (node (lf 10551960965571011592206) (lf 927825091356852248) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 565315) (lf 12483035220) (lf 565315) (lf 565315)) (node (lf 15906726059) (lf 1153024868229808142) (lf 15906726059) (lf 15906726059)) (node (lf 3178821) (lf 7674728343549600366652) (lf 3178821) (lf 3178821))) (node (node (lf 1342130965958639626) (lf 86866519195678) (lf 1342130965958639626) (lf 1342130965958639626)) (node (lf 59928820162629) (lf 113255335444556) (lf 59928820162629) (lf 59928820162629)) (node (lf 132507192107217) (lf 936839992696242214) (lf 132507192107217) (lf 132507192107217)) (lf 3408249))))) (node (node (node (node (node (lf 90119) (lf 3187075) (lf 90119) (lf 90119)) (node (lf 12550758539) (lf 86869740421150) (lf 12550758539) (lf 12550758539)) (node (lf 12248998395249496195084) (lf 6443139148) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 141303419363537) (lf 140748629737510) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 900803497552822404) (lf 107215269134376) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 12550824083) (lf 11543740456) (lf 12550824083) (lf 12550824083)) (node (lf 1777753) (lf 1071944681372106760) (lf 1777753) (lf 1777753)) (node (lf 136905641238745) (lf 140753327358060) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 10182981044251920580612) (lf 109956263641123) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 173731159212093) (lf 1144019870012129344) (lf 173731159212093) (lf 173731159212093)) (node (lf 15906709733) (lf 747685508469276684) (lf 15906709733) (lf 15906709733)) (node (lf 3457297) (lf 8707709972986590625834) (lf 3457297) (lf 3457297))) (node (node (lf 105014166282391) (lf 1143997876691861528) (lf 105014166282391) (lf 105014166282391)) (node (lf 1613893) (lf 131953878499424) (lf 1613893) (lf 1613893)) (node (lf 68727060930661) (lf 8707800029585975410702) (lf 68727060930661) (lf 68727060930661)) (node (lf 3342661) (lf 8707800054874742849596) (lf 3342661) (lf 3342661)))) (node (node (node (lf 7158066364012550996100) (lf 107212584583192) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 130304007577741) (lf 102265185271838) (lf 130304007577741) (lf 130304007577741)) (node (lf 130855776862350) (lf 1117005965339394126) (lf 130855776862350) (lf 130855776862350)) (node (lf 1990771) (lf 882802294725836848) (lf 1990771) (lf 1990771))) (node (node (lf 93468018966667) (lf 105564660326464) (lf 93468018966667) (lf 93468018966667)) (node (lf 16443220153) (lf 105559559241768) (lf 16443220153) (lf 16443220153)) (node (lf 679963) (lf 8781397851398063046664) (lf 679963) (lf 679963)) (node (lf 68727732019261) (lf 1153018272636338212) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 10671562903) (lf 13087244364) (lf 10671562903) (lf 10671562903)) (node (lf 12953575611) (lf 11543511124) (lf 12953575611) (lf 12953575611)) (node (lf 7986864231) (lf 7674638245168773726220) (lf 7986864231) (lf 7986864231)) (node (lf 3473695) (lf 1153022671488221232) (lf 3473695) (lf 3473695))) (node (node (lf 1351843) (lf 102264782618648) (lf 1351843) (lf 1351843)) (node (lf 6912860231) (lf 927847081589702720) (lf 6912860231) (lf 6912860231)) (node (lf 69826572574827) (lf 7231862348601457147924) (lf 69826572574827) (lf 69826572574827)) (node (lf 3359067) (lf 8707800059272789360708) (lf 3359067) (lf 3359067)))) (node (node (node (lf 10000375941) (lf 107212585041944) (lf 10000375941) (lf 10000375941)) (node (lf 12819243151) (lf 900806793335734302) (lf 12819243151) (lf 12819243151)) (node (lf 6510223437) (lf 1144046255204171888) (lf 6510223437) (lf 6510223437)) (node (lf 13724936101522781798484) (lf 1098979474886524984) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 113810124955783) (lf 109964250529864) (lf 113810124955783) (lf 113810124955783)) (node (lf 11437512784544570687510) (lf 1144027563506122792) (lf 11437512784544570687510) (lf 11437512784544570687510)) (node (lf 827427) (lf 7674674271766769500168) (lf 827427) (lf 827427)) (node (lf 140754603131070) (lf 1153035864822644772) (lf 140754603131070) (lf 140754603131070))) (node (node (lf 88520954929289) (lf 131954482479200) (lf 88520954929289) (lf 88520954929289)) (node (lf 11806208975238779568176) (lf 105565599137856) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 66527500509225) (lf 1153055654421626892) (lf 66527500509225) (lf 66527500509225)) (node (lf 3244331) (lf 1153049059767681072) (lf 3244331) (lf 3244331))) (node (node (lf 15503515783) (lf 8855337958876459368472) (lf 15503515783) (lf 15503515783)) (node (lf 99135754527527676485877768) (lf 1116998268757999680) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 16175194343) (lf 8707745989688981749780) (lf 16175194343) (lf 16175194343)) (node (lf 3211625) (lf 1153055658985029712) (lf 3211625) (lf 3211625)))) (node (node (node (lf 13355786375) (lf 107212987531294) (lf 13355786375) (lf 13355786375)) (node (lf 1071961176731369614) (lf 86869740879902) (lf 1071961176731369614) (lf 1071961176731369614)) (node (lf 12544308436063486623764) (lf 1152999579059339272) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 17114783975) (lf 1044942876427747396) (lf 17114783975) (lf 17114783975))) (node (node (lf 1225023082331226124) (lf 13087752316) (lf 1225023082331226124) (lf 1225023082331226124)) (node (lf 16711688377) (lf 109963646435400) (lf 16711688377) (lf 16711688377)) (node (lf 1925283) (lf 8781587002582412951560) (lf 1925283) (lf 1925283)) (node (lf 3219847) (lf 1153024869840420902) (lf 3219847) (lf 3219847))) (node (node (lf 2080595987) (lf 7084261376612771282968) (lf 2080595987) (lf 2080595987)) (node (lf 106115288670369) (lf 12482936908) (lf 106115288670369) (lf 106115288670369)) (node (lf 1080992019110461640) (lf 1098966279539032078) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3195197) (lf 1153035866164822072) (lf 3195197) (lf 3195197))) (node (node (lf 57728185999397) (lf 1116976278525444120) (lf 57728185999397) (lf 57728185999397)) (node (lf 8560262142083443769540) (lf 109957605916744) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 62129856716849) (lf 1062939682751217700) (lf 62129856716849) (lf 62129856716849)) (lf 3457393)))) (node (node (node (node (lf 1138821) (lf 3416479) (lf 1138821) (lf 1138821)) (node (lf 97318390292621) (lf 900814494077878302) (lf 97318390292621) (lf 97318390292621)) (node (lf 61028331806735) (lf 139646433132620) (lf 61028331806735) (lf 61028331806735)) (node (lf 132507057856689) (lf 846770199171924010) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 109961364447364) (lf 13086916648) (lf 109961364447364) (lf 109961364447364)) (node (lf 12685090995) (lf 12482871336) (lf 12685090995) (lf 12685090995)) (node (lf 5973385241) (lf 6493992579054663139336) (lf 5973385241) (lf 5973385241)) (node (lf 141303956185273) (lf 6494001601647080685604) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 10268876947) (lf 1080973874818842696) (lf 10268876947) (lf 10268876947)) (node (lf 12685107373) (lf 109962706518088) (lf 12685107373) (lf 12685107373)) (node (lf 16443613413) (lf 855771899526365196) (lf 16443613413) (lf 16443613413)) (node (lf 3227925) (lf 8707800044979138199594) (lf 3227925) (lf 3227925))) (node (node (lf 104464343359630) (lf 94568201158680) (lf 104464343359630) (lf 104464343359630)) (node (lf 97926681079912863791333380) (lf 1117024661466447984) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 13429734148749317144652) (lf 738678309751390228) (lf 13429734148749317144652) (lf 13429734148749317144652)) (node (lf 3457353) (lf 8781695117560772362300) (lf 3457353) (lf 3457353)))) (node (node (node (lf 2483101701) (lf 102264782217240) (lf 2483101701) (lf 2483101701)) (node (lf 6936768500368374268044) (lf 102265185599518) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 62127843434573) (lf 136347495694420) (lf 62127843434573) (lf 62127843434573)) (node (lf 16443662515) (lf 1071953479075741744) (lf 16443662515) (lf 16443662515))) (node (node (lf 1207006482449645572) (lf 113262785298510) (lf 1207006482449645572) (lf 1207006482449645572)) (node (lf 12684927125) (lf 1144019866924613672) (lf 12684927125) (lf 12684927125)) (node (lf 12765696389844098957338) (lf 1153014972222357512) (lf 12765696389844098957338) (lf 12765696389844098957338)) (node (lf 1711436586065690684) (lf 7674692301558441803812) (lf 1711436586065690684) (lf 1711436586065690684))) (node (node (lf 711652314142883974) (lf 1080977173353726030) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 17114341567) (lf 139649520484436) (lf 17114341567) (lf 17114341567)) (node (lf 16577798375) (lf 8707709956493916209164) (lf 16577798375) (lf 16577798375)) (node (lf 3195173) (lf 7674701315354766327856) (lf 3195173) (lf 3195173))) (node (node (lf 1351717) (lf 102264782946328) (lf 1351717) (lf 1351717)) (node (lf 15503794375) (lf 1116998268757835840) (lf 15503794375) (lf 15503794375)) (node (lf 69826572574799) (lf 7231871355800711905300) (lf 69826572574799) (lf 69826572574799)) (node (lf 3375457) (lf 8781713136357328388164) (lf 3375457) (lf 3375457)))) (node (node (node (lf 13221666949) (lf 1116999920173121560) (lf 13221666949) (lf 13221666949)) (node (lf 11476983951) (lf 86867056361502) (lf 11476983951) (lf 11476983951)) (node (lf 7583965257) (lf 140750105501756) (lf 7583965257) (lf 7583965257)) (node (lf 136355885498596) (lf 1044938478381236284) (lf 136355885498596) (lf 136355885498596))) (node (node (lf 1006739465) (lf 113262785413198) (lf 1006739465) (lf 1006739465)) (node (lf 1515577) (lf 139646433132584) (lf 1515577) (lf 1515577)) (node (lf 106994141370981130044981282) (lf 9002839845076273135624) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 141304358969585) (lf 9003074047650059616292) (lf 141304358969585) (lf 141304358969585))) (node (node (lf 101715631349909) (lf 139648916504672) (lf 101715631349909) (lf 101715631349909)) (node (lf 1441187618913452080) (lf 1080969476168351808) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 108807751456828358694338600) (lf 8707529813608332689422) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3178801) (lf 1153055656837546032) (lf 3178801) (lf 3178801))) (node (node (lf 22542605918217) (lf 83568521478168) (lf 22542605918217) (lf 22542605918217)) (node (lf 128107132035271) (lf 1080969472007602240) (lf 128107132035271) (lf 128107132035271)) (node (lf 140203773485263) (lf 1153035863748902932) (lf 140203773485263) (lf 140203773485263)) (node (lf 3178861) (lf 1153055660864077932) (lf 3178861) (lf 3178861)))) (node (node (node (lf 11208417415) (lf 107212987695134) (lf 11208417415) (lf 11208417415)) (node (lf 4362477609) (lf 1116979577328959518) (lf 4362477609) (lf 4362477609)) (node (lf 778263) (lf 7674512142180183867400) (lf 778263) (lf 778263)) (node (lf 13872496543863466164312) (lf 140750643003460) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 1543675923) (lf 105558217064483) (lf 1543675923) (lf 1543675923)) (node (lf 105016045559979) (lf 131953878990960) (lf 105016045559979) (lf 105016045559979)) (node (lf 8929278100447367282850) (lf 8781695088973470040072) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3285391) (lf 8707800042780114944038) (lf 3285391) (lf 3285391))) (node (node (lf 1319061) (lf 9150296712871999160344) (lf 1319061) (lf 1319061)) (node (lf 7121298999747529801888) (lf 12483264588) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 1925227) (lf 1153014972625010702) (lf 1925227) (lf 1925227)) (node (lf 3375425) (lf 9003074058645175894072) (lf 3375425) (lf 3375425))) (node (node (lf 57727649128457) (lf 9372026936926361485336) (lf 57727649128457) (lf 57727649128457)) (node (lf 8560262142083443769480) (lf 1144024264971288648) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 62129454063665) (lf 765703206855852070) (lf 62129454063665) (lf 62129454063665)) (lf 3359091)))) (node (node (node (node (lf 1138823) (lf 3408255) (lf 1138823) (lf 1138823)) (node (lf 130303739125925) (lf 94568603975710) (lf 130303739125925) (lf 130303739125925)) (node (lf 100949364644900102929432590) (lf 139646433230924) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 141303419314385) (lf 1044928582776586282) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 2885787659) (lf 136350381572136) (lf 2885787659) (lf 2885787659)) (node (lf 12685041829) (lf 131953878499368) (lf 12685041829) (lf 12685041829)) (node (lf 8120901705) (lf 8560027915313891016712) (lf 8120901705) (lf 8120901705)) (node (lf 9445854497302812360888) (lf 8560036937906308562980) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 1220741) (lf 113262784528460) (lf 1220741) (lf 1220741)) (node (lf 1581245) (lf 11543511116) (lf 1581245) (lf 1581245)) (node (lf 16443547813) (lf 1098966279404814348) (lf 16443547813) (lf 16443547813)) (node (lf 3408153) (lf 9003074050948594499626) (lf 3408153) (lf 3408153))) (node (node (lf 12953329823) (lf 1080958478770372632) (lf 12953329823) (lf 12953329823)) (node (lf 125357748953282) (lf 1144050657277231224) (lf 125357748953282) (lf 125357748953282)) (node (lf 132507057823917) (lf 828750302298963988) (lf 132507057823917) (lf 132507057823917)) (node (lf 3440973) (lf 1153051259596275772) (lf 3440973) (lf 3440973)))) (node (node (node (lf 4630618117) (lf 864774695634100248) (lf 4630618117) (lf 4630618117)) (node (lf 8707709976289488437388) (lf 7600923336363444011038) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 5436465225) (lf 136347764326484) (lf 5436465225) (lf 5436465225)) (node (lf 68727597867123) (lf 1062947379332612146) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 1171471) (lf 11544060000) (lf 1171471) (lf 1171471)) (node (lf 1098981675520901284) (lf 113254932774952) (lf 1098981675520901284) (lf 1098981675520901284)) (node (lf 778271) (lf 8560081958509419560968) (lf 778271) (lf 778271)) (node (lf 14093884496544902529118) (lf 8560145024297365651492) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 10330428896601853558792) (lf 13087014996) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 140200551866527) (lf 139649520484448) (lf 140200551866527) (lf 140200551866527)) (node (lf 16577781927) (lf 1153029266142167052) (lf 16577781927) (lf 16577781927)) (node (lf 3326245) (lf 1153029268558086192) (lf 3326245) (lf 3326245))) (node (node (lf 10773348921001831055364) (lf 7600923333064909127704) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 1646665) (lf 8855365002464456196160) (lf 1646665) (lf 1646665)) (node (lf 13503521126143666995278) (lf 7231916391796985692180) (lf 13503521126143666995278) (lf 13503521126143666995278)) (node (lf 3490145) (lf 1153055658179723332) (lf 3490145) (lf 3490145)))) (node (node (node (lf 2617319431) (lf 107213927727134) (lf 2617319431) (lf 2617319431)) (node (lf 16040419471) (lf 1144001175227039774) (lf 16040419471) (lf 16040419471)) (node (lf 16107839694) (lf 6493884492663606050824) (lf 16107839694) (lf 16107839694)) (node (lf 8121147495) (lf 882809991307231294) (lf 8121147495) (lf 8121147495))) (node (node (lf 5435940873) (lf 12483035171) (lf 5435940873) (lf 5435940873)) (node (lf 3825541145) (lf 139646433230888) (lf 3825541145) (lf 3825541145)) (node (lf 1876163) (lf 1153024867827154952) (lf 1876163) (lf 1876163)) (node (lf 141304291852528) (lf 6789194543922755797030) (lf 141304291852528) (lf 141304291852528))) (node (node (lf 119309428072601) (lf 131954482577520) (lf 119309428072601) (lf 119309428072601)) (node (lf 141300197744825) (lf 927851486883987528) (lf 141300197744825) (lf 141300197744825)) (node (lf 132506789404873) (lf 801728704132038670) (lf 132506789404873) (lf 132506789404873)) (node (lf 3195187) (lf 8707709980683172020280) (lf 3195187) (lf 3195187))) (node (node (lf 57727649128487) (lf 1143997876692156440) (lf 57727649128487) (lf 57727649128487)) (node (lf 128107132035269) (lf 1144019866925105216) (lf 128107132035269) (lf 128107132035269)) (node (lf 17114718415) (lf 747687708834709540) (lf 17114718415) (lf 17114718415)) (lf 3309933))) (node (node (node (lf 1677795333) (lf 107212987924510) (lf 1677795333) (lf 1677795333)) (node (lf 1369155863667154984) (lf 105564659515432) (lf 1369155863667154984) (lf 1369155863667154984)) (node (lf 103367511432038938879508502) (lf 792721504474628104) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 13872496542763149099064) (lf 1098992669026058320) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 12013707411) (lf 105564055797824) (lf 12013707411) (lf 12013707411)) (node (lf 104466222637234) (lf 900825490133680192) (lf 104466222637234) (lf 104466222637234)) (node (lf 7047258181) (lf 6272532573176966791180) (lf 7047258181) (lf 7047258181)) (node (lf 3547567) (lf 8781695105466144456742) (lf 3547567) (lf 3547567))) (node (node (lf 1220749) (lf 102264782258200) (lf 1220749) (lf 1220749)) (node (lf 9445602264933327044768) (lf 1117005969768775758) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 7449960491) (lf 1153018271159943182) (lf 7449960491) (lf 7449960491)) (node (lf 3506497) (lf 7674701321951836094524) (lf 3506497) (lf 3506497))) (node (node (lf 163834346430498) (lf 94568603516958) (lf 163834346430498) (lf 163834346430498)) (node (lf 5167996939) (lf 1080973870054113352) (lf 5167996939) (lf 5167996939)) (node (lf 13577312604388730732592) (lf 846768000148668454) (lf 13577312604388730732592) (lf 13577312604388730732592)) (lf 3277173)))) (node (node (node (node (lf 1204363) (lf 3539327) (lf 1204363) (lf 1204363)) (node (lf 97318390243469) (lf 1144008873956327454) (lf 97318390243469) (lf 97318390243469)) (node (lf 130855844044998) (lf 1144050653250650188) (lf 130855844044998) (lf 130855844044998)) (node (lf 9445818464107210014896) (lf 801737501433020464) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 5033517067) (lf 139651063988264) (lf 5033517067) (lf 5033517067)) (node (lf 16443138213) (lf 900825483422728232) (lf 16443138213) (lf 16443138213)) (node (lf 14564270233) (lf 6789149491433807593480) (lf 14564270233) (lf 14564270233)) (node (lf 9445854496202495295672) (lf 1153014974101405732) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 2080563219) (lf 13087014988) (lf 2080563219) (lf 2080563219)) (node (lf 4362592287) (lf 113261241073742) (lf 4362592287) (lf 4362592287)) (node (lf 7449944167) (lf 1153011673955860492) (lf 7449944167) (lf 7449944167)) (node (lf 3522841) (lf 7231952435987167510576) (lf 3522841) (lf 3522841))) (node (node (lf 303139) (lf 864793393237590040) (lf 303139) (lf 303139)) (node (lf 125357547602052) (lf 900825484228100160) (lf 125357547602052) (lf 125357547602052)) (node (lf 131957302050988) (lf 1062937482922655764) (lf 131957302050988) (lf 131957302050988)) (node (lf 3473749) (lf 1153029269497610302) (lf 3473749) (lf 3473749)))) (node (node (node (lf 9463472261) (lf 107212584878104) (lf 9463472261) (lf 9463472261)) (node (lf 16040468651) (lf 9150449838557864919070) (lf 16040468651) (lf 16040468651)) (node (lf 53331750395977) (lf 1144046255204073568) (lf 53331750395977) (lf 53331750395977)) (node (lf 68727597867093) (lf 936849888300892216) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 10671480971) (lf 13087637628) (lf 10671480971) (lf 10671480971)) (node (lf 4228325427) (lf 8322121768) (lf 4228325427) (lf 4228325427)) (node (lf 193520556818512) (lf 7674647250169005228040) (lf 193520556818512) (lf 193520556818512)) (node (lf 115457101795695841518534718) (lf 1153029267752779812) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 10330573028832560988168) (lf 139651063988308) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 35738356260921) (lf 136350985584760) (lf 35738356260921) (lf 35738356260921)) (node (lf 66528037642341) (lf 1153035863212032012) (lf 66528037642341) (lf 66528037642341)) (node (lf 3309863) (lf 9002947953457562779696) (lf 3309863) (lf 3309863))) (node (node (lf 15369281669) (lf 864774699660869656) (lf 15369281669) (lf 15369281669)) (node (lf 57729259970569) (lf 1080969471202066496) (lf 57729259970569) (lf 57729259970569)) (node (lf 140203907735787) (lf 7231970434992514236436) (lf 140203907735787) (lf 140203907735787)) (node (lf 3195235) (lf 8781713142954398154832) (lf 3195235) (lf 3195235)))) (node (node (node (lf 4765048839) (lf 864777994168983582) (lf 4765048839) (lf 4765048839)) (node (lf 16040583311) (lf 86869740781598) (lf 16040583311) (lf 16040583311)) (node (lf 942163) (lf 720654014831771656) (lf 942163) (lf 942163)) (node (lf 16712130803) (lf 1071961175657136190) (lf 16712130803) (lf 16712130803))) (node (node (lf 5436219405) (lf 131953878917232) (lf 5436219405) (lf 5436219405)) (node (lf 66524816023593) (lf 136347764326440) (lf 66524816023593) (lf 66524816023593)) (node (lf 1892547) (lf 7674728314962298044424) (lf 1892547) (lf 1892547)) (node (lf 1157564758855909568) (lf 7674674288259443916838) (lf 1157564758855909568) (lf 1157564758855909568))) (node (node (lf 7969822190145161576596) (lf 139651063988348) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 106115557171361) (lf 1117002671233892424) (lf 106115557171361) (lf 106115557171361)) (node (lf 136904835899593) (lf 882793497424855054) (lf 136904835899593) (lf 136904835899593)) (node (lf 3408183) (lf 1153029269094957112) (lf 3408183) (lf 3408183))) (node (node (lf 31339370061861) (lf 1116976278525345816) (lf 31339370061861) (lf 31339370061861)) (node (lf 128107668971721) (lf 927851480038883400) (lf 128107668971721) (lf 128107668971721)) (node (lf 62129856946257) (lf 855774099891798052) (lf 62129856946257) (lf 62129856946257)) (lf 3244399))) (node (node (node (lf 40134926082057) (lf 13087637544) (lf 40134926082057) (lf 40134926082057)) (node (lf 132504104607917) (lf 11543412776) (lf 132504104607917) (lf 132504104607917)) (node (lf 2023623) (lf 882793497022201864) (lf 2023623) (lf 2023623)) (node (lf 136905775456441) (lf 1099005863165591656) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 46730922074131) (lf 1116999922857476160) (lf 46730922074131) (lf 46730922074131)) (node (lf 1548349) (lf 105564659777600) (lf 1548349) (lf 1548349)) (node (lf 7315693605) (lf 1152999579327774732) (lf 7315693605) (lf 7315693605)) (node (lf 3326221) (lf 7674638261661448142890) (lf 3326221) (lf 3326221))) (node (node (lf 10551960982613777399830) (lf 83568521183256) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 581699) (lf 131953878499412) (lf 581699) (lf 581699)) (node (lf 16040943787) (lf 1153025967741452302) (lf 16040943787) (lf 16040943787)) (node (lf 3195205) (lf 8707746011679214305340) (lf 3195205) (lf 3195205))) (node (node (lf 12550774955) (lf 86867056066590) (lf 12550774955) (lf 12550774955)) (node (lf 44535388872717) (lf 113256140750924) (lf 44535388872717) (lf 44535388872717)) (node (lf 132507192107185) (lf 1044926383753330726) (lf 132507192107185) (lf 132507192107185)) (lf 3424633))))))
set_option maxRecDepth 524288 in
private def p31683 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x19ec2424229852e316c1578229042e32b40d1821319a60d6c8368cb48ddf01b42424593a082337a157c59300a20e0c15781bd073d1b9e3ea86ef20a9164e1ad8cb50426334c1a282b119d2339435482af037a13ec14b8c5b19be0df401b84030dce31bc14e8cbf0c5241341c783b720c61bbc3ea85930bb617ac7ed8ce30a5a159a831cce5056233a41ad8cb50426334c1a286a920ab1dac181504d856233a41098cd319ca1aa427d835b196a1e043c186eb0dde1f4c3fb85930c86176c2f58fdb0cd6338c81ec52d0ac940963c187e10fed1b9e201803706fa1aa427d8461060e0e4c81d8768855f0a5c1588ce9206208a466f804d18de1184826429786b632d41098cd3068a0ac46748049045208541168cad19ca068c354903f20b20c0a115c58d04ee41bc3e8422986b632d41098cd3056233a40d381c10a1a144c6718ce503da1aa45434213856233a41ad8cb5034e0abc1518c6f198e084c0248229038240c42868cdf19c611840f68a7e84270a8c6638297197e0abc63782b119d2316c01982132062337c1be850108c208ac1c986e708063394289857d0b411b9e62d82132062337c1588ce9055e31bc0198461052e32fc0788cad20d20a5c65f81a50e8640f2115c0f10c521e0c37787110fee1b9a109c2af18de0a5c65f80f1056233a431481a5042608ac6568ce50ae6025c0fc87470dd61d6414246e78c8a0b6c08346e58ae6068c81242b1a0aa0ac428b835b0dca085c10a906318b60d6c65a82b305560a7c6378cc7197e00cc1a280f106021d9c3b486e70dd61d44387827705ae040a810c253204141be40487508dcb145c1ad8cb5034e070415982ab053e00a46378cc7197e0d1407883010ed21bac3878103057e0b5c66c8a75064e29da158c51706b632d40d38cad03461b940e082ab056201246638cd318b641b61a2905c8dcb32b40d1835b196a0ac4669903f0e860aac3728cc70eca0d14180506b8dca1d0c0fc46f58dea1f62833c8070e71409604b8403204a07ea831cce5196a176c2f58fdb19c633ac29686810ac9416e0e2805b18c91cf6375873ca08b15cc0fb503fa07a07dc62d8573045a339281ec09703e940d639d85a390121d121adc35b208a0d6c2d181a320c5168e81e81a70b4601240e0851319ca13448338ce906b640f481a8cc7034e0afc0e48cbf00d608e414b8c65195a334c04d833f0d52416c18145a3a07e31bc81e903119be419c67484610b464132834c6e50e160422833d03d206a331c14f9065857e32fa82fd05f0ea9418e11c8caca0c30b0c663505f8dca1d94180475b8dde1d6a82ec0970602416e0fa9059a0961d9282bc1a7038141561588cd2a08f184c67547f384fa29da1adcca306b633a481e9035198e0b0414f8cbe86b7328c81f8c6f207a40d466381a7058633643f98ce30a1a40c40e08cdf00921184826860f19d60d6c14046f9a0961be23f9d03d208e32fc81a8cc70586336414b8cd3034214940ed87f30d52339467585130c26166c2b7857d195a091c632809b203e1cec373874503f11fce81e9035198e19b427a81db0a4a1fcc2a7903f18de0edc82a903d165941562308cdf20a70e0c028851907391fce81e9035198e19b427a903f18de1f1c37387f30c92118466f905187060144827c519073d168e289903d19d6184c2d1504d98b6337c67284031629412e4038742a09315f42cd5047a07a40d41608cc6a07f40f40d3804d207e339428981c08eaf1cec4048756a08b090466c503fa07e410e62d816d190140fe81f8cad009a40f4818903d034e337c20181c1207a40d4663850d19c629ec0ed8239194540fe04b903f055e334a81ed03d19be14640dd90408dfb1eb437e504187060e7a81fc57303460aa414e82b3198e32fc67484fb0d5218a40fd87430dca1d943f8830305aa190a81ec21f18b608346568097044233942b981a3080600dc0fd90298e861b9481446fb8df640ee3fc8780a06b40c466f9035005201346378291055632fc67481a501e218a42309039821240cc3855037812e02ba81ad03119be069c0e082a905220aac15184f10a2631bc65f8ce919a633940788461034a18a435486470fe240ce3728755050940c60d380510a320702817c7d3205b1fe4398502b89fe00e40dc50298df202ba813c6eb0f82133a812c58f20471d0c40387cea0430344632459f8b3e134c2d1501f8346016c0e2501d8712337a80dc70120332054391501780ae14940e24ad995b62b6431f8acaa02b0c6c0dd81170579404e31785090c9d40461a687ff10021dca3c7c7e90f1d15b630b856b8ada13442b5500f83ae072c64b4e8d8342067c0d18e8ca01b0f6c1e6848487e30fc42f785ed1ed10fc679185e91e490fae1f8847907d5402e1c18515073d402636086dea00f127c0b05005893e058a801c7b10aa7203c3ce45518aa613042a85001901e1ec27ffc3f3080d3ff619c8b8488df11d423786b89ff70eb42124ff984ae0be27fbcc9d1962076c65b4ff58e46205438a4ff38942058a7f8c6b91fdf1ca40b2c7b91039056e0b2847d02b53fb628f85770b6d3fae24d82db0ce53fa60ca818c9fcf0c7c7ef4fe58bc6177c7c64fe38962122425e4fe1888e12fa7efc12302fd3f7622384069fb7339c67285e119693f6625884511fa93f5e25884471fab125425c4fd3834607da7e8c19f0369) (ReplayFast.packedGroup 6 0x8f46518ce718ca14a402d90470b3a13c4288850719be338c01e81d1036e0714831d0670e5907ee0fd8029195a0e74183828f05f2418c848872d100e1d0c84cc1c1192a067c1249097a07207da848c1c1192a067c8488ce30a0e167426d85650d12425667485030371418e0e08c95033e183c2ff8ce319ce42442bb872d100e1d0c0fb41fba0c602446568307038232540cf859f0c1e17fc6718ce70aee07ec3a387f90e624244849c039052631ba848c1c120ea3252837c19f0371418e6569063016a316a831c1c1192a0c1c0cf8035012e167c30785ff19c6339c27c9062a0d71cc43fc906ea0c715dc83181faa06715cc04b906b20154036292854e8c871aa4182439f8ae616421cec643038232540cf829519d2140c1498c6f007206e439987e10e221cb44038743035a4244651903303a2338c1468011004a03b407c810908c2337c1cf850b073a403429784ee873f134c1cf5091860e416e122823919ce42346565033852631bc0e08c95033e0a546748503007206e439688070e720c1c819905b0a5208fc673505b838232540cf823d20b540ce0e08c95033e40ca843c5dd210d0abe2ee82ae8fef0ec40134643852631bc14a8ce9038232540cf8503007206e439987e1060e0a3c66987110c8619ac39887f919d60da417681310fee41be3b483048fef070464a80390c7e042a321c62709c613540e08c95033e140c01c81b90e661f843fb86430d5233ac67286130b310c1e0d681c1192a067c65a83070396078c6518ce30a66072400c807100de41bc1468293052a13543188c6f19d2121401c850303721a4c39a85690f5a0edc806878519be42061be8461072141be65a81c1192a0c1c0e58ca3035a078c6718533039201ac632801d033e0a24149829518de33a401c850320de32b40dc82090e5a1cc427788070ff2141c3a1876921023392837c19f013607d4831c7470ff21cc40dc4307860e424465a830720c606b4128824d05e2339c66c8cd320de176c7ed85e519c633ac283904ca1171d1c3fc8731036541e600c828ca0c732d418381ad212a424c00c807100de01ac1468c65051e13543188cd3090a418c39688070e8641f4656824d21163364349907920dd425665a8307038232540cf85350a66339c671908b051e179427c8cad0366334c837872d19b2201c12c874318ca41f604d907ca1270c1c0d681c8a12332b4831872d100e1d0c83e809b211f319412e8ce7211b15dc7e9508b99c632d41838251049a339c66c85e5051e334c837d06306821cbc8378276a0fb070483f8c94860f0c1c403872d20c505d601a8c6f02ea316a831c1c1192a415414a8ce88b27143c0e08c95005200f42c95055833e140c0d94307994606b40e08c95033e0a4c147829518de334c6749055060e40ce8418caca043339c294857720c50c1e0e08c95033e334c01c81b10e621fe43e98503060e15fc2be903321110c1e0e08c95033e32d4669803903621cbc4048751060e316c0688c65014a082c810823704ae3364673834104ee1794671850720f90c1e0e08c95033e32d401c81b10e621fe43b487d30a06028c105821d19ca1aa4844825519b20d04183508999ca339c7ed90878ae21632810d021196941560e08c95033e32d4637803903621cc43fc87691946420c82a8caca10b07fc2cd50838e861ce40fb81f50992001c0e2505585e64152840c1c1192a067c8228cad05e60bc466c8cd306821aa418146eb8dd61cc283fc19f03e941f6129820b19b2086c669834104ee41ee2ed8598a0171cb40e08c95006a33640cf900b194606e40d88503039a33a46638295058a32fa83cc5db0ac941de29981a9038232540cf81b909e213fc281850519ca33a466f862f070613bc2ca85650ace19e4806806f0391402e83b8ce30a6606a439681c1192a00d40cf81b90a0614146748cdf0392003480550778e5a070464a803520eb067c27c81b8a0e701c40e45071809e402a34fc25d18c91a5e34b847b0d3d1f263fc87c8a0db068c1a0905ca0c7068c39c8743038a001c0fc50558c8e3362827c1a303e940fe3a3873d203d40e62bb8ce6a0671aa467246e38dc6002a3f8c2c319451e0614382f684270b0c02d8cd904260712387c70f0ff21da238fc0f105090ac60d081c5058a016c66c825318c9084e2948212852f147c2f2854a8453182c67541c1856233a41148cc7052e07040268c6f056233a40288cdf08c200a41148cc7052232fc0d280f120711bde40387548c8f0d0418044c7827e0d6e37b871e83830ac46748229198e070414bc629052d07061148cc703820a5e1488cbe83830a5c63781a501e240cc0e0421384aa339a0e0c2b119d2084c66981c119ca1aa427d829718de1fc4323846119be0e0c82741c1852e31bc1148cc7056233a40d385130382085c1488cad197e068c31480f1050a40fc3ac87f90e8d0abe2b8851f0b1a133c3e788070f790a5e11482a9198d08a61098cd3056233a41ad8cb5068a0a5c1578229098e140466f9031042e32b462d905d19a508a615782b119d20d6c65a8ceb045201440268cdf18de11848318ce30c160d6c65a82b119d208a40268c6f00a2337c230906319c6084c669837d00520abc289834520aa074c65185330ace0edc1c887810dd71bac834c7690601418e0f69055837629fa826c5330392159403780710d1a)) (q (ReplayFast.packedGroup 6 0x6dc65182bf198e14cc0e08c95033e00e481581b919ca140c674868904521592178c00519b205d465a821919a60d0437542bf800a336403890648563200c152c7b90e3908660028cd900e232fc10c82bf198d08660388cbf038232540cf82a518de00e407882a719d2140c31481b9050a1bdc39642138a0e15920fcc5090ac907d60d580a30432082a0bac071197e05d4674862903823254281819f03ea32b40db8ca3048607e4632809b03fa1d1c3fc87310eb2084a0dbc071197e00141628cd882eb070464a81b709e213fc27c8ce519c6183c0ba8299842241220bac00519b201c465f829918ca090c0ba4299800a0a640e08c95036e13e467184ff19ca02dc135909b20150a660028cd900e232fc122817483f308e41229039195907d60388cbf000a336411c8174836f33ac0db8ce30d021864284800519b201c465f85650a6605d20dbc1f519ca070464a81f9198e06dc01c82ad18dd07e60e08c95033e190c0f38cad211641120fac593036f01c465f81c1192a001466c819f03721cb4403874320b605d61628ca2800b05d40028cac82eb05d40e08c950476093465a81cb194500160ba81c1192a067c00287f90e8e426465a81cb1946096c12c9094800b05d40388cbf038232540cf87310f8206dc0fc82410492328c67381cd0aee14a4663800519d20a640fa8ce4800b067c314800503710a660e08c95033e0ac20fcc1b70eb21cc40ba81c1192a067c65a81df0396331c651825b04b2339c63290930e9a1db43ec81f919ca422414c8ce905630ab48158c6e8533070464a819f0d5240ac66982a518dd07e60388cbf038232540cf81f919d218a4109c1b900060a120fcc1c1192a067c0fac593037106de3ac8071197e070464a819f098a06dc38f8c6e836f070464a850319d214148388cde82eb070464a819f02ea328c126825b04b232b46738c6521261d1c3fc8731206505d60ba8cad0382325481984c10e5a3194403825f2041001600284ce82eb01c465f825519ce14a4158909f0e7101c60e08c95033e06dc6638071196a077c14c872d100e1ce40ba8ca303f233640fa8cad04a6084c63241f982ea328c0db906082eb05d466c82990e5a201c3a181c1192a067c126825b04b24254656417585321cb44038743038232540388cb5033e05d462d80d118ca09741278ce7195a15dc0fc417580e232d40db8cc70686070464a81df05321cb4397880710121d0c3a8827702ea32b484782990e5a201c3a1907c82eb05d403881ad04a23f6c14dc57d014608741054175836e331c0ba8cd90fe207d46568251038232540388cb503ea32b414c872f10121d440db8cc702ea33641a181df04ee176c6738fdb0bca15f46718507210907d60db8cc700e232d40e08c9503be067c14d82990e5a201c3a1908303ea328c04d869e8537070464a819f19ce15dc0fb87470ff21cc414cc1b7198e070464a8071196a077c8194175836e331c0e08c9500e232d40ef819f05e632b4819872d100e1d0c84b81b7198e070464a8071196a077c65690330e5a201c0cf825b2106328a038c071047632b40ba81c1192a09041238745194505d603881b7198e070464a81cd0482328a038d09d19b20c0c0db8cc7035a070464a81750532334c19f8a7705ae0b0c16c81e71316328c5818ce3094214cc0e4807100de121433d8cea82eb070464a830319b20a6c674850302ea06dc663819f18de0af401c82f1037232b439688070e86428453b82d5063e0b4c54289f712ea049c851c4a102c142860db8cc7038232540cf81cd1946090c632809b03e90a6e0db8cc7035a070464a829b0542334c19f8a7705ae0b0c16c81e71316328c5818ce30942058429981290391426e3408cea83f3025c0fc417599b242840ba8cd3213a426a0bac1b7198e070464a81cd1946079c671853320f20c0c0ba8ce52016183c2838567093a0a6c34c8363050141e60d6863120f20722850c30314e9427e403872d20654276640836d19d5426e0db8cc706060cfc572504789060582805c60f0a0e14cc2b247858942198434d41758382325427f81b7198e067c0e68ca30486319411c8cad0ae6026c0fc87470ff21cc40dc902b02e90c0e3c281b7198e0c0c3218cac873b14bc31886c10cf619a2181c1b7198e070464a8303073a328a181c1b7198e070464a8cd3033e090c1208c6519b2026c19f81f50e8e1d0c3fc88070e621d9480590470606316c01c822718de339435482a119d142566738c65212715dc8485033838232540cf90928f0b42546518785195a090481950958f0a32b40db8cc7038232541cec1cd073a091c3a2cc650983016c0cf8745038a130426481b3060e42423a2c19f0e721cec40388090e5a1d140d984c32121424e0d99055036213fc674859319c940ce0e08c95033e08941118ce52066316a3b5c7e10ed5424604d81f8a0ef14a42da5047836e331c0e08c95033e06e40d884f9039a338c83b8ca28f0b06dc6638643847208ec651839d858633620dbc1c1192a424c0db8ce50382325414a8ce90a060e740cf81b90e621fe43b48785195a0bc43218cd28f0b1cb44038743036e33940e08c95033e4112183d04b0e5907ee3d68784836f0e7418381b7044a084411382f9195a316c84c81c1192a00d40cf87470ff21cc414a9094836f07ec2be8307038232540cf8239047e) (ReplayFast.packedGroup 6 0x7c47fb4a7b823a0b240ee813e857f12dc15f480d94f6203253bc4b514ed2a0e3ce86728eab12d43aa4a818d9a172c3704a7f89621a845414a7b901e1ff253cd0a90cdd29de7f8817e93ef117431f8466845305fc114834c92eb08641a547a18bba1aaa3cec5530ff9023e53b8317150e29dc0478a850cb242f44fb84b70f3a066c54089750926427a3ceca81150e42f44fb808f150a124c25b84bd0f5e205440990a515121eec3bd87090f6e1ee440187b1101e1e743d0812314ee196453f8a7b08ba18fc231846708ee3fac3378673070e0e2407e83a112ea14ec1678a7902f2056c24f80a900e60f9c21490c181d609b485fc32f06dd42f6540808f150a124c2588a87097a1edc3dc88030f62203c3ce8a77032e196453f8a7b08ba18fc23184670ce63fac1c480fd059e25d453c8127093e057a85dc45d0712118a3aec8150eb942e63fe8672a16f174485750b5992a1fea859c3a3216320543d08476a15f199433384ee94ef29dc540509f897a1edc3dc8803213e3faa855ccd9069929de0478a85092612c453b82d50cb242aa856c4ad0fe142ae54384bd0f6e1ee44018673213f18fc53f47798ef61de2830c81b0f371fa43cd505f80f604fa7f7c4b7064a3fba7fac2e502b52a0e35c8ca3097929f619b818c811f2a040478a89150e1a847fa87af102a204c53e87f113ed29f682f9061150e3fd43d788151026023c54486a10daa2a0c0cb8a7c8973124422584b8a12f14cc2b35073889a01ec001505fa0e6425c0cb905ea12f425c82fc9f71502023c82f8a88a12f41cc84b8317213d42a623883c6a14f04540af50a58d421fc253ec4b50cba1ae435b831d0b5e29f4850c0cb031d427e19683729fdf1a847f78fdea13b124422684baa137120c821c32903191c8e3b78777102a1ee439187b7208605fa84cc7c102361eec0bf872b8ef61caa82fc32520bd425e1739072a12b0b1c3b0c8010ec1423e09d908b8f6642264008718a0fb16247e7465f8cc6197c277505f811e2a2483e905f0fe13fbe7f787f0857f0afc0bf5085901e2034357508385060bda83fc7770f721edc25e507d811e2a2425a84ad1fbe33a47fa50739502418653b808f151241843508a868433086440947f58ff21fd2830c08f1512316c82fc813102a1ebc7fa4fe9824e0ccc7f45021866606e2047c08f204229da82dc331031933a66748722a0170cdc3664ff59fc629fa632ce3b068a389253ac7b90f6d21fe7fa813a811f21fc4fb8661011e1b3c5438a83150209d42588451097e1edc3dc87eb20161b342d28c650be5023e43f89f70cc2023c0c3c33902cb172c365408f8cc221fc4fb8a75067a059454182811c66416c34a8699030e121482f82e9011d061e0c386c6a0bf0f3c1d68f41087a29f282dc4a1093a023e4ba8a7900f632ec046c08d001a023a53ad06106721b2a29cc55b0a7121fe82d8975023612dc33090730d9e2a0c5408fd908a21ebc40a87230f32417c53a831d10fe1b340be85a50bae12ac20a8a7ca0e7416c4ba811b0cc21b1c362831d20c2417c391881520cb1dbc169834ca0b7416c543506184ea172c541505f896e060c43f8a74a0b7128425b866102ca40cc54182751502114425f87b70f721fac174869b0a7631942fb50498b4a17d2819c6610d9e40ca821c46d097921fe05e8a7d10fb0cd42eb86cc8e7317442ea84ee82cb0594544866114ea0cd43668165151229d419a873910fa21fc17c857f0baa40e6325864d09dd40ce2e586c4a0431a7c53a500b866e29d2800c5bf0b8a13ba7edc4a102bd33a640a87ae82cb059453a471d891e117438e4ce79fc633961a48cd98f6e1ee43bb416582ca27dc53f8a81195a2a1a669c49d0ac21a7265fc1250252009a656c6a11fc61fc4651c7af192b2054409416582ca32540cb8a76992b2a0453f8fe30f5e20544098a8718df1a8462dc4b50cba0c8435c4165950e29fc350816518b6204c40a87af1fc62a020b2c1b912ea31bc53b865d031e1a8453f8739019629f40b2837306ea0a5411e82f482cb12d436a8a8115063f8c2d787b702ca1ada637c2d30642398c3428e3a98cb162453d4c5b896a0c7432e86b88fe312d432e83250d711f6610484ee8f83125425e47558d72204c40a876f06910436089810d004d1d162c986ac8e87203c4064739862229d2344c4a105d61a22398c45d0912119c394d0031fc51c7e25a86a103ee1ae4406880f102d1c76233813b0f3a203c38b46eb866a1b1a34fc6610da20cac36346898332190e093815e8b27400440645398cc2155427785bf0d89132e3dc8728860719cc178c7b70f72200a15fc34904531c8c10cc8150edd07de35086ac8373049c0c641b5807a06d20dbc2e1093604fa0bac5390a6e1212002c1a90a7241ca001c175196a01c465f81c1192a067c0db8ca30006338c0f190330e5a201c3a18755000a0a1400480f120fe0c0c637400582ea32d40e08c950006338c0f190330e5e20243a8872d100e1f6c3a181b71946001466c819f099a132c0fb8cad04a2339c2f285b5064209da001c1c1192a067c178800309e2142c0dc803d19bd000e17882bf198e08a4637821900050c0e656824f18ca0344821400380e232fc0e08c95033e164c14280030372140c181459380e232fc3148303855a33a210cc175196a001466c821919a60d0482f422985e2))) (q (q (ReplayFast.packedGroup 6 0xa041e882731e75373657f8b0108a2122425d87b10aa612f424f87b50fce2c1457c85891eca45d423183871b9a0fb48c2c3ad08ad45d625e863505d245d27b2c53b0bee09cc0474dcd96022c1457c85890b3e2bfc244845109761ec42a991831b9a3d947e1512f85d212f27b2caff091212f47b286850d02401e89790069ecb2bfc5808451000612f445382e9093e45d4803855f0ab2023c1408129039209cc7b281d91db1437e31f8489097a12ec84387b301fa1eac0ad82cf21bd460e08a84bca3030ba40ad517f88fe109a8a1c07b228545f65418466a2f71bc429e87a4a2f3012c1cd51738f2a154c3a19172a2ef028405a513f88a644fa8b9c46715ca03f48b951758d2e1a6c33086dca2e705e457c80a90b1245c620484a90d5544be24e848109060fb4897869aa2df1dac376516d823645ae05e87eea2d30ce436351679032047423b51658f361c9a653c635194d458e35086b6a2c311d4339515f88fe1a728aec4ab080d456e25486b6a2b312b435c5157840e0be28aac71522a7406464a90ada15a3f7a8a8c57109e615342c787ad0f8d453e35086550d6d45363f890b51fd50ac689c82b121a5452e0be84ad0d550d6e1ad881ea29344e41588feaa1df123c22e811b096e19647f587fb0ffa42c42a983a121de118a8a3c325225a1fc28a2c7670601450e24a854107920f1c23984710272118433751418caa1ae2869c2db21a544fe1d68420a27b0e24894513b8ca2198489d513387420eb4899513b94fe2c1a897c635225d44e608e82db027d44de32a8a7ea26b0e8c2095133a2062bea898c045073144be1c38462a25b20742658182a25740643d790e2a25318fc893cfe32007400c2315125a032060a891c5530f62438a890c7b10975447e0958026a23b195488dc6a10d7144662c485f2a22f14ec34d51158a2a0e6a883c79d08c542e6247863f08ce1c742a984752171440e1f98412a13b12ac209509189f23f42843c63f0976400c233507f825603ea82ec6f10f49070603881c1056d4116285839a9fc33f843374dcd96022c1457c859f0b123732815c6e30e15405e31f8feaa01f0bc425d4fe188e20f0a53dd0190f5e12ea40ac3f30821203e18e8a7e90130eb41f3480785ae440a400c6350d551ffe03384848ff30b5c53d45398d9e14e23f7c4b3220d1fa62588fe08f8312843e047e3896241fa391c4b10e451f860d1905c8fb712c484e41b58a0a06d23e8c4f3210d1f360d090908f87075480747bf83ba405a3dec1a320891ee60cf902a830312dc0c04285834a0a120e2c1a1038907f60d181fc871f0df41c7439186fa0e421c9c37d072506ce0cf81b2882712cc209446788ba119a231c45d08c512fe25884be8d7312d435c417d896e05f20c1c4b703051aee25a86ba8d6f12d435b46bf896a1afa20cc4b30831105e2598416882312cc2084415896610520d8c19f03611c863dc87208dd31fe437447a390121e8a3bfc8090efd1d9e40487668e1b2024386472f90121cba3d6c8090fa11c1e3f4870688ef200423b47ab90021ffa3c4c80f0f111e5640787948c572054315478b902a1e2a3b6c76d0fc51ea63b687cc8f0f1db43c343ab8f5a0eaa388c7e10e21133e40384ce8dc7201c37147a7900e1f6a315c7ef0c55133e3de84ce8f4b1f0c26747a38f7e133a257c7ab095d1e2e3d384ae8f131ea425744778f4611da390c7a508ed0eae3c583aa8de71e241d5416b8e4205aa005c6f300151bb6376800a8dd31ba400544b9896212e2889c12302ff12dc0bf5111892a12ee25884baa0f306540dc46bd896a1af27f5c6591fd53f9e25b8fe6a0b7065c82d45378a6e41e2849c1a321250e5e1c18396839306a40e4439987060e621cdc38307350ed61c283b4841706ac105428d835a0a32887c6650c650a6e0d5829a9317009c086812502b912f64c5808f05ae12f238cc40315f112f657f898b011e01e424a84b1097a1ecc4008719023a04fa826c31d02c93d967b2904d08c23b7c7ae81cf20623aa21e2c3890789443622285891f85442e09f910980f2023a883c17d0956104a882c3f30809440e08e8fd5892a12c409f908b1fa9440624a8fe321ff131c3dd50fd8ac21a5287dd0b50ce543e601f8084a1ef142432790f589ba1592572c31115c943ce0af815b090601cc34d853b079143c633086eaa1df0e1c1f450ed87a61212875c2730be943a62868566a1cf198436786eaa19b0f241c48af88f83198417485398d321a7432585388f6f12c43e087b70f661ee440088030e32126c171807f0a8e4332872c12714f9438e25884bca1c30b6486fc6590ce5437609f82b10ce9436e25b811b02fd086610c834c8f1b20043c64137a11604da866d0cd027d204e40a84b510261ae2867c5cb219d1d663fc8758a1b30bc433a50d785d21a5a86ac2d921a7196433a50d181521022867c3390d91119622e8464845312dc11450cd88ea19d2865c3a3078d432605e8afaa18f198459b50c585a209c41a650c38cc21a62378c00b0f5a1bc284cc4b7213142f608d813aa153072c710509f80f204fa7efc4b7064a3f7a653c45d01fa119a3bdc0eb0e131dec3844705a1121c1264cccef193207446534799902a1e620a0c07900fa263209bc14108da04da7fbcc950fc93fc63dd8779069d1f9e3f487e6951311f42418698950f1dbc1a64a859db6) (ReplayFast.packedGroup 6 0x32b4877899c961f1a7c5754b05941e2c3c6568b108a73046c29c8ae9065e175c365482b8906064a3dbc35b22ea20ac3db898d1326266c2a08fe30c7e43223dbc35b160a2c2c3db808e960b12f41ad81971fc61ecc3d5878d21122c148c08a0e960b11448a1482b897a065c8cd899312c626647f187af2032325487790ad133920a61c48a108a4f2c14180435b86b612748ba84bd0a4e26545938b351666065c31f8a1702363cc2293d17506b612741db919b105220ac4c9899b13323f8c31f912908a21ecc3da90870f561f9c01d8526a303114408d91809fbf3fac8a687fb095a40647ef51958ec61d842659187903242b28c1cc9520322d048569196a25f0bc47f5435b86b644ba861c6d1218544be5938451225e023a8c0c08f0f4701e41718fd486b70d6c4cd919b16690d6e25e9175076e0d6c4ca81970f46258a293c08f04e6150c2fa866f0bee15c429386530b12161c885c7a503f60e3a3d1c82b105212f4656899d0f462664877c69f13111e8e0918fe30f661eac3d790190f6212c422e863f225219648ca866f216202f405d84f70a7a1bcc8c086a30d4a1e8a863c24b083d3cc604780790e3a0b8c40182a5027d22e635086550d5619bc2ee86b68e3b0b8c2a186768e2f02f48c3841486b712f48ba910b1e62466c45a88b9032e047450b835b0e2e1c745994717897a065c50b808f05ae1c5c2248b168e2f3d9c1ad811d22120edc668813f07c61c5c34e9183218d0d6e08e86350c7e2ccc34c8661011e2cdc03c82d7214a0d6c09f4f31a2ea12f41b6835d233622d445c8197023a285c7988b370da22ccc31f871d85b6452438e8feb00e601dc07f87fb0ffa43bc80c87950e8610a48ce8b169e63176c35090a5064a3fbc8a3881709561e542cf8b170892162420480d11e6146762c486b10d5612b4254817d08120c0404980bb22dd466e2289199a246023a8cbc197143546560be84ad2301464e0cb8a1ea323082417c518f817a03928c6c2d7011d462e2308f1ea3071a848c0c7430aa6118c23386ad0d5600ec18085890b0e1da481d838ea2eb45d44c98495164d45d624784891329442e167917513262c9c7ec81970f662854844811b221545d68ba82cf2302023c401914b14ea18fc7f1899500f245228c0c08f21ab150c86a5175859e0b9c59989991656065c50d811b221244028a5c99b166a047403c9100a27741bc89ac7870e6d44be4c98b27224701e440350df8a220e6a866c0bd2269412609190a50cba11dc40c4b07a1be05f2582d0270ed12c0e53a90e295ff02f46b04afd875a107a57cc47b0906057257bc04b07312836241815e897b460c25e48aba246119a453c193114b02fc06280268e33151c86a44bda092229438c8af715fe2bf42448b0515f210fc1c484bb0f5e1ec464a8553097a118a29cc3a322d512f625e88a7115618fc58184a105d2057c29c8127160e42945065049897a065457f8afd09121c6457b8fe3160a4124581863f225211742588a0d21920ee432c87af024642c2864c7b30f5619643374a7980fa151c53c45398cc214e2824caff15fa229489784bd032a2834244913b097a128445388ab0a7232b45834f658cc21b126e6c47909020582580c65d2235229625e811511492bee05b80d52092109a452caff0e322bdc580844b15fa122425d87b30f1a2294039808f0a8a4332452caff16021c6457b844b15fa122425d87b30f1a023c140854504e601f41e48c6b197632dc23086e10d0232e238cc4bd022a2c1457f88a5011e2bf42448af9088e1c64581863f09761ecc3d590e08e331c6425e8dcd15fa2be422380830102127c2b090c908a62bec1f984bd160a452c50681271ec9452e24484bb0f5e1e6480c913b195a048c05e8b0703061054367831d0b4a1b2a864c4bd15f2111c047849f21920f9c818904109a2072457250c9897a127c2408f6585d2057a572ce711bfa07446f14719897a373457e8af9088e2c140418073093e12240ca8153097628343d787b10f7640643cc87430e123d948648b030c7e44a41c38ae507ce114c57d83f3017a104c07284730e32452a572c55d20ae2b948b9c2b520260af2864c48909761eec38487b10e86154c25e8073093e158489d8cd30d361b3c31a8b0708c61a841c386ab07ce1c6422990c901c944ee330913b064a2c1a883c79b0f69437e2398412a00f10b440a4dcd897a2bf45829007022a1224883842921be2c0c6e684baa20f12f424f815d090212241f78561160618fc25e849f02b6057416784810cb20fa43398387220d44ce08a9180a00f12f424f8489032a283457c844709761ebc3d987990f56460c6e68b030c7e44a41c38f6507d20fb4229853b15f619bc05e83f308e2104a7b2c3ad219244ca6e6c7b10aa612f42b082e9200d229657f8afd09122c0422888a51b9a2c0c25d87b1160a18fc8b94dcd95fe2c0422884bd093e122458284bb0f621ed43ca87430fce460c57c85891eca45d435886ab05fe12a4204898b815205e2454c1291315229657f8afd160211446e68b03091212ec3d987ab0f621d0c45488a5160a18fc8948af90b120e2c35586b10d461a9418086590ed219bc29e9026a313105c20a8473230f12ac0be4dcd95fe2c04228848909761ed43f387b10e8612f424f8b0515f2167c2c48f6522ea1aac3508b070cc237340a38485011e)) (q (ReplayFast.packedGroup 6 0x415a95bcff11fc54ad63148284a567078c04752ada55a41ba958c50d255f010c82b52ad8e5a1bdc14252ab8c1e0a02940c2030402071c94081c8a5531d9482587bca54f14cc95152a58a6a0722917c3f30d4248ba951c60b04254a861f18088a53f4a147e9529d87ba02320e3c4df038e009a94dc06501094a6629981c8a52f01940308264a52b02c40135293a1260c1c83746e589fa1b92948c533251f01940e4528d8ae607f286ec11b21b94a2e39b86f50b19408e8119092a34315dc8d052898ae2163a943c40f1fd94a163a4876b06014a0e8319272973f12445cf5281803a13ba93fc3251441015e02b9266a4fb026c0fe527b82a6067293cc57703f947c627c85e50a3e47c40d952778bca49d628f854ca4e7016c933527184fe1b5a937d04b211949b602d81c4a4d71cf40e25269814201ac06652678a520712932c5db2471498e1db8454a4c3016c29281c4a4bf1db405e85b6a4bb10ec2238ab6a4b71cec2d187bca4b3122425d5257838a153492ac7a90e81494e18381fca4a3048c19291950599493e250869ca49b078c0f48cb0a4971274250808aa39305148e45249805e3f42923c4ff24824916817858ea487147c27c91f1248300d47e8523f87b2414a91ec19b02f148ee1d18433082548e62bd8598a46f0304053518f8862463a91ac5070a1e1a52919c491086612ea918c49109750abe27982aea45f10e42d7881b0d6e11ac23884bb220e104240dc81b103a1e6c53a841108d212ea7b1c0450a160f741cd4f619ec63c842f58f608b3b15f428982170b3939f67418e2f0bd639f2916c28d057548ae9158eab1d2e076464b522ba45607340f28ca4a45733240e78ee09d1f1f9c3da4c9d993a078c0eb81ef1919327674781e903a23272747ce8f191d48a66418dff039e3792913c2bd01ee0a32912c5f90425006e00d801d215d488e28990569a0700e401e80351a0548863b4902d20dd487e38487baa43b0b6486c521b81a2037c53d817c9d1f077474750d98926150c86c90e2a43314bc3345217888e11444e952158926438a909c4450975031e06380c1004d484606a8d68a41f01cc8f6520d892a113403d84bb211644e2905c7cb0a99482622a92078c4a107430f52058926480e87c90e2a05700b486d8183094e05a40b3805508ee04241bf902aa40306840d282c8a37b46f43d851ff8bae1b228fec49b027547ee2548410a3f303546be51c58d4219cc85a86b6a2eb11248ba50b78d8e42dc36447a5889a4712252c4a507e60fd485887a500b20eaa8fbc49521c547d61868374a3e73f448f8c54d23df1ea439b51ed88fa12041f647b78f6e444a8f5c4f91fa2418c0e251e984ae064a8f3c65d14fd479632e82c6a3c744d41c751e18256410a8efc12b03190c0e18190e2a3bb107422b51db885a47661f98414a3af07fc17a511f825a447a8eac32706e9474e1968190a16712cc8594a838c7e2a0a8e8c5cb0c3d46ce18591b2a39f0e24541ca8308c5473619786caa3970cbc1ba487f824621fc88951c981ea04ba8e1c4932385471e0279040a38b01ec7ea4ca38d7a328c25d51c3891a126c4ed51c187be0f3c24245318a6214bc24251bfa37e10824efc9df092a30ba8dfc25f083d46f63ca8408a377068c0da519fa33e12ea8dcc11d027511961c48464a1f71a8487d86b8a36f403c33951b58136413a8d9c327236307fc17c51af840a13ba8d6c48d0c7e45f28d5c65d212b425440c51a999ea317c06d8d54a34f114425f51a5863e468e3f18348a25f44bc8714cd38ac20b9c669869708fe19341f78b3b07cd468682581fca33f204c3d7519d8c7e19ca8cbc49d0ac20f9a8c6c6610d8d002e3c3800aa307029401351818196109a8bac5890811427e171909ea2973f8c87cd1530f5d2cfe03290f89677011482045398a2e193a1adc35b097a065c29c8993132a266c59d89628a730d6c29c84bd032e2cfc5938b35142e2cdc59986a10c7e453259fc35b0a7212f40cb8b3f142a460c50e4b3f86b614e48ba8b3f165a2cac597865923012cfe8c18b3f05b6452c0475183897a3f8c3d787b323061eac80b435b8a7212f41ad9197132e1b4c8c68988a32f065c8ce8a17142a28747989196a33b4674598919315d946768ce8b2923262baa8cec11b011e01e416b9100a3271b4c8c6c32b2287172c3644f31a02e0bc47f14539897a065c29c89931e62265259dccad13392c1603e80e88a730d6c8ba853916762c12893c7bb0e1203a2582c4bd032e450c8c684bd224e12f40cb90c9160933a61868ce899a71b546694b3b8a7212f40cb917506b62cec50b8a1d2326286432e8a7f0daa0c74505827d061a466e1738370967714e48ba8b3b231b2cb45938b2f0cba46061928a7e967714e425e917506b62cec893cb3115da1b5418682e719d309f459e4b3b893a0d6c25e8b3b0daa15848cc842905ce334c34b847f0c6a0f9c1c39126967b0c9c1b84b3b967a32b459d4539897a065c1ad8ce90a72450e50b8a0f2193113403d8807011d14e625e869f15d612f434f853915ce11345764539897a1a7c368866115ce2bb47f187af20321e6429c4ce98da21a7c33082e719a62bba3dbcce91fc50d6e3db84bd22ea26545938b3506b62c340cb8a17023601ec25e90ef1666432459b90a5103242248c6813ea1df18fc8a450c98d3e2bb2798c99b12c6) (ReplayFast.packedGroup 6 0x42f619586c88f4742f408e84470f46281a85ec493225e047431f84470f4627fa386cc952149119e22e846708c642c4078838d00be14ac081870d0de53f5e7eb90bd135e124c8c9920313e942f67eb90bd262e4c6631f89a6a62f42f47eb849321c6124c3d987ab21c225da85ecfd70926464c87187af192a42948d9899c9faf124c7eb92030f661eac7f587b32112048c85e863f13ba048c8c992f1a13e2b8a85ec49305b61ecc84490bd0c56196409187af0eba480480c84b120560c748e587b321122b3e84f8acea3971b4c8a15001a0020592860c59509dd416e197816497d308fc17c4ad98da60cac1b94aa984fa0dba4eed09f1535271e36991ca92db09f41ba477b88a64bc2095c77b0256250c5e28447092612ec3d987ab179e25b45544943822a0654093818b062e0b947fa923d0c86018401f8849893e0222095c77b02562f144dd8bbf1e622f3a095c12b109227945f8849b05b6196461e927f1859212642489dd241a2fa2424c4931092400c31f920d13d921265fb8f31138d04ae09589e5185a196416d8849263630f2424c65905b60c5c24d8943128e065c0bc8c3d0c7e2a0c7f583870ff632544248c3d0cd61b5c61f911d063a0dd413c8b309093065c198905b23be063c23e8481090604b405086cd004e4774424412ba18204ac4ee866b088e448c56c5295a52a0632860c12b0c7e27b4223912315b504ae09590c0a52b063c050921ca18343044ee412b825627b4860cfeb100629d47eb4849807e0fa2095c493032e438c89487b1070e154c4fb80fd218204b4095849321c61ecc3d5831702f2124c32c8feb0cde2124425853b23da265c01f9294a1831ecc3d587af192a065c0c6905b063a44747f589ee8ef71dec8608bcea30b0fb48c283ea8e1f1c3c08153138d42467a860c77b12da1dec5e2849321c61ecc3d58aa9a1c22aa24b6c63f177d1fe618d84bc8ef71fe44b6877b14c64304249880314ea4c4a7fac19b022a3fd2860c49314ba18fc8708a0295970194044477b862e045491e819b05ca19ac56586d706f209b43bd8c3f214a30b440c848d0c7e1eac8708ad08ef704540ad80730152124c87187bb088e1dea565d31515962e1a33bc7430aa6123431f8463262e19da801c43f0712400c25d4acb89260c5c08a923d03360b940ad80730152438c3dd8709088e43024b6cacb263225b2181c65506054c6653187f90936438c3d987ab2112280c171849b213e11d4339863f14b92b2e5659318a643108c21383ad08b54c7e287931da4721b3298cc9e526321fe298dc0fd235a30b298cc49b185a43bc03c8ad086e309e41b8531787f21aaa565cacb0ff14c3e16d90bc9597124c87187b321124c3c4ee811b213e2b2a987d30f1e62265c97f89aaa61f3cc498747f9987a29ac3fc89ed240a311c5c8931586560c3417c819b022a0b94506836f047e1b323fccc3d1fae1ebc3d9875d0f5642242498659240a434c6238b91061a0cac17b82830ff22b6a989c44709754c460d382b4a61f279490289eea61b42f4985d08b23ed4c261908a30a60b09bc0474805863e046c17091491fd61fec40290190ef24c12983c11b05c21d8c3ae82a509961dbc0db9305830603541a6487f823a04ec43f8715095a32543f848138caa0c8c1a682290ede12b440950dba28212b486d530389360b8433a530188063cd286ec49b21b9203640686aaa5ff0cd4189c31323614bf6059831b022e05e297dc385090922a623e88a89ebf3d7c7b884031a554be614392f4a5ef134c26d8568a5eb049407d4a0d88f628320e3c1c7039136f67ba8dbd08c23d7a979c3ef07d22a0628590408f13018401f80888dd70cd454086ea8cef11743c446718ce211ac33b52f18b9a2bf2977c2bd056a18bc14652ed8186109a43ac87510ee009a975c12901020572974c333031d4b9e2c48a18a4ff0e24541521d825a03d401351f183c647c27b0c65924390fc61f88f60a38b19548e2509f8936427a8a4c49b229144f6248913c8e3b126c38e42b189360ac28a3c123228d1f0636787c0838f06a40e3524d864249fa912c1e7249944e60f0924893bf470c4ef5129891244a2869c49b21a518ae24d913888bf117c31546f386fe1bca1d5c37f075547262969224836b018c8e4419f833e06d2970c12725c1443e144910ea3f716bc8fd86baa5cb1ed4971c7e70bed4b860cc9042a003199480086c8886710cc1d184108c87065432152df857a0ad4317864ea4770fcc91d52dd870a128496dc66109093196632833f06823882861c6d506f122fe7dd88be9f97150c7e54fbb915a162445e4fb985ca0dba77bc63f1f9d3b6e40b87430d553a6618e836e993b0c541bc4c99993a32640ee81e91d313b2e17584a121853a5e08a817899df3ee479c85e11f7532766778ef7039e3b2a3e1cc9d1db61f0c74b81e119494b6623a817e9db7327465b8ea5039e3b6a8cbc383070a465a96bc8f1071223d296ac2e123f94b4e3678f64a5a348e4362511988924462404c4531011421e2499086a59f29ec0c152cd817a060a84cc4ad21314b2e0cd835aa5930c9c14d52c7801a005c05a52c580964b0e28890408b8f2eac2218ba08b87171c2e184eea14f0b9485352c1835a06ac17d52518cba49423dfc03d1fa106860d087bea57f47bc2a552bd8fc60d32911c04924454aee28692b98092)))) (q (q (q (ReplayFast.packedGroup 6 0xb1c86d876301fa0a948fe50dd803e2f245a6831111f223dc335831d064a2f2c17b86eb05f20a2423d847f0cce082427790db01fa42e45de50db8cb22f2424d866b177a43bc541927f00e60e1c5d083ed0a1a0bb48b950bf8c7e2ef239fd2ff09791bc6378873ea0570b8408d849b096e195419186a10d7242d440c881d0ff61c542658673036e04ec31f902aa16b406464a90daa12b2d341918b8ca0db01fc09f504582ea07227e6c4d709be159259ec4d11679212626f84e90cd24bea270c3ed0c1a0fa21acc4d909c2159200fc359033619ac18b801f05ca0dcc1bc8115247a3fd40cd82e5064e21227b9c21f2575007e18b8359033619ac08a82e51fea48f47b9831706b2007c33586d71f9a066c1728aa89fbf109c30384209f9b0c9c5c5401f86b20b9418b8359033619ac08a8ff5247a007c36b8f73a62a42fc424c03f10923dcc10f836520ae4c5c15c4849807e0064092884902bd3dce96f93170569007e18b8359022a007c1938f728e1f07dc0b3870e803f1b4c1ac8317022a066c00f82b905062aa418e8fdf0c7e3f327efc35903360c5c08a801f05722aa418e82831f9a12345c68a95223a42d48704fcd8cb230cc564911d05b2048c84a401f86b204547fa8317247a00fc0cd866b0c6a007c1b78aed01622df42468fcd0aa6118c1c488dd11b22d6c24f92eb02be04940134fcd863a1ff440b911d21c22b5a00fcff5022a48f401f827f06ca02d496f82b5003e4c5a7d2c2110b3d3dce0cd836f02b648f49a782f88d8b17f43624f6f80f6322a1acc35913d20cf40bd87a306b2368456a4f69a32a0c941634f1d80f2437276dc3e30ad539b609a8c889ca7489c15b4dd5834e06ac11749f793d23f7c6224647864a2e321acc3590c7e191c2c489db1592150c08d93310e36112413992e28f3b0f5c8224367891a27da1acc35902de191c2c483671d0a0d6407e86470f3a0d9c2ed859f25fe37523ced1c316fa26a454a89f70f3a1c726eac5db0cd61b5c745436786b2191c2c485db0cd64ca487b8317055a0d9c19783590c8e162433585db265243dc18b82ad05420bdc4d48a950a860b8c7b443678bb619ac36b83731f9a0c742a1836715ad351e01e8505072207ec39a8fd097d315f42cc4b3d89b61662323c33d02f61e8a1f8cc8b242238ca1b6c06101090d9e3508eda86bf0d7c72143658a2e087c95c435f9b3e04d46424359a66e0cf40bd87a30b12191c1ac836506d60d7c1aa83671ca63f3c7cd8f4f1f4a167c1b6822d042e351c8368f1c86db3e6c6ea93411da50d961ac833d02f61e8c2c4933706ca0c5c1b682bd07e214de110859e86db0c5c15e836d07e33f3c59e8f7086db19ac28985992472136c109933f1ed50d961ac8647067a05ec3d18589266e0d941ae836d07e24cfc29b4b3d8c7e4d4c4ed45379ede3c9431f827315910fc633586d70b3e4bfc2cf866b0dae0af415c82170a2648e4366853704c50d66323831706b20d5414a914886b319ac18b93372652191c19e817b0f4616241f88f71167a0d647d18e6d268e2fa43644e6d8cd64ca47b94b3d9ee20c5c59e920a87e319ac18b93372652191c19e817b0f46162436b835d06da39b417b9013267e0fc2736c33d266e05ec3d186470cd61b5c1b693290b1243dc90583f187e239b47b6c5d708ad39b67928f690bca3db2323c33d02f61e8c2c4933726724d147298e8b1ca64d14742836102f20d5c1b48e53268a167c962822d0c8d394e31f89db159236862a180790561191e7298e611bd636847368e31007214149108646a68b19ac9948e87052a0c5c1ab914985ee452299cc33d02f61e8c2c4933726720c5c9a25339a66e19ac36b933926a20c34195817905f20dbc051820f016a012415e5351a66e0cf40bd87a30b1219ac36b933926a226a4742863f1c864d4e1718ac8a6a3167c18c8179268642fa99cc66b266e1b5c19e817b0f46162418b817926524d2c9a8832b05ee0be41b79013041e276411f803f0d9a11ec8c29338a6a326a433593290b120b6c721534f807e4d3610789d8a673116c99c534b8a2a4d260259040a6534cf4994534180720c043b4902d26814d1e16d832513d53dce2c4920b1ee13dae7938f730bca3daa9a2c37902f24d0c7434edb9db644729a1c2270b3d452631a89a9152a01e48a4520ba41626a29a0c27303614cfe16d82d913014cf626a84e30b314cee13c836ea67311247395337867a05ec2ed87a2a66b01e44ff49f5a40a27d2999c42d09754cbe192887ea647203433949d9814602d23d1c7a313b2299c4b59323230f452403c8a0093b31e8c0959187265e464c4f589e904fa0c9c3509147016e02f44ec85cd04ce07fc4ca470f860200ec387532fa65e464c16d849b024619646228325232a1c9416587ab2112434c09f81dd15a94cbe8c98123265e42943508819229a422431f9331a13e2b22997cad7093601e48778c32a653143c3275187a6522e2a392c725230d4cb616d86590f561d847f582c70c6a0a0c15c5329a65226a21d9c3b3084d4cae31f8b7ca653126c5be90ef264f01e454a532586aa3952991c63f14b54c6e0ff826281c71c1c071520b85c62a521d5d2ed084a0326064802680b3148c02c83ab24154c5e26a828c9faf187c2e684548f4704ac7eb87a30926111c25d89710f661eac897d12f21c22582897c63f12d1) (ReplayFast.packedGroup 6 0x1ebc3cc901902fa20bc41989a3134a16249a983f3024645ac38b84ad02d2059c20483a9074e16a435580ad0c6e18f482e417d8926114425d87b32112046c84f87ab0f621d0c3d78799203205f405e8a9082fb046c0be84ad11a21aac2c48b6522da1c5c23887a091a3046c0be816702d218fc31b863d16e245b438b837f07520e9c2d488d126ad4d662398416a6af417403b862a8f431e84337535580f603a29a9c43b09761ebc80c879907e602f45834c038876300a9a8c55707d5306e9028c1a99c7338c76081cf1dd94d1e0e185a504c9455e8ab8026a68b04ac5d65341864a2d5299ccded0396381a99bc02f09fe3f42998d3311c9144560279114a66338cc1a28e548fab0c143b587d4a6571db43a05007874648c43d78799200d4c8e00f8abaa5f3043c97c531782460c7c0c153078e5e3f4297dce8f0be94bae0ea8056a5c70cfc1a18e22a5ab39e43618e58a59b319472552bb835a06ac17a52b9848e1b3293fc3350d91489e133922180d60722908c1e91bd9482e350878aa39f045418b923c9007473c4015201892605ec3d18589088a12ec80d87b0a39f29d490a51b7863a0bfc1b7519d8caa1a848ce435f8b3e0d7a8d6cf3116cd4676541914907fa4c8a8bec48d233905fe31f817e8e33125c38c5035891a18fc8704c398c7e40aa409d03503f9017661c805d22f60b7c02e8c3922f609bc0918812a2f7481456a50dd863e048c1144c3998720174842c01f182930e602e8493210a196416a831f0fc60d3486e8fe318714376091831f05aa1ebc3d9875d0f560b2c33a81d715c5421616a866b210a0c7c19e917d0dd60cd48bd82ff066a045486e517d892601743f1834d04de2a6a86ed2ff15f205e417c803f13b1421618f805d05aa421419a90dd22f70c4472550dd85fe124c17b82830ec5421624989af0cb2048c45a89db8f66438a421c843030101764ed90db103a29d490a805d21b620641918655023622d24edc75713b604c402ec05d003e301a3abc49321c61eec3bc87b30f561ebc3ae90190cb20b5418f81230ec645947f382cb0cea0d340c1863702ce016c29281d7050a1d5c0e249dba1ba421402e89daa10b007c8428c06a1bb1d7c8bd805d21b945ee8bd875f00ba269a3afc49321c61ecc08d875ea2f7007c5b446ed80761bb225bc7790695017631f848d08ba12dc32c82d5063e048c8158a83235a1fec1be803b20321d748588fe70306480402e470b8e16040a262c285098a41ba8b9c50520dd45c613a834c96070c3c8eb47638cb2048c1638b030ec545968158b03100545862da914d8eda1cda8a4c493236d440e23691608f1f173430f417f888205fa3afc659063e22d23aac2df04de0d32390c42d22051c3e18f870e8cef124c16a91a48ce709d488c4367871219ca0bfc3890a821e3a00fc01f16fa007c8a48676803f007c3aa817e803f007c16a867702fe007c18f836708860e24390833522991c86091831f0ebe1d8c3ae879509961dbc8898183069a12ac379c0d1080d0d9e19a86f282ff19dc00f817f02620d9c8a48b7c86cf0c7c16a8659091a473c1b34673891a118a1b3c1230cb212dc24686730ff61ff480c875d0aa60d9c0c146f382460c7c32c84b708ba123431f914d0ec61d7426587210ede1fec0c183490cea02f405d83050a461d9c379514d8246196416390838622420a8a4d2ff164d35de6948cbb019e35da3aac63f171519de00f8659063e19dc3aa8c450c7e30ca3aac2d522921a8486d8755102e207c35487950ef23fbc8a3834d0956034406c8408a293048c40990d184de2b5233bc01f21a219dc2468c32a1a3007c16a801f0cee11b4246881304de2b223cfc0bd07e61e7a808c26f15a11c3e09192cc8cef0b5418f86590ce640443d5826f0e4a2b5a233c21513b10d9e16582c7017a119a00fc01f21a2007c5e4817f026212dc5e586a1214a205c2a98743177a123431f867706ce1c3c23150d18e7e2d323c7c4970f1d43361f980bd21993f86118822f0b0643423cfc18322ca43323c7c4630f3e154c3c787fd1fc119c62a18670a023404433951438636262287bc4311ffd1b8e05d86e2a1bb264c97f89e2a1b70c8c88e50cd8862104a85fc44307e6433285ac33522851fde1c287f6a0371e543a1917097ef09d45fb48458ee60d321d5c3ad0755210e80d80e6854b1a845aa417f854a27a415288451086007c4dc84b72386276c22e863f0cb20b5418f81230ce645f454187fb00764064858817f0306017602e816702d21bb63768711020540ae32c82d50ce527de29f917a916b0b843d590890ec2434c7f592d5036e0b1c165862901e240aa43fc0e11cb120161378ad6882311c420842a5854a0b8408d831f100a196445a831110fe0cd417b8283260e0b1a43fc65905c2046c24d8c4513ee42d47b4919510fe1fec38a862901e20b2c86981b720570a143ab81a0916b2e2c402c2a5063e007c0bd866b100a22d40ff92ff0db6067470e81a32056421461948b586220b8408d88b50cb240ac59b833505ee0a0c163875d0ff63fac31f8b26900b0a949958804a10b18fc40246ad857a143c96f46658c7e1ab215fc349057e1dc42569084854b007c15282e3154d0a9608d801f17922d3486e82a517961a8485f914c854b0c4432c88f911ee19ac19a86eb05ee0be423d847f0cca199c141820909de)) (q (ReplayFast.packedGroup 6 0x372a6d2d3791d66369401c803d1b7d36966d2803b1d593ace771906f1d6636949168eac9dc71cb439a87a703f60e3c7c08f031dc63df42ef857720ed4de66e08eb11efe3e549bbc039245b11841c94021807e14bc95882810c6219a419a8581004202242b480190a1248b2010c63100424d8c29e46318c5a18c415d537582b20f94046410781e2041a9b9c69307be15aa9b8c50300723f423a0c7410e9a4dbe0e2800703f946e616991b8a6db048c0c1536b8a1615a282fc49920bd1fde24f87f7004e02041f450a1865a4282853c48108f2429a7b4c65d1ed10e4e083878307254da60e781e11db94d9e9b0918508b54d9666b83bf1f054d8e011801501690086010801301694d8624e845aa6bf1cbc0cf52478806491a9aecb3d04252c161938b04a6b7150c54951bd87e610b42c491bd097d4d4e3f4921fa43e039a9a2d34526a547a619b86c70d92120c8f453599e8e19b47a751d3824e06648e9529582da4a529abc15301094d5621d84be9ff33fe48054da7824e473c7fa818b007e45da68dc4930975340e25086989a03078c92040339a0600cc680803b1a3500ce01980371b4d4d4e6ec8ddd03da37929a2d34503c6077c72053459c56079c71053119bd6363c2308de0a13b1974165506184f6170c30f4b0584f20c2c1b746bf8fd629d425f4473889a4d5220ac417082a11c48ad44198f66195408e8321116905f621d817d213906060c1818108e611d425584ad0832418435f4469887645b423487af16094c3601584f308064c261df838e91a323445d0844f17894bc6175924e92eb0c844ba8c6ea5b309d47f891a68a7314e415c446f8646325480c846e960b060c23684ba82fb1e6480c817c94f709bc58244698e4e29ec3cd8469082d462605e90190f32240c18e86cb0b4a4622940c32322d549ae18f9308a3970cbc8e544a58912118a232c48b08c9128e25184a499a706a49404afb81ae2bea53cc49d19a5125e24b8a78a1df1234877521b8d9e4632824c4b52091416e33086d120b548068bf86ca8dc702e4371515f88f2457a8d6c6612179466e330887c824302f421d916b097e0c743d786cd20321e642d28120896f12dc3dd517ba2a642728b6c43b120511be0c08183095a11ba8b5c43b097e240c3d74bdf892212245ef47ef887602f424887db07461ebc53d87990fdd42f619a86cca13f406464a86bb0d7a12b496c509d8f5e12fa847d08f1fb104e684581388d5f1a84357509799f6036c6b94f6d85a20d32623c2d1011d306e286909697471af423891fa96e3125416991a493bb01e44ee4b6588a2448a583ca7523ed2b3e24a920293ef15841f549e3892a4c32403c07f100d277616b813e93af1a8405e914692071e6480c80bd03060604239909c9067046c0c147a38daa466a3b1c4611e6914f62ae853c8d6301242334557862612f229ec55709dd09c608f87a30a7a1ac4419876304e22e42419c7570a791cfe31f89d68d631d5c9028271188d14f69a2853d0d621cfc5a946b18926438c3d987ab268a19ac37086b1106643545454833a5fe0cd42cf86c91eda4432358c73f168d14f624990e30f661eac3d887430f5e325432c89f7159e2c1c2c48493225218fc1be838b0d5619bc45c86b10d4a1a8c29e89030a4d1e8e33b88328ec70c4419a82f70506124c16a831f0ec519de249875721c61eec3bc867704de277233bc49305aa0c7c3d1867693bb0b5418f834c9067277408f849321c61ecc3d589e316a620cc8708a8a93c7047c39f49dd823e124c87187b30f561ec43a187af192a277433586db09262d4c4198b55054a195435b86ab0cde169425e858313c5277608f849321c61ecc3d58659159e2c1c31f84bd06260c7453f89dc960f48145e14acfa40a2f5a4fbd2051765278e29d827b0c3d27768708aae93af0b7c33845398a720ad24d2c43b17392346226845117451b1630886c4906718fc5a5482f835a4c42138c2d509260c7c3f1834d0cee1d5c13890e30f47196409187af0f6640643ae87ab03060b2c33a830500b6149493587688f43114425d47838e221e0a38bd0570575047e902871703360cf40bd811f0bb61e8c4eb86d30b9642f44d14767887602f43cc9019095a12a458347178e2e066c19e817b023e176c3d18c211e62303a38bc19b067a05ec08f85db0f461b4c2e590bd235a2dba08fc19b067a05ec38b87a3023e306a38bc11f0336124c38b876721c61ebc3d887b3192a1d0c3d5882f0c7e1e82417c659117219bc2a189868f4348144f147678336047c4fa8717823e1c5c24990e30f661eac3b38fea8e2f047c7ec811b0f66422484f87168ecf124c87187af192a18fc85287b32112046c5674717a2f61ecc844811b25e1032606180c882434d6438b411f8242047a38bc43b0e2d14fe3b3873a82fb02f48c4412183360cf497f835a823f05f420686b3033623443d089af0926114425d87b50fce1ecc3d587b10e86268c419882f067a162498c92010d5602ac05684ad0d4a1a8c08f921b0bee446429e853f204e1f7c2de411f88ea048408f89f70cdd1e860cd88d11fb21ecc84489a50f41234619e817b11a1269624990e30f661eac7f5811b0926438c3d99089213e18fc549417d83360cf40bd817d11a31e8c5b5417d8926114425d87b3211205f44d787a1823627720bec49308a212ec3d887430f2a) (ReplayFast.packedGroup 6 0x37640e78c769d9f0c8c84f8a869d9711ac09f4ebfa23e1212246c48d0c7e195487d4ebd832a049c065818a9d5b0c7c5a74433a2b610ca455c63f11553a363309168862b0c5499d4e19816e3862742c087000538de13780e89c37128417481609c330ccc0c94e13876e0e242218d1115ee3992705c15b141a0f8c9274deb8a62159a415c1951055376e97f86dc9ba7143c2cc4845a11221120b1c8a902c5374627b93089b970cdc17c4dc98a5215dc9b74dc79b8e3b0c10f8d3a9b8f089c1108d1c8f9b419c825901f09921f320d7c1af1d2a077467141af835e07a46714dbf832a062a6dbc271003d36d628385989b670ce43664723824a043c3914137826e438a6d8c54321d50bf60d681ab05f90f0e20285dd078536be68480cf18ed1bee37d80ae9b5b04a43ff4dab8a860b8c78e4da99b523f947c285dd1f0d36a67c48f8f0bd23e4a09ec2d700f204f26d2cf591d6a07347734d9fa2760e3a0abd2f10a123b2a0a4c157029212126ccc15100820db26c9c4ff2481205640a8ec309fa3aea40ac50509fe3e9a238c799192a205423886b694ff125453f4d8f831a063c08b921d014a0be229cc1150a713606194819706e5359622284be993b09e464e496d865a25b26abc1172529353e196819706dd353624991369a931f8c1a54cbf8336473c3fb92fd016232fa632c33920f120ae09387f7822a1c8e1748fda8dcb1dbc3f18723192a11ac8ac46cb82520204802413b823a0b6c09d464590561b32297c64d0a0e1a5a266c37d221513169668c6525c638e2261d03f0f990e4e33086ca86ab413c7e9800100120d4626184cd25590a3e280828e85df15cc93e42a787fa0ef41c742a387ae0e5a147c46121024094324428188c242048128644844b11f400242238e8e40b43ac84c48437142c9a4420b812e4a32002c005039201bc24241f58c1e084a083d02f20dd008612382490041028e1ee936a80674a0c7e84021a52219fc297802106a20bb4098815102a60a8c153828f006615ac2b2821320120f7426984d509e219a419a80a304760d52051c2651a9e0a04051822300761fdc07881f520de1ccc388810708c235320fac03b1bce4c446828403072500ce33f929100420d44176815102a60a8c153828f026207d41f183dd0106082c132822505de353c1a88265044a028c6f6803b06fa099413d8e8d0a0a00cc10d8e851c6e38647008e831aca18a4078805b0a5215dc04d905c843738742b987b90e5a412c0fe80910169028e6c7803d0145082e11d820b0436188a051cd491b2209946c982250146367a0fac0210cfe0d4414782a705460bb40a9815102624a4429792f70ad24dac00784d509e2141c33486b3066a1b04372803f03ea099413d80b49a9f37847348d5f1b3237ec709803901451b962ed80331bc239a46cc8e6b1bf61ee42b8852922c100ce68c80330bb60e7c11d861b0fee1b940788d4d08c20e4c1ff8e789a9b3a1470d8d671bd6028c70246e59b261b946cf47f79c6e382c6ed8df30146355a1aac1f5073d0bbe29786c10c3236a2112c22525550a6e5d084371769086e36086da801f005c007808884170bbc0d584830a0e086c2be820b0046062c857833a80434a4433f852f0042084c307826506aa0bb40a881530fee18c43348335053605e23fbc21725610d5694880210cfe14bc109860f04ca4a8c1aa92c9073d1c5e0e58d068c5b034c684439f9c6635a40688d1881db005c0078084804319fc01082ed06a636aa010c15302a200840bc40a389fe41bc396904b0ae61f32010d2910cfe14bc01f802104ca06ac0518dab05da04c40a881530e2e0e7c1db83e307ba18b426a84d709e2143428486690fee1b040768d811a9a06cc6df87330e22040c6e98da51b9535366a78d4d1d7d36066d78d4f1b5a360475f4daf83661cd439b81fb0dea36fc1c78fab1f6a3acc7d94dab8cfe14bc1978dab24320f8c26a8568873f008433f871707c636ac1ee839f05d936ae33f852f06ae0cbc3118da9a43213542b2439f80421c5c1f1929104ca028c0d5803f0c5a135c3fb80ed073e1c5a6c6c5e12511360698883929a9f353c6f04717807e19fc297856909aa14342848669066a0aec044801905190e7e0a9813125220084132803f0cfe14bc1db83e30c5a1354278850d0a1219a4360839f0e2e35346a7c03b1b1d35366a68da91b0236aa6a6c1030e261e1c1c884611da51c5e01e906f0e661c440818db1039636ea1cfc50d1a9a378401c839e8c5b19fc29785650c460e7436092190c5a18c410a87169a9b13c42868de120de1ccc3888103073f36dc0e58dae80434a4433f852f06a64d3c176813102a2054c010821f04f618c42b585650cd20edc1f183dd09e2142435983350d820aec14680ed073e353c7568d8d20de1cb4399904b0e22040c6a68da587fa373a6a6cd4d1b66424c6e44d8d9d7e36061fe8de29a9f04c46f38dc720de1cb4399904b0e22040c6da8dd12126353a1cfcda5073e360475e8ecf1b52118401d83929b0336346c08dc7807200f46e34d81a0de1cb439a904b03f60e3c6c090931f5d36366da8f0b26ee3c5a1cfcead1da241bc39687350e6e412c0fd86f5071e3c342b981fd073e026c3548d8c9da33ab475f8dab871e07ec3eb8dab1d663b1a6d5ced1245a36aa759c5df25113ab66df8ebf007636b26dfc039007a))) (q (q (ReplayFast.packedGroup 6 0x10ec27284d70b32155c33986610d7e361c495812110e124ae09088bf90ce162443b46bf887602f4433887110ee218c85e82750b4a1afc88c467389ae13942cc8457003a008c0668869087624c433986dd221a362c05e8870917b115c00e8023019a21a421d84e509be155c34f85d9117a02f4433887110f648bc43b48bd89ae13942cc843b1b0e362445f88bd10e225644ab88cd8d42451a45ec5e104f235ca2abc4d709ca166446688e710ba238405e85891b0d0e8e243855707461fbe1998313133519ce4af86dd15b2255a2abc8e7074721a41c18015070a007449684570aae233447083a3245e231c475849d07d224ac042455789ae1394496859908ae21a421d85571ce63eec33988490dba39e2339c30b1c9a1aa45828e790d0a39da2abc1970ce624b443488f111fa48bc48283390aad19ce26b84e5125a166422b886908760cf49aa87af0f6a32543f38e190ce61b7488689590d421fba339c66120164bfc2d286731179386649892ff115924c649086dd15b224a2496c93110d23a140c3843b09be007425f87af192a24b4478890516021a84238831d097a1694865492d90d224c4742843b030e12fc3d78799192a487c70c892d245a402444f5241893a0fb2916c43b23a7233c25f4e19830e21a421d81271c3247642d2833318de474a90fcc6f1251474e26f801d1182432e0ff827b0392098a742c8c526aa1ebc64a8c6f030e23aa498c931119a250c41a90091109360613484df003a07224b6c6d512d910ce32e843286ef09f436a837692630c3436a82e71b011fbe4ac8c5b11f9105e2d7865d0d6d0e8e4708869076e1164742883507461ebc3ed43a3874610ec3cc90cb082e16bc49888eb118a1fbc90f50cb992a1e6405b80bd10ba24ac8e988eb21962312742c3b70876005400e813100f63a123f7d3550f5e02f43f7846f02324b74475521f925621728fdc2cf0d2d24c62d285af126223aa219c5af0865432e19091fa9f531514865492d90a224b446788529c6f11846e0495d85060b22243c48710d2213c4a5843b22462262471c0791c6d21ce18f916a890f238c434848710e602f44a5843b127649643d7901922da0c9498b895d262a23fa243c94b11c6121c5a1895c90930cdc189448791c64b8447f81270d662124190848723ce256a57fc63f126d2256196837491130b9418a483d88622bfa215c383107e20f44288841085618fc1c48fa88a8f033405e8d688a8322242a08547112922264878543111124fe49f863f12bd487649c863f12ad359e05e8d66a3fb25444298929127e196416d842d0c7e45228fac19712d9475624984bb0f661eac8e6d17d10d5467e0939079067221228cec86f232f007c48f43c3887249643d9878d0f621e5424883a307e60e241e19006a32b0b4c82f4fcb9f96209a801c31d20f13f2e03d807911113f06244900295b321a427284df0bb616bc2ec84571f8924d618c8933865e0dc2498c6610da24732497c6f9251924b691984bf107a10a421c9197109524ae09392dc830f19843678186922f0b8432a917c91e7125444648cf8f5e22be64a8c6e90d324b44348935119e4bfc4574869926624ac244886911e6223619091e690d324cc56c82cf111a21a4498892b0c7e13a426b864f125a233c27284df122e3a6449a9193125e16642b285891f953a6631f849323392b66496886912624654467830d0926475407e8179122e3f0456c89350d4219549b1844704fe3a648cf4fc1925a21a44988917125618fc27484d70c9e13944978599088a162422b8fc0a3ab21a4498892b125a22ae24988aa8a730c5c27482e50a7121a6499892b125a233c34f893523aa32b443451d5919e0b9c0cb8b05115d465608f819710d140be2b884ff0b1a40bc92445bba43e12ea2dcc5b9099216ea860c597218145fe3b6874ca2c313d41df8f88a2b315dc2de515781a235f2792c27305ae3c9288dc2310bf21f0a872c0d118a9422e08e82db23fa422c90a505da1c611ac88d4dbf871641725d1d02115e92cd608e8b34916b22d43b94b3580f612641698845908a04fa543c27506422e8c5434b2d8236454c1699158943b4b048ab42e385c633424cdca1d13362cd45968fe30f664224592d03f011d2bce0399184943b2bcc5928fe914392d0e0ca90e4964b2cb459a8fe30f5e40648a98b4315e60cd46df84bd262e02dc05e8b250bae45fc366515b863e3b8a8acc71520bd44de091919521394196190915320c9060621e8180974732543cc85af087a2e8a6dfd31515e506061918180882b049c6df41818b5e105405e8180a217032c9745063a0c6068287dc3e308b50dde1938376a1d7198c2aa869ca1bf32c464f81cb1921262e07e898a8fb31f641334dd180623742857c115062e20ba840cdd703c637fa83bc1e11bad40fe24a89dd823a2772812c19723e9407e13e91d4a013111c8915005a11646e27f2c50b22f13f6e09a8c7e9f5f14947d74f0b8a9a3c2c3e24faf8a9a495480f4f8f8f4e16da7c4c03b21013e16031814b01093e060e8852500b6495a7b6c0f125693c762308e6e9e2f011486f4f0d88fe1a52785d06703413c0e74587839d0219b4724410b8f06042a771c26f1ed922d632c88b49da7308460b8c0f1007196416a880322f91e6e0ce805c8e4f0c8c84f44158e56207c393879b017a16bc20a4ed19be2) (ReplayFast.packedGroup 6 0x20f47e183ff1a8520f61fe84031a7d20b67698c1e902715dc40948278aee025c409c81300ad0d9e31f83669043183c9a1481b8c124772372c3230dc90a3e01d828e844b120c1124557807a155a09dc49b02750a9e27e82a682af19840ab41998332369a3fec2e5215d1fee2808f888fdf066c85344a3845a488a1c0c38109451c7608e932c8dd71b5453c46c782463da235bce331c92074c7034645888e4d4a2ecc275069a1ddc53a91a68b6313e401c91f28aaf14148f1819e8a8f3aac0ee8e908a833b442a385411bad151e0ea81d321bd15060ef8df48503140414045398a72150454281ed03d632922a0c539193e3b5c0f78ee08a7314e42a081d503ae33222a0c53919620774791453983a6076c0ec8cb68a4f485c4f2844913a112ce73e84b30bc2179473d44b39c5a177471544879d1239e42ef8e8688e3296c533863f14c911ae26a90f488bf29f4241900a8753175c6d943a38672175c065864483ef2bfc4a641739f7a3f0c2ee8fc4823f0ea427483a30cd6135c327817308be047c0bd8869004600740668d6702e607dc00e817b004603341d1845f023e124c434838308e24ccc3d9908908d624f442880bd261e11846af446b874607dc0b9845f023e11c400e817b0046033443480bd107a48146b484570da647f20fbc1f702e60e8c434866b09ae0c3400a8023022a473c17280b525be085417c831d22d6465a1d4c3a908bf05cc8cb83a2875305cc1d183a9082719dc25e43a9874619ac0fb817302f621a4011801d04e2033405e8d6925fe1b6a0fbc3a302e607dc475920511b907de43483a303ee0ea43698413106a237447084390926239c25d87b30f56235431f871d1109104e33584e9004a0a3429c43a9918a05cc434887311b907de46e83a302e609c40b9817b10d2008c00e854682e70ea40b983a308d6121c49b830d06520cf44a68413108e2084434837b05ee247c141854112a218fc16d849b238a16c4350845d0cb212cc8be8a830ff61ff41c5842b0e860e9c0fb845f0a4d15060cb830d0652063c84d8ff8890f05cc4a683a30826211c47c82e10cb224dc8be87fb192a31bc2ab8950882711ac1d49021032a11aa1d4c8dd02e711ac0b9894307460ea42098835241a231a215c659023a42c2209c1970652063c1d4801d002a021c1d1866b10d2137c26b842b04fa090c13c85690826150422c843b20ae338a215c015003a021c33584df09ae0c241b781c90ad2104c3e182911606415a209c88f104e3cc444e43a990d210ec1d4841306520e8c249838309761ecc3d5908921a618ac0cb818d0a76483a209c4130746210431f885088270ea419483a310d200540cb830d082621444208659107e10b4843914901fa0b3c0bc836f269a0be2209c3a310d2196416d843b22910ea61d1883511ce3cc446a417388d60ea40b988c5106a0e8c20980791109104e170849321c61ecc3d59089036e235423a917d11cd0ea62358173118a0e8c249886911aa0ea446392330f661eac61c88e6875311ac24f83a30cd6467a0b9c17307521fbc43483a30926104c99987af192a447418e9079062622cc74c84bd05c220b2209c333062622b21d4c905125221a41d1849326661ecc3d5893f205505ce27483a30cd6135c327849321c61ecc3d5833710d20e0c1c2907908e210b40b9847d090645a480586e10b4a181c300900707ce10ac4859017122505ce43483a30926438c3d78799066e41e4238842d07e613a433584d70c9e1ecc3d586b309ca29f40c98173016e372c42486eb23d2093c2d086510dc2176c91d91db08260e9c1d4899b1166124c8be91290c7e0b641c5866f0a9a1f1483387a724ce16d42b88efa88e3249c41f8f31123511ae43b886910de11ac21d847110f60e8c24984bb0f661eac24391cb10c5121e32c82d5239911c642e83a308d611c4243832704fa0b94184819b06dd121e4318877064235344374471874621a4437882510ee124c21d84bb0f661eac80b886a88d711ac1d188710cd6139427484d710d6166445f88770c9e3bda235c86910de21c421c83a310ba19ac235886b24b21ec43ca8867117e21dc37083f30812421c18680a901fa48f2235c86910de21c421c83a3104a21dc32c82db23a90e8e1d188dd08d6254419a83a311ba0c4c45d446b874611ac434886f13ae2532235c3a311ba11ac7f4884688d711ac1d188dd090e2534238818712a20c8432e82d3023a31bc40c876111760ccc1638283160511c61d1846b10d2251c2ec847112a117661d188dd0aaf4bfc45d447185a62a1a235c3a311f2065c1d188dd08d60e8c46e8329031e121c34f84e509be176412586d5204911ae19488bb09be007413c81c9263511a60f681e7191d0e8e2438869004600741d180cd0aae1adc23885a510d210ec23586610d9e1b1c18e846910ce1afe8ec910726a911ae2d28869087605f4433887710f61a84235447188e221dc969895f10361afc94089008d7f09f46c0447188e21afc969887a8d7f1afc8b5481b863a45aa35fc31d0d7e0c7c46284bd25fe241235fc27d20b6099c47581ff118111c635b86a1228e11c442e46b7887602f4433885d10ee439c43d86a108d61694238c85704f61afa235c3f3103611c435b87af08d612ea35fc1ff04ce0c74580881d14ea4d52339c7bb0e1203922abc8bd08ae007401180cd10d2)) (q (ReplayFast.packedGroup 6 0x3da627c8f80835f01cc0d74d738a3e35ca6d7d1a91b5e03548724c6781a2319a791c339216d229e88f88a6861f0c3c64745c1835e000a102c5c1040a16026efc4d709d2377a786c2d313e1246e1c2891a9df701e463c4ef785a6176618f85d88fb3111c8bd45098a121f62607c1ff181d301e1698c069cc30cec9358f7a9cbf443c72ec739217908661908218875319841d44e5b80f20b7409f4e5784ea4042453c333114d17262e492d299cb33943f448a785fa229a35fc42d0d7d38ee13a8e289c23108408f47918b121e42130c1a903560982653cca7056d37e61298f789bbf14248c0811e901315844044d5d8ac21274404487f85a621fa653cca70569336688b85f6991f0ccc8d84c5b847a3c222a2c5450791303e913931a981b3dec1a18f5883230ce40c891df023e0d820c8c3390752032c24181909817054c72a4c09a57e06ca3a2c74521c5301e16889808e73175c08f87388f2311142f9466786422cd2263c66700fe131c3c84bfd9d0e089c68c4bdd8cc248d49684b7fa6b62dfa5ecd32108ad2ea684489dc92671b444994b6784fe165c5ee4aa9865a2aa255cc49315710d3e16e834e896f12dc8d34a4f81b638821b5c36b1c95201e226880685e30bc481549cf8a1a145c34d491b884e047a48cc6610d9921fe190849523451d4e8f48dca8dd72d9c62d887f180e1bac6058c5b123624641868753149e0ca497091e12086063c4e7920d17b248543d987ab2112363c45290d30c5605e429d8073009647b23a9c6eb18161d4c6079205180d1bae62d86eb10ff2ea443f8a4f17fa40844e74bfd980e1d4c60783210cba29fc60646eb980e2ff43d790e3097e12442148bd90dd611446044bfd97fa273c9708a4f0ea6454c6074bfd85ce316c3a98c0f180e125466c87af192a323c52783090daa303460486a1082e42845fe4cd9a1c6301a647c753181e2b3c6034c5b8ea6303c6038c8f1752065c62d8a4e991f1d4c607865d180e21fc1908a4f066641e46068a7f139d316e567819b139d2c568a39251016e070c1304ad98336395255cc7a119b245c225bc275096d280e13a8ff090ff1d4c607832322a61dbc7718ab88ea72d9c97f8b148433316c16982188ea3074464f4667893201fc7d445d199ae3ad40f48f90826f125409b45c3a54a09822cdc5332441158e1c2841f023d14663238a2888f311e478645098b9a047c2e14363a67238ca1b0c8a5031d0cae22083890815084e2988568841309b407080d5212d001e003832b0baa464c34f82091cb61594286821284130cac2ea869f06c638948c986671bf207bc9478c7c800f0cac1b18e250baa464c34f833d0d66146472b85091cb6001c70881ff0412166c72e859d1bbe0d84396872f20ce1d442b182770bca397a2cdc5eb04ee1d4c3a7873d0f4e158c72f851f15b1158e12882571bf249846ae4007867a001c396874f237609dc6ef85e50bd6397c72e85d10a261662284c32b0a32395c2ea91930d3e142470880070e5a46ec6478dde8a330cac1b18e250baa464c34f85190a16158c1ee83d710fe31f228cc32b06c638948c9833d1cb6142470880070e9e09dc2f285eb0426397c72e8519247114260ff808e86c30d8472d84f903650d860cf8e570a16158c2cd8e5d07ba4cdc63e4007a0ce412c82791b51fa6001c6ae84c90aee071472f825d1bf1084e1958ddf06c638942ea91930d3e0d8470882131cb6078c8d9808e842715ac2b282130a160edc2788e5d1cae1ef401e8747205a40ec89c838f18fa0ff476d8e5886c30cac1b18e250baa464c34f81ff2566396c2b282130a123974730808f1336398c0ef86a91c760d8472543638baa464c195869f04da3bdc13c836306d208fc11e82391c76117c72f8d5d1bf2280c6ef81cd011d280e647859d1cb639740ed85dd0ae22214568916b14050d8e1958e251dee0d8c17c4ef78656398a333c1cb03ae377c6478e5a8bab175433390bc9dc331c40e88c729daf057c09292ee9da311448938fd89d5711442fb4abd88a2111c55e4ea585ca023274cc65926053a4614486328eef1ddc0f281eb1d491dde79181e11d5519ce33992588be33fdc2f8434b86961dbc3bb871d992a29d482e413ba1121c7407e813a9d0b0c7c5164e7d8bbe179c7164e1985a234da6d9c49d0cc21b3c87e430986520c241b94da78bba4a226c0c4fd006e0e3a6b9c5dd22a1359e6b380d901c2317a6b3cc7701ae35526afce291902036c6884d379a6e25e416a89829a6f0b4c16d8aaa99c713e40f48fd0994b025c0e78812991f14342b249df93be470c244848f13cd307e0d481ab04c52f7636991d08b27164c3554bdb8926122461b4aff8022022256cc5710b692a1e12e8ee6820f13fc083858e950b13fc92287b89507054c04642a38a160a8a53ec2530d9915b61f1856c94f317842b884030b1d257e2fe9238927f140c83747598aee49e42f2851f0e9a1db42da43518e8e1d647b6422386a2088c0fe475b9eda1d6c3a4904e92630764409492d80864d5a495c36d25360992494c0452585239e27c81d10a4a153246ac3b70119231e1248426917f180c8ee48bd839e00ca456d0632121223e01f8065254122162949273265616da416c82d176521de30e845a90e711342288bdc90d3122c85d484988de1eba420c44908a22f6a41ec83d1a6e3eac2008fb2907b) (q (ReplayFast.packedGroup 6 0x115c6be841d0f45026675a8cd70806155c0e78ee7019e02561218d7c8057162c558858b00563cb46988a791856176c1d28d3100563cb403f8eb50a0a2c2439687350e6e40b482587a70dfa1ea406f8f8b0c1a17f422a8f911f3210340f1851f24ee152c1dc849101a235f46278c510fb639543d787b304e202541fd80ab24f23c241298f7b0b72195435a84770f1603cc0b54095806e313c62880af012a02643c585750b6d2c2675a8505006e41ba1d2cd310b1600ac1d28f2d14f3455c4d9c043078f018404443a5985626cc698802b0b1601cc03f82371f2e100c7968b090922176c7c584fd08aa03443ed840d1afa1ecc20e92070f1a3e6429d857114f20f1c3e783a51f1d30ae4d9845b1f15301e29690e8936734c401580df1e59241e06d8f2c8df715cc784458b80563cb48218d3080cf093c6be402b8056019c78b8f83005634c42c580670c2a3e2c4d9860f1f22257401b83bb09ee16ce37d838e80cf162c2ed802b1a623e5c2d98f8b0c36182422a8f911f3215c40338eb5120e2ac68988f8280cf010c044806700c2109a483cd31248e079c7ac808d0f97054c0a881788b6701fc04689b301a611346be8e551562018412181530112010c6d2458b805634c403f845b1f1626cc439402b9a62301c0158f9719ae1854543402b8bb6335c06e8f8b0c3618247cc802b081a1152015c5711f22147c66b807f00563e0c8298eb50ba24cdc7c7872c805715c428f84f30056100c1df930d120e1df40fd84cd0f4e1f5c3e585b30b1615342a4865503e218dc8a4495d812e024c4ae4c0981ba335a603ccd71a62116c543c0dd1f15279e2889178936710041ff8f971e2e3e0a4aecc5b1af9221620084031f160f647c1480584863b9a3d1c2431f323294773471f8cfe0012379c2571af9191e5438f988563335c05a80d5014235f20b2cf991dce15c4442407f82ca0ac403f91f50c8e323c25e464786663dec85a8c8f06422cda2aec4f918110ac603f82b102c90d1e295805f03890ac61a38f2d056215744f38647094242d40c487a305d23d648758805154e2aec32e811522a643446e18ac90f261a847f7871f08c2451c25580d90de520160e981eb1dce4a3c66b47a3900a2f2a323c64704de39822aec2b1068e3cb451d826f14010ac685a83471e5a0c9c80f8f7b0562066c3d1855d0ac23e444ae8d7d064a27ac56b807903c6335c75a804306d9257605e80d91f16114c1928c2a8f470c945b342b1864e0d1c3d190b514d2197480f819b19d20c9c1a38f2d12d6299424d811d059e280403c89dd05621c5450b81d70eba25745814347a16a09f41a389b303123dea4d9c5db048e092411d82411afa3e647848ee7013615dc29481fd24be1d321a3c27d216a28ec5348a0104da0c8416883470ede32546378a6682cb01fc0b28f2d13662b6672b8bc504e62a9a4d9d1b321350d760708f8a82cb426c0ff816505f1062618f8325179505964d9824704924c8203fcff100fe059456c90111ef606246be835d1e5a3954068902495b347d45a6435d84fa09ec1ae82471ef6404425e435d84f609f46be8415097a40441ae8c071ef63d641208ee71ed215762ae808d19ae01e456c4f698cd6176c1db85611f223da475a903105560aa41488f831f36370c7a98629050106260c48e54a0b700fc1b64ff180fe433c0b2455d811a26042ae8cd692eb3e0c7f88d3086eb09e41ba40a78402029a0b2c9b300fe2e1c1d18165169a2e3413a8975171540461908b8c9367115c7c589b3182210c461249b388ae3e2c224906282cb065c72a407fa02201fc0b248f7936601f44bc435d9c320bb47ac41659d4a0d7484a88f713ce198435985db0b9605947cc905b1e5a09bc44888930f81416e123823b048235f47848ee7013615dc29485b50fba168c0fe48f793ce23dc47c87c086bb279c1ae886d10de1f02730d32315a52d9e60b801f1885191e5d5801f178d0d7673090bb147501fe03f90111d4a28a413e8e5503363cb4323835d16ce15847c881ed15293a968578a2880ff404482d807e96cf023466b81eb13022b6603d8ab28abb01f44e2407fa02242bc56c896b14ca157416d8a471eb2280403f8ea519ad1576436886f065e42dc2ae8b67142d42ee19d93411ef542be5b4801f1711429e1228ee6a023429c56c9010a14f28a484a901116d2007c5c390a71f2e2e242508bdca14f16245c55095a12a0cec7bd509b8b3e401c7cb506388ae2ffc21e8f8aa087036c66b5017946a1624520501193ce40442cf8e5504f23cb45c39017204b05c4698501781be034406d8f8b1afa335c22d91dd07c63e642f28f90a023279c7cb900704f23cb45c58b8704e6162455d5007a00e266a4f3c19d1ca91be637c927893a327444b5801f13cd401e5988589162d3d565a58b510c7e2d4a2e1c1d51d350dae10085c304cd0d761b5835c9c7349c41b9436b86d60d5c992435d9c723d641ae8f54953f01ec03c8a9e86d70dac7bd4ff984fe430a7fbc65905aa19d255cc2d515713fc62018f969f7746bc17c48b5823a22d27d9c07b00fa261a7d4c325226d3e2629485b6850300ec1404da789e6369a70cc33d1c31377e2f192869b030e146ef4ce3805e338a368c4031b010a9e01882a682af1b440ab4d0189f234023cec04b0f393e06058859e9b1f4aec6c743ab8ac60eaa215c49b0855) (ReplayFast.packedGroup 6 0x39520b2c5ed007e3d8c9588f83042a13f41fe8f090ae6163c3e787d3209640ec1778d7d0f120db41db8115071e00ec6e14109807e119c78481091f22075c0f68ee71eb20194099cf8501120f8482241098ae60f8c018845b08aa1e2403285db0c0610346be8ee71f320bbc8bf8f8881df03bc7c581090c4a2af2084cf8b1f2e3d8c7c18abd07fa188c21d85cd156d03be796803f1f2e48fc7c184fd08ce3c2407783b707c605ac7c88d7d0bd60bbc7d7874720963b9c3e4874f00ca395493b8277125a3e6412d8c0c81df3e5c22d8455081a26cc6be878f0bb600c4301806502c900b679680091d6a00b40f181cb1f2202669488ee6806300fc950402d9f2e3cb475a8009005601fc01683b700623e2c2f680991f063d8c31280ef088e2c62077cf971d6a3cb401683b71f1608c4077810381b235f2077cf8b01323e0c7b18f91088e35cc14c409987fa155a018c3b709fe313c628842907b20f8c7c18f91007a067c6a385eb0e661cdc24492590e221bd43d487af0f6615342a887ab09921484291858d2162421c8be813301de040a016cf971d6a00b47c580310c4a0256223887280633d8c7c183fd089a155a016cf971d6a00fc22d8455081a1e3c2ed8f630c063e0c7cc819f0ae21cb43d38f8900172b2c77340098056335c004802d043e3dcc7c8809503ba07c41b290311dce3d647cd8f8304720a44154837d0062090c7848f531b8635f40d1809b01e2458402a800a812b087c047402d8056002466b8f2d012a07bc0f58f911eb2143415482910556370c7a98f9b269200b40788f8308c2042403e87130f0e1fea04acf2d19ae02541ae8f2d19ae02641db91f902d73e5c7c884f31e5a17ac02480a1016a08547848573020a3b9c12e8f990c3e49dc28f84570f8a10347c741058a4a15343d4874081333cb466b91f92412116a04acf2d19ae3e5c1ae8f2d19ae47e466b8049014222fc05a8f99042a3c2404a925b25d502562cd8ee68013335c7cb802b00fe3ad427f80951e5a078499b87370f5200241db80d51afa02647c885eb24ee239c323409986ba078499b80d51afa1cb482588bf1f3202643de8f088133078499b80d51afa1cb483392eb00cf093c773400999ae01fc0158095013200247eb845a801301fc0158eb51e5a07847cb9337013210a439687a72096419c6278c511fca3e0c00485571a8e0fe492c87af08b611542ed8603081a3e64975902f1dce019c7849279013a482c2dc400980563f947c18eb5005e3cb40f08f97266e026439b86f50e661c44396904b09fe05ac78482310ae60bbc6be80a1016a116c02385db0c06370c2c78f99071249e4004807b020905ae79681e1266e1cb4833845b0c063e649758ee700cf0354033409986ba3cb204acf971d6a13fc66b80951f1605ac99b80990e5a1cdc3ce804b0f4e1ea47c8934d1e1208941db80f31f32206c6be87cd214d08967c5845b08aa176c304840d1fda3e620b5ceb519ae17440e781e50c363b9c7ac845708b6090c2999373044a0eb4242867f08d6486412282412401026604c80b3011d03ce2ee927481333e0c7c58cd709fe067c39b87a90132116c1db80a9269a3c246a392590f761c240cf872d209609b40798ee704860bbc6be40f38f9a039a04cc5db0c3618247c88f99077e49d204aceb5085202547c1804b013217447f283db079a4bca04cc04b09fe335c99b87370dea111c228934d0df6163a04aceb509fe335c1de83fd054e155c0fd81cf0fae3b9c75982451f3100ae04c8f83012a24a4015409581323e0c8288d3119ae00ac4838eb51a6203cc66b402b81323e0c01583b71a623e5c0b583d91ec622148288f911f2e3e2c2f48d311d6a0e947738095046e189458c409581a602521d2c1d111ce47bc6c9416b9f2e02647c18d31005641440b5405180a241020b5ccd7120e3ad466b83b718123e2c1eb8f910ba2033c6be881b1f3217749214099805602641db83a50a6e34c4796816b1f2e0ee41f18f9109ee10a401b837d00fe085c78481a3012e03446be858b1f3217942bb851f24f21d643a387c92076409c93b85490722196c0f686392291085e289857d042e16821dccf2d1a62037c7c5416b876e221427e86d103f6037c1dc80d10fae3e2c04b8d7d02d63c2229bc3a5013214dc7cb851304424aba29bc09900560edc69888850a6e3e2c1f18f910da207ec3eb84fd0772369c0498f99103635f229bc6d103f61f5c27e83b91d66025c0498f990de63c221d2c0991a6200ac1db8eb50a0a0e947cb85371e5a037c7c583e31f2234040f187370f5203442d9d2771afa3e642c5c5fd23b914de698802b01320e947cb895d1d6a14141db83b907fe3e2c30a83e31f223e9478484771f3214dc2c581d11009162e2bb8575a4a6067a29bcf990a0a34c401b92931af911de40d82451afa3b9c0e883fb8f9a1cb40cf43b9806e16ca1d2c037076e221436881fb0f0e1f5c37f80af012e024c7848d7d02d63e2c06f823d1e5905ae1f182571f22369c7cc40999a6202648218f2c813334c404c816b074a185429b43a5950e335a0b5ccd71a6200dc01583b71f2e100c36887870dfe05aa14cc2571f3105ae06780af1afa025c62d409999ae34c401583b71d6a02647cb80f381ba3e2c4ae80f31f22338c396904b019e35f440d823d1f3249e478440f38c2a141c14c8f09019e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xd861968360905f057c24f808900222086021863086e3177479e430b86160dc2408c07904e63b423ebc0731da118de17682b88b57453c45c85ab0b4e18f431b90268df326b4377d03f1531196e81f8a9c88bf117c32d8dca8d5b0bfc729463185fe4bba0e0c2ff0381119e0e784668bff0bfc31842bb85fe0aea15cc2ff05710af617f82bc856f0bfc15b42b585fe0ad22e8c4ed1b01142617f882e898f0bfc149817884c30984284434f8932131a09dc2ff02750d2e17f8ca686230c446c7431b85fe1ab218bc0cb023e229217fc5ff0fae0c442e8831106360bfc18b834f0dde0c8c982834a862f0d3c37c8317195a2d2a37cc31714411bbe18d8a0a869f0c441a745d18ba21be21a7c5d10df20c441a7831b105641e418e8d4d15e10d3e3779143092a438c3dd877906360d3a403c989011e201c573434f85fe0d3a402c43b174d1c76405871d102117462e887d68df720ac4d445d18ba240cc37d86ef06220c6c17f8a0b15de2bac2448275063e352237dc5d1030e1bbc2e8831b062220ac57782ff25b20b4c4c445d18df61742009c013002a1f023ffc489173d1fe6340918c8c97198472e864b1cbd1bee37d87d7067241e490a87bb0ef21bbc17f831b06220d3c4c447df8c7e285237dc6ef0fae19dc37d47d786360c4457647d3889a111c5cd47cd83da074c6ff47a38b96307a3c7c3390bae032c90047139a521c4c7a5478b866a47fa3c3c2d720d91dfe6338c5c8e3f338462e840319e50d3e982834f011d1c4e2018f368e23074465446ff9b463c7474546fb86360c445054687a4d61a1a37cc31b15e91bce16b8aa086d709841b580268ddf0c5c3fc46d198ee38ac0f48dd88d6b389468780db18f91abe63c8a4f1a151a1e9268b548cf30c94520465b84ae063a323c65922f90d868ef83608c4b0b7477d461f8c7e1baa304c5890d5d122e24590488c0b10f448145ff8636266a25ac4b50cba459c63745d186220c6c57845b981b2037c62945b381ba33e22d0c2d91a6d163e7d98ab48b17162c6c480dd19f9162e06b80cf1a7915e62bc8d2301ae33da2bcc0cf01ba35b22b4c3b70ad1155e21884471769154641790388a6f0e147084521832e05e2264c4471541130e2248c1688ef0f8c0218aca88d70edc22d44678f9a1cb499b440f80c61ffa1fcd37507b73e1429842b18cf21a1c15843cd8cfe1a4c7c282b1a1da0ac21e0c2b30d2d0ef6274873912350ee62278840874b05540a384848737143481e437da23e062a1b2d11f03250d7681d87fa854f010c94d40cd819a0a9c37742b1811202342508dac854f01a40664299a0963722116c5330d261c7a099c065007e04ca112c1531ca1068e1db839a834347bc93b416b833e3dfa0b2c03f1f09042e39e81a0820700f4081407fa6ea01fa081d02d22e503ce01a903681db24bc057407f87c600c476d808d0cfe36b2016c0970df202ba007c3e3001d00ae94b8030801f180c603400b84a2187a004c07f0056002400584a31d69002e0058227005a00fc05a81031f2202849a68f0901e6003c2ff9342801f13e47c58d7d1f32178c2078fed0fbe1f2400781e701da302c7ac400f8a3e15341db800e8207183c7c040f3801600b401f80f28017128c0054099881a498a005c02d02163e2c796803f001602d40508102801700b40858f8b1d6a3cb40058f9103c602641db8165258a3e0a04cc1e31e2e3e0c1dd816480170874784803f1ec63e0c0058f990bf202541e983e50132077c8e48f590cfe05aa04cc095076e3d8c0b28f828017002c1db8165039602620b5cf85090905962238556801700fc0b281cb001505968dd872d2096424c3c48d7c82173ad4796803f0216276478481651f3217f42cf410b82163e440f184290b0602a410e8f0902ca3e642fe91dd08b635f41db83d901363e0c8dd8d470aae1cb492c904b0f6207f43ca8579081105960858f9109f2078c0b283b707b249dc7c187c70e5e46ea0b2c10b1f2217940f184551e2e10347c18fed229a46ea085c60d21f500b6251802c81e7089c30a8f81016900b675a810b1f2213e42e880f31f16335c0168165258a0faa0b2c3c1012a279c42085ff1f063e6428f854d0f8e1dfc2238dd08217208401640f3805a18549a140679d1e484a016c02d009208b41588f2c805b335c796835d19ae3cb475a81e1005e00b47c884f900ce0edc7e884f903c21cdc3d480d50b65019e75a84f919ae3cb40f0845b0bfa3e644f38f8326ca49dc9af87c6805b3ad4796879d1f061414306845b076e10a40f08583015249246a385570e5a4964833904b0f6203543ca8d7d0812162c1fb8f9924f24bac0338f08801300ac03f8009007e00b4079821f06ca02d48188f9b001e03b47c183b7026204546e184610ff600ec08540f3807e3e5c75a80f302ca3ad40b58f8b09fe3d8c7c1803d07fa068c1db8d9e83473d8c7c183fd007e4d347848573012a1e242ed86051afa163c8118f9882d700fc07781659f22079c0e88f591dce04267c28b3f00ca056482240f39f2e03cc7c5808f04f62af2079c03f269a3c2427f857301de3e4408483b707b23e0c23b819f1f321cdc3d480f2821303bc7c8803f269a3c2422d86091f32147c3c480891afa01942618ee681df186c87d402d805600247cb807f1e5a00b407781091f1605947c881d703da3b9c7ac8065125a) (ReplayFast.packedGroup 6 0x11242c483590c110d5e19381ff23ae0a0c58a42b786a6031c09d831901820adc36a8ff903360c2c4d442b7818e04ec15b886d10de32fc4b542b782760cbc06382b706ae066c37c43578d42030458290a5102e1d0c4d480c1022a1ff43918cbf09d2251c48f828d0b12200415c42b793d625444a78cbe818f0d4c15b80c706ad0ade063813b056e0d4c32e8379092a29fc18e90e30f66422481f831313f10de68d989650ffa217465f42b786a604ec063832f14620adc43c887b197e25cc50440c7818e0cbc8d98acf23ee1ecc844865a818f04ec8d9832f0a4e066c06387ef239e1fdc3fe8723111202c40948027023e46fc214917b11d50d662028301071a45ba197c13b06320cba18ac1ed19e10b666bb877f01aa036c67f427f8ca62e5a09dc27f13be0b6418a813b185e11741a98c4118861a84532914720922e2405b80bd07420c2c6138fdf0dad04ee09d8353863203041a9413b862a0b6413f80c113a204ec6228a67064a19d209dc2d9062a09fc4e8837905b603041ac851902761c945c6435986320c9c8eb8283150e0b9218ac2d9062a4bfc5c44315862a0d6416c80c106f24bfc49a86d30cb22e1c6d58a9486f311c48c3435985b209fc97f89a885b3030416c831906a709e46a742d985b20d4c13f89df06b2438c3d9908913ba2b845678a0486b3241c4b742d986a60b640cb831901822aa406086d719390b6613f89df05b20d64138811d05b60de41d58a5e86f3438c3d9908906f10d661a982d904fe277c18c80c106b20c7409d89da85b30d4c13f865913be0c6437790e30f661eac417835904e225a416c896086b303041ac482f863a353419389b08ddf27c44b8435386a60c560cb831486a709fc1a989df21c620bc3d9908925fe1bba417d2ff13590d4e13f831504e20d4c4b88a5f023a0b6c1d5d10100f2281a1a9c31504e209fc4ef90e30f6642241a983799e624cd43154353862a09fc4ef90e30f661eac138912e84ff09e4418819b01820c641bc86d70cae473c0588ff50ffa04540638353105e3a941d5827e905f045420a812700c220ba1d5c3ab00ca071c092882e87571964249831d075602244978631042a4a5c2d286070c02173442089f519462e62420c659092621042238ca313e62a72420c6590dd6210416c8a8e908318fc2469149087630121d5ca0d093e21040af80cd04be049422983aa9083127c3658ed702be08540928265004e173408f483183360c522c9c5890b26484a3ecc33120f10d4e0cd83528ceb04ec392428b804e0bdc1458fba856f1b5418540f7857a03dc15b45bb815216ea185c0c106150cbe0608932862b0304197831486c321046f543599c720dba1a9c0c116090cb60ed8df085cb2d9c534427f97022e5c2448652818f0c6405981132479030618c80c104fe031c0cb82e50daa2252172c0c7032e4bf4172832d06a50b96063819723664bf4172432d8182031c0cb894325fa065c13f83190ba20cb41b0818f0352069c0d58c1f06da446a172c943032e19d41ac82e511ba23641b0435986b22a62172c2e520122db233ac831106a0d82172cf3120121baa063c2e705ca031c8d98a9a85cb031c17291b315320d644bb40c785ce031a293c9b10fb2268a1abd1b3145d031e06082e504fe0c648d980c71d4a0d5c4d6827112c9031e06389a9138e2e24514849b06eb2e341b4d15513b9031e0638357892a438c3d99089207d031e4d68965240a271c4d840c185ce030433a819725fa031c44b889906c1031e33a819725fa0304063895312aa0d82063c675018e0cb40cb831906e9031e33a819725fa0b940608357031e02dc0638811129625241b040c7909e21341b040c1818e19d40cb80c125fa0d4e44d889d06c10306063833d01822d92063c0c705ca0b3c1a991b306b32a547988a9286a7260453c897e818f0d4c19e80c102561bac03c90ee81830d4c33a91b31286065c97e854300f209cc06380c108a20d62063c27300f2065c1ab836923be063c05b836d1022031c1acc44916d10d4e19e86752366250c4ef8527156103060cb8b9106a6063c0c6836d08fa12042418ceb19e2115c7e6835901823afa5c8cf411e8e3b6c65d40c7996e32d47e68359018e115a558cab113512dfe24a807921fe3f625b2c12b18312cfe8428a668ceb46cc33a8b890cea0b948d98a290cb246cc00f86f9151e36ac5b546f9a36626a233ac2e5236619d44ef90e30f66422437c467585ca46cc16789df0cb219d253cc6590c7e149c8a4467594f2438c3d987ab22fa2dfc33a4a79953643645c846d18da229e463881ef1bc92c266c881d71b39170e59f8b0926d2170a59fcb091936072c6544b0999764da47534aff94ce305400f8c4095cf398450049f5888e300a4f8c9f513e12ac68078ab092d309c48be89689563435409589d2901b1954350863f101a45f2543c123064a46ac852497394da2d944b94a798da2078c0f08c82949f31ec64486a9190927ce7388dfd03ae38a24f3c495023626ce87f91f692bb125408d813923ed195e17f8fb88ca7438c3d791531459133632b8653099924be00c8afe92534bec871430b864e0c2a483d20313e5239e16c917c877b135c1de478185fe1e021a5c1ad034e0d2a45fc38b0c821292452c64d0579151603e8544905f20bc0ad48858d1e1f0a439c1ad034e0ada420c67b21d9)) (q (ReplayFast.packedGroup 6 0xd7e98284bc86b704e450f87bb0ef209f44ce819b097a0c7c184434982023f8c0034329892a4c2c3f1813f069a0c9e06a80e1259d0c468028fe284fb040424a827c861b41449a582bc85d70e047ee42e78dca0c8c1a441398272001a165c489111904e609c84bd0202122487187af192a31bc4cd42c78912438c3dd87790f6642243d78c950eba0c8432e82c70d7909f618890e282730cf49658138828312242c9413982021224901814102720c9c3da87e70f6642243d587b10e861ebc64a865d05960c34080885510ae266c3508b0122c60c742d2808f207e258c173849f11ce286c17586cb06ee0dbc50c826d082e284c1d692ed142204349738609141a0bdc355414193360b2c97083270f5e325432e830d22c60ca485089910b5e265c4b6827d02822662194c311064d04e619387b321120b2c09c81012296283c9708b2513190c9e7f1810085cf04048a5844714224b844c742cb8202452c50582cb21422ba2165c101087604048a58a0b128646644c44139811e0b9c09c8101076e1224403894324060b2a173c101027212e43d78c950f32176c1db899b011e429421982cb25c24284046845920e62642165c10109721ecc3c6844b091220a42a241418caa1ebc3d887b3192a1d0c3d582e7059e45f209cc1390202122422684bb0f661eac38c808e82730edc09c82cb064e1b54047808d0282322a193c2cb020243244cc43118f6642245928100859704e41658101089a45ea173c6a1223a46dc33242cb8202122422689430cba282c18682e714361b5417582cb06e50b9e0808489089a12ec32e87b30f560cf438c87f30cae0b2e4cd831d262504e616580fd05ce286409c8943132d04e60808489023a113403d813922210b9e08082cb01fa04544cb807b12b90b2e1658b390202122458c843f07123f0425d86350f661e341738a190622265c25082eb21e50c46567810085cf040424482cb16722c6421f84bb0f5e1174344865d132e047485990a116450b2e19e812b1631081e17f8178837f22142e1410195da04044ca81bf064e0c348e7837506e106fe0808995037e12f450b899b162e081c599831116420b2c59882e70b4a4c8405b93170e56207c63791ad166d0c4618f843112061dbc184cee3011d0b9e25e8275037e285c18f8b17040e2ccc88c87e5213e466c59b42cb800e117445b88bb0f822cdc3509147016e17343bd8427161a0e842454207871a06fe0808fe9132904060df8a1702020de459941bf877206fc5994101933604c408084bd0d3e2cdc3508007091e1fc41b48818837f04c417f88bb037e12f41ad82e706520c440c783090a4245dc36a803f200e0d7a0dfc007091e04744cd82d3037e2cc40c38b3718de1a84190865d103208648448761027e0b2c0ea808e837f0b4c08e899b0bb6081c33081bf20162c342d2905f04ea1c6c3f39119162d081e19e899b166e1b7435083ab04da08620dfc5db05fe22dc45d833705f21984805857f066e1e042ea864b040e40e42af81bf072a167c28d43b99336001c88490ee82032bb44ca810102f60cf41dc90e7000e123c047831f166243145d48772820305ec19e8b370202266a1dcc79b1665040650b84bd132a023c16e86a102363ea48a982190e2a075409f848f000d017e350848f08ba0b4c7d484b5265e3fbc8a3805f0a5603fc08081690de249b21d5c4bd1d1a2cdc1908333260a3cca0abc69f05ce0bfc08a819b1fea12840ab92af1dad0e3650b8379803e2c5a1bacaed009200fc0038379166e0dd458b4379962e3fd425e811506f2285c00f8b3305d20ad41418c470d8d0de608a8195105606e40ad8b33063a0b3c246899a86eb0dd45a18a1686eb045417f88bb003e2ccc17485d5066a0af48c8855086e3276417c42f78c6a1aa466c42c7892a479c08e82d310fe42741a6813f060a14fc9754207840e229a003cb27000e285417b8195058d0da684489dd011d0bde17f8aeb000e285417b84bd20420ccc4c9845f165e23cc4cd42f795d6001c50a92e1058f264c3759009011d001e0038b2f056f454c3d787e90dd5001e0038b2b056e2c3c25e42b795d60adc5948c47058d0ade0918007165622cc45892d30b7e17143e090391326023c6d9930b056e2c2a163c2ff000e2cac18f81230cc20cd485e887d05ee169458f8283087212fc3d790190eba1e6488982c709561042003c00706d20c7c25e436995d648543d9908906d24c545928992800f0da42098271000e2baa1b4d205165d0c96136832506550d661938a1c86af33c40e78ef886a7178c2ef8ec91dea073c676432f865e3ce47a185df1e890cbe19785e90bc63d22197c3711e750cae67785e70bda3f22192c5e50bde3efa18cce2103de31e2185c23f047a246a171c6a10e890ade24c878684f31a8438e86aa827701e41714095812a0ee45f884431821029e05880a6818f0cac4c584648183031c06091b3171503061a982b7018e0cbc09d80c10daa0c2c5148b7d152a123c1ba413d891e0da2060c2b7018e0cbc060827906f21a8418c8a6314b629442c491b30a322c0440b88190e8642243558635202a280424782d71e4a09cc09e92c323150c663508319067a0d5c19286a10cba047453b9153228e236c46b8b8716d20d645be435784f20d5a09ec11d02790de6063832f23662e321acc793101612ac0b381690176) (ReplayFast.packedGroup 6 0x36dc7e083890c7239bc73586110c2e39a41578e66846706540cd41f780f6124c2b1842905e212ea033c0670f2102d631f886a80f701ec2e8891f0026252c0fb894d018213a426b864f09ca251c2cc86e120f9021e009921d12a901ee009919d1295004e03d8013023e021c2e48950810f08cc03d80c100260c2448688f90ba22cb4437407b802617440098309018208d4476823300f602d400a801d010e0e0c0ce92d718fd08d611a80c1016a005400e80130612021c119827d066217440ce8f6f10c90cc61198495046a438c13e87bb0e12004c18480c1016a174408f83851fbe02dc00a801d010e0e0c0ce886500f6113483980e518fe219c3088403190908d6060823500260c24119811f070a2454482807b089a48c43d787bb20321c241988fdf016e11cc2e8887b13ce0d0c4194331818208d40098309122a08cc05a8015003a021c7b785d103390c2608f83831ab909f624a8323160e426440e86bb0b4a158c48d8429016e212425d4233816a08cc41280c11076047c0098847046a214c41f87e90f5e11bc2e680b7123508d608f85c9002508ce2e880138466004c05a80c11096047c42882350752214a11ac83b108e11448e94233802602d4060800710a2212c41f858909ae13942cc819d1d0e376c41a4013802624e40098947018223f408f82c712b2466c47040138182004c13a8273110d004e009827d091e1e843dd870908a202d41c18015003a0c242d289290a7608cc07480b70a6e02149b342338026114413e848f06121694494853b046608d41c1807300f64614484858912250c261198013123602dc408888b0b122272119c01304fa123c3d087b50fce11441c18eab0be614ec2d2856312364d9c05b87d68027030447c8275129a2374009823312a109f649b86eb127a12543d087b50fce1eec3848451046a03041c1858911ea09d475585f30a76169448d80b701d22bcc13e4235893a030411a88d111da01ec24e80c111da02d400a801d010e0e0c9b092d719bd08d605a8015003a12740438383046a251c49c890f089a01ec9b0901d124108d606080b5046a067400a802509da4d8418b853684fb242c49b807b1da202dc22d8536846b02d400a801d093a021c11a890b00f6113c22d8c80846b02d400a801d093a021c11a86350d061a2c7b78c8b1c92243409a8730846b02d400a801d093a021c11a8f6f121a114422d8e78846b02d411a80fd04ea005400e849d010e11f4348827d0612113c22d81c086132434768895d016e062c432427d802a007404386251f9508d605a8015003a127404383830dfe1a4431282351f9631a211ac23508c23f6c71e42359cda391a119c6a10431085617f8198818303040034157848e231a05ac157016a066e17f8e9682af06540cd81568027135c27484ed0025065e97f8006805b00dc0164157823e0e1400381970a6e158c8df825d0496055a0cbc0b505fe04542148233032e198410a819909d213b426b873914fa0ef210ac4e909da135c39c92b90779065e0cb84bf0f5e325411a821510c508d625f87bb0ef208d20cbc86f11f225440c49153032d08d68bd890522b6227a119c2e90942047c1c1801509ca135c00e85991012184430680890942411c92741998466001a09cc33b0dba1a1c73140b582d2008c00a80b5018213b426b813911f2218c47a914b120a192c462413982d204e448d80b70ac610a40118015016a066497f823510de2544466894c846b12fc3d79019192a4c5c10ac015004a008c00e887518de21ea0ccc1690272246c05b85630852008c00a80b50182009426f801d05d20454318821f042a0724131831d06764b7408c885d224a065e3b787af097e3b8c4494169802a00942768317082904e60118015016a047c09c824b083a097412f8157823e173417485d701821b740ab83130d0d055e7998eeb1eb63e8456c81d3157904e629b811505d2047c2eb85cd0046005405a80c108b605c436e8e0a811f08d4003c2ff000d004e3308e5c800f09f409c8013000e26740ca8ba2800f004c632808f000d04062499164811f023c1af400784fa266c04784bd0202001c2448fe30f661eac0ab8c391331055e08080071fc61ed43f3827d1336004c3308989066e061c36689970b4a1e444c7408f802609f409c808f03322672047c013032e09f43ec833108be2622009c08f002604040b4835902ae0d2425e831f16361fa43dd877906110d2613e93151331023e080899b242a1ecc3d58659011e001a0b4c35902ae004c13e896314364c5425e899b0202124c90a87df05e1055e4cd801315e2001c1a487b30f561964047c8e7011d004e1ac827d02ae0d6c4c4800713361984250811505d214241b48a0b02d22bbc3e08013004a415c318416982023f8c3da87e70f62154c3d79019091209d422888a111460c7c7f39317096e05a40b380bb05ee1cc4376846286b70d640ab866104fa4b041ad896309420454174836f8c960da632689cf05790d6e08080071fc61ed43f3899b0cc2048487390bd10fa16945898b2304ea1e420abc27d06b212f434f815713110d661a4813915ea04e413e899d022a287c460810125f2001c1ad817913362c749638369168219dc89e84bd16223fd4041835886d3040409c827d133a0d6c58e8447022a05e496380a925f21eec38488c1226601cc01f80eb06b2))) (q (q (ReplayFast.packedGroup 6 0xaec2ff828c8a7b14f431643b381920ecc01345f18be21af2336c19d19150e4e36783928b1f163c7d98079139519961388a408cbf0324211465b866a0be232bcba7017a28d232acd6901a63462329c02f117913ae33c8bd6835b06b4275453d8a7a3ba40e78cda8a7b07a429e462d8c5a3ada327c1dd1bad18be11e808e8c5b3a4c0ee8c928c4b0c8418f8a088c3f111c07587070f6a1fa230ac08d0a4e000a2e3c7d30b8d184e7668e9b03ba326a14dc29b089a2692264c4c9154d076e0ed81f1191917ce27b84f509e63ec22f4ce8516a1174611f808e8b8b09d421c457f8afe15ec03d42238136088a2dfc061004d16e682c83048b67076441342db85b626fa2d7d2a906091676306859c8b4302c4013459f888e2b52234c1f108d102560b48ffb0129165e55e830f08922aea2cac1150635164e207808482f33d5c0ed8ee4809b01340248178816b02d41174563885a4412236c7af08d9154619f8f2e8a8b0c8495e453f892a40148fb44e98646454c3b78ee2896b0b4c85544a78dc61c2a236d0e320ba11b4896422982360c8c1a682290ede1dcc2568c9521123b2c35c437790e60dda21ac44f0a890dfe01e9172840b06a427440c387520812003c0c3000d0dc60d6862f055d04160eb8104869f4aec1b841a5886a0d3a02fc48f094e0b4c543837f034a017a253cfef094e12d2295c52b045d0b5e2d08e1905ae34da29ec1d1194114de45a834c85af0b5c4de452b8c26023a275c4eb0c9e0aea293ca9f11ed148668b8e7701be38c200ec0610039126624c852119ea037c6aa452181b218b225ecd671c52358406a8c80865f38a471683fd1c4d08261978003097a0824630451ba26a1fea25ccc6301b232c2197c32f0971146608b8111004d13be0888117003913b66398c77039631c2274c0a100d6009a104c2090b711396249866d25ca484a26fcb51169a09c4510408b876e022a26bc1df196d0d663678358897b03640698c56865f035c19744b9a12e03842d944a58eee12940f48ea0894b07bc3bb44999c5234440688d608917111c224830e88fb09f43754473971e2d7c89f8b7685c7124c171432f8412425c0678d26865717dc74784ba864b0cbc19285eb065511c6154829120fd117e39484a488b70bfc7bb444b85fe394221fc2ff1ca910e64d58439032e27ba21cc30f018226ec4e987e90f5e32541908b0113d90df640c876106f904ae088831680130bfc00440a7975a04ac5e64007814e001a009c013000d0dae1b58006840b0814003437186e2001a219cc0f000d10766478006882f2ff400343498692001a209cdc7000d10467f08006866f0cdc00343bda636001a1dccb03000d0eae66980068443088400341bb8376001a10fc21f000d089e1138006843b087400340b38166001a106c20d000d08461088006841f083c00342038406001a100c201000d02c6058800687531654003427b84f6001a11bc237000d0e562cb8006837b06f4003422f845e001a1c6c1ad034e045417482b480bf046c350848f05a6454c7d4821900be1c541c6438185fe392a187c0c1061e30fc00392ff170d0c3e1c089e5061e298c08d8bc51282251461e86a105a63ea410c8725211230b4247805f071b075409f430f861e001a1c2c31706e50c3e1878b8687030e046169079063a2f144158c3d18760e0e16a848c8703298c5e2832322a61dbc7718ad086fb0c848f2437b8a4a3c2a19ec33d10560cf44a186e0867b0cf41bcc0c114790cf619e8c65032e28aa19ec33d0db90dde1ad869a86eb3d5c3368f8c8533419c14c428b8d422e2a009c0130515032600980c886d7004c1b5437380260df21b2c01306c90dc60098fba86bf004c7914261802609821adc0130cbd0d6600990008693004c86041638026058a19bc01320c10cc6009853c8627004c6ab430b802622a2184c0130f810bc60099038821b004c08642af802613ba013c013004d031e3ca8553018d09f652d801f185d07fe0ff8006846b0edc2b342319e023c4c2f38f1a831b004c88f818c82d307dc0b48431087630420fbc43d089211445ff4169984a111c600411fa0fe0c5a085ca030f4102d630a808e810f3754003407b8462001a012c313000d007600981ab2305005624a811b05a626ca009c013023e030403d8015120223fc47a88f10c7e3f04476877b01820054480801311fe23d431f88f109d2135c32784e50b321b8483e88fc802b01ec08f8015003a17442e68563085212fc3dd8709004a021c33b80b4810f047c2e6891b016e158c214877b0026244453d8898804b01ec00e85d1004a004c491867710cd0096009811f0b9a1dec0fb893b1f82244200ec01500f6004c06084e909ae193c08f838309ca1664370801d12aa24e40438921092619dc7db8fcf07fa12ec43887b30f1e05a43d58959122e212a00ec01301821b8426b84e90c9e007401282751e9d009600e801301821b8426b84e50b320054012858904ea3d2a012c0130c3e248a011c2ff1f2d0076185826d0026030437084d709ca166400a807b08a2469c3d987bb0f6a1eac38487e7003a162488c8eab1e3216942bb891b1fa6090c05b87471dfa042c074401d8026248c375873f1115005603d8013002a255c4ad8f61113900564938823127a004c4ad807b023e0e0c1bd8015004a008c00e85d10ef6173443a89130ac6) (ReplayFast.packedGroup 6 0x1840b541b185fe00843588d2f00463cac068824f1af5035e17f80210d6234bc0118f2b01ae03be0688d7a81af0bfc011802101ae419c3a78f2b1eae010c01985a500c2094c7bc834304ee4a8436340d785fe3d5c01982c324e63de41298d7a8047008410682ff1e0e0bfc060802301ae33542bb8021043e34bc04b81fd0e9a1db43a387c90c3a00cc91f887701de115c7bf83b71f1a103427b851f0a9e16f433586b30dbd035e17f8021043e34bc06b8ee50486033c6bd40d785fe00cc010821f1026025c697403385fe00cc6bd80d70042087c69780d31f0e09ec01985a517b1059637c839081af0bfc0198d7b1e56059401080d7009216940d886b1125506c601080d70d620bfc0d88f5702b2008406b80491f0a3cac78381b31f1a075c7728065208906ce17f81b11eae05446e081590042035c0248f8505563e540198d7b0a1a0fe41e690930146084c3a38f7f076e0d720d8c2ff1e5607b40f581d31f1a33549488ee482d724b472840d785fe00cc6bd8f2b01a234ba019c2ff004200cc66a80d702d63cac378819882d70bfc0198cd504863b940ec8f5705fe00841218ee5048e3de416286fe81af0bfc06b821f1e55035e17f81ef03aa3e342cd8ee480670bfc0108033043e3cac0d385bf01ae3e34358805681af0bfc021836d024a0184044849f03ae411477240578042087c021836d034e16fc09280610112127c1e9848505fe043c2d292f51f2e166c1ce8262806700cc02b824305fe34bc010803300ae083478380971f0e010c1b680610112127c1db92790e8e40ec11281791f1a0f747bf803707fe0e3c2808e511f2a051c29882b10769015e17f8f871a5e037c795403385fe34bc010804300c202241f18f8d00663cac0cc81d70ddd00ce17f8021041a3c1c04b824305fe00841068f0700c2010c04483d91efe0f8c7c683b702f249e41558d990e8e3e541ae8dc080430bfc758802102d600cc02b8cd500c2035c317823681af0bfc0188f8d03a2079c06b8ee480af0bfc0f081cf06e900ce17f8033046e05c4225403385fe3ac40d88cd502d60084121823d1dca023c02b80330e7506c617f802100c205ac0d88f8d006218ba0d8c2ff1d6213e401081b30e5a0bfc121823d1dca0a64783416b85fe008475885a51f0e09ac66a806102d606c42f18d990a9637047c68da9007213e428f90910e6e1ea42a683b7077602240228f7e8bc70bfc010826b19aa05ac2f18236844b0bfc11245e385fe089482d41b185fe3ac40d88f2b00f6072c37741b185fe3ac42a58f8d03a206c22a5c2ff1d6236646e080390e2a3dfc282823d011e00fc3c483f9079a0edc7cb861903f23e5489d87fa82d70bfc0108eb11eae05ac0ef81cd06eb3cac0d8c2431dc905ae17f8f5702d60bfc2f1802082d70bfc758816b1b8200e42a5872d036105ae17f802104d633540308eb100820dd47c6861b0e5a02241ee816a8c370bfc0108f570a96178e1278ee5058637e22a5c2ff2096419c0108f0700f6090c6e48ee486eb0bfc010826b19aa3e1c758853b09f2147c2f1868b0e6e1ea42a5854d06ea186c7ca468b85fe3ac47e880351a5e045482d461b85fe0edc1dd91151efd06c617f81b11d6109ae17f826b1e56008475882431dca186c11e8f068c37073c26ac02f05321cb40d8426b85fe078e0708f8682cb035466a40338e5e0592010c2ff1af600840198cd505fe0354795416585fe338c0cf8f8d0f3a3dfa06bc1331ead00ce17f80211e5635ec01980d91f0d00ce17f803300423cac6bd8eb101ae3b9402d81cb24ce1cec397819f1efe0f6457b40d785fe00cc01f80211e563ac44478acb1f1a0edc1ec84f903c649dc7bf87c7007a4c1a010c2ff006635ec75880d719aa00fc1078f0721261d1c816873d00423e1c0b2826b1dca223c56581331f1a0f647ab84f91efe079c3df426b85fe49cc0e681d11eae01fc7c6416585fe18747cb402185fe035c66a8033041e3c1c6bd90930e9a1db46ef8f8d0e8e1cf4816803f1d623e5c0108acb07ba1352010c2ff1af61694772826b24e607347ab816526ea1a2c01090ec81af01cc17f8d7b00663ac466a80d71f0e083c78390930e8e40b46718f8d0f3a13561bf8f7e80670bfc6bd8d2f0e3a00cc0678cd480670bfc11b80330c36023c1f18239125e135477281ff04763de414682c51ea100ce17f808f046e3ac47c6803303a21c2a019c2ff011e08dc11c82ff1d623e3427c8d2f006a00cc772471d85fe35ec69780d31f0d1c561ee868b00451c2e11c8ee48dff0a447a846f985fe0aac1548e371f291bc617f81d50ddf093c77246b985fe393a2a3cb8b0d9e2e64517914b1705076e0ed8546894b129435c4547a456151c3a88c908a8f07a42a346ed999633142018c588b7f00fc05085be8dcb17b471946e389b2139c2cc862c8daf0c7c53945679d220aba26ac4d509ba159a036c06d09091b560678d8a8da726fc5208bc9159e2f5a365c97913f62abc5678aa68d8f3cac7c685e51f2519963328bc88aaf155c5d541dba456079c0ed46bd9a7634e42ee8d3c8d77125484746b999924894648430b8616057220dc493063e1f8c77143b584f607e2036c06d2382106c1da469f82d2357a345c6190d1e15aa344c27b047e2464370467588ae19d233cc01901ea411233ac1691cf1142608a85088c5b069c0d5807a8bff)) (q (ReplayFast.packedGroup 6 0xdf400a8419033a19dc8198b5e833b06745b18015832e10641ba82e3033a2fe400a838285c70b8c0cb8326896b06340598206864f0df419389a1083204741698b7f15190c9e1938a2318ca0b8a216c4b522210c9e1be82e3064e198420c831f22d6186443e84190bb20b44546432788320c7c55c82e3032e2d7a171c37d033a0b8c4e58115033a0b8c4e58451083209d41938a4d0bb20b4455a4327833a10540ca8bef016e081c24485ba85c7067420c82d3023a2dfc55a419d833a0df41718419119e3f8c8fb89c2833b196c0ce42e3833a1acc20c832705c60054216432786fa10640ce8bed09122fdc19385d31391067620c837d16b2067416389a0833b030420c82e316be163c0ce86b3105604e22c7c5c904f603040ce86b30832163c41582e906760cf22c7c41906fa18bc3168418833b163c20c819d0be600545ac458f88321714163837c833b163c345819c8b8b067420c86630b8a0c9c345c41904ea2d722e2c19d0b8a198e20c85f3002a0674316c26f151917162e28418833b0304316865b033a0dd4316422985ba01e4114465b864e1062316c4190c5a0df40ca862f934212542e9462d86fa288c8a58b588c3703040ce45f38b1e172620c82e316bd163e1ba80c108320c9c0ce441981822d141ba858f032e10622c7c0c1174a28cc1be87d322f510660608b44864f0df41938fe30f5e406464a8fe90c5d0c9e171832710562faa193c62d06f90b8e171861b16c10b8e30d837d05c62d6200ac37d0cb6198c00a818713962fbc169811d0b1e440200ac65b002a292c20c85c914990056091831f2066272c24a8015064e17ca331c37d0cb60dd432e83210d16198c8f3468b94962b3c4e4466394fe12244e1465b871a0c24415865b149a2fbc18f84890fc63b8c55a465b905618b47f187af20323254317cc6f215a292a316c2b71489186e335819706ea0e0e30d842d06fa18b41c18a4a8c5b10b433b837c8c3710b41be8677149910b61be8bfb06ea292487c8fe317d50df65f980c117422d6c316842d148e0ccc7f489c517ea420c63782d3023a0df22d0c0b30b4110b65fa84e91565106630c8a4714464d543d78c9518de065c52643038606291431f8101148d0e0e1908d4c85c718fc17143038c32186c1c1830317ea0c844e282e1091a2f9a181c61b0c320e0c20c863f06060b8e1718d4c860718fc4e582e123ee1ecc3d590892206163c0db42e389260b8c19f830288332fbc4e1841923ed0e0e83c831d085a2f9c1c18bf4885b41e418e842d1a9a2fba216c65905aa41e418e863f091a45242168ed28c37186c316c19716b5186e080863f032e2d6230ccbe117be438c0608be316ae2e743d78c9518de065c5f242db81820b6a2e9c2d30a89173e33086c30b9e174c1788d028be7125416992bc8bc704748ca45d1807e010c11b457f816215fa14bc4f9052e1f143e3904b0e5e49e400090908aff080411745578182155c223880486df19841b7454b89ba00143e1430b871a1284185452b901e41e227bc125021e0582262c2e9249d11de054823688971a5c34e866305e10bfe17f8974816b0bfc05a441d85fe1b8a208c2ff26610fe617f862c879b0bfc2bf43c785fe196a1dac2ff0f95013617f804c873b0bfc295437585fe10721aec2ff0ea5031e17f80c6810f0bfc043401385fe004a1a9c2ff149d0d3e17f834e86870bfc208423785fe08da19ec2ff098908be17f822e85f70bfc7be42f985fe35e2047c2ff011d01ee17f807a85eb0bfc79442c585fe34b2158c2ff1a190a9e17f8eae84d70bfc6fb422585fe388a109c2ff18f5079e17f82fa83c70bfc17a41dd85fe3c120e2c2ff1c1d06ce17f8d5a83630bfc660419985fe3e2a0bcc2ff1ef505ae503807912e10596756833c81df0bfc17c40d385fe3932019cc9906a61702011c4f903a24032010c0c10db1003e17f800f1e5600846bd80d11a5e05c4728402185fe00847c980231f2e181c8ee402385fe003c7958f871ca2037c077400f81820bfc0108f9302d60bfc0198d2f00463b940108f9301a6033c7c38e5119aa0664106800f1e0e3e340d8817915060aac1db83d90be63dfc01b81650efa412c8da41b185fe00847c9800f1f1a1494783805b038a1cec2d191b483330bfc01085d11f2505ae1258d7a80670bfc0198cd500423e4c11f8f0700463b9410f8eb1039e092c2608d7a80af0774456403385fe112c0118ee505fe087c758803f00423e4c11f8f07049635ec0198153098207447c683cd05d900ce17f8eb11eae0734260402385fe00841228f9280430bfc0118f87004200cc697805701be03747958cd51ca2018449682471eae3de412182c31dc9015e17f80331a5e008c7c380d31af500ce17f80231f0e008410f8f2b006603646bd403385fe008410f86b100463e1c01985a502d6335402b86210b2d05ae17f8021043e3cac01181e281af168c846402385fe112c06b8cd500463cac06d80ef82e234ba06bc2ff02d63b94077806100463cac06b8f070aee066401080430b4a0f1c01883b707b23e343638f7f09ee04120b5c2ff0042069c01180d7033203bc2df806100860a9c565849f024a4112077c2ff0046035c783802100863cac0198d7b01364d1c7728acb08ee0edc1ec8f8d1efe13dc93b91a10f89035e17f80231e5600843588d2f03623b9406b80ef05fe) (ReplayFast.packedGroup 6 0x3546a842b19cb61c1447142ad893e005214bc6650e750a1e25082e921ae112c32684e307520cda0dec1bd072a01ea0dfc2f106b6159a009c2fd0025064633581399c5239d47388e15052e378a063c3cd09a608bc05981712082031c7378ded1c3a3a241bf80f7a4de1cb2063c22f09ce0f34063807b252e168426d84e3069205c405986e10e460212063c22f02ee08bc27384db09c601ec1a483cd02e2031c5ec84bc818f136c27384e300f60d2411780b309a605c42bf828701ee031c1858af90dc24b4409c40f789b6139c271807b069208bc0b880b3019606440b484570d3a39e2063c22f02e2136c27384e300f60d2414383cd0272031c12c86c912321b82063c22f00f605c426d84e709c60d2405984d3208215fc14383cd0b06031c22b83b3037e1b8407b8824837f19b42e18ded1c3a3a2426a8e06818f031c3368e7901c238ca063c6e1018e1a4434781bf230a165c54b8e3b0c29031e35685410d021a0c2cb8a97230a38a413a80c6850f0ab41e3807b09b6139c0f3822f079a138c1a4857f0d3a0a1c05983b30ce90ab60b8822e85371294234877709ae325a12fc2e91fe503de340868f01ed09567398e750bc238a2100ce790dca3a1a0e0c6810dc106369208014820b089410981ef0d71033628d937081930fb400a40c184260384112408d89e6041202dc25700f500761098c751906322464285730bd613ea00dc2370a1e18ea00cc2070032010408a836d040e045400e8019011a0e7c24c83e307c2016c00d861108ad006e1038115003202341cf849907c201040428087046e08540de859304060d6c00d86c680b744fc370869d0cc21a6c32682b30c75007610382a9045e00640208111003a021c060801706e6019402982ad076a0324046849907b20f8c06680d100b503366a88d53006a14946b140c9845e34246828cf500ca0b3c07e80cd0192341c1588d1706824154687872d04aa419c9398d14819b019438b40c98e5e1bc44f187ee8183081c154822f010e01a6100851880b735547138d091be23764715805b006e149200cc25f003201a406084c7077103060c68069803236bc103806905520332034c19b003236bc10382a9045e095c35a80690d0e198417640698d9a1a1a00cc6af040e045c0888daf010e03240e08207059e045c08a8111003236bc129821525861a7c19383450aae01a46af80c108a906366d782530319097e1038117022236bc043831683830b3c00c8daf18ee3424129825904be38246f885b31c5d0636103822f053a079a060c207022e4b0c1d4818d053a0acc07e8087038218cc1a4833126a2184436280c10d5e0a6c71981eb06290a6e39487250fde22ac39541c188f611fc270418d803236bc066c253045d03063638410814b246434e4019840e045c088869f0d5e0cf41038115003208bc828882d00d308bc159806913ee030429381c08033081c08b8115067a36bc07e8087014a13bc0c6806b00320a7411b85410e4a1fbc39588ab072a1ca41ac86ca80d3085411786110c1a0f0200cc33d001a36bc0348019002e021c1dc86b50d5e1a1c064882d1fe61984066849d0536486c22c8614905b066c16b469f810e36bc06484570d3d20a61278dae8a4b14940e891ea904f112421e8ab68fff18041cd40c7802a1f4c3f7872b018e1ffc8904825a6ce1b82411d06b06fd0efe1df8014902304a42d0463b846e2fa411741418d4618ec0a047d5a15644421d6c3ad002913ee27d86a90faa16323fcc257049608ba262c66105d213143fc8d028b8f12ac8958fe6818303042e3416581820592275c0c109d51a2606086888ccb030433246d381821b4a365c0c10d95185606086148bd303042f4466d818219b232bc0c10cad0a6e060829a8993030426444df8182137a16bc0c105ad149e0608526901f030493d40a78182029a09cc0c1027118de06086368fff03043ff46f381821bca343c0c10d0d20260608f54900f030480b418981820622402c0c110590a9606082a48ffb030443047f38182217a3f8c0c111f51fbe0608aa68fbf030441c47d9818220da3ebc0c117651f4e0608aa08f97030451a47c181822eba3dfc0c111dd1e860608baa8f3703045dc478f81822eda3c4c0c117751e1e06089b68f030304551477f81822d223bec0c1146d1dee0608bb48ee703045e1475381822d2a3a8c0c117791d160608bc08dc30304370473f81822f3a39ec0c117911cee0608bd28e7303045d8472f818227ea395c0c115491ca60608aaa8e4b0304556471d81822aba38ac0c113691c2e06089be8dff03044dc46f981822702378c0c112f11bbe0608b508dc7030454546df81822d1a36ec0c1133d1b6e0608b4c8db3030446146c781821b6a34ec0c10db91a2e0608bd68cc7030451f465b818228ea327c0c1147118be0608a208c5b030452046198182290a2f9c0c112cd0bb606082ec8677030419d45d581822f522e9c0c1178d17260608bbe8b8b03045e845bb81822f2a2c7c0c116a913660608b52886703045a74419a45207a4327438381823c345e94327887e0ac430880df01a50c0e1f58014835b0e3426c81a7035906762e5819c85c72bf400a419d8baa0cd42194015802a2d841c182e3064e067400a8419030e0e8c1818b5e87070c9c00a8a2285c70b8c00a8b5c864f0054171832716b90df61c68308864f)))) (q (q (q (ReplayFast.packedGroup 6 0x40cc54e41a5801a05e4169811d092a1e941bc80750bb614fc07e807923ee1ebc3ae87b30f562a640c3c66b0cb204047fb86350c7a18dc141837b059105e64d7811d05a605e209dc659023a0b4c3d28495096211747f1910102761ebc3d980790eba42c43d5902b1fee1904291854d0f8a419c37b83471eda0b220bcc00d1706440403c8a9a82771224188410b820228b207fc6c10675031606282d305a203fc085831d20f225da085c00d01fe031416882d505a62a64415813b134e122425b80a72436042a09dc00d01fe0314169882b134e122419c810b935e479c4d840ff818a03fc1688a9281ff0b4400680ff096e0c7c4fc40ff85a60b5405380ff12ca186c085831f06760e0207fc0a7001a0b3c16a82d11fc612243d88553069604ec184868701fe479c54e413b85a20b5454c410ba06626b207fc00d09121a1c19d8179096e029c2a3827e818b003407f80c5170612248d28a2e818b03fc00680c5170600342448ce7256e042c19080a7001a3f8c3d990890f561ec43ca87af091211742588b9911ca26bc1d18187023a44043d291b916f22e5406d8e990cb210ac81584f5074e18e423082eb16dd03fe00680ff11a64b6467392b7014e0c74190826d0f4623a207fc00d01fe04ec0d289a706f201e454941a5801a4b640538ce7256e0c840d289b1030e200c4d641a584de0c84053800d1e622a640c38a9c8277003409d848919ce469418e868712ca01d479885cb072617a209dc00d134e2dc451340ff801a031496c80a701fe289c33b82e717020c245c240ff801a12246738fe3234a1a1c3d9837d0f56191c51640c5a0f20c746738ce50dd500360068a94802f09ec053400d81fe0864176801702760314006401781fe2e2410c86db1452186c02e400d802e003407f8b890db608644d4826f11b20d9418e82b08277086409d80850022045c410413b81fe2e2436d821913520b7403c826f027632c413d86e081ff1b6c10c89a905ba01e413780ff1452046c5be848f063e211207fc6db043226a40d2818701fd08660d2821918ca28a210cc17b1d4a06941be80a70942198436d82190eea1f9c3b8874304de2e2c168831f21ba048c25682e916d2122c2c486ab05ee0afa10cc6db043228a418f8ee30db5086663281a58db62e3454a826f034a0a2c27482190df628a2165c44b075a0f9a114c26f045106965c48a950db60b7c5c6901116fa12345c54141875e0f9a07fc6b300ea0b2c5c48b69014e03fc51482d3023a0e8c5b983f3034a2a543cb80792112050409f42cb80ea0c3a158c2d30a6d069603a8b8d059601d405380ff1452112413a82d3023a0c741d18b8b16e6115c2c48405070e2a540d283c116fa123c4ee82b10e3602dc3f381930bee120429d83e6861f029c6d08a948597029c13a82d300ea047499388450283123c5be40ff84ea0b4c18f9065166a0d343b790190c0a20cc05b8b8d16e6175c1d6842680ef0eb42124075823a029c1698b7f1dee27e4053845104ea0b4c08e86bb16fe12542a28fd90f66422409f8a9d00ee01d43da87e70f621e541d18a911102220c5498a8f15360fcc8de814101fe44642c48405015616b42d48dbe8317032c22b416587820eb400a40a7861e029c0c58195087212540b28c19091612ec3d99089207e2b6a0b2c30f0596029c0c58195087247dc3d78c9502ca31bc1ba8b92831710cc21c81650d3a0fa4053830f059611dc0c5818f1ad20464240831d084210a416987d501aa3f5223bc0cb014d10ce0b2869d07d23af405343e9861e115c73c844707d10596053833902c90fa621d8c00877f0b4c08e807904de21120b2c0a720f210e40b283a3061e2dd454b843b22450ece00a8a8107d10b2e219816586ea029e0b282cb014d0c9e1d6842085970b2c330816508660c3c0b282cb077e21f4090878e82cb0b2c0cb83bf063e0c9c0b283bf061e45ac33b82cb11be2e3c5ba84c508ee3d92193c30f077e10e424a811b26160eca0d7c327035d11de17485ce88d308ec3444459888a1392046c5eb011910660398418833b09ec0ce44558dae1a2a229c23910510ede13d822e81130edc0444397876e0e5a1ccc3b707310fbe1db856a802b0fbc00a43e787ce00521f4c3e90029112e229801487af0f5c00a43d987b200521e8c3d100290f2e1e5801487db158400a43eb8ab200521e9c3d300290f961f2801487c7157c00a43df87be00521e7c3cf00290f761ee801487c30f8c00a43d587aa00521e6c3e10029020604080148107020c00a43b1876200521d7c3af00290f0624e801484c309ec13041638a12058a1dfca2b032e0b2a1bcd1f7092a047416990fe85970c3c1bc83bf14da29ac1658a5c877f0c3c1df8c350dd6122c8bd43bf861e0de42448fe30f761de418f92031dc62b721d9ce5b152d0de62e2830f0e7e1724656837886530b4c18f811b0651001660d8533254e127433d80048207040c3a3439f83fe079a1abc61306ae07a4388436f8bb61b821b6c58308ed059637081650fe21a7425082e9022a0dbc21941658dc20c3c34e816505d212841c6811506dd05965b587e90f761de40b28ee3152d0d662d0821486933cdc7938f4f1b764d64147433798ee357c06e8d088663093c16c4327864e3a5476381d90d1e3aa2193c1e5039e3bcc3478ede862b0fac1df40c78406031a185cdd918e2) (ReplayFast.packedGroup 6 0x3be077800c8267075c0e58de4820b087400c40f183fe003200ec1e7003a085c0d2401d81e2079c00e84b304b609440a9401d81e2079c048801d00321ac40a9825b0265007607880650122041400e84530429007635882ab003a07bc73d8e7f03e2385a078c09100ca079c07882ab036a05d41548b0903da075c70085eb03e2071c6f741f18ae613ea0f6ce7b1c6a00643588e1706a21ef2078c2ab036a05d425182a91612085c07881d71a26385c71a80970eb503c66f9862901e20a1437b876504de0c020f3c291012106d670281d71cfd05d613581d70d7101960488e2b00ca37c40e88dd9052202440328e2b1be207446ec82ab1c62071c70f82251c1207b42518d090552025c3ad8d9480cb0244032829101ef0e7c0064065836a38ac04886d11b2a376401c8065251e4a9426e8e2f03ce03dc146801101f205d4925815905d903de6ec81ff1c1203dc83a41e79b2a376401c8e1f01e200341dc824d04b238241118d54836b06a404882a90da201940a88041251e0bb492581750cf206d418b81e3a5d200320e4c3b9001902460f180911c5638840f881c918ed0246048934483c7078c3e68e4103ae37d20f1ce2b065a38820e4d345039202460f3809083934d140e482251c12078c0a9829f1c62079c0f6ce2d0f7a1aa42dc41e3808601940448e0904b2096c6aa8e2f21261d1c3a687c90eda078c0f3c4a30031078e71785771c56147c71684b303c616d4719866b03c31acc36341c9a68a071e358801881234d140e481ed0632010c0eb8df500ca07842f584f307f2021404482ad03ce134426e851d0a6a05d40ad8e45024a05141ec8571038e0eac6cb8e3d01220854706803b24f21d642df87470e9a0dac3e4903b0dea0c742a48391091a16320f3c1c903da0c640eb928f1be907269a28e4103d6074c6418dff00ca0724021853502b61374268806507f2021404483cd02ea04941d5835883c713cc2a441e19c8607b473d41a583ce0032099c1330946056e192819a81ab054c12c8533252236bc06a815b18be084c8da822d0e921dac18281a500f64a8c64541a58556128c1a9415b82a64a64037929104b2078403e8273097a0c2c1ef80a7055205741f682ec81ab36bc0ad81eb01aa35620adcc5f042631e48da81df0e9231c43b584a3060a0d4c64586810566056c16b419b8c42029a0a9c1e30019050640f8779218904a61d883b2818b0fb4053407587d60502006c0c500ea003424a90e30f66422481f86e2824301141cc40c5801a069403a823302a6137c25080c50c5e04541748e1b0ea613dc31884830252452c2c786d90376009c09080070efd054e06286d90dbe1fa43d987ab0336054c0aac1251021054e08a825f02ba1bbc37187190559031636f80c50ea6054c08a84d9101209fa0a9c0c503361b643fb87231021031636f823309be1d4c0a980730c5e03142238fe30f661e342448fc1071218d41e4853b0f0a0a92062c23309be111c3a9862f09b2031431a8155054b45ec2c7415582a619843c283d3074903ae82888a52081031622f83871fc61eec38487b30f1a1ec43a187af091205540a3823309be01cc31784471f821b8c07584030d560a943b386610efe031424240eb81d6463c139877f0517029c1f682ca84ff081c0548fe30f761c243d88073046618bc2238fc1231e19cc80d877f016e16241d680a70b9a109a119c7531fc61ecc3d5848910561bbc40490e10dc5069603a86dc82f30eb4212810b8b9a029a062c3a1078a0eb203ac0c500ea05e44158a2f063e00345c184890fc6042a0bcc179001a2e5420d8a9a82f301d40068b83145e3f8c83c87bb063a1de4085cee3153503160628075026200340bc86a9021620ac0d288cb11921bac5128fe30e62117c18f87af00761edc80c8167094e4c5a0d2c07509420314354800d0fd216243d787b1014e32542a9837d18de2e14518868708be21a48b5838707da0b2c5bd410b801a03140bc86a9020201d45b687e90b121ebc80c8c9518de2e5c632810b0bd245ac98b80b708e63f045c0417980ea00340bc81a516da124c32c87570202289431f852b1ffa41e20d2c17900ea003441586eb144a122418f87e31dc62a3a0bcc00d00ea111c3f487af0f621eec3da9019192a1e543a187790fce31bc0bc866b1056069435584ad09521a8c3528fe7080a289c518885b10b20e241c5848906fa029c13a80671d56169428f8919099e0c743e28ee30a9d069603a817905d220ac00687e90f761de408a8635057a41440d28a2722b62a4a0d2c075094200343f487af192a31bc3da87e70f761de43d887952032111c0628489046627e454e85c7262e0df4330840901a20692119c63505a23b8c1378dbd0d0e1b3c33081a585ee029a0bcc00d0fd21ebc64a8c6f0f761de403a8179034a18fc5cb8a991dc631942f441a5801a1fa43d887430f5e4064223807502021aac80d84ad01523f9c1198a2c82f300343f487bb0ef201d40068b8115261d5c7719003144d01d6006817900ea06944d693190201069603a8977034a029c13a800d00ea05e44d38fe30f5e325463789b10f6a1f9c3dd87791dc60c7448c85a50f22268a10cc3c10cc20d7c32683e30d29069603a8179001a269c7f187af192a31bc4d886610f761de43678977209a3b8a03ac179001a01d48fb83790f5e01e464a8c6f034a)) (q (ReplayFast.packedGroup 6 0x3c4103829d034901867388c81062a3992026c02d1c5100fe27f86a9251624fa016c01d009a2aec00e803f009a1fbc13a80a7005a110c00681ff078e018473c404d803a006401f80a9009a007401f844d1cf200b413a80a7001a07fc1e3806180f61b1c30585fb032100fe0168091003a006401680a90b06087401f80a704ea1fbc3e984c91aca378c70a87b10f2a0d0c20583f507ee15d201fc01d0032087401692c5072a0ea403180d909920034030803f112101962cf8abe80c7378c73c8e650c1617ec0cf85051ce2068473a406181b2132401f8abb08622b0c8858ae7078201d40df403f8876111c55f8ab722160f1c4fe8ac1064611bc236402d803a0064251802d007e003c73980631c8500fe016801d003200fc054804301a638fc1a2804d8fa6384c39540438886113455d403f805a007401f807f008639040318e708087007401f801900fe00b402181a7010e38fc1a2804d1ac24a14177404d803a006401f807f005a069c0438e3f068a1f4c3f787e90f761c243d885531cf2010c2b980b10946013405480b700ca0394044868d055a1ffc39486f10e56018445f8135115608aa044ce3f02c61bc409a8d9b02521462043c0e101b213241a28c791ab201961f2806480ff00b40d380190d72034c06080d907ca06cc032c5bf036a416a01fc03f003a006401680438d62071470680631c2900fe00e8019094614ec0ad802d006200fc0218df51bfa018e1a284c88087097429a928f097900fe069826b01b209740d9402d852200b2018c573011900b600c86b10349007600e814b005a028c0ba402d803a035401681d503d637d2016c01d01aa37c40ec8e20803b028c00e802b014e00b401f807b042a143402180651db600c40eb827300c60d847194065810e010c00e80a3007e01ec286802b014e0354030903d00ca01fc3408e32810f010c01f80d51c0238b40e98e4280ff0074016802b014600fc03d850d014e0184296823507ba40f4335804301aa01941128df11c4238c471386a9051e365414e82c11c3d01962f68dfd03a638fa021c0a3007e01ec016802b014e0074021868f0ffe3b6c030c2551cfa38bc2f68e828087028c01f807b005a00ac053801d00860e6c76d8486808700fc016801d0d26010c1f0813280870074051803f00f6022c016403f8056029c13980430946077c016803f003a141c0158e2100fe38a403083e51c661a3c1ed856480c300ac22780a680870074283802d0056028c117804300ca01841f788d5046a022425080630a6101860518e091a12025c00e822f0086021c28383e507a60f741f08e27093238a41ff8061010a036c93c8e2f239214b42bd866b05e20abc1ad85210c4e121414081451b29036e01b80a31c12025c814406580560192016c02b014e09cc63b402b814603542ed802b005a31d40a8821318ee31cc0ac81d3094631e464282ab03e23222016c0a301aa0074016860b0c02085406d905b04c9036e00e80a30c1601ec2e8821507f2180406a826304ca4a5c2df8089024a043c97c83e507a6057c242847101fd00b601580d506c6007406d84a30bf23d8c0518e1d1a3239e47448e6f07fe00b206dc5db014610fc70e8e8703ce0aac0f88e8a8057028c00e86030c1a185c10a802b1915028e06a801d014605443588daf01b631dc10b8c8502b2095c64385e1014e185c645415998aa31dc06f8c8081b7028c06a81510d6205646f880db1a0d05660ec81d51c42028c00e80d502a21ac419b8e330d1e185c370415189da052e0a581cf03aa37620a5c0d520ee37c2051c0d5003a071c0ef80a307ca05440a58df482a3007405183e5038e07b40a5c15911a9028e0e3801d0146052c0f6868f0ada072c6ec8e2902a20fbc1ee8e27007a14141bf873503f60e3c19783ff043a34220a8c01d0d1e37642b685db0c1618047168e2f0ae205447b1832e82a300740838a85007a365471381512539072e00e814b038e028c0f6868f0ada072c6f181ef014e182c3008de71bd215c47b18de109fa0ff475987cf0f4e3e24206826f0aad07be2f385ed1bd247246f341ed83be42a46ee414b838e03541b140a3838e03541b181c703be03546fa801d0d1e028c2b68dfc814700740e381df01aa37d43478df10146182c8e480a70bce380a051c01d038e077c06a8df50d1e375c6f88e010bda029c3008e030ae20bb40a8814b1b2214c401c80a3020e0ff46fd41df81aa07b46f881df1bad07b60e981cd1bb1079e06a86b683af035400e868d0d6d06d6087812502bd04ce1f6868f0402029a045c0430266052c031808a8267010c28685310ad219fc174840f0115035600e929101aa04140998daf0d6205d614881a481ab007408281331b5e1ac40ba81b501aa38340f58c74836b007408281331b5e1ac4251800d0a1a14cc0d48289055e06d412d8580836b0074299810502660034144850d02ea09840324175803a0414299822502ea04cc6aa8daf097a128c3588e2d1c12026c94687490ed60c14112801d0d5238cc71886170d0207e20bad2910039041600e81051bb205d471081e5252231da0bac0f1003a14cc03d8507251e488411684bd0c1a1592082c01d020a04cc94884bc8267166c00e4105803a03c403d860d00cb09cc053401d803a0194048c0f100f50196032801d026642043688091020a08bc084c03f0211) (ReplayFast.packedGroup 6 0xf40098ccb198a00dc1fe8cc70062001401f804319a100de0188cc5006e324401eccbd06fe1cb48258354806f00c46488cc5007a004c6658573020e176c668803700871a04809403f806e187466840379992324400280a70bba3334122824b193e076c1fd8c628063004c002821f006e33143768030806f145c02840318026332c002821f18b2025c01b80ec802700141108005002608446554021820607f2009c0051922089c62c80970026332430780210af6333493c8307014e025c93c874b0dfa03cc2248cc705460422010c0050c1e374a009cc91000a089c62c80350a1e13e48378005044e316404b81f30e5a412c668839d00fd0016658803101ca33340098cc7000a332c2f080e1014d00160188013198e183466881c10062004c663860d19a221cc3708005196200c40098cc70c1a029c668827504e61a3433d8021008e11ac1e7848501ea05b40588385024900860028cb10062004c6638cd118b21abc0688c6300da0614060400598da32c401880e5199a004c663860d014e3344139846b08ae0f5c2068cc5007e32442ce84a3195631642bb8097000a49e464f87470e9a14a481d876d0ff616f466786b30d020082002c0310026331c306800519a100fe06681c1199d004e01880e5199a32c42f380a701fe12e4009807b007e093c86f403f8992004c03d8cb1036212e41a082531985004e01880e5199a332c2b88cb10bce029c214862301be316425c86b11956004c64f8529007e1d043b685b50b6e1acc21b83ed0d8d00fe0188cb103620394666826f250a4232009c50d00920284299806b04b2004c0064031996200fc66380df09723164018829b0a72128c12e815a806300fc6588cc701be316425c8cc90132332c0ad804300b61ac4655803104ba327a04cccb1199200fc66385ef014e31e406f8c59013232441d48395016605b463682bd056a0dc428e85b10776068c6624099996200fc66380df0946316201fccc9196200fc04c8117014e17942518ccd18b203448ee8c62813300fc6648099196209bc66585eb014e06c46688607199a035c06d86e70fa1036e28f8ccb09e617ac0d886a9199e036c33585490f8a1f1c82587ad1b1a0acc8468cab03761ac407586ec81b715c428f8cd10bd606c436386b30b6a45143ee40d7999632c42f580a719a2181c66685710a3e13cc931840d0b6e1f7466587ad1b1a168c82886ed0d6242346554099999200fc6588ccb0bd6029c27981b1034e33443038ccd0ae2026407882150166049411582770d521d3c667904b05660a7c08f80da8133332c65881b10682330c04c8c59042a03441298c62813317ac0538cd10c0e333427986b11956035c3e387dd24ee02647f6403f999232c40d88c910536043c1fc8ccb00f608dc2f580a719a2181c6668571007e0d0463c8cc302da31b43dc824d23e21cb464f92630f4e10347c4403f814e33443038ccd0ae2147c21481b10fde049409486f1026e3f5401c8475007e45242ae4129832a105412981b8824b1f4c3978c791b6e05b430d872902aa428a087c10f02e231e2087ccb1021e029c08bc61119a1043e62c80d118c617943fc8ccc82130dfc66240ff8c163342072cc7902e232c462c80e5042a095c0688c6281cb141c2fc923881c3185c66840db98c632ac8498ccc8183050c30d40698182036c0d5812d00d1036e06d80c1025a028c18992370a31036e070827b08ae05a407080c101b6061412580a51cf103860bb80dd045e0a740a940dd818204b427780db82de063a052c0a50dc103661f6844b02c903560b48457000501b6346867b0a6201b2069cd1f1936037476340c1822e064c09580a385fa0032046cd891b0a17746c340839b9a0322013c083004d022e0cb800c804f0204013400b801606f2043c64b0019018616d8382809b173432f402d809a00b4719404d802e09b40008451087a112448e87a117fe013424385a500c2087c05880b31bda092c12283731c0e2aec52881cd0bae3b3c60b406184961952026c001089e1124228843d17fe0eb411390c70ca9000673c80f1009a3854046801d00c20004396904b011638fc0438ae5048a042473a8207212636646b04087811638fc043868f0dc1022e000872d2096023400e80f1009a378c70a81cd1bfa091473a824321263582000c04d1bc600041bf8e6480c3023400e8087009a378c0008e65007a320403081cf03ca37f471f85330d1e07d40fc8e731cee022c49f408d81e202440468e291cb2028c1248e74814701346f180011cca03c40cf872d1c2a0a641208dfc811b0134078808704da01ec046866b0d3a024496a8139018e36d2048c31d01dd02363708087809a378c0008e6501e238542ed827b003a01ec0cf872d0f4e021c7388e790bf639d409c85770a3e19ac0f085b4810f0134078827b00f6182c73c4001800201346f18f63190200bc0438e7309fe41bc045c72d209603c43de8e14810f00047b18c8101e201346f18e15010e089c68880cf1ac2090c6fe8ca5049639d2043c0f1009a021a000c0f1009a0004044c07b010f4b141174001809a378c73884f901e2385413d8001011e34442888097006a41bc396904b00ff07f42b7859880eb0cd40064001844e39cc9a480f1009a378c70a80d30a2a39dc35483050ed21d94816904b127e0004946406380960e62026c04d043e))) (q (q (ReplayFast.packedGroup 6 0x3662ed846a814f0364053404d809a029a079c5db08ad02962ed80a4805700ac05340ed8596029a006c1bf0019006e2ed801a81cb0a1c05340e38bb618ea070c1bd014d037e1be80a681b700340ce80a681af176c20e40d5a4fe0032069c3b7014d03461ba800c8187029c061800c819b442c00640c18f16003205ac5db17b902be1a7800c814343c4006409f8bb64c7a04ec00d21ce029a04dd021001902662ed8db4812f0d7400640958bb64d72049c5db167902362ed931c80ff176c99e407b8bb64ca203bd2f9001901c61d480a680df1b3c053406d8c22029a035c555014d015e2ad80a6808f0bcc006403d8bb61a7201cc115035900d60d780708053002c023827b014e00a422782e302d100c612380508053022c023827b0d3a000e0238003047a091c014800b20a23b1c7798fc51f42054c789908d0e8e40b41618f67052a3f1c49f8039006a39e46e7816d1a7d00967638ef303a23ef2001c08b008e00c4001802504f63d8c961803c80ab186c000404f9d8e3bcc6c584c11e2500f6053800b0d3a05ca019c3330019000e001850b004a4102018c04704f6029c005803c800700a4023827b0016414401982270422025400185c10b1615e401888130136025c67d403d889e112421e845100ee2ffa019c0252082011c0149051001609ec0538033007a13c40b480d5011a033c35e820f009e01547888ef109823b1202ac5dd1d82194c776404f801641447878eef09823b0a01ec00b084500c66b580cf1a4100a60148046804b011c012802984820142012c00d009600a42858045008e09ec0058197004a1a74123839700ee05a406a86d51a7d00a6025804720a2002c13d80a7008a00c41cb844f0a22000c047803d005100c6025804f008e4144005827b014e0154103804500d612041d6882701aa00a4018861b1c361b82018c031014900a6022804b0052002c828805680d7012c0239051001609ec0538055008a00a400a841f0782209c06a86e100af034c77980571f79015602285c1089e0b8c0fb404780aa011c1de800c808f002c023806d269201aa036c00b008e2cea035c00b20a208dc117821d04a6082202ad051001601540258045045e093c10440558016011c8204049863a0142023c5110a16056a021c4eb06421152017c57b084d004620b8c8b019e35a2005c0f120a2002c008809100860f5c1ec808904f6091412484570bae011c34e8eeb005e3e8c6bf8cdd08ce3ae2008d1dd103617f403d400b812241440058429070e0124136827b00aa02dc0c580110a22023c05480e70e061c1c3ca87b5097e2aec500915d10850046828804904f601540c5824700860f2c8e393492082081c00880250c3618c40a485ff052a054a02ac04904f6115c02183cb084d01268288088805f3a7c6578f151ade3b5401780550a49011e288895e8017010c1eb83d920a2002c3e183570c3a011c22b85d70d39011e02183d900160f5c82887c3008e091c29e823d0121011e02183d707b2414400587c306ae18741e5806c8017002c02183cb048a090c13d806c8017414402183d907ae01ac023804926924b140054049866202d2023d05100860f541ec83cb07ae01ac0d480470c22012411b815502e20572035d05100860f641eb829b008e0f2c1ea80a704e601bc0358ea680df414402183d507960f641eb829b014e09cc023806f197601ae035804880df414402183d507b20f2c1eb8047014e09cc0f48f4700920a6c035c2e90dc1012614d82ed0d0a19f415d84850a9603e4146806f06ea04ba023c06b008e010c1e5804904860914036c42708ad0146012800c809304540238049009e010c1eb83d920a20a6c2bf806d03521464176806f00a101b600c83f102220812035c0470092414413d810480b73a049088c8a80a319f402840478092010c1eb905107b2011a028c04307960f542424049809e010c1eb83d920a205b402887c303b6053c30d806904760122028c16d009e414402892c3046d01460b6804f04720126961808e808f48a420c8ee0808711ac021905100c60e5c1ca8236808709ec235403f8dd62b0455d87d3058e25ea01bc3f321ee0db4202403186721a72009c44b014d00160d880050026333c0188221041a087c6658cab18b21aa41829059041500c6002827b0362004c6678c910a060014053803119961aa401b8ccd0ae217742ef8cc9198e00fc655820f18b200d483787370dea164415186ec807f029c0188ccb006e33342ef8cc70bba33240098ccf03621aa464881f3011e1e744118cc4806f00c46658013199e06c43548005047e092c6558c630b720bba018c013199e324428180050422089c6558c59006a41bc396904b006246d46314031800a08446558c910026333c281822718b200d4837872d2096025c002824b03fa15dc6664013806232ac002820f0026332c62c80370802331c668861d007b11a434e4037806232ac002820d192200dc39a86fd041e316401a80af012608f46314037806232ac002820d1922083c62c80350026332c27f906e8063004c6658031192200dc01e8747205a1ee48388c6c807b00f40098ccb00861ccc177803e8087004c665803119221ee41508c6c807f1dac0f980130062023c0548ccb036200141368c4b189a4a3404e809f060a1a9c07184ae807b00c46488355197900de0188c91198a) (ReplayFast.packedGroup 6 0x3ae917800481cb176400240e18302001206fc3c30009036e0bf800481a736c400240998132001204ac0950009024e0498004811b0234002407f80fe001203dc07b000903167b580048187446400240bda21a0012058d2650009029e8d38004813b22e4002408395f6001203ec5a7000901de2a1800480e309cc002406f84ea0012036c585000901ae2ee800480cb161c002405f8b12001202ed07b00090166217800480af1104002404d888a0012023c449000901162288004807f113c002403d86de0012015c5f5000900a601e8004803b17dc002401781160014228844909863054002844908a21e8455d8c6f06420502009c2e30ff20c9a002c0050262034430d8013002e036c00e86ca802700a4009802b013a31140028029005630c4247832100d900ae00280290026047416987a5092a438c3d787b32112396c09f803f159a00ac571403f80e6029c00281310cc201bc44d8065158a08648c4816a802700a40098c41186e00ac06d8c4880570b1c002402980260014014802b185e036c621805f01a22992015c029002600ac00291f70f5e325463780db15c100a60158005008a47dc1bc87af0f6201cc64a879518de0274002811d05a61e9405380c5078204c401f925d158e005c01480c901a20e84312879f1411011604e802b159200140688ad700be2802015c005026201e400b802b006f034430d4013808e19ac02280370026013400291f70f661eac3d7875d05c2126c098811d241a061c1bc404d81b6013433580d105c90136009800505c219ac190848d01a211f2009c00500ae004c09d86ea8027001424d805721c61ec43ca80470262111c068861b040e02a40098fff000a01343d987ab0f5e40647f584610e1e297a01bc00502620bb40354013888e00dc00281310c3600040098a590836016201bc0050936438c01b87b280b3001424d90e30f6642243d587b10aa61ebc2588c2308ba22fc9068e9908560164315404781fa001424d8047009a01a418e805d00db0efc56a405da1160012026c00521162cfa023c0fd000a0b8433590b901a214fc23e4045800a0b84039804d01fa01140688046808b001403982e1009a03f402280578cd6034457f404d81a201cc00282e10cd604c430d82070152013457f89e714aa187c1378a06809b0014098861b040e02a403982e100ba01348fb87b30f5642240db847522fa1bac30f826f13fd013600280730cd643bc23e40478cd6001402290b908f9011609b8004806f001484485e280530e1c8288036800b0344002400d855a0454321400580ae00a4022806d00e2037c0028a69064231bc40f87791dc62802002c07100ee0ba41c684a101be04540148047182e30cc56b826f05a2005c0068005061a02c40628027010500161c4807d000a048478f4047805201b403880c300ee0ba41c684a109d2454c7f788cd0f2612ac05e800d15922b0c05480b3008e0132061c4e9157501c6036802900e2294460980db05ca0c7c3509141103e1de43aa8ae680e300a4038801f15ce13a40458c4280e309f406d8a6514d201c4190802880e300a424682df15cd01b6533806d005231142748ad4808f10a4023406d81be2bfa022c08b008a015a023c4070712004a022c029008e0c7c33b8045088e1fa48bd87bb0ef23b8c0368ae0808b01140368804808f011c036c2e9071a1284006815502e21fda006c01701e2038403880d301ee003414f8376808f01b4023802901160c8424990e30f661eac5398a61206a2822036c04700da00a424990e30f761de43aa8a0680db011c01492150f761de43aa8029020218fc4ff4047808e022c53840478052294c3f487af192a31bc5374045a2960ada014c0290cb6042406f8189008a037c2dd873d1602205c40e84cb0ea220643b085530cba048c08a82e900da18d415c8283059a070c0c180b7017a1dec00b810b04d2011c1324091822a1fdc0aa820680db037c2dd873d0f4221a408789d70ef5011606f85bb0e7a2c0440b881d09961d442a981230f42414408a82e901d60af4022863510d2060c05380bd0ef500a601487cb088e193c92c87af192a022c30c8051063a2c04316402980da00a407687e90f62154c3d7808b22a617543b983670d1501b6036810b00260b8a036c02901da1fa43d7801700da045c00e878080db03c4048916c805303b43f487af01e2022c00b84a1071a454c06180c5005203943c480bd02fa45b408885a5063a01b4131826724d20852061c08b071a12843f487af0f3203c400b90bf0f12030c3b98fc10c6a0ba4070800d06ed03b604587d70e7223348bd80b70cae10a4226817880af186c02b8017003a1bc202bc61b00ae03b2014c029021d03b600b801d1301015e30d805701b603b400b801d22f6261a076c61b002e00744b0405780ae111c226843b018a0f044e680ed0053042c014405781b6186c02b84290d8e00b202bc0db0c36005c00e800100ae004c4be89612502261a02bc61b01b6005c00e92310f5e32544b089871306436c4c2400d80ae0032084c1090cb5045e3be82710f3504463d887950f5e1e6435f87210b4a0e840cd83e70b060e1c2b14071840601c410a410982121e82087c3c10515042600f85d2820f1b0c01e4105849600a2035c2dd00f20012006c06b0019040e019806881ff08fc01440f98bb6477207ac5db0469)) (q (ReplayFast.packedGroup 6 0x15600b803b008e01bc7a0805f1f86089c69f80ab04423b1c1088f130b4a15dc0fe8747205a0dfc0018faa809b00ec0238054806700ec162840305f500b6289808c802f022c01680170b7500b6045803b00e2160c0268017005a01e43b992590f761ed438487e700ee01f4019853b00ca0072019c017005201841e0803300e60f44079802f016e0194074407d8076005c0148061009a04e404c869705d21c7489186f880ef00ec026801700ee01e43b992590f6201c42c180290d16373c0cc8fab08c23f1c80d813904061f847894079807600b40388583009a005c1c3800b0ee649643d881350f2a158c3c4402d8076013403c800b005901e601d804d002e1dcc1c4802901b23eaa03bc03b002e040c30c804d0fd21ebc3cc807700f203cc3c48001219a186c1d0814d022601ea03cc03b00e2005c081861900ee0eb407887e90f5e406403080ef00520c7409d936d016e007a03bc03b002e1fa43d8855301fa11943b940718076019c03b80f3081a1fa43da87e700c2005c05080f10d16017c78c871d00e2030c087851f211a45fc8ac40778076005c05e808b0d1501a601d93011e750196038871c80c300ec0068061002e00f4060868a80c300ec0798047000200ec03280f3008e065401d800d007a01841768f6680cb019402bc087007500de06c8096805b018c02b40178076011c0168017006e026c0514037805a005c03b8036805b00b4385803b005a01a42f99153101604043ec87df00f101a600b80cd00d100de006803a802f00ec04e86b3002e00a406880370942028c02f80f100a20c7405d863505d21a6434b86510a76049405f807d001e4a7c78c40bf80521a5c29780b1012612840148171017e2a240b78160817f053415e80f504420f8408f81990fc234fa05dc03b0d42017c355827910161c3432d40a38e7a45ec316409d807600b4032800d032a1c2a03cc03b119a3fbc8a98301017202ec25581670f261da409580ad0dd101a601d802d0e161bfc075878680cb00ec006829680af41441cb850b0a22023c11b823f005204b2016c131006e00b200ac01500160322019c0c908f203dc8af402d805a00cc0f18069014602fc25a402d80761acc098802d0cd60034369402d80ae198c359862d0d4200ec31680ed0cb6013424a84bb0f621d0c355803b0c6a196c014802d001639bc327838908c201e403983e123f604da02bc6b30236015c014802d085202741e0807900e60f8406286a100ca1fbc09e875080cb00ec02f849509763f543d882cf0e86200403240c582621b4a04ec03b001a1cea03cc029191601e409886ca80af00ec02b809181b20002043c047020d00ee043803b0e71021e01d808680f70ab41d9403b807601ec0688a51014e1ebc64a8c6f0116295a03dc01702f600ec045807b182e0394097407b802e00ec274917b157501de1c68090807700ec033c08b005100ee3e987a1008a00ec37592590f66422403d903f0e29019634d86970cc200a201dc7a1008a1f0468d87b30f561bac31f80670dd600f43d0804524b21ed43f387b30f1a1eac3d8855309121efc3e980710de61c5403d87c1210e18fc03b80d308c6125c087866f0ae200ec03284cc80f7122441587cb240602843eb4067823a1f4a00fc02f0a5e0172006c141001a00f400f8e4900be3dc40378f27044205bc18d401f80ce007c00682d115a5007e00682df0282019c00f933f007a28040ca802d01b20272006c0670ba61d4406d81090282003403385d3007a0504062933f00f5031602f933f1ee1027608a8127055a057a03dc5d3007a1d4403d863f1ee9019e0338141007a027402f8db71d0e01ec04a8f02813b0274033804d22f6051204ec0670fd21ebc3dd8c950ef20274637831f1dc6022c570409d8cee019e068804d0292346c3d987ab0f621d0c3d78c95092600f402f810b00de019c09085a500ee031404e80d5141103160a48493009a346c3d78c950f621d0c3d987ab007a0504085805f00de048429d80670b4a048c3c18f71018a186c110859482171fcc3fe808b0c32040408590688293034433180a701161ebc4578a70828301240688109009a0504331874524b21ebc64a90a5028b022c2ea4141809a0b3c0a0864f1a361ebc64a90a501161dca0a0c04d1a361ecc3d5864680930124045814101e2034402f82cf028a0ba413e82e5034a20341418a8714c905164b589eb09d226020a0c08b0052017c09880d101e2186c0378e871c66089c09d820680930b3c03780a70f761de4024834c827f1d8c6dc413b8526069207bc29501ed04a606c81288273143c02e41358a2202c417140e585a20392099cf210aa20bd2094c0f300160eb40c64097875a03ca043cc15010e307401e812906420c7c610809714a9021e60a808713aa0ca40688a54810f12840998c210cc2249408a82e906d2021a099cc1500de005c8bd832114aa10b441589d4825f27f48bd8ac0820f03cc0004005820e0012096c173000903e607c8004825745d400240f581ea001206cc0d9000903ce0798004814b0294002401b80360012071c0e3000904a655c800481af035c00241258be20012091c45900090486195800480cf019c002411f8462001208ec6710009045e21a8004822324a4002410f9d560012085c5ab00090406304800481db201c00240b5816a001204fc09f0009) (q (ReplayFast.packedGroup 6 0x3c00f80f3004203fc047821b048a04b2010c0f301fe023c10d812d004a092c0274003802e001c00f85110162000a00bc00701e6007c006800f1d8e3eac0cc837f0e661dac010400f843e08848288036801b00340038056801b003c003801f004e03cc7a0803d0cd605c4693802f001a005c11781a520a23cd40b78db9053e00e200bc007003e3d0401e866b0afa085c04c8ea31e7241d439b824d0f52008c76c400d804e001c00f80f31e8200f433580290cc2005c046809f005a1a3c2888f3f045e0c0c79a83b5001a013406e8db8801f001c00f802701e605c40074039801a3cfa007c23720a2003a00fc045003e006a00bc133002d00de41e803a806b038400b403381be00ea006c00d051d00c685f803a805f02b401d402b871200ea013c06f002d00860068304803f016401d401d801a2b1200dc00d185100660068c22802b00346224013801a2782008c00d13d1002e0068a5e80130034533400781a2005c00680050026022c014800b001201bc1d680070022035c719861b055a00541da8027029a051c07d8349053e006a008c03b001a005c00c85830026022c01480090442007430d8d19040e3a046f680ad003e322c008816b048e0c7c731401f8082021494d80530a4a381a00ec0190026022c0148007012601fc00483ad055a005401c83b50102043410383a50062007c33440198076005c0028013011600a4005800900de0eb438982ff00323a1c30d82ad002a203c7af833f02ae3e8a00cc03b002e006400582ff00de1c4c2018e6f1f5a186c03582ad1f6a0054124880f1f3e0cfc7af40198076005c00582ff00de1c4c6a08d191a86186c03582ad1a8a0054124880f1a660cfc695401380120eb4054801301a2019c01d8017001a01bc719861b055a0054039880f0c3e3c9c1688ad4802700ec006801701a202a4004806f075a004c156803902aa005403980330c3e2bfc56a92db09d23112009c03b002e003400280090152034410f80b300de004c019861f15fe27a456a83c10252164c11486611889004e0068017000a186c004807302d604a401e8aff00b626143af8ade8013034400b800d000a0f5c1f0806f00260024010803d0d0219ac01580190c36045400e80cf197232cc1478c6a803b005c0028021007a1a3c3408029075a0f841eb83df002610a401580190c3600bc07c80a5063a14ec0378161023200d400e858304a6085201ac03b001a1f943f5901914ea060c3f48a66805f005c006866b00de35c46ba92db02860a3c6a5402b80520eb42eb80370149008600b803b000a10a41f083d70026002429d806f075a00ac65d871f0042026405b802e805700ec0068017000a00ac1f183eb08520f841eb8013001202ac1ef853b00de033c01082d90e26038c07c8583042e02d47a6801d1e021fb491080430ef23b74498834c804300ec00b800d00de0084201801d0fca1fac80c8a750fd24c5c533402b802e003401d800507ae10a41f08013001214ec0378aff012a2f6c389871f0242033c20180218062360a004c067002e004c03783ad001234a40108d4300fe024c04c8507015e091c0174021801a03c42d78d248027005c01d800d015214ec03783ad0026299c01980a70c8a1ed43f380828027004c29d83ad084e00ec00b800d000a01bc21485a500561f943f5872714ea1fa42eb8c448027005c01d800d015200140378429016e039c322870114ce406498b400580420c9c065804d0076005c006800500420eb4156801307ce3af429d804700de0b8c2d28a6714be12240884033802e003401d806f0065004e00b800d007600841d6806f000a004c054804b00f601cc75e80338c3e299a009d0510026008601d8021008e00140198195000100ce0068a5f0076003453380a70f661e342488389022e281a010c0d1001a005c037800512e2022c3338a72801f01a469340058042003c0199051043e083401d80ef048e20f400284228067005c01d800d008e01bc17a8f3b20a201a469386b10b5e3bfa010c0170076003c023800100de088425182171a4e3bfc0558021034a00ec00690511e6a413c14f87471b6e3cfc3fa8501027e1922010c03b008e05bc000400f801e00cc28880210162108a010c021020a003a019c033011e0084007810500c60c9a019c02101fe003a010c03b001a005c0078047000201bc17a8ea300421444044821d01c5003e00680170076011c037800f05ea3cd44118ea2804308dc79d816d1b7241ac3dc400f806a003c1088423049203ba007c03b008e012417d82a705f2003c05c806d0066083c01081dc809300ec02388150002012475d800d0076011c7d383050ed240b483787b9015a37140b68d348093003418287690eca40b4825837f009100d601d8017008e091c01a831f08b500d6006803b002e011c000824702f60c143b48765205a412c024837f1f3a0c8c6db8035067e203c7ae4035848600d2024c03b008e3aec0248d1d0826083c3de8e9c809300ec02380ab0806413c76182111d3900d601d800d008e022c0e48ae3006a312201bc247084d0036006808b005201441248247009200dc21380f2809300ec02380551f89003601d8017008e01bc0458029009203c400680d100be01847a58f410c3614bc06c84a1034a05bc02e80c7053e1a5c54483e102c1018601d80170092104419e80750051) (ReplayFast.packedGroup 2 0x400180d902620344026400180060004008800700120364002801b006a022c00a400180061f6c3d9878d092203640028001003200ac08b801c8003000c01f80d900021f6c3d78799006200cc00681950015003600180330025001e001803f032a0242001c0670006005c006800701e6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31683 : (runProg 6 (evenMask 217) (s31683,get4 s31683 0) p31683).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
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
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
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
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1334 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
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
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1550 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1551 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1553 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1562 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1612 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1613 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1663 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1664 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1666 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1667 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1670 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1671 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1748 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1749 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1773 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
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
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1898 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2221 := (m.upC 42 0 [46, 10] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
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
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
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
  have Z2329 := (m.sepC 45 (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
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
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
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
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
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
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3954 := (m.poolC true [47] [16, 32] 0 1 (by decide))
  have Z3966 := (m.poolC true [61] [16, 32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4061 := (m.poolC true [11, 21] [16] 0 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4077 := (m.poolC true [11, 28] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 28] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4081 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4083 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4101 := (m.poolC true [11, 47] [16] 0 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4209 := (m.poolC true [14, 28] [16] 0 0 (by decide))
  have Z4211 := (m.poolC true [14, 28] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4213 := (m.poolC true [14, 31] [16] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4269 := (m.poolC true [19, 28] [16] 0 0 (by decide))
  have Z4271 := (m.poolC true [19, 28] [32] 0 0 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4325 := (m.poolC true [21, 28] [16] 0 0 (by decide))
  have Z4327 := (m.poolC true [21, 28] [32] 0 0 (by decide))
  have Z4329 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4521 := (m.poolC true [28, 37] [16] 0 0 (by decide))
  have Z4523 := (m.poolC true [28, 37] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4529 := (m.poolC true [28, 41] [16] 0 0 (by decide))
  have Z4530 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [28, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [28, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4545 := (m.poolC true [28, 61] [16] 0 0 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4557 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4585 := (m.poolC true [31, 62] [16] 0 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4589 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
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
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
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
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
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
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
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
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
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
  have Z5833 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5989 := (m.poolC false [3, 27] [40] 0 0 (by decide))
  have Z5991 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 15, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [15, 18, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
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
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h8 h16 h22 h27 h29 h64 h78 h84 h87 h90 h110
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u29 := negOk (f:=f) (i:=29) (fun eq => h29 ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u14 := (R u78 Z671 78)
  have u23 := (R u87 Z1148 87)
  have u26 := (R u90 Z1307 90)
  have u91 := (R u27 Z1360 27)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u110 (R u109 Z2313 109) 110)
  have u105 := (R u110 (R u109 Z2314 109) 110)
  have u101 := (R u110 (R u109 Z2315 109) 110)
  have u125 := (R u110 (R u109 Z2316 109) 110)
  have u77 := (R u110 (R u109 Z2317 109) 110)
  have u46 := (R u110 Z2329 110)
  have u112 := (R u110 (R u109 (R u78 Z2359 78) 109) 110)
  have u106 := (R u110 (R u109 (R u78 Z2362 78) 109) 110)
  have u102 := (R u110 (R u109 (R u78 Z2364 78) 109) 110)
  have u126 := (R u110 (R u109 (R u78 Z2365 78) 109) 110)
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s31683 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3861,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u87 Z1071 87),(R (R Z5203 u84 84) u112 112),(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨Z1959,(R Z5819 u102 102),Z1959,Z1959⟩,⟨Z2871,(R Z7316 u16 16),Z2871,Z2871⟩⟩,⟨⟨Z176,(R (R Z4269 u29 29) u84 84),Z176,Z176⟩,⟨(R (R Z1253 u72 72) u84 84),(R (R (R Z5322 u22 22) u84 84) u112 112),(R (R Z1253 u72 72) u84 84),(R (R Z1253 u72 72) u84 84)⟩,⟨(R u107 Z2239 107),(R Z6773 u16 16),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z3089,(R (R Z7391 u16 16) u64 64),Z3089,Z3089⟩⟩,⟨⟨Z474,(R Z4584 u126 126),Z474,Z474⟩,⟨(R (R (R (R Z1540 u14 14) u22 22) u26 26) u29 29),(R Z5469 u22 22),(R (R (R (R Z1540 u14 14) u22 22) u26 26) u29 29),(R (R (R (R Z1540 u14 14) u22 22) u26 26) u29 29)⟩,⟨(R u49 Z2530 49),Z6902,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3392,(R Z7577 u64 64),Z3392,Z3392⟩⟩,⟨⟨(R Z748 u16 16),(R (R Z4947 u84 84) u112 112),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u49 (R u1 Z1697 1) 49),(R (R Z5740 u29 29) u106 106),(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R (R Z2731 u101 101) u125 125),Z7154,(R (R Z2731 u101 101) u125 125),(R (R Z2731 u101 101) u125 125)⟩,⟨Z3635,Z7779,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z3954 u112 112),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1134,(R Z5258 u29 29),Z1134,Z1134⟩,⟨(R (R Z2044 u101 101) u111 111),(R (R Z5837 u102 102) u126 126),(R (R Z2044 u101 101) u111 111),(R (R Z2044 u101 101) u111 111)⟩,⟨Z2889,(R Z7333 u16 16),Z2889,Z2889⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z4325 u22 22) u29 29),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u90 Z1343 90),(R (R Z5374 u84 84) u102 102),(R u90 Z1343 90),(R u90 Z1343 90)⟩,⟨(R u107 Z2278 107),Z6798,(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨(R u45 Z3108 45),Z7424,(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩,⟨⟨(R u43 Z530 43),(R Z4636 u102 102),(R u43 Z530 43),(R u43 Z530 43)⟩,⟨(R u27 Z1579 27),(R (R Z5489 u22 22) u112 112),(R u27 Z1579 27),(R u27 Z1579 27)⟩,⟨(R u49 Z2577 49),Z6953,(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3445,Z7646,Z3445,Z3445⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z5003 u29 29),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1784,(R Z5756 u112 112),Z1784,Z1784⟩,⟨(R (R Z2785 u102 102) u126 126),(R Z7186 u16 16),(R (R Z2785 u102 102) u126 126),(R (R Z2785 u102 102) u126 126)⟩,⟨Z3716,(R Z7807 u64 64),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4100 u106 106),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u87 Z1179 87),(R Z5275 u126 126),(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨Z2061,(R (R Z5866 u112 112) u126 126),Z2061,Z2061⟩,⟨Z2960,(R Z7357 u16 16),Z2960,Z2960⟩⟩,⟨⟨Z341,(R Z4368 u22 22),Z341,Z341⟩,⟨(R u27 Z1362 27),(R (R Z5396 u84 84) u102 102),(R u27 Z1362 27),(R u27 Z1362 27)⟩,⟨(R u49 Z2490 49),Z6839,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3244,Z7474,Z3244,Z3244⟩⟩,⟨⟨(R Z591 u16 16),(R Z4693 u112 112),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1627,(R Z5507 u22 22),Z1627,Z1627⟩,⟨Z2645,(R Z7030 u64 64),Z2645,Z2645⟩,⟨Z3506,(R Z7677 u64 64),Z3506,Z3506⟩⟩,⟨⟨(R Z932 u84 84),Z5020,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1856,(R Z5776 u106 106),Z1856,Z1856⟩,⟨Z2816,Z7261,Z2816,Z2816⟩,⟨Z3769,Z7838,Z3769,Z3769⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4215,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u87 Z1195 87),(R Z5302 u106 106),(R u87 Z1195 87),(R u87 Z1195 87)⟩,⟨Z2175,Z6736,Z2175,Z2175⟩,⟨(R u107 Z3031 107),(R Z7375 u16 16),(R u107 Z3031 107),(R u107 Z3031 107)⟩⟩,⟨⟨(R u8 Z372 8),(R Z4540 u29 29),(R u8 Z372 8),(R u8 Z372 8)⟩,⟨Z1432,(R Z5416 u84 84),Z1432,Z1432⟩,⟨(R u113 Z2514 113),(R Z6868 u64 64),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨(R (R Z3316 u112 112) u126 126),Z7526,(R (R Z3316 u112 112) u126 126),(R (R Z3316 u112 112) u126 126)⟩⟩,⟨⟨Z615,(R Z4921 u84 84),Z615,Z615⟩,⟨Z1664,(R (R Z5723 u29 29) u126 126),Z1664,Z1664⟩,⟨Z2671,(R Z7062 u16 16),Z2671,Z2671⟩,⟨Z3575,Z7754,Z3575,Z3575⟩⟩,⟨⟨Z1001,(R (R Z5045 u106 106) u126 126),Z1001,Z1001⟩,⟨Z1881,(R Z5797 u112 112),Z1881,Z1881⟩,⟨Z2844,(R Z7300 u16 16),Z2844,Z2844⟩,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3868,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u87 Z1083 87),(R Z5207 u84 84),(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨(R Z1967 u46 46),(R (R Z5824 u102 102) u106 106),(R Z1967 u46 46),(R Z1967 u46 46)⟩,⟨Z2876,(R Z7320 u16 16),Z2876,Z2876⟩⟩,⟨⟨(R (R Z190 u72 72) u84 84),(R Z4280 u84 84),(R (R Z190 u72 72) u84 84),(R (R Z190 u72 72) u84 84)⟩,⟨(R u90 Z1287 90),(R (R Z5326 u22 22) u84 84),(R u90 Z1287 90),(R u90 Z1287 90)⟩,⟨(R u43 Z2243 43),(R Z6777 u16 16),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z3093,(R (R Z7396 u16 16) u64 64),Z3093,Z3093⟩⟩,⟨⟨(R (R Z484 u14 14) u26 26),(R Z4592 u102 102),(R (R Z484 u14 14) u26 26),(R (R Z484 u14 14) u26 26)⟩,⟨(R u90 Z1546 90),(R (R Z5473 u22 22) u102 102),(R u90 Z1546 90),(R u90 Z1546 90)⟩,⟨(R u113 Z2550 113),(R Z6920 u16 16),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3399,(R Z7604 u64 64),Z3399,Z3399⟩⟩,⟨⟨Z758,(R (R Z4955 u22 22) u29 29),Z758,Z758⟩,⟨Z1742,(R (R Z5744 u29 29) u112 112),Z1742,Z1742⟩,⟨Z2748,Z7160,Z2748,Z2748⟩,⟨Z3644,Z7784,Z3644,Z3644⟩⟩⟩,⟨⟨⟨Z35,(R Z4061 u22 22),Z35,Z35⟩,⟨Z1138,(R (R Z5263 u29 29) u112 112),Z1138,Z1138⟩,⟨Z2049,(R (R Z5845 u112 112) u126 126),Z2049,Z2049⟩,⟨(R u49 Z2902 49),(R Z7337 u16 16),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z247,(R Z4331 u22 22),Z247,Z247⟩,⟨(R u90 Z1347 90),(R Z5378 u84 84),(R u90 Z1347 90),(R u90 Z1347 90)⟩,⟨(R u45 Z2309 45),(R Z6805 u64 64),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z3176,Z7447,Z3176,Z3176⟩⟩,⟨⟨(R u107 Z547 107),(R Z4648 u102 102),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1601,(R (R Z5495 u22 22) u106 106),Z1601,Z1601⟩,⟨(R u49 Z2588 49),(R Z6981 u64 64),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3465,Z7654,Z3465,Z3465⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z5007 u29 29) u112 112),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u43 Z1802 43),(R (R Z5762 u102 102) u106 106),(R u43 Z1802 43),(R u43 Z1802 43)⟩,⟨Z2790,Z7198,Z2790,Z2790⟩,⟨Z3735,Z7821,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4106,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u87 Z1183 87),Z5282,(R u87 Z1183 87),(R u87 Z1183 87)⟩,⟨(R u8 Z2065 8),(R Z5872 u126 126),(R u8 Z2065 8),(R u8 Z2065 8)⟩,⟨(R Z2972 u26 26),(R (R Z7361 u16 16) u64 64),(R Z2972 u26 26),(R Z2972 u26 26)⟩⟩,⟨⟨(R u87 Z345 87),(R (R Z4521 u29 29) u102 102),(R u87 Z345 87),(R u87 Z345 87)⟩,⟨(R u27 Z1384 27),(R (R (R Z5403 u84 84) u106 106) u112 112),(R u27 Z1384 27),(R u27 Z1384 27)⟩,⟨(R u49 Z2495 49),Z6843,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨(R (R Z3261 u111 111) u125 125),Z7479,(R (R Z3261 u111 111) u125 125),(R (R Z3261 u111 111) u125 125)⟩⟩,⟨⟨Z597,(R Z4698 u112 112),Z597,Z597⟩,⟨(R (R Z1648 u16 16) u64 64),(R Z5710 u29 29),(R (R Z1648 u16 16) u64 64),(R (R Z1648 u16 16) u64 64)⟩,⟨Z2649,(R Z7037 u16 16),Z2649,Z2649⟩,⟨Z3522,Z7682,Z3522,Z3522⟩⟩,⟨⟨(R (R Z986 u84 84) u91 91),(R Z5027 u126 126),(R (R Z986 u84 84) u91 91),(R (R Z986 u84 84) u91 91)⟩,⟨Z1863,(R (R Z5781 u112 112) u126 126),Z1863,Z1863⟩,⟨Z2821,Z7275,Z2821,Z2821⟩,⟨Z3795,Z7843,Z3795,Z3795⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4228,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u87 Z1199 87),(R Z5306 u112 112),(R u87 Z1199 87),(R u87 Z1199 87)⟩,⟨(R u43 Z2212 43),(R Z6748 u16 16),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R Z3047 u91 91),(R Z7379 u16 16),(R Z3047 u91 91),(R Z3047 u91 91)⟩⟩,⟨⟨(R (R u8 Z378 8) u16 16),(R Z4550 u29 29),(R (R u8 Z378 8) u16 16),(R (R u8 Z378 8) u16 16)⟩,⟨(R u90 Z1455 90),(R (R Z5457 u22 22) u29 29),(R u90 Z1455 90),(R u90 Z1455 90)⟩,⟨(R u113 Z2518 113),Z6872,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3321,Z7541,Z3321,Z3321⟩⟩,⟨⟨(R u45 Z633 45),(R Z4931 u106 106),(R u45 Z633 45),(R u45 Z633 45)⟩,⟨Z1669,(R (R (R Z5727 u29 29) u102 102) u112 112),Z1669,Z1669⟩,⟨(R Z2678 u84 84),(R (R Z7067 u16 16) u64 64),(R Z2678 u84 84),(R Z2678 u84 84)⟩,⟨Z3601,Z7759,Z3601,Z3601⟩⟩,⟨⟨Z1005,(R (R Z5049 u112 112) u126 126),Z1005,Z1005⟩,⟨Z1885,(R Z5803 u106 106),Z1885,Z1885⟩,⟨Z2852,(R Z7304 u16 16),Z2852,Z2852⟩,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3878,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1125,(R (R Z5214 u22 22) u102 102),Z1125,Z1125⟩,⟨Z2017,(R (R Z5828 u102 102) u112 112),Z2017,Z2017⟩,⟨Z2880,(R Z7324 u16 16),Z2880,Z2880⟩⟩,⟨⟨Z194,(R (R Z4294 u84 84) u112 112),Z194,Z194⟩,⟨(R u90 Z1335 90),(R (R Z5366 u29 29) u84 84),(R u90 Z1335 90),(R u90 Z1335 90)⟩,⟨(R u43 Z2247 43),Z6783,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z3097,Z7401,Z3097,Z3097⟩⟩,⟨⟨(R u90 (R u78 Z491 78) 90),Z4612,(R u90 (R u78 Z491 78) 90),(R u90 (R u78 Z491 78) 90)⟩,⟨(R u90 (R u78 Z1551 78) 90),(R Z5480 u22 22),(R u90 (R u78 Z1551 78) 90),(R u90 (R u78 Z1551 78) 90)⟩,⟨(R u113 Z2554 113),(R Z6926 u16 16),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3417,Z7620,Z3417,Z3417⟩⟩,⟨⟨(R Z775 u111 111),(R Z4959 u22 22),(R Z775 u111 111),(R Z775 u111 111)⟩,⟨Z1755,(R (R Z5748 u29 29) u126 126),Z1755,Z1755⟩,⟨(R Z2759 u22 22),(R Z7174 u16 16),(R Z2759 u22 22),(R Z2759 u22 22)⟩,⟨Z3660,(R Z7790 u64 64),Z3660,Z3660⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4078 u29 29),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1143,(R Z5267 u29 29),Z1143,Z1143⟩,⟨(R u8 Z2053 8),(R (R (R Z5855 u106 106) u112 112) u126 126),(R u8 Z2053 8),(R u8 Z2053 8)⟩,⟨(R u113 Z2934 113),(R Z7341 u16 16),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u78 Z281 78),(R (R Z4346 u22 22) u106 106),(R u78 Z281 78),(R u78 Z281 78)⟩,⟨(R u90 Z1351 90),(R (R Z5382 u84 84) u102 102),(R u90 Z1351 90),(R u90 Z1351 90)⟩,⟨(R u45 (R u43 Z2383 43) 45),Z6819,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨(R (R Z3184 u46 46) u64 64),Z7457,(R (R Z3184 u46 46) u64 64),(R (R Z3184 u46 46) u64 64)⟩⟩,⟨⟨Z565,Z4664,Z565,Z565⟩,⟨Z1608,(R (R Z5499 u22 22) u112 112),Z1608,Z1608⟩,⟨(R u113 Z2604 113),(R Z7008 u64 64),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3491,Z7663,Z3491,Z3491⟩⟩,⟨⟨(R (R Z904 u22 22) u26 26),(R Z5011 u29 29),(R (R Z904 u22 22) u26 26),(R (R Z904 u22 22) u26 26)⟩,⟨(R u107 Z1819 107),(R (R Z5766 u102 102) u126 126),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨Z2801,(R Z7214 u64 64),Z2801,Z2801⟩,⟨Z3759,Z7828,Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4116 u126 126),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u87 Z1187 87),(R (R Z5287 u102 102) u112 112),(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨(R u8 Z2069 8),(R Z6599 u64 64),(R u8 Z2069 8),(R u8 Z2069 8)⟩,⟨Z2999,(R Z7366 u16 16),Z2999,Z2999⟩⟩,⟨⟨(R u8 Z356 8),(R (R Z4529 u29 29) u106 106),(R u8 Z356 8),(R u8 Z356 8)⟩,⟨(R u27 Z1418 27),(R (R Z5408 u84 84) u112 112),(R u27 Z1418 27),(R u27 Z1418 27)⟩,⟨(R u113 Z2506 113),(R Z6847 u64 64),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3297,Z7486,Z3297,Z3297⟩⟩,⟨⟨Z605,(R Z4708 u112 112),Z605,Z605⟩,⟨Z1652,(R Z5714 u29 29),Z1652,Z1652⟩,⟨Z2653,(R Z7053 u16 16),Z2653,Z2653⟩,⟨Z3546,Z7701,Z3546,Z3546⟩⟩,⟨⟨Z993,(R (R Z5031 u102 102) u112 112),Z993,Z993⟩,⟨Z1870,Z5785,Z1870,Z1870⟩,⟨(R u87 Z2828 87),Z7287,(R u87 Z2828 87),(R u87 Z2828 87)⟩,Z3811⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4240,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1219,Z5311,Z1219,Z1219⟩,⟨(R u43 Z2222 43),(R Z6764 u16 16),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R Z3074 u64 64),(R Z7383 u16 16),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4560 u102 102),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1497,(R (R Z5461 u22 22) u29 29),Z1497,Z1497⟩,⟨Z2522,(R Z6877 u64 64),Z2522,Z2522⟩,⟨Z3325,Z7554,Z3325,Z3325⟩⟩,⟨⟨(R u110 (R u78 Z712 78) 110),(R Z4935 u126 126),(R u110 (R u78 Z712 78) 110),(R u110 (R u78 Z712 78) 110)⟩,⟨Z1673,(R (R Z5732 u29 29) u106 106),Z1673,Z1673⟩,⟨(R u49 Z2682 49),Z7111,(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3615,(R Z7765 u64 64),Z3615,Z3615⟩⟩,⟨⟨Z1009,(R Z5054 u126 126),Z1009,Z1009⟩,⟨Z1889,(R Z5807 u112 112),Z1889,Z1889⟩,⟨(R Z2861 u64 64),(R Z7308 u16 16),(R Z2861 u64 64),(R Z2861 u64 64)⟩,Z3842⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3883,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1129,(R Z5218 u22 22),Z1129,Z1129⟩,⟨Z2022,(R (R Z5833 u102 102) u126 126),Z2022,Z2022⟩,⟨Z2884,(R Z7328 u16 16),Z2884,Z2884⟩⟩,⟨⟨(R u1 Z201 1),(R Z4304 u84 84),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u90 Z1339 90),(R (R Z5370 u29 29) u84 84),(R u90 Z1339 90),(R u90 Z1339 90)⟩,⟨(R u43 Z2251 43),Z6790,(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨Z3101,Z7408,Z3101,Z3101⟩⟩,⟨⟨Z512,(R (R Z4626 u102 102) u106 106),Z512,Z512⟩,⟨(R u78 Z1559 78),(R (R Z5484 u22 22) u102 102),(R u78 Z1559 78),(R u78 Z1559 78)⟩,⟨(R u113 Z2558 113),(R (R Z6931 u16 16) u64 64),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3434,(R Z7629 u64 64),Z3434,Z3434⟩⟩,⟨⟨Z809,(R Z4963 u22 22),Z809,Z809⟩,⟨(R (R Z1779 u102 102) u106 106),(R (R Z5752 u29 29) u126 126),(R (R Z1779 u102 102) u106 106),(R (R Z1779 u102 102) u106 106)⟩,⟨(R (R Z2781 u102 102) u126 126),(R Z7181 u16 16),(R (R Z2781 u102 102) u126 126),(R (R Z2781 u102 102) u126 126)⟩,⟨Z3680,(R Z7795 u64 64),Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4083,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u87 Z1175 87),(R Z5271 u106 106),(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨Z2057,(R (R Z5862 u106 106) u126 126),Z2057,Z2057⟩,⟨Z2949,(R Z7353 u16 16),Z2949,Z2949⟩⟩,⟨⟨(R u8 Z302 8),(R (R Z4351 u22 22) u112 112),(R u8 Z302 8),(R u8 Z302 8)⟩,⟨(R u90 Z1356 90),(R (R (R Z5391 u84 84) u102 102) u106 106),(R u90 Z1356 90),(R u90 Z1356 90)⟩,⟨(R (R Z2456 u46 46) u64 64),Z6827,(R (R Z2456 u46 46) u64 64),(R (R Z2456 u46 46) u64 64)⟩,⟨(R Z3234 u64 64),(R Z7467 u64 64),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R Z587 u16 16),(R Z4680 u106 106),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u87 Z1618 87),(R Z5503 u22 22),(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨(R u113 Z2617 113),Z7022,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3498,Z7673,Z3498,Z3498⟩⟩,⟨⟨(R (R Z908 u22 22) u26 26),(R Z5016 u112 112),(R (R Z908 u22 22) u26 26),(R (R Z908 u22 22) u26 26)⟩,⟨Z1840,Z5771,Z1840,Z1840⟩,⟨(R Z2811 u23 23),Z7232,(R Z2811 u23 23),(R Z2811 u23 23)⟩,⟨Z3763,Z7833,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4209 u29 29),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u87 Z1191 87),(R Z5296 u126 126),(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨(R (R Z2100 u72 72) u112 112),Z6721,(R (R Z2100 u72 72) u112 112),(R (R Z2100 u72 72) u112 112)⟩,⟨(R u43 (R u27 Z3009 27) 43),(R Z7371 u16 16),(R u43 (R u27 Z3009 27) 43),(R u43 (R u27 Z3009 27) 43)⟩⟩,⟨⟨(R u8 Z363 8),(R (R Z4534 u29 29) u112 112),(R u8 Z363 8),(R u8 Z363 8)⟩,⟨(R u27 Z1422 27),(R Z5412 u84 84),(R u27 Z1422 27),(R u27 Z1422 27)⟩,⟨(R u113 Z2510 113),Z6857,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨(R Z3312 u126 126),Z7506,(R Z3312 u126 126),(R Z3312 u126 126)⟩⟩,⟨⟨Z611,Z4720,Z611,Z611⟩,⟨Z1659,(R (R Z5719 u29 29) u106 106),Z1659,Z1659⟩,⟨Z2662,(R Z7058 u16 16),Z2662,Z2662⟩,⟨Z3557,(R Z7740 u64 64),Z3557,Z3557⟩⟩,⟨⟨Z997,(R Z5037 u112 112),Z997,Z997⟩,⟨Z1876,(R (R Z5790 u102 102) u106 106),Z1876,Z1876⟩,⟨Z2834,(R Z7295 u16 16),Z2834,Z2834⟩,Z3817⟩⟩,⟨⟨⟨(R u8 Z158 8),Z4250,(R u8 Z158 8),(R u8 Z158 8)⟩,⟨(R u87 Z1229 87),(R (R Z5318 u22 22) u84 84),(R u87 Z1229 87),(R u87 Z1229 87)⟩,⟨(R u107 Z2228 107),(R Z6769 u16 16),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z3080,(R (R Z7387 u16 16) u64 64),Z3080,Z3080⟩⟩,⟨⟨(R u65 Z446 65),(R Z4572 u112 112),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R (R Z1516 u77 77) u125 125),(R (R Z5465 u22 22) u102 102),(R (R Z1516 u77 77) u125 125),(R (R Z1516 u77 77) u125 125)⟩,⟨(R u49 Z2526 49),Z6889,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3372,(R Z7560 u64 64),Z3372,Z3372⟩⟩,⟨⟨(R u78 (R Z718 u77 77) 78),(R Z4942 u84 84),(R u78 (R Z718 u77 77) 78),(R u78 (R Z718 u77 77) 78)⟩,⟨Z1677,(R (R Z5736 u29 29) u126 126),Z1677,Z1677⟩,⟨(R u49 Z2700 49),Z7139,(R u49 Z2700 49),(R u49 Z2700 49)⟩,⟨Z3619,Z7772,Z3619,Z3619⟩⟩,⟨⟨(R (R Z1065 u22 22) u23 23),(R (R Z5197 u29 29) u84 84),(R (R Z1065 u22 22) u23 23),(R (R Z1065 u22 22) u23 23)⟩,⟨Z1949,Z5813,Z1949,Z1949⟩,⟨Z2867,(R Z7312 u16 16),Z2867,Z2867⟩,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3863,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u87 Z1072 87),(R Z5204 u84 84),(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨Z1962,(R (R Z5821 u102 102) u126 126),Z1962,Z1962⟩,⟨Z2872,(R Z7317 u16 16),Z2872,Z2872⟩⟩,⟨⟨Z182,(R (R Z4271 u29 29) u84 84),Z182,Z182⟩,⟨Z1254,(R (R Z5323 u22 22) u84 84),Z1254,Z1254⟩,⟨(R u107 Z2240 107),(R Z6774 u16 16),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z3090,(R Z7392 u16 16),Z3090,Z3090⟩⟩,⟨⟨(R (R Z480 u14 14) u26 26),Z4585,(R (R Z480 u14 14) u26 26),(R (R Z480 u14 14) u26 26)⟩,⟨(R (R (R Z1541 u22 22) u26 26) u29 29),(R Z5470 u22 22),(R (R (R Z1541 u22 22) u26 26) u29 29),(R (R (R Z1541 u22 22) u26 26) u29 29)⟩,⟨(R u49 Z2531 49),Z6910,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3393,Z7598,Z3393,Z3393⟩⟩,⟨⟨(R Z749 u16 16),(R Z4949 u84 84),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R (R (R Z5741 u29 29) u106 106) u126 126),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨Z2734,(R Z7157 u64 64),Z2734,Z2734⟩,⟨Z3637,(R Z7781 u64 64),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z3966 u126 126),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1135,(R Z5259 u29 29),Z1135,Z1135⟩,⟨(R (R Z2046 u101 101) u111 111),(R (R Z5841 u106 106) u126 126),(R (R Z2046 u101 101) u111 111),(R (R Z2046 u101 101) u111 111)⟩,⟨Z2890,(R Z7334 u16 16),Z2890,Z2890⟩⟩,⟨⟨(R u65 Z226 65),(R (R Z4327 u22 22) u29 29),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u90 Z1344 90),(R Z5375 u84 84),(R u90 Z1344 90),(R u90 Z1344 90)⟩,⟨(R u45 Z2303 45),Z6800,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R u45 Z3111 45),Z7428,(R u45 Z3111 45),(R u45 Z3111 45)⟩⟩,⟨⟨(R u43 (R u27 Z531 27) 43),(R Z4640 u102 102),(R u43 (R u27 Z531 27) 43),(R u43 (R u27 Z531 27) 43)⟩,⟨Z1582,(R Z5490 u22 22),Z1582,Z1582⟩,⟨(R u49 Z2578 49),Z6965,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3460,Z7647,Z3460,Z3460⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z5004 u29 29) u102 102),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u43 Z1789 43),Z5757,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R (R Z2786 u102 102) u126 126),(R (R Z7187 u16 16) u64 64),(R (R Z2786 u102 102) u126 126),(R (R Z2786 u102 102) u126 126)⟩,⟨Z3719,(R Z7814 u64 64),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4101 u112 112),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u87 Z1180 87),Z5276,(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨(R u8 Z2062 8),(R Z5867 u112 112),(R u8 Z2062 8),(R u8 Z2062 8)⟩,⟨(R Z2968 u26 26),(R Z7358 u16 16),(R Z2968 u26 26),(R Z2968 u26 26)⟩⟩,⟨⟨(R u87 Z342 87),(R Z4514 u29 29),(R u87 Z342 87),(R u87 Z342 87)⟩,⟨(R u27 Z1365 27),(R (R Z5398 u84 84) u112 112),(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R u49 Z2491 49),Z6840,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3246,Z7475,Z3246,Z3246⟩⟩,⟨⟨Z592,(R Z4694 u112 112),Z592,Z592⟩,⟨Z1630,(R (R Z5508 u22 22) u126 126),Z1630,Z1630⟩,⟨Z2646,(R Z7033 u64 64),Z2646,Z2646⟩,⟨Z3517,Z7678,Z3517,Z3517⟩⟩,⟨⟨Z936,(R Z5023 u106 106),Z936,Z936⟩,⟨Z1858,(R Z5778 u106 106),Z1858,Z1858⟩,⟨(R u87 Z2817 87),(R Z7264 u64 64),(R u87 Z2817 87),(R u87 Z2817 87)⟩,⟨Z3773,(R Z7839 u64 64),Z3773,Z3773⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4216,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u87 Z1196 87),(R Z5303 u112 112),(R u87 Z1196 87),(R u87 Z1196 87)⟩,⟨(R Z2176 u46 46),Z6738,(R Z2176 u46 46),(R Z2176 u46 46)⟩,⟨(R u107 Z3033 107),(R (R Z7376 u16 16) u64 64),(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨(R (R u8 Z374 8) u16 16),(R Z4544 u29 29),(R (R u8 Z374 8) u16 16),(R (R u8 Z374 8) u16 16)⟩,⟨Z1433,(R (R Z5417 u84 84) u126 126),Z1433,Z1433⟩,⟨(R u113 Z2515 113),Z6869,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3317,Z7532,Z3317,Z3317⟩⟩,⟨⟨Z616,(R Z4922 u22 22),Z616,Z616⟩,⟨Z1666,(R Z5724 u29 29),Z1666,Z1666⟩,⟨Z2675,(R Z7063 u16 16),Z2675,Z2675⟩,⟨Z3578,Z7755,Z3578,Z3578⟩⟩,⟨⟨Z1002,(R Z5046 u106 106),Z1002,Z1002⟩,⟨Z1882,(R Z5800 u126 126),Z1882,Z1882⟩,⟨Z2846,(R Z7301 u16 16),Z2846,Z2846⟩,Z3825⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3873,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1093,(R (R Z5211 u22 22) u29 29),Z1093,Z1093⟩,⟨(R Z1969 u46 46),(R (R Z5825 u102 102) u106 106),(R Z1969 u46 46),(R Z1969 u46 46)⟩,⟨Z2877,(R Z7321 u16 16),Z2877,Z2877⟩⟩,⟨⟨(R Z191 u84 84),(R (R Z4284 u84 84) u102 102),(R Z191 u84 84),(R Z191 u84 84)⟩,⟨Z1299,(R (R Z5363 u29 29) u84 84),Z1299,Z1299⟩,⟨(R u43 Z2244 43),(R (R Z6778 u16 16) u64 64),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z3094,(R (R Z7397 u16 16) u64 64),Z3094,Z3094⟩⟩,⟨⟨(R (R Z485 u14 14) u26 26),(R Z4600 u106 106),(R (R Z485 u14 14) u26 26),(R (R Z485 u14 14) u26 26)⟩,⟨Z1547,(R (R Z5475 u22 22) u106 106),Z1547,Z1547⟩,⟨(R u113 Z2551 113),(R Z6922 u16 16),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3412,Z7614,Z3412,Z3412⟩⟩,⟨⟨(R (R Z772 u77 77) u111 111),(R Z4956 u22 22),(R (R Z772 u77 77) u111 111),(R (R Z772 u77 77) u111 111)⟩,⟨Z1748,(R (R (R Z5745 u29 29) u112 112) u126 126),Z1748,Z1748⟩,⟨Z2755,(R Z7162 u64 64),Z2755,Z2755⟩,⟨Z3649,(R Z7786 u64 64),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4063 u22 22),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1139,(R Z5264 u29 29),Z1139,Z1139⟩,⟨Z2050,(R Z5846 u112 112),Z2050,Z2050⟩,⟨Z2916,(R Z7338 u16 16),Z2916,Z2916⟩⟩,⟨⟨(R u8 Z251 8),(R Z4332 u22 22),(R u8 Z251 8),(R u8 Z251 8)⟩,⟨(R u90 Z1348 90),(R Z5379 u84 84),(R u90 Z1348 90),(R u90 Z1348 90)⟩,⟨(R u45 Z2310 45),Z6808,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R (R Z3179 u46 46) u64 64),Z7448,(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨(R u107 Z551 107),(R Z4652 u106 106),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1602,(R (R Z5496 u22 22) u106 106),Z1602,Z1602⟩,⟨(R u49 Z2591 49),(R Z7000 u64 64),(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3467,Z7656,Z3467,Z3467⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z5008 u29 29),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1807,(R (R Z5763 u102 102) u112 112),Z1807,Z1807⟩,⟨Z2792,Z7199,Z2792,Z2792⟩,⟨Z3738,(R Z7822 u64 64),Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4108,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u87 Z1184 87),(R Z5283 u126 126),(R u87 Z1184 87),(R u87 Z1184 87)⟩,⟨Z2066,Z5989,Z2066,Z2066⟩,⟨(R u90 Z2976 90),(R Z7362 u16 16),(R u90 Z2976 90),(R u90 Z2976 90)⟩⟩,⟨⟨(R u87 Z346 87),(R (R Z4523 u29 29) u102 102),(R u87 Z346 87),(R u87 Z346 87)⟩,⟨(R u27 Z1385 27),(R (R Z5404 u84 84) u106 106),(R u27 Z1385 27),(R u27 Z1385 27)⟩,⟨(R u49 Z2496 49),Z6844,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨(R Z3262 u111 111),Z7480,(R Z3262 u111 111),(R Z3262 u111 111)⟩⟩,⟨⟨Z599,(R Z4700 u112 112),Z599,Z599⟩,⟨(R (R Z1649 u16 16) u64 64),(R (R Z5711 u29 29) u106 106),(R (R Z1649 u16 16) u64 64),(R (R Z1649 u16 16) u64 64)⟩,⟨Z2650,Z7041,Z2650,Z2650⟩,⟨Z3524,(R Z7684 u64 64),Z3524,Z3524⟩⟩,⟨⟨Z990,Z5028,Z990,Z990⟩,⟨Z1864,(R Z5782 u112 112),Z1864,Z1864⟩,⟨(R u87 Z2822 87),(R Z7277 u64 64),(R u87 Z2822 87),(R u87 Z2822 87)⟩,⟨Z3799,Z7844,Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4232 u106 106),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u87 Z1200 87),(R Z5308 u126 126),(R u87 Z1200 87),(R u87 Z1200 87)⟩,⟨(R u43 Z2213 43),Z6752,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z3052,(R Z7380 u16 16),Z3052,Z3052⟩⟩,⟨⟨(R (R u8 Z379 8) u16 16),(R Z4552 u29 29),(R (R u8 Z379 8) u16 16),(R (R u8 Z379 8) u16 16)⟩,⟨Z1458,(R (R (R Z5458 u22 22) u29 29) u106 106),Z1458,Z1458⟩,⟨(R u113 Z2519 113),(R Z6873 u64 64),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3322,(R Z7545 u64 64),Z3322,Z3322⟩⟩,⟨⟨(R (R Z639 u14 14) u29 29),(R Z4932 u112 112),(R (R Z639 u14 14) u29 29),(R (R Z639 u14 14) u29 29)⟩,⟨Z1670,(R (R Z5728 u29 29) u102 102),Z1670,Z1670⟩,⟨(R Z2679 u84 84),Z7089,(R Z2679 u84 84),(R Z2679 u84 84)⟩,⟨Z3602,(R Z7762 u64 64),Z3602,Z3602⟩⟩,⟨⟨Z1006,(R Z5050 u112 112),Z1006,Z1006⟩,⟨Z1886,(R Z5804 u106 106),Z1886,Z1886⟩,⟨Z2853,(R Z7305 u16 16),Z2853,Z2853⟩,Z3831⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3880,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1126,(R Z5215 u22 22),Z1126,Z1126⟩,⟨Z2018,(R (R Z5829 u102 102) u112 112),Z2018,Z2018⟩,⟨Z2881,(R Z7325 u16 16),Z2881,Z2881⟩⟩,⟨⟨(R u1 Z195 1),(R (R Z4296 u84 84) u112 112),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u90 Z1336 90),(R (R (R Z5367 u29 29) u84 84) u106 106),(R u90 Z1336 90),(R u90 Z1336 90)⟩,⟨(R u43 Z2248 43),Z6785,(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨Z3098,Z7403,Z3098,Z3098⟩⟩,⟨⟨(R u78 Z496 78),(R Z4616 u126 126),(R u78 Z496 78),(R u78 Z496 78)⟩,⟨(R u78 Z1553 78),(R (R Z5481 u22 22) u102 102),(R u78 Z1553 78),(R u78 Z1553 78)⟩,⟨(R u113 Z2555 113),(R Z6927 u16 16),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3420,(R Z7622 u64 64),Z3420,Z3420⟩⟩,⟨⟨(R (R Z776 u77 77) u111 111),(R (R Z4960 u22 22) u106 106),(R (R Z776 u77 77) u111 111),(R (R Z776 u77 77) u111 111)⟩,⟨Z1756,(R Z5749 u29 29),Z1756,Z1756⟩,⟨(R Z2760 u22 22),(R Z7175 u16 16),(R Z2760 u22 22),(R Z2760 u22 22)⟩,⟨Z3671,Z7791,Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4079 u29 29),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1145,Z5268,Z1145,Z1145⟩,⟨Z2054,(R (R Z5856 u106 106) u112 112),Z2054,Z2054⟩,⟨(R (R Z2942 u105 105) u125 125),(R (R Z7342 u16 16) u64 64),(R (R Z2942 u105 105) u125 125),(R (R Z2942 u105 105) u125 125)⟩⟩,⟨⟨(R u78 Z290 78),(R (R Z4348 u22 22) u106 106),(R u78 Z290 78),(R u78 Z290 78)⟩,⟨(R u90 Z1353 90),(R (R Z5385 u84 84) u112 112),(R u90 Z1353 90),(R u90 Z1353 90)⟩,⟨(R u45 (R u43 Z2393 43) 45),Z6822,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3211,Z7459,Z3211,Z3211⟩⟩,⟨⟨Z568,(R Z4668 u126 126),Z568,Z568⟩,⟨(R u87 Z1612 87),(R (R Z5500 u22 22) u112 112),(R u87 Z1612 87),(R u87 Z1612 87)⟩,⟨(R u113 Z2605 113),(R Z7015 u64 64),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3493,(R Z7666 u64 64),Z3493,Z3493⟩⟩,⟨⟨(R (R Z905 u22 22) u26 26),Z5012,(R (R Z905 u22 22) u26 26),(R (R Z905 u22 22) u26 26)⟩,⟨(R u107 Z1828 107),(R Z5767 u102 102),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨Z2808,Z7220,Z2808,Z2808⟩,⟨Z3760,(R Z7829 u64 64),Z3760,Z3760⟩⟩⟩,⟨⟨⟨Z88,Z4120,Z88,Z88⟩,⟨(R u87 Z1188 87),(R Z5289 u102 102),(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨Z2081,Z6713,Z2081,Z2081⟩,⟨(R u43 Z3002 43),(R Z7368 u16 16),(R u43 Z3002 43),(R u43 Z3002 43)⟩⟩,⟨⟨(R u8 Z357 8),(R (R Z4530 u29 29) u106 106),(R u8 Z357 8),(R u8 Z357 8)⟩,⟨(R u27 Z1419 27),(R (R Z5409 u84 84) u112 112),(R u27 Z1419 27),(R u27 Z1419 27)⟩,⟨(R u113 Z2507 113),Z6850,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3299,(R Z7488 u64 64),Z3299,Z3299⟩⟩,⟨⟨Z608,Z4710,Z608,Z608⟩,⟨Z1656,(R (R Z5715 u29 29) u126 126),Z1656,Z1656⟩,⟨Z2654,(R Z7054 u16 16),Z2654,Z2654⟩,⟨Z3547,(R Z7704 u64 64),Z3547,Z3547⟩⟩,⟨⟨Z994,(R Z5032 u102 102),Z994,Z994⟩,⟨Z1873,(R Z5786 u126 126),Z1873,Z1873⟩,⟨Z2830,(R Z7289 u64 64),Z2830,Z2830⟩,Z3813⟩⟩,⟨⟨⟨Z141,Z4244,Z141,Z141⟩,⟨(R u8 Z1220 8),(R Z5312 u126 126),(R u8 Z1220 8),(R u8 Z1220 8)⟩,⟨(R u43 Z2223 43),(R Z6765 u16 16),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R Z3075 u64 64),(R Z7384 u16 16),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u1 Z417 1),Z4564,(R u1 Z417 1),(R u1 Z417 1)⟩,⟨Z1503,(R (R (R Z5462 u22 22) u29 29) u126 126),Z1503,Z1503⟩,⟨(R u49 Z2523 49),(R Z6880 u64 64),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3327,(R Z7556 u64 64),Z3327,Z3327⟩⟩,⟨⟨(R u110 (R u78 Z713 78) 110),Z4936,(R u110 (R u78 Z713 78) 110),(R u110 (R u78 Z713 78) 110)⟩,⟨Z1674,(R (R Z5733 u29 29) u112 112),Z1674,Z1674⟩,⟨(R u49 Z2688 49),Z7112,(R u49 Z2688 49),(R u49 Z2688 49)⟩,⟨Z3616,(R Z7767 u64 64),Z3616,Z3616⟩⟩,⟨⟨Z1042,Z5055,Z1042,Z1042⟩,⟨(R u45 Z1892 45),(R (R Z5809 u112 112) u126 126),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R Z2864 u64 64),(R Z7309 u16 16),(R Z2864 u64 64),(R Z2864 u64 64)⟩,Z3843⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3884,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1130,(R Z5219 u22 22),Z1130,Z1130⟩,⟨Z2029,(R Z5834 u102 102),Z2029,Z2029⟩,⟨Z2885,(R Z7330 u16 16),Z2885,Z2885⟩⟩,⟨⟨(R u1 Z206 1),(R (R Z4306 u84 84) u126 126),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u90 Z1340 90),(R (R (R Z5371 u29 29) u84 84) u126 126),(R u90 Z1340 90),(R u90 Z1340 90)⟩,⟨(R u43 Z2252 43),(R Z6792 u64 64),(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨Z3102,(R Z7410 u64 64),Z3102,Z3102⟩⟩,⟨⟨(R u43 Z519 43),(R (R Z4628 u102 102) u106 106),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R u90 (R u78 Z1562 78) 90),(R (R Z5485 u22 22) u102 102),(R u90 (R u78 Z1562 78) 90),(R u90 (R u78 Z1562 78) 90)⟩,⟨Z2574,Z6939,Z2574,Z2574⟩,⟨Z3436,(R Z7631 u64 64),Z3436,Z3436⟩⟩,⟨⟨(R u78 Z815 78),(R (R Z4964 u22 22) u126 126),(R u78 Z815 78),(R u78 Z815 78)⟩,⟨(R Z1780 u102 102),(R Z5753 u102 102),(R Z1780 u102 102),(R Z1780 u102 102)⟩,⟨(R Z2782 u126 126),(R Z7182 u16 16),(R Z2782 u126 126),(R Z2782 u126 126)⟩,⟨Z3684,(R Z7796 u64 64),Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4084,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u87 Z1176 87),(R Z5272 u112 112),(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨(R u8 Z2058 8),(R Z5863 u112 112),(R u8 Z2058 8),(R u8 Z2058 8)⟩,⟨Z2952,(R Z7354 u16 16),Z2952,Z2952⟩⟩,⟨⟨(R u8 Z305 8),(R (R Z4352 u22 22) u112 112),(R u8 Z305 8),(R u8 Z305 8)⟩,⟨(R u90 Z1358 90),(R (R (R Z5392 u84 84) u102 102) u112 112),(R u90 Z1358 90),(R u90 Z1358 90)⟩,⟨(R (R Z2457 u16 16) u46 46),(R Z6828 u64 64),(R (R Z2457 u16 16) u46 46),(R (R Z2457 u16 16) u46 46)⟩,⟨(R Z3235 u64 64),Z7468,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R Z588 u16 16),(R Z4684 u106 106),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R Z1621 u91 91),(R (R Z5504 u22 22) u126 126),(R Z1621 u91 91),(R Z1621 u91 91)⟩,⟨Z2628,Z7023,Z2628,Z2628⟩,⟨Z3500,Z7674,Z3500,Z3500⟩⟩,⟨⟨(R u90 Z926 90),Z5017,(R u90 Z926 90),(R u90 Z926 90)⟩,⟨Z1849,Z5773,Z1849,Z1849⟩,⟨(R Z2812 u23 23),(R Z7237 u64 64),(R Z2812 u23 23),(R Z2812 u23 23)⟩,⟨Z3764,Z7834,Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4211 u29 29),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u87 Z1192 87),(R (R Z5298 u106 106) u112 112),(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨(R (R (R Z2101 u72 72) u102 102) u112 112),Z6725,(R (R (R Z2101 u72 72) u102 102) u112 112),(R (R (R Z2101 u72 72) u102 102) u112 112)⟩,⟨(R u43 Z3011 43),(R Z7372 u16 16),(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩,⟨⟨(R u8 Z365 8),(R (R Z4535 u29 29) u112 112),(R u8 Z365 8),(R u8 Z365 8)⟩,⟨(R u27 Z1423 27),(R (R Z5413 u84 84) u126 126),(R u27 Z1423 27),(R u27 Z1423 27)⟩,⟨(R u113 Z2511 113),Z6858,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨(R (R Z3313 u112 112) u126 126),Z7507,(R (R Z3313 u112 112) u126 126),(R (R Z3313 u112 112) u126 126)⟩⟩,⟨⟨Z612,(R Z4724 u126 126),Z612,Z612⟩,⟨Z1660,(R (R Z5720 u29 29) u112 112),Z1660,Z1660⟩,⟨Z2665,(R Z7059 u16 16),Z2665,Z2665⟩,⟨Z3559,(R Z7747 u64 64),Z3559,Z3559⟩⟩,⟨⟨Z998,(R (R Z5042 u106 106) u112 112),Z998,Z998⟩,⟨Z1877,(R (R Z5791 u102 102) u112 112),Z1877,Z1877⟩,⟨Z2840,(R Z7296 u16 16),Z2840,Z2840⟩,Z3818⟩⟩,⟨⟨⟨(R u8 Z159 8),Z4252,(R u8 Z159 8),(R u8 Z159 8)⟩,⟨(R u87 Z1231 87),(R (R (R Z5319 u22 22) u84 84) u102 102),(R u87 Z1231 87),(R u87 Z1231 87)⟩,⟨(R u107 Z2229 107),(R Z6770 u16 16),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z3083,(R Z7388 u16 16),Z3083,Z3083⟩⟩,⟨⟨(R (R Z455 u77 77) u105 105),Z4574,(R (R Z455 u77 77) u105 105),(R (R Z455 u77 77) u105 105)⟩,⟨(R (R Z1517 u77 77) u125 125),(R Z5466 u22 22),(R (R Z1517 u77 77) u125 125),(R (R Z1517 u77 77) u125 125)⟩,⟨(R u49 Z2527 49),Z6895,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3375,Z7562,Z3375,Z3375⟩⟩,⟨⟨Z724,(R (R Z4944 u84 84) u102 102),Z724,Z724⟩,⟨Z1678,(R Z5737 u29 29),Z1678,Z1678⟩,⟨(R u113 Z2708 113),Z7141,(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3620,(R Z7775 u64 64),Z3620,Z3620⟩⟩,⟨⟨(R (R Z1067 u22 22) u29 29),(R Z5198 u84 84),(R (R Z1067 u22 22) u29 29),(R (R Z1067 u22 22) u29 29)⟩,⟨Z1950,Z5815,Z1950,Z1950⟩,⟨Z2868,(R Z7313 u16 16),Z2868,Z2868⟩,Z3858⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3864,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1077,(R Z5205 u84 84),Z1077,Z1077⟩,⟨(R Z1964 u46 46),(R Z5822 u102 102),(R Z1964 u46 46),(R Z1964 u46 46)⟩,⟨Z2873,(R Z7318 u16 16),Z2873,Z2873⟩⟩,⟨⟨(R (R Z188 u72 72) u84 84),(R (R Z4272 u29 29) u84 84),(R (R Z188 u72 72) u84 84),(R (R Z188 u72 72) u84 84)⟩,⟨(R (R Z1279 u26 26) u29 29),(R (R Z5324 u22 22) u84 84),(R (R Z1279 u26 26) u29 29),(R (R Z1279 u26 26) u29 29)⟩,⟨(R (R u107 (R Z2241 u105 105) 107) u111 111),(R Z6775 u16 16),(R (R u107 (R Z2241 u105 105) 107) u111 111),(R (R u107 (R Z2241 u105 105) 107) u111 111)⟩,⟨Z3091,(R Z7393 u16 16),Z3091,Z3091⟩⟩,⟨⟨(R Z481 u14 14),Z4588,(R Z481 u14 14),(R Z481 u14 14)⟩,⟨(R (R (R (R Z1544 u14 14) u22 22) u26 26) u29 29),(R (R Z5471 u22 22) u126 126),(R (R (R (R Z1544 u14 14) u22 22) u26 26) u29 29),(R (R (R (R Z1544 u14 14) u22 22) u26 26) u29 29)⟩,⟨(R u49 Z2532 49),(R Z6917 u16 16),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3394,Z7599,Z3394,Z3394⟩⟩,⟨⟨Z755,(R (R Z4950 u84 84) u126 126),Z755,Z755⟩,⟨(R u113 (R u65 Z1720 65) 113),(R (R Z5742 u29 29) u106 106),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨Z2737,Z7158,Z2737,Z2737⟩,⟨Z3639,Z7782,Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4056,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1136,(R (R Z5260 u29 29) u102 102),Z1136,Z1136⟩,⟨(R Z2047 u111 111),(R Z5843 u112 112),(R Z2047 u111 111),(R Z2047 u111 111)⟩,⟨Z2892,(R Z7335 u16 16),Z2892,Z2892⟩⟩,⟨⟨(R u65 Z232 65),(R Z4329 u22 22),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u90 Z1345 90),(R (R Z5376 u84 84) u106 106),(R u90 Z1345 90),(R u90 Z1345 90)⟩,⟨(R u45 Z2306 45),Z6801,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u45 Z3113 45),Z7429,(R u45 Z3113 45),(R u45 Z3113 45)⟩⟩,⟨⟨(R u107 Z542 107),(R (R Z4642 u102 102) u126 126),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R u27 Z1591 27),(R (R Z5492 u22 22) u126 126),(R u27 Z1591 27),(R u27 Z1591 27)⟩,⟨(R u49 Z2579 49),(R Z6970 u64 64),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3463,Z7648,Z3463,Z3463⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z5005 u29 29),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u43 Z1792 43),Z5760,(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨Z2787,Z7193,Z2787,Z2787⟩,⟨Z3722,(R Z7817 u64 64),Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4103 u112 112),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u87 Z1181 87),(R Z5279 u106 106),(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨Z2063,(R (R Z5868 u112 112) u126 126),Z2063,Z2063⟩,⟨(R Z2970 u26 26),(R Z7359 u16 16),(R Z2970 u26 26),(R Z2970 u26 26)⟩⟩,⟨⟨(R u87 Z343 87),(R Z4516 u29 29),(R u87 Z343 87),(R u87 Z343 87)⟩,⟨(R u27 Z1371 27),(R (R Z5401 u84 84) u126 126),(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨(R u49 Z2492 49),Z6841,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨(R (R Z3258 u111 111) u125 125),Z7476,(R (R Z3258 u111 111) u125 125),(R (R Z3258 u111 111) u125 125)⟩⟩,⟨⟨Z593,(R Z4695 u112 112),Z593,Z593⟩,⟨Z1636,(R Z5708 u29 29),Z1636,Z1636⟩,⟨Z2647,(R Z7035 u64 64),Z2647,Z2647⟩,⟨Z3519,Z7679,Z3519,Z3519⟩⟩,⟨⟨(R Z959 u23 23),(R Z5024 u112 112),(R Z959 u23 23),(R Z959 u23 23)⟩,⟨Z1859,(R Z5779 u112 112),Z1859,Z1859⟩,⟨Z2818,Z7272,Z2818,Z2818⟩,⟨Z3793,(R Z7841 u64 64),Z3793,Z3793⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4220,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u87 Z1197 87),(R Z5304 u112 112),(R u87 Z1197 87),(R u87 Z1197 87)⟩,⟨(R Z2177 u46 46),Z6742,(R Z2177 u46 46),(R Z2177 u46 46)⟩,⟨(R u107 Z3037 107),(R Z7377 u16 16),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R (R u8 Z375 8) u16 16),(R (R Z4545 u29 29) u126 126),(R (R u8 Z375 8) u16 16),(R (R u8 Z375 8) u16 16)⟩,⟨(R u90 Z1451 90),(R (R Z5454 u22 22) u29 29),(R u90 Z1451 90),(R u90 Z1451 90)⟩,⟨(R u113 Z2516 113),Z6870,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3318,Z7535,Z3318,Z3318⟩⟩,⟨⟨Z617,(R Z4926 u29 29),Z617,Z617⟩,⟨Z1667,(R (R Z5725 u29 29) u102 102),Z1667,Z1667⟩,⟨(R Z2676 u84 84),(R Z7064 u16 16),(R Z2676 u84 84),(R Z2676 u84 84)⟩,⟨Z3598,Z7757,Z3598,Z3598⟩⟩,⟨⟨Z1003,(R Z5047 u112 112),Z1003,Z1003⟩,⟨Z1883,Z5801,Z1883,Z1883⟩,⟨Z2847,(R Z7302 u16 16),Z2847,Z2847⟩,Z3826⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3874,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1122,(R Z5212 u22 22),Z1122,Z1122⟩,⟨Z1996,(R (R (R Z5826 u102 102) u106 106) u126 126),Z1996,Z1996⟩,⟨Z2878,(R Z7322 u16 16),Z2878,Z2878⟩⟩,⟨⟨(R (R Z192 u72 72) u84 84),(R Z4288 u84 84),(R (R Z192 u72 72) u84 84),(R (R Z192 u72 72) u84 84)⟩,⟨(R Z1306 u91 91),(R (R Z5364 u29 29) u84 84),(R Z1306 u91 91),(R Z1306 u91 91)⟩,⟨(R u43 Z2245 43),Z6779,(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨Z3095,Z7398,Z3095,Z3095⟩⟩,⟨⟨(R u78 Z486 78),(R Z4604 u112 112),(R u78 Z486 78),(R u78 Z486 78)⟩,⟨(R u78 Z1548 78),(R (R Z5476 u22 22) u112 112),(R u78 Z1548 78),(R u78 Z1548 78)⟩,⟨(R u113 Z2552 113),(R Z6923 u16 16),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3413,(R Z7617 u64 64),Z3413,Z3413⟩⟩,⟨⟨(R (R Z773 u77 77) u111 111),(R Z4957 u22 22),(R (R Z773 u77 77) u111 111),(R (R Z773 u77 77) u111 111)⟩,⟨Z1749,(R (R Z5746 u29 29) u112 112),Z1749,Z1749⟩,⟨(R Z2756 u22 22),(R Z7172 u64 64),(R Z2756 u22 22),(R Z2756 u22 22)⟩,⟨Z3654,Z7787,Z3654,Z3654⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4064 u22 22),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1140,(R Z5265 u29 29),Z1140,Z1140⟩,⟨Z2051,(R (R Z5853 u106 106) u112 112),Z2051,Z2051⟩,⟨(R u113 Z2921 113),(R Z7339 u16 16),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u8 Z260 8),(R (R Z4340 u22 22) u102 102),(R u8 Z260 8),(R u8 Z260 8)⟩,⟨(R u90 Z1349 90),(R (R Z5380 u84 84) u126 126),(R u90 Z1349 90),(R u90 Z1349 90)⟩,⟨(R u45 Z2311 45),Z6812,(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨(R (R Z3181 u46 46) u64 64),Z7454,(R (R Z3181 u46 46) u64 64),(R (R Z3181 u46 46) u64 64)⟩⟩,⟨⟨(R u107 Z556 107),(R Z4656 u112 112),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R u87 Z1606 87),(R (R (R Z5497 u22 22) u106 106) u126 126),(R u87 Z1606 87),(R u87 Z1606 87)⟩,⟨(R u113 Z2602 113),Z7003,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3488,(R Z7659 u64 64),Z3488,Z3488⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z5009 u29 29),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u107 Z1815 107),(R Z5764 u102 102),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨Z2793,(R Z7201 u64 64),Z2793,Z2793⟩,⟨Z3756,(R Z7826 u64 64),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4110,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u87 Z1185 87),Z5284,(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨(R u8 Z2067 8),Z5991,(R u8 Z2067 8),(R u8 Z2067 8)⟩,⟨(R u90 Z2987 90),(R Z7364 u16 16),(R u90 Z2987 90),(R u90 Z2987 90)⟩⟩,⟨⟨(R Z348 u72 72),(R (R Z4524 u29 29) u102 102),(R Z348 u72 72),(R Z348 u72 72)⟩,⟨(R u27 Z1386 27),(R (R (R Z5406 u84 84) u106 106) u126 126),(R u27 Z1386 27),(R u27 Z1386 27)⟩,⟨(R u49 Z2499 49),Z6845,(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨(R (R Z3263 u111 111) u125 125),(R Z7482 u64 64),(R (R Z3263 u111 111) u125 125),(R (R Z3263 u111 111) u125 125)⟩⟩,⟨⟨Z602,(R (R Z4704 u112 112) u126 126),Z602,Z602⟩,⟨(R (R Z1650 u16 16) u64 64),(R (R Z5712 u29 29) u112 112),(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨Z2651,Z7046,Z2651,Z2651⟩,⟨Z3525,(R Z7686 u64 64),Z3525,Z3525⟩⟩,⟨⟨Z991,(R Z5029 u102 102),Z991,Z991⟩,⟨Z1866,Z5783,Z1866,Z1866⟩,⟨(R u87 Z2823 87),Z7279,(R u87 Z2823 87),(R u87 Z2823 87)⟩,⟨Z3800,(R Z7845 u64 64),Z3800,Z3800⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4234 u112 112),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1201,Z5309,Z1201,Z1201⟩,⟨(R u43 Z2214 43),Z6754,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z3067,(R Z7381 u16 16),Z3067,Z3067⟩⟩,⟨⟨Z406,Z4556,Z406,Z406⟩,⟨(R (R Z1464 u84 84) u91 91),(R (R (R Z5459 u22 22) u29 29) u112 112),(R (R Z1464 u84 84) u91 91),(R (R Z1464 u84 84) u91 91)⟩,⟨(R u113 Z2520 113),Z6874,(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3323,Z7552,Z3323,Z3323⟩⟩,⟨⟨(R u78 Z708 78),Z4933,(R u78 Z708 78),(R u78 Z708 78)⟩,⟨Z1671,(R (R Z5729 u29 29) u102 102),Z1671,Z1671⟩,⟨(R Z2680 u84 84),Z7101,(R Z2680 u84 84),(R Z2680 u84 84)⟩,⟨Z3613,Z7763,Z3613,Z3613⟩⟩,⟨⟨Z1007,(R Z5052 u126 126),Z1007,Z1007⟩,⟨Z1887,(R (R Z5805 u106 106) u126 126),Z1887,Z1887⟩,⟨Z2856,(R (R Z7306 u16 16) u64 64),Z2856,Z2856⟩,Z3832⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3881,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1127,(R (R Z5216 u22 22) u106 106),Z1127,Z1127⟩,⟨Z2020,(R (R (R Z5830 u102 102) u112 112) u126 126),Z2020,Z2020⟩,⟨Z2882,(R Z7326 u16 16),Z2882,Z2882⟩⟩,⟨⟨(R u1 Z199 1),(R Z4300 u84 84),(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R u90 Z1337 90),(R (R (R Z5368 u29 29) u84 84) u112 112),(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨(R u43 Z2249 43),Z6787,(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨Z3099,Z7405,Z3099,Z3099⟩⟩,⟨⟨(R u90 (R u78 Z497 78) 90),Z4620,(R u90 (R u78 Z497 78) 90),(R u90 (R u78 Z497 78) 90)⟩,⟨(R u90 Z1556 90),(R (R (R Z5482 u22 22) u102 102) u106 106),(R u90 Z1556 90),(R u90 Z1556 90)⟩,⟨(R u113 Z2556 113),(R Z6929 u16 16),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3432,(R Z7626 u64 64),Z3432,Z3432⟩⟩,⟨⟨(R u78 Z804 78),(R (R Z4961 u22 22) u112 112),(R u78 Z804 78),(R u78 Z804 78)⟩,⟨Z1773,(R (R Z5750 u29 29) u126 126),Z1773,Z1773⟩,⟨Z2764,(R Z7176 u16 16),Z2764,Z2764⟩,⟨Z3672,Z7792,Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4080 u29 29),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1146,(R Z5269 u102 102),Z1146,Z1146⟩,⟨Z2055,(R Z5859 u106 106),Z2055,Z2055⟩,⟨Z2946,(R Z7348 u16 16),Z2946,Z2946⟩⟩,⟨⟨(R (R Z296 u72 72) u102 102),(R (R Z4349 u22 22) u112 112),(R (R Z296 u72 72) u102 102),(R (R Z296 u72 72) u102 102)⟩,⟨(R u90 Z1354 90),(R Z5389 u84 84),(R u90 Z1354 90),(R u90 Z1354 90)⟩,⟨(R u45 (R u43 Z2394 43) 45),Z6823,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨Z3226,(R Z7460 u64 64),Z3226,Z3226⟩⟩,⟨⟨Z579,Z4672,Z579,Z579⟩,⟨(R u87 Z1613 87),(R (R (R Z5501 u22 22) u112 112) u126 126),(R u87 Z1613 87),(R u87 Z1613 87)⟩,⟨(R u113 Z2614 113),Z7016,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3495,Z7667,Z3495,Z3495⟩⟩,⟨⟨(R Z906 u22 22),(R Z5013 u102 102),(R Z906 u22 22),(R Z906 u22 22)⟩,⟨Z1833,(R Z5769 u112 112),Z1833,Z1833⟩,⟨(R Z2809 u23 23),Z7223,(R Z2809 u23 23),(R Z2809 u23 23)⟩,⟨Z3761,(R Z7831 u64 64),Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4194 u22 22),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u87 Z1189 87),(R (R Z5290 u102 102) u126 126),(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨(R (R (R Z2097 u72 72) u102 102) u112 112),(R Z6715 u16 16),(R (R (R Z2097 u72 72) u102 102) u112 112),(R (R (R Z2097 u72 72) u102 102) u112 112)⟩,⟨(R u43 Z3005 43),(R (R Z7369 u16 16) u64 64),(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨(R u8 Z359 8),(R (R Z4532 u29 29) u106 106),(R u8 Z359 8),(R u8 Z359 8)⟩,⟨(R u27 Z1420 27),(R (R (R Z5410 u84 84) u112 112) u126 126),(R u27 Z1420 27),(R u27 Z1420 27)⟩,⟨(R u113 Z2508 113),Z6852,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3308,(R Z7500 u64 64),Z3308,Z3308⟩⟩,⟨⟨Z609,Z4712,Z609,Z609⟩,⟨Z1657,(R Z5716 u29 29),Z1657,Z1657⟩,⟨Z2659,(R Z7056 u16 16),Z2659,Z2659⟩,⟨Z3553,Z7733,Z3553,Z3553⟩⟩,⟨⟨Z995,(R (R Z5034 u102 102) u126 126),Z995,Z995⟩,⟨Z1874,Z5787,Z1874,Z1874⟩,⟨(R u87 Z2831 87),(R Z7292 u64 64),(R u87 Z2831 87),(R u87 Z2831 87)⟩,Z3814⟩⟩,⟨⟨⟨(R u8 Z146 8),(R Z4246 u126 126),(R u8 Z146 8),(R u8 Z146 8)⟩,⟨(R u8 Z1221 8),(R (R (R Z5316 u22 22) u29 29) u84 84),(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨(R u43 Z2224 43),(R Z6766 u16 16),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R Z3077 u64 64),(R Z7385 u16 16),(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4568 u106 106),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1514 u125 125),(R (R Z5463 u22 22) u29 29),(R Z1514 u125 125),(R Z1514 u125 125)⟩,⟨(R u49 Z2524 49),(R Z6885 u16 16),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3328,Z7557,Z3328,Z3328⟩⟩,⟨⟨(R u78 Z714 78),(R (R Z4937 u22 22) u84 84),(R u78 Z714 78),(R u78 Z714 78)⟩,⟨Z1675,(R Z5734 u29 29),Z1675,Z1675⟩,⟨(R u49 Z2692 49),Z7116,(R u49 Z2692 49),(R u49 Z2692 49)⟩,⟨Z3617,(R Z7768 u64 64),Z3617,Z3617⟩⟩,⟨⟨(R (R (R Z1063 u22 22) u23 23) u29 29),(R Z5056 u126 126),(R (R (R Z1063 u22 22) u23 23) u29 29),(R (R (R Z1063 u22 22) u23 23) u29 29)⟩,⟨(R u45 Z1898 45),(R Z5810 u112 112),(R u45 Z1898 45),(R u45 Z1898 45)⟩,⟨(R Z2865 u64 64),(R Z7310 u16 16),(R Z2865 u64 64),(R Z2865 u64 64)⟩,Z3845⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3885,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1131,(R (R Z5220 u22 22) u126 126),Z1131,Z1131⟩,⟨Z2032,(R (R Z5835 u102 102) u126 126),Z2032,Z2032⟩,⟨Z2886,(R (R Z7331 u16 16) u64 64),Z2886,Z2886⟩⟩,⟨⟨(R u1 Z211 1),(R (R Z4308 u84 84) u126 126),(R u1 Z211 1),(R u1 Z211 1)⟩,⟨(R u90 Z1341 90),(R (R Z5372 u29 29) u84 84),(R u90 Z1341 90),(R u90 Z1341 90)⟩,⟨(R u107 Z2276 107),Z6794,(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨Z3103,Z7417,Z3103,Z3103⟩⟩,⟨⟨(R u43 (R u27 Z522 27) 43),(R (R Z4630 u102 102) u112 112),(R u43 (R u27 Z522 27) 43),(R u43 (R u27 Z522 27) 43)⟩,⟨Z1572,(R (R Z5487 u22 22) u102 102),Z1572,Z1572⟩,⟨Z2575,Z6940,Z2575,Z2575⟩,⟨Z3437,(R Z7632 u64 64),Z3437,Z3437⟩⟩,⟨⟨(R (R Z828 u72 72) u112 112),(R Z4965 u22 22),(R (R Z828 u72 72) u112 112),(R (R Z828 u72 72) u112 112)⟩,⟨(R Z1781 u106 106),Z5754,(R Z1781 u106 106),(R Z1781 u106 106)⟩,⟨(R Z2783 u102 102),(R Z7183 u16 16),(R Z2783 u102 102),(R Z2783 u102 102)⟩,⟨Z3708,Z7797,Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4088,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u87 Z1177 87),Z5273,(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨(R u8 Z2059 8),(R (R Z5864 u112 112) u126 126),(R u8 Z2059 8),(R u8 Z2059 8)⟩,⟨Z2957,(R Z7355 u16 16),Z2957,Z2957⟩⟩,⟨⟨(R u8 Z309 8),(R Z4356 u22 22),(R u8 Z309 8),(R u8 Z309 8)⟩,⟨(R u90 Z1359 90),(R (R Z5393 u84 84) u102 102),(R u90 Z1359 90),(R u90 Z1359 90)⟩,⟨(R (R (R Z2458 u16 16) u46 46) u64 64),Z6829,(R (R (R Z2458 u16 16) u46 46) u64 64),(R (R (R Z2458 u16 16) u46 46) u64 64)⟩,⟨(R Z3236 u64 64),Z7470,(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩,⟨⟨Z589,(R (R Z4688 u106 106) u126 126),Z589,Z589⟩,⟨Z1625,(R Z5505 u22 22),Z1625,Z1625⟩,⟨Z2633,Z7024,Z2633,Z2633⟩,⟨Z3501,Z7675,Z3501,Z3501⟩⟩,⟨⟨(R u90 Z927 90),Z5018,(R u90 Z927 90),(R u90 Z927 90)⟩,⟨Z1850,(R (R Z5774 u106 106) u112 112),Z1850,Z1850⟩,⟨(R Z2813 u23 23),(R Z7256 u64 64),(R Z2813 u23 23),(R Z2813 u23 23)⟩,⟨Z3765,(R Z7836 u64 64),Z3765,Z3765⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z4212 u29 29),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u87 Z1193 87),(R Z5299 u106 106),(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z6730 u64 64),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R u43 (R u27 Z3018 27) 43),(R Z7373 u16 16),(R u43 (R u27 Z3018 27) 43),(R u43 (R u27 Z3018 27) 43)⟩⟩,⟨⟨(R u8 Z366 8),(R (R Z4536 u29 29) u112 112),(R u8 Z366 8),(R u8 Z366 8)⟩,⟨Z1430,(R Z5414 u84 84),Z1430,Z1430⟩,⟨(R u113 Z2512 113),(R Z6862 u64 64),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨(R (R Z3314 u112 112) u126 126),(R Z7511 u64 64),(R (R Z3314 u112 112) u126 126),(R (R Z3314 u112 112) u126 126)⟩⟩,⟨⟨Z613,Z4728,Z613,Z613⟩,⟨Z1661,(R Z5721 u29 29),Z1661,Z1661⟩,⟨Z2666,(R Z7060 u16 16),Z2666,Z2666⟩,⟨Z3572,Z7748,Z3572,Z3572⟩⟩,⟨⟨Z999,(R Z5043 u106 106),Z999,Z999⟩,⟨Z1879,(R Z5792 u102 102),Z1879,Z1879⟩,⟨Z2841,(R Z7297 u16 16),Z2841,Z2841⟩,Z3820⟩⟩,⟨⟨⟨(R u8 Z160 8),(R (R Z4254 u22 22) u84 84),(R u8 Z160 8),(R u8 Z160 8)⟩,⟨(R u87 Z1236 87),(R (R Z5320 u22 22) u84 84),(R u87 Z1236 87),(R u87 Z1236 87)⟩,⟨(R u107 Z2230 107),(R Z6771 u16 16),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z3085,(R Z7389 u16 16),Z3085,Z3085⟩⟩,⟨⟨Z459,Z4576,Z459,Z459⟩,⟨(R (R Z1518 u77 77) u125 125),(R (R Z5467 u22 22) u106 106),(R (R Z1518 u77 77) u125 125),(R (R Z1518 u77 77) u125 125)⟩,⟨(R u49 Z2528 49),Z6898,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3378,(R Z7563 u64 64),Z3378,Z3378⟩⟩,⟨⟨(R Z746 u16 16),(R Z4945 u84 84),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R (R (R Z5738 u29 29) u106 106) u112 112),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2714 113),(R Z7144 u64 64),(R u113 Z2714 113),(R u113 Z2714 113)⟩,⟨Z3632,Z7776,Z3632,Z3632⟩⟩,⟨⟨(R (R Z1068 u23 23) u29 29),(R (R Z5200 u84 84) u102 102),(R (R Z1068 u23 23) u29 29),(R (R Z1068 u23 23) u29 29)⟩,⟨Z1955,(R (R Z5817 u102 102) u106 106),Z1955,Z1955⟩,⟨Z2869,(R Z7314 u16 16),Z2869,Z2869⟩,Z3859⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3866,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u87 Z1082 87),(R (R Z5206 u84 84) u126 126),(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨(R Z1965 u46 46),(R (R (R Z5823 u102 102) u106 106) u112 112),(R Z1965 u46 46),(R Z1965 u46 46)⟩,⟨Z2874,(R (R Z7319 u16 16) u64 64),Z2874,Z2874⟩⟩,⟨⟨(R Z189 u72 72),(R Z4276 u84 84),(R Z189 u72 72),(R Z189 u72 72)⟩,⟨(R u90 Z1286 90),(R (R (R Z5325 u22 22) u84 84) u126 126),(R u90 Z1286 90),(R u90 Z1286 90)⟩,⟨Z2242,(R Z6776 u16 16),Z2242,Z2242⟩,⟨Z3092,(R (R Z7394 u16 16) u64 64),Z3092,Z3092⟩⟩,⟨⟨(R Z483 u26 26),(R Z4589 u102 102),(R Z483 u26 26),(R Z483 u26 26)⟩,⟨(R (R (R Z1545 u14 14) u22 22) u26 26),(R Z5472 u22 22),(R (R (R Z1545 u14 14) u22 22) u26 26),(R (R (R Z1545 u14 14) u22 22) u26 26)⟩,⟨(R u113 Z2549 113),(R Z6918 u16 16),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3395,Z7601,Z3395,Z3395⟩⟩,⟨⟨Z756,(R Z4951 u84 84),Z756,Z756⟩,⟨Z1731,(R (R Z5743 u29 29) u112 112),Z1731,Z1731⟩,⟨Z2745,Z7159,Z2745,Z2745⟩,⟨Z3641,Z7783,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4060 u84 84),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1137,(R (R Z5262 u29 29) u106 106),Z1137,Z1137⟩,⟨(R (R Z2048 u101 101) u111 111),(R Z5844 u112 112),(R (R Z2048 u101 101) u111 111),(R (R Z2048 u101 101) u111 111)⟩,⟨Z2893,(R Z7336 u16 16),Z2893,Z2893⟩⟩,⟨⟨(R (R Z244 u77 77) u101 101),(R Z4330 u22 22),(R (R Z244 u77 77) u101 101),(R (R Z244 u77 77) u101 101)⟩,⟨(R u90 Z1346 90),(R (R Z5377 u84 84) u112 112),(R u90 Z1346 90),(R u90 Z1346 90)⟩,⟨(R u45 Z2308 45),Z6803,(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨Z3167,(R Z7433 u64 64),Z3167,Z3167⟩⟩,⟨⟨(R u107 Z545 107),(R (R Z4644 u102 102) u126 126),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R u87 Z1600 87),(R (R (R Z5494 u22 22) u106 106) u112 112),(R u87 Z1600 87),(R u87 Z1600 87)⟩,⟨(R u49 Z2586 49),Z6976,(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3464,(R Z7651 u64 64),Z3464,Z3464⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z5006 u29 29) u106 106),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u43 Z1801 43),(R Z5761 u102 102),(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨Z2789,Z7195,Z2789,Z2789⟩,⟨Z3733,Z7819,Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4104 u112 112),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u87 Z1182 87),(R Z5280 u112 112),(R u87 Z1182 87),(R u87 Z1182 87)⟩,⟨(R u8 Z2064 8),(R Z5871 u126 126),(R u8 Z2064 8),(R u8 Z2064 8)⟩,⟨(R Z2971 u26 26),(R Z7360 u16 16),(R Z2971 u26 26),(R Z2971 u26 26)⟩⟩,⟨⟨Z344,(R Z4520 u29 29),Z344,Z344⟩,⟨(R u27 Z1383 27),(R Z5402 u84 84),(R u27 Z1383 27),(R u27 Z1383 27)⟩,⟨(R u49 Z2494 49),Z6842,(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨(R (R Z3260 u111 111) u125 125),(R Z7478 u64 64),(R (R Z3260 u111 111) u125 125),(R (R Z3260 u111 111) u125 125)⟩⟩,⟨⟨Z596,(R Z4696 u112 112),Z596,Z596⟩,⟨(R Z1647 u64 64),(R (R Z5709 u29 29) u102 102),(R Z1647 u64 64),(R Z1647 u64 64)⟩,⟨Z2648,(R Z7036 u64 64),Z2648,Z2648⟩,⟨Z3521,(R Z7681 u64 64),Z3521,Z3521⟩⟩,⟨⟨(R u87 Z981 87),Z5025,(R u87 Z981 87),(R u87 Z981 87)⟩,⟨Z1862,(R Z5780 u112 112),Z1862,Z1862⟩,⟨(R u87 Z2820 87),Z7274,(R u87 Z2820 87),(R u87 Z2820 87)⟩,⟨Z3794,(R Z7842 u64 64),Z3794,Z3794⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4224 u102 102),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u87 Z1198 87),(R (R Z5305 u112 112) u126 126),(R u87 Z1198 87),(R u87 Z1198 87)⟩,⟨(R Z2178 u46 46),(R Z6747 u64 64),(R Z2178 u46 46),(R Z2178 u46 46)⟩,⟨(R u107 Z3042 107),(R Z7378 u16 16),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨(R (R u8 Z377 8) u16 16),(R (R Z4548 u29 29) u126 126),(R (R u8 Z377 8) u16 16),(R (R u8 Z377 8) u16 16)⟩,⟨(R u90 Z1452 90),(R (R Z5455 u22 22) u29 29),(R u90 Z1452 90),(R u90 Z1452 90)⟩,⟨(R u113 Z2517 113),Z6871,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3320,(R Z7538 u64 64),Z3320,Z3320⟩⟩,⟨⟨(R u45 Z631 45),Z4927,(R u45 Z631 45),(R u45 Z631 45)⟩,⟨Z1668,(R (R (R Z5726 u29 29) u102 102) u106 106),Z1668,Z1668⟩,⟨(R Z2677 u84 84),(R Z7066 u16 16),(R Z2677 u84 84),(R Z2677 u84 84)⟩,⟨Z3599,(R Z7758 u64 64),Z3599,Z3599⟩⟩,⟨⟨Z1004,(R Z5048 u112 112),Z1004,Z1004⟩,⟨Z1884,(R (R Z5802 u106 106) u112 112),Z1884,Z1884⟩,⟨Z2850,(R Z7303 u16 16),Z2850,Z2850⟩,Z3829⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3875,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1124,(R Z5213 u22 22),Z1124,Z1124⟩,⟨Z2006,(R (R Z5827 u102 102) u106 106),Z2006,Z2006⟩,⟨Z2879,(R Z7323 u16 16),Z2879,Z2879⟩⟩,⟨⟨(R (R Z193 u72 72) u84 84),(R (R Z4292 u84 84) u106 106),(R (R Z193 u72 72) u84 84),(R (R Z193 u72 72) u84 84)⟩,⟨(R u90 Z1334 90),(R (R (R Z5365 u29 29) u84 84) u102 102),(R u90 Z1334 90),(R u90 Z1334 90)⟩,⟨(R u43 Z2246 43),Z6781,(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨Z3096,Z7399,Z3096,Z3096⟩⟩,⟨⟨(R u90 Z488 90),Z4608,(R u90 Z488 90),(R u90 Z488 90)⟩,⟨(R u90 Z1550 90),(R (R Z5479 u22 22) u126 126),(R u90 Z1550 90),(R u90 Z1550 90)⟩,⟨(R u113 Z2553 113),(R Z6924 u16 16),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3415,Z7619,Z3415,Z3415⟩⟩,⟨⟨(R (R Z774 u77 77) u111 111),(R (R Z4958 u22 22) u102 102),(R (R Z774 u77 77) u111 111),(R (R Z774 u77 77) u111 111)⟩,⟨Z1754,(R Z5747 u29 29),Z1754,Z1754⟩,⟨(R Z2757 u22 22),(R Z7173 u16 16),(R Z2757 u22 22),(R Z2757 u22 22)⟩,⟨Z3656,Z7788,Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4077 u29 29),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1142,(R (R Z5266 u29 29) u126 126),Z1142,Z1142⟩,⟨Z2052,(R (R Z5854 u106 106) u112 112),Z2052,Z2052⟩,⟨(R u113 Z2928 113),(R Z7340 u16 16),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R (R Z272 u14 14) u22 22),(R Z4344 u22 22),(R (R Z272 u14 14) u22 22),(R (R Z272 u14 14) u22 22)⟩,⟨(R u90 Z1350 90),(R Z5381 u84 84),(R u90 Z1350 90),(R u90 Z1350 90)⟩,⟨(R (R u45 Z2312 45) u46 46),(R Z6817 u64 64),(R (R u45 Z2312 45) u46 46),(R (R u45 Z2312 45) u46 46)⟩,⟨(R (R Z3182 u46 46) u64 64),Z7455,(R (R Z3182 u46 46) u64 64),(R (R Z3182 u46 46) u64 64)⟩⟩,⟨⟨(R Z559 u91 91),Z4660,(R Z559 u91 91),(R Z559 u91 91)⟩,⟨(R u87 Z1607 87),(R (R Z5498 u22 22) u106 106),(R u87 Z1607 87),(R u87 Z1607 87)⟩,⟨(R u113 Z2603 113),Z7005,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3489,Z7661,Z3489,Z3489⟩⟩,⟨⟨Z883,(R (R Z5010 u29 29) u126 126),Z883,Z883⟩,⟨(R u107 Z1818 107),(R Z5765 u102 102),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨Z2795,Z7208,Z2795,Z2795⟩,⟨Z3758,Z7827,Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4112,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u87 Z1186 87),(R (R Z5286 u102 102) u106 106),(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨(R u8 Z2068 8),(R Z6597 u64 64),(R u8 Z2068 8),(R u8 Z2068 8)⟩,⟨(R (R Z2993 u106 106) u126 126),(R Z7365 u16 16),(R (R Z2993 u106 106) u126 126),(R (R Z2993 u106 106) u126 126)⟩⟩,⟨⟨(R u8 Z354 8),(R Z4528 u29 29),(R u8 Z354 8),(R u8 Z354 8)⟩,⟨Z1413,(R (R Z5407 u84 84) u106 106),Z1413,Z1413⟩,⟨(R u49 Z2505 49),Z6846,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3295,Z7484,Z3295,Z3295⟩⟩,⟨⟨Z603,(R Z4706 u112 112),Z603,Z603⟩,⟨(R (R Z1651 u16 16) u64 64),(R Z5713 u29 29),(R (R Z1651 u16 16) u64 64),(R (R Z1651 u16 16) u64 64)⟩,⟨Z2652,Z7049,Z2652,Z2652⟩,⟨Z3545,(R Z7687 u64 64),Z3545,Z3545⟩⟩,⟨⟨Z992,(R (R Z5030 u102 102) u106 106),Z992,Z992⟩,⟨Z1869,(R Z5784 u126 126),Z1869,Z1869⟩,⟨Z2827,(R Z7282 u64 64),Z2827,Z2827⟩,⟨Z3810,(R Z7851 u64 64),Z3810,Z3810⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4236 u112 112),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u8 Z1218 8),(R Z5310 u126 126),(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨(R u43 Z2221 43),Z6758,(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨(R Z3073 u64 64),(R (R Z7382 u16 16) u64 64),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u1 Z408 1),(R Z4557 u102 102),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1494,(R (R Z5460 u22 22) u29 29),Z1494,Z1494⟩,⟨(R u113 Z2521 113),Z6875,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3324,Z7553,Z3324,Z3324⟩⟩,⟨⟨(R u110 (R u78 Z710 78) 110),Z4934,(R u110 (R u78 Z710 78) 110),(R u110 (R u78 Z710 78) 110)⟩,⟨Z1672,(R (R (R Z5730 u29 29) u102 102) u126 126),Z1672,Z1672⟩,⟨Z2681,(R Z7106 u64 64),Z2681,Z2681⟩,⟨Z3614,Z7764,Z3614,Z3614⟩⟩,⟨⟨Z1008,Z5053,Z1008,Z1008⟩,⟨Z1888,(R Z5806 u106 106),Z1888,Z1888⟩,⟨Z2859,(R Z7307 u16 16),Z2859,Z2859⟩,Z3833⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3882,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1128,(R (R Z5217 u22 22) u112 112),Z1128,Z1128⟩,⟨Z2021,(R (R Z5831 u102 102) u112 112),Z2021,Z2021⟩,⟨Z2883,(R Z7327 u16 16),Z2883,Z2883⟩⟩,⟨⟨(R u1 Z200 1),(R Z4302 u84 84),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u90 Z1338 90),(R (R Z5369 u29 29) u84 84),(R u90 Z1338 90),(R u90 Z1338 90)⟩,⟨(R u43 Z2250 43),Z6788,(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨Z3100,Z7406,Z3100,Z3100⟩⟩,⟨⟨(R u90 (R u78 Z502 78) 90),(R Z4624 u102 102),(R u90 (R u78 Z502 78) 90),(R u90 (R u78 Z502 78) 90)⟩,⟨(R u90 (R u78 Z1557 78) 90),(R (R (R Z5483 u22 22) u102 102) u112 112),(R u90 (R u78 Z1557 78) 90),(R u90 (R u78 Z1557 78) 90)⟩,⟨(R u113 Z2557 113),(R Z6930 u16 16),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3433,Z7628,Z3433,Z3433⟩⟩,⟨⟨(R u78 Z806 78),(R Z4962 u22 22),(R u78 Z806 78),(R u78 Z806 78)⟩,⟨(R (R Z1778 u102 102) u106 106),(R Z5751 u29 29),(R (R Z1778 u102 102) u106 106),(R (R Z1778 u102 102) u106 106)⟩,⟨Z2773,(R Z7178 u16 16),Z2773,Z2773⟩,⟨Z3674,(R Z7793 u64 64),Z3674,Z3674⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4081,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1147,Z5270,Z1147,Z1147⟩,⟨(R u8 Z2056 8),(R (R Z5860 u106 106) u126 126),(R u8 Z2056 8),(R u8 Z2056 8)⟩,⟨Z2947,(R Z7349 u16 16),Z2947,Z2947⟩⟩,⟨⟨Z300,(R (R Z4350 u22 22) u112 112),Z300,Z300⟩,⟨(R u90 Z1355 90),(R (R Z5390 u84 84) u102 102),(R u90 Z1355 90),(R u90 Z1355 90)⟩,⟨(R u45 (R u43 Z2395 43) 45),Z6824,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨(R Z3232 u64 64),Z7463,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R Z586 u16 16),(R (R Z4676 u106 106) u112 112),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1614,(R (R Z5502 u22 22) u112 112),Z1614,Z1614⟩,⟨(R u113 Z2616 113),(R Z7021 u64 64),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3496,(R Z7672 u64 64),Z3496,Z3496⟩⟩,⟨⟨(R Z907 u26 26),Z5014,(R Z907 u26 26),(R Z907 u26 26)⟩,⟨Z1837,Z5770,Z1837,Z1837⟩,⟨(R Z2810 u23 23),Z7231,(R Z2810 u23 23),(R Z2810 u23 23)⟩,⟨Z3762,(R Z7832 u64 64),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4196 u22 22),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u87 Z1190 87),(R Z5291 u102 102),(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨(R (R (R Z2099 u72 72) u102 102) u112 112),Z6719,(R (R (R Z2099 u72 72) u102 102) u112 112),(R (R (R Z2099 u72 72) u102 102) u112 112)⟩,⟨(R u43 Z3007 43),(R Z7370 u16 16),(R u43 Z3007 43),(R u43 Z3007 43)⟩⟩,⟨⟨(R u8 Z360 8),(R (R Z4533 u29 29) u112 112),(R u8 Z360 8),(R u8 Z360 8)⟩,⟨(R u27 Z1421 27),(R (R Z5411 u84 84) u112 112),(R u27 Z1421 27),(R u27 Z1421 27)⟩,⟨(R u113 Z2509 113),(R Z6855 u64 64),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨(R (R Z3311 u112 112) u126 126),Z7502,(R (R Z3311 u112 112) u126 126),(R (R Z3311 u112 112) u126 126)⟩⟩,⟨⟨Z610,(R Z4716 u126 126),Z610,Z610⟩,⟨Z1658,(R Z5718 u29 29),Z1658,Z1658⟩,⟨Z2660,(R Z7057 u16 16),Z2660,Z2660⟩,⟨Z3555,Z7737,Z3555,Z3555⟩⟩,⟨⟨Z996,(R Z5035 u102 102),Z996,Z996⟩,⟨Z1875,(R Z5788 u126 126),Z1875,Z1875⟩,⟨(R u87 Z2833 87),(R Z7293 u16 16),(R u87 Z2833 87),(R u87 Z2833 87)⟩,Z3816⟩⟩,⟨⟨⟨(R u8 Z152 8),(R Z4248 u126 126),(R u8 Z152 8),(R u8 Z152 8)⟩,⟨(R (R Z1223 u22 22) u23 23),(R (R Z5317 u22 22) u84 84),(R (R Z1223 u22 22) u23 23),(R (R Z1223 u22 22) u23 23)⟩,⟨(R u43 Z2225 43),(R Z6767 u16 16),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R Z3078 u64 64),(R Z7386 u16 16),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4570 u112 112),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R (R Z1515 u77 77) u125 125),(R Z5464 u22 22),(R (R Z1515 u77 77) u125 125),(R (R Z1515 u77 77) u125 125)⟩,⟨(R u49 Z2525 49),Z6888,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3339,Z7558,Z3339,Z3339⟩⟩,⟨⟨(R u110 (R u78 Z715 78) 110),(R (R Z4941 u29 29) u84 84),(R u110 (R u78 Z715 78) 110),(R u110 (R u78 Z715 78) 110)⟩,⟨Z1676,(R Z5735 u29 29),Z1676,Z1676⟩,⟨(R u49 Z2694 49),(R Z7117 u64 64),(R u49 Z2694 49),(R u49 Z2694 49)⟩,⟨Z3618,Z7770,Z3618,Z3618⟩⟩,⟨⟨(R (R (R Z1064 u22 22) u23 23) u29 29),(R (R Z5193 u22 22) u84 84),(R (R (R Z1064 u22 22) u23 23) u29 29),(R (R (R Z1064 u22 22) u23 23) u29 29)⟩,⟨(R u45 Z1899 45),(R Z5812 u126 126),(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨(R Z2866 u64 64),(R Z7311 u16 16),(R Z2866 u64 64),(R Z2866 u64 64)⟩,Z3847⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3886,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1133,(R Z5221 u22 22),Z1133,Z1133⟩,⟨(R (R Z2043 u101 101) u111 111),(R Z5836 u102 102),(R (R Z2043 u101 101) u111 111),(R (R Z2043 u101 101) u111 111)⟩,⟨Z2888,(R Z7332 u16 16),Z2888,Z2888⟩⟩,⟨⟨(R u1 Z213 1),(R Z4312 u84 84),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u90 Z1342 90),(R Z5373 u84 84),(R u90 Z1342 90),(R u90 Z1342 90)⟩,⟨(R u107 Z2277 107),Z6796,(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨Z3104,(R Z7422 u64 64),Z3104,Z3104⟩⟩,⟨⟨(R u43 Z525 43),(R (R Z4632 u102 102) u112 112),(R u43 Z525 43),(R u43 Z525 43)⟩,⟨(R u27 Z1578 27),(R (R Z5488 u22 22) u106 106),(R u27 Z1578 27),(R u27 Z1578 27)⟩,⟨(R u49 Z2576 49),(R Z6945 u64 64),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3439,Z7645,Z3439,Z3439⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z5002 u29 29),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R (R Z1782 u102 102) u106 106),(R Z5755 u106 106),(R (R Z1782 u102 102) u106 106),(R (R Z1782 u102 102) u106 106)⟩,⟨(R (R Z2784 u102 102) u126 126),(R Z7184 u16 16),(R (R Z2784 u102 102) u126 126),(R (R Z2784 u102 102) u126 126)⟩,⟨Z3712,(R Z7802 u64 64),Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4092 u102 102),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u87 Z1178 87),Z5274,(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨Z2060,(R Z5865 u112 112),Z2060,Z2060⟩,⟨Z2958,(R Z7356 u16 16),Z2958,Z2958⟩⟩,⟨⟨(R u87 Z340 87),(R (R Z4364 u22 22) u126 126),(R u87 Z340 87),(R u87 Z340 87)⟩,⟨(R u27 Z1361 27),(R (R (R Z5395 u84 84) u102 102) u126 126),(R u27 Z1361 27),(R u27 Z1361 27)⟩,⟨(R (R (R Z2459 u16 16) u46 46) u64 64),Z6833,(R (R (R Z2459 u16 16) u46 46) u64 64),(R (R (R Z2459 u16 16) u46 46) u64 64)⟩,⟨Z3237,(R Z7473 u64 64),Z3237,Z3237⟩⟩,⟨⟨(R Z590 u16 16),(R Z4692 u106 106),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1626,(R (R Z5506 u22 22) u126 126),Z1626,Z1626⟩,⟨Z2639,(R Z7026 u64 64),Z2639,Z2639⟩,⟨Z3505,Z7676,Z3505,Z3505⟩⟩,⟨⟨(R u90 Z929 90),(R Z5019 u126 126),(R u90 Z929 90),(R u90 Z929 90)⟩,⟨Z1853,(R Z5775 u106 106),Z1853,Z1853⟩,⟨Z2815,Z7258,Z2815,Z2815⟩,⟨Z3767,Z7837,Z3767,Z3767⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4213,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u87 Z1194 87),(R (R Z5301 u106 106) u126 126),(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨(R u45 (R u43 Z2114 43) 45),(R Z6732 u16 16),(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨(R u107 Z3028 107),(R Z7374 u16 16),(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨(R u8 Z369 8),(R Z4538 u29 29),(R u8 Z369 8),(R u8 Z369 8)⟩,⟨Z1431,(R (R Z5415 u84 84) u126 126),Z1431,Z1431⟩,⟨(R u113 Z2513 113),Z6863,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨(R Z3315 u112 112),Z7525,(R Z3315 u112 112),(R Z3315 u112 112)⟩⟩,⟨⟨Z614,(R Z4732 u126 126),Z614,Z614⟩,⟨Z1663,(R Z5722 u29 29),Z1663,Z1663⟩,⟨Z2668,(R Z7061 u16 16),Z2668,Z2668⟩,⟨Z3574,(R Z7753 u64 64),Z3574,Z3574⟩⟩,⟨⟨Z1000,(R Z5044 u106 106),Z1000,Z1000⟩,⟨Z1880,(R Z5796 u106 106),Z1880,Z1880⟩,⟨Z2843,(R Z7299 u16 16),Z2843,Z2843⟩,Z3821⟩⟩,⟨⟨⟨Z161,(R (R Z4256 u22 22) u84 84),Z161,Z161⟩,⟨Z1242,(R (R (R Z5321 u22 22) u84 84) u106 106),Z1242,Z1242⟩,⟨(R u107 Z2238 107),(R Z6772 u16 16),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z3087,(R Z7390 u16 16),Z3087,Z3087⟩⟩,⟨⟨Z463,Z4580,Z463,Z463⟩,⟨Z1519,(R (R Z5468 u22 22) u112 112),Z1519,Z1519⟩,⟨(R u49 Z2529 49),(R Z6900 u64 64),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3380,Z7572,Z3380,Z3380⟩⟩,⟨⟨(R Z747 u16 16),(R (R Z4946 u84 84) u106 106),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u49 (R u1 Z1694 1) 49),(R (R Z5739 u29 29) u106 106),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u113 Z2720 113),(R Z7151 u64 64),(R u113 Z2720 113),(R u113 Z2720 113)⟩,⟨Z3633,Z7778,Z3633,Z3633⟩⟩,⟨⟨(R u87 Z1070 87),(R (R Z5202 u84 84) u106 106),(R u87 Z1070 87),(R u87 Z1070 87)⟩,⟨Z1956,(R (R Z5818 u102 102) u112 112),Z1956,Z1956⟩,⟨Z2870,(R Z7315 u16 16),Z2870,Z2870⟩,Z3860⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31683 ok31683)
