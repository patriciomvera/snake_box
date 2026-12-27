import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib
namespace Q7.Orbit333356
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
def fstPort (b : Bool) : Nat := if b then 0 else 31
def sndPort (b : Bool) : Nat := if b then 48 else 47
def common (b : Bool) : List Nat := if b then [16,32] else [15,63]
def exclL (b : Bool) : List Nat := if b then [1,2,4,8] else [23,27,29,30]
def exclR (b : Bool) : List Nat := if b then [49,50,52,56] else [39,43,45,46]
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
    (degree : ∀ p ∈ [0,31,47,48], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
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
end Q7.Orbit333356
namespace Q7.Orbit333356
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

end Q7.Orbit333356
namespace Cert333356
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
end Cert333356
namespace Cert333356
open Q7.Orbit333356
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,31,47,48]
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
  if b then [7,11,13,14,19,21,22,25,26,28,35,37,38,41,42,44,55,59,61,62]
  else [3,5,6,9,10,12,17,18,20,24,33,34,36,40,51,53,54,57,58,60]
def which (s t x : Nat) := if x = 16 ∨ x = 15 then s else t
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
end Cert333356
namespace Q7.Orbit333356
open Cert333356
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
end Q7.Orbit333356
namespace Q7.Orbit333356
open Cert333356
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
end Q7.Orbit333356
namespace Q7.Orbit333356
open Cert333356
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 31 47 48 = [3,3,3,3,5,6] := by decide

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
end Q7.Orbit333356
namespace Q7.Orbit333356
open Cert333356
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,31,47,48]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit333356
open Q7.Orbit333356 Cert333356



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
private def s29444 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 9371909845535072895004) (lf 57349) (lf 57349)) (node (lf 31339638579237) (lf 10804936724) (lf 31339638579237) (lf 31339638579237)) (node (lf 5973385241) (lf 765688905285664780) (lf 5973385241) (lf 5973385241)) (node (lf 3449251) (lf 111056177938454) (lf 3449251) (lf 3449251))) (node (node (lf 43433863536651) (lf 9150395803058917769260) (lf 43433863536651) (lf 43433863536651)) (node (lf 9298010295745849426076) (lf 13288915105) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 14966972575) (lf 78068681195534) (lf 14966972575) (lf 14966972575)) (node (lf 3408193) (lf 137455463252004) (lf 3408193) (lf 3408193))) (node (node (lf 118759605141657) (lf 9371873833230728282170) (lf 118759605141657) (lf 118759605141657)) (node (lf 972891882211819716) (lf 141303083483244) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 132507057627309) (lf 9003074035555431710734) (lf 132507057627309) (lf 132507057627309)) (node (lf 3375485) (lf 909820588720734250) (lf 3375485) (lf 3375485))) (node (node (lf 129205167038635) (lf 91270270746632) (lf 129205167038635) (lf 129205167038635)) (node (lf 1712209) (lf 909801896485765128) (lf 1712209) (lf 1712209)) (node (lf 1153058410315055288) (lf 16510402580) (lf 1153058410315055288) (lf 1153058410315055288)) (node (lf 6420178589958019465240) (lf 1126029662503256172) (lf 6420178589958019465240) (lf 6420178589958019465240)))) (node (node (node (lf 1543626759) (lf 7822230222052832739358) (lf 1543626759) (lf 1543626759)) (node (lf 135802102669479) (lf 141303619682324) (lf 135802102669479) (lf 135802102669479)) (node (lf 52232909905995) (lf 76969169682444) (lf 52232909905995) (lf 52232909905995)) (node (lf 3440913) (lf 129753513033764) (lf 3440913) (lf 3440913))) (node (node (lf 1187857) (lf 9298077842039919706156) (lf 1187857) (lf 1187857)) (node (lf 1056825) (lf 141298653085738) (lf 1056825) (lf 1056825)) (node (lf 1777873) (lf 1125977980355772430) (lf 1777873) (lf 1777873)) (node (lf 3391821) (lf 16510140466) (lf 3391821) (lf 3391821))) (node (node (lf 14832345229) (lf 9372026963314640552008) (lf 14832345229) (lf 14832345229)) (node (lf 128656686547147) (lf 129753177489490) (lf 128656686547147) (lf 128656686547147)) (node (lf 139654084772014) (lf 93461307228180) (lf 139654084772014) (lf 139654084772014)) (node (lf 7822104113566684741648) (lf 111063962566706) (lf 7822104113566684741648) (lf 7822104113566684741648))) (node (node (lf 59926403915789) (lf 141296639574028) (lf 59926403915789) (lf 59926403915789)) (node (lf 16174948557) (lf 909818393321357320) (lf 16174948557) (lf 16174948557)) (node (lf 2072701) (lf 137455463251988) (lf 2072701) (lf 2072701)) (lf 8855211858086892765208))) (node (node (node (lf 109962438312073) (lf 8855247895680004816936) (lf 109962438312073) (lf 109962438312073)) (node (lf 12416622761) (lf 10805198870) (lf 12416622761) (lf 12416622761)) (node (lf 6241820749) (lf 108861046800396) (lf 6241820749) (lf 6241820749)) (node (lf 3391773) (lf 5503336484) (lf 3391773) (lf 3391773))) (node (node (lf 15944596496389) (lf 8855355988668131672116) (lf 15944596496389) (lf 15944596496389)) (node (lf 2105521) (lf 1157562554597195818) (lf 2105521) (lf 2105521)) (node (lf 925737) (lf 9002776797980024717326) (lf 925737) (lf 925737)) (node (lf 3318163) (lf 1062960573874798666) (lf 3318163) (lf 3318163))) (node (node (lf 1319071) (lf 8855419056655101018196) (lf 1319071) (lf 1319071)) (node (lf 114912724082885) (lf 630578716099051528) (lf 114912724082885) (lf 114912724082885)) (node (lf 68727597867093) (lf 129753513033748) (lf 68727597867093) (lf 68727597867093)) (node (lf 6420241635954756255760) (lf 1126029657402867762) (lf 6420241635954756255760) (lf 6420241635954756255760))) (node (node (lf 97318524510375) (lf 88520081948684) (lf 97318524510375) (lf 97318524510375)) (node (lf 46734814781461) (lf 135249057431560) (lf 46734814781461) (lf 46734814781461)) (node (lf 9445872513900345000124) (lf 111061815083030) (lf 9445872513900345000124) (lf 9445872513900345000124)) (lf 9371864807339775852568))) (node (node (node (lf 81000834017446539126980612) (lf 9298239969427482083368) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1126004373065261226) (lf 17248600100) (lf 1126004373065261226) (lf 1126004373065261226)) (node (lf 8523604059) (lf 9224470992137856385036) (lf 8523604059) (lf 8523604059)) (node (lf 3162411) (lf 16510402596) (lf 3162411) (lf 3162411))) (node (node (lf 47832447000599) (lf 8043618185729653817398) (lf 47832447000599) (lf 47832447000599)) (node (lf 125358017413317) (lf 909834887673495620) (lf 125358017413317) (lf 125358017413317)) (node (lf 16846250187) (lf 9224254820455253835790) (lf 16846250187) (lf 16846250187)) (node (lf 3178869) (lf 909820588183666730) (lf 3178869) (lf 3178869))) (node (node (lf 2751766537) (lf 9372063002007264231514) (lf 2751766537) (lf 2751766537)) (node (lf 8707854109071898083468) (lf 91268592074760) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 140204444672243) (lf 5503336468) (lf 140204444672243) (lf 140204444672243)) (node (lf 7600977371862391160848) (lf 9003074065242245660740) (lf 7600977371862391160848) (lf 7600977371862391160848))) (node (node (lf 7583703057) (lf 909815644944941070) (lf 7583703057) (lf 7583703057)) (node (lf 48934106587159) (lf 135249057693704) (lf 48934106587159) (lf 48934106587159)) (node (lf 1056889) (lf 5503336470) (lf 1056889) (lf 1056889)) (lf 7895918118056491204636)))) (node (node (node (node (lf 872488965) (lf 9372080982320913285148) (lf 872488965) (lf 872488965)) (node (lf 64324987412501) (lf 13288874004) (lf 64324987412501) (lf 64324987412501)) (node (lf 14564384981) (lf 76971317035020) (lf 14564384981) (lf 14564384981)) (node (lf 3383707) (lf 129749620506646) (lf 3383707) (lf 3383707))) (node (node (lf 81605370651179753903570950) (lf 7527109346167288709164) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 8523341883) (lf 11141390418) (lf 8523341883) (lf 8523341883)) (node (lf 1056863) (lf 78070828679182) (lf 1056863) (lf 1056863)) (node (lf 3547567) (lf 909820594357878826) (lf 3547567) (lf 3547567))) (node (node (lf 1532061) (lf 9150666026733141884986) (lf 1532061) (lf 1532061)) (node (lf 1663051) (lf 17248993478) (lf 1663051) (lf 1663051)) (node (lf 9298240007368016167084) (lf 11140251668) (lf 9298240007368016167084) (lf 9298240007368016167084)) (node (lf 3539325) (lf 1062942977796227114) (lf 3539325) (lf 3539325))) (node (node (lf 128654538801323) (lf 108862456791048) (lf 128654538801323) (lf 128654538801323)) (node (lf 5436465169) (lf 74770146426888) (lf 5436465169) (lf 5436465169)) (node (lf 69827377979451) (lf 1098989367538040852) (lf 69827377979451) (lf 69827377979451)) (node (lf 9297870665461944008728) (lf 1098989367538106442) (lf 9297870665461944008728) (lf 9297870665461944008728)))) (node (node (node (lf 22541666230281) (lf 8855355976573503766558) (lf 22541666230281) (lf 22541666230281)) (node (lf 1515577) (lf 141304022384660) (lf 1515577) (lf 1515577)) (node (lf 12765696389844770185298) (lf 1062926485121433612) (lf 12765696389844770185298) (lf 12765696389844770185298)) (node (lf 3277077) (lf 93461844148260) (lf 3277077) (lf 3277077))) (node (node (lf 26939175837705) (lf 9371900847131911159852) (lf 26939175837705) (lf 26939175837705)) (node (lf 1564857) (lf 108863060975658) (lf 1564857) (lf 1564857)) (node (lf 1712289) (lf 108862792384526) (lf 1712289) (lf 1712289)) (node (lf 3227987) (lf 107763280265284) (lf 3227987) (lf 3227987))) (node (node (lf 52228882882575) (lf 9371900864724097204300) (lf 52228882882575) (lf 52228882882575)) (node (lf 44535388921925) (lf 16510099538) (lf 44535388921925) (lf 44535388921925)) (node (lf 1974385) (lf 111055640756244) (lf 1974385) (lf 1974385)) (node (lf 5829873768000938803216) (lf 16510402610) (lf 5829873768000938803216) (lf 5829873768000938803216))) (node (node (lf 130303739125901) (lf 141296639705100) (lf 130303739125901) (lf 130303739125901)) (node (lf 50033618231379) (lf 135251071401992) (lf 50033618231379) (lf 50033618231379)) (node (lf 114852675792889672658419772) (lf 107756703219734) (lf 114852675792889672658419772) (lf 114852675792889672658419772)) (lf 6715425574329711493144))) (node (node (node (lf 5033271307) (lf 7379535391378320605224) (lf 5033271307) (lf 5033271307)) (node (lf 1531963) (lf 141303082745878) (lf 1531963) (lf 1531963)) (node (lf 8389369885) (lf 891820487754678284) (lf 8389369885) (lf 8389369885)) (node (lf 3522845) (lf 137447141163044) (lf 3522845) (lf 3522845))) (node (node (lf 46732801155093) (lf 8855392017465150701620) (lf 46732801155093) (lf 46732801155093)) (node (lf 46734412161093) (lf 17248600114) (lf 46734412161093) (lf 46734412161093)) (node (lf 8121098313) (lf 909805195020877838) (lf 8121098313) (lf 8121098313)) (node (lf 3473761) (lf 129753513033810) (lf 3473761) (lf 3473761))) (node (node (lf 29140078370853) (lf 9298276022413756923988) (lf 29140078370853) (lf 29140078370853)) (node (lf 130305886871749) (lf 7453115184498247565320) (lf 130305886871749) (lf 130305886871749)) (node (lf 1675407239156768820) (lf 93461844148244) (lf 1675407239156768820) (lf 1675407239156768820)) (node (lf 7527046280379342618640) (lf 1062958376864809028) (lf 7527046280379342618640) (lf 7527046280379342618640))) (node (node (lf 96218744414351) (lf 141303754096652) (lf 96218744414351) (lf 96218744414351)) (node (lf 64327135043605) (lf 882780299258789896) (lf 64327135043605) (lf 64327135043605)) (node (lf 1720445434923532382) (lf 16510140438) (lf 1720445434923532382) (lf 1720445434923532382)) (lf 9371909843336049639448))) (node (node (node (lf 94568470151309) (lf 9372080988917983051816) (lf 94568470151309) (lf 94568470151309)) (node (lf 8389107771) (lf 10805198884) (lf 8389107771) (lf 8389107771)) (node (lf 6376054815) (lf 765690004797292558) (lf 6376054815) (lf 6376054815)) (node (lf 3326251) (lf 1098989367538040868) (lf 3326251) (lf 3326251))) (node (node (lf 47832446984199) (lf 9298140897932261146678) (lf 47832446984199) (lf 47832446984199)) (node (lf 117661570236615) (lf 1062957275004371012) (lf 117661570236615) (lf 117661570236615)) (node (lf 68727060930637) (lf 1098987170259959822) (lf 68727060930637) (lf 68727060930637)) (node (lf 3252619) (lf 891820489767944234) (lf 3252619) (lf 3252619))) (node (node (lf 96768366002312) (lf 9372081028500401651824) (lf 96768366002312) (lf 96768366002312)) (node (lf 114912858300615) (lf 108860778119176) (lf 114912858300615) (lf 114912858300615)) (node (lf 140204310421719) (lf 137447141163028) (lf 140204310421719) (lf 140204310421719)) (node (lf 8043735258429244735504) (lf 1126035159927177284) (lf 8043735258429244735504) (lf 8043735258429244735504))) (node (node (lf 16174686383) (lf 1098966829294845966) (lf 16174686383) (lf 16174686383)) (node (lf 135804653068487) (lf 639588114242846732) (lf 135804653068487) (lf 135804653068487)) (node (lf 2105593) (lf 137447141163030) (lf 2105593) (lf 2105593)) (lf 7600833263271384809500)))) (node (node (node (node (lf 1409392645) (lf 6641602572536254922782) (lf 1409392645) (lf 1409392645)) (node (lf 134153036562613) (lf 8657715220) (lf 134153036562613) (lf 134153036562613)) (node (lf 14564368585) (lf 1125976880844013580) (lf 14564368585) (lf 14564368585)) (node (lf 3178765) (lf 1099008059235991574) (lf 3178765) (lf 3178765))) (node (node (lf 113810124972175) (lf 7527172396562072010796) (lf 113810124972175) (lf 113810124972175)) (node (lf 4228243487) (lf 141303083221100) (lf 4228243487) (lf 4228243487)) (node (lf 1827033) (lf 78068681310222) (lf 1827033) (lf 1827033)) (node (lf 3293509) (lf 135251340083242) (lf 3293509) (lf 3293509))) (node (node (lf 1794207) (lf 9372062984415078187066) (lf 1794207) (lf 1794207)) (node (lf 1486230763086635018) (lf 111061479604298) (lf 1486230763086635018) (lf 1486230763086635018)) (node (lf 9298240007367613317292) (lf 13287735316) (lf 9298240007367613317292) (lf 9298240007367613317292)) (node (lf 3506559) (lf 1126035158182346794) (lf 3506559) (lf 3506559))) (node (node (lf 26941055131685) (lf 141296371646472) (lf 26941055131685) (lf 26941055131685)) (node (lf 7583965257) (lf 74772293910536) (lf 7583965257) (lf 7583965257)) (node (lf 1702428837122097210) (lf 134148203888660) (lf 1702428837122097210) (lf 1702428837122097210)) (node (lf 7379454317788934766616) (lf 1099008059235991634) (lf 7379454317788934766616) (lf 7379454317788934766616)))) (node (node (node (lf 79791760605869319544422404) (lf 9298122870339612098590) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 3825639449) (lf 11141390358) (lf 3825639449) (lf 3825639449)) (node (lf 14967070923) (lf 108862792368140) (lf 14967070923) (lf 14967070923)) (node (lf 3277079) (lf 93463991631908) (lf 3277079) (lf 3277079))) (node (node (lf 82209907429036952849055752) (lf 9372026947921477763116) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 1548473) (lf 1157536166317735978) (lf 1548473) (lf 1548473)) (node (lf 1990891) (lf 1098969578073915406) (lf 1990891) (lf 1990891)) (node (lf 3391829) (lf 1126007670123216964) (lf 3391829) (lf 3391829))) (node (node (lf 10551960982613844549646) (lf 9372026965513663807564) (lf 10551960982613844549646) (lf 10551960982613844549646)) (node (lf 42336231399437) (lf 1157559260491448428) (lf 42336231399437) (lf 42336231399437)) (node (lf 16175177937) (lf 16509075476) (lf 16175177937) (lf 16175177937)) (node (lf 7895909104260166680592) (lf 1098989367538040882) (lf 7895909104260166680592) (lf 7895909104260166680592))) (node (node (lf 1062952877965025450) (lf 88520081686540) (lf 1062952877965025450) (lf 1062952877965025450)) (node (lf 185823505596499) (lf 7453250292487068925960) (lf 185823505596499) (lf 185823505596499)) (node (lf 139105067245805) (lf 129749620129814) (lf 139105067245805) (lf 139105067245805)) (lf 7379517368183718068248))) (node (node (node (lf 1155085) (lf 9297996775047603634216) (lf 1155085) (lf 1155085)) (node (lf 67623924949035) (lf 17248993302) (lf 67623924949035) (lf 67623924949035)) (node (lf 14832804045) (lf 1062958373106712588) (lf 14832804045) (lf 14832804045)) (node (lf 3490079) (lf 1062957271447273508) (lf 3490079) (lf 3490079))) (node (node (lf 10182836931263069331460) (lf 8043744285419708792884) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 1459212463588810756) (lf 17247649842) (lf 1459212463588810756) (lf 1459212463588810756)) (node (lf 1621361844067827752) (lf 135249460084750) (lf 1621361844067827752) (lf 1621361844067827752)) (node (lf 3309929) (lf 1099008062591500396) (lf 3309929) (lf 3309929))) (node (node (lf 1315079681179164676) (lf 9372026971011221946454) (lf 1315079681179164676) (lf 1315079681179164676)) (node (lf 130305886871693) (lf 6272532570977943535624) (lf 130305886871693) (lf 130305886871693)) (node (lf 139104933028069) (lf 93463991631892) (lf 139104933028069) (lf 139104933028069)) (node (lf 8855211853688846254096) (lf 909834882371895364) (lf 8855211853688846254096) (lf 8855211853688846254096))) (node (node (lf 11745419407) (lf 88520215674894) (lf 11745419407) (lf 11745419407)) (node (lf 134705007206597) (lf 108860778627080) (lf 134705007206597) (lf 134705007206597)) (node (lf 1720445434923302974) (lf 108863060000790) (lf 1720445434923302974) (lf 1720445434923302974)) (lf 9372026936926361485336))) (node (node (node (lf 918828892453732493) (lf 6862999537914772619308) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 8389107741) (lf 134151224066084) (lf 8389107741) (lf 8389107741)) (node (lf 14967070935) (lf 78070828662798) (lf 14967070935) (lf 14967070935)) (node (lf 3277107) (lf 134148203888676) (lf 3277107) (lf 3277107))) (node (node (lf 1253401) (lf 8855337977568157040698) (lf 1253401) (lf 1253401)) (node (lf 1646665) (lf 135253084872772) (lf 1646665) (lf 1646665)) (node (lf 1639378441600868428) (lf 8707773007988211138574) (lf 1639378441600868428) (lf 1639378441600868428)) (node (lf 3449251) (lf 1107993271881728042) (lf 3449251) (lf 3449251))) (node (node (lf 1400875) (lf 17248993313) (lf 1400875) (lf 1400875)) (node (lf 122609439695047) (lf 1098953083653881864) (lf 122609439695047) (lf 122609439695047)) (node (lf 1144050661371822294) (lf 1062957271447273492) (lf 1144050661371822294) (lf 1144050661371822294)) (node (lf 6346382606463792283672) (lf 135253487829066) (lf 6346382606463792283672) (lf 6346382606463792283672))) (node (node (lf 16174686377) (lf 10804707348) (lf 16174686377) (lf 16174686377)) (node (lf 135254830145734) (lf 639588116256112652) (lf 135254830145734) (lf 135254830145734)) (node (lf 3227907) (lf 135253084110870) (lf 3227907) (lf 3227907)) (lf 7822230220953321111580)))) (node (node (node (node (lf 4630683653) (lf 6715398556030482104350) (lf 4630683653) (lf 4630683653)) (node (lf 1499191) (lf 141303082745876) (lf 1499191) (lf 1499191)) (node (lf 14564270233) (lf 1062926485121318924) (lf 14564270233) (lf 14564270233)) (node (lf 3293455) (lf 107763280150564) (lf 3293455) (lf 3293455))) (node (node (lf 113260302041231) (lf 9150485875051465343020) (lf 113260302041231) (lf 113260302041231)) (node (lf 17114325175) (lf 17248993446) (lf 17114325175) (lf 17114325175)) (node (lf 1810649) (lf 78070828793870) (lf 1810649) (lf 1810649)) (node (lf 3244363) (lf 111061815083058) (lf 3244363) (lf 3244363))) (node (node (lf 10478020867438799912972) (lf 9371864833728054919240) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 129206509478091) (lf 1157559258209747018) (lf 129206509478091) (lf 129206509478091)) (node (lf 16174932143) (lf 134148203397140) (lf 16174932143) (lf 16174932143)) (node (lf 6198790635077291409424) (lf 1062957271447273522) (lf 6198790635077291409424) (lf 6198790635077291409424))) (node (node (lf 33538124898317) (lf 1157562552315494408) (lf 33538124898317) (lf 33538124898317)) (node (lf 14027448521) (lf 1125974681820889096) (lf 14027448521) (lf 14027448521)) (node (lf 9372081034555501134010) (lf 135255768793108) (lf 9372081034555501134010) (lf 9372081034555501134010)) (lf 6641602569237720039448))) (node (node (node (lf 110512261243017) (lf 7527046293573482151976) (lf 110512261243017) (lf 110512261243017)) (node (lf 8120639513) (lf 17247387670) (lf 8120639513) (lf 8120639513)) (node (lf 6241869909) (lf 1098969577939697676) (lf 6241869909) (lf 6241869909)) (node (lf 3473689) (lf 1125993373518610468) (lf 3473689) (lf 3473689))) (node (node (lf 6493974569610265067656) (lf 7896026217641687826484) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 1515697) (lf 1157554858015686698) (lf 1515697) (lf 1515697)) (node (lf 16443547845) (lf 7231889366900686536718) (lf 16443547845) (lf 16443547845)) (node (lf 3490135) (lf 134153707503732) (lf 3490135) (lf 3490135))) (node (node (lf 270367) (lf 9298140911126400680014) (lf 270367) (lf 270367)) (node (lf 59928551661581) (lf 137455463571578) (lf 59928551661581) (lf 59928551661581)) (node (lf 16846332147) (lf 107763280150548) (lf 16846332147) (lf 16846332147)) (node (lf 7600770206279531741200) (lf 134148203888690) (lf 7600770206279531741200) (lf 7600770206279531741200))) (node (node (lf 1062952877965025420) (lf 108862456823820) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 51132995625029) (lf 909801896485994504) (lf 51132995625029) (lf 51132995625029)) (node (lf 139105067049149) (lf 93469628776470) (lf 139105067049149) (lf 139105067049149)) (lf 8043681219631762702360))) (node (node (node (lf 42333143965709) (lf 9371864816135868874792) (lf 42333143965709) (lf 42333143965709)) (node (lf 16845873339) (lf 141298653020196) (lf 16845873339) (lf 16845873339)) (node (lf 9298154428528259072156) (lf 909804096046317580) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 3227941) (lf 111063962566692) (lf 3227941) (lf 3227941))) (node (node (lf 30238650343447) (lf 9150666023434607001652) (lf 30238650343447) (lf 30238650343447)) (node (lf 125908377215173) (lf 137449758998578) (lf 125908377215173) (lf 125908377215173)) (node (lf 15906726059) (lf 882783597793673230) (lf 15906726059) (lf 15906726059)) (node (lf 3285391) (lf 1126034058402283636) (lf 3285391) (lf 3285391))) (node (node (lf 12215189671) (lf 9150666044325327929434) (lf 12215189671) (lf 12215189671)) (node (lf 130306960629901) (lf 8707502788712033533960) (lf 130306960629901) (lf 130306960629901)) (node (lf 9298276040563618513076) (lf 1125993373518610452) (lf 9298276040563618513076) (lf 9298276040563618513076)) (node (lf 8043564121643404345360) (lf 1062957271447388228) (lf 8043564121643404345360) (lf 8043564121643404345360))) (node (node (lf 7583703087) (lf 88520215904270) (lf 7583703087) (lf 7583703087)) (node (lf 134154915848388) (lf 1107996568134959112) (lf 134154915848388) (lf 134154915848388)) (node (lf 9445881521099733975230) (lf 1125993373518610454) (lf 9445881521099733975230) (lf 9445881521099733975230)) (lf 6346391615862070296604))) (node (node (node (lf 25840603766799) (lf 7822230229749414133804) (lf 25840603766799) (lf 25840603766799)) (node (lf 16980091061) (lf 141304022384676) (lf 16980091061) (lf 16980091061)) (node (lf 14967038159) (lf 1125977980355641358) (lf 14967038159) (lf 14967038159)) (node (lf 3359035) (lf 135255768793124) (lf 3359035) (lf 3359035))) (node (node (lf 84628054252200188107210760) (lf 9298077849736501100602) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 110514274869385) (lf 111063963017290) (lf 110514274869385) (lf 110514274869385)) (node (lf 139104396091621) (lf 1062927584633438222) (lf 139104396091621) (lf 139104396091621)) (node (lf 3244411) (lf 1062958375119978538) (lf 3244411) (lf 3244411))) (node (node (lf 1342097980676988938) (lf 725157614459142152) (lf 1342097980676988938) (lf 1342097980676988938)) (node (lf 14966972615) (lf 765686706262425608) (lf 14966972615) (lf 14966972615)) (node (lf 1144050111280234678) (lf 111063962566676) (lf 1144050111280234678) (lf 1144050111280234678)) (node (lf 7895909108658213191704) (lf 16510402642) (lf 7895909108658213191704) (lf 7895909108658213191704))) (node (node (lf 168228903354419) (lf 11141390356) (lf 168228903354419) (lf 168228903354419)) (node (lf 8120901719) (lf 8707502790911056789516) (lf 8120901719) (lf 8120901719)) (node (lf 3318163) (lf 129755660517398) (lf 3318163) (lf 3318163)) (lf 7600977378459460927516))))) (node (node (node (node (node (lf 90117) (lf 9298140883638609985564) (lf 90117) (lf 90117)) (node (lf 33538661834789) (lf 17247387668) (lf 33538661834789) (lf 33538661834789)) (node (lf 8120901705) (lf 882782497342128140) (lf 8120901705) (lf 8120901705)) (node (lf 3482023) (lf 1098989367538040854) (lf 3482023) (lf 3482023))) (node (node (lf 43433863536647) (lf 9297969755648862617644) (lf 43433863536647) (lf 43433863536647)) (node (lf 4228341815) (lf 17248600230) (lf 4228341815) (lf 4228341815)) (node (lf 17114587295) (lf 882783596853772302) (lf 17114587295) (lf 17114587295)) (node (lf 3473729) (lf 93469628842026) (lf 3473729) (lf 3473729))) (node (node (lf 972878685320454280) (lf 8855419042361449857082) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 7969930299079227113608) (lf 134153707462772) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 139104127590573) (lf 1108019658282139662) (lf 139104127590573) (lf 139104127590573)) (node (lf 3391869) (lf 8707773023381373927466) (lf 3391869) (lf 3391869))) (node (node (lf 129205167055019) (lf 765700456466169864) (lf 129205167055019) (lf 129205167055019)) (node (lf 5436465229) (lf 135249057202184) (lf 5436465229) (lf 5436465229)) (node (lf 1153058410180837560) (lf 137452242026516) (lf 1153058410180837560) (lf 1153058410180837560)) (node (lf 6641539518842936737816) (lf 135256306401396) (lf 6641539518842936737816) (lf 6641539518842936737816)))) (node (node (node (lf 1122313) (lf 7896017198347805163550) (lf 1122313) (lf 1122313)) (node (lf 135802505322663) (lf 16510099476) (lf 135802505322663) (lf 135802505322663)) (node (lf 67626341195859) (lf 882782497342259212) (lf 67626341195859) (lf 67626341195859)) (node (lf 3457297) (lf 134151559610404) (lf 3457297) (lf 3457297))) (node (node (lf 9346855575561) (lf 9371864818334892130348) (lf 9346855575561) (lf 9346855575561)) (node (lf 1056817) (lf 882798996258062378) (lf 1056817) (lf 1056817)) (node (lf 2105561) (lf 765703205647892494) (lf 2105561) (lf 2105561)) (node (lf 3457357) (lf 137450094542898) (lf 3457357) (lf 3457357))) (node (node (lf 990895282853224588) (lf 9372062992111659581512) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 128657491853515) (lf 141303082745938) (lf 128657491853515) (lf 128657491853515)) (node (lf 131957100495022) (lf 3355738132) (lf 131957100495022) (lf 131957100495022)) (node (lf 7895891089861657165840) (lf 13288226866) (lf 7895891089861657165840) (lf 7895891089861657165840))) (node (node (lf 97318390292621) (lf 88520081457164) (lf 97318390292621) (lf 97318390292621)) (node (lf 16174948553) (lf 91268592582664) (lf 16174948553) (lf 16174948553)) (node (lf 68727732084845) (lf 11140366358) (lf 68727732084845) (lf 68727732084845)) (lf 9371720692151699734552))) (node (node (node (lf 900812294652559497) (lf 9150395800859894513704) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 12416524441) (lf 8657715222) (lf 12416524441) (lf 12416524441)) (node (lf 8389369941) (lf 909804095509250060) (lf 8389369941) (lf 8389369941)) (node (lf 3440925) (lf 129749620244516) (lf 3440925) (lf 3440925))) (node (node (lf 29139004497941) (lf 9371864822732938641460) (lf 29139004497941) (lf 29139004497941)) (node (lf 2105505) (lf 107762944606258) (lf 2105505) (lf 2105505)) (node (lf 991305) (lf 1107978976351305742) (lf 991305) (lf 991305)) (node (lf 3375457) (lf 1098989370893828170) (lf 3375457) (lf 3375457))) (node (node (lf 1319069) (lf 9150566961834990714964) (lf 1319069) (lf 1319069)) (node (lf 130306155323595) (lf 630578717038575624) (lf 130306155323595) (lf 130306155323595)) (node (lf 68727597867061) (lf 134151559610388) (lf 68727597867061) (lf 68727597867061)) (node (lf 6641602564839673528336) (lf 135256305729586) (lf 6641602564839673528336) (lf 6641602564839673528336))) (node (node (lf 11879702699) (lf 141296640081932) (lf 11879702699) (lf 11879702699)) (node (lf 64327135158293) (lf 1125974681821003784) (lf 64327135158293) (lf 64327135158293)) (node (lf 9445872513899808129212) (lf 11140743190) (lf 9445872513899808129212) (lf 9445872513899808129212)) (lf 8043708241229526974488))) (node (node (node (lf 95118293082253) (lf 9372026945722454507560) (lf 95118293082253) (lf 95118293082253)) (node (lf 1548349) (lf 111061479538724) (lf 1548349) (lf 1548349)) (node (lf 6376087583) (lf 78066802130958) (lf 6376087583) (lf 6376087583)) (node (lf 3244331) (lf 137452242026532) (lf 3244331) (lf 3244331))) (node (node (lf 30238650327047) (lf 9297996782744185028662) (lf 30238650327047) (lf 30238650327047)) (node (lf 125358554284229) (lf 1157536168062566468) (lf 125358554284229) (lf 125358554284229)) (node (lf 16846250155) (lf 909835985910054926) (lf 16846250155) (lf 16846250155)) (node (lf 3277173) (lf 93463991697450) (lf 3277173) (lf 3277173))) (node (node (lf 97318121824393) (lf 9372081016405773746266) (lf 97318121824393) (lf 97318121824393)) (node (lf 1695823) (lf 765686706262409224) (lf 1695823) (lf 1695823)) (node (lf 136905775538359) (lf 129749620244500) (lf 136905775538359) (lf 136905775538359)) (node (lf 7896125277042280857616) (lf 9224434994127162933316) (lf 7896125277042280857616) (lf 7896125277042280857616))) (node (node (lf 11879702701) (lf 1157536164438687758) (lf 11879702701) (lf 11879702701)) (node (lf 52232641470487) (lf 1125974681821265928) (lf 52232641470487) (lf 52232641470487)) (node (lf 1056881) (lf 129749620244502) (lf 1056881) (lf 1056881)) (lf 8043492070646436053020)))) (node (node (node (node (lf 1409359877) (lf 6715371534432717832222) (lf 1409359877) (lf 1409359877)) (node (lf 64324987297813) (lf 111061479538708) (lf 64324987297813) (lf 64324987297813)) (node (lf 14564384969) (lf 1062926485121302540) (lf 14564384969) (lf 14564384969)) (node (lf 3178761) (lf 134148203888662) (lf 3178761) (lf 3178761))) (node (node (lf 81605370723237347941498886) (lf 8043618180232095678508) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 4228309039) (lf 17248338002) (lf 4228309039) (lf 4228309039)) (node (lf 761945) (lf 135249459855374) (lf 761945) (lf 761945)) (node (lf 3178821) (lf 93469629104170) (lf 3178821) (lf 3178821))) (node (node (lf 1794205) (lf 9298239979323086733370) (lf 1794205) (lf 1794205)) (node (lf 50033081294923) (lf 137452242346106) (lf 50033081294923) (lf 50033081294923)) (node (lf 8855504637150434525356) (lf 93461307113492) (lf 8855504637150434525356) (lf 8855504637150434525356)) (node (lf 3359103) (lf 1098971775352061994) (lf 3359103) (lf 3359103))) (node (node (lf 128655344107691) (lf 141300532838408) (lf 128655344107691) (lf 128655344107691)) (node (lf 5436448841) (lf 882780298319003656) (lf 5436448841) (lf 5436448841)) (node (lf 68727731871803) (lf 135253486813204) (lf 68727731871803) (lf 68727731871803)) (node (lf 6346436649659320827928) (lf 135253486878794) (lf 6346436649659320827928) (lf 6346436649659320827928)))) (node (node (node (lf 40133852274697) (lf 8043708244528061857822) (lf 40133852274697) (lf 40133852274697)) (node (lf 3825655861) (lf 10804822038) (lf 3825655861) (lf 3825655861)) (node (lf 12765696389844770185290) (lf 1098955282677268492) (lf 12765696389844770185290) (lf 12765696389844770185290)) (node (lf 3293461) (lf 882798990016725028) (lf 3293461) (lf 3293461))) (node (node (lf 44531361882121) (lf 9371909854331165917228) (lf 44531361882121) (lf 44531361882121)) (node (lf 1564849) (lf 108863060713514) (lf 1564849) (lf 1564849)) (node (lf 9445732885817342951584) (lf 909818393724010510) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 3277139) (lf 1062957275339915332) (lf 3277139) (lf 3277139))) (node (node (lf 10551816850933027094542) (lf 9298140910026889052236) (lf 10551816850933027094542) (lf 10551816850933027094542)) (node (lf 59928820162635) (lf 17248993362) (lf 59928820162635) (lf 59928820162635)) (node (lf 7584194641) (lf 5503221780) (lf 7584194641) (lf 7584194641)) (node (lf 6420169578360718196752) (lf 137452242026546) (lf 6420169578360718196752) (lf 6420169578360718196752))) (node (node (lf 130304007577741) (lf 91270270779404) (lf 130304007577741) (lf 130304007577741)) (node (lf 1522266157846528083) (lf 1125991175435534344) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 114852675792889672658288700) (lf 13287850006) (lf 114852675792889672658288700) (lf 114852675792889672658288700)) (lf 7822230218754297856024))) (node (node (node (lf 2885804043) (lf 8043618178033072422952) (lf 2885804043) (lf 2885804043)) (node (lf 33539064487979) (lf 134151224066070) (lf 33539064487979) (lf 33539064487979)) (node (lf 14832853205) (lf 9224254819355742208012) (lf 14832853205) (lf 14832853205)) (node (lf 3359007) (lf 108864805044260) (lf 3359007) (lf 3359007))) (node (node (lf 29139004465157) (lf 9150539922645040398388) (lf 29139004465157) (lf 29139004465157)) (node (lf 1459212463857270853) (lf 111061479538738) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 8121098281) (lf 78070828908558) (lf 8121098281) (lf 8121098281)) (node (lf 3490145) (lf 134151559610450) (lf 3490145) (lf 3490145))) (node (node (lf 29140078338053) (lf 9372062998708729348180) (lf 29140078338053) (lf 29140078338053)) (node (lf 112713566560397) (lf 630578720125583368) (lf 112713566560397) (lf 112713566560397)) (node (lf 1675405039931916340) (lf 882798990016725012) (lf 1675405039931916340) (lf 1675405039931916340)) (node (lf 7600833256674315042832) (lf 1098987173883838532) (lf 7600833256674315042832) (lf 7600833256674315042832))) (node (node (lf 11745452199) (lf 1125988426924900364) (lf 11745452199) (lf 11745452199)) (node (lf 102762089264516544363790356) (lf 1107993269600026632) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 1720445434923532350) (lf 137450094542870) (lf 1720445434923532350) (lf 1720445434923532350)) (lf 8855419023669752184856))) (node (node (node (lf 112160656195725) (lf 6641611587432091074604) (lf 112160656195725) (lf 112160656195725)) (node (lf 8389107765) (lf 17247649828) (lf 8389107765) (lf 8389107765)) (node (lf 8523604047) (lf 78068681179150) (lf 8523604047) (lf 8523604047)) (node (lf 3359023) (lf 135253486813220) (lf 3359023) (lf 3359023))) (node (node (lf 10256777031044749778950) (lf 9372026953419035902006) (lf 10256777031044749778950) (lf 10256777031044749778950)) (node (lf 13826064583) (lf 1157554859760517188) (lf 13826064583) (lf 13826064583)) (node (lf 68727060930605) (lf 135253218934798) (lf 68727060930605) (lf 68727060930605)) (node (lf 3375481) (lf 7453367404769078444074) (lf 3375481) (lf 3375481))) (node (node (lf 101166412513416) (lf 9372081032898448162936) (lf 101166412513416) (lf 101166412513416)) (node (lf 114912858300559) (lf 909801896485748744) (lf 114912858300559) (lf 114912858300559)) (node (lf 140204310421687) (lf 108864805044244) (lf 140204310421687) (lf 140204310421687)) (node (lf 9372026932528314974224) (lf 111063962632266) (lf 9372026932528314974224) (lf 9372026932528314974224))) (node (node (lf 11879686313) (lf 1157559254183215118) (lf 11879686313) (lf 11879686313)) (node (lf 122060287959238) (lf 639588114377064460) (lf 122060287959238) (lf 122060287959238)) (node (lf 2105585) (lf 108864805044246) (lf 2105585) (lf 2105585)) (lf 9371720694350722990108)))) (node (node (node (node (lf 2483134469) (lf 6862963501421172195358) (lf 2483134469) (lf 2483134469)) (node (lf 16376070325) (lf 17247649812) (lf 16376070325) (lf 16376070325)) (node (lf 16711885013) (lf 882782497342144524) (lf 16711885013) (lf 16711885013)) (node (lf 3244301) (lf 135255768793110) (lf 3244301) (lf 3244301))) (node (node (lf 113811198713999) (lf 7896107278036934131756) (lf 113811198713999) (lf 113811198713999)) (node (lf 8523341855) (lf 134151559979124) (lf 8523341855) (lf 8523341855)) (node (lf 1827025) (lf 882783596853886990) (lf 1827025) (lf 1827025)) (node (lf 3342661) (lf 1125993376472055850) (lf 3342661) (lf 3342661))) (node (node (lf 1794235) (lf 9372080998813587701818) (lf 1794235) (lf 1794235)) (node (lf 1486237360156401674) (lf 141300800831562) (lf 1486237360156401674) (lf 1486237360156401674)) (node (lf 17114734827) (lf 111055640641556) (lf 17114734827) (lf 17114734827)) (node (lf 3539327) (lf 108864805044274) (lf 3539327) (lf 3539327))) (node (node (lf 33538124898341) (lf 1157554855733985288) (lf 33538124898341) (lf 33538124898341)) (node (lf 5436416017) (lf 1062924286098178056) (lf 5436416017) (lf 5436416017)) (node (lf 1702429936633724986) (lf 16509452308) (lf 1702429936633724986) (lf 1702429936633724986)) (node (lf 7895963151853741735960) (lf 1126029657402867794) (lf 7895963151853741735960) (lf 7895963151853741735960)))) (node (node (node (lf 92919001391241) (lf 9372026940224896368670) (lf 92919001391241) (lf 92919001391241)) (node (lf 8120639541) (lf 11141128214) (lf 8120639541) (lf 8120639541)) (node (lf 16846119115) (lf 909818393589792780) (lf 16846119115) (lf 16846119115)) (node (lf 3375385) (lf 1062942977795899428) (lf 3375385) (lf 3375385))) (node (node (lf 79724190736521) (lf 9372080991117006307372) (lf 79724190736521) (lf 79724190736521)) (node (lf 1548465) (lf 93469293559850) (lf 1548465) (lf 1548465)) (node (lf 16242262244) (lf 135251071451150) (lf 16242262244) (lf 16242262244)) (node (lf 3424597) (lf 111063963320394) (lf 3424597) (lf 3424597))) (node (node (lf 12819095695) (lf 9298276018015710412876) (lf 12819095695) (lf 12819095695)) (node (lf 59929625469003) (lf 141303754883180) (lf 59929625469003) (lf 59929625469003)) (node (lf 16175177905) (lf 137447141048340) (lf 16175177905) (lf 16175177905)) (node (lf 8043483056850111528976) (lf 135253486813234) (lf 8043483056850111528976) (lf 8043483056850111528976))) (node (node (lf 1062946280693907596) (lf 141296639819788) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 1744981) (lf 765686708946944008) (lf 1744981) (lf 1744981)) (node (lf 139105067245757) (lf 134148203511830) (lf 139105067245757) (lf 139105067245757)) (lf 7896026202248525037592))) (node (node (node (lf 15944059559947) (lf 9371783751342576058408) (lf 15944059559947) (lf 15944059559947)) (node (lf 11585104751533025091626) (lf 137449758998550) (lf 11585104751533025091626) (lf 11585104751533025091626)) (node (lf 16980353237) (lf 1098987170125742092) (lf 16980353237) (lf 16980353237)) (node (lf 3522847) (lf 1098986069003108388) (lf 3522847) (lf 3522847))) (node (node (lf 10182981059645284720644) (lf 9150566944242804670516) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 1459212463857246212) (lf 129753177489458) (lf 1459212463857246212) (lf 1459212463857246212)) (node (lf 1941739) (lf 1125977980355887118) (lf 1941739) (lf 1941739)) (node (lf 3178861) (lf 135255769268332) (lf 3178861) (lf 3178861))) (node (node (lf 1315079681447600132) (lf 9298276023513268551766) (lf 1315079681447600132) (lf 1315079681447600132)) (node (lf 130306155323533) (lf 639585917232857096) (lf 130306155323533) (lf 130306155323533)) (node (lf 139104933028053) (lf 1062942977795899412) (lf 139104933028053) (lf 139104933028053)) (node (lf 9150359758868735950864) (lf 9002920942854914785348) (lf 9150359758868735950864) (lf 9150359758868735950864))) (node (node (lf 7010555477762724118670) (lf 88520215789582) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 1098999269854716100) (lf 1062958372838277128) (lf 1098999269854716100) (lf 1098999269854716100)) (node (lf 17114816759) (lf 909820588183601174) (lf 17114816759) (lf 17114816759)) (lf 9298275989428408090648))) (node (node (node (lf 1171471) (lf 7379508371979579588652) (lf 1171471) (lf 1171471)) (node (lf 12685107373) (lf 141303619682340) (lf 12685107373) (lf 12685107373)) (node (lf 14967070927) (lf 1062927584632930318) (lf 14967070927) (lf 14967070927)) (node (lf 3309875) (lf 16509452324) (lf 3309875) (lf 3309875))) (node (node (lf 13745439023113) (lf 9298059835337991585850) (lf 13745439023113) (lf 13745439023113)) (node (lf 4899512329) (lf 1126007669787672644) (lf 4899512329) (lf 4899512329)) (node (lf 1639371844329504812) (lf 9002920913168100835342) (lf 1639371844329504812) (lf 1639371844329504812)) (node (lf 3506553) (lf 9224254835848416624682) (lf 3506553) (lf 3506553))) (node (node (lf 32438747504683) (lf 141304022384673) (lf 32438747504683) (lf 32438747504683)) (node (lf 13893198023) (lf 135249057185800) (lf 13893198023) (lf 13893198023)) (node (lf 1144050661371822262) (lf 1098986069003108372) (lf 1144050661371822262) (lf 1144050661371822262)) (node (lf 6715317487938654404632) (lf 1126010970805583946) (lf 6715317487938654404632) (lf 6715317487938654404632))) (node (node (lf 16174686353) (lf 17247158292) (lf 16174686353) (lf 16174686353)) (node (lf 1777753) (lf 7231763265011608305676) (lf 1777753) (lf 1777753)) (node (lf 3252619) (lf 1126007667169984534) (lf 3252619) (lf 3252619)) (lf 9297969746852769595420)))) (node (node (node (node (lf 4630814725) (lf 7895990176750040891422) (lf 4630814725) (lf 4630814725)) (node (lf 31339772796951) (lf 134148203487252) (lf 31339772796951) (lf 31339772796951)) (node (lf 16711884953) (lf 1098955282677153804) (lf 16711884953) (lf 16711884953)) (node (lf 3326223) (lf 13288914980) (lf 3326223) (lf 3326223))) (node (node (lf 113261375783055) (lf 7600977387255553949740) (lf 113261375783055) (lf 113261375783055)) (node (lf 12819226783) (lf 137450094862458) (lf 12819226783) (lf 12819226783)) (node (lf 1810641) (lf 1062927584633061390) (lf 1810641) (lf 1810641)) (node (lf 3260747) (lf 11140743218) (lf 3260747) (lf 3260747))) (node (node (lf 10478164998020239958036) (lf 9298140907827865796680) (lf 10478164998020239958036) (lf 10478164998020239958036)) (node (lf 129207314784459) (lf 135253487525962) (lf 129207314784459) (lf 129207314784459)) (node (lf 15772278959) (lf 16508960788) (lf 15772278959) (lf 15772278959)) (node (lf 6346364587667236257808) (lf 1098986069003108402) (lf 6346364587667236257808) (lf 6346364587667236257808))) (node (node (lf 59926403964941) (lf 725157614727577612) (lf 59926403964941) (lf 59926403964941)) (node (lf 16174948559) (lf 765703205245239304) (lf 16174948559) (lf 16174948559)) (node (lf 9372081034554964132026) (lf 1126029657402867732) (lf 9372081034554964132026) (lf 9372081034554964132026)) (lf 6862963498122637312024))) (node (node (node (lf 92369178460297) (lf 9150359772062875484200) (lf 92369178460297) (lf 92369178460297)) (node (lf 12416639145) (lf 107762944606230) (lf 12416639145) (lf 12416639145)) (node (lf 6241869901) (lf 891806194103304204) (lf 6241869901) (lf 6241869901)) (node (lf 3490073) (lf 107756703334436) (lf 3490073) (lf 3490073))) (node (node (lf 7674638256168252850316) (lf 7822257255745224917044) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 1515681) (lf 1098971778372239402) (lf 1515681) (lf 1515681)) (node (lf 134156258156740) (lf 891806194237521934) (lf 134156258156740) (lf 134156258156740)) (node (lf 3391835) (lf 16510402726) (lf 3391835) (lf 3391835))) (node (node (lf 270365) (lf 9371927887421373104206) (lf 270365) (lf 270365)) (node (lf 100344237589254090412032012) (lf 141304023400570) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16846348531) (lf 13288914964) (lf 16846348531) (lf 16846348531)) (node (lf 7895918111459421437968) (lf 16509452338) (lf 7895918111459421437968) (lf 7895918111459421437968))) (node (node (lf 1433647) (lf 108861047447564) (lf 1433647) (lf 1433647)) (node (lf 64327672045651) (lf 74772294025224) (lf 64327672045651) (lf 64327672045651)) (node (lf 139104664527037) (lf 11140481046) (lf 139104664527037) (lf 139104664527037)) (lf 9298059816646293913624))) (node (node (node (lf 42334217707533) (lf 9298140890235679752232) (lf 42334217707533) (lf 42334217707533)) (node (lf 12819325099) (lf 10804936740) (lf 12819325099) (lf 12819325099)) (node (lf 1826911) (lf 1098955282677645324) (lf 1826911) (lf 1826911)) (node (lf 3260709) (lf 13288226852) (lf 3260709) (lf 3260709))) (node (node (lf 47830836387863) (lf 9298239976024551850036) (lf 47830836387863) (lf 47830836387863)) (node (lf 125908377247941) (lf 141304022384690) (lf 125908377247941) (lf 125908377247941)) (node (lf 2056427) (lf 8707745986390446866446) (lf 2056427) (lf 2056427)) (node (lf 3457393) (lf 137455463612538) (lf 3457393) (lf 3457393))) (node (node (lf 12215238823) (lf 9298239996915272777818) (lf 12215238823) (lf 12215238823)) (node (lf 8707854109071898132676) (lf 1107963582785634312) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 9298276040563618382004) (lf 107756703334420) (lf 9298276040563618382004) (lf 9298276040563618382004)) (node (lf 7822230214356251344912) (lf 1098986069003223108) (lf 7822230214356251344912) (lf 7822230214356251344912))) (node (node (lf 3288703017) (lf 882794047180668942) (lf 3288703017) (lf 3288703017)) (node (lf 134155184283844) (lf 9224281838754483224584) (lf 134155184283844) (lf 134155184283844)) (node (lf 2105473) (lf 107756703334422) (lf 2105473) (lf 2105473)) (lf 6715326497336932417564))) (node (node (node (lf 43432789811215) (lf 7896017206044386557996) (lf 43432789811215) (lf 43432789811215)) (node (lf 12684992669) (lf 93469629751338) (lf 12684992669) (lf 12684992669)) (node (lf 17114587351) (lf 78067741671438) (lf 17114587351) (lf 17114587351)) (node (lf 3506491) (lf 1126029657402867748) (lf 3506491) (lf 3506491))) (node (node (lf 84628054252200188107194376) (lf 9371864826031473524794) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 114912455614601) (lf 141300801781834) (lf 114912455614601) (lf 114912455614601)) (node (lf 132507057823949) (lf 1098956382189273102) (lf 132507057823949) (lf 132507057823949)) (node (lf 3277179) (lf 1098987172139008042) (lf 3277179) (lf 3277179))) (node (node (lf 1342104577746755594) (lf 88519813005320) (lf 1342104577746755594) (lf 1342104577746755594)) (node (lf 122609439662223) (lf 74770146312200) (lf 122609439662223) (lf 122609439662223)) (node (lf 2039929) (lf 13288226836) (lf 2039929) (lf 2039929)) (node (lf 8043483061248158040088) (lf 137452242026578) (lf 8043483061248158040088) (lf 8043483061248158040088))) (node (node (lf 168229171789875) (lf 17248337940) (lf 168229171789875) (lf 168229171789875)) (node (lf 5973401625) (lf 9002650696090946486284) (lf 5973401625) (lf 5973401625)) (node (lf 3326211) (lf 134153707094038) (lf 3326211) (lf 3326211)) (lf 9371864809538799108124))))) (node (node (node (node (node (lf 90119) (lf 9298239962830412316700) (lf 90119) (lf 90119)) (node (lf 29140480991253) (lf 107762944606228) (lf 29140480991253) (lf 29140480991253)) (node (lf 5973286937) (lf 108861046554636) (lf 5973286937) (lf 5973286937)) (node (lf 3514795) (lf 135253486813206) (lf 3514795) (lf 3514795))) (node (node (lf 43433863667727) (lf 9371756731943835041836) (lf 43433863667727) (lf 43433863667727)) (node (lf 4228341807) (lf 111061815795786) (lf 4228341807) (lf 4228341807)) (node (lf 778333) (lf 108861180788750) (lf 778333) (lf 778333)) (node (lf 3506497) (lf 882798996593606698) (lf 3506497) (lf 3506497))) (node (node (lf 972878685320454280) (lf 9150566947541339553850) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 972891882211819656) (lf 141303620354164) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 139104127393965) (lf 1126035156303298574) (lf 139104127393965) (lf 139104127393965)) (node (lf 3416479) (lf 9002920928561263624234) (lf 3416479) (lf 3416479))) (node (node (lf 102266259734699) (lf 88519813251080) (lf 102266259734699) (lf 102266259734699)) (node (lf 5436465225) (lf 91268592205832) (lf 5436465225) (lf 5436465225)) (node (lf 2056315) (lf 111056177938452) (lf 2056315) (lf 2056315)) (node (lf 6715326495137909162008) (lf 1126034060549767284) (lf 6715326495137909162008) (lf 6715326495137909162008)))) (node (node (node (lf 13745036271623) (lf 9297978755151535980574) (lf 13745036271623) (lf 13745036271623)) (node (lf 104465954168998) (lf 17248993300) (lf 104465954168998) (lf 104465954168998)) (node (lf 67626341195851) (lf 108861046685708) (lf 67626341195851) (lf 67626341195851)) (node (lf 3490065) (lf 16510140452) (lf 3490065) (lf 3490065))) (node (node (lf 26939175854093) (lf 8043708252224643252268) (lf 26939175854093) (lf 26939175854093)) (node (lf 96718788214909369626001440) (lf 1157532867782803498) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 1777825) (lf 91268994973710) (lf 1777825) (lf 1777825)) (node (lf 3162451) (lf 108864805847108) (lf 3162451) (lf 3162451))) (node (node (lf 1302559) (lf 9372081006510169096264) (lf 1302559) (lf 1302559)) (node (lf 128657491869899) (lf 134151224066130) (lf 128657491869899) (lf 128657491869899)) (node (lf 139654084542638) (lf 107756703219732) (lf 139654084542638) (lf 139654084542638)) (node (lf 8043465042451602014224) (lf 129755660517426) (lf 8043465042451602014224) (lf 8043465042451602014224))) (node (node (lf 103915460059277) (lf 141296639590412) (lf 103915460059277) (lf 103915460059277)) (node (lf 14027399313) (lf 1062940780652232712) (lf 14027399313) (lf 14027399313)) (node (lf 68727329366109) (lf 93461307228182) (lf 68727329366109) (lf 68727329366109)) (lf 7895990173451506008088))) (node (node (node (lf 1006739467) (lf 7379517376979811090472) (lf 1006739467) (lf 1006739467)) (node (lf 16711622825) (lf 17247649814) (lf 16711622825) (lf 16711622825)) (node (lf 6241820701) (lf 76971317280780) (lf 6241820701) (lf 6241820701)) (node (lf 3473693) (lf 134148203626532) (lf 3473693) (lf 3473693))) (node (node (lf 46731190542357) (lf 7822347327737772490804) (lf 46731190542357) (lf 46731190542357)) (node (lf 9445588753034933305504) (lf 141300398063666) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 991273) (lf 882783596854001678) (lf 991273) (lf 991273)) (node (lf 3408225) (lf 135253487566922) (lf 3408225) (lf 3408225))) (node (node (lf 1319065) (lf 9298239993616737894484) (lf 1319065) (lf 1319065)) (node (lf 114912724082829) (lf 747674513084350472) (lf 114912724082829) (lf 114912724082829)) (node (lf 66528305913909) (lf 16510140436) (lf 66528305913909) (lf 66528305913909)) (node (lf 6862963493724590800912) (lf 909835989533933636) (lf 6862963493724590800912) (lf 6862963493724590800912))) (node (node (lf 11879702695) (lf 1157554856002420748) (lf 11879702695) (lf 11879702695)) (node (lf 64327403610133) (lf 891820487486242824) (lf 64327403610133) (lf 64327403610133)) (node (lf 9445872510601273245884) (lf 129753513033750) (lf 9445872510601273245884) (lf 9445872510601273245884)) (lf 8043744270026546003992))) (node (node (node (lf 112710479126669) (lf 9298275998224501112872) (lf 112710479126669) (lf 112710479126669)) (node (lf 4094124085) (lf 141300800765988) (lf 4094124085) (lf 4094124085)) (node (lf 6376054863) (lf 78067741655054) (lf 6376054863) (lf 6376054863)) (node (lf 3260715) (lf 111056177938468) (lf 3260715) (lf 3260715))) (node (node (lf 47830836371463) (lf 8043744286519220420662) (lf 47830836371463) (lf 47830836371463)) (node (lf 125358554316997) (lf 107762944720964) (lf 125358554316997) (lf 125358554316997)) (node (lf 15772246187) (lf 108861181280270) (lf 15772246187) (lf 15772246187)) (node (lf 3309941) (lf 1098971775351799850) (lf 3309941) (lf 3309941))) (node (node (lf 101716168335497) (lf 9298276037806919712880) (lf 101716168335497) (lf 101716168335497)) (node (lf 44535523139599) (lf 74770146295816) (lf 44535523139599) (lf 44535523139599)) (node (lf 140204444672215) (lf 134148203626516) (lf 140204444672215) (lf 140204444672215)) (node (lf 9371864802941729341456) (lf 1108019661906018372) (lf 9371864802941729341456) (lf 9371864802941729341456))) (node (node (lf 11879702697) (lf 88520216166414) (lf 11879702697) (lf 11879702697)) (node (lf 1540282755513507862) (lf 9224434961141814099976) (lf 1540282755513507862) (lf 1540282755513507862)) (node (lf 2105599) (lf 134148203626518) (lf 2105599) (lf 2105599)) (lf 6641602571436743295004)))) (node (node (node (node (lf 2483101701) (lf 7379454321087469649950) (lf 2483101701) (lf 2483101701)) (node (lf 12617973941) (lf 141300800765972) (lf 12617973941) (lf 12617973941)) (node (lf 16711885015) (lf 1098955282677137420) (lf 16711885015) (lf 16711885015)) (node (lf 3211529) (lf 16509452310) (lf 3211529) (lf 3211529))) (node (node (lf 81605370723245044522893318) (lf 8855274919476792344620) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 4228309023) (lf 129753513033761) (lf 4228309023) (lf 4228309023)) (node (lf 106390194915959185433296928) (lf 91268994859022) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3227973) (lf 1062942981688754218) (lf 3227973) (lf 3227973))) (node (node (lf 14698373277) (lf 9372026955618059157562) (lf 14698373277) (lf 14698373277)) (node (lf 50032947060747) (lf 137452242083962) (lf 50032947060747) (lf 50032947060747)) (node (lf 9298240007368015970476) (lf 3355623444) (lf 9298240007368015970476) (lf 9298240007368015970476)) (node (lf 3383707) (lf 135251339395114) (lf 3383707) (lf 3383707))) (node (node (lf 128655344124075) (lf 909815644542287880) (lf 128655344124075) (lf 128655344124075)) (node (lf 7583965261) (lf 108860778250248) (lf 7583965261) (lf 7583965261)) (node (lf 69827243499579) (lf 1126010965704917012) (lf 69827243499579) (lf 69827243499579)) (node (lf 6641584554839210524696) (lf 1126010965704982602) (lf 6641584554839210524696) (lf 6641584554839210524696)))) (node (node (node (lf 79790579942186610048679940) (lf 8043735266125826129950) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 3825655833) (lf 17247272982) (lf 3825655833) (lf 3825655833)) (node (lf 14832853195) (lf 1125976880844144652) (lf 14832853195) (lf 14832853195)) (node (lf 3326229) (lf 108863060000804) (lf 3326229) (lf 3326229))) (node (node (lf 82209907429036952849072140) (lf 8855419034664868462636) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 1564833) (lf 141300533116970) (lf 1564833) (lf 1564833)) (node (lf 1925349) (lf 91268995235854) (lf 1925349) (lf 1925349)) (node (lf 3293523) (lf 1098986072358944836) (lf 3293523) (lf 3293523))) (node (node (lf 10551960966121102950414) (lf 9150666036628746534988) (lf 10551960966121102950414) (lf 10551960966121102950414)) (node (lf 51132458688581) (lf 137449758998610) (lf 51132458688581) (lf 51132458688581)) (node (lf 7584194609) (lf 129749620129812) (lf 7584194609) (lf 7584194609)) (node (lf 7600761199080276983824) (lf 111056177938482) (lf 7600761199080276983824) (lf 7600761199080276983824))) (node (node (lf 130304812884109) (lf 765700456734605324) (lf 130304812884109) (lf 130304812884109)) (node (lf 185823237144659) (lf 765686706799460360) (lf 185823237144659) (lf 185823237144659)) (node (lf 114852675792889672121417788) (lf 111055640756246) (lf 114852675792889672121417788) (lf 114852675792889672121417788)) (lf 7896017195049270280216))) (node (node (node (lf 5033287691) (lf 8855274917277769089064) (lf 5033287691) (lf 5033287691)) (node (lf 34638576115755) (lf 141303619682326) (lf 34638576115755) (lf 34638576115755)) (node (lf 14832853197) (lf 909835985775837196) (lf 14832853197) (lf 14832853197)) (node (lf 3440927) (lf 909834881834975268) (lf 3440927) (lf 3440927))) (node (node (lf 46732801187861) (lf 9298113875234985246772) (lf 46732801187861) (lf 46732801187861)) (node (lf 11953868503918762827780) (lf 141300800766002) (lf 11953868503918762827780) (lf 11953868503918762827780)) (node (lf 7583899689) (lf 1062927584633176078) (lf 7583899689) (lf 7583899689)) (node (lf 3514795) (lf 16510140498) (lf 3514795) (lf 3514795))) (node (node (lf 1315079681447624741) (lf 9372081013107238862932) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 130306960629963) (lf 639585915219591176) (lf 130306960629963) (lf 130306960629963)) (node (lf 1675407238955171892) (lf 108863060000788) (lf 1675407238955171892) (lf 1675407238955171892)) (node (lf 7895981161854204739600) (lf 135253219377220) (lf 7895981161854204739600) (lf 7895981161854204739600))) (node (node (lf 11745452175) (lf 1157562552583929868) (lf 11745452175) (lf 11745452175)) (node (lf 102762974726248130400518164) (lf 9224254817156718952456) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 14093889002893577273406) (lf 93461844148246) (lf 14093889002893577273406) (lf 14093889002893577273406)) (lf 9150666008041444212760))) (node (node (node (lf 112161729937549) (lf 7527055302971760164908) (lf 112161729937549) (lf 112161729937549)) (node (lf 4094009373) (lf 129753177489444) (lf 4094009373) (lf 4094009373)) (node (lf 8523603999) (lf 108861180772366) (lf 8523603999) (lf 8523603999)) (node (lf 3162419) (lf 1126010965704917028) (lf 3162419) (lf 3162419))) (node (node (lf 10256777044238889312262) (lf 9372062982216054931510) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 14362935495) (lf 1098986072023400516) (lf 14362935495) (lf 14362935495)) (node (lf 62129722466349) (lf 1126008768024231950) (lf 62129722466349) (lf 62129722466349)) (node (lf 3408249) (lf 882798990956462122) (lf 3408249) (lf 3408249))) (node (node (lf 828759099802173576) (lf 88520216551438) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 14027448519) (lf 74772293779464) (lf 14027448519) (lf 14027448519)) (node (lf 135805995245751) (lf 909834881834975252) (lf 135805995245751) (lf 135805995245751)) (node (lf 9372080975723843518480) (lf 1062960576022282314) (lf 9372080975723843518480) (lf 9372080975723843518480))) (node (node (lf 11879686289) (lf 1125988427059118094) (lf 11879686289) (lf 11879686289)) (node (lf 135254830153943) (lf 639588115316588556) (lf 135254830153943) (lf 135254830153943)) (node (lf 3162371) (lf 909834881834975254) (lf 3162371) (lf 3162371)) (lf 7527055294175667142684)))) (node (node (node (node (lf 4630618117) (lf 7527046288075924013086) (lf 4630618117) (lf 4630618117)) (node (lf 16376103093) (lf 129749620105236) (lf 16376103093) (lf 16376103093)) (node (lf 14564368537) (lf 108861046571020) (lf 14564368537) (lf 14564368537)) (node (lf 3211535) (lf 93469628776484) (lf 3211535) (lf 3211535))) (node (node (lf 113811198828687) (lf 8043681230626878980140) (lf 113811198828687) (lf 113811198828687)) (node (lf 12819325111) (lf 141303620092020) (lf 12819325111) (lf 12819325111)) (node (lf 2105567) (lf 108861180903438) (lf 2105567) (lf 2105567)) (node (lf 3162443) (lf 107763280150578) (lf 3162443) (lf 3162443))) (node (node (lf 119859250970780) (lf 8855355999663247949896) (lf 119859250970780) (lf 119859250970780)) (node (lf 1486237360290619402) (lf 1062960573539254346) (lf 1486237360290619402) (lf 1486237360290619402)) (node (lf 17114734799) (lf 5503107092) (lf 17114734799) (lf 17114734799)) (node (lf 5756068777307456864272) (lf 909834881834975282) (lf 5756068777307456864272) (lf 5756068777307456864272))) (node (node (lf 24741897609229) (lf 1157559253780561928) (lf 24741897609229) (lf 24741897609229)) (node (lf 7583965201) (lf 1098953083654012936) (lf 7583965201) (lf 7583965201)) (node (lf 140204713140443) (lf 137447141425172) (lf 140204713140443) (lf 140204713140443)) (node (lf 8043537104443686584344) (lf 1126034055449444434) (lf 8043537104443686584344) (lf 8043537104443686584344)))) (node (node (node (lf 110511187435657) (lf 9372080983420424912926) (lf 110511187435657) (lf 110511187435657)) (node (lf 3825541145) (lf 93469293232150) (lf 3825541145) (lf 3825541145)) (node (lf 1126021967399051466) (lf 91268861018124) (lf 1126021967399051466) (lf 1126021967399051466)) (node (lf 3408153) (lf 1098971775351734308) (lf 3408153) (lf 3408153))) (node (node (lf 97316510998665) (lf 7600878309163263246382) (lf 97316510998665) (lf 97316510998665)) (node (lf 1548449) (lf 141298653347882) (lf 1548449) (lf 1548449)) (node (lf 16443613413) (lf 1125991175838187534) (lf 16443613413) (lf 16443613413)) (node (lf 3359063) (lf 13288915026) (lf 3359063) (lf 3359063))) (node (node (lf 999903581619609742) (lf 9372062994310682837068) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 59928551710733) (lf 1157562559026380908) (lf 59928551710733) (lf 59928551710733)) (node (lf 1153054011597390000) (lf 93469628776468) (lf 1153054011597390000) (lf 1153054011597390000)) (node (lf 6346391609265000529936) (lf 1126010965704917042) (lf 6346391609265000529936) (lf 6346391609265000529936))) (node (node (lf 8707709976289488486540) (lf 882794047046451212) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 48933972369477) (lf 882780298319118344) (lf 48933972369477) (lf 48933972369477)) (node (lf 139105067180253) (lf 16509075478) (lf 139105067180253) (lf 139105067180253)) (lf 8043600154838469885976))) (node (node (node (lf 42333143932939) (lf 9371846801737359360040) (lf 42333143932939) (lf 42333143932939)) (node (lf 12685107371) (lf 141304022384662) (lf 12685107371) (lf 12685107371)) (node (lf 14832803997) (lf 135253218918412) (lf 14832803997) (lf 14832803997)) (node (lf 3178789) (lf 135253084110884) (lf 3178789) (lf 3178789))) (node (node (lf 10182981059645553156100) (lf 9298140896832749518900) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 117111747322053) (lf 141303619682354) (lf 117111747322053) (lf 117111747322053)) (node (lf 16846266603) (lf 891820487888896014) (lf 16846266603) (lf 16846266603)) (node (lf 3244397) (lf 1126029660355772524) (lf 3244397) (lf 3244397))) (node (node (lf 100617059377319) (lf 9372062999808240975958) (lf 100617059377319) (lf 100617059377319)) (node (lf 121509793800333) (lf 7231763262812585050120) (lf 121509793800333) (lf 121509793800333)) (node (lf 139104664461525) (lf 1098971775351734292) (lf 139104664461525) (lf 139104664461525)) (node (lf 6715398548333900709904) (lf 1107996572161491012) (lf 6715398548333900709904) (lf 6715398548333900709904))) (node (node (lf 3288719405) (lf 91270270795790) (lf 3288719405) (lf 3288719405)) (node (lf 120960776315076) (lf 1098987169857306632) (lf 120960776315076) (lf 120960776315076)) (node (lf 17114816703) (lf 93463991631894) (lf 17114816703) (lf 17114816703)) (lf 9372062965723380514840))) (node (node (node (lf 17043571204107) (lf 7527082324569524437036) (lf 17043571204107) (lf 17043571204107)) (node (lf 16980091067) (lf 16510099492) (lf 16980091067) (lf 16980091067)) (node (lf 17114587355) (lf 1098956382188765198) (lf 17114587355) (lf 17114587355)) (node (lf 3326259) (lf 137447141425188) (lf 3326259) (lf 3326259))) (node (node (lf 48929945346069) (lf 9371846811632964010042) (lf 48929945346069) (lf 48929945346069)) (node (lf 114912455614661) (lf 1157562556342026308) (lf 114912455614661) (lf 114912455614661)) (node (lf 1639378441399271468) (lf 1107996568537612302) (lf 1639378441399271468) (lf 1639378441399271468)) (node (lf 3187075) (lf 909835987789103146) (lf 3187075) (lf 3187075))) (node (node (lf 32438613270539) (lf 725156514947497992) (lf 32438613270539) (lf 32438613270539)) (node (lf 113813078204559) (lf 1125974681820758024) (lf 113813078204559) (lf 113813078204559)) (node (lf 1117028513516011702) (lf 135253084110868) (lf 1117028513516011702) (lf 1117028513516011702)) (node (lf 7526974227183351070744) (lf 129755660517458) (lf 7526974227183351070744) (lf 7526974227183351070744))) (node (node (lf 32439284441139) (lf 10804822036) (lf 32439284441139) (lf 32439284441139)) (node (lf 5973401685) (lf 891790800940285964) (lf 5973401685) (lf 5973401685)) (node (lf 3260675) (lf 111063962566678) (lf 3260675) (lf 3260675)) (lf 7896026204447548293148)))) (node (node (node (node (lf 1006706695) (lf 8043564129339985739806) (lf 1006706695) (lf 1006706695)) (node (lf 34638307680279) (lf 134151224066068) (lf 34638307680279) (lf 34638307680279)) (node (lf 1794139) (lf 91268860641292) (lf 1794139) (lf 1794139)) (node (lf 3375377) (lf 111061815083044) (lf 3375377) (lf 3375377))) (node (node (lf 927837191354318991) (lf 8855355984270085161004) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 17114325167) (lf 141304022745210) (lf 17114325167) (lf 17114325167)) (node (lf 2105565) (lf 1098956382188896270) (lf 2105565) (lf 2105565)) (node (lf 3293515) (lf 129753513033778) (lf 3293515) (lf 3293515))) (node (node (lf 10478164998020239958028) (lf 9371927884122838220872) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 129207314800843) (lf 141303754604618) (lf 129207314800843) (lf 129207314800843)) (node (lf 17114456239) (lf 137447140933652) (lf 17114456239) (lf 17114456239)) (node (lf 6862873421732043227152) (lf 135253084110898) (lf 6862873421732043227152) (lf 6862873421732043227152))) (node (node (lf 59926672416805) (lf 88520081440780) (lf 59926672416805) (lf 59926672416805)) (node (lf 14027448465) (lf 91268592320520) (lf 14027448465) (lf 14027448465)) (node (lf 9298289549712696230074) (lf 135256305729556) (lf 9298289549712696230074) (lf 9298289549712696230074)) (lf 7527046284777389129752))) (node (node (node (lf 109961364504713) (lf 7379508369780556333096) (lf 109961364504713) (lf 109961364504713)) (node (lf 12416639129) (lf 13288874006) (lf 12416639129) (lf 12416639129)) (node (lf 8389369947) (lf 7453250294686092181516) (lf 8389369947) (lf 8389369947)) (node (lf 3522841) (lf 13287964708) (lf 3522841) (lf 3522841))) (node (node (lf 7674638256168252850312) (lf 8855337974269622157364) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 2105529) (lf 1157559256062263338) (lf 2105529) (lf 2105529)) (node (lf 991345) (lf 7453250295785603809294) (lf 991345) (lf 991345)) (node (lf 3490139) (lf 137452242387066) (lf 3490139) (lf 3490139))) (node (node (lf 270361) (lf 9372026966613175435342) (lf 270361) (lf 270361)) (node (lf 100344827939109294114947084) (lf 5239505895649074839560) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 137455464251635) (lf 111061815083028) (lf 137455464251635) (lf 137455464251635)) (node (lf 8043492064049366286352) (lf 137447141425202) (lf 8043492064049366286352) (lf 8043492064049366286352))) (node (node (lf 34637770743823) (lf 141300532871180) (lf 34637770743823) (lf 34637770743823)) (node (lf 51132995624981) (lf 1062924286098292744) (lf 51132995624981) (lf 51132995624981)) (node (lf 139104664395965) (lf 107763280150550) (lf 139104664395965) (lf 139104664395965)) (lf 8855355973274968883224))) (node (node (node (lf 42334217805837) (lf 9371927866530652176424) (lf 42334217805837) (lf 42334217805837)) (node (lf 16845889723) (lf 107762944606244) (lf 16845889723) (lf 16845889723)) (node (lf 6376087639) (lf 1125976880844521484) (lf 6376087639) (lf 6376087639)) (node (lf 3309861) (lf 129755660517412) (lf 3309861) (lf 3309861))) (node (node (lf 30238247673863) (lf 9372026952319524274228) (lf 30238247673863) (lf 30238247673863)) (node (lf 1026937276964864197) (lf 108864805806148) (lf 1026937276964864197) (lf 1026937276964864197)) (node (lf 1925323) (lf 9002893891570336563214) (lf 1925323) (lf 1925323)) (node (lf 3482023) (lf 882798990016790570) (lf 3482023) (lf 3482023))) (node (node (lf 1384489) (lf 9372026973210245202010) (lf 1384489) (lf 1384489)) (node (lf 8117504253868195217548) (lf 74768267247624) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 9298262528114529304756) (lf 13287964692) (lf 9298262528114529304756) (lf 9298262528114529304756)) (node (lf 8855247882485865283600) (lf 135253084225604) (lf 8855247882485865283600) (lf 8855247882485865283600))) (node (node (lf 3288670225) (lf 1157532865903755278) (lf 3288670225) (lf 3288670225)) (node (lf 1098999269854716100) (lf 1062924286098554888) (lf 1098999269854716100) (lf 1098999269854716100)) (node (lf 1056895) (lf 13287964694) (lf 1056895) (lf 1056895)) (lf 7526983236581629083676))) (node (node (node (lf 43433863553039) (lf 8043591158634331406380) (lf 43433863553039) (lf 43433863553039)) (node (lf 16980091053) (lf 11141390386) (lf 16980091053) (lf 16980091053)) (node (lf 14967038111) (lf 91268994744334) (lf 14967038111) (lf 14967038111)) (node (lf 3350935) (lf 135256305729572) (lf 3350935) (lf 3350935))) (node (node (lf 101165808427144) (lf 8043708259921224646714) (lf 101165808427144) (lf 101165808427144)) (node (lf 119310502125705) (lf 13288874066) (lf 119310502125705) (lf 119310502125705)) (node (lf 132507057823917) (lf 135249460346894) (lf 132507057823917) (lf 132507057823917)) (node (lf 3309947) (lf 135253219164202) (lf 3309947) (lf 3309947))) (node (node (lf 1342104577880973322) (lf 88519813021704) (lf 1342104577880973322) (lf 1342104577880973322)) (node (lf 13893165199) (lf 882780298318888968) (lf 13893165199) (lf 13893165199)) (node (lf 13872528070710125068344) (lf 129755660517396) (lf 13872528070710125068344) (lf 13872528070710125068344)) (node (lf 9371648634557661675544) (lf 1099008064738984044) (lf 9371648634557661675544) (lf 9371648634557661675544))) (node (node (lf 168229171806259) (lf 93469293232148) (lf 168229171806259) (lf 168229171806259)) (node (lf 5973385289) (lf 76968230027276) (lf 5973385289) (lf 5973385289)) (node (lf 3350935) (lf 16510402582) (lf 3350935) (lf 3350935)) (lf 9371900838335818137628))))) (node (node (node (node (node (lf 141837671120900) (lf 9372026939125384740892) (lf 141837671120900) (lf 141837671120900)) (node (lf 64324987412517) (lf 141300398063636) (lf 64324987412517) (lf 64324987412517)) (node (lf 8120901657) (lf 909804095509004300) (lf 8120901657) (lf 8120901657)) (node (lf 3547567) (lf 1126010965704917014) (lf 3547567) (lf 3547567))) (node (node (lf 81604190059559036492267526) (lf 7379535393577343860780) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 4228341791) (lf 141300801519690) (lf 4228341791) (lf 4228341791)) (node (lf 778329) (lf 909805195020648462) (lf 778329) (lf 778329)) (node (lf 3522881) (lf 108863061016618) (lf 3522881) (lf 3522881))) (node (node (lf 1302685) (lf 9298140900131284402234) (lf 1302685) (lf 1302685)) (node (lf 972891882211803272) (lf 16510402721) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 9298240007368016167116) (lf 2416099348) (lf 9298240007368016167116) (lf 9298240007368016167116)) (node (lf 3506557) (lf 1107996570416660522) (lf 3506557) (lf 3506557))) (node (node (lf 1053944579064430763) (lf 882794046778015752) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 7583965263) (lf 765686706262540296) (lf 7583965263) (lf 7583965263)) (node (lf 69827377979483) (lf 1062960569982205972) (lf 69827377979483) (lf 69827377979483)) (node (lf 8043492068447412797464) (lf 1062960569982271562) (lf 8043492068447412797464) (lf 8043492068447412797464)))) (node (node (node (lf 22541666164743) (lf 7600977379558972555294) (lf 22541666164743) (lf 22541666164743)) (node (lf 135252682408119) (lf 137449758998548) (lf 135252682408119) (lf 135252682408119)) (node (lf 67626072694859) (lf 909804095509135372) (lf 67626072694859) (lf 67626072694859)) (node (lf 3178773) (lf 137450094542884) (lf 3178773) (lf 3178773))) (node (node (lf 44531361898509) (lf 8855392013067104190508) (lf 44531361898509) (lf 44531361898509)) (node (lf 1564861) (lf 108863060000801) (lf 1564861) (lf 1564861)) (node (lf 2105553) (lf 882796795959738382) (lf 2105553) (lf 2105553)) (node (lf 3195219) (lf 909834888009039940) (lf 3195219) (lf 3195219))) (node (node (lf 34636696838159) (lf 9298113888429124780108) (lf 34636696838159) (lf 34636696838159)) (node (lf 1679437) (lf 141303619682386) (lf 1679437) (lf 1679437)) (node (lf 139653681889454) (lf 13287850004) (lf 139653681889454) (lf 139653681889454)) (node (lf 9371630615761105649680) (lf 134153707094066) (lf 9371630615761105649680) (lf 9371630615761105649680))) (node (node (lf 130304812884139) (lf 88520081571852) (lf 130304812884139) (lf 130304812884139)) (node (lf 16174948497) (lf 1098969577671262216) (lf 16174948497) (lf 16174948497)) (node (lf 68727329366077) (lf 3355738134) (lf 68727329366077) (lf 68727329366077)) (lf 8043564126041450856472))) (node (node (node (lf 2885787659) (lf 7896026211044618059816) (lf 2885787659) (lf 2885787659)) (node (lf 16711622809) (lf 129753177489430) (lf 16711622809) (lf 16711622809)) (node (lf 6241755165) (lf 1125976880844259340) (lf 6241755165) (lf 6241755165)) (node (lf 3490077) (lf 16509190180) (lf 3490077) (lf 3490077))) (node (node (lf 29138736029701) (lf 8043735278220454035508) (lf 29138736029701) (lf 29138736029701)) (node (lf 1613893) (lf 13288874034) (lf 1613893) (lf 1613893)) (node (lf 598057) (lf 108861181018126) (lf 598057) (lf 598057)) (node (lf 3440993) (lf 1126010968658100298) (lf 3440993) (lf 3440993))) (node (node (lf 1319057) (lf 9372026969911710318676) (lf 1319057) (lf 1319057)) (node (lf 121509793849541) (lf 630578717978099720) (lf 121509793849541) (lf 121509793849541)) (node (lf 68727329169461) (lf 137450094542868) (lf 68727329169461) (lf 68727329169461)) (node (lf 7379472327789397770256) (lf 108864805158980) (lf 7379472327789397770256) (lf 7379472327789397770256))) (node (node (lf 105015105904807) (lf 1157559254048997388) (lf 105015105904807) (lf 105015105904807)) (node (lf 51132995510293) (lf 7453367386077380771848) (lf 51132995510293) (lf 51132995510293)) (node (lf 2089087) (lf 134151559610390) (lf 2089087) (lf 2089087)) (lf 9298122867041077215256))) (node (node (node (lf 112711552868493) (lf 9372062974519473537064) (lf 112711552868493) (lf 112711552868493)) (node (lf 4094124061) (lf 5503221793) (lf 4094124061) (lf 4094124061)) (node (lf 8523604055) (lf 91268994727950) (lf 8523604055) (lf 8523604055)) (node (lf 3309867) (lf 1062960569982205988) (lf 3309867) (lf 3309867))) (node (node (lf 47832447049751) (lf 9298122883533751631926) (lf 47832447049751) (lf 47832447049751)) (node (lf 118211393167559) (lf 141300398178372) (lf 118211393167559) (lf 118211393167559)) (node (lf 1941613) (lf 1062958373240930318) (lf 1941613) (lf 1941613)) (node (lf 3342709) (lf 1125993373518676010) (lf 3342709) (lf 3342709))) (node (node (lf 101166882300070) (lf 9372063014101892137072) (lf 101166882300070) (lf 101166882300070)) (node (lf 52232104534031) (lf 882780298318872584) (lf 52232104534031) (lf 52232104534031)) (node (lf 140204444672183) (lf 16509190164) (lf 140204444672183) (lf 140204444672183)) (node (lf 8043708236831480463376) (lf 9224471022924181962820) (lf 8043708236831480463376) (lf 8043708236831480463376))) (node (node (lf 11879702673) (lf 1157554856136638478) (lf 11879702673) (lf 11879702673)) (node (lf 135804250415303) (lf 9224470989938833129480) (lf 135804250415303) (lf 135804250415303)) (node (lf 2105597) (lf 16509190166) (lf 2105597) (lf 2105597)) (lf 7527046286976412385308)))) (node (node (node (node (lf 4630585349) (lf 7895963155152276619294) (lf 4630585349) (lf 4630585349)) (node (lf 134153036562613) (lf 10805198868) (lf 134153036562613) (lf 134153036562613)) (node (lf 14564384921) (lf 135249325621260) (lf 14564384921) (lf 14564384921)) (node (lf 3326217) (lf 137447141425174) (lf 3326217) (lf 3326217))) (node (node (lf 96217938927759) (lf 9371783753541599313964) (lf 96217938927759) (lf 96217938927759)) (node (lf 8523341879) (lf 129753513205868) (lf 8523341879) (lf 8523341879)) (node (lf 1827037) (lf 765690004797423630) (lf 1827037) (lf 1827037)) (node (lf 3260741) (lf 1098971778707783722) (lf 3260741) (lf 3260741))) (node (node (lf 1532063) (lf 9298276008120105762874) (lf 1532063) (lf 1532063)) (node (lf 1486237360290627659) (lf 141304023007354) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 9298226494919463764140) (lf 107756703105044) (lf 9298226494919463764140) (lf 9298226494919463764140)) (node (lf 3408255) (lf 1108019660161187882) (lf 3408255) (lf 3408255))) (node (node (lf 1417261) (lf 88519813513224) (lf 1417261) (lf 1417261)) (node (lf 5436448785) (lf 909801896485879816) (lf 5436448785) (lf 5436448785)) (node (lf 1702429936701104186) (lf 129749620506644) (lf 1702429936701104186) (lf 1702429936701104186)) (node (lf 6715371531134182948888) (lf 1108019662308671562) (lf 6715371531134182948888) (lf 6715371531134182948888)))) (node (node (node (lf 79791760605864921497911300) (lf 8043744273325080887326) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 8120639543) (lf 11140341782) (lf 8120639543) (lf 8120639543)) (node (lf 16846135515) (lf 765703205513674764) (lf 16846135515) (lf 16846135515)) (node (lf 3211543) (lf 909820588183601188) (lf 3211543) (lf 3211543))) (node (node (lf 82209907429036952849072136) (lf 9150666019036560490540) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 2105535) (lf 909820594022334506) (lf 2105535) (lf 2105535)) (node (lf 1990885) (lf 1062940781054885902) (lf 1990885) (lf 1990885)) (node (lf 3342675) (lf 135253084913732) (lf 3342675) (lf 3342675))) (node (node (lf 10551960982613844549654) (lf 9298239989218691383372) (lf 10551960982613844549654) (lf 10551960982613844549654)) (node (lf 59928551710789) (lf 141304022384722) (lf 59928551710789) (lf 59928551710789)) (node (lf 13577380161132188794928) (lf 134148203511828) (lf 13577380161132188794928) (lf 13577380161132188794928)) (node (lf 7822122127965194256400) (lf 1062960569982206002) (lf 7822122127965194256400) (lf 7822122127965194256400))) (node (node (lf 846773498580123788) (lf 1157518572118163468) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 185823505580115) (lf 7231889363602151653384) (lf 185823505580115) (lf 185823505580115)) (node (lf 114852675792886373586534460) (lf 5503221782) (lf 114852675792886373586534460) (lf 114852675792886373586534460)) (lf 8043591147639215128600))) (node (node (node (lf 5033517067) (lf 9150422822457658785832) (lf 5033517067) (lf 5033517067)) (node (lf 67624193450027) (lf 16510099478) (lf 67624193450027) (lf 67624193450027)) (node (lf 16980353243) (lf 108861047062540) (lf 16980353243) (lf 16980353243)) (node (lf 3473695) (lf 107757643005988) (lf 3473695) (lf 3473695))) (node (node (lf 46732801122309) (lf 9371900851529957670964) (lf 46732801122309) (lf 46732801122309)) (node (lf 1459208065542299652) (lf 10805198898) (lf 1459208065542299652) (lf 1459208065542299652)) (node (lf 8120770601) (lf 1098956382189010958) (lf 8120770601) (lf 8120770601)) (node (lf 3539297) (lf 137450094542930) (lf 3539297) (lf 3539297))) (node (node (lf 1315075283132653572) (lf 9150666042126304673878) (lf 1315075283132653572) (lf 1315075283132653572)) (node (lf 121509793849485) (lf 747675612595994632) (lf 121509793849485) (lf 121509793849485)) (node (lf 139104664576213) (lf 909820588183601172) (lf 139104664576213) (lf 139104664576213)) (node (lf 8043555114444149587984) (lf 1126008771648110660) (lf 8043555114444149587984) (lf 8043555114444149587984))) (node (node (lf 12819226791) (lf 88520215658510) (lf 12819226791) (lf 12819226791)) (node (lf 134704738771141) (lf 909835985507401736) (lf 134704738771141) (lf 134704738771141)) (node (lf 14093889002893577273406) (lf 882798990016725014) (lf 14093889002893577273406) (lf 14093889002893577273406)) (lf 9298239960631389061144))) (node (node (node (lf 112161730035853) (lf 6715425585324827770924) (lf 112161730035853) (lf 112161730035853)) (node (lf 8389107757) (lf 141303082745892) (lf 8389107757) (lf 8389107757)) (node (lf 105785658223678075989245982) (lf 909805195020632078) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3227955) (lf 129749620506660) (lf 3227955) (lf 3227955))) (node (node (lf 10256777044239291965446) (lf 8043681238323460374586) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 14362984647) (lf 1157559257807093828) (lf 14362984647) (lf 14362984647)) (node (lf 68726792233005) (lf 909805195557945358) (lf 68726792233005) (lf 68726792233005)) (node (lf 3424633) (lf 9002893906963499352106) (lf 3424633) (lf 3424633))) (node (node (lf 101166882300040) (lf 141303619682337) (lf 101166882300040) (lf 101166882300040)) (node (lf 114912858267791) (lf 1062924286098046984) (lf 114912858267791) (lf 114912858267791)) (node (lf 140204310192311) (lf 107757643005972) (lf 140204310192311) (lf 140204310192311)) (node (lf 5829873772398985314328) (lf 1098989373041311818) (lf 5829873772398985314328) (lf 5829873772398985314328))) (node (node (lf 11879653521) (lf 1157562552718147598) (lf 11879653521) (lf 11879653521)) (node (lf 135254427492550) (lf 6272532573176966791180) (lf 135254427492550) (lf 135254427492550)) (node (lf 3195139) (lf 107757643005974) (lf 3195139) (lf 3195139)) (lf 7600842270470639566876)))) (node (node (node (node (lf 2483200005) (lf 8043555122140730982430) (lf 2483200005) (lf 2483200005)) (node (lf 134153036562613) (lf 129753177489428) (lf 134153036562613) (lf 134153036562613)) (node (lf 16711885001) (lf 76971317051404) (lf 16711885001) (lf 16711885001)) (node (lf 3244303) (lf 11140481060) (lf 3244303) (lf 3244303))) (node (node (lf 95668115996815) (lf 8855337969871575646252) (lf 95668115996815) (lf 95668115996815)) (node (lf 12819292335) (lf 16510140577) (lf 12819292335) (lf 12819292335)) (node (lf 1826977) (lf 909805195020763150) (lf 1826977) (lf 1826977)) (node (lf 3195211) (lf 13288914994) (lf 3195211) (lf 3195211))) (node (node (lf 1286173) (lf 9298077857433082495048) (lf 1286173) (lf 1286173)) (node (lf 120410416455883) (lf 1098989370558283850) (lf 120410416455883) (lf 120410416455883)) (node (lf 17114734767) (lf 129749620015124) (lf 17114734767) (lf 17114734767)) (node (lf 5829855753602429288464) (lf 107757643006002) (lf 5829855753602429288464) (lf 5829855753602429288464))) (node (node (lf 59926403964965) (lf 1125988426656464904) (lf 59926403964965) (lf 59926403964965)) (node (lf 14027448525) (lf 135249057316872) (lf 14027448525) (lf 14027448525)) (node (lf 9372081034555501134042) (lf 1099008059235991572) (lf 9372081034555501134042) (lf 9372081034555501134042)) (lf 9297915701458217795608))) (node (node (node (lf 110512261177481) (lf 6641602578033813061672) (lf 110512261177481) (lf 110512261177481)) (node (lf 8120639529) (lf 10804936726) (lf 8120639529) (lf 8120639529)) (node (lf 1810525) (lf 1062940780920668172) (lf 1810525) (lf 1810525)) (node (lf 3424537) (lf 135251339067428) (lf 3424537) (lf 3424537))) (node (node (lf 114908697043081) (lf 8043708253324154880046) (lf 114908697043081) (lf 114908697043081)) (node (lf 2105533) (lf 1062942981353209898) (lf 2105533) (lf 2105533)) (node (lf 15906676933) (lf 765690005334343694) (lf 15906676933) (lf 15906676933)) (node (lf 3424599) (lf 129755660992620) (lf 3424599) (lf 3424599))) (node (node (lf 1318945) (lf 9372081008709192351820) (lf 1318945) (lf 1318945)) (node (lf 59928820162629) (lf 1157562559563251828) (lf 59928820162629) (lf 59928820162629)) (node (lf 16577896691) (lf 11140481044) (lf 16577896691) (lf 16577896691)) (node (lf 7526983229984559317008) (lf 129749620506674) (lf 7526983229984559317008) (lf 7526983229984559317008))) (node (node (lf 1062952877763674252) (lf 1157532865769537548) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 64327403610195) (lf 108860778364936) (lf 64327403610195) (lf 64327403610195)) (node (lf 139105067180221) (lf 137447141048342) (lf 139105067180221) (lf 139105067180221)) (lf 9297978751853001097240))) (node (node (node (lf 24740957921293) (lf 9298077839840896450600) (lf 24740957921293) (lf 24740957921293)) (node (lf 138001394393259) (lf 11141390372) (lf 138001394393259) (lf 138001394393259)) (node (lf 16980353229) (lf 1126008767890014220) (lf 16980353229) (lf 16980353229)) (node (lf 3195173) (lf 1126007667169984548) (lf 3195173) (lf 3195173))) (node (node (lf 17044108140551) (lf 9371927873127721943092) (lf 17044108140551) (lf 17044108140551)) (node (lf 125907840344261) (lf 17248993330) (lf 125907840344261) (lf 125907840344261)) (node (lf 15906726091) (lf 7453367389375915655182) (lf 15906726091) (lf 15906726091)) (node (lf 3309933) (lf 135256306139252) (lf 3309933) (lf 3309933))) (node (node (lf 11678318759) (lf 9372081014206750490710) (lf 11678318759) (lf 11678318759)) (node (lf 130305886822541) (lf 7453124191697502322696) (lf 130305886822541) (lf 130305886822541)) (node (lf 9298276040563618513108) (lf 135251339067412) (lf 9298276040563618513108) (lf 9298276040563618513108)) (node (lf 7527055287578597376016) (lf 9224281871739832057924) (lf 7527055287578597376016) (lf 7527055287578597376016))) (node (node (lf 3288719377) (lf 765700456868823054) (lf 3288719377) (lf 3288719377)) (node (lf 134155184308437) (lf 909801897023062024) (lf 134155184308437) (lf 134155184308437)) (node (lf 17114783967) (lf 1098971775351734294) (lf 17114783967) (lf 17114783967)) (lf 9372080980121890029592))) (node (node (node (lf 25839664226315) (lf 7600869300864496861228) (lf 25839664226315) (lf 25839664226315)) (node (lf 12685058221) (lf 137449758998564) (lf 12685058221) (lf 12685058221)) (node (lf 14967070879) (lf 135249459838990) (lf 14967070879) (lf 14967070879)) (node (lf 3359031) (lf 1099008059235991588) (lf 3359031) (lf 3359031))) (node (node (lf 84628054252200188107210772) (lf 8043699252721969889338) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 119310502125765) (lf 111063963279434) (lf 119310502125765) (lf 119310502125765)) (node (lf 130307900154029) (lf 9224281842053018107918) (lf 130307900154029) (lf 130307900154029)) (node (lf 3219847) (lf 108863060328490) (lf 3219847) (lf 3219847))) (node (node (lf 1342104577880981547) (lf 1157502079175065608) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 13893197967) (lf 91268592091144) (lf 13893197967) (lf 13893197967)) (node (lf 1144050661371592886) (lf 1126007667169984532) (lf 1144050661371592886) (lf 1144050661371592886)) (node (lf 7822122132363240767512) (lf 134153707094098) (lf 7822122132363240767512) (lf 7822122132363240767512))) (node (node (lf 1378133375436881971) (lf 17247272980) (lf 1378133375436881971) (lf 1378133375436881971)) (node (lf 5973401673) (lf 639588118403596300) (lf 5973401673) (lf 5973401673)) (node (lf 3293443) (lf 13288226838) (lf 3293443) (lf 3293443)) (lf 9297996768450533867548)))) (node (node (node (node (lf 1543577607) (lf 6715425577628246376478) (lf 1543577607) (lf 1543577607)) (node (lf 1396149973103861782) (lf 134149076582420) (lf 1396149973103861782) (lf 1396149973103861782)) (node (lf 51133398278219) (lf 765688905285795852) (lf 51133398278219) (lf 51133398278219)) (node (lf 3408145) (lf 11140743204) (lf 3408145) (lf 3408145))) (node (node (lf 113261375897743) (lf 9150503889449974857772) (lf 113261375897743) (lf 113261375897743)) (node (lf 17114325151) (lf 93469293297706) (lf 17114325151) (lf 17114325151)) (node (lf 1810593) (lf 135249459970062) (lf 1810593) (lf 1810593)) (node (lf 3342667) (lf 134151559610418) (lf 3342667) (lf 3342667))) (node (node (lf 85837127663781805736230924) (lf 9298239987019668127816) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 119860593524939) (lf 1157562556744679498) (lf 119860593524939) (lf 119860593524939)) (node (lf 139654084772046) (lf 11140366356) (lf 139654084772046) (lf 139654084772046)) (node (lf 7526956208386795044880) (lf 1126007667169984562) (lf 7526956208386795044880) (lf 7526956208386795044880))) (node (node (lf 59927477723173) (lf 76974471151628) (lf 59927477723173) (lf 59927477723173)) (node (lf 14027432137) (lf 882796795557085192) (lf 14027432137) (lf 14027432137)) (node (lf 9372076526007534436538) (lf 1126034055449444372) (lf 9372076526007534436538) (lf 9372076526007534436538)) (lf 7822194189957278826520))) (node (node (node (lf 109962438246537) (lf 7822230227550390878248) (lf 109962438246537) (lf 109962438246537)) (node (lf 16711622839) (lf 111061479538710) (lf 16711622839) (lf 16711622839)) (node (lf 6241869853) (lf 882782497342373900) (lf 6241869853) (lf 6241869853)) (node (lf 3375389) (lf 111055640870948) (lf 3375389) (lf 3375389))) (node (node (lf 7674638256168252833928) (lf 9150485879449511854132) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 1450145) (lf 141303754342442) (lf 1450145) (lf 1450145)) (node (lf 925769) (lf 765690007481827342) (lf 925769) (lf 925769)) (node (lf 3293535) (lf 111061815148618) (lf 3293535) (lf 3293535))) (node (node (lf 270353) (lf 9372081009808703979598) (lf 270353) (lf 270353)) (node (lf 100344827939109294114897932) (lf 630578715964833800) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 2007157) (lf 11140743188) (lf 2007157) (lf 2007157)) (node (lf 6715371526736136437776) (lf 1099008059235991602) (lf 6715371526736136437776) (lf 6715371526736136437776))) (node (node (lf 1360121175547961358) (lf 909815644810723340) (lf 1360121175547961358) (lf 1360121175547961358)) (node (lf 64327135158341) (lf 1098953083654127624) (lf 64327135158341) (lf 64327135158341)) (node (lf 9445872513900345131228) (lf 13288914966) (lf 9445872513900345131228) (lf 9445872513900345131228)) (lf 9298077831044803428376))) (node (node (node (lf 81000833945388945089052676) (lf 9150666016837537234984) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 16845856939) (lf 13288874020) (lf 16845856939) (lf 16845856939)) (node (lf 6376087631) (lf 9224434963340837355532) (lf 6376087631) (lf 6376087631)) (node (lf 3326245) (lf 134153707094052) (lf 3326245) (lf 3326245))) (node (node (lf 47830433718279) (lf 9372080995515052818484) (lf 47830433718279) (lf 47830433718279)) (node (lf 116561924391109) (lf 141300533329988) (lf 116561924391109) (lf 116561924391109)) (node (lf 1925291) (lf 1107993270002679822) (lf 1925291) (lf 1925291)) (node (lf 3506545) (lf 108863060066346) (lf 3506545) (lf 3506545))) (node (node (lf 3288670245) (lf 9298276025712291807322) (lf 3288670245) (lf 3288670245)) (node (lf 8707854109071898132620) (lf 74769206771720) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 9298276040562678857908) (lf 111055640870932) (lf 9298276040562678857908) (lf 9298276040562678857908)) (node (lf 7379517363785671557136) (lf 1126007667170099268) (lf 7379517363785671557136) (lf 7379517363785671557136))) (node (node (lf 7583703081) (lf 108862456840206) (lf 7583703081) (lf 7583703081)) (node (lf 1761367) (lf 1098953083654389768) (lf 1761367) (lf 1761367)) (node (lf 1056893) (lf 111055640870934) (lf 1056893) (lf 1056893)) (lf 7600770212876601507868))) (node (node (node (lf 25840603750411) (lf 8855247897879028072492) (lf 25840603750411) (lf 25840603750411)) (node (lf 16980091037) (lf 107763280912452) (lf 16980091037) (lf 16980091037)) (node (lf 17114587343) (lf 765690004797308942) (lf 17114587343) (lf 17114587343)) (node (lf 3375425) (lf 1126034055449444388) (lf 3375425) (lf 3375425))) (node (node (lf 118757994471560) (lf 9298086856935755857978) (lf 118757994471560) (lf 118757994471560)) (node (lf 119310502109321) (lf 129755660951660) (lf 119310502109321) (lf 119310502109321)) (node (lf 139104396091597) (lf 1125977980356149262) (lf 139104396091597) (lf 139104396091597)) (node (lf 3342715) (lf 1126008769903280170) (lf 3342715) (lf 3342715))) (node (node (lf 102816082665643) (lf 88519813136392) (lf 102816082665643) (lf 102816082665643)) (node (lf 8191291231262545068174) (lf 108860778135560) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 1153058410315284664) (lf 134153707094036) (lf 1153058410315284664) (lf 1153058410315284664)) (node (lf 6198817661073102192664) (lf 135255769530476) (lf 6198817661073102192664) (lf 6198817661073102192664))) (node (node (lf 1482805) (lf 141298653020180) (lf 1482805) (lf 1482805)) (node (lf 8120901717) (lf 91268860510220) (lf 8120901717) (lf 8120901717)) (node (lf 3416479) (lf 137452242026518) (lf 3416479) (lf 3416479)) (lf 8043744272225569259548))))))
set_option maxRecDepth 524288 in
private def p29444 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x14fc08e90550af91fee2f385e50bd625a42f489670946127415e82b704220f5c3fd506f900e1124061905d20de03da3fdc9470ff6237283dc20d11b941e60b3803aa0ef0df42925075827a03ec05886370de2188233bc70d0ced41ce16182bd094604027fdcffb023941c6366863aa0db17ac2f281d10a4141ae2f585e509a6147a82ec271023d23b62a1905c9147228c56f48558bd6179442a84c911d921562f585e510aa248281fc6370de21b1a301c6030c4518162d787070c0a191c08d4fb98e1a192a7dbc4d30a413e6607d906f023d262e2f485e70bca14dc2b885730ab20f7c10c81ff12df0eb47dc81f8926b0af41578224926301ac0dc48a385e6262a42cc5eb0bce179442c88a312d124a6213904c923302fc3b548ed899e218a42ac4cb10a922ce1f58570914713b445946838bd6179c16082b70d06143242cc5eb0bca13a427788b08ff7150c7db47c1857a0adc106476585a6157e4768150849f17a42f289350bd624c412784cb10b1093e2f485e5126a17ac498855f05820af40b7824f09922462127c24f056e0b040dc85e500a2008c83685e9126a17ac49885db006e00e43b287c1027e07841ca80b1080e08e431086010dde15f22afc24f0bca17a449a85e7126e17ac49882c1057a228c26484cb123221640b780370eca157c3fd806d20a523ee2f485e709461274461c3d50ab5187e26f8f98849f17ac2f382c1056e1434127861f0d0712d481f81ae8c3f093c2f385eb0a1a17942f48935126e128c24e82c1056e187c2a08929035e40fc25b83d28c3f093c2f585e50bd224d449889c70bce17ac286818f05820adc0d78a73207e004c25b8aef0992132c2d4c2cf11da053a127c5e70bd6143427385e50bd224d449b89310bb601440d4906b004641b483888c304d608cc8398abd12de1324265891910b200dc3b281e1072a02c430f86230bfe180c38186830b5e16a41528449049e1fec08488faa0e717ac2f485e7096a15642588506a0e3419c25a904aa0db17a42f289350bce41b449b506f8c821c1431a506d8a8641a4461506b8bca0b0415e816f10b217ac2f485e5126a132c49846db8c061b6a834c2bd056e144629f82168a1b1444256850c8abf045c0c784eb00ae01c44e2455b8abe12bc2ad5067857a0adc10b5065894612741eb506385820af40b7505f81f6417c31a506185aa0f5282fc5ff0c82046a82ec26b0b5d416e37690598e0a1c0a476c65d0d231b04348463d8c0e18f2475c5e50bd223b42f584bd11d5415e59b8abd04a22b5282ac84f0dd929be55c89c5032a29ba829c49d05860adc091505189b6166a827c04d062141361288fbaa09717ac2f384d30a0d41261d886ab800e1aac36c85f49fb317ac2f28fd8a04317ac2f485e52042147a823c17d1f3a1aa241cc4cb10714116079860b800e00c42f686f50c153e7e1058f9ea087109c1d75041898e0b4281fc5eb0bce1364283503d8bca11fc255428b851608ac152503b887e117481c5035873e40d281ccffb023d10e62ee84390b1a173624690390b993f5e2468fd72073402c361470b8c121c2c7eb426584661784132500d83ca05540b6426584ca163480650278016003481350378a7212ca81ac2d5060540ce20883d6a03b0e64239902b203a12ac18b903188220b92804c5eb201126de4da89b7058940be24a8497058940b616a845106b914d62f58534a057112c22682e4a05314ec7ef502793ee27d41625025862e0dfa811c681054940862588570a03b0e6480e84aaa01b173480682a4a03f14dc2b9501d85ee0dfa80dc53b0ae1406612881fca02f0fe47fd50158c0e1b3a809c1550449404630086ee9ff7123432087050d8904667fd81188d971814365848ca01f12441bf500d8cfe402e386870a8c5f1bdc3175009874614d2803c4d50a1d40164d489a7058929de53b8a790589400e0a28fed09460b12800c53b09653ffe13b820e81fb051407e4ffd89aa12ca7fdc647054a181434249fb93f227ec1624ff988ae17127fbc141028a1dfa7facaa1153e0b127f9c6d90cc927fe4fe89ff05893fc61888fa99f5205ea7f7c4b70965040e0a2841902053fb60a281029fd7198c3544fe989c612ca7f3c4e509653f9626f84b28c2f1ba430b4fe389ca0c9233cc70d0cf13f861b983249fbf136c2594fdd8ba615e219dc30b06753f6e2e98fd989b6147a2e8c5dd08d617427ebc5dd0ba1213e3828640909b1aa437cc6e90df11ad638686b48d5b0ebc2fcc6ad0a9a17e437246d38dea1b4a318c6d90c6121262f585e9109e2124264884c9fab3ebc18a45f18be2001a7e9c04f1fa30c547e7cfa902f93f362ac83d68bfb17f433446998cce17de00385f90bed185637b86148cc71ba434c45f38cc6053c2f986588cbf17f432f4fbd8bd6179c7de4fcb86960b927e4c6550cc13f1e34586a49f43001c7d081528c4f1bd43134fc58a8615047e1c1fb1f720eba7e0c6c10d593efe36c86aa9f7b0d242834fbb876207f47dcc6ad0d8219ca7dbc0c914413ed633686558dea19527d9c20703f5184637a86109f631b643384faf800e1a6437485f09f5b013c1894fab8036053a7d4c6670d3b1b0434e4fa78d2a1a2e37a868a9f4b02cc04d4fa3800e3e8632a86f50bd93e7e00b81529f3b1ba43314f9b807a02cc1af4f998bd617940e585209f2f0b0415e815502cd) (q (ReplayFast.packedGroup 6 0x18262f385e50bd225ac3048237047221a401c87d68c13008c29f85e70bca17a44b5811d0bb618243eb8407099621a401b876d0afa04741ca81e10bce17942f4896b080e04ec37786f30de21b34310863b016203ec02c80c5126e0b544a6472787d6255a304c5e70bca17a44b5811d0072181626588688bff132449243198972179c2f484a3093a0af415b83d5063113de2f385e50946125415e82af07da089c4ab88eb01ce294218cc20d0ab509be24e84a709ee181413788eb057a0abc2ff82270a6e201c2f485e50ae212e42f3855705aa269418c84d306bd181616182bd0946040415b849d024617ac2f385e5094e0b04127850d10b2286452489c50c12181425c86b1017e264c07987268d630be4170460590b22c8c50c85e5094612741ea8aeb07821ff402e88a88bff129c24e835d06c2135c3e8426f8432407c16182bd0946040415b849d024613dc29f811d0bca12541f6826f0efa181427585ff0d622002302c5e50d6222aa2ffc219203e128c24a83ed0a7e13dc15b849d0586048c15e810104de1df409e85eb0bd2179c2f285db0bfe18144aa80c501c2252c52483d50fd614323bec5e70bca1ac44ab45ff880e08b42ed844904e217fa137c11d0bd2179c2f285db0f461df43ea87d70f9209bc224822f09d60fe42ff48b18a6e262c1d985568c0b112413886048c8f1b3432348638a6e12ca429c2f900811fae16a82ec8d63038452844f7856e1fac2f485e70946125416082bd0d6206e427b84b30a6e08342ad88fb05aa20ce1f682ec8d0341643404807894e12743e884b309720d823fdc4b909651fae16082b70e1312d40dc45118bce179428846538e1204c4303c6070ca51f462f585e7096a14223b5c5eb0bce12d426c85088e0704742f485e51222132c42946b185820adc34181b88c8317ac2f2851e8c13016402d87ea823b17ac2f2849d05860adc304811d0246201a2cdc2f90079144626a859a823b18242f285eb094e0b0c16082bd056e0abc08e80bf20061dac3e88511049e016443189768a2317942f485eb12ce0adc15e85e712d2144446e8511094e18242f285eb05820abc15b82bd023a400c3e882c3017e1dac43189948a23129c3048511093a0d7c27385e50bd217ac4b382c1055e0adc15e811d20061f4411c84070bce25a413884490bb614fc2ff411d8a22179c2f285eb12d209c422486090bd2259c2ed84a7093a41cc3e884070472190429f811d049e0d7c27385ff8e0616ba08ec13b0bce17942f58969089209c42ff811d0c120b0415b805d116206e430483270d0619062f385e50bd625a42248271004641cc3e885e912ce101c11c86410c0117fe2f385e50bd625a42248271004641cc3e885e912ce101c11c86010bfe14fc320c0c320b917fe32085ff0dda17942f590730fa217a44b384070472176c2be46018276417a288c5e70bca17ac4b48271089217a44b384a305860af430080230a22251c48c863587fe04ec11c80c520bd144630085eb0bca23b44ae85110bd61794251849d092a0b0c15e82af022204041ea83d710661f4425c80d901b623ac4a8822707d615b425982f906360b82300c5eb0bca23b44ae85110c12129c251849d05860b0415e82b7055e02fc801876b0fa218044a381110ff60f5441984b901b2036c4758951044e15b425984d709ca0c7418d81b5127a0264127885900f6279a300c5e50bd217ac4b382c1055e0adc15e90030fa208e420384a70586182405f876b0bce25a413884490276128c2a080c50d62046c2ff86430c6a180407d86b300560f3449082c7060d2696251849505d60faa476c5e50bd6128c24a82c3055e23b422f846308ba24f44198951026a0dd41f548ed934a18242f585e509460b0c15e8101134223b43e849a58bd6179425182c3057a0adc08087d1018641ea46ec5430422237248cc1010fa123b62f285e90bd6259c11c84070bce25a41388449027618242ed84a705860b0408d86410bfe18d436280fb091a008c0558918918709c422485ab0e07416c2be45118bce17942f5896904e211242f489670bb60af415b88c30bfe1c0c4d284e711da16bc28888dc934b28b430489a4945b419c2f285eb0c120adc16081b91162068451650678bca17ac46185ff0e06179c4b48271089217a44b385db11da16bc83488dca0bb419c46e505582760472486c13b02351ac62f285eb094e0b041618609017e1dac38186b10c82179c4b48271089204ec2f489670bb612742a083ff0b5e139c486905d079a01641638361049d24362f585e509460b0c15e80c5020a1f42461c5e50bd604ec30485e912ce129c16182c10c6a41cc3e88407047203e401180bf0ed6218e014906310c518262f385e50bd625a42f4896700a241cc3e8813d080e08e43e088dd118641bc46185e50bd6415441990730fa204f40849081121a1c0408582870c1225743258463025d42062f385e50bd625a42f489670f8223742a1826b0bb60424486810b12ba10f42c585aa9187179c2f285eb0bd21f0482a883320e61f4415e82af01b603644a888eb044e15b43fd88c3097215627ccc13d1f31407e2f485e5203d18de3788636a0ff129c16182c1012602f283eca731442081456a48c38bd2179c251849d11861fea82ac5e50bd617a44b390730fa208e4203813d00a2179c4b485db020e201c3fd844904e2) (ReplayFast.packedGroup 6 0x14bc36d86c28d8304ec81c41198276046235ec13b207510e6144843884cb0a2413246538bbe230a27bc40109ed18d622286348b5f10043294441827a16ba145c4410515188e2ef86228d1308ec809411f8276047a2e7c5dd0b9d17262ee85c88b9717742e5457d8bc215f2058c13f016102b609f80ac81f704f407d40f7827a03da07cc13d01f116ae2ef85aa8b5b177c2d6452f8bc614ba324c6890c911ae636686bc8cfb1b3435c46518d9a19422fdc67d0bf519d633e86748c5b19f4316460f8cfa183a237c6c108dd18ae360862a8d471b7435146b78de21ada359c6f10d651aee38286ba8d931b6437146298db218a2363c6e90da9184e37486128c1b1bdc30646c58dea1b82246c6cf09191b0e364848c8d7f1b1c24646858d8a12322f6c6c3091911be35f846e854b1a1415240078bda001a2fdc5fb000d17be2f78006825b04e4096412f827204ba098c139026104ae09c812a815f04fc057484d89c22132319c47d0c65192e239864a8c4b051c31241df828a077a19dc13f0675046e21f811a91d3104481a48e3873e40b2470c5e71ff109061208ffe817f051c05f40b9828e02e205ec147017902ee0a380ba826b050409a40ff828a03fa080c1450201237e26b8fbc8b8b179c2e245838bd2160a2c0c5e90b0115fe2f4857e8bb317942ec45c38bce170a2e0c5e70b8116fe2f385be83e7051c0f948dd906a2ab2455c1fd0ce205ea343c2a5091a4054343467f8cfe0a92454c1fd02fa19c67f9867090d30df4177470d816601b2335c70d0cd5219e1a581b890c308640fe485d89b206a40c545f58bea001a42cc1c902b5212626688488eb3097c375c5e70bca1baa3abc7570efa179c2f2875890ab028c045484d8bce1794219853b0b2d0536103814c906b187c541461b8cfa186a30cc6c10c311bee36c86fa903b17a42f2811d12c2132c42e4809893a125421a47a38f461df42f388eb0f46162447448078bd6179c08e895b0b12240a400c17f0a111ff63ea85eb0bd21f242c488491212133c47847c98bd617a42f387c88fab17a42f2811d10aa1f5426689228fd7164c42683b08cd319a42c9867d0dfd1f5e2c485871fa11f562f485e510aa219a3e4c96510c2133c48f47a38bce23ac470858711c51df62c6858b02091db60358107012d1d663ab893b0b1224e23abc5e70bca23f4480858711fd1c9e2f3824f11f2161c47b46f3809e3fc2377c9cd066a2cd2376c7570ec2021439b46818d021cf404287588d0301ec03e881c8ca704ec062823501f5153e2a78555096507ce1d381f30179192e1cb9024889b0e7c22684aa8c67051409a4625874a02ea091c1430245188e13885ac8c3b3ee4319443d887a177c231813904d2162c14386530b59182625b82e08c0b12dc1724443881611e41cc84aa867f134c293428b85920e2c19f426b84d6177c0ea84ef05161a04221411b8276099c08d45af87f6036c07b44438bbe110c2a385ae8bff081c1058d5c8587123481f80f683bf103c0804105856e0af424e84a3058617942f3810503be0f743028625129a048c2ff88088c0b182403985e70bca0474302802301661db4311813f03c20e5405788090c3a0424083810b0e1a244c41a89630c960a1c23181308dd714ec2cc462383be04142f385e50946127415e82b707ba253431285ff819a1bb20efc60900e604142f385e50bd225ac08e84a709460af415b85ff0dd625341ff84c9099624944348305006e00e401181df0eda1f5c09f8395015e08e431186dd0c7203ec06486ed8422237a375c10520c91a8616f82e3096e0d7a2ffc11d0bce17942f4896b0d4217fa36fc1c903191a8617c86058bce17942f4896b0c0a0472310c2f902dd18263108609020a179c2f285e912d60474251849d05820af415b821711be132c434816f05f200e431283dd0fae03244a646218bca179c310463b869601aa304c5e70bca129c30485e912d6047425184c9060a2492304c5e70bca17a44b5811d0586128c24a82af00461324265892510d2077c01c80370fae1db409e8239080e0e5430480b10c461b7431c80f9026a20d406d87268c13014408e85e50bce17a44b584c9124a132c43480390fae1824312c1050bce179415e82b71442085c4fb88df040e280a304c1050bce1794161849d057a0adc09182171012030c46f44f7818a11147cc41df823a179c2f281df03c221a401b876c871b1b7c3668624867707841ca80ac84df14dc2b841058bce17942f4896b023a17fc2f385e50bd225ac16182bd0946182408287d7080e08e415b849d04de048c02883190a7e04742ed84a7060e0c141638107021620d44b184f70a6e15f42ab85710dda0b541738705126e24fc350838d08760cea304c49d058609bc18c853f0bce17942f4896b023a176c2518495057a0424083810b122620d44b1810109ee0a1c09c84630fae14dc11c84070afa155c37583d50e1a192c264812f124a036c17c872684df17942f385e912d6047425384a30c1209bc18385fe84df18242f285e7101217a44b5811d094e128c24e80230c7608e420384c9099624944348301006e09bc3b6805103c20e5483a80c507aa253231dc5e70bca0b0c25182bd0c7518262f285e70c12188631089248c7704043eb4621823a179c2f285e9099225aa304c5e50bce20242f4896b023a1824302d0630c09))) (q (q (ReplayFast.packedGroup 6 0x134c3758adb10a220044f584a7092a0b0415e837f03a2059a428c6eb1002127424a87d1886a1c0a2abc4d30bd212d42f385370aae0ecc80f880113d606ec2f5849d092a141c19388511f2e2a8420e84350dd609243e8898b159a013c7e78fac8fa320043e88b12954317a42f385370aae0ecc2f282b7055e165c1308703165e262c56d48518bd2179c29b855707662ad44c58aa09097439c425899509aa20044f581bb0bce17940278b0914ca41ac25784b7096a0d8c2cc8597049210740be88510ccd212e4258b3a9217013c48547d189aa27ac0dd85eb0bce179425a85390fa2141c2cc8597031e05fc193841d156a3eb40278ff0a1db12d425950eb84be2172873c8011639299640089eb037617ac2f385e509a6147c8258b1d0a120d8c488c327009e063c485cff10621212e4ca81710b0a200440490e51096047425e89109097212c42dc807097a439a425c5eb0bd2179c3be8587121612f4487470390961c0a428c69d062a299458c8ae31626006c86f481d93d617ac2f282c1055e074c269837d0a3d1c0e381877d1039212e2f585e90bce212c3be85871216243c26588509097179c40390e70996216c2c4884aa1cf17a42f3895f0b122412488c5e90bca25843be8910a1cb0adc1578260932b2afc48ec61f1531246e25b89eb0bd6179c26c891b0a1205fc46f491b896e161440089eb0bd6179c24e849509b214240bf843511dd23d62f585e700360b3c19389950a1a063c0a748f389a612ca46fc77d0bce179446f48ef8bce1794477891d0b12246a46fc8f50b0e23ca400d0e510022136584884d161d200640088df21ca135c2f585e90bce1794873850d0a0e063c2578b0914c215cc00d821911862b22873d0e511ba237c4f581bb064e0d4487350e98d3205f2873c585106a17ac2f482b7055e26f400a804704c22b24128817d0cce1a4416784c3097e242246fc8df15be439626b90c4a1c705747d550c58bd617941b9851e900343141b98801160919a6334817c9003135c320880106e620d2400c4d70bce17ac25a8507056e0d443e882c1035d14464f585eb0bce17942cb8511095e2002556caad0d1d438633981fca1bf3f0434883bf05a242441d550dd89b206a40c447d7809e1f5a86dc427076143660278310a1af097c0c650d5877e0f245094955808a2552475c04511d5434e163801b20f5434658986f31569433e1b1830ea19b16247e250cb884e24e2864c4d706a20c82863c04702f13ede02382511155237e25b88de93d717ac2f28fb6932b128c15e815d02c22a544ca815720d627ac0498101007527ae0ab81bb13d60dcc58c49eb93d60d8c2f585e7064e14340c785e5009a134c825861f095e2af40bc86670d3a0c5420e8597166e109c59350c589ae1902861c4d70641430611f8580a17f00e41218feca17b12e41e790bb85ee0b8a4eec9db13ba12aa85cc09f0132079c05f50b7837624fa85ac2f105d942ce2d59059204542c610c8158a15f1a640bd50ad837608644544957803e255a855c021210942a64e189c10589429e1df854ca14b0e8429a50a3893e12a40a1814706b601aa84ac3bf1a8540ee84a868d0cc60c441b1903b05dd4286003868b2111427e20a8100a13b0e6c175509b87be0bba84cc01914421b6a84bc41d075d425616582f105da40ee1ef903a80c3066c0305093875a424617883df05d9423e19382e49fe33fc434f486190c2056a846c00f1709175611d85d5044d422e007801f0be1422619782d2a10f06ec0be50858be240d433188f8a10707f4840cfb10be941ee83d800f0016349283dcb8b00322d7a83ac36d1f7941ce2cf859704ea1712837c15511ed09ee13d806aa0d30864461501385d6404c176506784321fea832c17b0ce319c40fd505f85f20bb20f1c06b03c609ee13d81b0a0bb288416948f991f20c4282dc0171a7140fe25c82e0a0770eb435486a50cc61a2c18888f9059540e617882ea927324e41d8503594420b3a816c01f001617d2812c3151fd60eba80ac4db0dc1404e1bc83ec97e700845f95003803a320a7ffc3c307593fe67f583148c3318643334ff385ca0ecc1d74ff18bfa05e27e8c2390d0d3ef617a82ea924700344914aad9f7e0ec2524c01b001a2e7a516c20703f1288634580069433065c0a949f782ba05624f3c01d0bf52696079800b003e18c607686310be9264e00e85f692ef17dc33981f892df168427a413382b6055c099896b8476089a4b3c25912cd25a610481f892cf097416249638d8a19b24aec35505c9255e00585f692ab028c0304951832e251a4a6c39b03e214d236dc32f07821b6a4a3c161001a053a49fc21902b524f618a893b87be0d8c17749399fd63eb249bc6e9029d24961b186630629248e00f85f692433f0432e491f83a2055a48cc2eb05e20b3a489c37d05d5240e13e85c49203081400b87fa91ff0f0c104896e91fb086447bc15b02b206ec0ae88f691f71fec0a982190cb2056c7ce81bb02f123e6178836305d523de2f9817891e30eb419383b305bd23b61e086d891d7007405180090be2184c03046f58bee197433386f49187081c3fdc1f90e0b3ed40a946f78d2a1a7c32a85fd0deb053c378c1790dd305740dd81568dc7004c0a746e18a721fea36ec3c30a951b6e00c82d28db3006436ac3ad1f8e0b4a367c54703f51b3619a83108d87) (ReplayFast.packedGroup 6 0x1ff43ea88350482129c251849505820adc284832705c20c143e4837f016606c403645098a121f26251849516120fac810450991ba1f2457d8801094e12541b1837f21b21a543698509161e168c27a881d832e2982284c4db0a111f563e4880115f609042f585e5094e12741af883306c623744de881d066a066c26d87d5121520ce2f585e50a3e136c40ec83505820adc12081b50bce23744de8b0f03360cd42d188a08f931f2458247fd83ea2004253849d04820d6c251830115f620d43fe832f15bd1ff612082c1056e1ff40d888909003090458047fd8bd6179c48a84eb122d1f560dd85208f93092c29b8b08849717a42f284a3092a22cc58441f58bd61794253849503ea092c26d851f06fe14268368a82849707d42848b0e83eb14243e48b2f093a125421a8b1f09862b6c17885eb0bd2179c15b82af097e04744b28959153a108420f861f0b920bb456082610e1e0f7c4849059049616ac29f81f511fe28a20fac5eb0bd20af415b81f5042223623e4c2f1094612547ef853b10651e8e19386b10d051d6612082c1057a0adc1578b3514ee065c56046eb8a760fb236cca6f0db229640cd89a88db3065c0d089ae8d072c7c1978af484db04ec136805d1ff5155e42790548a8f04bc303848c8a1312fc2f585e90bce142426189648a1312fc08e85850b0e1422288c3df076114262f585e9093a1254261843512b109062f585e713d6200412082f10db2151c26c8511163e155c284817f0d061f543ac87fd0b1221222abc6d91002144458f82410bd2179c2f284a3093a12dc25a8ae316322c4c1e983bf0aae1bac26489490b0e252a375c5eb0bce04742c389448aaf1b6440084b715c612d458c8b13077e127425183d30a22125421a82410bd617a44a184c91281144640086d90a8e136428885571639151e40086d9048227ac2f585e90bca130c25f84c70a8e2c7442f87a3150d151e25784b110021b6455882410bd617a426184bf098e299442f853713162b342a38b188db31b6412085eb0bd2265426184bf098e217c36c89eb0bd617a416082bd056e0abc0b38f970c3e407c52c8abd1fea083c10388d88db31b6437583630f9227ac0dd84d3095e1dac0b8881d048217ac2f485e70bca130c25f84c7023a217c4b281550fae15cc59d47d180360b4a3e4c4d30db21bac1b189eb037617ac2f3904b122214223b5c5e70bca165c2cc841d04923f4a3acc2f10bd2179c3e484cd09922192375d03904811b6612086d9096e228c835824105e220044f584a7092a0b0415e837f01261bac0b3803e8dd72004253849506fe134c83646d993d606ec2f585e709a641ac825850906c60c9c0c7890b11b9188610581508b53006c2d442cd83520d72120c80113d617ac2f485e70bca129c24e884b048213642ab8511059a217431086d906ba141c25785710ae60f7c7cb8703163e29e45978af5139a006c1df8331059e3f1c1d646d98c4214fc12082cd10ba1364400884b0aae144441a85eb0bce12dc284818f0d061c0c58f8adb14f22734103883d0092004c17c8153133219744918a548d070b0415e861f02cd188612082cd10ba1364400884b0aae144441a84a7093a0b0415e868306ba12dc2598537166e246c31087028d0727ac2f585e90bce17942838683095e2cdc2b98f970e050b3642585e50bd217ac2f3824109b227ac0bf8509095e15c41ef850d096e1dac19382cd15a22b1456a8a0321aa1b62166c8011096090441a89eb02fe1dac2f285e90bd6179c26c8509095e15c41ef85730432143425b86eb064e09242ab851103fa19cc33686910caa0b3453988f515dd0b363ac8a6b15ce006c86a82cc8eb33eec47f842714511bae5668b19162623fc5064557893a12543ac84348483212c400849d092a155c26988511fe21bac1208b1f15622c643e885479002151c58947a382aa15ca2a3c6eb10022c7c12889eb037617ac2f485e70bca1e8c2b98577095e0f7c284818f02ee199c3328fc11f620eb40fd85470a8a243a3d1c80113d6055454342419096134c4288ff10dd627ac0dd82af21ce1e8c12088bd0d121c0a45ec2191f9e2b02120cff10dd6155c2f585e90bce17942b98577095e0f7c2848507031e0c9c45f818f0e06090445e8b2721962af245ec801117a2a8486848bd8bd2179c21388d3120a150c48347a3a1ce212c26988511fe21bac2ab85eb0bd2179c2f29057117a15cc25785090a0e063c19388bf04a21df43d18ab503ea234c120870291a717a42f385e511a6235486688d6917f27ac0dd8ac1009e05e4333869d15420c4245ec9eb055e086434488511096134c7f886eb0aae415c8738703117a28a42f285e90ae20f7c47f8b2e917b1bac53c85eb0bce0b0415b84af0a12141c0c781af118624041ab801b140d20f62f585e9057a0adc1078a79040e22fc41e84cb1179439e42584d310a23fc4375880110113fc640089eb037617a42f385e5056e0abc12482610a76165c2b88573083a0f7c10c8fbb16262ad47e7c04f11512146269884b10a243942f385e50a76165c20e8249100227ac0dd82c1057a0adc1578acd1fea013c0be86670d3a0c54550c36320d5262e4f585e90bca0adc15782610a763e5c2b948519096134c3758adb10a220044f585e90bca127424a906b131620740aa843515a215dc566842705ce23ba4c5d06b1096)) (q (ReplayFast.packedGroup 6 0x28a41ea86830f7e0314493452d89c6097c0c54265867617ac2f38805023a09bc12782bd056e0444087855910061fdc56d8b3b12e62cbc23087570a5a099410887f28677093c19d82710fad0cee127833b0faf0af415b81070ab22cbc56d8b3b0eae08442d5c4a3093a0f5c59b85410a861fc219dc4a3057a040419d45598bce1794088810f20a10cee19d8241094e12741af844904de093c16082bd056e06e43eb85ab0e0e191c82a820d049e04342f485e7100e156429c85371675201e2bb826f066a29cc0d0907d10e91f5e2f582bd056e14fc2a182170fae21fc27788c08faf13a427588748677112408b824f00a2415432286470c061c1c2d5853f0a82150c24a82af026a09bc18282410bd6129c24e82bd056e0cec037835b00d2024417582d5042e20e4464433b892a0abc09a824f0676125415781350bce1794251849d057a0adc088810f00d6414410883d7016628a43d5877d81e6266219dc05100e617ac251849d057a0adc033877d04220f5c19d88c88efb128c24e82bd056e08441eb875a8e4f415419d86030c89047625e811c8e0708e420386528c3f06ec430426f84822ccc12782410ed62cd2127c26f0482093c3eb8ab8849f04340fa849d0b0a125421a826f0aee0c1412084a70c3e2ad421390e50e06201c477877d09d2093c1ad82f920c5187e24e8585092a10d439389950efa168c086861f09be218c54a477d8bd617a42f3884c8eaf04342f485e711611c9e2bb84270c3e2a2a137c85b083a161415b82af02e215dc2138b2b04c21c0c0ae810d03ea237c3be804f060a0904253849d14262914137872706b60be44c8800b003e4112137c577084e1074182810d0bd21794251849d064e0c2c43282e50eae0f5c173826e90cb0904591832f15cd216e2c2880910b5144618a83630a220bba42dc5e90bca216c08e84bd12c10eae49d83aa90b705c42c282b7055e098442d48478df23e740bd84ef0b2120f600688f69017202c42380db0f1d15de2bb8305821a0c1241ac69105a115de2f585e50aee148426d8b1f09622a1c0ad82190a4a187c558810d0bd20adc15781f5163a15c45898acd04c20f7c17388df209915de0868a870c3e2ac40e889e3009607d40dd85e90bca127424a82b7055e2c745898acd0ed62c7c21a826104a21c0c0be81550cce15dc2b98fc107be12c41d8864105ce237a3b5c10d20510c662f585e520ed0b6e27190d6849717a42f282bd055e08942bb410d907a043412582db1561092e086883d0bca179c25684af0632166458f8b1d049617ac28f837d13c617a42b982190a4206ec0258acd04a222a218cc83d021a0c644328b1c86330adc1578261107a043416dc61f150d043618c84ad0bca12bc2f3859905b60434276c61f15390c6616d810d0c3e097c54e42db863213b4086861f05820af40b3858505b61c0a276c4ed021a12b42f585e50a4205fc371c10900dd0c66086861f112220d425788bf05d9043625685eb0bca14840dd851f06c612bc086876b009e0c6419388911216436416d87590d3e17f40be82490efa201c25f88ee86330c6412084ed0dc612ea426c95f097a256a341c2410d062cd2377c8b312590b6e41e8808821b090416082b70362129c41e849d048213b416d835b0dde043455a8ac121ca2024213824e85b70af415b82c1055e27fc1208ab90bd6179c25c86e314b206c455e821705b6082c55a83c31192233441cc4eb10f1093e2f3824f1256162439346ef84822ae42768327065e2a94371c2b7058209040d884b9095a17ac2f285210a3e20f425384a3093a1254036907f01260dfc17c83d705bd043625784ad0bce17942cb8599021a01ba276c4ad0bd6179429081bb0a3e0d8c25785e709da16643b586e304be26bc19a82af095a17942f5851f06c612bc29081bb09da1dac15b82bd0582179c2cc825f1fea165c124841d0bd20c3c34d8fb103fa08642b98abe8dc7090412f8ab889db090437186ef11a612e42768b31066a271a276c24109da27143eb8ab90db2012425685eb0bca14840dd851f06c6090486386670d3a0c542138b228faf090430f8a9089db234c25c85a3066a0abc15b82bd0582401412081b90bd6179c10b89a10416220c27688da8dc7090415b82c1037220f4253849d06be17ac2f482bd055e1f5c3718b3514ee273446a81a10c3e227444f816710711f5e12082b7058206e42f382bd109a22840b3861f0db11b8e41e8241094e12741af824f095a17ac2f285210376147c1b185870fae0c3c34a86550dc6235c4d746e384820adc16081b9107a129c24e835f0bd617a446b8a590db2227444f84cb0dc5235e2f284af0bd2187c4ca89350ae5235625685eb0bca14840dd851f06c6090459a8ac1139a066c48548d385820af415b82af11a60cd44db832f11a709045758331138922fe2f485e50946125415e82af07da08942b948bd8caa0542459c5e90bce24cc275889e9147005c3104891907a0904253849d05ae0d6a432c5e50bce12b425785990492165c20e883d0bd215c42b983df04322c4c7dd8acc90bf006c16748579f6207e2428c04f1f523eb2426c5eb0bd2179c4978857099624ca425c17f03612126862884c907b12b4862824b895e092a419c04b0115200636384f2820b047427481048ffb431441a47d589d222223e4c34b064114260d88068860b) (ReplayFast.packedGroup 6 0x17a618a85e79fd60ec22f2c23f2182160c2b190ec84af095c0c545db868e0bdc10945c989ca16ae0c685a782ae062414a823b0b0d1696272818a8b0f07ac13981848b030f241684577828e05042a1455f89d60b4a2a1c1c9012d13b602585fa897b063c27489d9008a26c40d484bc89d73f1c1d744bd94b62b4c0a38143009a2b2c02289b10c762b0c001806b14022b3c19383c1097a1a3434986c70cbe13cc260814e89d307340a38141012d12f60a38143158626c4169832700d512ae0e5815a894f174c2b844a38a42149c4a68156893b0cbc86c449589c20c8a226c23f0b05110e2068580866709142c1431988f60a642b785d8860b0d2486142c588360402053c6510d96029c09842c18836160a15ec1cb21b90ade1ab82e0853b0a7428f41ed80de01ac0f680bc855f08840ac406380c6259a147c063089909060318442842b018c80e421380c612aa0c2c0630589043610a82b10425018e031810d09c21614424414d832e0532086c063021a12c4862818511b907d60cb883c830b06140fa825100c6043425890c51591061608684b100c643141208b0100c6043425890c511ba04342588063218a061412082c1056e06c440e810d096217ac2f285210376018c3208377218a06140fa82b7055e05dc33086650da61bec14783270c9613d4130888f0b0e222a147c10d0962018c0c281f50bd60adc1578323083a164413087d511190436031810d09ba12ca137cfc10dc909960a9824f92420eba125c01b0abe0b420facb0f00c61374862418580c613943fe4105831e0622031c105049e018c52a411d8336431a082c0631472018c2f485e5148a27cc528853b0ae6092c3ab821907be23fc526406380c604742f485e7030a04144a9810d03e904760c2810504de0474031810d0bd617a4274894f03eb07d47ef4185823a018c137824f060a043425182bd0f463fb44cc81850bd617a42f387cd09d21f4a082c3df049e04141f08b2f04962caa082c24f07be0994137811d020a119c2bb83330656176c36587110b9109964b98971049717a42f2901a83eb128c24a86ea830b03cc514411d80c6093c182810d048217a4253849d05820af415b828f06b60c640d8811d0eb207d444c82f902de099441d411d894e1274120828f06b60c1408685e90bce128c24a811d05da0b8c1f6853b0f823f3208ec2bd060a129c24e8241051e0d6c16082f902de0adc031811d063206c40c282e71fb1061618282ef0bce1794125815720fe0614034424b84962a6218cc10d0a86093c276428f849e0adc160824104de018c2f585e9125a22cc0d884ed021a150a132c99902c229e208ec26f048217ac2f484a7093a0b0415b835f03721bba031c26500c60c64275876b09460af4080811d04ca018c25e8051049e179c24a82af07da2cac1138ad7144a169414785a70b9616ac3e380d91061172e3f080d90ef116ae12782710892415431f900b0b95169e147846701ce03842e787890ede1c3c13885578892155a2d2c4bd00a2018c132811d049e179c2d284670b56169c41280db0f6d16ae3ed80db0ee5169e12782710892415431f900b0b91169647387f50f6623fc3814319821a247418c85418a763fa218cc91d097a01440318265023a09bc12784a3093a0af415b8809165e0c6408a8a2915b609243ab8b3704220f5c2d583c30412169c7e285a520aa2084230863f0526402c2e744bd821a12f42a085439fd214ec48e45418482129c24e835f049e15dc4e6804900c62024132824f063204545978adb145209243e7867303f607f42a182191676407c59b44eb9012439408a44bd85820adc12081b500c6129c24e835f049e13ac36c84bc89d70904253849d06be09bc2bb810d066a234c4e189b305ca0b848198757139112f625182bd0202179c24e82b70fce22843ce8239080e194c29f85410a860f5c108887880c7018c2f385e5030b042c084905080c7093c2bb810900c6063c25e804f009a2b044f7877d030912f618c826f00c613ac277818f049e09945978a2909460af40809053060a15dc08685eb097a019441486830f7912f61278a2909460af40808305021a0904253849d00da0d6c2cd899903ea007c00580f30bde1834262803080c7093c1328adb1452414c08b82c1057a0adc15784bd00c61eec3df8a768f9f09bc12783050aee0434348895713321ac436d8af48f7f005c102890102a6197431585f701ba03423ddc24f0aee013c0268ac113de025c3bec1c9153912f612781090aee17a42f284bd009e013456089ef030a062c0e484b1117e15c459d44bd8632128c15e82650202093c514877d165e414c18282410bd6129c24e87bb06b601942cd899901e612f43d0477d84de093c182810d0bd613a43d1877d0f411eee137824f060a15dc08688150f3a1a0e06b80f3213226643588af48ab320543a4833b80f601e44854319849e179c251849d057a0adc5148b2f15b62cec3ab8b3704220f5c10483c311990996083855904ca0c141278a29092a0abc09a833b09460af4080831901e6266417c8241094e12747cd86828f2f02cc01e4319821a0c140fa85eb0bce0b0415e87cf0f76132c17c879702da074418c4683849e28a425182bd02020c14132833b021a17ac2f386b1133203cc25e87ce84cb099419d824f0482179c25384a3093a0af41ad85590202)))) (q (q (q (ReplayFast.packedGroup 6 0x174c21989488ffb12b44a98955129a250c3fe83bf19d227a448a47fd895a1ff420e8323064a0c9c1b987d119d233b4673868f040e168c36490a68ffb12b41d786a50d161f44193832106e633a467687fd19cd25564ec8915198d2526485894892a7328c6468cb1194a32d41df820704a207ec7e18673083a1a4419183270fa1252625784ad12920c8a4a7c51d0af1095e0c78900834b069412b494d86a221740d486e2869f0d3c109426f84de152a4a5cc71079233ea4a4c34f10c125161b990c892870b1c64a8373219212ea4a0c3bf078231d2499c41d126524ee1b983210ed71dac192493586e61f32499c327064524be06a8f9f022e063c03741c3864e0bc481a41a38346070c0c44903889e240a48ac3730edd243e35583ae814f04fc05348d5827a243a361c13f0d85155e133855684db111c136443988c210e2064c01b0191176e17a85da8b5716ac0ad4061808e01821c6c397071902b60f080ac851b0a3448a48b3802623523f3c3490fcd20c600489548b9317240ad416b89ae22ca0b4c16b057205a23e9c4df106108f611e81008ca7194c37746898a763f72253c53b094d188e2248622852f0a5c34442c189ca0c8a14fc29f0fa5091e12382c0856f12dc15b42c5848e0b12496c4e5031924ae20c90be924f003c17982d0923b00f4297c2430201095e2718256871b126c250839905c20b7c25c83d6815b0e54056838d0a5d246e0e2815a83cb079414b815503a5245e26988908bf3081c2fc83ac916f174c2cf482b860200f23b3c147028220ac3b38079116d21361bb884c922b0364116821e92230ddc192452f83c214ba361c1e1072a1b0a487c4071fa1242e26b8351064524260a081430229221e0158886920f00942fb49058d32431a47ac1cb02ad179e2f3831291df063c0c541b582820ad4254849f057e0d7c0da881491cf06ec04b48df89c6167246ec4a9057e14d246dc677043d23661a587c906461f1c10a82e08a130afc15a8143028e14223e6c2eb05de0bc41ef87cc91af235c69783c11ca5235e1df83c31a4923560ca814e91a711c41f548c189be148a45fc4e506410f3e1e783d1042522ce1a483229163065c382817a9143137c0e6818c913f0bb41cc82ee913b3f240a9427784ee0832448c53721d9223e02790a0911b18cc20782a90201222e1a5831e91071a4c35780030782216c18682d290cf0814432c15303f6063c124818a90c31384839485b87820eba426c4dd06492126314865a8fcf0c1423983228a0314e425a8fe884cb127c24b8501086a09943ed84e3039a435a3edc147028202641be87da84cb127c24b8501086a051c0a184a90fea14b4422806b03520d6c28087f5093e125c3f384350a5a12f40c784e3083a212402689cf13a609941e186e113d121265058a6304ca0f0c3708b16908b2114022804d137d21164f08049133520f60a181450f3203143f24829828e050440185430fe50996001820504c914062808373105120ee4ce8045139d20a62808317104a0ddc03f4825828e050c0354501828e050404c85008fe72aa402389b88a0320a44128321064e1f9c15d814702860ad415f82ad1076011428089ab150218ec53f909b11da27ea280c4a9057e1fcc19088310396140241dc4a9057e275441881cb0a6a14062808188907309240fd48318396148a414c14702860ad415f873921921422412c14702860ad415f84d709ca0c6c4048739036201c239cc739135a012c4cd481d9346011c51a480d894a125c254849f13ba012c551477d80061df23fec2070fef168c3564739808e01144eb41b7828e05040a18145036d01fe4dc804513bd01de0a3814100fe020403b87388b9701144ec41b78b96014c0db47e78fce1fdc4018afc8fef1fdc02289e48fef1ff43fb4809828e050404c4807828e051401d409d828e05040e683770139200e0a3814106ea02623fec143028e200c034818f00d60c9c3fe8145000629a4567880702a6197434882cf05e200f2403c205141d20162d183c904161532401c7e715fa0dcc0a381430c761294254830705d51ff63f38147028618ec57247f785760ad415f82ad21511fd63fa804f009a275a3facaaf00962782382c0030e0a07ea3f3c7e7162201344f247f3839614d429147e789d22c440278ab28fb71f6c55447e18fc2013c02389be8fc326b40248aae8fb7013c57b429388da0a4c09847d786ee02623d8c28505490326345865505a203240a8479186c602623c4c141028a203406c87908ebf051c0a288450f6200a43af473b85760afc0b34723873a1e220dbc73b01b21c8a0d9c1b3056606da1f8c0410076102c1d2821287df0fc424883ee865b12a4252830086530ca419686be8fab08ec80647d3890604d23e7c41108120bb23e6c3ad1f8e0b423e3c3750641149617785230a4a136c18c47c1a012427429a47bf89c240023dec4dd06ee0c823ddc62d0d251ede1d280bc8f6708f40ac45c3889e170a3d1c4170ae11e260f3809301751df61df855e8ef30a642ec47738a3e07a629381e90a691dbe27283211fc61dae17582ef0bd711c42f547598b4615323abc42720491c0e26f81888247115409146ef83a2056a375c4510425183e30786928dbf0d2443346d981e600c2341c4270bd1194e0e484df0b4f169c36f464b831a09cc0c4464189be062a2f5c40b051d) (ReplayFast.packedGroup 6 0x3f3e7728ccf0b4e3a7a7e6cdcd1b76169c6404fc78c4e19b27e2c04b1f2d06e625681b89f6b368c2d38c7a8c970f043254fa987820efc6cb4f9b983e2fb42d38c1c9f2f12b482e85fb064e1abc84b8322990b3ed40fd4b8b840e26425b3c5d30396128a59dc207040a355259bcd430b4e31d259ace8d034230ba564c1cb031206340ad8157052a2b2241ac83516552cce1e084ad1626257c349885b12661f42325c3bf1aa906e60e5864b0312055c0f581b89663063c0508068965f006c00c8d1e9657081c58c4b27a0ba17d432e83270c5224ba591c43306492a8600b820502a120ae0068aa0834712b40d1834f039605140a384a510562b4258fc1970cba199c378c6f11f552c76333817a963319743398ac49627005c4acc4ad0cbe25624b2c35112c92c3e1048fc29613005c582c20511392c0600b820513212bee1058fa09433005c1028a1895eb19cc32e84ad15df005c433434f869e072c575c15b0476055a573c09b03de2b42545c01915152b8e0ac90ad02ad2b7e110815a95b712b43b9485981e2034a2d3c577095a07260e485a710b12b5e32f867515892b561df855e95a3055c0ad823b02dd2b365c584b717252b26110858689df0efc2774abf99ca32545648abe8b530bcc0b085a8933300f401d82f102ba16a2279c4f3099a3eaa400c9990b52217c26088009593331c25c8cd5096a339c5648c6c9333131c25f8fab133213ca564c01b095a08141e08ac910b61074191832705a61a4c32f867502a6219c0cb8cba95930814352895f0caa286465d4ac5895a2192560c5d3094e15442cb4911895a2afc0598ac1158a2442558c01704160f0c55848499092034a562c31702220262560c323021601aa55fc4ad192a33a46368ce512ca0af41a58cd4957b0af466c4ab99242228a55ac01701e6082c1e181611563034c42488a2804f009c069452f816614ba552c3c91f2114be3cb852f007d078e05981e30e191eee00b820b0792034c3dd87d0900320043464aa1803e2a767d189508c1f0f04018c01b02c2007c07982f3124e183c0184a99801a005c5b34a95896a07a625685d303d23f6a4b2c3c3002e0c8c20e8965075d2a461df83c11afd2a2e1e08a78950f249c00f8a2095070f042af4a7986ee157e256832506421074193855e94e710241ea4a6f891e12641f54a6b830a40bc25283ea86b30d641094925924a0bba532c66d03f1298632e88f98d221a7447c885e94b71a447e08a59a1260b421a2c34504260da41904a55865e4212528ccf3077e33ba526c37106890af608682bc948b0cbc81a424b85e605841254a398286051c03443db82ba0f6a514c19711ed268600d89a08c43109c3fb429d895a13f4310829d0a4528962d1859093331b1c32c494b895e266215ec94b0579284e1a980b700d9283684081fa940f12b449d4a0399d20efc67249ff839e056a4fdc219115527ce25689b6869f12b432581cb0346056c0c6829503090d161a2834e93df056c4b58156929725044a549eb85fa0bb24f4c1f901c2034a4f1c4ad039e056c14c85269047208c0c249dd891e12441ee49d5893612841ee48b98ba6165a411c22102ca056240fc4af095a147c27c85968f531a4c16845e59172207c06d87a88baf12bc256851f09f216622bcc4af095a12442eb85790bca15c23d6c9cd104603643d649cd81ce03843c149c98f56036c41049c781fe1eaa14dc29b026914c61b685310a4926560c78995031527160a889af90ae196a4b8c44f0b7d192e0e5864a8c4306b40d58184857b188415e89af12e2254a2d2c18f049216924b8ccfb00360b1c63883d9041633f44b882d104961a3c26286c90a9526f632f867512cd26de0e585aa935f26dc4a9801b058e0f6463a8ccf040a340c4b889af05a125c617884c709860bb441f88cb06670f9c199476580364224197869312e21d924dbc2c70976254c00d89b7137a1a4c347865f0d92270e0a884c50a9526f64db801b0fa20b4419382f105da0bac1ef850d0d4a0eb2286c6550d8a05440a9854d02ba063c2d081570a3214324dbc207041631aa4d9c20712cd26be349824b12e319d44b849a9849221724d0c6550d161b140a882d1099e152a15ec2bd19c9258e4b1854c9333174c2b9499584923eca4c8c65d131719cc4b3c97102a113be103801b075a17e435286550d16054c27787d0857b18844a9896718da33a416384bb0416006c6718c85057a32ec02789730cda1a9400383ad01d207e46634973803619543459041114525c60ae90b103f1259e3108953058e12ec1a8890b083a33a4636801b10b6259635286270caa24be105892e92c3045c037495f895a256e35286af0caa256633a886692a7254c64b8c9918ca006464e82c718f612ec15e8c8f009e256433686a5000e0eb407489691921256600c868b0d8a0b44261854b041232424a9c4ad13a624ec64a48b185f60baa3fec44b08a20c8a310ccb30ffa22c43108c8c92871a4c4a1494f929e0bba310ccad12a618824aac57b094d188600d8cab196232a431089430d1e3efc25683af084e0bb465a8689094e105c2f2462180360f7c1d686a50caa1a2c16884c70c42319a4a9c3bf1961252610381510caa19b47d94943a16a0b4245ec30d075d0f6e45e866c87b30f6c24c83d891630b1c25d47fd8ffa32b244ec251032e227445847fd8ffa)) (q (ReplayFast.packedGroup 6 0x1144d08006839b068c0e650c58036005472c8e5d129a309234bc4ad0d2e431425a8eb8a18b068c6be50a38dce2a5616884c38986152a46fc3c116663e5c0228c24911f397c5998f268de339745998f248d2f0efc6938d5d213a2caa0e6cd5d1a4e35f425a8d7f1522081c85141a38d2e43140d186db0d1a198c19783c10032073427382c70de2223c7d6849d003e109c1b18e971d462e7417582fb1d422a5425d46f18d2e237c0e68e828d2f068c19790c50db61a34349865f1f3a237c1e081cd0de21a5c0d190c50db61a340e688df1f3a1a4c32f86f121ce2b9c65b46f19dbe38f402781970de1068e87381cd034633248628f210782006444f43ab87560c3a46fc1cd218a068c87388dea1df338c2d38eb291bf43bc19786db0d1a1a3c3638fbf10b6107421388df1e5643c60878cd2a1df3c840878cc8a1cf43bc87381cd218a068c0108019078242fc872d0e51dc1208e0e38822a1df431401081a3039a439427382c703723a62873c1a309ce0b1c87381b90042068c86290e51cb22b7c77a50e78042068c8628eb321cb013484c50dd86ee331a545ca7919d1068e0d184e7058e12b460390c50346073476f8e3d21ba2a2c66350dd95be3a5a850c9b1097a28e20d1c1a3214243120d1c1cd0345435e1e0909d0dca20120d1c4e7058e068c74b50d5895a29ea868c4ad143a1dac63a50c5839a431469150cb95ce3242862c1cd2196431419790c11a9113ce345885f0da6195427950c5a196006c19790c52156073486150cd816601aa865d0c5039a357c2568a01127543160e68d5ca187043c6354b31858e139c6034ac1858e12b4603496f857a2fc22e1c3731abd073627385c3065e073400c83c10db623b44f4868d0d1e0f7c10286c71f7e216c20e842712de0b1c25d8ac1215640ec0278e1515ce323a560c4af095a39845608e6292df0cbc46f8e63215632842d38e2691bf12bc12f852d11be063c4b7489f86fa1f3234bc04f2075073686290c3039a170c69090cb000200548698bfd1a3e34c4197869715ce319234bc4e7009e27d425687fd219a0c4c49c86970d361a7c1ef86151f6217f4177889f06c60de4109812121a206ec0458b3102f14346251815b0ba6086480c8d32a19b013c4fa84af095a10742138d330ba6128c2cf81c50492018c0b28ae2a197170c861832f215631945738d1ea18b170c19790c3003642ac86081cd18d234d4573c37d03a2247c573809b86fa074448f809b006e0baa861c1cd0b860cbc6938d4d2183065c400506d81ce07f20e6c1cd0036139c83641cd839a170c19783092156139c16381b9021e319a0e6c5c30612139c16381b91a75043e45081cd06fa043c04f50ab809a42aa4f4c01911da0b4c349862d0cea27a2526c325149a0c8a851c4ad213a264253dc8030ed51ea61ba88030edd170e27385c300320f0453d87a91cb21f341be8c970042428c71790bf89da42d6357869314b1428e531834f1c391ea62e18a7b078200643d490a31dea40be81790b18782006452d50a3840a065c50c89010cba18ac7e0895f81a603841d647a9840a0f0400c8af50f52257c315869105e20eb406a80d30fa20f7c1f083e301c20cdc1768fa592022a0e57c826c94f7006454183731f4a29ec00c8a831c5a428c856c3771929428e1e080191f893e9653d8fa51c36428600c837315053e9600c8a8306e63e9253dc3c1003212b4599909d0cba2c0450c8e8714f624ea7e2c0211f8942763488fc112671f4449983ae83730d3c85181b8a1370d3c1b982bf0f821f4a7d2c4e7058e068a538ca711275301e1b9893b0642127c254850906c12b7e0cb8fe083470d3c0dc84a90345170e2e18d29141635e42738d8b1a7a0d3c6a7819710020ce46038fe118de0df40e8891f01363e9456f81ef02dd3f8600d80210096001c2f886551f3a1bc22e1c5c3095a349c4fa893a957f008427645c389ce0b1c25d8abf0f8e156e7f08433095a281c15f82b50576288c3e085c3041a0dcc28f855b0aca0bba7f0cabf095a3f8255fc01b095a427420e84331b06426c1938339064230148508377157d428650484e7004242846a6834f1a7542860258251108e17c284ec4ad06460c9c84dca0909ce200469d8197069e353284bca1d127527ae1f382ec8ffb0f9c4f547c7895a1ff43e783d48ed71f1c1ba876a9a4b34b425b8d24a12712d479b50819ac612d46b2507f87860eba83ec0190792417283bcb11069e3afa836cd1f13ea0d3a835c2091419418e193870ca0b317dc595505791fa2402829ceab096a3ab21a7c34f03711c0646d8700a09b399c25a8e68a09709440be504587923ecc820c9a10cd9034609d813d01a1231628688c4a07334b425a8d2ea05f2c047444835879220d2810cfc11321220e4ac8af5110617da80fcd89096a361a3d4c01b07822c4c3d44e7789ce0b1c614c53f0975308e61184b71851394e7ee8c229ca3394425a84b71ca5394672884b91ced3f4600a8fd0a03b066c0bd500d9ce212d473750099ce212e47274ffb879226827face09096a382a7f8cd91096a363a57dc01715f53e460098047032a3e827adcf91096a12dc7ad4f919eb212e47c84feb8caa2a827efcfdf1aa1015600d820b0792035402a82d29fbf31c42d38d3e9b5336a425c8db290c30d1c4304fdd802600446924fd984163cfa7e8c01917f9) (ReplayFast.packedGroup 6 0x2dc25a83c11a85041e1d680e903f102b605b84b5011602b4027804d0092041c0a48f9b12a6169c5738e2c8293013c02681070092001400181490346197433981e313661bd20f1c5ff1322331c2d38ede8347000c3488fc1117a0b4a0a4c1071f9e052485a86d5040635520a4c1e31df5041e1df83c1166e192a056c0b7096a022c16380ad0036005400c90d311ae349c5fe8d3120760c9c69387fd13ea041c1d786a90cc60c541b182ef05d60fa417d8213024201ac0378037055e0a72083c9f5083a109c0948d32815b02dc25a82c7015a235c0a48107216a17ec01090cb016e12d416388d7216a17ec00f80210cea18b43e6808b03460c9c19881cd13ea31945af8bfd01660dbc1bd8d3100d61ff421ec1210425068e05b84b5058e235c3784107829202dc25a82c7015a235c08683d90116068c6938e3d04122a1c4f48b8d064e0cc4612855f0042254c059870d00d6140c0858109020e233446388bb087a20822afc5fb09f71a4c8514149816e12d416380ad11ae397c85a85fb00422b9c64e40ad8abe052405b84b5011613ec00f80ad216a197c33a857913661bc419886f595ce25ba378d03b011515e62bc8bbf0136333a2bcc5790dab42c4580457995ce31d2101c171166e2c4c7e740ad811602dc0a484fb003e157c25a810d058e0f640d185790bfe1b5419383310406331c6208bb701661c343ad84fd015a2322101c3270bfe26447e083af075a0c2c074820314c91b562ff82d30daa1a4406f89910f7635722bccd7f1e4e0814580862b1f8217dc06980df0759157e0a480b70116008427dc5fb0bee001c27d905c807f247401f44fb864e1abc16384b507b242d41d7830b040635fc5808f26840712d408685ff1189078e6bf88831e4d052605b84b50346223c0a48ae71281052604580b7096a0efc1e081a3111e42040f1864b143a00847f090ab0bee17bc0c78195064e0b244c8860d181a01b40a48d9d00de0284090802f16e21ff4509821307d215e20f1ca1d13e502de1638c29034602dc00d80192071073610485b4816f073405b808b034613ec3e690b50c5a19d41018171009e40ec2fd83270662007c0f186f10b6a08142af45b581a603740fc41e398e6302c5b781e301661db2101c1cd09f642d43e680b70346080c85885b50de30df466645b58b6a38cc5808e8c8b6b2c4c2afc37d1935080e63982031aa513ee0e680b703460f046398ae71a81080e2d38d40839b068c72e8f25034635f444780b719ce022c10289e9064e0cc462881cd003e3adc5e98991016618ac035811701a907360d18d7d0116073444185f7009e3be2100c5fb216902de100808b009a00840d185fb0bee17bc85a860d077e0f048408d2d142e080c6a990851a820c9c19882c913221bd46cc8c0b031e0524036806f014204840178b6f0ffa02dc10983b987d20de4177420381160c240d182c703723502100c1a3011601340108e5d0bee07360d18d7d1e4a2c0475b408d88660c8a045c1cd0116006c00c808d1a5104a625784ad0ba6207c2cb837906da16d410941278382208a046c01500360b1c256808d0a7e12ec4a289a7127502360d184ad024e04a425a894d1855022e0e681a301160234100904d192e0efc44f4201839a022c04682030402227a101c1a319e2332425a8a5119e642d4103865f0cea05440fc815d0432056465540a7840e2b5a046c08d03460efc1e090d518e612d4868408b839a068c010808b014e080c8268e2f077e42fa101c201004242fc770902f1a9d08060d183bf0782407a093cac1096a29c2053c1cd011a022c0e68ac1096a0f041df84ad212d022e04581a3014e41341df81cd216a19d473380211c7e17ec0228c271a5221741048838814f049c0458021039a068c16390b50c5a197c33a85fb008a080425a820321622c4c1ec810d0dca3cc4621820b114624bc2a584fb014d080e6af8ac5040e407a100cf2f12b2361a093c08b03460efc2568127096a2c5c4db8ec2824f2c541a78ec0811707340458127011904a62568a6d1275049e0d182c7078234b425a88d681170734045808c814f132c464408d86e6157a045c1cd0de212d44a683b9076a0f041df8d650042350c50d8a1d143e30342e4876f008a06ec1b185f10bee185c4c8808d011608041018129024e029405382a48de30f040e681a3095a285c49d41cd83460734378801b002a003c72c8e5d184a2e3425a89108de307343788e591e42068c7b684b51ede0efc10389a10cda1a940fc83ad1d6603844c8862b01a635e2378c6f10346259425a8a8b15aa437437881a312ca12d45458ad5215a12b484e82070cba1b944e1496594f2339a0e6c1cd11bf006c00c8d26839b00840e681a311be3db472c8ef51e4212d40258f6f000e0efc10389a091bf1bc446f84b5004212b47cb8fc5008a38b477d8d4d12ca30ea46fc1a31f8a3be2378c1a3111d07360d190c5039a1bc4877488f87822a4425a8d7c8de3223c3788b33192a169c70d46f191be1bc4447ccc70b4e3a5a378c6f1096a349c256909d1656223c67446f183461bc246fc3bf03461bc425a8a03111f169c75c46f199ce169c75b469792e6001a0e6c021034643140e68f6d1e42396425a8f6f077e081c82c89a1008a19b462689a91f65073601081a30de2073434b46f187821bc425a894d111e237c71e8c410416))) (q (q (ReplayFast.packedGroup 6 0x19d44b481fb0a960154853862d01aa034c11c828304d20944380862284d31b1c1ac86750de225a410481fb050642c437290a70782006431680d5089209a43e683630b4619e419780a72076094c024867b0c8e415233cc6f10d8e42c437283590cea25a41e0801904321f3402a8209214e168c1e0854b0af60dcc703894b1c091626124844904d2177c2568171031a043433c82530b12147446746798cf619e483886470cfe03e482a80a900a21c8c3ad46f18d8e0f0400c80550e1a1c1c6d880550de21f341b1832f014e40ec026837d18fd1c1e02a870d0d8e1c1c1e080551b620cbc81d804d1f691c3625a8db28e0f0154378c4ad06a636b2363c0551b5d140e00c885d035209240fd86730c561a4406a850305a516b600c83c1126913ee50c8e8888df09240fe435980320f0485a4353945624ea045c1bb1065015602a808b06a611bc1ac84fb1c3d14be56d81e908f60fb2286c363123113ee045805509f62b9c64c44fb80aa022c720850d09f634aa286c021009e0154045900d14aa006469544fb80320f241048abf09f511be237808b00aa387a237c46f01160154718446f80aa022c2568a69136d0d661a98055011612b4534893b1cc90d4e04580551cb50cf61a98358851b157c58f42038bee2c9a056c19702f1029e24e8fa721110156053808b00aa3c8c25680ad1dc6012c0278202815b022c02a8acf13e63a6a053c08b00aa358405680a700423c8c74d8ae7199509c6059852f00d60bec21e40a78792082c00d85f7000e3e8482e865d0c4e0c9c06a892f00ba311202ac0ad014e1b1c29f808b058e1bc438680550eca3a2c86a804f1d7d015600d80ad0f2e1b9c10389910d2218ac045876d014e1b1c378870d0a7e0b1c3b290d50f761f1c1e480d100aa035406987d105a215342238405064e0bc41c585df04e20bb4175905507be0d8c286863f0c8a191c427866d0cee1a8c383868503f607e4146833d0b5a10942c4846e8f8f36140278fde8f773e1c0278f088e1b013402584ad0e191bc605686f1014e081c29f808b058e1eec69f8e8b079204341ec89a10cda07ec0fc8251043203747668ecf0f560b144a547bb815a1bc401080a70d8e081c00d808b132218ac40086f48f2f197c33a89b28deb2b9c63846f1840e006c04585f7000e26447fd8d3e8d8f1b1c378853f01163bdc023804f1af6313c7b583c9122200c45e846f1840e006c0458eb5132235ec31587c70bed1b1e103801b0116008437885f713223ad2053c7bb015a1db4363801b015a2cac31580a70d2605c4103853f01160b1c7ef883507920bc406980f101e6200482c80550dea169c5d187971869200600d82070f8f0f2482085b48d8f006c0109059009a0114053869301161b1c6c28f8718b20f2442e81a90fa20c9c37146c78036008436390588f7702b43b6808b0036029c37382070a7e0b1c2568f75021a0f646bd8835079226842a5866d099207ec464824909fa062a3b6ce7701591dae1e48d508ecb1bd40238cbe8e1b2acc49d8f008deb2af45fb46f180963bda363c4ad0ab517fe10281fb15c619b40ae8fea8af30584550455f865e23e22adc93b06e609941924503864e2582263c5f7160112ee1b982ee86f70fa414ec37b05dd078e1788912816f197455040ad816e02b40458eb51d9612d4764832f03c643040ceccad021e3a2a056c0b7011602b414e819d096a2b9c67d419d816e02b414e808b0976067479b8ccb065e169c8608ee2833b022c0ce83c795ce33e20cecb010c56006c10280d10d3a1a44197876510be20041e382f1098e12fc0cf819d05d62a841b186590cb60c3c3638fb109e207e40fd85df0b16087410d90b28977363c7ef832f21810a7600d808b004201342fb81e31fe22c048498f3883c7006c19790aa815b006c04580ad053a013c0f1834f804217da05bc0b7011612b475f8eb504032a2449d40b7816e006c04582c709761f1c6c28f2d16020804010834f0bed02de04580b7069e080425dc01b095a3ddc6bd8f231ed60a7425a82051eea22748608f7b064e02321a7c08b0096011414e834f096a3e24785894d18b50d3e04582c7095a0d3c6038f00869f426c83b429d9eee2bf477b84b5069d02de00d808b016e008410081e284072b3c796876b1995080657384ad19de279449d41e39eee35ec7918ce5096a169c7ba8ef70293065c82b40b78036022c2fb80b709ce12d47f88b011e7102de045801b0bee02b416384ad097602dc567893b1e5902de045801b0bee02b45808d8f0ab63612056cd7b16023c8a045c0ad0032022c10140ad816e0efc0458149015a386c44f8c8c816f02dc25a808b015a388a045c08b03c60efc10081a30092013c0a480ad016e12d41df801b053a42d43e682af014e043c4b742af86fa328a14ece9716563a1a100c1e3077e006c0a480ad020e3a5c44f8ca4820f0efc00d8207134219b43528107000d078e05680b7096a022c0f1804f1d72350c74f8e8f21622bd20f1c1e30782006c05680b7096a3ae474f90b50402081431686750b69078e05680b7096a350a0a4c1e300320524101c0ad1a3d078e0f183bf0292022c0268021015a080470d41e3829202b405b84b51c450526045804d004202b400d85fb000e05241df90b51342081c74b41498042022c026801b029217ec05680b7096a42d475c4149815a) (ReplayFast.packedGroup 6 0x37a42a08de684a7067c0bb8359037205dc00d865f0cea137c433419f82ee0f040cf8ddf065e40ec0278dcc833f06e40bb82050782006c1ac862d0cbe19d40698a1902a607e40fd8dd3033e0a0c197885f0dae094c476845d0cf60fec33e83e489eb06e436a817782ee34dc0bb8d0d0372006c27a861b1a92072463580211192070c6af461b9a1a06e43dd8adf1abe29ec63544f582ee13d46b044ef8956072c441828d0ad62374290417789de05dc0dc801b0e46361430d87a9119a31c230dc1770e46361430d8b308e4713bc0bb87231aa223240878c7091930cbc0dc801b21551c8e0dc87bb1a7d186e26f81771aa205dc69f861b037113be0bb8d14851b220c39184aa82ef13d40bb828d1b1606e400d8d1b14f6233463b428d9a8a01542598d1b0372006c197885f1b4214e41468d57039242ac63b417782ee015425985370a7606e4464885f09de233c1df82070b46427437290a6919f015425985370372006c6aa893500aa12cc29b8d190f5206e400d8941119b00840e144ef9a7a36241df84ee9193367c1df84ef1a8d05de0dc819700aa12cc29b853b00360a3446488cd213a197433381531f56081c0ae8d9f1a86055c12881bb02ed233602a84b30a6e0efc6a18a7b12823f8468c48c99b1a3624103889c851b06e4197804f051a425481d485f884e1b5a30dc61b0f77013c146476586fa31ba277c1b90036081c27789bd07be250a27ac4f50eca137c26e8d4e8ecb1b5c21384df09b6356236bc32f0372006c36b8363061e1a5434d868b1f7e0b3c84883b08daf0bac17782f107be2ab442f44f58372006c0b884f50f9a0d8c053861b1a7a0dd43b290b489eb0ecc1df84f50c36137469e461b837213746898adf15ce31ba27ac1b9032e12c400d8055065e013c14688f91a86197436b815305a613d2286c61b0d5d06e60dc850d0b5a1eec0dc48c5993e2afc6da476d858e139c26e8c0683db11540f647659a1234d455f8c668ebb003c54347079416220a36dcacb11051a3e027804d19450eae1e0875c837306e41d58d068d1b136c81b43ab837214341e083ab065e20e481d837d009a31ea1d5cdad0373143402a82c703720eac197868d1a46347c383809b18ca013481d83bf1a421d9469984270eda24e410c88d71a620f7c0ad8537129d1a360dc84e7058e347c44181cb09be0afc24f84a9056a050c0a3818906b624c21d5cd29037314341e0889f065e1b6c346868f0cc63efc1d58427037220e481d804f009a0df464741b9878201547f284b1207601340dc81c9117b274c441489f8032298c70e88831c5e20e41be8c97111f2afc1ac48838396137c2d54707858e34845af907b0e0d20e600c83c10f9920d61b984dd0c460bbc25982ad057e125c252880303a60fb42b4852690470efc3e64801824207b23b6c42704a21db23e3d0f11dcd09c61bd87fd04e11eee18486c68edb07f47dd867307be1a7486782ee8ecb136c81484b30a7239f23aec20913d1080626e82008eb3188c0e18803004227920e1c37309ba156c17581c306411c8e15682bb044d1c3610487588e0f007c02790848d8f27d43118d288a1b34ac363850c8db3007c36c450d80321432380c04f009a32fa292c37d03a2149437746f19d7e043c1978dc3215632b2286ce651c3e0cbc5738c990cf20134842449d9d163afc24e832f0a1907262bb81c88d8f29a431146799b5e008464c462389ba24ea2abc05520510b4e2d081ff0ab906e671385411c49015602a81b91a2201540dc82d31bee0f046ee8df9096a36ac6fd8205134219b435281f91f660eb410c83df0aae37441288dff0d1237f22abc1b900aa37741698df91b5608146fb83c100322c6459985030d2237d460a83310fa10b4e1698055037237dc1e084ad1bba155c6e88a19218219741978589a13a37d22abc20500aa06e46fb801916322ccc34886db1be90b4e02a81b91b55076e1048e5e837301540dc8d0d037201540ed8ddf095a28dc49d41db83b606e402a8de107820b4c6f184b51bca082c4d090b10d4a1b9442d83ad0a96109c1ef8de70af6129c6f441db837201542ab81db1bbd155e0dc80550aae013c0268fcc8aaf06e402a8de1065e0f0481d43338cbe0d62101c3c90036080a169c1b900aa369a0edc1b900aa16b46f041b980aa076c68a82d3003606e468b84b51a320efc85a87971a1106e627382d300aa076c25682c70372342c860832f180e344a0dcc4e700aa076c163833303723422199c1db00aa27c450342d380aa076c68342698aae408a0edc269040a0b4c1ac867503f607e4141865f154200640a981db078218b4069822d01aa099c06886d500aa28cc46d867e85a709a41028623079201544d0866d03f208647d9853f05a637541288e0f1b86383434481590666252a169c62304d20f2410280550b1238244d0866d1f66092429f810d003212b441a8b2b12b2140c0c6818b05e20bcc31586910dce13f417580d501a60b4c2a5872301e2132401e875d00b22d02311c0551fea162613480550b12380419790c11baa01542c48e0109ce09a41028019058e2c642af804d021e06e463e458980aa12b4224ca41127509a602a86c7078200643e686f10a7e082485886e5214e0b1c1ec83590c5a035406980d10cea07ec2a5823912d20a0c20385891b4a1b1c378820921621b9400c83c106b2)) (q (ReplayFast.packedGroup 6 0x1b546da425389aa40da0dcc01b077e1e5c85a419d9a36041e0dc8107003206743ac81070b5a0676129819d1d7e041c129819d00aa029c7c381c71f1a399400c8b1104e2220c7804271840a2c4412882fb03f6012c023866d19de316432a867b154205845eb419d84a60d341ed855f1c3e06e40838019040a162c138804d0339162e2c584d91d1509c600c85f711f2255c010832706622e8c5448c3504e232b22c5c65d0ce6054c0fd818f0492062c745455f87b60d341298e1f020e01540e38917040a3b3c12890451d95155e26c889087b7094c1ed8557009a157a2abc25307b606e408380190aae2c042fb80210abf2b9c65f89e51105155e53488831c610f6e1a6804f00aa071c12981070372245c573801907b609442ab820505f5155e738867920d50f6e00c8e751f2a33fc1e480210d2d0d3612980a71d92029c1298055069a157c784434d820e006405382531cde081402782fb04a6029c02a90291f250bee1288ae307b607ea157c1fb0ce619b434886c51529094e08381b9055e0bec44f83c1003208141ac89e90c5a197c19380d502a6017412942fb855e041c0dc86d5113d0b2e7e0885a855f155c08381b905f6134c1a682af059510f601180f3138d0abe026804f003220e41ac837d055e197c33a886719190b2e1a6891705950d3636a8ae7069a013c026843c869b0f0400c834d00421274650443d917a323a1a6c01904d50bee05382fb087a013c026834c887b0f0400c80a7093a3b521a6ce8d021e32ba17dc019014e015436a855f1cf638cc213804f0cfa162c0108b930136326a165c3c100320d6424e862d0cea17ec0e68ed884d717ec1ac410784d6041c507862283831ff43b7837106d20702135c10704d6006c695426b820e09ac6a88107141e220c69f426b820e01540538d8f038e36546c28251009e34fc571815d04d636444a48d2a84d7041c05389171b1d07062e481c10562049a083c1070036169413582cb21a61ff44fa834c8597041c13585ab00aa12cc00d85a521a60054001853b05960d8c69987571a510b2e3fe805509660bac17782f105f60f7c1f48569075a149c35486a503763e7434582cb064e2ff435a8a39087a01ba35ac18f035205e469045ab820e006c02a826b096614dc16388d6893b12743e6434d869a0bac177832506420fa4147410784d6041c0dc434d86d20dc4109834d085a0c8a083c1070adb29ec0e186230042273a083c055096614ec29b86f10ada041c2d586b50dad041e38387231b12041c3634723884e19f2383c0210e0d19f62fd867c8e0f31d40838c648adb14dc1be88690f9a15b41df86ef1a851bc66cf83bf0f9a289c311837d1b1a31e402681071a651b5e69e804d18cd1ad63838883009a273a2d5c5ab1a9e192c02687cd06fa31a22d5c04f009636243b2882284d709ac00d85aa8cfb412434f893c84d706e4269826a8cf70dec3fe833d04e109ae2d580a7142a285c31184db09be361c6cd8d53084e013c1288d4115ce2b8c639815d00422afc7f085f7210a1abc37f865d0cce19cc1d7859102a209ac0be45ab89a616960538d2c8b17007c824908b07be2492281c3bf14b111260278251210509ae13581fc837306e400d80191a0d080621382511fa506e60dc80a71c12134c10084491c0108060dc8d151b8606e402a80a71c12080426988911c160f2410384b3137a1a4c37387d105a21534193833105e2168460b82ed0a1e140c2b68dd5031e013c47b44f58d6a0f920dcc05509ea12cc29b853b037208020bac1750bf506e633d85ab0b1608141ac8675137a06e42d2458b9a1234641df8207213a26f433986e50d5e07ec853858b075d19ee2d5867b040a0d6433a89bd02ee16962d281fa8cf734246898d19084e0efc1039021075d16ae6e58d1d040a26f41ac44f58402134c27a45a584a236e227ac0a71a2e08141ac89bd1b8913be213804f1ff2216a1a9c04f0629071e29d8ffc8383135c10985ab069a07040e382c1030a113c0d3850e840308042ab8da306a60154259853709ea36bc683835909de369227aca2b110513be33a85fd1b6e09440fd81fd04120864701815b009e421a24ec42706c64092100c0a709a636c20f1c84902a1067e10587f682ef197c33a8864814f029c0cf8177040106e632f867502a616940fd419f814e01540cf8fe709ca139c277419f8eda029a0bbc0a70b5a05da053c0a7033e078c79688c919963a6c08781b90f763b8a167c9af1541078e0bb81b9014e006c273805503c60b3c780855f1d7d0b3e102889d1f1a40a47c541e38372029c0cf801b09ce01540f1855f0de1078e46481770372006c0f182cf0d3e1a4c24e42cf8cbe286474541e3865e06e40bb8205003626f43dd8693197e078c16740a7833e13d433d80a71d32043c0b880551192217c3e3854119a119ee0cf84e700aa157c053461b82ba2ac22afc4df09de12ca053c17706b220e41b184f506fa0f040dc801b014e33240108abf21c9029e0dc801b1192029c65b44f582ee0f040dc801b040a13d44f4832706720cbc1ac8253840a18b432f80d502a6045c0c7806f1865067e0cf8e0104a637542af81b900361bc22afc19f1c02094c6ea832f037205dc6f08205003626f434f8693059e0bc41758363209e043c64442539bc205dc0dc804f1432157c32e419f80aa067c1298ddf10be) (ReplayFast.packedGroup 6 0x13bc018c055205200c2082c10502a600c402a87be82a7069c7944105820a00c4270843306460c9c0d3805509661efc1d585391f05041601881a700aa1efc6c04031806204140d38dfe820b041401881a71e55049e2fb8b1e820b069c0188e63034e00c46c183c100322c3410289e91d7a2c0431586911f82034c06a82d110b60eb407a80e1071611742824031834e237c0d380311bba0414018828d0782069c0938dd104a213746fa84271f8608146d54127834e13642728df9024e37d2082c10504a200c414681a71b560f040d3820503f63f0c33984270b110416018828d034e37440a981051be9054e0d3842710b6256c6d54105834e36ac1e0820509d500c60828031051a0f040d384d31e4a049c26e8f20820b00c414683c1034e04140a9812709ba39620a9c1a709a63972093c42705a50416018828d078208144f4810504a207ec7e186730cda19bc211862b0d22195437c80d301aa0b440a9849d0a0504161e0820513d20c9c0d38105066e0cbc19c8127160218ac7e080d301aa216c1d680f501c2045c211890104da063c03789ba824f3a1c2728eb2820b049c0d38ef91d6e139458081051ed9049e0d384d909ae3a1c77a8b01020b109c165403180620abc0d38e3c80630abc1468031034e3ca40d38e97078201544318f27041604140108cc713421a941d6891f01be186a082c20b0782069c02a81a31f2219743728c411f3e15344028203031e1684792804f0a1e0d447904031855e0a340d38edf1d2e06340d38ac7078201544318f27041600c44d08bb70d4a216c2138f2121ae09ac792865f03163e7c09381048347069c84e85f703463c82157c28d034e0f8412885311cc209441e081a700aa218c72f8209055d14c61e081a7040a27a40fd8fc30ce619b421384230c561a4484e865501a603541688af902a6140e07a838b04d90f8614681a707c2140c298818d1c5914c60d38e1a8a07069c102850302ee3bf2281c3c1034e1abc135885b084e3dc21f0c28d07c2069c70d81a71c5a297c56443e18782069c10289e90a0626f458086af0d2609ac315885b075a0b4406a80d3084e108c1f0838b01c23e92282c26d1201140e10283c1034e3a1c0bb86af04d6216c2138eb2893b17742ef858e84b7065c298418d8956072c0c6815704b625aa146c1a71a4e069c6ae849d04a20a342828d7d032e140c298c427065e2142282c4d30519140e26e8d78851b069c6ae8d3b051a360224ec1a71aba127469344ef834e3602275c17704d512760d38d4d1a76069c6c084df05190b4e2759088851b069c02a88631afe0efc3cb828d0d5e0ebc2138d78851b0efc3cb826b8d261abc499425589ba218a129c5371fc9070e29b81c19f621bec0fd82d30b21069e08384ef034e070c0838503038209542d6825307820d64087828d1e6609ac2fd804d19a109ae002849d1d45094e02a825305b6097c296885d031e20e428e826b08660b04282905084d70d6432f810f0a620084135804d008a310a298cccf1f3e324212ac107034e379a0e0c1a7020e359a0d3c1a70032006c0838d22834f070c28181070abe069c298883906e63a620d3c1070386140c29880550abe15b40e0826b09b2162a0c5c4d9034e09540c5458b8ab61b6a0e0c4d90392008400f8cc913b207045a9456d8386041c6ef8a371229157e02a81c30a06136444881070a620f042a081710ada157c213885b0d4a189c32a849d009a01242c5877d064e043c648892f17e1162e0878cce8abf157c03987c68adb043416383d90782070c0838de91bca369c21390df041619740a988c7031e044c0c5455f99a60084026826a8a63015426c88910a8235a46b283bf0f9a170c24e804d2185140e08380a71d3a041c0538ad31106070a1edc3bf093909c60f780bc8387041c13881c31dc22a7c31141c3820e09c40e183db04e2041c02a88351d310f6e0538257058e0c1c1ed84ef8032140a1edc0a704ae0f6c1df87cd06e6357c4478cc887b70f6c44784ee84e3070c08382711a92006441c835906fa32dc010804d0bf509c60e1810704e113be667891719a109c6027805504e200641e0883906b212741be8abf19a640a466842719a6e140c13882c7060e13bc63545038036348a277c271157e1abc349850307b7359448b8d66860f0df443486ef03a2026c175840b0a620c1a138c0a71ac6006441c835906fa2afc66641c3820e09c441c83731bbe20e41b18055038640a46f34271820e343212bcad30c463cba0e1cdcd09de37a20cec02102eb01342fb410784e205d40ce81c3020e3b3426f84ab0396086412b818885f7387c53488828387041c0ba8ecd020e05d4786810702ea0674138801903862c0457382fb19fa013c1a7434d907a21e217dcb290c463e2a138c175020e39ca0e1c175020e38320cec175020e364a0bac107014e05d40ce81c300323894102835902ee136476942538a723fa20e1c19d020e35120cec175020e0a320bac107033a070c1298e9107820064712820506b218b432f867502a607ec2da817484a71b5471b86d500322b9c46283588387041c6a2819d020e34c40dc801b014e01540e18d551aa6134c573825304e235646a78c690042013439141c3820e06e400d81c284e3006c2b641c3814e01546ce8d9904a636845738c770042012c0e187231b1506760ce81071b92))))) (q (q (q (ReplayFast.packedGroup 6 0x20944d1821704d600945258a41006228ec25c82e507660d6c2fa8fbf075e107448482c104be28fc2808a5286b7051c0a080c106b509ae0d18327104a09940d183271346207402482c1147d068e0a3814104d6268c0d18045103a0d6e30e89d08347068c51f84dd04d6268c1ad89d10d2a28ec34d88eb12fa28ac2ad85b08d3728ac13589a3004a292c0d08195148e28d425a872e8d2b009452584b90e4117f60e587028ab700740608a2b12fa156c51d4539832a05e21adc14702821624518426b834628fc0a381430c7604b20d1c0251496051c0a18309034606bc34a826b00e2136c29c84a9093e12cc37084b506b5156626a8fee84d717f413586950612068c0d78a35004a292c0a381410952127c4e884db0dc20d742ac45fd84d6068c51a804f028e050434d8909083a3eb434f85fd11ce05e234dc147028209243c886f284d7268c0d1826b14691a560d185a50612125c24f843489e712d4479426b832a28aa0d1c1a3083a1404484825f14a5068e184869b034609ac18986950e76291c18480251496051c0a184a9093e12e45158a3b06b613cc0c781a100e2268a39dc02514961cbe26f872190c6293a34dc147028218762a18a3084d709ac27489d084d709ac5298501009a0c4c34d869f1f623efc0268a530a020c2424b849f146e27c4520843500620ebc4848a3b049203040fd80cf0bf514062138a4084d700942808a4a842f004c5154025804a083e29f82bb056a085a012c025025b28ec0188a40825706bc0344025804a2902060c147028a0074060402593e214fc2528147093e05141e183d7004a04ac09680c1818225f2096c073028e050c00e800b0146268c31d81a3000e01a432a818f1f3e28aa095c147028605143ad872f01861c82012c025146d03062cd8a3c804b127c29f84a507ae27c41e182bb028e05040a1814504121fc4410875b0f560304515812b004a160c465412b84ca014c48489a3049228e40c78704804b101c11c8209078604b435786750bf625a40fd8025050603e430e812a825b101c11c83ad075e117420e812d12121934124863703f603e44838672834727440268a3e831315442c1404380860bb410784e305760ab439d82270ade068c0e5826b03111cee2558042841f129424b854107d9010e0a381450e76010c4c08a310e7616b415d82ad044a1cfc3c48a7d057616b427184a5056a12a415f8a57152e0bcc29d8a7f1fd21b8425b85831526083c29a820710821324421473f828e05143af873f00561e3a3a0c20514d11b3602486cc8e5b1a44017472b9372004c52f470780622b3a37dc0170bf51bc64e58427138119ee0a381410cf51bb620e90488dd71cc43a6805d0ec51a060a3814102861a0437686eb10da015c3f646eb80f201f441346df84ca10747d6831506c61a0236dc01b02a10b3e10282ce8c130d2430446d9939e08144e9446fa09217dc20e867308de242236bc41d12111b1e502820514b90cee1b98fe2836b127c254835f035e051c19a83110d3e1b1c0cd8749067606d2363c9fd002217ea361cb17141641f45704681828e050434086c30d8e017439a80850e811b1e0a3814102861cac04287288d8705040a1805b00f601643ec46818d76016434046bb828e050c3a5805d0e591ad65658a0b04122c5a34bc98d01e6282a348c60d0bdd1a2e07080e70f011a060a081430fde01e43ef467b916a1d5403d88188cf3125c15a849f055a098421a89088ca7051c0a0837d0131186e0a381410d021d9a2bbc01d1f46251a0d7c577057e0ad441281ae8aef175415f82b5036206bc1ab8ae11546013c52e818f158615dc4c385e5140a185e00b90568bcb0aec0a382bf028a41e22bbc5d5057e0ad40d881af06ae297400685d5031e0c9c15a82bf036206bc1ab8a3b15c22a8c00f804f0bf617dc34f86670aed16ae15d82b5057e0ab42d545df856a0afc36f45d580622b3c2e4c0310b87041c57e45b18036051c0a29035000e0bc432a90e300850b36254849f059a0d6a218c53b086116b60b08a568b57279447590a88b4b242415a82ad04c1162e0a381410b13074404b45779f5a05ec20e8249121115b60278faf21b1157e0188b108ab7051c0a289988a233f0434e85108a63245c29a45258812114c109450587aa40fc1eb443b861610ec34286bb0855140e240813488ab11541eb44fd852204c2277d06d209113ae3d685e489cb138c2cf44d989b23aa475683c31a71136626c90951a7d13661e483c11d9512761f783ed08160baa226c0f30016034a225c4a7089a1a22218c4db1171057e0af815087c7112c204847104250f86024833106250b8617182e108121baa1d5c34b05c10d161df876a866f185c42a430d84a23f0a183c5e30d850b4e00586d8859713742ad42af802a3f72146c4d70fcd069e0d384311499069e526842d0689068e0d181a684db149448f830703e21f02135c4fd0a41080e29c84d521d9069e27181cb0956055c2ea84a28347138c5b3418d8aee194a07ac24911de3e82018c0f5034e00c46fe418b8b62401a0a9c5a1031e143a07ac0f50032054a046c4e1011904162708b2281eb069c07a80311e5103d607a8031034e398207ac03102a6069c07a8b011d7503d61e0820513d204140d3862b0d223f0406980d505a20eb41d780f507160f8c06f80e10bee24041868a8282a7) (q (ReplayFast.packedGroup 6 0x10d44848249004a05040a182b5055a0984060869707a603cc0da898f130a1f8c06c8fba87a700ec0a38141141e412402689f90a86273a0dac02501e6030c06281b486bb125c24f84351212092401282bb0282050c15a81450f8a20bc3ff80d906ba030c10688d086bb283c7dd8a0086b700f40a181470c7626e401d80250282008454080d713be150c4038aa914be025c0ca906e869b407457f432d89d206bc51c42cd865a0b3401243398b5a2602196c0250282051440542cd859a039c0708ff6859b00940a081450f260364407420f804a05040a2820f004a05040a2868a84d700f415a849f205210c425c84b70b89055625685d312960554290421795523eb457b40d7804a007c4c4403b81ae00f40a181470c7620941358217028a0afc25483570a6a0b3401d81550b36125c284858b06fe2302166c26b01ae00f4412835709561422135c5e5042f085c4bf801712f5085e15d82b5057e0ab481341b5931e3f0c4c240d7807a051c0a281b50026003406b8974836b00f415d8147056a0afc1568145200a00244bf80d78b361caa01ec3390079032e51188631439030601281470282007c04e85431301027630e8024807b09ac060809d036a032c0a38a5d001a261c06b841d1fc6051401e83730659032e060809d036a032c10b89b481972b0c06b841d1212092404e8aa3018206d451c818f02f619947d884a50286127c0a28a0507aa07ec06580c7019e1dda04ec147028209ac04e87d71019027613582cd136a011404e42cd8286035c20e8ac3121209240a38069031e29743638704818303040128147028212a424f802114fe2b744ed88030a8606bc51c835c84d703040a381430952127c1ae82cd00d106d606b841d121209242fb867306b62b0a06bcae5093e12a406081b500a20d7413581b5042e276c0da849f09520304028835d01ae06d402280250042242412483d3069a2b0a0dac0c1136a06d451c82cd859a06ba1adc6c703f506d64da81b506b60f4e0a181410fc605143c384a5093e28141ea80c510590d6e0a28147036a12940a1849f140a0f54561835b0e4a1ccc062876886b7009413589db004206d4484824900ea0d3400b8a5c869b17dc33984ee84d7200c56e41b5836a03041a8850901820c5c1a882bb028e0afc0a28a5d001a261c01d88dd0fa6059a107c81b01b21e920dac0c1062e06d440489da836b030406bc31704ca0094010904907be0bbc56e40c18182023406b418b80ba1c6a096c1470286051402b877100b61c5206bc1b515c203040128825136a012406b81af09d2276c010825f12122b94502841d002217ec35783af15e20f0c29d8aed025a3fa206bc1b515c220944da835b0962012456180c1004a083c576826b03162ba419a805701b2035c06d846f15c9083e0da8ac3094a127c29f820f140a0f74104834c86b706d41ad85c915450d6e29680c0836b06d400d8015104a269a0dac0c1011a06d415d82b5057e0ab41ad41b587a606d4198855e87a70144132804907a61f820dac025036a13a40d780570962035c2fd869f09d200c440483631566436458844b18b62186a02bc143028a015c3ba41b581821a540da85ab1416009401081af13fa12c434f8680836b00940608695004241f42fd869f0d3606bc0da818b15761a0436141b5835e009401085f11f3a001c30881b5155e2c540cd817900c201e430d41b5835e009401085fb0d3e06d455b8681a1b23eb41b1841d0d0224240dd824921d106d6012802100a242640da903506c60bc41758afc8d37030434a85ab804a0084028852d031e00c42d546958062279202bc147028a1e7402b871e8b63051c0a081430b621f7402b87368b63051c0a0814300ba016c39445ab94d216ac2d8898e831712d40c5461d803e00844bc461b828e05040a188150fb2016439a45d5810a43a22e4c19514b9170e0a381430ec2226c02b87f88b230094010804721d1156e0128021008e1a42280c14702820514042807d0e2d12c655f8024867300c42e1833887a70b042af435b904a00c485440c18baa030219bcad90626109c56740c194fe03040e5833715c2051c06081410a86276c0268af31586125c24f835b02b6086421a8ae51212109c124851121c10d6e0a380c10282150c4ed833715c22bcc24b84a906fe2b9424b849f084e10d430d4337818222fc1b98adc83870cdc2f8409d813a276a096c2b5057e1c22060c0c1056a0ab413084a50576127c1e983390422070c5768aa315e62b945028251078604b20e1c031164a2cb45598a0f04a20f24096c2091175030615a82ad04c20aec15f8679104a0ce406090a9006226d2060c49f094a0f54135814702821f5c48482650182063c2e4802515462bcc4ed8251004242ba060c90904ca1074012812d15462bcc4ed8251004203042fa8af1096a070a096c90904ca1074012803100aa27945968ab300422afc12885f50dfe164409681c10b422c84258850e86731c1c561426b802a085e0098a5c834742dc80c412d8672066c44440c1804a24241328141028a2ba40cd88ab102603643cd4025825a009452581a3064e290425c82e507660d6c41289a3056a0ab406083af083a2424130808d147e06bc19a818b148d03060d1832706b628d441289a3042e09ac0a381410d521abc7ce85fb0182274404b81bb0a7228aa1adc1a3064e) (ReplayFast.packedGroup 6 0x21402b80db01b211bc54f81410286010c20e8115049201d40bd819514c6010c20e8075094a125c15d814702860ad415f82ad084e0c4402e873107da09ac53b40e980ea00ec0a081430086107408a824905760ab44df89ad084e272c87481bb1356056c1358226805b270406f807f0059015e0a3814500ae062c096402d808610740a08143022a09240a2803d028e166c06b803b1566263c051855b0b2206ec544815702ba014c01640df80861074072807f1336037c4f240e5811a169206fc0d700ea00ec2fb86730cce25b44eb81410286107408a8249026e27840d78421096243a40bd81d5052213f40cc89d91f7219fc0fd822b03f9035e01e8025028e051419640c1804a007c01e8147028a2a042cd898080ff05040a3809703a201fa04ec075007643a454f407f828e050403b80990b4a1ef415d82ad044a02741358b0680b7050c2e186bb00b601643f44077883a010a03ac14102860ad41568265022a01d441280770fc21254130407784ca01d441282c109d2211203ac0c1007a01d43fa834b0e7101d603a85cb214101d603a8143028e01dc034807e80ef00f42ef81410286099408a817f00ea00f424b82bb09520afc156837f108a0d5c29a80770fa6089203bc14105760ad41068497094a01d41f58025028a13ac36c8077041e19ea060c141028e02641bb84e901ad01d63298074813b051401e81470b361294254849f01820b9c28286a080eb05040a1826505760ad406f82cb035e083425e811502fe010c04e8145007a051c2cd82bf02de2b4419c878d0efe1c6403a86d881bf050c0a380690596211206bc147028604ac3f0409d828a00f40a3859b083a24240128053013a03cc06b8697084e013c513825f13f9035e01e8147028618ec401883a813b051401e81470b36050c04e898d0c76200c4ba804512f1027620e8909084e013c4cb825f1305014e01280df141d010e021809d04ca242412480e500a607f406b40df81e6263a06bc09d008600f40128147028a2b1c500859b01be03cc4c240538086027413281410286242412483df007a00940a381450ce619d434e80d70b36037c06d87e30e7a014c0da899d05de18ec03583630d2e0c9c18740df84ca03940a081430576051c15681450e4a1e1c3bd87b500ea014c11280e901be150c3ed40df828e0514132872502821e1c03a81430ef6014c07480df0fe903a601e8147028618ec401899a81cb00940a0814501ce03843c340d78286027457e8b07141200f40a386af075e0f0c58184b901ae18ec12987f281af02743578afd14120ebc1e18b0301ca0c9c34f8af7042e013427489de813b010c04e80d7158e010c04e80d7141203a4021809d004a00ec15d8141056a05144bb820d139903a61028a5e81cb00f425c82e507660ebc57e40d787be03940a2803d028e166c06b40e589760bbc01e8145028e166c15f8ad106c6072c28d803b007a009425282bb02820ad415681450cf21b842fd821108961a7c11384eb062a1ad2060c2bb057e030206fc03d028a051c2cd82bf01be072c56840df87be035e15d82bf055a0894060c16d06720b3204ec043007a00940a38141028a039407480df0f0a03042cd8653013903060128021028e050406b89df100e0a5c04b4043807a051c0a180430c7603ac0db87f306b6010c06081b781d6010c0db803d0286051c31d88030e7205142cd809d067506de01e8143028e18ec4018739028a166c04e803b004a41241e98ab313ca270450780a301e61c942198113165a094438e40eb808600f40a38025028a0014075859b036e0f4c0e9835d01e60f521aec03b0c62009219dc03b20922b3a0e9c219008603ac4018005036e0f740a2803d028e166c1e981430c7600ec012904913822a24051815902ba074c07986910059074e02180eb07aa06de132833a81d7010c00280c1807a050c0a3863b004a0aec15a82bf055a29ac4dc81d3036e099403f8829044a2392002c03d028e051400280c10b360d6a021c03d004a051c0a280eb09d2010c196c021013a166c4ef404381d60d7412f890904ca0f54012803b007a051c0a285ef03a618342cd804307a60bc44d282d3043205740ac85ac81d700ec0a3814101d60cb43f0855f0bf61a7c04c836320920c5458841d38076074a2afc03d004a051c0a08145003e02641b1855f0b36162c540455f931e17a44c643d5807a00940a381451412157c2cd801f12f503ae0758a090fea00ec01e8147028a166c04e83d48abf00ec1ead049141d03ae01287f5007603ac4ef802103a7412457e40eb8fea00ec01e8147028a166c04e83d5028a00f40a3859b013a1fd401d80eb20922aca075c145007a051c2cd809d0fea06bc07582491472074a075c03b004a17bc31783d301e603ac2779049162113be2fd869f0baa0c520e9c03b0fea00940a2803d028e166c04e85ef0c1a17ec34f81af057e0ab448483d301e6269410c84ef1622270436f80a303a614264fb802c89df00ec82443d3807641244c7435d894a125c1ae83eb0ca60f4c0a2803d028e125c252835d07d6166c24f84350576027427789e107ba1fd40248845214228e413b86d90f5d13be0a381450e4a05043c3803d0b360aec15f807b00f21f0c3d382e70f7214643e584cd02de1e521eec03b07ab41244f243d3828a00f40a38497094a0d741f5859b093e))) (q (q (ReplayFast.packedGroup 6 0xa1c019864d0d6e0fe4222887901ce10543cc80db07c9039e13e827904fe1f9421f887d086e039c01e4033826204bc039807b01b61d0c3cc80bd006600d441b84cf10e5031609d870f0e22213c32886cb20aa04c41c4805100e60312073c27d04ea09e4438828708e211d443d88850ba21c44328812f01ce036c437823d0f31079643a813990fe03f627f90a480f321c414382b1025e04c408080fd058a077c1f98419110221ec43980e710de01e43a18033099e20da03cc5e100e621c4143813904c601e41c9886b0d0a213c82a80a50d0e08dc41b864103c903361c58685109e41540288059018b02ec3a140c381861e64062887881870334061879e84c301e40eb80ae83ab0ffc0ea424188a20b54539423381c20f92118c565088505161ca81448337066c1158ef9034230ea0cdce5d184a066c716422b832e065462840f981b603e2112c305096e05ac0298608842f3f2c071888a842b164c0be85c703760cfa109c2b10572212a108c417073200f2107c3e905dd083623c847b0a4d07562a282330af9074e1b6803c836f0d5c17241b5832a004c48241af868a3bb41e18d4a834f192c77741999b120814798418b9ae23ea46c74185830a08147ec41859ac6081c6cb4183832a30da0c0c45f070610ea0bfc2b3057208320b6c1d90f61046e08d80c3018a21e4439814790fe050e209813d8992220208dc3f30942050c0b68023023622b40a385e3017a02fc02886c108d2119440b80911149046e01183f3094204f422e817f0d7a12340288649017e046c443874482ff178c4578413114e0ea4508416d87e604f40b6845d02fe1234150860082ff192431e811b01f608c4438416d87e621f41188600828b0784057414387e604f42f08239028603ec31b86bf08ba225426488ac828717842bd83df07e61284011814300a21b0435e846908ca205c0a388a5012202f20a1c13d004602fc0a18145028e10fc22e816d0bc21a14427890d018621cc015874282db22640158752828f2254015874e828b051444b83950e8d051601583910ea1050e449802b0e9905060278047186504de0b18165007504b60968bbf04162d92096c207040a2dc2095c2d901ca0bb2094c53b09b622da075c5f302f503a61cc83a31fb5001600282e081cb001429240e3800a0f8a06fc005034d035e002833c8197001444140c1800a04a204ec0050c45021600283ce80ff001446c4077800a0fc203ac0050bd501a6002858680c700142ed405d800a018a02dc005051d015e002824080a7001410a4043800a40f201ec005042500ee0028184804b109c2f3400580ba00f40a18147000a18ec03481af00d60c9c03a803b0bf61a7c012805704be242420e831315950096012804300a627e41028a56808701d401d805d0bee19cc0fe82490dae010a029c03d0286051c002863b00d206bc0a08219008610740ad817f022900960a18147000a01a403a803b00ba17dc339805b057609dc0128141028a25dc0fd89cd00a5017601e8143028e001431d8069035e0504060854301ad016e0a18147000a01a415d8277031e01d401d8025028205145078a69159e08144808fa101c603743c140538492014a02bc07500b5014e3768908805b12e44314005828e050400280c10b12035a002c043005a00f4254849f000a0d7c25b805315ee2bf42138b0b038e2c1a029c03b00ea05040a1841d0bf61a7c2fb8673007a12dc08a8249064e051c0a2859b00a6015c12f84d500ba07ec03b82051f66032a03bd00114e9017601d80750282050c2fd869f022a0924012814715962a7c500809d130a43640dd80f3012e14044ec405780ea015c02dc3371595015e0a08143083a045412481fb03fa086402b8b1b084e2ce202bc679028a00f40a3859b05760afc2ab86b5084e05bc0ac8a9a80a705040a1811504922b3c507874103f50016021841d00ea00ec2fb8673000a16947f183730282050c021841d022a092456381fd043212ac540400580ea00ec2fb8667007a00b41a481410286010c20e81150492001412f8057069a2aa2002c00500a626fc02189b9083a169402bc3730209014e0028309004a270401e8147028a26e42cd8975003e03a2002c043000a26fc4e0814102861074213811504be272a002c9b100ea00ec0a081430086001420e85f7022a19cc12481fb133a08144d3402d8086014c01681410286107408a82c104be1bc44df4053805a13a402989e5008605040a1841d022a0b0412f89e1084e27b2029c0d700ea00ec01e8025028e05040a1814500b617dc2f786730c1a010c20e81150492097c029842715b2289c585859b03fa265c54d8219014603cc28440538282050c021841d022a092401e82c7028e051457e8acf141e166c4c7805303f62ca405182050412015c59290090302218a02dc0d700ea00f401d81410286010c20e81150582092456585f70ce607ec0fe86b5150a086458d84b910c6060c0ad402d80fe00b44ef802d137200b403f805b00ee039202dc4a5092e12a40d7837f0962016c03d83eb004a12c402b80db028e050c375402d80fe035c03a803d0076051c0a08143028a166c021841d022a092407280df005a03a402e90e9083a03940d784b100ea00ec01289830146015c06d80d908de2a7a02ec043083a03940d784b10076035c03a80250bf61a7c2fb866700f2) (ReplayFast.packedGroup 6 0x11dc241848110fa221443b858d087500ce13c827d04ea21c413f87e50922116c247802910e604ec0198743006a204414380390e26014403c848d070a02aa03cc27904fa09d413f85dd110a015e23a811480a3116c13e827504f221c41fb887b08e2099201cc2630566192430390550206014403980ba806b116c09d84770906120423e887d110a21dc43d858d0bba0a241c28038806709e413e827510e209fc3f2845b005221cc09d82b1072600cc01a8799080a015c4088477090621f4442858d0bba0a242e640578922116c247828700ae01ec43b804308f2221443d85dd01b6151a02bc1310c9e3ee430185ed054602ba01ac27f04fa09e43f2827510e200a443982b100660e4c22d813b0566015c4088079006a0254327405788b611dc241847d10fa221443d858d0bba0a2401cc3f70b9900d61c9849108b6123c09d807b00f221dc7dc804308f2221443d85dd07ee17b2019c491004600ac7f68798805309fc13e82790fca09d41588263007200d43a18029007a0294486905500a2016443a803300463fb406182d513ba16ec1b0403384c609e413e827510e209fc3f28039006a1d0c014803d014a415402c887500ae116c01988850906010c4088877050e04c41c4864f0c060514130887f0a2e21aa019c26304f209f413a887104fe1f9409d8039006a1d0c014803d014a415402c887500ae116c2ee80a908ee11cc03a881110ee21ec149803307123ee444085ed07ea0fec43c87990aa6091a054c26304f209f413a887104fe1f9401c80350e8600a401e80a520aa016443a805108b621f42c680bd015221ec23e8114817b09f413a827910e20a2405e405780a200f422d8057102211dc241847d10fa221443d8289017d015e01e845b050e01ec43b8057008611cc43d888510fa02fe2c680a9017b1ae438885ce815310a421583a90612238c43c40a590e200f422d863f201602a40528811050e01ec055c877008611cc442823710f9029622d80a4815318fc7dc900b10e2116c0818811014b11dc241887d110a0a2411b402984f209f401a874304fe1f9413182b3054e12441f9841708161064052888110f61e6411c808f00e600a47cc80fb00b218e443a80958c06051443f84ff0a69023e48686430c6e110409a8810805309e413e84190f32105c44082390bc2102c43d827f0fca02941f9813b04ea21c41318073005202a4055890d0c86191c4278637054a1a14220828508ca2044435809510ed00a620c8799005220dc0118417110208e4205887b014a0fcc08f863f0c8619ac31b80f701c221bc3ea886b050a075c0df403584fe09f413c87e5027609d44388263056600d43cc80f907e6105c20580a5110221ec2f08239025e008c05f80bd00a2047c32186470c9218dc2208811011e0244435887702da119443f848d070603f2097c2390c0103e613c827d006a1e6401c827f0fca09d413182b3007a03e431280bf00e6008c01b8837046a04bc0ec80c2825f1f94300890d07f618fc43d8fb9025d076613e8279056603e405f8037106e00e413e8279056640cc2dd85530a6a2204265887e81f300e413c827d006a1e6413f87e504c6014407c8023006e20dc11a84f710f2418403740f9806a0acc05e8039007a01cc028845b04f209f43cc827f0fca09d4438826300de03e443c80c30802047c31f86431f721acc097887b03b20b1c1ab83cd079614fc1d485bf10fa165423b888510220a2409841d9853a0c0a097c45b10e211f44088103850e04c207cc241053a23a201ac2b1006900e613f827d04f21f9415882630566126422b85b908a6113c43a80e70c86191442786370c0600e407c8035806a040a07cc7e510f21e6407c806f017d03e601180370b5e20da01cc7e510ea03e443e8879027601c43a18059071e00e43cc8c11133e10043428423181100e60818023007202c40ee883681f3030c7f6892b004600d441b874300b20e3c0ee80b081cf4154486805901861d0c01a8fec814b104420c80c2812709f413c805b006621dc13a8871050e09fc3f285e10276098c159843709161114223843f10f221d443e8473062e038c01e887b082a10443cc887301b608e4097864d1f7218dc33f80f9004600ac3a180bd012621ac0ec843510fe16dc852405b84fa09e413f87e5092612840528447087e21d443e805b0742039a052c38104fa09d413c827f0fca178409d82b1014a3ee42f683f9080e079443d40a58702126c43882870bc204ec09880a5109e1a1420183f910e621ec02b83a510ee01ec3a140a590e20a1c09883810bc2098c82a80790f3223540528743074e0e94073c87f018b1324439403384fa09d413c8871050e09fc3f285e10276098c159803310f6039c062863f109e402c7dc813100e601ec3a180bd004609ac43c83ff0c6a1a143cc8385006a21ca135c27d04ea09e4438828701c60394132c87d08f6221411bc58d0b9d039e13c827d006621ec13f87e5088a039c2048878818b09e413e803310f609fc3f282b104c6243406281df0185031613c827d006621ec2f082b101c6039443e847b110a031420381e583be1e62062c27d04ea09e4438858d050e09fc3f28263056603142e7403384fa09d413c8871050e09fc3f285e102760acc1fc80331f7208dc2f683870706079207ec0fd10e908de159827904fa09fc3f2827510e2)) (q (ReplayFast.packedGroup 6 0x73e0e8809e837f00ec0ad41af82de05a411d815a834f005c00c8e52833f081c6b9418787ce00f20c0c47d093a0a7c2b940f981f20f0c1e48f1682db05b410282071afd05b60ed8d2682cf13d42f6415399ae00c4677414792c607ea01dc223044200ea0a2c349096e40c4304414381220bb2062c0c502a6093c7cf413d8036368a09dc25f025104e6597905b1c3104c604282e4825f012c056411f801a264a08dc1a1066a20c208cc3c3077e343a081c15b02cd040608b811481fb17747eb40fb835e069c78540f99ac235941df8d5a81ef34ac6c882071ac1039e24984a107d503965bc802116a103861b48fbc81b70a34042836b0609033617682f7089503161e1820b0d59030e1a3834106e2018c4f5803c817f0f0c0cf40bd85ea00f204cc399074a026205dc5a11f7e3ec426d853b0ba610c42cc841d04921b3c1d740b98a560cac27840b186f2074a057c427061902ae0e784a30532056a054c003014b094483240958942403a049c2ef1f7a085a048c4790009023e00b820512cd01e627086e080e707e47e3844c80e300642c040699216432423983510c1212dc1c68605082240ac01e405b840e004c0ca87fa80b307bc05c40579cb6081c7bb4051886602342e988608073079c3db403585f20baa019c1e7017500ae14a8068805309f413c827f05621f9401484a1005600d413e8279005200e43a1802b10f20e9c43f85e304c60ac413a887104fe1f940198445070204ec03c827d04f200a401c8743073a21dc1d28873074e21fc158846b08ca221443d8231027900e6015802904f209f413f87e504ea21c4158826300720144244805710e60e7c1cc83a310ea21dc43f805908d6119422f81e1110a21ec43e859504620c64440886f045e0a0c08c405784f209f402b84bf10fd015e131827f04fa09e43f2802b10f2111413a8029007221c448686450d46190c35982b100a200cc1cd83a110ee21d4235845f00b20b24442887d05160f342ca84e70a7e25c2028c7e500661f9443c8445070204ec028887f0bc601e2028c0a110f21f941d183a110e60b7c43a807105920164601403985621f9425080358202030a019c879088a128424383fd07fe0fd4439888110f60e7c1188875110a0a24073870b0c7d00ae13e8279005200ac43f83a10746128424d8504805709f413c802900560e7c4398035027900ae13e827904fe1f94019887d087e00a41c08263054e21d401c845d08be118c43d887710220e741cc874310e601640f090550e4e191403986030c6602c40158798807309f413c887504fe1f94019887d087e178c01483810276098c01a888100b62044028874300b200e482a901710f5014613c827d00520e9406240398bc604ec02c90550e4e213c0398685111a101c3cc40338052128424d80330b660f5a019c0290926126c01980390b7e0d0c21a40398052124c24d843500660c6c2a7403384fa09e401a88810052124c24d82b1054e00cc2aa8435007222140288407213e1e62028c27d04ea09e4438828904fe1f9443a84470bc600a41c0813b0a9e0c7443b846b1fad00e612a85d8806709f42948029093616fc01984b713a900d601484a1056200e2019c4d30a1500a613c827d04fe1f941588029088a21e40198881082600e2019c27d04f209fc3f28029087e21f42228879088e21d424284370566024c4088477007a10440628138805309f413c82b1005221cc019803510fe014401e85bd0b0604f2028c27d04f20144442802910e600d443f8391006609fc3f282750562098c15982a700ae0244206841b10f61e64061811b0b2a17642b3886f045a023c3778167099a20da048c27d04f200a44398035027a21fa02bc27d04f200a44398035028d014613e8279006a21fc019802910e6014401e81430066014401e827d04f200a4439803510fe0e4402b827f0fca098c09e83f30276103420d887b0186119c03cc48d0c922432028c05704fa09e4014887304fe1f9413a887104c60acc22b8453089e21d443c887d07fa01e201ac03304fa09e401482750566014444285130a2e14540c380350a6a09f413c887910e609d443882a70b6e13fc27c85d910ea0b7425982c90ad20ba4789807b9e9e0944774403584fa09e4014887300a22214019851510ee0e1428980351102100c02b827f0fca04ec15982a708a6039401e887b082a1e6429a84650b6e13e435f85d909661adc2b5823310dd01e61c5813b0b1a060423080cd10ee123403986490c0e040c82a881100b202443a1405184fa09e40148873006a2204201803304fe1f9409d827510e2014401e845708a6113c03c4051893209f413a827910e20a240148873006a2204201803300ae09fc3f2813b05660a9c29a85b709fe21d41c58fd708da11ac230881110ee21f421a8377026900d602b827d04f200a4439827f0fca04ec15882b3006a14d402885bb09fe22142c182470afe21d41f98413081a1e6406188f30ac60e2c43d886f08ce08b407082c280f321d443c887d071610e202bc27904fa178c2ee85e110fe22144408051856600d4158853509a616ec25985610afd00d627c8534806709f413c802910e609fc3f2827510e2098c159803310ea014401a85dd110a120c02b4051892209f413c82b107fa100c43c88810073154c2c140358716116c09d80cd091a01cc30381031022) (ReplayFast.packedGroup 6 0x73c05780b70042020c03a805501960dcc0eb804d0422023c71540b784c6020403a808300aa37bc0e780af00960dcc6f682111be203046f982510eae109c57181190a22057405b8da8818312bc2e9818907ce1e8c1764083847201540208e4b039e02bc010824f0096031a03ac05500ea06ec0418f47095a149c4f1824f02b62bac02085c700aa086425682270ba63d3c12890190cde1be42c9841d084e0772041c0750376056c17784ad0a4e08342b7849c81030d8c03a81bb039e02bc040808300820304063c08f042103060ad815700aa03047278e4b04320bbc1ef88ff042103062568e510a46139c0f887c11c95023e00b84c680eb073c057824102aa099407486a70d521abc3178f9d0cea2afc08982eb05de01d41ef8211018205c40e780af004203bc02080c7011e086407640c7818e03640fc40ef808205c40e780af004203bc10c808e8227044c10841dd864a3d12089c1cf015e1abc55f8055002e392a074c1cf015e09940108055095a03a41ef82ef1e9a0774192841d022507760e780af004201547a281dd1e9e109c089c21120fe044a0eec1cf015e012c02a84af095a1a242e9901b0432010445482490252166420e8551042241fc7a540e9839e02bc02a82111ffe044c177807501d1044e7a5804b096a3d241228e4a81d3015407482eb1e8a0fbc07390db1e9e174c0f485d70226207a074c40b01d2039c18040e9842205c40e780af00aa030407484b5048e436c78a822303b9091e0258f631cae0916122812e81d30ec41d683c31ea6109c7b340c18816091c24e80e903d200f421780c084cb032c0e780af049e01d40eb804d05de0bac01082650d5e17ec10880cb00aa005c715426588160f7c02a83b1075a109c77980fb0a5e124c074849c82ab0554131c0cb00aa373a0ebc05503ad093e02a80cb1dd105560aa824e84c308146428aa0849f015411c80751bd90556120823905d60bbc20580551bb6073c057804b02aa085c6f98189093a091e249847b08e2207c297415580aa073c057804b0cce144420e84271be205546f9424180aa37bc0e780af00aa3d1c04e8f51009a0bac177840b01963bb40108211048240247ad80ad048b005c34c4241808201547a3809d1ea2032c77681cf015e01341048f5d03123d7c11ec21704a219c211bc219059d08c600385f70caa262a0e7c23100aa073c725423195ce073c02a8e18839f010402a81cf04623ba42d38ea48463073c02a8230839f08f40e78055009e09047528dbd0422081411a8b9f046e07ec12482511d5e3ac43fe837b122603a4094842f007908de33686550d8a08da120c2110dde247c10c815d059d08de1028a19154208dc11fc4c50db908f602a8f4715ce3aa211dcab920fd08e602a8dea839f073c86a80550471073e02a8f451d4a04461bb884d0222073a11ccae71d4d08de1369052846309b4110c10f1d0902be02a8cd5008202bc04e8cd6815f015405784b519b6324c1108cb919be33540278ca7190620ac5aa87fd031208445848ce08443015411040af80aa02bc65c82218196329a057c05519ba015466a809d19ae013c641821119b208241e1815319be2d543fe8ca7031202bc670404180aa3c5c1188055044233140208f1b096a3c646ed80210422005c11b8edd032e012c2f885f71d2a3e7432e8937025d08de02a80cb1d2908d60f389230cb908ce0f380f9823e1972020c2330a7e08c411080551e26376c10883d901f204341058041075a0f7c1768f1d046a105c162858313920aa4281423587be12bc2b88575053e272420c823c808308c4108820b002e01541108cc51bb6008478984ad0d4a1abc31386550bf6034c22688a3009a01140788bb502ba3c5461f804105fa037a119c0f900aa08846628f1300ea3c5402682ef07be08c41d686af1bb6084401086fa8463015471d422d9ff241fa110c0551d2a01545738f12842301546ad80551ade01546b58d75077208b417782ed044235dc34484a7082e08fc10885830aa210bc218422180aa35ac11682ef06c602746b682211a96013c21382010a2206ec3398d39045f24fc80c422d80aa35ac04e8d6d0442352c0278d75095a0f7c1f38d39031235dc12884270d0624a43f5851106c608642e386670dfa147c48d82150f8106261dc8155085e00f41b680e905d505562e984ad018204a421884a30492071457187c103120552110c055019634e20eec09d1c9905e6010804b09da17d44bb86af0c52257a0a9d02d0c52113203ac2eb095a0bbc19280750641023e02a808f1dd63d5c128817d0096054c3778ea6811f01540478d771de63d7c0bc822d1ece0f0c10483ad0d4a1abc7df86270cea07741108e56845b12d47b181971cad023e10b8eed084e0ec43528655042e023c71542239dd6335c6b68f5704a2012c00b90e88443196c0478d771de6005c02785f4811f109c1d886af0cea085c6a5808f1d09085e027904a81f7080c07d41ef840e079a0a3c2510b46051a048d05f05f241d404882ea83cf0584006815080a314ec02841b5808e06d207cc53f01f102b602780ac83cb012429c4189848a06220bcc04f02f1078600d82d0805708ec01541dd800216d20e6c0010399076e0d981eb04f507661d2803704e1075e75381d381963baa04cc09903a62fa4065804718d1074e02580450196300204cc0992171)))) (q (q (q (ReplayFast.packedGroup 6 0x38247ff83c307be152c2bd84c51c2608dc2ba4065832e019202ec033013a01045738029040a005c25b84ad0156032c25c810d013226f4357806700ba0f0c7ff907f07be417c17682ef05ee0b641bc80ff026a27246e984271bb1019e102801701960104573809d013226f437386af20ea019c7868043808212bc25683c31ffe41fc2a683df083a168417682ef0b2e167416b82f705b2010c08484588133010425c8f051982375c03bc04d015d019e1028017019626f435786e700a201767808701197e02bc6ea405187863ffc2a583df12a900ce0148205002e032c02084b900663bec4de86af0dce014477b83c31ffe152c1ef89551df9014602084b91df612dc77c82051dfe168c2a683c31ded00ce1028017008212e425b803300a22c1412889bd1efa3ecc373866d0caa3dd411f8aa080a3010425c84b71f023e140cb88c304321bbc514804b19d900ce02084b7095a00cc7bf85d31bf2128c0e88ce7009602ba019c4b9096e12b450c86591f3a00cc0cb8017120208643778a29009633aa019c5d3094606ec0e880ad025e014467140298196010425c84b7095a00a40b68d7f1afa35346bd8d810072360c02880331af100e60cb80a9113900ce2e984a3037602b433086650caa1b1405d814d098a1522014c0cb008212e401c836306f202dc0148b3b1aae032c0208ae718d2013483a84b7095e12b4685823516c60be482f87fd07be00f401f8d510d0635642e9842f0946165c2cf81c50066115c371821300b900a602084b7016e00e41bc836315ce12e402780291b2e31d46ce8d1900ce00844158a290ada17d410c83351f62406406940678052010425c80b71b3a013c01c837906c600340098b7120be0f7c03b8d908053010425b80b700720de41b1802900ce00340098d99008212dc5b7905f07be013c6c780778d06034a033c041096e2b9c0148c73040e02dc027803906f20d8c4de869f062a366468b8021046a3e446c7842701a500a605b804f032e00a4032d069145100a60cb8207016e013c01c8379001a004c05480d31b4200e41bc8041096e02dc027800d0026065c10380a901a62b9c25680ab0972043404c82f920be303c1f684990f9e103c16f80770b360194033813704b200a414040d3808241d457384b7095a02ac06581350182010425b8b7518220be482f87fd007e02d401e812106aa01bc16f81b101c609cc08a40b7813a010457380cb097212dc6c38d8918de353c0cb82070096344c0108fa11b1602a40608d8c807302740208ae7019612e425b82eb05f200e46c38d8918de353c5b58197040e012c006906703e900e602082eb05f22b9c06580391aae026602084b9009e36745b980c718ed00e60209075096e2b6c2e382eb05f20b5c1778ae7019612e425781e90ade15940c0815b02b206ec01c81db00da026406980b7040e2cec0c2882b1a31034e5b18b7516da09442138668816f08d40068d171a16227468e4081808212e425b80811a8634ec83a809d1a7a351405b82ef05d607a41ef82f91a8e34fc5b090db124207ba05bc081008212e46a18d451a76027469e837d18ce013405b8b61018f03e40f740b79a76027469e837d18ce01341b183b9008241d425784ad05f2417c3fe83df007a34fc3418d470ba610bc2cb812b08ae0b7a040c205008212e425b80811d723adc06380b70dce3ad41e1907f083a153475d85a10b4610c475e40b7808212dc75b8205002e12b432f80b6818f010425b8eb7040a005c25686a50d5e195405bc17714323a1a040c205002e010425c810d096e12b40408ed1151a2a3c76483c31b8a02dc1ef8fff11fe17e435286af043a086c31386550cea05dc0e680d502be3ecc7468f9104ce09a205bc4b720be0bb45d282f705b210f2040c0410972043405b80c701023b340209075040a005c25b8dc31d16013c0cb889d1f423b3c01081e906fa32b2040c0410972043405b80c701a6081400b84ad021e370c6568021009a0202069c04109723b2a063c0b7040a010425c80c701d2034c76b40e9840a005c02084b9095a197c0bb8a191d1d034e02084b920ea12dc3578dc701a60ecc07483df21b60ec476c841d03d210c409482e704ea238416f40e9a0be21a45d38cb1009a08d2069c041097212dc82183af075a3b6420e83df0862112c094827509321712063c2050786031c1028017008212b4316865f02ee034c5508a1901e205740b088531735031e1e180410d5e1b9c7ff854b07be417c176816905b2131441f40b7813a081402084b9096e3b0476180c71d7e02dc76240c7808212dc7608205002e12b432f817709f502de1e186af0dce41fc2a6841d0b42168c2188ec6815f008404740818bee3e84339899480eb0f7c7ff40418082020403a81cf015e015470c8211027202dc0108dbc816f08140e780af00aa3a9404e8ea7009a12b42fb8fa112ee1974339821915de07ec742819704a2414c7588eaf01070f0c344894b07be15ec1378ffe810301d402a8ea880eb010406380b700ea08440e780af0096008402a808f1c9d01d603a8083039e02bc063804b016e008404080550422023c72a81cf015e00840258211011e0dcc02a8e4d039e02bc010804b0422023c02a80c101d2056c0dd82011cad03a60e780af0096086407484272032144433940e9839e02bc010804b0422023c02a8e56818f) (ReplayFast.packedGroup 6 0x2b9c5fb409380422fe2045c2070071020e198804f010623e40ae866702ae06ec0f2408986662a82041c04f06622984459407f80520b8a039c1b50dd222ca02ec4af095a41ca028c4b903d21284225404180520d2c7e583ab00820c7c35887cf05ea0dd41b881ed00790106014807f063a024a01fc0af00520bac1078063007a40ac18f4029808200a401f8daa808300fc0148da7007e00a46d1809d007e00a46d680cb007e00a46d28daf009e03b46db80c11b6900fe01f80291a46014401f80290082027471f4041805200fc0288041009e0134714810f192101060148041007e01745c484b91c8a39041e18051205a3efc7ff90431c8e0f7c0668e4880bb010401484b9007e391472083c300a241d417c905f05d60f7c23c83631ffe1aa43318e47013a244c0578e3f192200f402683110eae0c541938e49083a0b7c229843080ab002c5c24051807e00a471e403f805200fc70d803f008200a472d84b91cbe01740658e2d1cc2014469382090786020c0a38e6280a301740208029019638b425c82191cbe349c0b683c312d2051c339866d1cc63f043628050807f01540209075095a12dc01f837d0ee6171c43483df15ce043c04e805d0052038c71385a31c2a09442c786fd1f82387486d8e1e80ab010401f8ae7005212e4711403f813a00a401f8e1d005200fc02a805d008212e404480731c4502260148d1e80e708241e186210412389471380730432020a039c3c3041223fc03983df20be2e1202ac0291c3d00fe04e804120ea01740148055019600fc8048a671cca326471887011a56082473980af0772030401e8e75086e168c128814703f60f14336866f0da63e7437c80b9042e28942c781bd084a03f201fc0cb0052010425c80bf0152022c71a8d21191e08241e18021009a054c71b8b87015e0be482f803f05d60f7c05083631ffe1434044408b817e02a40148041096e12b405584b9021a013c04580e301820de46988e7d026a08241e1882105b21f3c809408b805203b40278041097202640458e7e81db013c06fc4270a220366333867301a7068c10b40bf8052032c04e8041097239a464b8e2f1cd634a402580c1011502a601480cb008212e40548e351a42323c10483c3009a054c71b8b8705f2417c17583df06c623fc3418219010638e2054c029008212e4086804f015203046988e7d04120f0c0a98b9705f2417c80983df0f9e103c47f80d90f5502a602780990116013c01480410972327473f802104a2109c2778ae30a22002c3338673172a085c80c816302ca06ec10c8102811700a402e804104120f0c0a981471732328474082f920be008405782eb07be00fc1b18fff11fe028435382190c2a022c0ad4099809e01740148041097234bc6998251084e289428886fc80bb00a402e80551a49017602084b70052397402e8c9b15ce388202ec041096e00a402e8e330196388202ec041096e00a472e80551ca212b40258e43041236c473783c302f2054c0088e79159a308c05782f920be037c17583df1cce0d8c47f87570432020c73d402980ba00a46ae809900ba010425b80291e4a065c25c8f270152012c00b820b1f4200846ee40a9813201740148041097212dc2568f251e4e331c74b8f29032e074425185d31e56168c6ae820b1f3e196c79186c90786153204cc05d00523b7c014805d01963a5a02ec029008212e425b805d1e7e358c6f18f3701322ad45de4099802e034c82f405d813201740148041096e12b40548d0d1ac22d9417c905f05d60f7c1b1809d1abe013c3418d691a6e359c57380af0ba631ac01f84a3004202840dd812f0c3220ca054c09900ba065c01480410972005c0548f391f3e19745dd82f91bc2027448980f1069e332a054c017013201740cb8029008212e40768bbf05f2417c054814f017e1972054c04120be00a425c815d10a63a7c05481de817f3f0434e82eb06c60f7c02084b911e2436405f40ed832e082c7cf83c30cba196c7e086c91ffe15341ef85a320be2f0c0288bc080bb0174014804109723b946a48bad002e417c77180d387be034a04cc05d0052010425c80991dca35246e6816101e62ac4771409980520264686809d1abe013c41540998052010425c816112a2197404e80ed01f2013c7968ddf01323cc207cc02912462b9c6dd40ed92a2197401180f1023e03b2078c04f00963322077c82b190103b6640882b16a502fe04e8f3080bb00a404e80cb1d3200a4065805d1a6e00a402084b9096e3a6c7518e9d1d3e109c05f405d808212e425b84af095a0b6c296825f01c6147402e40e9801a004c5a340e3a0ea12dc17782eb05ee14ba032c06518fa019e010806681a70f0c1058fff016e1a940ae862710b2214a05bc8a312423ffa057c2f713d502a612187b2813303cc558408182b62bac56882ab044d01d600e823080cf00745bb40658042007c5a7405d89ca240c2cc402980520202021c04d003a023a019c205002e2864514865b0432215a014c041097200a40198ae720ea027402e804300ca013c0258cf280cb005c0a48041097212dc68080af1c21010e021801700ca08144de86af008212dc033808f0042007c5ac905f00ea33e2021c205002e26f437386af008212dc027804b19e2227467b804319dd019e1028017137a019c032804f0096321a033c6e70d5e081402084b7095e)) (q (ReplayFast.packedGroup 6 0x16c038810f195a013400c8ba30466081469f409989c60722038c0cb00b7016c70f805b1c6200645c88d2b001636bc00f815f1cea016c01490291ce5016e00c805b00e2013c5d18dc3124619742bc8d3e80e33a2c02dc071015602c406b80f7009e034404c800d032a093c02d8ae701690346006801d00e6034207bc0d7009e0d5c30283b301ee1bd4102815315ce322207bc00d009e01d407b40d7809e035c70480331a29035e4158235040a363a068c04f02d6053c62d820318b902c603880ab01ae02c40b0800d009e006409582050af2185c16782350cba196c0c88193043218ac7d8891b02b203440fd816f049a08a410f8677148619fa095c6f501ef013c119814f01ee080c6ca40d7809e1eec0cb86171add02c6038800d0156013c6c78075078d01c6055801900e202c45e440cd832a185a058c019019a013c06b8bdd025602c45a5412b856e0d5c5b682f70c0a185c0c7806f17c2245c22a40b1832a093c02d80b081af006402781970c2e2db2066c01716d901c600c80cd0f762f745b68205029a26f405886930dce0f242618070815700645d980ab15ce1c02055cae7197e003405540b599f6080c67f40b197be080c5f14075840a01d2055c11f0cba19cc4b382051aa1029e054809b1e5a00a401880911e29026e0bb80a7015200c46ed8e95006238ec6ad80170052032c76e804f01363314010867d084e083a053c0a91d363c5c05480a70136332a053c0a91ac237840538e410036013401080071e76245c1058f38815305dc00c80a9005202ac05881071c9902c60838f551bda35b41068205013640a466b8f570096008409540a9803202a406580ab820e3a9a054c019020e3baa049c14305d5016e00988fd00b500660bb8018802b00540c44019820e00640148093205234e40548e851d5202ac758825101623aac48b8ead09b22c3a058ceb116123862054cd391c3215040558ea904a63ab483f86af09be0522049ceaf0033041c00c403b8076057c04989170151024e0498c188077318448b8c5e803309ac014801900760554027902901be395a01dc155009e40a404d803b034e062c127815f17e6304a01dc7fd077202c404d81210472035c035806f016a06b409b803b13fd08e6134823919c109a6027842704a21444571865d0cce05740bd8aa1032e35c211ccd771be63d8c00b8238839b109c288418b9be6312c1348ce082ab40a40aa84270196026c0e68dcf197201f40c5415581963bca00cc26f1caa026c1388217003237c466f81551ed109c600c8cdf1be206745c58f6484df032c778426b820e393c7ae826b01363362135c0cb1dda37bc108826b0042005c7ac8175015909ae6f782110462008400b815f1ebd09a6009802100e5099e217812884cb008455f819d000e1a7c333861100c1098e0a48358841f083c78f4137807604dc0ac4247809e0124617414182823a2211bc237040a091a12cc047049d068e87486730345093e0ca88f704323eda10dc21b16ca0034691421b802e086a0edcbff00122d8207cc1db01f2003400b8b3e848f082471142379a3e081c6a14019846e006c00c8d30846f395400b8d74839b073471541a7855e069c11b8c02801f091c00d800f1711091e71d800d176909065248240827b04f46de4245842a3b4a121cb97001634c2120d08d1c3108fe0248bec823b0124026804f17dd01f6026804f197101863668335023a01f40304239833a02b2017c4bf098200ba056c197015904be00b812e8417082c7fd40b9896e02e211bc01b1fa108c601481c6818b0f0c062422f83763ec4117415584a200840aa4227a0062df2111c22316a600845bd4223803a007c640421d86de3ef210dc00b1711085e014868c842708141e0824a840330341008c0e842335ec0838d6e841f40a478e420d8036005c6b6420189b600b20fbd0291df907d66bf8d81122e35f2028c4db205200b4225809500a107b62e9853b09b604a42cc844f0b89059e1b3816683cb0c9c7f941e38a7615620efc4d50dc106262fd8188820b349c00c8e4a80a7014c1d54063811a04141b88063072e050e014814283bb40a473041db81f22d0c0058bfc83af0bcc81a41cf984a004469341cd802e352a0e2c01b153106f601487be81f703ec6a940f58bee19cc10380f51f6506d6026823282ef00a4048414f84a205da056c65d0cce053c37480ac82c7094400681628363013c019418b804219f20c4c69f07c1061e124812883030074026867c82ef0074006815482d7081c006807482cb0f044934163803e05520afc25102ab013c22490b721d105460149028829b006c128814d043207dc336866f0caa3e740a886e9042d05360ac815b02ba06ec36d8fc9042d052632f867515dd051e02786ab2085051625b88f2800b0be4176907507d2001209aca21124d014625b8050816300f405888b0825f08140f1412b84a2283208cc047032a004c857411381563a9a078c47f01e1029e01880a7020e3cda086c04f02f90426247849107ad03ae0cb80ea81c7065c071410387d2061a07ec3b3208503e6008801300122d7a078c56b0ef1038e0b080ea81b7062c06d8f5907863d8206dc3c11549033600d800f1721030600e860a817f013c0068a9c80e7011c7d1807281730d240a2816b05ca40ac06d83d681573ac42138ea881532fec0108c1a8133) (ReplayFast.packedGroup 6 0x57608380290f7e3bc2099c06309b600a480080251e0d04b60188f4a824733940188cd4822f004c62a40b981722e3a021c6d5022e32e40218eea822f2ebc36a8bb2822335e40da8b6881e308cc5ea40b380022ec204fc09d014d026673d815f1c65025e26981450a4203c4291408184a20984374812c80f73c644a88bb4806f2b9c03d8099006e00a403d807fa0523de201bc02900f640a4794807b123e05743778219006e045c7164037805240a4730891f02ba1bbc10c80292052085c08881d1006204cc4f7809f012e0a9c12e8363010202cc01b812300fe069c167819f1389048e1d98123022a10741d786a90d5e198c33a835303f228b40cc4165806200a46b58165038e3d320b2c0331e91058e6fa8df9036234420a1c20711f504ce0e8813280f70634573807b0dde247c10c815d028638c40b18ee28287247c0ae807b02863dec791825104c235ea0b1c2cf1aa1050e72d807b95ce063403d40d5849202c203dc111006203540b18f1300623ba47a2804f1e9e109c03d8d6b040a41940fd8137031e19cc624869d0286418c7d640d582c61bbc48f821902ba035476f8117859e353206ac11102c6247c0ae802901aa013c08b8f2b1aba109c00b823b1e4e3ca448b8f25032e02b437b8fc103ca3eb208bc04f123e05743778219022e094421388ab0162065c102820703e9045e1678d8281ab3dcc06a8f20816300a40fd8fc30ce60ecc34e80b081ab09440148d791bea005c58482051eda04dc0fd8c4d0ce60d5c31582e50766113406a8bcf022e43320b1c1110dde08647318e3d1c5a3964213812a82b3004c00b8c0482ab06540238d830c2e3caa0a7cee300b63c0207cc0f91c8101c61288070829b004c12c41439dd23d147a78deb02c62f1209fcf8518a6096477d407d8be23e7403e4137808e04da096c205047904ae0278251203219cc337869d1f3a1be418a8fad06c6211c10a8e5c8103074404040399dd23d3c01c8f48823b3c8c7bd8ef71af62c247ba409f8266027a072c0e5173103ee00e8c8c81f3016c73240e59cae059469940b5803a02d205ec02905c642ec4ae837b0179035e690800b170d033672c8d29014e002c5c7408981122e6202ac0551a3d031e026823e8173002461340b5808a02d205bc23702a502d600481c28113002c6994071808e01c4004869880fb09440be822f0be901c6023901c80770f0c386401981720892000c001004a0064057803b15ce0ee483a80cb007a009c08e403b804a006400080af00b601c457383b920ea00f406580270076007c00e8beb18fe0334631403b801a19f4213800d0bee19740f381ef011e01f405f8073040200ea03ecb3b202a3562038c02500320004057805b15ce0ee483a80cb007a01c403e80d701ca185c0ca8027167a00845a0407d8032023c33e85f716c6109c0568b7503c62dba038c0f9004f0d5440040018002016c0388027009a013c03e8089021e36e43078d348113013407d868e80fb0884653402780e20004006805b00fa02d400f8d0906b218b400682050782009c04440b58bf619f484290b506b2109c19784d91a82080c6a3407d80e2000469c8205046a36f2038c05b00e20134027807d0daa09b40658c6880fb01c413680cb00f901c6000805b00e21b5405a801f003a09b463140b5801a17dc2fd867d210a197433986d1216a107c210832f0592259c1da81610e5a04fc18384d10bc20754808832880e3006400080710002003402d85f70cfa1974339842712ce08141038d77016a25440658d4a80e3007c136822680030004027804d003201c45a7810f173501c6000804f009a006402d80b70daa09b45a640018032009402d80710002031c5cf8b61040a0f040448a5b20761314372832f0a962e9448b8ba6818f09b406386d501af2d340108b5c818f2d540108226816f00640658bae80e3009402d80b7018e109c038867c818f00645e68bab003606e48428be7065e14dc2798be4816f009402d801900e219f420e85f70ce602dc10c9029025210c44a582490aa204b40fd40b78bee19cc0c381fc8163423c1894077809a031a012c07701ae02c402d8025025632ca012c0d700ee02c402d837d021e21a474883df009e02dc76b90151db6109c12890db004a1aa44238f9d0df2091205bc86907be058405b8d448257003402681810466109c1038edb202a3b5a06bc07701ae050c065812b15ce34140b18c8a8287035c03b800d00b601340c08075084e368206bc0770162035c065812b009e2b9c80a8d03040e08d4645412b95ce330a06bc58500ee0034058804d015601d409580cb028602b406b4143a02a3c3a03bc01917522b9c5ad8b7300ee2e0a09bc19520c904ae026816a81f7319c26f826281ef109c0c040d1884e007433e40b59ae2080c6b940b1803202c405a8241021e32cc0268ba9003a3abc02d85fb06b2351205ac0cb016302c402d80b51d5e034402782131a69034605880b51d5e016c0068d45040a0f0404483590c5a009c2fd40b580b6034436a80b504da31da068c0b504da337a05ac0b1001a016c026801d02d617ec05a86d5216a03440a787bb01af36846cc82031b39034600690850cfa0cbc21380fb1e2102d6058800d009a01d46ba40b180b600645d4801901621b545b940b180322f2a038c0190389016e03882fb00b502ae00e817480e3))) (q (q (ReplayFast.packedGroup 6 0x814021803909ae218c7a680311ef1011e10880311ad500ae0e585fd095623d4015892c8067032c0078001005e010c0148033008e135c1a890c9121610b4085806f035a06ac2e0850711e614640df853c808f081c01cc03900620472021c4dd00a500ce0968f76805f003c000802f009600cc0a68c4f029a315426e825102e2010c0838c49026a04fc48b822b021a3142021c02d18a6022c1128c508067055462b402f8002032c61d80451a9a023c0108dd080030004017800f006602746698cc9014e2d4c006804f008e332a017c03300960004017809d014e010c5dd80511e2e0bcc00e800d02c2001c06080c91ac101460538bbb003a00340b08f2d009615dc05f818f1e6e0d5c15b82f10e5a02840364043806200040198043005e02740258051001a007402b87231e29015e00e800d009615dc391818f032e3cbc799907506ae12dc26980af07721814287845300790146021800100660274053804b1772086c023c2230e4500be01980430002027405380e9008e31145dd80a3003a00ba023c051008d00be0ca89470cae19643068f9d005e431c0dd815715a201640f881eb0ea1014600e80a701d2012c3918c43032a15da023c0a701d22d1c1118072808700cc000800f1e7a010c623804700623c7a023c041014e2f0c00e800d1e6a012c05f85771e82063c1ab84b709a6142c0f9806c808702740ca80130096029c2bb8bc2806700cc00080cb196d00ce04e8043000200cc04e80a701962eb4770800d01ed00ce000800f01963b9a000c033008e01441288001013a02a45ab816104c231ba028c047001e000404e8cf6808f00cc04e80a9009600040238bd7001a01d46c240478066003c04e805104a2012c023800d003a047c0d1404780660004007809d00a209440548bd900ae011c36a8b6a80af0ee4054800120ea02bc01e8b81004204640138b4880a302a4025800117b6003403a8d8c806700cc04e8001019632f2019c09d0086027401980510daa00040658d4e80a300040e9404780022f1a019c09d0066010e065814e806702740548033019600040598f03096e010c61e835705ca0ecc0b08dd31a9e03cc0974043801a01140214033813a02a40658001176241d40198c3d1ba6009c6a78ab51e0a3c1c85e83b90079010e03a8d4e8067003402281a10aed003e0218033008e324402b8e3d013a029c5c4801d001e38ec720804b00f2390c10180511c8901e60538b891c760bcc0078a451c7d015e023803300ae390c0f18e4680af011c01980431c7a027471f809f1712324472380af1b4e015c610901520ea112c013810280af012c0048264808f00cc02b8f2300ae00cc023805d80623c4a023c0570066011c79284b7038e3ca2023c057006601742738f29202a011a02ec057006606f479440578066010c02b820300ba333403c8cc50f76027466440798406333404f807916a6332402780ee80bb015c10180330106010c03d8f371e2e1eec02e407b80ae080c01980830086024c18480a7001e088c0ba865d006201ea049c20304ae012c04e80a717723c54007801d024d020e80a80578066010c02b8093012a33143dd8083199a2fc426a82bd2002334204ac309014e2d4c006804f19a2078c66689510caa088c003409380ae0c2405380330086024c04a82230612029c00781750cba02b418480a7001e013c118807b177a036c09940958126015c18480a7008600cc11181e3009e025400680ab015a061411940958612029c0f1804f177a2efc0cb8afb16c9024e02b80330612029c7a18bc1001a02ac0b0865d1146359a02bc03300ae017604e8f2c80af00cc021809d014e33247988bb90096015c797805d03c63c546ef83bf0eb9017604e8f3280af02740538bb91056377a028c3bf026500ce019809300520772023c5d309b614ec02884b314de039c02e81e9012a234a019c0470126015c021802919c6013c636803319ce071c675407f99aa01ae25b81b680af011c0498043042e015c014807e80af012c02b816d02ca03c408882b706ae0bfc30283d708aa0424217806f00d6063c0ec906502ae092414d8114822305b40258117024503c6014804b02c60084814808f1b01015e078804b00ad03c60b6804b01e2044400b83c302f208cc5bf4135840e0efc4de86930dce130c0f0412382b205c447d819b03c6315208bc1950026012c0a181950096185c6bf40478126010c2708117192a011c0298122808f2fd402381230032339c0198c6c822f024c08b84e100524004730411789c200a481b8093022e1384014900100a604d208bc093022e13840149001026b04d4270802920023de209ac0311e99045e1128093008613840149001022e08ac025816d11f504ce00e813480af015c1198bd0821b27ec51441078036004c624408d86920232049c0290126041c8148c9e820f02740149029004a33d2049c043013a024c10b80f9015200a48148e7d1b6a34c41218209078605e2049c217009602740548029000240a47c7816b17b1018e33986670c3e0432021c04300c6032c76f40638086018c0658edd00623b8a031c0290086018c04880cb1c5232dc7708bad02c20134006801d0bde18346e68d4905a641d417880928087010c0658029205238da021c0cb008600a40fb405380521f241a580530645010e08381331dda057405480431a95) (ReplayFast.packedGroup 6 0x8c0088b4480af34ec1028e9680a70274029402f88a2115c2ae401d9d163a343108e92802b228426f8037004200ba006d0291d75001e0cb804f000e109c12885111639001e0158197009e001c124906502f608143308b610caa2542003c02b009e001c20e85110cba28644a88b60800f0094015804f001a04a432e8bab1246001a006c025143204a46a340099c46002475680311d95002602b8059028a00745d3800d00123a3c0278eb91d96005476c8723003e371a00ac53b0029007600e805780ae009a02cceb900b2027c5d340599d720024747809d004e013c768882b1b8d00560128e9e80133b2c76b80151872016c0048ed8802b015c0138015174e00760158eb8802b388c009805b1db2015c0138059006e013400e85f10c26046c7688ed70a76000c0a280151d59016e7118057004e016401b84271d7200ac5d3800d030101660878eb880af027475c4055966a065c0c140279d7e003e70e8eb3014e2e84762800f1d86370455a8d3c801f009c75384b904a6003a013ce1d1d3201545d082131a79003e0138c331d12065401a800f1742251c32e89231b81009e7598ec5001e41d402380270071003e0078eb280ab029c7594021804200de01b8057194d00de00d805d195e016c65a8c6700aa12e401b8cab194a2c2465180591951017602a89171965016e80a805580aa319c65683c3006e32ac654802b194a2d3c6568cb30036081c0f7865d0cb63f0436490430a9a02ec65a4057806232b202ac00119610056024801480a33a940878ca68047008c00581da805b36ec003cdbf00aa368c6df8051005600945bb80071b72043c26f802d18fa01dc6e340079b7e01446d1802b16ee05840068025009e016c6e28057017e03ac6e580650492099c003405b9b7e01446d1802b16ee058401281e31b9609441308d0880a336f46df8da3013e2ddc0288dcb00b6371404e8dc1065e01746dc81970b5101766d18dbd00b6371404e8dc1065e027c5bb813d00bd01466de813d1b7e370c5bb809d1b8201440128dc7122e3714197805d1b72017e0878c7d00ca01340eb405d84a2096a02dc09f1b862ddc1018dc7077e081c12540579b7e027402b8db91b7e370c6e080511b8e12e46d1805984a6009202bcdbf04a202746e080a7009e2ddc02b80e31b45015e68480171b4501466df805900b636fc5178a330052014463e8057009e043c6dc405180a20244033405b827a05dc5bb800b1a1101460268427121e3f5482483b70776014202cc13d1b7a0f6c027804d1b72043c63e40578122109c6dd872300ca043c6dc8d0904a20f0c58740438016010a02ac09d1b81014e02d8ebe807700ec0a486e6809734ec0628eb8808f0dec04280bc808b013c05240438786051a01fc375006500e605783b920ea00f2003c21d06f6001a01bc09d1951009e24d8026806b091c0a0403381c200fa015c3090135000601b80008037006c0008c8c8037006c0008e1e8037000400d802b00623862015c4db1c36027470e804d1a3e1b8471183c31c2e029c1048b8502a6368a00dc0011c36027470e804d1a3e389c213801b1c3204e442d86af0bf603ec0538b848037027470e8e27084e013468f801b1c4641fc11686af06c600d45c2805513cd006e713809d1c3a01340078b8500aa0342007c4b9012100260d2825f21d607b2001c41d02750006000800f0006398c71e80cb1c5a094464a804b1a4e006c08280091cb2396c213812b01620864067815b208606ec823401b9c7a398c7168033004236aa004c1050086073a001c001001e000c7248c911c8202740538e3f1712109c10d81808007027c0008003013a03e40658009191e03b464b400981f200240268427039a199c33980d3170e035c0c04009971e033401c8e2e8007000c000800f194239d45cc801d019638e402580890bf61a4c072800f000241d474080270772001e057803c8007027c0008007013a03e406580450056006c00180b90012073406c8c1e8037007407b8c27003638ba015cc8f0056325a022cb8f170e00ae06380de8037011403e40078002003c6508e75185a2e640228009003a17ec2fb80070d3e199c308809d1cda032c71c806300c206041248099003606ec0b9815702b623ac01583311cad00ae04b8533035d006e20e801d000e18442f78615014602d4043830b024a040402f4001801e000400d8f23198e3cac6ae801701963b7c0158f21084e011c789885b0d5e2afc6ee4047884e012c00b8ddd157e0674357869f015a410c1898f2507660c9c302402b9e463b7c02e8cc7009608947928ddd032e008457d8f2709ba00b4794401b8002003c00d8ced19ca032c65d804719ca31b41288205161200ac09b8ce7083a242c5fa404799c6109c636802b84a2081458481371f86339c5fa83b3078201fa00dc047000200ac065801b1ed63bdc0408d7a8037011c000802b0196014c02b8d7900b2011c0258001003635ac6c0842704a200a4058814b02da05ec29b86670cca3f0407e81c080b3057c0108d1080af000401580cb008e3534029c053009609442ff40539dea01340478021084e2aac5538205002e26f4357869f21b6410c18a83f5077a01461b28166808f000400780cb1dfe360c025808f004237fa01cc01d0067012c03e402f809a03d2015c033005e0004007802b0072010c02340398052)) (q (ReplayFast.packedGroup 5 0xc400080050096014c016800d00620004002800b061200ac5cf8241003e001c089867d009e000c70c400780a600c4002800102a23aba002c001001a002c009800700020044004800d005200140078053005a08c404e8027002a38545c28e27003e010c68f40158002002c029802d040e0054027823500b62eaa00ac00f0002014c0168b9b156a34d2003c00100220024014800d000a003c005802d002a081c0038017173608d404e8034802f002c0008029002e022c00c90291755006600582070002014c016801f156a3e445ff40178002014c0168ba5156a3502003c001002200240058207001e003402980290082009c814803912ba0d5409083b300de00740c78045000e3b5200ac001002200a40068005001e002c0168e15170a006c710803f004e013c00a8c1d017a0ecc05b8d1e802b00b400f8001001600a400a4011801a00a4002800f0002002c0168917002238545c2801b1c42007c10e8047183a005603890291c4d004600089170a6e00a4006800502d202bc007800b005a41d407f8015002e0b9400c803d06aa00bc0d98055006a00440ff817f1f421fec29880dd0f4213043c540198772003200bc00d07a200e200ac00d005200cc06183710261003e00680190052001400080150012002c016800f004e043c26f8021006e006c026820701ea08d400b8b6080330004006801300150056000800d00160174009ce25004a0142007c09d001b014c00580310052004c00a80011d4a003475e82511d7600640048255001e013c21380b100ae386a00cc00b0116016200ac0590026000474384df001a3af400a805f001100560298001001600ec69d400d800200a4006401380a600c402c80011d4a3adc01180191862009c009804900c2014c0008e8700623a94005802d00523aec02f902900123af41038015084e0352030c053000200c47528019004e008c6188145001600a40ca8ebb205214dc75e8009040e0112005c06101963a5c030805300c60274087800f006e013400540638196018603080011d050186030800100a23a5a030c0011d2e013c005c02d00562e7400f805300523a848148ea30e46002c69b405f80523a1c1298eba80a7014c0008e9a80a700040298eb480bb00a4129405b884e0944058402d800200b2028c09d004d012e013809d1d49000e0128309014e292474280510302000c0894023896e0d5c70d84d31d6a01a4013805b0046012c2138ebc80b7134c70d8357096e01ac0ef854f1d7a143c74b8057031e06a40228e8680b3000470d40239d6a008c0188ea48047078c0008ea100460004046802703c6009475d402383c60004712401183b6) (ReplayFast.packedGroup 0 0xa6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29444 : (runProg 6 (evenMask 217) (s29444,get4 s29444 0) p29444).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1638 := (m.upC 31 0 [27, 63] (by decide))
  have Z1640 := (m.upC 31 0 [23, 63] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1646 := (m.upC 31 1 [30, 15] (by decide))
  have Z1647 := (m.upC 31 1 [30, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1650 := (m.upC 31 1 [29, 15] (by decide))
  have Z1651 := (m.upC 31 1 [29, 63] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1653 := (m.upC 31 1 [27, 15] (by decide))
  have Z1654 := (m.upC 31 1 [27, 63] (by decide))
  have Z1655 := (m.upC 31 1 [23, 15] (by decide))
  have Z1656 := (m.upC 31 1 [23, 63] (by decide))
  have Z1657 := (m.upC 31 1 [15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2309 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2459 := (m.upC 47 0 [46, 63] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2475 := (m.upC 47 1 [46, 63] (by decide))
  have Z2476 := (m.upC 47 1 [46, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2478 := (m.upC 47 1 [45, 39] (by decide))
  have Z2479 := (m.upC 47 1 [45, 63] (by decide))
  have Z2480 := (m.upC 47 1 [45, 15] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2482 := (m.upC 47 1 [43, 63] (by decide))
  have Z2483 := (m.upC 47 1 [43, 15] (by decide))
  have Z2484 := (m.upC 47 1 [39, 63] (by decide))
  have Z2485 := (m.upC 47 1 [39, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2634 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2635 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2637 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2638 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5946 := (m.poolC false [58] [15, 63] 0 1 (by decide))
  have Z5950 := (m.poolC false [60] [15, 63] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 60] [63] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [63] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [63] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 24] [63] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [63] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [63] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [63] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 20] [63] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 24] [63] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [63] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 36] [63] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6207 := (m.poolC false [9, 40] [63] 0 0 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6213 := (m.poolC false [9, 53] [15] 0 0 (by decide))
  have Z6214 := (m.poolC false [9, 53] [15] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6221 := (m.poolC false [9, 57] [15] 0 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [15] 1 0 (by decide))
  have Z6223 := (m.poolC false [9, 57] [63] 0 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 60] [63] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [63] 0 1 (by decide))
  have Z6241 := (m.poolC false [10, 18] [15] 0 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6243 := (m.poolC false [10, 18] [63] 0 0 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6267 := (m.poolC false [10, 40] [63] 0 0 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6373 := (m.poolC false [17, 40] [15] 0 0 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [15] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [15] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6429 := (m.poolC false [18, 53] [15] 0 0 (by decide))
  have Z6431 := (m.poolC false [18, 53] [63] 0 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [15] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 24] [15] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 24] [63] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 33] [15] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 33] [63] 0 1 (by decide))
  have Z6457 := (m.poolC false [20, 34] [15] 0 0 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6459 := (m.poolC false [20, 34] [63] 0 0 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6474 := (m.poolC false [20, 53] [15] 1 0 (by decide))
  have Z6476 := (m.poolC false [20, 53] [63] 0 1 (by decide))
  have Z6482 := (m.poolC false [20, 57] [15] 1 0 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 33] [63] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6514 := (m.poolC false [24, 53] [15] 1 0 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 60] [15] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [15] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [15] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [15] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [63] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [15] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 60] [63] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 53] [15] 1 0 (by decide))
  have Z6618 := (m.poolC false [36, 57] [15] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6634 := (m.poolC false [40, 53] [15] 1 0 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6642 := (m.poolC false [40, 57] [15] 1 0 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 60] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 60] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 20, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  intro h9 h50 h51 h52 h57 h67 h73 h77 h82 h116 h119
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := posOk (f:=f) (i:=73) ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mpr h73)
  have u77 := posOk (f:=f) (i:=77) ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mpr h77)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u73 (R u65 Z21 65) 73)
  have u69 := (R u73 (R u65 Z28 65) 73)
  have u81 := (R u73 (R u65 Z31 65) 73)
  have u97 := (R u73 (R u65 Z32 65) 73)
  have u74 := (R u77 (R u73 (R u65 Z437 65) 73) 77)
  have u75 := (R u77 (R u73 (R u65 Z443 65) 73) 77)
  have u89 := (R u77 (R u73 (R u65 Z449 65) 73) 77)
  have u105 := (R u77 (R u73 (R u65 Z450 65) 73) 77)
  have u13 := (R u77 Z618 77)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u53 := (R u51 (R u49 Z2495 49) 51)
  have u33 := (R u51 (R u49 Z2497 49) 51)
  have u17 := (R u51 (R u49 Z2498 49) 51)
  have u115 := (R u51 Z2575 51)
  have u55 := (R u52 (R u51 (R u49 Z2576 49) 51) 52)
  have u59 := (R u52 (R u51 (R u49 Z2577 49) 51) 52)
  have u35 := (R u52 (R u51 (R u49 Z2578 49) 51) 52)
  have u19 := (R u52 (R u51 (R u49 Z2579 49) 51) 52)
  have good : Claims4 f s29444 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z5182,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1309,(R (R Z6190 u74 74) u89 89),Z1309,Z1309⟩,⟨(R u48 Z2255 48),(R Z6905 u74 74),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3333,(R (R Z7370 u75 75) u105 105),Z3333,Z3333⟩⟩,⟨⟨Z316,Z5440,Z316,Z316⟩,⟨Z1570,(R (R Z6414 u19 19) u35 35),Z1570,Z1570⟩,⟨(R u112 Z2436 112),(R (R Z7057 u75 75) u89 89),(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3615,(R (R Z7566 u59 59) u82 82),Z3615,Z3615⟩⟩,⟨⟨(R (R Z614 u74 74) u75 75),Z5731,(R (R Z614 u74 74) u75 75),(R (R Z614 u74 74) u75 75)⟩,⟨(R Z1865 u116 116),(R Z6584 u35 35),(R Z1865 u116 116),(R Z1865 u116 116)⟩,⟨Z2776,Z7164,Z2776,Z2776⟩,⟨Z3873,(R Z7660 u105 105),Z3873,Z3873⟩⟩,⟨⟨Z1077,(R Z5978 u19 19),Z1077,Z1077⟩,⟨Z2030,(R Z6771 u75 75),Z2030,Z2030⟩,⟨(R Z3103 u116 116),(R (R (R Z7263 u35 35) u59 59) u74 74),(R Z3103 u116 116),(R Z3103 u116 116)⟩,⟨Z4923,(R Z7790 u35 35),Z4923,Z4923⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z5240,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1395,(R Z6224 u74 74),Z1395,Z1395⟩,⟨Z2306,(R (R Z6948 u82 82) u89 89),Z2306,Z2306⟩,⟨Z3394,(R (R Z7496 u19 19) u82 82),Z3394,Z3394⟩⟩,⟨⟨Z353,Z5479,Z353,Z353⟩,⟨(R u32 Z1638 32),(R Z6452 u89 89),(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u112 Z2481 112),(R Z7094 u82 82),(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3672,(R (R (R Z7586 u19 19) u59 59) u89 89),Z3672,Z3672⟩⟩,⟨⟨(R u77 Z706 77),Z5785,(R u77 Z706 77),(R u77 Z706 77)⟩,⟨(R (R Z1920 u69 69) u97 97),(R Z6634 u105 105),(R (R Z1920 u69 69) u97 97),(R (R Z1920 u69 69) u97 97)⟩,⟨(R u119 (R Z2835 u115 115) 119),(R (R Z7203 u74 74) u82 82),(R u119 (R Z2835 u115 115) 119),(R u119 (R Z2835 u115 115) 119)⟩,⟨Z4744,(R (R Z7697 u35 35) u89 89),Z4744,Z4744⟩⟩,⟨⟨Z1114,(R Z6036 u74 74),Z1114,Z1114⟩,⟨(R u112 Z2070 112),(R Z6810 u19 19),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z3158,(R (R Z7292 u59 59) u74 74),Z3158,Z3158⟩,Z4962⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),Z5348,(R (R Z191 u66 66) u67 67),(R (R Z191 u66 66) u67 67)⟩,⟨(R u96 Z1450 96),(R (R Z6266 u75 75) u105 105),(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u48 Z2359 48),(R (R Z6983 u35 35) u89 89),(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3452,(R (R (R Z7515 u82 82) u89 89) u105 105),Z3452,Z3452⟩⟩,⟨⟨Z470,Z5621,Z470,Z470⟩,⟨(R u96 Z1656 96),Z6492,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u52 (R u51 Z2635 51) 52),Z7115,(R u52 (R u51 Z2635 51) 52),(R u52 (R u51 Z2635 51) 52)⟩,⟨Z3756,(R Z7607 u19 19),Z3756,Z3756⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5843,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1951,(R Z6715 u75 75),Z1951,Z1951⟩,⟨Z2958,(R (R Z7222 u19 19) u74 74),Z2958,Z2958⟩,⟨Z4799,(R Z7726 u89 89),Z4799,Z4799⟩⟩,⟨⟨Z1175,(R Z6074 u105 105),Z1175,Z1175⟩,⟨Z2145,(R (R Z6837 u59 59) u89 89),Z2145,Z2145⟩,⟨Z3207,(R (R Z7324 u19 19) u75 75),Z3207,Z3207⟩,Z5028⟩⟩,⟨⟨⟨Z270,Z5413,Z270,Z270⟩,⟨(R Z1514 u89 89),(R (R Z6368 u35 35) u82 82),(R Z1514 u89 89),(R Z1514 u89 89)⟩,⟨(R u48 Z2404 48),Z7035,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3517,(R (R (R Z7537 u35 35) u59 59) u82 82),Z3517,Z3517⟩⟩,⟨⟨Z522,Z5658,Z522,Z522⟩,⟨(R (R Z1761 u66 66) u97 97),Z6538,(R (R Z1761 u66 66) u97 97),(R (R Z1761 u66 66) u97 97)⟩,⟨(R u113 Z2724 113),Z7136,(R u113 Z2724 113),(R u113 Z2724 113)⟩,⟨Z3842,(R Z7635 u89 89),Z3842,Z3842⟩⟩,⟨⟨(R u52 Z1005 52),Z5867,(R u52 Z1005 52),(R u52 Z1005 52)⟩,⟨Z1976,(R (R Z6751 u19 19) u74 74),Z1976,Z1976⟩,⟨Z3026,(R (R (R Z7241 u74 74) u89 89) u105 105),Z3026,Z3026⟩,⟨Z4868,Z7760,Z4868,Z4868⟩⟩,⟨⟨(R u32 Z1221 32),Z6138,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2193,(R (R Z6867 u59 59) u105 105),Z2193,Z2193⟩,⟨(R u48 (R u32 Z3283 32) 48),(R (R (R Z7346 u75 75) u89 89) u105 105),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩,Z5067⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z5192,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1317,(R (R Z6198 u35 35) u74 74),Z1317,Z1317⟩,⟨(R u112 Z2269 112),(R (R Z6910 u74 74) u105 105),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3341,(R (R Z7378 u75 75) u105 105),Z3341,Z3341⟩⟩,⟨⟨Z322,Z5455,Z322,Z322⟩,⟨(R u32 Z1576 32),(R (R Z6422 u19 19) u105 105),(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u48 Z2459 48),(R (R Z7061 u75 75) u105 105),(R u48 Z2459 48),(R u48 Z2459 48)⟩,⟨Z3620,(R Z7570 u19 19),Z3620,Z3620⟩⟩,⟨⟨(R u77 (R u73 Z650 73) 77),Z5747,(R u77 (R u73 Z650 73) 77),(R u77 (R u73 Z650 73) 77)⟩,⟨Z1871,(R (R Z6596 u35 35) u59 59),Z1871,Z1871⟩,⟨Z2782,(R (R (R Z7175 u19 19) u74 74) u75 75),Z2782,Z2782⟩,⟨Z3879,(R Z7668 u105 105),Z3879,Z3879⟩⟩,⟨⟨(R (R Z1091 u69 69) u81 81),(R Z5994 u35 35),(R (R Z1091 u69 69) u81 81),(R (R Z1091 u69 69) u81 81)⟩,⟨(R u48 Z2039 48),(R (R Z6795 u82 82) u89 89),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z3109,(R Z7269 u74 74),Z3109,Z3109⟩,⟨Z4935,(R Z7800 u105 105),Z4935,Z4935⟩⟩⟩,⟨⟨⟨Z158,Z5281,Z158,Z158⟩,⟨Z1413,(R Z6232 u74 74),Z1413,Z1413⟩,⟨(R Z2318 u13 13),(R Z6954 u82 82),(R Z2318 u13 13),(R Z2318 u13 13)⟩,⟨Z3417,(R (R Z7501 u82 82) u89 89),Z3417,Z3417⟩⟩,⟨⟨Z365,Z5493,Z365,Z365⟩,⟨(R u96 Z1644 96),(R Z6458 u35 35),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2485 112),(R (R Z7098 u19 19) u35 35),(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3701,(R (R Z7590 u19 19) u105 105),Z3701,Z3701⟩⟩,⟨⟨Z742,Z5801,Z742,Z742⟩,⟨Z1925,(R (R Z6646 u59 59) u105 105),Z1925,Z1925⟩,⟨Z2840,(R (R Z7207 u74 74) u82 82),Z2840,Z2840⟩,⟨Z4751,(R (R (R Z7703 u35 35) u59 59) u89 89),Z4751,Z4751⟩⟩,⟨⟨Z1131,(R Z6048 u82 82),Z1131,Z1131⟩,⟨Z2084,(R (R Z6816 u19 19) u59 59),Z2084,Z2084⟩,⟨Z3180,(R (R Z7310 u75 75) u82 82),Z3180,Z3180⟩,Z4979⟩⟩,⟨⟨⟨(R u1 Z201 1),Z5363,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1466,(R Z6276 u75 75),Z1466,Z1466⟩,⟨(R u48 Z2364 48),(R Z6992 u35 35),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3458,(R (R Z7521 u82 82) u89 89),Z3458,Z3458⟩⟩,⟨⟨Z475,Z5634,Z475,Z475⟩,⟨Z1723,(R (R Z6500 u35 35) u89 89),Z1723,Z1723⟩,⟨(R u52 Z2645 52),(R Z7120 u89 89),(R u52 Z2645 52),(R u52 Z2645 52)⟩,⟨Z3761,(R (R Z7613 u19 19) u105 105),Z3761,Z3761⟩⟩,⟨⟨Z894,Z5850,Z894,Z894⟩,⟨Z1956,Z6723,Z1956,Z1956⟩,⟨(R (R Z2968 u50 50) u57 57),(R (R Z7227 u74 74) u89 89),(R (R Z2968 u50 50) u57 57),(R (R Z2968 u50 50) u57 57)⟩,⟨Z4804,(R Z7736 u35 35),Z4804,Z4804⟩⟩,⟨⟨Z1186,(R Z6096 u59 59),Z1186,Z1186⟩,⟨Z2156,(R Z6841 u105 105),Z2156,Z2156⟩,⟨(R (R Z3232 u55 55) u59 59),(R (R (R Z7330 u19 19) u59 59) u75 75),(R (R Z3232 u55 55) u59 59),(R (R Z3232 u55 55) u59 59)⟩,Z5046⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u69 69),Z5417,(R (R Z294 u66 66) u69 69),(R (R Z294 u66 66) u69 69)⟩,⟨(R u32 Z1523 32),(R (R Z6374 u82 82) u105 105),(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u48 Z2408 48),(R Z7041 u74 74),(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3525,(R Z7543 u82 82),Z3525,Z3525⟩⟩,⟨⟨Z532,Z5700,Z532,Z532⟩,⟨(R (R Z1812 u97 97) u115 115),Z6550,(R (R Z1812 u97 97) u115 115),(R (R Z1812 u97 97) u115 115)⟩,⟨Z2748,(R Z7142 u35 35),Z2748,Z2748⟩,⟨Z3854,(R Z7643 u35 35),Z3854,Z3854⟩⟩,⟨⟨(R (R Z1038 u82 82) u116 116),Z5871,(R (R Z1038 u82 82) u116 116),(R (R Z1038 u82 82) u116 116)⟩,⟨Z2004,(R (R Z6755 u35 35) u74 74),Z2004,Z2004⟩,⟨Z3037,(R (R Z7247 u74 74) u89 89),Z3037,Z3037⟩,⟨Z4884,(R Z7768 u59 59),Z4884,Z4884⟩⟩,⟨⟨(R u96 Z1236 96),Z6158,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2232,(R Z6884 u74 74),Z2232,Z2232⟩,⟨(R u112 (R u96 Z3309 96) 112),(R (R Z7352 u75 75) u89 89),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩,Z5094⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z5209,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R Z1356 u74 74) u89 89),(R (R Z6207 u74 74) u105 105),(R (R Z1356 u74 74) u89 89),(R (R Z1356 u74 74) u89 89)⟩,⟨(R u112 Z2279 112),(R Z6916 u74 74),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3372,(R Z7389 u75 75),Z3372,Z3372⟩⟩,⟨⟨Z335,Z5464,Z335,Z335⟩,⟨(R u32 Z1580 32),(R Z6432 u19 19),(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u112 Z2473 112),(R (R Z7084 u82 82) u89 89),(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3639,(R (R Z7576 u19 19) u59 59),Z3639,Z3639⟩⟩,⟨⟨(R u77 (R u73 Z657 73) 77),Z5751,(R u77 (R u73 Z657 73) 77),(R u77 (R u73 Z657 73) 77)⟩,⟨(R (R Z1894 u33 33) u53 53),(R Z6602 u105 105),(R (R Z1894 u33 33) u53 53),(R (R Z1894 u33 33) u53 53)⟩,⟨Z2786,(R (R (R Z7179 u35 35) u74 74) u75 75),Z2786,Z2786⟩,⟨Z3885,(R Z7687 u59 59),Z3885,Z3885⟩⟩,⟨⟨Z1096,(R Z6004 u105 105),Z1096,Z1096⟩,⟨(R u48 Z2047 48),(R (R Z6799 u82 82) u105 105),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R (R Z3130 u53 53) u57 57),(R (R Z7275 u74 74) u105 105),(R (R Z3130 u53 53) u57 57),(R (R Z3130 u53 53) u57 57)⟩,⟨Z4942,(R Z7824 u105 105),Z4942,Z4942⟩⟩⟩,⟨⟨⟨Z165,Z5301,Z165,Z165⟩,⟨(R u32 Z1425 32),(R (R Z6242 u19 19) u75 75),(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u77 Z2336 77),(R (R Z6962 u19 19) u35 35),(R u77 Z2336 77),(R u77 Z2336 77)⟩,⟨Z3427,(R (R Z7505 u82 82) u105 105),Z3427,Z3427⟩⟩,⟨⟨Z379,Z5505,Z379,Z379⟩,⟨(R u96 Z1648 96),Z6464,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u113 Z2515 113),(R Z7104 u19 19),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3708,(R Z7596 u19 19),Z3708,Z3708⟩⟩,⟨⟨(R Z748 u13 13),Z5813,(R Z748 u13 13),(R Z748 u13 13)⟩,⟨Z1931,Z6680,Z1931,Z1931⟩,⟨(R u119 Z2869 119),(R (R (R Z7213 u59 59) u74 74) u82 82),(R u119 Z2869 119),(R u119 Z2869 119)⟩,⟨Z4762,(R Z7709 u89 89),Z4762,Z4762⟩⟩,⟨⟨(R Z1143 u82 82),(R Z6058 u89 89),(R Z1143 u82 82),(R Z1143 u82 82)⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),Z6821,(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨Z3189,(R (R Z7315 u75 75) u82 82),Z3189,Z3189⟩,Z4992⟩⟩,⟨⟨⟨Z247,Z5371,Z247,Z247⟩,⟨Z1484,(R (R Z6288 u59 59) u75 75),Z1484,Z1484⟩,⟨(R u112 Z2385 112),(R Z7004 u35 35),(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3465,(R Z7526 u82 82),Z3465,Z3465⟩⟩,⟨⟨(R Z480 u9 9),Z5638,(R Z480 u9 9),(R Z480 u9 9)⟩,⟨(R (R Z1736 u33 33) u50 50),(R (R Z6508 u89 89) u105 105),(R (R Z1736 u33 33) u50 50),(R (R Z1736 u33 33) u50 50)⟩,⟨(R u52 (R Z2654 u50 50) 52),(R (R Z7126 u59 59) u89 89),(R u52 (R Z2654 u50 50) 52),(R u52 (R Z2654 u50 50) 52)⟩,⟨Z3799,(R Z7624 u19 19),Z3799,Z3799⟩⟩,⟨⟨(R (R Z907 u17 17) u50 50),Z5859,(R (R Z907 u17 17) u50 50),(R (R Z907 u17 17) u50 50)⟩,⟨Z1960,Z6736,Z1960,Z1960⟩,⟨Z2983,(R (R Z7231 u74 74) u105 105),Z2983,Z2983⟩,⟨Z4809,(R Z7741 u105 105),Z4809,Z4809⟩⟩,⟨⟨(R u119 Z1193 119),(R Z6106 u75 75),(R u119 Z1193 119),(R u119 Z1193 119)⟩,⟨Z2179,(R (R Z6849 u35 35) u105 105),Z2179,Z2179⟩,⟨(R (R Z3236 u55 55) u59 59),(R (R Z7334 u35 35) u75 75),(R (R Z3236 u55 55) u59 59),(R (R Z3236 u55 55) u59 59)⟩,Z5053⟩⟩,⟨⟨⟨(R Z299 u66 66),Z5432,(R Z299 u66 66),(R Z299 u66 66)⟩,⟨(R u32 Z1535 32),(R Z6390 u82 82),(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u112 Z2428 112),(R (R Z7046 u74 74) u105 105),(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3559,(R (R Z7549 u82 82) u105 105),Z3559,Z3559⟩⟩,⟨⟨Z565,Z5713,Z565,Z565⟩,⟨Z1818,(R Z6562 u59 59),Z1818,Z1818⟩,⟨(R (R Z2755 u50 50) u53 53),Z7147,(R (R Z2755 u50 50) u53 53),(R (R Z2755 u50 50) u53 53)⟩,⟨Z3861,(R Z7650 u59 59),Z3861,Z3861⟩⟩,⟨⟨Z1042,(R Z5946 u59 59),Z1042,Z1042⟩,⟨Z2014,(R Z6761 u74 74),Z2014,Z2014⟩,⟨(R Z3046 u115 115),(R Z7252 u74 74),(R Z3046 u115 115),(R Z3046 u115 115)⟩,⟨Z4906,(R (R Z7774 u35 35) u59 59),Z4906,Z4906⟩⟩,⟨⟨(R u96 Z1245 96),(R (R Z6170 u74 74) u75 75),(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R (R Z2241 u75 75) u105 105),(R Z6890 u89 89),(R (R Z2241 u75 75) u105 105),(R (R Z2241 u75 75) u105 105)⟩,⟨Z3321,(R (R Z7360 u59 59) u75 75),Z3321,Z3321⟩,Z5120⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z5223,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1360,(R Z6216 u74 74),Z1360,Z1360⟩,⟨(R u112 Z2286 112),(R Z6927 u75 75),(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3388,(R (R Z7491 u19 19) u82 82),Z3388,Z3388⟩⟩,⟨⟨(R (R Z348 u67 67) u69 69),Z5470,(R (R Z348 u67 67) u69 69),(R (R Z348 u67 67) u69 69)⟩,⟨(R u96 Z1605 96),(R (R Z6444 u19 19) u59 59),(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u112 Z2477 112),(R (R Z7088 u82 82) u105 105),(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3665,(R (R Z7580 u19 19) u89 89),Z3665,Z3665⟩⟩,⟨⟨(R Z692 u13 13),Z5760,(R Z692 u13 13),(R Z692 u13 13)⟩,⟨Z1900,Z6620,Z1900,Z1900⟩,⟨(R u119 Z2823 119),(R (R Z7185 u74 74) u75 75),(R u119 Z2823 119),(R u119 Z2823 119)⟩,⟨Z4735,(R Z7692 u89 89),Z4735,Z4735⟩⟩,⟨⟨Z1103,Z6028,Z1103,Z1103⟩,⟨(R u112 Z2061 112),(R Z6805 u82 82),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z3153,(R (R Z7285 u59 59) u74 74),Z3153,Z3153⟩,Z4953⟩⟩,⟨⟨⟨Z187,Z5318,Z187,Z187⟩,⟨(R u32 Z1432 32),(R (R Z6252 u75 75) u89 89),(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u48 Z2349 48),(R Z6968 u19 19),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3436,(R Z7511 u82 82),Z3436,Z3436⟩⟩,⟨⟨Z400,Z5592,Z400,Z400⟩,⟨(R u96 Z1652 96),Z6476,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u113 Z2556 113),Z7108,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3722,(R (R Z7602 u19 19) u35 35),Z3722,Z3722⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5830,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1943,(R Z6710 u59 59),Z1943,Z1943⟩,⟨(R u113 Z2924 113),(R (R Z7217 u19 19) u74 74),(R u113 Z2924 113),(R u113 Z2924 113)⟩,⟨Z4776,(R (R Z7715 u89 89) u105 105),Z4776,Z4776⟩⟩,⟨⟨(R Z1147 u82 82),(R Z6066 u35 35),(R Z1147 u82 82),(R Z1147 u82 82)⟩,⟨Z2141,(R Z6831 u89 89),Z2141,Z2141⟩,⟨Z3194,(R (R Z7320 u19 19) u75 75),Z3194,Z3194⟩,Z5016⟩⟩,⟨⟨⟨Z262,Z5389,Z262,Z262⟩,⟨(R u77 Z1502 77),(R Z6356 u82 82),(R u77 Z1502 77),(R u77 Z1502 77)⟩,⟨Z2399,(R Z7009 u105 105),Z2399,Z2399⟩,⟨Z3491,(R (R Z7531 u35 35) u82 82),Z3491,Z3491⟩⟩,⟨⟨Z518,Z5647,Z518,Z518⟩,⟨Z1752,(R Z6530 u89 89),Z1752,Z1752⟩,⟨(R u113 Z2714 113),(R Z7130 u105 105),(R u113 Z2714 113),(R u113 Z2714 113)⟩,⟨Z3823,(R Z7631 u19 19),Z3823,Z3823⟩⟩,⟨⟨(R (R (R Z986 u67 67) u81 81) u115 115),Z5863,(R (R (R Z986 u67 67) u81 81) u115 115),(R (R (R Z986 u67 67) u81 81) u115 115)⟩,⟨Z1970,Z6743,Z1970,Z1970⟩,⟨Z2994,(R Z7237 u74 74),Z2994,Z2994⟩,⟨Z4821,(R Z7749 u105 105),Z4821,Z4821⟩⟩,⟨⟨(R u32 Z1210 32),(R Z6126 u89 89),(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R (R Z2186 u74 74) u105 105),(R Z6861 u59 59),(R (R Z2186 u74 74) u105 105),(R (R Z2186 u74 74) u105 105)⟩,⟨Z3260,(R Z7342 u75 75),Z3260,Z3260⟩,Z5058⟩⟩,⟨⟨⟨Z308,Z5436,Z308,Z308⟩,⟨(R u96 Z1558 96),(R Z6400 u82 82),(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u112 Z2432 112),(R Z7052 u74 74),(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3589,(R (R Z7559 u59 59) u82 82),Z3589,Z3589⟩⟩,⟨⟨Z590,Z5723,Z590,Z590⟩,⟨Z1848,(R Z6571 u35 35),Z1848,Z1848⟩,⟨Z2771,(R Z7153 u105 105),Z2771,Z2771⟩,⟨Z3869,(R Z7655 u35 35),Z3869,Z3869⟩⟩,⟨⟨(R (R Z1065 u17 17) u53 53),Z5958,(R (R Z1065 u17 17) u53 53),(R (R Z1065 u17 17) u53 53)⟩,⟨(R u119 Z2020 119),(R Z6767 u75 75),(R u119 Z2020 119),(R u119 Z2020 119)⟩,⟨(R Z3051 u115 115),(R (R Z7257 u35 35) u74 74),(R Z3051 u115 115),(R Z3051 u115 115)⟩,⟨Z4915,(R (R (R Z7780 u35 35) u59 59) u105 105),Z4915,Z4915⟩⟩,⟨⟨(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R Z6182 u19 19) u74 74),(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨(R u48 Z2248 48),Z6896,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3326,(R (R Z7365 u35 35) u75 75),Z3326,Z3326⟩,Z5157⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z5185,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1312,(R (R Z6192 u74 74) u89 89),Z1312,Z1312⟩,⟨(R u48 Z2259 48),(R Z6907 u74 74),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3335,(R Z7374 u75 75),Z3335,Z3335⟩⟩,⟨⟨Z319,Z5441,Z319,Z319⟩,⟨(R u32 Z1573 32),(R (R Z6416 u19 19) u35 35),(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u112 Z2437 112),(R Z7058 u75 75),(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3617,(R (R Z7567 u19 19) u89 89),Z3617,Z3617⟩⟩,⟨⟨(R Z616 u75 75),Z5743,(R Z616 u75 75),(R Z616 u75 75)⟩,⟨Z1866,(R Z6590 u35 35),Z1866,Z1866⟩,⟨Z2778,(R Z7170 u59 59),Z2778,Z2778⟩,⟨Z3874,Z7662,Z3874,Z3874⟩⟩,⟨⟨Z1083,Z5982,Z1083,Z1083⟩,⟨(R u48 Z2032 48),(R (R Z6777 u59 59) u75 75),(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R Z3104 u116 116),(R (R Z7264 u35 35) u74 74),(R Z3104 u116 116),(R Z3104 u116 116)⟩,⟨Z4924,(R (R Z7794 u35 35) u59 59),Z4924,Z4924⟩⟩⟩,⟨⟨⟨Z141,Z5241,Z141,Z141⟩,⟨Z1404,(R (R Z6226 u59 59) u74 74),Z1404,Z1404⟩,⟨Z2307,(R Z6949 u82 82),Z2307,Z2307⟩,⟨Z3395,(R (R Z7498 u19 19) u82 82),Z3395,Z3395⟩⟩,⟨⟨Z354,Z5480,Z354,Z354⟩,⟨(R u32 Z1640 32),Z6454,(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨(R u112 Z2482 112),(R Z7095 u19 19),(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3675,(R (R Z7587 u19 19) u89 89),Z3675,Z3675⟩⟩,⟨⟨(R Z723 u74 74),Z5787,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨(R (R Z1922 u69 69) u97 97),(R Z6636 u105 105),(R (R Z1922 u69 69) u97 97),(R (R Z1922 u69 69) u97 97)⟩,⟨(R u119 (R Z2836 u115 115) 119),(R (R (R Z7204 u74 74) u82 82) u89 89),(R u119 (R Z2836 u115 115) 119),(R u119 (R Z2836 u115 115) 119)⟩,⟨Z4745,(R (R (R Z7698 u35 35) u89 89) u105 105),Z4745,Z4745⟩⟩,⟨⟨Z1124,(R Z6038 u75 75),Z1124,Z1124⟩,⟨(R u112 Z2073 112),(R (R Z6811 u19 19) u105 105),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z3163,(R (R (R Z7307 u19 19) u75 75) u82 82),Z3163,Z3163⟩,Z4965⟩⟩,⟨⟨⟨(R Z192 u67 67),Z5349,(R Z192 u67 67),(R Z192 u67 67)⟩,⟨(R u96 Z1456 96),(R (R Z6267 u75 75) u105 105),(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u48 Z2360 48),(R Z6984 u89 89),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3454,(R (R Z7517 u82 82) u89 89),Z3454,Z3454⟩⟩,⟨⟨Z471,Z5624,Z471,Z471⟩,⟨(R u96 Z1657 96),(R Z6494 u89 89),(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u52 (R u51 Z2636 51) 52),(R Z7116 u59 59),(R u52 (R u51 Z2636 51) 52),(R u52 (R u51 Z2636 51) 52)⟩,⟨Z3758,(R Z7609 u19 19),Z3758,Z3758⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5844,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1953,(R Z6717 u82 82),Z1953,Z1953⟩,⟨Z2959,(R (R Z7224 u19 19) u74 74),Z2959,Z2959⟩,⟨Z4800,(R (R Z7730 u59 59) u89 89),Z4800,Z4800⟩⟩,⟨⟨(R u119 Z1178 119),(R Z6076 u105 105),(R u119 Z1178 119),(R u119 Z1178 119)⟩,⟨Z2146,(R Z6838 u89 89),Z2146,Z2146⟩,⟨Z3208,(R (R (R Z7325 u19 19) u75 75) u105 105),Z3208,Z3208⟩,Z5031⟩⟩,⟨⟨⟨Z287,Z5414,Z287,Z287⟩,⟨Z1519,(R Z6370 u82 82),Z1519,Z1519⟩,⟨(R u48 Z2405 48),(R (R Z7037 u74 74) u75 75),(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3521,(R (R Z7538 u35 35) u82 82),Z3521,Z3521⟩⟩,⟨⟨Z529,Z5661,Z529,Z529⟩,⟨(R (R Z1762 u66 66) u97 97),Z6540,(R (R Z1762 u66 66) u97 97),(R (R Z1762 u66 66) u97 97)⟩,⟨(R u113 Z2725 113),(R Z7137 u35 35),(R u113 Z2725 113),(R u113 Z2725 113)⟩,⟨Z3847,(R (R Z7636 u89 89) u105 105),Z3847,Z3847⟩⟩,⟨⟨Z1021,Z5868,Z1021,Z1021⟩,⟨Z1977,(R Z6752 u74 74),Z1977,Z1977⟩,⟨Z3029,(R (R Z7243 u74 74) u89 89),Z3029,Z3029⟩,⟨Z4870,Z7762,Z4870,Z4870⟩⟩,⟨⟨(R u96 Z1229 96),Z6140,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2202,(R Z6868 u105 105),Z2202,Z2202⟩,⟨(R u48 (R u32 Z3284 32) 48),(R (R Z7348 u75 75) u89 89),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩,Z5068⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z5196,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1327,(R Z6202 u74 74),Z1327,Z1327⟩,⟨(R u112 Z2273 112),(R Z6912 u74 74),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3351,(R (R Z7380 u75 75) u105 105),Z3351,Z3351⟩⟩,⟨⟨Z323,Z5459,Z323,Z323⟩,⟨(R u32 Z1577 32),(R (R Z6424 u19 19) u105 105),(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u48 Z2461 48),(R (R Z7066 u59 59) u75 75),(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3632,(R (R Z7571 u19 19) u105 105),Z3632,Z3632⟩⟩,⟨⟨(R u77 (R u73 Z651 73) 77),Z5748,(R u77 (R u73 Z651 73) 77),(R u77 (R u73 Z651 73) 77)⟩,⟨Z1873,(R Z6598 u35 35),Z1873,Z1873⟩,⟨Z2783,(R (R Z7176 u74 74) u75 75),Z2783,Z2783⟩,⟨Z3880,(R Z7670 u105 105),Z3880,Z3880⟩⟩,⟨⟨(R (R Z1093 u69 69) u81 81),(R Z5996 u35 35),(R (R Z1093 u69 69) u81 81),(R (R Z1093 u69 69) u81 81)⟩,⟨(R u48 Z2041 48),(R Z6796 u82 82),(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z3115,(R (R Z7270 u59 59) u74 74),Z3115,Z3115⟩,⟨Z4937,(R (R Z7801 u59 59) u105 105),Z4937,Z4937⟩⟩⟩,⟨⟨⟨Z159,Z5287,Z159,Z159⟩,⟨(R u32 Z1414 32),(R (R Z6238 u75 75) u82 82),(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R Z2319 u13 13),(R Z6956 u82 82),(R Z2319 u13 13),(R Z2319 u13 13)⟩,⟨Z3418,(R Z7502 u82 82),Z3418,Z3418⟩⟩,⟨⟨Z366,Z5498,Z366,Z366⟩,⟨(R u96 Z1645 96),(R Z6459 u35 35),(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2487 112),(R Z7099 u19 19),(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3703,(R Z7592 u19 19),Z3703,Z3703⟩⟩,⟨⟨(R Z745 u13 13),Z5809,(R Z745 u13 13),(R Z745 u13 13)⟩,⟨Z1927,(R (R Z6648 u59 59) u105 105),Z1927,Z1927⟩,⟨(R u52 Z2852 52),(R (R (R Z7208 u74 74) u82 82) u105 105),(R u52 Z2852 52),(R u52 Z2852 52)⟩,⟨Z4754,(R (R Z7704 u35 35) u89 89),Z4754,Z4754⟩⟩,⟨⟨Z1137,(R Z6050 u19 19),Z1137,Z1137⟩,⟨(R (R Z2105 u9 9) u33 33),(R Z6817 u19 19),(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,⟨Z3181,(R (R (R Z7311 u35 35) u75 75) u82 82),Z3181,Z3181⟩,Z4984⟩⟩,⟨⟨⟨(R u1 Z206 1),Z5368,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1471,(R Z6282 u75 75),Z1471,Z1471⟩,⟨(R u112 Z2375 112),Z7000,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3460,(R (R Z7522 u35 35) u82 82),Z3460,Z3460⟩⟩,⟨⟨Z476,Z5635,Z476,Z476⟩,⟨(R (R Z1733 u33 33) u50 50),(R Z6502 u89 89),(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨(R u52 Z2646 52),(R (R Z7121 u89 89) u105 105),(R u52 Z2646 52),(R u52 Z2646 52)⟩,⟨Z3762,(R (R Z7615 u19 19) u105 105),Z3762,Z3762⟩⟩,⟨⟨Z900,Z5851,Z900,Z900⟩,⟨Z1957,(R Z6724 u105 105),Z1957,Z1957⟩,⟨(R (R Z2970 u50 50) u57 57),(R Z7228 u74 74),(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩,⟨Z4805,(R Z7738 u35 35),Z4805,Z4805⟩⟩,⟨⟨(R u119 Z1187 119),Z6098,(R u119 Z1187 119),(R u119 Z1187 119)⟩,⟨Z2158,(R Z6846 u59 59),Z2158,Z2158⟩,⟨(R (R Z3233 u55 55) u59 59),(R (R Z7331 u19 19) u75 75),(R (R Z3233 u55 55) u59 59),(R (R Z3233 u55 55) u59 59)⟩,Z5047⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),Z5418,(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,⟨(R u32 Z1532 32),(R (R Z6376 u82 82) u105 105),(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u48 Z2409 48),(R (R Z7042 u74 74) u89 89),(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3536,(R (R Z7544 u59 59) u82 82),Z3536,Z3536⟩⟩,⟨⟨(R Z534 u9 9),Z5704,(R Z534 u9 9),(R Z534 u9 9)⟩,⟨(R (R (R Z1814 u67 67) u97 97) u115 115),Z6552,(R (R (R Z1814 u67 67) u97 97) u115 115),(R (R (R Z1814 u67 67) u97 97) u115 115)⟩,⟨Z2749,(R (R Z7143 u35 35) u59 59),Z2749,Z2749⟩,⟨Z3858,Z7644,Z3858,Z3858⟩⟩,⟨⟨(R (R Z1039 u82 82) u116 116),Z5872,(R (R Z1039 u82 82) u116 116),(R (R Z1039 u82 82) u116 116)⟩,⟨Z2007,(R Z6756 u74 74),Z2007,Z2007⟩,⟨Z3038,(R (R Z7248 u35 35) u74 74),Z3038,Z3038⟩,⟨Z4900,(R (R Z7769 u35 35) u105 105),Z4900,Z4900⟩⟩,⟨⟨(R u96 Z1238 96),Z6160,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R (R Z2237 u75 75) u105 105),(R Z6885 u75 75),(R (R Z2237 u75 75) u105 105),(R (R Z2237 u75 75) u105 105)⟩,⟨(R u112 (R u96 Z3310 96) 112),(R (R Z7353 u35 35) u75 75),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩,Z5101⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z5211,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R (R Z1357 u74 74) u82 82) u89 89),(R (R Z6208 u74 74) u105 105),(R (R (R Z1357 u74 74) u82 82) u89 89),(R (R (R Z1357 u74 74) u82 82) u89 89)⟩,⟨(R u112 Z2280 112),(R Z6922 u75 75),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3375,(R (R Z7390 u59 59) u75 75),Z3375,Z3375⟩⟩,⟨⟨Z336,Z5467,Z336,Z336⟩,⟨(R u32 Z1582 32),(R Z6438 u19 19),(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u112 Z2474 112),(R Z7085 u82 82),(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3641,(R Z7577 u19 19),Z3641,Z3641⟩⟩,⟨⟨(R u77 (R u73 Z663 73) 77),Z5752,(R u77 (R u73 Z663 73) 77),(R u77 (R u73 Z663 73) 77)⟩,⟨(R (R Z1896 u33 33) u53 53),(R Z6604 u105 105),(R (R Z1896 u33 33) u53 53),(R (R Z1896 u33 33) u53 53)⟩,⟨(R u119 Z2815 119),(R (R Z7180 u74 74) u75 75),(R u119 Z2815 119),(R u119 Z2815 119)⟩,⟨Z3886,(R (R Z7688 u35 35) u89 89),Z3886,Z3886⟩⟩,⟨⟨Z1100,Z6012,Z1100,Z1100⟩,⟨(R u48 Z2048 48),(R Z6801 u82 82),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R (R Z3131 u53 53) u57 57),(R (R (R Z7276 u59 59) u74 74) u105 105),(R (R Z3131 u53 53) u57 57),(R (R Z3131 u53 53) u57 57)⟩,⟨Z4946,(R Z7826 u105 105),Z4946,Z4946⟩⟩⟩,⟨⟨⟨Z184,Z5309,Z184,Z184⟩,⟨(R u32 Z1426 32),(R (R Z6243 u19 19) u75 75),(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u77 Z2341 77),(R Z6963 u19 19),(R u77 Z2341 77),(R u77 Z2341 77)⟩,⟨Z3432,(R Z7507 u82 82),Z3432,Z3432⟩⟩,⟨⟨Z380,Z5508,Z380,Z380⟩,⟨(R u96 Z1649 96),(R Z6466 u105 105),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115),(R (R Z7105 u19 19) u59 59),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115)⟩,⟨Z3710,(R (R Z7597 u19 19) u35 35),Z3710,Z3710⟩⟩,⟨⟨(R u77 Z764 77),Z5814,(R u77 Z764 77),(R u77 Z764 77)⟩,⟨Z1932,(R Z6684 u59 59),Z1932,Z1932⟩,⟨(R u119 Z2870 119),(R (R Z7214 u74 74) u82 82),(R u119 Z2870 119),(R u119 Z2870 119)⟩,⟨Z4763,(R (R Z7710 u59 59) u89 89),Z4763,Z4763⟩⟩,⟨⟨(R Z1144 u82 82),(R Z6060 u89 89),(R Z1144 u82 82),(R Z1144 u82 82)⟩,⟨Z2136,(R Z6822 u105 105),Z2136,Z2136⟩,⟨Z3191,(R (R Z7317 u75 75) u82 82),Z3191,Z3191⟩,Z4996⟩⟩,⟨⟨⟨Z249,Z5372,Z249,Z249⟩,⟨(R Z1490 u13 13),(R Z6290 u75 75),(R Z1490 u13 13),(R Z1490 u13 13)⟩,⟨(R u112 Z2386 112),(R Z7006 u35 35),(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3467,(R Z7528 u82 82),Z3467,Z3467⟩⟩,⟨⟨(R Z483 u9 9),Z5644,(R Z483 u9 9),(R Z483 u9 9)⟩,⟨(R (R Z1737 u33 33) u50 50),(R Z6514 u89 89),(R (R Z1737 u33 33) u50 50),(R (R Z1737 u33 33) u50 50)⟩,⟨(R u119 (R u113 Z2708 113) 119),(R Z7127 u89 89),(R u119 (R u113 Z2708 113) 119),(R u119 (R u113 Z2708 113) 119)⟩,⟨Z3810,(R (R Z7625 u19 19) u59 59),Z3810,Z3810⟩⟩,⟨⟨(R (R Z908 u17 17) u50 50),Z5860,(R (R Z908 u17 17) u50 50),(R (R Z908 u17 17) u50 50)⟩,⟨Z1966,(R Z6737 u89 89),Z1966,Z1966⟩,⟨Z2984,(R Z7233 u74 74),Z2984,Z2984⟩,⟨Z4810,Z7745,Z4810,Z4810⟩⟩,⟨⟨Z1195,(R Z6114 u82 82),Z1195,Z1195⟩,⟨(R Z2183 u105 105),(R Z6851 u35 35),(R Z2183 u105 105),(R Z2183 u105 105)⟩,⟨(R u119 Z3248 119),(R Z7335 u75 75),(R u119 Z3248 119),(R u119 Z3248 119)⟩,Z5054⟩⟩,⟨⟨⟨Z300,Z5433,Z300,Z300⟩,⟨(R u96 Z1547 96),(R Z6392 u82 82),(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u112 Z2429 112),(R Z7048 u74 74),(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3560,(R (R (R Z7550 u59 59) u82 82) u105 105),Z3560,Z3560⟩⟩,⟨⟨Z567,Z5715,Z567,Z567⟩,⟨(R u52 Z1834 52),Z6566,(R u52 Z1834 52),(R u52 Z1834 52)⟩,⟨(R (R Z2757 u50 50) u53 53),Z7149,(R (R Z2757 u50 50) u53 53),(R (R Z2757 u50 50) u53 53)⟩,⟨Z3863,Z7651,Z3863,Z3863⟩⟩,⟨⟨Z1044,Z5950,Z1044,Z1044⟩,⟨(R u119 Z2015 119),(R (R Z6762 u59 59) u74 74),(R u119 Z2015 119),(R u119 Z2015 119)⟩,⟨(R Z3047 u115 115),(R Z7254 u74 74),(R Z3047 u115 115),(R Z3047 u115 115)⟩,⟨Z4909,(R Z7775 u35 35),Z4909,Z4909⟩⟩,⟨⟨(R u96 Z1247 96),(R (R Z6172 u74 74) u75 75),(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2242,Z6891,Z2242,Z2242⟩,⟨Z3322,(R Z7361 u75 75),Z3322,Z3322⟩,Z5125⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z5229,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1363,(R Z6221 u74 74),Z1363,Z1363⟩,⟨(R u112 Z2287 112),(R Z6929 u75 75),(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3390,(R (R (R Z7492 u19 19) u35 35) u82 82),Z3390,Z3390⟩⟩,⟨⟨(R (R Z349 u67 67) u69 69),Z5473,(R (R Z349 u67 67) u69 69),(R (R Z349 u67 67) u69 69)⟩,⟨(R u96 Z1606 96),(R Z6446 u19 19),(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u112 Z2478 112),(R Z7090 u82 82),(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3666,(R (R (R Z7581 u19 19) u89 89) u105 105),Z3666,Z3666⟩⟩,⟨⟨(R Z694 u13 13),Z5781,(R Z694 u13 13),(R Z694 u13 13)⟩,⟨Z1905,(R Z6622 u59 59),Z1905,Z1905⟩,⟨(R u119 Z2829 119),(R (R (R Z7186 u59 59) u74 74) u75 75),(R u119 Z2829 119),(R u119 Z2829 119)⟩,⟨Z4736,(R Z7694 u89 89),Z4736,Z4736⟩⟩,⟨⟨Z1105,Z6030,Z1105,Z1105⟩,⟨(R u112 Z2064 112),(R Z6806 u19 19),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z3155,(R Z7286 u74 74),Z3155,Z3155⟩,Z4955⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u67 67),Z5324,(R (R Z188 u66 66) u67 67),(R (R Z188 u66 66) u67 67)⟩,⟨(R u96 Z1444 96),(R Z6254 u75 75),(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u48 Z2350 48),(R Z6973 u35 35),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3437,(R (R Z7512 u82 82) u89 89),Z3437,Z3437⟩⟩,⟨⟨Z403,Z5601,Z403,Z403⟩,⟨(R u96 Z1653 96),Z6482,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R (R Z2574 u82 82) u116 116),(R Z7109 u35 35),(R (R Z2574 u82 82) u116 116),(R (R Z2574 u82 82) u116 116)⟩,⟨Z3735,(R (R (R Z7603 u19 19) u35 35) u59 59),Z3735,Z3735⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5831,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1946,(R Z6712 u59 59),Z1946,Z1946⟩,⟨(R u113 Z2930 113),(R (R (R Z7218 u19 19) u35 35) u74 74),(R u113 Z2930 113),(R u113 Z2930 113)⟩,⟨Z4778,(R (R (R Z7716 u59 59) u89 89) u105 105),Z4778,Z4778⟩⟩,⟨⟨Z1148,(R Z6067 u35 35),Z1148,Z1148⟩,⟨Z2142,(R (R Z6832 u89 89) u105 105),Z2142,Z2142⟩,⟨Z3202,(R (R (R Z7321 u19 19) u75 75) u89 89),Z3202,Z3202⟩,Z5019⟩⟩,⟨⟨⟨Z263,Z5410,Z263,Z263⟩,⟨(R u77 Z1506 77),(R (R Z6358 u82 82) u89 89),(R u77 Z1506 77),(R u77 Z1506 77)⟩,⟨Z2401,(R Z7019 u105 105),Z2401,Z2401⟩,⟨Z3493,(R (R (R Z7532 u35 35) u82 82) u105 105),Z3493,Z3493⟩⟩,⟨⟨Z519,Z5648,Z519,Z519⟩,⟨Z1755,(R Z6532 u89 89),Z1755,Z1755⟩,⟨(R u119 (R u113 Z2718 113) 119),Z7132,(R u119 (R u113 Z2718 113) 119),(R u119 (R u113 Z2718 113) 119)⟩,⟨Z3829,(R (R Z7632 u19 19) u59 59),Z3829,Z3829⟩⟩,⟨⟨(R (R (R Z988 u67 67) u81 81) u115 115),Z5864,(R (R (R Z988 u67 67) u81 81) u115 115),(R (R (R Z988 u67 67) u81 81) u115 115)⟩,⟨Z1971,(R Z6746 u59 59),Z1971,Z1971⟩,⟨Z2995,(R (R Z7238 u74 74) u89 89),Z2995,Z2995⟩,⟨Z4831,(R Z7751 u105 105),Z4831,Z4831⟩⟩,⟨⟨(R u32 Z1212 32),Z6130,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R (R Z2187 u74 74) u105 105),Z6862,(R (R Z2187 u74 74) u105 105),(R (R Z2187 u74 74) u105 105)⟩,⟨Z3264,(R (R Z7343 u75 75) u89 89),Z3264,Z3264⟩,Z5061⟩⟩,⟨⟨⟨Z309,Z5437,Z309,Z309⟩,⟨(R u96 Z1559 96),(R Z6402 u19 19),(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u112 Z2433 112),(R (R Z7054 u75 75) u82 82),(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3595,(R Z7560 u82 82),Z3595,Z3595⟩⟩,⟨⟨Z591,Z5724,Z591,Z591⟩,⟨Z1851,(R Z6572 u35 35),Z1851,Z1851⟩,⟨Z2772,(R Z7155 u105 105),Z2772,Z2772⟩,⟨Z3870,(R Z7657 u35 35),Z3870,Z3870⟩⟩,⟨⟨(R (R Z1067 u17 17) u53 53),(R Z5962 u74 74),(R (R Z1067 u17 17) u53 53),(R (R Z1067 u17 17) u53 53)⟩,⟨Z2021,(R (R Z6768 u75 75) u89 89),Z2021,Z2021⟩,⟨Z3052,(R (R (R Z7258 u35 35) u74 74) u105 105),Z3052,Z3052⟩,⟨Z4916,(R (R Z7781 u35 35) u105 105),Z4916,Z4916⟩⟩,⟨⟨(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R Z6184 u19 19) u74 74),(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨(R u48 Z2249 48),Z6898,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3327,(R (R Z7367 u35 35) u75 75),Z3327,Z3327⟩,Z5164⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z5188,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1315,(R Z6194 u74 74),Z1315,Z1315⟩,⟨(R u48 Z2260 48),(R (R Z6908 u35 35) u74 74),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3337,(R (R Z7375 u59 59) u75 75),Z3337,Z3337⟩⟩,⟨⟨Z320,Z5442,Z320,Z320⟩,⟨(R u32 Z1574 32),(R Z6418 u19 19),(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u48 Z2456 48),(R (R Z7059 u35 35) u75 75),(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3618,(R Z7568 u19 19),Z3618,Z3618⟩⟩,⟨⟨(R Z617 u74 74),Z5744,(R Z617 u74 74),(R Z617 u74 74)⟩,⟨(R Z1869 u116 116),(R Z6592 u35 35),(R Z1869 u116 116),(R Z1869 u116 116)⟩,⟨Z2780,(R Z7172 u59 59),Z2780,Z2780⟩,⟨Z3875,Z7664,Z3875,Z3875⟩⟩,⟨⟨(R (R Z1089 u69 69) u81 81),(R Z5986 u89 89),(R (R Z1089 u69 69) u81 81),(R (R Z1089 u69 69) u81 81)⟩,⟨(R u48 Z2035 48),(R (R Z6793 u19 19) u82 82),(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z3105,(R (R Z7265 u74 74) u105 105),Z3105,Z3105⟩,⟨Z4925,(R Z7795 u35 35),Z4925,Z4925⟩⟩⟩,⟨⟨⟨Z146,Z5256,Z146,Z146⟩,⟨(R (R Z1407 u75 75) u89 89),(R (R Z6228 u59 59) u74 74),(R (R Z1407 u75 75) u89 89),(R (R Z1407 u75 75) u89 89)⟩,⟨Z2309,(R (R Z6950 u35 35) u82 82),Z2309,Z2309⟩,⟨Z3397,(R (R (R Z7499 u19 19) u59 59) u82 82),Z3397,Z3397⟩⟩,⟨⟨Z356,Z5483,Z356,Z356⟩,⟨(R u32 Z1642 32),Z6456,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2483 112),(R (R Z7096 u19 19) u89 89),(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3697,(R (R Z7588 u19 19) u35 35),Z3697,Z3697⟩⟩,⟨⟨Z724,Z5788,Z724,Z724⟩,⟨(R (R Z1923 u69 69) u97 97),(R Z6642 u105 105),(R (R Z1923 u69 69) u97 97),(R (R Z1923 u69 69) u97 97)⟩,⟨(R u119 (R Z2838 u115 115) 119),(R (R Z7205 u74 74) u82 82),(R u119 (R Z2838 u115 115) 119),(R u119 (R Z2838 u115 115) 119)⟩,⟨Z4746,(R (R Z7700 u35 35) u89 89),Z4746,Z4746⟩⟩,⟨⟨Z1129,(R Z6040 u75 75),Z1129,Z1129⟩,⟨(R u112 Z2074 112),(R Z6813 u19 19),(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z3175,(R (R Z7308 u75 75) u82 82),Z3175,Z3175⟩,Z4973⟩⟩,⟨⟨⟨(R u1 Z195 1),Z5353,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u96 Z1457 96),(R (R Z6268 u75 75) u105 105),(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u48 Z2361 48),(R (R Z6985 u89 89) u105 105),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3455,(R (R Z7519 u82 82) u89 89),Z3455,Z3455⟩⟩,⟨⟨Z472,Z5625,Z472,Z472⟩,⟨(R u96 Z1658 96),(R Z6496 u89 89),(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u52 (R u51 Z2637 51) 52),(R Z7118 u89 89),(R u52 (R u51 Z2637 51) 52),(R u52 (R u51 Z2637 51) 52)⟩,⟨Z3759,(R (R Z7610 u19 19) u59 59),Z3759,Z3759⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5848,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1954,(R Z6718 u19 19),Z1954,Z1954⟩,⟨Z2962,(R (R (R Z7225 u19 19) u59 59) u74 74),Z2962,Z2962⟩,⟨Z4802,(R Z7733 u35 35),Z4802,Z4802⟩⟩,⟨⟨(R u119 Z1181 119),Z6084,(R u119 Z1181 119),(R u119 Z1181 119)⟩,⟨Z2152,(R Z6839 u35 35),Z2152,Z2152⟩,⟨Z3210,(R (R Z7327 u19 19) u75 75),Z3210,Z3210⟩,Z5042⟩⟩,⟨⟨⟨Z288,Z5415,Z288,Z288⟩,⟨(R u32 Z1520 32),(R Z6372 u82 82),(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u48 Z2406 48),(R (R Z7039 u74 74) u82 82),(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3522,(R (R Z7539 u82 82) u105 105),Z3522,Z3522⟩⟩,⟨⟨Z530,Z5693,Z530,Z530⟩,⟨(R (R Z1763 u66 66) u97 97),(R Z6542 u105 105),(R (R Z1763 u66 66) u97 97),(R (R Z1763 u66 66) u97 97)⟩,⟨(R u113 Z2726 113),(R (R Z7138 u35 35) u105 105),(R u113 Z2726 113),(R u113 Z2726 113)⟩,⟨Z3848,(R Z7640 u89 89),Z3848,Z3848⟩⟩,⟨⟨Z1023,Z5869,Z1023,Z1023⟩,⟨Z1981,(R (R Z6753 u74 74) u89 89),Z1981,Z1981⟩,⟨Z3031,(R (R Z7245 u74 74) u89 89),Z3031,Z3031⟩,⟨Z4875,(R Z7766 u59 59),Z4875,Z4875⟩⟩,⟨⟨(R u96 Z1232 96),(R Z6142 u105 105),(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R (R Z2214 u35 35) u59 59),Z6877,(R (R Z2214 u35 35) u59 59),(R (R Z2214 u35 35) u59 59)⟩,⟨(R u112 (R u96 Z3300 96) 112),(R (R Z7350 u75 75) u89 89),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩,Z5089⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z5198,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R (R Z1354 u74 74) u82 82) u89 89),(R Z6204 u74 74),(R (R (R Z1354 u74 74) u82 82) u89 89),(R (R (R Z1354 u74 74) u82 82) u89 89)⟩,⟨(R u112 Z2274 112),(R Z6914 u74 74),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3352,(R (R (R Z7381 u59 59) u75 75) u105 105),Z3352,Z3352⟩⟩,⟨⟨Z326,Z5460,Z326,Z326⟩,⟨(R u32 Z1578 32),(R Z6429 u19 19),(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u48 Z2471 48),(R (R Z7082 u19 19) u82 82),(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3635,(R Z7573 u19 19),Z3635,Z3635⟩⟩,⟨⟨(R u77 Z654 77),Z5749,(R u77 Z654 77),(R u77 Z654 77)⟩,⟨Z1880,(R Z6599 u35 35),Z1880,Z1880⟩,⟨Z2784,(R (R (R Z7177 u74 74) u75 75) u89 89),Z2784,Z2784⟩,⟨Z3881,(R (R Z7671 u59 59) u105 105),Z3881,Z3881⟩⟩,⟨⟨(R (R Z1094 u69 69) u81 81),Z5998,(R (R Z1094 u69 69) u81 81),(R (R Z1094 u69 69) u81 81)⟩,⟨(R u48 Z2044 48),(R (R Z6797 u35 35) u82 82),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z3121,(R Z7271 u74 74),Z3121,Z3121⟩,⟨Z4939,(R Z7802 u105 105),Z4939,Z4939⟩⟩⟩,⟨⟨⟨Z162,Z5293,Z162,Z162⟩,⟨(R u32 Z1419 32),(R (R Z6240 u75 75) u82 82),(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u77 Z2330 77),(R Z6958 u82 82),(R u77 Z2330 77),(R u77 Z2330 77)⟩,⟨Z3420,(R (R Z7503 u35 35) u82 82),Z3420,Z3420⟩⟩,⟨⟨Z377,Z5499,Z377,Z377⟩,⟨(R u96 Z1646 96),(R Z6460 u35 35),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u113 Z2507 113),(R (R Z7100 u19 19) u105 105),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3704,(R Z7594 u19 19),Z3704,Z3704⟩⟩,⟨⟨(R Z746 u13 13),Z5811,(R Z746 u13 13),(R Z746 u13 13)⟩,⟨Z1929,(R Z6650 u105 105),Z1929,Z1929⟩,⟨(R u52 Z2853 52),(R (R Z7210 u74 74) u82 82),(R u52 Z2853 52),(R u52 Z2853 52)⟩,⟨Z4760,(R (R Z7705 u89 89) u105 105),Z4760,Z4760⟩⟩,⟨⟨Z1141,Z6054,Z1141,Z1141⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),(R Z6818 u89 89),(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨Z3182,(R (R Z7312 u75 75) u82 82),Z3182,Z3182⟩,Z4985⟩⟩,⟨⟨⟨(R u1 Z207 1),Z5369,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1477,(R Z6284 u75 75),Z1477,Z1477⟩,⟨(R u112 Z2376 112),(R Z7001 u35 35),(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3463,(R Z7523 u82 82),Z3463,Z3463⟩⟩,⟨⟨Z478,Z5636,Z478,Z478⟩,⟨(R Z1734 u33 33),(R Z6504 u89 89),(R Z1734 u33 33),(R Z1734 u33 33)⟩,⟨(R u52 Z2647 52),(R Z7123 u89 89),(R u52 Z2647 52),(R u52 Z2647 52)⟩,⟨Z3763,(R (R (R Z7616 u19 19) u59 59) u105 105),Z3763,Z3763⟩⟩,⟨⟨(R (R Z905 u17 17) u50 50),Z5852,(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,⟨Z1958,(R Z6731 u74 74),Z1958,Z1958⟩,⟨(R (R Z2971 u50 50) u57 57),(R (R Z7229 u35 35) u74 74),(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩,⟨Z4807,(R (R Z7739 u35 35) u59 59),Z4807,Z4807⟩⟩,⟨⟨(R u119 Z1190 119),Z6100,(R u119 Z1190 119),(R u119 Z1190 119)⟩,⟨Z2162,Z6847,Z2162,Z2162⟩,⟨(R Z3234 u59 59),(R (R Z7332 u75 75) u89 89),(R Z3234 u59 59),(R Z3234 u59 59)⟩,Z5051⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u69 69),Z5422,(R (R Z296 u66 66) u69 69),(R (R Z296 u66 66) u69 69)⟩,⟨(R u32 Z1533 32),(R Z6382 u82 82),(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u48 Z2411 48),(R (R Z7044 u35 35) u74 74),(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3553,(R Z7545 u82 82),Z3553,Z3553⟩⟩,⟨⟨(R Z536 u9 9),Z5706,(R Z536 u9 9),(R Z536 u9 9)⟩,⟨(R (R (R Z1815 u67 67) u97 97) u115 115),Z6558,(R (R (R Z1815 u67 67) u97 97) u115 115),(R (R (R Z1815 u67 67) u97 97) u115 115)⟩,⟨Z2750,(R Z7144 u35 35),Z2750,Z2750⟩,⟨Z3859,(R Z7645 u105 105),Z3859,Z3859⟩⟩,⟨⟨(R Z1040 u116 116),Z5883,(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨(R u119 Z2009 119),(R (R Z6757 u74 74) u105 105),(R u119 Z2009 119),(R u119 Z2009 119)⟩,⟨Z3041,(R Z7249 u74 74),Z3041,Z3041⟩,⟨Z4903,(R Z7771 u35 35),Z4903,Z4903⟩⟩,⟨⟨(R u96 Z1241 96),Z6166,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R (R Z2238 u75 75) u105 105),(R Z6887 u82 82),(R (R Z2238 u75 75) u105 105),(R (R Z2238 u75 75) u105 105)⟩,⟨Z3317,(R Z7354 u75 75),Z3317,Z3317⟩,Z5106⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z5213,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R (R Z1358 u74 74) u82 82) u89 89),(R Z6213 u74 74),(R (R (R Z1358 u74 74) u82 82) u89 89),(R (R (R Z1358 u74 74) u82 82) u89 89)⟩,⟨(R u112 Z2281 112),(R (R Z6923 u35 35) u75 75),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3384,(R (R Z7489 u19 19) u82 82),Z3384,Z3384⟩⟩,⟨⟨Z346,Z5468,Z346,Z346⟩,⟨(R u96 Z1599 96),(R Z6440 u19 19),(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u112 Z2475 112),(R (R Z7086 u35 35) u82 82),(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3661,(R (R Z7578 u19 19) u89 89),Z3661,Z3661⟩⟩,⟨⟨(R u77 (R Z668 u69 69) 77),Z5757,(R u77 (R Z668 u69 69) 77),(R u77 (R Z668 u69 69) 77)⟩,⟨(R (R Z1897 u33 33) u53 53),Z6610,(R (R Z1897 u33 33) u53 53),(R (R Z1897 u33 33) u53 53)⟩,⟨(R u119 Z2821 119),(R (R (R Z7181 u74 74) u75 75) u105 105),(R u119 Z2821 119),(R u119 Z2821 119)⟩,⟨Z4733,(R Z7689 u89 89),Z4733,Z4733⟩⟩,⟨⟨Z1101,Z6020,Z1101,Z1101⟩,⟨(R u48 Z2050 48),(R Z6803 u82 82),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z3134,(R (R Z7277 u74 74) u105 105),Z3134,Z3134⟩,⟨Z4947,(R Z7831 u105 105),Z4947,Z4947⟩⟩⟩,⟨⟨⟨Z185,Z5312,Z185,Z185⟩,⟨(R u32 Z1430 32),(R Z6246 u75 75),(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R Z2342 u105 105),(R (R Z6964 u19 19) u105 105),(R Z2342 u105 105),(R Z2342 u105 105)⟩,⟨Z3433,(R Z7509 u82 82),Z3433,Z3433⟩⟩,⟨⟨Z391,Z5524,Z391,Z391⟩,⟨(R u96 Z1650 96),(R Z6468 u105 105),(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u113 Z2553 113),(R Z7106 u19 19),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3716,(R (R (R Z7598 u19 19) u35 35) u105 105),Z3716,Z3716⟩⟩,⟨⟨(R Z775 u75 75),Z5815,(R Z775 u75 75),(R Z775 u75 75)⟩,⟨Z1934,Z6688,Z1934,Z1934⟩,⟨(R Z2892 u116 116),(R (R Z7215 u19 19) u74 74),(R Z2892 u116 116),(R Z2892 u116 116)⟩,⟨Z4769,(R Z7711 u89 89),Z4769,Z4769⟩⟩,⟨⟨Z1145,Z6062,Z1145,Z1145⟩,⟨Z2138,(R Z6829 u89 89),Z2138,Z2138⟩,⟨Z3192,(R (R (R Z7318 u59 59) u75 75) u82 82),Z3192,Z3192⟩,Z4997⟩⟩,⟨⟨⟨Z256,Z5381,Z256,Z256⟩,⟨(R u77 Z1500 77),(R Z6292 u75 75),(R u77 Z1500 77),(R u77 Z1500 77)⟩,⟨(R u112 Z2387 112),(R (R Z7007 u35 35) u59 59),(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3488,(R (R Z7529 u59 59) u82 82),Z3488,Z3488⟩⟩,⟨⟨(R Z484 u9 9),Z5645,(R Z484 u9 9),(R Z484 u9 9)⟩,⟨Z1749,(R Z6524 u89 89),Z1749,Z1749⟩,⟨(R u113 Z2712 113),(R Z7128 u35 35),(R u113 Z2712 113),(R u113 Z2712 113)⟩,⟨Z3813,(R Z7626 u19 19),Z3813,Z3813⟩⟩,⟨⟨Z967,Z5861,Z967,Z967⟩,⟨Z1968,Z6738,Z1968,Z1968⟩,⟨Z2989,(R Z7235 u74 74),Z2989,Z2989⟩,⟨Z4814,(R Z7746 u59 59),Z4814,Z4814⟩⟩,⟨⟨(R u32 Z1203 32),(R Z6118 u19 19),(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R (R Z2184 u74 74) u105 105),(R Z6853 u35 35),(R (R Z2184 u74 74) u105 105),(R (R Z2184 u74 74) u105 105)⟩,⟨(R u119 Z3252 119),(R (R Z7336 u75 75) u105 105),(R u119 Z3252 119),(R u119 Z3252 119)⟩,Z5055⟩⟩,⟨⟨⟨Z302,Z5434,Z302,Z302⟩,⟨(R u96 Z1549 96),(R (R Z6394 u59 59) u82 82),(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u112 Z2430 112),(R Z7050 u74 74),(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3561,(R (R Z7551 u82 82) u105 105),Z3561,Z3561⟩⟩,⟨⟨Z569,Z5716,Z569,Z569⟩,⟨Z1845,Z6568,Z1845,Z1845⟩,⟨(R (R Z2759 u50 50) u53 53),(R Z7150 u59 59),(R (R Z2759 u50 50) u53 53),(R (R Z2759 u50 50) u53 53)⟩,⟨Z3866,(R Z7652 u35 35),Z3866,Z3866⟩⟩,⟨⟨Z1050,Z5954,Z1050,Z1050⟩,⟨Z2016,(R Z6763 u74 74),Z2016,Z2016⟩,⟨(R Z3049 u115 115),(R (R Z7255 u59 59) u74 74),(R Z3049 u115 115),(R Z3049 u115 115)⟩,⟨Z4912,(R (R Z7777 u35 35) u105 105),Z4912,Z4912⟩⟩,⟨⟨Z1255,(R (R Z6178 u74 74) u82 82),Z1255,Z1255⟩,⟨(R u48 Z2243 48),(R Z6892 u35 35),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3323,(R (R Z7362 u35 35) u75 75),Z3323,Z3323⟩,Z5132⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z5230,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1372,(R Z6222 u74 74),Z1372,Z1372⟩,⟨Z2295,(R (R Z6946 u19 19) u82 82),Z2295,Z2295⟩,⟨Z3392,(R (R Z7493 u19 19) u82 82),Z3392,Z3392⟩⟩,⟨⟨(R Z351 u67 67),Z5477,(R Z351 u67 67),(R Z351 u67 67)⟩,⟨(R u96 Z1607 96),(R Z6448 u19 19),(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u112 Z2479 112),(R Z7092 u82 82),(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3668,(R (R Z7583 u19 19) u89 89),Z3668,Z3668⟩⟩,⟨⟨(R Z695 u13 13),Z5782,(R Z695 u13 13),(R Z695 u13 13)⟩,⟨Z1911,(R Z6624 u59 59),Z1911,Z1911⟩,⟨(R u119 Z2833 119),(R (R Z7187 u74 74) u75 75),(R u119 Z2833 119),(R u119 Z2833 119)⟩,⟨Z4740,(R (R Z7695 u59 59) u89 89),Z4740,Z4740⟩⟩,⟨⟨Z1108,(R Z6034 u74 74),Z1108,Z1108⟩,⟨(R u112 Z2065 112),(R (R Z6807 u19 19) u89 89),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z3156,(R (R Z7290 u59 59) u74 74),Z3156,Z3156⟩,Z4957⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),Z5342,(R (R Z189 u66 66) u67 67),(R (R Z189 u66 66) u67 67)⟩,⟨(R u96 Z1445 96),(R (R Z6258 u35 35) u75 75),(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u48 Z2351 48),Z6974,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3439,(R (R (R Z7513 u35 35) u82 82) u89 89),Z3439,Z3439⟩⟩,⟨⟨Z404,Z5613,Z404,Z404⟩,⟨(R u96 Z1654 96),Z6484,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u52 (R u51 Z2633 51) 52),Z7110,(R u52 (R u51 Z2633 51) 52),(R u52 (R u51 Z2633 51) 52)⟩,⟨Z3739,(R (R Z7604 u19 19) u35 35),Z3739,Z3739⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5834,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1948,Z6713,Z1948,Z1948⟩,⟨(R (R Z2942 u89 89) u105 105),(R (R Z7219 u19 19) u74 74),(R (R Z2942 u89 89) u105 105),(R (R Z2942 u89 89) u105 105)⟩,⟨Z4779,(R (R Z7717 u89 89) u105 105),Z4779,Z4779⟩⟩,⟨⟨Z1162,(R Z6068 u35 35),Z1162,Z1162⟩,⟨Z2143,(R Z6834 u89 89),Z2143,Z2143⟩,⟨Z3203,(R (R Z7322 u19 19) u75 75),Z3203,Z3203⟩,Z5025⟩⟩,⟨⟨⟨Z267,Z5411,Z267,Z267⟩,⟨(R u77 Z1508 77),(R Z6362 u82 82),(R u77 Z1508 77),(R u77 Z1508 77)⟩,⟨(R u48 Z2402 48),(R Z7021 u105 105),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3495,(R (R Z7534 u35 35) u82 82),Z3495,Z3495⟩⟩,⟨⟨Z520,Z5649,Z520,Z520⟩,⟨(R Z1759 u97 97),(R Z6534 u35 35),(R Z1759 u97 97),(R Z1759 u97 97)⟩,⟨(R u119 (R u113 Z2719 113) 119),Z7134,(R u119 (R u113 Z2719 113) 119),(R u119 (R u113 Z2719 113) 119)⟩,⟨Z3830,(R Z7633 u89 89),Z3830,Z3830⟩⟩,⟨⟨Z989,Z5865,Z989,Z989⟩,⟨Z1972,(R (R Z6748 u74 74) u75 75),Z1972,Z1972⟩,⟨Z2997,(R (R (R Z7239 u35 35) u74 74) u89 89),Z2997,Z2997⟩,⟨Z4834,(R (R Z7752 u59 59) u105 105),Z4834,Z4834⟩⟩,⟨⟨(R u32 Z1218 32),Z6132,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R Z2188 u74 74),(R Z6864 u105 105),(R Z2188 u74 74),(R Z2188 u74 74)⟩,⟨(R u48 (R u32 Z3274 32) 48),(R (R (R Z7344 u35 35) u75 75) u89 89),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩,Z5064⟩⟩,⟨⟨⟨Z310,Z5438,Z310,Z310⟩,⟨(R u96 Z1560 96),(R (R Z6406 u19 19) u89 89),(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u112 Z2434 112),(R (R Z7055 u19 19) u75 75),(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3613,(R (R Z7564 u59 59) u82 82),Z3613,Z3613⟩⟩,⟨⟨(R (R Z612 u74 74) u75 75),Z5727,(R (R Z612 u74 74) u75 75),(R (R Z612 u74 74) u75 75)⟩,⟨Z1853,(R (R Z6574 u35 35) u105 105),Z1853,Z1853⟩,⟨Z2773,(R (R Z7156 u59 59) u105 105),Z2773,Z2773⟩,⟨Z3871,(R (R Z7658 u35 35) u59 59),Z3871,Z3871⟩⟩,⟨⟨(R (R Z1068 u17 17) u53 53),(R Z5966 u75 75),(R (R Z1068 u17 17) u53 53),(R (R Z1068 u17 17) u53 53)⟩,⟨(R u119 Z2022 119),(R Z6769 u75 75),(R u119 Z2022 119),(R u119 Z2022 119)⟩,⟨(R Z3075 u59 59),(R (R Z7260 u35 35) u74 74),(R Z3075 u59 59),(R Z3075 u59 59)⟩,⟨Z4920,(R Z7788 u35 35),Z4920,Z4920⟩⟩,⟨⟨(R (R (R Z1280 u9 9) u17 17) u57 57),(R Z6186 u74 74),(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨(R u48 Z2253 48),(R (R Z6903 u74 74) u82 82),(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3328,(R (R (R Z7368 u35 35) u59 59) u75 75),Z3328,Z3328⟩,Z5177⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33),Z5189,(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33),(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33)⟩,⟨Z1316,(R Z6196 u74 74),Z1316,Z1316⟩,⟨(R u48 Z2261 48),(R Z6909 u74 74),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3339,(R Z7376 u75 75),Z3339,Z3339⟩⟩,⟨⟨Z321,Z5454,Z321,Z321⟩,⟨(R u32 Z1575 32),(R Z6420 u19 19),(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u48 Z2457 48),(R Z7060 u75 75),(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3619,(R (R Z7569 u19 19) u35 35),Z3619,Z3619⟩⟩,⟨⟨(R u77 (R u73 Z645 73) 77),Z5745,(R u77 (R u73 Z645 73) 77),(R u77 (R u73 Z645 73) 77)⟩,⟨(R Z1870 u116 116),(R (R Z6594 u35 35) u59 59),(R Z1870 u116 116),(R Z1870 u116 116)⟩,⟨Z2781,(R (R (R Z7174 u74 74) u75 75) u82 82),Z2781,Z2781⟩,⟨Z3878,(R Z7665 u59 59),Z3878,Z3878⟩⟩,⟨⟨(R Z1090 u81 81),Z5990,(R Z1090 u81 81),(R Z1090 u81 81)⟩,⟨(R u48 Z2038 48),(R Z6794 u82 82),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z3108,(R Z7267 u74 74),Z3108,Z3108⟩,⟨Z4932,(R Z7798 u105 105),Z4932,Z4932⟩⟩⟩,⟨⟨⟨Z149,Z5277,Z149,Z149⟩,⟨(R (R Z1409 u75 75) u89 89),(R Z6230 u74 74),(R (R Z1409 u75 75) u89 89),(R (R Z1409 u75 75) u89 89)⟩,⟨Z2312,(R Z6951 u82 82),Z2312,Z2312⟩,⟨Z3412,(R (R Z7500 u19 19) u82 82),Z3412,Z3412⟩⟩,⟨⟨Z357,Z5490,Z357,Z357⟩,⟨(R u96 Z1643 96),(R Z6457 u35 35),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2484 112),(R Z7097 u19 19),(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3699,(R Z7589 u19 19),Z3699,Z3699⟩⟩,⟨⟨Z741,Z5800,Z741,Z741⟩,⟨Z1924,(R Z6644 u105 105),Z1924,Z1924⟩,⟨(R u119 (R Z2839 u115 115) 119),(R (R (R Z7206 u35 35) u74 74) u82 82),(R u119 (R Z2839 u115 115) 119),(R u119 (R Z2839 u115 115) 119)⟩,⟨Z4750,(R (R Z7702 u35 35) u89 89),Z4750,Z4750⟩⟩,⟨⟨Z1130,(R Z6046 u82 82),Z1130,Z1130⟩,⟨(R u112 Z2076 112),(R Z6815 u19 19),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z3176,(R (R (R Z7309 u75 75) u82 82) u89 89),Z3176,Z3176⟩,Z4974⟩⟩,⟨⟨⟨(R u1 Z200 1),Z5357,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u96 Z1458 96),(R Z6274 u75 75),(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u48 Z2363 48),(R Z6991 u89 89),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3456,(R (R (R Z7520 u59 59) u82 82) u89 89),Z3456,Z3456⟩⟩,⟨⟨Z473,Z5633,Z473,Z473⟩,⟨Z1712,(R (R Z6498 u35 35) u89 89),Z1712,Z1712⟩,⟨(R u52 (R u51 Z2638 51) 52),(R (R Z7119 u35 35) u89 89),(R u52 (R u51 Z2638 51) 52),(R u52 (R u51 Z2638 51) 52)⟩,⟨Z3760,(R Z7611 u19 19),Z3760,Z3760⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5849,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1955,(R Z6720 u89 89),Z1955,Z1955⟩,⟨Z2965,(R (R Z7226 u19 19) u74 74),Z2965,Z2965⟩,⟨Z4803,(R (R Z7734 u35 35) u105 105),Z4803,Z4803⟩⟩,⟨⟨Z1185,Z6092,Z1185,Z1185⟩,⟨Z2154,Z6840,Z2154,Z2154⟩,⟨Z3211,(R (R Z7329 u19 19) u75 75),Z3211,Z3211⟩,Z5045⟩⟩,⟨⟨⟨Z289,Z5416,Z289,Z289⟩,⟨(R u32 Z1522 32),(R (R Z6373 u82 82) u105 105),(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u48 Z2407 48),(R (R Z7040 u19 19) u74 74),(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3524,(R Z7541 u82 82),Z3524,Z3524⟩⟩,⟨⟨Z531,Z5696,Z531,Z531⟩,⟨Z1796,(R Z6544 u105 105),Z1796,Z1796⟩,⟨Z2734,(R Z7140 u35 35),Z2734,Z2734⟩,⟨Z3849,(R Z7642 u89 89),Z3849,Z3849⟩⟩,⟨⟨(R (R Z1037 u82 82) u116 116),Z5870,(R (R Z1037 u82 82) u116 116),(R (R Z1037 u82 82) u116 116)⟩,⟨Z1992,(R Z6754 u74 74),Z1992,Z1992⟩,⟨Z3032,(R (R (R Z7246 u59 59) u74 74) u89 89),Z3032,Z3032⟩,⟨Z4878,Z7767,Z4878,Z4878⟩⟩,⟨⟨(R u96 Z1235 96),Z6152,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2223,Z6882,Z2223,Z2223⟩,⟨(R u112 (R u96 Z3306 96) 112),(R (R (R Z7351 u59 59) u75 75) u89 89),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩,Z5093⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z5202,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R Z1355 u82 82) u89 89),(R (R Z6206 u74 74) u105 105),(R (R Z1355 u82 82) u89 89),(R (R Z1355 u82 82) u89 89)⟩,⟨(R u112 Z2275 112),(R (R Z6915 u59 59) u74 74),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3359,(R (R Z7382 u75 75) u105 105),Z3359,Z3359⟩⟩,⟨⟨Z334,Z5463,Z334,Z334⟩,⟨(R u32 Z1579 32),(R Z6431 u19 19),(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u112 Z2472 112),(R Z7083 u82 82),(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3637,(R Z7575 u19 19),Z3637,Z3637⟩⟩,⟨⟨(R u77 (R u73 Z656 73) 77),Z5750,(R u77 (R u73 Z656 73) 77),(R u77 (R u73 Z656 73) 77)⟩,⟨(R (R Z1892 u33 33) u53 53),(R Z6600 u35 35),(R (R Z1892 u33 33) u53 53),(R (R Z1892 u33 33) u53 53)⟩,⟨Z2785,(R (R Z7178 u74 74) u75 75),Z2785,Z2785⟩,⟨Z3882,(R Z7685 u59 59),Z3882,Z3882⟩⟩,⟨⟨Z1095,(R Z6002 u105 105),Z1095,Z1095⟩,⟨(R u48 Z2045 48),(R Z6798 u82 82),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R (R Z3127 u53 53) u57 57),(R (R Z7273 u74 74) u105 105),(R (R Z3127 u53 53) u57 57),(R (R Z3127 u53 53) u57 57)⟩,⟨Z4940,(R Z7815 u59 59),Z4940,Z4940⟩⟩⟩,⟨⟨⟨Z164,Z5298,Z164,Z164⟩,⟨(R u32 Z1420 32),(R (R Z6241 u19 19) u75 75),(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u77 Z2331 77),(R Z6959 u19 19),(R u77 Z2331 77),(R u77 Z2331 77)⟩,⟨Z3424,(R Z7504 u82 82),Z3424,Z3424⟩⟩,⟨⟨Z378,Z5503,Z378,Z378⟩,⟨(R u96 Z1647 96),Z6462,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u113 Z2508 113),(R Z7102 u19 19),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3706,(R (R Z7595 u19 19) u59 59),Z3706,Z3706⟩⟩,⟨⟨(R Z747 u13 13),Z5812,(R Z747 u13 13),(R Z747 u13 13)⟩,⟨Z1930,(R Z6652 u105 105),Z1930,Z1930⟩,⟨(R Z2864 u55 55),(R (R Z7212 u74 74) u82 82),(R Z2864 u55 55),(R Z2864 u55 55)⟩,⟨Z4761,(R Z7707 u89 89),Z4761,Z4761⟩⟩,⟨⟨(R Z1142 u82 82),Z6056,(R Z1142 u82 82),(R Z1142 u82 82)⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),Z6819,(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨Z3184,(R (R (R Z7313 u75 75) u82 82) u105 105),Z3184,Z3184⟩,Z4986⟩⟩,⟨⟨⟨(R u1 Z213 1),Z5370,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1481,(R (R Z6286 u59 59) u75 75),Z1481,Z1481⟩,⟨(R u112 Z2377 112),(R (R Z7002 u35 35) u105 105),(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3464,(R (R Z7524 u82 82) u105 105),Z3464,Z3464⟩⟩,⟨⟨Z479,Z5637,Z479,Z479⟩,⟨(R (R Z1735 u33 33) u50 50),(R (R Z6506 u89 89) u105 105),(R (R Z1735 u33 33) u50 50),(R (R Z1735 u33 33) u50 50)⟩,⟨(R u52 Z2648 52),(R Z7125 u89 89),(R u52 Z2648 52),(R u52 Z2648 52)⟩,⟨Z3764,(R (R Z7617 u19 19) u105 105),Z3764,Z3764⟩⟩,⟨⟨(R (R Z906 u17 17) u50 50),Z5857,(R (R Z906 u17 17) u50 50),(R (R Z906 u17 17) u50 50)⟩,⟨Z1959,(R Z6735 u19 19),Z1959,Z1959⟩,⟨Z2978,(R Z7230 u74 74),Z2978,Z2978⟩,⟨Z4808,(R Z7740 u35 35),Z4808,Z4808⟩⟩,⟨⟨(R u119 Z1192 119),(R Z6102 u74 74),(R u119 Z1192 119),(R u119 Z1192 119)⟩,⟨Z2176,(R Z6848 u35 35),Z2176,Z2176⟩,⟨(R Z3235 u55 55),(R Z7333 u75 75),(R Z3235 u55 55),(R Z3235 u55 55)⟩,Z5052⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z5431,(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,⟨(R u32 Z1534 32),(R Z6384 u82 82),(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2427,(R Z7045 u74 74),Z2427,Z2427⟩,⟨Z3557,(R (R Z7547 u82 82) u105 105),Z3557,Z3557⟩⟩,⟨⟨(R Z538 u9 9),Z5712,(R Z538 u9 9),(R Z538 u9 9)⟩,⟨(R (R (R Z1817 u67 67) u97 97) u115 115),Z6560,(R (R (R Z1817 u67 67) u97 97) u115 115),(R (R (R Z1817 u67 67) u97 97) u115 115)⟩,⟨Z2754,(R Z7145 u105 105),Z2754,Z2754⟩,⟨Z3860,Z7649,Z3860,Z3860⟩⟩,⟨⟨(R (R Z1041 u82 82) u116 116),Z5942,(R (R Z1041 u82 82) u116 116),(R (R Z1041 u82 82) u116 116)⟩,⟨Z2010,(R Z6759 u74 74),Z2010,Z2010⟩,⟨Z3044,(R (R Z7250 u74 74) u105 105),Z3044,Z3044⟩,⟨Z4904,(R Z7773 u35 35),Z4904,Z4904⟩⟩,⟨⟨(R u96 Z1244 96),Z6168,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R (R Z2239 u75 75) u105 105),Z6889,(R (R Z2239 u75 75) u105 105),(R (R Z2239 u75 75) u105 105)⟩,⟨Z3319,(R (R Z7355 u75 75) u105 105),Z3319,Z3319⟩,Z5107⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z5217,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R Z1359 u74 74) u82 82),(R Z6214 u74 74),(R (R Z1359 u74 74) u82 82),(R (R Z1359 u74 74) u82 82)⟩,⟨(R u112 Z2285 112),(R (R Z6925 u75 75) u105 105),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3385,(R (R (R Z7490 u19 19) u82 82) u89 89),Z3385,Z3385⟩⟩,⟨⟨(R (R Z347 u67 67) u69 69),Z5469,(R (R Z347 u67 67) u69 69),(R (R Z347 u67 67) u69 69)⟩,⟨(R u96 Z1603 96),(R (R Z6442 u19 19) u59 59),(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u112 Z2476 112),(R Z7087 u82 82),(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3663,(R (R (R Z7579 u19 19) u35 35) u89 89),Z3663,Z3663⟩⟩,⟨⟨Z671,Z5759,Z671,Z671⟩,⟨Z1899,Z6618,Z1899,Z1899⟩,⟨(R u119 Z2822 119),(R (R Z7183 u74 74) u75 75),(R u119 Z2822 119),(R u119 Z2822 119)⟩,⟨Z4734,(R (R Z7690 u89 89) u105 105),Z4734,Z4734⟩⟩,⟨⟨Z1102,Z6026,Z1102,Z1102⟩,⟨(R u112 Z2058 112),(R (R Z6804 u59 59) u82 82),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z3152,(R Z7284 u74 74),Z3152,Z3152⟩,Z4950⟩⟩,⟨⟨⟨Z186,Z5314,Z186,Z186⟩,⟨(R u32 Z1431 32),(R (R Z6250 u75 75) u89 89),(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2348,(R Z6966 u19 19),Z2348,Z2348⟩,⟨Z3434,(R (R Z7510 u59 59) u82 82),Z3434,Z3434⟩⟩,⟨⟨Z392,Z5561,Z392,Z392⟩,⟨(R u96 Z1651 96),Z6474,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u113 Z2554 113),(R Z7107 u89 89),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3719,(R (R Z7600 u19 19) u35 35),Z3719,Z3719⟩⟩,⟨⟨Z777,Z5816,Z777,Z777⟩,⟨Z1936,Z6708,Z1936,Z1936⟩,⟨(R u113 Z2921 113),(R (R (R Z7216 u19 19) u74 74) u89 89),(R u113 Z2921 113),(R u113 Z2921 113)⟩,⟨Z4775,(R (R Z7713 u89 89) u105 105),Z4775,Z4775⟩⟩,⟨⟨(R Z1146 u82 82),Z6064,(R Z1146 u82 82),(R Z1146 u82 82)⟩,⟨Z2139,(R (R Z6830 u35 35) u89 89),Z2139,Z2139⟩,⟨Z3193,(R (R Z7319 u75 75) u82 82),Z3193,Z3193⟩,Z5000⟩⟩,⟨⟨⟨Z261,Z5388,Z261,Z261⟩,⟨Z1501,(R (R Z6350 u19 19) u82 82),Z1501,Z1501⟩,⟨(R u112 Z2388 112),(R Z7008 u35 35),(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3489,(R Z7530 u82 82),Z3489,Z3489⟩⟩,⟨⟨Z517,Z5646,Z517,Z517⟩,⟨Z1750,(R (R Z6528 u59 59) u89 89),Z1750,Z1750⟩,⟨(R u113 Z2713 113),Z7129,(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3816,(R (R Z7630 u19 19) u59 59),Z3816,Z3816⟩⟩,⟨⟨(R (R (R Z985 u67 67) u81 81) u115 115),Z5862,(R (R (R Z985 u67 67) u81 81) u115 115),(R (R (R Z985 u67 67) u81 81) u115 115)⟩,⟨Z1969,Z6740,Z1969,Z1969⟩,⟨Z2993,(R (R Z7236 u59 59) u74 74),Z2993,Z2993⟩,⟨Z4817,Z7747,Z4817,Z4817⟩⟩,⟨⟨(R u32 Z1209 32),Z6122,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R (R Z2185 u74 74) u105 105),(R Z6856 u105 105),(R (R Z2185 u74 74) u105 105),(R (R Z2185 u74 74) u105 105)⟩,⟨(R u119 Z3254 119),(R Z7340 u75 75),(R u119 Z3254 119),(R u119 Z3254 119)⟩,Z5056⟩⟩,⟨⟨⟨Z303,Z5435,Z303,Z303⟩,⟨(R u96 Z1556 96),(R Z6398 u82 82),(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u112 Z2431 112),(R (R Z7051 u59 59) u74 74),(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3572,(R Z7558 u82 82),Z3572,Z3572⟩⟩,⟨⟨Z588,Z5720,Z588,Z588⟩,⟨Z1846,(R Z6570 u35 35),Z1846,Z1846⟩,⟨Z2770,Z7151,Z2770,Z2770⟩,⟨Z3868,(R (R Z7653 u35 35) u105 105),Z3868,Z3868⟩⟩,⟨⟨(R (R Z1064 u17 17) u53 53),Z5956,(R (R Z1064 u17 17) u53 53),(R (R Z1064 u17 17) u53 53)⟩,⟨(R u119 Z2019 119),(R (R Z6766 u19 19) u75 75),(R u119 Z2019 119),(R u119 Z2019 119)⟩,⟨(R Z3050 u115 115),(R Z7256 u74 74),(R Z3050 u115 115),(R Z3050 u115 115)⟩,⟨Z4914,(R (R Z7779 u35 35) u105 105),Z4914,Z4914⟩⟩,⟨⟨(R (R Z1275 u9 9) u17 17),(R (R Z6180 u74 74) u82 82),(R (R Z1275 u9 9) u17 17),(R (R Z1275 u9 9) u17 17)⟩,⟨(R u48 Z2247 48),(R Z6894 u105 105),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3325,(R (R (R Z7363 u35 35) u75 75) u105 105),Z3325,Z3325⟩,Z5146⟩⟩⟩,⟨⟨⟨⟨(R u1 Z90 1),Z5235,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R (R Z1385 u19 19) u59 59),(R Z6223 u74 74),(R (R Z1385 u19 19) u59 59),(R (R Z1385 u19 19) u59 59)⟩,⟨Z2300,(R Z6947 u82 82),Z2300,Z2300⟩,⟨Z3393,(R (R (R Z7494 u19 19) u82 82) u105 105),Z3393,Z3393⟩⟩,⟨⟨(R (R Z352 u67 67) u69 69),Z5478,(R (R Z352 u67 67) u69 69),(R (R Z352 u67 67) u69 69)⟩,⟨(R u96 Z1608 96),(R Z6450 u89 89),(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u112 Z2480 112),(R (R Z7093 u59 59) u82 82),(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3670,(R (R Z7585 u19 19) u89 89),Z3670,Z3670⟩⟩,⟨⟨Z697,Z5784,Z697,Z697⟩,⟨(R (R Z1919 u69 69) u97 97),Z6628,(R (R Z1919 u69 69) u97 97),(R (R Z1919 u69 69) u97 97)⟩,⟨(R u119 (R Z2834 u115 115) 119),(R (R (R Z7202 u19 19) u74 74) u82 82),(R u119 (R Z2834 u115 115) 119),(R u119 (R Z2834 u115 115) 119)⟩,⟨Z4742,(R Z7696 u89 89),Z4742,Z4742⟩⟩,⟨⟨Z1113,(R Z6035 u74 74),Z1113,Z1113⟩,⟨(R u112 Z2067 112),(R Z6808 u19 19),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z3157,(R Z7291 u74 74),Z3157,Z3157⟩,Z4959⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),Z5345,(R (R Z190 u66 66) u67 67),(R (R Z190 u66 66) u67 67)⟩,⟨(R u96 Z1446 96),(R Z6262 u75 75),(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u48 Z2352 48),(R Z6982 u89 89),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3451,(R (R Z7514 u82 82) u89 89),Z3451,Z3451⟩⟩,⟨⟨Z405,Z5614,Z405,Z405⟩,⟨(R u96 Z1655 96),(R Z6488 u59 59),(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u52 (R u51 Z2634 51) 52),(R Z7111 u105 105),(R u52 (R u51 Z2634 51) 52),(R u52 (R u51 Z2634 51) 52)⟩,⟨Z3755,(R (R Z7605 u19 19) u105 105),Z3755,Z3755⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5837,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1950,(R Z6714 u74 74),Z1950,Z1950⟩,⟨Z2946,(R (R (R Z7220 u19 19) u74 74) u105 105),Z2946,Z2946⟩,⟨Z4787,(R Z7724 u89 89),Z4787,Z4787⟩⟩,⟨⟨(R (R Z1173 u19 19) u55 55),Z6070,(R (R Z1173 u19 19) u55 55),(R (R Z1173 u19 19) u55 55)⟩,⟨Z2144,(R Z6836 u89 89),Z2144,Z2144⟩,⟨Z3205,(R (R (R Z7323 u19 19) u35 35) u75 75),Z3205,Z3205⟩,Z5027⟩⟩,⟨⟨⟨Z269,Z5412,Z269,Z269⟩,⟨(R u77 Z1512 77),(R (R Z6366 u35 35) u82 82),(R u77 Z1512 77),(R u77 Z1512 77)⟩,⟨(R u48 Z2403 48),Z7030,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3496,(R (R Z7536 u35 35) u82 82),Z3496,Z3496⟩⟩,⟨⟨Z521,Z5652,Z521,Z521⟩,⟨(R (R Z1760 u66 66) u97 97),(R Z6536 u35 35),(R (R Z1760 u66 66) u97 97),(R (R Z1760 u66 66) u97 97)⟩,⟨(R u119 (R u113 Z2720 113) 119),(R Z7135 u59 59),(R u119 (R u113 Z2720 113) 119),(R u119 (R u113 Z2720 113) 119)⟩,⟨Z3831,(R (R Z7634 u35 35) u89 89),Z3831,Z3831⟩⟩,⟨⟨(R u52 Z1002 52),Z5866,(R u52 Z1002 52),(R u52 Z1002 52)⟩,⟨Z1974,(R (R Z6750 u74 74) u82 82),Z1974,Z1974⟩,⟨Z2998,(R (R Z7240 u74 74) u89 89),Z2998,Z2998⟩,⟨Z4839,(R Z7753 u105 105),Z4839,Z4839⟩⟩,⟨⟨(R u32 Z1219 32),(R Z6134 u35 35),(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2189,(R Z6866 u105 105),Z2189,Z2189⟩,⟨(R u48 (R u32 Z3280 32) 48),(R (R Z7345 u75 75) u89 89),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩,Z5065⟩⟩,⟨⟨⟨Z314,Z5439,Z314,Z314⟩,⟨(R u96 Z1561 96),(R Z6410 u19 19),(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u112 Z2435 112),(R Z7056 u75 75),(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3614,(R Z7565 u82 82),Z3614,Z3614⟩⟩,⟨⟨(R (R Z613 u74 74) u75 75),Z5730,(R (R Z613 u74 74) u75 75),(R (R Z613 u74 74) u75 75)⟩,⟨Z1859,(R Z6582 u35 35),Z1859,Z1859⟩,⟨Z2774,(R Z7157 u105 105),Z2774,Z2774⟩,⟨Z3872,(R Z7659 u35 35),Z3872,Z3872⟩⟩,⟨⟨Z1070,(R Z5974 u82 82),Z1070,Z1070⟩,⟨Z2025,(R (R Z6770 u35 35) u75 75),Z2025,Z2025⟩,⟨(R Z3100 u116 116),(R (R Z7262 u35 35) u74 74),(R Z3100 u116 116),(R Z3100 u116 116)⟩,⟨Z4921,(R (R Z7789 u35 35) u59 59),Z4921,Z4921⟩⟩,⟨⟨Z1307,(R Z6188 u74 74),Z1307,Z1307⟩,⟨(R u48 Z2254 48),(R (R Z6904 u19 19) u74 74),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3331,(R (R Z7369 u35 35) u75 75),Z3331,Z3331⟩,Z5178⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29444 ok29444)
