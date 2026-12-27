import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H4_R1_H2_R1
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
private def s31027 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3309943) (lf 57349) (lf 57349)) (node (lf 8633913991695816810658) (lf 5829873772398985314328) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 12175256455500821782538) (lf 8855419053356566134862) (lf 12175256455500821782538) (lf 12175256455500821782538)) (node (lf 140203907735759) (lf 7748398199865981878284) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 1155085) (lf 810737553593761820) (lf 1155085) (lf 1155085)) (node (lf 1378133375302656018) (lf 7600977379558972555294) (lf 1378133375302656018) (lf 1378133375302656018)) (node (lf 1728595) (lf 134151224328212) (lf 1728595) (lf 1728595)) (node (lf 136905775325369) (lf 9224281845351552991252) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 98966516727957) (lf 837768497676632116) (lf 98966516727957) (lf 98966516727957)) (node (lf 8120639513) (lf 8043591158634331406380) (lf 8120639513) (lf 8120639513)) (node (lf 14564368585) (lf 909835987185123398) (lf 14564368585) (lf 14564368585)) (node (lf 2105593) (lf 135256306122870) (lf 2105593) (lf 2105593))) (node (node (lf 1318945) (lf 1144034163059310682) (lf 1318945) (lf 1318945)) (node (lf 17114325179) (lf 8043618185729653817398) (lf 17114325179) (lf 17114325179)) (node (lf 14966972575) (lf 945846090828759048) (lf 14966972575) (lf 14966972575)) (node (lf 3326259) (lf 16376021042) (lf 3326259) (lf 3326259)))) (node (node (node (lf 2617319431) (lf 3539325) (lf 2617319431) (lf 2617319431)) (node (lf 846771849111306380) (lf 9297870665461944008728) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 1679437) (lf 9372063002007264231514) (lf 1679437) (lf 1679437)) (node (lf 140753663541456) (lf 8781559983183671934988) (lf 140753663541456) (lf 140753663541456))) (node (node (lf 112710479126669) (lf 837759151492251678) (lf 112710479126669) (lf 112710479126669)) (node (lf 134702859460787) (lf 7379517376979811090472) (lf 134702859460787) (lf 134702859460787)) (node (lf 14564368595) (lf 2105508) (lf 14564368595) (lf 14564368595)) (node (lf 140204713140443) (lf 909818395200405542) (lf 140204713140443) (lf 140204713140443))) (node (node (lf 117659959279768) (lf 981884785264377910) (lf 117659959279768) (lf 117659959279768)) (node (lf 11585104751533025091626) (lf 7527082325669036064814) (lf 11585104751533025091626) (lf 11585104751533025091626)) (node (lf 14967070931) (lf 1157555959674814538) (lf 14967070931) (lf 14967070931)) (node (lf 3383707) (lf 8781559997477323096102) (lf 3383707) (lf 3383707))) (node (node (lf 98967322140834) (lf 7526974222785304559632) (lf 98967322140834) (lf 98967322140834)) (node (lf 1564849) (lf 9150666024534118629430) (lf 1564849) (lf 1564849)) (node (lf 1810593) (lf 9076563770976462258184) (lf 1810593) (lf 1810593)) (node (lf 3506497) (lf 8781596046065551425610) (lf 3506497) (lf 3506497)))) (node (node (node (lf 40134926016521) (lf 837759150552727568) (lf 40134926016521) (lf 40134926016521)) (node (lf 131404458746023) (lf 6862963500321660567580) (lf 131404458746023) (lf 131404458746023)) (node (lf 131405666967751) (lf 945844441561317384) (lf 131405666967751) (lf 131405666967751)) (node (lf 139104933028053) (lf 891802896105521172) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 1187857) (lf 900812295390167080) (lf 1187857) (lf 1187857)) (node (lf 9002857885867424645268) (lf 9298059825442386935848) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 12618104422856315822162) (lf 1157555957258895398) (lf 12618104422856315822162) (lf 12618104422856315822162)) (node (lf 2072701) (lf 891810593760657458) (lf 2072701) (lf 2072701))) (node (node (lf 10671595659) (lf 1117002669690388552) (lf 10671595659) (lf 10671595659)) (node (lf 1548349) (lf 7822338317239982850094) (lf 1548349) (lf 1548349)) (node (lf 8389369933) (lf 1157560360137310318) (lf 8389369933) (lf 8389369933)) (node (lf 3408153) (lf 8781541985277836836906) (lf 3408153) (lf 3408153))) (node (node (lf 127005875298439) (lf 6420223621556246741008) (lf 127005875298439) (lf 127005875298439)) (node (lf 1671368) (lf 9371909862027747311674) (lf 1671368) (lf 1671368)) (node (lf 16040911015) (lf 137448081276936) (lf 16040911015) (lf 16040911015)) (node (lf 3195219) (lf 16510779510) (lf 3195219) (lf 3195219)))) (node (node (node (lf 900812294115631238) (lf 819744752580083736) (lf 900812294115631238) (lf 900812294115631238)) (node (lf 11879702701) (lf 7600977378459460927516) (lf 11879702701) (lf 11879702701)) (node (lf 7583965261) (lf 909815644810723340) (lf 7583965261) (lf 7583965261)) (node (lf 140204444672215) (lf 7305712375291212873748) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 3422724115) (lf 1116987276527599660) (lf 3422724115) (lf 3422724115)) (node (lf 12282388647) (lf 9371927866530652176424) (lf 12282388647) (lf 12282388647)) (node (lf 9076798002144061571270) (lf 1071950180607967274) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 140204578889951) (lf 13557334090) (lf 140204578889951) (lf 140204578889951))) (node (node (lf 10478020867438799912972) (lf 1135020366734786638) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 16980091061) (lf 9372062977818008420398) (lf 16980091061) (lf 16980091061)) (node (lf 8523604059) (lf 6124985639985762959368) (lf 8523604059) (lf 8523604059)) (node (lf 3260711) (lf 9076870034442821681194) (lf 3260711) (lf 3260711))) (node (node (lf 6789194545579406164104) (lf 9371756716550672252944) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 963883583378350214) (lf 9298239987019668127816) (lf 963883583378350214) (lf 963883583378350214)) (node (lf 16040943819) (lf 747687707492532236) (lf 16040943819) (lf 16040943819)) (lf 3408225)))) (node (node (node (node (lf 155655) (lf 3506553) (lf 155655) (lf 155655)) (node (lf 1417261) (lf 7379400274593406222360) (lf 1417261) (lf 1417261)) (node (lf 120410416455883) (lf 9372062995410194464846) (lf 120410416455883) (lf 120410416455883)) (node (lf 140203773452495) (lf 9076563773175485513740) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 42334217707533) (lf 927831143905607708) (lf 42334217707533) (lf 42334217707533)) (node (lf 8929061901273753084066) (lf 7527046293573482151976) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 1522263958689046546) (lf 93469494558753) (lf 1522263958689046546) (lf 1522263958689046546)) (node (lf 9445854497302812229816) (lf 9076743921558627172372) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 10671562887) (lf 954862087988478004) (lf 10671562887) (lf 10671562887)) (node (lf 16711622839) (lf 7600896322462261133356) (lf 16711622839) (lf 16711622839)) (node (lf 14564270233) (lf 13288874054) (lf 14564270233) (lf 14564270233)) (node (lf 3219847) (lf 93469628776486) (lf 3219847) (lf 3219847))) (node (node (lf 270353) (lf 1135043456478969976) (lf 270353) (lf 270353)) (node (lf 12819226783) (lf 9150485880549023481910) (lf 12819226783) (lf 12819226783)) (node (lf 778321) (lf 1107975677414391816) (lf 778321) (lf 778321)) (node (lf 3359031) (lf 1108019660698075186) (lf 3359031) (lf 3359031)))) (node (node (node (lf 4765048839) (lf 3441023) (lf 4765048839) (lf 4765048839)) (node (lf 3288719403) (lf 9371765728147973521432) (lf 3288719403) (lf 3288719403)) (node (lf 14832738507) (lf 9372081032898448162936) (lf 14832738507) (lf 14832738507)) (node (lf 16846332147) (lf 8781596011980690964492) (lf 16846332147) (lf 16846332147))) (node (node (lf 918820095555379338) (lf 954852741804097566) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 101716973625493) (lf 7379535391378320605224) (lf 101716973625493) (lf 101716973625493)) (node (lf 14295916693) (lf 765703206922960934) (lf 14295916693) (lf 14295916693)) (node (lf 140204578857179) (lf 134151560003622) (lf 140204578857179) (lf 140204578857179))) (node (node (lf 10330428900450345582600) (lf 900822190994817082) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 12685107371) (lf 7600878309163263246382) (lf 12685107371) (lf 12685107371)) (node (lf 138003407855819) (lf 14093533217) (lf 138003407855819) (lf 138003407855819)) (node (lf 3162383) (lf 16375922726) (lf 3162383) (lf 3162383))) (node (node (lf 10846928735012546469894) (lf 8043483056850111528976) (lf 10846928735012546469894) (lf 10846928735012546469894)) (node (lf 1548465) (lf 9372062982216054931510) (lf 1548465) (lf 1548465)) (node (lf 2105553) (lf 1098976174740488200) (lf 2105553) (lf 2105553)) (node (lf 3211591) (lf 135253487173706) (lf 3211591) (lf 3211591)))) (node (node (node (lf 79791760605864921497911300) (lf 963859940119330832) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 1071961176731410602) (lf 7895981168451274506268) (lf 1071961176731410602) (lf 1071961176731410602)) (node (lf 131406606491847) (lf 134151224229896) (lf 131406606491847) (lf 131406606491847)) (node (lf 1135043461982863572) (lf 1071946881200668692) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 3288473609) (lf 963862690173468712) (lf 3288473609) (lf 3288473609)) (node (lf 65424633258023) (lf 9371864816135868874792) (lf 65424633258023) (lf 65424633258023)) (node (lf 135804250415303) (lf 1157560355305472038) (lf 135804250415303) (lf 135804250415303)) (node (lf 139105067245789) (lf 1071954578855804978) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 14698127499) (lf 954875282128011340) (lf 14698127499) (lf 14698127499)) (node (lf 4094074925) (lf 8855364992568851546158) (lf 4094074925) (lf 4094074925)) (node (lf 14832853197) (lf 1157562559697469558) (lf 14832853197) (lf 14832853197)) (node (lf 3375389) (lf 8781559999676346351658) (lf 3375389) (lf 3375389))) (node (node (lf 8486322021408760414342) (lf 6862963493724590800912) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 47834058006599) (lf 9298239979323086733370) (lf 47834058006599) (lf 47834058006599)) (node (lf 1108016365720617126) (lf 738671712144621580) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3342675) (lf 1126035163148402806) (lf 3342675) (lf 3342675)))) (node (node (node (lf 106507) (lf 927831143637172248) (lf 106507) (lf 106507)) (node (lf 11879686313) (lf 9371864809538799108124) (lf 11879686313) (lf 11879686313)) (node (lf 7583965201) (lf 17248124940) (lf 7583965201) (lf 7583965201)) (node (lf 140204310323383) (lf 7453376399873705295892) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 29139004497941) (lf 837765199141748782) (lf 29139004497941) (lf 29139004497941)) (node (lf 16577454263) (lf 9372062974519473537064) (lf 16577454263) (lf 16577454263)) (node (lf 8120901719) (lf 1157560355573907498) (lf 8120901719) (lf 8120901719)) (node (lf 140204310388959) (lf 1126010968523882570) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 10537312397) (lf 1080980469741125716) (lf 10537312397) (lf 10537312397)) (node (lf 9298010295745849426076) (lf 8043618184630142189620) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 6376054815) (lf 7453151213295266594824) (lf 6376054815) (lf 6376054815)) (node (lf 3424553) (lf 7748524321546269409330) (lf 3424553) (lf 3424553))) (node (node (lf 828759099802173576) (lf 8043618164838932889616) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 1646665) (lf 8043735291414593568844) (lf 1646665) (lf 1646665)) (node (lf 15772246187) (lf 945846091097194508) (lf 15772246187) (lf 15772246187)) (lf 3539297)))) (node (node (node (node (lf 1335431) (lf 3277179) (lf 1335431) (lf 1335431)) (node (lf 95119232770189) (lf 8043483061248158040088) (lf 95119232770189) (lf 95119232770189)) (node (lf 129207314800843) (lf 9371927891819419615318) (lf 129207314800843) (lf 129207314800843)) (node (lf 9372026984762366017742) (lf 1098976175008923660) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 81000834017446539126980612) (lf 1080953531236483100) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1482805) (lf 7379481348182792060968) (lf 1482805) (lf 1482805)) (node (lf 133605361361107) (lf 141300533067846) (lf 133605361361107) (lf 133605361361107)) (node (lf 69827377979483) (lf 135249863294996) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 14429659271) (lf 1116991674574110772) (lf 14429659271) (lf 14429659271)) (node (lf 12416524441) (lf 7600977387255553949740) (lf 12416524441) (lf 12416524441)) (node (lf 67626206978123) (lf 134153707462726) (lf 67626206978123) (lf 67626206978123)) (node (lf 3318163) (lf 8781451911086266007590) (lf 3318163) (lf 3318163))) (node (node (lf 1319057) (lf 5829855753602429288464) (lf 1319057) (lf 1319057)) (node (lf 516157) (lf 8855364996966898057270) (lf 516157) (lf 516157)) (node (lf 1827037) (lf 7305658325498614562824) (lf 1827037) (lf 1827037)) (node (lf 3391803) (lf 9076743949046417866822) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1368199) (lf 734170311808974864) (lf 1368199) (lf 1368199)) (node (lf 7449468971) (lf 6346391615862070296604) (lf 7449468971) (lf 7449468971)) (node (lf 990906280989769868) (lf 90169080553480) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 16577880275) (lf 135249326424076) (lf 16577880275) (lf 16577880275))) (node (node (lf 3154370577) (lf 1116982328389730334) (lf 3154370577) (lf 3154370577)) (node (lf 134702859460773) (lf 8855274917277769089064) (lf 134702859460773) (lf 134702859460773)) (node (lf 16443482325) (lf 1157533967026012198) (lf 16443482325) (lf 16443482325)) (node (lf 138005018534075) (lf 891806195714146346) (lf 138005018534075) (lf 138005018534075))) (node (node (lf 10268876937) (lf 963872585778118714) (lf 10268876937) (lf 10268876937)) (node (lf 12819325099) (lf 7600896323561772761134) (lf 12819325099) (lf 12819325099)) (node (lf 9224371956933029675210) (lf 1157555960211685458) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3408145) (lf 1126034058402283558) (lf 3408145) (lf 3408145))) (node (node (lf 1324087980348203014) (lf 6420178585559972954128) (lf 1324087980348203014) (lf 1324087980348203014)) (node (lf 1515681) (lf 7822338323837052616762) (lf 1515681) (lf 1515681)) (node (lf 1990887) (lf 111059801817096) (lf 1990887) (lf 1990887)) (node (lf 3342663) (lf 16376283218) (lf 3342663) (lf 3342663)))) (node (node (node (lf 110511187370119) (lf 1134996725959720976) (lf 110511187370119) (lf 110511187370119)) (node (lf 3288719401) (lf 7600842270470639566876) (lf 3288719401) (lf 3288719401)) (node (lf 1071978771065200842) (lf 725160913262510092) (lf 1071978771065200842) (lf 1071978771065200842)) (node (lf 1135043461982617780) (lf 6272640663966070390804) (lf 1135043461982617780) (lf 1135043461982617780))) (node (node (lf 97316510998665) (lf 1134999476013858856) (lf 97316510998665) (lf 97316510998665)) (node (lf 101717107957927) (lf 9150512894450206359592) (lf 101717107957927) (lf 101717107957927)) (node (lf 14967038163) (lf 891806195512819754) (lf 14967038163) (lf 14967038163)) (node (lf 1153060609606779068) (lf 909835987386449990) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 14698373279) (lf 1117004868713644108) (lf 14698373279) (lf 14698373279)) (node (lf 8389107757) (lf 9371900848231422787630) (lf 8389107757) (lf 8389107757)) (node (lf 16980353237) (lf 6567671468958578475016) (lf 16980353237) (lf 16980353237)) (node (lf 3522845) (lf 8781596028473365381162) (lf 3522845) (lf 3522845))) (node (node (lf 10920724719606218145800) (lf 9371720687753653223440) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 1468220762757849094) (lf 9371864833728054919240) (lf 1468220762757849094) (lf 1468220762757849094)) (node (lf 991305) (lf 7305577262904345001996) (lf 991305) (lf 991305)) (lf 3424599))) (node (node (node (lf 614411) (lf 1080953530968047640) (lf 614411) (lf 614411)) (node (lf 16174686377) (lf 9372026939125384740892) (lf 16174686377) (lf 16174686377)) (node (lf 14027448465) (lf 747686058761961492) (lf 14027448465) (lf 14027448465)) (node (lf 9372063017957968363702) (lf 1098987170662236180) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 83417800140907063963435012) (lf 954858789453594670) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 3825655861) (lf 7600842279266732589100) (lf 3825655861) (lf 3825655861)) (node (lf 5973385241) (lf 1157536166854606898) (lf 5973385241) (lf 5973385241)) (node (lf 9445881518900173848766) (lf 1126015366570393682) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 14832345229) (lf 981902377450422358) (lf 14832345229) (lf 14832345229)) (node (lf 8523341883) (lf 8043699249423435006004) (lf 8523341883) (lf 8523341883)) (node (lf 14967070935) (lf 1098959682065825800) (lf 14967070935) (lf 14967070935)) (node (lf 3309867) (lf 7748542335944778924082) (lf 3309867) (lf 3309867))) (node (node (lf 1342104577880981547) (lf 8043699229632225706000) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 13490512009) (lf 9372081008709192351820) (lf 13490512009) (lf 13490512009)) (node (lf 69826572574767) (lf 1107975677682827276) (lf 69826572574767) (lf 69826572574767)) (lf 3285391)))) (node (node (node (node (lf 1409359877) (lf 3416479) (lf 1409359877) (lf 1409359877)) (node (lf 6936768500368374268044) (lf 6420178589958019465240) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 981897982156300426) (lf 9150666044325327929434) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 9372026984762097385646) (lf 108861046964236) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 95118293049483) (lf 756694358199435294) (lf 95118293049483) (lf 95118293049483)) (node (lf 101716973740197) (lf 9150368779262130241576) (lf 101716973740197) (lf 101716973740197)) (node (lf 133055538430163) (lf 115459727827026) (lf 133055538430163) (lf 133055538430163)) (node (lf 1702428837122097210) (lf 1126034057194323988) (lf 1702428837122097210) (lf 1702428837122097210))) (node (node (lf 14429905055) (lf 918834390481076278) (lf 14429905055) (lf 14429905055)) (node (lf 1531963) (lf 8043708252224643252268) (lf 1531963) (lf 1531963)) (node (lf 12765696389844770185290) (lf 945866983227408458) (lf 12765696389844770185290) (lf 12765696389844770185290)) (node (lf 3449251) (lf 108862791794726) (lf 3449251) (lf 3449251))) (node (node (lf 1466531) (lf 7600743184681767469072) (lf 1466531) (lf 1466531)) (node (lf 401441) (lf 9298122883533751631926) (lf 401441) (lf 401441)) (node (lf 1826977) (lf 7453250292487068925960) (lf 1826977) (lf 1826977)) (node (lf 3375425) (lf 137452242026566) (lf 3375425) (lf 3375425)))) (node (node (node (lf 22541129293829) (lf 774708755769425936) (lf 22541129293829) (lf 22541129293829)) (node (lf 131403519221927) (lf 8855148809891132719132) (lf 131403519221927) (lf 131403519221927)) (node (lf 7449731147) (lf 765700456466169864) (lf 7449731147) (lf 7449731147)) (node (lf 16309182643) (lf 9224479999337111142412) (lf 16309182643) (lf 16309182643))) (node (node (lf 9961448981879765155846) (lf 783718705078321192) (lf 9961448981879765155846) (lf 9961448981879765155846)) (node (lf 9002857885867424759972) (lf 7600959370658021179432) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1761367) (lf 1157540564095877158) (lf 1761367) (lf 1761367)) (node (lf 9372081034555501002938) (lf 1071950180809293866) (lf 9372081034555501002938) (lf 9372081034555501002938))) (node (node (lf 14564139161) (lf 1144016570873266234) (lf 14564139161) (lf 14564139161)) (node (lf 138001260109995) (lf 9371783754641110941742) (lf 138001260109995) (lf 138001260109995)) (node (lf 6241869853) (lf 2105588) (lf 6241869853) (lf 6241869853)) (node (lf 3195157) (lf 1098976177022189610) (lf 3195157) (lf 3195157))) (node (node (lf 127005875314855) (lf 7822131135164449013776) (lf 127005875314855) (lf 127005875314855)) (node (lf 2105505) (lf 9371873833230728282170) (lf 2105505) (lf 2105505)) (node (lf 1990819) (lf 9224317867551502254088) (lf 1990819) (lf 1990819)) (node (lf 3342667) (lf 9224444009022999085138) (lf 3342667) (lf 3342667)))) (node (node (node (lf 110512261177481) (lf 756694357796782104) (lf 110512261177481) (lf 110512261177481)) (node (lf 7583703085) (lf 9371765730346996776988) (lf 7583703085) (lf 7583703085)) (node (lf 5436465229) (lf 747686058225090572) (lf 5436465229) (lf 5436465229)) (node (lf 66528440148023) (lf 7453250299084138692628) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 936836693155217544) (lf 918828892922937388) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 135802102669479) (lf 9371909852132142661672) (lf 135802102669479) (lf 135802102669479)) (node (lf 135804653068487) (lf 945849391041364010) (lf 135804653068487) (lf 135804653068487)) (node (lf 115457138711704186634616894) (lf 134153707487302) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 119859250970780) (lf 963883580894396494) (lf 119859250970780) (lf 119859250970780)) (node (lf 12685107357) (lf 9298140893534214635566) (lf 12685107357) (lf 12685107357)) (node (lf 16980353181) (lf 1098955284019249160) (lf 16980353181) (lf 16980353181)) (node (lf 3490079) (lf 16375955498) (lf 3490079) (lf 3490079))) (node (node (lf 97318121824393) (lf 7822203192758487072784) (lf 97318121824393) (lf 97318121824393)) (node (lf 118210990497927) (lf 8855401035659521736776) (lf 118210990497927) (lf 118210990497927)) (node (lf 8121098281) (lf 8781316788803793485836) (lf 8121098281) (lf 8121098281)) (lf 3440987))) (node (node (node (lf 13624254603) (lf 734173611149213724) (lf 13624254603) (lf 13624254603)) (node (lf 32439284441139) (lf 6715398556030482104350) (lf 32439284441139) (lf 32439284441139)) (node (lf 16174948553) (lf 1157533965818052628) (lf 16174948553) (lf 16174948553)) (node (lf 9372058511608756486326) (lf 111060607123476) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 99516339658901) (lf 1116988376039227438) (lf 99516339658901) (lf 99516339658901)) (node (lf 3825639449) (lf 7527082324569524437036) (lf 3825639449) (lf 3825639449)) (node (lf 14564384981) (lf 1157555958064201778) (lf 14564384981) (lf 14564384981)) (node (lf 1056889) (lf 16778559610) (lf 1056889) (lf 1056889))) (node (node (lf 1564831) (lf 1144031964036055126) (lf 1564831) (lf 1564831)) (node (lf 8523341855) (lf 9371900851529957670964) (lf 8523341855) (lf 8523341855)) (node (lf 14967038159) (lf 765702105733611528) (lf 14967038159) (lf 14967038159)) (node (lf 3195187) (lf 115460666966066) (lf 3195187) (lf 3195187))) (node (node (lf 102816082665643) (lf 9150512881256066826256) (lf 102816082665643) (lf 102816082665643)) (node (lf 14564270217) (lf 8855401038958056620110) (lf 14564270217) (lf 14564270217)) (node (lf 1648379043718479918) (lf 91268860657676) (lf 1648379043718479918) (lf 1648379043718479918)) (lf 3457393))))) (node (node (node (node (node (lf 90117) (lf 3408249) (lf 90117) (lf 90117)) (node (lf 8633859947400709554314) (lf 6346382606463792283672) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1486230763086635018) (lf 9371927887421373104206) (lf 1486230763086635018) (lf 1486230763086635018)) (node (lf 132507191861423) (lf 93467883945996) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 24740152582149) (lf 819744752848519196) (lf 24740152582149) (lf 24740152582149)) (node (lf 1378133375436873746) (lf 9150512888952648220702) (lf 1378133375436873746) (lf 1378133375436873746)) (node (lf 50033618231379) (lf 1107974028952256532) (lf 50033618231379) (lf 50033618231379)) (node (lf 136905641107641) (lf 115458653700116) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 116558702772373) (lf 900818892459933748) (lf 116558702772373) (lf 116558702772373)) (node (lf 12416639157) (lf 9371756731943835041836) (lf 12416639157) (lf 12416639157)) (node (lf 16711885013) (lf 1157536168196784198) (lf 16711885013) (lf 16711885013)) (node (lf 2105585) (lf 137455329378426) (lf 2105585) (lf 2105585))) (node (node (lf 270367) (lf 1117024659922944112) (lf 270367) (lf 270367)) (node (lf 12819292335) (lf 9297996782744185028662) (lf 12819292335) (lf 12819292335)) (node (lf 17114587295) (lf 11006967816) (lf 17114587295) (lf 17114587295)) (node (lf 3391797) (lf 135251876560946) (lf 3391797) (lf 3391797)))) (node (node (node (lf 4764803079) (lf 3359103) (lf 4764803079) (lf 4764803079)) (node (lf 846773498580074636) (lf 7379454317788934766616) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 12249052440094493458444) (lf 9298276037806919712880) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 1153054011731607728) (lf 9076707888363561631756) (lf 1153054011731607728) (lf 1153054011731607728))) (node (node (lf 112711552868493) (lf 900809546275553310) (lf 112711552868493) (lf 112711552868493)) (node (lf 99517816152213) (lf 8855256902879259574312) (lf 99517816152213) (lf 99517816152213)) (node (lf 119311307530389) (lf 141303217422446) (lf 119311307530389) (lf 119311307530389)) (node (lf 140204713140411) (lf 945847192219435046) (lf 140204713140411) (lf 140204713140411))) (node (node (lf 117659959230598) (lf 1080963977066709046) (lf 117659959230598) (lf 117659959230598)) (node (lf 103916399648939) (lf 7600869301964008489006) (lf 103916399648939) (lf 103916399648939)) (node (lf 138003676356811) (lf 134153975898186) (lf 138003676356811) (lf 138003676356811)) (node (lf 3178761) (lf 115459861659686) (lf 3178761) (lf 3178761))) (node (node (lf 98967590576290) (lf 7600761199080276983824) (lf 98967590576290) (lf 98967590576290)) (node (lf 1564833) (lf 9298239977124063477814) (lf 1564833) (lf 1564833)) (node (lf 1777873) (lf 9224137723566407106568) (lf 1777873) (lf 1777873)) (node (lf 3522881) (lf 1098993771355979850) (lf 3522881) (lf 3522881)))) (node (node (node (lf 40134926082057) (lf 900809545336029200) (lf 40134926082057) (lf 40134926082057)) (node (lf 855780697969082534) (lf 7527046286976412385308) (lf 855780697969082534) (lf 855780697969082534)) (node (lf 122609439695047) (lf 17248092168) (lf 122609439695047) (lf 122609439695047)) (node (lf 139104933028021) (lf 909817294615035924) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 1140957193) (lf 918826693899681832) (lf 1140957193) (lf 1140957193)) (node (lf 1499191) (lf 9371846801737359360040) (lf 1499191) (lf 1499191)) (node (lf 12618104422856315822150) (lf 134151559979046) (lf 12618104422856315822150) (lf 12618104422856315822150)) (node (lf 14020102025499227422780) (lf 909824992270172210) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 12550660253) (lf 1135017068199903304) (lf 12550660253) (lf 12550660253)) (node (lf 4094124085) (lf 9371864819434403758126) (lf 4094124085) (lf 4094124085)) (node (lf 6241755165) (lf 1157562559160598638) (lf 6241755165) (lf 6241755165)) (node (lf 3424537) (lf 1098987172138631210) (lf 3424537) (lf 3424537))) (node (node (lf 6715398561535624495238) (lf 7527028265980833103888) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 1736904) (lf 8855419042361449857082) (lf 1736904) (lf 1736904)) (node (lf 16577781959) (lf 9076870015751124008968) (lf 16577781959) (lf 16577781959)) (node (lf 3227987) (lf 16779214970) (lf 3227987) (lf 3227987)))) (node (node (node (lf 900812294652502150) (lf 837759151089598488) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 11879702697) (lf 7822338307344378200092) (lf 11879702697) (lf 11879702697)) (node (lf 5436448785) (lf 945844441829752844) (lf 5436448785) (lf 5436448785)) (node (lf 140204444672183) (lf 7453286327881157722132) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 5570207763) (lf 1144008874291871788) (lf 5570207763) (lf 5570207763)) (node (lf 135801968418983) (lf 9298239969427482083368) (lf 135801968418983) (lf 135801968418983)) (node (lf 1777753) (lf 1157555957527330858) (lf 1777753) (lf 1777753)) (node (lf 140204578889919) (lf 1071967772995338314) (lf 140204578889919) (lf 140204578889919))) (node (node (lf 10478164998020239958036) (lf 1144027565989544014) (lf 10478164998020239958036) (lf 10478164998020239958036)) (node (lf 12684992669) (lf 9371765743541136310324) (lf 12684992669) (lf 12684992669)) (node (lf 6376087583) (lf 6272559592575707807752) (lf 6376087583) (lf 6376087583)) (node (lf 3309863) (lf 1108019660161204266) (lf 3309863) (lf 3309863))) (node (node (lf 828759099802173604) (lf 9371765723749927010320) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 1035941177416278150) (lf 9372026963314640552008) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 16040943787) (lf 765702106002046988) (lf 16040943787) (lf 16040943787)) (lf 3440993)))) (node (node (node (node (lf 155659) (lf 3187075) (lf 155659) (lf 155659)) (node (lf 1351112876781576204) (lf 7526974227183351070744) (lf 1351112876781576204) (lf 1351112876781576204)) (node (lf 113813212455051) (lf 9372026969911710318676) (lf 113813212455051) (lf 113813212455051)) (node (lf 140203773452463) (lf 9224137725765430362124) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 42334217674757) (lf 954852741669879836) (lf 42334217674757) (lf 42334217674757)) (node (lf 1089971177462849698) (lf 7600833269868454576168) (lf 1089971177462849698) (lf 1089971177462849698)) (node (lf 1522266157712302098) (lf 93469495533610) (lf 1522266157712302098) (lf 1522266157712302098)) (node (lf 1153058410315055288) (lf 9224317874148572020756) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 12282224793) (lf 963869287243235380) (lf 12282224793) (lf 12282224793)) (node (lf 12416622761) (lf 7822257251347178405932) (lf 12416622761) (lf 12416622761)) (node (lf 16711884953) (lf 17248600134) (lf 16711884953) (lf 16711884953)) (node (lf 3227907) (lf 9076563787469136674854) (lf 3227907) (lf 3227907))) (node (node (lf 1319071) (lf 1144050655733727352) (lf 1319071) (lf 1319071)) (node (lf 17114325167) (lf 9371846809433940754486) (lf 17114325167) (lf 17114325167)) (node (lf 778273) (lf 1125990075923906568) (lf 778273) (lf 778273)) (node (lf 3424567) (lf 111063962566726) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1122439) (lf 3473791) (lf 1122439) (lf 1122439)) (node (lf 3288719399) (lf 9371864807339775852568) (lf 3288719399) (lf 3288719399)) (node (lf 13758980237) (lf 630578723279699976) (lf 13758980237) (lf 13758980237)) (node (lf 16443662547) (lf 9224317869750525509644) (lf 16443662547) (lf 16443662547))) (node (node (lf 918828891648401546) (lf 963859941058854942) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 134702591025317) (lf 7527109343968265453608) (lf 134702591025317) (lf 134702591025317)) (node (lf 134704470319253) (lf 1157518573862993958) (lf 134704470319253) (lf 134704470319253)) (node (lf 140204578857147) (lf 1107976778805067814) (lf 140204578857147) (lf 140204578857147))) (node (node (lf 10330573028833030774804) (lf 918836589504331834) (lf 10330573028833030774804) (lf 10330573028833030774804)) (node (lf 16845873339) (lf 7896026214343152943150) (lf 16845873339) (lf 16845873339)) (node (lf 14698569931) (lf 14094180434) (lf 14698569931) (lf 14698569931)) (node (lf 3211535) (lf 135251071254566) (lf 3211535) (lf 3211535))) (node (node (lf 1324087980348211239) (lf 9371648630159615164432) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 1548449) (lf 9372080996614564446262) (lf 1548449) (lf 1548449)) (node (lf 1712289) (lf 7748524298456525225992) (lf 1712289) (lf 1712289)) (node (lf 3227975) (lf 137452510462026) (lf 3227975) (lf 3227975)))) (node (node (node (lf 79791760605869319544422404) (lf 981874338628845584) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 1071961176731410598) (lf 8043555121041219354652) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 8781650092566125297862) (lf 141303619846152) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1135043461982863540) (lf 134151425654804) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 5435957257) (lf 981877088682983464) (lf 5435957257) (lf 5435957257)) (node (lf 65425170161703) (lf 7896134297435675148328) (lf 65425170161703) (lf 65425170161703)) (node (lf 14564384967) (lf 1157562554328760358) (lf 14564384967) (lf 14564384967)) (node (lf 139105067245757) (lf 134152365310002) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 14698373277) (lf 963882481382768716) (lf 14698373277) (lf 14698373277)) (node (lf 4094074909) (lf 9150512897748741242926) (lf 4094074909) (lf 4094074909)) (node (lf 16980353243) (lf 738667313829609480) (lf 16980353243) (lf 16980353243)) (node (lf 3391773) (lf 1098989371161919530) (lf 3391773) (lf 3391773))) (node (node (lf 8486322024707295297670) (lf 7600833256674315042832) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1468220762757857351) (lf 9372026955618059157562) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 991345) (lf 6124985642184786214924) (lf 991345) (lf 991345)) (lf 3391829))) (node (node (node (lf 2885787659) (lf 954852741401444376) (lf 2885787659) (lf 2885787659)) (node (lf 11879686289) (lf 8043708243428550230044) (lf 11879686289) (lf 11879686289)) (node (lf 14027448525) (lf 134151224262668) (lf 14027448525) (lf 14027448525)) (node (lf 140204310192311) (lf 7748524305053594992660) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 46731190542357) (lf 900815593925050414) (lf 46731190542357) (lf 46731190542357)) (node (lf 16577388711) (lf 6641611587432091074604) (lf 16577388711) (lf 16577388711)) (node (lf 5973401625) (lf 1125993373518610465) (lf 5973401625) (lf 5973401625)) (node (lf 9445881521099734106334) (lf 14094205010) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 12684861589) (lf 1117009266760155220) (lf 12684861589) (lf 12684861589)) (node (lf 1564735) (lf 7600977391653600460852) (lf 1564735) (lf 1564735)) (node (lf 8523604047) (lf 7748299118475156291592) (lf 8523604047) (lf 8523604047)) (node (lf 3195179) (lf 108863597101106) (lf 3195179) (lf 3195179))) (node (node (lf 828759099802157192) (lf 7600959357463881646096) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 4899528713) (lf 9371900864724097204300) (lf 4899528713) (lf 4899528713)) (node (lf 1126030764498567338) (lf 11007000588) (lf 1126030764498567338) (lf 1126030764498567338)) (lf 3211631)))) (node (node (node (node (lf 1335435) (lf 3309947) (lf 1335435) (lf 1335435)) (node (lf 103915460059277) (lf 9297861658262689251352) (lf 103915460059277) (lf 103915460059277)) (node (lf 120410416439435) (lf 9150666042126304673878) (lf 120410416439435) (lf 120410416439435)) (node (lf 9372026984762366017710) (lf 9076599801972504543244) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 86321394720907) (lf 1116982328255512604) (lf 86321394720907) (lf 86321394720907)) (node (lf 1387141674337476658) (lf 7600842277067709333544) (lf 1387141674337476658) (lf 1387141674337476658)) (node (lf 1089990970954121427) (lf 111061681578058) (lf 1089990970954121427) (lf 1089990970954121427)) (node (lf 69827377979451) (lf 137448886583316) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 14429905049) (lf 1135006073083625524) (lf 14429905049) (lf 14429905049)) (node (lf 16711622825) (lf 9371864818334892130348) (lf 16711622825) (lf 16711622825)) (node (lf 67626341195851) (lf 141303620354118) (lf 67626341195851) (lf 67626341195851)) (node (lf 3326211) (lf 1098976176753754150) (lf 3326211) (lf 3326211))) (node (node (lf 1351843) (lf 6346364587667236257808) (lf 1351843) (lf 1351843)) (node (lf 516153) (lf 9150512902146787754038) (lf 516153) (lf 516153)) (node (lf 1827033) (lf 91268592222216) (lf 1827033) (lf 1827033)) (node (lf 3506491) (lf 130855172161606) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1630343) (lf 734172510832263184) (lf 1630343) (lf 1630343)) (node (lf 7449468967) (lf 6862900449926877265948) (lf 7449468967) (lf 7449468967)) (node (lf 1695823) (lf 90170759118856) (lf 1695823) (lf 1695823)) (node (lf 16577880243) (lf 137448349712396) (lf 16577880243) (lf 16577880243))) (node (node (lf 5301854225) (lf 1134996726899245086) (lf 5301854225) (lf 5301854225)) (node (lf 134702859460757) (lf 9150422822457658785832) (lf 134702859460757) (lf 134702859460757)) (node (lf 14832803989) (lf 909818394999078950) (lf 14832803989) (lf 14832803989)) (node (lf 138004481663163) (lf 909820594223661098) (lf 138004481663163) (lf 138004481663163))) (node (node (lf 12416393365) (lf 981886984287633466) (lf 12416393365) (lf 12416393365)) (node (lf 138001528610987) (lf 8043618181331607306286) (lf 138001528610987) (lf 138001528610987)) (node (lf 6241869909) (lf 1157560358258262098) (lf 6241869909) (lf 6241869909)) (node (lf 3440913) (lf 7748434245155675324458) (lf 3440913) (lf 3440913))) (node (node (lf 100617059377319) (lf 6862900443329807499280) (lf 100617059377319) (lf 100617059377319)) (node (lf 2105529) (lf 9371864826031473524794) (lf 2105529) (lf 2105529)) (node (lf 1892515) (lf 9076707886164538376200) (lf 1892515) (lf 1892515)) (node (lf 3195211) (lf 135254024044626) (lf 3195211) (lf 3195211)))) (node (node (node (lf 110512261111943) (lf 1144003925214478352) (lf 110512261111943) (lf 110512261111943)) (node (lf 3288719377) (lf 7895990175650529263644) (lf 3288719377) (lf 3288719377)) (node (lf 1071978771065200838) (lf 666609719321985036) (lf 1071978771065200838) (lf 1071978771065200838)) (node (lf 2023543) (lf 6567788569145960087572) (lf 2023543) (lf 2023543))) (node (node (lf 114910844559501) (lf 1144006675268616232) (lf 114910844559501) (lf 114910844559501)) (node (lf 12416639155) (lf 9371873823335123632168) (lf 12416639155) (lf 12416639155)) (node (lf 135804116164807) (lf 1157533967294447658) (lf 135804116164807) (lf 135804116164807)) (node (lf 1153060609204125884) (lf 945864784405479494) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 14698373259) (lf 1135019267223158860) (lf 14698373259) (lf 14698373259)) (node (lf 8389107741) (lf 8855401021365870575662) (lf 8389107741) (lf 8389107741)) (node (lf 14832803997) (lf 7748263089678137262088) (lf 14832803997) (lf 14832803997)) (node (lf 3359007) (lf 1098993769208496170) (lf 3359007) (lf 3359007))) (node (node (lf 97318121824421) (lf 6715398548333900709904) (lf 97318121824421) (lf 97318121824421)) (node (lf 118211393167559) (lf 8855365006862502707272) (lf 118211393167559) (lf 118211393167559)) (node (lf 991273) (lf 7453151215494289850380) (lf 991273) (lf 991273)) (lf 3490135))) (node (node (node (lf 5033517067) (lf 1116982327987077144) (lf 5033517067) (lf 5033517067)) (node (lf 16174686353) (lf 7379472335485979164702) (lf 16174686353) (lf 16174686353)) (node (lf 14027432137) (lf 765693303332282388) (lf 14027432137) (lf 14027432137)) (node (lf 9372063017957968232630) (lf 9076689878363098628116) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 83418980732527781374738436) (lf 963865988708352046) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 3825655833) (lf 7822203208151649861676) (lf 3825655833) (lf 3825655833)) (node (lf 8120901705) (lf 1157540564901183538) (lf 8120901705) (lf 8120901705)) (node (lf 2105473) (lf 15973253230) (lf 2105473) (lf 2105473))) (node (node (lf 8117414157133615890572) (lf 1080981569252753494) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 4228309023) (lf 9371864822732938641460) (lf 4228309023) (lf 4228309023)) (node (lf 14967070927) (lf 9076464691784659927048) (lf 14967070927) (lf 14967070927)) (node (lf 3326251) (lf 111062620389426) (lf 3326251) (lf 3326251))) (node (node (lf 1342097980676988938) (lf 9371864802941729341456) (lf 1342097980676988938) (lf 1342097980676988938)) (node (lf 114912455614601) (lf 8043735292514105196622) (lf 114912455614601) (lf 114912455614601)) (node (lf 62129856700463) (lf 1125990076192342028) (lf 62129856700463) (lf 62129856700463)) (lf 3309935)))) (node (node (node (node (lf 1409392645) (lf 3441021) (lf 1409392645) (lf 1409392645)) (node (lf 846773498580123812) (lf 6862900447727854010392) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 1053955576194228362) (lf 9298239996915272777818) (lf 1053955576194228362) (lf 1053955576194228362)) (node (lf 9372022478413690945710) (lf 9224263826554996965388) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 112710479093899) (lf 774708756708950046) (lf 112710479093899) (lf 112710479093899)) (node (lf 101716973740181) (lf 9371729708147047514152) (lf 101716973740181) (lf 101716973740181)) (node (lf 133055538446547) (lf 141301338374226) (lf 133055538446547) (lf 133055538446547)) (node (lf 1702429936633724986) (lf 765703207124287526) (lf 1702429936633724986) (lf 1702429936633724986))) (node (node (lf 14429905031) (lf 927841589735833654) (lf 14429905031) (lf 14429905031)) (node (lf 67624059232299) (lf 8855364991469339918380) (lf 67624059232299) (lf 67624059232299)) (node (lf 138003542139091) (lf 945866981079924810) (lf 138003542139091) (lf 138003542139091)) (node (lf 3482023) (lf 8781541983078813581350) (lf 3482023) (lf 3482023))) (node (node (lf 99517413531813) (lf 5829873768000938803216) (lf 99517413531813) (lf 99517413531813)) (node (lf 96718788214909369626001440) (lf 9150566945342316298294) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 1810649) (lf 7748398197666958622728) (lf 1810649) (lf 1810649)) (node (lf 3408193) (lf 9076870049835984470086) (lf 3408193) (lf 3408193)))) (node (node (node (lf 40133315338245) (lf 783715955024183312) (lf 40133315338245) (lf 40133315338245)) (node (lf 105015105904807) (lf 9297870667660967264284) (lf 105015105904807) (lf 105015105904807)) (node (lf 7449731143) (lf 891801246032773128) (lf 7449731143) (lf 7449731143)) (node (lf 9224480056519836713138) (lf 747687708029403156) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 9961593097067841011718) (lf 810740302842593320) (lf 9961593097067841011718) (lf 9961593097067841011718)) (node (lf 9002857885867424759956) (lf 7896107275837910876200) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 48934106587207) (lf 17248337958) (lf 48934106587207) (lf 48934106587207)) (node (lf 9372081034554964132026) (lf 134151828439082) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 119307280490633) (lf 927851485340483656) (lf 119307280490633) (lf 119307280490633)) (node (lf 16845856947) (lf 7600959373956556062766) (lf 16845856947) (lf 16845856947)) (node (lf 6241820749) (lf 17248993398) (lf 6241820749) (lf 6241820749)) (node (lf 3227925) (lf 9076599818465178959914) (lf 3227925) (lf 3227925))) (node (node (lf 127004935774343) (lf 7895918111459421437968) (lf 127004935774343) (lf 127004935774343)) (node (lf 9445588753034933305504) (lf 8043735281518988918842) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 133056612319394) (lf 130851011411976) (lf 133056612319394) (lf 133056612319394)) (node (lf 3375437) (lf 1108019662845558866) (lf 3375437) (lf 3375437)))) (node (node (node (lf 110512261243017) (lf 774708756306296856) (lf 110512261243017) (lf 110512261243017)) (node (lf 3288670225) (lf 7527109337371195686940) (lf 3288670225) (lf 3288670225)) (node (lf 5436465225) (lf 765688905285771276) (lf 5436465225) (lf 5436465225)) (node (lf 69826975031351) (lf 7748398204264028389396) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 936845490254913676) (lf 927836092177694764) (lf 936845490254913676) (lf 936845490254913676)) (node (lf 16577405111) (lf 8855419032465845207080) (lf 16577405111) (lf 16577405111)) (node (lf 14967038151) (lf 11408850977) (lf 14967038151) (lf 14967038151)) (node (lf 115457138711704186097745982) (lf 1107994370991112262) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 119859250954378) (lf 981897979403911246) (lf 119859250954378) (lf 119859250954378)) (node (lf 16980091067) (lf 9150666020136072118318) (lf 16980091067) (lf 16980091067)) (node (lf 1826911) (lf 9076428662987640897544) (lf 1826911) (lf 1826911)) (node (lf 3522847) (lf 135251339690026) (lf 3522847) (lf 3522847))) (node (node (lf 101716168335497) (lf 7895990169053459496976) (lf 101716168335497) (lf 101716168335497)) (node (lf 127007083520135) (lf 9150548940839411433544) (lf 127007083520135) (lf 127007083520135)) (node (lf 7583899689) (lf 1098959682334261260) (lf 7583899689) (lf 7583899689)) (lf 3539291))) (node (node (node (lf 1400971) (lf 756694358065217564) (lf 1400971) (lf 1400971)) (node (lf 32439150206995) (lf 7379481342685233922078) (lf 32439150206995) (lf 32439150206995)) (node (lf 14027399313) (lf 909815645347594260) (lf 14027399313) (lf 14027399313)) (node (lf 13872528070710259286072) (lf 8781559987581718446100) (lf 13872528070710259286072) (lf 13872528070710259286072))) (node (node (lf 117108525703317) (lf 1135002774548742190) (lf 117108525703317) (lf 117108525703317)) (node (lf 8120639541) (lf 7600869300864496861228) (lf 8120639541) (lf 8120639541)) (node (lf 14564384969) (lf 141303620190258) (lf 14564384969) (lf 14564384969)) (node (lf 1056881) (lf 134156391841902) (lf 1056881) (lf 1056881))) (node (node (lf 1826975) (lf 1080983768276009050) (lf 1826975) (lf 1826975)) (node (lf 12819325111) (lf 9371909858729212428340) (lf 12819325111) (lf 12819325111)) (node (lf 17114587351) (lf 801730902752641032) (lf 17114587351) (lf 17114587351)) (node (lf 3227955) (lf 8781596032871411892274) (lf 3227955) (lf 3227955))) (node (node (lf 96218878664843) (lf 9371873810140984098832) (lf 96218878664843) (lf 96218878664843)) (node (lf 972891882211819656) (lf 9150548944137946316878) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 1648386740299874350) (lf 6567806579146423091212) (lf 1648386740299874350) (lf 1648386740299874350)) (lf 3211639))))) (node (node (node (node (node (lf 155653) (lf 3424633) (lf 155653) (lf 155653)) (node (lf 8633913990596238000266) (lf 6420169582758764707864) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 1486237360156401674) (lf 9150666037728258162766) (lf 1486237360156401674) (lf 1486237360156401674)) (node (lf 140203773485263) (lf 8781415867995595816972) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 24740957921293) (lf 900809546141335580) (lf 24740957921293) (lf 24740957921293)) (node (lf 102816619602099) (lf 9371873817837565493278) (lf 102816619602099) (lf 102816619602099)) (node (lf 50033618214931) (lf 91270471270433) (lf 50033618214931) (lf 50033618214931)) (node (lf 1153058410315284696) (lf 8781596016378737475604) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 116560313385109) (lf 918833290969448500) (lf 116560313385109) (lf 116560313385109)) (node (lf 12416639145) (lf 7600878308063751618604) (lf 12416639145) (lf 12416639145)) (node (lf 14564368537) (lf 1157540566243360838) (lf 14564368537) (lf 14564368537)) (node (lf 3162371) (lf 1126035157779693686) (lf 3162371) (lf 3162371))) (node (node (lf 270365) (lf 1135039058432458864) (lf 270365) (lf 270365)) (node (lf 12819292319) (lf 9371783759039157452854) (lf 12819292319) (lf 12819292319)) (node (lf 9371950412022486253726) (lf 1071946880395362312) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 3424565) (lf 137450899849266) (lf 3424565) (lf 3424565)))) (node (node (node (lf 319495) (lf 3383707) (lf 319495) (lf 319495)) (node (lf 1433647) (lf 7822176175558769311768) (lf 1433647) (lf 1433647)) (node (lf 1495245659191222284) (lf 9372063014101892137072) (lf 1495245659191222284) (lf 1495245659191222284)) (node (lf 140753663295664) (lf 9224281840953506480140) (lf 140753663295664) (lf 140753663295664))) (node (node (lf 112711552966797) (lf 918823944785068062) (lf 112711552966797) (lf 112711552966797)) (node (lf 134702322573477) (lf 9150404808059149271080) (lf 134702322573477) (lf 134702322573477)) (node (lf 14832804051) (lf 16375906465) (lf 14832804051) (lf 14832804051)) (node (lf 139105067163867) (lf 11141414950) (lf 139105067163867) (lf 139105067163867))) (node (node (lf 117659959279750) (lf 1116992774085738550) (lf 117659959279750) (lf 117659959279750)) (node (lf 12685107379) (lf 8043591159733843034158) (lf 12685107379) (lf 12685107379)) (node (lf 14967070923) (lf 1157560357721391178) (lf 14967070923) (lf 14967070923)) (node (lf 3211529) (lf 8781596026274342125606) (lf 3211529) (lf 3211529))) (node (node (lf 1368103) (lf 7822122127965194256400) (lf 1368103) (lf 1368103)) (node (lf 2105535) (lf 9372026953419035902006) (lf 2105535) (lf 2105535)) (node (lf 2105561) (lf 7748434226463977652232) (lf 2105561) (lf 2105561)) (node (lf 3547567) (lf 130855440597066) (lf 3547567) (lf 3547567)))) (node (node (node (lf 79790579942186610048679940) (lf 918823943845543952) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 8781505959783715651750) (lf 7600833263271384809500) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 131405532717255) (lf 1071945231127920648) (lf 131405532717255) (lf 131405532717255)) (node (lf 136905641074869) (lf 945846091634065428) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 3288473613) (lf 927833893154439208) (lf 3288473613) (lf 3288473613)) (node (lf 65424767508519) (lf 7822338313941447966760) (lf 65424767508519) (lf 65424767508519)) (node (lf 119311441748167) (lf 141303620091942) (lf 119311441748167) (lf 119311441748167)) (node (lf 14020102025499227422780) (lf 945853789289201714) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 14698143901) (lf 1144024267454660680) (lf 14698143901) (lf 14698143901)) (node (lf 4094124077) (lf 7896134300734210031662) (lf 4094124077) (lf 4094124077)) (node (lf 8389369885) (lf 141303754948726) (lf 8389369885) (lf 8389369885)) (node (lf 3473689) (lf 9076689890457726533674) (lf 3473689) (lf 3473689))) (node (node (lf 8486322024707362447522) (lf 8043537100045640073232) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 1736908) (lf 9150566947541339553850) (lf 1736908) (lf 1736908)) (node (lf 16577781927) (lf 1108019657879502856) (lf 16577781927) (lf 16577781927)) (node (lf 3277139) (lf 137455463252086) (lf 3277139) (lf 3277139)))) (node (node (node (lf 900812294652559497) (lf 900809545872900120) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 11879702673) (lf 7896125283639350624284) (lf 11879702673) (lf 11879702673)) (node (lf 7583965257) (lf 1157540562351046668) (lf 7583965257) (lf 7583965257)) (node (lf 136905775308983) (lf 97866467393556) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 5570453523) (lf 810743601377476654) (lf 5570453523) (lf 5570453523)) (node (lf 16577388723) (lf 9372026945722454507560) (lf 16577388723) (lf 16577388723)) (node (lf 5973401685) (lf 134151827439649) (lf 5973401685) (lf 5973401685)) (node (lf 140204578824415) (lf 134153975922762) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 10478164998020239958028) (lf 963886879429279828) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 16980091053) (lf 7527109350565335220276) (lf 16980091053) (lf 16980091053)) (node (lf 6376054863) (lf 6567707497755597504520) (lf 6376054863) (lf 6376054863)) (node (lf 3326247) (lf 1126034058670719018) (lf 3326247) (lf 3326247))) (node (node (lf 792726454291169416) (lf 7527109330774125920272) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 1035945575462789254) (lf 9298276015816687157320) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 16846250187) (lf 801730903021076492) (lf 16846250187) (lf 16846250187)) (lf 3490145)))) (node (node (node (node (lf 1161938600137375748) (lf 3219847) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 97318390292645) (lf 7600761203478323494936) (lf 97318390292645) (lf 97318390292645)) (node (lf 129207314784459) (lf 9150566962934502342742) (lf 129207314784459) (lf 129207314784459)) (node (lf 131407143362735) (lf 7748434228663000907788) (lf 131407143362735) (lf 131407143362735))) (node (node (lf 42334217805837) (lf 963859940924637212) (lf 42334217805837) (lf 42334217805837)) (node (lf 1089973376486105250) (lf 8043555127638289121320) (lf 1089973376486105250) (lf 1089973376486105250)) (node (lf 1522266157846519826) (lf 97867542044722) (lf 1522266157846519826) (lf 1522266157846519826)) (node (lf 1153058410180837560) (lf 130851816718356) (lf 1153058410180837560) (lf 1153058410180837560))) (node (node (lf 14429708441) (lf 981883685752750132) (lf 14429708441) (lf 14429708441)) (node (lf 12416622745) (lf 7896044227642150830124) (lf 12416622745) (lf 12416622745)) (node (lf 9150562459341049888920) (lf 1071965573770756166) (lf 9150562459341049888920) (lf 9150562459341049888920)) (node (lf 3260675) (lf 7305712385186817523750) (lf 3260675) (lf 3260675))) (node (node (lf 1319069) (lf 1144052854756982908) (lf 1319069) (lf 1319069)) (node (lf 17114325151) (lf 9371864823832450269238) (lf 17114325151) (lf 17114325151)) (node (lf 761889) (lf 6272640657369000624136) (lf 761889) (lf 761889)) (node (lf 3506487) (lf 9076707920249398837318) (lf 3506487) (lf 3506487)))) (node (node (node (lf 11208302727) (lf 3506559) (lf 11208302727) (lf 11208302727)) (node (lf 3154468903) (lf 9372026936926361485336) (lf 3154468903) (lf 3154468903)) (node (lf 14027432077) (lf 1157502079175065608) (lf 14027432077) (lf 14027432077)) (node (lf 16443662515) (lf 130851279847436) (lf 16443662515) (lf 16443662515))) (node (node (lf 918828892453707914) (lf 981874339568369694) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 134702591025301) (lf 7600896320263237877800) (lf 134702591025301) (lf 134702591025301)) (node (lf 16443449557) (lf 1157522971909570598) (lf 16443449557) (lf 16443449557)) (node (lf 140204578791611) (lf 1125991177314582566) (lf 140204578791611) (lf 140204578791611))) (node (node (lf 10330573028833030774792) (lf 927843788759089210) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 105015911276715) (lf 9150404811357684154414) (lf 105015911276715) (lf 105015911276715)) (node (lf 16846119123) (lf 17248698450) (lf 16846119123) (lf 16846119123)) (node (lf 3244303) (lf 137450094542886) (lf 3244303) (lf 3244303))) (node (node (lf 1324083581899038726) (lf 6198817656675055681552) (lf 1324083581899038726) (lf 1324083581899038726)) (node (lf 2105533) (lf 8855337977568157040698) (lf 2105533) (lf 2105533)) (node (lf 9445732885817342951584) (lf 108860778528776) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 3260743) (lf 9076870052035007725642) (lf 3260743) (lf 3260743)))) (node (node (node (lf 84122371432583) (lf 1080953530431176720) (lf 84122371432583) (lf 84122371432583)) (node (lf 1071961176664260774) (lf 9371720694350722990108) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 999913480378728646) (lf 1107974028146950152) (lf 999913480378728646) (lf 999913480378728646)) (node (lf 1117027414004367540) (lf 1107975678219698196) (lf 1117027414004367540) (lf 1117027414004367540))) (node (node (lf 44533509398537) (lf 1080956280485314600) (lf 44533509398537) (lf 44533509398537)) (node (lf 93696104730989123407855654) (lf 8043708250025619996712) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 16577667287) (lf 801734195516096545) (lf 16577667287) (lf 16577667287)) (node (lf 1153060609606975676) (lf 1107983375874834482) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 12550660235) (lf 981896879892283468) (lf 12550660235) (lf 12550660235)) (node (lf 8389107765) (lf 9298086850338686091310) (lf 8389107765) (lf 8389107765)) (node (lf 14832853149) (lf 6124949611188743929864) (lf 14832853149) (lf 14832853149)) (node (lf 3440925) (lf 9076707904856236048426) (lf 3440925) (lf 3440925))) (node (node (lf 1384489) (lf 7895981161854204739600) (lf 1384489) (lf 1384489)) (node (lf 1468216364308684806) (lf 9298276008120105762874) (lf 1468216364308684806) (lf 1468216364308684806)) (node (lf 925769) (lf 6272559594774731063308) (lf 925769) (lf 925769)) (lf 3424597))) (node (node (node (lf 5033271307) (lf 963859940656201752) (lf 5033271307) (lf 5033271307)) (node (lf 16174686381) (lf 9371873816738053865500) (lf 16174686381) (lf 16174686381)) (node (lf 14027448521) (lf 141303619878924) (lf 14027448521) (lf 14027448521)) (node (lf 135805189939383) (lf 108861583835156) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 46732801155093) (lf 918829992434565166) (lf 46732801155093) (lf 46732801155093)) (node (lf 9076653869361651925158) (lf 6862972516317008347180) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 5973385289) (lf 891810593559330866) (lf 5973385289) (lf 5973385289)) (node (lf 9445881521099733975230) (lf 1071972171041849426) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 14832345237) (lf 1135023665269669972) (lf 14832345237) (lf 14832345237)) (node (lf 4228341815) (lf 7822338320538517733428) (lf 4228341815) (lf 4228341815)) (node (lf 6375989279) (lf 81372987424776) (lf 6375989279) (lf 6375989279)) (node (lf 3244331) (lf 8781541989675883348018) (lf 3244331) (lf 3244331))) (node (node (lf 1400875) (lf 7600977371862391160848) (lf 1400875) (lf 1400875)) (node (lf 14027399367) (lf 9372026965513663807564) (lf 14027399367) (lf 14027399367)) (node (lf 1957999) (lf 1071946880663797772) (lf 1957999) (lf 1957999)) (lf 3244399)))) (node (node (node (node (lf 10872766598) (lf 3375485) (lf 10872766598) (lf 10872766598)) (node (lf 97318390243469) (lf 9371648634557661675544) (lf 97318390243469) (lf 97318390243469)) (node (lf 129206509461643) (lf 9372026971011221946454) (lf 129206509461643) (lf 129206509461643)) (node (lf 8855513644349823500462) (lf 9224173754562449391628) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 95117487743115) (lf 1134996726765027356) (lf 95117487743115) (lf 95117487743115)) (node (lf 11363464596172608782356) (lf 8043564134837543878696) (lf 11363464596172608782356) (lf 11363464596172608782356)) (node (lf 119861130461395) (lf 115459727441953) (lf 119861130461395) (lf 119861130461395)) (node (lf 68727731871803) (lf 1099009160895119380) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 12282224775) (lf 1144013272338382900) (lf 12282224775) (lf 12282224775)) (node (lf 16711622809) (lf 7822347323339725979692) (lf 16711622809) (lf 16711622809)) (node (lf 67626072694859) (lf 1157560357452955718) (lf 67626072694859) (lf 67626072694859)) (node (lf 3350935) (lf 9076599816266155704358) (lf 3350935) (lf 3350935))) (node (node (lf 1368227) (lf 6420151563962208682000) (lf 1368227) (lf 1368227)) (node (lf 499745) (lf 9371873831031705026614) (lf 499745) (lf 499745)) (node (lf 1827025) (lf 6567806576947399835656) (lf 1827025) (lf 1827025)) (node (lf 3522875) (lf 16376184902) (lf 3522875) (lf 3522875)))) (node (node (node (lf 13356032135) (lf 734173610343907344) (lf 13356032135) (lf 13356032135)) (node (lf 97318524510375) (lf 7379409283991684235292) (lf 97318524510375) (lf 97318524510375)) (node (lf 61028197556295) (lf 747686057956655112) (lf 61028197556295) (lf 61028197556295)) (node (lf 16846315731) (lf 9076870017950147264524) (lf 16846315731) (lf 16846315731))) (node (node (lf 5301985297) (lf 1144003926154002462) (lf 5301985297) (lf 5301985297)) (node (lf 134702322458773) (lf 9297996775047603634216) (lf 134702322458773) (lf 134702322458773)) (node (lf 16443416725) (lf 1157536166049300518) (lf 16443416725) (lf 16443416725)) (node (lf 9372081034555501134042) (lf 945849391242690602) (lf 9372081034555501134042) (lf 9372081034555501134042))) (node (node (lf 12416393353) (lf 1080966176089964602) (lf 12416393353) (lf 12416393353)) (node (lf 16845889723) (lf 8855274920576303972398) (lf 16845889723) (lf 16845889723)) (node (lf 6241869901) (lf 1157562557281550418) (lf 6241869901) (lf 6241869901)) (node (lf 3457297) (lf 97867943788586) (lf 3457297) (lf 3457297))) (node (node (lf 96218610196615) (lf 7379409277394614468624) (lf 96218610196615) (lf 96218610196615)) (node (lf 1450145) (lf 7822347331036307374138) (lf 1450145) (lf 1450145)) (node (lf 1990891) (lf 115457848393736) (lf 1990891) (lf 1990891)) (node (lf 3244363) (lf 137453047332946) (lf 3244363) (lf 3244363)))) (node (node (node (lf 92919001391241) (lf 734172511369134104) (lf 92919001391241) (lf 92919001391241)) (node (lf 3288703017) (lf 9371729701549977747484) (lf 3288703017) (lf 3288703017)) (node (lf 1071978770998051014) (lf 90170759151628) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 69827109511255) (lf 91269397528596) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 114910844559497) (lf 783720904101576748) (lf 114910844559497) (lf 114910844559497)) (node (lf 135802102669491) (lf 8855401018067335692328) (lf 135802102669491) (lf 135802102669491)) (node (lf 14430134471) (lf 909820594022334506) (lf 14430134471) (lf 14430134471)) (node (lf 2089087) (lf 13288898630) (lf 2089087) (lf 2089087))) (node (node (lf 102265185861770) (lf 1144026466477916236) (lf 102265185861770) (lf 102265185861770)) (node (lf 12685107381) (lf 9150548926545760272430) (lf 12685107381) (lf 12685107381)) (node (lf 16980353229) (lf 76974940848136) (lf 16980353229) (lf 16980353229)) (node (lf 3408159) (lf 9076743933653255077930) (lf 3408159) (lf 3408159))) (node (node (lf 101716168335525) (lf 7379481334988652527632) (lf 101716168335525) (lf 101716168335525)) (node (lf 127007486189767) (lf 9150512912042392404040) (lf 127007486189767) (lf 127007486189767)) (node (lf 598057) (lf 7748299120674179547148) (lf 598057) (lf 598057)) (lf 3359067))) (node (node (node (lf 1155211) (lf 1134996726496591896) (lf 1155211) (lf 1155211)) (node (lf 8855234388183685070992) (lf 7600833264370896437278) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 16174948557) (lf 765700457271476244) (lf 16174948557) (lf 16174948557)) (node (lf 9150697582724241866934) (lf 9224263830953043476500) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 83418980840616371656237074) (lf 981880387217866798) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 8120639543) (lf 7895990184446622285868) (lf 8120639543) (lf 8120639543)) (node (lf 5973286937) (lf 11946696754) (lf 5973286937) (lf 5973286937)) (node (lf 1056895) (lf 1999012) (lf 1056895) (lf 1056895))) (node (node (lf 1302559) (lf 1117010366271782998) (lf 1302559) (lf 1302559)) (node (lf 4228243487) (lf 8043708256622689763380) (lf 4228243487) (lf 4228243487)) (node (lf 17114587355) (lf 9224038644374604775432) (lf 17114587355) (lf 17114587355)) (node (lf 3506477) (lf 8781560004074392862770) (lf 3506477) (lf 3506477))) (node (node (lf 1342104577746755594) (lf 7896134284241535614992) (lf 1342104577746755594) (lf 1342104577746755594)) (node (lf 119310502125705) (lf 9371900865823608832078) (lf 119310502125705) (lf 119310502125705)) (node (lf 69826438094895) (lf 6567788564747913576460) (lf 69826438094895) (lf 69826438094895)) (lf 3342703)))) (node (node (node (node (lf 1105927) (lf 3473789) (lf 1105927) (lf 1105927)) (node (lf 792728653582860428) (lf 7600770210677578252312) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1053962173263995018) (lf 9372026973210245202010) (lf 1053962173263995018) (lf 1053962173263995018)) (node (lf 13577380161132323012656) (lf 7748542315054057996300) (lf 13577380161132323012656) (lf 13577380161132323012656))) (node (node (lf 112711552835723) (lf 783715955963707422) (lf 112711552835723) (lf 112711552835723)) (node (lf 134702591025331) (lf 7379508369780556333096) (lf 134702591025331) (lf 134702591025331)) (node (lf 1744981) (lf 1343521) (lf 1744981) (lf 1744981)) (node (lf 140204713140467) (lf 801732004143317030) (lf 140204713140467) (lf 140204713140467))) (node (node (lf 100066162573446) (lf 954863187500105782) (lf 100066162573446) (lf 100066162573446)) (node (lf 67623924949035) (lf 8043735273822407524396) (lf 67623924949035) (lf 67623924949035)) (node (lf 14832853203) (lf 17248632906) (lf 14832853203) (lf 14832853203)) (node (lf 3514795) (lf 1098987171870195750) (lf 3514795) (lf 3514795))) (node (node (lf 810742502202319010) (lf 6420169578360718196752) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 1564861) (lf 9298140897932261146678) (lf 1564861) (lf 1564861)) (node (lf 1810641) (lf 93467615510536) (lf 1810641) (lf 1810641)) (node (lf 3440961) (lf 9224480031222948347974) (lf 3440961) (lf 3440961)))) (node (node (node (lf 22541666230281) (lf 810737552788455440) (lf 22541666230281) (lf 22541666230281)) (node (lf 131403384971431) (lf 9371657643955939688476) (lf 131403384971431) (lf 131403384971431)) (node (lf 114912858300615) (lf 1157533965012746248) (lf 114912858300615) (lf 114912858300615)) (node (lf 139104933028083) (lf 765702106538917908) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 9961593105863934033926) (lf 819747502097350696) (lf 9961593105863934033926) (lf 9961593105863934033926)) (node (lf 9002839869819446395028) (lf 8043681228427855724584) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 65426915254343) (lf 1071947978161569825) (lf 65426915254343) (lf 65426915254343)) (node (lf 9298289549712696230074) (lf 1107978977828323370) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 119309428007061) (lf 963880282359513160) (lf 119309428007061) (lf 119309428007061)) (node (lf 16845856939) (lf 8855337970971087274030) (lf 16845856939) (lf 16845856939)) (node (lf 8389369941) (lf 17249026170) (lf 8389369941) (lf 8389369941)) (node (lf 3293461) (lf 7453376411968333201450) (lf 3293461) (lf 3293461))) (node (node (lf 100617059360903) (lf 8043492064049366286352) (lf 100617059360903) (lf 100617059360903)) (node (lf 14295867593) (lf 8043744288718243676218) (lf 14295867593) (lf 14295867593)) (node (lf 16577847527) (lf 16375676936) (lf 16577847527) (lf 16577847527)) (node (lf 3391821) (lf 16376512622) (lf 3391821) (lf 3391821)))) (node (node (node (lf 756688309946753158) (lf 783715955561054232) (lf 756688309946753158) (lf 756688309946753158)) (node (lf 7583703081) (lf 7600896313666168111132) (lf 7583703081) (lf 7583703081)) (node (lf 7583965263) (lf 765700456734605324) (lf 7583965263) (lf 7583965263)) (node (lf 1684412239320891446) (lf 93468420816916) (lf 1684412239320891446) (lf 1684412239320891446))) (node (node (lf 936845490254913672) (lf 963864889196724268) (lf 936845490254913672) (lf 936845490254913672)) (node (lf 12819292339) (lf 9150566937645734903848) (lf 12819292339) (lf 12819292339)) (node (lf 16577716439) (lf 17248370730) (lf 16577716439) (lf 16577716439)) (node (lf 115457138711701987074490430) (lf 1126008769500627014) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 119859250970762) (lf 1080977171206242382) (lf 119859250970762) (lf 119859250970762)) (node (lf 12685058221) (lf 9298239972726016966702) (lf 12685058221) (lf 12685058221)) (node (lf 6376087639) (lf 9224002615577585745928) (lf 6376087639) (lf 6376087639)) (node (lf 3211559) (lf 137450362978346) (lf 3211559) (lf 3211559))) (node (node (lf 97318121808009) (lf 7527082309176361648144) (lf 97318121808009) (lf 97318121808009)) (node (lf 127007486173319) (lf 8855419050058031251528) (lf 127007486173319) (lf 127007486173319)) (node (lf 8120770601) (lf 9076464693983683182604) (lf 8120770601) (lf 8120770601)) (lf 3318163))) (node (node (node (lf 1663115) (lf 774708756574732316) (lf 1663115) (lf 1663115)) (node (lf 1378133375436881971) (lf 7895990176750040891422) (lf 1378133375436881971) (lf 1378133375436881971)) (node (lf 16174948497) (lf 945844442366623764) (lf 16174948497) (lf 16174948497)) (node (lf 136905775554777) (lf 1098989369685524500) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 117110136316053) (lf 1144009973803499566) (lf 117110136316053) (lf 117110136316053)) (node (lf 3825541145) (lf 7822230229749414133804) (lf 3825541145) (lf 3825541145)) (node (lf 16711885015) (lf 1157562555134066738) (lf 16711885015) (lf 16711885015)) (node (lf 2105599) (lf 1108016361223667822) (lf 2105599) (lf 2105599))) (node (node (lf 14966841503) (lf 1117012565295038554) (lf 14966841503) (lf 14966841503)) (node (lf 12819325103) (lf 9371927873127721943092) (lf 12819325103) (lf 12819325103)) (node (lf 14967038111) (lf 891802895300214792) (lf 14967038111) (lf 14967038111)) (node (lf 3277107) (lf 1098993769745367090) (lf 3277107) (lf 3277107))) (node (node (lf 129205167038635) (lf 9371927853336512643088) (lf 129205167038635) (lf 129205167038635)) (node (lf 1663051) (lf 9298122896727891165262) (lf 1663051) (lf 1663051)) (node (lf 140203907735787) (lf 7305676342096147333132) (lf 140203907735787) (lf 140203907735787)) (lf 3252619))))) (node (node (node (node (node (lf 90119) (lf 3449251) (lf 90119) (lf 90119)) (node (lf 8633913991695749628042) (lf 6862891440528599253016) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1486237360290619402) (lf 9372026966613175435342) (lf 1486237360290619402) (lf 1486237360290619402)) (node (lf 131407411798191) (lf 1098971776962347020) (lf 131407411798191) (lf 131407411798191))) (node (node (lf 42333143965709) (lf 918823944650850332) (lf 42333143965709) (lf 42333143965709)) (node (lf 837769598330101922) (lf 9372026940224896368670) (lf 837769598330101922) (lf 837769598330101922)) (node (lf 1522266157846528083) (lf 91270472278054) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 1153058410315284664) (lf 1098993767732101140) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 116560313417877) (lf 927840490224205876) (lf 116560313417877) (lf 116560313417877)) (node (lf 12416639129) (lf 9371765739143089799212) (lf 12416639129) (lf 12416639129)) (node (lf 16711885001) (lf 13288128545) (lf 16711885001) (lf 16711885001)) (node (lf 3195139) (lf 6567806593440074252326) (lf 3195139) (lf 3195139))) (node (node (lf 270361) (lf 1144046257687216240) (lf 270361) (lf 270361)) (node (lf 17114325175) (lf 8855337975369133785142) (lf 17114325175) (lf 17114325175)) (node (lf 778333) (lf 134151425556488) (lf 778333) (lf 778333)) (node (lf 3506485) (lf 9076870038840868192306) (lf 3506485) (lf 3506485)))) (node (node (node (lf 581639) (lf 3408255) (lf 581639) (lf 581639)) (node (lf 26941189349415) (lf 7600842268271616311320) (lf 26941189349415) (lf 26941189349415)) (node (lf 14027432139) (lf 9372081028500401651824) (lf 14027432139) (lf 14027432139)) (node (lf 16577896691) (lf 115458116829196) (lf 16577896691) (lf 16577896691))) (node (node (lf 774704907479523466) (lf 927831144039825438) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 134702322573461) (lf 9371765736944066543656) (lf 134702322573461) (lf 134702322573461)) (node (lf 16443416787) (lf 765703198936973345) (lf 16443416787) (lf 16443416787)) (node (lf 139105067032763) (lf 1071947981786038310) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 1253401) (lf 1144014371850010678) (lf 1253401) (lf 1253401)) (node (lf 138001394393267) (lf 9371756733043346669614) (lf 138001394393267) (lf 138001394393267)) (node (lf 16846151899) (lf 1157562556744679498) (lf 16846151899) (lf 16846151899)) (node (lf 3244301) (lf 130853024677926) (lf 3244301) (lf 3244301))) (node (node (lf 30239724216359) (lf 7895909104260166680592) (lf 30239724216359) (lf 30239724216359)) (node (lf 1548473) (lf 9298276005921082507318) (lf 1548473) (lf 1548473)) (node (lf 1777825) (lf 97865662087176) (lf 1777825) (lf 1777825)) (node (lf 3162439) (lf 16376217674) (lf 3162439) (lf 3162439)))) (node (node (node (lf 79791760533807327459983364) (lf 927831143100301328) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 1071953480082866342) (lf 7822194192156302082076) (lf 1071953480082866342) (lf 1071953480082866342)) (node (lf 131406606491851) (lf 1157555955245629448) (lf 131406606491851) (lf 131406606491851)) (node (lf 139104664330421) (lf 11007066132) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 5435957261) (lf 954855490918711336) (lf 5435957261) (lf 5435957261)) (node (lf 34638307680295) (lf 8043699242826365239336) (lf 34638307680295) (lf 34638307680295)) (node (lf 14564384979) (lf 1107976778603741222) (lf 14564384979) (lf 14564384979)) (node (lf 1711438235534327868) (lf 11946721330) (lf 1711438235534327868) (lf 1711438235534327868))) (node (node (lf 12550643851) (lf 927853684363739212) (lf 12550643851) (lf 12550643851)) (node (lf 4094124061) (lf 8043708253324154880046) (lf 4094124061) (lf 4094124061)) (node (lf 14832853205) (lf 141304023384186) (lf 14832853205) (lf 14832853205)) (node (lf 3490073) (lf 111062083518506) (lf 3490073) (lf 3490073))) (node (node (lf 8486285992611741450374) (lf 6420241635954756255760) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1630279) (lf 9150666026733141884986) (lf 1630279) (lf 1630279)) (node (lf 15503777959) (lf 9224479997138087886856) (lf 15503777959) (lf 15503777959)) (node (lf 3293523) (lf 9224480053213180903534) (lf 3293523) (lf 3293523)))) (node (node (node (lf 1138699) (lf 918823944382414872) (lf 1138699) (lf 1138699)) (node (lf 16174686383) (lf 8043699236229295472668) (lf 16174686383) (lf 16174686383)) (node (lf 5436416017) (lf 10805673996) (lf 5436416017) (lf 5436416017)) (node (lf 140204310421687) (lf 8781451901190661357588) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 1220629) (lf 819750800632234030) (lf 1220629) (lf 1220629)) (node (lf 12819292327) (lf 9298275998224501112872) (lf 12819292327) (lf 12819292327)) (node (lf 5973401673) (lf 1107978977626996778) (lf 5973401673) (lf 5973401673)) (node (lf 140204578824383) (lf 1107996570014367818) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 85837127663781805736230924) (lf 981901277938794580) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 16980091037) (lf 7600896326860307644468) (lf 16980091037) (lf 16980091037)) (node (lf 8523604055) (lf 7305577260705321746440) (lf 8523604055) (lf 8523604055)) (node (lf 3408169) (lf 7453376416366379712562) (lf 3408169) (lf 3408169))) (node (node (lf 828755251310133384) (lf 7600896307069098344464) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 1035945575865442438) (lf 9372062992111659581512) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 16846250155) (lf 909817294078165004) (lf 16846250155) (lf 16846250155)) (lf 3514795)))) (node (node (node (node (lf 1138823) (lf 3244411) (lf 1138823) (lf 1138823)) (node (lf 103915460059301) (lf 7895909108658213191704) (lf 103915460059301) (lf 103915460059301)) (node (lf 120410282221707) (lf 9298140915524447191126) (lf 120410282221707) (lf 120410282221707)) (node (lf 140203773255855) (lf 97865930522636) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 80999653353768227677749252) (lf 981874339434151964) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1089973376620322978) (lf 9371720700947792756776) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 120410953392339) (lf 108862658322502) (lf 120410953392339) (lf 120410953392339)) (node (lf 2056315) (lf 16375775252) (lf 2056315) (lf 2056315))) (node (node (lf 12282175623) (lf 1080962877555081268) (lf 12282175623) (lf 12282175623)) (node (lf 16711622837) (lf 8043618180232095678508) (lf 16711622837) (lf 16711622837)) (node (lf 1794139) (lf 1157555959406379078) (lf 1794139) (lf 1794139)) (node (lf 3293443) (lf 97867675353126) (lf 3293443) (lf 3293443))) (node (node (lf 1319065) (lf 5756068777307456864272) (lf 1319065) (lf 1319065)) (node (lf 9371806279240076607646) (lf 7896134305132256542774) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 106390194915959185433296928) (lf 6567788562548890320904) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3359035) (lf 115462009143366) (lf 3359035) (lf 3359035)))) (node (node (node (lf 13355786375) (lf 3539327) (lf 13355786375) (lf 13355786375)) (node (lf 61026049810471) (lf 6198817663272125448220) (lf 61026049810471) (lf 61026049810471)) (node (lf 14832738445) (lf 725160912994074632) (lf 14832738445) (lf 14832738445)) (node (lf 16846348531) (lf 16375709708) (lf 16846348531) (lf 16846348531))) (node (node (lf 918828892453732493) (lf 1080953531370700830) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 103915996881045) (lf 8043618178033072422952) (lf 103915996881045) (lf 103915996881045)) (node (lf 14564368533) (lf 891803996489564198) (lf 14564368533) (lf 14564368533)) (node (lf 140204578660539) (lf 801734203166572586) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 84628054252200188107194376) (lf 954865386523361338) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 12819325107) (lf 9371765740242601426990) (lf 12819325107) (lf 12819325107)) (node (lf 16846119115) (lf 1071972170840522834) (lf 16846119115) (lf 16846119115)) (node (lf 3293455) (lf 9076870032243798425638) (lf 3293455) (lf 3293455))) (node (node (lf 1324087979945549830) (lf 6346391609265000529936) (lf 1324087979945549830) (lf 1324087979945549830)) (node (lf 1515697) (lf 9150485882748046737466) (lf 1515697) (lf 1515697)) (node (lf 1925351) (lf 9224263824355973709832) (lf 1925351) (lf 1925351)) (node (lf 3293511) (lf 130855977467986) (lf 3293511) (lf 3293511)))) (node (node (node (lf 92918464454791) (lf 1116982327450206224) (lf 92918464454791) (lf 92918464454791)) (node (lf 1450033) (lf 7527055294175667142684) (lf 1450033) (lf 1450033)) (node (lf 1071971074416656582) (lf 1157560353292206088) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 1135041812513849524) (lf 1125990076729212948) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 82209907429036952849055752) (lf 1116985077504344104) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 11437512784544570728498) (lf 8855364989270316662824) (lf 11437512784544570728498) (lf 11437512784544570728498)) (node (lf 122609976631495) (lf 891806189405683745) (lf 122609976631495) (lf 122609976631495)) (node (lf 9445872513900345000124) (lf 1125997774384349234) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 14698143883) (lf 1080976071694614604) (lf 14698143883) (lf 14698143883)) (node (lf 4094009373) (lf 9371873826633658515502) (lf 4094009373) (lf 4094009373)) (node (lf 14832804045) (lf 6272523563778688778248) (lf 14832804045) (lf 14832804045)) (node (lf 3490077) (lf 115460130095146) (lf 3490077) (lf 3490077))) (node (node (lf 2751782921) (lf 8043555114444149587984) (lf 2751782921) (lf 2751782921)) (node (lf 1468220762355195910) (lf 9372062984415078187066) (lf 1468220762355195910) (lf 1468220762355195910)) (node (lf 925737) (lf 6567707499954620760076) (lf 925737) (lf 925737)) (lf 3359063))) (node (node (node (lf 352267) (lf 981874339165716504) (lf 352267) (lf 352267)) (node (lf 11879653521) (lf 8043735265026314502172) (lf 11879653521) (lf 11879653521)) (node (lf 16174948559) (lf 1107974028415385612) (lf 16174948559) (lf 16174948559)) (node (lf 9372063017957968363734) (lf 8781541973183208931348) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 46732801187861) (lf 927837191689322542) (lf 46732801187861) (lf 46732801187861)) (node (lf 1515577) (lf 7527055302971760164908) (lf 1515577) (lf 1515577)) (node (lf 8120901717) (lf 1157533967831318578) (lf 8120901717) (lf 8120901717)) (node (lf 9445881521099197104318) (lf 1108000968060878930) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 12684861581) (lf 1144030864524427348) (lf 12684861581) (lf 12684861581)) (node (lf 4228341791) (lf 7896125296833490157620) (lf 4228341791) (lf 4228341791)) (node (lf 8523603999) (lf 8781316786604770230280) (lf 8523603999) (lf 8523603999)) (node (lf 3260715) (lf 1098987172675502130) (lf 3260715) (lf 3260715))) (node (node (lf 32438747504683) (lf 7896125277042280857616) (lf 32438747504683) (lf 32438747504683)) (node (lf 14564270279) (lf 9372062994310682837068) (lf 14564270279) (lf 14564270279)) (node (lf 69826572574799) (lf 134151425589260) (lf 69826572574799) (lf 69826572574799)) (lf 3260783)))) (node (node (node (node (lf 872488965) (lf 3391869) (lf 872488965) (lf 872488965)) (node (lf 103915460010125) (lf 6346391613663047041048) (lf 103915460010125) (lf 103915460010125)) (node (lf 1053962173398221003) (lf 9372062999808240975958) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 9372026984762365821102) (lf 7453376395475658784780) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 112709673787531) (lf 1144003926019784732) (lf 112709673787531) (lf 112709673787531)) (node (lf 1387141674337476628) (lf 8855220874082240544808) (lf 1387141674337476628) (lf 1387141674337476628)) (node (lf 133055269994707) (lf 115459728089170) (lf 133055269994707) (lf 133055269994707)) (node (lf 69827243499579) (lf 1108019658684809236) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 14429708423) (lf 900819991971561526) (lf 14429708423) (lf 14429708423)) (node (lf 9150418326558640242840) (lf 7896134299634698403884) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 12765696389844770185298) (lf 1157562556476244038) (lf 12765696389844770185298) (lf 12765696389844770185298)) (node (lf 3416479) (lf 7453376409769309945894) (lf 3416479) (lf 3416479))) (node (node (lf 1400995) (lf 6862873421732043227152) (lf 1400995) (lf 1400995)) (node (lf 466977) (lf 9371900852629469298742) (lf 466977) (lf 466977)) (node (lf 2105567) (lf 7305676339897124077576) (lf 2105567) (lf 2105567)) (node (lf 3350935) (lf 135253218738246) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1122313) (lf 756694357259911184) (lf 1122313) (lf 1122313)) (node (lf 131403519221931) (lf 7600770212876601507868) (lf 131403519221931) (lf 131403519221931)) (node (lf 5302214727) (lf 765686706262515720) (lf 5302214727) (lf 5302214727)) (node (lf 16846315699) (lf 1108019658147938316) (lf 16846315699) (lf 16846315699))) (node (node (lf 5301985311) (lf 774711505823563816) (lf 5301985311) (lf 5301985311)) (node (lf 6936804533563976614036) (lf 9371783751342576058408) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 9003002018649834406036) (lf 945847192018108454) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 9372081034555501134010) (lf 11409850410) (lf 9372081034555501134010) (lf 9372081034555501134010))) (node (node (lf 14563877001) (lf 1116994973108994106) (lf 14563877001) (lf 14563877001)) (node (lf 12550824107) (lf 9297996778346138517550) (lf 12550824107) (lf 12550824107)) (node (lf 8389369947) (lf 17248927854) (lf 8389369947) (lf 8389369947)) (node (lf 3178773) (lf 8781451913285289263146) (lf 3178773) (lf 3178773))) (node (node (lf 100616656707719) (lf 7526983229984559317008) (lf 100616656707719) (lf 100616656707719)) (node (lf 2105521) (lf 8855364999165921312826) (lf 2105521) (lf 2105521)) (node (lf 1925283) (lf 8781596009781667708936) (lf 1925283) (lf 1925283)) (node (lf 3293515) (lf 9076870056433054236754) (lf 3293515) (lf 3293515)))) (node (node (node (lf 110511187435657) (lf 734173610880778264) (lf 110511187435657) (lf 110511187435657)) (node (lf 3288702993) (lf 9371756723147742019612) (lf 3288702993) (lf 3288702993)) (node (lf 1712209) (lf 141298251169804) (lf 1712209) (lf 1712209)) (node (lf 69827109511223) (lf 6567806583544469602324) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 792721505079361672) (lf 900814494413422636) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 12416639143) (lf 9150548923247225389096) (lf 12416639143) (lf 12416639143)) (node (lf 16577650899) (lf 945849385739436065) (lf 16577650899) (lf 16577650899)) (node (lf 69827243729007) (lf 1071965573972082758) (lf 69827243729007) (lf 69827243729007))) (node (node (lf 119857371906186) (lf 954876381639639118) (lf 119857371906186) (lf 119857371906186)) (node (lf 12685107373) (lf 9371909855430677545006) (lf 12685107373) (lf 12685107373)) (node (lf 14832738461) (lf 8781280757807751200776) (lf 14832738461) (lf 14832738461)) (node (lf 3440927) (lf 130853293113386) (lf 3440927) (lf 3440927))) (node (node (lf 92919941079177) (lf 7527055287578597376016) (lf 92919941079177) (lf 92919941079177)) (node (lf 113812943986823) (lf 9371873840927309676616) (lf 113812943986823) (lf 113812943986823)) (node (lf 8121098313) (lf 81373255860236) (lf 8121098313) (lf 8121098313)) (lf 3391835))) (node (node (node (lf 11476770955) (lf 1144003925751349272) (lf 11476770955) (lf 11476770955)) (node (lf 1466419) (lf 7895981169550786134046) (lf 1466419) (lf 1466419)) (node (lf 14027432081) (lf 1157518572655034388) (lf 14027432081) (lf 14027432081)) (node (lf 9372063017957162926262) (lf 7748542319452104507412) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 83418980840616371454885892) (lf 1080959579020197934) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 3825639465) (lf 6862999537914772619308) (lf 3825639465) (lf 3825639465)) (node (lf 8120901657) (lf 17248436274) (lf 8120901657) (lf 8120901657)) (node (lf 1056893) (lf 16510124150) (lf 1056893) (lf 1056893))) (node (node (lf 1288081174635479071) (lf 1135024764781297750) (lf 1288081174635479071) (lf 1288081174635479071)) (node (lf 8523341871) (lf 9371873829932193398836) (lf 8523341871) (lf 8523341871)) (node (lf 14967070879) (lf 747687707224096776) (lf 14967070879) (lf 14967070879)) (node (lf 3162419) (lf 1098989371698790450) (lf 3162419) (lf 3162419))) (node (node (lf 1342104577880973322) (lf 8043708236831480463376) (lf 1342104577880973322) (lf 1342104577880973322)) (node (lf 14027399305) (lf 8043744299713359953998) (lf 14027399305) (lf 14027399305)) (node (lf 1648386740367253550) (lf 7453232280287582666764) (lf 1648386740367253550) (lf 1648386740367253550)) (lf 3408241)))) (node (node (node (node (lf 73735) (lf 3506557) (lf 73735) (lf 73735)) (node (lf 846773498580123788) (lf 8043492068447412797464) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 1053962173398212746) (lf 9298276025712291807322) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 132507191877809) (lf 111060070252556) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 95118293082253) (lf 810737553727979550) (lf 95118293082253) (lf 95118293082253)) (node (lf 103915996995749) (lf 9371756729744811786280) (lf 103915996995749) (lf 103915996995749)) (node (lf 1531274456747122708) (lf 1343649) (lf 1531274456747122708) (lf 1531274456747122708)) (node (lf 140204713140459) (lf 891803996690890790) (lf 140204713140459) (lf 140204713140459))) (node (node (lf 117658348617862) (lf 963870386754863158) (lf 117658348617862) (lf 117658348617862)) (node (lf 11585104751533025091634) (lf 9372026947921477763116) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 138003676356819) (lf 1071967772794011722) (lf 138003676356819) (lf 138003676356819)) (node (lf 3547567) (lf 111061815083046) (lf 3547567) (lf 3547567))) (node (node (lf 94569275629730) (lf 6862891436130552741904) (lf 94569275629730) (lf 94569275629730)) (node (lf 1564857) (lf 9371927874227233570870) (lf 1564857) (lf 1564857)) (node (lf 2105565) (lf 1098971776693911560) (lf 2105565) (lf 2105565)) (node (lf 3473729) (lf 115462277578826) (lf 3473729) (lf 3473729)))) (node (node (node (lf 40133852274697) (lf 819744752043212816) (lf 40133852274697) (lf 40133852274697)) (node (lf 131404458746027) (lf 7379454319987958022172) (lf 131404458746027) (lf 131404458746027)) (node (lf 131405666967755) (lf 909815644542287880) (lf 131405666967755) (lf 131405666967755)) (node (lf 134706483601589) (lf 801730903557947412) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 9961593105864873558022) (lf 837761900606865448) (lf 9961593105864873558022) (lf 9961593105864873558022)) (node (lf 9002857884217955877012) (lf 9150485872852442087464) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 65426781003847) (lf 1071947981584711718) (lf 65426781003847) (lf 65426781003847)) (node (lf 9372076526007534436538) (lf 1125993376337838122) (lf 9372076526007534436538) (lf 9372076526007534436538))) (node (node (lf 7969822190145161560200) (lf 1080973872671359048) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 9224227824150620029098) (lf 9150485876150976970798) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 6241820701) (lf 141303620681838) (lf 6241820701) (lf 6241820701)) (node (lf 3326229) (lf 108863060230186) (lf 3326229) (lf 3326229))) (node (node (lf 127005875364007) (lf 9297870661063897497616) (lf 127005875364007) (lf 127005875364007)) (node (lf 14228750536) (lf 9298122885732774887482) (lf 14228750536) (lf 14228750536)) (node (lf 16040911047) (lf 135249057988616) (lf 16040911047) (lf 16040911047)) (node (lf 3490125) (lf 135255903092846) (lf 3490125) (lf 3490125)))) (node (node (node (lf 900803498022609030) (lf 810737553325326360) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 7583703057) (lf 8043618171436002656284) (lf 7583703057) (lf 7583703057)) (node (lf 5436465169) (lf 891801246301208588) (lf 5436465169) (lf 5436465169)) (node (lf 1684415537855774774) (lf 1098971777499217940) (lf 1684415537855774774) (lf 1684415537855774774))) (node (node (lf 7674638256168252833928) (lf 1080958479508570156) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 135802505322675) (lf 9298140890235679752232) (lf 135802505322675) (lf 135802505322675)) (node (lf 16577650887) (lf 1071950177184858145) (lf 16577650887) (lf 16577650887)) (node (lf 140204578889967) (lf 945866983428735050) (lf 140204578889967) (lf 140204578889967))) (node (node (lf 1286173) (lf 1117005968225271886) (lf 1286173) (lf 1286173)) (node (lf 12685058205) (lf 9372026949020989390894) (lf 12685058205) (lf 12685058205)) (node (lf 6376087631) (lf 738671711876186120) (lf 6376087631) (lf 6376087631)) (node (lf 3227943) (lf 1099009162371514410) (lf 3227943) (lf 3227943))) (node (node (lf 101716168319113) (lf 8043591143241168617488) (lf 101716168319113) (lf 101716168319113)) (node (lf 1035945575865450695) (lf 9150566955237920948296) (lf 1035945575865450695) (lf 1035945575865450695)) (node (lf 16846282987) (lf 9224038646573628030988) (lf 16846282987) (lf 16846282987)) (lf 3375457))) (node (node (node (lf 13624500363) (lf 783715955829489692) (lf 13624500363) (lf 13624500363)) (node (lf 1378131176279400466) (lf 7600959365160463040542) (lf 1378131176279400466) (lf 1378131176279400466)) (node (lf 8855378520966094717072) (lf 17248190484) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 136905775554745) (lf 9076707892761608142868) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 117110136348821) (lf 819754099167117364) (lf 117110136348821) (lf 117110136348821)) (node (lf 8120639529) (lf 7896017206044386557996) (lf 8120639529) (lf 8120639529)) (node (lf 14564384921) (lf 909835981346619425) (lf 14564384921) (lf 14564384921)) (node (lf 2105597) (lf 1126030759733182574) (lf 2105597) (lf 2105597))) (node (node (lf 14966841503) (lf 1135026963804553306) (lf 14966841503) (lf 14966841503)) (node (lf 12819325087) (lf 9372026952319524274228) (lf 12819325087) (lf 12819325087)) (node (lf 17114587343) (lf 909817293809729544) (lf 17114587343) (lf 17114587343)) (node (lf 3309875) (lf 130853829984306) (lf 3309875) (lf 3309875))) (node (node (lf 6862972516324592599178) (lf 9372026932528314974224) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 50033081294923) (lf 9371909873022863589454) (lf 50033081294923) (lf 50033081294923)) (node (lf 132507192090831) (lf 7453250294686092181516) (lf 132507192090831) (lf 132507192090831)) (lf 3277175))))))
set_option maxRecDepth 524288 in
private def p31027 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x278c0cd8b73069a2e2c0b98a69172e04fc51580e918fd2e5e17d803700b628ac27b80e9025e0a5c3c1874097170f1425a8d38954f178c7e740538b5216941db83b300a641f2514c03503d1278e37e870117de1c0c5f685d717a2176456487f913e625542cf83b9075a2c4c6348d39010a29a481d81728ff316a41dc83b700b2037a3fbccbb05da1ef616484248e9701d400a46198e361fe2212c7030e021bf45d28ba9084a175c5c54461a1c20052212c74b006e16a42d283fb0dfa1c0c5d286ff175628a45c684610a821d2c01b87011752249c37983b707660e9401985d9154e07ac0f485c703962e5c0408075084a1ef438b87f71886278c055825f04221862621c5a907720edc06e4b978dfa28a45c6874b006e16a41dc83b701be437c4f14a298dfa1c0c5d28701175228a42ec8aa694b300cc00a4a298e9600dc37e89270e021bfc2d485a50b3e0ee41db83b3075a34e41fd81eb03d20ef401a8b970ca20ad463f813f145203ac52c90ed02e51d2e62186fd0e062e943808ba90bb22a9c37f8bab21d2016c02980591452278c0c384690e962e342a090df0102033c39890f18e2e1ef421250df8dfa249c1db83ad18d2022486f474b8dfa1c0c5d2870117521764553805913c6016c514805321d2249c2d4859f0e9643be21890eb80fa00523a5c6fd0e062e942348187124e020406787310e2e1d2c8758a5921db026c00a50eb8dfe1bf45d5854506a60592874c25d04be2a9c02c89e2a1cf200c872c819102d438e31584a70c91186630e85ed0491185e30c85af0c2d43862d283b9076600ac09f50df960e087c86ec07b002940ae31a902aa1b7066431b833b051d43660388402a1af337469b822f1975435668b84351a853fb63168feca1a7039480350d1867e0572867c48d0f8b00343e287f10e1943362de8610a1970cec0aa480b841242e2391c80b0e4540ae37f86fd0a5a1ad23b2c76520560f3a864c4d507cd431e01983e6a18b145424550c38dfa15fc2d650c184d2066c0f050bf8df213a42ae858ea17b419c0b346778b2e1bf433b50bb828e005285cc075015542de23583c0a167163c85986d8a16b163c82590b390461f7a851c18d0a9a428a83fd07f0db942c60c6835906f60eea857c4b5020942b607d83c29f970ebc1cf8fcaa15702d40598a18a15318a42dd50a784c2087a852c7a9079d428e2b985aca143140425b508b88da422a62bc70318ad18963818624a11715cc84f908d211614042d6509f8a8e15241e2509d8812113284dc5e30c25287650e80b1144d06a611681a8a1331e6c1cd508d88da42342d650978a120f0a84ac50914ff14141e14a7b94fe02d40598a7a94ff29fc0588b3aa0ff41fc1cd5093832a0052848c193032a0782847c6270ce142361f7844ca11710241e243d787ae005233bc44d08a6178430946738ce616c433b508980ea029a843c62f0cdd421618e8282a1071c7c3f448058e322012833c58f0e9620643f04161a0ce05823f2c42b08991f2e40c87ca8e3b1c743f2858e8f7f0d4410547758b261132105c541041610943ba87e70f7d42061cd904b20ff1e64411c82510451e0e40c8782a0fb07a401a83faa0f7141c345507987420e742f3821e98af11e43124c5598ae31541dd507784d20d740cd8218a0eb066c0f5507382ce0a5c3a69071900e1e12837c62f0b7541b62f385baa0d7171c2dd506986ba09a41dd50678e9e0e6c38e87a0995732a465583baa0cb064c15481d50341418e3f8876ea0c310842024c778546040263acc7518ee0eea82fc7b50f85204e3ee8812a0bb02fc82a87aaa0b717a42dd504986a6412282cc5e320a1415e05f875f20ab1ff439650538bd2107a828c5bd0b751c263d487090f66100a827c1990bce413a3c7c8250f1d413e19c8206a09b16fc2e18f6088470ffc21146dd8dea15ac36e504b8dea1b72824c6f70a8a0e6c0b3879b208f20643a5504589521262407c7fd101d410e03b8211014d410631985ba8f9f20943e74feb9fd63fc281fd037207b3fd43b5503b856a068a559c5bd0ce92ac62d483b9076e028c06d4aa98e061c045598aa90bae2ac2814d02907991ebe3ee87aea073101c7f581f6a06f01bc11681f698270fec1e147738e061c0460947158e2a1dca81ac7710e230034387c7110e1d40ce7f083cca0631c543b2502f8eca40b61e8902b8e2a1ec2395c80d0e553ffe7ff81b0a0531ebc3ee8762a04f0fa41e050258f521c243d9840697431c0c38085db0bba2e82811c48d2043407c1e84c138bb61774609501f8f5220343e047b58ffa1ed280ec2c90505406e31b85baa03310ac1e2473790161cda5c8c5f50be22e4280bc3fb202b00ac00a5013805607a2808c281200a122a807c7dd0f8d40363f887c4a01700cc1f15009805206ba803c48d050640163e387dd0efd400e01282330361400626b866e9fff1d74384877905053ff67e987789ff71fc43be4ff9801a1ed47fbc7fd0e153fd67e981ac9fe7196c5b04ff180e610127f7c65918113fb638086ff054a192a7f5c7711fd31f743db4fe7886a3f962038fe387a23f867ee87b289a71c0437e84d30cdd3f7e3b881f69fbb20343d4476d8ffa1db2600cc030be230027edc5b51fb3135424d4fd783623f563b58fd3901a1d727e8c43507a13f3e38186fd047a184a7e6c02903613f2e0ca81970485) (ReplayFast.packedGroup 6 0x5238cc0cd002a066438c471f89aa047a38cc3b3075a064c15b8bec8e2f0fc41e046f38c4e3f3c24e86488d87207c279c7e70e9d118631385ba88171c7c3ad42ff87e2018206fc0c90e021bf45e785d9156d03362d4859f07720edc1d6807d00f6036c066817301be014e02986fd076e0eb4634821f05eb0bd44d5808d13a10bd604380891499037e2cf807d0b5210c2066c5a90b3e10c44f140c9875a03342cf83b90dfa1c0c0648a7102e634e44f189870b5243bc01580cd05ea037c63642f5819a1bf438180c914e20eb42cf83b902e61bfc38087850dfa1c0c066859f05ea261c2d482ff006643ba17fc7030dfa0eb4066859f07720324538817301fe16a42d28c1281bf1bf438185a9076e0ee406680df13fe030c62542f58dfa1c0c2d483b70772033406f89ff0b3e0eb40648a7102e6278c62580c318d90a5e20683c084171c643e6849e83f70d4c2a286c321ce19ea0b1c2e50ce5032638186fd01921c5c40b86ff184e0d4c2a286f30d8d032e0c2816281931bfc37e8703184e0d4c0c280cd0e0230942d483b9076e1d040648b7f019628b427b8301025a04ac01b80eb01be302c4ff803d007e2b945f181fb03362c7c0428257077a014c231820a83f70edc1d981ea8197033437e87010e0630942d483b9076e032c4ff90e301bd032e37e87010e06309414b8c1509d21f8437f8c270a8a061406686f303f60bfc17a8ae5084a11840858131150e15a42c780cb018e30b20fdc8030dfa1c0c0648b7f0e02309414b8c1509d21f8437f8c270a8a061406686f303f604c433d8659084a042c54385690b1e423c0658c2c83f71e6c0c286ff0dfa1c0c61383530de607ec1cd87e108c243841dc83b30b4a04fc06086fd0e06261c03080150dfa1c043818c2509d21bfc6138545030a1bcc2d4859709e62a1c2b4858f08c6117c0298c0708160fc422644f38e061bf4085842506da05345e5446187720ecc2d2813f21c21bf43808703184a13a43f086ff184e15140c289870de6016c5f184670b1e42fc2b48c1d150e094e0a7801483f7033438186fd130e096c12b825315ca2c7c5af907703f611840989074852f1bf4381879b0dfe309c1a981850e023094379810d02260444543842505ea0dcc1cd86fd0e0603245bf80cd0b520ee41db9049019a1c0c37e898704b6095c1298ae5163e2d7c83b81fb002903263cd87410dfe1bf43818c2706a606140668701184a1bcc2d483b9076e0bec5d28a2d052e13a460a810d02262a1c21283730736036c4ff80c50dfa1c0c3808c25052e13cc5f184e9182a1d045d28a2d05f61e6c37f8c2706a6061406686f3021a044c543842506e60e6c12d80c915ca016c61642978dfa1c0c3808c250e822e9451682910e6206144c385a507720ecc14b80e701de04fc8708c0b006e005484d90e313fe43d487980cea1eb1c0c37e846308ce014c1de8be2a1e7033438186fd076e0eb41d2825704a62c7c5af81fb043241cc12150e380aa015c561509b87721bf43818701184a1d045d28a2d05f61bfc61386f3100619ec3cd8353030a03342d483b7211e30540868113150e10941b9839b018a4122847c7e10dfe1bf43818c270a8a06140668701184a1bcc2d483b9076e1964212810b150e15a42c780c72093036c4ff4785896a194214bc6fd0e021c0c61282fb0dfe309c1a98545030a0a5c3c287190e9a058a5d2c2fb030a13dc074812a9717025400a4a29896a040a3cec7010dfa423a3a1c7010dfe438a399c8070e8506d63ce839a819b033487941098e061bf42df909a819b03342d483b9076e00ac06e40cd8056033438185a9076e0ecc08481e9036a06ec33b80cd0dfa1c0c4ff8c070e6602d45af47338e061bf41db83a5036a090c12585e30c2104261db83b31451033637e870313fe003c0668a2d030e02044c38ae5007a096c0158b8b174a1c6439980cf08be301c1eb8108974b00f437e87010e06309418084f7030e1d0c096412f830e04bc0678743100e1cca3f2c1690205042637e87030b520edc1dc80dd13fe165c22f8463180e1f9402940cd81021bfc37e8703184e1c0461286f30b520ee41db90f321c20424015810f02222e940738a87084a19cc60a80dd14e2060c17a837309d215a432c89ff0a8a0d4c82490bd019a313a879c7030dfa261c3a54789904a1e225d2d0e1174a1bf43808703184a043c08884250ce6305432c8d44a0cf419c0b250ed860219ec09790e990121d1e3f387469753064c00a4ac38e061bf456185d717512b0e38186fd15862f8a83ac3b7076641d239ac743100e1f8a38dc71b0e691f6e38f87daa1bf04c41fd4753904a1d4a390c58f0fbe1c843a98176a0fb12741e247fb901a1fea839c1d703413f3e07287010dfe1bf4313866f0ce2192c25c82c3052231fe244900504fd310e0cb801497e31d847fd827e97df04c40914bed8e021bfc2dc864a97a3342c69684bf1a752eae2da86488fef33dc69d83b3074a1fda5d4c5dd15c906860c981a0958717645614ba58e021bfc07d80f90ca12e5e07f864897171c0c38086fd184a2b942ee8be294570cfc0aa49e3896a0f12029cca10e021bf45f7870317da014c2ec8ac880a7014c1e047f9830a41ca029c7f900ea1bf44aa805300291fe638086fd17de1bfc5f8870317da16942cf83b907660eb42eb85d917a22b243fc89f30312)) (q (ReplayFast.packedGroup 6 0x330456e8b3b15862ae42f88c009563165c2d485bd08a6014c2d78aa1034e2ae43b980b5016e106c20f8ab102a226b255cc7030e022ae255ec52f0d692a9668b8ad71a912a5e84e8cc883f32f447ea8b5d03f11f1e38087c683f316942cb84e117ed058e0fc85bd152e435c0b184b90cda3fcc5ae8319157a2a9456eccb108763302552c5af0b2e16a422980530ee6107c28785b3004a2b746698d05154a06b40e7901518792b7601280530b6610ec6718d31154a06b456dc1cf202a311a55ed0d7074a0edc12585970b52114c54cc7030e022d245a585d91525058e0fc87010dfa058a54bc3a5076e07e42de824b20ed1dce3b98c211a1d07e60fc8abd0b923324674822d076e0e9412187011fd62d74548ca97167a2a642eb8a90957b014c2d985af076e0e9484781f9192235243808feb16ba0cdc55147c795b62b742eb8abc83f316942cb84e1076e0e940fc8243214a435c5e88b2b0586165c2d4845300a616c42d787030e021bfc37e8b4516a62d5c2f78cc11a1e34c401281b1086e1d8c69087dd083e1f1c2878487093a192469f50a58b4a165c2708feb16ba2f445fb509d996212fc65c4d0387a2326e7ee876a8ee710e421d8d0283f31dcc2d780530b6616c41dc859f075a41dc64d81f9040a0a3410882a3002a05cc08a815483f316cc0fc82850345326e2d985b1066e0a3a648c5b10b5e1bfc37e8abb86721ada3b9c3b7074a41dc12585a50b2e13847f58abb19220edc1d981e30ee52aee1db83b303c62aec648cc9b097e324255dc7030e022f645ed85d91575328e0ae811500292b5e25f8d3495ab343c25f8d308ee71c0456a877315ad308621b8d2098371b5c6608cf91a6234841648c1a973b3fb46514ae18e021bf40648c210bb22b825c0cb810e321bfc2128b810d262e7260dc4250e021bfc28a8b9d17361a4c32a90d297871c0c37f80c918361a4c5e14aa988420f02551caa315512fde3808aa315a92cee38186fd16752f0637f86fd17fa2ffc3488bf6977f00a48148fcc977b1bfc37e8bbd0e322f043488bbea05f40bc1e84c17982e1eaa3f6c7fd0fd941de02985af0b6641da5f0c7030dfa35046928d33086a14545f0509b9ff2101a551c5cb0b9e2a8a600c5dd18092f866008b46977b1bfc37e8be11779423e1259077866e081a56dc7030e022f7460c85dd15b541d62e58bc4952f1c0c3808a96a05b40b43c0470f801a1c3c3b14c4b8052312a5ccc3a507660bb437f8d431982350467c8d31059212fc2128b990d26412634890d28f7b0e941d982ed1a1e345c68a8cb10f7a33ba817c7ab1fef1b5c60bc7fd0fda17ea5e3c703178d2f9e6048b4b0be23012596c7030dfa2cb45a24bc79ffe2e442124bad971e195c5fd4ad58e062b52571c2e102492aa656187030e022b8c3498aa9178e17745d64ae38e061c0437f8ae295d31ebc1e84ad595aa1dcc5ec4ac38e021bf40648ac315d2176c5f34b3d8bb2176c59f4a9796b62a5c2ee8b3c977316c4295849a8f7b1b5c3de4ad98e021bf40648c170bb22b625dbc9d70e061bf45db85f117713fce2d985b1051d2e861e88b89801a1ea44068706970f20348524aa18e061c045508ba1170e17645c44aa58ec61d743ee880d0f8e1dac246800b03ed2a8e2e68abe95431c0c3808aa3154a175c5504feb8b7e3f5602985b319e716a42d2901696bb014c2d983b7076640540f44ad1966a1a4c5ae4acf8d261a4481c4ab9959e2b442eb8ab895d31c0437e8ac315d131b636b85fa96571c0437e8b2a965b2ffc2f88bf896572cb463686570caa2caa636c6fd0e022cb4212865916ad1fae40687ea989740bc0d84ad78bae2b5a607c2c919e52f86607869318212b8e6118ae30bba2f82613cfed19412e0e65d8d3b059233da5c0c6ff084a2e043488b828e331a5c34a871895cf1c0437f85d10baa2b9a612c7431a712f5e2e78c18963734dc21a8d0a80a7014c03e8d1c80a701ec66e86ff0dfa0edc1d283fd18962f5c1248c2500a631b469b82311a7a2d3c5a68691168d014e1db83b90b5201d406d8c25074a01ec1fe8bd70492312c66e86ff0292054c613805318da2c6c69b8d3d1faa08c45984fd583de1a4c5a64b1b8e062c6c57885f11a6d31b61fe807b17ae10e469b4c4b80f60ff4616c5a90b2e2f5c2284c29858606c2613c07500f60edc1d6821e93db3fac0fa49d78bea17cc06449b793ae27b405b89b6984b16c42d786ff0dfa1adc0a986b497af16bc2d48597183a16fc2264b3b96762f5c2f88bd293d729ec4f5472d817e00347fb872c983b1c0c37e83b7074a185c30885c10485305601f8257010a04ba609c26b01b5302e2fc84031fd21fca603c5750de12d562bd84e0965b2cb47f98b5497db3f540f84be388fa09cc06e4bcb86ce1b425bfc46b21392d7e23985490b592c7e23d80da95cb191c2a886ce950f06340b94a7183f2429a526c26b043d28b6092812100560c3409f49ff8c66126a4e8c3530d8926ae2c8859508611f6e27d857908da16b23adc1770a2e1f6c3ad4167830a0d3c0428166902f18ac25584988e6b163c39a812a8f9b01e420c479b8c5e1ada029c5a90b3e10c402947658eca06ba269c5c309a51e1603b801489a718c4269474f885601e405447418c4e19ba211c53508451c6638086ff0dfa30a42e580c8819b1c0437f80cd0e3212d432487318b72) (ReplayFast.packedGroup 6 0x43543fb82c917222a8254cc6770e5e069469b8a838fee1ef636b8d3a8cef07e42f485e71a1634f43978d371a7616a42cb844b034a1b5c06487010dfa0edc1d98d1d086a30242ec8d3915a63fb40f1442588a630f20fcc1f900a6065c2dd862b2056351c0fc8053032e16ec31c862b0cee35140d283a507660bb436b8425059233ea33bc72f0c5634fa0fcc1a50e5e16a42d2859f0b2e138433b85b50bce17a4298844b1a162a645cc87bd03f22a0c5528d2721aa2cb2541c1a5074a0ecc1768bbd17c22a0c5c041f9834a0e941d982ed0b521cbc2cb85e90896179c2d284e1063207e45528d2721aa2b7254cc07b032e0cdc651828e8f7b06941d283b7049519de33b81a50e5e065c1db83a500f6092c1034677834a1cbc1db83a5066e092c0d2872f067a16942cb84e10f7a2e6403d8319157219dc8298151087606943de85a50b2e13845cc8677074a0ecc17683b7024a00ac11981e9153119de02987030b5219da55cc1a50b4a165c27087bd173200a41d283b305da16a422581f91a6a33f46a482c901ca2f1a0fcc59f0b2e14c40d28b99074a0ecc1768be118362cac21289d7150607e2551c0c301791cbe39780530bc62a460cb85bb150b189c69c49f9867a1aea397c0530dfa1c0c2f18aa70e5e32c40138611086627e46568a85032e014c2dd862b19892a1665886ff0dfa32e454b80e507a21ea440687790f821234244850f150a0a0418c87190d76332a542c49d0e021bfc1488651198927e602986fd0e06178c553872f0b5218442cb844d00fe065c19b89f90c7214ac147849b023205724fcc5a90b4a165c1db83b309c22a5c80a81e907f62fda397c5e30b521bf402987030c22165c309844d150a2a9c1d283b30e5e0bb4012822513f2345468b8cef059206c43ae880d0ef22a442958b8106323ffc0708c79102e344a548c2c9084a1c0c38086ff1a0a039480e86931746172c5d349fb879a0fac80a8c4e93f316a437e80530e06178c3088597089a2a144fd852b032e16ec315872f1a8e014c55389f91a8a0e941d982ed0e021bfc5c184250caa2e6c3488ba6950b1bfc37e833d0a5e1aea541c4bf181d27ee3978bd113f3014c37e87030bc6184c112861108662a9c5c18c4a8e5f178c0cb872f0c5a344c0cb80530bc61bf438186110866184c112872f0c7227e41618bd1189527e62cb819700a6178c37e87030c2216a4226807f066e1cbc31c862d050e33cc2cb85a50b3e0f0c1e084b716fe03fc0ad47c780a61c0437e86710cde0b0c25c8c4a8e5f014c2dd460da0ae06c21edc7dd0e5d06ee1728670822f1bfc37e86371575014e08b80530b6606ec5ae8116837706ec00a43b9950a02c44fd4173950602c44fc41638e021bf40b18fef0849058e32a865b1725045e3e383b7074a183412180530b66045c2df90d707b5045e0b183b7074a183412180530b5e16a42cb811708a6435c5604117822e0edc1d2860d048616f46748cc9045a2ff208bc653076e0e94306824300a616cc2d78117183a435c1ed85c8822f183461680530b5e058c295841d0b6212645dc85b30772167c1d68015022e12a4215817302ad18365a9860c8e171c2c00647ff8856106a3e3c1630f8e171c2cb85a90b82114c02985af188e1ffa3e3c5c700a616cc2d485a5175918363068ab102c518360b185af074a0edc3e3824b0b7a2a442df8d150c1a014c7f587ff086e2b6a550cc2118952a461d283b70f8e092c2de83b315220bb40b185af0b7e18340298aa30ffe2a841648cef086e30f46784aa3874a0edc3e38feb04952a460b183a5076e1f1c12585bf0c1a014c2d985b10b5e0cdc61e828f1faa1ffc5488c0117ed2a4656181630b5e40ac380865515222a8c68b4a918e021bfc21b83c91a4e2ebc3498be48fff1c0c55c87ff0bba17645e947ff8e061c0460285db17a91f1e0b180530b5e1ffc3e385bf0b8633246a0823315220f5454c843915b730f469247c78f8e2ff2560cc3d0ee62a623e3c1630f8e2ac63a18cc48f8f1ffc02985af0b66081c10181630b52165c11990770f8e17242298ab10cda3f545dc877315b52ac62e48fd515611f1e0b185af20561c0c37f86fd0b52165c1d983a50b7a185c6a482ed089a14ac7ea8ac31542069c3e3869115ce2b0252cc1cf035d1ffe52c87fe988f1dcc61ec52b083d308632a8b928fff014c2d785a90b2e1c0c37e86530b92185c22681630b6614ac20e82030ffe308408b80149843058c2d8849900a6167c1d68157014a12a454347ff9772058a3f8c7f10ffd20463f888109803046c00a416382c6296602985b314b10f6e54883db00292ffe017801495b72b6c55c4bfd9faa2a425d6c3fb171f00b400a4b57975a2ffa0b1c16316a7014c2d98b458062005259dcad51a812b7638086fd17fe2fec5c786571a752b5e05a80b7137507e638086ff0dfa2ffc5fd8bfd165a350467c8d311a86195c824416383f216f40b190d7074a0edc1258fd516ba2a420b1c1f9074a0edc2de824b1faa2d7454881f902c62d747ea86fd0e022b7425c86730586014c2d783a5076e16f412585b3040e0c6456b8025046633e469880e505061de4406875d15b606ba56ec3a5076e07e42de824b1faa2d7456e8a918e022a4256ec0530b5e0e941db85bd049616cc103820315ae2ac43368bf695af0e941db824b0b2e16a422987030e02))) (q (q (ReplayFast.packedGroup 6 0xc1c08f4c1387d212741e1465d8cba17740d74c11863240da607c31905860a3a606c49d090d30261f583ce980f038c7334c05839a067a600c027086e3f8c201416387820f141f4849d079e407c0b14bfd803e1c425fdc7110efe09fa5fcc0190e250cd62e085df032a42a2195c32b06692fde31485df0d7e1af437386cb07752fbe15581d503412f9613f80ed02c52f8e23b80dc866b0cd41dd4be18a1604125eac2af03452f4e40190e50d892f2e2e0823903a6071a5e3c42f07892f062ef85c1032a406a5dec2a716b92ee61388624975f0b0c86d4bad897210cc1f34ba7a0be3fc25d1c3650da52e7627c83c2973718a436486bc8123007c06180170e161c9c0484b998c6e0b841474b9385c2436a595c5df0b7e2caa5c8c357043d2e1e098810297070a945ae4b8180662dfe0c9874a96bb18dc19d828c96af07d41408b5384120a440d14b3b88062aa61f48aa8965b2e1c3834819804e2062595c1932151287603a816902b527461f8802f00bd2096019874a903310dc1e8480d80ae0372403c65f091a1b5428786be8eb7060c3ad47fd830a42f20b0c18502c11fe62338c1483f71bdc0fd47e986961fe23f3c6f921d91f8e8558a1c8fc301f461e47dd833240523e9c6f713a11e96185906882cb06140b246d98dea1b6236dc6f50db519ee37c867a819f0624067412b830e04aa094c187025104b60c3812c8d8f1bdc36346c58dee1b1230ec6fb0c391e563d287948ea31e943a847978fce1f4a3acc7e70eb11c4e3cb87128f031e5c3c0473f8f2e1cfa39ec7dd0e791f4640387d08f17201c3c547d790321f5a3c8c8190f211f5641287d48e4f1ff43934725901a1c922c7c7e90b1d1f7e3f1858e8f431f842c7479f8fbe163a1cdc7a107351c163cf839a801b1c1400647138e260032383c70700192c7e38180530dfa18420bbc18302ed2b9e2b98b7e95cb1bf46034ae38dfe2b9256ec70120f52b6e37f8bca95b306446094ad583222c7a538c35714e12b0e01990c895830c2c86040d98322036206bc19101ad03760c880dc81b7064406d4201832e08020ffc19703fd188e38186228c431c0c310413f831e04fa0e1c1950385071e0ca81c68da71bfc369468d8e021a32147c199051d07260ca81c8839706540e541c5832a0712378c6fd0de11a2e380868a8d131c0434446878e021a1a342c7010d09067e0c9819e833b064c0ce41a38326068a145c19905150a260cc8288850f0664143428d83320a32102c1970409081e0cb82068407065c10146ef8dfa1bba376c6fd0dd91bae37e86ea8da31bfc36846cf8dfe1b3a366c6ff0d992a9e0c88be28213042408b4aa580fe414a4fcc5c1154d1ede0158bee8ed3201c3b447a985061df40fa47a38736163c84187a28f331e641cd479d87361e943d1479b850607dc3bed0630ef91dce3b5875d901a1d743b2c22d004a06c2397c22d03e5113e245842120f9001e25f8515089e001c004840708ab417c246444f897e1454227800b2045113e25f85151fc9093622a8595089d091e12383a1049919de31585ba884b10ac11141f980521d920b1c0e50911045e68580530e021bf408b81630c6240020b1c11703f2014c38086ff0dfa058c21285e70c5e1e6c35a86710cde0c6428782c309720bac65690d31971109608b8053084a0bac3ce8d38884b165c2d4872f08a6045c0b181f91982332c6568cb901ca009c21d807b084a12e4811850f0a2a414c65a442580a61c0437e8a850cdd058e0298676822f058c212811682c7045c2f4807f0f6e1cbc3b9841f0f5214bc0b18d428f531edc0fc8ccb022e17a40fc819700a616ec3148cc48ee7165c39785a908a5058e21d89f8822f1edc0cb8053022e34f42f38ab0822f045c0fc87b7158216a439785970896065c37f86fd0b4a13843b989f90bce01ec19e86bb040e143c55281631a4a01c401387a8954b06f400a47a98f52101a4fcc5a50b2e138438187011a922a940b18bfb165a2fe42ec81b31595045e3db872f032e014c6a185e715621cbc6a085e7022e33e437f86fd15aa34c407280270ee6408c28789f8958316a439785970896065c02985a507660e946608cc9196a332c21a85e7022e0bb40b184e1156318d42dd416382c61c0437e8b56902700c457147c7804e3f923dbc1f90f8e2a5c558469b8d36204c3db4a91832e18e419b82e1051d10962f4807f0e5e16a42cb842493f741d45e147a98e061c043d9880d0f520f342e887f78b9a30123e3c7c715221fdc01889fb157701fc62147f783f2332436b87f693f72a442d2859709c21a3c0cb859f0a622aec03d89fb097e34b24fdcd331a4a10d428a802700e240944fd4abb8b521cbc2cb844b0ee62f02548c7c70b4a165c27081f90e5e330467c8d4116762a84548470d8e1a003255cc03102492a4669880e50d1e1c0437e859f0b2e14c46908bbd0a2a0c646068c110cae401a3e3c7c7152e2a42550c07f032e2d1254bc19700624372548c5a50b2e13840fc83b70766332454b86d715b2078c7f68cc48f8f1cbc5ce8d3e83f307e43e385e915212a661198c4a8f371bfc37e879a8f8f342c39781f915322a842da877304661f1a550c1f91523014c5484a998e5e34da33bc63303771c0437e81ba83f3069439787030e0216a42cb83b3074a07e42f385e91a16112c33b82ed1532349c6a18cfd1a92) (ReplayFast.packedGroup 6 0x337469e83b7075a0e9467b833f063a09243ff44158b962f3a084cd371a7a33741d683a5021233dc19f831d0d2208c40668053032a16ec20a841119ba10cc0378cdd1a7a0c7402987010dfa07dc3b587eb18da34ec337909d0ce11a4669b80cd00a61bfc37e83b7074a091486b8b3911d22cdc34885bb08222cd23c2cad101911bce06685e12179174e0cb90dc8b5315bc1bc90b28b4b0de436d459f8ade0de43d1459790461b6a269c52d02ad112e0a586b6876716dc2dc86b502a21ada06fc5e7067a0812066c3b31942430406f8d3b019a34f42d2903900a61c0437f83a519ee039469c8629165619243258bdf093a0a4422584890f921e043b0827f19760b0c82481ca8897169481c80530b52165c25c845107cd037e2d284d31a5a042467b80df1a7104268608ca0819b309406640df80a61c0437f86f2819b033406f903919ba065c3c240cd8b3e1a3c2cb853101be347422583b319ba31a403681091a6e16a42cf84312072014c6508d39078a03347f6849d0dae33dc7e78d3a8213014c38186fd13f204242f18cbb044a18442198025080e1ecc7e985d30359112e2258d1c81bf347406f844b8a2a0ece6128d2c81bf1a3c2cf859701be309429840df8b4a0ecc1f880de8767112c5ee40df876e0ecc4fd8319063a037c67b81eb21833fb469c49fb83da1a3c38083ad074a328469c8fed067e27ea836c3cd1552423a833c74b043d410625483c4a07300cc2d24b598bce2d62808c4df05d9309e03d815c97cf0b8408e4bdb806a07225ecc06f01792f5e0b4810697a300c40e341bb80a606ea5e4c07d0a5610725dbcca3017d2cc603f8204963701fc10347ff976e2cc23fbc0790ffd04be01f812e8e870fa42e8c437004e40cc86c45a59a72347408b8d0b19ba1d0c2d287410ba2309c67b45d1804e17423a0c0530e021bf425c874117a117463a18d2d01ca1c0437f816308420ef45d386490a2a18a469e45a58e8634b422587030e0216942cb8ca11fda33dc5f384e117a22f642e58bda8897014c38186fd0b52165c5eb8bc90896177c226861088972f5c2e885a90b2e112c68e8b1b0e061c043fb4bc9979234f25ebcbc917ae34f2698c03507c931e6108819e97af0fa45eb8035032a16a42cf874b08620f025f3c0531a722f9c1e14bd78ba2014c5eb8bdf184718a469c4bd7876e0e94611824517ae34da611c0530e061bf41db83a50bbe090c3094c1f810e419a60cc02d03ae018a5efc19720d92f360c2834f011a419a5e4c5cd0e061c0437f8bc90ba2308a5e4c5cd01921a3c34887030e02167c2cb8c250ba214c460c42ff805e0bfa5e2c1d7033d2f0e0cc904095c301cc81c4adf81ca4042557c073155d2ad60e68d30955f31e420147198c720a3a06fcaaf01be1c645704aaf8e061c0437f8aaf0e321a445e48bcd0bb22ad2557c6ff17862f142ec8adf0d262aba5e2c7010dfe307c3498bc497bb1c0c3808bdf0b962f7285fc3b7074a090a85ec0530e061bf422286109faf08cc7eb50ab805e0f92852c8fd0bde23da84ec3ad074a0b8408c90d0959f01cc5674ad18e061bfc5684b358dfe2f0c2f88b351665420e87287a0966b17c459a4be7893a3f3a4ebc9d70e061c0437e8be697af275c38085a90b2e11448418b4a8ba71c0c38085d317ad423e039840296b301ec19e8206966b1a4c5ac4b3196621c0c37e8b35167102460348090a1070edc1d983ad074a41f61198231195541ee19b8206966b17bc59a4b619046412a5adc1d720f5275e4eb87030e021bf45ad85ef16c141ee01681c6a0ef008c5c450758c1e1bc2834c3090d15418e00780db01b209bc031505f86c6087a82bc2670c45414e01a81caa093091c124803504c60722815c05b062204fa812c3ef0785406e31a852d09312e265c483cca00f0e0c800c30705d93ffe21a84029fe7067c0d08209052233c20d5c22f03553fbe27f813e8ec303943b04feba06a07d225ec7270e150b1625e82c49fcb12e47f1c52d198930161048c049faf00940d64fd586ba09841dd4e678b7e0f8a729c6bf0d6e152c6794c6598ca318c1dd4d498c52191c35e4d47a06a07ca3bec1cd0ef91d86164827e8357039416481ab0ebe1d843b68ffb03e62d4c13f4d459a2609c41e08d4388ea18926a0c4210e2d34fe270811e8efb06840cf8291041209fc3be81f29a6b09b43114d3381c23752698c2910341349e18281a09677009c59d4d25897e310a5fcc0e317f1348623783e297f300845fc4d17861607a268ac2a50515344e62b827104da067a687c2ab0341341607280e31ca531e663c87b899fb3fec3864cfb88821aea67cc6bf0d6a0d6c3694cf386c21b4a671cce301512cee21b8b3a99e307d4677c77d050133a621083c48927124c25c83c307d2310a59dcb3b0799338e1b1821a99a7129c1e1475b8ac61d6a28fc51b0a3e16b2665c6bd0da60e743784cc9894e0f12662c63509352e9e5d3848c998310d43848fd09973101c82f848a996b00646c34cb18daa197a656c5df215105c60ab818d02e216b2651c3db0ee132463e2848898f31c540f94c4f87e20f0a605c43918151aee1f683e28d731aec2da86b8988f08c40f943cb886a0f2a3c9c7590f250b2e7eb81f2858b0b2c16287a2988700a41e74c3d87860f0427c854f0b5930b627e868898430c640aa4c1d8262018a60dc2ed182b)) (q (ReplayFast.packedGroup 6 0xc3407e916b8a0a04fa8b4c2310bf1459e03180dca13b17a484e5165814a43728b1c30f0c8a1a328b0c4ad096204228afc0e5219d45760148712a2b7008c1e8515987ca11b41f34ad995b211c423e8616976f2edc0fb5157883a11ac20f51558a9210c2855c3f12155454e00f8439213533de19b807b05460a1c14685b520f608140d082610706083c67b4b31866e2cc28a8c5830dd9453e2a483c308e643d28a6c2a50c5a193a8a5c7e10a5645262da849aa28f16d4324830f0c9d45161468303051d450e2158418a26f179467c44118822102420990ee9a3b0dec0d18d1d03412d7e23586350e0218d46628b5f0931128e25184c70929319e2f0841e98cb019c2d0818d03161664632848118ce14c48a19137067a05528a1c18d032244ec8218c9ea12700d484950118762062c1d1818f00660474808811ea2831b7c8664c67832206343a7806918cd44fe08e81210066138289cc18b031e00c4175811c98cb44fc89c806918c931061f58c40a27f44d489c4c6587620eac1da83a30a56319289ec191031a029a89cd139227701c40378cd4a27306440c6807100d231848218c92a26f44e489b471f8316063c38f513980e601ac630513798ba01b466a5135832206343a74753819605dc3a987488e671ccc0da51338c5a0a2a356c6ad0ddd44c614282b6a25f0c1c0e4512d86160c0c0e4512b82aa15362a68a8684430174031847b15b1087610e83a9044144a601384371741449e18181a0a24b018c02e84fb08f60422891c4fb09c14486180867aa23f00ac092511d88560f0288dc50109f20f9288cc215042e033288bc3870af619ac378511587de0f92571c36115c534861f386150c2e177c3ff4c5798ae34843124767a1ca1d9a85fd0bf0c4611f403051138e460122888c03105ce072a887c26b033d30662e0802d03ae2f145ad8bcb0342090460c80529eeb15cc2294c19805a306418681a09833017456a8c189edb1b3436985910a961bc435f4f679eda10e421d8f669edb3dd421b8f6ca21b152c368510b8da2193a870c205040e083c106823b01991c0e10887028c0711bc3018203041a1892381c203040a1c0c87051098bd20e2c1c08b1aa20f141c882c5030785440e2f4838306f62c6a880c38b20a543fe35c86bf0c521b4a871c07f0bd243540d1819f040a0d5487150fd8afe43ee1c386eca1f301fc2f490ef213943de308861b04ce189287ac57102122e7627d8b9ca1e70eec2bc83c309f20422877c3c5083a0f0428085730a8e11b40844d3b8ae234ea870c21118f2432487081a29973145465c50e186aa4382876c5e30405439e19e815aa1c717a4598820306fa438613180cca1bb155c54350d78aa62a1a86ac1a30616067a0efc1df034143261088c790616068a611c035184543060618048a17f11e431150bd83ae42ce0cf835d034142c626f8122a14700d41f3509d80fe106a846c5150919422e2358450a0eb19c433c905b89fa1a3282bc57f0ddd1ca63918728a0a715fc83a5051862204720edc02d03b6070a81cc5c720a53fb61b280cc9fab14a46624fcf846a09c413681c7001e080a69ec5e30b82186a69dc4fb082934e621c84068fdf1fc43f74d2d8b8e00d40e38d2d040d34de21483ef021134b6101837b1a3b0c146854b318bd22cc2685c26906ae033267bc30501991cfe39f87c8997706440c7802d19752f9e0c5818f17cd33760c5818d066e055265dc1d700b931de0c6818f18ed1e8e2e187a2994301bc3894c69831606340aa4c3d831a063c0814c258c72125a301c46f0c06415a611c5c707c52fde23c862097bb00ac3a54bcf8b5e00bc1f8871707860f941f1842f08d62d7e27c8b398af2042259bc5bd0dbe19ba59ac52908392c7e31b828c95a30a941444abd89fa1a2a542c4d70c62125a541c3130d1927ee1b682f1213127e62a2808d02ca1b0c36249d785f619ea12cc2590c391ffe2bd83870cd61bb23edc3650da11ef62858315027d1e9627d850902451e8e01984df07cd1e36285868c8f0b04ec1fc805e8e8314a431a84988e6318bc828470380ee080c1be82048e0315242a784988dff02b4054826b01b9014e0298fd48dfb014c5fb45ad80a630f20b8c05302e1147e029851e8657014c195441580a62d7a1ddc0530fb50ede029908a875b014c85142bf80a61e9215ec0532161045e029908c8213014c2d640cd80a60eea064c2bf074e0af2029c0531846033402985e50dfe1bf455e40539a7a014c084811719ba0c7467b862d1a71014e08485b50e061bf402980c90c2608940668b1f086642f408b8cdd1a1601bc01381f70ed63f741e88c250e8234e21d2c027079903261d683a5022e042469c862d067e0edc0648d3d0e021bf466e8cf7063a1052379c50f0866107a1dbc109150a0eda348c7590f190ede69b87bd1a79045e08485b5019a0edc1d2811700fe1bcc3488731049641ea398c6911a7a045c37981091a6e2a145414691822e00d4066807f0e6204260668053021206ee0cb905a8213033402987030dfa04242f086130b76065485f41099a6e33741188691021234dc69e83b7074a06ec18c828f05c209144eb85cb0f0906ee34881091a7a33743d181f70ed63f4c0dd80cd033200c487541bb9a6e0edc1d282451976275c0dd8d3b0dae3f5c2ec80c88f4701bc66e41f1980a07c2348c1091a6e) (q (ReplayFast.packedGroup 6 0x49be0348de2a4db1ec43e486f295a3179c56847c780e21f1a2d4c6f50b51483603b920ca0b3065c82c4b5b805a2d6a59ac5e51669453e8a783c4a3ab17048ea526b8c6246aa8edc5e723b547f603e91fca3cf01f48f351a38b86468a5f3c03117cd31c60c7818d020631c2934c15d0712092a933c16902a9499605f850f24c70c640ba815ca4c3149420f525f847a17040e3446183261182301c6030c2508de11b80cca4bb09a41b2821e8e0701dc381520b80ee482a8cfc197233d496e1648764a41b179c90652598556077a92bc1270241495621990208ec31eb43d88ffb20621d84928901ca03f00a4244901f079d47f62f291fca3cf17948f34bed897e2fb424487c10f923f4c3c092510ec1494e928828281e706140795251852209e40d09005839a4022079c18701e52fb625f9005203907c65f6829105021de43bd8fd30eda07c40d64bed8342068c0e6820917da06b2927ceb70bd23b82926c1a10346075488c524b84e2188a924c5e122ed467e3139058a0af189c7fd88110502415c34c4ad1a33e2d6216fc2df15a1491e13780dca48b15ec3755243860a0bb2920c38d0de12f7e3148bdea47f018c02f826f03c548f63879002a4770b248015239804a328252cc02114b11cde39b827e8fcf13dc3f351ff8b8647fa91bc23103ed202e060880aa46b145418e8ae08f9f1f3c261523380e6101a81ac025063a01bc81a52318a2a454e0389152a45f09ac8e5522d8ec606ba915c57b0ddd3ede1648fb69563177c55846d580de1b52914cab50ec1489e2a792258aa61bfa911c5e5083d2f561078bd496b732ec5ad5221a232068a696c23d0bc634b290fc40b105d486611787110ec61dc490c506f8bca41ba90ec283044a0c6458d521188661e8a905d20b2421486e117921983e630140d652178422068a8c5c64d2316192a90ac63717bd2d6e85e8b5b03ae2f140e481a104c20e0c89680cca42744b402952118bc61c0a907c3810de14836381920b842244f2904c2b103452af63278649061e2af2903c2091789415e36082910c9d1b5601286d48c1f0e2c3079056a06b40d481b520586aa0aea901c2c3207148061d0821aa3ff136422483e6a3fb14bc20e519fa20214bc8cf46d58e221b526a3c2311a8d47ee1c18242a3c71d8c3bf91e3036146768ce81b0a3f313241f251f7839e06b28fac3090d191f1e21b87c686670ccc1035033863a07da201d033080547ce3dc8ffea3e31b7c35f4777885244da2fdc5fb0cf11cde39b8776a3df017456a8062a3db09b431251e587d247928f5c0690e212fc65f881aea3d31cac05d505d804e41741e651e78a5e107a8f2c0c100c1478e8ce82828dab1dc439745fb8daa17ea810d0210911434e28790d2a3c312fc1e751df839a01728eec1cf1d391cfe39f80f6a3b70ce410251d984ca03328ebc6250c29475611e81caa3a712fc1e851d18972428a8e7c3e90866308a8e6c26d04e602aa8e5c35d0435472615c835f0205471e187868c847308e40e251c586aa1c628e1c30d0205167e0c1859ea3830b9486d5005a00a12228dfc38300a546f61bd80cca3770dec1be9038a37300c40988133022607240e5826303d52ce620f91571671414601882d720a207228dbc37d039546d60c7818d020146ce13280dca36305bc06651af889a15cc2bc81e6a35b0b8414551ab85c60a2a8d4c5470a9e10725afc5030d09012e093804a8de70f44379848c966b14a459a8b5f083d469e28781e6a34b0cdc14651a389be468601983e4a33f0cf435f519d86320894103519b84ce090a8ccc7c509152cee0388b3a8b3f1bd42cf512980e244a25dbc06f176d16a60c185a8979b150c5e6417180ea05c28b7c07922dd34862df8d20983332ec60c49fb868627ea69bc3ed1a6d34b66969038a1df43bc20d4c0180e2300237ed1790df91fe627a87f88fcf061c3f3512788d646220fec35703f927e6182912693db01cc4f647318bbe1cc21a8c35113f1108e22c8422a303190c8c05197896a0f0a0f3c639093507960f383af03c945062ef9140a24313dc890514380f2450a59ac5e516692cde3178b3695a318b45684d3d847a34f28cac0290359309e19b8c26a0f701ec83d47d38a8a1f4a8c6c5e9231946160189184a2cb0d8c8b251638a06458a38fc0330e3d428e2e390a2a2a30e348a84d318b8e34c266ec07b19b92a0e2838a82a3270c543c640df80f6037a3edc5550fb52c6e2f48b1aa057142481551918c720a3256dc55915b540ee0c9903aa31f11c406d518d80fe10728c5c3650aa21b42835c19520d5462623683c0953310ec54c51878b8200c411c81ca8fdb1fb43af51858b8a0bac0e551838c660b94145518186c20c3c367859b0d1945fe1308242a2fb098c1c181b3048544c61d783a922611ace2d78427078211b420d41fd8d6607f419f517b897e058a829c6bd0d7218bc82949cf939e021c5255179831606340ac47958f2a20828bbc5bd08c1197e36b865e88ab11542024aaf887208c455745a58ade16928bac6610d1527fe04080ce8cd718cc147866b13fd1e263cc8789059d45ce3ef91718fa21302382c71b0e0945be21590ef0fed1c268ae80290f620f321e5c43507860f141f484210e120f2a111c26104452e6e2a48b9a864b0c94146432386460a32397c06f0e5d28d60c281890306266c02b8a34a2db) (ReplayFast.packedGroup 6 0x286c827804f033a287a1ccc187009a060c1cb807510ae00521cbc1890306061c0268991011e07b41cb8a1706c629321cbc1890306061c026899110ae023c0f68397009e42ec50d917d14290e5e104819f1939044e54390dd0aa60f12026c1310099015e1c191d8809b0e5c02b804d14760e641df81130306154c54383a906c629dc539918f14ea0f841e48d06877f0e5c02b83c287330e5c02b8a3b07320d7c1df92c687330e5c02a8398877f43742a983be873308240ce8c9c872f28ec089808f0312060c01b802b0b1626c42a683a906b20d9c4d989bf030606241c1883503da16341cc8397072a05244de917d04861a544d681a503a21d9c3624149829200522a6c183031226ec543854d0aa626f44dc84951441162e0158a3b011e060c0c48113137620d42c683950b1642ec4d981ef146626bc0a48363137a2a1c2a98559137226fc24186950a2e1f5440a86c4947700ac03a8a33060e28ec51e816f0302034415e80cd0706060c047807517ba22840f7889c947b060c44d8bdc947706240c1809f106a2f72519c189030620d400a48a191420052510c4831a51287e1168c84942b07bc50c49f980ba0c14078473b8056017239bc4770142155c21847278606077a047c08f097b00ac2e9421188fa4a9a07ac077042207fa079c20d013707740cf408f8312060c04d8cd70056023c24e80f30226042c1e183e900ae28d441a89bb002a120c0a489bc81e73394047849d01e6041415a8c8881e7026c66b808f093a061c0c2818107860f141fb83f901e6046407a8a0f090628442bb841481eb06042ab817b021103ce0c381850312060c500899122ca01640cf8c888133009439e922c811f322404d8cd719ca061c0c281810586284c66680e5011e0a4415a827f097a31ca047c09b19ae06046728a13199a039404c89f90326316c07a802b030a062483981a305da08241c18385070e0054033873718e6006c079808f0e4e1cea39bcca7013203d40158187030604c439b8a1915b208cc66f4a138c5a0a949514099813233340cc8bdc8133060404c82d705ce32240eb9119033d026604d8cd701ca00ac0c2818903060b0c6538a13021632240c98015004a2fc404a80991335284e07a8ca70136335c072827700560b0c39b80251912064c5c58bf08e6f061c0c48183132201741c2924281eb339404d8cd705860b9417582db05d233340728181194e03d463981310e6e322239ec02523d503c61b180cd04d203c239bc2b52076068408091190d2709a482f40f5830e06140c08c890d2603cc07a801b0522488462d4693830e06140c081890e721cf47e9877f04fe0a0c14892510342068c66781dd2232468c82f8059142914762a984b6897b1dfc39e80f481e309ac02e409d8b8e2d6a04dc09b0a3a33340c281890056027463980e11912064c8398015194e068c033820914261d2c62d8025097a023a04ec09b026212a4082409b8a3a333416182910d2631cc0708187030a0624015873701ea03c424e801b1912316c0c983c50786005404e809b012e067c50ac05b131d284e00d8c8918b6064c5ee4693830e06140c1803702621a4c07f8855140230dc08c814d029e3f8c5038a1119d62b8c34a8a128d27147409883032036040c675835f0206406c0c38183150a00ac3498195251a215a349c16d030e060c00a90bb0282052450d8a1f102e1a543678a208a3b14740cc8693232246f440b8ce48d2714741538ce48a3b06648df828517ba14740f391db2529147616e82e5050a18e40c381850a4214742968ceb0dda4b1c51981190216125c5038a1515c61a4c5094a33850a18e40c381850306280451e8a3302261a4c24b8ae314754b1e1af8a86a3b704640ac835f21ad46fe8c8802b0332061c0c281830fba42ec0a681531402044c0f3410f821e00528dec1850312060c0a9814b02a20054080804d133530de80a8c36a09f0c0c8de47fb845e06b232ec30323b646fc82742d58ff63f4c7ee8029097e0b2432e8d2485370b5414d828aa58b09048884221805604c411052c385d600c40e44bf18346067c14881cd17e14b06316828ca57f46b417085b103910b4e95891910342068c16982dd1a1508fe2f386be846f08fc11b4fcf8bc617047e78612a57300c408e50e180fe17a487052958c7212628d4d1a925294ab603f85e90405460e54284d705ca460c88f916d02410b46168803120a24ae495652bd8f664aee3f58c6ca5730b4c186811ca56f189430b52b5870a0a3a959c20f053e068a952c1d325494aae1a192aaa56318e414552af8c660a3a956c5b105154aae17b8798a55300c417081c2a54f09cc06d52a5841a067a951cd1d05194a863158498a53f0e0c13380cca53b18a432786490a0e0c3c345529b8066132c09f811ca53318ac2538496a52f16c42d7841d0932126c2a7929589f22ce283bc3eb20ed4a4e2a384f90ae20422948c64906c20ada93fd27f07854a3e341850b0246047c946c38505d94a2e32586490cea0d7c18180ff056d4a2628583150d154a1e0ca81931d354a1619f837f02ad4a0e69d84290776107a940c57b0d7d49fe1e28d3b093149f62b98108a4f705542bb815a971f06545c7527980d248f2934c26124d149de11682331e6d2a8e82a8aa2a4eb0a4456f52738b02114a568cad123cd49c615a81a0a43b1d8c3bf921d0361))))) (q (q (q (ReplayFast.packedGroup 6 0x45dc503824b136a106c1018c41084a0f0c0d0849d24e919b631382770316063c08e811f0cda263c4d789c7037628324c7c98f031e063407080e5145231f24c7d1390d4a263c51887310326325a518ccb7031e062c08f84b9023a0b0c54c8d2e931f062c0c7811d023e12e416191390b5616844c7807500fa01ec032843107820fa41e2849d1462407c14881a3190d26d61da83a3049626d2539c3b1076a07a461a8c4504662a4c59e8b48949b10ec6224a3d804e408239dc73b227d28be345864c8e77169c2cc83b103160e8c0c784e105da00c408f46a59a1234ac13b818b031e00cc808811d023e0b0c25c86a50e75263e0c5818d131d1cee0ca818b031a1d2c39d898f82aa055c18c90d28e7716ac2d0807d08620f12352c18f031600cc08f84b9023a0b0c13b90110e76171c0ca898f1a5603942d383b1031a1274518848905221f243c08283063245e40aa89c70c5242a4352868b0c95263e69580e5031606340c7898f020646d424e82911462003c51e84b902420b0c13f877f201e28bc2454a3d81ca062c0c684890f921e046108280946303940c5818f023a047c16184b918fd263e6408d2b01ca09dc0c5818f146232946888b8100664044635811d023e32ec00d82c3097231244c784890f921e04141831922f2143c632801f22bd263e0c8818d031e03b407780c3131d28c669580e50b4e16640c8818b031a16ac0c78d110066047408f82c3097209fc3bf900f091a143c0ab817113a2019c6358c49002e2ff250cccfd0501271e03d89af831606341d583a314320cfc03e815483f306440c7805d00be07341f481f89337006c38945d18322062c2e88a31133602344d780b7138d266e0c8818b031a267405b899a9463062c0c680890166021c51845d19476021c2e84a3b832206344e5808d134528de30286788fc730fc51b8d008e7700d40c5818f09be047a032c06517ce07f2358c439046231b20fec7e300ca1cec0c5818d074605540ab81fd0d6128e62d385ab07f60f0c2538d10946f169c2cc85ab078e0fac22683fb136928d6392870694670cec2969178945708b46704a1b9436340421c8d0c943710dc21d8d1e941f1dcc397406580ca1f8e0078a0f03260eac1da90668e77285c50c40658fc60194659822d227608240f987e300ca32cc1168a1b1a021dac7e99195039a1cec0e78c3e8e7706440c7873a8fc7286c2d58a0f0326169c515806504121f8c28789ed063231a2517c50f02ad28ae2108a2a8fc7062c0c681568ba3062c0c68a51016228da032ca1b0b3216ac22683a322fe0ec40c8818b031a0eac1da818f19aa32ac66884370fc6266450f80a90842174460090d907d212e43d98fd302420b0c80481cd0086019461c4a2ba02e0f023f1c18b07560ed40c787e3043e06440c6818f015210842e883e9007e30e4510c02b00bd287e1d583b5043d286e50783ab076a2e0410f49d39652274c0598a78943316641d585a107460cfc2989178942f062c0c683ab0746134c5154a1587620eac1da83a320f928462d385ab07f5283e1da83ab043528362cc818b031a16840ab8155067a14c2505c195168910961d583b50849282621d83d0940f16642d583dd0b7a114a4dac191031626d24f5c22d232926d653d89eb13aa02dc4da49eb8322062c4f546b18d62169c2cc818b031a063c018906b09a644e469f4a0594062f1c8128108940712bc2598108940300cc858413d827a04124fcc559150d26fe18989bd84d207a24ddd1071506471c0d049b98c5a34524d9c54f096d26c60ea8299034126b60d081a303a63fb24cbd1070d15264e2818be0932316c40dc828a902b162c0e58389019907760ee910f00c91d9e31c837f25691cce0d08d0b03451c9e17191c524d51a562ba81e68b1b1714171858a8a371b34369851b0aa24a522c5c1c904c6072a2a6c6f115ca15ec0f343bf8c6646aa1ccc031257d04a60c182f30e6604a21cbc4f90aa20422193c38306fa0e7c1ce82c1056e18b414742118ad61bd412f85ef210106063778ab30dd9053e3519150812700ac08e408f864e2c7a027c3ff0a6a1e843eb8518809b013c02681850312060c049808f133628d402a8211145e176c51c40f180f20052049c08f009a060c0c2887917b9023e085804f809a06140c381831402046450788550312263c0158015009e280c135809501b6463c56a8477141a0f845048a0b079201f40a78cff07fe2842027c02b030e061402688550306280404780150312263c049847b01e2036c132804e81e306140c3804d10aa2f72049c02b030e0614026885503062804047801503da018c8be804f940a07bc0a68a06809b06041ac83a901e200ac049804d011e07b40c3804f22fa0e5a027c093009e47ba1cbc1410731060602683bf005603c40498385011e061c0c08143019a05040b7839704ca098c02e43bf8056024c02783af060a47ba1ccc16f072f0e5c00a40f18126013c0268385011e07b40c08363073200ac0784399875e1c9c10c409382160132027c04d021601341c28181009e03448d8808f009a013c0a18093013e00ac0c3816f002a3f2c1cbc85b03de21720b7c8630029013e015804d070a023c0f68187030206244fc805d132645f44ca81ef0286265a026c08f03da061c0c08189030601344c8839702de027c0688a17073200b48fd8a1903de) (ReplayFast.packedGroup 6 0xcc007812105ca0b0c5f3818d045a055418c8285236a1dcc25f8fcd189a31bc6418763002e038c39e429799b21d943af876d031606346088154823707f45f3817318ca143c2d385990316063c08d82c3024244fc08e809309be007489a8297196e316461a8017059e1eb43d8900d0e26038c6068c70859f32bc00e83cf141232fa14bc1fd02e6063c2d385990316046c161913f0126048426f811d003a18cc1478319052e30e461d82cf07a20f3c52642cf8f561db481b429783fa2f9c0b9818f0b4e16640c5811b058644fc049812109be0ed41d18243226a06442d5829719a2317c11680c3059e0fec4ea42cf83220ed41d18243031e26541d8804303d2270214bc11b052e0fac621429783fa0b0c0c785a70b32062c89f8633051e0c640b9811d226a00743298c65059e0fac14b42cf8f561db481b8c5c852f1eac82a87a70e4607e400b80c3008e012417e81a7017202f42b6837302ee1a44167411b83fa2f9c0b9818b031e046c1728a0101260a5a1e7c5e10b7a2f0a14bc5a70b560fec1da83a304860f0414b84090b7a0f3c50a8a2b197d0f3e0c8818b13a50a5e14b8bc2823705cc0c8818d0e9e287c0c785a70b32062c0fe913f076a0e8c5f3824302e606640c8818d079e31642008409082600543ee811b186a030c4d389cd011a27ba200cbe7033206440c58425081e00543ee811b186a10040618ad713e90f3e0c785a70b32062c0fe913f02e606641e790ea884b06440c5818d0ba226dc2128aef010a293a212c0b1016a2a021e7c3b5074607f45f3824302e606440c5818d006600ac08d83cf18ba30e420080c315ae269c4e689f5011a10244f744018322063452989db010a2bd21e7c191031606341168a5314fa276c57a80b3010a312c62f417383fa2f9c632850f0b32062c0c685a1076a0e8c0c7806502e614c486590db001e01d4161811f048612e41e78425093a100424e83b107560ed41d18487091a31d463b8c8a890f143c38f8491090d1c7e2468c7d18ee325a248c75d0f8110061da83a3048632dc6548c59090e1f0c3da8400884b143c2128cb7195212446384425987a0ed41d18243091a1092248c0e319d22e9a246cc650a1e00942468cd918ba038c00d90ce891b319428787650ec63fa48078ff1080e10cc2e88c6301c61232212cc650a1e0ec41d583b5074631d462887650ec63fa4200cff1080e10cc2e843cf9a32335465987650ec6403c246848701c6127461e8c7a82e7062c0fe8be70e3e05cc6808cb319aa0ed41d1818f04860f3c25c8401023a0b0c3b287630f5e310c1f4873b0fc510060fe80650e3e05cc1da83a317ce090c6598cd5045a0f3c24784b91a02143c0c8818d031e003c015913d187a30fc6308425018626544ce80eb13b10f3e0c5818f023e00ac3f141738e3e01940fe8be718ca143c1d8819103160eac2d583b50746063c0b98cd1195646bc1218437079e100435287b309723f747e98121023e0e94161802b201230e4020804313310f3e0c8818d084217440578c5c87731ecc3dc8fd30e2a1d9481b81a985860c6438c4173876a0e8c0fe8be7048601942cc83a30316460c51986ed0b561c7c8d78be718ca143c2d383b1032206340c781a902aa0c641e78121023e42243ee82c3003a12443b98437080e2b843d9822d07723f746638655079a05cc1f48cd30d111dce65787478ee640da248c1910f8e32bc62f8c3b045a030c4ed43cf8e3e062c0c685ab031e12e43e38caf004a40dc116876b0ee23f4c0d88fe905863fc404984210ba21bfc62f41a983161c7c5f3818f001e047c08e84b9091e0b0c1e183c507d2143c2d381910b56063c2108ff10f661ee41e783fb23be06a21e7c001001212420d4cfd31fba06a41e78cae892348e48948cae83fb33d40fcc7470056124465d81fd03f21c7c647474783fa07e438f8a38892307e413b83b103160e8c0c78491023d07f60fc82770762062c1d1818f03fa00ac049811f09ae0bb465d8c9e884b1f1c63d41fd83f207f438f8a1083fb07e438f85990b5610940c7818b001e047c08e82c304ee009c3a383fd089a10dc25c819100be01d403d83c303fa123c25491790632263c6178c51018628ec600498f8972038481682828e8f0f0c253807d1a451a9621b88191fc21002248c11d09ae0bb2212c1f904ee169c1d8818b031a0eac50b81570a561094248862b094e465c54282b7145d12461da827703f2285c0c5818d02ae14ac1d88197002a00c4015871f0b3216ac22685a70746063c1e183c10922123c09082ed20b2092c3528d350d1a26d450d83eb14e51a960c8818d0b5616848448430884b06440c685ab0b420f0482184308407174460041f98406109489c8cc30d4a0f1c2d3818b0b56063c3a383fb0056024c08f82c3097207e23a3c6a50406109489c865304ee330c2d383b1031a0eac1da818f0d1a1cec62481e907d6073c51f8a23157e13dc180867b10121d1c5d2812b153a039c15d473b8322063c510466d886a100a212c6a5078e09dc2d385990316063c39d42038d4a0f1c13b85a70b32062c0c7873b0d4a0f1c2d3818b031a16ac336800f005605540ab8203067a14bc03283fb227a45541e0420383160634336800f02ae143c0aa8319005644e435282770b3216844d7853107620ed400885e903d2169c1e385ab07f6003c31383a30b76)) (q (ReplayFast.packedGroup 6 0x22341e48888911703b4074888a8ea70d1c3a94c0d97ce1a0c1bf85b90022004c2db8199032e16cc1d3839f08f604241fd83e7078a15c42be857b0c823032610c57d0af6303635a90d097cf1a0c18a831306122f9a600c859034e21725f3c37f0022018c02e847b17ce04225fec347069e0d2c57b4be78022048c5f2c57d01252d260ca8199060a2d225f0c1950332490a5e7c177243e1b622b7c5690ade25e25e1c199032603e415b48f591ea15cc2c085790022049400881950026066408f830705da0dec0ae4ba786f640025cdc01302b928a60098199032e0df451448f5832a004c2db81970b6623d42b8857d0af62e6c5e78246973716cc2db88f50af6186c5cd8b45045a23bc21c84db1f3523d65cd8b450b7200442db85b307ce08b45e188ef08723e6c30d86e50aea3e7424d88f50a2a3e425cdcba71736065c0ca8247002616dc2d985710afa15ec5e7c61104ce090c1be815c9737065c0ca8b9b174d2f0e0cb81951737091c2db85b31736160c0bf8bb7a33618425d3cb45045a10dc4774ba593b60f0a5cdc011032a16dc0cc85b3023e2ca4092861b17170c1c5a4c38705d92d160cb81931d792cf6131824296730dfc00885b307ca399c2bc8b3588820422594c011032a066408f900702492c7e2dc80110b66133c1f3857309352bd60ca8193006e00f40f288ba95cb03bc076885495b316e40cc819301920c349484ad7832606540f24abf919a233c2eb88c09577004402f85b9032a064c0cb91cb04360e9c1b281e110a2250c32588d10082361a53ac95f079225021bfcab3096229d41bf85b90c9e2ace0c98ef48d871b0c0654aa3811a380a541c1971eb129e61b28193032e09b410d4a758aaa0f12526c0130326065c1ab8a77015209ac10d4701832a065c130824486ff29341bf8193178e37aa1bfca4d150606640c985b906fe29d4324830f14f216dc5518b9b06aa0adc08183190e020a440ca8ea50332064c7638eeb01ca0a043bf81311b06005c39e4aa394f2152454180131532056a54ec6c30fa52a660098199032e0d549424a838b720dfc5268a750c920c3c0cc819306be05b415b4a758332064c064816d0332064c52680c902060c3415c83550026427c0ad45598332065c7198e0f063a380a1bfca4d0332064c1b0855906fe03248e182b886ff152c009855914ea055c1bf815a94eb152c36483610ab229d2540c05b03c929f6042808711b129ee0c9819704da472a53cca4d078929de0c98197043929d60098199032e0cfc0ad4a738abe11640274a538026064c0cb80a9245e02b2526c59d0b2206640c987e313b6032251fc19903260ea41d782b69477446c8124a39832a064c0268c85039e30c251ac3a9075e0aea519c4a913e9094e01881950c620bac26b812504a6126a518c5c721464564110c5730211025600781310442025402e4a2f8ae6151c2508109076e42da516d18309ae0f540a881e6945739540708f0e9453055c1ac833e94470cdc1474a2181c61de43e08be4943f10e495e8406943704c408f427d859206c47fe827c942f40643fb849d24a9285631785df23e1284e2bc83c108d61232508c2c32109283631584a713e9281e27c84e0940b00941168bb693eb27d424b4743878a0f0c210874285a711b423c914080cb01941694a0380ca284a4fac06524fd27be032921280af019402b423780ca08da4edc065140526b603289ac872f01941cb49d980ca4a7a4eac0651409274e03291a8939b019459c49c780ca4a5a4dbc06521c11976032865c936b019494949af80ca413a399c0650e6526760329282902b019440a499980ca49324cac0651a591c0e0328702931f019459a47e380ca45823b9c06522dd1d760328cf68e77019488c471f80ca4492208c06508211a960328d3a8d2301948a745d180ca34722d6c0651a1516ae03290f48b4f01945e745a180ca43ca2ccc06521c515b603290f88a3f019469b449180ca43ba029c06500a5123603285ac890f019428f432b80ca0caa20ac06508290eee03283ba884b019451643b780ca0eda209c06521850afe03282be822f019408b410980ca0422066c0650199103e1f684270781100686d863706760b0c65886be87ab0b9495743d180e210dc1dac02717110ec608f8307027d0e8e03283f109aa0f841f285b107460f0c7ec870108d6128493e43ab8b8619ba1d1c3d507810bf6007805e859f1454202429798520a3a101c5e104050a163888fde840701f420d41fd95461c2a0fcc23d21d906460138710831f12a424b418d8c6e0ce4147418b80e21a920b9ca35009101960fe8cdd00c905c60198aba823700ac55d40658236169c2cc818b0b5605c4032818d07620eac1da83a318a901960c68c8b076a06341d8806502e607841d182430322321c619822d0186073c4e04173831a07e45f38c8c80cb0a140c6817300ca07e42cc83b10322062c2d583b5031e00ac04989d1023e017422684b922fa078c5f3820319d90a160c68173192506360b980650346067c08d917903f2062c0c7818d023a0a1467a418d87620ed4018901282e7046c0c5818d00fa055a08dc1730a5607f45f3818b031e046c25c8121023e0b940198297196e331c25f8cae852f063c0c581fd023612e408f8033001e048417282c302e60a5c89a82cf19ce12fc66842cf831e062c25c811f0056) (ReplayFast.packedGroup 6 0x4fa39ac1870a7e03ac39a4c718a8a0d4c0b24c6f873a0ea41244c6b8ae61142634c38b0dd9319625283c498c70b245fd4a0386f616b24dcca031371318618980cc98bf423c0398ff898bb088c5ac821c98b718ac255849698b306142a290830fa5315637792490dd931462c7875101953126320868c988b195436c46898c821a22537cc4514de298c2998a6694df14d429d8a6e988b14fc2a1853917d113be27789d69887120c2ae9172985b11cc08447378782018488e873690371984616420b8416206a61bc07d18cd0eb623583ac986b072c1c4839d0b1644b4606828f0c5a072408e812509fe30d416081d7027d30d615191b8981b0d541be80cc9323068c0d08287132246dc2d64c01806a171c69081ca97cf00d42e381c717b606840cf89ef870627ba4cac07b13292f8e250810895eb17a48f38b590a5e0cf482949b7a54a033419889b68b3f17842158490861310d41178ae0859701cc165412d87520e7410281ff0bc6092a020c3090b6616e409680410b3e164c2bf85790cf21a12510c65b11e5256e283892988da04222cfc04106fe441c8938108862b30ec2cf883080830dfc0088309062a0104494810909fa048a494c309062a215a490c5b70b661ba4308491d84ba095446f486591de25742f889628e8b16dc009841f0332256c3a28f6690af004408e857d02451a06600886084bf13641f3404184be0c3c18a86810082217c57a8043107a11ec4814681862a0c4c510816f8022017423d806280831a04020847b062a0c24189825f10ae168c0968011032a004c0cc8193032e0e9c1cf868523ba0b4c13c833f108200f40b740418d020c54184831304be215c2d1812d032a06640c983a7073e1a148ee82790332065c0208043187624a423e9141067d010600880130332065c432816f00820cfc418847d22811a0618a83090626097c42b81950326065c1d7839f048a1a04753891d12422f8c42e88650be60104438847d10612f8e0218c3b11d611f42f9893e924321a4021893a923b065c9438193032a3a9c23d823110ba00f441d485790c230d401e847b107d1a0660081a7008600f4475847b1075097e096825f0d0a0c2418a84fd1861097e12f8313062a04b4008819306121a0442b891d08e201746c348578d020c4c1bf8011002606640cb8315074e0e7c42b8be300c611ec08489210d020dfc42b831500220c4c5f1806308f6042418485b90b66137433c4be384be288609681931b0d27fe23b893388f60f0242bc3130d020dfc1848315075e0e7c618866114420bbc2be81090f1311d4278c47907810bbe008811c84bf0c4c18a8859030e0c3c45d8309117a0bbc1d383af073e24cc42b88c513fe194c278847b08e611e441b88c3119a097c37d8a210cc223242758be3117e09e41b683430f112f8e0cc8197067e1abc3478a731195288641b88c5032a16dc0cb90cd048a02d445c44f190b2230401f84f1106d27fe883812d0d0924ce883812d0d0a0c541848313220e0dfc084803710b20e9c1d7839f126613641fd88c1007e037441b493386fe04242dc80130332065c2d9867912431b842ba858321a1215e238846d106e1a0e01f88c0825b04b43418309062a215c48ec37f002204242c0811c90af449c09644f188ee0f0210cc93b08f6211a096c193032e0c541d383af025a0864278459f8082219210cc315025a2f8c418821910ce0c4c42c830f061221845f3867f0b7200440ca81930b66167c32783bd07c621940208c0d186d167e1898315025a2164187885f04122f8c418830910c22f9c33f8013074e1904082886b0b3e029c42b8c211899215e43488610022065400981990326477413c816f028602cc42b48c7839e38ea2cfc37f03262a1c42a8ae5010a372210cc3151062064c0cb83a7075e0864278c21b10b5086621080130326082404480ab1bd504b65f18be70cfe1a0c0ca81990326065c189830f06120bbc1d383af189204b445e88bb118a20dc22f891d043222dc1a4825709e2230c0448df91c1e0b2471844f186fe00442d9847302120fec1de83e7118e1a942be857b09e2232c44c88d30a66167a48ec313025a23145f18c4917ce1a0c1bf80110b662474461847302120fec1f3857d1f96226405b88b8923b004c0c98197074e0ebc2108920825b24740964921843602aa48ec1950326073c752412d97c60c3c18a90af02591d16490890d04f224ca096cbe70cfe1a0c0cc8313061e0c2417783a7073e2884320812d117a22ec4638c2101da3592096c193189a04b4610891d01da357a096cc4d06fe065441e8907188a242422f825b1ac213c4075812d11021d14543871b13fd28862dc864f094e2882610c19318863102510c195032631346108a211aed30861bf85b90022004c2db8199032e16cc1f386bb136a30840844c4d8332064c6bd4c4997c62f9c33f80110332064c2d9831307c60f0c25a8cd31892230461d8c41144235ea624cc49008600fc41b4c498b6600441f18c41186e28860c98d5f1afa36246c082c9097e0b545104c45832623fc621c2c91b1131060ca81931aed30fe29386bc987b231446083c9119130ee01e8043108530e62bd86b4986f06640c98d7b07d63b02606cd89059235da5f1cbe7075e2f8c6064c35917a010c48b4c338ae2055a618c0110245303660683c0985f15f42704c29910a))) (q (q (ReplayFast.packedGroup 6 0x1040e28add078503be2db85b321ee1882043c08701de071414483c2852b1bd41bb81b4852713b427a8a24851303bc6a78adc838b19045af40ef8b7a1882043c0870c7a1cc431040878c7a021c31380ee82cb361c0e78de0810f021c077c62507521b32043d1810c7a194c3208625177216ec1d0824f075209b413382731a7e06743108adb221a17b42fe9059249217fc0e286f5010e03bc5778af914862a245888377030a0d2c17b907e81df1bd45378653052a15840b2833f04ee0a2c33280ef149e298c4d08a6114ca0ddc0c4829281df06141a782cd01de270c562808505110b3637a8b2116de2db44ee8b6b06ee0a4e272845f216903be1a781850dea0bdc14987870f0613cc84c80cb06ee03bc5a041658726059214aca6f14ce2dc45638be905ea27c20b2cb6515562ec452d82f513c9021e0578a6f033a194c0b28087052a0bc41ff839313ce2d9c5da8a5d059a2ab21c9c6971df10bc670f808d0112267c34b8ee8852b0bc414a837106ee2cca14ac6f50dba209c14a904714be2da45dd89e901de059a178c9f714d62dd45668bf3059b0224178429590460b3414a89c5016a2a52166c9df016a2c9214acc9d2555021e37a8653010e292c5878b01151a2c640c283710ad62d8495540878ca6021c332829513922c2405a8aec852b15841b886972096209c41487d70f1614641ff8afb15162bc458282f7034e09e416640878ac21bd404383710d2e412c41387d70a32145c1ff8b1709062c52043cb0d13922bdc5208b0b09ca118c5fe808701de1ff20b2c0af14de0674329833f04ee4a541458665052a0e4c343856102ca291c5248a4509060ffc70e41658dea06140b28aeb15f62bfc57e837708b2139485a416586960594144874915e6208c1bb904a8d0f292c58e8b0106960a221c9c393139e0ffc7704393948a021c4e542959bd6023404489a5134e26a44d1848307fe3b7a144c0ef02ca1d243a6882320e20a541c982f720961b742b38aca838b0714332849514de0a245818b7316fa2de45bd89e114ae2ddc27284830aba06241a783ff1a36307a144c0af14de0a245648a6913e62c4c5f582f585ee03bc04287e885130bd41448a9b05ee2952144c2891c3e0ffc5368bf515a60bc607782f70fd10a2660180b513f907160e2828905160cfa144c687015e0a241788b85171a2e7c5838b95165e07bc17a83ff1bfd0bc605782f115922a3c55b8a9b05ea09e40f78dfa85e302bc53782f117662c4c5a1827903de3aba178c2f105ea29540d38de094ab29545a880ef0fd11a1e0578a9f16e62df45b18b2716ee0bd40d383ff1bed18f66a7868b0d0e166c31e85bb0c4a18841d485df0da1353e1d786248b2f1bd41b88597255534fe2aa86d08c870c3c32182b898e30de436c4a9d953a31c269dc41b0a46256a69cc4150a4626aa696c0310c720b84696828a9a6f179420b4d358036353a697c427021134b6606871887b328cc1ec85b921d534ae25392a0937f0ad481d9271137e19321c0c6750ce20e049154c0d8b16072c8968c0c9a5312940844d23a26226ba690c5b10c99097e2e1825e9a3f167491343a3805e0e8a68ec4a90785024e09880929a33109c4ed429b8f6e04c414d8be522460f0a4c8d06500620b8415189909a2b1414084459f80f2167a65dc1230f7a19d259ac4491669308e6988cbb184534466988a131845343625981049a17153c0844d0988e246ca683c4bf091134062ef91410c36099c8fd4cfd851633f41464cff854e4b041458cfd86320b0c3a34cf78b6207240d081c7037a067a67ac2a319db0a342e8828a99d7143c3e34ce782d2040216cc5c503aa0b640e24ce58532014a3bac5a30ee933863d78fe91675337e0388d388b1b01a400f80c323d21c1a1dfc17509720492041c08301790a6e319829b005a0efc2e282e30b1a0a3c60681ca8d5b16d42e183e70cf215fc1c086050d5927ee1a1827913f633763c8831e99b309541a4839a935f0d544d74c1f88c6307a66bc6a1210d33562b9846b0211334610680cd07020e2c1034ccf8af21232666c4db08860f82663c39d0752090a661c06f246d32fe21b83a4942b0cf4568852f142932ee2bc8c9287b3003c25490450b6a10741ec83c2933b14ac2158427085201f425484a102121264267c57d0b02452a24cc15d02ae0d6486e43d9877a126424a85b51339051e03e852b138e051c87584cf077a0f6424a44cf884e10a41e184a10212133c22183de828f109c2dc8b1f0936147c246410f8c5a066408292c10516041c0a3810e9937311c21d8c9b074932de13181e1073e090a659c26304860e7c0f449ef86060bb41ce82b8837f0cb414341bd837a06fc4f74bdb8b8e2f6a658c26f01ad32be0d190d504c6303252cc2c914b132ae2df900b218e0fbc26d810899530c440f44ca7a1aa08dc8764ca5845a073c81f4c9f80820b6c33a4c9787b62f62649c3c1078611ac4ed4c8f877a04c44e881dd08ee025c06d4c8d85864012645d11105ce0e2495c4c1d80563072644d1c90209321e1d483af05710fd626583f52341321603e852f21cd320e21991e6990312a480d4c7f8956406a4e9c1e713a64a5215fc28f050e16d415f820498fb0b8481c4c7b851a4514029465d8c6e01ec86d865d234931162b38c4498ef00ac8754c758dbe177c3094c73873e0e7407d8a8717ba) (ReplayFast.packedGroup 6 0x42423787e90ffa25e449c89870a7613941b786fb0e41021e2d9908705e2010400880870d961e32043c5b3210e01042dc86790ca61a3c12a808706f603343f488fd11a609bc0588852810f16cc84382f10432021c1bf85b9002216dc35f857312b60f94133c52f049909562d9908705e20864043826704a90bde1bf86d2810f16cc0438c7484cf15bc10c82f10b66421c329837f0022004c34783c707ca141c4ad8b1f0ae6055c08f87e912f223f41ba81770eae1f4426184e512de190412ec0fb096d09562d9908705e20864043837f002616dc1268255083a34ec1e042558ade060c10c8199032616cc84382f10512194c00981970d1e10240ab87e9122a23f44c382f706ea1bec0bb875919b2238c128c0a50439021e2378086843316cc84382f1008216e433c865306fe00442db868f04a21afc2c2835b023e142c084825504321fa412e421986f60334453889d04322264137879e84ab06540cb89d92282091a10cc8a7113a1e7c13982190bb622ba128c5b3002206640c9908705e20a242dc86790ca6065400985b7032e1a3c353826706d60e841c1861b04aa228445588b5114e227c44e85670bea162444c82510b2e336c1168cbc8b1301040ca819303c5095602081950326078c2b7819903260a2412a825d905e258a12ac1830dea31c44118589016e239445c886504ba095447b8a7911a916264968907118a23bc12892aa84cf0bc43538199032616cc8438289008216e433c8653032a065c34785890db2060c2b7879710ba1bd41bc8c711046340412386dd04ce0d9c066824f10ca02dc49692ab1189219647492ab117121764b1889706ce21744ec882e90bb258c0ca8197228202dc12388fc8f2f1b6417885b3210e0104347879712c6225c1b380cd04c620be05b88fc8f2f194c3f446d98332064c2d9908705e20a2402085b90cf2194c00880130d1e228445588b510f2229c44f83710ace0d9c36c80cd10461e5c44c826304de1e8644e879f816a20d23cbc24f0dea0dc451c92aa8b53142c0208c488b130bc435380130b0f057c0aa456b80821a32178c5b3210e16e4329837f002216dc34786b70d6a047c285879719aa1e7c0a587a10ad6161c2c4894312ee22cc4b084e707920bc4638458790f222342b58c29110a31c427382f08ad7161c2b545898f3e16cc008837f0b6e16e435a9087023e142c3cb8cd50ca61a3c2a287a1105e15ae2c485670ad616a449e482f8b66421c2db85b90d6a004408f850b0f2e0dfc66a87a10a8a06143cf86f50ca61a3c3e78c71104e43943e947cf9156229c22d88a28f43149c20a479f8b6600442db85b90d6a421c35b811f0a161e5c3298979116a26342b481830f41116e27383c908b61e7a3d0c6f706fe33544b18527029610540848897128a115c2a284e707921e7e3e7879e8f2f16e42db86b70d6a194c347879702961ff43d087e911c6225c1a8898c8ffb22944aa87e98ade0de45e747d790ca42942fa85f3130d16a64ac88a712c6139c2d44219818211c423d8219114602dc47547a1913622cc1a888788f1b1e3408f4797829629322a1c5410a8622523c5c6a317351e1e35086a302b91e1637d86f913051e0e1c5837d0d6d1da62bd920e8e9b0dec176405386fa014a3a4c8c71abd1ba644885db11091b7643f80b711110bbe0c484e705dd1b362938108825743a409546c9895218e44fa46ad8a420422343c3f90786141402f466b8ada109c21485ab0b422a92102c07b066e41ec63d8204854300cc0cc82e50c660f542e186ad0b750a7614e82a101991536296901b16ba0cec86d86471a921ae41c385df0cd6153220bc5e50a52105a340c66321f51996661823125761daa321c631093518f61e283c108da276a2fec5e90e05158615a8106852b16542f0829489db0cdc14344dd845a1cbc012903c88c700d42e381c688bf0b842c58c35019910f62929142873705a484443938c6e0ce414641af859206ba1a5c6c908610bf6221843d13b6324c28f83c485eb04c417e41d9897e408a09dc02d07f21e1409d80db03b2018a178c8290fa2130a177c4670f410b3621b9234836b1a840ad4087810e064c0cc81b505130d8432141b5810e06d402089930d16312408282890c410a5622390f685130dfc084801123fe437c1e14267920e227c05b88e4836b021c0da910700820dfc34581090dd218820dac087036a441c1338127051109c60c98c3b1abd099e1bf84fd021215e407740eb81d203ac48441c5824e0bba0dac087038a0dfc133850b2326042426e81b484cf021c0e28193032a01040e8801110b21894133827300ba09c433281b50d1a361c283831484e3004402e885900820dfc2dc8195032616cc83a86790d0219f46bb8109062a13641fd41d184e2078a0dac5b30b72071433c8653008219f4320862504e6099c0da883d10be239408580b1113d06d6312826704e606d447e885310ee042c05888b4836b1bd4312827104e6093c1bf81090ab60b0c53c8011052a235447988b911e220ec42e834909ca0bdc0c4810b027e227401b806106f20fa41cd81b50f2e1da426181d101662efa14ac6f50c4a09cc127837f0212156c53c83770512042c09f8037009a0b3417b82f106920a543ce8769105e0744119904a85e3226c0588838859b09cc138883701622262144c37f021200440bd811e838b)) (q (ReplayFast.packedGroup 6 0xdd6459818306fe254c29a8c4312da12dc31e8283072109ee02b8011024a06540cc8387023e0c1c17686630dbe0dac18f808700261a3c35086af1fc60dd4205858704f5102e2d18595082a11ac23a84770506102c3c2839508d222a441a853d03121f3a234c469127602cc4214469830611a447888ef0a7a116a234c0b70162211a1cac8b30723258405b88fa84f713040088125023e0c1c22b827b116625b444a898912a6060c2b4853b04521be43ef8913100a13ba13dc4c104f615a420588b108de11b445785d7114509ee0088125023e0c1c22b801304f611a41c88183072a22c444f852797a6275a260c4e909ca25aa205c5690aca229a1c8c6f708d2163c3ef871d0816201440f83911162275c44f439182ee0e4436244698a7a15044a443758b460dfc2dc80130332064c2d9815501f64a2c25b436b80ae00440ca81990ca604945c5811e84cb09941214341802206540c9923e863f11a40088c1500ae0e1c1bf8011032a0664176811f0dc24254084408780ae0dfc00881950332049408f8387060e0bb43708087063e0422043c057002204940ca8199070e047c18382ed0dbe021c1c3819503320bb43318195032607941a08bf7068711d41e04341919225d4190c5d912e508ae1158195033208b41188f10845706640cb9277250d021e02b8011024a0e1c0ca8199023e0c1c17686df050623cc50d866312ea22ac347808706d624c40cb928706ea06640c9822b12160adc1af834106c2223419089770f2a1f4a115c3750df2060c17d834306421e3c115879886d716e40c981970d46348c3258eba810f22ac02b8011024a0e1c0ca8199023e0c1c17686df050623cc1ba8a1b0cc625d40c9868f06d624c435186af1a4625dc4b8890b0a6e0d3417d808686d722ac18c81ef11ba0dac06680d5016221221b5c01306c60552141c195032e091a13dc155045316e40cc819306be0adc5cb82b88443004c1aa8bc302ad021e37b8183032a065c36288210f3a093c11480cd198e23ca02bc27b010e08844bc83790ade015c2dc80110b6e1a3c5948125023e23cc18383710d6e24c40f7817711ba1d6453c882d12e617c436d427b810e08844bc837904f60a0c2b780570b7200442db81970d1e4a1c164891f023e0c1c1b886b712620dac260890a86d706540cc830705da0e741b88931032627bc5e182b70c8e223407389650a7e1d4a110c27b00ae16e400885b706d611a408f830706e21afc1108fe30326065c75884bf1d6913061a184c08a2f23f432a88f8898305dc3c98320890724e432a893686d709ec02b8011032a06640c981971652049408f830706e20bb41ce83a104364a24241836b0caa24e40f788fc86d724dc0f788f8850709ec141836b097e06647f18f788907238c32a88e08813195432c892686ef262c32d892486d7015c2dc80110b6e06640c98125023e0c1c1b886bf04423b0218fc011063d0a0e0088283063f425408f428380ae2ca402b808711e60dfc2dc80110b6e02dc058895905062122178c50f1fcd0a0e23881090ae6120a13dc011024a015c13d80870d1e06540cc8011023e0c1c176839d06d60dc42b780130fd205dc0aa89390eaa2f0c3c8891506860c7a13dc0570022095413d4221802216cc110427b80ae16e417884970d1e021c13d8377050509ee008801301c2039474487e902aa24e408f827b01f22452141c05709823ea402b82f10b6e16e435f840906fe00440c985b300e6145c29388f50ace1d8c3bf827f05060a4478086d50c9a07bc7e68edb07ca256c1f3422187ca14241104567804a1c42293c057032a064c75545178a4e004c0c981550ace39340b48df1002e145a2b3c1930032145e6c483c507860fe420a44c18b6e16e429786be8813015c5a242f1802204942db85b905e21afc28786b706ee12740438057002206540cc868f023e0c1c28282ed0d120dac2b787e902ee25e44c5875709d220143e8840909810bc602b82f0898703ec0ab449f890e33121bbc01105860492110c37f002216cc8ac822107cd021e04388a9116a22ac2b380570b7200440ca80130b6e06640cb85b30d1e2ca4092811f113a0b0c183850506ee0dc435b86bf11421a2428788b10caa13a46228829100a1f4426084091e2a3cec11781ef1f0e226c53c86128813039424587c90f02275c13f408780ae16e400885b70812021c241c2550d7d11a600881248813015c2dc85b705e21ada1b8c19503321d32178c01104ab06540cc8219174e049210cc011023d021e45584e5116a0044009868f0d4e22841b8808711621954622882710521f2c40284ef113e047c24e8ad901ce03e443c853f093d021e00880572512047a02bc37f0b66194c843821900ae22ac04388a904aa15cc4ad83c284ab139445a85670d1e22b429984830a2e45c43ec408784320bc42d9908706fe004400986410a06021c32184b702ae03ec08f40878a060dfc2b98cd512b60f0202bc21905e216cc84380410b7219e432980110d1e021c08f850b00ae095420487e912dd102600885a9023d015e1bf85b90b6e1a3c22b81090ae61afc1ad805713b21fa44c3846910a509562d985b90cf2421c020808703060bc432985b70d1e095435f835b13b21fa44bc8981130e139429986fb188509562d990870022047c285856f03060864178865306fe1a3c353857319aa) (q (ReplayFast.packedGroup 6 0x15435091570b7206640c985b3063e19d414486a300821e2436f8057071a00448ac8195032e1a3c1b380cd049e091c126874506a21bec110826b030a0d4c7b3825106da0e540c481b514e602d447984e511e10e5641f827910810db6485883d120a24242728267831229ca128c193032e0942110c5b3063e1b7c3c480550b7219d402b8195032e091c1108267030a0f0a1a9c84703120db21a8c24d033225744918935121e09e47b3422180820e341b380cd13fe09d20c2c0410b46312202ac05700aa059e2dc85b708d101562d985b9063e19d43c486530026064c0cb868f00aa059c110821d010202a423d84710dd2061454e8977130a254c4b089430df6150c22d42218d1e0c7c3c485b30b7219d402a816723120882177c08d108909ee0c98dea84431a3c18f86df0f1216cc2dc867500aa059c00980ad002245642db81930836088423d853d04f620cc43e88891daa022421b8e1e84f716dc009841b0a7a02b40c9808d0a6e16dc009841b0a7a1a3c1a885b70026106c29e80ad0d1e0dac41c408d94fa023441c42218d1e16cc2dc831f0cea1e2402a83c102cf073402085b3002245642d1845708d611cc23b8061044224741ca84ef06a61bdc2a287d3103a207c872871b09e609ec0428167019e039c09f831484f7237417788da8443064c0cb821d0dd2020454e89850bb6250a02ac01304421abc2d985b9063e19d402087890dbe194c00885a30d1e0154235847308ee048c1958321014e09a4030827b01ce04fa190c5b3002245640c98197043a13bc1ca818506a61bdc2a2832111ba236c46b845b8aca116a1a9c35312c10c860428a9c80ab16e424d85b30022456422b8013032629340568055064221144a7894b12a6221c4a686fb14fa157476a8e2709763162190c013015a01542db91570b6600448ac8527049a004c05680550b6e455c23f8267118a21ec46583ff14fa387a133c01115ae016c09140558b6600448ac847b08e20c840918055196108862d985b9063e19d436f8057071a00448ac837f032a004c2db81970d1e1af4133847b08da11cc69d80a90a7a0dac41b822103dd0dae0cb8193043a14fc43e88891daa02241b5453f832e064c10e8a7d0a7e14de29b89608a7f065c0c9821d032a091c1a888db016a235229ec1970326004c054821d108a251c4438a7d0a6f3b541b5ce1f086a38b20f7c1970326087441d8841106620e40f78aa284cf0dac2d9801122b20c7c36f85b90b6e099c35e452790a220cc1a8883886d716cc2dc831f0cea01043c4865300220dac23b812306ea233446488c3118a230443d86fb0aca150c0c2845a86eb06540c9826f00aa07821b5c0110b660c7c3c481230b7219d4020819503261a3c1ba80610262078c00880610b6645641278269147e0dac0c4836d06a61bdc2778a9d0a8a1f4c04290e511ba0bbe46b856505dd13be0c98c291da90dd62d985b9063e19d402080110b4606540c9868f024604fc07381e504f50d4e0c9897706ea250a13dc87b11a20d4c13d44e78b7216cc64f432183262324462837511810c7e3c48057071a1654920831f075e16cc0ca85b7032e090c19044c1802204cc091830302091056008819503261052234c14502861af220ac31100be0792205c47d04c90e560c98849108e210c1bac3c91da90dae0cc8849107e211c4208843107a0f2413c8f6a836b24644a7892b06d624120a7c013029e06d21b6c91b12ba24b4483836b8df60da61b689fa863f06540cc8057071a0bb42ca92410b4600440098193032e048c18f847508fa11e430f81d100c20334195813f02d6056c05486a1043a0da48b683c4863f00440ca819900ae0e3417681231fc6168c3458595248216cc8ac8457032e1a3c3c2831f04ca0dac4c1884d09d206241ba9101048645fc4ae826311be159446685dd127e11cc4a78a73179a25ec0a2889086eb16dc2d9832086d709942d1868b032a16dc0c985b306d60e5430a846b08da0dd44a085db119e09a40f14395832a065c121917f04c6233c1ba84730723176c4a0437591c2213c0c989512172022476a8e31097e389a132c1950b6e065c2d9847104ca18521b5c5a30d1606540cc82ed0b6e064c2d985d90bae0dac32c8375157e078c131832086eb06542db81970b6611b42398615048645fc13188b7217220dc46180891c610dae0ca8193117a2a0448b4321a24e185218fc011024606540c9897512e60c8446481e500b6175c49e42fb858e1c1213dc7d30a8a1b0a12ec195032e2cf2110c263048902ce05987a083f711cc20d40b3816e02cc41d41c5838a21620c1c041032a064c0e880d5802211f423c8060819706540c981d0810f00442db85b30dce033430f80d50c2a11b4030405786d6004418f85a308ae021c02b837f0b7206542db81990d1e049408f8387060e0bb436f866304f6126c3c586bd06ea088437b864b019622b44be890d030615a427489d705f620240fd871d111e14f412e89668197168c22b8195032e14dc1ca80cb09d20e4423d8247109e02c447c40cb830614dc2ae86f706fe163c3ef8c430ea2201420589d7121212dc07380fb11020d4c065440b8a6e0dfc4b58911096e0d3407380fb0196224a1cac8b1113e13a41a68526872313a4273894086eb168c2ca84570b7216dc35e897f1312088437c84e90c960dd423582830729) (ReplayFast.packedGroup 6 0x16dc1bf83bb0afa13ec08484790b7206540cc8193032e16cc1568041051214cc15b839d06aa1adc2938cc70c2914ce02682ad021a11a60cc81930512010402683b308d2206a169c64702050ab6026837f0afa13ec08482d307ee0ab2169c179009a04342db801306fe0eec2be84fb021211cc20d847908ae06540c981970b661a3c51f82432396185405592c7011a0b4c1d9840909d21bc418084f70ca6137c33d853d1006150c87842d38b6616dc30a81850fae38b2156c04d0afa0dfc27d8109032e064c0cc82ad190e11cc8e5853319e6059c046827a855b05e4026837f0afa13ec0848473055a0acc63f80cd0a660b4c1f6912285a7065c0c9821d009a0dfc2be84fb021211e40ca82d3048e079413a453382d2294a234c199032619141448167020503ae23480eb1101149e33086f081a7034c46244e990ea2a7442a436d832a065c1c4824483130464026412b860204ac8904057806e010c01f88bb107a09bc84840559236239c2fa8926809b01341bf84e9021242542748057009a01540c4845302f20dfc084836d002206540cc812305da441c59b4189809a0dfc2748109002216cc88a41878312061c41844e386ce059a02ac04d06fe13a4084909500a910264c48a9d112505be0cb823304624a1a02ac05506da066402684e9032605bc064831f93b632220b7c01100ae149c091819506da06641c682ed0cc601548f385b3009a13a42dc81930fc619240c28cd70d460d9c15b8a1d06960f1202ac1950a4e0db40cc8057071a004409182ed0cc6013427485b902de06540cb852706da066402b838d0022048c17686df048e198c32985b307ce01341bf84e90212138c02a8501020a2fdc18f853312ae23c44b485f3081114ce0ca8197048e14cc43488ef01da10241188e5e8a67064c76c843b08110c7e3c2890b1222217c4848907121e0c040c3856508ba1cd44408145121a14cc62140558022015c2938123032a0db40cc838d05da198c2d983e703260c7c29b834103ca015455f45378022015c2938123032a0db40cc838d05da013436f86208a4f16cc026837f09d204242939107210d03ae23480eb10bd149e02b804d06fe13a4084836d09de13ce00881230f4a29fa277c19503324a32274c17b00ad0db6026805706fe0db42748509097513a61b6804d00ae0dfc53f84bb82f6042222dc315106e1a0c42c440983263bea1b6c3af009a189420483a700ae0dfc1b686d302cd0db61b6801108b60c0c091445b808210242dc864d08b602d4274445b809a015c1bf85010212160c1954409874e0104026805706fe16e4618830308b6160420484bb156513ae18a8d8689d3010455f44bb98620c0c02085b9030a192a234cae5111621aa22dcc3105b6013402b817b075e065c1cf81950b6e16cc121845b23ae1bc222dc04d06fe015c0208c3102f60c0c1d385b908130ecc0b786d287231f8c06443778fc619221b6c011060a048a0b7c7e30c9901363c4804c809f013c0e78ea6809b015c02683b306da168c0b7804118920f121b6c057009a168c0b7804108e60ecc62483c286d716e42db85ad04d21adc1b280cc86a3064c0cb839d240108860c98dec811b088404688d8865716e42db814502861afa141c5b30b6e0a0a0b7c04d0b6616dc0b78283a24e18420fdc95f0bb225720b7c057009a16cc2dc866f02de0cac13381fb224e0a0c3eb41fb8506449c0fd432b832a06641c2900083f716cc0089159032a004c2db81971ec23e6c797822d11e623bc1e4843711d607ec7d6426784ce0ddc4ba431f832625d453a8ed882df27fc2d985b9009a19bc02b801102de09440914267881225e432b891e84a30e145f0416f8b6616e4026866f0022456400985b702de07bc23684730c22106c128826711a6233446488c50caa17bc7cd84371f59099e026816f03de11b412885b30b7219bc0c98267130e25cc42688710caa00f46c44267809a05bc0f7846d0bb209462db85b30c22262c4c1884f10e6233c4af803d0bde013a0f7cabf016b01541c8898280ab17642ee893e809f064c6c2404d83de015c0b383670b6e004c0a291570f120c7c02a86630f0a1b7c1c685b30022456422b8195032e1a3c123810b049a139c066804d04d60944134832101a6013c4368873106221bc43384e904cd013e3c28187016a25d44a8897d09d6159402740b58bb2213405a88f68643257c4ae85d91189034e467883710b2230c46584f704cd01360f7805702ce0d9c1c6831f09ce033402680d305df10b485c404d83de015c0b38367071a0c7c27380cd00aa042c0a286630f121b7c329837f0d1e2a1c07385b70026455c2d9801122b209340ca8197048e1e141bf86d305de0134499827485df11cc8cb404d832a064c0f28037009a0bbc436887310d221bc190886685df1f9c4ba895f05de2542190c4e914e50bbe4be84eb14e50616009818483df0bbc0c98197043a0bbc4ff80550f120c7c02b85b3002245640f7846b08e60c7c4ff82ef0ca6004c3478185064107be36f838d032a004c0cb868f078211b41fb82db06a20914195815b0d4207ba1a8c195032607940cb824704e90236110808d10f907be2db8013083614f41b581ee830b1a840c242ef93fe004c21680a8830b1a8c0ad40558026015435086a3030a056a110c221010a0bba110c8330112221a0c2c5b70026)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x11045aa811d0622062406684d315660d6429686fc8313015c00980ab15660dfc1d48189036b31fc5434189807e004c2694187877642da0c2c6af02ad059e1cf81e282cb0c140f1414f9f960742097c5790af6184206ac01100c20354132412b9d7208b475340a38da61e0a04fc04d0b7216dc2b8928080af00fc026837f002629dc02b809f014613ec23d812a814729dc02b80a30781034e0cc80d2825730cc08440d39ece08ac47740b782de013c46280b71131015e0268b9d00ad033e47588f90bba22e202bc35100ae1c0405a803f016102d6026837f077615e4043d0b70211015e0438a79032a16dc0cb85b306a245fc02b8612810f29dc1bf80130326065c0978109010e11d48e68ce2816706540cb824701a6013a043c37f025e042453b8081007e013400881950b6e065c2d9868f06a2021c052812b08d645fc30a80b30082149c1b587d700c2013c4688a9d10f502ce0ca8193016a09a420a81e2810f29dc0978351007e01340098193032e02a41b1821b04d20984043814f0a4e033c059837f016a0eec0fd4087807e0044009819314ee04bc0cb80a906c6086c1308269075e0d441bf8109032a16dc0cc85b30c2631d404382ed023a058609f815181f60f12095c04d09f604aa0a7c5b90b6e112c35a412f809a16e42db8571187104ae026837f0b7216dc23986a518720422074c1e503dd02c605988a7108e02c447740d3816605bc477404f832a064c02740b5816a033e44c8837016222e202bc03f00261e1a021c145015900fe026803f09f615f42d1848c807f00fc026857d06fe27fc084403f809a043401f804300ae06640c980ff0192191c0b3405781a60f0a021c03f01a601341bf85b900860d9c19580572036033c32686d2819f0e342be84fd0a4e198459c8c2e80af00fc021836705ee013401f857d00860e5c195838d02860d9c069818906fe190402b9197150d015e1b3801100be061c0ca801303261a3c06780ab08ea1e140f28317019a093c02b40cf830e064c0cb8a7904361e14127826900af02d445e88bb06d222fa021c167007f034c026857d0b72004c01f80a9014e010c06780e90c9e015c1368d4280af03ac080805681d301341bf84f9085a0422067c043002600fc05380a90102034c0c4804d0afa064c0cb8a7906ca086c1278269019e10b41cb40cf8202004402f8195032603ac3a48859117a2334460883705260bcc232812e8087004c01f80a70152034c1bf81990326010c360828915762e8c1698a3e808729ec040804d0afa0dfc0ca85b70326065c2d9868f00860ecc1c6808509f2042423591cb22fe28fc30a80e7248213a4204865309ee04aa042c5b90332064c08186490191015e02b804120b5015e008805f032a064c56b8749157d00fe00880d300be06540c9803f1062215402b8085029e0c540f2885880af00fc0c98197043a216a01fc0d302ca010c080804d09fa004402f8189007e015c1d9856b0c8203ac0ca8193032e08740f28271116d015e02684fd008245d2021c04d09fa01042be8199032611a40648289056e19141d9839d203619842938b3909c100fe2be837f09fa042422b80410022017c0c3803f120623fc440883d00ae0bcc0428c2b019d00fe020801100be010c01f8885010a210a01fc57d06fe13f40848209011a11ac23a834905f2040422b8187036a13d4074803f010a31346208c211112224416382c90cc2084444b40e9869220cc426884701d21bec110839502a2212c29c855f18a1010e1a482f90202004402f8195032606140da814f008600fc41b883303c203a41278160830b0d2417c8195122e221442180e904ae058662982211b960b1c0b041658022034c02f818902ca2b5c0c242218332064c71f41b590c220fc44188ff01d21fe20c2c01100be061c0c98197119e22f44608859106e21ec37c8301007e119c067821d116d033e0ca8199069e095c04280cf1a9a0bec6a841658022034c02f8193032e0c540a781650bba22144218085043a235a0b2c193032e213c4498085043a23820a7c1931a95034e156804d06da06d429985b706fe0eec2be84fb021211cc23c85b90326065c2d9821d011a034c30a82210fae06143258dee81a70db4026857d06fe13ec0848473036a065c0c9821d011a05e4156810d06a611e42998785077616e400881950b6e16cc3478247048645043088263029e1c7c069864b02c90db6026810d055a06d41b6837f09c6059c4fc84b50da50db61bf810509c62a1a1a9c533055a0134086837f0afa13ec08484730b720d4c350864b028a0dfc08083c5091e42821a9c1b50a660ab4026857d06fe13ec0848479077606242dc85b70b6619c430883b30d4e0db41d083a91eda193424783ed185d06d6009804d0afa0dfc27d810908e602ac054836301020ab4086818708f20eec0c485b70326065c2d9868f06a2086c12782610c2a0cac0a281430de206d41a984df0e8a157c1ff8535084614643ea87ba8a6716dc009837f009a0eec2be84fb021211cc23c8193032e16cc29980a901560d8c1a8821b04c21854293832a8a6701342db837f077615f427d810908e611e40ca8193032e16cc10e85330c220cac0468221048e1f5a299c041009a13ec8ba436d832e064c10e804d0afa0dfc27d810908e611e41dd85b70b6618441b687d704420cac04642ad809a) (ReplayFast.packedGroup 6 0xcfa042c36106be021231ec011032a066460d404d802206542db81970b66091c0268bb68c431ffc08e461f832a16dc0cb85b3048e331c7e589d90c2103b649780ed120103a600881950326017c074461d91de23cc1e488ea8c330dfc1e183c509f630b2069c5b70b66186c069409f80520fac814809e8bf708c414245f5804e474a2f9c07303ed17c633791f50cf10b2e01984d515860f8416585b107da15dc69484968bdf135401983b08bbb12b480c45db8e5202f22ecd14917910cae21f832a8baf0f041e28b5b0a020fea2d6c52b1fb62f222d4c5910b2612da2d2d09d076e46322cbc5b10b6a18521d8c3b1024915262a48473077a0fbc35684948b1f16c42b7868b074e0c3c885456f8b6234842b786488a9315242a784948b1b079c612852117c5162601783e08b0f1f6c3688361034515be1b086d086bb28d41ae821e8ad7065c8848c548ad3068c86a92048acf10ac03e82210931159601580628ac709a45c8455f877644722aec9ab0789156e3158abd0aaa33222a3c5410211151621683c08a870e7c1244541894a2f1a29fc25d091914f61f683c28a7333e43b48cca8a6f0fdc08444178a6a129420b8929078114d62148d2e890f1ffc8a8811c86df0fdc1e043458c6a042424384d109350b2e7ec84d50b62431a0bbc02500e208b416587650e8e18341a2876306de3fa43889233211e158c29a81770eb61d540728cdc8a6740c438a844a8a4f01f429589c68a370fc48cb45198ec6027a27bc01b002e357a27ac66721f5132614783550515111637682430c350f7e27b90f68407111461b820309ea11142df85e10a921494207851f021243dc1ef84c909ef31a437686150742350a14ac5750529080e222820289eb11148f344f1a016431c26d8c2c89d3365404f8f0689c708b404f44e183a6075406644d383a607544cc82b1019913161e189b3078111f61348c6088e30b2490e4469897e2062233c06f032108ae01a822a88cb03fc86b445d80e21c420a0c13100560bd4031826f03c60c2c0a0810088af0fa48d142a78c6e0a3c35e86b90bbe445a047c51b06c2023a087c2a7021d112e81b8c0f0ec911063ff90fd07cd108e013843b1a06330a20ac437000d1026164831d0e8d0ffe03e898e87e712fc93643e389521d0a1ecd2991a5612e467543b3807e1cc21cac17501250a26144828a8427084c03b812c86cb0d94111437d860a0c2c958437988ee03621b9c07524cd0db6037822d1fea1c1a1b5c43904622b821b4c023005235da1b1c5e521510d4e1f784c507c90d460e787fa869f00646bb434980323612195c44702110c5e6518bd8862b0fbc8fc4301862244ba17dc39f03d50be621591fc85ef480c84242f3a00608cc16185fa85a701cc81942c7839e3f5a156c64b0c9e140c834429380e208cc6054289981a0a3a13dc2eb157108ae2a3911b045509c601a85c704cb42ac1f8825d199e0f8a12ed1270d7504a61b9812884b3009493c40d3849a034a09dc5a30275095e00b858c849f083c668424580e2287a11ac06f1935043e25a810e845700d4518413d855204f2110c52b07b1086e0198ccc842301bc62341fb804630220dac5bf19f5062611a8fce830f0c1450141858b824b120b3c5832481053e0728bec80b311ec02c924681df005402f807920c502d62f487f6813f00848fb405783d607941829038809b0e241c1811c807f01345ce805701de13c402b80b5007e01341bf85b70b66042404f812f02ce02c41398622825f06540cb821081df015c05a804d06fe11d4084857b01dd015e05a8187029e015c01f804d06fe06542db81970b661a3c0c281090af604bc12388b9113a23bc47b87d711fa247422e85a51056186430e4185816a015c01f804d032a004c2db81970b6616540fd81892282184466386e704ca086c23980ab030a0fcc0da9122830b086c2398195016a16540fd9141033200fc0c48fcb0b6e16cc30886e705da065c6638ab3009a16e40088add04564a6c08e82210b6602d42ca81fb0b6e184401f8013030a05520dac4d315660dfc0da422b9992448a10dc0b50b2a07ec8a085b315660134008821a84432f0c07d864c83f7061c0a7803f06fe00440ca8197021207ec239847700c202cc12388b883f716dc009841b002206540cb85b3048e23bc35d81fa84370f8c66984e084230df48cd4187844a00fc026837f0b6e16cc09581670212061c0c4c5b70b66185423e80b082cf15e42bd861a829f053c0b3812b82de06540c981970255059e02b803f009a0dfc00985b702ce06244e6852306fe042400985b7139a235410888ef19aa11c4476883b0156022413d421186fe042400985b70866106c23b80b0831300fc0b3889d00ae23540a7804d0d1e06242ca855b0af215ec47788fd06f2492c47b87d708ba1b6c415861904b106260b3814f007e0dfc00885b30212062423d847111de0f8c0fdc1e11f2610e47c541e1887610dc7d241d19de63b8421a8ed48313062484580b0831306540c983c107ee07920b3c14f032a064c0cb826302ce09120a7c04d06fe06542db81930b6606240a78579021211bc30982631f96078a0a7c1890b6e16cc308861b032a064c0a741898dce09741bf804d0af604240ca85b7032616cc0c4861508f211f420a81d0831300fc1bf804d0af6042436f8b490dce0044009847108d6)) (q (ReplayFast.packedGroup 6 0x18e01f8199032e104a02ec04d06fe017432a804d0082164c345817b0022017403180850086029c0978aa70161029e0bd826b002201740318085008600fc0098199032e2484056833f07520d641ab80dd014e26ac1e040ad80220174031808500860e841bd80dd0166071202ec04d00ba0dfc28381090082010c008868b04be0fea02ec37f009a141c084808500820284008805d0d1a0d6c01f85b9002606640cb833f06aa0ea41ac83570c9e2b541de80ac810b004c042815d06fe12ec883804c810b01341bf825502d1013610c816b019e0284021837f0b72004400985b7032616cc0bd811902120f9c02682db0196192424b850d010a0fa4114825101d605140a1841f01da04e465a82b8827300fc0ca81391e610ae61288199057203a401f8193032e3c0c81a8eba85733dbc7bb8f7d01c60f42128c1931c9508a6065821906fe05ac0bd810902320fe428640e981ca038474340cb82d605ec1bf8109019e06640c985010722086402682db032a065c0658cc713b245f40f740cb808616cc10c816b023202842dc864b007e0e140bd804d0cde1bbc2db81930c2a032c2b280e9154e13aa065c219009a0b6c065404d86fe05ac0bd8109043204640508043007e16e42db85b322a20944277804d075e1904181861b0c96120c280856501d2188c3eb804e843305ac1bf801102f6048c08484f90c3105ae01f8011002606640cb816902ae05741ac82b882d308644da8690827306540cc8197250e0c7478940ed81da218a074c193008600442d983e7187a3b62067c0a10b7200440cc81930272033c0a280e90c9204146448303023903a609c80cf028a26d410c40cf82d6004c0ae803f019e45442c1837f021213340cc85b9032616cc05081392516139c18f40cf82d6004c0ae8229027205a4021837f002205ec084804d060a10740748119075e13048f780db0a02033a182c37f0212004409187a5091908a609c80a106fe0e7c0be8229021212bc082416b827205ac01f80110332065c0a182b9867e0dec08e4139807e0dfc080813902120adc1aa8a9902fa15c410c42b7802649ea09cc4af020502160cc8193010a0ada050c2b9075200fc02185b70682028409c86ef032a065c2d9824323ad04e62c1857506cd02861d68139014215f430c40a181420eb41bf817b09e6042209cc0a1075a0dfc008839702f6345409140a1875a0d04050804306fe004420e8305060e0fd40bd804d021214042b28139019d0e5e2be8396883b16e40ca81990b660bb408c866e87eb00fc1bf85b9074e0c0c32686ce875b0d0405083f5075a0e5c30c83ad8b7200442d983ac87eb0d041b380a10b7200442d98571075b19bc31e812486cf00fc0098199032e055c0ae8367067d0d6e1bd885686830dfc01f839d0da10b36008801301f205540ab89af0ae20492050c0a105730dfc01f86d085070ba40664273807e064c0cb8ee302563b5c77f8eed059a3ae2135c043002616dc93040a184d606641bf8011032a004c1b3835b02aa056c2bb80a1021109ae01f837f00261b3c1b3835b02aa056c12ac577220e0422050c4fd0cfa4a3a043d1ed0c25010e13582550142021c021837f0ca909ae04390b684ab021c509808704aa010c1bf8011002616dc08f817b028a09ac8ab865484d7010c020808704aa004408f812309de198c0bd85b307ca1134126846f0505021e021837f0776021c4ad42559426010c285837f216e0424043c653010e0d64050c01302f615cc0ab4087807e00440cc819702f6194c092837b067d010e02180a104e6021c2d1862481d316e42d981190cde0942050c0a10086021c2c985a304aa16e400885b307ca03a402f811f0246114c0bc85170c0219bc12880cf88b606540c98197019e35dc1168d7881d3021c12a8a7e8087021c12a8a7f0086095407440a184aa284a021c087007e00441a0804309fe133424340438682021c2c9803f0022010c87d91510249010e2d9801104aa0f9401f82b9010e168c2dc80130332065c33a82e90eea29fc0319167023e03641d4826b067e010c57380a102b5010e00985b7008610721a0c0870b7216cc1a084cd0cdd0d0604385930b46095400885b70b660d0427f813707ca342430984528683004412a8087057204e42d985930b4606542db81990682459c68483a10c260bb422984cb024504e62d183af0272459a15cc5b304aa021c2c985a3007e00440ca85b70326079409b83f506823f2c182811d0246133422991510c25021e12a837f057205ec04342b984aa004c15c864107590ae612a801305720eb60aa815d075a0f0215cc255007e0dfc0ca81990326065c15c8579021211bc0f781e308270e841d4833e857309541bf85b9002216cc09283710cde42dc209425586fe16e400885b3077611b415c8413021219bc0bd82550ca50ae61bf83bb0022142408f81790f4a140401f85b9032a06640c985b30c1e0c0c1768085056e0ae40818adb25150d5601f8199032e0d5419f460f8a0216e43268ab28a2f00fc2dc8195033216cc3078fcb0cde0bb2241c5b30b7219bc3268a830906195c32c851711e5120e2d985b90cde193408289310906218c0768e968cb306540cc8659045a3c4a32cc03f03260c747814657807e06640cb8f891f920c747b14655a20a0422329c0130ae616040ae4641807e06640cb839f074e) (ReplayFast.packedGroup 6 0x15c8ea4265896a465c1e283e90842100a12fc4b905e1095621a9021093a0f2a128c03101d9090e28a909a81d7007c038909b01d6433a114c0eb2119010e31b803105c2010c5cc42198bc604ba0f7c69b24650716313812f210e1b8434f8376831f12e40c740fb81f620620d8c63307020a3a0ccc0730f8a43120cbc319052d06568ae91f2802300445584193802219da0c4c01106c503be00880ee830700446564181802231da0bcc01118e505be0089248829300440a4416b802243aa0b4c01122ed0596008906e82c300445ee4157802240520a8c0112151050e0088824828300443a5413980220f5a00ac011002904be00885ba821700a41178435079a2efc3d582c30215029e1f480a681631f7404987b7014e13ec61740a78162029a003c435000d04ae0178264815b004405680b117fd0466014822f086a06c47fb875e82171c643b683190be503ee28784b903cd03c6012845c80af08f42e0803504e21104231818900ad012e09181cd009503b631982e3051103ae21991d080b70ad48cb805b215d03762e183f1005e0f9412e84d90919035e26f82a081ab004438b8c4f191e4052069c5a30861034601583f1189e1c5c26284cb0d0e14142c4809703ba463a067c761029e032e6098d24816f32446098b2c81670b245fd871105221d8c0d081cd035d02c617a8c1d04de0592056c01117fe029e0a0809280a7075c0168bc500a6070a050cfdd03f50236012923c810b0aa40ef40639fa210d460b4061802203c202fc3f90a6d01762538cc900ab0f0c21083e90cd9013e21a822f013d01360108350808730341454041866e0f5201fcbad219d004e2358d0a802301043c480430022065c0ca824700261f5c0c98ef2802701042ca803f0dde0e340274011809a01042ca8043007e00440ca80130b6e065c2d986110c2a0894634838b0f460154205841b048611fc13183e900be048c33083210326017476a405f8586064c76a819503263a940c98bbf00bb10dc7704055808600fc02085950b6e16cc3088615009a00440ca8193032e11cc23b805f196e0154091868103dd01560208477009a11cc0cb8043032616cc2db8615032a004402f8cb70c2200fc2ca8c690cc207ba027c04d007e0044310811e809b0044020805508e6013c23b80610086004c026837f0262165401f81970786109c21684990a62123c092917d01610156027836f0081013e02680410026015423983c3084e10b402784c30931015602680410b46010c00985b70836013c0ae81570c820582027c041009e165401f837f0b7214c424789f4809f013402085a30b2a010c01f837f0b7200440ca80130b6e065c2d981250762013c23984790836015430a91fb00c60574519853080ab010423d8197032a091c02180b0809f013c1a18040809f013400881250082168c1d880430b66065400985b7032e013c30a91fb00c642b40aa404f809a004409283070082168c1d880430b2a00fc0ca8197048e015417486ef0fae010c0588375016e013c45c4055832e0654021824706e218f41b983a101ae02c2026c0410b4600fc0858179021a013404283af00c61e2409f808d22a201740cb8195048e0152046c0410b2a010c01f85b9032a16dc0cb85b30cf219d4377840b0c2a08948bf80a108e616dc009804308360e6c00885b307ce00fc0cb815102b602342878e1f1c321564701843715c1021602680430b6604340bc810b0082165401f85b9032a16dc0cb8243010a19e433a86ef0f7a185423c80a1a32e464a042c197021604340ca8179048600fc8a8808500ab0154050812b11fa288447340a183263bf202ac043002216cc1f38041002616dc3eb805502de11e423a88fd11de23cc30e841b0872196c7c6404d821a05e4085804d0b7216cc33c8041008606542db8193032e1e2430882470fae4a241338efc809b010c2d980410b2a00fc2dc81950b6e065c0c086ef03061854121826307ee0352020c37f0082013405080a7223e04dc25d40a786fe028402081310086029c08580130166055430f80ad07522a1c06880b0815b16cc02680a7032a0104183837f014204dc084804302161614290861f00220f9c13580d30b6e186c0c980ac816716cc02680a7032a010418380430c3e00441f3837f014204dc084826b01a6042c2c285210b6e186c0c98063015b078c85f87d704e5029e020830701420dfc0098137021604242ba815d02ae018c15e40a1814e16cc026804101420dfc2dc801309ce02b405980cb021204fc0bd82b702ba03e42ba864f0be1032e0569097008102ce056804106fe02cc84b81088167018c056804d014e139c02080110b2605ec09f8125059a0af408340ad809a029c2738043002201041bf8195032e14148b5810901f605ec15b812500c647ec06e80b0814f0134020837f0022029c282810902f604941d8830706e203ec15b40a7809a0104021837f00220f0c284810902f62ca409283b1060e0dc41b980d901610216021803f032a16dc0cb85b302f605e4222405d808600fc2db85b30c2a18448a88b28809b010c1bf804109fe04242b8857d007e004c0ae8a2901620dfc02084ff021215c42be801302ba0044026864102ae018c06e80db06ea1cda026c37f008213fc08485710afa00fc009815d1452018c021880d016101060ca8193009a0104042805d03c6))) (q (q (ReplayFast.packedGroup 6 0xf8617f8d8287530bfc6bc43579d4a3b1c7798ed500fa0ea475b82238bd22cc483d826104960e741c48223184e0d5c05a43a982ae08bc21d809f1b050e4677584fb1dd614ac6958ef485ff10ec119809e8527008c1f58b2c83e30bac50041e3a18a14540d5c49d20c20f120bcc071003e00fe01f909a828f007c22e4135806a050206ac07319be10e411892651985026604c8f73015b02b406a8099026a00bc00a8067025616fc1f883c10842142c7bf4135805e04ac2df83f10782108406e80d5034a02642e98f37012e091c94492770526172c2e68b3e815b045c04c80d51ef23b2c095851b0b7e02b4086c0e31c7d035604c83f11a223c3a04cc09901ba3ea404c810d005e174c0a381790282035400a806702690356072812b0b7e03747a68f491bfe0b2412c801b01aa39620bcc1171f3d051e04c83f11a223c7a09bc31d03e1043604c8ee081a308bc07281aa813303440398099021a04ac2df83f10782108406e854507223efc09ac0e50975034604c80e5021a04ac2df83f107860f04210849d0a8a069401785d3012e04dc09a817921160f8425c84890f861f243da8025071a06bc82640998a8a04340f180d5025616fc1f883c10842045c06e83c3034a00bc0ab8161012e034409b813502f21f8c23b82ff039a0e440a38e291d0a12bc0708098872301cc28541e381aa04ac2df811701ba00bc0ab85d30a6e019c7a88f551cb6006c16480e1011906ae164877d035504362a2854901ca0e44056c54b02ae019c0b081a507e202b4017811707861c5c04b849d084204dc09a84c502f21f8c845847707c20bfc25c810d03c6122422a83a90f86143c86b876d182205622a5c15700f63ada2a4c1171dd505e68d181788a8b0fc42a280e51a220f0c1e0812b093a16fc0b08421005e26ac84583e1097212243e187b5071a3c9a0bcc4db02f60f84092857302f115161f881171a223c8a29bc02f022e00540a0807b1c01123615a848c8977009492d84bb0e1d0bde3b8877f05ee0b4a290c5150489147e2e785f68a2f0354068450d804a026455a8bfa8a170e340128fe9075506be3c09031245206ba0a3cfb71e49045e0a3811683e300940f8444188820bb2283ce1f003639e217bc22505ed13ee5068ee489f334c485184430a3d13de92286950dd513ce295807d13a513be01a816a89d70c741a842fb8b162f6c17d904889cf429c659819e8987130c00c801b1aad13662a2810889ab0fb42a244cd899a006400d8d50899b359400b8dce8987376400b8d6e8983372c00b8d6083e308b40f844bb859212be0028001141e08245f8449b891e356c00d8d72891f005c00c8ddc88e337cc00b8d8a87571d8c3b8921a874706844de81a2812f00bc1f8871713a2005423b809720c50b2e23883aa822f00cc26a83a3022e16c424d82cb13e912361768106890f318c55a81ae86f71b5460282b685db068434981a282f30bb41bd817902b1120e19b807b0eba309c959912a88ff178c10244798b6228ca165ca33145e128416583b088e315fc302845088df00d42e94095812a067a235c77f0ee211aa209c413046212e48d3824488db0c741b5446b863a2d5a20bc4a1082d1196012860c88c718b467f436f80d20dba067c0e5019d117e253855a88b715542c3444d8a56159a0bcc55302f103b62e280ec80b7016c938444b8a561762222c429078908ae2e3822a862b170c18a4147828e16b2128c5c504a111061af8464883f1714961441d8062117a14dc2e10535045e26a90c7022e468210cc5bf043108165118205070641ea209c439082606a433244138cbe1fbc3584353844a3fec17b4117806613541d183530a9241042f7858118ca045a205c3b31d990cee19d828c880700cc2e94177858605da146c63705190ffe07280b687eb038c0cb43e785860f5e21a822f18950f460718e62832f1c3c0cb439b80523ffc3368cc10f660fa425c8fd307350efe6b38c811b550eb6253901a847f182c11f439b983a32343db4397a25605721cac07b067a2d6493480de854f00bc0a0408f9fc614b42a6833b011e0a9a1c8c5bf02550e3621c90d88703143c66f4373a0621e041b9437f99c20bc21a0c7ab0eda0842053c157014e0d02139c27305e10cce11b833301990dd635b854b0da50dce164919d20390a36729828c867f0ffc19f436d804a0db219fc33f1dd50dc600b907686df009400b80c307d6073c0b9433f85f20cfa052d1fd190a029406f4357876e447219fcdeb23ce10cc08a807d0a5e0dbc1ab801700fa0cfa1abc06b1d8e03941168025050a498c1ab436f86ca3ada1b6c43b15d20bc21b3d1130f4d045603e811486cb14bc19e8b5901be0d941b1caf507161ae21adc03300290d66019816a86af01bc012822d0e59045629790db0676005408a815c86ab1c44178435180de17ea1a1c43b08460efc5024341887608cc5df905d05860e5219fc1571b050c861828470863f37b400d8e48860f13dc6a580191b910c1680787af097e1bca181cde3002e35e217ac0171be1065e117819705090bc63b1877108950b6e014902717110b360ba812081971ebc80780cb1a0d0af62bd913682cb170c0b242b98856169488e42b7804a0db2150c52315490a5e3729136851700bc030428984660912139cfe9246509ae2e785f884cf08cc636425f984a097c94a4057806a) (ReplayFast.packedGroup 6 0xf540a98ebf0a2a2d1a031c03b00c602260f78eb480c700ec2a58eb301923abc02783a91d35001e21a84bf000e312c5d78ebe809f094475e800717263afa01dc04f0076152c08584fb0112009c21a808f145a058403184b903ce143c919808b01aa3aaa044ca0d171e1b2408c406380e610d47e88fe719821eac82a876d0462108c05e821100c6022434b8df2823318e48d682e10e3213240a682d10581042e064854b1d86015401d40a789ae190a02ac3d91d95013e01d804f145a0152045c43524661ecc7e98309035214da02ac03b009e023c27b808b00e601541b4825f0c7210d42a583c7014e3c14755822f049a091c5a78cfd159e2b8c5a640a786d2023c21a80d52466143c05381e681ab0ee42098eac814f01cc02e84b9198210841e083e902163aa202ac03b009e18e4045807300620b848d681410e321324364830706320cbc1a8800900ba0b041d7837d04924aa2027c08b007603246bd8055009e3a7202ac0731af6008c02a80a71d9a1714318803105d6135c65d40a7806205046f28023086a08c40618bd920aa0f6c3d587f30d62456c7f28ece811703241e38305007603242a58ec3011e18e4045926b0e4e17141718a0d03621c6418783190582063c211408b8a9600ec0648ec3011e3ba46bf80230c720f1c77384f70dae093421d82310cca40bc5a78319097231bc8c891450d924a64160403b876a032401d80a701163b12063c2e1005a03b4098829b0f6e2f94503408b81aa022c75140c58f621ee459d408b8462009c64a8c9900e610d401581611bd2022c002857b079602f406280c7023211747774119846210d433282450a4e046418d85110a260b1206ac23100e600b40768eef004e10d45c9857b1de202fc81781750972204a053c13b014e0db2058c76d0f6a0352053c0730056058401382e504aa02c40538eaa816310d40398265078e12fc05883e71d510b9617283d523820c641a185a284ab095471d858b1c990db60b083cc827700b41e38141079a03b4170813b07ea009c12a413b8276024c61787b684ab01cc071836d04aa37c21e6c073086a3794013836d1c7e0994765436d886a038c2c2403b876a00ec6c0836d009e3a8a1e5cef102ee436a1b6c0311b0205046f48023086a11da01dc3b501920f3401d8ec685eb0bd46c4403b86d210d41e585890c660f548e08319007615dc2d18309090a0db201dc5a30612145401d8d8a8b47161c75643cb86d212fc7e887b120620f2c86d82c30a6e3a921e5c4bf1fa21eac3da876d20aa0f2c03a80d48b1712fc00383d7175e393a2c4ceab009e36221e6c3cd0769161e28a836a84ab12fc12a43cd81920f341288031086a2e4c0a083cb1b1237c40118476879701cc21a80070796362c6f9800908ef08c42bd80c317b10fd61288e4d000e2e4c7274351804e0d421e6cd7b004610d401882310af62f6406181411bc90ed6064854b1d860f1c1828ee51dbe094477384bf05c218b41478319084500ee21d822f004614cc17887b107b60f3401d8bd884f310ec118902e83a300641fa40c9819207440f7ca0d1d7503262a581d1076a11dc0398277078e07bc0b08a0d049a091c0138055019237bc013843504f203842c2c01b0aed07be2a581d1076a11dc1e381ef049a091c13b807306d2015406484350b0a09e671d8231164633843b187710a6e09e4661458586d2038465a858488ef009c506803100e60154725814101c211dc2c2c4350aed07be03984351a564a640f7850f0972008c7f34055895201541e241ef894e34ac80d8a850a1e362c6c4831d0dae07ba2c1c74705860d0a1dac54b09f607421cdca11039507f600b81fc83a30ed475a854b1dbe01cc0e88ea30b0605846f4808b014e1532045c435005201cc67085770ee2006c3978e4501160e6a1dac1d10a960ed47598e9b04d710d41198ce10ec61fcc1358fd6876b07442c183b500e610d4072854b078e058410e824d048e009c1188ea51bd62bc42bb801b01160e6c72343b583a2152c2c183b51d41160e0e883e187c23a922bdd0550e561eac3d98b3a8aef01cc62f8aa9171115ce670877119850f2e21a83ca83a33adc77a8eeb0ae618a42a583c701ca3b840e880730aee360c016857b1dee17148c282eb0b1609243a186e3093a19e425c8a3c8af73b841e5c4bf0796127451e457780460994723801920ed15ce2a58eeb1df20f1c77081d1246a001c11285728aeb0064727454b8ae2152a2b9d1851ded15c6018816a8acf00c40a04565805a05aa2adc0170ab312fc05b454b9de6152c752454d81c20394722454b80fa055c1f0404d9fa601322a2c52b1a5514de1178fcc8a4f00a421d8233205d099e21d8266879f09dc1fe83cf0609142e21d85f489e710ec8b444af8062018224fc01d02d50f3e2938d2c8723128424f4305860a3b521abca0d1db10c161ab8ee11d8e3a941c883051dea12bc75b84631de90c161e780290bc20c1403f84f30a1612bc725450b897e038c50b926d1bd601a44cd44f3879e3c04257c62d08fd0c1603e8eb71dee391c25f802901c60c149368a1705e232843168477803637ba22ac01b0e790e4676385e109e63baa1abcea507220d5c7688ec308aa3b8a22ec3d505ca0c641a1445588aa3acc92782050c5a3b9222ac2ff1afe0ed621d806f02c2379c0538e4301c6006c15b85d50769)) (q (ReplayFast.packedGroup 6 0x3b5211dc0c302e5088e2a4822304e2096411d85c703063bd211dc0e5048a3bcc2e3815100de00d40f6803f046212d48cb823b078a14f4161879b063205048aa834b17564a7433186b8848b360c07280351df605041188ee508720b446f7423b806a171c17d903883fb00fc1a481fc84472a5c75b42059b06005c6f541ef83de35fa0fec03f1c910746072854882ef03840728e6a81b303640974147800e3b5a08cc03f1dad00462e0801081b318ac2538497094e117c08c858e81af143c20040c19dea0cd400340a5897e201a030c03f1dfd01360718e60807f17b4026803f011e00fc08b85ed000e030474f823300c2013431c80a514463b4416180710872400c232876302ea3fa41c08c268183018401f85ed15220132030c03f022e17b40038eb11dba01345168edb08260f3c768403f9dd617b402680610cba17b401f40619d6e17b403080c103fa013406c8ea501ae18dc1788fe91a820e3206bc0d71dc103060fe80d70bda0364347804d0182391475a8ea31dbe360421c8019079503060fe80d7018238f474d8d79058a051c75940c18bda07f402680d701b218dc347806103a2030417190db087205da060ce3b1aee038c06041d18bda01347508e431afe01bc01281d083fb17b413040d78bda013408a80d8814b0cdc59880a5163500fe02680d9040a07f40d280610256088c11d82450a2a009401980d705c601c401f80e305123932122c06103fa036402681a50446390c0718033009a018406c81a50446390c102812b1afe00640a08de70e7a0c2211dce4f04ce362c774814781c6051a102c5af0b6208120fecea501b20134030819780f60cdc1708c7d17b608ec15f40d99dd6098403080d9032e38f475f8e9b01c614540388439004a0a2484d8ebd01ba0b120cbc04d00c2065c0fe851508720a2413986330c5a3c020fec5150462091406b8eaa832f393c75680e3032e006c13382a71be5065e012843903fa350462f40d99d6e09841238ef901b23b84026806103020094171819701c6391a0cbc06f032e18b477a40d9809a01847508e3b0302038c1188d7704be007c65087f51aee103c01980d702823aac0f28de101b21b5c061851f13810986030804d0b8e0b8463e904923760c9c14340eb806a171c17082fb18f90296130824b22060c9c276404d800e0c0402680a500c2026419f82711d490296052829b007601340758d8305ca454c287839481d701840528549009a0a6c01d8d8305ca007c21c80710bce171c0a880eb0e261c1c28787b90e560cf45ac838d044a108405f817502b20f041e283ef0a39029614d804d014a3b820a3c147061308cc28c40c185c6030214dceb7053600ec6c182e50181054e85083c4818301cc21c81470462007c3b8870718be0844395842104122f64060801f0462054c85c8dea8537018401d804d000e0c241878d7f1d423acc14d831b839e0ada187c33f1d490c262e38ee103123bd212cd1e723fa110c12c404d800e0134180c11706ad06a603d811703510b9600c8e46853b060404c404d853a12f402640b585d602d214ec061053a0b8e0a18306853b0a74030803b1b0615249188ef885a3007c0a9429d80c201340b88ee084b313e4265853480c3001c76a404d800e018414e825900990b1671e80191af10a761fe80ad05890136030803b05a20b8c0268ec51d9e48c46bd404d8a92013428a829d22a635e2026cebf1d5a362c0398021009a1c1a171c2d100c200ec2e3803505c63b1476781791af50b8e01a85c70a920b8c75f8d7902f314540bc42e38a920a740fec0731b16007c21c8231028e1c1c0fe8c5f0ee21cac6f984210422202c05e42d180c2001c162cec11dba3b4c758829d863a161a030c00700c20a6c0c08259860e050c12c429b9da2390c04c80191afd096672080191af9018601d800705820604003803b05360b140308eaf1af63a748ee82b680c30a746bc8e9b004a09640308de284b308cc03481fd04b210cc16487a31d790a7614e8ef880c300cc03042c59d823b7475890351d3d0b067688eb31d863ba404c84eb003e35fa14dc07d0076001c14d827100763be47638eb7053b360c00f84ea85373b0476e8eb109d6007c5c78d7c84f70d4c38642678aea362a12fc34f1c7509561e1847322a9001e0038249941a3bd20d4c5e90a561f845e4915708a6133c226411989fa15ba05ac5c5006209ec0918301102901062c985790b020ec2003c1a91dda02d408c8ee3000e09240208efc8493001c20a865d1dfd046605a83fd04ee0f1c08c8304816b06a405a8eed000e01ec0ab8d851dc610dc76480e5000e282c753824916b2089404f42499dc601c421b810d1dfd02d60d48ec90352001c03f81571b0a3bb407283c7016a37b4505836f1d4d032e0658800845f127465c41ef802e379a0d8c0df16b20984125839d18b906a6003807b02ae005401883e0831f01b400b909a82a701a40fe413b8c4e19f41bb41199542001a052c0a506c9035601480d4821b32e4085c49d0e8502d621580b5231a449c7ba40fb897e0ffa06ac0e50bd201fc19040c9a13a2a942928534811714cc13987b101f5022691d87ed04cd018e14e9132809f009c21d8ba080970bac025841e807715340868ec4800f3bcc01d808900c6152c01d8eb3086a032475783c7049a013c74d82470466001c75e87dd2382) (q (ReplayFast.packedGroup 6 0x3c438987630f921ee409385151d7e138c6c54127889e1012086cef5021a0014101810f0132050c076830308e20c742049037096a145417a90570edd04361018ef5021e026402380250086278c8cb842108e60fbc0f2814306f2043409380f10e261d8c3dc84050a2a3c147678a591b15049e101809903ca03947678d7b01ae379412285150186427c4e2410d8286465c4f18473096a16fc101862702d210c410e816d0aaa041c8a382b309be1e8c30385ff0c0a09d4141867881db09ec6bd40d7a3ba35ea06ac0430361025e0988096819710e40c740c180ee0d6a052c03f03fa40d475c400784923bac003808b80863a92003cef50492029404580c101aa032c07180ed097e11a43d687f1000e177c0388437004e09943e380d7007503b67668bbd1c99032e06a80cb0c52042c766837f1d79032e31480070bbe10dc0138151019603b425f81d90316108432e89e3007503b632e8ecc81ab03940858ef68197143c19e823f16b103061248ef5014a022c00385df02d23bd2045c0ed0182022c31680cb021a038c09380d51d7d049e21b84150a2a09cc75e410d82160432065c08b0c5a11fc00340c18196030206ac4631c9d03063138071086e009c13280d501c600ec71e80c11c9d04360388437021a3c1208cc071028d03b607280d580e2051c77c40cba33e001a052c0d500863bd41e38305067e03b477382c901ca18a400385df05aa1de43e0901d0632032c05240ed800e177c0b440eb8652084a06ac3c700860c1406a8ef501d63bdc77c84091d6d035602183c7060a001c2f18ef501d6009c07280d51dce01ec02440d59dea0ae406a80070bc601fc07280271be201a40768433154a143c0938e4d08aa006c8f1811922bd049e6f88069000e178c013919702ae0fa417a8d89165a064400691e281db03546f88069000e178c03f80e5004e03b472684550036478c5d08119801a06046c440eda32e055c1f482f50e1103ae003816f1dc1032619c828c80930dcc111404780de01c4759400d89720b0c013800d0e461c2c82a80c3008a0f240238048818f164c22380c8817315b468c83c2808f011c0d38127059a02e2022c2c300d2005c006872301860b4412b81a702ea495c02240c18a2a09ca045cecf082a3b32031c6310b7a04ba02bc5e70665015621b86390115010e12480ed1dd6030402a804305c206148c380631e01010e02180c100aa015c5e08193023200b40a080eb05c206148c380c700c63b640a680e31c861054727414d804e042c17241198b8200c41709187039207ac1859051029a0a1a02bc0c100aa065c77a40439dd60154060805704e2010c01a81b505c2461c5ed8c2303d60fbc185831102f1010e01a814101d6170418380431d6e046407182e1030a461c0318e4a8233080c77082e1230e31f45ed822503d60c2c143831903ee0a143b8801f0452362a075c06f24dd03060038055018209c4063811881830304003811900aa043c76c40c180aa0304075414d829a005213cc5c11a5909460138a088487050471b422f8bc2319c20d8295084e0f7a0cbc62d04c1024e0138278809f013c7a4405781262f0402b4193847a178c83d41799a1a0912076c25100a903060cb8054812700d40764055812603040bc819300aa3b0a0c9c0c1012605e400381931d95024e06082f11d5e01bc76281790ae23b0c21b8093000a08bc0868ece845f05e406082f10ae23b0c04980051d8a001c085840a812700c47578ec5086e01bc01382431d9e08bc28a8415007648cc766814105d646143d98de5044a1cac05f80bd02ea030c0498d7a84f7005c6f24243800e0cd4765422f804e09ea060c243018205e477083d91de9061e0388186828f10dc08640c18182090c0a381791d6e01bc7758ef91dc2061e3a180e5086e08ba0a3c147005a061a121c179000e090c0c0814685cb3b7c77382e50ab10306060817885cb379c00d8e428487064c77a410b886e009c08541478ace08140a3410b897e042c8104147828e0b947758179086e01c401380e5048641dc6c542e585ca039477542e582f2051c21b807105ca41dc6c042e582f2009c0a380710e0e3f74003833508d2001c1d98f00828f05e401383c705ca15c47748edf01ca0bc47598031028d0bc6018818782f2061c00342e582f2009c00385711dbe379c03480fb07663b9a058d05501610af625285291faa0af420b42e3804e1562025c0310095061e03d818684471ec43e48222858b301c7bd42c187a23dc215fc0691bfd0a9e7118e210766389214dc07105131c1c3858fdd0f6a2cea13dc071086e090a133c027087608c418b821084c317042f0812e832717042f08192844747846098d0683df16bc3b941d188760b420bcc1791da9051e18e806f09d60a143868147044a3fec2e0839a82f33b1c09a829d04c20744101854901ca265413d8179000607bc00b822905ee378a0bcc01f01ca00d42e381791bce099c75941d183a2098411180350b8e11bc277854904f60a246f68ee3002e05e2144c28903de005c28a846d1bc50a2691882c084f735fc6bc807104520bda133c069063a09ec142426184463be2114c5151fd2403c1148406835706ac86241878bc608f492f91d503f2061c103425f885614ac22585410abe450a12cc50907f508ee00f80690475088e1118ec6848b2cd465542238446) (ReplayFast.packedGroup 6 0x7d467889ed0ee21dbc8078811013e423434c853b09ca0d3410586c682e70abc10b81a282e3145403980e5063a0a04678877f0ef63fa43b6880f031e48cc169869908b2089c3df415d84d2087c1d381e8827b143c053412989561582087c6e701f1043639d819e820336841638f6081fb01bc0c940f986ea1afa04fc0e5091501460728029035e0fca01ec051190200f40034085818608b41d58439192d00f60288085007a069404f8f80807b03f420180fd00a200f417e91e6807b03f40a1803d01ca03e4028403d807a040403784ba807b03f40808051010a026401e81a5013e00cc08680e51f7504366e281cf056e005c1214101834a014404f803d01fa021404c819301ff3d8c16480ff01ca3d4a07fce070322367a07ec1a501fa0142060cdfd1b2e01a40c8403d807a0694028809f018205947ca40fd813e00f47ca40f9834a027c7d840c180a218bc0d2809f007a3e5405fc5c3025e468c3d184df13760fb416540498052012201ec051007a0be40d28007241a027c7ac80a381ae3e9a01ec1a500a2001c04f803d010a3e0204fc629021900f60288007034a00f404f852f021e0e5204fc1a500a2001c01e8bd501be08340518b59044a01ec0ab80bf086e030404f8db48183033c072810081472d642f3862f07660e54125909f014502fe7d180cf01ca030201ec03d00a23d64037822d017e14bc2f291fd084e479c21484330b4203e42238535192614241f48bbf20ba0b0c16640f9845a01440038029078e114c06a857f05220abc87f8fc1063209f205fcf59007a3e9c0628fc12062496a01ec05107660f1c01e91fd084e03e422991e6807b0694123800700520f1c073824d1eb20354037822d1f4e1d0c06284370af6458c07f80fd20621c545a580bf017a2944513876513d640dc37c825b068e00f4094410d896a016c4df41019b7e0dbc71840f98c5e164429186e1226d032e1f581a6818336cc1b78e228173033c7ad40858c6e33d2028c085208202e425483c308e612a40a087e500a2025a05cc08509520f0c8208473022e02e411083fb0b3610c205cc08509520f0c8208473018212a405c40c18442021205cc4310aae2e1a04bc11704b23472042c1a5000e05347d88101000e1d7407c8097010a04047d380b91f860434012851501963e540608e2e821b01ec0ae40cb9f7a032c6de40f9812e02647d38f95017303e47e140858172001c080920b010a1d7404b8025021a01c403d815d027a3f0a0aec0e506b63daa09ece2f028e04ce00b8dbc821b00947c58f731c3e36c410c80e500d2005c06181cf0c76115c0b940b9800e040490580850eba025c05c80f91b823e140868e3281f304640728f8081733dcc70f80e500d202e408c843706e2370205cc36f1b610216080800717aa021406c40979f62069400381010ada10ac2cc80970eba082421080b91c5e03b407281711ed503b60488dbc81730404003856d0b32043c106842700fe19ac5ea83c701da02e4229853513b61424552813d020a040c066814b028a440c07c40ed80fe2f54076852502f603340ae82a902661744090410f8ada109c5ea80c701b214d44ed813c812f15b4213859923da083403f866b0bd22f540428097021e093c0668593220604c40d582a3037d03b60be80ec810f17a411b8087255906ae34686730c7617240dd41a781860d9c65f41018202001a0bcc07300520eac21a87af1fd241b20aac51508d63fa480781aa816f039403480b681f305540ae80ff01f21a4409040b7802e143400680b6820306940a6810102f1065e79f8f5d1e6a3d3c0c38f4682030694080419380e20afa0c8c0170a19063e28a8ff0831700cc2df81b5147609120bccfc31f623d647c080e5026d05460d181a105da158c0ad414d80b60542080c14d0fba01d40804131888e08dc30b410185460bb4098810082a340ec938806104d232a20a6c2a3034606841d1826906220e9c673821e8277069493b84e8824f043c1e083c50966017a087c429084e017c5d2410d81ca0dba076c07f0a4a0cc40ae40d9846e178c03d8ca7040e083419880cc81af08b401280c520621c540d68c050e5d03560d181a10412073426e40c98bce0322056c017047502962c9813a80c30ad4857404787fa02b201fc4a5088900ee29f83e48073178c315816901b1001e1248eeb00863a940038ed5021a053401d810d1dea00e40a180d480730cfc5de8099008e00944f184211de608cc7708439071a00fc3d9872b1fa602f47eb80391b0500fe19f89e308422ef40238025071a1ee438980e51d8d00ee201810d1dea092402180ed021e035c01f806100763ae476480a50812037477b40d793c6146c0938eb701ae3b84215820481af054481a80d7056d054675f831b1b15049e07283591d85043e087803f1c923b8c75c80e3007e18b409381fd05160c7a093c06f004a0d52076c10d1dea05440bc812702860ff404c80ed060611c41168409246a484417a412787fa0544093417987fa3bd408681510132010c123824901ca00ec7678d7b24ee3b244f191970a2a477421c847303ca2a546358a9282a3043c0a6c03f1de50436201810c828f1c4c3dc87c903c504362df8ef5030604341018ee0824f02640238025028d04360868203008e16fc0a1812702560c1a093c0251df2145472380e30e261f243dc8126828f))))) (q (q (q (ReplayFast.packedGroup 6 0x5ec066413b80d6385a02ac9b9027618e44fa84a500aa14ac03e899d03ce0f041dd841880ab05dc4dc8054827b0a7c19240ff80be1362032c06505320a7c31c89f50942150407f813c81eb01d419b92b32192288c07a817b070603320bbc9b91eb1015602a8fa6827b033439d819f04de0bbc2a384d10b1903fe19780fe8277045c7ca4101819a1cec04d40ff85ba1c6206ac02b01aa383c01e801b1cc90356005818101a903a60cc87b9093a33a40c740d5805601141bd402b80160a74015408584361f8a015c02b1c0600ac042801b007a3972060ca0d1cbd02361e283c307f214d2042c00b030200ac01e813b01fa3cfc8ae80c51e8d00ae005829d00160604015808501820232068c01b1c5d03060028003097600f406080d10036035c73f40d181ae388a060c68f007a0ecc060801b01aa0342060c03d018203560bc850681a300f406b8e7a8183035c15340bf941a3e52046c03d1c32006c736408580c6002c05380bf06f603940428a0d0119021601e80d7010902fe01e8e6c814f03841bd402b8056018e0c0800a805700ac01e80a700c602fc00d80d4817f035c71240a7807a018c73a801b1c35018e00281368057002c01e837b01ca038401583fd014e0212015c0e1001600f4031802b018202fa015c0e1007a035c7408e7b063a00ac2c140c181c239d47378e6902ee0c7409e836a80c7018c070803d017e035c0688e80817f06b473a406381c20394005803d017e035c0318084817f0384736406380c6178473c4085805605ac73b400b801602146ca803d099a02fc6d28a0d1b5102fe01e81ab06f502160058d9d010a002c05f8a0d018203a407f8d5881d3045c240803d01c203a41df40ff941a00f41bd801b1ae102fe005803d016e35541bd801b007a35b2053c545007d02160058d9d001600f405f8117010a03845068d67014e03a606b8d68817f002c01e8085016f06ac0708d6a810b0dec042801b026e3572042c03d026e35d201dc019002e3752006c06d016d002e006800b1f01003601d8359001900ee0068117001600f40748117007603f404280ff0c5e02fa042c03d03b2008407e81171e963d940a38f52801b002c0068f80808b00f416080d700990036042800b007a003406080e90089030631a82bd0e81013e1048a0e801b002c01e800d01c2023472f400d81fa002c0428021007a062c0ec87110ec61dfc243800d17f6494c060400d81fa040479e8dff1e9a0ecc006804e820306447a281011c1106461d981911e8602de21a80b7032906467a081011c09062e01e815106f6005c6e980d71ba1054600c837a8203003489440858016021408080a7007a00fc0fa40a7807a029c0d3803f807e14ac03e8150814f00f4053415182a20d74963856902b5029e07080e91d3214ac20480a71d2d0406042800b02023ce401e813b81c23972080c00b02023ddc06b800b1ede0406042800b01c2023206ac0d71d0103462048e7e811b00f473e80d71ce1021600580451e7207a4022c00b008a02140348e06810b01140058085007a076401087130f623d7c7a18e07011a003412840b788420b6a042c045001602142f0803d03b200843888763090e00847b18f431c0e018c05b8f52810b00f402281d900421c4c0058f430f721ec459d8f4a808b002c01dc03d06f6006400b8dda801700f40df811700762cac022800b034e0344162808506b20b02042c021010a383a068c03d022e002c01080e501c206c47428359010a39da022c04501a237ec03480d1004206fc01d8b2b008a00f426687110ec604ea068c1e9008b06fc01d80d1008a019c07e818923ce0f7400a4045804200f40ec87110ec602cc5958101004200f40ec87110ec61c4c3fa8b2b0c52170c02287a309be381421982f281a301bc01e80d102ca0dec25d848e81a32cac08b803d01aa0dec00c801701a103560d285c3165600cc3d184df04ba071433f83a322c60f144d5908a807706fc0c88033002a01f401e8117034e06ec116800b0042069416080d505620aac0ff8997040a00ec16280851c2a1484706403b806616fc0c585910b3612c401d813f078a139c689845b0c922eac2cb861307a613d40914205807a08b40ff8021040a062c70980851f0d07fe0198315027e07fa102c22d0b3604fc7c181ff806628043d184df058610cc1d8817508c906ee01e8117004203940708e8b063a32920c8c1bf03223cd40df81e9032306ec70180691c06008401e81d9016607fc388876304060404022c0210f46137c2198045032107fe07e803d03b2008405981ff03220b0c7ad85c30c4e11843d184df146e17aa0ffc1171c1638040a38dfe83fb10e416841bf807a06fc50681f501ca038474141f5807a07ae7bc80e31cc906fe0df8f35037e07a601e84cd06f507960348e02837f28340df803d06f6006400b8dd683c71afc0b3815883b3006400b8dcc837f00847018f4f016e3cfa0aec1a302ba06820ddc03d06f6006400b81ba809b01347b440d18986123c0688dd4837704dc6ef41b5863a06be0d78a188363039469941af96a63faa0d6c4091ce506ae07280e31ac9069e0d38e5701c63cca0d3c0e501c2396a094d09d256e11d430b41118186099a082c4ab056a205c62d8129020a04440a4419381ca02ca0bdc20d033e098c0ff412d80f6083c194812c813f1454039831d01ca) (ReplayFast.packedGroup 6 0x93c0668645220619ca01cc021001a00bc0b780390c522b4201cc02f001a15b422d803880bb1664107856d084e17a403f9259049e04c4023c7e3011900e62cc820f0ada109c06c80c7073e0aac68787e308fa1942015c18100190086006804f00c50036010803d1cf200e4010803d001a02e40178e6d005648347498a0d030e3a0a015c021007a39b40068081017239740bc8e8d00ba033c015804680bb008401e802f141a3a0a01cc143001900ae0b88b53013d003605980b9004200bc027803d1bae39b4014802b00723a0c06780e51d22467c746800d097a064201ccdd700da017401c8e8c8173013c01e8e65004300845c080210167013c04c8403001501160278da6804300847c58021008a026c0278f731f52033c7cf404580423e2c059804502c200840688fa48147189c0d180bd07450116059920b00423d1c01785bd0306008402280e1026e3eaa03bd2590e76482408040458042013c7b94021817202cc03b920d1e7e034c0598045017201cc0b080e11f2636b401080a281a702cc03b80b9241a3cfc01780770bbe05a402280b901c201cc25d8f96817302cc0b080b301a6011403b80d701720ecc9068d9d05fe3d5a05cd20d01723d3a069c0d300ee011407080e9076605440bc8dba81d301dc02280d701c205446da80cf1b7d035e1d6802e819300646d340778192011405980e9097a01dc63c9217052206940708d1702f60c64140877f01ae03c2074c0c9008a038479f81371f31035e00c8dac819302cc02280c9034a058490b829118f201dc0708d1702f60c641408ce10efd032606480d382c202ca064c09b008a032402781968193032406b8da3030e366a022c045009e3daa022c0b3008a482c63c81cd009e33843b18fd71efd0116027803d0136034c02281a681a7034c059804f003205846d340d5809e3de205ec67f231502ce0598f8b017a02cc017804f1ee6026c7cf80cf1f52467c7d284bd01a30bfc6d840bd8166013c0158f728167034406a80b301c6386400d80e91f260094036870b20aa12f46d680c3087208cc05e40e981a23864036801b0166013c7b580d5005e467c7cb80250325034606a80b301c603a407a806d0036034207cc4bd06de36fa07ac0cf005e38c48cf826b1c5903a601480e3005e013c707801b00da00342ac8f7f233e3e0a06ac04f005602cc24080d51e6902ce07a80e9016600bc5068f8e816700a4070802f01f2006c03680b3001a45743d8810f1f66467c7d7410f805e18ac66484a704aa124a07cca0d1c4d03d6027802b01d103b6027802a81d300bc02780e9141a3da2074c02f009e0f647bc4039894e406c01c409b941a00be01781ba808f3a4c1d98e90805f026c02385e90e0603a404d8047007a045c2b68599005e10841048e2f1f62038c07640e99f2a38bc074809b008e038c03f815706de36f2075c311033903a67d88047013619ac2b680658a56267424a4047808e026c027803d034a03a2023cfa70136013c0328f8101c238bc036801b1f2a011c6de802101663f048d187a300f604e2026c403009903a690b90c901d60aea069c07101a34574062406580ca026c03d8015003a0384068829a8137034c02780650056026c03c803d085640642cf849102a616a40f3859d0aa6450c22985a70dfd034e02780650056097c04dcf590136058401e8e8f00ca36f4064c0e102a1026e027809b00563ce204dc04f013600ac0278f768137013c04d80470015026e027802b01ae013c7b74065809e3e0202ac1d91ac6006469a404f809e0454032404f80ca013c19c8055054a4b0202ac0650c6e013c2f380c9067203e4069805501361bc47b68c3e81370194027809b2429015602a921481a70e1c0c640558bce0ce431b80c901f2182c1c982010532083402a40c9853e0c8a02ac0550199026e06486690319013e0328b8300ca013c5ae40558bbe043a027c065053203a414f804f02020b7486d404f9eb2013c0ca80e900ca47047d3806521b60b0c02a803d01a63f047ca84bf07ae3ef2027cf5900ca0a7c14c85df01d2436c19d82c30dce0334027809a81d300f47478dbd032a0064071837b1eb1028e00c9218807700ec0df8d6a80cb028c03280f5054a18b407980e90346083c8c580cd03be0cb416f868a81eb0194152862d034a036e0d181990341034e1f88717189e13142a780d280cb028c06d8065256617a42418b3120f608341c480cd19ca349c27640658146036c0518055007a019409e81ad03460a7c07a41ad8146083c02a803d00ca04f407ac11301e904ae8918a07078503d619b807b02b5036e38185b501e9028e4dc8f591372028c0d68055007a07bc06d812b038906b64dc803d1d1e06b407180d106f5079e206909f02a7054c1e041df8b36140c368914c838b01e480c840f0856447491290a081b7015401e90190b3e44742d490a10b3a427c2299142805f00bc20783f1189e1314343850503ba036a0dfc03b0036354a074c29903bd028e4dc8f5913723e9c051805501d21f7428b8f9481d306b40dd8fc301d236f20ddc03d1d1d03a601080e8835b26e40ca40a393723d644dc80a28333462c18983a281d3038c039801917f203a20cac0551f61064600d80171ad9063e0d185630341062e176835f022504f684f853080cb16a42ae40558c72019409e8055066e01ec24191450ece)) (q (ReplayFast.packedGroup 6 0xe7c05c40638bc6018a04dca0d0135021e043804281db002c78f40eb80863a7a074c14d1e51036e2f3833d241a18a41a586bc81b3075c7f940d7941a39c206ac117017d034e0cd81c9037a071a068c5810afa428a067c599041e26da055c0390b910136260804d0155031e111849a817b007c00b90c081730e741c28814814f029c0f140b3941a3ca2055c01b1a9902a6003800b01562f5c15a80a88157002c25a80a98ace3ca2053d09f0d990196032844a814b08c40fe409f813e3c5c21c8f1a813f10ec21b8f2080a700b40eb8cf713620b841cc8053051d010627880410211026e01c8182811f0abc043403f941a088412f803e80a3050431a89f5094a01442ca8a0d190200447f1852d011e026c0d1856921aa4b1c0ac82bb02ce0d8435c409b8a7241e4052835d0de2063c35c4051868a131c0284081810204fa046c11d024a3fbc18680ea810f00c45e58185019a0b5c2e0818509c20722040c30d06220682026c03700321302023c047009901a65f784d30219018e021823d0b82180c69e404d80fe010c2e081f9047a0134884824f05b21bb202fc0e101ca3a12026c07f0c060132024c6ab0d521a74024405796b6010a028c6350722125a01cc02b007217047524039810201a401c85c10b5e01f402386b3092214d4214910700c63ca2023c44700fa149463340398b8200e40288047213e148c046805f0782109c3f18f28808f011c046844723cd011e2d885af008e021c04d86e5024d011e2cf8057008e12b469b85350dca1ad435f8647031d026e04386091a6e488c21383bd1366003c28280ee810f16c42cf80870b5e026c093809f0822427c0a984b72142109c28281dd256e029435b8a71195e067a052cba319e6068a04fc5b10b5e1ad42a89136813716442919136810f0f0c1e2808d07f234e42148296808f10fc223804680d3170478f40518b82020478f40398102170478f80390b82013e2cf8df8807304542d885c10072021c027805103da167c2d7807d0a5e479c03486b30866111c304815d0fc61afc14883c306320fa41d287ad1ff60a0478740698b6214bc8f391fd0c121dda028c0e5022a34140a68f80809f021c01c85bd0b8216c403480e301ca0144728804f1e0d01a6013806915a23c2c2ad8d8c811301cc0728154810317042df8f19007202042e085bd1e56039408540878b7e170478c40818b7e17040408f0d13723c72040c5b10b82020467a814d1e25020601c80810b82021c682810a810f170402e40818b8216f478a805d93723ca201cc5c100723c8a028c5b11429013e15185b119d90136956861704da04a2024c363163501160378d468073002c775402f83563692015c00b000d00a6039813a804328340058ef4801b01e4215911d00b202aa005c00d005e002c012802b01360084014800d001617f480c849d1e9e053c79f4021801a002c2fe802900423d6a015c039005300a4006800b05f200ac010800d005e002c2fe8079034a0114123842b223a177424883fb0b6a1654893847b05de036c37587cd0e9e08240cd82ab02960514086838f0586283a022c00d0b3e002a01cc00d001617f40278f34804300ac014800d001617f4010803d1cba00f4006800b0bfa00846b681cf005e00340058079085644742ee83fb08f602ac10484dc80430034017800b004a0082014c02f001a002c012c079203244742078139087a1f8a010c00d00160be4006802f00160084070803d034a0094014801901460aac14880790856406488e85dd093a0fec893847b228602ac3a781450e76057c07b873905d210947ee84b903f63cfa014c0250032029c0104025813600846ce802f034a002c00680a305560a4403c803d085644742ee83fb224e11ec8a180ab0e9e143c0a2873b05d2109425c800b001a406424e842b004a36d40b18adf063a36ba010c00d00160be4006802f0136011400c800b034a028c15580210562033414880790856406488e85dd093a45b41fd912708f61f34054814502be0ba409084b901aa038c39f848880430034005807907420854086826f085602aa005c00b08060082005c00d005e00842f4807f0072002c027803d141a3a0c7328e6d00a23a42005c00d06b2002c006802f034a01340148a0d010e020400d80491f2e00947c780690325012600685e900fe038402e804901f10176017800d034a01747d78fb301123ed2043cbdf0b92015e3148599041e08342b68429084e01fc02b82ab1a1e0c4c32684ad0fc60cac1504081801a00a401785e9141a01fc026800b01c2386471380491c6101762b6845b0b32083c214842700fe01742d8822f088e0cac3f1856b220e1944155808680bb16642b6842723da017410784290bd201fc09780db0556265c127813100c71f8c2b7404d805e0034014803d0ada16648b2842702de027c0068063005303b4005c029009e00f4017800d010a002c2b685990412108408b83c7009a02040488da6810b103c62783f1010902060278e0e8053013c7b5802f141a013c01480391c1e3de400d80e300d215647c14039804200342cc803d0ada459421380390102027e19e91e70a5e49cc0ac408180420034031c599041e083401e856d22ca109c01781a508b6029429a806324b20334292817d06620562031c56d084e116c0528599041e083433585e900fe028c1fd82ab0786) (q (ReplayFast.packedGroup 6 0x1c467080050072171426181811f5900ee02580050086067c1048ce10422011c01d8c1903023e82023c4670095004e0db81b90026010c1e083e9002a019c0eb80a70102025c00b804700f6062419a802703c22e2203dc04b000a010c1e083e9036e005403381d7039a009c0da807b1c5602b46dc407b8096010c1e083e9036a45ec1758e39015a371a023c005000200ec8bd82eb0935004e04581b9036e010c04b80a7016a068c0b5804724ba020400b80130c520bac15640138116012c0028043036e005403382c3034608243d4831d1a8a49740dc81b303ae009c17580b1055a01ec2da84ad0026185405b8fc501f63ed205bc00500b700ec24d805b098502ce00280b2816b010c0e980a705620122059c27f17f61e04063803a814f025c00b8043014e0a4405982e7133102ce00b8097014e0a4402181a1036e005403380b305d641cc01380630ab23f02059c0051f61029e161827f0f02009c0028fb104460bac7e04097812e00140728fb0812f001407280e11d06020601e8042805f001405b802e807f0e74645803f0169014e02990bd057641ca038c0810095016e02583410a15012e045804a80ab026c00b404b800a3d3c75b800b1e123adc0bb809700e2016c02580b3002e009c0538f5a8097001402d81a700e2025c00b85c500ae02cc02a80bf01fa366401382930e0e0fac25c8725009502fe7ac81e51b3a05bc83b843b1ead02ce2578f468163265c8838bef0d09029e79a8e0303ca397400d80fa80e33d6402d8eb7012e005c00289b9034e009c0388289021639747ad80190b8a015c6ce405b812e3adc7ac803d80b600f204bc00700163c242e38be700fe07540538f35012e0b8420e8286814f029c04dcbe71a22026c81581d507da00d42e380b31916265c27082b1034626b403d87e301a2136c08f40a781ca2f9c0e68d1107d202746cf8567015a381a04dc5c7001e00f203fcbe703aa074c01a85c7237601fc6068732812f0b8414f828680c3007c0664029955e2aa411a4017805603ac00b89b91f29005e0028f6b1f1e03940308e1900163c6404b8f8b017e00a4045809b08420f041e280890a0211047cc80171f2602946d6802d03ae2d6c06c83f719ee16bc2e28319014d005e002800b1e32025c7c580611c323dac7c780bf01123e640728016813700147b58f8f01ca018470c800b1e32025c7c580bf01123e640588f93002f026c60c8dad0196005c650806c8163018470c800b1e32025c7c580bf014a2abc9038dac80c3159c058405b80c2278c8cb805b0a1210b41fd40b180163c6204bc08b1e7e025c7ca89b91ed5025e06780d501c6039c1fe80c10016022c03e85711b220064037801d802a007400580b1035e3cb418c82f9012d03567368f9501a702a401e40cf800a3e3a066c0e300323282065c01f1b5903060158f8b0aca3c6205fc08b1e7d02e602980428167468c20f902b03e102c624f81b48133080c5958f1f01123cb204bc52f0316056a028c24100a1023e5ed81cd2072089416891cf0159021e67781f6808f010c2ca89ab0bad00f601e8047096a1232010c04308a204244ed816d011e041a008c08907663cb2007c173006a2f9c26a84e113aa02e426d82e702490016010803100862dfc0078c1900862dfc0028a0d00c5001606a8087008600540338a0d1f0200140078011141a022c7e18f59004e06d2043c279001d014602185c109c208e4066400f822e02fc010800f0086022c129803100a1020613391e50469003e0108253141a003a032c23103a1003e040800f1f823f0c0498087097201947d340878ae6104c18e8f80804300840594081941a3ef203ac02b1e2100fe27f8080801f022c5068f58801301d40584005800e0014007803f01da0f8c004400f800e003c0024009800e0014004800f819e00c404b4009800e0014082800b022e3c72002c0e1022e035c01f80e1141a39f40038a0d00163ca4070800701a601d40078a0d001200140438c19216607346b880cb1bb5003e070808b0182001c00580b3007e03840078a0d1cf9003e0698253000e003c045805101c2036c04c831d0ae50266506809881b7283474a40d3800e002c13b8a0b145500fe13b8007011600fa067c47916b5025e08b904109520f0c23983fb012e128c0a481028133038474c408b8056011a03fc9af0ba101ee32486510b62034a036cfa7018a3e52024c2d705ce0332023c049008e01ec0188ba880c704cc71740498086011e0458f29008e4834796807f0132053468280ce808f011c78f804900da37e2024cf29029a0124078804c809301fc04c8f29029a34140318027008e3c7c38980490f7212741e283c3084211cc167915501b63cb2078c07f01323ca40a68d0500f603cc92c80cf1e5a04b419e8b59019a0e241cb40df85d2447a067c07f00c6011c08c8f1e81333ca44dc8ea480ff02cc791404980f6018c0238f1f004e466428785151e5a037c19e820f0091018e2018f18806700cc00a851713720262024c11302b5011e15c8049008e01fc2f4852b17921f8424c85810a6a131c03240498442011e0788f2300fe033c031804700920982067c1a90086033c5f78fb081e32a840038f2901e203d64dc8f0e81e303c4210856c81e3046c04580e50b3208242f487031bf202446c940478bc2011a077c05f058902de13b80b68173) (ReplayFast.packedGroup 5 0xf14010807d008634441f6803500472dfc2184021878a427c2ab81588027000c0218055000a082400a8043000626e401d803900260084017802301dd0086045856700860004016804b000a009c01e806b002600ec01c85670412005401b80211b6e130c2ac403d800a022c2b380430076004c01c8209000200dc6ab802d805a075c85e90a7038500de0258211046a1dac3f585cd09e5008e01681d700e1004e025803b0b8a00dc011806f002a010c00189b90025008e002804b007600e41048015007a008c088805e8047012c01e806b0086008c01b81b5041200ec0208559000a012c011806b0e261ec438587b50b8a00e4022809116763f1c21091fd1f5901060258005006e0824011803d00d61c4c3d8870b0f6a010c0da803b00720dc4219804516763ee48f38fa0807b012c0028209004600dc01d80390ace00540d8803d008a38a201ec005009600dc011803b0b8a00e42b3820900de01142ac8e34806f001401b803b0b8a00e42b38209002a016a01dc03b0412012c0378057002a010c0018bef000200c40e481cb001e089409181f3097202843b5403b8096015c0378209000200c40e5822503e605ac3b88ce11b61008600280390b8a370a00ac00301a6010a001c043002a2e3c0eb809500050056002804b002a36f47d88e8f00c200842b8806c804300147d880151d1e038c6de8001011e050c7174015808600c45bf80050096010c4c88f811f6203946de801f00622ea40008e2f00c6023c650807d00d9003e815916b0785000e002808b0002010c5ad90730172014c0ed8039146a150a000c2e1000a000c021800117ce074c0e68d1100b20fa404e809b05ce01240078dbd1f6238bc07280ac801f010c5f381d51a220fb41f78035013a171c00789990e760d7c057842f0081000e00084ef1ee6012c00a8001000604d411880432126019c5f381cd1a220fa421c8e0f003e030c2ed80bc802b010c000809d1b4d000e0008043006a2dfc00080430006026c70840039efe022c000803500862f9c0e985c718ae424c27780670366073468883ed07de0fa403f809d180210cc1db84490042062c0ac8175013636a400f80c3017a1ca405d4001800a010c00b800100062d6c01681d7178a00e410480b900e23dfa001c2e10002010c001803d1f01000e018801500ce0bac0018001002e004e00980051ef20b8c7c14013800a07aa001c00100060b847c040038002010c4dc808101923992000c043014e000417380688003029c0408043012e005c161801303420a4413f877f0ef61db401d80470086068414882c304fe1dfc3c0819f041206f4000800304462f442e281c10166)))) (q (q (ReplayFast.packedGroup 4 0x2c0008d9300463c9a00ac04b000e002c00080751bea01946c7400d800a012c003800b0002005c007807905f210ac88e90190b3e0fa468f80a902a6028c006819f041208d4793400d80022b04006400f800e003c00d80030116012c0058017002a00040a68025009a26e4515806f004201f400e4023809608c46fc8c8305a10086005800101e9006e007800b000203b400189b91e1e012c00b801313720004005814d1456005404c8d931e4e2e040528df8802b0014019800b00020214794400f8096001400083c7000e003c009806f004e02ac00a80ed004212fc2ac804b00160004794814d03123cb40498e551e4e006c02740218002002c7954015801e002c000810b1e55004e002800b00023c8a001c00b0005003e00580010026003c515401380160004074400f800200ac02e40039e52000601180050042010c009819f0006068c15884e1002a2f145f7800f000200c4046812302fe04aa011c0430026067c00181a3056213845e280150b8a00fa010c035008634441f6807f00062fbc000801303460ac42e38815005a191c01084ef00460f12016c08b09de000c021801303460ac45f78001207201440cf84e1071634441f6807f005a12c431f906b0bd61ae42d5822a805b010c000801300062fbc84981a3056200d42e3881500fe) (ReplayFast.packedGroup 3 0x160258007137200040058013001a03b40448f0e8007012c003800100260034076800b001e001400880f500050016003800100163ca40038001029a00540038001001a03b400280c4802b001c4dc80010016053451583c700260034076800f00ee027c0138743093a12b4258902101fe12e40bf80de8027004c003400d80960004003800b001e00340b28f2d00de037410180031372053401080a314560c741488f270462021a001c003000d00360c08007001600040068f28800b00140258007001600046c98f2300c23952006c04b001a005c003800b0002009c037800f137205340b7804d145600540da8f2d000e)) (q (ReplayFast.packedGroup 2 0x4c0038001001a03b4039800b001e009c08c82891e5a0ecc793804b000e000400680ed0af610dc013800300e6002c1188029010637e2001c00700160004794804b000e26e4000800b029a28ac0018017001e037400680ed00e600146c98e55003e0064004870a800b001c007800b0002001479683b31e4d) (q (ReplayFast.packedGroup 1 0x40058d928007001c000800b1e52012c00f8005001e001c06e80030026000400680ed00e6002c0a6804d028e3cb41d98df9014a3c9a002c0170096) (ReplayFast.packedGroup 0 0x1c000800b00ba000c0038001001603a4515400380060014007800701ba)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31027 : (runProg 6 (evenMask 217) (s31027,get4 s31027 0) p31027).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H4_R1_H2_R1.H2 := by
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
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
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
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1634 := (m.upC 31 0 [29, 15] (by decide))
  have Z1637 := (m.upC 31 0 [27, 15] (by decide))
  have Z1639 := (m.upC 31 0 [23, 15] (by decide))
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
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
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
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2309 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2337 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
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
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
  have Z2464 := (m.upC 47 0 [45, 15] (by decide))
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
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2641 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2643 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2644 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3146 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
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
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4698 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 62] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [63] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5973 := (m.poolC false [3, 17] [15] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5981 := (m.poolC false [3, 20] [15] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [63] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [63] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6053 := (m.poolC false [5, 20] [15] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [15] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6185 := (m.poolC false [9, 20] [15] 0 0 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 20] [63] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [63] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [15] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6349 := (m.poolC false [17, 18] [15] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6353 := (m.poolC false [17, 20] [15] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [15] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6373 := (m.poolC false [17, 40] [15] 0 0 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6375 := (m.poolC false [17, 40] [63] 0 0 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6381 := (m.poolC false [17, 53] [15] 0 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [15] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6401 := (m.poolC false [18, 20] [15] 0 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6433 := (m.poolC false [18, 54] [15] 0 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [15] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6449 := (m.poolC false [20, 24] [15] 0 0 (by decide))
  have Z6457 := (m.poolC false [20, 34] [15] 0 0 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6465 := (m.poolC false [20, 40] [15] 0 0 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6473 := (m.poolC false [20, 53] [15] 0 0 (by decide))
  have Z6476 := (m.poolC false [20, 53] [63] 0 1 (by decide))
  have Z6477 := (m.poolC false [20, 54] [15] 0 0 (by decide))
  have Z6478 := (m.poolC false [20, 54] [15] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6481 := (m.poolC false [20, 57] [15] 0 0 (by decide))
  have Z6486 := (m.poolC false [20, 58] [15] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6489 := (m.poolC false [20, 60] [15] 0 0 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6514 := (m.poolC false [24, 53] [15] 1 0 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 36] [15] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6581 := (m.poolC false [34, 53] [15] 0 0 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [15] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6603 := (m.poolC false [36, 40] [63] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 54] [15] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 57] [15] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6633 := (m.poolC false [40, 53] [15] 0 0 (by decide))
  have Z6634 := (m.poolC false [40, 53] [15] 1 0 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6638 := (m.poolC false [40, 54] [15] 1 0 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 60] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 60] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 53, 60] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 54, 58] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [40, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 60] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 60] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 60] [] 0 0 (by decide))
  intro h7 h50 h52 h66 h75 h77 h98 h116 h118
  have u7 := posOk (f:=f) (i:=7) ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mpr h7)
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u77 := posOk (f:=f) (i:=77) ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mpr h77)
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u71 := (R u7 Z300 7)
  have u73 := (R u77 (R u75 (R u65 Z443 65) 75) 77)
  have u11 := (R u75 Z512 75)
  have u13 := (R u77 Z618 77)
  have u32 := Z1625
  have u96 := Z1626
  have u34 := (R u98 Z1712 98)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u51 := (R u50 (R u49 Z2490 49) 50)
  have u53 := (R u50 (R u49 Z2491 49) 50)
  have u57 := (R u50 (R u49 Z2492 49) 50)
  have u33 := (R u50 (R u49 Z2493 49) 50)
  have u17 := (R u50 (R u49 Z2494 49) 50)
  have u114 := (R u50 Z2522 50)
  have u54 := (R u52 (R u50 (R u49 Z2523 49) 50) 52)
  have u58 := (R u52 (R u50 (R u49 Z2524 49) 50) 52)
  have u18 := (R u52 (R u50 (R u49 Z2526 49) 50) 52)
  have u97 := (R u113 (R u98 (R u65 Z1695 65) 98) 113)
  have good : Claims4 f s31027 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3856,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1090,Z4904,Z1090,Z1090⟩,⟨(R Z1893 u33 33),Z5828,(R Z1893 u33 33),(R Z1893 u33 33)⟩,⟨Z2821,Z6975,Z2821,Z2821⟩⟩,⟨⟨Z247,Z4138,Z247,Z247⟩,⟨(R (R Z1279 u17 17) u57 57),Z5277,(R (R Z1279 u17 17) u57 57),(R (R Z1279 u17 17) u57 57)⟩,⟨Z2083,(R Z6222 u58 58),Z2083,Z2083⟩,⟨Z3088,Z7271,Z3088,Z3088⟩⟩,⟨⟨(R (R Z506 u66 66) u73 73),Z4426,(R (R Z506 u66 66) u73 73),(R (R Z506 u66 66) u73 73)⟩,⟨(R u32 Z1432 32),Z5438,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u112 Z2279 112),Z6570,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨(R u112 (R u96 Z3309 96) 112),(R (R Z7564 u18 18) u58 58),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨Z777,Z4706,Z777,Z777⟩,⟨(R u96 Z1602 96),Z5658,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u112 Z2436 112),(R Z6799 u18 18),(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3561,(R (R (R Z7724 u54 54) u58 58) u118 118),Z3561,Z3561⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3879,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1146 u118 118),Z4935,(R Z1146 u118 118),(R Z1146 u118 118)⟩,⟨Z1924,Z5867,Z1924,Z1924⟩,⟨(R (R Z2887 u116 116) u118 118),Z7012,(R (R Z2887 u116 116) u118 118),(R (R Z2887 u116 116) u118 118)⟩⟩,⟨⟨Z288,Z4210,Z288,Z288⟩,⟨Z1340,Z5353,Z1340,Z1340⟩,⟨(R u98 Z2164 98),(R (R (R Z6384 u18 18) u54 54) u118 118),(R u98 Z2164 98),(R u98 Z2164 98)⟩,⟨Z3134,(R Z7493 u18 18),Z3134,Z3134⟩⟩,⟨⟨(R u75 (R Z561 u73 73) 75),Z4494,(R u75 (R Z561 u73 73) 75),(R u75 (R Z561 u73 73) 75)⟩,⟨(R Z1490 u13 13),Z5512,(R Z1490 u13 13),(R Z1490 u13 13)⟩,⟨(R u77 Z2334 77),Z6616,(R u77 Z2334 77),(R u77 Z2334 77)⟩,⟨Z3341,Z7608,Z3341,Z3341⟩⟩,⟨⟨(R (R Z933 u66 66) u114 114),Z4759,(R (R Z933 u66 66) u114 114),(R (R Z933 u66 66) u114 114)⟩,⟨(R u96 Z1645 96),Z5702,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2480 112),Z6827,(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3618,Z7799,Z3618,Z3618⟩⟩⟩,⟨⟨⟨Z160,Z4006,Z160,Z160⟩,⟨Z1192,Z5091,Z1192,Z1192⟩,⟨Z2009,Z6002,Z2009,Z2009⟩,⟨Z2984,(R Z7206 u18 18),Z2984,Z2984⟩⟩,⟨⟨Z353,Z4274,Z353,Z353⟩,⟨Z1359,Z5380,Z1359,Z1359⟩,⟨(R Z2212 u11 11),Z6436,(R Z2212 u11 11),(R Z2212 u11 11)⟩,⟨Z3158,(R Z7513 u18 18),Z3158,Z3158⟩⟩,⟨⟨(R u77 Z646 77),Z4578,(R u77 Z646 77),(R u77 Z646 77)⟩,⟨Z1519,Z5552,Z1519,Z1519⟩,⟨(R u48 Z2362 48),Z6696,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3433,Z7656,Z3433,Z3433⟩⟩,⟨⟨Z982,Z4785,Z982,Z982⟩,⟨(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u114 114),Z5742,(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1761 u66 66) u97 97) 98) u114 114)⟩,⟨(R u113 Z2614 113),(R (R Z6877 u54 54) u118 118),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3699,(R (R (R Z7846 u54 54) u58 58) u118 118),Z3699,Z3699⟩⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4074,(R Z190 u66 66),(R Z190 u66 66)⟩,⟨(R u96 Z1229 96),Z5157,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u48 Z2044 48),Z6070,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z3031,Z7239,Z3031,Z3031⟩⟩,⟨⟨(R u1 Z414 1),Z4358,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u75 Z1400 75),Z5411,(R u75 Z1400 75),(R u75 Z1400 75)⟩,⟨Z2236,Z6478,Z2236,Z2236⟩,⟨Z3249,(R (R (R Z7541 u18 18) u54 54) u118 118),Z3249,Z3249⟩⟩,⟨⟨(R Z692 u13 13),Z4642,(R Z692 u13 13),(R Z692 u13 13)⟩,⟨(R u96 Z1558 96),Z5585,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u48 Z2404 48),Z6751,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3503,Z7683,Z3503,Z3503⟩⟩,⟨⟨Z1036,Z4837,Z1036,Z1036⟩,⟨(R Z1813 u97 97),Z5784,(R Z1813 u97 97),(R Z1813 u97 97)⟩,⟨(R u113 Z2719 113),(R Z6946 u18 18),(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3759⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3863,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1095,Z4911,Z1095,Z1095⟩,⟨Z1899,Z5836,Z1899,Z1899⟩,⟨Z2830,Z6980,Z2830,Z2830⟩⟩,⟨⟨Z263,Z4158,Z263,Z263⟩,⟨Z1302,Z5318,Z1302,Z1302⟩,⟨(R (R Z2107 u33 33) u57 57),(R Z6353 u18 18),(R (R Z2107 u33 33) u57 57),(R (R Z2107 u33 33) u57 57)⟩,⟨Z3101,Z7276,Z3101,Z3101⟩⟩,⟨⟨(R u75 Z543 75),Z4442,(R u75 Z543 75),(R u75 Z543 75)⟩,⟨(R u96 Z1446 96),Z5456,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u112 Z2286 112),(R (R Z6582 u54 54) u118 118),(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3320,(R (R Z7573 u54 54) u118 118),Z3320,Z3320⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4722,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u96 Z1606 96),Z5669,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u48 Z2458 48),(R Z6804 u18 18),(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3572,(R Z7730 u58 58),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3883,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u7 Z1151 7),Z5001,(R u7 Z1151 7),(R u7 Z1151 7)⟩,⟨(R u98 Z1955 98),Z5872,(R u98 Z1955 98),(R u98 Z1955 98)⟩,⟨(R u113 Z2924 113),Z7018,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R Z295 u66 66),Z4226,(R Z295 u66 66),(R Z295 u66 66)⟩,⟨Z1347,Z5363,Z1347,Z1347⟩,⟨(R u98 Z2171 98),Z6402,(R u98 Z2171 98),(R u98 Z2171 98)⟩,⟨Z3143,(R (R Z7498 u18 18) u58 58),Z3143,Z3143⟩⟩,⟨⟨(R Z586 u11 11),Z4514,(R Z586 u11 11),(R Z586 u11 11)⟩,⟨(R u77 Z1500 77),Z5524,(R u77 Z1500 77),(R u77 Z1500 77)⟩,⟨Z2338,(R (R Z6633 u54 54) u118 118),Z2338,Z2338⟩,⟨Z3382,(R (R (R Z7624 u54 54) u58 58) u118 118),Z3382,Z3382⟩⟩,⟨⟨(R Z957 u17 17),Z4763,(R Z957 u17 17),(R Z957 u17 17)⟩,⟨(R u96 Z1649 96),Z5706,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2484 112),(R Z6836 u58 58),(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3644,(R (R Z7810 u54 54) u118 118),Z3644,Z3644⟩⟩⟩,⟨⟨⟨Z164,Z4026,Z164,Z164⟩,⟨(R Z1198 u71 71),Z5096,(R Z1198 u71 71),(R Z1198 u71 71)⟩,⟨Z2020,(R Z6018 u58 58),Z2020,Z2020⟩,⟨(R Z2993 u114 114),(R Z7211 u18 18),(R Z2993 u114 114),(R Z2993 u114 114)⟩⟩,⟨⟨(R u7 Z359 7),Z4290,(R u7 Z359 7),(R u7 Z359 7)⟩,⟨Z1375,Z5389,Z1375,Z1375⟩,⟨Z2223,Z6444,Z2223,Z2223⟩,⟨Z3190,(R Z7518 u18 18),Z3190,Z3190⟩⟩,⟨⟨(R u77 Z653 77),Z4594,(R u77 Z653 77),(R u77 Z653 77)⟩,⟨(R u32 Z1530 32),Z5562,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u112 Z2376 112),Z6712,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3451,Z7663,Z3451,Z3451⟩⟩,⟨⟨Z986,Z4802,Z986,Z986⟩,⟨Z1770,Z5748,Z1770,Z1770⟩,⟨(R Z2626 u116 116),(R Z6903 u18 18),(R Z2626 u116 116),(R Z2626 u116 116)⟩,⟨Z3706,(R Z7852 u58 58),Z3706,Z3706⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4090,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u96 Z1238 96),Z5164,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u48 Z2050 48),(R (R Z6084 u54 54) u118 118),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z3043,Z7257,Z3043,Z3043⟩⟩,⟨⟨Z471,Z4378,Z471,Z471⟩,⟨(R u75 Z1405 75),Z5416,(R u75 Z1405 75),(R u75 Z1405 75)⟩,⟨(R u48 Z2248 48),Z6488,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3254,(R Z7545 u18 18),Z3254,Z3254⟩⟩,⟨⟨(R u77 Z702 77),Z4658,(R u77 Z702 77),(R u77 Z702 77)⟩,⟨Z1570,Z5603,Z1570,Z1570⟩,⟨(R u48 Z2408 48),Z6756,(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3510,Z7698,Z3510,Z3510⟩⟩,⟨⟨(R Z1040 u116 116),Z4854,(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨Z1818,Z5797,Z1818,Z1818⟩,⟨(R u113 Z2726 113),(R Z6952 u18 18),(R u113 Z2726 113),(R u113 Z2726 113)⟩,Z3764⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3870,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1127,Z4916,Z1127,Z1127⟩,⟨Z1911,Z5856,Z1911,Z1911⟩,⟨Z2834,(R Z6989 u58 58),Z2834,Z2834⟩⟩,⟨⟨Z270,Z4174,Z270,Z270⟩,⟨Z1307,Z5330,Z1307,Z1307⟩,⟨Z2115,(R Z6368 u18 18),Z2115,Z2115⟩,⟨Z3108,(R (R Z7285 u54 54) u118 118),Z3108,Z3108⟩⟩,⟨⟨(R u75 Z547 75),Z4458,(R u75 Z547 75),(R u75 Z547 75)⟩,⟨(R u96 Z1456 96),Z5473,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2303,(R Z6590 u58 58),Z2303,Z2303⟩,⟨Z3326,Z7584,Z3326,Z3326⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4734,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u32 Z1627 32),Z5683,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u112 Z2472 112),Z6809,(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3591,Z7780,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u75 (R u65 Z128 65) 75),Z3974,(R u75 (R u65 Z128 65) 75),(R u75 (R u65 Z128 65) 75)⟩,⟨(R u7 Z1164 7),Z5058,(R u7 Z1164 7),(R u7 Z1164 7)⟩,⟨(R Z1974 u118 118),(R Z5973 u18 18),(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨(R u113 Z2933 113),(R (R Z7029 u54 54) u118 118),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u7 Z308 7),Z4242,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1351,Z5369,Z1351,Z1351⟩,⟨(R u98 Z2179 98),Z6416,(R u98 Z2179 98),(R u98 Z2179 98)⟩,⟨Z3150,(R Z7503 u18 18),Z3150,Z3150⟩⟩,⟨⟨(R u75 Z593 75),Z4530,(R u75 Z593 75),(R u75 Z593 75)⟩,⟨(R u77 Z1506 77),Z5534,(R u77 Z1506 77),(R u77 Z1506 77)⟩,⟨Z2342,Z6640,Z2342,Z2342⟩,⟨Z3393,(R Z7631 u58 58),Z3393,Z3393⟩⟩,⟨⟨(R (R Z962 u17 17) u51 51),Z4770,(R (R Z962 u17 17) u51 51),(R (R Z962 u17 17) u51 51)⟩,⟨(R u96 Z1653 96),Z5718,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u113 Z2512 113),(R (R Z6858 u54 54) u118 118),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3651,(R (R (R Z7824 u54 54) u58 58) u118 118),Z3651,Z3651⟩⟩⟩,⟨⟨⟨Z176,Z4042,Z176,Z176⟩,⟨(R u32 Z1206 32),Z5107,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R Z2027 u71 71),Z6034,(R Z2027 u71 71),(R Z2027 u71 71)⟩,⟨(R Z2998 u114 114),Z7215,(R Z2998 u114 114),(R Z2998 u114 114)⟩⟩,⟨⟨Z391,Z4306,Z391,Z391⟩,⟨Z1388,Z5394,Z1388,Z1388⟩,⟨(R u75 Z2228 75),Z6458,(R u75 Z2228 75),(R u75 Z2228 75)⟩,⟨(R Z3208 u118 118),(R Z7531 u18 18),(R Z3208 u118 118),(R Z3208 u118 118)⟩⟩,⟨⟨(R u77 Z660 77),Z4610,(R u77 Z660 77),(R u77 Z660 77)⟩,⟨(R u32 Z1534 32),Z5571,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u112 Z2386 112),Z6720,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3458,Z7669,Z3458,Z3458⟩⟩,⟨⟨(R Z1010 u18 18),Z4812,(R Z1010 u18 18),(R Z1010 u18 18)⟩,⟨(R (R Z1791 u33 33) u51 51),Z5760,(R (R Z1791 u33 33) u51 51),(R (R Z1791 u33 33) u51 51)⟩,⟨(R u52 (R u50 Z2642 50) 52),Z6908,(R u52 (R u50 Z2642 50) 52),(R u52 (R u50 Z2642 50) 52)⟩,Z3719⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4106,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u96 Z1245 96),Z5189,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u112 Z2065 112),Z6182,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z3047,(R Z7262 u58 58),Z3047,Z3047⟩⟩,⟨⟨Z480,Z4394,Z480,Z480⟩,⟨(R u32 Z1414 32),Z5423,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R u48 Z2255 48),Z6504,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3262,(R Z7551 u18 18),Z3262,Z3262⟩⟩,⟨⟨(R u77 Z706 77),Z4674,(R u77 Z706 77),(R u77 Z706 77)⟩,⟨(R u32 Z1576 32),Z5620,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u112 Z2428 112),(R Z6761 u58 58),(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3524,Z7705,Z3524,Z3524⟩⟩,⟨⟨(R (R Z1064 u17 17) u53 53),Z4871,(R (R Z1064 u17 17) u53 53),(R (R Z1064 u17 17) u53 53)⟩,⟨(R u98 Z1848 98),Z5816,(R u98 Z1848 98),(R u98 Z1848 98)⟩,⟨Z2796,(R Z6957 u18 18),Z2796,Z2796⟩,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3875,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1142,Z4923,Z1142,Z1142⟩,⟨(R Z1919 u97 97),Z5863,(R Z1919 u97 97),(R Z1919 u97 97)⟩,⟨Z2838,(R (R Z7004 u54 54) u118 118),Z2838,Z2838⟩⟩,⟨⟨Z281,Z4190,Z281,Z281⟩,⟨Z1335,Z5337,Z1335,Z1335⟩,⟨(R (R Z2134 u73 73) u97 97),(R Z6375 u18 18),(R (R Z2134 u73 73) u97 97),(R (R Z2134 u73 73) u97 97)⟩,⟨(R (R Z3130 u53 53) u57 57),(R Z7291 u58 58),(R (R Z3130 u53 53) u57 57),(R (R Z3130 u53 53) u57 57)⟩⟩,⟨⟨(R u75 Z557 75),Z4478,(R u75 Z557 75),(R u75 Z557 75)⟩,⟨Z1466,Z5483,Z1466,Z1466⟩,⟨(R Z2319 u13 13),Z6602,(R Z2319 u13 13),(R Z2319 u13 13)⟩,⟨Z3333,(R (R Z7600 u54 54) u118 118),Z3333,Z3333⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4743,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u32 Z1639 32),Z5696,(R u32 Z1639 32),(R u32 Z1639 32)⟩,⟨(R u112 Z2476 112),Z6821,(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3614,(R (R Z7790 u54 54) u118 118),Z3614,Z3614⟩⟩⟩,⟨⟨⟨Z153,Z3990,Z153,Z153⟩,⟨Z1181,Z5069,Z1181,Z1181⟩,⟨(R u7 Z1993 7),Z5982,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u113 Z2939 113),Z7036,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u7 Z321 7),Z4258,(R u7 Z321 7),(R u7 Z321 7)⟩,⟨Z1355,Z5374,Z1355,Z1355⟩,⟨Z2189,Z6424,Z2189,Z2189⟩,⟨Z3154,(R Z7508 u18 18),Z3154,Z3154⟩⟩,⟨⟨(R u75 Z601 75),Z4550,(R u75 Z601 75),(R u75 Z601 75)⟩,⟨Z1510,Z5541,Z1510,Z1510⟩,⟨(R u48 Z2352 48),(R (R (R Z6680 u54 54) u58 58) u118 118),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3413,(R Z7640 u58 58),Z3413,Z3413⟩⟩,⟨⟨Z971,Z4777,Z971,Z971⟩,⟨(R u96 Z1657 96),Z5731,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u113 Z2519 113),Z6868,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3670,Z7829,Z3670,Z3670⟩⟩⟩,⟨⟨⟨Z186,Z4058,Z186,Z186⟩,⟨(R u32 Z1216 32),Z5137,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R u48 Z2032 48),Z6050,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z3009,Z7230,Z3009,Z3009⟩⟩,⟨⟨(R Z401 u71 71),Z4334,(R Z401 u71 71),(R Z401 u71 71)⟩,⟨Z1395,Z5407,Z1395,Z1395⟩,⟨Z2232,Z6466,Z2232,Z2232⟩,⟨Z3234,(R (R Z7536 u18 18) u58 58),Z3234,Z3234⟩⟩,⟨⟨(R u77 (R Z667 u73 73) 77),Z4626,(R u77 (R Z667 u73 73) 77),(R u77 (R Z667 u73 73) 77)⟩,⟨(R u96 Z1548 96),Z5579,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u112 Z2390 112),(R Z6728 u58 58),(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3465,(R (R (R Z7679 u54 54) u58 58) u118 118),Z3465,Z3465⟩⟩,⟨⟨Z1021,Z4819,Z1021,Z1021⟩,⟨Z1800,Z5775,Z1800,Z1800⟩,⟨(R u52 Z2646 52),Z6913,(R u52 Z2646 52),(R u52 Z2646 52)⟩,Z3737⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4122,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1255,Z5223,Z1255,Z1255⟩,⟨(R u112 Z2073 112),Z6200,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z3051,(R (R Z7267 u54 54) u118 118),Z3051,Z3051⟩⟩,⟨⟨Z497,Z4410,Z497,Z497⟩,⟨(R u32 Z1425 32),Z5434,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u112 Z2269 112),Z6520,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨(R u48 (R u32 Z3283 32) 48),(R (R (R Z7560 u18 18) u54 54) u118 118),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨(R u77 (R u75 Z762 75) 77),Z4690,(R u77 (R u75 Z762 75) 77),(R u77 (R u75 Z762 75) 77)⟩,⟨(R u32 Z1582 32),Z5637,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u112 Z2432 112),(R Z6794 u18 18),(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3555,(R (R Z7713 u54 54) u118 118),Z3555,Z3555⟩⟩,⟨⟨Z1070,Z4880,Z1070,Z1070⟩,⟨(R u98 Z1859 98),Z5824,(R u98 Z1859 98),(R u98 Z1859 98)⟩,⟨(R (R Z2810 u51 51) u53 53),(R (R Z6966 u54 54) u118 118),(R (R Z2810 u51 51) u53 53),(R (R Z2810 u51 51) u53 53)⟩,Z3829⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3859,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1091,Z4906,Z1091,Z1091⟩,⟨(R (R Z1894 u33 33) u53 53),Z5831,(R (R Z1894 u33 33) u53 53),(R (R Z1894 u33 33) u53 53)⟩,⟨Z2823,(R (R Z6977 u54 54) u118 118),Z2823,Z2823⟩⟩,⟨⟨Z259,Z4142,Z259,Z259⟩,⟨(R (R Z1280 u17 17) u57 57),Z5289,(R (R Z1280 u17 17) u57 57),(R (R Z1280 u17 17) u57 57)⟩,⟨Z2084,Z6226,Z2084,Z2084⟩,⟨Z3094,(R (R Z7273 u54 54) u118 118),Z3094,Z3094⟩⟩,⟨⟨(R (R Z507 u66 66) u73 73),Z4430,(R (R Z507 u66 66) u73 73),(R (R Z507 u66 66) u73 73)⟩,⟨(R u96 Z1440 96),Z5442,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u112 Z2280 112),Z6572,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨(R u112 (R u96 Z3310 96) 112),(R (R Z7565 u18 18) u58 58),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4710,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u96 Z1603 96),Z5661,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u112 Z2437 112),(R (R (R Z6801 u18 18) u54 54) u118 118),(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3564,(R (R Z7725 u54 54) u118 118),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3880,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z1147 u118 118),Z4942,(R Z1147 u118 118),(R Z1147 u118 118)⟩,⟨(R Z1946 u34 34),Z5869,(R Z1946 u34 34),(R Z1946 u34 34)⟩,⟨(R Z2890 u118 118),Z7014,(R Z2890 u118 118),(R Z2890 u118 118)⟩⟩,⟨⟨Z289,Z4214,Z289,Z289⟩,⟨Z1341,Z5359,Z1341,Z1341⟩,⟨Z2166,(R Z6388 u18 18),Z2166,Z2166⟩,⟨Z3135,(R Z7494 u18 18),Z3135,Z3135⟩⟩,⟨⟨(R u75 (R Z562 u73 73) 75),Z4498,(R u75 (R Z562 u73 73) 75),(R u75 (R Z562 u73 73) 75)⟩,⟨Z1497,Z5513,Z1497,Z1497⟩,⟨Z2335,(R Z6618 u58 58),Z2335,Z2335⟩,⟨Z3351,(R (R Z7613 u54 54) u118 118),Z3351,Z3351⟩⟩,⟨⟨(R (R Z934 u66 66) u114 114),Z4760,(R (R Z934 u66 66) u114 114),(R (R Z934 u66 66) u114 114)⟩,⟨(R u96 Z1646 96),Z5703,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2481 112),Z6828,(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3619,(R Z7800 u58 58),Z3619,Z3619⟩⟩⟩,⟨⟨⟨Z161,Z4010,Z161,Z161⟩,⟨(R Z1195 u71 71),Z5093,(R Z1195 u71 71),(R Z1195 u71 71)⟩,⟨Z2014,(R (R Z6012 u54 54) u118 118),Z2014,Z2014⟩,⟨Z2985,(R Z7207 u18 18),Z2985,Z2985⟩⟩,⟨⟨(R u7 Z354 7),Z4278,(R u7 Z354 7),(R u7 Z354 7)⟩,⟨Z1360,Z5381,Z1360,Z1360⟩,⟨(R Z2214 u11 11),(R Z6438 u58 58),(R Z2214 u11 11),(R Z2214 u11 11)⟩,⟨(R Z3181 u58 58),(R Z7514 u18 18),(R Z3181 u58 58),(R Z3181 u58 58)⟩⟩,⟨⟨(R u77 Z647 77),Z4582,(R u77 Z647 77),(R u77 Z647 77)⟩,⟨(R u32 Z1520 32),Z5558,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u48 Z2363 48),Z6700,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3434,(R Z7657 u58 58),Z3434,Z3434⟩⟩,⟨⟨Z983,Z4790,Z983,Z983⟩,⟨(R (R u98 (R (R Z1762 u66 66) u97 97) 98) u114 114),Z5743,(R (R u98 (R (R Z1762 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1762 u66 66) u97 97) 98) u114 114)⟩,⟨(R u113 Z2615 113),Z6879,(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3701,(R (R (R Z7847 u54 54) u58 58) u118 118),Z3701,Z3701⟩⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4078,(R Z191 u66 66),(R Z191 u66 66)⟩,⟨(R u96 Z1232 96),Z5158,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u48 Z2045 48),Z6074,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z3032,Z7240,Z3032,Z3032⟩⟩,⟨⟨(R u1 Z415 1),Z4366,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1401,Z5413,Z1401,Z1401⟩,⟨Z2242,Z6480,Z2242,Z2242⟩,⟨Z3250,(R Z7542 u18 18),Z3250,Z3250⟩⟩,⟨⟨(R Z694 u13 13),Z4646,(R Z694 u13 13),(R Z694 u13 13)⟩,⟨(R u96 Z1559 96),Z5597,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u48 Z2405 48),Z6752,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3505,(R Z7685 u58 58),Z3505,Z3505⟩⟩,⟨⟨(R Z1037 u116 116),Z4848,(R Z1037 u116 116),(R Z1037 u116 116)⟩,⟨(R Z1814 u97 97),Z5785,(R Z1814 u97 97),(R Z1814 u97 97)⟩,⟨(R u113 Z2720 113),(R Z6947 u18 18),(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3760⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3866,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R (R Z1121 u18 18) u54 54),Z4912,(R (R Z1121 u18 18) u54 54),(R (R Z1121 u18 18) u54 54)⟩,⟨Z1901,Z5849,Z1901,Z1901⟩,⟨Z2831,Z6981,Z2831,Z2831⟩⟩,⟨⟨Z266,Z4162,Z266,Z266⟩,⟨(R Z1304 u73 73),Z5319,(R Z1304 u73 73),(R Z1304 u73 73)⟩,⟨(R (R Z2108 u33 33) u57 57),(R Z6354 u18 18),(R (R Z2108 u33 33) u57 57),(R (R Z2108 u33 33) u57 57)⟩,⟨(R Z3103 u116 116),Z7277,(R Z3103 u116 116),(R Z3103 u116 116)⟩⟩,⟨⟨(R u75 Z544 75),Z4446,(R u75 Z544 75),(R u75 Z544 75)⟩,⟨(R u96 Z1450 96),Z5457,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u112 Z2287 112),(R (R Z6584 u54 54) u118 118),(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3321,Z7576,Z3321,Z3321⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4726,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u96 Z1607 96),Z5671,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u48 Z2460 48),(R Z6805 u18 18),(R u48 Z2460 48),(R u48 Z2460 48)⟩,⟨Z3575,(R (R Z7771 u54 54) u118 118),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u75 (R u65 Z116 65) 75),Z3884,(R u75 (R u65 Z116 65) 75),(R u75 (R u65 Z116 65) 75)⟩,⟨(R u7 Z1154 7),Z5028,(R u7 Z1154 7),(R u7 Z1154 7)⟩,⟨(R u98 Z1957 98),Z5955,(R u98 Z1957 98),(R u98 Z1957 98)⟩,⟨(R u113 Z2927 113),Z7021,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R Z296 u66 66),Z4230,(R Z296 u66 66),(R Z296 u66 66)⟩,⟨Z1348,Z5364,Z1348,Z1348⟩,⟨Z2172,Z6404,Z2172,Z2172⟩,⟨Z3144,(R Z7499 u18 18),Z3144,Z3144⟩⟩,⟨⟨(R Z588 u11 11),Z4518,(R Z588 u11 11),(R Z588 u11 11)⟩,⟨(R u77 Z1502 77),Z5526,(R u77 Z1502 77),(R u77 Z1502 77)⟩,⟨(R u77 Z2339 77),(R (R Z6634 u54 54) u118 118),(R u77 Z2339 77),(R u77 Z2339 77)⟩,⟨Z3384,(R (R Z7625 u54 54) u118 118),Z3384,Z3384⟩⟩,⟨⟨(R (R Z958 u17 17) u51 51),Z4767,(R (R Z958 u17 17) u51 51),(R (R Z958 u17 17) u51 51)⟩,⟨(R u96 Z1650 96),Z5707,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2485 112),Z6849,(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3645,(R (R Z7811 u54 54) u118 118),Z3645,Z3645⟩⟩⟩,⟨⟨⟨Z165,Z4030,Z165,Z165⟩,⟨(R Z1199 u71 71),Z5097,(R Z1199 u71 71),(R Z1199 u71 71)⟩,⟨Z2024,(R Z6020 u58 58),Z2024,Z2024⟩,⟨(R Z2994 u114 114),(R (R Z7212 u18 18) u58 58),(R Z2994 u114 114),(R Z2994 u114 114)⟩⟩,⟨⟨(R u7 Z360 7),Z4294,(R u7 Z360 7),(R u7 Z360 7)⟩,⟨Z1378,Z5391,Z1378,Z1378⟩,⟨(R u75 Z2224 75),Z6448,(R u75 Z2224 75),(R u75 Z2224 75)⟩,⟨Z3191,(R (R Z7519 u18 18) u58 58),Z3191,Z3191⟩⟩,⟨⟨(R u77 Z654 77),Z4598,(R u77 Z654 77),(R u77 Z654 77)⟩,⟨(R u32 Z1531 32),Z5563,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u112 Z2377 112),(R Z6717 u18 18),(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3452,(R Z7664 u58 58),Z3452,Z3452⟩⟩,⟨⟨Z988,Z4805,Z988,Z988⟩,⟨(R (R Z1786 u33 33) u51 51),Z5749,(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,⟨(R u52 (R u50 Z2639 50) 52),Z6904,(R u52 (R u50 Z2639 50) 52),(R u52 (R u50 Z2639 50) 52)⟩,Z3708⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4094,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u96 Z1241 96),Z5167,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u112 Z2058 112),(R Z6090 u58 58),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z3044,Z7258,Z3044,Z3044⟩⟩,⟨⟨Z472,Z4382,Z472,Z472⟩,⟨(R u75 Z1406 75),Z5418,(R u75 Z1406 75),(R u75 Z1406 75)⟩,⟨(R u48 Z2249 48),Z6489,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3258,(R (R (R Z7547 u18 18) u54 54) u118 118),Z3258,Z3258⟩⟩,⟨⟨(R u77 Z703 77),Z4662,(R u77 Z703 77),(R u77 Z703 77)⟩,⟨Z1572,Z5617,Z1572,Z1572⟩,⟨(R u48 Z2409 48),Z6757,(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3519,(R (R Z7700 u54 54) u118 118),Z3519,Z3519⟩⟩,⟨⟨(R Z1041 u116 116),Z4860,(R Z1041 u116 116),(R Z1041 u116 116)⟩,⟨(R u52 Z1828 52),Z5801,(R u52 Z1828 52),(R u52 Z1828 52)⟩,⟨(R Z2731 u118 118),(R (R (R Z6954 u18 18) u54 54) u118 118),(R Z2731 u118 118),(R Z2731 u118 118)⟩,Z3820⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3871,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1129,Z4919,Z1129,Z1129⟩,⟨Z1912,Z5857,Z1912,Z1912⟩,⟨Z2835,Z6990,Z2835,Z2835⟩⟩,⟨⟨Z275,Z4178,Z275,Z275⟩,⟨(R (R Z1329 u18 18) u58 58),Z5332,(R (R Z1329 u18 18) u58 58),(R (R Z1329 u18 18) u58 58)⟩,⟨(R Z2130 u97 97),(R Z6370 u18 18),(R Z2130 u97 97),(R Z2130 u97 97)⟩,⟨Z3109,(R (R Z7286 u54 54) u118 118),Z3109,Z3109⟩⟩,⟨⟨(R u75 Z548 75),Z4462,(R u75 Z548 75),(R u75 Z548 75)⟩,⟨(R u96 Z1457 96),Z5480,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2309,(R Z6592 u58 58),Z2309,Z2309⟩,⟨Z3327,(R Z7585 u58 58),Z3327,Z3327⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4736,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u32 Z1628 32),Z5684,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u112 Z2473 112),(R (R Z6813 u54 54) u118 118),(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3595,(R (R Z7787 u54 54) u118 118),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u75 (R u65 Z129 65) 75),Z3978,(R u75 (R u65 Z129 65) 75),(R u75 (R u65 Z129 65) 75)⟩,⟨(R u7 Z1167 7),Z5062,(R u7 Z1167 7),(R u7 Z1167 7)⟩,⟨Z1977,(R Z5974 u18 18),Z1977,Z1977⟩,⟨(R u113 Z2934 113),(R (R Z7030 u54 54) u118 118),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u7 Z309 7),Z4246,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1352,Z5370,Z1352,Z1352⟩,⟨(R u98 Z2180 98),Z6418,(R u98 Z2180 98),(R u98 Z2180 98)⟩,⟨Z3151,(R Z7504 u18 18),Z3151,Z3151⟩⟩,⟨⟨(R u75 Z594 75),Z4534,(R u75 Z594 75),(R u75 Z594 75)⟩,⟨Z1507,Z5537,Z1507,Z1507⟩,⟨(R u48 Z2349 48),Z6648,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3394,Z7636,Z3394,Z3394⟩⟩,⟨⟨Z967,Z4773,Z967,Z967⟩,⟨(R u96 Z1654 96),Z5724,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u113 Z2514 113),Z6861,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3663,(R (R Z7825 u54 54) u118 118),Z3663,Z3663⟩⟩⟩,⟨⟨⟨Z177,Z4046,Z177,Z177⟩,⟨(R u32 Z1209 32),Z5109,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R Z2028 u71 71),Z6035,(R Z2028 u71 71),(R Z2028 u71 71)⟩,⟨Z2999,Z7216,Z2999,Z2999⟩⟩,⟨⟨Z395,Z4310,Z395,Z395⟩,⟨(R u75 Z1389 75),Z5396,(R u75 Z1389 75),(R u75 Z1389 75)⟩,⟨Z2229,Z6460,Z2229,Z2229⟩,⟨(R Z3210 u118 118),(R Z7532 u18 18),(R Z3210 u118 118),(R Z3210 u118 118)⟩⟩,⟨⟨(R u77 Z664 77),Z4614,(R u77 Z664 77),(R u77 Z664 77)⟩,⟨(R u32 Z1535 32),Z5573,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u112 Z2387 112),Z6724,(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3460,(R Z7670 u58 58),Z3460,Z3460⟩⟩,⟨⟨Z1016,Z4814,Z1016,Z1016⟩,⟨Z1796,Z5764,Z1796,Z1796⟩,⟨(R u52 (R u50 Z2643 50) 52),Z6909,(R u52 (R u50 Z2643 50) 52),(R u52 (R u50 Z2643 50) 52)⟩,Z3722⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4110,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u96 Z1247 96),Z5212,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u112 Z2067 112),Z6185,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z3048,Z7263,Z3048,Z3048⟩⟩,⟨⟨Z481,Z4398,Z481,Z481⟩,⟨(R u32 Z1419 32),Z5424,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u48 Z2259 48),Z6508,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3264,(R (R (R Z7557 u18 18) u54 54) u118 118),Z3264,Z3264⟩⟩,⟨⟨Z723,Z4678,Z723,Z723⟩,⟨(R u32 Z1578 32),Z5624,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u112 Z2429 112),Z6762,(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3525,(R (R Z7707 u54 54) u118 118),Z3525,Z3525⟩⟩,⟨⟨(R (R Z1065 u17 17) u53 53),Z4875,(R (R Z1065 u17 17) u53 53),(R (R Z1065 u17 17) u53 53)⟩,⟨Z1851,Z5818,Z1851,Z1851⟩,⟨Z2797,(R Z6958 u18 18),Z2797,Z2797⟩,Z3824⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3876,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1143 u118 118),Z4926,(R Z1143 u118 118),(R Z1143 u118 118)⟩,⟨(R Z1920 u97 97),Z5864,(R Z1920 u97 97),(R Z1920 u97 97)⟩,⟨Z2839,Z7008,Z2839,Z2839⟩⟩,⟨⟨Z282,Z4194,Z282,Z282⟩,⟨Z1336,Z5339,Z1336,Z1336⟩,⟨(R (R Z2135 u73 73) u97 97),(R Z6376 u18 18),(R (R Z2135 u73 73) u97 97),(R (R Z2135 u73 73) u97 97)⟩,⟨(R (R Z3131 u53 53) u57 57),(R Z7489 u18 18),(R (R Z3131 u53 53) u57 57),(R (R Z3131 u53 53) u57 57)⟩⟩,⟨⟨(R u75 Z558 75),Z4482,(R u75 Z558 75),(R u75 Z558 75)⟩,⟨Z1475,Z5484,Z1475,Z1475⟩,⟨Z2327,Z6603,Z2327,Z2327⟩,⟨Z3335,Z7601,Z3335,Z3335⟩⟩,⟨⟨Z920,Z4751,Z920,Z920⟩,⟨(R u32 Z1642 32),Z5699,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2477 112),Z6822,(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3615,Z7792,Z3615,Z3615⟩⟩⟩,⟨⟨⟨Z154,Z3994,Z154,Z154⟩,⟨Z1185,Z5071,Z1185,Z1185⟩,⟨(R u7 Z1996 7),Z5994,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2942,(R Z7202 u18 18),Z2942,Z2942⟩⟩,⟨⟨(R u7 Z322 7),Z4262,(R u7 Z322 7),(R u7 Z322 7)⟩,⟨Z1356,Z5376,Z1356,Z1356⟩,⟨Z2191,(R (R Z6432 u54 54) u118 118),Z2191,Z2191⟩,⟨Z3155,(R (R Z7509 u18 18) u58 58),Z3155,Z3155⟩⟩,⟨⟨Z606,Z4558,Z606,Z606⟩,⟨(R u77 Z1511 77),Z5543,(R u77 Z1511 77),(R u77 Z1511 77)⟩,⟨(R u48 Z2359 48),(R (R Z6684 u54 54) u118 118),(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3415,Z7641,Z3415,Z3415⟩⟩,⟨⟨Z972,Z4778,Z972,Z972⟩,⟨(R u96 Z1658 96),Z5733,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R (R u113 (R Z2521 u97 97) 113) u114 114),(R (R Z6874 u54 54) u118 118),(R (R u113 (R Z2521 u97 97) 113) u114 114),(R (R u113 (R Z2521 u97 97) 113) u114 114)⟩,⟨Z3671,(R Z7830 u58 58),Z3671,Z3671⟩⟩⟩,⟨⟨⟨Z187,Z4062,Z187,Z187⟩,⟨(R u32 Z1218 32),Z5139,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u48 Z2035 48),Z6053,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z3018,Z7231,Z3018,Z3018⟩⟩,⟨⟨(R Z403 u71 71),Z4338,(R Z403 u71 71),(R Z403 u71 71)⟩,⟨(R u75 Z1396 75),Z5408,(R u75 Z1396 75),(R u75 Z1396 75)⟩,⟨(R u75 Z2233 75),(R (R Z6473 u54 54) u118 118),(R u75 Z2233 75),(R u75 Z2233 75)⟩,⟨Z3235,(R Z7537 u18 18),Z3235,Z3235⟩⟩,⟨⟨(R u77 (R Z669 u73 73) 77),Z4630,(R u77 (R Z669 u73 73) 77),(R u77 (R Z669 u73 73) 77)⟩,⟨(R u96 Z1549 96),Z5581,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2401,Z6729,Z2401,Z2401⟩,⟨Z3467,(R (R Z7680 u54 54) u118 118),Z3467,Z3467⟩⟩,⟨⟨Z1023,Z4820,Z1023,Z1023⟩,⟨Z1801,Z5776,Z1801,Z1801⟩,⟨(R u52 Z2647 52),(R Z6914 u58 58),(R u52 Z2647 52),(R u52 Z2647 52)⟩,Z3741⟩⟩,⟨⟨⟨(R u77 (R u65 Z237 65) 77),Z4126,(R u77 (R u65 Z237 65) 77),(R u77 (R u65 Z237 65) 77)⟩,⟨Z1260,Z5225,Z1260,Z1260⟩,⟨(R u112 Z2074 112),Z6202,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R Z3075 u58 58),Z7268,(R Z3075 u58 58),(R Z3075 u58 58)⟩⟩,⟨⟨Z498,Z4414,Z498,Z498⟩,⟨(R u32 Z1426 32),Z5435,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u112 Z2273 112),(R Z6524 u58 58),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨(R u48 (R u32 Z3284 32) 48),(R (R Z7561 u18 18) u58 58),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨(R u77 (R u75 Z763 75) 77),Z4694,(R u77 (R u75 Z763 75) 77),(R u77 (R u75 Z763 75) 77)⟩,⟨(R u96 Z1599 96),Z5642,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u112 Z2433 112),(R Z6795 u18 18),(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3557,Z7714,Z3557,Z3557⟩⟩,⟨⟨Z1071,Z4882,Z1071,Z1071⟩,⟨(R Z1869 u116 116),Z5825,(R Z1869 u116 116),(R Z1869 u116 116)⟩,⟨(R (R Z2813 u51 51) u53 53),Z6971,(R (R Z2813 u51 51) u53 53),(R (R Z2813 u51 51) u53 53)⟩,Z3852⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3860,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1093,Z4907,Z1093,Z1093⟩,⟨(R (R Z1896 u33 33) u53 53),Z5832,(R (R Z1896 u33 33) u53 53),(R (R Z1896 u33 33) u53 53)⟩,⟨Z2827,Z6978,Z2827,Z2827⟩⟩,⟨⟨Z261,Z4150,Z261,Z261⟩,⟨Z1281,Z5291,Z1281,Z1281⟩,⟨Z2096,(R Z6349 u18 18),Z2096,Z2096⟩,⟨(R Z3099 u116 116),Z7274,(R Z3099 u116 116),(R Z3099 u116 116)⟩⟩,⟨⟨(R (R Z509 u66 66) u73 73),Z4434,(R (R Z509 u66 66) u73 73),(R (R Z509 u66 66) u73 73)⟩,⟨(R u96 Z1444 96),Z5446,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u112 Z2281 112),Z6576,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3317,(R Z7566 u18 18),Z3317,Z3317⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4714,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u96 Z1604 96),Z5662,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨Z2453,(R Z6802 u18 18),Z2453,Z2453⟩,⟨Z3566,(R (R Z7726 u54 54) u118 118),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3881,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1148,Z4945,Z1148,Z1148⟩,⟨(R (R Z1950 u34 34) u54 54),Z5870,(R (R Z1950 u34 34) u54 54),(R (R Z1950 u34 34) u54 54)⟩,⟨(R (R Z2892 u116 116) u118 118),Z7015,(R (R Z2892 u116 116) u118 118),(R (R Z2892 u116 116) u118 118)⟩⟩,⟨⟨Z293,Z4218,Z293,Z293⟩,⟨Z1342,Z5360,Z1342,Z1342⟩,⟨(R u98 Z2167 98),(R (R Z6390 u18 18) u58 58),(R u98 Z2167 98),(R u98 Z2167 98)⟩,⟨Z3139,(R (R (R Z7496 u18 18) u54 54) u118 118),Z3139,Z3139⟩⟩,⟨⟨(R u75 (R Z564 u73 73) 75),Z4502,(R u75 (R Z564 u73 73) 75),(R u75 (R Z564 u73 73) 75)⟩,⟨(R u77 Z1498 77),Z5516,(R u77 Z1498 77),(R u77 Z1498 77)⟩,⟨(R u77 Z2336 77),Z6624,(R u77 Z2336 77),(R u77 Z2336 77)⟩,⟨Z3352,Z7614,Z3352,Z3352⟩⟩,⟨⟨Z936,Z4761,Z936,Z936⟩,⟨(R u96 Z1647 96),Z5704,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 Z2482 112),Z6832,(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3620,(R (R Z7808 u54 54) u118 118),Z3620,Z3620⟩⟩⟩,⟨⟨⟨Z162,Z4014,Z162,Z162⟩,⟨Z1196,Z5094,Z1196,Z1196⟩,⟨Z2015,Z6014,Z2015,Z2015⟩,⟨Z2988,(R Z7208 u18 18),Z2988,Z2988⟩⟩,⟨⟨(R u7 Z356 7),Z4282,(R u7 Z356 7),(R u7 Z356 7)⟩,⟨Z1369,Z5383,Z1369,Z1369⟩,⟨Z2217,(R Z6440 u58 58),Z2217,Z2217⟩,⟨(R Z3182 u54 54),(R Z7515 u18 18),(R Z3182 u54 54),(R Z3182 u54 54)⟩⟩,⟨⟨(R u77 Z648 77),Z4586,(R u77 Z648 77),(R u77 Z648 77)⟩,⟨(R u32 Z1521 32),Z5560,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u48 Z2364 48),(R Z6704 u58 58),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3436,Z7658,Z3436,Z3436⟩⟩,⟨⟨Z984,Z4794,Z984,Z984⟩,⟨(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u114 114),Z5744,(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1763 u66 66) u97 97) 98) u114 114)⟩,⟨(R u113 Z2616 113),(R Z6881 u58 58),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3703,(R (R Z7848 u54 54) u118 118),Z3703,Z3703⟩⟩⟩,⟨⟨⟨(R Z193 u66 66),Z4082,(R Z193 u66 66),(R Z193 u66 66)⟩,⟨(R u96 Z1235 96),Z5159,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u48 Z2047 48),Z6076,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z3035,(R (R Z7243 u54 54) u118 118),Z3035,Z3035⟩⟩,⟨⟨(R u1 Z426 1),Z4370,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u75 Z1402 75),Z5414,(R u75 Z1402 75),(R u75 Z1402 75)⟩,⟨(R u48 Z2243 48),(R Z6481 u58 58),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3251,(R (R Z7543 u18 18) u58 58),Z3251,Z3251⟩⟩,⟨⟨(R Z695 u13 13),Z4650,(R Z695 u13 13),(R Z695 u13 13)⟩,⟨(R u96 Z1560 96),Z5599,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u48 Z2406 48),Z6753,(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3506,(R Z7686 u58 58),Z3506,Z3506⟩⟩,⟨⟨(R Z1038 u116 116),Z4850,(R Z1038 u116 116),(R Z1038 u116 116)⟩,⟨(R Z1815 u97 97),Z5786,(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨(R u113 Z2724 113),(R Z6948 u18 18),(R u113 Z2724 113),(R u113 Z2724 113)⟩,Z3762⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z3868,(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨Z1122,Z4913,Z1122,Z1122⟩,⟨Z1905,Z5854,Z1905,Z1905⟩,⟨Z2832,Z6985,Z2832,Z2832⟩⟩,⟨⟨Z267,Z4166,Z267,Z267⟩,⟨(R Z1305 u73 73),Z5322,(R Z1305 u73 73),(R Z1305 u73 73)⟩,⟨(R (R Z2109 u33 33) u57 57),(R Z6358 u18 18),(R (R Z2109 u33 33) u57 57),(R (R Z2109 u33 33) u57 57)⟩,⟨(R Z3104 u116 116),(R (R Z7283 u54 54) u118 118),(R Z3104 u116 116),(R Z3104 u116 116)⟩⟩,⟨⟨(R u75 Z545 75),Z4450,(R u75 Z545 75),(R u75 Z545 75)⟩,⟨(R u96 Z1451 96),Z5458,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2292,Z6586,Z2292,Z2292⟩,⟨Z3323,Z7579,Z3323,Z3323⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4730,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u96 Z1608 96),Z5679,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u48 Z2464 48),Z6806,(R u48 Z2464 48),(R u48 Z2464 48)⟩,⟨Z3578,Z7774,Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3885,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u7 Z1160 7),Z5053,(R u7 Z1160 7),(R u7 Z1160 7)⟩,⟨(R u98 Z1963 98),Z5956,(R u98 Z1963 98),(R u98 Z1963 98)⟩,⟨(R u113 Z2928 113),(R (R Z7027 u54 54) u118 118),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R Z298 u66 66),Z4234,(R Z298 u66 66),(R Z298 u66 66)⟩,⟨Z1349,Z5365,Z1349,Z1349⟩,⟨(R u98 Z2176 98),Z6408,(R u98 Z2176 98),(R u98 Z2176 98)⟩,⟨Z3146,(R Z7500 u18 18),Z3146,Z3146⟩⟩,⟨⟨(R Z590 u11 11),Z4522,(R Z590 u11 11),(R Z590 u11 11)⟩,⟨Z1503,Z5529,Z1503,Z1503⟩,⟨(R u77 Z2340 77),(R (R Z6636 u54 54) u118 118),(R u77 Z2340 77),(R u77 Z2340 77)⟩,⟨Z3385,(R (R Z7626 u54 54) u118 118),Z3385,Z3385⟩⟩,⟨⟨(R (R Z959 u17 17) u51 51),Z4768,(R (R Z959 u17 17) u51 51),(R (R Z959 u17 17) u51 51)⟩,⟨(R u96 Z1651 96),Z5713,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2487 112),(R (R Z6851 u54 54) u118 118),(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3647,Z7813,Z3647,Z3647⟩⟩⟩,⟨⟨⟨Z172,Z4034,Z172,Z172⟩,⟨(R Z1200 u71 71),Z5101,(R Z1200 u71 71),(R Z1200 u71 71)⟩,⟨(R Z2025 u71 71),Z6022,(R Z2025 u71 71),(R Z2025 u71 71)⟩,⟨(R Z2996 u114 114),(R Z7213 u18 18),(R Z2996 u114 114),(R Z2996 u114 114)⟩⟩,⟨⟨Z372,Z4298,Z372,Z372⟩,⟨Z1382,Z5392,Z1382,Z1382⟩,⟨(R u75 Z2225 75),Z6449,(R u75 Z2225 75),(R u75 Z2225 75)⟩,⟨(R Z3206 u118 118),(R Z7520 u18 18),(R Z3206 u118 118),(R Z3206 u118 118)⟩⟩,⟨⟨(R u77 Z658 77),Z4602,(R u77 Z658 77),(R u77 Z658 77)⟩,⟨(R u32 Z1532 32),Z5564,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u112 Z2378 112),Z6718,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3454,Z7665,Z3454,Z3454⟩⟩,⟨⟨Z989,Z4807,Z989,Z989⟩,⟨(R (R Z1788 u33 33) u51 51),Z5750,(R (R Z1788 u33 33) u51 51),(R (R Z1788 u33 33) u51 51)⟩,⟨(R u52 (R u50 Z2640 50) 52),Z6905,(R u52 (R u50 Z2640 50) 52),(R u52 (R u50 Z2640 50) 52)⟩,Z3710⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4098,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u96 Z1242 96),Z5171,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u112 Z2061 112),(R Z6092 u58 58),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z3045,(R (R Z7260 u54 54) u118 118),Z3045,Z3045⟩⟩,⟨⟨Z475,Z4386,Z475,Z475⟩,⟨Z1408,Z5420,Z1408,Z1408⟩,⟨(R u48 Z2253 48),Z6498,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3260,(R Z7548 u18 18),Z3260,Z3260⟩⟩,⟨⟨(R u77 Z704 77),Z4666,(R u77 Z704 77),(R u77 Z704 77)⟩,⟨(R u32 Z1573 32),Z5618,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u48 Z2410 48),(R (R Z6759 u54 54) u118 118),(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3521,Z7701,Z3521,Z3521⟩⟩,⟨⟨Z1042,Z4868,Z1042,Z1042⟩,⟨(R u98 Z1845 98),Z5813,(R u98 Z1845 98),(R u98 Z1845 98)⟩,⟨Z2787,(R Z6955 u18 18),Z2787,Z2787⟩,Z3821⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u73 73) u97 97),Z3873,(R (R (R (R u65 Z34 65) u66 66) u73 73) u97 97),(R (R (R (R u65 Z34 65) u66 66) u73 73) u97 97)⟩,⟨Z1133,Z4920,Z1133,Z1133⟩,⟨Z1913,Z5859,Z1913,Z1913⟩,⟨Z2836,Z6991,Z2836,Z2836⟩⟩,⟨⟨Z276,Z4182,Z276,Z276⟩,⟨(R Z1330 u58 58),Z5335,(R Z1330 u58 58),(R Z1330 u58 58)⟩,⟨(R (R Z2131 u73 73) u97 97),(R Z6373 u18 18),(R (R Z2131 u73 73) u97 97),(R (R Z2131 u73 73) u97 97)⟩,⟨Z3115,(R Z7287 u58 58),Z3115,Z3115⟩⟩,⟨⟨(R u75 Z555 75),Z4466,(R u75 Z555 75),(R u75 Z555 75)⟩,⟨(R u96 Z1458 96),Z5481,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2312,Z6596,Z2312,Z2312⟩,⟨Z3328,Z7586,Z3328,Z3328⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4737,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u32 Z1634 32),Z5686,(R u32 Z1634 32),(R u32 Z1634 32)⟩,⟨(R u112 Z2474 112),Z6818,(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3596,(R (R (R Z7788 u54 54) u58 58) u118 118),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3982,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1175,Z5063,Z1175,Z1175⟩,⟨Z1989,Z5978,Z1989,Z1989⟩,⟨(R u113 Z2936 113),Z7032,(R u113 Z2936 113),(R u113 Z2936 113)⟩⟩,⟨⟨(R u7 Z310 7),Z4250,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨Z1353,Z5371,Z1353,Z1353⟩,⟨(R u98 Z2182 98),Z6420,(R u98 Z2182 98),(R u98 Z2182 98)⟩,⟨Z3152,(R Z7505 u18 18),Z3152,Z3152⟩⟩,⟨⟨(R u75 Z599 75),Z4538,(R u75 Z599 75),(R u75 Z599 75)⟩,⟨(R u77 Z1508 77),Z5538,(R u77 Z1508 77),(R u77 Z1508 77)⟩,⟨(R u48 Z2350 48),Z6652,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3395,(R (R Z7638 u54 54) u118 118),Z3395,Z3395⟩⟩,⟨⟨Z968,Z4774,Z968,Z968⟩,⟨(R u96 Z1655 96),Z5725,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u113 Z2515 113),(R (R Z6864 u54 54) u118 118),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3665,(R (R Z7826 u54 54) u118 118),Z3665,Z3665⟩⟩⟩,⟨⟨⟨Z184,Z4050,Z184,Z184⟩,⟨(R u32 Z1212 32),Z5114,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R Z2029 u71 71),(R Z6046 u18 18),(R Z2029 u71 71),(R Z2029 u71 71)⟩,⟨Z3005,(R (R Z7222 u54 54) u118 118),Z3005,Z3005⟩⟩,⟨⟨Z398,Z4314,Z398,Z398⟩,⟨Z1390,Z5404,Z1390,Z1390⟩,⟨(R u75 Z2230 75),Z6462,(R u75 Z2230 75),(R u75 Z2230 75)⟩,⟨Z3211,(R (R (R Z7534 u18 18) u54 54) u118 118),Z3211,Z3211⟩⟩,⟨⟨(R u77 (R Z665 u73 73) 77),Z4618,(R u77 (R Z665 u73 73) 77),(R u77 (R Z665 u73 73) 77)⟩,⟨(R u96 Z1546 96),Z5574,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u112 Z2388 112),(R (R Z6726 u54 54) u118 118),(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3462,Z7671,Z3462,Z3462⟩⟩,⟨⟨Z1017,Z4816,Z1017,Z1017⟩,⟨Z1797,Z5765,Z1797,Z1797⟩,⟨(R u52 (R u50 Z2644 50) 52),Z6910,(R u52 (R u50 Z2644 50) 52),(R u52 (R u50 Z2644 50) 52)⟩,Z3733⟩⟩,⟨⟨⟨(R u77 (R u65 Z225 65) 77),Z4114,(R u77 (R u65 Z225 65) 77),(R u77 (R u65 Z225 65) 77)⟩,⟨Z1250,Z5214,Z1250,Z1250⟩,⟨(R u112 Z2070 112),Z6186,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z3049,Z7264,Z3049,Z3049⟩⟩,⟨⟨Z482,Z4402,Z482,Z482⟩,⟨(R u32 Z1420 32),Z5425,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u48 Z2260 48),(R (R Z6514 u54 54) u118 118),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨(R u48 (R u32 Z3274 32) 48),(R (R (R (R Z7558 u18 18) u54 54) u58 58) u118 118),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨Z724,Z4682,Z724,Z724⟩,⟨(R u32 Z1580 32),Z5627,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u112 Z2430 112),Z6763,(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3533,Z7708,Z3533,Z3533⟩⟩,⟨⟨(R (R Z1067 u17 17) u53 53),Z4877,(R (R Z1067 u17 17) u53 53),(R (R Z1067 u17 17) u53 53)⟩,⟨Z1853,Z5822,Z1853,Z1853⟩,⟨Z2807,Z6960,Z2807,Z2807⟩,Z3825⟩⟩⟩,⟨⟨⟨⟨Z88,Z3877,Z88,Z88⟩,⟨(R Z1144 u118 118),Z4929,(R Z1144 u118 118),(R Z1144 u118 118)⟩,⟨(R Z1922 u97 97),Z5865,(R Z1922 u97 97),(R Z1922 u97 97)⟩,⟨(R Z2864 u54 54),Z7009,(R Z2864 u54 54),(R Z2864 u54 54)⟩⟩,⟨⟨Z283,Z4198,Z283,Z283⟩,⟨Z1337,Z5342,Z1337,Z1337⟩,⟨Z2136,(R (R (R Z6381 u18 18) u54 54) u118 118),Z2136,Z2136⟩,⟨Z3132,(R Z7490 u18 18),Z3132,Z3132⟩⟩,⟨⟨(R u75 (R Z559 u73 73) 75),Z4486,(R u75 (R Z559 u73 73) 75),(R u75 (R Z559 u73 73) 75)⟩,⟨Z1484,Z5489,Z1484,Z1484⟩,⟨(R u77 Z2328 77),(R (R Z6612 u54 54) u118 118),(R u77 Z2328 77),(R u77 Z2328 77)⟩,⟨Z3337,(R Z7602 u58 58),Z3337,Z3337⟩⟩,⟨⟨(R Z931 u114 114),Z4754,(R Z931 u114 114),(R Z931 u114 114)⟩,⟨(R u96 Z1643 96),Z5700,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2478 112),(R (R Z6824 u54 54) u118 118),(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3616,Z7796,Z3616,Z3616⟩⟩⟩,⟨⟨⟨Z158,Z3998,Z158,Z158⟩,⟨Z1187,Z5072,Z1187,Z1187⟩,⟨Z2004,Z5996,Z2004,Z2004⟩,⟨Z2973,(R Z7203 u18 18),Z2973,Z2973⟩⟩,⟨⟨(R u7 Z323 7),Z4266,(R u7 Z323 7),(R u7 Z323 7)⟩,⟨Z1357,Z5377,Z1357,Z1357⟩,⟨Z2197,Z6433,Z2197,Z2197⟩,⟨Z3156,(R Z7510 u18 18),Z3156,Z3156⟩⟩,⟨⟨Z607,Z4566,Z607,Z607⟩,⟨(R u77 Z1512 77),Z5547,(R u77 Z1512 77),(R u77 Z1512 77)⟩,⟨(R u48 Z2360 48),(R (R Z6688 u54 54) u118 118),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3418,Z7652,Z3418,Z3418⟩⟩,⟨⟨Z979,Z4779,Z979,Z979⟩,⟨(R u98 Z1749 98),Z5738,(R u98 Z1749 98),(R u98 Z1749 98)⟩,⟨(R u113 Z2612 113),(R (R (R Z6875 u54 54) u58 58) u118 118),(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3672,(R (R (R Z7843 u54 54) u58 58) u118 118),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R Z188 u66 66),Z4066,(R Z188 u66 66),(R Z188 u66 66)⟩,⟨(R u32 Z1219 32),Z5140,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u48 Z2038 48),Z6054,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R (R Z3023 u51 51) u57 57),(R (R Z7233 u54 54) u118 118),(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩⟩,⟨⟨(R Z404 u71 71),Z4346,(R Z404 u71 71),(R Z404 u71 71)⟩,⟨(R u75 Z1398 75),Z5409,(R u75 Z1398 75),(R u75 Z1398 75)⟩,⟨(R u75 Z2234 75),(R (R Z6476 u54 54) u118 118),(R u75 Z2234 75),(R u75 Z2234 75)⟩,⟨Z3236,(R Z7538 u18 18),Z3236,Z3236⟩⟩,⟨⟨(R u77 (R Z670 u73 73) 77),Z4634,(R u77 (R Z670 u73 73) 77),(R u77 (R Z670 u73 73) 77)⟩,⟨(R u96 Z1556 96),Z5582,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u48 Z2402 48),Z6730,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3500,(R (R Z7681 u54 54) u118 118),Z3500,Z3500⟩⟩,⟨⟨Z1027,Z4829,Z1027,Z1027⟩,⟨Z1810,Z5779,Z1810,Z1810⟩,⟨(R u52 Z2648 52),Z6915,(R u52 Z2648 52),(R u52 Z2648 52)⟩,Z3756⟩⟩,⟨⟨⟨(R u77 (R u65 Z238 65) 77),Z4130,(R u77 (R u65 Z238 65) 77),(R u77 (R u65 Z238 65) 77)⟩,⟨(R (R Z1276 u17 17) u57 57),Z5229,(R (R Z1276 u17 17) u57 57),(R (R Z1276 u17 17) u57 57)⟩,⟨(R u112 Z2076 112),Z6206,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z3081,(R Z7269 u58 58),Z3081,Z3081⟩⟩,⟨⟨Z501,Z4418,Z501,Z501⟩,⟨(R u32 Z1430 32),Z5436,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u112 Z2274 112),Z6532,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨(R u112 (R u96 Z3300 96) 112),(R Z7562 u18 18),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨(R u77 Z766 77),Z4698,(R u77 Z766 77),(R u77 Z766 77)⟩,⟨(R u96 Z1600 96),Z5646,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u112 Z2434 112),(R Z6797 u18 18),(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3559,(R Z7715 u58 58),Z3559,Z3559⟩⟩,⟨⟨Z1077,Z4897,Z1077,Z1077⟩,⟨Z1871,Z5826,Z1871,Z1871⟩,⟨Z2815,Z6973,Z2815,Z2815⟩,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3861,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1094,Z4910,Z1094,Z1094⟩,⟨(R (R Z1897 u33 33) u53 53),Z5834,(R (R Z1897 u33 33) u53 53),(R (R Z1897 u33 33) u53 53)⟩,⟨Z2829,(R Z6979 u58 58),Z2829,Z2829⟩⟩,⟨⟨Z262,Z4154,Z262,Z262⟩,⟨(R Z1301 u73 73),Z5309,(R Z1301 u73 73),(R Z1301 u73 73)⟩,⟨(R (R Z2104 u33 33) u57 57),(R Z6350 u18 18),(R (R Z2104 u33 33) u57 57),(R (R Z2104 u33 33) u57 57)⟩,⟨(R Z3100 u116 116),(R Z7275 u58 58),(R Z3100 u116 116),(R Z3100 u116 116)⟩⟩,⟨⟨(R (R Z510 u66 66) u73 73),Z4438,(R (R Z510 u66 66) u73 73),(R (R Z510 u66 66) u73 73)⟩,⟨(R u96 Z1445 96),Z5453,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u112 Z2285 112),(R (R Z6581 u54 54) u118 118),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3319,Z7567,Z3319,Z3319⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4718,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u96 Z1605 96),Z5668,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u48 Z2456 48),(R (R Z6803 u18 18) u58 58),(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3569,Z7728,Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3882,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1149,Z4971,Z1149,Z1149⟩,⟨(R u98 Z1951 98),Z5871,(R u98 Z1951 98),(R u98 Z1951 98)⟩,⟨(R u113 Z2921 113),(R (R Z7017 u54 54) u118 118),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R Z294 u66 66),Z4222,(R Z294 u66 66),(R Z294 u66 66)⟩,⟨Z1343,Z5362,Z1343,Z1343⟩,⟨(R u98 Z2170 98),Z6401,(R u98 Z2170 98),(R u98 Z2170 98)⟩,⟨Z3141,(R Z7497 u18 18),Z3141,Z3141⟩⟩,⟨⟨Z565,Z4510,Z565,Z565⟩,⟨Z1499,Z5520,Z1499,Z1499⟩,⟨(R u77 Z2337 77),Z6628,(R u77 Z2337 77),(R u77 Z2337 77)⟩,⟨Z3375,(R (R Z7623 u54 54) u118 118),Z3375,Z3375⟩⟩,⟨⟨Z941,Z4762,Z941,Z941⟩,⟨(R u96 Z1648 96),Z5705,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2483 112),(R (R Z6834 u54 54) u118 118),(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3642,(R (R (R Z7809 u54 54) u58 58) u118 118),Z3642,Z3642⟩⟩⟩,⟨⟨⟨Z163,Z4018,Z163,Z163⟩,⟨(R Z1197 u71 71),Z5095,(R Z1197 u71 71),(R Z1197 u71 71)⟩,⟨Z2017,Z6016,Z2017,Z2017⟩,⟨Z2991,(R (R (R Z7210 u18 18) u54 54) u118 118),Z2991,Z2991⟩⟩,⟨⟨(R u7 Z357 7),Z4286,(R u7 Z357 7),(R u7 Z357 7)⟩,⟨Z1371,Z5385,Z1371,Z1371⟩,⟨(R u75 Z2219 75),Z6442,(R u75 Z2219 75),(R u75 Z2219 75)⟩,⟨(R (R Z3184 u54 54) u58 58),(R (R (R Z7517 u18 18) u54 54) u118 118),(R (R Z3184 u54 54) u58 58),(R (R Z3184 u54 54) u58 58)⟩⟩,⟨⟨(R u77 Z652 77),Z4590,(R u77 Z652 77),(R u77 Z652 77)⟩,⟨(R u32 Z1522 32),Z5561,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u112 Z2375 112),(R Z6708 u58 58),(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3437,(R (R Z7662 u54 54) u118 118),Z3437,Z3437⟩⟩,⟨⟨Z985,Z4799,Z985,Z985⟩,⟨Z1765,Z5747,Z1765,Z1765⟩,⟨(R u113 Z2617 113),Z6883,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3704,Z7851,Z3704,Z3704⟩⟩⟩,⟨⟨⟨Z194,Z4086,Z194,Z194⟩,⟨(R u96 Z1236 96),Z5160,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u48 Z2048 48),(R (R Z6082 u54 54) u118 118),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z3038,Z7244,Z3038,Z3038⟩⟩,⟨⟨Z459,Z4374,Z459,Z459⟩,⟨(R u75 Z1403 75),Z5415,(R u75 Z1403 75),(R u75 Z1403 75)⟩,⟨(R u48 Z2247 48),Z6486,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3252,(R Z7544 u18 18),Z3252,Z3252⟩⟩,⟨⟨Z697,Z4654,Z697,Z697⟩,⟨(R u96 Z1561 96),Z5600,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u48 Z2407 48),Z6755,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3509,Z7697,Z3509,Z3509⟩⟩,⟨⟨(R Z1039 u116 116),Z4851,(R Z1039 u116 116),(R Z1039 u116 116)⟩,⟨(R Z1817 u97 97),Z5787,(R Z1817 u97 97),(R Z1817 u97 97)⟩,⟨(R u113 Z2725 113),(R Z6951 u18 18),(R u113 Z2725 113),(R u113 Z2725 113)⟩,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3869,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1126,Z4915,Z1126,Z1126⟩,⟨Z1906,Z5855,Z1906,Z1906⟩,⟨Z2833,(R (R Z6987 u54 54) u118 118),Z2833,Z2833⟩⟩,⟨⟨Z268,Z4170,Z268,Z268⟩,⟨(R Z1306 u73 73),Z5326,(R Z1306 u73 73),(R Z1306 u73 73)⟩,⟨Z2110,(R Z6366 u18 18),Z2110,Z2110⟩,⟨Z3105,(R (R (R Z7284 u54 54) u58 58) u118 118),Z3105,Z3105⟩⟩,⟨⟨(R u75 Z546 75),Z4454,(R u75 Z546 75),(R u75 Z546 75)⟩,⟨(R u96 Z1452 96),Z5459,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2295,Z6588,Z2295,Z2295⟩,⟨Z3325,(R (R Z7583 u54 54) u118 118),Z3325,Z3325⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4733,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1624,Z5681,Z1624,Z1624⟩,⟨(R u48 Z2471 48),Z6807,(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3589,(R (R Z7777 u54 54) u118 118),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3886,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1161,Z5057,Z1161,Z1161⟩,⟨(R u98 Z1968 98),Z5962,(R u98 Z1968 98),(R u98 Z1968 98)⟩,⟨(R u113 Z2930 113),(R (R (R Z7028 u54 54) u58 58) u118 118),(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨(R Z299 u66 66),Z4238,(R Z299 u66 66),(R Z299 u66 66)⟩,⟨Z1350,Z5368,Z1350,Z1350⟩,⟨(R u98 Z2177 98),Z6414,(R u98 Z2177 98),(R u98 Z2177 98)⟩,⟨Z3147,(R Z7501 u18 18),Z3147,Z3147⟩⟩,⟨⟨Z591,Z4526,Z591,Z591⟩,⟨(R u77 Z1504 77),Z5531,(R u77 Z1504 77),(R u77 Z1504 77)⟩,⟨(R u77 Z2341 77),Z6638,(R u77 Z2341 77),(R u77 Z2341 77)⟩,⟨Z3388,Z7628,Z3388,Z3388⟩⟩,⟨⟨(R (R Z960 u17 17) u51 51),Z4769,(R (R Z960 u17 17) u51 51),(R (R Z960 u17 17) u51 51)⟩,⟨(R u96 Z1652 96),Z5714,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u113 Z2511 113),Z6855,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3649,(R (R Z7823 u54 54) u118 118),Z3649,Z3649⟩⟩⟩,⟨⟨⟨Z173,Z4038,Z173,Z173⟩,⟨Z1201,Z5106,Z1201,Z1201⟩,⟨(R Z2026 u71 71),Z6024,(R Z2026 u71 71),(R Z2026 u71 71)⟩,⟨(R Z2997 u114 114),(R Z7214 u18 18),(R Z2997 u114 114),(R Z2997 u114 114)⟩⟩,⟨⟨Z379,Z4302,Z379,Z379⟩,⟨(R Z1383 u11 11),Z5393,(R Z1383 u11 11),(R Z1383 u11 11)⟩,⟨Z2226,Z6457,Z2226,Z2226⟩,⟨Z3207,(R Z7521 u18 18),Z3207,Z3207⟩⟩,⟨⟨(R u77 Z659 77),Z4606,(R u77 Z659 77),(R u77 Z659 77)⟩,⟨(R u32 Z1533 32),Z5565,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u112 Z2385 112),Z6719,(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3456,(R (R Z7668 u54 54) u118 118),Z3456,Z3456⟩⟩,⟨⟨(R u52 Z999 52),Z4808,(R u52 Z999 52),(R u52 Z999 52)⟩,⟨(R (R Z1789 u33 33) u51 51),Z5751,(R (R Z1789 u33 33) u51 51),(R (R Z1789 u33 33) u51 51)⟩,⟨(R u52 (R u50 Z2641 50) 52),Z6906,(R u52 (R u50 Z2641 50) 52),(R u52 (R u50 Z2641 50) 52)⟩,Z3716⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4102,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u96 Z1244 96),Z5173,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u112 Z2064 112),Z6094,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z3046,Z7261,Z3046,Z3046⟩⟩,⟨⟨Z478,Z4390,Z478,Z478⟩,⟨Z1413,Z5422,Z1413,Z1413⟩,⟨(R u48 Z2254 48),Z6500,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3261,(R Z7550 u18 18),Z3261,Z3261⟩⟩,⟨⟨(R u77 Z705 77),Z4670,(R u77 Z705 77),(R u77 Z705 77)⟩,⟨(R u32 Z1575 32),Z5619,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u48 Z2411 48),Z6760,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3522,(R Z7702 u58 58),Z3522,Z3522⟩⟩,⟨⟨Z1044,Z4870,Z1044,Z1044⟩,⟨(R u98 Z1846 98),Z5815,(R u98 Z1846 98),(R u98 Z1846 98)⟩,⟨Z2795,(R (R Z6956 u18 18) u58 58),Z2795,Z2795⟩,Z3822⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3874,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1138,Z4922,Z1138,Z1138⟩,⟨(R Z1918 u97 97),Z5861,(R Z1918 u97 97),(R Z1918 u97 97)⟩,⟨Z2837,Z7001,Z2837,Z2837⟩⟩,⟨⟨Z277,Z4186,Z277,Z277⟩,⟨(R (R Z1333 u18 18) u58 58),Z5336,(R (R Z1333 u18 18) u58 58),(R (R Z1333 u18 18) u58 58)⟩,⟨(R (R Z2133 u73 73) u97 97),(R Z6374 u18 18),(R (R Z2133 u73 73) u97 97),(R (R Z2133 u73 73) u97 97)⟩,⟨Z3121,(R Z7290 u58 58),Z3121,Z3121⟩⟩,⟨⟨(R u75 Z556 75),Z4474,(R u75 Z556 75),(R u75 Z556 75)⟩,⟨Z1463,Z5482,Z1463,Z1463⟩,⟨(R Z2318 u13 13),Z6600,(R Z2318 u13 13),(R Z2318 u13 13)⟩,⟨Z3331,Z7597,Z3331,Z3331⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4740,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u32 Z1637 32),Z5692,(R u32 Z1637 32),(R u32 Z1637 32)⟩,⟨(R u112 Z2475 112),Z6820,(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3613,(R (R Z7789 u54 54) u118 118),Z3613,Z3613⟩⟩⟩,⟨⟨⟨Z141,Z3986,Z141,Z141⟩,⟨Z1178,Z5065,Z1178,Z1178⟩,⟨(R u7 Z1990 7),Z5981,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u113 Z2937 113),(R Z7034 u58 58),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u7 Z320 7),Z4254,(R u7 Z320 7),(R u7 Z320 7)⟩,⟨Z1354,Z5372,Z1354,Z1354⟩,⟨Z2185,Z6422,Z2185,Z2185⟩,⟨Z3153,(R (R (R Z7507 u18 18) u54 54) u118 118),Z3153,Z3153⟩⟩,⟨⟨(R u75 Z600 75),Z4542,(R u75 Z600 75),(R u75 Z600 75)⟩,⟨(R u77 Z1509 77),Z5540,(R u77 Z1509 77),(R u77 Z1509 77)⟩,⟨(R u48 Z2351 48),(R (R Z6676 u54 54) u118 118),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3412,Z7639,Z3412,Z3412⟩⟩,⟨⟨Z970,Z4775,Z970,Z970⟩,⟨(R u96 Z1656 96),Z5728,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u113 Z2517 113),Z6865,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3668,Z7828,Z3668,Z3668⟩⟩⟩,⟨⟨⟨Z185,Z4054,Z185,Z185⟩,⟨(R u32 Z1215 32),Z5126,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2030,(R Z6048 u18 18),Z2030,Z2030⟩,⟨Z3006,Z7227,Z3006,Z3006⟩⟩,⟨⟨(R Z400 u71 71),Z4330,(R Z400 u71 71),(R Z400 u71 71)⟩,⟨(R u75 Z1394 75),Z5405,(R u75 Z1394 75),(R u75 Z1394 75)⟩,⟨(R u75 Z2231 75),Z6465,(R u75 Z2231 75),(R u75 Z2231 75)⟩,⟨Z3222,(R Z7535 u18 18),Z3222,Z3222⟩⟩,⟨⟨(R u77 (R Z666 u73 73) 77),Z4622,(R u77 (R Z666 u73 73) 77),(R u77 (R Z666 u73 73) 77)⟩,⟨(R u96 Z1547 96),Z5576,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u112 Z2389 112),Z6727,(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3463,(R (R Z7678 u54 54) u118 118),Z3463,Z3463⟩⟩,⟨⟨Z1018,Z4817,Z1018,Z1018⟩,⟨Z1798,Z5767,Z1798,Z1798⟩,⟨(R u52 Z2645 52),(R (R Z6912 u54 54) u118 118),(R u52 Z2645 52),(R u52 Z2645 52)⟩,Z3735⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4118,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1254,Z5216,Z1254,Z1254⟩,⟨(R u112 Z2071 112),Z6188,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z3050,Z7265,Z3050,Z3050⟩⟩,⟨⟨Z484,Z4406,Z484,Z484⟩,⟨(R u32 Z1424 32),Z5432,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨(R u48 Z2261 48),(R (R Z6516 u54 54) u118 118),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨(R u48 (R u32 Z3280 32) 48),(R (R (R Z7559 u18 18) u54 54) u118 118),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨(R (R Z747 u11 11) u13 13),Z4686,(R (R Z747 u11 11) u13 13),(R (R Z747 u11 11) u13 13)⟩,⟨(R u32 Z1581 32),Z5631,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u112 Z2431 112),(R Z6793 u18 18),(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3553,(R Z7709 u58 58),Z3553,Z3553⟩⟩,⟨⟨(R (R Z1068 u17 17) u53 53),Z4878,(R (R Z1068 u17 17) u53 53),(R (R Z1068 u17 17) u53 53)⟩,⟨(R u98 Z1857 98),Z5823,(R u98 Z1857 98),(R u98 Z1857 98)⟩,⟨(R (R Z2809 u51 51) u53 53),Z6963,(R (R Z2809 u51 51) u53 53),(R (R Z2809 u51 51) u53 53)⟩,Z3827⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3878,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z1145 u118 118),Z4932,(R Z1145 u118 118),(R Z1145 u118 118)⟩,⟨(R Z1923 u97 97),Z5866,(R Z1923 u97 97),(R Z1923 u97 97)⟩,⟨Z2876,(R (R Z7011 u54 54) u118 118),Z2876,Z2876⟩⟩,⟨⟨Z287,Z4202,Z287,Z287⟩,⟨Z1338,Z5351,Z1338,Z1338⟩,⟨(R (R Z2162 u34 34) u58 58),(R (R (R Z6382 u18 18) u54 54) u118 118),(R (R Z2162 u34 34) u58 58),(R (R Z2162 u34 34) u58 58)⟩,⟨Z3133,(R Z7492 u18 18),Z3133,Z3133⟩⟩,⟨⟨(R u75 (R Z560 u73 73) 75),Z4490,(R u75 (R Z560 u73 73) 75),(R u75 (R Z560 u73 73) 75)⟩,⟨(R Z1489 u13 13),Z5505,(R Z1489 u13 13),(R Z1489 u13 13)⟩,⟨Z2333,Z6614,Z2333,Z2333⟩,⟨Z3339,(R (R Z7607 u54 54) u118 118),Z3339,Z3339⟩⟩,⟨⟨(R (R Z932 u66 66) u114 114),Z4757,(R (R Z932 u66 66) u114 114),(R (R Z932 u66 66) u114 114)⟩,⟨(R u96 Z1644 96),Z5701,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2479 112),(R Z6826 u58 58),(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3617,(R (R Z7798 u54 54) u118 118),Z3617,Z3617⟩⟩⟩,⟨⟨⟨Z159,Z4002,Z159,Z159⟩,⟨Z1189,Z5078,Z1189,Z1189⟩,⟨Z2006,Z5998,Z2006,Z2006⟩,⟨Z2982,(R Z7204 u18 18),Z2982,Z2982⟩⟩,⟨⟨(R u7 Z326 7),Z4270,(R u7 Z326 7),(R u7 Z326 7)⟩,⟨Z1358,Z5379,Z1358,Z1358⟩,⟨Z2203,Z6434,Z2203,Z2203⟩,⟨Z3157,(R Z7511 u18 18),Z3157,Z3157⟩⟩,⟨⟨Z617,Z4574,Z617,Z617⟩,⟨Z1514,Z5548,Z1514,Z1514⟩,⟨(R u48 Z2361 48),(R Z6692 u58 58),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3420,(R (R Z7655 u54 54) u118 118),Z3420,Z3420⟩⟩,⟨⟨Z980,Z4782,Z980,Z980⟩,⟨(R (R u98 (R Z1759 u97 97) 98) u114 114),Z5741,(R (R u98 (R Z1759 u97 97) 98) u114 114),(R (R u98 (R Z1759 u97 97) 98) u114 114)⟩,⟨(R u113 Z2613 113),(R (R Z6876 u54 54) u118 118),(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3677,(R (R Z7844 u54 54) u118 118),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R Z189 u66 66),Z4070,(R Z189 u66 66),(R Z189 u66 66)⟩,⟨(R u32 Z1221 32),Z5143,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u48 Z2039 48),Z6066,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R (R Z3025 u51 51) u57 57),(R Z7235 u58 58),(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩⟩,⟨⟨Z405,Z4354,Z405,Z405⟩,⟨Z1399,Z5410,Z1399,Z1399⟩,⟨(R u75 Z2235 75),Z6477,(R u75 Z2235 75),(R u75 Z2235 75)⟩,⟨Z3248,(R Z7539 u18 18),Z3248,Z3248⟩⟩,⟨⟨Z671,Z4638,Z671,Z671⟩,⟨(R u96 Z1557 96),Z5583,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u48 Z2403 48),(R Z6750 u18 18),(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3501,(R Z7682 u58 58),Z3501,Z3501⟩⟩,⟨⟨Z1029,Z4833,Z1029,Z1029⟩,⟨(R Z1812 u97 97),Z5780,(R Z1812 u97 97),(R Z1812 u97 97)⟩,⟨(R u113 Z2718 113),Z6916,(R u113 Z2718 113),(R u113 Z2718 113)⟩,Z3758⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4134,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R (R Z1278 u17 17) u57 57),Z5269,(R (R Z1278 u17 17) u57 57),(R (R Z1278 u17 17) u57 57)⟩,⟨Z2079,(R (R Z6216 u54 54) u118 118),Z2079,Z2079⟩,⟨Z3082,Z7270,Z3082,Z3082⟩⟩,⟨⟨Z504,Z4422,Z504,Z504⟩,⟨(R u32 Z1431 32),Z5437,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u112 Z2275 112),Z6569,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨(R u112 (R u96 Z3306 96) 112),(R Z7563 u18 18),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨(R u75 Z769 75),Z4702,(R u75 Z769 75),(R u75 Z769 75)⟩,⟨(R u96 Z1601 96),Z5649,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u112 Z2435 112),(R Z6798 u18 18),(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3560,(R (R Z7723 u54 54) u118 118),Z3560,Z3560⟩⟩,⟨⟨Z1089,Z4900,Z1089,Z1089⟩,⟨Z1873,Z5827,Z1873,Z1873⟩,⟨Z2816,Z6974,Z2816,Z2816⟩,Z3855⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31027 ok31027)
