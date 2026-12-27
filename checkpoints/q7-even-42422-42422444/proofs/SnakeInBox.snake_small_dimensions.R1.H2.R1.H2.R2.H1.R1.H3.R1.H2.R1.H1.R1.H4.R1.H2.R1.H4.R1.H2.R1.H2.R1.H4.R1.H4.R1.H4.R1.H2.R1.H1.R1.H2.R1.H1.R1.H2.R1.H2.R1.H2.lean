import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1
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
private def s36579 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3408225) (lf 891802891676336164) (lf 57349)) (node (lf 130304007577765) (lf 7600869300864496861228) (lf 1108015258624966764) (lf 130304007577765)) (node (lf 100344827939107644646129676) (lf 91270269943830) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 62129856946257) (lf 8707502790911056789516) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 112711552868493) (lf 7600770206279531741200) (lf 11140743206) (lf 112711552868493)) (node (lf 134702859460773) (lf 9150404814656219037748) (lf 134702859460773) (lf 134702859460773)) (node (lf 14027432081) (lf 11409825834) (lf 14027432081) (lf 14027432081)) (node (lf 1153058410315055288) (lf 1062926485121810444) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 1253401) (lf 6715425574329711493144) (lf 13153894450) (lf 1253401)) (node (lf 12685107381) (lf 9372080998813587701818) (lf 12685107381) (lf 12685107381)) (node (lf 52232909905995) (lf 17247879250) (lf 52232909905995) (lf 52232909905995)) (node (lf 3162371) (lf 8707754993589701623822) (lf 3162371) (lf 3162371))) (node (node (lf 2751782919) (lf 8043744272225569259548) (lf 1126007667170328644) (lf 2751782919)) (node (lf 1630279) (lf 1157532865501102088) (lf 1630279) (lf 1630279)) (node (lf 1810649) (lf 7305649318299359805448) (lf 1810649) (lf 1810649)) (node (lf 3457321) (lf 1062958370958917654) (lf 3457321) (lf 3457321)))) (node (node (node (lf 2617319431) (lf 3506545) (lf 90167336124452) (lf 2617319431)) (node (lf 97318524510375) (lf 9371864818334892130348) (lf 97318524510375) (lf 97318524510375)) (node (lf 8707854109071898132676) (lf 135248588226582) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 68727597867061) (lf 738667310205927436) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 43432789794827) (lf 6715425569931664982032) (lf 882798990016790570) (lf 43432789794827)) (node (lf 135802102669479) (lf 8855364995867386429492) (lf 135802102669479) (lf 135802102669479)) (node (lf 1098999269854716100) (lf 141300800766002) (lf 1098999269854716100) (lf 1098999269854716100)) (node (lf 9372081034555501134042) (lf 891790796242731022) (lf 9372081034555501134042) (lf 9372081034555501134042))) (node (node (lf 14698373277) (lf 9371765728147973521432) (lf 1062960569982206002) (lf 14698373277)) (node (lf 4228243487) (lf 9298122895628379537484) (lf 4228243487) (lf 4228243487)) (node (lf 8389369947) (lf 17249026170) (lf 8389369947) (lf 8389369947)) (node (lf 3178761) (lf 1098956382189502478) (lf 3178761) (lf 3178761))) (node (node (lf 97318121824421) (lf 6862999530218191224862) (lf 134153707094086) (lf 97318121824421)) (node (lf 40136939708425) (lf 1157515273583230988) (lf 40136939708425) (lf 40136939708425)) (node (lf 15906676901) (lf 765686708946944008) (lf 15906676901) (lf 15906676901)) (node (lf 3506487) (lf 901142) (lf 3506487) (lf 3506487)))) (node (node (node (lf 79791760605864921497911300) (lf 3277179) (lf 7305676356389798494246) (lf 79791760605864921497911300)) (node (lf 7583703087) (lf 7600878309163263246382) (lf 7583703087) (lf 7583703087)) (node (lf 100949364644900102929465358) (lf 90170758905892) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 9150688575524852891828) (lf 765688905822715916) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 26939175854093) (lf 6346382606463792283672) (lf 9076680883258471776298) (lf 26939175854093)) (node (lf 12416639157) (lf 7822347328837284118582) (lf 12416639157) (lf 12416639157)) (node (lf 103367511432038939215052822) (lf 1157554859760517188) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 139105067245789) (lf 6272640660667535507470) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 12819095695) (lf 9372062965723380514840) (lf 135247849963570) (lf 12819095695)) (node (lf 96718788214909369626001440) (lf 9298239993616737894484) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 16980353181) (lf 6272523563778688778248) (lf 16980353181) (lf 16980353181)) (node (lf 3178773) (lf 91264968343574) (lf 3178773) (lf 3178773))) (node (node (lf 1342097980676988938) (lf 9298077834343338311710) (lf 13556891722) (lf 1342097980676988938)) (node (lf 7969930299079227113608) (lf 88520082178060) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 15772246187) (lf 7453376393276635529224) (lf 15772246187) (lf 15772246187)) (node (lf 3293509) (lf 747687703600218148) (lf 3293509) (lf 3293509)))) (node (node (node (lf 5033517067) (lf 6715299469142098378768) (lf 7453367402570055188518) (lf 5033517067)) (node (lf 32439284441139) (lf 8043735274921919152174) (lf 32439284441139) (lf 32439284441139)) (node (lf 5436465229) (lf 141298385141798) (lf 5436465229) (lf 5436465229)) (node (lf 140204310192311) (lf 7305793435686459179020) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 1243039678521868292) (lf 8043492068447412797464) (lf 93465871007786) (lf 1243039678521868292)) (node (lf 138001394393259) (lf 9371846811632964010042) (lf 138001394393259) (lf 138001394393259)) (node (lf 8120901705) (lf 1126008769299300422) (lf 8120901705) (lf 8120901705)) (node (lf 115457138711701987074490430) (lf 891790796242960398) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 1315079681447624741) (lf 7527055294175667142684) (lf 9224281871739832057924) (lf 1315079681447624741)) (node (lf 9445588753034933305504) (lf 9372081028500401651824) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 14967070879) (lf 78074452492296) (lf 14967070879) (lf 14967070879)) (node (lf 3490077) (lf 108856349179926) (lf 3490077) (lf 3490077))) (node (node (lf 59926403964941) (lf 7822230227550390878248) (lf 134148204118098) (lf 59926403964941)) (node (lf 119860593524939) (lf 1157532865903755278) (lf 119860593524939) (lf 119860593524939)) (node (lf 9298240007368016167084) (lf 135249057988616) (lf 9298240007368016167084) (lf 9298240007368016167084)) (node (lf 3162451) (lf 882795691481907236) (lf 3162451) (lf 3162451))))) (node (node (node (node (lf 872488965) (lf 3514795) (lf 9002902910864219226148) (lf 872488965)) (node (lf 6936768500368374268044) (lf 8855247897879028072492) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 121509793849541) (lf 17247387670) (lf 121509793849541) (lf 121509793849541)) (node (lf 13577380161132323012656) (lf 747674506507763724) (lf 13577380161132323012656) (lf 13577380161132323012656))) (node (node (lf 112161729937549) (lf 6420241635954756255760) (lf 1107976775717765158) (lf 112161729937549)) (node (lf 134152768102564) (lf 7896044232040197341236) (lf 134152768102564) (lf 134152768102564)) (node (lf 50033618231379) (lf 93465870680097) (lf 50033618231379) (lf 50033618231379)) (node (lf 69827377979451) (lf 129751768203276) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 48929945346057) (lf 7822230218754297856024) (lf 1107993268392067122) (lf 48929945346057)) (node (lf 12685058221) (lf 9298140907827865796680) (lf 12685058221) (lf 12685058221)) (node (lf 12765696389844770185298) (lf 141303753916498) (lf 12765696389844770185298) (lf 12765696389844770185298)) (node (lf 3252619) (lf 1062927584633438222) (lf 3252619) (lf 3252619))) (node (node (lf 10846928735012546469894) (lf 6715371534432717832222) (lf 8707773038774536716358) (lf 10846928735012546469894)) (node (lf 47833655336967) (lf 10805641224) (lf 47833655336967) (lf 47833655336967)) (node (lf 1777873) (lf 738665113061720072) (lf 1777873) (lf 1777873)) (node (lf 3309867) (lf 1062960569982205974) (lf 3309867) (lf 3309867)))) (node (node (node (lf 4764852231) (lf 3342709) (lf 11006754852) (lf 4764852231)) (node (lf 96218744414351) (lf 9371900847131911159852) (lf 96218744414351) (lf 96218744414351)) (node (lf 8707854107422429315212) (lf 765702107411333156) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1675407238955171892) (lf 9076536751577721241612) (lf 1675407238955171892) (lf 1675407238955171892))) (node (node (lf 81605370723245044522893318) (lf 7600959357463881646096) (lf 11408916522) (lf 81605370723245044522893318)) (node (lf 135252682408119) (lf 8043744285419708792884) (lf 135252682408119) (lf 135252682408119)) (node (lf 134155184283844) (lf 2105394) (lf 134155184283844) (lf 134155184283844)) (node (lf 9298289549712696230074) (lf 1125977980355657742) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 119859250970780) (lf 7896134288639582126104) (lf 7382646834) (lf 119859250970780)) (node (lf 12819325103) (lf 9150666036628746534988) (lf 12819325103) (lf 12819325103)) (node (lf 6241820701) (lf 1108015261510713452) (lf 6241820701) (lf 6241820701)) (node (lf 3178765) (lf 90163309215766) (lf 3178765) (lf 3178765))) (node (node (lf 101716168335497) (lf 8855247890182446678046) (lf 9003074066341757288518) (lf 101716168335497)) (node (lf 48933166948361) (lf 88520081686540) (lf 48933166948361) (lf 48933166948361)) (node (lf 1099008066820014244) (lf 9224137723566407106568) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 3350935) (lf 129749754937366) (lf 3350935) (lf 3350935)))) (node (node (node (lf 110512261177481) (lf 3391869) (lf 8707628905994274553894) (lf 110512261177481)) (node (lf 7583703081) (lf 7600896323561772761134) (lf 7583703081) (lf 7583703081)) (node (lf 114912858267791) (lf 1157560355171254308) (lf 114912858267791) (lf 114912858267791)) (node (lf 8523817079) (lf 93467883945996) (lf 8523817079) (lf 8523817079))) (node (node (lf 82209907429036952849055752) (lf 8043483061248158040088) (lf 108863060230186) (lf 82209907429036952849055752)) (node (lf 12416622761) (lf 9150539923744552026166) (lf 12416622761) (lf 12416622761)) (node (lf 122060287959238) (lf 909835987185123398) (lf 122060287959238) (lf 122060287959238)) (node (lf 139104664527037) (lf 8707610878401625505806) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 1318945) (lf 7526983236581629083676) (lf 891820483862380612) (lf 1318945)) (node (lf 1564833) (lf 9298140915524447191126) (lf 1564833) (lf 1564833)) (node (lf 6376087631) (lf 630578720125583368) (lf 6376087631) (lf 6376087631)) (node (lf 3326229) (lf 1098969576328445974) (lf 3326229) (lf 3326229))) (node (node (lf 129204361732267) (lf 8043735266125826129950) (lf 1062960570116702282) (lf 129204361732267)) (node (lf 50033081294923) (lf 1157560353560641548) (lf 50033081294923) (lf 50033081294923)) (node (lf 68727060930605) (lf 9224263824355973709832) (lf 68727060930605) (lf 68727060930605)) (node (lf 3424585) (lf 9002758795676143108132) (lf 3424585) (lf 3424585)))) (node (node (node (lf 42332338626571) (lf 8043465042451602014224) (lf 9002893904764476096550) (lf 42332338626571)) (node (lf 168229171806259) (lf 9371900848231422787630) (lf 168229171806259) (lf 168229171806259)) (node (lf 5436448841) (lf 1125991177113255974) (lf 5436448841) (lf 5436448841)) (node (lf 1144050661371592886) (lf 9002893890470824935436) (lf 1144050661371592886) (lf 1144050661371592886))) (node (node (lf 47830836387863) (lf 6641584554839210524696) (lf 11409408042) (lf 47830836387863)) (node (lf 16845889723) (lf 8855364999165921312826) (lf 16845889723) (lf 16845889723)) (node (lf 14564384969) (lf 17248632906) (lf 14564384969) (lf 14564384969)) (node (lf 9445881521099733975230) (lf 1062927584633176078) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 99517413531813) (lf 7527082315773431414812) (lf 1098986069003223108) (lf 99517413531813)) (node (lf 11953868503918762827780) (lf 2105377) (lf 11953868503918762827780) (lf 11953868503918762827780)) (node (lf 17114587343) (lf 738665108095549448) (lf 17114587343) (lf 17114587343)) (node (lf 3440927) (lf 7382384662) (lf 3440927) (lf 3440927))) (node (node (lf 90673421238059478307651596) (lf 9298239969427482083368) (lf 1126035154961088594) (lf 90673421238059478307651596)) (node (lf 1679437) (lf 10805690382) (lf 1679437) (lf 1679437)) (node (lf 9298240007367613317292) (lf 9224434961141814099976) (lf 9298240007367613317292) (lf 9298240007367613317292)) (node (lf 3293523) (lf 11006263332) (lf 3293523) (lf 3293523))))) (node (node (node (node (lf 106501) (lf 3309933) (lf 111061680865316) (lf 106501)) (node (lf 8707709974640019669132) (lf 9371765739143089799212) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 121509793849485) (lf 10805198870) (lf 121509793849485) (lf 121509793849485)) (node (lf 140753663295664) (lf 909804095509020684) (lf 140753663295664) (lf 140753663295664))) (node (node (lf 1171471) (lf 7895981161854204739600) (lf 134151559610406) (lf 1171471)) (node (lf 31339772796967) (lf 7822320306140008218676) (lf 31339772796967) (lf 31339772796967)) (node (lf 185823505596499) (lf 1157559256062263338) (lf 185823505596499) (lf 185823505596499)) (node (lf 1702428837122097210) (lf 137448349712396) (lf 1702428837122097210) (lf 1702428837122097210))) (node (node (lf 118759605141657) (lf 9297969744653746339864) (lf 13288128562) (lf 118759605141657)) (node (lf 16980091053) (lf 9372081006510169096264) (lf 16980091053) (lf 16980091053)) (node (lf 16846135515) (lf 17248911468) (lf 16846135515) (lf 16846135515)) (node (lf 3326211) (lf 1125977980356149262) (lf 3326211) (lf 3326211))) (node (node (lf 12215189671) (lf 7527046288075924013086) (lf 13288226886) (lf 12215189671)) (node (lf 12027664488512367419398) (lf 141296371875848) (lf 12027664488512367419398) (lf 12027664488512367419398)) (node (lf 1712289) (lf 7453232278088559411208) (lf 1712289) (lf 1712289)) (node (lf 3162419) (lf 1126010965704917014) (lf 3162419) (lf 3162419)))) (node (node (node (lf 1122313) (lf 3424633) (lf 1062939679395774500) (lf 1122313)) (node (lf 855780697969082534) (lf 9372026947921477763116) (lf 855780697969082534) (lf 855780697969082534)) (node (lf 61028331806795) (lf 891802896977936420) (lf 61028331806795) (lf 61028331806795)) (node (lf 134706483601589) (lf 7305658327697637818380) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 113811198828687) (lf 7896134284241535614992) (lf 1107978974740758570) (lf 113811198828687)) (node (lf 3825655861) (lf 9372026952319524274228) (lf 3825655861) (lf 3825655861)) (node (lf 65426915254355) (lf 141303619682354) (lf 65426915254355) (lf 65426915254355)) (node (lf 68727732084829) (lf 7305649321597894688782) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 14832607389) (lf 9371900836136794882072) (lf 15838576690) (lf 14832607389)) (node (lf 17114325175) (lf 9372062994310682837068) (lf 17114325175) (lf 17114325175)) (node (lf 14832853205) (lf 141304022384750) (lf 14832853205) (lf 14832853205)) (node (lf 3211535) (lf 11006148630) (lf 3211535) (lf 3211535))) (node (node (lf 828755251310133384) (lf 7600878300367170224158) (lf 1126008766681956422) (lf 828755251310133384)) (node (lf 114912455614661) (lf 891801246301208588) (lf 114912455614661) (lf 114912455614661)) (node (lf 974919) (lf 9127215112) (lf 974919) (lf 974919)) (node (lf 3473729) (lf 134148204118038) (lf 3473729) (lf 3473729)))) (node (node (node (lf 109962438246537) (lf 3383707) (lf 891803990382493734) (lf 109962438246537)) (node (lf 11879702673) (lf 7600959373956556062766) (lf 11879702673) (lf 11879702673)) (node (lf 122609439662223) (lf 891803996489564198) (lf 122609439662223) (lf 122609439662223)) (node (lf 8121147447) (lf 9224137725765430362124) (lf 8121147447) (lf 8121147447))) (node (node (lf 7674638256168252850316) (lf 6420178589958019465240) (lf 9076689890457726533674) (lf 7674638256168252850316)) (node (lf 16711622809) (lf 9371909859828724056118) (lf 16711622809) (lf 16711622809)) (node (lf 1777753) (lf 13288874054) (lf 1777753) (lf 1777753)) (node (lf 9445872513899808129212) (lf 765690005334343694) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 270353) (lf 9371657643955939688476) (lf 9002902928456405270596) (lf 270353)) (node (lf 1548449) (lf 9298276023513268551766) (lf 1548449) (lf 1548449)) (node (lf 8523604055) (lf 639585915353808904) (lf 8523604055) (lf 8523604055)) (node (lf 3326231) (lf 891806189405683734) (lf 3326231) (lf 3326231))) (node (node (lf 128654538801323) (lf 9298122870339612098590) (lf 1126010965705211978) (lf 128654538801323)) (node (lf 12175256455500821782538) (lf 738678859104550926) (lf 12175256455500821782538) (lf 12175256455500821782538)) (node (lf 1639378441600868396) (lf 9002920909869565952008) (lf 1639378441600868396) (lf 1639378441600868396)) (node (lf 3244363) (lf 7305676355290286866468) (lf 3244363) (lf 3244363)))) (node (node (node (lf 24740957921293) (lf 7600761199080276983824) (lf 891803993067012134) (lf 24740957921293)) (node (lf 64325524299827) (lf 9150666020136072118318) (lf 64325524299827) (lf 64325524299827)) (node (lf 5436416017) (lf 882798996258062378) (lf 5436416017) (lf 5436416017)) (node (lf 13872528070710259515480) (lf 108861046964236) (lf 13872528070710259515480) (lf 13872528070710259515480))) (node (node (lf 30238650327047) (lf 7527046284777389129752) (lf 1062942977930657834) (lf 30238650327047)) (node (lf 4094124077) (lf 8043744288718243676218) (lf 4094124077) (lf 4094124077)) (node (lf 16711885013) (lf 1107996569813041226) (lf 16711885013) (lf 16711885013)) (node (lf 1056895) (lf 7305793436785970806798) (lf 1056895) (lf 1056895))) (node (node (lf 98967590600869) (lf 7896026204447548293148) (lf 135253084520516) (lf 98967590600869)) (node (lf 117111747322053) (lf 725157614459142152) (lf 117111747322053) (lf 117111747322053)) (node (lf 761945) (lf 9126985736) (lf 761945) (lf 761945)) (node (lf 3178789) (lf 891820483057057814) (lf 3178789) (lf 3178789))) (node (node (lf 130304007577771) (lf 7527055302971760164908) (lf 137454792163436) (lf 130304007577771)) (node (lf 59928551710789) (lf 88520216395790) (lf 59928551710789) (lf 59928551710789)) (node (lf 69826572574799) (lf 9224470989938833129480) (lf 69826572574799) (lf 69826572574799)) (node (lf 3359067) (lf 7305793448880598712356) (lf 3359067) (lf 3359067))))) (node (node (node (node (lf 565253) (lf 3408241) (lf 9076707901557701165092) (lf 565253)) (node (lf 61026049810471) (lf 7896125292435443646508) (lf 61026049810471) (lf 61026049810471)) (node (lf 130306960629957) (lf 141303082745878) (lf 130306960629957) (lf 130306960629957)) (node (lf 16846348531) (lf 738667308058443788) (lf 16846348531) (lf 16846348531))) (node (node (lf 25840603766799) (lf 7527055287578597376016) (lf 9076861025044543668262) (lf 25840603766799)) (node (lf 65424633258023) (lf 8855355988668131672116) (lf 65424633258023) (lf 65424633258023)) (node (lf 7852433491) (lf 107762944606258) (lf 7852433491) (lf 7852433491)) (node (lf 139105067163835) (lf 1107962482066833420) (lf 139105067163835) (lf 139105067163835))) (node (node (lf 12550660253) (lf 7896026202248525037592) (lf 1107994367903711282) (lf 12550660253)) (node (lf 4228341791) (lf 8855392030659290234956) (lf 4228341791) (lf 4228341791)) (node (lf 1126021967399051466) (lf 17248977012) (lf 1126021967399051466) (lf 1126021967399051466)) (node (lf 3482023) (lf 135249460641806) (lf 3482023) (lf 3482023))) (node (node (lf 26940786647049) (lf 7379481342685233922078) (lf 1107994367903809606) (lf 26940786647049)) (node (lf 14362935495) (lf 725157614727577612) (lf 14362935495) (lf 14362935495)) (node (lf 1990891) (lf 9002758780282980319240) (lf 1990891) (lf 1990891)) (node (lf 3309875) (lf 134148203888662) (lf 3309875) (lf 3309875)))) (node (node (node (lf 40133852274697) (lf 3539321) (lf 1107975676206366756) (lf 40133852274697)) (node (lf 855780147877691534) (lf 8855247898978539700270) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 61029271330891) (lf 141298250694692) (lf 61029271330891) (lf 61029271330891)) (node (lf 139104664330421) (lf 8707610877302113878028) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 927837191354318991) (lf 9372026932528314974224) (lf 107763548586026) (lf 927837191354318991)) (node (lf 8120639541) (lf 8855355989767643299894) (lf 8120639541) (lf 8120639541)) (node (lf 65426781003847) (lf 909834887673495620) (lf 65426781003847) (lf 65426781003847)) (node (lf 114852675792889672658288700) (lf 8707601871202370748430) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 52228882882575) (lf 9371927857734559154200) (lf 16778215474) (lf 52228882882575)) (node (lf 516145) (lf 9150666037728258162766) (lf 516145) (lf 516145)) (node (lf 16980353237) (lf 1157562559697469558) (lf 16980353237) (lf 16980353237)) (node (lf 3440913) (lf 765703198936973334) (lf 3440913) (lf 3440913))) (node (node (lf 32438613270539) (lf 7600959365160463040542) (lf 1062960569982271562) (lf 32438613270539)) (node (lf 119310502125705) (lf 141296640081932) (lf 119310502125705) (lf 119310502125705)) (node (lf 15906726091) (lf 107761266884616) (lf 15906726091) (lf 15906726091)) (node (lf 3178821) (lf 747687701452734500) (lf 3178821) (lf 3178821)))) (node (node (node (lf 2885787659) (lf 5756068777307456864272) (lf 1062940778772709414) (lf 2885787659)) (node (lf 16174686381) (lf 8855364992568851546158) (lf 16174686381) (lf 16174686381)) (node (lf 999913480378728590) (lf 11141390374) (lf 999913480378728590) (lf 999913480378728590)) (node (lf 69826975031351) (lf 9395650572) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 5704491033) (lf 7526983234382605828120) (lf 8707773023381373927466) (lf 5704491033)) (node (lf 67623924949035) (lf 9372062982216054931510) (lf 67623924949035) (lf 67623924949035)) (node (lf 5973401625) (lf 1098987171535028294) (lf 5973401625) (lf 5973401625)) (node (lf 115457138711704186634747998) (lf 8707628892800135020558) (lf 115457138711704186634747998) (lf 115457138711704186634747998))) (node (node (lf 1319057) (lf 7600833263271384809500) (lf 111063828348996) (lf 1319057)) (node (lf 2105529) (lf 9372063002007264231514) (lf 2105529) (lf 2105529)) (node (lf 105785658223678075989245982) (lf 639585917232857096) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3375389) (lf 1062942977795899414) (lf 3375389) (lf 3375389))) (node (node (lf 26941055131661) (lf 9298275992726942973982) (lf 16509747282) (lf 26941055131661)) (node (lf 120410416455883) (lf 1157518572252381198) (lf 120410416455883) (lf 120410416455883)) (node (lf 139104396091597) (lf 1098953083654389768) (lf 139104396091597) (lf 139104396091597)) (node (lf 3457357) (lf 8707628904894762926116) (lf 3457357) (lf 3457357)))) (node (node (node (lf 81000834017446539126980612) (lf 6346391609265000529936) (lf 8707773021182350671910) (lf 81000834017446539126980612)) (node (lf 64325524299813) (lf 9372062977818008420398) (lf 64325524299813) (lf 64325524299813)) (node (lf 16174948559) (lf 909820594022334506) (lf 16174948559) (lf 16174948559)) (node (lf 13872528070710125068344) (lf 9224263826554996965388) (lf 13872528070710125068344) (lf 13872528070710125068344))) (node (node (lf 10256632915856673923078) (lf 9371720692151699734552) (lf 1125993373519167530) (lf 10256632915856673923078)) (node (lf 8389107765) (lf 9150666026733141884986) (lf 8389107765) (lf 8389107765)) (node (lf 16711884953) (lf 2105426) (lf 16711884953) (lf 16711884953)) (node (lf 2105599) (lf 9002893891570336563214) (lf 2105599) (lf 2105599))) (node (node (lf 125356406571173) (lf 7600977378459460927516) (lf 9076861041537218084932) (lf 125356406571173)) (node (lf 116561924391109) (lf 765700456466169864) (lf 116561924391109) (lf 116561924391109)) (node (lf 1827033) (lf 6125057697579801018376) (lf 1827033) (lf 1827033)) (node (lf 3326245) (lf 1126007667169984534) (lf 3326245) (lf 3326245))) (node (node (lf 103915460059277) (lf 6715425585324827770924) (lf 135256305746036) (lf 103915460059277)) (node (lf 59928820162629) (lf 1107974028549603342) (lf 59928820162629) (lf 59928820162629)) (node (lf 8523735087) (lf 639588116256112652) (lf 8523735087) (lf 8523735087)) (node (lf 3211615) (lf 882795694300626980) (lf 3211615) (lf 3211615)))))) (node (node (node (node (node (lf 90117) (lf 3440993) (lf 108862657576996) (lf 90117)) (node (lf 103915460010125) (lf 7822230229749414133804) (lf 1126029657402884204) (lf 103915460010125)) (node (lf 114912724082885) (lf 141298384551958) (lf 114912724082885) (lf 114912724082885)) (node (lf 62129856946225) (lf 639588120282644492) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 112711552966797) (lf 7895918111459421437968) (lf 1062940778772971558) (lf 112711552966797)) (node (lf 103366442524836) (lf 9371765743541136310324) (lf 103366442524836) (lf 103366442524836)) (node (lf 16174948553) (lf 17248370730) (lf 16174948553) (lf 16174948553)) (node (lf 1153058410180837560) (lf 76973196591116) (lf 1153058410180837560) (lf 1153058410180837560))) (node (node (lf 1677910025) (lf 6862999526919656341528) (lf 1062957271447273522) (lf 1677910025)) (node (lf 12685107373) (lf 9371864833728054919240) (lf 12685107373) (lf 12685107373)) (node (lf 67626341195859) (lf 134151224066130) (lf 67626341195859) (lf 67626341195859)) (node (lf 3187075) (lf 891790798927478798) (lf 3187075) (lf 3187075))) (node (node (lf 3691372583) (lf 9371927859933582409756) (lf 9076897070334237114436) (lf 3691372583)) (node (lf 47834058006599) (lf 891801246032773128) (lf 47834058006599) (lf 47834058006599)) (node (lf 1810641) (lf 7453223270889304653832) (lf 1810641) (lf 1810641)) (node (lf 3162411) (lf 108859033698326) (lf 3162411) (lf 3162411)))) (node (node (node (lf 4764803079) (lf 3178869) (lf 1098968476817178660) (lf 4764803079)) (node (lf 97318524510351) (lf 7896134299634698403884) (lf 97318524510351) (lf 97318524510351)) (node (lf 8117504253868195217548) (lf 141303753916438) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 66528305913909) (lf 90169349013516) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 43433863536651) (lf 7896026197850478526480) (lf 891806189405749290) (lf 43433863536651)) (node (lf 135802505322663) (lf 8855392017465150701620) (lf 135802505322663) (lf 135802505322663)) (node (lf 120960776315076) (lf 10805198898) (lf 120960776315076) (lf 120960776315076)) (node (lf 9372081034555501134010) (lf 78070828679182) (lf 9372081034555501134010) (lf 9372081034555501134010))) (node (node (lf 1532063) (lf 8043681219631762702360) (lf 111058056986674) (lf 1532063)) (node (lf 8523341871) (lf 8855419052257054507084) (lf 8523341871) (lf 8523341871)) (node (lf 6241869853) (lf 129753177505900) (lf 6241869853) (lf 6241869853)) (node (lf 3211529) (lf 9076897040647423164430) (lf 3211529) (lf 3211529))) (node (node (lf 101716168335525) (lf 7527082316872943042590) (lf 135253218738246) (lf 101716168335525)) (node (lf 44535120453641) (lf 747686058225090572) (lf 44535120453641) (lf 44535120453641)) (node (lf 16443547845) (lf 93467615510536) (lf 16443547845) (lf 16443547845)) (node (lf 3522871) (lf 16375513110) (lf 3522871) (lf 3522871)))) (node (node (node (lf 79791760605869319544422404) (lf 3309947) (lf 7453250308979743342630) (lf 79791760605869319544422404)) (node (lf 3288703017) (lf 8855256906177794457646) (lf 3288703017) (lf 3288703017)) (node (lf 100949364644900102929432590) (lf 141298250924068) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 9298262528114529304756) (lf 7231889365801174908940) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 44531361898509) (lf 6715317487938654404632) (lf 9224254835848416624682) (lf 44531361898509)) (node (lf 12416639145) (lf 7896134305132256542774) (lf 12416639145) (lf 12416639145)) (node (lf 135804250415303) (lf 141300398407748) (lf 135804250415303) (lf 135804250415303)) (node (lf 139105067245757) (lf 7231871352502177021966) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 14966579343) (lf 9372080980121890029592) (lf 137447141654578) (lf 14966579343)) (node (lf 1564861) (lf 9372026969911710318676) (lf 1564861) (lf 1564861)) (node (lf 9298154428528259072156) (lf 630578717978099720) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 3195157) (lf 11140382742) (lf 3195157) (lf 3195157))) (node (node (lf 1342104577746755594) (lf 9371864810638310735902) (lf 134153975529546) (lf 1342104577746755594)) (node (lf 972891882211819656) (lf 141296640311308) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 1126029664986939562) (lf 891787498513547272) (lf 1126029664986939562) (lf 1126029664986939562)) (node (lf 3342661) (lf 91270471270436) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1155085) (lf 6862873421732043227152) (lf 882796791933206566) (lf 1155085)) (node (lf 1378133375436881971) (lf 8855392014166615818286) (lf 1378133375436881971) (lf 1378133375436881971)) (node (lf 5436465225) (lf 1157559255793827878) (lf 5436465225) (lf 5436465225)) (node (lf 1144050661371822294) (lf 107761535320076) (lf 1144050661371822294) (lf 1144050661371822294))) (node (node (lf 1243039680132481028) (lf 8855148807692109463576) (lf 1098971775352061994) (lf 1243039680132481028)) (node (lf 16845873339) (lf 9371864826031473524794) (lf 16845873339) (lf 16845873339)) (node (lf 5973286937) (lf 111061479604298) (lf 5973286937) (lf 5973286937)) (node (lf 140204578889951) (lf 909805195020877838) (lf 140204578889951) (lf 140204578889951))) (node (node (lf 1315075283132653572) (lf 7600842270470639566876) (lf 13154009156) (lf 1315075283132653572)) (node (lf 1613893) (lf 9372081032898448162936) (lf 1613893) (lf 1613893)) (node (lf 14967038159) (lf 8707502788712033533960) (lf 14967038159) (lf 14967038159)) (node (lf 3522845) (lf 111055640870934) (lf 3522845) (lf 3522845))) (node (node (lf 59926672416805) (lf 7896026211044618059816) (lf 135247849963602) (lf 59926672416805)) (node (lf 128656686547147) (lf 891801246435426318) (lf 128656686547147) (lf 128656686547147)) (node (lf 8855504637150434525356) (lf 137448081276936) (lf 8855504637150434525356) (lf 8855504637150434525356)) (node (lf 3195219) (lf 891802890870865956) (lf 3195219) (lf 3195219))))) (node (node (node (node (lf 73733) (lf 3539297) (lf 9076689887159191650340) (lf 73733)) (node (lf 8707709976289488486564) (lf 9150395803058917769260) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 130305886871749) (lf 107762944606230) (lf 130305886871749) (lf 130305886871749)) (node (lf 13577380161132188794928) (lf 765688905285681164) (lf 13577380161132188794928) (lf 13577380161132188794928))) (node (node (lf 918828892453732493) (lf 6641602564839673528336) (lf 1125991174495682598) (lf 918828892453732493)) (node (lf 134153036538020) (lf 8855274923874838855732) (lf 134153036538020) (lf 134153036538020)) (node (lf 1522266157846528083) (lf 93469293789226) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 68727731871803) (lf 9396142092) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 84628054252200188107210760) (lf 7896017195049270280216) (lf 1126007667169984562) (lf 84628054252200188107210760)) (node (lf 12685058205) (lf 9371927884122838220872) (lf 12685058205) (lf 12685058205)) (node (lf 12765696389844770185290) (lf 137449758998610) (lf 12765696389844770185290) (lf 12765696389844770185290)) (node (lf 3260675) (lf 78072708218894) (lf 3260675) (lf 3260675))) (node (node (lf 100617059377319) (lf 7895963155152276619294) (lf 909835983762571334) (lf 100617059377319)) (node (lf 4899528711) (lf 17248092168) (lf 4899528711) (lf 4899528711)) (node (lf 2105561) (lf 9076536749378697986056) (lf 2105561) (lf 2105561)) (node (lf 3326251) (lf 111058056986646) (lf 3326251) (lf 3326251)))) (node (node (node (lf 2617434119) (lf 3252619) (lf 134151425392676) (lf 2617434119)) (node (lf 105015105904783) (lf 9371909854331165917228) (lf 105015105904783) (lf 105015105904783)) (node (lf 8707854109071898083468) (lf 1157518573728776228) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 136905641320661) (lf 9224110704167666089996) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 96217938927759) (lf 7600977371862391160848) (lf 1062942977795964970) (lf 96217938927759)) (node (lf 135252279746726) (lf 8855419039062914973748) (lf 135252279746726) (lf 135252279746726)) (node (lf 1098999269854716100) (lf 141303082745906) (lf 1098999269854716100) (lf 1098999269854716100)) (node (lf 9372076526007534436538) (lf 6272631653468280750094) (lf 9372076526007534436538) (lf 9372076526007534436538))) (node (node (lf 1286173) (lf 8043708241229526974488) (lf 134148203888690) (lf 1286173)) (node (lf 17114325179) (lf 9298239989218691383372) (lf 17114325179) (lf 17114325179)) (node (lf 8389369933) (lf 1157560360003092588) (lf 8389369933) (lf 8389369933)) (node (lf 3244301) (lf 882795691481792534) (lf 3244301) (lf 3244301))) (node (node (lf 6789194545579406164104) (lf 9297969747952281223198) (lf 9224434995226674561094) (lf 6789194545579406164104)) (node (lf 12101460473106039095364) (lf 141296639819788) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 974959) (lf 882780298319118344) (lf 974959) (lf 974959)) (node (lf 3375425) (lf 1099008059235991574) (lf 3375425) (lf 3375425)))) (node (node (node (lf 110512261243017) (lf 3416479) (lf 9002776811174164250662) (lf 110512261243017)) (node (lf 7583703057) (lf 8855274920576303972398) (lf 7583703057) (lf 7583703057)) (node (lf 122609439695047) (lf 765703206922960934) (lf 122609439695047) (lf 122609439695047)) (node (lf 69827109511255) (lf 8707628891700623392780) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 79724190736521) (lf 9371648634557661675544) (lf 8707755008982864412714) (lf 79724190736521)) (node (lf 16711622837) (lf 9371900852629469298742) (lf 16711622837) (lf 16711622837)) (node (lf 135254830153943) (lf 909835985037639750) (lf 135254830153943) (lf 135254830153943)) (node (lf 9445872513900345131228) (lf 747675610851360782) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 270367) (lf 7600770212876601507868) (lf 108864805060676) (lf 270367)) (node (lf 2105535) (lf 9371927891819419615318) (lf 2105535) (lf 2105535)) (node (lf 8523604059) (lf 76974940848136) (lf 8523604059) (lf 8523604059)) (node (lf 3162391) (lf 1107976775717404694) (lf 3162391) (lf 3162391))) (node (node (lf 129205167038635) (lf 9371900839435329765406) (lf 9003074068540780544074) (lf 129205167038635)) (node (lf 43435877294091) (lf 1125988426924900364) (lf 43435877294091) (lf 43435877294091)) (node (lf 62129722466349) (lf 111059801817096) (lf 62129722466349) (lf 62129722466349)) (node (lf 3457353) (lf 9076545771971115532324) (lf 3457353) (lf 3457353)))) (node (node (node (lf 24740957888523) (lf 9371630615761105649680) (lf 7453376409769309945894) (lf 24740957888523)) (node (lf 1482805) (lf 8855419035764380090414) (lf 1482805) (lf 1482805)) (node (lf 7583965261) (lf 1157562554328760358) (lf 7583965261) (lf 7583965261)) (node (lf 1144050111280234678) (lf 9076680866765797359628) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 30238247673863) (lf 6715371531134182948888) (lf 134151828045866) (lf 30238247673863)) (node (lf 16845856939) (lf 9298086856935755857978) (lf 16845856939) (lf 16845856939)) (node (lf 16711885015) (lf 111061479833674) (lf 16711885015) (lf 16711885015)) (node (lf 1153061709118423230) (lf 78072707956750) (lf 1153061709118423230) (lf 1153061709118423230))) (node (node (lf 125905692598437) (lf 7822230220953321111580) (lf 129755526299716) (lf 125905692598437)) (node (lf 1459208065542299652) (lf 141303753916449) (lf 1459208065542299652) (lf 1459208065542299652)) (node (lf 14966972575) (lf 747672307484508168) (lf 14966972575) (lf 14966972575)) (node (lf 3473695) (lf 134148203626518) (lf 3473695) (lf 3473695))) (node (node (lf 90673421238059478307602444) (lf 9372026945722454507560) (lf 15838593132) (lf 90673421238059478307602444)) (node (lf 44535388921925) (lf 17248141326) (lf 44535388921925) (lf 44535388921925)) (node (lf 8523751535) (lf 1098953083654619144) (lf 8523751535) (lf 8523751535)) (node (lf 3342675) (lf 1062939679261081636) (lf 3342675) (lf 3342675))))) (node (node (node (node (lf 2483134469) (lf 3342701) (lf 8707773020082839044132) (lf 2483134469)) (node (lf 8707709976289488437388) (lf 9371846803936382615596) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 130305886871693) (lf 17247649814) (lf 130305886871693) (lf 130305886871693)) (node (lf 1153054011597390000) (lf 9395421196) (lf 1153054011597390000) (lf 1153054011597390000))) (node (node (lf 17043571204107) (lf 9371720687753653223440) (lf 135251071254566) (lf 17043571204107)) (node (lf 34638307680295) (lf 9150485879449511854132) (lf 34638307680295) (lf 34638307680295)) (node (lf 1744981) (lf 1107978977626996778) (lf 1744981) (lf 1744981)) (node (lf 1702429936633724986) (lf 1062926485256241164) (lf 1702429936633724986) (lf 1702429936633724986))) (node (node (lf 972878685320454280) (lf 6863008534118911098904) (lf 1062958370958917682) (lf 972878685320454280)) (node (lf 16980091037) (lf 8855365009061525962828) (lf 16980091037) (lf 16980091037)) (node (lf 138003676356811) (lf 1319022) (lf 138003676356811) (lf 138003676356811)) (node (lf 3350935) (lf 129751902421006) (lf 3350935) (lf 3350935))) (node (node (lf 12215238823) (lf 7600833264370896437278) (lf 1062958370959016006) (lf 12215238823)) (node (lf 118211393167559) (lf 1157559253780561928) (lf 118211393167559) (lf 118211393167559)) (node (lf 9445732885817342951584) (lf 747672310437429256) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 3195187) (lf 671766) (lf 3195187) (lf 3195187)))) (node (node (node (lf 22541129293831) (lf 3449251) (lf 9076861023945032040484) (lf 22541129293831)) (node (lf 792729753094504590) (lf 9372080991117006307372) (lf 792729753094504590) (lf 792729753094504590)) (node (lf 52232104534087) (lf 909817295487451172) (lf 52232104534087) (lf 52232104534087)) (node (lf 139104933028053) (lf 7453232280287582666764) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 95668115996815) (lf 8043708236831480463376) (lf 7305793452179133595690) (lf 95668115996815)) (node (lf 3825655849) (lf 9372080995515052818484) (lf 3825655849) (lf 3825655849)) (node (lf 48934106587159) (lf 141303753916466) (lf 48934106587159) (lf 48934106587159)) (node (lf 68727732084797) (lf 7453223274187839537166) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 990895282853224588) (lf 8043744270026546003992) (lf 901170) (lf 990895282853224588)) (node (lf 12819226783) (lf 9372081008709192351820) (lf 12819226783) (lf 12819226783)) (node (lf 14832853197) (lf 1157560360539963508) (lf 14832853197) (lf 14832853197)) (node (lf 3244303) (lf 1062939679260966934) (lf 3244303) (lf 3244303))) (node (node (lf 828759099802173576) (lf 8855256897381701435422) (lf 9076897071433748742214) (lf 828759099802173576)) (node (lf 119310502125765) (lf 891789700690919436) (lf 119310502125765) (lf 119310502125765)) (node (lf 974887) (lf 74774173073416) (lf 974887) (lf 974887)) (node (lf 3506497) (lf 135247849963542) (lf 3506497) (lf 3506497)))) (node (node (node (lf 109962438312073) (lf 3408255) (lf 909818389160411174) (lf 109962438312073)) (node (lf 16174686383) (lf 8855355985369596788782) (lf 16174686383) (lf 16174686383)) (node (lf 999913480378728646) (lf 909818394999078950) (lf 999913480378728646) (lf 999913480378728646)) (node (lf 66528440148023) (lf 882782497342373900) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 7674638256168252850312) (lf 6641539518842936737816) (lf 9224263843047671382058) (lf 7674638256168252850312)) (node (lf 1531963) (lf 9150666024534118629430) (lf 1531963) (lf 1531963)) (node (lf 5973401685) (lf 17248600134) (lf 5973401685) (lf 5973401685)) (node (lf 9445872510601273245884) (lf 7231889366900686536718) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 1319071) (lf 6641602571436743295004) (lf 9076689904751377694788) (lf 1319071)) (node (lf 2105533) (lf 9372081014206750490710) (lf 2105533) (lf 2105533)) (node (lf 8523604047) (lf 6051171642093026263048) (lf 8523604047) (lf 8523604047)) (node (lf 3424537) (lf 909820588183601174) (lf 3424537) (lf 3424537))) (node (node (lf 128655344107691) (lf 9371909846634584522782) (lf 15838576722) (lf 128655344107691)) (node (lf 1486230763086635018) (lf 747686058359308302) (lf 1486230763086635018) (lf 1486230763086635018)) (node (lf 1639371844329504812) (lf 9224281838754483224584) (lf 1639371844329504812) (lf 1639371844329504812)) (node (lf 3260747) (lf 7453250307880231714852) (lf 3260747) (lf 3260747)))) (node (node (node (lf 42333143965709) (lf 7822122127965194256400) (lf 9076689888258703278118) (lf 42333143965709)) (node (lf 3557187621) (lf 9298239972726016966702) (lf 3557187621) (lf 3557187621)) (node (lf 7583965201) (lf 882798994110578730) (lf 7583965201) (lf 7583965201)) (node (lf 13872528070710259515448) (lf 8707754992490189996044) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 47830836371463) (lf 7822194189957278826520) (lf 9003074050948594499626) (lf 47830836371463)) (node (lf 4094124061) (lf 9298122885732774887482) (lf 4094124061) (lf 4094124061)) (node (lf 14564368537) (lf 1126010968322555978) (lf 14564368537) (lf 14564368537)) (node (lf 1056893) (lf 882783597793673230) (lf 1056893) (lf 1056893))) (node (node (lf 1026919682631073957) (lf 8043600157037493141532) (lf 137452107808836) (lf 1026919682631073957)) (node (lf 125907840344261) (lf 738678858701897736) (lf 125907840344261) (lf 125907840344261)) (node (lf 1056861) (lf 1098953083653898248) (lf 1056861) (lf 1056861)) (node (lf 3227941) (lf 13153894422) (lf 3227941) (lf 3227941))) (node (node (lf 103915460059301) (lf 7600842279266732589100) (lf 16375513198) (lf 103915460059301)) (node (lf 42336231399437) (lf 141296774529038) (lf 42336231399437) (lf 42336231399437)) (node (lf 69826572574767) (lf 6051171644292049518604) (lf 69826572574767) (lf 69826572574767)) (node (lf 3391835) (lf 7453367401470543560740) (lf 3391835) (lf 3391835))))) (node (node (node (node (lf 4630814725) (lf 3441009) (lf 9224281854147646013476) (lf 4630814725)) (node (lf 61027123585067) (lf 8855355984270085161004) (lf 61027123585067) (lf 61027123585067)) (node (lf 121509793800333) (lf 10805428246) (lf 121509793800333) (lf 121509793800333)) (node (lf 137455464251635) (lf 7231862344203410636812) (lf 137455464251635) (lf 137455464251635))) (node (node (lf 43432789811215) (lf 7600842263873569800208) (lf 9224434977634488516646) (lf 43432789811215)) (node (lf 65424633258007) (lf 9298077846437966217268) (lf 65424633258007) (lf 65424633258007)) (node (lf 7852433477) (lf 141300398063666) (lf 7852433477) (lf 7852433477)) (node (lf 139105067032763) (lf 1125976880844750860) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 14698143901) (lf 8043600154838469885976) (lf 1126008766681628722) (lf 14698143901)) (node (lf 8523341883) (lf 9150539935839179931724) (lf 8523341883) (lf 8523341883)) (node (lf 1810525) (lf 16510099574) (lf 1810525) (lf 1810525)) (node (lf 3514795) (lf 137448483930126) (lf 3514795) (lf 3514795))) (node (node (lf 31338833158153) (lf 7895990176750040891422) (lf 1126008766681727046) (lf 31338833158153)) (node (lf 14362984647) (lf 1157503178955145228) (lf 14362984647) (lf 14362984647)) (node (lf 16242262244) (lf 9076545756577952743432) (lf 16242262244) (lf 16242262244)) (node (lf 3326259) (lf 135247849734166) (lf 3326259) (lf 3326259)))) (node (node (node (lf 40134926082057) (lf 3187075) (lf 1125990074984284196) (lf 40134926082057)) (node (lf 1450033) (lf 9150395804158429397038) (lf 1450033) (lf 1450033)) (node (lf 61028197556239) (lf 11007172644) (lf 61028197556239) (lf 61028197556239)) (node (lf 9298276040563618513108) (lf 747674511339733004) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 113261375897743) (lf 9298275985030361579536) (lf 8707746001783609655338) (lf 113261375897743)) (node (lf 3825541145) (lf 9150503894947532996662) (lf 3825541145) (lf 3825541145)) (node (lf 47834326425623) (lf 141300398178372) (lf 47834326425623) (lf 47834326425623)) (node (lf 114852675792889672121417788) (lf 738668411596603406) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 52231030431767) (lf 9150666008041444212760) (lf 129749754937394) (lf 52231030431767)) (node (lf 499761) (lf 9298239990318203011150) (lf 499761) (lf 499761)) (node (lf 14832803997) (lf 5239505895649074839560) (lf 14832803997) (lf 14832803997)) (node (lf 3457297) (lf 91262820859926) (lf 3457297) (lf 3457297))) (node (node (lf 32438747488267) (lf 9371846796239801221150) (lf 111058057052234) (lf 32438747488267)) (node (lf 114912455598217) (lf 10805673996) (lf 114912455598217) (lf 114912455598217)) (node (lf 15906726059) (lf 8707745983091911983112) (lf 15906726059) (lf 15906726059)) (node (lf 3195205) (lf 7231871364596804927524) (lf 3195205) (lf 3195205)))) (node (node (node (lf 5033271307) (lf 5829855753602429288464) (lf 91266847490086) (lf 5033271307)) (node (lf 11879653521) (lf 9150512897748741242926) (lf 11879653521) (lf 11879653521)) (node (lf 999913480378695822) (lf 17248337958) (lf 999913480378695822) (lf 999913480378695822)) (node (lf 7986667575) (lf 1062926485121548300) (lf 7986667575) (lf 7986667575))) (node (node (lf 5704687641) (lf 7600770210677578252312) (lf 9002920928561263624234) (lf 5704687641)) (node (lf 11585104751533025091634) (lf 9372080996614564446262) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 5973385289) (lf 1157559257941311558) (lf 5973385289) (lf 5973385289)) (node (lf 115457138711704186634747966) (lf 765690009360875534) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 1351717) (lf 7822194192156302082076) (lf 8707773037675025088580) (lf 1351717)) (node (lf 1450145) (lf 9372081016405773746266) (lf 1450145) (lf 1450145)) (node (lf 14967070935) (lf 7231763262812585050120) (lf 14967070935) (lf 14967070935)) (node (lf 3391773) (lf 93465870680086) (lf 3391773) (lf 3391773))) (node (node (lf 24741897609229) (lf 9372080983420424912926) (lf 16778215506) (lf 24741897609229)) (node (lf 129206509478091) (lf 88520215904270) (lf 129206509478091) (lf 129206509478091)) (node (lf 130307497500845) (lf 129751499767816) (lf 130307497500845) (lf 130307497500845)) (node (lf 3359055) (lf 765702103988781092) (lf 3359055) (lf 3359055)))) (node (node (node (lf 81000834017453136196747268) (lf 6715326490739862650896) (lf 909818391576526886) (lf 81000834017453136196747268)) (node (lf 7852171301) (lf 9372080992216517935150) (lf 7852171301) (lf 7852171301)) (node (lf 14027448465) (lf 1157536166317735978) (lf 14027448465) (lf 14027448465)) (node (lf 136905775554777) (lf 909804096046317580) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 10256777031044749778950) (lf 7600842268271616311320) (lf 891820483057057842) (lf 10256777031044749778950)) (node (lf 4094009373) (lf 9298239979323086733370) (lf 4094009373) (lf 4094009373)) (node (lf 1794139) (lf 129753177489490) (lf 1794139) (lf 1794139)) (node (lf 2105597) (lf 9076680867865308987406) (lf 2105597) (lf 2105597))) (node (node (lf 1368103) (lf 9371864809538799108124) (lf 9224434994127162933316) (lf 1368103)) (node (lf 125358017413317) (lf 765686712101060616) (lf 125358017413317) (lf 125358017413317)) (node (lf 1827025) (lf 6272631650169745866760) (lf 1827025) (lf 1827025)) (node (lf 3211559) (lf 909835981346619414) (lf 3211559) (lf 3211559))) (node (node (lf 130304812884139) (lf 6862999537914772619308) (lf 137455329034356) (lf 130304812884139)) (node (lf 59929625468997) (lf 1157560353694859278) (lf 59929625468997) (lf 59929625468997)) (node (lf 7449731119) (lf 7231763265011608305676) (lf 7449731119) (lf 7449731119)) (node (lf 3293535) (lf 9002893903664964468772) (lf 3293535) (lf 3293535)))))) (node (node (node (node (node (lf 90119) (lf 3473761) (lf 8707755005684329529380) (lf 90119)) (node (lf 130304812884133) (lf 7896017206044386557996) (lf 9224471044914414518380) (lf 130304812884133)) (node (lf 130306155323595) (lf 93469293232150) (lf 130306155323595) (lf 130306155323595)) (node (lf 62129722499121) (lf 9002650696090946486284) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 94568470151309) (lf 8043492064049366286352) (lf 91266847752230) (lf 94568470151309)) (node (lf 1098981675520925860) (lf 7527109350565335220276) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 14027399313) (lf 1062942981353209898) (lf 14027399313) (lf 14027399313)) (node (lf 2056315) (lf 1098955282677645324) (lf 2056315) (lf 2056315))) (node (node (lf 3825410071) (lf 7379508360984463310872) (lf 107759522054194) (lf 3825410071)) (node (lf 12685107357) (lf 8855365006862502707272) (lf 12685107357) (lf 12685107357)) (node (lf 67626341195851) (lf 141303619682386) (lf 67626341195851) (lf 67626341195851)) (node (lf 3195139) (lf 111060204470286) (lf 3195139) (lf 3195139))) (node (node (lf 3154436103) (lf 9372026939125384740892) (lf 9224480030123436720196) (lf 3154436103)) (node (lf 5302198343) (lf 909815644542287880) (lf 5302198343) (lf 5302198343)) (node (lf 2105565) (lf 90169080578056) (lf 2105565) (lf 2105565)) (node (lf 3244331) (lf 1126008766681628694) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1543626759) (lf 3277173) (lf 1125990074984054820) (lf 1543626759)) (node (lf 97318524477583) (lf 8855364991469339918380) (lf 97318524477583) (lf 97318524477583)) (node (lf 8707800064226900869260) (lf 141304022384662) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 68727329169461) (lf 738667312084975628) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 43433863667727) (lf 9371765723749927010320) (lf 909820588183666730) (lf 43433863667727)) (node (lf 104465954168998) (lf 9298113875234985246772) (lf 104465954168998) (lf 104465954168998)) (node (lf 134155184308437) (lf 17247649842) (lf 134155184308437) (lf 134155184308437)) (node (lf 9372081034555501002938) (lf 9529638926) (lf 9372081034555501002938) (lf 9372081034555501002938))) (node (node (lf 1794207) (lf 7822338305145354944536) (lf 671794) (lf 1794207)) (node (lf 8523341855) (lf 9298140910026889052236) (lf 8523341855) (lf 8523341855)) (node (lf 6241820749) (lf 141303082762348) (lf 6241820749) (lf 6241820749)) (node (lf 3260681) (lf 9224470993237368012814) (lf 3260681) (lf 3260681))) (node (node (lf 92919941079177) (lf 7822230222052832739358) (lf 137452242026566) (lf 92919941079177)) (node (lf 48933166964745) (lf 765700456734605324) (lf 48933166964745) (lf 48933166964745)) (node (lf 16443547813) (lf 8707628889501600137224) (lf 16443547813) (lf 16443547813)) (node (lf 3506491) (lf 16509747222) (lf 3506491) (lf 3506491)))) (node (node (node (lf 92919001391241) (lf 3342715) (lf 765703201621360678) (lf 92919001391241)) (node (lf 7583703085) (lf 9150404811357684154414) (lf 7583703085) (lf 7583703085)) (node (lf 114912858300615) (lf 1157559255659610148) (lf 114912858300615) (lf 114912858300615)) (node (lf 9298276040562678857908) (lf 7305676342096147333132) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 82209907429036952849072140) (lf 7526974227183351070744) (lf 7453376411968333201450) (lf 82209907429036952849072140)) (node (lf 12416639129) (lf 8855364996966898057270) (lf 12416639129) (lf 12416639129)) (node (lf 135804653068487) (lf 1157559257807093828) (lf 135804653068487) (lf 135804653068487)) (node (lf 139105067180221) (lf 747675608972312590) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 14966841503) (lf 6346391615862070296604) (lf 1108019656671526962) (lf 14966841503)) (node (lf 1564857) (lf 9298276022413756923988) (lf 1564857) (lf 1564857)) (node (lf 1826911) (lf 7231754255613330292744) (lf 1826911) (lf 1826911)) (node (lf 3277077) (lf 1062940778772611094) (lf 3277077) (lf 3277077))) (node (node (lf 1342104577880973322) (lf 7896134291938117009438) (lf 135253487173706) (lf 1342104577880973322)) (node (lf 972891882211803272) (lf 1157559254048997388) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 1941613) (lf 108860778528776) (lf 1941613) (lf 1941613)) (node (lf 3211591) (lf 8707610890496253411364) (lf 3211591) (lf 3211591)))) (node (node (node (lf 15944059559947) (lf 7526956208386795044880) (lf 107763280150566) (lf 15944059559947)) (node (lf 168228903354419) (lf 9150539919346505515054) (lf 168228903354419) (lf 168228903354419)) (node (lf 7583965263) (lf 1107976778603741222) (lf 7583965263) (lf 7583965263)) (node (lf 1144050661371822262) (lf 8707745985290935238668) (lf 1144050661371822262) (lf 1144050661371822262))) (node (node (lf 1243039680132513796) (lf 9297870665461944008728) (lf 1107978974741020714) (lf 1243039680132513796)) (node (lf 12819325099) (lf 7896134307331279798330) (lf 12819325099) (lf 12819325099)) (node (lf 8120901657) (lf 141300800831562) (lf 8120901657) (lf 8120901657)) (node (lf 140204578889919) (lf 78070828908558) (lf 140204578889919) (lf 140204578889919))) (node (node (lf 1315079681179164676) (lf 7822203199355556839452) (lf 1062957271447388228) (lf 1315079681179164676)) (node (lf 46734412161093) (lf 88520082333708) (lf 46734412161093) (lf 46734412161093)) (node (lf 17114587351) (lf 9002650693891923230728) (lf 17114587351) (lf 17114587351)) (node (lf 3359007) (lf 5503336470) (lf 3359007) (lf 3359007))) (node (node (lf 59927477723173) (lf 9371765736944066543656) (lf 137447141654610) (lf 59927477723173)) (node (lf 128657491853515) (lf 909815644944941070) (lf 128657491853515) (lf 128657491853515)) (node (lf 9298240007368015970476) (lf 1062924286232985608) (lf 9298240007368015970476) (lf 9298240007368015970476)) (node (lf 3227987) (lf 909817289648783396) (lf 3227987) (lf 3227987))))) (node (node (node (node (lf 2483101701) (lf 3178861) (lf 9224263839749136498724) (lf 2483101701)) (node (lf 8707655931444491223180) (lf 9371756731943835041836) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 112713566560397) (lf 141300532297750) (lf 112713566560397) (lf 112713566560397)) (node (lf 140753663525072) (lf 882782497342144524) (lf 140753663525072) (lf 140753663525072))) (node (node (lf 112161730035853) (lf 7527046280379342618640) (lf 129753513033766) (lf 112161730035853)) (node (lf 1098981675520925860) (lf 9297996781644673400884) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 185823237144659) (lf 141298653577258) (lf 185823237144659) (lf 185823237144659)) (node (lf 69827243499579) (lf 134149814779916) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 101165808427144) (lf 8043591147639215128600) (lf 909835981346619442) (lf 101165808427144)) (node (lf 16980091061) (lf 9298239987019668127816) (lf 16980091061) (lf 16980091061)) (node (lf 138003542139083) (lf 141304022384722) (lf 138003542139083) (lf 138003542139083)) (node (lf 3293443) (lf 1098956382189273102) (lf 3293443) (lf 3293443))) (node (node (lf 100067236446375) (lf 6420241643651337650206) (lf 9076707920249398837318) (lf 100067236446375)) (node (lf 47834057990151) (lf 1157554855733985288) (lf 47834057990151) (lf 47834057990151)) (node (lf 1777825) (lf 9224110701968642834440) (lf 1777825) (lf 1777825)) (node (lf 3391789) (lf 1098989367538040854) (lf 3391789) (lf 3391789)))) (node (node (node (lf 4764917767) (lf 3375481) (lf 135250937036836) (lf 4764917767)) (node (lf 105015105872015) (lf 9150666019036560490540) (lf 105015105872015) (lf 105015105872015)) (node (lf 1695823) (lf 141298250432548) (lf 1695823) (lf 1695823)) (node (lf 139104664576213) (lf 6272640659568023879692) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 113810124972175) (lf 7896125277042280857616) (lf 93465870745642) (lf 113810124972175)) (node (lf 1107989974287311014) (lf 9298140896832749518900) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 1761367) (lf 10805428274) (lf 1761367) (lf 1761367)) (node (lf 2072701) (lf 738668407570071566) (lf 2072701) (lf 2072701))) (node (node (lf 10478164998020239958028) (lf 8855392002071987912728) (lf 135247849734194) (lf 10478164998020239958028)) (node (lf 12819292335) (lf 9372026965513663807564) (lf 12819292335) (lf 12819292335)) (node (lf 6241755165) (lf 141303619682414) (lf 6241755165) (lf 6241755165)) (node (lf 3260685) (lf 891802890870751254) (lf 3260685) (lf 3260685))) (node (node (lf 828759099802173604) (lf 6863008537417445982238) (lf 1098987168515080262) (lf 828759099802173604)) (node (lf 12101460473106039095304) (lf 882794047046451212) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 909383) (lf 909801896485994504) (lf 909383) (lf 909383)) (node (lf 3408193) (lf 1108015258624950294) (lf 3408193) (lf 3408193)))) (node (node (node (lf 92369178460297) (lf 3506557) (lf 9076563787469136674854) (lf 92369178460297)) (node (lf 11879702701) (lf 9297996778346138517550) (lf 11879702701) (lf 11879702701)) (node (lf 113813078204559) (lf 1157518573862993958) (lf 113813078204559) (lf 113813078204559)) (node (lf 69827109511223) (lf 765688909849247756) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 97316511015053) (lf 6198817661073102192664) (lf 891806192090267690) (lf 97316511015053)) (node (lf 12416524441) (lf 8043744286519220420662) (lf 12416524441) (lf 12416524441)) (node (lf 135254427492550) (lf 108862456348742) (lf 135254427492550) (lf 135254427492550)) (node (lf 9445872513900345131196) (lf 9002758783581515202574) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 270365) (lf 7895918118056491204636) (lf 8707755023276515573828) (lf 270365)) (node (lf 1548473) (lf 9150666042126304673878) (lf 1548473) (lf 1548473)) (node (lf 6376087583) (lf 8707493781512778776584) (lf 6376087583) (lf 6376087583)) (node (lf 3211543) (lf 1125991174495322134) (lf 3211543) (lf 3211543))) (node (node (lf 129205167055019) (lf 8043744273325080887326) (lf 1098989367538335818) (lf 129205167055019)) (node (lf 50032947060747) (lf 1157562552583929868) (lf 50032947060747) (lf 50032947060747)) (node (lf 68726792233005) (lf 8707773004689676255240) (lf 68726792233005) (lf 68726792233005)) (node (lf 3539273) (lf 9224119724561060380708) (lf 3539273) (lf 3539273)))) (node (node (node (lf 42333143932939) (lf 5829873768000938803216) (lf 108862791794726) (lf 42333143932939)) (node (lf 3825639475) (lf 9298140893534214635566) (lf 3825639475) (lf 3825639475)) (node (lf 5436448785) (lf 93469293297706) (lf 5436448785) (lf 5436448785)) (node (lf 2039929) (lf 7453376395475658784780) (lf 2039929) (lf 2039929))) (node (node (lf 47830433718279) (lf 7895963151853741735960) (lf 135251339690026) (lf 47830433718279)) (node (lf 1126004373065261226) (lf 9371873833230728282170) (lf 1126004373065261226) (lf 1126004373065261226)) (node (lf 14564384921) (lf 1098989370558283850) (lf 14564384921) (lf 14564384921)) (node (lf 1153061708849987774) (lf 1098956382189010958) (lf 1153061708849987774) (lf 1153061708849987774))) (node (node (lf 125906229469349) (lf 8855247889082935050268) (lf 13154238532) (lf 125906229469349)) (node (lf 1459212463588810756) (lf 141304022384673) (lf 1459212463588810756) (lf 1459212463588810756)) (node (lf 17114587295) (lf 74770146312200) (lf 17114587295) (lf 17114587295)) (node (lf 3490079) (lf 135247849472022) (lf 3490079) (lf 3490079))) (node (node (lf 97318390292645) (lf 9372080988917983051816) (lf 134156257230956) (lf 97318390292645)) (node (lf 59928820162635) (lf 1062938032275816462) (lf 59928820162635) (lf 59928820162635)) (node (lf 7584211023) (lf 1107960283043577864) (lf 7584211023) (lf 7584211023)) (node (lf 3424599) (lf 90167335862308) (lf 3424599) (lf 3424599))))) (node (node (node (node (lf 4630618117) (lf 3285391) (lf 909817292064899108) (lf 4630618117)) (node (lf 1433647) (lf 7600977387255553949740) (lf 1433647) (lf 1433647)) (node (lf 114912724033677) (lf 1318934) (lf 114912724033677) (lf 114912724033677)) (node (lf 16577896691) (lf 76973196099596) (lf 16577896691) (lf 16577896691))) (node (node (lf 25839664226315) (lf 6715398548333900709904) (lf 137450094542886) (lf 25839664226315)) (node (lf 34638307680279) (lf 7822338320538517733428) (lf 34638307680279) (lf 34638307680279)) (node (lf 64327135158341) (lf 1157560355573907498) (lf 64327135158341) (lf 64327135158341)) (node (lf 140204713140459) (lf 9003074034455920082956) (lf 140204713140459) (lf 140204713140459))) (node (node (lf 972878685320454280) (lf 7527091320773662916632) (lf 108859033698354) (lf 972878685320454280)) (node (lf 4228341815) (lf 9298086866831360507980) (lf 4228341815) (lf 4228341815)) (node (lf 14967070923) (lf 2105454) (lf 14967070923) (lf 14967070923)) (node (lf 3416479) (lf 9530359822) (lf 3416479) (lf 3416479))) (node (node (lf 1384489) (lf 9371720695450234617886) (lf 108859033796678) (lf 1384489)) (node (lf 117661570236615) (lf 1125988426656464904) (lf 117661570236615) (lf 117661570236615)) (node (lf 1925349) (lf 91268592222216) (lf 1925349) (lf 1925349)) (node (lf 3227955) (lf 129749620506646) (lf 3227955) (lf 3227955)))) (node (node (node (lf 22541666164743) (lf 3473785) (lf 9224434976534976888868) (lf 22541666164743)) (node (lf 855780697969082510) (lf 7822230230848925761582) (lf 855780697969082510) (lf 855780697969082510)) (node (lf 61028197556295) (lf 1157536165915082788) (lf 61028197556295) (lf 61028197556295)) (node (lf 136905641074869) (lf 747674509460684812) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 113260302041231) (lf 9371900831738748370960) (lf 7453367404769078444074) (lf 113260302041231)) (node (lf 3825655833) (lf 9371846809433940754486) (lf 3825655833) (lf 3825655833)) (node (lf 65426915254295) (lf 137449758998578) (lf 65426915254295) (lf 65426915254295)) (node (lf 68727329366109) (lf 738668409717555214) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 1302559) (lf 9298122867041077215256) (lf 16375513138) (lf 1302559)) (node (lf 17114325167) (lf 9298140911126400680014) (lf 17114325167) (lf 17114325167)) (node (lf 16980353243) (lf 1157562559563251828) (lf 16980353243) (lf 16980353243)) (node (lf 3375377) (lf 90167335747606) (lf 3375377) (lf 3375377))) (node (node (lf 828759099802157192) (lf 9297978755151535980574) (lf 9224480031222948347974) (lf 828759099802157192)) (node (lf 110514274869385) (lf 909815644810723340) (lf 110514274869385) (lf 110514274869385)) (node (lf 581671) (lf 1107960283043086344) (lf 581671) (lf 581671)) (node (lf 3522881) (lf 137447141654550) (lf 3522881) (lf 3522881)))) (node (node (node (lf 900812294652559497) (lf 3506559) (lf 91264968441894) (lf 900812294652559497)) (node (lf 11879686313) (lf 9371864819434403758126) (lf 11879686313) (lf 11879686313)) (node (lf 8191291231262545068174) (lf 91270270304294) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 8523800663) (lf 891789696731332620) (lf 8523800663) (lf 8523800663))) (node (node (lf 7674638256168252833928) (lf 6715326495137909162008) (lf 909820588720734250) (lf 7674638256168252833928)) (node (lf 67624059232307) (lf 9372026953419035902006) (lf 67624059232307) (lf 67624059232307)) (node (lf 5973401673) (lf 1062958374515998790) (lf 5973401673) (lf 5973401673)) (node (lf 69827243729007) (lf 765690007481827342) (lf 69827243729007) (lf 69827243729007))) (node (node (lf 1319069) (lf 6715389547731715719196) (lf 9224263857341322543172) (lf 1319069)) (node (lf 1515697) (lf 9298239996915272777818) (lf 1515697) (lf 1515697)) (node (lf 6375989279) (lf 6124958618387998687240) (lf 6375989279) (lf 6375989279)) (node (lf 3490073) (lf 93463991631894) (lf 3490073) (lf 3490073))) (node (node (lf 128655344124075) (lf 9150666011339979096094) (lf 901202) (lf 128655344124075)) (node (lf 1486237360156401674) (lf 1157516373229092878) (lf 1486237360156401674) (lf 1486237360156401674)) (node (lf 13429788193594314162220) (lf 9127477256) (lf 13429788193594314162220) (lf 13429788193594314162220)) (node (lf 3293515) (lf 765702102109732900) (lf 3293515) (lf 3293515)))) (node (node (node (lf 42334217707533) (lf 7895909104260166680592) (lf 909818389697478694) (lf 42334217707533)) (node (lf 64324987412517) (lf 9372026949020989390894) (lf 64324987412517) (lf 64324987412517)) (node (lf 14027448525) (lf 891806189405683745) (lf 14027448525) (lf 14027448525)) (node (lf 113643749955258445950812216) (lf 891789699415851020) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 47832447049751) (lf 8043555118842196099096) (lf 9076861027243566923818) (lf 47832447049751)) (node (lf 8389107771) (lf 9371909862027747311674) (lf 8389107771) (lf 8389107771)) (node (lf 16711885001) (lf 1157562556744679498) (lf 16711885001) (lf 16711885001)) (node (lf 1056889) (lf 107761669537806) (lf 1056889) (lf 1056889))) (node (node (lf 125355869667493) (lf 9371765730346996776988) (lf 1062957271581818948) (lf 125355869667493)) (node (lf 125908377215173) (lf 747686057956655112) (lf 125908377215173) (lf 125908377215173)) (node (lf 106390194915959185433296928) (lf 1107960283042856968) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3260709) (lf 1062957271447273494) (lf 3260709) (lf 3260709))) (node (node (lf 95119232770189) (lf 8855220876281263800364) (lf 16509747310) (lf 95119232770189)) (node (lf 59929625469003) (lf 1098966829294845966) (lf 59929625469003) (lf 59929625469003)) (node (lf 62129856700463) (lf 6124958620587021942796) (lf 62129856700463) (lf 62129856700463)) (node (lf 3490139) (lf 882795692421578788) (lf 3490139) (lf 3490139))))) (node (node (node (node (lf 1006706695) (lf 3457393) (lf 11006525476) (lf 1006706695)) (node (lf 61026049810447) (lf 9150503889449974857772) (lf 61026049810447) (lf 61026049810447)) (node (lf 130305886822541) (lf 141303619682326) (lf 130305886822541) (lf 130305886822541)) (node (lf 2007157) (lf 7305649320498383061004) (lf 2007157) (lf 2007157))) (node (node (lf 43433863553039) (lf 7822203192758487072784) (lf 1125991174495911974) (lf 43433863553039)) (node (lf 65424633159703) (lf 9371864822732938641460) (lf 65424633159703) (lf 65424633159703)) (node (lf 134704738771141) (lf 108862456250418) (lf 134704738771141) (lf 134704738771141)) (node (lf 140204578791611) (lf 747675606019391502) (lf 140204578791611) (lf 140204578791611))) (node (node (lf 1532061) (lf 9150404799263056248856) (lf 111056177938482) (lf 1532061)) (node (lf 4228309023) (lf 9371900864724097204300) (lf 4228309023) (lf 4228309023)) (node (lf 6241869909) (lf 17248993398) (lf 6241869909) (lf 6241869909)) (node (lf 3547567) (lf 1062927584767868942) (lf 3547567) (lf 3547567))) (node (node (lf 10920724719606218145800) (lf 8043564129339985739806) (lf 129755660517446) (lf 10920724719606218145800)) (node (lf 1646665) (lf 88520081457164) (lf 1646665) (lf 1646665)) (node (lf 16443613413) (lf 9224119709167897591816) (lf 16443613413) (lf 16443613413)) (node (lf 3391797) (lf 137447141425174) (lf 3391797) (lf 3391797)))) (node (node (node (lf 79790579942186610048679940) (lf 3219847) (lf 9076897052742051069988) (lf 79790579942186610048679940)) (node (lf 3288719405) (lf 9297969756748374245422) (lf 3288719405) (lf 3288719405)) (node (lf 61028197523471) (lf 17248321572) (lf 61028197523471) (lf 61028197523471)) (node (lf 9298276040563618513076) (lf 9002758782482003574796) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 1187857) (lf 9372080975723843518480) (lf 882798992835510314) (lf 1187857)) (node (lf 8120639529) (lf 9298077847537477845046) (lf 8120639529) (lf 8120639529)) (node (lf 65426781003799) (lf 13154656324) (lf 65426781003799) (lf 65426781003799)) (node (lf 114852675792886373586534460) (lf 9076536752677232869390) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 10551960982613844549654) (lf 9372026936926361485336) (lf 1099008059235991602) (lf 10551960982613844549654)) (node (lf 466993) (lf 9372026966613175435342) (lf 466993) (lf 466993)) (node (lf 16980353229) (lf 630578716099051528) (lf 16980353229) (lf 16980353229)) (node (lf 3490065) (lf 882796790993436694) (lf 3490065) (lf 3490065))) (node (node (lf 10994520702001000833034) (lf 7600977379558972555294) (lf 1107996566927065162) (lf 10994520702001000833034)) (node (lf 119310502109321) (lf 17248124940) (lf 119310502109321) (lf 119310502109321)) (node (lf 16846250187) (lf 882780301137838088) (lf 16846250187) (lf 16846250187)) (node (lf 3227973) (lf 7305658340891777351716) (lf 3227973) (lf 3227973)))) (node (node (node (lf 2885804043) (lf 6198790635077291409424) (lf 1098969576328544294) (lf 2885804043)) (node (lf 16174686377) (lf 9298086850338686091310) (lf 16174686377) (lf 16174686377)) (node (lf 999912930287337614) (lf 1062940782329954342) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 140204444672183) (lf 76973196328972) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 5704687645) (lf 7822131139562495524888) (lf 11409178666) (lf 5704687645)) (node (lf 11585104751533025091626) (lf 8043681238323460374586) (lf 11585104751533025091626) (lf 11585104751533025091626)) (node (lf 8120901717) (lf 1107994370789785670) (lf 8120901717) (lf 8120901717)) (node (lf 115457138711704186634616894) (lf 9002776797980024717326) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 29140078370853) (lf 7895981168451274506268) (lf 909834884250943556) (lf 29140078370853)) (node (lf 2105521) (lf 9298276037806919712880) (lf 2105521) (lf 2105521)) (node (lf 14967070927) (lf 7305550239107557474312) (lf 14967070927) (lf 14967070927)) (node (lf 3440925) (lf 1107978974740693014) (lf 3440925) (lf 3440925))) (node (node (lf 59926403964965) (lf 6641602578033813061672) (lf 129749754937426) (lf 59926403964965)) (node (lf 129207314784459) (lf 141296774037518) (lf 129207314784459) (lf 129207314784459)) (node (lf 139104127393965) (lf 9127706632) (lf 139104127393965) (lf 139104127393965)) (node (lf 3457359) (lf 9076563786369625047076) (lf 3457359) (lf 3457359)))) (node (node (node (lf 95118293082253) (lf 7379409277394614468624) (lf 9002920926362240368678) (lf 95118293082253)) (node (lf 93091568025198314593337380) (lf 7822239241346715402292) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 14027432137) (lf 93469293559850) (lf 14027432137) (lf 14027432137)) (node (lf 136905775554745) (lf 111060070252556) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 10256777044238889312262) (lf 7895990173451506008088) (lf 909834881834975282) (lf 10256777044238889312262)) (node (lf 8389107757) (lf 9372026955618059157562) (lf 8389107757) (lf 8389107757)) (node (lf 51133398278219) (lf 141303082745938) (lf 51133398278219) (lf 51133398278219)) (node (lf 2105593) (lf 891790797048430606) (lf 2105593) (lf 2105593))) (node (node (lf 30239724216359) (lf 7896134290838605381660) (lf 1098986069003452484) (lf 30239724216359)) (node (lf 125358554284229) (lf 88519813251080) (lf 125358554284229) (lf 125358554284229)) (node (lf 2105567) (lf 738665109035188232) (lf 2105567) (lf 2105567)) (node (lf 3326247) (lf 108857154650134) (lf 3326247) (lf 3326247))) (node (node (lf 130303739125901) (lf 7379508371979579588652) (lf 137455463252086) (lf 130303739125901)) (node (lf 59928551661581) (lf 1125988427059118094) (lf 59928551661581) (lf 59928551661581)) (node (lf 69826438094895) (lf 7305550241306580729868) (lf 69826438094895) (lf 69826438094895)) (node (lf 3318163) (lf 9224254832549881741348) (lf 3318163) (lf 3318163)))))) (node (node (node (node (node (lf 141837671120900) (lf 3490145) (lf 891802893555384356) (lf 141837671120900)) (node (lf 130303739076749) (lf 8043591158634331406380) (lf 1126034055449444462) (lf 130303739076749)) (node (lf 114912724082829) (lf 141298653020182) (lf 114912724082829) (lf 114912724082829)) (node (lf 13577380161132323242064) (lf 9076437672385918910476) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 112160656195725) (lf 9371657637358869921808) (lf 1098969576328806438) (lf 112160656195725)) (node (lf 134153036562613) (lf 7822257255745224917044) (lf 134153036562613) (lf 134153036562613)) (node (lf 16174948497) (lf 1157554858015686698) (lf 16174948497) (lf 16174948497)) (node (lf 69827377979483) (lf 1107962482066604044) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 5972893719) (lf 7527082313574408159256) (lf 1098986069003108402) (lf 5972893719)) (node (lf 16980091067) (lf 9371873840927309676616) (lf 16980091067) (lf 16980091067)) (node (lf 67626072694859) (lf 135250735710290) (lf 67626072694859) (lf 67626072694859)) (node (lf 3227907) (lf 9530130446) (lf 3227907) (lf 3227907))) (node (node (lf 3691307015) (lf 9372080982320913285148) (lf 111063962566726) (lf 3691307015)) (node (lf 5839069255) (lf 88519813513224) (lf 5839069255) (lf 5839069255)) (node (lf 1810593) (lf 8707601867903835865096) (lf 1810593) (lf 1810593)) (node (lf 3260715) (lf 13556596758) (lf 3260715) (lf 3260715)))) (node (node (node (lf 2617368583) (lf 3309941) (lf 129753378816036) (lf 2617368583)) (node (lf 105015105904807) (lf 9371873825534146887724) (lf 105015105904807) (lf 105015105904807)) (node (lf 8707854109071898132620) (lf 747687708901818404) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1675405039931916340) (lf 9002749775282748817420) (lf 1675405039931916340) (lf 1675405039931916340))) (node (node (lf 81605370723237347941498886) (lf 7896044212248988041232) (lf 93463991697450) (lf 81605370723237347941498886)) (node (lf 1107989974287311014) (lf 9371900851529957670964) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 134154915848388) (lf 1318962) (lf 134154915848388) (lf 134154915848388)) (node (lf 9372081034554964132026) (lf 78072707727374) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 1794235) (lf 9371864807339775852568) (lf 129749620506674) (lf 1794235)) (node (lf 12819325111) (lf 9371927886321861476428) (lf 12819325111) (lf 12819325111)) (node (lf 8389369941) (lf 1157559260491448428) (lf 8389369941) (lf 8389369941)) (node (lf 3326217) (lf 747687700647411734) (lf 3326217) (lf 3326217))) (node (node (lf 97318121824393) (lf 7896017198347805163550) (lf 1062958371093446726) (lf 97318121824393)) (node (lf 44535120437257) (lf 1157518572118163468) (lf 44535120437257) (lf 44535120437257)) (node (lf 15369543845) (lf 9002776794681489833992) (lf 15369543845) (lf 15369543845)) (node (lf 3522875) (lf 16778215446) (lf 3522875) (lf 3522875)))) (node (node (node (lf 110511187435657) (lf 3375485) (lf 93469628776486) (lf 110511187435657)) (node (lf 3288670225) (lf 9297978763947629002798) (lf 3288670225) (lf 3288670225)) (node (lf 114912858300559) (lf 1107975679092113444) (lf 114912858300559) (lf 114912858300559)) (node (lf 2023543) (lf 765688907970199564) (lf 2023543) (lf 2023543))) (node (node (lf 82209907429036952849072136) (lf 7895909108658213191704) (lf 891806190211219498) (lf 82209907429036952849072136)) (node (lf 16711622839) (lf 8043735279319965663286) (lf 16711622839) (lf 16711622839)) (node (lf 1108007568621101254) (lf 1157562556342026308) (lf 1108007568621101254) (lf 1108007568621101254)) (node (lf 139105067049149) (lf 91268994875406) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 999903581619609742) (lf 6715326497336932417564) (lf 7453376426261984362564) (lf 999903581619609742)) (node (lf 1564849) (lf 9372081013107238862932) (lf 1564849) (lf 1564849)) (node (lf 6376087639) (lf 7453115184498247565320) (lf 6376087639) (lf 6376087639)) (node (lf 3293461) (lf 91266847391766) (lf 3293461) (lf 3293461))) (node (node (lf 102816082665643) (lf 8043708244528061857822) (lf 137452510462026) (lf 102816082665643)) (node (lf 1663051) (lf 1107974028415385612) (lf 1663051) (lf 1663051)) (node (lf 68727060930637) (lf 8707754990291166740488) (lf 68727060930637) (lf 68727060930637)) (node (lf 3342663) (lf 747687705479266340) (lf 3342663) (lf 3342663)))) (node (node (node (lf 24740152582155) (lf 7895891089861657165840) (lf 882796793812254758) (lf 24740152582155)) (node (lf 168229171789875) (lf 9298113871936450363438) (lf 168229171789875) (lf 168229171789875)) (node (lf 5436465169) (lf 1157560355305472038) (lf 5436465169) (lf 5436465169)) (node (lf 1117028513516011702) (lf 882782500161093644) (lf 1117028513516011702) (lf 1117028513516011702))) (node (node (lf 30238650343447) (lf 9371657641756916432920) (lf 129753781469226) (lf 30238650343447)) (node (lf 138001528610987) (lf 8043708259921224646714) (lf 138001528610987) (lf 138001528610987)) (node (lf 14564384981) (lf 13557309514) (lf 14564384981) (lf 14564384981)) (node (lf 140204310257855) (lf 9529868302) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 1315079681447600132) (lf 7379508363183486566428) (lf 107759522168900) (lf 1315079681447600132)) (node (lf 1459212463857270853) (lf 88520216551438) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 14967038111) (lf 9224011622776840503304) (lf 14967038111) (lf 14967038111)) (node (lf 3408159) (lf 409622) (lf 3408159) (lf 3408159))) (node (node (lf 59926403915789) (lf 9371864816135868874792) (lf 1126034055449444434) (lf 59926403915789)) (node (lf 128657491869899) (lf 88520216166414) (lf 128657491869899) (lf 128657491869899)) (node (lf 9298226494919463764140) (lf 9003074032256896827400) (lf 9298226494919463764140) (lf 9298226494919463764140)) (node (lf 3277139) (lf 90165456814116) (lf 3277139) (lf 3277139))))) (node (node (node (node (lf 4630585349) (lf 3244397) (lf 909817290185850916) (lf 4630585349)) (node (lf 8707709976289488486540) (lf 9150404810258172526636) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 130306960629963) (lf 111061479538710) (lf 130306960629963) (lf 130306960629963)) (node (lf 140753663525040) (lf 891789696731103244) (lf 140753663525040) (lf 140753663525040))) (node (node (lf 918828892453732493) (lf 7600833256674315042832) (lf 11140972582) (lf 918828892453732493)) (node (lf 1499191) (lf 9371783757939645825076) (lf 1499191) (lf 1499191)) (node (lf 185823505580115) (lf 1098971778372239402) (lf 185823505580115) (lf 185823505580115)) (node (lf 1702429936701104186) (lf 135249326424076) (lf 1702429936701104186) (lf 1702429936701104186))) (node (node (lf 118757994471560) (lf 8855247886883911794712) (lf 108857154650162) (lf 118757994471560)) (node (lf 12684992669) (lf 9372026963314640552008) (lf 12684992669) (lf 12684992669)) (node (lf 14832853195) (lf 15839010924) (lf 14832853195) (lf 14832853195)) (node (lf 3318163) (lf 1107963581578231822) (lf 3318163) (lf 3318163))) (node (node (lf 11678318759) (lf 6641602572536254922782) (lf 9224281872839343685702) (lf 11678318759)) (node (lf 5839052807) (lf 88519813742600) (lf 5839052807) (lf 5839052807)) (node (lf 2105553) (lf 7231871349203642138632) (lf 2105553) (lf 2105553)) (node (lf 3457325) (lf 1107996566926999574) (lf 3457325) (lf 3457325)))) (node (node (node (lf 4765048839) (lf 3408249) (lf 137449960325156) (lf 4765048839)) (node (lf 7010555477762724118670) (lf 9298239971626505338924) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 44535523139655) (lf 882795697723179044) (lf 44535523139655) (lf 44535523139655)) (node (lf 139104664576181) (lf 7231871351402665394188) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 113811198713999) (lf 9371864802941729341456) (lf 1098971775351799850) (lf 113811198713999)) (node (lf 135252682399910) (lf 9298239976024551850036) (lf 135252682399910) (lf 135252682399910)) (node (lf 48934106587207) (lf 17247879218) (lf 48934106587207) (lf 48934106587207)) (node (lf 68727732084845) (lf 7231862345302922264590) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 14832345229) (lf 9298113859841822457880) (lf 137447141425202) (lf 14832345229)) (node (lf 12819292319) (lf 9298276018015710412876) (lf 12819292319) (lf 12819292319)) (node (lf 8389369885) (lf 135250735710318) (lf 8389369885) (lf 8389369885)) (node (lf 3293453) (lf 90165456699414) (lf 3293453) (lf 3293453))) (node (node (lf 792726454291169416) (lf 7527091324072197799966) (lf 1107994367904038982) (lf 792726454291169416)) (node (lf 12101460473106039078920) (lf 1157532865769537548) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 909351) (lf 74772294025224) (lf 909351) (lf 909351)) (node (lf 3440961) (lf 1126029657402867734) (lf 3440961) (lf 3440961)))) (node (node (node (lf 109961364504713) (lf 3359103) (lf 9224137740059081523238) (lf 109961364504713)) (node (lf 11879702697) (lf 9371783754641110941742) (lf 11879702697) (lf 11879702697)) (node (lf 122609439694991) (lf 141298384650278) (lf 122609439694991) (lf 122609439694991)) (node (lf 8121147479) (lf 9002776796880513089548) (lf 8121147479) (lf 8121147479))) (node (node (lf 7674566190327676371080) (lf 6346391613663047041048) (lf 9002902914162754109482) (lf 7674566190327676371080)) (node (lf 16711622825) (lf 9298122883533751631926) (lf 16711622825) (lf 16711622825)) (node (lf 135254830145734) (lf 141300532396102) (lf 135254830145734) (lf 135254830145734)) (node (lf 9445872513900345000124) (lf 9224119712466432475150) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 270361) (lf 8043492070646436053020) (lf 891820485741428804) (lf 270361)) (node (lf 1548465) (lf 9372026971011221946454) (lf 1548465) (lf 1548465)) (node (lf 6376054863) (lf 630578722004631560) (lf 6376054863) (lf 6376054863)) (node (lf 3277079) (lf 93461844148246) (lf 3277079) (lf 3277079))) (node (node (lf 102266259734699) (lf 8855401012569777553438) (lf 1107996566927294538) (lf 102266259734699)) (node (lf 1486237360290627659) (lf 88520215674894) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 1639378441600868428) (lf 909801898902110216) (lf 1639378441600868428) (lf 1639378441600868428)) (node (lf 3162443) (lf 765702099962249252) (lf 3162443) (lf 3162443)))) (node (node (node (lf 42334217674763) (lf 6420169578360718196752) (lf 8707755006783841157158) (lf 42334217674763)) (node (lf 4094074931) (lf 9371927869829187059758) (lf 4094074931) (lf 4094074931)) (node (lf 7583965257) (lf 141298653085738) (lf 7583965257) (lf 7583965257)) (node (lf 66528305946681) (lf 891789697536802828) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 47832447000599) (lf 6641602569237720039448) (lf 137450362978346) (lf 47832447000599)) (node (lf 1548349) (lf 9371900854828492554298) (lf 1548349) (lf 1548349)) (node (lf 14564368585) (lf 1157559258209747018) (lf 14564368585) (lf 14564368585)) (node (lf 2105473) (lf 1125977980355887118) (lf 2105473) (lf 2105473))) (node (node (lf 125906229502117) (lf 9297969746852769595420) (lf 134153572876356) (lf 125906229502117)) (node (lf 1459212463857246212) (lf 725156514947497992) (lf 1459212463857246212) (lf 1459212463857246212)) (node (lf 778333) (lf 891787497707847688) (lf 778333) (lf 778333)) (node (lf 3522847) (lf 137447141163030) (lf 3522847) (lf 3522847))) (node (node (lf 97318390292621) (lf 6641611587432091074604) (lf 135255768875116) (lf 97318390292621)) (node (lf 51132458688581) (lf 1157554856136638478) (lf 51132458688581) (lf 51132458688581)) (node (lf 7584210991) (lf 9076897037348888281096) (lf 7584210991) (lf 7584210991)) (node (lf 3490135) (lf 1125990074983792676) (lf 3490135) (lf 3490135))))) (node (node (node (node (lf 303109) (lf 3375473) (lf 9002920925262728740900) (lf 303109)) (node (lf 25841409253391) (lf 7822338316140471222316) (lf 25841409253391) (lf 25841409253391)) (node (lf 130306155323533) (lf 2105366) (lf 130306155323533) (lf 130306155323533)) (node (lf 16846332147) (lf 6125057699778824273932) (lf 16846332147) (lf 16846332147))) (node (node (lf 43431850270727) (lf 7379481334988652527632) (lf 1062940778907402278) (lf 43431850270727)) (node (lf 30239992635415) (lf 8043699249423435006004) (lf 30239992635415) (lf 30239992635415)) (node (lf 5704933445) (lf 1157562554597195818) (lf 5704933445) (lf 5704933445)) (node (lf 140204713140443) (lf 1098955282677874700) (lf 140204713140443) (lf 140204713140443))) (node (node (lf 1302685) (lf 7600878297068635340824) (lf 1098987168514752562) (lf 1302685)) (node (lf 4228341807) (lf 9371873843126332932172) (lf 4228341807) (lf 4228341807)) (node (lf 16846119115) (lf 16375881844) (lf 16846119115) (lf 16846119115)) (node (lf 3449251) (lf 134149948997646) (lf 3449251) (lf 3449251))) (node (node (lf 22542605918217) (lf 6715398556030482104350) (lf 1098987168514850886) (lf 22542605918217)) (node (lf 13826064583) (lf 1157562552315494408) (lf 13826064583) (lf 13826064583)) (node (lf 1990885) (lf 8707610875103090622472) (lf 1990885) (lf 1990885)) (node (lf 3277107) (lf 7382646806) (lf 3277107) (lf 3277107)))) (node (node (node (lf 22541666230281) (lf 3506553) (lf 1098968476817408036) (lf 22541666230281)) (node (lf 855780697969049742) (lf 8043591159733843034158) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 43435743043599) (lf 90170758676516) (lf 43435743043599) (lf 43435743043599)) (node (lf 139104664461525) (lf 91268860657676) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 113261375783055) (lf 9150666003643397701648) (lf 882798990956462122) (lf 113261375783055)) (node (lf 8120639543) (lf 7896125297933001785398) (lf 8120639543) (lf 8120639543)) (node (lf 52232641470487) (lf 141304022384690) (lf 52232641470487) (lf 52232641470487)) (node (lf 68727329366077) (lf 90169483231246) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 34636696838159) (lf 9371909843336049639448) (lf 16509747250) (lf 34636696838159)) (node (lf 17114325151) (lf 9371927887421373104206) (lf 17114325151) (lf 17114325151)) (node (lf 14832804045) (lf 1126035157578367094) (lf 14832804045) (lf 14832804045)) (node (lf 3408145) (lf 1107975676205760534) (lf 3408145) (lf 3408145))) (node (node (lf 1400875) (lf 7896044219945569435678) (lf 13556662346) (lf 1400875)) (node (lf 114912455614601) (lf 88520081948684) (lf 114912455614601) (lf 114912455614601)) (node (lf 16846266603) (lf 7305793433487435923464) (lf 16846266603) (lf 16846266603)) (node (lf 3547567) (lf 6272640672762163413028) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1006739467) (lf 3539327) (lf 11140481062) (lf 1006739467)) (node (lf 11879686289) (lf 8043708253324154880046) (lf 11879686289) (lf 11879686289)) (node (lf 936862535504150670) (lf 141298384912422) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 8523800631) (lf 76971317280780) (lf 8523800631) (lf 8523800631))) (node (node (lf 3557007385) (lf 6862900447727854010392) (lf 111062083518506) (lf 3557007385)) (node (lf 67624193450035) (lf 9298276005921082507318) (lf 67624193450035) (lf 67624193450035)) (node (lf 8120901719) (lf 108862456578118) (lf 8120901719) (lf 8120901719)) (node (lf 69827243663423) (lf 93468018163726) (lf 69827243663423) (lf 69827243663423))) (node (node (lf 1319065) (lf 7527046286976412385308) (lf 909834882371895364) (lf 1319065)) (node (lf 1515681) (lf 9372026973210245202010) (lf 1515681) (lf 1515681)) (node (lf 8523603999) (lf 6272532570977943535624) (lf 8523603999) (lf 8523603999)) (node (lf 3522841) (lf 11408850966) (lf 3522841) (lf 3522841))) (node (node (lf 1417261) (lf 9372026940224896368670) (lf 16375513170) (lf 1417261)) (node (lf 1486237360290619402) (lf 765700456868823054) (lf 1486237360290619402) (lf 1486237360290619402)) (node (lf 1639378441399271468) (lf 74774173335560) (lf 1639378441399271468) (lf 1639378441399271468)) (node (lf 3342667) (lf 93469494558756) (lf 3342667) (lf 3342667)))) (node (node (node (lf 42334217805837) (lf 9371648630159615164432) (lf 111061815083046) (lf 42334217805837)) (node (lf 7852171315) (lf 9298276001523035996206) (lf 7852171315) (lf 7852171315)) (node (lf 14027448521) (lf 891806195512819754) (lf 14027448521) (lf 14027448521)) (node (lf 13872528070710259286072) (lf 9076689873965052117004) (lf 13872528070710259286072) (lf 13872528070710259286072))) (node (node (lf 47832446984199) (lf 8855211858086892765208) (lf 1098971775352291370) (lf 47832446984199)) (node (lf 4094074909) (lf 8855419042361449857082) (lf 4094074909) (lf 4094074909)) (node (lf 14564270233) (lf 1318994) (lf 14564270233) (lf 14564270233)) (node (lf 1056881) (lf 882783599672721422) (lf 1056881) (lf 1056881))) (node (node (lf 125356406538405) (lf 9371846795140289593372) (lf 9003074065242245660740) (lf 125356406538405)) (node (lf 125908377247941) (lf 747672313591545864) (lf 125908377247941) (lf 125908377247941)) (node (lf 1827037) (lf 1125974681820774408) (lf 1827037) (lf 1827037)) (node (lf 3309861) (lf 107759522054166) (lf 3309861) (lf 3309861))) (node (node (lf 130303739125925) (lf 9371729710346070769708) (lf 16778215534) (lf 130303739125925)) (node (lf 59928551710733) (lf 1157559254183215118) (lf 59928551710733) (lf 59928551710733)) (node (lf 8523735119) (lf 6272532573176966791180) (lf 8523735119) (lf 8523735119)) (node (lf 3539291) (lf 107763145932836) (lf 3539291) (lf 3539291))))) (node (node (node (node (lf 1543577607) (lf 3482023) (lf 1062939679261343780) (lf 1543577607)) (node (lf 61026049777679) (lf 9298077842039919706156) (lf 61026049777679) (lf 61026049777679)) (node (lf 130306960629901) (lf 135247849332758) (lf 130306960629901) (lf 130306960629901)) (node (lf 68727597867093) (lf 7453223273088327909388) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 25840603750411) (lf 8043564121643404345360) (lf 9224471006431507546150) (lf 25840603750411)) (node (lf 93696104730989123407757334) (lf 7822347327737772490804) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 134705007206597) (lf 111061479538738) (lf 134705007206597) (lf 134705007206597)) (node (lf 138005018534075) (lf 78068681195534) (lf 138005018534075) (lf 138005018534075))) (node (node (lf 1794205) (lf 9297978751853001097240) (lf 13556596786) (lf 1794205)) (node (lf 8523341879) (lf 8855401037858544992332) (lf 8523341879) (lf 8523341879)) (node (lf 6241869901) (lf 16778535034) (lf 6241869901) (lf 6241869901)) (node (lf 3383707) (lf 9003074035555431710734) (lf 3383707) (lf 3383707))) (node (node (lf 10920724719606218129416) (lf 6715425577628246376478) (lf 13288456262) (lf 10920724719606218129416)) (node (lf 44535120453701) (lf 738678858970333196) (lf 44535120453701) (lf 44535120453701)) (node (lf 15906676933) (lf 7231889363602151653384) (lf 15906676933) (lf 15906676933)) (node (lf 3359031) (lf 15838576662) (lf 3359031) (lf 3359031)))) (node (node (node (lf 79791760533807327459983364) (lf 3244411) (lf 9224480012531250675748) (lf 79791760533807327459983364)) (node (lf 3288719401) (lf 9371756733043346669614) (lf 3288719401) (lf 3288719401)) (node (lf 100949364644900102929465414) (lf 1157554857613033508) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 9298276040563618382004) (lf 9076545758776975998988) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 9346855575561) (lf 5829873772398985314328) (lf 9002893906963499352106) (lf 9346855575561)) (node (lf 8120639513) (lf 9371864823832450269238) (lf 8120639513) (lf 8120639513)) (node (lf 65426780905495) (lf 17248583748) (lf 65426780905495) (lf 65426780905495)) (node (lf 139105067245805) (lf 9224110705267177717774) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 10551960982613844549646) (lf 9298275989428408090648) (lf 1108015258624950322) (lf 10551960982613844549646)) (node (lf 1056817) (lf 9372062995410194464846) (lf 1056817) (lf 1056817)) (node (lf 14832738461) (lf 6051162634893771505672) (lf 14832738461) (lf 14832738461)) (node (lf 3522833) (lf 909818389160312854) (lf 3522833) (lf 3522833))) (node (node (lf 1342104577880981547) (lf 8855355976573503766558) (lf 129755928952906) (lf 1342104577880981547)) (node (lf 972891882211819716) (lf 1157554856002420748) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 16846250155) (lf 9224254817156718952456) (lf 16846250155) (lf 16846250155)) (node (lf 3260741) (lf 7453232293481722200100) (lf 3260741) (lf 3260741)))) (node (node (node (lf 5033287691) (lf 6346364587667236257808) (lf 1125991174495420454) (lf 5033287691)) (node (lf 16174686353) (lf 9371873826633658515502) (lf 16174686353) (lf 16174686353)) (node (lf 1712209) (lf 91270270533670) (lf 1712209) (lf 1712209)) (node (lf 135805995245751) (lf 1098955282677383180) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 1243022086335823876) (lf 7895918115857467949080) (lf 1062942977796227114) (lf 1243022086335823876)) (node (lf 12685107371) (lf 9298059835337991585850) (lf 12685107371) (lf 12685107371)) (node (lf 5973385241) (lf 1157560357452955718) (lf 5973385241) (lf 5973385241)) (node (lf 115457138711704186097745982) (lf 9076563774274997141518) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 10773132750418941878276) (lf 9371720694350722990108) (lf 9076707919149887209540) (lf 10773132750418941878276)) (node (lf 2105505) (lf 9372063014101892137072) (lf 2105505) (lf 2105505)) (node (lf 17114587355) (lf 639585919380340744) (lf 17114587355) (lf 17114587355)) (node (lf 3473693) (lf 107756703334422) (lf 3473693) (lf 3473693))) (node (node (lf 33538124898317) (lf 7600842277067709333544) (lf 1099008059235991634) (lf 33538124898317)) (node (lf 129207314800843) (lf 882794047180668942) (lf 129207314800843) (lf 129207314800843)) (node (lf 9298240007368016167116) (lf 134149546344456) (lf 9298240007368016167116) (lf 9298240007368016167116)) (node (lf 3539279) (lf 9224137738959569895460) (lf 3539279) (lf 3539279)))) (node (node (node (lf 112710479126669) (lf 7526983229984559317008) (lf 9076707902657212792870) (lf 112710479126669)) (node (lf 134702591025317) (lf 7896026217641687826484) (lf 134702591025317) (lf 134702591025317)) (node (lf 16174948557) (lf 141298653347882) (lf 16174948557) (lf 16174948557)) (node (lf 9445854497302812229816) (lf 9395912716) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 10256777044239291965446) (lf 8043564126041450856472) (lf 107757643006002) (lf 10256777044239291965446)) (node (lf 8389107741) (lf 9372062984415078187066) (lf 8389107741) (lf 8389107741)) (node (lf 67626206978131) (lf 10805428306) (lf 67626206978131) (lf 67626206978131)) (node (lf 2105585) (lf 108861181181966) (lf 2105585) (lf 2105585))) (node (node (lf 3691323431) (lf 9371900838335818137628) (lf 1107993268392411204) (lf 3691323431)) (node (lf 125358554316997) (lf 882794046778015752) (lf 125358554316997) (lf 125358554316997)) (node (lf 1826977) (lf 7231862342004387381256) (lf 1826977) (lf 1826977)) (node (lf 3424553) (lf 13288128534) (lf 3424553) (lf 3424553))) (node (node (lf 97318390243469) (lf 7527082324569524437036) (lf 1099008059236008044) (lf 97318390243469)) (node (lf 100344827939109294114947084) (lf 1157562552718147598) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1974385) (lf 78074720927756) (lf 1974385) (lf 1974385)) (node (lf 3375457) (lf 7453376408669798318116) (lf 3375457) (lf 3375457)))))))
set_option maxRecDepth 524288 in
private def p36579 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x20c452897525fa4be23c0c6f90dfe2b5437d8adb067a34442e48a110b1616141af835d06b20d4c109813312ea4bdc0ad86f90dfe2b5437e8ad925c22ad427086ef057e035c33c8a83106a05a438c89e50f02092401d819e95971be437e8ad925c21bec56d8acb0c3e4bec97a52ff8b92344297dc37d0b46346297ac6f9159616142c7833d0df21bec56d86ff15aa4b8455a92f5157e10ac03186fd15b2162c1af83591a2217245088081010622944ba92fb25fb0afc97bc11112414bd62e3836519814bae2d1837ea5c30cf437c86ff15aa1bec56d92f50df21bfc56a92f713ca4b8401886fb15b6162c1af835925fa172450892eb114a00dc97f52f7a5c200c419e86f90b160d7c1ac92f7022a2484980c10318314bde97080310b1e162c97b83c4a5f31bec37c8adb05fe14bc0a886fd15b21bbc97c52fb8df61be456d82ff0a5e054437e8ad90dde187c26e92f98cf24c0441752f78df61be456d837115961bf456c861f06e61bfc56a92e100621724508835d06b206d40b486451a314b8619e86f90dfe2b5437d8adb0b1e161497e85c90b8e284455f92fb25f24bdc21580630102020c452897502a2092c29782ff25c21cdc980c7150eb604b297dc6f90dfa2b642c5835f06b20afc97d92ff822a248297ccb8b0df21bf456c8acb09ba1bec56d861f0dde19e441a87190f0220c438b87390dfe2b5497e85c7157e1724508833d0b1e16141ae835325f24b84215821306e6056c68c819f0c8a05a44f252e180c60204452815125c14bf619e8d10a5f70af415f89e50096248297cc2490496279402488a4a5ef0cf437c86ff15aa1bec56d837125eb2afc2e38d10a5c311cc064433d8df21bf456c86fb15b6162c2c2833d0b3e167468c861f09562b2a19ed2e10df21bf456c86ff0df6162c2c285df067a13742708acb156a4bce1b884a29033092c239860a867b1bfc37d92e10bbe178437c858506be0d4c979833d12ea020c099433d8b8a1be437e8ad90dfe2b5437d8adb0dde162c1af83590a5e0bfc35e92f110920cf415e82bf0e2a27944908819022a182c025846f15694bce37c86fd15b21bec56d858b0b0a187430f84a515954bc617f852f0cf21af4977c82f25db212c42452eb8b1e0d7c1ae808101a94ba61b3801b0f861de40b352e78eee1f063fe87c08eaf1c743ab52e581064b2a971cd2119d2141c67c52e18df21bf42cc92df8cca4b7668e85ab1a294b6e1a98359050d4b666548c8305b2348296bcd3519220b6465852d58c424b4e622827319614b46930882ea59f16ac69652cd990e2efc0ed8c3ea59716141af835302654b2602f83d2a58f0b6491652c589221f9e00387e7102a1c2a961c103000e010c380872190761c82960c6651a55483613d920ca57f141c24752bd8dfe1bec2dd85dea5771be42b48592a5734a4c3d752b18aea4ac440152b58aea4ad436e52b78be215d493192b5a5221ffa959c3410f5e4ac638b88310ced213e4278851108d4abe30b859aa55b093410752ab89de12924dcc4770aba4a7c4dc859307b24aa6277837e975f2eb45d78360a54f15f42bf8360a54b0dc429b84228c271bfc309529f8a6214cc1bf4a518f5a0d024dcc477253e164a4ccc9b9013a026c4cc49b99372026452852a382d20222950c6150cc94a7e1d98454a53b16ec213529b8c32198a94cc2d904d14a5e26b8806a52b1c74405522983160a923a6d2290e994a4e38b8830900f15d43ad884b10011c6e38d88070ae94a46428884ea51f20f43a6528d89ea1a02945c5810789499e2db85e68f1f499c3c752898b6e178a5cfcba1173e0d82943c15724e6162c1b052858c32166a941c16906120a12940c5a10b4e1082086c157021949fe277847d06e20f1293ec5b70b3549ee0a98157119949e66378c6d06c1312e6258c4d06c149de40a8786a4330f4c90c81c2a4eb167c2cd411382ae13dc089527382ae044a938c7d10fc949be2df859aa4db17042cd473390561cca935c5c107cd49a625b84b30ae9499e40f875ea4cb0fa41ea46e18de2154c37052638de21b82930c84b0eb5497e37986f70ba149764258818a4b71f9441fc82b107d205e0fa80848fd316942cd47db902e21443ed470f891e1fa4314870f104d49663c1880d9076203292bd21924391c0e3c18703101a175a3a7c8150e9d495610c821f17b129ee37f86fb0df229ec53a85c714a9494e2c7835f06ba02040685251a43e0f5a383c707000d493e03083d7249b48640e2524b80ba085c0e2478b8c7a1292389c7130f1549263c4870d800e1c3c386477d8e261df2398c83d0e611f4641587d0a48f006c0b352458f0a058c38487728ef31c4c3bc52438b5e3452917c6ff0df648ba920c40d06fd48fe3b88782a47b1ee43f052318dfe1bec918520f800e483c0b3474190761d02562c5fd0be62b1291dc6210c3e48e61339237a456123a91ac7fd0fd148ce40a87e6a46307dc2f0522f8816177a916c49104d248ae3f487fd0f3148a641e8792a44f1e443b8c83b0ee1489613a82668e5320ec3945223902a1e5a910c3d5243f001c3e8882b0e0d487603083d4a437006c0b152198f121f563fe87d4a42f1f3c3dcc83b0f71485637f86f914d629bc2f883d6a4270594908c007241f1dc441d8700a41b005c0b347c5907a1f12905c82b0f091dee41e877aa4130d741ac818b0359) (ReplayFast.packedGroup 6 0x2c0c4eb8a83127a0d641a98283050e05a430e8a3114ea0cf40738b0f165b1bf437c92a0961f1be437e86ff16be162c2be8b0f184529d637d86f90dfe2d8417e8b0313ae07ac37e8b5f150624f415f84e5029e1bbc1ac834b031629d4190823d06821ebc38b88310cea191c1544b278682042c3d7875390661d4a58ec58f06be0d7405780d296070d641a58b03163a0aa2122c6fd0df6162c2c2824515c52c7637c86ff0c8e1bf45af8a83127a0afc272814f00c61bec5b086ef022e2614571852f05fe187409692d10ce92c0e37c86ff150624f437e8b030cca1854571c6f90dfe162c2c2835906a60a1c2528ae296072c0c19e4b1781ae2612581c6f90dfa1bfc5af858b0afa2c0c587c65309962d3a581c6f90dfe2a0c49e858b0afa308c2658b0283d71be437f8a83127a0d641a98c17161e07ac1438ad58dfe1be42c5857d06b20d2c56a82a5067a03bc5a78a11099507ae37f86fd0df61be455881eb0b4a2b5431e41eb8df61be437f8b610dfa2d7c31081ea961f1be437f86fb16c21bf45af8ab5156218840f58a83182e1be437f893d156a1bf437d858b0b0a18fc56a863d0b46128a56ac6ff0df2162c2be83590696185415684cb15a92c0e0778b4e95c72d0c06d8ab095b70d741a5823095b34ae41a0452b8a5615d256acb4f01de0cf23d1c839053e1c743d14a9d843a31823cfc8510f3d2a0e1af83590b16044252ac14d0a9a201e403812c94670904305473b99a633a421a8d1483d732c463183590696307415281ea8e331c6439d4a2190a21d924f5c59f06fd270e37e86fb0df2185433186650c7a12b4147826b12f71234493d22b04c922be60c8cab06b20d2c1548d2b05360cf23d6c45907351e161ac834b054917a637f86fb0df217a43c28b608f3b141c963478d8b4a05da3c2c5cb14651c2637f86fb06ba0d4c2f2859d257a08222f4c6ff0df217a201dc6ff0df224f44f58b0f00762e2a2f4c5c70b9a28c213ec35906960aa210dc36f25ce05920f5c29706790726114818e833f1c7439f407d80fa1be41ac8c3d06a60a0c6548273153901f60cf86f90df62ccc37f8b2d00fa4bfc510407d839207d403e8ca919061be41a9834b1a420bb416c8ae280fb01f40e481f5190634540f5821504f907ae0e481f50df201f464185e903d6086c0b7859b0b7a33a40308ca903ae09ac1ae834b14aa070411887850e1206443ca8737851e09922f4d2db03d509f610c818f18b507ae37e86f9166201f437d8b33153a05dc31085a51a3101f60e4806302b61be437e8b310df62ccc37f8b2d0dde01f4581846f03d628840b4816b153a0dec3108d190dfa1bec2c58585048b128c31f41eb848a172417e81eb0c1649743c6407d8392018c0ad86f90df62ccc37f8b2d00fa00c402488af02a2092c23980c90e6e1c543c6827d153a05a451085c905fa07aa13ec6f900fa012c4938049115e1bf459886fb1666188413e407d8df21bf459886fb1666162c2c2807d0c3a187c2528b1c80fb072437c858b06be0d643ce88af00fa25ec0468169153a035c2f4407d86be07240cf86f90df62ccc37f8b2d0b160d6403e8a210b922e3408a9301124d1e760e480bd25461be42c5835f06b22a742f4827d8dfa1be459882b90df62ccc17c86ff165a092c0a8815b0dde0d641a584e501ae25ec3d687150f3a212413e89c306821ebc38b88310cea191c08e8ae304c20aa419e49c38df21bec59986ef1506270c08c811b15c62c9c16b85210d712a0e37c831915a91eb637e86f916620ae437d8b3305f21bfc596824b02a21bbc3d68341023a2b8c08b8319138529ee2c7835f06ba012406a49e7854e206e14c833c8393067c37e86f916621bec59986ff165a34442e48a21039216940b78d190c422a720e4c353033e0d7437c86ff165a1bec5998d110b92288410781c91a321abc690926f0c324b720e4c353033e0d7437c86ff165a1bec5998d110b92288410781c90b361be437d86fd0b1616141af835906a6086c54e863f0d6604cc0bb837b12f6035c493804b02291ace2c585850945086e67c86f90c624bac58e8497197d072637c86ff165a1bec599819f1a22172451081c914f617bc68a419f8df21bfc37d83530696067c2ce85df257a16dc17692d915c5067e54186fb0dfe179437c86fd16622ccc2c5858506ba0d4c68c861f163a067c10492bd0b3e12820cfc6f90dfa2cc437d8b3315b21bfc2f285c5165a1bbc1ae834b02b605a40fb816f13ce177c15e82490b6e320c5b48d151a421acc56d8031033e1dfc38b87af10360d04305821b08ca11cc52a8b17115e02bc11a4adb95062b6437f86fb0bca1be40b489e70b1e162c1af835d06b203545c588af006e17a256cc6fb0df21bf45988b33153a2b2c3108d18957f0dac973816295071bec37f85e5040e2a0c55f8acb1a312b5608e8ae295971bfc37e86fb0b3a18f42cc85de957f1bec37f85e5040e2ad61ac835305050a361ac835305192a0e37e86f916621bec599835906a61874310828d1539207638c881c8bd3045449345e58bd216542f24a118dfa1be433249e58cf20ebc3e5c8350c8b207c3e5463f8c8a165c31f4975840e1782452c7c91066206a19ec33d15961e062c5858509490cf637c86ff15aa1bec56d833d0dfa2b649708ab51a22171c55f85c914221874270858b06be0d643c080630102)) (q (ReplayFast.packedGroup 6 0x1bec37c8ae715da1a1c5754afd80c248624fac9f50be227ca56ac6f9144e163c1e38585084e1bfc50a8a2513e617cc56a4ae3978607846924ad597860fdc692499d802201e244fc5fd0bea00ea44cc8991156029443f4885933a2214052889e933b026c04e899c915301f437f86fb162617c450a85c916291d964cc88a88c6f18b431b859a8e6b1bdc124860a8677095c068412d827e1d9442887350eb2031419d812c8a6711f429985928c131bdc3044ab382ae051a31cc6390a721b3a099c15502652ac60e392ac94eb167c1bd49ed8aee15ec21349e589d2158c23b859293b713b408849d78c321a8a4c3cd150432316a4a1c37906fa167c21347558452075208ac1150df61be41af858b0b0a0d641a98111050e12943aa8942917b082421185e48f9b16ec2d092308e7f103404343af89ca11cc1258151007203241d7873f0f6e1f323aacb4701b62aca39ec82110121cf233ac24b08e6031208ac6fb0df20d7c2c58359022a16141af875514ea187437d86f90dfa2d8c01d86ef0b1615f41ac8031023a045c08f8b0113b62d6c08889d70632052c2a689430c8e185415f84e50cea18ec41684a310a20d8c3b289e5027a2c4407483b5156120c66698c17097633e23aac7550df61be42c58585094628c45a347558df21bec30e86fd16c600ec377835f0b160d641b18755162220c401889e5057e04444a148318df61be41af858b06b204523aac6f90df6261c1af858b06b21d5408ac11512862e2c0818c168eab1bec37c86fd16c61d5415e82bf13da012c4a147558df61be437e8b63117a250c27283b50062053430e803b0dde162c2be8cf90cf203644188837168e20cc404837110061d54599810b08d614b49348ab189922d4a45ec3b50062053453a861d0df61be437e8b6300761bbc02388bd049611cc67c8cd3156234743398615106218ec41983710e722ccc03980c895631bec37c858b0afa191c25c84c716a5279623784e113c929d62d285a3127b1bec37e858b0b0a0d641a984a3127928c665f849719f1275e37d86f90dfa2d8c2c5857d06b20d2c26582a916a60cf432980f51845261611480ba927b0a0c31f48b9876a0dea424c6151386124c31d4847909a1d864048760905f18542cd4781876a014a3b7c5a30b351d6e3ad81cb0b351d6e1ae83530b4a1674109452b8df61be4295471d8e3a1dba38fc58b06be0d64088804e8e2b1bfc37d87098b3a178235ec6ff0df616742dd85e0853b0ed4028429998b6347414c8ca880771bfc37c858506be0d4c01d829d026626122f4c3b5009d14ae2db86a6853b17a460b86fb0df21bfc5b082ff0a5e00ec37e8b5f0dde163c2c585850afa1c7c5a18a83127a139415f875b0c3a0a7403e92a5084e171435e88490e2a20bc33a864709962d3c25e84bf0732333a14ec75b029a1bec37c86ff16c214bc17f852b025a2a0c49e80d71562305c01d858f06be0d741a9807300ee22e451880d1053a083c109816903922b5214ec03b0df21bfc0a686fb16c214bc17f852b025a01dc51883e9150624f437e8b5f09ca0afc06b8ab10eb6187460b86ef06b20d2c2e287090d7a05a44248715105e19d432382a9067a064414d829d189d1d6e37c86ff0e3e1e045a1452b8df21bfc38f8b430b161614295875b0e2a20bc37c86ff150624f437e8b5f09ca0afc37786788e3f1be437f858b06be0d6438f45e98df21bfc2c5835f06b217a45a1871f81b229d22f4c5e90dfe1be438f8b57182e1bfc37c858b0b0a15f41af83590696049408884a3094a275c49e85a301ce03a419e8b4f0552132432f859b076a0f741bd45e98dfe1be438f8b57182e00ec2c7858b0b0a0d7c1ae835906a60d2c06a9287117224f44238b43024a2b8c25189d70b46039c074833d169e0aa432f859b0b7217041ef83dd041e2cf405a807d0bd2026c5f748478df21bfc1ae834b06a60d6494380d912791c7e37c86ff0b1615f41af834b0e3e15242a68547167a275c5a78147089a132238fc6fb0df21bfc5b0884715fa1a2c38f484796060d4c1a582ed0b821bfc37c858b06be0d641a98111127a035c06c8ab116860a0c14385a50c62166a38fc3c70df61be437f8b6105fe14bc37e8b5f0dde0d641a9850b0fe21c7c42386b90c3a18841438ab0960713ec60b86fb0df21bfc2c5857d06be0d641a585bd0d42186415484cb067a2d3c0778a75822224f238bc2ff0a5e1ae497786748a571874252452185fe14bc17cc14d025909162d3837e83d7169c1be403b8df21bfc541893d00762ac458b81eb0df21bfc58189d7150624f40a7811d048a2bf4423811f06321c7c5ab87650a9a04f2122c6fb0df21bfc5b086fd16be00ec558862105f21bbc08e8afd023e2d5c290868b0d7107ae37d86f90dfe1bf401d8b0313ae2a0c49e8359069603a40738b4f067a0aa432f8ae3048a168c31e403b86b20d4c14381eb0dfe1be453a858f0076162c59883c303222c3c58189d70dfa2d7c541893d057e13940a786fb16c21bbc1ac834b0c3a168c15486470c2a198c33a863b072620c41b88b3d0e2e01f42aa8461100614aa598cb0f14ea2a0c1ac8353009a4b6c06582830b4629d40ba81f503d60d741a58235031d2c3e53a803b03d62a0c2c7858b06ba0d641a9834b078a0134065818f25b60a0c2d2817503ea08d201dca8300a600ea53ac6f90dfe) (ReplayFast.packedGroup 6 0x4cae00e8eb0a65311fc309532787ae49c42475319a6320f4a917c5ab245d4c9624c848ca64749c41eb532185364c3298fc7e7091920964128788a63b1c4c0e046a787620e5a352c6a70b321a92934c19724d14c6698c87d2a63708740e05319a466123298bc5ab1f8d41c62d8907099a7003466950718b5641c298ad23309214c4e3b687a48fbb1f743ff5311a47e0702987c01b001a363a986c27504c94c2e3dc8006a61307740b35307842e0702982c28f260706540c85301834a05c25a7cb4f0b62467a97fc78903812d3e5a7922ea5fb040c005801f25f703f43a7870aa5f3069414e808102e92d3e89992eb169e47cc7d092f7853631825a7c5a5169e06840c7824d02e92d3e5a7916d07e2208a978c01d0e192d3e2d280610c8e2d3c0eb817502f206941358ddd1f42007c005829b16bf1c343cc8264969f344c68a827f05c6169430b806116be3e8497883e925ee085411681c106c21e2414086c3246a2d3c32152f79f42064c0c782a9034a0cbc6ee80bb003e002c21687110fae0f4a978c5a5117209146ee801f25e12d7e2d28617036e3c545af8215046a070419a87890f0648d4406848d0922124c27d837f0d4a0fa497ac6ad0bad2d7e13f85a50326063c14781a51bba0074978837f03d60fa45af863b0c821ab413585d704ca1e6c40952f1892612343f592ef80161c42975c4bd1f410ba616182a885c70b8c174427f84fe068c3c652e184ee099296dc5a702f14ae624080d285d30ba41b052a58342063a951c2652543189c94ac8010f214a3620d837ea50f0cbc0a3528380161c3293bc0bf00f120ae415839690670fc424b8832a4d300340b1525d851e064a917d029245e44ca922c3d7246312b4216839aa45f07747d09229853631aa90cd2712439337e1b9839699a7007c3864ccfa46a1dda661c397073a0daa635c273002e2fea630c49904ee25ea627c28f184b064c0c88215032a3092626cbfb02ce0a3c3b98193241608540e04c43873a10b41cb4c25a48a0702411c4971045303600e80bf00121c1c395807897ff09d45fdc26517bb489c0b34b6387a61f3c3eb87710e26058c5b0c1c114ab065410a818e9467004c0b1476f8c2e1dba428c2670386212e135883d83ae05e241dc71b10a920ce00c836e905710b41e94825a46a1232411c019103f123491e836e8fd3185c3f4474d84ca1d3407e481587ee0f4a407c7a70ae9202e40e87fe825b053409647178de61c5a404c6f325e11ff62918a548feb1bdc51947b7858648a233cc6f50cf119de37a86768ce71bd433946718dea19c236ec6f10db91b7e37886de8db31bc436c46db8de21b6a064c151019103160a880c48c0f1bdc303460b8dee182a085c14f02151ae637986b88d771bcc35d47a78f6e1e9a3b1c7b70ec51fbe40487f48f5320243f7476d90121db2388c7a90e211e6e3d4879a8ea31ea43a847498f521d22393c7a90e4d15663fe85588e8f1ff43a3472f8ffa1cba3eec81f0fb91f6640f87d88fdb20cc3f647c990661f223f9c84b0fe51fc642887f0900b20544124745902a1d12401c82b101d1cae415872a8f6320f43d84723907a1c8a400c83b104515d640585748fff20142ba47fb900615d23fcc8010ae91ece3ff85748ab31fec2ac47b18ff215621a0c7b306811c063d88340800f1c0400347118e22001a382c705000d04f60a5813c827f052c09f40c782a2031a52ec5bd14b91cd623787349567159c55946398df618e25afc6fd25190cee0ac833a93b7055c4ed4ab186062ac233ac1510ce9206637b881896b711f495247af85924a0a06ac15901a9033e0ac80ce81a7056406940d182b203420a3c153028d184637f86108c1f1bfc307460d8dfe1832087c157021d04460ab81108eff16e491746d38df61b4a341c6fd0d051bb637c86ec8d031bf4340467f8dfa19fa375c6f90dd51ba637c86e88da31bec36846cf8df61b3a366c6fb0d991b2e37d86ca833b06741a087af10661dfa5abc2690f2e070a5a9c6ad0d511ed61a08575252a1ed25a7c49309191eae3d5834096970d043db87b4969309a40e28797a4ee1e5a22ec0cb0111115e06580b2847311742bd8456846708cc1a38238968f1bec6988c431a4a330c69686af093609ec5524b43881a084a59fc28f04d12cf666985ad1a292b962dd81fd03a5229e4db8ae50136229a385c70b000d2ce6114819295db0bac4ebc6fb0df2275a573cae716022bb2574c03b0dfe1bec5744b378d5e3462576c6fb0df22bb2574cae90d122cea52fc0bf014d297637d86f90a2e18643504a498df61be45248a5f14ba29043448b15962a31aa59ac61f14d1210640a884086bf0d7c2be834b028d2cce28b86a096631bfc37d8a590b92297254eca9d042e087c6464a9d953a313258bc5850afa1462153c2a717fd2bde37f86fb00762d543448af695eb1bfc37d803b0d0e2cea578c6fb0df22bc45808af50d0e2bca581c5c700f92bc637d86f916062bc258accb7052e3092589cb13162e337a589cb151625296e59f8a5b0be62ce258bcccf097a303258ac4b9097e304a589cd090976308a40dc69324b61242153c34b06b20a9c5f98bd517f62f7436a881a93cf32541ae834b06b20d4c62589e724f12c46525868914e52c3e1ac834b054e0a6419e4b0396921a245a54b018d1a1a2c08a4aed95ce2cdc3448b3495cf))) (q (q (ReplayFast.packedGroup 6 0x33bc20e8bc500b62cf4295818f0bc2075c1f4835d06b20ed453d8b93036a00243e68c9103821e2439787d500f20f4c05f842d016e2fda3d7c2a7167a14ac0c781930dfe1bec2cb85990bc2177c37e861d25ba197c3d7839906e2227453b8a3d0c46299a44ec89d146a299244ec61f11390a9e1538cbe913b189451d452b854e165c37d86ff0b32177c37e86f90b161614295811514f22274518861512ca1be42c2857d081614649718a6e946314ac5874965998a128459a452b8a56227630c8d150b5e16ac633452b86b20d2c152852a8c171a24536452b854e34542cb86fb0dfe16642ef86fd0b0a15f429586150c16259458a85eb14e629c4343889d14d6326c205851892cb32c460e829718c5227634393b518260a5c62b460b8dfa1bec5228a471a4233e468c8ca90d0e4ed2295c6ff0532290a153c2a706c61bfc37d85970b3217842ef8b3d0b8a1be42c5858506a628c41e3841317aa28cc34284a10a560f64226925302661a7c5348a6312ca298444e85230c16152c3f7850a8d3f126c24b8d048a5728cc51885990a561a7c1f3452b8a2e14aa519ca330f9a2f542cb86fb0dfe16642ef8a3108260a9c68a85e1167a1be41a9834b05da4eec3d793bd0c364efc1cd865f032629249d78c3525ae17dc08a8621147d30d637f86f9186a293a9dfc35306960bb41ec92cb06be04a29ddca33054e165c1ac8353050e05da519cd151466064c9d2c5af18b528ce1a985970df61bfc2cc85df1462104c2f0835d04124f0c51883530b2e1bec37f85990bbe104c2f0835d041207541698bd5054e075c1f48b3d06b20d2c9e2839b07b228cc61cc18f054928ce9e28399073a0a3c1ac8353050a1bec37c819514664f046528d0d187209d451bca3f146e1a1c51e4bd58b2e1bec37f85990bbe28c420982a706c634542f081d707d22cf41ae835906a60d2c9dd8195277a2f540fb81d5274a0b4c14793c507320e7451993c1194a4de49df8c38a4ef015c93b4bd58b1e162c1ae835304122f540d28193078a4f1e1cc93c58cbe09f29e1c59925cf0bac0ea4c45988a31ac6584a33978a311400a92e714654f0624a83670f861de43cd921b04d230b29dfc01517fd4ef622680b714f60e5a9ddc18f2773490c62d53b780ae30329d2c19306ba0d640d6525594ca299c51ac62114692f561ae835906a60d2c92a8bd51895325e64b86d519292b162d58d3894632cf41b185970df61bfc2cc85df0b1e161421185e10102020c10381fd03ae0fa42be835306962b1430c851905da28c49d1c147025130d62f88a4a94630d8c2c5835d06b202dc2168111186a197c1c98193009e06b49db93a5187a058c3bb87c114620dba61ac6fd0df219a41cc828f073a4e8c61a53b786c6006c9a553a386c64e8c03083d30f9e1ee45188366a74731bc6358c2a986b32846358c34958b0d8c59e85970df61bfc2cc85df0b1e161421185e10102081c2c5857d06ba0d641a582a90996064c1cc81ad27460f12153c3630dfe1bec2cb85990bc2177c2c78585054e108c103893c854f0d8c49e86150c2e345459e87cd158a0a641534ac586b20d2c54ec2a903251e1669086d51a390a9e37f8785067a0a9c521c5eb14850a9e19e86ff153a2b1422682a6a46f0dbc3e187bf0f3648cc1348b01091d2d6637e86f9022a2d64310861f246e09929dac68924752f5610e821917a927d637f86f913e94ece1f485e4a76306940c753af913e1bfc37e86f914e217c453c4a258b6e1fa24fbc5a10bbd22f637f86fb0b1e16141ae8353117927d651289f513ed289644f86ff0df228942f98a26a5cf4b9c1b553ad8b72104c1f153ab80b207029d4c4bb10454e9e02c82d916ad1dfe2cf877ea74b063c61e80511716065c62d53a3822201329d0c5b907c5182e12584731042182a9cfc0d1019e096c029539d861e083a9cdc2530c254e661198235049e0642025c04b059a49ca5f0c3b306f92f7e5ef8be10b254e5e05d80b5272b094406a5393842a49729c8c3c50af6132a9c7c43507a54e360808052a7170e741cc5389982e30541b04141828208b405d5387897a4bf2976c5ab169d29469768a50a70b0a3c0c85383a492070a9c0c215051e2d22941c01f250520f641e81c2a6ff0954107537d804a4d429bdc309049a0d829bccbb9176e0d829bbd24903814dd624a8628a6c70ed40d95361a6c61ef43e883d3085a4d841cd5373800e1ee49a9479782ee05d413581d704ca1e5c0e0537189e604429b7c479072d4db601092eea6d7159c2655369859206ca9b3c4ad07354c2e00c930b10654d9627d848ea6af12f49ab52f7897a4bda9b1c367073a0e649b0c4ad26694d7e0f08078a6bb123499cc39d095a0e625a7d339169e47529adc47508b14d661f4837ea63b4c743eb4b3f967e064a9abc29b25f94d56007801f0e0d4cae011932aa6a70fc41b753518e0e4cc43e88c42a69f09a49a6d2230e154d2e00580191afd4d2635586a1060e1b4a9a3c18b18494d1614d8268905722e41da83e910554d0e0e1879704cd0abe1da839885570abc1a282aaa683021c126830f04154cfe985836ea67b1e243e087d506d6310e62183d2a0e316cc838533b8b460dea99cc5b3211d4cde0668084a66b12343f287e10fa21ee41e98c4306cd4cce1ce8396a43348642485331a6160daa997c0090e0d4cb600f800b0e15) (ReplayFast.packedGroup 6 0x1dfc3e7877124191dfe10d83d319d11cee1b3859f0dfe1bf437d86f919061dfc2168825083a177c39d85991057198c96e482586ce320c10d8ce9113a01844eb859f177a2094493882b117a4cbc5c5492786ce167c15382150dfe1bf437d86f90fae1c4c9d581d70bc205d42cc818b25bd22f610d8ce9190601841b3859f06ba0d641a9834b10562e2c00f9388904b2ef410d8ce91906018437f86fb06ba0d4c61e820903b6004c49385e48eff320c1b3839b072e0ed45c584ad043633a403083670e7610745de8009182e007c3888cf90fd64c9239dc4ad043633a403083670b3e0a9c10a86ff0df617941bf81d7092607044128cf886cf086c153858f0b160d741a5898719d232fc64180610e760d9c216839b072e08d41e2877f117a086c6748061197e0a9c10a86ff0df6163c2c28bbd08460fcc00a85e5267a075c9d548bd873612b406580b5022e33e434f808707d24cd23bfc58b0afa16743bf861509951dfe37e86fb0b161614251863a86cf1dfc10d8ce9130e320c44e87bd197e1bfc37d869f06da0d9c00d83e9187a29a42f2477f843633a44c38c83113a1ef465f86fd0df616743bf85990c76124c00c836c8eff1dfc45e893c913b018415382150dfe1bec90587d1038222742f7473b8436163c2be84530e76162c2c783bf0dfe1be45838b0514d717ac68a473b84361cea534c21b19d20184153821503ae081c0e08bbd0f120fcc3ea85ee94cf006c55f4a498f7a482c0df4987949232fc3e68c3d0036086c6748cf90d3e261c1b68d210f7e141c919848e94cb48f42464a638d3e331424d8499197529862c2857d15da14624e1c6fd0df6185431d849318fe270c6374a5980c229624c3c5b70436163c2c289870846296e1758ae494b34c741e949f78dfa1bec56583710c7d275e56d82a692eb0d4c1a582ec924f0fa45b148bd8dfe1bec2d089748eff086c37f86fb0b1e161421189f711791d6e342821b054e1bec37c85850afa1af40e385190efe2c043ad477f8df61be456e8b0b0d122c223adcae10d0e2b7a10dc21b1679176e92481c484371dfc65f82a70b721d6c37f86fb06ba0d2c2ed839d072e0e642268235046e1f3449385df0b360fa496e865f0322065430e869f195230f413a801b0435249e153835d0696176c1ce8397089a08d43e68399095a1d6c30e86fd0df2165c96e8665051e33e434f8ca9187a123413a89268bb71d6c2dc861d0efe1bfc37e86fb0df2162c2c285db0bca17841f484130b2e168496e86630cca1284256828f13ae074c1698a4509f629649354a4599f248b465449d7977a275c61e81db1905176e37e86f9148a165c2dc92dd0b0a1dfc2c5875b0c3a128433185db0b420f8c52cc39306b218741a982850d3e32a461e8275152129162dc86fb0dfe177c20981d7054e1dfc2c7858b0afa0d741a9834b148a08d41188209089a166c1cb839b078a06940c8865f099529162dc86fb0dfe177c3ad87cd1489293e11493b8948b0fa44ebc61d187a32a434f827525d11d6e3ad8d19167a275c52286150b1615f4525c4cb0735275e3bf89d714931f3449e49d7854e0d741a589d7148f113411a49d78b721bec37f859d0bbe0f6434283530696291417686150b1615f42638b1315e11d6e2dc86ff0df6275c2ce87150bbe104c3ad8a450c2a2b146984a458b72290e2ce859a8eb71bec37c835d06a6185c3f486a30eb608224ebc5b90dfa1bec37c8d35259e34cc30c866513ae1a84331828f05a613ec68284ad245a32c24c3c2a70dfe1bec37c85e50bbe071c2cb86a28c174c543df42a7854e182c2ce8d188c173454305877f197e187437f86f90b1616144c384a10d3e29a42f58a62930f290c3058b3d190608744c38beb031e11349d693bc854f182c2dc82a70b35290e3e68c3d0c1616e415381d103aa28ec3ad8d190c161dfc65f8d150c1616e459e82a70b3607442ed83e503aa28ec3ad877f0b161614250801b09f607440eb8cf9092a290c3bb816704d614ac37e86fb24a9290e91a87c1092a0db499c848a8c17345437f86fb054e182c2dd859b0b3e163c2c28a3b084617940eb859d0f9a4e940c9828f1a3230f46548a3d802e2ffa51dc5bb03fa074251ac5eb14b1182e37c86fb0c1616dc15386a11467049c351460b8c163482508c0610dfe1bec90587d107ae487444f8a10946316842cd460b8c163452508c89d0381279e37f86fb162122760eb93b28c171a141ac834b113a182c64b8a9d13cd182e1a5835306b20d7444e927918f61a1417682a70dfa1bec37c85850afa2844331851918fe0a3c256850715ee48b424887eb0f360994135860b16b24b5c2ce863c8c1717cc305489d8d0a0d4c1a582ed054e1bfc37e86fb0df216142be85ab146228cc50886630a320a3c256889d1942339496386870a5617ac5394a33946232cc16c852b0dfe17ac5254a318df228c465982d90a56293a518c6850b0a15f428c889d19d125961f48493048922761538a110df21bf433184ad051e1bfc37d8061113a340465282d916922d5c134889f03ae1e642f287d507d217ba44ec0610a0e4b1c65784910fca1f441eb889f24291ebe9d786ff0dfa1be452d45f98a0e12422f7c06107a50a9e68a82a70a5717e42f7803a854f1ebc295819306b20d2c153861505510a9e59e852b03264f1c2cb86fb0dfe16642ef82a70816)) (q (ReplayFast.packedGroup 6 0x6d459e83b5006624f42d441218ba2048467443778b1e15f41ae834b08b208d44fa42a78faa1dda0b6c77102c9048653681210b4a168c61e8cbf003604842d2858f0ba2161401985a308420fc437e86fb054e18fc1358d1500fa0a340ca81650ee6200c2f5816d03ae174a153c1210b461aca0b6c28d06ba0d640d681b50ba200cc37f858f0afa0d2c1538a1b117a117422c82351152227c5294121851a1744019858f0b0a04842d3928102da34546888d19197e0fc403e85eb06ed128637e86fb165e172450e43778dfe1bf437d8b2b1652188454c4121851a0d642e8859700661bf437d86f90b0a15f41a992dd0cca48241428c3d06ee34946968121195e34c413a8d010d5e141c28c8aac86ef1bfc37c852b1a3232a413a8a3f0bd628e21b3c01706cd0a9e2e88595167a0e5c41281d0851b345415381150bd60a9c5198b3d070229b425085d10b2e00cc37f86fd0df61be42c7858516ba2cec4f482bd06ee191c3318393161a13846748677106a19143118b2b0842168c146462388d20fc41d54377854e345408a85970b2a1bec37c87850c461a82146c5d100661bfc37d858f0b0a10841bb828d16810a9e2c785d10b0a00cc153842114da345434f85c70bd601f234fc5970b2a1bf437d86f90d3e1a8435184fb05a628bc96e469f8d3e0a9c536803b0b1e17442c2803308421bfc2be8519197e34841f8868716450a9e2e88ce914c2168c5198a6d094234542e886ff06b20d4c61e8d190d5e34841538c8319520a14921827518b62a84412818e854f16542cb852b054d29862d18a3314da17442cb85950df61be42e485c719d234643578d210d421a8c1698afd1906298496e4a33967a29b468a842d157e28cc5398cdf14f128ce55f8d150d3e10b459e86ff0df604542f8839706e62cac1e48b550c4717442cb85950df61be45198b16851b1bec37e86ff16ba3464311828d155d2b2e00d836a957f163c2e88585006610845368d15157e17dc08a4abf94e629e62f88b0294e734542fb803a94df488c13244a180663444250869f8ba233a2250c5a71a2a32fc1f8858f0ba21614940807d0b4e32fc2d286ff0b16128434f85eb1631048637e86f90b2e19941478663095a165437d86a10d4613ec1698a448117048404545d18ba23452339c05d014d174667c86fd0df2165c5378a6d0ba2187453886d51a3a19941478663095a318465445d196d217440eb8a6f14da165c2ca86ff0dfa1bec37c86ef1a32169461e81dd03ca078c64181d303a20b4c53981150daa1b5c68e8665241217ac5ae89e9057a2b643394a738b2e1bf437c85c900761b543438d1d145f198c33284ad051e29122e8ca6f14da165c37e86fb0df24b74332828f0ba22a7467c8a710b46169465f8c3d1952006c91b8a7917f5174667c92dd14de29b437f86fb06ba0d2c2e88a2f157e1a1c29585eb0bee2bd45398a4716792b1640185d2945f4b742e88a6f14da1bfc37d8abf16021a1c2f58a2f15f6071c2958a72957f165c37c86fd0cc612b424887e510062afc2eb45d194de165c37c86fd25ba198c2568a6d0b2a0fa41f284fb09221f944018abf0bd6174255fc6fd0df2165c332828f0cc612b43448a44953b00ec2e3811494f309ac249863e94e32cdc08a4a6f94de34824c2c44d130929be2cb85950df61be45994a6d80663442534c0330dfa1be425684bd0cc634aa4d6c0330dfa1be4147829b2581235e4db89ad01de235a527c40d07c52846105808493ef163c1ae834b046a15f422c89f70a562cc24fbc3e913ee296464149f7843a320a4ebc0330b1e16141ae8353041e109c56a8b3113ae2f0c10e8ba693af0fdc0f088a9191922361ae83530066083c21d8c8d15c6223404e89f0930f07d40ba47cd87d222e43e649278c32132a45ed2cd117a30ac0f08ba0917b07740f38ba6904b163c2be822908b11f3667a83f1198d1dfe0a682fb00ee201a39dd26105f11c7e09e871d0ae9086e25684908067086c0198ce88e2b006c1b742a78df61be43bf40338f9a320c38f859f054e2cf4412859b0b6e00cc1ce8a75083a0fa438a858f043615f422c80b1085a08542c280610bde1f5c38981c505a6146439d489da49a17ba412c71f00660e743e68a75083a0fa41538b3d0b3e0e642568715085a085437f86fb06ba0d4c2cc85e103ae082452c81eb174e124c02d931918fd1f363e68b3c8e3f2cf438f87cd8b1e1c5410d857d08b2293c153477f8d421a8c27d82d3249d1d6e6418b8b182e018497e473ba59604a238fcb3d0e3e1c542168c8300c2227465f8b8b26aa305a38fcb3d054e00cc1ce87150b1e086c2be8459015e1c7a38ad33300651af60d2817486cf09ec0b2403386ce167c10d86fd0df633a439d8cf90066320c35e85990b6e18ec68a8d210926141c50887e5091d1af610d8ce90066320c03083670e7633e42cf82a7042a1bfc37d87150bbe1dbc0eb83e91a420704283925680670d9c39d8cf9043633a42cf8b3d0b761f3495e86bd0ede30f41f4841d03ae34845de875b0a0e016c00983b513ee0f545c5826b0f9e1f5c39487710e2201e4019815e8e77346459e821b19d20d9c2cf82a70dfe1bec39d85bb257a17841f4841d03ae2ef402d877f072e0ed45c58c0d149e2faa3bfc73b0f9a30f41b3859f257a10745de821b19d2016c37f86fb0b7617840eb83e9085a) (q (ReplayFast.packedGroup 6 0x8d45f5843b043a28d236dc28f19d202d4065875a8d6b12b42c58359022233a459e858f0afa0e4c22c88870eb519d66808caf1092318469646498b160d6408881370c0a25441468377111a018c4f186fb0afa0d2c265895f05522dac6598649063e0adc33a86d90d6a24d407389d08db3253407388c68d6b29b44f186ff0dde0bfc29782f90eb21d8494883410dba1b6c2ab8603139d19d618f855101ea03bc36e88e5117e214c17f852f0e751926146806312a2181409b89e30df6192426b85510d6a19d44da80e9123d1ad64a380e9118519d653689e30dfe1bbc17f852f05f21d6493092910ff21b7436c83250c0226ca324cacf12e2246463089f48c4318843248c948c430d2c1a9835906ba49e463f81210dfa1be430c89c30cca198c648828f095a31821bbc12106ee1884337c61924dd18861bb828d00c62544302813714da278c37f858b0b0a0d641a98b171a1a224c0948cb705a6212469a8287094a19bc24c82770d6e48ec35a82f9154626942a587590bd60c9494886de86ef0d641a582a9026e278c33a8b3d0afa162c265839b104a0a3409b81210df60d641a9926f0b7e0a6430b82eb050e074c0eb81f506ee192c56792d514fd0dde6598d33147a3122146c605167a33a409080330b1e162c2c2857d06b20d2c21383770c4249bc30b861909960aa41cd882505320444252837f051a24544d780e9156d209641281928c4300cc2c78585084e278c6748bcd00b6254458b860513c6224c0948d0d196e0b4c465879904ce09a49a28621051e34e45968d3486ef25443028377111b2c5c4ba812886ef0d741a98033041e25442c78585084e18144f1812106b2255c4468377117a185c4b5c28702f1255e019858f0b0a109c5368ce902420fdc1468bb9174e2eac1bf837b25da4aac4248bc886ef048459e89510066163c2c284270c0a0d741a9820f14da278c37f86fd0df6162c1ac888d117a05d40bc82870c76128c1bd88b914f606cc1bb80b3016a062c1c989570b922af44e080f51641255e4df8ab901ea2c7a446c58b06b2044437d85850afa0d4c4ab8a1f132223c415f84e501d2286426586470e2e187430f8621094a0a1c501437786ba0d4c019820f14da163c2be834b08b208d44468b9b17e60ddc0f08bd8911b00cc2c78585084e29b4674888d13ad257e6748a6d1a124bb463f495190ee1bec37c88f9823e047435248cb94da278c59e8ce902421f049418b97117220cc6634893826e278c37d858b0b0a0d641a98d0d196e224c4248d35050e129413b88b589322a92449cd0d0df6162c2be83590696132c69c82a9097a193456748878196013a43bc9e31a4121ae2df873985d6074a33ac6491a7119be2c58585094a34d430f862112d518164f18d210ba31bec37c812502461a921d7c5d1154504ee54a85c7154504de2be834b022a2a0c09b8147075e0bfc09d43af8066163c2c28a6d00fa109c048842106c6018c01d81150b92278c67486fb0df21bbc3028083119621dc0a784e5024a048c23983af0cea260c3528887033e343428085748c0b1be408b895e827700cc2c7858514da01f4213809100c6045401d89e3025614bc17c875f0ec21c6442686750d72187430f813b0102284a09dc6f90b16161425288b4826f00cc2c7858514da01f42138063007604542e489e30df21bbc449813b11ce232c47c814b05fe14bc17c80810ebe1d84930886b0e32213412584730cea1ae409b8139068219bc3fc413b912600cc2c7858514da01f42138063084200ec08a85c913c61be4377814f057e139409d8739026e04e44a8887705fe14bc17c876124c20d0430287f890ef257c040887692a304e40128ce900be13940a7858f0b0a00cc536807d08420d8c2138063153a045401d86f90dde092c23983af01360f4c3eb88870ffe1c6497780c8910f14bc293897706e225fa39cc36300c626544a8808105fe14bc44382f9075e1d844dd884d06e21ae430f89ca8277224c019858f0b0a29b403e842700c600ec08a85c90df204ec4ca895101020bfc2978887067b0be433a87190ebd04ee27282bf029e163c2c2803314da01f421380630076045437780e7067a284c0408a1b049611cc33a87390e324a4c33c86b70d6a1c0409d87fe9437139415f858f0b0a00cc536807d084e018c08a86f910ee0bfc29782f904fa1d7432392930ced284e2c78585006629b403e842700c600ec08a85c913c61be42c5895f05fe14bc17c8761109a1ae430e861f094a28a2449c58f0b0a00cc536807d08420d8c2138063007604542e48b3d02421bf437d86f9010601fc4ca88f91126039c07483af067a28ac50993c507260dc431d8a27016a28a404d861f17ed27d615f84e50e2d27a610a8b3e80fb2a7403e49e399d21a142c2857d0a3233e428392dd0066344437d835906a632a44248d19050e1abc13b8aac9093048437e86fb10912626005801f258524f60198cfc84370f5c216821b0735122e918848a91d70b6465448a99312278c07488ea913f0a5c13248358f820db23c2c5bf25cd1ace37e86f906b20d2c15286688d470b645a4469f89422ca22e8c5c914050a361ae835906a60d2c34f83f7175e0fc434f41218b1e162c14681210ba2169c1e281a527711a7e0198cc107e62efa311c6fd0df2162c2be83590696132c15286648ba304841ac828d06ba) (ReplayFast.packedGroup 6 0x161430f84a515dd09c6690803302421bfc37d835306960bb468a8271190e32ac16c8377024200cc1388c871a4200ec96e8cab05b233e430a8d271a2a0d4c1a582ed0dfe1bf4343923b0bd62be2138c12100764b7468a835306960bb430a8d2102120d7453582710d5e16b429585f719b60ce45238ae884e309c409092d884e334541a9834b024200ec96e82ed02121bfc37d835d15f617cc2f88a4d15d608d422682710cbe20c457942718dfa1be42c5857d099219a2090d3b902122cf401d85991a4200cc37d858b0b0a0d741ac8353024207440ea819303ae0474091812704fa26141f28615050e129408883e904e2084c9d8827906be329468286af04ee17221afc1090076166409081d103ae075459e819306a6048c4c2812707ca0fa4138803306ba084c9d8827904fa0d6430a82870ba20d7c2c7427980662fbc5df93b7171909c659e8121032600ec0c781090b32075413e865f07320e741a9812707ca0fa42c583590222161430a84a5050e191c0ca828f05a607440eb803303ea10345a38a6304e224f466093c11a4d09c61ac8353050e348462286ff0dfa1bec37786af022a2a945a08b45125e1b5c30182b9029e139433b8839169609e41388c2c89430ff44114121a5ba048401d86150942174659b8d20894312842c745c9954a244406c896e8b1f00ec30a8d18894300ec30a8cf906b20d4c143835f995209dc2c58585094a1bec45a4121845200cc1af8cfd0066349401d8d210df61be42c5858506b20d4c655858f038e174409084a10b5634ac30a8287094a2a943438aa682430484019826b04e605e461f458f806632ac692803b0b3234840e9858f0ba2128413b85c88ba300ec6908033093217262e48d26894300cc655803b1a4248e425085c98c2a34ac36a88ae8b1f00ec2cc810909f60f949728128894300cc6558d210b1616141ac83531602123c3f5879b1832044414384a504ca24241fac0e7134900ee084812124da00ec2508033195630644578cfd135a212453483f4894300cc01d8d211a4a32ac37e86f90daa34ac3318665095a0a3c67e884907eb318469343ed8f82209a1edc13f0e3a1f7a191c16700fb333c247403b9a2a04842cd8d21064613ec084835306960fb4343803b00fa0f6c17685ed15cd0fb6690832316021bfc37d835306960fb41768afa87db17ac08a432399063484191835306960bb447586af022a1bfc37d83778bd62bea191c6fd0df220ac96e84ad1a421bf437c8665051e0c8c6488cb1258e341219cc9e700750c8e37e81210df2199414784ad1a42270c4758a44855b06940c84285832a05da084c10910ed04de0f093aa821304dc0848c07181204246748a6d0dfa1be460992ed1846186433282ad10920a3c2568c61183904de0848b3d02420d641a5926f0c32172461182a9073620942d98c02821329b44f18ce90dfa1bec377858b0afa0d6409b8285153a0fb41fa832302122d442c789d90296132c08886470672041c250410999d229b414283f107d22cf40908109117232fa084cb3d06ee1bf409b83230dfe0a1453685c7169a17241ae835300661734516820f024233a41f883e90b160d64939833902122e045c8837b0ba218141c989d501ce1b6c5694109829e1bf409b86ff050a29b42e38ce907ea0fb454e89e30dde04242c789d501ce1284569864704f9163e2e883768943155c19292b486ef0a1409b8a6d13c62cf4090858b06b21f349398b9702060ce637f86fd0df624ec2e3893e86470c8c25e8cf8864712b44f18323096634341568d088647278c2568377167a0e6c5368285153a154467483f507ee0fb409b86fd0df61bbc2c7857d0e361ffc42a87190dba0ce4192832308b2024406284a10b8e29dc05788ba89431bfc37e89d5015a22da1bbcb6d16d60ab637e86f925350a1668a8b3d0b1e16140198377084212841428877055a0e641da8b8b0b160d6493981370dfa1be408185eb12810ab659e858f0b0a00cc210842719d2048437e86f90b1615f425685c90c42188c97c82ad099518862c5857d124d1726090858b0afa1722302c137167a04842c7858b0afa0d741a5845907361ebc11a85c9924e49ba250c03b0dfa21dc1bb85d10dfe04dc4ea83250aae29b44f18ce90242162c2be8359022224ec07480e7169a2b4c26593c50c8e49bc36e88550eda04fc048843b13ed0dde53681370dfe1bf45948a6b00f90a66996874f01f10a164f18d210b1e161401984a108422cf409086fd0df6162c2be828507320df42658619156a1e2a142c359167a163c2c28033094210841ae83b5036a0d4c09b8377050a082c67486fd0df2162c2be8299095a132c30c82ad8cca0a3c3ad4299967a0e6c37d86f90532063c58e88f901090a6609b8a6d06b20d2c35982ad05321bfc37e86fb15a62b5c2e48a0e850b163c2c28033084204dc59e81210dfa1bec2c5857d06b20d4c1a5887724de186430b82a909960a141cd8399104a0dc414c8ac915ae2a0431292d28943278c1a9835d006629b409b86ff0dfa2ca4250820b1a4204dc59e81210dfa162c2be8359069649bc30c82a909962aec1cd882505310dde53680330dfe1bf42c7858506ba0d4c21382130d3d0a3624a881e826f04dc3028951051a0ddc4468ce914da1bfc37e86f906ba0d2c31092ed0c9218643328663051e12b433a86b50db6))))) (q (q (q (ReplayFast.packedGroup 6 0x1a1c0fb892d00ae2f7c5b88bcf17da040c1fe8924925b16441ad86130afe0d24375815717822e745b78103126217ac496497194c22ae455d8cf715060f7c2c68587094a128c2d1859b0c2a25c45e385ab178128a60da819082bf2ae45308abb157a33dc4e98a8115060f6427d827302be124c513835106b627ac09382130d0d289e5148057144d057e001848f24721f843f582d30ee21e6c343826503ae0a3c981815e957b0d5c1a8835b06922e7c02b8bd0957705640a98a730c422ada191c00306452ae654183d914710c8e139832294c32a0c1ec83df02b2055453089d915722f4c02b808717452ae654183d907be27640ac81550b5e2fc402b808717812a0e0ac8153016a2a0a55bcc7700b22ec2541ca8307c60fa467b815902aa2fa402b8bbb0e7e32f468985ad19a20e6c2568822956b0b4c1334a8382b205542e083dd14f2021c4e9ca83174a01745cc497180ae25c249bc15302ae2b444e980e7126d2a9e25e8822954312f491648db82a6055c46d80ef138925c65ed8bf90b1a15fc1ab815902aa0d242658bcf055212f414d897092df000c4b74a9d8d5e1c3a541c05900ae2f5a53dc15902a605540ab8a7a91032ec402b8be2814712ec14b8c60813f05640a9809f014602544404a819752015c5ed4a7b8db201941084a7982b2054c05a4a7782b2055c0264a7382b2054c538c44d016925c6451806512e129b61398a4694d71abc24d827b0c5129a65308a638b6a16b462f4a6199ae16bc6284a1d943a2dd2529c15902a605545294a5d86ae0d441ad834926f1294e04383d901692936526806100be2f5a526cc7900ba2f92523c00317ba099a522c5ad17c528e60ac8155010d28d651c8a34947f09cc1334a3d98a616bc6754a3980c201645da4a35974a016c63c4a3398ee0e845bc4a2f999a28b62d68cfe945728843ac4a298b1a15fc2c8858717be125c5f34a2786ae0d441ad834926f2125c5d64a1f8aae0c9409f4a1d8b5e2e3a50dcba30b5e2f0250cc0d9091925d623d897485830b2416081909427165c2cc8309061a179a441c20702f1084644180e710cd0836106834f04211b6e01484370db61c1a0b8c355069a0b040bb81710b42083a507c053009a13a424281f0899f092c2398608899b133c2bc84cc87d70fac1f787fa93ef15b40a349f589de139c1cc49e78cd619942618682840715dc2c1845884030814100812083ff07fc101812093cb123491e836c8cc30cc42b286610dd918e6186863893c708b4059832f0325276622683e293af0e4c494837b0a6e07aa4eac88d26de18424e7c397073613a41e2425384a6163c4468396939716f494249c3897612324e0c7490f8526fe24280d288f311e430649bb8b4e05da4dcc2c5032126ce0fa81d2935f0f141cc49ad8a6a1b424d2c47d251610aa4cad30105820ab24c2c1d303aa07cc0f68983844e04824bbc1f512ed25fe2d2882e92ef07440e98339117524fe29e893e92eb094405780d092df1254311495f83ea07dc21549578b820cd419581d492a313d427881ea929b0cd43e649418d4a1aac30b86d2918f169c2e088af02f205d40e98301118d24fe1ae86d1127b0c1c0e9493b8b82249e49383e2925f156c0f884e909ce07aa494c2790ac607ac27381f0924f169c12283e506f613bc2ae853108ee07c248ac5c107c649ac484c39707361bfe2ad86fe91f3120406a48bb83ea261c44988bb02f123ae357862891bf141c99348cb842a074245ec1d303a205d40bc88af060222f245dc3011175231e2e0868703a222f619488bb849e048245bc53f026522d629d8132915f05e41648174912707d44c382c902f12236241861090ef06942c548498a6e07c22c5c175061205da214c5a10b7607cc1a78179061a162a212c4290b061092423c1f3102e0c2c0bc4839902e02340b88481034a034a418c6650cd613ac341482b8ad21baa412c40b16851f7e1d0836a8f9b15a437647af8206010a3aac5070df519d633a87548f170c44090475b84421cee12e818e84731a1c11c46f98df2150409446ff89d209f237ec43b07ad1bee1eb927109211be62df82eb0d4a1aac0e981290c2e0c443698ae502651bbe17081d28db71f44964408b83fa022c57246d788120ecc0f846d58b821ad60ea8675831e074419382c30ce91ace197869f8ace051a343c5c103a519d612a83030241197e17281208c9305640ab81a5009918960ac81530c41188e301836e8c4308a4059460580ba1c42301d23d091d17de1ab815902aa0d441ad8349041249e41058061193e104c04345d182b2054c0ab892910ce026c46f45938bc2178c186853d0d9d163e23c82530c21162e2f385e10b0b11fc308457d89061832299c3f10bdd14ae2de83e4858f0b1c3414377859e1a0a1b0c52f00ee173417c88470d750d7e20593a086bb0c442ee86d086b313e4088435389f21a0a1a5c41d06f50ce60e8832903a50b8e046808704ae034a145c2a1032100ce019937a851300cc171427d806614ca13cc03313c909c601989b883e300cc2c9412180660d8208ac28b069a0a22084c30b050d00ee308860d04a607c40e84033821200cc52e92dc806700ec019861525b900ce090835306960bb4090827925ae3484138811504f200cc09086af190e0b64655427984e23484019827914e2349a13cc6fd0df209c457f81150b16) (ReplayFast.packedGroup 6 0x31be0aa8159010905b60ca816c98cf07746124b5d86160c245ae834f06160c24069808498c700b43864c45988a059a62dc74101c52a762838a9c98af0c2418086869893059c2eb88030ee531160eb8686987f48ac2464c3d823e023239bcb590e6d30d69a68266985b0e849984c2b8fae0e141e94c23866a19925aec08d09020212203c40716b90ba60c982e9031d3076333866305461baa5acc49716b1304e1938c1294530d0c1a7834d055228a260cc3b90731305e22c89ce8d371a6c18386ce98270ca40c94c0d84ca03bc0714a7f94fe0482255c5770af212aa544c5830b1212aa53fc2a1035306a40c849a78f860db24d0ca7f133e03a448049039512268407489029217234c4d380e71215234e07a80ef11a50c3e043830f011130261998146980f3c642d58f14980709440694bf984f609cc7764bf79d7a16ac75d4bf5851e06325f9c16517df29bc3ba4a45948a2fc25f5c3350dd52f7e29a86ca8e6f2e445e287371e0d2f660eb82d30d0d2eb63bc879b17591cde78b83630b523adc00d827b17b21f0c3bc879b02ca06540c887371dcd2f6613d801b0e2a0db41f4839d07320e5c2568bd50fc212325eac771100205940b38629032a075c356818f0b1f163c2f24bcd84ea2eb25e4c5ad1e152f1e94a8628978b2ebc77f4bc38eee2efe3cc8bad975a05925dec71517731efc91989c2975f16b478a43878f8248d41c34bad832a4e141324b4b84f62d2a5d5c12b01192ea62d68f20974f16543f087eb0ee22e863cd8ace973f0fc4985838f10452e7600c8b9b8fd61f0c1c3c48d070e0db25cbc56908b52e465c88ec6972716bc7854b918b5e3c521d7c1d7075d2e36298853707c92e2e327862697031dc43c8922496db4cf40c281c0957f075c55f826296d705fc13244a984ea227a0b6c16d0f21129e2548581094d2bb617586aa95d30b640ee8ae915d92da655a81d28ddf07e43774b6388262b940fe8ad696bb10440f84b5989363c325a6c4fb16992d561f18b5192120f9a5a6c3e907c92d2e072920d0256075c0464b478fce123a41cc1f51071202e37b880a9033053c40c4b19829e2c625a2c32705511b6e02f86da8eff14b43bf4b11829e2c422a7c4630a9d275e2d389d691770ca445d46d787621b5a35ac6b503252d0e02c935e966b11d459a460984821822590c31d16412c060098b0095f300b457c4171858605c24b8c40b12e12d06004927686c30bf41b046d58daa064a593c22125492bbe2728b26836316e457741af83620d540d742c5858a04423dbc32d0f6d2cae2e083e493ef16845954083861e020a441c5a111050cde19b89f686ef13d41bb435385a20d4a1a5c59f06950d66168835886bb14f41ae404b89ee012a59fc5a706f5260e0c88193034606844c14b3d809e2cee1668110966f0c4429c86d08ddf16fc3774b358b06162423b837b06f2168c2524b33881a1cfc08f83e49663138433b4b2f8a6a1b3a596c24d045d2cae10381748c1317d43044b29849e0cb40c5822e964f0afc33b4a578122116a4e3c015267d206627282bf164d202e239880b10311f3635486a50c321f32459c15902a6271c459809914ad2c8e01292509643039c15a829e963f16e420983e4914703a407388a2963b49249d549d183ae074a4dac43b043a2962472c15302ae23944da80ef13a12c6615f84e525652c5e0a9815502512c5641b8678962716fc3544b118dea0afc27292b0961f103452783e513b209c41bd4b0d89724c92585c9f503e128461ad835102aa05645084b098b5a40a2583c24d04252c161cb839b073a12b44f24b038932125c7fd4b0183b6058a57fc5af0b6a467a4d7caeb135d2bee02e930695f3053c0a584bb01f5153e26a854f0ae92bde02980d295eb17041f14083810622da579c25701a92bc624e849f03e12bbe20583e495db077452381c295d70e6423b839a95d348fc0b34ae786120a0a571c61514852b861f2847507cd2b7e030937295bb16dc30b86bf0d512b6e55984ed068a04423efc00f0fbd2b6600e843b24a108ae24b836d0f7e48cc53042238456088c0904ad7823a023256ac40d07c12b4e3e187eb0006125c568ca61079a0dba567c2731593059c13381d7157f0b4c0e94ab98b7a4d22530c497091d28f63a28774944f141c247925b0d2125c61af855d07c925062e0834305ce255c4a0432386320b74989813e82bf13ec2c3815302b215fc67b815f0a32289c1918a350c42286c02d8a3c864705540a9857f02b216441918087010a0fa40eb85f7194e16fc40b80b512e210b422983cf0fa648cc24884ad07320dcc3378d1b0b564baa2fbcce700c23202191c15902aa02142c3859102aa05645308a8303ae081c2fb8ab918660c8c65c4ab980c231c46148323892e0c8a541c5910b0e108451c4a6190d607f42108086944f161c2bf815f0a3205640aa8591149a21ac498808703fa10840af8a4d0b0e15fc67b851910d624c40ac8155102e329c0eb85bf09f625c402f8bd1064612643b78bf492e330cc19184990ede33b2498c93100ae017c5da493197ca016c5cc492d846202ca0afc92d15060f640af893102b2055404385ad178124c60af805902b2054c2da85ad18be1884645492d8b2215fc541815f0702116a0afca6115722aec4e9815f15060f644b88245144e192428b858d0afe16442c38157024e)) (q (ReplayFast.packedGroup 6 0x7d456b89b2a6bf01a42ca881f06de12ec3e18f530f362ad44d95331805e169403491c319ca4c061f8930098574cc43888c2a805f17141b1935f005d33d665d82f8805f00bc034933520220fc467a8822957f16543bb8799157e059a017d36f005d269e00d849724f2269a9b7c06926de435c02f83f10b6a2f149d490dca6df01a49b7801b17422b4c672536f80363e1c8db8ba7092e270a9b2c5c506c64d7e30e85a89a5712541c5402f80d200bc695935f21ad00be014802f005a2f12695c01b0e1a09cc695535f80361c443e187d707e20f4c1c28acaa683004470d533d83c2070a69cc02d1a723d528b4cfd51f8248ac75a501fa03e408c2d091dea03f16942ce901e9feb3fd481185a722d13fd62d285a31fe94cd68eb85a52039496e00b925aa66744c42ce91349d47004c02c81db241d34e60148ea3245634e2784d08324563c22997c1e7241d01a60348ce4a63b099498ac297208901b600d827b09360394036836ea6133c34843922b21c501a603492e38b5a44ca89ec27b2279489e1c58b9d8e222e7282ed0af1dda48ac82e4bc5a5c63d5a1c3d0a9070e3b9a1c7c1e724190e1e915905680d30e1c5e28069244e016400a8497071d4be63a08790870f0e1c584438f90e60e2e1c7838b13c908ae02e887280d30e1c11585ad1d1601a400a931480d30e1c98e80691a6b34d42d085a722d501a61c3931d00d20d92439c595267e1c441f487eb26ca0f921b2cf9f0b423cc2034c22b070e4be41b184a70b5a3a2c2ca84bb005a4c241f483e507c613ec093811f085a124496287e300da01a43e2839106ca21cc4ba81d521d14c7611593138b5a4c4c74553199d6e169c77a5313a5f24c4c98ad0070b4e2c2292ed25d18c1490e921902aa6270ff4984c5b5260212541b7881f0f8612ec7ab92e3071e4c1e02b8710a6034ea47d152f98b4a2c22977c5a51c454bae2d68e66870f0e1c0099227845616b47454bbda44e099a1c3c5b5177a08ac9738bbd045648d41c392e900b21c34631838f264a3e8a974ce8d1c26128624c89c2870f168c2ce838700b21c34631838f1f3e12847b943879cc6125c1c352e7a5ce1e243bb92e903b64eac5808167042a065413a818f21214ba69388e36a5cf1ddc2ce92e703b609cc0b352e7a4ae3a22972c27517854b8e7a1922b1d490e261c4848c977b2ef42da85ad25ba168c7d089c3093247ca41ac83525a94b7e24b859524f22e9c3e1920994c22d3438a4bbd8b2a2ef41f284fb0b6a482496ed235174e49c4823520994c2124425d8f72977b0fa45de90b927523d5a5dec5b5045649e492a8bbd175e482496cc49717392ef6014870d00ae384c7318497177935ce011802d1ae54b5e13b889e932b145c3544839902e09440fa823718fe20e44ca8c57050d4b5613a8d2aa5a70fa45a552cf8b5a44a2966c51707cd4b2e3d48836a58f005c13981649a7300bc69c52c38b2e19ec33152c18b6a4af62d6908e845708ac67252b1a1ba449495891d2a57309cc90752b58f121e644f481c4a56707743bb878916c32d8490d52b1802e4a9e139805d252b0774907528b832a4e32695c7770f3234aa940c78915f52d4e27d8b530c5149e600b8ba18b2a1de45d05209997a48248324cbf882632fa5e2c5a7200d295e8b7859d22d508ae2ca822b0b4e103452783e50aba2cd41c08a57178949de00b827315d149c600b82731785496e13d920ea4af005c1399308a4ab1e643bb859524a7005c567524d83260b0c0c7422b8456401a921c5a722dd48f62d19006845708ac91d4d158b5a47ca115c0191966125c1c085950976207c1f483e51a2a157423d845b0b2a006424b84bb103e0fa468a80cb045548ee2d68fa0a46f06449c0818e81ff1cc494780a9272603fa465c8cb014d48c608080e2a457189490452159a1e4234904c5950ceb08a433a8b38a2cf1de43cd8d2aa0cf063c0c982c3036934e60168f40978b34e42d18bc5200f16b48b64ffb8b6a16b48334bc5978a3fec584801b045716541f284fb0b5a37741d0822a9ff716540658d149df716c42da90929a732c242d68595197e47ca69acff70b3e409a699c3630b8a16a2698c04f009a0e740ca8a669a5b0f941f18d1508f6047c1714d2b8b2a2b22660c595178a032c6608d149a4f401c692c5af1f7934862d691e0947b005c13d84991479347613b80e29a330f6409280b49a2b0f9408f80869a231cdc7794d0d8b623bea422c79b108934266678366998f0fa46634a3d81c628f41b34d05892e0db25dcc3a1092a2ee2680c3a1092e2ee65dc836c9677032c59d4cfd8936477a59dc8871676014267cc0cb2682117267ac5ad09763cd24e0c01704f6126c07189c10e292b1656287bc99df16b48b34ce98b564762672c5ad23a9337e2d691e499b700ac10c9376998f075c662c0bd0111330620684130b5132fe24c801707ca13ec24787e10e821dc45a54cbba5a22bba65bc5ad22f932ce24b862299632c2480146238b2a0f9c1f184fb07d2188a3f3c02d0fce270a657c10d022213dc0284cab89ce128a654c1ef03a5329609092a70b1a132220fc41f03e132863c882649937059c3bb8c438f821f546218aca992f1f0491a8c95a6ba0db2648c2350325323620381f1088a0f8a643c3f126a1320e225840698ff021495c808c98f701849854b9397263b12165c2cb0d05) (q (ReplayFast.packedGroup 6 0x9cc13b88032466298427d850725ea4f142d2802f23424f0487553c7a6c201847ed53c5805e400c9e1d3c11fad4bd61f88b13205e16948fd4b138b2e0bac4358b1303ae4bd29e0c06126c14efe0248396a6fb03d413449a78b5e40a235bc05f26f906a601781a9092a269c13b8c0d07d20ff41fd84fb0b2a0f9413b802f0b2e461c73e8c9726de1e6441390d704ce4dd416c82d30d5a1aa48e343fb892a09dc60683f907f60ff400c8a610e1e1f8435b87410f720394071836d05f2040c083875d277b1f241d64c0d8032208c1b787c30e921e6c60653b3a0ee4e162d791c099070f9c64183e4a6cb43a42d790469967007c6b049b38b5e3a2a41cc1f513660ce441c81d08fbb1f741b74b9f805e41b24d3d365035126962ca8b4d178506a64d28b9f0b4a006465989a7089a06a487593851e2d06a64d385a527660064659844d0b4a16540d48d171d1a1b540fa89b3067220e608e8838a77700bc8d053b3a76647ca9dcc5af2095276653989d8a76b11345398914a76716bc84852e78b0e16440aa8159102e10aa4d3c02f0b4a46824d2c9a5134e4b9a9d7c605192b1fac3e18c94934f269424b8019134e4ebc86b4c97892e006464b53af84e6077492b8c6b0eee1d1c91a8ba781c603bc24649a784e6125c00c802f24aa269c5d387470f820e7424680e501c61c5425684b3096e03bc1fc8399274331ac665cccb0efd269600c8cb3274226949d7844d1fae4e1475b53afa7424e929c2c497003208aa4d2d3a1134a4bbe9c29028934b4e849d285c506c616a40d4801925de32ca0d4c0191966112c222922b092e17141b1859500c60ff4411836f095a1f0c3df83990f3648cc53084fb07ca269421585870a7e1b541138221028e04a416982df04d2048414781a8a5df48ac814844b0b5630ec977902d0daa4ea611390d9828e112c22290d8a74b00bc80153a1892e00642ca827325be2d343bb879924e2495c1328297208d4e362d5900a845700941154b4d8f8248d490447dd969a123a21fc7dd087d4e162d78fc2a66332044ec8ed6a5bb316496e8b90a587077496152dd889a2452961c01b004a017400387070ee2482c5b04c198b2a306291ec0250c090cc6198882a92130f6448451cb89860e6286dc1e7276d30665c68b0a96a3130c60c49d993b211345a850d9a1b2145c28786eb03e2130c96150d9889616541f2840709864b0c415886b05d6020c0944ef38932123a67ac01909364cfa017c02f25c50a3625d828c974309dc61a406987d21172017c02f0b4e01a4584402f805e401a55fc70d25a901a6034923a8eb7313c63540698eb62afc2cf80690b6a4232034cabf0b3e005c5d080690eb605ec9388c6300c2017c78490de957f00bc7fd8017174201a40178abf24e2318c03090b6957f005c5d08069005e2afc9158c6300be3bca5d0c01704e61d6c0178a5709322e848e54a5794ae028e2d1859f23d901a603491b70eb600bc0348cf50146128486c923524e1436683c859f20c133d6034875b1a712da686d90d88eb733d4016827516d2005c3ad8ce52397005c24c92dca02f04d407d475b83ba0184907460f8eb6183a67ac02f0b5a48f48f94b0d961a16842d291ca961b404c2ce9016805f33d4586836519ea2c340178069262601840168019266216b48e985a1205132ee65d85a10b3a40aa9c0cf310b4a3e8a67ad23b003233d4016802f161a01a499a849b15be46da9bdc2d9038933d6016802f161a01a425d8019092e208c4e18adf07fa0fec3f092e70b621d04400827701ca038c9ba86270d6e33d2968d2d105f14b9e5cf9010a44f3e7c2ce8fa2961b489c5868f9281bf05340a780de985742342ce9090961b00bc016801b04e62c34030920f03ba001c3a08c630f321ddc9139301093612a461592d325cd2c365869227805e006c24b922726f52a7e5ea8a9ea6f700bc00d8273092e2e840348f86a44f01849135331892e2e725d0c7e713861f843f587710f36059c1c4c1b904cd00be017838900361684584402f805e16b48f5438987124dec2d0901d26620e240179301174243729bdc389005e474a65dd373204d2e8624d827325aa2e843a387c110520394071836f0c52189c29782ff07e60be42d88cbaa08749c48214835893620d2998c389161b01a48db4389a662125c9bd85a107122c347eb8f5725bb028c96e89c2961b16845868f31161a168424b80a30fce3f0c02f922b1d6d0e269bd859d0b424cc424b902b071243aa9bdd331005e4dec87384971f3e028c3f3921500be3c4a9bdd331092e00bc9b9902721ce0e269af8ba70712269a9b9c5a523d94d7e5d0925515a61c32998c02f00d234e486b8b0d262746fc2d09010961b09dc24b8ba1174e269c92a87c310522c34530848d073e1d1c1b786270a8e147c58880e2a603474c2ce91d6a1b7167486d4d39a37e16748e14bc58936438a5cfc5a523852afe1398777157e4c149634b6980d205be2d691c0805f00bc5cf816f07e22da45e28d390032126c99f805b1cfd2f160178b9f02b600649894b6982de16940ad9301266905be1b180690b4a129c8e191b706c617140348425092a09dc0b783fd1cf905be00c80690b2a2a54411836f02de12ec3e18f530f362da25cfc02f26624d7c67283f1104616d45cf84bb00be2f129afcce500d2165424a801904ee4d7c1f490d726df) (ReplayFast.packedGroup 6 0x6c0178e5910e642a457281fd14762c1408e80af01092da600d905725aa411a59ecb4b1c6d2ad659e802b15692cf60d4849500360e1c017870d1f7e1e644394ab58352125400d8387005e415c8368275192a2cf47df41a987ea167411581a9156a018424b8ad1266649548754ab5892e2ad259ec7490f36227a55ac01b070e0fd42ce81a9005e4684615802b1f7d270600c8ab5092a2704115805f004a0e1c1fa85a1160700bc7df8d26956b28644e0c22b00be00941c3802f00361c4438687991382125464a887390e644424e0c0250456017c00d84970e220fd42ce802f192a46821c3c3f50b3a168411589c100c2017c1c38eb724563f5a1c3c17b00c2017c24b800500062ad456887770f322f341c34ad180061f0491a8ad0956b05ec82e8a9f005e2ad486749c180320fd42d089c1167a2da47f483f50b3a16841b18b03192a1c443cd8749197d328609781f096d30fd42d089c127492cf64e08a19835232ea4e0c49707ea16741158b3d13823254582874916d232841f4827b01c603945ea80ed0fc22862650d36104552da689a8a9f992e49c24e0c22b07ea125c59e859d06c6129c0178b69138244441f4827b178648d4247848d079203dc54f8ca09383207c07689c096d300bc88b827324e21d1c91a870d01c603b42464b3d8e221c340038b69267d014659e805096d30fa43f583630b3a129c0178c95091e0f2454f9271222d2a7e2d0859d022a09ec54f4ab5805e4d7c88b43f58032417c55a81a9045632541fa937316d21e6c3a490e700c21c448988cbf84ee227a5b4c1a9197e2da46e3c5af23d52da690a8f12956b2da41facab5045606a424b8c950e921de43cd83f500c24d8438883e907e6371c7f58e5b16964cca6e3c89f04e609dc65d489f81c603ac13243f5956a125c64a8cbf0352325c1fa8ee9215648ac89d85af20b10fd63cd83f51fb249c4139889f20910fd693c8eb924560fd48184ab5835200bc8029113005e06a424b8cbf1e0208ac1398c0d07d20fcc7398ab50056007c8378dc71786032c3a380870256039255ac02f035208ac55a935f0e1a01848654fbf8e22325265fccbf0456389e02f80251c3f1c44660c497192932fe11581a9005e32fc2d291a9092a017c01291130e221c3438582770fd61e643a28ba704c932fe0d4802f0456017c01290050e1a2ad63cc81a9005e444c139927120a20992115c22b02b606a49898019156a4f3c2d081a91e262ad465f8c95004a4ebc38880570b4206a466090e69a73145c1f24cc1a79e16942d0859510723a2265fc5a116d306a424a9372956b00bc2d081a9233908ae00c822a94ff088453f43f58b5e3f12115c22b03520fd455a931304560fd455a8497192a1de43cd8b69223e09d4254816504ca4c1483b4b69835234e2586c27522cd2ad655a859d279e1cda55ac1a9134b4f3c78943f5845606a401283f5134a2ad45868fd3162712549d74ab5892e00940d493af192a42945b4879b0952325c82149a587ea08ac4d28025092e4ebc7eb49a587ea08ac24b8025275e32543a4871100ae06a42ca8b4d156a16742ca8b4d1626269465f8e40934b16545a687990eee09cc25489a51c5a104c5a54b13a1ee42bc93893b8956b43c485592710c4716bc82443f587ea06a43118b0d092a08ac64a879b202600947f2871100ae387c57282771569188e24b83f50456325493c911e87eb08ac5898cc116c6167424b80250122188c64a844508961d243cd871100ae2af47138e251c3230642d781151c2e09dc36a822704ca038c0a383f4998306a48134aed929a2bb2589c0250456125c5898b63192a4b7c38880571cb12bb628b8aec962706a496f9130845706a4017822b1626006c00a800f1ffe401470e8d810b3a3302589cb13005e461a589c02f22223efc0d48e5f0b3a4eec0179003005e16545a682750f322694439c4a920d908ae00c8b13005e461c7df90530b3a0094017859510e608ac02b8fd1219e32fc7225053835200bc11590caa0a30a5c8374b13835200bc8298b13230e00bc828802f25be400a82fc1a91cbd3efe24a81a9005e3efc72fc02f23392c4e0d49053005e461c01281a9005e2c4c5b18e5f2221414e017801b002a3ffc8028b631c393efe2ce91a09cbf125c01792df10e6015c70e4b13a00a4b7c88941a9892e06a45898e5f215201841f8802f26c244425b0c1dd16c13b8e80a85af1f7d397e0d48e5f223d122e24583ce96274ea472f81a91dc60fc441987bd0f7e200c9198a6109f6141c5898eef2456417c2d791429dc7414c7714a7f844e29fa9d4c0251cbe06a488f930b80be4c2a72fc1a9279a4f3c7738e5f279a06a4012849700324ebc85452818e1a4a0272fd3cd0032397c24b861d03524ea49e7859510723b9c01293d51cb1397e9e6849703524ea49e780190b4a165441c8eed1cbe00949ea53a9a79a4f3c0d48ee70b8a0d8c9d485a8a7ab0ff402b933ea75300940d493cd092e00645828c950e22015c9d493d1a7a244ca9d4d3cf089616548998ca71cb216ac35a93a9226d4f4e2d78e74958b2b141b753d18b5e415a9e7c59513b14f360d493cb805e44429e4c1dd27814f160658086a78300949bbc21d26ed0cde19b81289f7316bc7dc5053a456414c2d79122a5eb16bc88a50519dc248ac88a85af20a106a60d483f1092e20cc60687bd0f7e)))) (q (q (ReplayFast.packedGroup 6 0x83c1968a8303fd0e1e82290750a660fc41c346258c4a19d2662c43b2591330e0128ec499833cbc0158fc099433cbc0128eb4992f1ab41358642990f0f841cb89cf023e12140434c2b9f9a19bc7e54bd5804e4f52075c277201100d601a80eb005e3dfa59ec5af1f0500d601a80eb1ecd2c861f8849726c126562d58db28f971f2c89b4819a27616ac89f4365804e4a0201ac36504e62c841fa879b04ce099418a8779258e00640b38243092e1d2407180e505e6325c413927901d63d5c92b81b9244e3efc31380350dea2062328c3e916550d96075836516420fd43cd8b3d25c209dc1338315192e209c9ba849700321d24072852f05ea2c1421686af0ca20fc4282936105ba016c3d2876105f1194659e8b2104ee325c41393750d5e0fd43cd92e104ce0c5416984970c4e00643a480e3057e1ab407585970b2a265432885af0f462bba4cacf8b132a3ed25c9c33510552cf60759380964303ac7c94b0380322b940fe82d304ce1e643a387c101ca2c0c1b74b0da492492a50cc5af1f41221e169826890e71bac335484d9f4a16ac7d048398f36061c97043f58032330217fc29716bd03fe180828681d703ac50c80fe83530a5c9a740eb87ea213407585a10352474a075c01905fe00ac07581a9107221cc14b817b161a1c3402e8887236d2c363cc92e1266921ce17f802b003220e40d4887300ba44749e78ee490e703ac0d4933505fe00ac00c87070e661c343c487110f8620e40d4849b06de0db41f483fd073a0e5c2168873042e2bec05381d7198a395a439c39d072e06a4783844d236d20e60308c86906b0e641bb86668f9716ac899441f80ba009413b849b00324cfc385871107f21d1491188050f86038c132862706da04140838103053619dc3e583ac85ff0fd407f82ff035221342d091d3083e01840d480190936321c9a987c30e921e6c65f9124870f10b46614361a4b2174a17fc0ff07ea06a417f91b700ba2afa17fc1a9236e06a455f841f05fe16840d491250352474c0d4802523aa006424d8277247a4f0499f88290b9a18a217fc41f01d606a47f39021043a009400c849b04ee48f4386870b27824cfc41487890e8a18a40e280e505b20d8207fc1a901fe0bfc02f8387161a437217fc0ff07ea03ac0d4859505fe3f0483a90450b4a4f3c7628057107238d217fc0ff01d606a486e922b266a3c1c02b82ff0c3a165491591b7107239fa17fc0570c3a0d8c17f40ff870e03fc0d490dc81ff48ac41a83f503523c1c00c80ff109b03ac0d4901c906b21341fa80eb035220d40d480eb203e1ade1f880190d6d213600c884c85ff3f5480782ff1c4121360d49081083e0fd40d48595109a21cc586d22b1e0d21360d48b0d21ba03fe2d08025000e1ee43a0870d0f321c140d4859509364cfc1b683e9073a4dbc1cc8397095a10b407f8b21109a449a590d3d51cfd2c3601280070e821c1c399870d0f3203ac0d485951fce30dc7ea900f122a1ad421682150152126c426c27704ca039c0714835a2d21694984441f835203ac99a4417882e107a35dcc2b256515660ee81c08a0b14cc90b935285ff2d8c2d440eb835203ac892422b81962cec04383b7194103ae115883507ea187400d815b03520d8c075802b09521e6438682ff1a224f3c1ffd1b700c2437217fc05d052b16bc87040eb845620d41fa861d02b606a41b180eb052a0bfc6889045279e018483a42ff803608ac586882904ea2f0c3e08747035234cc41a83f501d60a5430e815b06c634449e78b3d0936037c03680e501c61c541b686290a5a138c1f4839d08d21bcc17f8399072e0be4256842d17aa1d643af876124c21e443cf87d9109a1fe4133826526422c841ff86bb0a0a1a242ac4b3da372018486f429580ba4372075c1a9210208ac14a8d3307ea09d400d81a917861d1c3e0849b01ca038c38a836d113e03ac1f4839d0f222ffc1cb877100ee2cf45a58e80961b1de43cd8bcc852b09d400d870d000e483c3bb8799104e1d040b2826704ca4c8412182f1052a126c07186290c4e1bcc58c4abfa79e3c1a41ac1a9138220d2443d3cf172520d61158d331cb60fd400d822b25aa1d1c58687c31a6609d430e815b03520d8c784883509360e740718715072e04040818b3d157e01b4688922b1b26221c71a4b3d87d2006c13a849b01c6039444f80eb0f222ffc3b88bd500ee2cf272dc01b004a2afc02f8057161a1f0c0d48e5b237239ec24d8ae503fa1c541f48ad69cb7006c0128abf00ae06a41b1861d02b616a45b18e7e9a6708ac30e815b1a6532ee08180e2992b16ac8de4c578b5e467a615c3f118852eae62b82c105052da610e81c496070fa45d54ad18e1a49c2228c451089207c255ac4c508a20e6a115c22b143306a44e0c5af23a921ce76a89d921a91cde28b8b1e84570e1c11583f5003606a4892930124e20fc43e087d50d6e2b2c783839d24560e5c86e842d0a650fd60d4802f232108ae115838783524202115c1a9224a46dc980927102b60d8c2e285a9003606a40178595232233dc9e78b551e0e112c8ea8025256216ac38686b523b2015c11390d91cfd06a600c8737092a06a41c383f50b4208ac4398ad10f323f0c96b8fe890e71cdc24a81a9070e0fd42d08b0300563f0a39bca19035308ac55a805b07ea16742d089c1035212545688799070e01845b484a90e6e) (ReplayFast.packedGroup 6 0xff41f883f5053f09cc3a487790f3603940b382650256075c14b808d1c65078e7cb85af1e81037e7c9826d006a125c20f80df1ec60fc441988230f7e2db44028f6f0cde49bc7b686170c9e3dac13d862681bf0fd471f826d04e6125c00d87490ef21e6c07280df01c64b1c0b3826504ce0ad40f281e703c605fc18a8f470b560a7c3d0879f0ec21eac2b982f8883f125c20f8f6307e24d840308f4e883f09b4139849700360e041fa87490ef21e6c071925702ce09941338f5303ca0c541f88b6d083e0b7441185470f4a196c26c87a9098138fe54f826c9c1311341cd4df5927e0f925b6c507083d1aee03086ba963705ec9b2436580ba0d92305c1dd00360fc40308b6d26a1107e1f8826d0036107c21683cf0f9e1f4c3dc923306d64ce4248441f872e0e6c1ce84ad0c162b2a1fdcc65209a25dc71f43178a2e12f41f283e9104509b66fa826d0b5640b4704841f062e2c6c13683811dd60fec7f44eeb862e00d458d926d0c2a09b48154e0984da3cc26fac26d20510fee1fd8c2b0ca313ec3284b1b84da3f5c13683170032107c77583f51e62122e91e8eb684db0c5c136848b083d249629d82e28ea324549738af48917125c00c848b0ea23d0c2e0803525ba3164012897727aa38da3a8c3f514a2113400c848b1e86411c91e8ec68917125c00c80351a222944222844d07ea122c2e087510e4e2e246b08977004a4f546a5475194a2113424b80190b8200d46888ea51ae2305400e897727aa384a245c3f514a2113422280351a22122c00c87271b4648f46b047278ea21d243938497003200d400f81030e22038c070826b025605dc0ca87af007a0e740328399095a208c07d83e901260b8c6ff477d86920d6c11a448b87ea294422680191ae23a946fa8f56862f09b420f83170efa3c2470483f1092e20cc3de87d10f7e48cc2458501006a34442e28363104612b45758399070226bc2c084d113ea13d427b84211636249432782bf09824b2c33b4e09883e09b418b8f0907e21df4704849726c2018479c4e09883e09b418b8f0907e21df401a8497106629449b087bd085a016c3e883cf0a0e30047048f4d0b7e25da784c77d1f0d37d600e8604987f12f461f93449a2319247844c2b892e41723ddc05f00b637d23bec4970032171401a83630efa0fc441987bb0f7a1efc39187d12466122c283882326c212b425e806100b60e641ce8c2b1a2214cc0ca81a50f5e368a688c035092e0064688826b181a3a9e3e5866f227134460bb8179032a06940fa87af1a9530ae8238035212619bc84a477d892e00642e2803506c64ecc3be8533032a068c0d290d719ce372c1fa801f02061c9c3a4923d0e2200f40718f0500b202f41358e7d13c607fc0bc477d892e006401a8ce71a220fd478487110e4e1d246e5810301c60384135817702f206540fa803d00ca39f218bc77d062e3cd23bec31704da107c24b901507e220cc3de87bf0fa248cc2458507278e125c01a877d0b32208c9b084bd00be30ac3128eba8efb49bc81d4317862e107c24b901107e24f0a18bc41f092e00d418b901107e220cc3de87bf0fa248cc245850726c216ac02f8ebf0cde3af218bc41f092e09b401a901107e220cc3de87bf0fa248cc24585070b5630ac31285bf205d09b620f89a704da0c5c2d78eeb0efa006475380271eb618141fa4eeb889a294600c849716091df601a85c1276a16bc75380270efa005424b93d48efb306c4bb8e14862f107c4d3826d062e05ec9b281bb27a10c8e09782e2862f125c00c803500562c1422685af0b820c5c6568eeb12ee4f5472e4317805600d414b83f50efa1e6c132826904d60b4c0bb81d5032a08540c4426d883e09b418b88330f7a1f441f884970f7e48cc2458507006a16bc9b085b300c23d6c7da866f1f650c5e2d78f8a84db269c20f938507e200ac01a8019092e20cc9858adf0f761ef43e187bf251e1dec3e888030f3648cc245850709fa14042d785b304da450c86c914084db125c0158035052e433c606826904d609bc136817702f20c8c0ca81d701f206242eb85d324be053c18b86b90482294286cc66f21590a1613580e2837700640158035052e0fd43be879b0e2209a413281bb04d60a140c450cf852e0fd43cd92e0a15f0e743d7422b956a2d44115507f83ea05e282fc5bf03a9417613b8c0ca0b3125c00c8035202a0fc44198adf10461efc7ed84bd246640e4530866f0a0e40ea20fcf9323aa40742d7841ea0a716ac8444e81a5061e243cc8850883f414c01a836319ee42048108f09224a416486e841f23b60b643f4805d00b23c1c73f844d190f0e5c7408c868fd34a0c95a441f870216f43f489d923ae107c7835059803e33dc01a85c1276a245436a89771e0e10b410a8e7f00ae02fc9aa8733014d2cde3208b370c79414e00c85af236e0fc401a8cf72102408400f935100c2017c02d90dd1e0e39fc5939051845207d44498fbf0cbe073a821c12104460b940e7502199ee42047848dd4a03f101c0f8850f07c13efe16f81f9039d3c2643b93b1034a1af40c88177049a0cb41608120969f2d3c8744ee984ee23aa740c47d139d39ee2d5902c9cb70b040194d338b5641fa688c025003e3c146e5822927610cc6333866306620e6a376c6a106561bb23d7c01f0f5d19d64bb81f518dd14ce0bb81750b1606440c782c1049a)) (q (ReplayFast.packedGroup 6 0x1d243cd8711197e37c2299c8a10c4614cc674cce91e9d316e62d8a6099d301546e34c5b8fc209ac62d453380aa00d46748533164e46fc687805f00b63c4c8288e8899d300d46888497003201541428de912023732311c8a100aa00d430c926f17b233e47888f4d1eaa33a403086229eab472403090f09e9b3c4401a8bd91e9a16bc7a7c05521193d3600c8055212e3d060158e1e9e2300d45ec861924de015454f90131c7e361c78880611fb138fe0bd8055006a38fa788c019003e387a67cc03517b2186493788a100aa14cc7888cf89e734be40714f11914200d430c926f17b214cc788805500c206ec83c4f1180aa439c6cbc28502b6015401a8d971e2216bc71f4f1180aa06ec84b4d979b2e16bc6f24285892e006401a81031e224cb40ca8745050a05da299c4970032015401a83631a2214cc0ca8d331e2246fc03090e69e23007c996800724661c8424693390f5d330e0d48cc30e192b265a88915089611145644f0f98aa411445ec5bb11793c262dd86249dcb0fcc9a84ea780aa474a71fd0271a224232564c6d515920d3453f4e3384ea2bda6fac02b004a3b22699c0551bb533e631190f0835300ac0d44ce98b5e41e2582c2d916d124064808b0484fb103c1cb839b07ce0f8c262827c881f111422581f1081e143c1f24caf87e64d82643c50718ff1c4496287d72489305655a8b51082e08aa5f7c06105b24d3a2fec5fd0d25228600c88a097bf2f7c8454a7da3ba16bc84148a19f2600d453e859b0c32228450c8bee837306e43884bef97de09cc1fa879b175a078c63f826697df3d341398bad07e929f64508c1517de16e42dd8c870b5e29f2643cbef0b76305413983f50f362eb41338f4d18ff0b6479c4c158b6e2fbe02a827307ea1de43cd8bad258e09940bf8f4497bf16bc8f248bd83ee22f25ecc61924f9228650c88a0961b009c16c805d16192f162d78f5a969b01542d78fa8914322847a14ac98b7207c435a840f0442089c59581210a6a07ec2f348a19f26228456480551f3e2b8c1fa8fa70f362d325b0c50715b3017c56c4b4d9e6230547d1827725c2099c14782d305b206447ab81a313092b2602a8f9f0b7222843d085bb1f4e3d5c16c8ac90fd629842838f8695931c4c3cd8269051e064c10a81c500c23e1a53ecf5b1f163ed4030849714a22406283842d264d228601a86190b3616dc3d0c0551f3d1be61db8421025e021235bc6b72251194685685ab21610ebe2b286ea86d734cc83d42d19e720a6c82642b5892e123c328836e84db09b42d985af23c509b6829908483c71de43cd8ac881bf33a48ea405580aa0ebc89482b5075e015489486b700aa0ebc06f826d02b6171401a83631396078c2e0926d0c2a44bc5d5912b094e1abc13d849b154a2f7c6fa41e381be0ebc02a8f6504da429c9618ee503c61f0c71941e39eca09b485392c31dca11341cd84c3156a29cc0ee83630b8a056c00d87790e262d840b18059032a395c0c7840719f2321a02ac3af01be09b400d815b04e629f42e093b505a22bdc3e186f903c61e841558c6b04ca075c0f387910d0e07443b88127023a0b9416f92c7165608dc0ca83e906aa09441b58283195e2284042839d1202015401b8d488df309b400d80df04e629f457b882905a200d493683af0cde18540f186f90b5e422c535908695ef1de43cd8167127f2f6413346f9875e09b48428b4d23c220a43cd84a883c70b441d781e285a3037c01a8a7d24da09b41d78bc51c7e33a416843b98b820bac28b86f90f990b460ad8bab276a170413985c519fe478c36a891505360884113844518d609940eb81e70f221a1c4358e830ee2049c08e8ad705be186c9638c8318fe021449f8121032a27d41dc8af705a218fa5e2c26d003609cc5d6882901be00d453e926d075e18545e28a6b23ad2f161d7803514fa19bc8ed4b4da3c229ac8f24a7d84da09cc1d780df0036056c01a8363169a2fbc2de89cb0b36185c253811503c61e841558c6b14fa07745e24bef84e62fbc2d7904515d2422a5a6c0df04da09cc1d7801b169a38fc75385ab21ca4b0c5748f0f23d23bae2de89d89d4f43848f181dd245138fe7cb85ab1f352d36136801b04e62eb43e180df075e00d44e58b4d1c66437400d92c315d23c42719ca73089a2ad41cb839b073a13a456583e907c2143c09281f1090a29c25f7d0e115d247925a6cf5515d23e721d7c0df075e2d325b6cf690b563db25a6cb6d27a10ebe06f8b6d17de1f2c13684970b822d34413803524da0fd43bc8a51088a056c2e283630c2a2eac2538ca70daa4e6c89a920d04f60ebc9ba4bef96da29441fa8bef089a09b400d90a9247a3b9a5f7c26d14a22db41fa87130ef211347a78b6100ba3a925b6c3f50f361de43a4849704da006c1398e3f24ae099c132816701ca0b4c0eb81e702561a1c5b68c0d052e0fa40468e2c96db3d6c2d78f388f430a5c14d9088856b16bc82a40df856a037c89246b78b5644b21c3cb5d0505037e15a91b7056a037c35b83870f421ea68ea87a58b5e42023d0c26d0f3f3c1c305c27303922ce40ca828f083f2fbc963438784da006c3cf841f0fae1f0c1c3860b05291e7e13686bb21b9107e13987790f36495c98e42b581be0ad420f911f006a2db4753441f856a447c1368a51085a125c00d850521510ad624b826d003609cc71f8c0d07d2) (q (ReplayFast.packedGroup 6 0x7dc1a4835b046e07423d0c1e900aa00d441e816d006a0d8c68887a105e622f241ecf45180222f2179c57f0b1a0aae26589ae852b009c30241e982da07a4142c5b3055507a617981bb02da015400c8497107a0a6c25e8c61091a1fac3cd934504ca09ac0f490e70b72220c4ec82851d8238b40129306850b16e401a8d1119f232fc142933083d3006402a8035247a0b640f482950b7227642cd8ecd0c2e3b3a14acec91dd6426a0f4c29503d120f600c805523de16e44ec836b1e3248f4876462f9a22377a299c5af24010dae24b80190fd61f0c530848d09f612b41f2839907d20e741b442ab8b5e47d20ddc2f3055616cc0b6836b0c5e06ec876436b82da20f2155c53302da0aac1b547cf85b24d12155c53300aa0aac317908c8f4b007c08180fc8557125c299816d05e60aac4509093053612f43d28c61091a10b43f5879b04ca09ac44187cf209638b4512805b11be413a3e7c7cf07e638da450c055209201846cb483d80aa47ba317c03506c616ec45e81f70c5e25aa3c7c78f1e951f3e24b80190bde1f3c3e987b924664d741b447a5892e00641b1839707360e7425684e9099612342bb855b0fc2128c3dc8ac1158e0f241b443eb89821fb460f8c2107d51e3e2d58f468c5f166c2c3859102f231bc211862f0bcd14ce0b682f300aa14cc8f785ab23d514ce01a8d111b9a122e6f085ab1bb90bce0b6884c845716ac7c7416d845605b43d2822b23a905b6115803502da272c24585b915c62764450801905e63c1c012853321ba40748eb827324e2126c581870d0e4f015c73f462384e62eb2299c05d0a65122e1158ea685e705b4115803502f6272c450805523a616e4571896b13b2476c86e803505b23c1c810805d1d0108ae115816d1142188c17985b907ea1e6c3bc89d90032122c56792ee8c4708ac01a816d11420bcc2dc8ae312d62764245d36500320fd491e8b90850b015c14242f3845633a214fc0571c7108ae0b688a104560a7c54f85b915c60bcc24b803500320fd43a48c3b1fae40ac564827719763612179c03512d634442dc89d91b4629441fa84450e4d0a7e2dc8a9f052a27641fa801909150a562dc89d9006a344400c8a5107ea111491e87271ac108ae54f816d114201541159027006a344402a8d33050a439c68785c1276a25dc78980571d1108ae0b688a103d32a7c00c8055006a29441fa8445089a48f475c8d110e4e34ca0b6c1e9236e0a7c0f488a100320bcc0b686230f1e09cc41e822b00b60a542dd8ae315a616bc74189cf23c12b4e71a9087139f126c5814295852a411241ec799107a09942dd9314845700643868c43250600ac01283e907e6364c62a8e3504563b1241ec7770f32059c133826503ae0b4c14b81d320891e3e00c8fd51f8233042dd829715c6408c13b849b25c22c0c3cc8e2100b61c32311c16d006a0bcc5ec829f03d20064450883d1142006401a8bd900c209cc3c78bdf0c460b6462a8e3504ce1e649418cc3182a364a41ed0250c463f023cfc5bb15c505b60f482f302da0a7c41e805f0f3e3f547848eb4907b07a40b6829f1142006480e92710e1a00943cfc79f21b905b6030829f03d2006441e816d203920f601a82f317b207a48ed478f80c2076c1f98c9a8a6700648ed82d90a6605b6139816c8a67408c6508ba085e701540f491d282db0b6491b816d04cd0a7e0f491b703d200d414f878f05e63c3c299896b052914ce57185bb05290bce01a8055114200642998bdf05e6188c810478f80aa29f2311c06105b206a2299cbd914f90a7e0f488a100aa0a7c8e98533006a34441b190dd0b7622f431285910afe305a299c03502f6476c81082f3806a018416c8e80853f00d45ec91d283d3228429981e905e63b8c24b801904e60fd460687490ef20fa4072816700ee0a7a1f7c27304ca1e6c1fa42f383d214cc54f901083d314cc31188a1139e316c24b801900aa20f4030805b25de09cc5698c0d0e921de43cd83ef01ca4b1c0b3826705e60be4121878f03d13d0691a8a60907b125c00c8f411079316e4508a9f18b6018402f8fd71e123ada68fcfdb1e123aea62dc01918b630ec8178d850a0e321c53080250fca3adc3e88c1507aa0fcc7114c5b803e321c81749cf8a6633a402a8a9f204d20f648090948a67188c4508533139e316c9d98035107a018402f805b197e3d3c7b1483d803200d441e8f6d0056321c8778d1f11793db662c88bd208d20f601a883d212a3dae2d791f6907b125c28382d914c248e43f2826b241620f27b1cc811c92305476b4c5b939e14cc31193b311420a14081806100b6316a4b5c8bd03ee0d441ab896a98b700d462d8f4f917a07dc7a6cc6f1775316e24b80191c9243bc441850718b5273e29988a1006a34446e689cf1b9600d46888061197f368c5c488bc939f22842998dcd0c4600d46888cbf15c616ec6e58615092e00d41b18de31b46141c46f82d9085a289c91c839b139e1ab413584c30b06128c3214dcd892e006401a8103050a37347a6826b01c61d0c3a387410e461e643f08265091a0a3c2568191073206548574f4d910605e40fb90d71e23016473e4dcd892e006401a806100b633e413580e30e8a1d043df87e114c212341e684ad27160da267cc88302f207dc7244cbf806a344424b8019050a0fd467c87490f361c4465f8dd099f3125c00c83f51202) (ReplayFast.packedGroup 6 0x3bc095850318d61dfc0eb808d17650fee82085c120d50e161fd827d219641bc2e09271070a46221fdc27d0b7616e482090c524e20e162838f4080df125c1398c0d07d209f414b802b04ca31ac3cc81d70e8e1f0491a870d01c603941b68a6100de041c09584690a0602345d9877e80db0fec32f806d070a00d468090571b6234447f4465f870a18ba036c385092e00d4036862f84fa4442036c4bb005a270c41187e10fd60fa43a087710f721c44036862f0ca316c42d6914080db2d2c0368e588c5f20bc89a43fb870a16d42d7827d22290e7e81690ed1a3622f48f74385892e00d43288d0113861fac3cd85b1070a0e7c16c82670b6a09cc2cd83fb0c2a424c8168d111bc10fee3179090873f194425d849713861fac2d883850fc21ee41b6839d0ee21d044118d01006a25bc4bd839f07f618bc816827f21da346c6f08985164e21dc32f43fb806a41347e58c6507f622f41fe9098873f125c68084bb1046270c3f587e10e821dc43dc836d073a25ec01a8647070a0e7c417862f8c5e40aa1cfc03518b2411c7e18f6d12ee42341fe8e36870b125c4e187e10f720db41cf87eb0f3620043a087e3097609dc45086290c4e099c071868b0d121ac458880e7070a1ec24bdc3e904e6078c963816701c603940ca81d700ee0404095808d00a635024b7c5b50ca3125c13e865105b225bc61f91a292df0b6401a882f092e09f48d08277185648e41f484fb0a0e0f948c34901820e11a43bf465184fa00d4480896f12f6194480184cd0b36186c13f8d11021a37148d18cd12192040c14d84bd130a2d1448c465184fa1944553907292f709f4139897b0f36078c132829b21a125ee24b827d0fd620f4530848d0a0e12f48c6496f920209f43494901920225bc01a882f04fa00d48d08c2b07d2400c86483ef26de0ff4738465187d200d48208fbd0ca24dbc1fe8e3092df125c13e8273181a25bc5d692710fd61f0c41e874714c212341b680e501c6141c28184b308d203bc9d0496f84e6125c13e904103c61fac41e8a610a0e41aa480c27d18ad228624b827718c230ac97084b70f321e443a387c110020394071836d0c4e14b42348b108d1f1bc4379868e8c07180c9a9489f9a22378a422c5ad21f121062d69142907b1f0c3f592088cab16b484e43fb87f63f2a14fc65b0caa0a7c134482ba19a16bc82046918c2a488c4208267192e1a4240fc29b15411d4683890730d2716bc2d991ae8ca341bc62888bd1f790fbe668919d117a400a1b5c06122450aae576878484fb09f40b687ca84fb00640b693d102da0dac1f582ab07de16ec01a866f14a2447c653827d0d6a130c1138221073220ac09084f5054219a21f7c5bb03f60b7c0e942ab86d60fac0b693d1006a16ec571896b092e19bc31282ab07de141c53087e10e821dc4480805f00b63bb47568df925a625ba1f7ce271ddd0aae2dd86251d3e017c15543eb82da0faa1b5c36b02da1a4c1f790a500aa42ac2dc89d91da2009402a90ab0b7227647688c6d003229441fa840f0e22015c72084131a5a2d443284715963e104c1038c3c8d270fbc1b5816d0d251bb612d80d2881f16e42074693803229441fa923d1dce113488f43ef82da42a40b68061006a0fac24b87cb003224045ec913887d7015489843c58b563d721b5c16d1ecd0ad624283c48557125c00c803512022db45ec8f6e853f211434941bb804a06e602f870c82db06e40b680de837305b40dd81b9053e0a5c1f785b306d50a7e14f81b902da0aac2d98055070209cc24b80191f5a16ec0f187eb0f86298424682b50e2a0db426a854707d63e3a14fc1b9037605b437682970b660fbc3768fdd00aa40cc14b8035219e0fd481e879b053e09a416c903e8ddb1bb413983f50ef21e6c5b592c68ddb16cc79b436b8b5e40e20dcc1bb02da01540dc836b00321bb43a8827307ea1e6c0f182650b760a6c84c4751a62e3f2a1dcc61724dd0dae0dc836b00aa05b40dd8a9f0ea2189441e8497097a12343f5879b268a0b4c0ea822703a60a6c132826b0fc21ee43f1928f006a166c00c81b714a2207c1b6894d07d20e741cc8563099613b40a3858913ea13ac22c8b2b0772186c31f8311135a2b944ba804f113e009438880fd00ae040c69f489f8b56347a41ec01900aa40cc75e80251c3e017c02b901916c638a23a8c5bb0ea240ca3e7c4130bc50aae0dd816d05550dae0dd816d06d51d462d59030837306ec0b681b90dd90b4614d84bd12f506e63a881b91f6e0b441f741b9892e006402a80350f9e09cc1fa87490ef21e6c0b38267113e06e23e7cfcb1f8a0a6c25e8c61091a3f243f5829f0f361f3c7e64751953e1d4454f8497107a12f424687eb0f364d1416c902f153e0a6c25e8c612056015401a829f0c2e166c2de8e3f2026361c0309386907b2a7c81647a185b200943c7c21d00ba176a376c1bb02da1bb23a8cfdd0b563f6a376c78f06d72a7c155cf350b563cda14fc5b7255d07a635f86ed15b906ee0dd816d00aa00d40f485c1276a1e84155801906d61d446fa8711053e14ce2d98532853f31747648977053d1d461b185c1276a05b401a926d05561d442258d11164e0bcc35a8227129a051c1dc861b04fe261416f8120855705b401a8363117a20f42bf82aa8f4306ec0f488a10f410aae2c68d110555228601a85c1276a05ec5a6883d917a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xfa42c88587078e1084211820703fa06ac56f8a3315da299e2bf815902a6164422980b494672b7c56783c70afe16441ad834908a629e45268235031e065490d8a670eee1dcc51987d524162c0e90e81c309f60b4c58b4afb983630144da8bce95f333fc63e89b517cd2bde0118c2c95bf014c0b68ca28357161c2c88363078e108c21081fd040e0fa40d54add80c2487c2f741ab82b2054c1ad8349046202cc0eb835706b62bb456e81ab15bd2bb66148c41136a2f4256fc57f0b220f1c22c8a4d06b60d24118835706a22b7c6458b7918962f5c21d821f032e277a56fcadf136a2e3c62f9269247e2bea56fcbf116e22f4c10c931124d12b760eb8ace95a7014c6714acf82b2055c698421ba46a1f5410d47a38f4619da1bbc25503650b2e4a88377059626ea564c2cd13b514de29b84a48f1726ec0bc81a10f152b1e2b184ca958b08940c98333024108960c8824f0325069e0d38225031d2b0612d80d4909f05a40b586428fe7139c29c81f08d73154434486dd109e1ae228fc4a3267612921e4c3c90a3e1fe43f9850a954316840ba4a5f89121422528c5a702e915062a086d2948709440e84a2583ea073a4f2c2552739274629d84a4939f31d42d68c8882670c2c09949ad864204fa4d0c05900221c124bdd37d258925de24c82771e724b824b8c22525490d861b081c09217242c4d0496f852e4a8a355c5bf0d5525ae585845a920317044c248bd8b820742450c8a120c6126483448a18936125c843489f899a132c274839683ab084c2dd81d4890f121c30848778206002c07148518bc6177c424c3110a721b3a41ec53109ce156c0f8482b892a0b52411c19517e5202e1be837b09ce2122403c40d06f51fa63998a5e8fbb32a411b47bd83b60d923dcc49509650aae15582fc8f633c7402b8e9282bb0a5c015815c8f5f16844b542ab8b7e0aaa0a8c15110151dee00587ae8d2716d434946f38b4222f2304c4650c1119562dc89708c5f104c0458b1e831318bc28a8c8282bb017438282ff0ef6085c0c4815d06c918be641850f1919188e2d78e028c07185c2db8a428bf7141484945cf8d7e1a82282c5ab211d140e2d691ce89730b4c4e8920e8873125421c44b78b5e37b221cc5c108710bfe01582fe89671fac3e187dc8873006c13a8af7107909f62d78fcc80a7014c91d827d00a63dfa218c6bf24cd0fee2d885ad1f650fc625c82d4873f16fc33a436b8b623a3a18bc5b121d9041e356810685ab006c4f2410783ae179a029c019062e041c24b89c30fd60b540168053006a16c42d6871122820dac86c4317820e12ec029882307d20f3216ac2d5020e12ec02980350b6216d424b8d0125b2208c4e187e707d21f843dc836d073a0c5c1e691c507e201841cf43cd8b7a34e218bc7790e9209cc31192c701c64a2c6cd42fd8b7a4b3216ac053006a041c25d85ad139619bc5ec849710461f9c7aa83f12381041e13e810705aa44642d5911485ab09f416a8107221a125c0298035222a4a1433785b72146444c41983f10a0a2b7c30187bd0f86208c2f685fb086210e407684fd2416200c3a484b30b9e2b1409b80e100da1bcc17e8806820f041c13e817f04fa467a0bfc5ab2345041e08380530c3200d424b82d504fa49bc5ec817f04fa00d4029861924de2f64281919d092e461c80190c91a222b7c00f8dc482ff05ec01585af230e20ac56f91a6820f00d4029849705aa09f41398c0d17b2041c3bb879924e24b1c132817f062d041e24b8273181a0b5413e87470f8248d407180e506da1234247810708d212dc07680ef0e1a31ac1e68cca862f461c1f8906e85ab0b5418b8053006a272a18bc27d00a616f418b911887df07dc43542d580a616f428b83e507d209f401a859b139630ac4118617097a46ca029c0531f4e014c16a827d070b210488d42d585aa014c01a85b50032125c68089c3246a0e1484a889f205d0e162da805324e2195216ac27d00a646920dfd20b24462142029c01900a501be2d68f6880db05340a780e080a701b4029923a80db014c13e8f7e80a7014c971862f00a701b424b803500de270c3f287eb24161e6c2da805305aa0b641348267051e09ac584817903ae06fc10a819325790b5624b8035070a0b541fc8d010b5a0fbc83d8d111b950b562d682d523d50e1601683850b5a41641f7c5c121d10e162d6903105ab16ec8744053892e16d44e187e3251e2be43f5879b0fc21ee43b8874104e6188c9638d0106da099c0b380e3032a090c1ce82d505ae0404082819d00a62dda037c06d00de0e141f7827d092e0b6461f9003006a140c6888cd12346371408187e900ba016477f8e71045a197c13583fa8cbf05dc0bc81a303fd08b6151822d0325140e13e906c87f73ce413343ef892e09f41f783f9230e170486443ef84fa00d41f790c8870b01b40158297092e0e1416c81a904d201643c987990f2a4a3c3a387c1246a20fc1b7836d14c2123434784d508d213fc28183fb0ffe19141d6810301c6038407c826f0ff90fee0a5814f01f10e160bd849704fa0e141fc882b0b82461a1fcc5070c050e160bd919d0b7620aa037c06d092e09cc606806f070a0b6413392390f321e443ca85030e8e1f043b8883f01c603941b681670d1e24021c2c49704e630341f4827d070a0fe41f883fd07f649c43a3923501c60394530848d020e) (ReplayFast.packedGroup 6 0x26444a2807310f1029605285da915705640aa88ab142a01c44bc4b2d93e2009402c85da961705540ab88c100e623c2581c9f1004a01644684afd8e1a1e240e2821d17812bee0ac815302ae029404e885a95f327c4015802d18a12bb61ad834914e608da56fc27704e6340c4bf8c3695a732d41ea8acf8a0e328a442c57f0b0e22123f4c7e90e0d2b0e00b92c4950f126c543496392c63262550d39325312a0e0ed81c094eb00a43864a698b6e49d252ec013241d294e3578c48949705a404241eb873a07aa109c15902aa0d441ad859f0e7e084a524c6190ccd29061cb89970afe16444de8458837b06f45ba4a3184e630da4f8c35706a20d6c1a49388937b0bac28b8b16932f05640a98621132e31624dac1f71541265e2d78d12902b016c40a404191a2010216ac49705a9258e0298ca292c3005c5e8421f88b2087a4afcbcb0a0e2eda456cc59032e30ea44cc0090e2122560ac81531129224627d92c490eb21d444880771159087e0ac815302aa087c44c895f13e201c44b0495f813202744de495b82be13ec90e83d7085a087a4a5c01b02c924b62cf85e69233254c46080db12b5236e22d926a883f09cc20f489797a2222420f487d839a072c43e488f881629d2444c27317a1221e2d685b11a5d21f60ac81550b22161c042929d03a121c6912800d269921be962870d09f61e644438b168d3313ec58b46418c42116a179c3f319e9087e0ac8153043e0bcc320807710f20294444464182b2054c0aa886f014a21b2179c15302aa01d404d80731289087e0d58073112d06ae0ac8155111e01dc4384169913606ac10f864902d219042bf859108a629e41ad82f3149a075c1a88797041e28e41f4899717d2320468989b52782002c5c246818c321e5a320c1690356075c0ac815306a20d6c1a482f319ce190416982ed0f2e083c51c83e90d0202d42168afd19011a06340864106a20d24176816905e6087c0d5835b0f2e083c46d869910fa28e42bf859108b208d41cb818f06e2213a340c21f02d20d441a4864103560d6c17982ed0f2e083c43e85a711b61a7451c83e905a6339c32481d70b1a0d5c0ac8153050e279c3418177051e4a6c0c584ad0166293457c899712c61a040e189b50f124a0c5c74681923231b2320cb17190205a4179835106b606ac44d8797041e13ec0af8ce702b2055404383e907aa1f5c38981d70afe054c2c881c1042a02cc22c8af9073612b490c42f38c32226a0b4c21f12be06ac32481d70b1a15fc1ab815902a605541a8835b0692226c53380b3016a085421682a9099628c40c8839902d21a04179892d0c06185c320820f06e2021a496c57f0b1a132c1a483570552054c2c38157094a0dfc1f4892d1216252c52c8a33993e09dc6764a318b4e0bca4efc4bb097e341a4d8c103170926662bf859108aa054c1e085d11586039c4e2499795f6303a4b1cbcf25fa2dc24afc21f06ae0d6c1a482a91921252e6368c9318fa4bdc647492d981e2964602491998c2323a47dc91d1232192c49048d18e461c121e0c8d119920f0466b48d1886e10f4675421f843e29a2459c0ef01ea234244bc15302aa258c04c894a90fb0d441ad8a83041d087e10f857f06ae05640a98591069221f40488b2d1916317c6568459042e0a9460d8297112b290444a809b132d21f610f815902a60d6c1a4823101662fc210fc21f06b60d24118815902a602cc2d78bd2843f15fc1a885870692087c44b47978b6e28c210fc57f0b22024422c88b30c320d5c1cb887d149a06ac0eb815902aa0d441ad815711b616542db820f1506021c9b185e907d2087c4da8c53181e327c14b879691b706ac1a8835b1462166c10785a7150522ce2bf8591012211642c68a4a913715fc1a885870692225e17688858a322c5a43ec35706a20d6c1a48884843f15fc2c8809108b20d6c1a4823106ae0d4463c8b79189610ec10f887c910b087410f8c4a90fb05640ab88fb113600dc4ef482582a6236c4d841ab83560d6c1a88a39041110d60ac8153110a22ca1e0c43508762f8a0d5c1ab06b60d441058209083a32e46388061185e075c64c83c116fe06b43adc0170eb506b61ab815906b6055c0d6804c878306ac1ad83510416082420e8c2f001a06ac0eb83e906a20d6c1058209083a302c65c8c71003e0184388870d0fae1e2458143bf86a20d6c41241ab87d216442c383630356257c0eb83bf00a621f460880531946014c1b1858d06ae0d442c8815705062e1c0b68ccd020609cc1e083a1120921f60298c36877f014c5678c36837b2f4c9db8ba283570d8c0eb83e90b22161c0d58423077e21f41ec8b1705a60d5c0ac815306a20d6c1a48053182200645c3937918fa007c9db80590e1a2f9c3c480b3042a06f243ec3bf0356075c1f4815902a6014c05a877d97ce29749db8b86877f16441b1858d02b2055c0278adf077d06ae0d581d70ef91f7e58b835106920bb23bec7650032014c62a8be706ca31f23b2c15902a60d6c1a4892c83570d8c0d582071506075c1f4815902a619243b28a730166294c0298215162e0b4c6668c7d170e29243ef47658efa06ac103876500a6015467d4765835619243b285ad19a11d962c8857f08b60d8c2c683c102b2054c66b8b8f17e20e844cc8765112e029443e476582b2054c3b241ab83560d441ad820b08262b4a0d5c36303ae)) (q (ReplayFast.packedGroup 6 0x169c1439067054a0bea248c31f037a0d6c1a48235024e0c964b1815502b21cfc0a9835106b6055c0d8886911c2232447f820f01320c9447a431f837a055c02689f10afe054c1a4822f137a1bac18f82d3024e238407a870d0f3209a4653431f895a0e6c2e08963162e1a1c1ec82b90427169c10942b9895a0e644b189f106ae054c0aa85870692055c2cd837f25562d8c30e862d0c6218ac154890b063e230c489891d11f6248448f84d705721a2438b431f895a27c40a9815502ae03d447388bf11b2235c4728659063e0bdc29686b885f7258c1ab835b036622a44dd88fc845f12b42bf85910f5906f60ac8153016a10b4539804d0e221f5c1eb8ce6835b0f5c5da40f382a6055c07988e281ef0d5c0ac81530692188415240f382b2054c0ab885b02aa22fc4b18169119e0e6403882fb067a14a429688dd06e22362076c0a512c627c40ac815302ae007c07980f701da23540d685e9171106b64f8802502b2054c0d68be314ee1edc05940a592c605640aa80a50e7e06f41178ab712c202942ab822f837a0294117896302aa056439f8a7313a6055c2f4899111a108be4b1815502b21cfc53989d302ae17a44c8804d13e24b144918c7d17ce2edc05f810310d2145c0938d0b05b2218a0dec0a512c605644f88157045e22b42f481bd124623442488103009a4bec4f848d1809a4b146514491851e02944568a73045e06f4508815712c605642f4892302aa1cfc02689f1258a0a5c5db8c55017e06440ca810311a200f20deca7312c605540ac873f02be2a0458b82d3037a256c9168491051e1fac0c981910f36071c21a826704d609cc0bc8abc92b7258c0aa81590e7e2f9c02b8bb6837b29cc4b1815502b21cfc0af8b2b07d22c5c1698a8102ae17a42e089f106ae0d2457682a503a2075c0de829712e6262c48d48ad814a08bc2abc96302aa056439f89f106ae0d441ad8349194a2ec42ab8a7b02be220455d82a5159908be4b1815902ae00144cd85e912c102964b189f102b2055c0528997045e1bee01289910bd22f8a117c0a5025a0bac58b815f13e216fc026896306ae05641a881570e0a155c39185e91482248c3b7839d25fa0a1c3bd828f032a26ec0c888ac814b01340ac8153014a245c51a822f0e221f5c05a842d258a0f5c6714557809a4b14666422f92c627c40ac815302ae007c05a842d045e17a4533422f970e1bec5c240a593e2293402680a519922f8c63b80250c0a155a052ca4d009a258c0ac81570bd226444e6815712c605642f4804d014a31e45bc8ad9191502960ab896302b217a44c88a4d02d202941698c6f045d029602689f10e0a4a3c491810301f602949628ce2814b1c443eb80a507ad08be0268a4d13e2055c4b181590bd2264438287230e221f5c0b4835b06922c5c491810325fa0a3c4958ce3176e256c05f822f12734c0c01e492b809a4b12491c04d258a2e1a2abc7d707820f5a192c071173104b64b1858d0afe0d5c0ac815302aa0d442c8858706b60d240ab8519162e0b4c4c084c91332238446488691256024444d80b501660e4c0e386eb1246021447a893908e2250c03883250aae04b42498bb517964de42978a26925726640ab896302b215fc2c68981099217a42c3851906ae05544c8892b142229344988ca7102e31bc5738889121924ae0ac815710d2054c470857f0b22026c22c892a942301344e6d2c517cd26660ab896302b215fc2c68981099217a42c38519162e0b4c4f8815302aa040c4c58b8716fa253c073922c931727c408180d701b22d124c0c57f0b0e146458b82d313e20d5c0a9815506a20d240ab8933139a26040738acd054a040c06b80d915522d14324828292c3258c0aa81590e7e2ec402689f102a6009457c81ad17c618843248a7718ee30c405981db268d24de99e8cd4922f265c0b48c6e91db09ac96d48a9915223b44f848fd915a2e22454c9f102a6055c45448ed91da03d4077927a91db27c40a9815711da039c4c548b393e2054c0ab88b311f9239e4f8815302ae24dc07a80ef11cd22ce4f8815302ae22ca442c40b0b72177a412c50707a910d601789630b4e0d5c0ac835b02ae06d42f48cd0835b27c4016801f170501365a6896302aa056439f8a39035a2dac0ab804f06e6164420e8825009a062c2f48b7306920d5c154828f14960fa4001857f0b0e284453389610cde11541e083d30fa6488c442851905a610d41348acf196920965b58159035a054c5a68a4b12c6055439f8a39083a2844310896106ae0d441ad834902ae17a465283c10afe164422c89f102ae20944cc80f5122d06b60d68b6a922f03a448b4b739496258c0aa8159169a1cfc00b8c32835b292c0d64961949625825b5ca4b0016005c5b94a4b92c605540ac8b4d0e7e205c5254b638b1a161c30a84a4969b00445dd4b45970e48e45be4a2f8c32258c2d385910b0e272c3cb8426942b124c4e14963997a014c5178cbd02da258a4cdc9f102b2054c015801f132218845ba4991932227c24a2c1db276d23f64cd80e711f9217e03b885e90b305640aa815710ca230403a885891e312ec462c02d258921fe43f894490cb05540ab88c502b2055c478807110c925260f08bec90ff05640a98155142a2524038887e942b05640a9815500ee01d443644318b3a10c24c8c01f004a2dc24bcc1c7016525160ac815302aa) (q (ReplayFast.packedGroup 6 0x19c02689f110fe057c0d680e900d506ae2bf859102d211541e081aa82bf27c443f821701d205640aa887481e7027c078806712c601340ac815302aa055c1c085e9006e13ec09482d301e6057c10f81df0bb613ec0a4816910fe019c02689f116f202fc10b80e901ce21bc63641df870200dc27d814902d215fc2c881de843f019c026815302aa0e0401b84fb02520b4c57e8ba482bf2edc079809f02bd085e0ac815710ca217c42c41df842a087a0afc381006e13ec0a9815502520b4c0ab896302b217a4078804d18fa2e1c05f8b03165a085410b8c55031e0654052803c81e70e0401b84fb0292027c5cc80f317cd05261e687de81e703c4033804d0e1a1e643c48b6717ae054c0aa84fb02520b4c0a48be502d2140443f85db038608f419089ad03be2f6c51087ab04ce0ac413440f192c627c40ac8157005a1bea04fc067009a258c4f8815902a605540ab815f02520b4c0598215013e31f42ed802d003e33342f48b86813f05640a9815502be02cc10a809f02520b4c0488067009a27c42c8835b01e21c3411782a50f3212b41348a6701ea03bc30880f281e3027c4b189f102b2055c00f8a670bd203c45be42b993e2007c015896302b2055c57c85e916e903c64f8801f02b2054c0aa815f0166085409482d3013e05a4033896302ae299c2f48b6f16f221fc0788b48854b054c0aa815f02b202cc10a812905a6019c02689630e221fac3b2822f091a21bc249828f06fe10d40c8422f80ce01342ed8c6c835b219403a8b0a8357055445581ab00ea01cc4ac415f813e13ec01b80ed8702299a04fc06712c601344f8858d0b0e0f3453c842d0fbe13ec1ef8037005a00bc388837f06f61f1c252839d105e02564ef839080d72314516406782a605541a8834902be04a40338a3900d628d429582ec80d7057c0338a3901da2cac533893080cf15fc0a9815502be163407684c90252258c4f88159012a02cc11781b1081a2ac404f80f7035a0a94035806700ca25740778954835b02540a981590166027c1148963045e103450d409f92c60254117840d190201645dd409592c60254526840d13a5025665380ed02aa057c2bf81590b22025404288db126102562bf815302aa057c2c680ed099204a4169896313e205640ab81cb038e027c206895b077e220425d8213035a09a453d8211116602545cc41ad93e21e6491a85b10942346c4178d16813f054c0aa815f02520bac1ae81c7039603b42bf835706a216441a481ad08aa24c40fa828305720a3c1548c39032a225c375843500be027c4178a33146d0ae60a9835706a20a0c2bf858d01da13244f881571216222404f88b3112901ae152857f0b1a03b426489f102b2228c0ac815302aa21b40358878854b15fc0a9858d01da13244f8815902ae0a94433886101ea216a152c15502ae019c03288c0845f299c076c15302aa057c09481590b22161c07680b5016611340d685f70d0a08a407b81c7039a02140de842712c6167c0ab81590bd216342bf835706a216442c3835b0c2206cc2f089b50d9e0a0c17d879f099506f60ab896302b217a42c6835706a216442c3835b0366294414182fb0726147c4a140ed82be03b451c89311656274a076c22f070200dc076815712c605642f4815302aa057c094835706a20d6c1a481bd02d224c40fa81c7194e0a0c0da8c39032623f447488cd10ba024c44441bd837a258c2068bba845f06f47a642138b4e258a0dec05717d106b62fb82eb19e6017c02d815902a605541758bcb17fa25e404240ed82ae258c0ac85e913e20294081815712c605642f4815501da2e1439f8a7316de015c5b840ed89f62c5c2838061172a0bac5bc40a593e2040c5c34037814a00dc0af815302aa2c5c169896313e205640ab8cd10bd203b4074898b129d03b60af80ed02a605541ab81590692055c43488e11192246c0498065054a06b40de8621122e28d20dec15902ae057c434815311c2024c0aa88c900ca08bc0d6c96302b2055439f8a73173103b64f8815302ae03d407788e0806f02940768037193a03b40268711014a03b401b87eb042633243eb81ad199a12640de41ad814a03b401b81ac842702940768037199a123c24980a501da00dc4f88ccd097a3374109804d12c60d5c0a9835102ae126466c85a305722d7c07a88d311c20a0c41783dd04890ae605280ed006e27c466684bd19ba126466c861512c6168c249821302aa055c13580dd04e6190c4648c310a2e05e41ae8244842702940768037009a27c40778c9d199a1c445af87eb01b6123a0deccd924ca258c2d1837f092606b62478ccc806f12b44f881bd01d203bc0d6896302b227c407780e902ae17a4256835702b2054c1ad834903660a9443d88a9006e28720d6c399073606b415c896302aa054c10983d906e2253c06c89c8842717044b183e5024e1a1c109896306ae054c0aa8587069249b41bf92ab16c618c4154899f01ae251a15cca7302ae258c0ac85e906ae0d442c3835b069208d40c990670b4e0aa44e582ed162e0f641ef837f12fe4aaa0d6c39b085a055c4b181590bd201344f8857f02a6164422c862102d2245c38887d7035a21fc1f483d1136106f62bf8591037a0ae422c936685730c7c0de857f06b60d2411a8491064a145c375936712c612b40ab81590bd20d5c1a8835b06920f7c1ec82b90b46) (ReplayFast.packedGroup 6 0x71c094409592c605540ac806b0e7e02140b48067009a01c4386879919ee0d5c0fa8ae713e2054c0ab8b5f04ce234c096407192c605540ac806b0e7e02140b4815305721884078406b80d60fa4033804d13e2027c016809501ee12ec03880ed025b0b4c09640ed870215fc2c88a6708aa163426489f10976013401680670e221f5c386879902a605540ab80ed05d603cc3f3886f04ce037436c40f380ce0522076c067009a27c40ac8153162e26dc45384fb12f62f6a038c09f13e203dc4b1858700d6164404a84270b3e013401680670e1a1e645dd83e902720b4c07985b702be01c464f86db01da2f6a038c57f0702163426489f1097600b4033804d0e1a1e240ac815302aa055c43786d9042201c40e1415f93e231b49a29285192504e604f89f101ee12ec026802d00ce04b64488b1681ef01ac1f4809f012a01344f8802d00ce1c443eb8ce3271e33fa079c06b012a01344f8809f005a019c38887d707d21f7c27d83d513e200b4033804d070231e42ed8c790afe16442298a7919d608745f2409593e2027c016806b07d2258c0ac809505a62c5c27d85171a3203cc0968d0b05b231f434381d7077e1df42da864918a9025604f8a6312c601ac205809f07d202542e080f7014a221a07bc9bd009a27c401680670e221f1c38688110f32258c2c6858701ee12ec09684fb24d600bc21684a507220e741be40f7994633ec6858d030d5e489413385d7186e09ac0eb821302f102962d1882e812b258c035840b009a27c404f802d00ce1c443e3870d0f122eec04a80a500ce0d441a482ed005e16f494285b119264cf469440a593e2027c0168bbb00d605640ab8b1709f634640968be7170e029405f8862812b15fc1c0858d099227c4016896306ae05640a983510692055c324804f073a0dcc14180950fbe0bb427d8903025a28c4079409593e200b417e85bd085a4a1404a409f80d60fa44f8815902a6055401b84fb02520b4c04f801f057203c405a80b3085a085407b8a7119a103de0ac81530c42019c4b1815714ce17a45c2889d16f1027e0a98155006e13ec09482d300d6019c4b1804d13e216442c3809f084e167c386879901ee33246668c9d0a0e4d146708bd919b903de026806702a6055427d87110fae1c343cc89630b3e04a416983e913e205640ab85e901ee04e417585b702d2057c9a2826704d605e41399285188d057e026806702a6055438887d702520b4c4f88159193e31b41178b7d0bde085408180b315f62f6a09cc067027205265698c9e8273054c0aa84fb02520b4c033804d13e24d140d4826704d20a3c09c8cf10a0e34da09cc89b02ae258c0ac85e906ae0d6c3cf8a330f5e141c0da819118d103de4b1859f02a6055409482d313e2328c9a28d0717b2226c43e8adf04cd027e0a98bbb00d60fa4033804d12c605640ab840b013e333467d85e914e22e1c0528be7017e1c149db90db0e46075c61b803d032a294204fc15302aa00dc27d8129177601ac1f48067009a258c2bf81590692055c38687110e0e1e643f5872b0e66027c3ef926b0b8210b407b85e914e21bac09c8b7d17b62d0405f81d7119504e616989630b1a15fc1ab826904ce0a3c1358139095a0e4c265848d09260df42cb85a313cd04e60ab896302b217a41ab835b05f606440c98435036a071c0bc40f782a6055401b84fb02520b4c033804d13e215fc0ac8591193a06a43208c50813f019c026870d0f12258c035840b02a6055401b84fb02520b4c5dd82eb013e24dc63b409f80ce0134386879912c601ac2058bbb07d227c40ac815302ae17a4538809f18da32145bc8bd7268a436c6498a2f1851027e033804d0e1a1e240e1894900ce013438687890bb6070c10e81e11a4501ae4f8806b006e00b404f812d176d01ae04f806b02a6055427d812916560bac4af8bb4813f01ac0ac815302aa027c31080f7029200dc27d8129165604e405a80b3038e06f20a4c15902a6027c3108a6282732cac533412d93e212ec033892a813f019c02689f101e2027c5f3812d02a6055427d812916560bac5f2850717f9027e0788067009a258c4f8815902a605540ab809f0e1a1c143cc8723027200dc27d812905a60bac0a48507196a33842f481a904d22e54634828f017e040c49c414982a6055401b84fb02520b4c4b1836313e205640ab8ccd194617a49a28b87014a099c68380bf04e609dc10b8d031fea072c4174139809a019c38887c712c627c4017843706f60e741c884bb1459027e0788067009a27c404f82eb079a2c5c67184fb025b4b1425d8036813f03c40338963009a27c40a98155013e00dc27d812916560b4c64f870d0f32099c0d48269268a28cc629828f19e2168c41781cd0325027e0788067009a258c4f887110fd6027c27d8b2b005e338c50a837e813f0e042bf8591013e116c57a40f380ce27c465184bb11a1027e4f88ce3097604b2035c09f01e62914079809f01e2019c02689f10b1a15fc0ac81550b2201ac5d88b6502be04e45db84c909760524388816908aa2ed43e385d1086e1b6c1c88a2312fa22c423884e30efd057e079806b1762027c4f8858d0afe054c2c88bb7099212ec0a48455176a10dc4e2414981e62ec44f884bb013e03c4033804d11220522035c0f3013e258c2c6857f06a216441ad81ab0292132427d806b041e116c1af406b806e)))) (q (q (ReplayFast.packedGroup 6 0x28141ac898f0ac215b42b58a07141a2804378831b0d1a1b742338509096215d2085c30d06220c4c085895288c31c6415dc427047d011e1898311061a254c085830d0622011c189895301ae0c44186834f08c2035402489dd008e23bc15d804b01e21514188830d069e128c95583710c3a1b2431989ff0c26282c50486f509ca11ac2398b1488c3012c1868311008e23bc189895301b2280c979808c87b315144fd8567131e0d6618c813e808f0d34023404b86260c441868953069a0bbc2c0853d0a7227fc1ac875f0e32012a023c0470225012e4a9804b13fd0eb63758a0c8097035c939804b0062011c4ee888b00e611b412380c886b30be403980d71116011c939410b89de13dc06b40d386220c3408280c114020c1c4fd83190626254c37a814d05de0d3c28d85710a5214b42918a0313fe281c2ae83d9067603c450284f309de23bc4fe80e9057e04f43b48a210ea61eac08580310072222c06980af13de090428c8a090d8a4ca2082c311060e0c344fd83190626254c1a1857b020a14b429189ff140e120423f847511162824500809b027e1dac40e84cf0be228341a0c6970dd5041622f8311060e0c3418989530dea05341a686ad020a28843d984d709ca0af615e8a04820b117c2c189fb06321bd40a6813f020a49843fc84e109ae27f45028121090a280404d888a820b27ec18c813f027a009422f80dd09261bd417782f900ae0044022870d11de209c272810508e620dc314867881bb1bd40a68a0309ba15d438e804501ad030606080dc81eb1a3436f843b0a15030618683110182281418989530a5203d42738a0281bb0c3418880c1140a0c4c4a9834d01ba276c06b40dd861a0c440608a050dea0d3419d8351140e159450680dd09ca0af64ed88ee81bb0c44183830d13f61a3418c831312a60534177834f01ba114436f89ff0be208fe50485d90c2503061888307061a27ec18c831312a61bd40a6834d069e135c11f8a21057a1ecc232846101810af61a7834d061a0c441898953060e27ec18c823f0ed21fb426b83430a52148c5018a0701ea15e427984ef11de27f407483830982191c3258a0d0d2e1ba207ac311061a0c4c4a98523140e146c07a80f0847f135c37a814d027e04f4048809b01d2222c47780d30062011c4fe846307060eb432287ff0a524dc450140dd829a214c42a92610eda1c6c17c813f08ce018c04880dc81eb0c44183830d13f60c642ad855f140a2834325823f0dc221543b6813d01ea03a44fc82c511dd08fe188830d069e17c43088a08829718cc33f40c193fe026650485d9265101164fd831902960d34177834f027a04fc0488111021a0d644ed858909a213dc5058a0513fa1bd407a89f90132222c02280d113ba018c15e82f90eba1d843b192930682153c33b823f1402191c32589ef129a283204cc6f5012227ec18c814b05de026423889ef0ff2498417c80c10f6a0af44ee8b2903161742320c4690ff2498417c806300e60376068888a81af035c47780d91405035e06e80d711e501ae240806a8c63196436e4473829e139438d442788e6109a316c62d0c56432c0f38e448c5b401470e81e11fa118ae0ee81db1ce5042e074810a8c3f063c0c889bb14a200de19680368bfb0d7c2cf81b101ee223a2fbc5c105fa145c17587cc8bdf2c9c07682e5069117a6920833b15a9175e23d8ac08ba30d3c1a18237039d164628382d911be123c3f2920b107e17f40e2458d898a0e6a124c6f704921eaa2c3c1db00262c722bfc5af2209155e24d8499216d14ae24b90be897f137c15f861f10111286139827b22691246139913c84630934118425984b2184222ac7d90e0111462a48461079110d621a80ad015e263221ac993015627ca20bc4d10b12053c06b80d9140e280c4fe8a090a8e13c437b85750ff6282c3b1875725261f2415f82f91662018c20b810b097e0eb2213c24b018d105e01880d501ae27f401c888a881f0d3c1aa828680670cb4019440787362bac2ae80f087a300bc2cd43c18b7e1baa1dfc1ef0442073a117c22f03be4efc05a439580be10dc3aa4037806e396a1adc03710150d5e01b878a86a300dc3f94349806e240219dc03710790c9601b896a864300dc5624189806e062218fc0370cbd0bee01b8416857300dc20742a5806e407a144c0370de50a0e01b904284f300dc4844271806e2d5211ec03714fd08be01b8450844700dc60c421f806e101a10bc03715e1084e01b8982842300dc58741ff806e07fa100c037130907c601b820083bf00dc50741cd806e088a0e5c0370dfd06f601b89d6835b00dc49741ab806e22ea0b4c0371251057e01b88c682b300dc49d4157806e1b5a0aac0371229054e01b86d4829300dc35a4139806e249a019c037006504b601b8288824300dc13c40f7806e09c2079c037257503c601b81f081db00dc090409f801e2ee204ac037072a20f41f34081881627aa038c259111901ae0408af280cf050c9cb404d81a20cec521403780e2258c0aa815900d61cfc0428169010e0fa4033804d0e221f5c01b80f305d62c5c27d83d5193d00de67b896302aa0564035873f010a05a40fa89f1012a00dc14b809f04e6309a01bc067009a01c4386879919ee27c4437826909760b4c34c8036813f258c0aa815900d61cfc0428169010e0fa40a9828f04c203b401b84fb0326) (ReplayFast.packedGroup 6 0x266188830d0096281c02285890b0602645058633094902662a58311060e0c344fd868d06360c4c4a985230dee011422f814d069a04144c7809910aa1c6c23984d70579026636e86df0c9619342f885f3140a27e450089ef01621aca025c0450b12160c02580978d861292025c0450af6160c02580970d96101428c4097808a15ec2c1851900960f7431b404b86220c340238a0b008a15ec2c1831312a60d341a189ff0a5a012c04b85190dd6283404c84e526e223ba04cc3c706260c44186895313fe14b437b80450b1215ec22f814d0132131c1c084451402154c2f8843e81330c44183830d13f60c6c189895313fe14b437b804508be0534323863707be28042a992b6812f1b24188830d141601142bd8343140a0eb426b86f7008a117c2c1831306220c344a9814d060e27ec18d810a80970c442ff80450af6160c36580970096178a04bc59f1511012e2dc8518808f01142c4834d012d011618683110626254c1a680450a52280c0238a0b09e2025a023c311060e0c340238a0d0626254c0228523140e14a4501833b0a5a27fc2b9856f0a360bbc1a7834301a6263c2b080f109de13cc4778099057e27f4502864b13f60c6c5988b19105a092c1209291111627bc93180ab0be208d450083990471011e188830d0626254c0228523140e0d0c2af8340808b0c441868343008a030c506804b06220c3406e8a0309a2030c506804713fa026c504846f008a03041898953029a0d0c07487b30fe203d450286eb06220c34342869714be281a07ac31306220c34090895281d30c4418680dd01862834022831312a60d0c3758697140e151c0a540dd86220c340618a0d008a0d0c1a080e881870c441868045018603c406e84f101ea282a06ec045018603c42688311061a011c4fe809b141211bc060831312a60c1c11f8a0b033e03742a8814a81bb17140a6834f06861c6c06e81511042222c30387f50be227bc500843512ea2b9411a423f89f2035a061c0c106220c3402389fd0626254c18389fb05de0d3c29e85390a6a27fc5018a0709b6030a0cfc311061a011c4fe84e1008a03041898953060e27ec177834f033e03c429e853513fe030c503419f86220c3407a830713f60c6c02389fd09c2026c504846f01820c4c4a9814d0b02042c0a5ca05024313b406b410b8aa2192c38d8855106e1b7433886850c3a1b2a07ac311061a011c4fe809b141211bc022853906a203c450284f30aa2192c58888ee81d30c44186804713fa026c504846f008a0c4c4a982ef069e0d4450284f3082e23ba063d15505b242ca061c469029a1a34228854b0c8228042ba80910ec61c741ac82f9131e01cc056888a81830c3418886f71412026e1a78610809703c436386ea808b0c44186804713fa0c4c4a9830713f60bbc1a7804513fe026c02586f1141a15b4060409b8af20c44186834d09b613845018a0b012f18cc341404b88d215140a686410aea024438e8359131e15842b6856b140e2834500868d079101161868311060e27ec18989530a8a011c4fe814d05de0d3c1f480451116012c4c78319012e215c04d80c30aea11bc11f40c3861a0c4418383130de22834060c55f0251026e2bc854506220c1c18689fb069a136c27084d51406282c502814b0ab615943238a07141a1a3436e409785de0d3c3b1871d05f20d64031809101a1012e2a2814d0ac215b42b58567140e28345008a050d1a1bc418d84630a9e135438d87a70ec6215416d82dd05f218c402c8265133a1ca43c84045861a0c4418389fb0626254c2a2804713fa05341a684710096011447784e3012e263c2b6856b0ace28345008a050de20e0c9de87fa812f15e42a285770632025c04d8a0101e6158c5068a050de203a438f4097827e1dac51087190f660cfc063404586260c441868953060e27ec02389fd069a012c2388545029a0d3c060898f008a025c06140c18af215142b0856d0ace0b145038a0d140a27e434686f10636135441d8630812f11c42bc85450aee053404d8045140228840798563141a281437884d50f65012e2bc8031007249cc477404786260c441868953060e0d34177804b008e222c08580f101ea0be4031807313fe025c018927301ae0dc425586c90855025e177830d06220c1c4fd831312a6053402580471116042c07880f505f2019403989ff012e15141a780c1141a15b44c78319027e030e230876a81830bbc1868311060e27ec1898953029a012c023888b021603c407a82f900ca01cc4ff80970a8a1bc406185610aba072c4c78a01140a287c06084671442282c3d984d309b2280c477863306a5030e177830d06220c1c4fd831312a6053402580471116042c07880f505f2019403989ff012e018c2a28a070d1a030c1ec8a050ace04a2061c311061a0d3c3fb819f0575025e008806301e215140618121131e15842b6856b0ace281c5068a01140a0c6c346809707b21fdc3f787a710aa0b6c3188b5e824303c42a283190136280409080f30aba28145068a070de21a341ec87f70fe21fbc38e87b310aa04f425a86dc87b314242858489078e2d6c50140f593f603c42a28759252228843f883d901ea263c18c809b027a280409080f30aba28145068a070d1a1b7425e850881eb15142b0856d0ad6281c5068a01063603d21ecc7590fe22884948876313f6254c2a2814d07b2)) (q (ReplayFast.packedGroup 6 0xcaa150c2a101e9084e239821285171654343820102d60a2a19bc9570dd5020e1e6851705d621ac3558083066d0f8e1cb859507360f9c0e583e2888301849bd443385b21abc20142bb855e0ed421782bb072d10be59a86a687b703a433543cf80c216421e5c0590b0d0e9602e93c0818713d406143a3801e2bda06bc0d712310256226809480cf15ec03343578b4e0d5a0f4c5b703d1031606292da80fb126403e439180c215621b6c05b15050ce600c8d04827f169c09f431d80ba4c6a17cc59f11090bde00d836c856314d434d4249802e2d2a0f4c61703d1091e33385650cc908ee0309250827f0d2c20e820713ee220c0229289018904361cc8ac9009d012624280490dd903ee129818e818b29444f58b3f0c7201142f24065817602d40328487272900c601187e309764a3c0188135020603ea035c5c1149d00f60928ad4806301ac018803c80cb0d649cb403d8206002c3f1928f004612ec07e87eb0e2203ec14785ad00461c8c49c80bd012602d478a4031814201ac01187eb00161c443f187c509761f843b887410fca200c9478723006200bc1c0842d166a0e441ce83a5074616b41be82bb0926040c070887701fa03ec09582f7051e06440c98195021a067c01e809300ca3a2c403834b010a075c0b180c5102e2ce475d40c588a63d542ae925f0ffa24ca050c053200d01ae03580531ff501ae01187eb00161c443f187c509761f843a08723005e01ac1c8839d0b5a16d41be837b09260fa4050810301c221dc062907b100e38ea062c26b00ca00f40ca89bb1f8e09cc82d40a18fd61c443f287d100b6017c1e784fd0a021f843a087e3251e040c070887701fa03ec17b831d027e28ac17c406b80461fac005871109761f8c9478723005e10b42d680a100b60f2c02f842f086616d408180fd01f60c7409f87670ed62884930871900d60e743bd803f048e0312035c1030fc21d041be837b0926038443b806d05620bdc29082f90ae61eac03580b51d9501ae11d81030fc21d043f288030fc61c8c01880bd090201ac01e80d503a2090c0cc8249069617547e240a18b5a008c3f5800b0e2212ec3f1928f0e46008c08180fd01f61554050833908820e8c233803e86730c741ed425187ee016c2839220846708cc1288339046d11be0da81af0586064a1d5c46f0e6a22941d5407f80fe10aa251c4a31b0911c623881db03ba3802267c1db03ce3b62263c01700324d02067c0cf009d12c613b84b08983130c07840cf81e213b406741df8932126c87f40cf81a2033c12d81de896b03ac88b827b1fc512c613990368957077474944a39bb607746d1448789020dea075c27301d5108e2c08589084511fe2ae850d088a03c223dc1e11681100e5e38266835b09d40f3922500262f720b4c159080610240d6816924d50af638887c70fae0af45cd447385460a8407644719be6078475c446d8816167c954888e88d70aec1cc4097812e0f921d6c05d1609041e1d6810700fb01f49064325a76a0f240d8865506be020429883248357168457281ab14750b9e17380ec88d301ac560848506f50436166810c88cb0d340fc80f488c7145456a40718d7e168c1bd843100e2177a230c6bf0e11117e00692f088a30ccc34f44438a3a149c2928b2484bf097c243443f9b72014c6ea4435a11e065c6ee4427a3e612648ea44178aae14ac87144058af6162426443dd880603c21ecc6170b6e173a1e4c4450d4d0ebe32a8217088e0d7a195c6670cca0cac1d743ad893209ec38743838812100c2258157239603c21b8c3b101e10d6623b848501690d4e22383e286a30e645638396869f00fc1a0c7230e85067e23d819e867f1c843a5433d8b2e00de0c88177031e00dc0ba431b80060b649a142ef806a0e7a172c5b121c90b6e1cd86a70bd10b1602f86fc857b0e4424483d68577158c1ad424b8ca6189a120c5a71a2108fe2de876e84730994104879309261c8c1be839d0ef5082613292f910ed07ae02e8b6883a3169c0bc817504d6065443b877b092607aa0cfc0af1805054658f93ad0aba104c447859f166a27ac277929f01e1053613a801303b62fea0a5c219275504861cb839908ea06f2085c5bd255d03d60e981d105ca0b7c07a4105a00209d48cb40f5844203b2074c39b15d603ca06ec251137d034e10787970411032623285f50c121f6c22140c38b1213ac1cc845a81834ab41268343046902c612880d0813710ec02f8b2281331b34188893c812f16541bf4073899e1cf4213404b960e1e141064047860603b4173820e808b0974446403986220c34189834d12a601142c480390222035a01cc311061a011401c8a0908fe120c2c485830a3d00e6188830d0096281c022803908ea28042a4847d13fa1204445831312a6148c37b85890af6117c2c1814d0686011c50584e10e36208426785f1141a025c375403986220c3418989530096281c291804508be0bbc1a189ff0132151c2a4854d140a28044c7847b08ee222c4fe807304960be419e875f01221c6455980c9007223ba04cc311061a27fc18989530096281c29186f7008a117c0a682ef008e282c082898f0132222c039809b05f24a5c502409986860c34188831312a601142bd86f70096281c04c8a0d029a121423d89fd1402138422886850dd5026e37b814d00e60be419e926101221fe456d84e511dd) (q (ReplayFast.packedGroup 6 0x364483404b8076168c2cf85950096075c0f3808d1c921ce404c404b8076168c2cf85a701ae00e402542e38076168c2cf85a7152a172c2e380d7154a0c44025c6cd00960b8c043922b019a082a23ccaa312da0364487443f81060e64256803b01e610bc21f90dd04e6005c01d85a3175a1fac99290ea887f0e5c1cc856304e6005c01d85a324561164111837907062eb43f585ab23f213548ec43e78afa11e41cb4083810600bc15683e71dfe00947bf43e7805e48ac8644083805e0f9c864922b1dfe017c041918687cf00ec2d193ba810709cc00b802f0b2e2eb441490c9232248ac041849911d64692079c273002e00ec2d1802f0b2a10fc07990cd235a48ac7818bad00be015c3f5918b1cea10348ca83e707c903ce13980170076169c2d1811501e648ac87b8bad09a61fac414825302764382079c43f04e6005c01d85a70b4604542cf859509ae017c02b842f09b218345d687eb105204ec8e680f31d2d136601d859523763a0c079c3e30896088c07944d784e6005c01d85a30b3e3c8476d860f175a1fac414813b1e1510fe01d85a3087e00ec2d385a3022a09cc00b8bad0fd620a426b84d304a604ec1568f97004a43849158f0a827712649928629095a0e641b983750275135e01790cd24563c0c15680251f05135601d85951de64c9427d84ad07ca0dcc1cc44d384e6005c0c9818f090f0a3c411443fa1ee00ec2d1922b1e420f4c7d840ef841203bc21f44678076167c72f443f887e00ec2cf802f088b0afc8ce443f8076167c01a801704e60afc52b8bad055a10fc3f5801f1bb6474c19b82ae857f09cc00b925718ce1dd41478a6e81e710340c483b306f103be10480ef04e6000c2228bad10521fac030803b0b3e00bc8df91b7230e2ba421780f3238d03be15f81dd01dd0afe02e803b0b3e00bc4d2919c81df09cc0018209088a2eb441487eb00ba2ffc523828f062a06440ca84670b56121c24c9325147a189c15f84d901de1e8a243c02f157e4642233c02f08ce3c2c9e7919488cf0a3c2cb8499264a28f431384ad0cb603bc33686671f65111602e84450076168c0178f17279e4682222c0610076168c8e1443f8076167c7cf40f38076165c2ca8499264a3bcc31484ad09f61ab41cc839b0d421aa41b983b306ea03cc08e8542884b017c1e9431b83ba0c6c5744303860604a2104c03b0b3e082484643e789f63bca104c03b0b46424401d8b9f04e6082483b83c907c6112c1119081084a1fac1f38ef3070613ec04b4209a10209cc01d8499084a1fac41483e7264a4afc3138f43095a425433682af149236541478208884b09cc00b85950ef2078c92b904687cf12643f58829264a189c327909287a700941564337895a4c92195c05700221c2a156c01715a10a861398bbd258d0986003870d0ee22efa117cd091de5069e9918ef282c301840e3411183ce2972069c5af217900ee01a802f0b2e16548a5803b05a6058485c910105b245cc7b991630542034c77a805d004a044424c82d1038e45c421f8b5102d6005c0088ff71cc606248ac81a704ca1e643c8821b10022d4a0d3c28f052e0ab4832416b804a0174302870b16be1fac3a28ba6822345bc52b85a51fee005c94a40d3806a44040b090b922c60a847b9802f22964f3c8ac806102d6075c069849922de16947fb801717f60bfc1478c2520c9034e01a8161217200bc8a593cf22b20184880803b0542458c7b982d922e60b4c2cb859505a2071c8b8843f156a2d4406980cb16760edc078812f0a22021c29e86a881a700d401d8161217244047b982a1005e452c9e7915900c2071c21f916305a245c45a88ab502d60b648b982d30b2e1654731801105fe41940d380d3069a0c4408886a9024a1444117840682d700d4017914b279e4564880816121720a848b1816b1cc6098430e8499094e0cac69a85c507ee07842128a168657056c0ed81151405098601a910102c242e41508f7300c2004417f906522de295c2d281e1189a3fda0b5c03502c242e4017914b279e4564030910100760a848b18f7305b245cc130849922de295c2ce85a525da3fdc8b8925702d61ddc941843e84c3458c7b982d122e22ad40e3843f08ba2d4417d816a838f4cb43a2887682d711740658b510df201420b0c03522da00ec169859503a600d4017914b0b2e071c77a91011ee60094150832b02c21ddc3ba870d2446017c02b826522b2398c147829b07c6112c041818922e20cdc261866a82c300940eb81671fee07d4731805716be0bfc83281d7051e09840c8819502d605847fb432b802e00447fb81f51cc5071e01a922b0b5e419201dc035007645641959065038e3bd491590b900c23dcc88082a1246e099c0ca87990f224a0c3b8843f258e06947fb41c7806a0cac832916d007645647b9802500be10ec0e3821522020a8413387930f321e5439887d50e1a482c05383d3002e00440f580bd07d23fdc73190b903ea0222195c035051716bc8b641c7806a00ec8ac805f22da16540a4819321720a3c10e8b49220100ee01a802f22964f3c77a916d0b2e16542d5910122e20a841338795241616bc0f59065217200ec0a48083038e0a2a150c27704e645bc2d28ff6807700d4017914b02a64f3c2ca83e3088a00ec8b6844b1fee165c0419101066e071c5d58273151617ac54741c7838e0a840c880f5059e) (ReplayFast.packedGroup 6 0x18542d1859b25361b8c34a84a9842e18ea248c49707f1120e02f8a7488ff12b441a42f5892a0bd223cc5d301931524064447187e6271a236c5a703e2164c96d412182422cfa233c2d900ba21c222cc47301da308c0c94451876a111e1cc842f098a0d6a166c3a10599110e1d082f6832f00340cb829717e50dd62d2867481270ef41ba403f812600fa027c4f309de013a21fc43d0876461a219c5af1bb90f660ed93a683d30f642b481e8838b01840e242c78cc60b1c33543f18b3e4a2406243e78b7224b21f1c483111d0c462cf85b905f206c418885e287bf16e442840af888e02ba122cb3f048a090427783c286230c4459743dd8aee15e425243cb80760dea1ddc43323610ebe57a80f716550d762d38986861b040c6e5430986ba1b4418692da841f103c184820e81ff4b6c45780fe87573e340818dd08727471c8df86af23850e3e20a8b3e867f1e9419f877a8713184c9cd873a86f3131426041cb86fe072c1be4375877603c21b9c03b06f900e601c86d286db0834583905e86cf10241ee434795ea11fc5954337803a0f2a196c32d22ca12648bb432d892e33f2193c4711bee133c755431f807603b45ae831e80e71e243c1872f101a01e403985d283ab0cb41938347068607540e743198342068c07643158342068c2d2831f050203b2104c05924220822189c40b08da06c41bf929f075e129214fc50705b20a7c16c85070f3a195c40d42f59a562e72171c6170d8618f216ec37d0a6e0dea16dce370b6616bc74c42cd892a0fc2074c0e90cc50ade24c931e853b006c3bc879b0e220e24923427984ea0c6a130ce8f0b563a2a11ec627062a0adc3d142238eee1e245808a5506d907e60fc85d084370c442ee8b06842313a426442098796295458041af88760874927413d8b2e16549a441178d8a1782086c03b081a4904403810d07c222e44fa83b1089a112c49280f0821b00ec10883df05b503f601d9241100e293c5c684ef015f113c078404b829200ec1cb858d02ae03c494f83e0807700ec2d3804b1e6200be01d85a7009600bc7f4403583c24eda017c02f006a00ec2d3804b20050136030850704361e243cc8aa1088100d601a804b0076169c80e4035807616540868149085e00d41f1844b0706045a01ac03b0b4e012c07e810d041210bc24c82770292404401a8fd700c2071c6c283b5055e01441cb84ad027a02bc92e4035809600ec2d380352456013498c81af1b09082601d80350096168c921410d8096043401d85a71cf5043601d85a7009640a207ec03b0096169c977404b81fa012c9e540fd809600ec2cf9131009600ec2d180fd226a44946d88017021a0aba0f2c10113b50436256810c81fb03f402590a903ba012c01d85a3226a3d9c89284a1241a12640f1c777036b1d1c43b40ef801a004c6a140e781de00ac07340ef81de3a740108d5081df009c01280ee835f017c0e3410d893209ec992814f0fc206543a092310f01013601d8595076a0abc1cb856308b2088c1bc840d009a04320a7c367199e4c9207ec0fd00964f42086c10d053905261d991ca827732cc7524101859a26e207ec0fd0096005c13d913300763d9c2ca81490b4e168c08a922b0b3e0f9c89291311dce00942d591370202017c02b911f1cb21194599823d033e0f8a080c70d0e22209c3f5813a81fb00ec02585a3226903ce0c9924d20ce0d1c1544099803a0982025c09902f6012a077c01d1ad5039e012801f1aa9026602580e7007600bc0778f7f1f26026499284ad055e03ca04cc01701ce09d404c85950fc21fac3b881e324ae3d5a079c03b0b4e168c077811501ce3e4c24c802f1efe09d40d78d71032e4b1c4f0877706ea48d419b839881df039c04c802f01e603bc8c840f381ce12a43c9928f052e00ac01d80f3083e06540cb80fd0f02375207ec03b020203f42568399055e0ecc08740f381ce0264077c4a90f2220043b887990e8e0a5c13a8017093225dc635838f12de0b44072862903ca2bbc29792d081cf00ec2d190910076168c051c5af23e5026604c80a30076167c8468f9f0076167c017919d052e005c6308977095a040c1578dda814700ec2cf91d28133028c01d404b841203bc02584670076167c02580992456439a04cc03b0096165407980e70792112c04c839906e60ecc08bc3e50163143c0784099806a00ec2cf85a309a60f24225822307ce12442d38115005e165c1c98099070610342048279129a02c40788ab909a2030c27686cb08a2013c51488b708f2172409482d304ce1e443b892c707562a445498967097e2412073c0f3029e00ec025859f022e039c6ed413d872604f20a7c03b076a0abc09ec0990ac64d6a08bc03b0096167c8df40f3809600ec1cb83b50b3e376c1f1803b0b3e46fc073cf1301b3017c06bc01d0559026601d859506f20e5c4fa851f171a080a041c3450369012e01d859f01060f9c0798273002e169c2d181150b2e165421f837307620ed41d98375021e012c08e811f022e036435480991532243c5458aab13522abc2e6868b17f6039c7d3409984e6180404c80d681b30c4c2a040d78dee09cc00b8911154a2a6c5468aad1356053c26f84430b960c642a6857517f61c74073813c81331bdc35685c7152a241c5428a971346110c0a784df0d160bd418c82dd0a9a203a025c47905c6012c2e485c712d2))))) (q (q (q (ReplayFast.packedGroup 6 0x76c0a64337843a0cda2a5c16d0a4d098e131901c8a5f00740dc42639382098c840449d8b7e1892131c49d00be098a24ec49d04c73c1c13182fb09c30724114906704aa096c0e781238246188224ec0d70a5d098e80e89c1210214bc86e826309c2154c0308e7f001a076c2a5814d0412007c24e455389c2018420e89eb092609cc0e38f9289c3003403091d30aa63e4a131c52f21ba01842b691d322c609cc13191db0c06475c2708f928adb1aec8b1456383b61d6a297c2fb1ba912767ce86031f31120616f81ce873309cc04c43558aca0e64029835522010e66892835580a214bc17d816d22b101462b2805105f64ecc8088a9f22b1014617d91b6809f013c02842af876a1274028848101a20d5412d93710f01033e1da82af019e0e5a0f2c3b5073210bc02881e5273d05360098c4f02990bee2b282fa852b0a541fa45218d221f4a17dc16d05f5033e2b183510b12033a17dc4f502da0bea243c5ab21d10bee2b4803b0a4e0bec6888ff685f7121c0308f73002e1d6c0eb81db03ba398c8b582fb17b23bd42909172890f34447fb90b91ee619bc00b827322da45cc283809b1dea07242438b388ad305b48b144ed975a20a20a1c4c107e902d61cd80b50286227a067c4ed0b02033a2b2c03b0575158695082668abf061c0c28b488ab715348e2422384461f5440a44f58516419200ac01b002a385a1a2c4f5058e0d14341432f80c2016c72141d59c36016c7f940bb8c4a07542ca822903922ce4688924d0552304c1978a250176175c059432184e60c820e8c1d703a1156602c854a823715345a791ea811f046c04744e1893613822abd18522f209e48c145558b722762264d1c50992007c6f0455399a6058a2a8c5ab22e10d161a286ea82030404939452d910614b44fb454f8bb61e645504467802e119a2a6c5ab2381152e0ed8c25051e4e9a115c22b1f15152616c878e844b45742d5915e810708940c8808327310e3e1d8838e8a8b00640058dbc883f005c20f4509802e14222a1c5af1af10c8613b8fc8828f051c3598343064115067dd80131c5d12de2d984b68a7f005c9a5400f8a7e006c0078d7c8a7f3f840068daa8a7b002c00b8d528a73002c0088d3c8a6f002c6c5437782ee0ddc0bc453582ee27940bc4531803e1322297c5a7057514b61648a13050d070e3cc878905b2070c13381d711d9119e13984c481c304ac070416383ba058a1b1c01d08cd03fe2d380fe85e7016c17941df86c6077a223c03b088d0ebe1d7837a8623102c188406580760192295c01517a90e2e000838a885710ac79743138b3e0c4a184c53d061101fe29f807e818715e406143e788160f9a230c5b708c108e601d8bd881a7056c06941078932041a017c02f047114a602e93c88a4f45c42d5916c8a4b007425c43c5878a3d6a291c04501f5148616c80250905147e2d591fc8a1b14346ac80251ad9143600e801f1d3d112622486a6883f002c6be40d381a62864275841f036e143220fc5af21d2005c20f450d8b661432038c5b700e11476030805b1c91146e2d990ec8a3316d497a41df83be125c895451380b6382a27cc02100b63b92278c27509e1107e03084f88303061c0c0841e8a1b16bc87491f50a1700ec33744f984e60bfa069c0d3270913de30c8a6886cb00647f841fba1c216b486340d39382269c2da81fb079a103417e80d3089a0576029914a81a707ec1e6840d0e6e034c02980170afe3bd41b2815d03ba3dd2275c17b27a1034e0bd81fb09d60f34206805301a513ae1e684110a2e1cdc2de82eb0f0a25043ee445781ee201a0a5c1e1029507ee0fd89a68857014c79541fb8b6a0f3421581fb0816086c775862d08ae4f4c02c80131dd62cf466d919e88af07ec775821b219110ae2da81fb05fa11349e9801303f60bf4226821b00a642cc8a781db00b2336c7b8436d885615dc22d41fb8b6a07ea10dc517079a0bac3c2886b043617dc19a86a483f707ec27281fb08ae13dc1e6840b08120db427584f90c4605742d78e1489d70f34205840906da139431690c900b21ef47508cdb1e05115e0fd83cd081610241b6845709cb0f3417e844b02ae11d4235c03b08d5115e72a862d002613aa1b6c517079a1e14435894108ad07ee2de817b0a160bf41e6851700a6452c22581fb01a6005c77a805d004e05743868e0d1eee1e2427241fb85d61e14435836d181207ec45b81288a17014c2bf4457843617da1b6d05f03a6093411b834306d90d1e22b83468a1300440058d3e868f0d9c1a34501892e13f626084b289731c343cc82750972489227cc5af1c990d4e2d991f881fb10341a980fc89ef004c9e944f19702059a275d0a306ca3b82049c0930795139e24c860322a113960ed814a89c73a9c8b144578896144c9354071883a01c20eac1c9167208a416180f305520cbc22b81d482c71ddc3c4816314aa0e42267c2d9001a133a270c27b038d137e00f8c7e89bb12f42fc44db80c20afa26cc21507210e361c685f8857b0e8415e44d7803a017c63f44d584ea003404c44d383ae4eda17dcb51156a0bec22e44d186f20cc2267c01f0905132616c848380c22fbc9c985da888309d42418bc284c7006c16c84c9051e098c3c887950ee2482c0b28a55088113260c88193032a08544a5923f0881131614d802516bd13063bc879b24a50fb61f68628897f) (ReplayFast.packedGroup 6 0x13dc079825305ba085427b806108921c343c481c103ae4a241f4841d15ba4e5421680b4821f3bac03582dd00160184224870b0e8a043c798810326ae40b455a83710926085c68e902a821f0184005870d0f1211241c4820d1e62040c9ab8e23204e40b409b81e1089e05242fa810f11ed07be775901083ab126468e40d180b24d5a04ac215016d01ae131900e809f03440358cb106aa1704027836501a201ac65883550b82165c027c04f076a0f2404a837281271034595850f0a2a024a035c06b0137002c6c2406b996201ac068809b1fce3fbc15781d51fc2125c1fc8feb1e123ee20eacfb91afa3f9c0f78f091c323fac794801f04a1026e0358cb101a2026c97781d504c640bc13883391afe354c24b843b00be237a19cc50709ae3ada138c26304523c2459c828f20ce0efc16982690f321f047fb8833204d075613183c702da3ff40ea8d7f085603e628384de813701ac65880d101f24bbc131902f0a0e07bc1388d53013635a2138c2630a0e2b6475b41ef845202ec8338371088e0efc0f7927f15ad03e6977902f1b0a098c2838ad91d6e098c11481c908922b0405b842d1c46141c16e835e80d701ac07c901101a24bbc2e0862502a609c45d58215033e10b419c827d06cb3f9c0298fe086731704138815317260884312818908ca160406189f50c5e1b4431f832b0c3616a42cd432b88e6130c334427d82da3abc6bf8e1b035f00742be40f980d603440d79010807f00fc07c41af8792055422581570a1e03c40a48e7a82af112c1e48b2b02ae11aa080c215085a15f2035cb091ffe01ac584900100a63fc2035c0d11612360480081011d624cac0d7851500d609f470e406b80d62cd422d427d96123ac499581af09f6170419592331de640242d1882f271906be595926b07d210342168e1d00ae4edc2ba846282032c242bf8d2681a32c24068833904fa107c29f85910a12040413185070b1e0d9416c83cf103e124c29b8371035e14f21b8c03b06fa2f849468ab506e10d960058d7a86730f1c1aa8fe3201a40047e8850705b20f3c249849709323fc480485a306fe3cb41f4881f243a148480542af9fce3fbc6be8b611d5909f619c82af01a23ee413e85610a86098c03085070b2631fa19cc2af01a20ce47e78fe71fde35f4030850718fe007c79443399fae034481782d909060b766c2801f1e610abe0688b091fc63f446928b09201a36042988f2c81a32c24068833905ba0abc801804f0b2e00647f043399ffe0d540058d8285bb0abc16e8365098e1134065839b072e02d42c684e9076e0a9216ec2af00760aec80142af8a7e1424086810180163602068cb09067204041d6404f87920ed40868373079600ec02782af01a20b7412d84f30f010eb67ff8fd31fca3acc80d83550a9200746c14101961204048018fe91fae40bc7fb901d1d6e0eb438983f482032c242478565021a04047f48fd71d6e361400e854882033f7c75f8d8d1c56157410e801d069e0404231448f9fc640347e88eb10a9200947964339891e4044658844d07360e5c256839d0672165e0b68ff686733f9c7f08339092e2992247c48f25dd164e010801f1e4d15862d78fb6891f4044584848f0b322764801448f80762c248178593021a0e1c92088071fc640047968fd10926084416c8c3f201608b437586630cd619b414792990f3248d424784fb15aa2cd410b9009096a15822c9c03b200611341e482bb0736019c025889e8b23002c6c6458f801635a22c3c5a324d908ce2e08b1f03fa104c51d8233011515fe2e0862481bb10741a581fd14760374044435f80b60024928431186be195418883e308b515f602b84628953168c30a867b095115d610a81d7117915c610a8bf48abb017402c8df2894716e4571446380121fa2227c3f700222b72212c05926790d3e02c8011069d0f5624c8ee8870f113c231434fa49204da17dc3130bf90ac634188310af22faa09dcae5275a104c51d8b1f03fa0ac42c74101885a0d7c81a400387aa04ec030805b00be001400180d9029210940808ab5089203c4139860b1c923d5c20d812f020600ec223837f010e0e7424980bd069e21da080c0d905f6052408082631dae3a946ff8273020610bc28583231e3603c4283858d0aba24341608386884b018402f82fb1ac2182c6d1413b884a03641ea814902760ab400f8449156a03c43058f570eb6075c0ed85751c2504ee17d82ad003a04ea191c41b0645109606c82fb07aa05242128ab5089203c43058da30eb6076c0eb84a31a9610642b84575883615c6097808c884b35842128d708adb35840128d7087ab0f5413184c920ca3d0c139849707ea1d2443b44c982da1324030805f0a473bd430590b88993098c54f83d509920f540068ad08993007c7b943d585f6098c6dc8a9f1b29046e9ac83d481b30a142fd856d001a046c1e382fb0a4603642b890ed23fa13247d245238236152c06c857121da01843ad81d703b607748f78e8f0b3e10741a58523251115c605d8c0681b303642b6411b823617ea14fc1db2685046e08d856d01b216ac1318571053e47da08dc5fb04e615b4006854b04c60f1c5d687eb105215bc2d5811b23e515ce00e8208823716ac2d186030772046a125c05f003a14bc5af931f104e092a2b8d0e901763c522b7c49917164c922b6c2fb0915154e28384d6829b)) (q (ReplayFast.packedGroup 6 0x14c09381418b5a16c48bf4127807616f494280fd0b5a16c474c82dd1f6504960308c6302c5048e5ec865081f32c247f140e384ea3132063c4a102cd02ee01d928480ff09d45d687b880d30f9c12c82f8807b00f4892803d00fe01a411481530c1601aa034c03d00d202ec2718555224a098c0b69156817700f40fd803d09e602ec06380e30a7902ee01e848f007a01a427980bb01c6016416c850319ca45241388e6f04e6128c58f9197094e04540938a8681c7123c16c9237032a0a8205dc03d0a7901a601e807f00d202ea063c061236d02ee284912480ff00f4026cce5232100f601e804d276a0d54114924d03923c2406380531fee14fc03f822d0176038c7af90fd220636ac00f82511ca63efc076825b02460efa071c0530c163fda05dc60b221501fe05d804d818e00f4029807f06aa14fc0718125009a3d7c85090fd01f236aa026c053024a05ec2318053009a4562092c35522c2430c8858f791b7e01841fc40e381e63fe203fc0c7007a014c2aa844d1c120e5c25684e9073a45cc7fb807f156a038c15284c705aa44042ac92771cc9038e1ac847d016b04941f0407f80a600f40638ff7089a0e5c70484e9095a05044ec85990aaa00ec17480b5099642e405584850aee145465583e100fe04a41768301069a0c1c1548643032206540a780e3055d053e0a7910681c716ac2ab40c7807a00ec15d84e1018e00f418180e30a0e05ec001803b0576107c12480612151092663f8f67003e36c2071c303018e00f4034855b00d2447c03490d700d200ec15d82d9002e05242248ab501e209cc1e7826706e2106c3cc87910926127c3a3877104920eac0714303818e00f4034803b057603cc80a8fdb1e6a36242838061003e002c63f429fa022071e0798fed1fb640e479a8d8900c24d5a063c03d00d205ec81791c7000644e2054c0d90f9501a6224844d1c1202a41cb804b09d24daa01ec069222232c4305803c80d332c401e860b25c500f601e8053038e0c4c18190fb00a642cc8a3806122aa141c06382732686099c14f81d70f3239843ea84cf00d24872181c0532172014c880838500c20e1c16c8302870f3e9c00b83b6870b014c8ac4313838e014c5848ff0838f0c4c8648313038e00f4658911105b20e14030850704e6046e01d826724721e6424987d502350e1616c803b1ef6005c93b827323120a7c1338e6d0f3210743a3837f092621dc0728dc102564f12189c365038e00f4658831300de12ec016911f00c2141c5614313807a0b640b780610607141c00b827304ce1e643ea92350e1a0e341eb41c7807a32c4181911b21a6463c030803b1f0a09cc2b18e79057e46ac20e837f0926071c6e4845d03ae1d6a181c845007a32c44208fa7005a16b48e8825780c20ab201ec57f007a082e1b290c8807b0e246588385007a014c29b805300760b641058f7124ee09cc8a68267163e16e43cc84fb246a207c7799153105e4542105c2d900a6082c58f841309f6047c046801703ae16b47bb8a6d11e1082e02985ad055d00f61c4803b100e4904277840d06260e1c01e89d1094a023404385830a1e095c152820b015a0c0a01ec3870076201c92084ef093e085c057803d06b10e160298523070a0e241898cb1076a46ac0ee91b1007603f42cc8807070e08442d58c6b236a0a3c11688728713014c1c490b919620e24189836504b90e2665880530712120c2ae84df2201120e1c48cb10626120c2a48e5524ee39ca2a4c5ad0a99120e241854905ba137c88a42dd80260b72241c5ad04b90e266588483071239e2241c05903b615842d684828ac3076c02c875b223515769758e608a9b397493b8e928a933da493b8fa889071d6c8a143cb89060f2a2a1d0a704c6435229eccdf233514de88285ad21f514c685685ad2145148e8aa85ad230114862d890c08a13098c8db406b80d63f9a281c27d232113ce584900089bf004c2ac44cfa166451c8aa8f71099e36da247d2cf221d0a6600f81030531120e13186b6853f016414f40f980c203e2231c4c92169116e0bd842b8006435a1fcc01f05590f3e13982d904ce488c7c383cf0ab2351a1e7cf1126590b5604882d50a4642821e5cc9523750ede01688f10e22141c3f585ad1386125c8c043b58b5a47da1d6c54d0a050e262d68e9a86fb008c0168d7686cb16b4874435f863a05fe0bf919e8673007c104431d8b5a16c48fa427d8b5a09f216ec02d04110abe8c090bd24ee45d213ec5b123c509c6887919b218e49dc8c9425da34a43248ce92772221094e2c185890949043e1408642815311342b2810d00c9013e658804f0b2e3fa2027c04f0aca32c2027cfe904a632c4027825d04e202a429f82631d6e017c21d8785042a09f452d810f003a35fc5908d86821f017c0878262815332c41388263009e09741298eb71b0a002c00e843b00be16fc3b784d70e221c1427d87d70e620bac3c28cc5042a0fa40548135025200ec1e5837f0766274212ecfd704a609c46c2800b055d03ee07d825d13a90abe0308eb7087614bc10e801d0f1215f43828add063a1cc41f481d70ce602f40448e2284e309c42cb8cb084e332c402784e52021094e02782530b7e18949774253a5de03ce7f48cb1009e03cc6c28fd70a7e3bac0358eeb20220184798801f021f1c441fa8ff681e736147eb804f196207bc005803b021e) (q (ReplayFast.packedGroup 6 0x2062dc859f0816020417c863707bd01261928dda8037159400d8013001a012200dc10d00363a2c0868e49079204340aa844b0b563a3c038c157029202c2024c10d1a95006e02b83990036368c2e080a50915006e0f38ddf04ea15b452e400f801e006c7f4400f801e006c888400f80363b9c00786030036012403883eb21fd01c600d804900d7014c8804049819a15940078603003644c40ee8db11ece44cc00683a4801f006c773801b224a01241e383550036033403580710a1a0f1c1aa800f0372058c11c913080e301ac02480cd003613dc038800d0a5e058c8984071878e0d546d8406b8092006c0668071078e0d5400780eb228a44240358db481d70f1c1aa800f00c2041400e852f0c0a209c3f587c301d6077c98f933905ed03ae883827b0add01c6024801b019a01c42cf80eb083a0dfc249913700c20414006801d263e12f45b64105878e0d544ca40eb878e0d54071c0ef1b6215cc72c4071903248bc89b404980363b9c024801b04721f2a035c01d16250126066805d003601241aa91231b5a07ec89040498092272c27285a880931f2c00dc01b00d6400a00dc06b1dfe006c03580cd00ba01240388f7d232a005c233852901c501c602e820d02d601c4082404980ba01247be9197004a496c23381dd01c7466411c91928093017409280eb041a05ac071834b083a0ef44f584a513a20f74288808d010e075c0249343031e0b4c604812881c7038c738416b8392009409ac05d0559049602e8125232e13546e1412581d6468400b849902d63dfa082ce710026082401286031f0610fc8c382232339038e0ed801300ba038c8d0401b80d603342de801b1d6204140b08124820b37f402c812505f60afc780401b80d6400c2de803b255e033403581350b7a05840ae805d020a006c8a4413580d603340e385bd00764a140f1813500ba04162de803b250a04148cc84c51ef9078e09a805d00a645448a98275098a3dc20e3c5fd00d6033400b862b00ba03ac62641c58c0a1ee205fc0bf008104d600d80131cc103860ca85708137102c1e6406b80d63adc0bd81e3038d01ae06681e303de01ac02e8051036e3614041801d051e4044027809b1e6a1c3400384d702064bf414c81c50e8213ec244813505a6038409441fb88be08740ee92fe83df078c028805d01ae049a0f1c03b139613942a541c780063c120e2c7990f1227a40e2412781f2372a041c083032503ce6d780531b55033606690a9019a142c3e540cd81e6400c0b68ff71fae00ec3378bf700760aec04d803b0cde139406640f381e6049c86441618076293c206845707c9049e093814f82da42e2093c4e508b5049677e80531de1048e8a58053232103ce079803b0cde05fa079c03b0cde152c01d866f01b2156c1e48155068e0ecc23540cd8b7e1dbc066827720550336808902d00a201ac2df876f2056361424c824a8167161423040a9804a007c6ae404da44628fa01ec03d00de08e401e804d1dd60f2c02980cd007a0134037817b016602a427b84c9220102a602680cd015202ce01e804d1dd601bc05984f722b10336029803d00de17140668d3517b10336026803d019a3bac1aa849d038d01be079803d009a3bac03791b904c6449a037c04d007a3bac03780f300aa455c13190fe81e7013401e806f1dd61274079812300a642ec7ba805322b601841aa910307f236ea091c06f007a013424e8053024a3bac079838502f6048a092c03d009a3bac03780f3070a0d5403080530a7e03e40b18f5f250636aa091c003214103e60bd800281e701bc0298ff6819b01340f7803c816700f40268eeb0ab501be01e804d093a3bac03780b3019a098c1aa8543224e36bc030800d02c6334c7b240cd80de00f40268eeb236d02ce037803d009a3bac035406f809a00f424e817b00de02cc00190a9007a013424e806f02f602cc00191310166018401e804d093a01bc079817b000600ec15d80cd01de058c6d88cd31ecd03360ee804d0892052455a80f105760dc420d849f13a2107c06380870ee6033490584d920cd02ce026803d1dd6447c01e804d093a3bac86b803d009a12740378eeb01e646fc026803b057600f47758dcb009a00ec15d803d093a3bac7c380b306e209cc92b849303c503ce026803d093a01bc77580a90ab502ce6e590d71cfa3e1c006833880df3fa40268449007a3bac028806f01662ad40a4837101e2124c24f804f096240547ed8d8902c23cd2037c04d00de085401e8eeb00a2013c8188fdb1b12389479a801f069d02ce01e804d1dd60144026803d1dd60a7a037c03d009a3bac028818f03260a3c237825b016604d40798f35202a3f6c6c480610531013601e849d009a049c29881272222049c037803d0076048a037c12701f2053c03780170b5a448c092913a829f00f401d85bd250a1942093c20b007a32c4093814f03f50836029803b1ee209cc1068bd922a6139c168420d857e45320fdc03b03f62f640bf41fba30e018422241c99ef6136c7c0414f824e32c40a7803b007a2f640e4802d04ae0eb20e4c03d00762f641fd414f824e32c40a785ad1f16018415f8f9e829f16b401682572381049e0298127029e0bec8a5414f824e014c8a58127007600f42de9285196203f4106862d047e133400b84b5022a2fec6268a050cb6016473b4127807a32c401d85bd250a) (ReplayFast.packedGroup 6 0x104406690df2176369406b82cd21e902ee1e683e905fa10b42de821b04ea00a405d80e10746015c723828d1c15038601480e11c8502ee6cf8da11a824c1c3dc409984ea369404c8e4a80ff0f3417e85170b7a2b841c085c50176104406680d705ca01fc29040d78b7a4a145cb813c8177171428b85bd15c20f3406b82fc80e30f341f48039000601c402e810101761cdc8bb83a31bcd02ee02e80bb128a0e8c73440bb8b7a16c405d8dee8203000c01c807103ba017401492b881af0e041b64071879a0fa406b80710e6e086c6d390bf1c9e015c1d1407180e2033487940d78b8a01c487580cd879a104417e85170b7a1bbc17589410da61f32038c3cd07d2086c06b8da6809b3b7478f831b1e4900e6066804d000601c41c080390622040413a8f1b06363c4a080cf1f1e4a2fe418d4039836e008c2de8517079a06c4204840d064e3c5c13a84f11d4600e416986a90b62186470340cd809a0174001807100460e043868777019a0c44080827506c6059c0ee91f0820301743868799254e481407cc2d9147d038e386877724ad033602e80230e1a1ddc2d68517079a06c41f4840d128a033413a84ab02cd03361e6840d1d2d01360418003070201c406683110046038c68a804d007e437a026c00300e2038c68a90dd0046013413a80eb1cfd038e001838100e20334188802301c603e401f90e68133015c04c403f84ea013401f85ad0f6103e6071800300e2033407c804d0036211207cc003004609d407580cd01de006c72840ef800638cc41485ad07aa3a6a075c057265d038e68a8002819b16f428b83cd03621024206821b019a3b7476c8df7064e09d40d6803905a61aa42d886191dbd038602b81af16be038490940cd8a2e06c41e683e9081a16b406640d79c9e436c87940718702035c071831100e235946b182791acd01c602e802914ea1ddc3cc807104ea48940b382d903ba37a2038cdf100e2379a071c0d7036e145c1e681b1081a038c6b283271a7609d402c8c4c81c70174014851703620f3420685ad1bd609d4751920f03ba353206bcd6101ae00a40718da11bb2170402680dd1a91038e07185fd009a369c6d2801b1b51038e01485ad01c6001c385877124462f346f540e380ae353a06ec0570971035e28b83cd0362103410d8da71aae36946a082750052015c08840bf817e44ca067c4950885033687890db1c99030e01491cd22fa47846f58437057902fe2d680028163008c6a84083975e000e001804f2051003e0a480f08007000c00791108103014c87d400f8006003c77f401b84e6005c27683d4801f006c001800f230e464400b850724e21f540dd82c51f05003e00780032349006e00d8003001e0204091815104b9020600d8003009a005c8c885c10a02452a038c2d903ba4e0a028c6af04ea126c535840310520b4c3bc8c44809b17040b0401b8036000c00791a509be39c200dc01b0006464201fc70d241e1e6449f401b800605740078003234a17f473890c90b8200ec1d783e9233a004c0f3817f014a468413a8a528007000c7738003224a000c026801b007e014402e8071001a007404040718036000c026803f00a20d5402e8dad083e1434643405180a2449201fc003224a000c026801b00a600fc8928071003a0d54077805d0103321c88f407186aa03bc6a1850d041100fe88080e3007e1f2a026c04d00063b9a026c04d00064492026c003003601341aa8003010236cc006807081030d546d8800d16c2447a038c0710aa6448a038c3551b650136892804d00a30434035404d80a60134880803f019d01366d88e59016242a200dc00f2272000e00780030036013407c8f0500a205b402c80811bfd01460b680fb05b206dc0288083051e2d5c1ec80710103043477a4071864e02046fd4051980e00fc77a404d8036003c78d401b8006003c00d807105b20174026800d003a117c2a7404d81f2006c02680511b9d01c6028805d01f2035c6e9404d8036000c007821d00a201740db80f901060a3c35191c68037000c007801b02da0174026807105b203ec05f803f018616e4251917d04ea05349a18e6703ae00ec3e740c3836e0aba05fc527021a033a038c1b701060a3c16c805d04d22d5c3cc81dd08be37942fe8dbc809b03ec02e918101020afc901401b82da006c16c81eb009a1e1a00dc01b0a3e45cc01fcb51021a079200dcde322e60cdc0868e908007000c00d80f91e09006e0b6801b1db63bdc1e48155089601c4603401b9dea3b5c1e48155089616ac0388f18800700fc00d800280930074024400382da05ec0019158807f006c01f814e8093015c05f403f8036003c01f80c3009100fe01f80c382da015c1e98f7281630074066404982da05540a98b9304421704733818908ca030c1958526807f05b40aa8153172608842e085511cc6062423280c30655006e00d8509003605ec01f842b00a2049c0bd80030092015c8df80dd1cf9012626a855b237e1e7c8e1403f803601440078049003a00340bd8003016203ac06b8f87085e0c8c8e3855b061a0524223837904e60e745d6882907aa470c30a83db051e09943c98723251e00fa075c17b000639f2058c00d00ae0e62024c051024d006e007801b0aca02c402440cd82a604040aa40b181f6020487380fb010204340a98155042a10b40d78e88809303ec04080491b49)))) (q (q (ReplayFast.packedGroup 6 0x6e8cb807f1bb1001e58d807701d603942d0800713960a12003c7150aaa13ac2d7817b003613d47458f1523e60064013800681d716d42d7807701ca1c5428c91ad024e39d413b805905fe3e0a072c07702f603ac072859515fe27644e08b9100320a52072c0eb09d605b407240eb82f6059403b80e501d605ec08684f481d703940bd828509ea114409140e58b6a13ac2d780770d26469c8ca91ad1396126413b83ba80ef01dc58d40a3a1fa014c88e407782f64ecc07584eb014609dc03085af1bba002c17f8fa0800f016400387410e1a1e643c48277093633d497080e5030601dc9d5417d80b20d3c0c18b5e819307841fb8061000e1c1c56e880d24161f442e980c9026d05be03085b5004203bc3eb881300c20044003872907ee07841a7844f08f611e490e412382ae103c107812282d71b9441841658b4e13d20b1cb3508a50586202821106b5057602984f48037169c205801b06fe21240624157a5b626ec12a937f069a06ca0a9cdd700420bcc74141518e8a1c8c0e8414d8b4e14d4185813c82970f744f6837e827b22d445b837e827706d4413413587da4d4a093c0111ce9049661a884b2705048e9b48a50822b144c7a941118a0e3bca06dc44d009501d62268a71016e0ccc118406d8832127c1bf404380b24924021917b02964602021c05905b203642ed821922e90106010805905b201040d485db04323e5a020c02100b21c443f58a61092e12342a380070e8201b43e1870d10861e6416c9299008213fc13393830d1e0a4c14883a7075209bc0ec87b48083016416c8c3500b21c343cc89a10e460b6494c85db270605f4021804101b601d41b4407383c2036402c8b0d00e5043e0f68175049e073a082c70b0e0e0b640df410180c20b642af82d900c22fbc0c185da81fb03f402e80591bf503f672180571da503e60ff817481df008444c40eb86aa2bfa070c05900c23842007c449156a003a064c0c92439036616c842481af1f5491a921d12ca4afa067d3b71bbd03364a88682818716bc0ac815f07d237742698e8a817f377c74680bb80120942024c009009102a62d2810e814b160c19140a18af212a200ac0150a81012e1e4804a805b00b4054409f81fa058204cc15b01b1024e14285fa810701c47e0406f80de000a03fc3c706a901f60ad800280e300f40014069a43e3312028c5bb0b3e107457281fd06fe02342f3853b060a1b3a027c507034d01360278f3480370be41f180688007000c58480170036000c01fc0a119c9006e05f8003175e000c00d805f00520ab200dc0830036000c01f816f0052024c02882ac807f000c01f85fd009a29d4938403f807e3394001403f800605bc0018029055a015c02e8e4900061704038821b000600a41568057007e16b40778e96807f00a401f8e9480e3029418e401b802e006a028c05d06c9006e05f80830006006c01481348073167428b82fd17b207a200dc00300720d94001801b00a23394014805f086e16b4928850723ed01462df861707a100e6001816f00060d9400d80030b6216b42e091f5007620ba00dc0830006006c01c802900e2014402f85ad018501c68e191b702f616b48ae809f1b9d00e601c805d000600a400d8a750f3201c413a9225241e16b416c81dd0882471c8e4859f17b20eb2038c039000600a402e8a750036470c21b823b00e2475c28391fa80e316b42d88163007647fc5ec91f8807300e4001802900a2006c0b7800280a306e4972404d80ae39f201cc003003600e4875802910d6075c8e1805f257100e68e18d211f4616b425d8395240d006e01c800300360144038817b009a3bd45e48495013e359c16c92250f362e6a026cd651df2008c5fc8f0d036e013414e85b916b212ca038c051079a0fa42de807104ea01f403f8d5f00460e8414e87c3159501fe13a84950f720e2c14e407d8b7a145c57083cd05fa0e046ad80231d4637ec39b841101ae3432038c3cd07d216f428b8ae105fa0e046b28ef9074601647028737082216c406b8f2280a305ec02885c1175238cc77a87b91791014676a8d571dba027c769401b8072000c038807f0036017453a87990b5a489416c918105ea479200dc07f00e200e40018099003605ec03e90dd027616b48ee805123c901f61c08439092a027c4e78da916f62e6c13a87790f36491c0b29225261a090c17882d70566067200dc003007233bc001803900e201fc04c8db900c609d41e383810176273c8618c73003642ec2098b1f09f6045420b84a724721c3c54a807d045e0bc416b86b10802066c0cc8454817738cc09d916b105216b41ea9180813305ec04c80bb013e03342e090dc819b05ec04f90dd00521c9c25c409f874209d40678495013e0b3441587c30f7e12bc3cd8805244a08f498640bb805203346d080bb1a91033621c8d4100ae0bd204cc0eb019a16e42e08098819b00a4066827501f2038421e90bc81f300a425c805725d503ae13a802901d64baa066cd451b3e02ee02b85c1097101fe03f805d00e2000c01c8a750f3232dc02980f923cd01fe0018d21000600e465b85ad21ee170428040718072000c1c085bd0a2e0bf41e68ae107d201c403f80bb0e6e104406b805d04ea00a490781dd0b620cb499f9178817709d42de80291d4600ec94285b11cd60714743407f8a2e16f457083cd05fa0e0403f80bb0e6e) (ReplayFast.packedGroup 6 0x5d40bb8171006502e60a281288163000c30f81a10346048402282cb076211b40f885990b760fc411a841909a20ba2047c5b7000616849428c068117068c2db85a1063207c408b4089897a0a6c3a6408180b2002400f810480ff00b40588ea080fb06940bb407783460b040b9407580160ada034c12100e1017e2d2827f062a03e2023cb2702be017c023834880bf169c33781a3067a0aaa02ec20105c20b9a02bc0710b423442015c5a70055014613f81f114a24b6c14083188087034c003403d80c2070c28380d680572cdc96d40058036411c84680730056001401e8d9500863d1c00f80e300ba018476580db20f5010e039802b000a36540ee803d00862ad406d844906e2085c9d980c700c21ddc027ccd31e85010e0ee8043007b00346ca4005803601cc015930f007a00147a3801f01c601740308ecb00a241ea002c073003600ac01e815b009e014403f8057000a007c79f8b211e79015e0ad807f261e015c63d93b280af077483080612571014655a8e09089a130c1cb82a5043e12141ac83e100ea023a027d30f03ba010e0738021172100f66c980531b1d00ae1aa810d0055008602e93768037006c03e815b0079006e9e88015a11e056c039804300d21e7c2dd801506aa01fc01084f700a2005c02b801b1b2235546cc8d9d0f7610ec02740578f3e13dc02880170b3e056c03f85bb001e106402b93b3212a141c083405780fe41f484f8d991c7a141c02d8c7f003e3d22010c07300d200540ad807f09ea16ec0a1401b80364ecc5c8805f0a49006e0408ecc802b056c039804300d21e7c2dd93b500420c9400a88a100ae01dc27e801a80af2d4415c81548037056c00a8057003501de7628d93210e38d400e80dc80d3423c021807300ee01a41aa850b02b601fc044844902b601fc6ca93b3211a022c1b8805509260c848488a9d2129022e00690951c6e09cc0f383f700b6059c1538824811336540068ec720ee2d8484a4081a0fa2d8484f406980ee010c2e080810a164244840908d00d24252040c6150b0d01de021850b02b601cc03b807f06aa4c3c832908d20ee124484a407f84c641d203bd08100ee13d421c909080ef010c30a803b24d901a61ea84c11051009602f802500d101ce84785ad20d9015e71780571d85010e0ad804180e2024a010ca3b08262c7c9d6808b0466032c0cf401b8b8241a476185251b1d001e4d38001850a001c00d80010e2a16940bd802115fe1144015c3eb09e9009e040910e8043006c0038001004217041ba40218036001c2d2800102f62bfc4e58021021a13ac0a784eb00360004086817b0b5e3dac5c88545161900862268ab501b638241cb84c3056a087c03a80888003006c00080070b7225fc1424001850a006c57f84eb000e169430a89cb24da16bc0138001005606140108dc71eee26cc02083f50e2604dc58d402789d6001c2d2801b0c2a49b42d789cb004e26cc0298041803243848f291dd00820ff4039402789d6001c2d2801b0c2a2bfc93685af13963a2c0088021008642f2010c0070b4a006c30a926d139605ec06d8f6b26ca2c345c8401ba70a2bfc1aa801b0512008427585af02f63774005810126c9008600386031ed5006e00d805f0b5e00842758aff06aa001c2d2817b00ee41fc449898704d60a046ee8b91143206549b48027052e00ba00dc4eb15fe0d542d78ddd1f420a1400580070b4a05ec14b92fd05fe12b4135878d06ee006c16782c3149101de02f8061000e3b5c0b690b9071e146c02acab500a9008657f835509d601dc03f80070b4a05ec2d984b705b614cc13683b9004202ec8fe407f95fe0d5427580070c2a01dc2d2926f00fe008400585af13823dac6e382511d1501fe6a58d711bb637546f180110056094203bc51d0b5e377403b800b004205ec9b6807f04d6055c1fa828a80ff0bfc7cf8e1302fa3d5a03bc17b21ba29f40b78e7e80ab085c1b8401b8c2a16940bc801b06ed009e0e68a2503ea06ac12d9337011204bc08c842108ea02e200dc67d166d001e013801b000e170401d8674804f001c00d817b15fe009c2d081f7276a01da013c02715fe001c00d807f00aa477c029917680ab009c003801b15fe01fc0bd805509e901fe0b4815902be15941f481d71c123a340678f16804f270424c801b15fe001c2e0817b004e16bc27a8dc713b23a2c2958f1480ef22f43438329046e093c0ba402795fe006c003856502d238240bd80c31721006e9c285af004e006c02991e08037009c0298007003606ac01382ef0936006489291db23a609dc05f401b804e16bc00d849700ee039403f8e9681cb039403bc0270036125c2d780771d1601fe02d8cae80ef009c00d8497003216d42d78e7500b60fcc238836f030e1f0c3cd92e12229006e01380190b6a01dc742919709f2006a03bc5af00ee01fc0a940bf8d5e04d203bc49b003216d4737910f07e60dbc17988390f85009e003802702f60a2c0fa85a706ba4b6c07f8893081e0a1c42381f901964da2013c5af00ee475c8be80070b4e009c3378352804f001c01380e500fe47ec6ef91ed004202fa072c5b5234101de003828900ed009e0fb802680ef01dc14580070b4e19bc142407789d6270413b849900ee01fc7b58111153a1fac6ed8e8900b603ba03bc5b5233a09dc24c85b50b5e2a748d8402794a24b6c1648429050d)) (q (ReplayFast.packedGroup 6 0x20c30f819500d20e740398dd507fe2622024d287025100ce0198dd480730e744c44033800200bc13b91d6803b056c03887a8802f091c0b08666801f2c9c2df805c800348ec7bf80011ece05b47b94003964e084a000c033001e2f14001800f02f6018c000804d003a034c0ee801724ee3e4200bc061002e09cc0c0920e800700cc007817b00c60004001801d1f123e547ac8f3300c2034c1398faf0a0e0b6408d400f801e007411580031f3e003c01983c50072003c9768fa4801f003c01ccf431ece00e400e8f868073000c03780331eae3e4c01e8fa6801f3d9c7a1801d1f0e18640248003007600e4027861f0342068c034803300da0b2c22c80790762015c9428fa1001e064c41a89e7042a08d41bc869d026204a40558f9f00fe00cc7ab801d00ca384c0f083f71eae29642f68360801f186430f81a1034601a4019806d0596116403c80031f26015c120801d025a01d400781310d8e04a43528661073610b40568f9f00fa384c03fc41b061d01f640a8fa300ee1f4a03ac03b063e05340a593a280db187c0d081a300d20ec402b803b00ea01b4096807d08e6197436186a480fb18640c98235066a1a9433586c106f101de911923325c20a3c23f932480eb187c30c822d001e0c64360849f015101b630c845905020b8a02fc58912a213a425f40339f4216b47bf803300023d0c00e80478c3e011c60982df0631011e1aa861f008e015c0d1803b00be15dc05282030736051c09481310279017e02b861f034601a41d883b3007603c4036812900be07cc0fa813c80bf00ec0bc81cf021204cc113805e80db15ac2b3839a80af01a41d883b300764a7c05f404783462c9c01d8229008e0c6414189e303ea11a2023c1f3090100ce023806f000728647a18003051201c2001d23b14323d0c038884d0d02015c01d8033085e068c0d0806700da003c0014067829203ec0348681059601d420c800f01e2019c37380b080eb01a4165868100760dfc0628851040a166422c4067801e0de405882a30cd10196070811480c713ac79d4057803a3dec1448f511ec23e1401e8f7c803b00744264023804601c202ac15f03e617ba023ca191e8500b62de809f008e00ec03e86bd047e083a00ec02d05f60072024d23b1efd007601d89cb003a2864024804f005a3d0c7ab8035964e057c015c1f30425007600e8a190092013c0168f4300e6008c70a85ad1c1d008e01d840d100e09140438477023e2b5200eca191e8600b450c8049009e3d9c031803b048201cc00e822d004600ac1f480350af225440b086eb0cd20a3c02b81e11f5e01547d54057a74e3e9a01ac40906ce02bc033402b80e600ec09c837b06fe09142cc84ef0af6101437582c6804725c4116803b0c2a09fc076858b050205e40158357109e254424f80af00ce01941b380b4803b00b450c8049009e01cc1208f6700b2018c01d805700460fa401a8539020a007403f40238c2a18740168a190092013c03982411ece016403181b70c8e00ec1bd837f048a124c2bd8477080a14e41f084fb183a18d40bc81d70182064c14793a71f0a3e740118b4680af00b4120803b00ae0fa41bf8253048901ce01d83c900d2036c02580f7070606f422580970272085c2cc83450661015e01a80551f4500d67d78ea9006a35da02acf9f0d5e078438180d8809f01c47934049943200e60ad80711e8500b67b980531f25008e011803b1ae60df46ba85bd105d00a601d831901da05d4126818c804b34446dc402180c2087421d8021004a331c0534027803e002c996870502a20082009c38f1e86018484a92ed0016040c99690930e8a01541b8909109263472002d3d1004e0e441e383550b8a018404c800500261ddc0278d9480270e0471b8013160210d410e8d9500ee0322013d0570f061dc492b401d812200a4016801d1add006600c807327a1006602185b700764a1400c80270282014c13e4027808601cc0134019803200ec038804907de16dc94280431a22180c02b80f3014600e47af832f21fe4424883801f097a01d201cc0532249006601d807107de16dc94280390032015c3e54019879a0fa439b80430116050400c831706d616c413e805905ea47e2045c04300e6443c7b09119154e43ea024c5a1040e27dc4418049115e0684047828706861614045408f93ee068410380b280e708e40398057012501de00f8f4280af010c301805700e201dc3cb8681011e0cf405c81a30136081c441828706160d0c042825f0115026e0b684230aaa03f404d408f80e21e5c301852d0d0201dc02b8043011e05b4197809ba2e236e48b193571ee5023e1e680710d02010c0b6822480e701cc03885a1018d01e630c82a302d5012603884310b6e168444185e7115e1b141434045885a01e40e080bd013a085405b8b908087026c022807109ee01249d9808f008602643a84043808a01c40219056811f010c02280711f850126022807109ee3bea022c0450d02024a022c0450b3e34445ec848a808b167c688813f17b2032c034861f073a0ec402281950342035404589e3011e012413040cb8b3e031e5ec835e818708b402f4087882a021c2428b3e80e72bfc03940b9935e4e441a84003800601462d08121027e0144036842f07660d0c60980f1027a02e405fc4070676072a03bc5a103ee16ec03b80f4806716840c789f70322) (q (ReplayFast.packedGroup 6 0x5c00e802f00a6000401d800b22e24714272810d23fa0204747400b800600240038005003a00bc0298001007600448ac89cb22da45cc0408e630e2a45ac005803f0f4245bc0618ef4802300240028007002e00ac0ca8069009a0e7400680112385003600b8007001a0012001c0030012005c0038005001e007402990b921da435c006c4e500e5000e00b8007000a003c00e8053000600dc8b84009800a001c00b800f003a014c1e38009001a43b40239170801b00240068005000e005c0158195003a014c00190b900d201341ce90eb002300bc00e80010016040c3bd834103a9003601d8005000e34440078de10006368a004c005000e005c01581a1034600ec688800f003a00bc0298009004a37840348057006a00f402681490762376c6f18ddf059601e430c812d063201dc02787d30f0e1cb409880131a9600440064013800a001c01581a303fe106c046400980c2005c00e8007000a00ac0ca800f00a60004004801322e10026000801f00c200740178007000a014c00480150032002c081932d0e0e1d1439981d522de45b406180211de9006600b800700c2001401581950026000200ac007000a005c0158195003a014c00080131cc500260038005002e00740178053000200ec040800917b200d48b9400980c2000400f80090e0e1f44395870d0f1200ec00e802f000a04941698017000e31fc27d802b032a014c006916b002700e4034400d80c2005c1fb81e1026e20545a1807b042a10b405e812b0326163405b8048800f00140078017000e00740178053000200ec832909308a2365400f800d27660054823803d00c2425400c908d211e002c94180270e0e1e245c880130e561f4471b881507ee07840224015800e00349d980010076005c00e805320ca003c84984511b2a007c00282890cde423484a80bb1c6e41fc0fa898726d2043c12d811d01090036003803b002e00740299065001e424c2288d95000a00bc00089cb021a012c84a8e37070602040ac9046800b003c00b8007003a00bc029803b00e241947e1909308a2365400293b301b604348478015172238dc19b9046800b001c00e8071000a42547e1803b002e014c832800f212611446ca800d0002007c64380610036411a002c017001e001c00e807121263f0c02990650076142c27b89cb208e423400293b2801f191c0208023000200bc14d8017000e0074029803b001e419484a802906aa4ecc6ca8019211a4e1c976805b208e0e7c71b402989ca005a007c023000200bc14d801d097a005c029802b032a003c014802d006245ca016c0010046003c014801700560654017829b003a12f4029802d22b200c6034839d067d00b600b8001005e0a6c00e84bd00a600ec272810b18c245ba014c03b002e344400e8053004a378c2728dca801f00ac0d1803b1a22008c0148de3001e368c97680191bb500a6000801f002e00ac0ca802f0536007425e805300760cfc9c38103073a018402d80890242398c135907f2171008e014802300e100a60038504804700bc000829b0076344401485ab2532008c3c9402980763444014802d090e00ac0d18058805b005c00e805322b200cc86b4029803a000426e85ab0fc6008e9478001005e0a6c00e84bd0f4a377200bc03102fe00c400b91a5003a001c836807100a6452c01780010076000c68890c91b8a00f40409187004639c200bc01d006200bc000802d2342005c97b91a2802f00c401691a1003a001c836807100a6452c017803b0c3200ac6888195034637140668017051e00a2016c01d000e00c4836807100a6452c000803b008609fc8cf919d001e432401691a30056272c68881950342461c6e28061003e009c4c48eff073a030c1bd8e7113da23e41a78163012900b60188001003a014c8a5800720da01c413f800f2192010c8ce802f25da461c011802d1ce203446e2403f805e00740008277093204ec1ea400795fe001c02884330aca05ec02a4031a58200ec0388d11063a16b46ee85ad003a01c4001803f00020e0401d80311386124c1b9837f08fa0f0c02f805d06c9017e249837300e2017c213405d8b5a47dc00e8001006200fc03884bb005e00ec2fc808100ba0bec09f8e7c80bb000400e84bb0bf200fc4e1849306e60e0401d837f08fa0f0c27480710056068c0898309014201740118393061a24d202ed2e9003901662f782df069101560ae801c80a300bc1398197000100be2758051005e000401d9057215201c497191110c3e01a46888195073a36c44c4806100b2447c0868e5880a301ac00e402f805e4f4201bc03300e100be0178070806b01a41d8861f0342068c0268066805f000c3e5401d803a1ea2015c03b006d005e01d8016800700ec593866f005605d40bc88af00060d0c1408301039e074c0c5859910620ac412383c0803b47542d69191003a15a4892401d80e2037c01a801d0076344430f819500d20e740174035806a011a027c37901d1007606f80710076344400e404d80e225fc019805100da01cc2e1402f800236bc853802f131100ce30f81a300aa011a017c06100b244740868e568053000413b802e803b00744e080830c3e06840d1819500d20e7402b842f00020134096861900da01e46ea801f02061dec392874f00520a3c01940298346000441a8029095a0de4098901702510136000801d1382) (ReplayFast.packedGroup 1 0x1d00a600ec0078005000e34440048001004a372c0068de08003000c0048005001e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36579 : (runProg 6 (evenMask 217) (s36579,get4 s36579 0) p36579).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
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
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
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
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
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
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1479 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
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
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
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
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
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
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1991 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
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
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2309 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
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
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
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
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2463 := (m.upC 47 0 [45, 63] (by decide))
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
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2806 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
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
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3008 := (m.upC 58 0 [59, 50, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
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
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3140 := (m.upC 60 1 [61, 52, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3146 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3164 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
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
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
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
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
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
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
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
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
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
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5946 := (m.poolC false [58] [15, 63] 0 1 (by decide))
  have Z5950 := (m.poolC false [60] [15, 63] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5979 := (m.poolC false [3, 18] [63] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 20] [63] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [63] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 60] [63] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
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
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [15] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 24] [63] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 20] [63] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6285 := (m.poolC false [10, 58] [15] 0 0 (by decide))
  have Z6287 := (m.poolC false [10, 58] [63] 0 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [15] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 24] [63] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [15] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [15] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [15] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 24] [15] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 24] [63] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 33] [15] 1 0 (by decide))
  have Z6455 := (m.poolC false [20, 33] [63] 0 0 (by decide))
  have Z6457 := (m.poolC false [20, 34] [15] 0 0 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6470 := (m.poolC false [20, 51] [15] 1 0 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6474 := (m.poolC false [20, 53] [15] 1 0 (by decide))
  have Z6476 := (m.poolC false [20, 53] [63] 0 1 (by decide))
  have Z6477 := (m.poolC false [20, 54] [15] 0 0 (by decide))
  have Z6478 := (m.poolC false [20, 54] [15] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6482 := (m.poolC false [20, 57] [15] 1 0 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 58] [15] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 33] [63] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6510 := (m.poolC false [24, 51] [15] 1 0 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6518 := (m.poolC false [24, 54] [15] 1 0 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 60] [15] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [15] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [63] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 57] [15] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 54] [15] 1 0 (by decide))
  have Z6618 := (m.poolC false [36, 57] [15] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6626 := (m.poolC false [36, 60] [15] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6630 := (m.poolC false [40, 51] [15] 1 0 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6634 := (m.poolC false [40, 53] [15] 1 0 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6638 := (m.poolC false [40, 54] [15] 1 0 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6642 := (m.poolC false [40, 57] [15] 1 0 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [15] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [15] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [15] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [15] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [15] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [15] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [15] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 60] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 60] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 60] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 20, 24] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 20, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 60] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 60] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 51, 60] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 53, 58] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 54, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 51, 60] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 53, 58] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [40, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 60] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 60] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 60] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 60] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 60] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 60] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 60] [] 0 0 (by decide))
  intro h9 h10 h50 h51 h52 h57 h66 h67 h73 h77 h116 h119
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := posOk (f:=f) (i:=73) ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mpr h73)
  have u77 := posOk (f:=f) (i:=77) ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mpr h77)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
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
  have good : Claims4 f s36579 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3759,(R Z7532 u105 105),(R u1 Z3 1)⟩,⟨Z1134,Z5435,(R Z7844 u119 119),Z1134⟩,⟨Z1949,(R Z6242 u75 75),Z1949,Z1949⟩,⟨Z2843,Z6896,Z2843,Z2843⟩⟩,⟨⟨Z289,Z4776,(R (R (R Z7612 u52 52) u105 105) u116 116),Z289⟩,⟨Z1351,Z5595,Z1351,Z1351⟩,⟨(R u112 Z2071 112),(R (R Z6470 u52 52) u116 116),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R Z3103 u116 116),(R Z7017 u105 105),(R Z3103 u116 116),(R Z3103 u116 116)⟩⟩,⟨⟨Z565,Z4979,(R (R (R Z7691 u52 52) u89 89) u116 116),Z565⟩,⟨(R u96 Z1546 96),Z5752,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2306,(R (R Z6640 u105 105) u119 119),Z2306,Z2306⟩,⟨Z3317,Z7140,Z3317,Z3317⟩⟩,⟨⟨(R u51 Z946 51),Z5178,(R Z7765 u119 119),(R u51 Z946 51)⟩,⟨Z1765,Z5992,Z1765,Z1765⟩,⟨(R u112 Z2477 112),Z6797,(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3512,(R Z7365 u75 75),Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3831,(R (R Z7548 u105 105) u119 119),(R u1 Z91 1)⟩,⟨Z1175,Z5480,Z1175,Z1175⟩,⟨Z1971,(R Z6287 u75 75),Z1971,Z1971⟩,⟨Z2959,(R Z6952 u105 105),Z2959,Z2959⟩⟩,⟨⟨Z315,Z4826,(R Z7633 u89 89),Z315⟩,⟨Z1395,Z5628,Z1395,Z1395⟩,⟨(R Z2183 u105 105),(R Z6504 u89 89),(R Z2183 u105 105),(R Z2183 u105 105)⟩,⟨Z3152,(R Z7059 u75 75),Z3152,Z3152⟩⟩,⟨⟨(R u77 Z654 77),Z5001,(R Z7707 u89 89),(R u77 Z654 77)⟩,⟨(R u32 Z1580 32),Z5805,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u48 Z2351 48),(R (R Z6672 u52 52) u116 116),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3351,(R Z7167 u119 119),Z3351,Z3351⟩⟩,⟨⟨Z1016,Z5236,(R (R Z7784 u52 52) u116 116),Z1016⟩,⟨Z1822,Z6048,Z1822,Z1822⟩,⟨(R u113 Z2555 113),(R Z6822 u105 105),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3578,(R (R (R (R Z7384 u52 52) u75 75) u116 116) u119 119),Z3578,Z3578⟩⟩⟩,⟨⟨⟨Z164,Z3870,Z7569,Z164⟩,⟨(R u32 Z1210 32),Z5524,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z2001,(R Z6386 u119 119),Z2001,Z2001⟩,⟨Z2996,(R Z6971 u89 89),Z2996,Z2996⟩⟩,⟨⟨Z356,Z4906,Z7650,Z356⟩,⟨(R u96 Z1440 96),Z5680,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2214,Z6552,Z2214,Z2214⟩,⟨Z3190,Z7095,Z3190,Z3190⟩⟩,⟨⟨(R u77 Z764 77),Z5055,(R (R Z7728 u89 89) u119 119),(R u77 Z764 77)⟩,⟨(R u32 Z1642 32),Z5848,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2390 112),Z6719,(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3412,(R (R Z7325 u75 75) u105 105),Z3412,Z3412⟩⟩,⟨⟨(R (R Z1065 u17 17) u53 53),Z5283,(R (R (R Z7804 u52 52) u116 116) u119 119),(R (R Z1065 u17 17) u53 53)⟩,⟨Z1866,(R Z6086 u119 119),Z1866,Z1866⟩,⟨(R u113 Z2726 113),Z6848,(R u113 Z2726 113),(R u113 Z2726 113)⟩,⟨Z3639,(R Z7494 u105 105),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4739,Z7589,(R u1 Z213 1)⟩,⟨Z1255,Z5567,Z1255,Z1255⟩,⟨(R u48 Z2032 48),(R Z6436 u119 119),(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z3044,Z6992,Z3044,Z3044⟩⟩,⟨⟨(R u10 (R Z481 u9 9) 10),Z4932,(R (R Z7669 u105 105) u119 119),(R u10 (R Z481 u9 9) 10)⟩,⟨Z1501,Z5716,Z1501,Z1501⟩,⟨(R u48 Z2259 48),Z6598,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3236,(R Z7119 u89 89),Z3236,Z3236⟩⟩,⟨⟨(R (R Z905 u17 17) u50 50),Z5106,Z7747,(R (R Z905 u17 17) u50 50)⟩,⟨(R u96 Z1658 96),Z5871,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u112 Z2431 112),(R (R Z6742 u52 52) u116 116),(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3456,(R (R Z7344 u75 75) u89 89),Z3456,Z3456⟩⟩,⟨⟨Z1105,Z5345,(R (R Z7827 u105 105) u119 119),Z1105⟩,⟨(R (R Z1919 u69 69) u97 97),Z6132,(R (R Z1919 u69 69) u97 97),(R (R Z1919 u69 69) u97 97)⟩,⟨Z2782,(R (R Z6872 u52 52) u116 116),Z2782,Z2782⟩,⟨Z3697,(R Z7512 u89 89),Z3697,Z3697⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3763,Z7536,(R u1 Z36 1)⟩,⟨Z1142,Z5439,Z1142,Z1142⟩,⟨Z1955,(R (R Z6252 u75 75) u89 89),Z1955,Z1955⟩,⟨(R Z2865 u52 52),(R Z6919 u75 75),(R Z2865 u52 52),(R Z2865 u52 52)⟩⟩,⟨⟨(R (R Z296 u66 66) u69 69),Z4799,(R Z7616 u105 105),(R (R Z296 u66 66) u69 69)⟩,⟨(R (R Z1357 u74 74) u89 89),Z5602,(R (R Z1357 u74 74) u89 89),(R (R Z1357 u74 74) u89 89)⟩,⟨Z2084,(R Z6477 u119 119),Z2084,Z2084⟩,⟨Z3109,(R (R Z7022 u52 52) u116 116),Z3109,Z3109⟩⟩,⟨⟨Z574,Z4984,(R Z7695 u89 89),Z574⟩,⟨(R u96 Z1556 96),Z5781,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R Z2318 u13 13),(R Z6648 u105 105),(R Z2318 u13 13),(R Z2318 u13 13)⟩,⟨Z3322,(R Z7153 u105 105),Z3322,Z3322⟩⟩,⟨⟨(R Z957 u17 17),Z5196,Z7771,(R Z957 u17 17)⟩,⟨Z1774,(R (R Z6006 u52 52) u116 116),Z1774,Z1774⟩,⟨(R u112 Z2481 112),(R Z6802 u119 119),(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3524,(R Z7372 u75 75),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3849,(R (R (R Z7553 u52 52) u116 116) u119 119),(R u1 Z101 1)⟩,⟨Z1186,Z5493,Z1186,Z1186⟩,⟨Z1975,Z6354,Z1975,Z1975⟩,⟨(R (R Z2971 u50 50) u57 57),Z6957,(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩⟩,⟨⟨Z326,Z4860,(R (R (R Z7637 u52 52) u89 89) u116 116),Z326⟩,⟨(R (R Z1409 u75 75) u89 89),Z5638,(R (R Z1409 u75 75) u89 89),(R (R Z1409 u75 75) u89 89)⟩,⟨(R (R Z2187 u74 74) u105 105),(R (R (R Z6512 u52 52) u89 89) u116 116),(R (R Z2187 u74 74) u105 105),(R (R Z2187 u74 74) u105 105)⟩,⟨Z3156,(R Z7067 u75 75),Z3156,Z3156⟩⟩,⟨⟨(R u77 (R Z668 u69 69) 77),Z5030,(R (R (R Z7714 u89 89) u105 105) u119 119),(R u77 (R Z668 u69 69) 77)⟩,⟨(R u96 Z1600 96),Z5811,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u48 Z2361 48),Z6682,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3372,(R (R Z7309 u75 75) u89 89),Z3372,Z3372⟩⟩,⟨⟨Z1023,Z5243,Z7788,Z1023⟩,⟨Z1833,(R Z6058 u89 89),Z1833,Z1833⟩,⟨(R Z2574 u116 116),Z6828,(R Z2574 u116 116),(R Z2574 u116 116)⟩,⟨Z3613,(R (R Z7388 u75 75) u119 119),Z3613,Z3613⟩⟩⟩,⟨⟨⟨Z186,Z3874,Z7573,Z186⟩,⟨(R u32 Z1219 32),Z5534,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2010,Z6396,Z2010,Z2010⟩,⟨(R u51 Z3004 51),(R (R Z6976 u52 52) u116 116),(R u51 Z3004 51),(R u51 Z3004 51)⟩⟩,⟨⟨Z379,Z4916,(R (R Z7654 u52 52) u116 116),Z379⟩,⟨(R u96 Z1450 96),Z5690,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R (R Z2237 u75 75) u105 105),Z6570,(R (R Z2237 u75 75) u105 105),(R (R Z2237 u75 75) u105 105)⟩,⟨Z3202,Z7102,Z3202,Z3202⟩⟩,⟨⟨Z777,Z5064,(R Z7734 u105 105),Z777⟩,⟨(R u96 Z1646 96),Z5855,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u48 Z2403 48),(R Z6724 u105 105),(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3420,(R Z7329 u75 75),Z3420,Z3420⟩⟩,⟨⟨Z1072,Z5293,(R Z7808 u119 119),Z1072⟩,⟨Z1873,Z6096,Z1873,Z1873⟩,⟨Z2749,Z6855,Z2749,Z2749⟩,⟨Z3654,Z7498,Z3654,Z3654⟩⟩⟩,⟨⟨⟨Z251,Z4746,Z7594,Z251⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),Z5571,(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨(R u48 Z2041 48),Z6446,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R Z3050 u115 115),Z6998,(R Z3050 u115 115),(R Z3050 u115 115)⟩⟩,⟨⟨Z519,Z4939,(R (R (R Z7674 u52 52) u116 116) u119 119),Z519⟩,⟨(R u77 Z1508 77),Z5728,(R u77 Z1508 77),(R u77 Z1508 77)⟩,⟨(R u112 Z2273 112),(R (R Z6608 u52 52) u116 116),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3260,(R Z7123 u89 89),Z3260,Z3260⟩⟩,⟨⟨Z920,Z5118,(R Z7751 u105 105),Z920⟩,⟨(R Z1734 u33 33),(R (R Z5930 u52 52) u116 116),(R Z1734 u33 33),(R Z1734 u33 33)⟩,⟨(R u112 Z2435 112),(R Z6765 u75 75),(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3463,(R (R (R Z7349 u75 75) u89 89) u119 119),Z3463,Z3463⟩⟩,⟨⟨Z1119,Z5413,(R Z7832 u105 105),Z1119⟩,⟨Z1924,(R (R Z6146 u52 52) u116 116),Z1924,Z1924⟩,⟨Z2786,Z6877,Z2786,Z2786⟩,⟨Z3704,(R (R (R Z7516 u52 52) u89 89) u116 116),Z3704,Z3704⟩⟩⟩⟩,⟨⟨⟨⟨(R u10 (R u1 Z40 1) 10),Z3816,(R (R Z7540 u52 52) u116 116),(R u10 (R u1 Z40 1) 10)⟩,⟨Z1146,Z5453,Z1146,Z1146⟩,⟨Z1959,(R (R Z6266 u75 75) u105 105),Z1959,Z1959⟩,⟨(R (R Z2891 u116 116) u119 119),(R Z6924 u75 75),(R (R Z2891 u116 116) u119 119),(R (R Z2891 u116 116) u119 119)⟩⟩,⟨⟨Z300,Z4807,(R (R Z7620 u52 52) u116 116),Z300⟩,⟨Z1362,Z5610,Z1362,Z1362⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),Z6484,(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨(R (R Z3130 u53 53) u57 57),(R (R Z7026 u52 52) u116 116),(R (R Z3130 u53 53) u57 57),(R (R Z3130 u53 53) u57 57)⟩⟩,⟨⟨(R (R Z614 u74 74) u75 75),Z4989,(R (R (R Z7699 u52 52) u89 89) u116 116),(R (R Z614 u74 74) u75 75)⟩,⟨(R u96 Z1560 96),Z5788,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u77 Z2331 77),(R (R Z6656 u52 52) u116 116),(R u77 Z2331 77),(R u77 Z2331 77)⟩,⟨Z3327,(R Z7157 u105 105),Z3327,Z3327⟩⟩,⟨⟨(R (R (R Z986 u67 67) u81 81) u115 115),Z5213,(R (R (R Z7776 u52 52) u105 105) u116 116),(R (R (R Z986 u67 67) u81 81) u115 115)⟩,⟨(R Z1787 u33 33),(R Z6016 u119 119),(R Z1787 u33 33),(R Z1787 u33 33)⟩,⟨(R u112 Z2485 112),Z6810,(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3553,(R Z7376 u75 75),Z3553,Z3553⟩⟩⟩,⟨⟨⟨Z141,Z3860,(R Z7557 u119 119),Z141⟩,⟨(R Z1196 u119 119),Z5505,(R Z1196 u119 119),(R Z1196 u119 119)⟩,⟨Z1980,Z6366,Z1980,Z1980⟩,⟨Z2982,Z6962,Z2982,Z2982⟩⟩,⟨⟨Z346,Z4877,(R Z7641 u89 89),Z346⟩,⟨(R u32 Z1414 32),Z5649,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2192,(R Z6524 u89 89),Z2192,Z2192⟩,⟨Z3164,Z7086,Z3164,Z3164⟩⟩,⟨⟨(R u77 Z707 77),Z5041,(R (R (R Z7718 u52 52) u89 89) u116 116),(R u77 Z707 77)⟩,⟨(R u96 Z1605 96),Z5815,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u112 Z2375 112),(R Z6700 u119 119),(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3384,(R (R (R Z7314 u52 52) u75 75) u116 116),Z3384,Z3384⟩⟩,⟨⟨(R Z1039 u116 116),Z5250,(R Z7793 u119 119),(R Z1039 u116 116)⟩,⟨Z1845,Z6066,Z1845,Z1845⟩,⟨(R u51 (R u49 Z2589 49) 51),(R (R (R Z6833 u52 52) u89 89) u116 116),(R u51 (R u49 Z2589 49) 51),(R u51 (R u49 Z2589 49) 51)⟩,⟨Z3617,(R (R Z7392 u75 75) u119 119),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),Z3881,(R Z7579 u89 89),(R (R Z190 u66 66) u67 67)⟩,⟨(R u96 Z1235 96),Z5543,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2021,Z6414,Z2021,Z2021⟩,⟨(R u51 Z3008 51),Z6981,(R u51 Z3008 51),(R u51 Z3008 51)⟩⟩,⟨⟨Z403,Z4923,Z7658,Z403⟩,⟨(R u96 Z1458 96),Z5697,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2242,(R (R Z6578 u52 52) u116 116),Z2242,Z2242⟩,⟨Z3208,(R Z7107 u89 89),Z3208,Z3208⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5072,Z7738,(R u48 (R u32 Z797 32) 48)⟩,⟨(R u96 Z1650 96),Z5860,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u48 Z2407 48),(R Z6732 u75 75),(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3430,(R Z7334 u75 75),Z3430,Z3430⟩⟩,⟨⟨(R (R Z1091 u69 69) u81 81),Z5301,(R Z7814 u119 119),(R (R Z1091 u69 69) u81 81)⟩,⟨(R Z1893 u33 33),Z6114,(R Z1893 u33 33),(R Z1893 u33 33)⟩,⟨(R (R Z2756 u50 50) u53 53),Z6860,(R (R Z2756 u50 50) u53 53),(R (R Z2756 u50 50) u53 53)⟩,⟨Z3665,Z7503,Z3665,Z3665⟩⟩⟩,⟨⟨⟨Z261,Z4760,(R Z7601 u119 119),Z261⟩,⟨Z1314,Z5581,Z1314,Z1314⟩,⟨(R u48 Z2048 48),Z6454,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R Z3073 u52 52),(R (R Z7003 u52 52) u116 116),(R Z3073 u52 52),(R Z3073 u52 52)⟩⟩,⟨⟨Z529,Z4957,(R Z7678 u119 119),Z529⟩,⟨(R u32 Z1521 32),Z5738,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u112 Z2280 112),Z6622,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨(R u48 (R u32 Z3274 32) 48),Z7128,(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨(R (R Z930 u66 66) u81 81),Z5132,(R (R Z7757 u52 52) u116 116),(R (R Z930 u66 66) u81 81)⟩,⟨Z1749,Z5958,Z1749,Z1749⟩,⟨(R u48 Z2461 48),(R (R (R Z6773 u52 52) u75 75) u116 116),(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3488,(R Z7353 u75 75),Z3488,Z3488⟩⟩,⟨⟨Z1125,Z5422,(R (R Z7836 u52 52) u116 116),Z1125⟩,⟨Z1930,(R Z6154 u119 119),Z1930,Z1930⟩,⟨Z2795,Z6882,Z2795,Z2795⟩,⟨Z3733,Z7522,Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨(R u10 (R u1 Z44 1) 10),Z3827,Z7544,(R u10 (R u1 Z44 1) 10)⟩,⟨Z1161,Z5475,Z1161,Z1161⟩,⟨Z1967,(R Z6276 u75 75),Z1967,Z1967⟩,⟨(R u113 Z2930 113),(R Z6948 u89 89),(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨Z308,Z4817,Z7625,Z308⟩,⟨Z1375,Z5621,Z1375,Z1375⟩,⟨(R u10 Z2146 10),(R Z6494 u89 89),(R u10 Z2146 10),(R u10 Z2146 10)⟩,⟨Z3140,(R Z7032 u119 119),Z3140,Z3140⟩⟩,⟨⟨(R u77 Z647 77),Z4996,(R Z7703 u89 89),(R u77 Z647 77)⟩,⟨(R u32 Z1575 32),Z5798,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R Z2342 u105 105),(R (R Z6664 u52 52) u116 116),(R Z2342 u105 105),(R Z2342 u105 105)⟩,⟨Z3335,(R (R Z7161 u52 52) u116 116),Z3335,Z3335⟩⟩,⟨⟨Z1001,Z5225,(R Z7780 u105 105),Z1001⟩,⟨(R (R (R Z1815 u67 67) u97 97) u115 115),Z6030,(R (R (R Z1815 u67 67) u97 97) u115 115),(R (R (R Z1815 u67 67) u97 97) u115 115)⟩,⟨(R u113 Z2515 113),Z6815,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3560,(R (R Z7380 u75 75) u105 105),Z3560,Z3560⟩⟩⟩,⟨⟨⟨Z159,Z3864,(R Z7562 u119 119),Z159⟩,⟨(R Z1200 u119 119),Z5517,(R Z1200 u119 119),(R Z1200 u119 119)⟩,⟨Z1991,(R Z6376 u105 105),Z1991,Z1991⟩,⟨Z2991,Z6966,Z2991,Z2991⟩⟩,⟨⟨(R Z351 u67 67),Z4900,(R (R Z7646 u52 52) u116 116),(R Z351 u67 67)⟩,⟨(R u32 Z1426 32),Z5676,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2203,Z6538,Z2203,Z2203⟩,⟨Z3181,Z7090,Z3181,Z3181⟩⟩,⟨⟨Z742,Z5050,(R (R (R Z7722 u52 52) u89 89) u116 116),Z742⟩,⟨(R u32 Z1629 32),Z5832,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u112 Z2386 112),Z6712,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3394,(R Z7320 u75 75),Z3394,Z3394⟩⟩,⟨⟨Z1050,Z5269,(R Z7798 u105 105),Z1050⟩,⟨Z1853,(R Z6076 u105 105),Z1853,Z1853⟩,⟨(R u113 Z2713 113),(R (R Z6842 u52 52) u116 116),(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3632,(R Z7490 u89 89),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4733,(R Z7583 u89 89),(R u1 Z200 1)⟩,⟨(R u96 Z1242 96),Z5562,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R Z2027 u119 119),(R (R Z6426 u52 52) u116 116),(R Z2027 u119 119),(R Z2027 u119 119)⟩,⟨Z3018,(R (R (R Z6986 u52 52) u89 89) u116 116),Z3018,Z3018⟩⟩,⟨⟨(R u10 Z472 10),Z4928,Z7662,(R u10 Z472 10)⟩,⟨Z1484,Z5706,Z1484,Z1484⟩,⟨(R u48 Z2249 48),Z6590,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3232,Z7113,Z3232,Z3232⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5094,(R (R Z7742 u52 52) u116 116),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u96 Z1654 96),Z5867,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨Z2427,(R Z6737 u89 89),Z2427,Z2427⟩,⟨Z3451,(R Z7338 u75 75),Z3451,Z3451⟩⟩,⟨⟨Z1098,Z5310,(R (R (R Z7821 u52 52) u105 105) u116 116),Z1098⟩,⟨Z1899,Z6124,Z1899,Z1899⟩,⟨Z2774,(R Z6866 u105 105),Z2774,Z2774⟩,⟨Z3675,Z7507,Z3675,Z3675⟩⟩⟩,⟨⟨⟨Z270,Z4769,Z7607,Z270⟩,⟨Z1325,Z5585,Z1325,Z1325⟩,⟨(R u112 Z2064 112),Z6462,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R Z3078 u52 52),Z7008,(R Z3078 u52 52),(R Z3078 u52 52)⟩⟩,⟨⟨(R Z533 u9 9),Z4965,(R Z7684 u119 119),(R Z533 u9 9)⟩,⟨(R u32 Z1532 32),Z5747,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u112 Z2287 112),(R (R (R Z6632 u52 52) u105 105) u116 116),(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨(R u112 (R u96 Z3300 96) 112),Z7134,(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨(R (R Z934 u66 66) u81 81),Z5157,Z7761,(R (R Z934 u66 66) u81 81)⟩,⟨(R (R Z1760 u66 66) u97 97),Z5982,(R (R Z1760 u66 66) u97 97),(R (R Z1760 u66 66) u97 97)⟩,⟨(R u112 Z2473 112),Z6793,(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3496,(R Z7361 u75 75),Z3496,Z3496⟩⟩,⟨⟨Z1129,Z5431,(R (R Z7840 u52 52) u116 116),Z1129⟩,⟨Z1936,Z6162,Z1936,Z1936⟩,⟨(R u51 Z2805 51),(R Z6890 u89 89),(R u51 Z2805 51),(R u51 Z2805 51)⟩,⟨Z3752,(R Z7527 u119 119),Z3752,Z3752⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3760,(R (R Z7533 u52 52) u116 116),(R u1 Z4 1)⟩,⟨Z1138,Z5436,(R Z7845 u119 119),Z1138⟩,⟨Z1951,(R Z6244 u75 75),Z1951,Z1951⟩,⟨Z2844,(R Z6897 u119 119),Z2844,Z2844⟩⟩,⟨⟨Z293,Z4778,(R Z7613 u105 105),Z293⟩,⟨(R (R Z1354 u74 74) u89 89),Z5597,(R (R Z1354 u74 74) u89 89),(R (R Z1354 u74 74) u89 89)⟩,⟨(R u112 Z2073 112),(R (R Z6472 u52 52) u116 116),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R Z3104 u116 116),(R (R Z7018 u105 105) u119 119),(R Z3104 u116 116),(R Z3104 u116 116)⟩⟩,⟨⟨(R u10 Z567 10),Z4980,(R Z7692 u89 89),(R u10 Z567 10)⟩,⟨(R u96 Z1547 96),Z5760,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2307,(R Z6642 u105 105),Z2307,Z2307⟩,⟨Z3318,(R Z7141 u119 119),Z3318,Z3318⟩⟩,⟨⟨(R u51 Z954 51),Z5186,Z7766,(R u51 Z954 51)⟩,⟨Z1770,Z5994,Z1770,Z1770⟩,⟨(R u112 Z2478 112),Z6798,(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3517,(R (R Z7366 u75 75) u119 119),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3842,(R Z7549 u105 105),(R u1 Z92 1)⟩,⟨Z1177,Z5482,Z1177,Z1177⟩,⟨Z1972,(R Z6288 u75 75),Z1972,Z1972⟩,⟨Z2962,(R (R Z6953 u52 52) u116 116),Z2962,Z2962⟩⟩,⟨⟨Z316,Z4843,(R Z7634 u89 89),Z316⟩,⟨Z1404,Z5634,Z1404,Z1404⟩,⟨(R (R Z2184 u74 74) u105 105),(R (R Z6506 u89 89) u105 105),(R (R Z2184 u74 74) u105 105),(R (R Z2184 u74 74) u105 105)⟩,⟨Z3153,(R (R Z7061 u75 75) u105 105),Z3153,Z3153⟩⟩,⟨⟨(R u77 (R u73 Z656 73) 77),Z5016,(R (R Z7708 u89 89) u119 119),(R u77 (R u73 Z656 73) 77)⟩,⟨(R u32 Z1581 32),Z5807,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u48 Z2352 48),(R Z6674 u119 119),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3352,Z7170,Z3352,Z3352⟩⟩,⟨⟨Z1017,Z5238,(R (R Z7785 u52 52) u116 116),Z1017⟩,⟨Z1825,Z6050,Z1825,Z1825⟩,⟨(R u113 Z2556 113),(R (R Z6823 u52 52) u116 116),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3579,(R (R (R Z7385 u52 52) u75 75) u116 116),Z3579,Z3579⟩⟩⟩,⟨⟨⟨Z165,Z3871,Z7570,Z165⟩,⟨(R u32 Z1212 32),Z5528,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z2002,(R Z6388 u119 119),Z2002,Z2002⟩,⟨Z2997,Z6972,Z2997,Z2997⟩⟩,⟨⟨Z357,Z4909,Z7651,Z357⟩,⟨(R u96 Z1444 96),Z5681,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2223,(R Z6556 u119 119),Z2223,Z2223⟩,⟨Z3191,Z7097,Z3191,Z3191⟩⟩,⟨⟨(R u77 Z765 77),Z5056,(R (R Z7729 u89 89) u119 119),(R u77 Z765 77)⟩,⟨(R u96 Z1643 96),Z5849,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2399,(R Z6720 u89 89),Z2399,Z2399⟩,⟨Z3413,(R (R (R Z7326 u52 52) u75 75) u116 116),Z3413,Z3413⟩⟩,⟨⟨(R (R Z1067 u17 17) u53 53),Z5284,(R (R Z7805 u52 52) u116 116),(R (R Z1067 u17 17) u53 53)⟩,⟨(R Z1869 u116 116),(R Z6088 u119 119),(R Z1869 u116 116),(R Z1869 u116 116)⟩,⟨(R Z2731 u119 119),(R Z6849 u105 105),(R Z2731 u119 119),(R Z2731 u119 119)⟩,⟨Z3641,(R (R Z7495 u52 52) u116 116),Z3641,Z3641⟩⟩⟩,⟨⟨⟨Z247,Z4740,(R Z7590 u105 105),Z247⟩,⟨(R (R Z1275 u9 9) u17 17),Z5568,(R (R Z1275 u9 9) u17 17),(R (R Z1275 u9 9) u17 17)⟩,⟨(R u48 Z2035 48),Z6440,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R Z3046 u115 115),(R (R Z6995 u52 52) u116 116),(R Z3046 u115 115),(R Z3046 u115 115)⟩⟩,⟨⟨(R u10 (R Z483 u9 9) 10),Z4933,(R Z7670 u105 105),(R u10 (R Z483 u9 9) 10)⟩,⟨(R u77 Z1502 77),Z5724,(R u77 Z1502 77),(R u77 Z1502 77)⟩,⟨(R u48 Z2260 48),(R Z6602 u105 105),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3249,(R Z7120 u89 89),Z3249,Z3249⟩⟩,⟨⟨(R (R Z906 u17 17) u50 50),Z5107,(R (R (R Z7748 u52 52) u105 105) u116 116),(R (R Z906 u17 17) u50 50)⟩,⟨Z1712,Z5872,Z1712,Z1712⟩,⟨(R u112 Z2432 112),Z6743,(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3458,(R (R Z7345 u75 75) u89 89),Z3458,Z3458⟩⟩,⟨⟨Z1108,Z5357,(R (R Z7828 u105 105) u119 119),Z1108⟩,⟨(R (R Z1920 u69 69) u97 97),Z6134,(R (R Z1920 u69 69) u97 97),(R (R Z1920 u69 69) u97 97)⟩,⟨Z2783,(R (R Z6873 u52 52) u116 116),Z2783,Z2783⟩,⟨Z3699,(R Z7513 u89 89),Z3699,Z3699⟩⟩⟩⟩,⟨⟨⟨⟨(R u10 (R u1 Z37 1) 10),Z3764,Z7537,(R u10 (R u1 Z37 1) 10)⟩,⟨Z1143,Z5440,Z1143,Z1143⟩,⟨Z1956,(R Z6254 u75 75),Z1956,Z1956⟩,⟨(R Z2866 u52 52),(R Z6920 u75 75),(R Z2866 u52 52),(R Z2866 u52 52)⟩⟩,⟨⟨(R Z297 u69 69),Z4800,(R Z7617 u105 105),(R Z297 u69 69)⟩,⟨(R (R Z1358 u74 74) u89 89),Z5604,(R (R Z1358 u74 74) u89 89),(R (R Z1358 u74 74) u89 89)⟩,⟨(R (R Z2105 u9 9) u33 33),(R Z6478 u119 119),(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,⟨Z3115,(R (R (R Z7023 u52 52) u116 116) u119 119),Z3115,Z3115⟩⟩,⟨⟨Z590,Z4985,(R Z7696 u89 89),Z590⟩,⟨(R u96 Z1557 96),Z5782,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R Z2319 u13 13),(R Z6650 u105 105),(R Z2319 u13 13),(R Z2319 u13 13)⟩,⟨Z3323,(R (R Z7154 u105 105) u119 119),Z3323,Z3323⟩⟩,⟨⟨Z967,Z5202,(R Z7772 u119 119),Z967⟩,⟨(R u51 Z1775 51),(R (R Z6008 u52 52) u116 116),(R u51 Z1775 51),(R u51 Z1775 51)⟩,⟨(R u112 Z2482 112),Z6804,(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3525,(R (R Z7373 u75 75) u119 119),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3854,(R (R Z7554 u52 52) u116 116),(R u1 Z102 1)⟩,⟨Z1188,Z5498,Z1188,Z1188⟩,⟨Z1976,Z6356,Z1976,Z1976⟩,⟨Z2975,Z6958,Z2975,Z2975⟩⟩,⟨⟨Z334,Z4868,(R Z7638 u89 89),Z334⟩,⟨(R (R Z1410 u75 75) u89 89),Z5643,(R (R Z1410 u75 75) u89 89),(R (R Z1410 u75 75) u89 89)⟩,⟨(R Z2188 u74 74),(R Z6516 u89 89),(R Z2188 u74 74),(R Z2188 u74 74)⟩,⟨Z3157,Z7083,Z3157,Z3157⟩⟩,⟨⟨Z671,Z5031,(R (R Z7715 u89 89) u105 105),Z671⟩,⟨(R u96 Z1602 96),Z5812,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u48 Z2362 48),Z6684,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3375,(R Z7310 u75 75),Z3375,Z3375⟩⟩,⟨⟨Z1036,Z5245,Z7790,Z1036⟩,⟨(R Z1839 u52 52),(R Z6060 u89 89),(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨(R u51 (R u49 Z2586 49) 51),(R Z6829 u89 89),(R u51 (R u49 Z2586 49) 51),(R u51 (R u49 Z2586 49) 51)⟩,⟨Z3614,(R Z7389 u75 75),Z3614,Z3614⟩⟩⟩,⟨⟨⟨Z187,Z3875,Z7575,Z187⟩,⟨(R u32 Z1221 32),Z5538,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2014,Z6402,Z2014,Z2014⟩,⟨Z3005,Z6977,Z3005,Z3005⟩⟩,⟨⟨Z380,Z4920,Z7655,Z380⟩,⟨(R u96 Z1452 96),Z5692,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R (R Z2238 u75 75) u105 105),Z6571,(R (R Z2238 u75 75) u105 105),(R (R Z2238 u75 75) u105 105)⟩,⟨Z3205,(R Z7103 u119 119),Z3205,Z3205⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5065,(R (R Z7735 u52 52) u116 116),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u96 Z1647 96),Z5856,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u48 Z2404 48),(R (R Z6725 u52 52) u116 116),(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3422,(R Z7330 u75 75),Z3422,Z3422⟩⟩,⟨⟨Z1077,Z5297,Z7809,Z1077⟩,⟨Z1875,Z6098,Z1875,Z1875⟩,⟨Z2750,(R (R Z6857 u52 52) u116 116),Z2750,Z2750⟩,⟨Z3656,Z7499,Z3656,Z3656⟩⟩⟩,⟨⟨⟨Z255,Z4750,Z7597,Z255⟩,⟨Z1307,Z5577,Z1307,Z1307⟩,⟨(R u48 Z2044 48),Z6448,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R Z3051 u115 115),Z6999,(R Z3051 u115 115),(R Z3051 u115 115)⟩⟩,⟨⟨Z520,Z4940,(R (R Z7675 u52 52) u116 116),Z520⟩,⟨(R u77 Z1512 77),Z5730,(R u77 Z1512 77),(R u77 Z1512 77)⟩,⟨(R u112 Z2274 112),(R Z6614 u119 119),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨(R Z3261 u119 119),(R (R Z7124 u89 89) u119 119),(R Z3261 u119 119),(R Z3261 u119 119)⟩⟩,⟨⟨Z922,Z5120,(R (R Z7754 u52 52) u116 116),Z922⟩,⟨(R (R Z1735 u33 33) u50 50),Z5946,(R (R Z1735 u33 33) u50 50),(R (R Z1735 u33 33) u50 50)⟩,⟨(R u112 Z2436 112),(R Z6766 u75 75),(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3464,(R (R Z7350 u75 75) u89 89),Z3464,Z3464⟩⟩,⟨⟨Z1121,Z5414,(R (R (R Z7833 u52 52) u116 116) u119 119),Z1121⟩,⟨Z1925,(R (R Z6148 u52 52) u116 116),Z1925,Z1925⟩,⟨(R u51 Z2792 51),(R Z6878 u119 119),(R u51 Z2792 51),(R u51 Z2792 51)⟩,⟨Z3706,(R Z7517 u89 89),Z3706,Z3706⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3817,Z7541,(R u1 Z41 1)⟩,⟨Z1147,Z5472,Z1147,Z1147⟩,⟨Z1960,(R (R Z6268 u75 75) u105 105),Z1960,Z1960⟩,⟨(R Z2892 u116 116),(R (R (R Z6926 u52 52) u75 75) u116 116),(R Z2892 u116 116),(R Z2892 u116 116)⟩⟩,⟨⟨Z302,Z4812,(R (R Z7621 u52 52) u116 116),Z302⟩,⟨Z1371,Z5614,Z1371,Z1371⟩,⟨Z2136,Z6486,Z2136,Z2136⟩,⟨(R (R Z3131 u53 53) u57 57),(R Z7027 u119 119),(R (R Z3131 u53 53) u57 57),(R (R Z3131 u53 53) u57 57)⟩⟩,⟨⟨(R Z616 u75 75),Z4991,(R Z7700 u89 89),(R Z616 u75 75)⟩,⟨(R u96 Z1561 96),Z5792,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨Z2335,(R (R (R Z6658 u52 52) u116 116) u119 119),Z2335,Z2335⟩,⟨Z3328,(R (R Z7158 u52 52) u116 116),Z3328,Z3328⟩⟩,⟨⟨(R (R (R Z988 u67 67) u81 81) u115 115),Z5214,(R Z7777 u105 105),(R (R (R Z988 u67 67) u81 81) u115 115)⟩,⟨Z1796,Z6020,Z1796,Z1796⟩,⟨(R u112 Z2487 112),(R Z6811 u105 105),(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3555,(R (R (R (R Z7377 u52 52) u75 75) u105 105) u116 116),Z3555,Z3555⟩⟩⟩,⟨⟨⟨Z147,Z3861,Z7559,Z147⟩,⟨(R Z1197 u119 119),Z5508,(R Z1197 u119 119),(R Z1197 u119 119)⟩,⟨Z1988,Z6370,Z1988,Z1988⟩,⟨Z2984,Z6963,Z2984,Z2984⟩⟩,⟨⟨(R (R Z347 u67 67) u69 69),Z4878,Z7643,(R (R Z347 u67 67) u69 69)⟩,⟨(R u32 Z1418 32),Z5652,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨Z2193,(R Z6528 u89 89),Z2193,Z2193⟩,⟨Z3165,Z7087,Z3165,Z3165⟩⟩,⟨⟨(R Z723 u74 74),Z5042,(R (R (R (R Z7719 u52 52) u89 89) u116 116) u119 119),(R Z723 u74 74)⟩,⟨(R u96 Z1606 96),Z5816,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u112 Z2376 112),Z6704,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3385,(R Z7315 u75 75),Z3385,Z3385⟩⟩,⟨⟨(R Z1040 u116 116),Z5254,Z7794,(R Z1040 u116 116)⟩,⟨Z1846,Z6067,Z1846,Z1846⟩,⟨(R u51 (R u49 Z2590 49) 51),(R (R Z6835 u89 89) u119 119),(R u51 (R u49 Z2590 49) 51),(R u51 (R u49 Z2590 49) 51)⟩,⟨Z3618,(R (R Z7393 u75 75) u119 119),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),Z3882,(R Z7580 u89 89),(R (R Z191 u66 66) u67 67)⟩,⟨(R u96 Z1236 96),Z5555,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R Z2024 u119 119),Z6418,(R Z2024 u119 119),(R Z2024 u119 119)⟩,⟨Z3009,(R Z6982 u89 89),Z3009,Z3009⟩⟩,⟨⟨Z404,Z4924,Z7659,Z404⟩,⟨Z1466,Z5702,Z1466,Z1466⟩,⟨(R u48 Z2243 48),(R (R Z6580 u52 52) u116 116),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3210,Z7108,Z3210,Z3210⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5089,Z7739,(R u112 (R u96 Z813 96) 112)⟩,⟨(R u96 Z1651 96),Z5862,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u48 Z2409 48),Z6734,(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3434,(R Z7335 u75 75),Z3434,Z3434⟩⟩,⟨⟨(R (R Z1093 u69 69) u81 81),Z5302,(R (R (R Z7818 u52 52) u105 105) u116 116),(R (R Z1093 u69 69) u81 81)⟩,⟨(R (R Z1894 u33 33) u53 53),Z6118,(R (R Z1894 u33 33) u53 53),(R (R Z1894 u33 33) u53 53)⟩,⟨(R (R Z2757 u50 50) u53 53),Z6862,(R (R Z2757 u50 50) u53 53),(R (R Z2757 u50 50) u53 53)⟩,⟨Z3666,Z7504,Z3666,Z3666⟩⟩⟩,⟨⟨⟨Z262,Z4761,Z7603,Z262⟩,⟨(R u10 Z1315 10),Z5582,(R u10 Z1315 10),(R u10 Z1315 10)⟩,⟨(R u48 Z2050 48),Z6455,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R Z3074 u52 52),Z7004,(R Z3074 u52 52),(R Z3074 u52 52)⟩⟩,⟨⟨Z530,Z4959,Z7679,Z530⟩,⟨(R u32 Z1522 32),Z5741,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u112 Z2281 112),Z6626,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨(R u48 (R u32 Z3280 32) 48),(R Z7130 u105 105),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨(R Z931 u81 81),Z5133,(R (R Z7758 u52 52) u116 116),(R Z931 u81 81)⟩,⟨Z1750,Z5974,Z1750,Z1750⟩,⟨(R u48 Z2463 48),(R Z6776 u75 75),(R u48 Z2463 48),(R u48 Z2463 48)⟩,⟨Z3491,(R (R (R Z7356 u52 52) u75 75) u116 116),Z3491,Z3491⟩⟩,⟨⟨Z1126,Z5423,(R (R (R Z7837 u52 52) u116 116) u119 119),Z1126⟩,⟨Z1931,(R Z6156 u119 119),Z1931,Z1931⟩,⟨Z2796,Z6887,Z2796,Z2796⟩,⟨Z3735,Z7523,Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z3828,Z7545,(R u1 Z45 1)⟩,⟨Z1163,Z5477,Z1163,Z1163⟩,⟨Z1968,(R (R Z6278 u75 75) u119 119),Z1968,Z1968⟩,⟨(R (R Z2942 u89 89) u105 105),Z6949,(R (R Z2942 u89 89) u105 105),(R (R Z2942 u89 89) u105 105)⟩⟩,⟨⟨Z309,Z4818,Z7626,Z309⟩,⟨Z1376,Z5623,Z1376,Z1376⟩,⟨(R u10 Z2156 10),(R Z6496 u89 89),(R u10 Z2156 10),(R u10 Z2156 10)⟩,⟨Z3141,(R Z7033 u119 119),Z3141,Z3141⟩⟩,⟨⟨(R u77 Z648 77),Z4997,(R Z7704 u89 89),(R u77 Z648 77)⟩,⟨(R u32 Z1576 32),Z5799,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨Z2348,(R (R Z6666 u52 52) u116 116),Z2348,Z2348⟩,⟨Z3337,(R (R Z7162 u52 52) u116 116),Z3337,Z3337⟩⟩,⟨⟨Z1003,Z5229,(R Z7781 u105 105),Z1003⟩,⟨(R (R (R Z1817 u67 67) u97 97) u115 115),Z6032,(R (R (R Z1817 u67 67) u97 97) u115 115),(R (R (R Z1817 u67 67) u97 97) u115 115)⟩,⟨(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115),Z6816,(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115)⟩,⟨Z3561,(R (R Z7381 u75 75) u105 105),Z3561,Z3561⟩⟩⟩,⟨⟨⟨Z161,Z3866,(R Z7563 u119 119),Z161⟩,⟨Z1201,Z5518,Z1201,Z1201⟩,⟨Z1993,(R (R Z6378 u52 52) u116 116),Z1993,Z1993⟩,⟨Z2993,(R Z6967 u119 119),Z2993,Z2993⟩⟩,⟨⟨(R (R Z352 u67 67) u69 69),Z4901,Z7647,(R (R Z352 u67 67) u69 69)⟩,⟨(R u32 Z1430 32),Z5677,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2204,(R Z6544 u105 105),Z2204,Z2204⟩,⟨Z3182,(R Z7091 u119 119),Z3182,Z3182⟩⟩,⟨⟨Z743,Z5051,(R (R Z7723 u89 89) u119 119),Z743⟩,⟨(R u32 Z1633 32),Z5833,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u112 Z2387 112),Z6713,(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3395,(R (R Z7321 u75 75) u89 89),Z3395,Z3395⟩⟩,⟨⟨Z1056,Z5276,(R (R Z7799 u105 105) u119 119),Z1056⟩,⟨Z1857,(R (R Z6078 u52 52) u116 116),Z1857,Z1857⟩,⟨(R u113 Z2714 113),Z6843,(R u113 Z2714 113),(R u113 Z2714 113)⟩,⟨Z3633,Z7491,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4734,(R (R Z7584 u89 89) u119 119),(R u1 Z201 1)⟩,⟨(R u96 Z1244 96),Z5563,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R Z2028 u119 119),(R (R Z6428 u52 52) u116 116),(R Z2028 u119 119),(R Z2028 u119 119)⟩,⟨(R u51 Z3019 51),(R Z6987 u89 89),(R u51 Z3019 51),(R u51 Z3019 51)⟩⟩,⟨⟨(R u10 Z475 10),Z4929,Z7664,(R u10 Z475 10)⟩,⟨(R Z1489 u13 13),Z5707,(R Z1489 u13 13),(R Z1489 u13 13)⟩,⟨(R u48 Z2253 48),Z6592,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3233,(R Z7114 u119 119),Z3233,Z3233⟩⟩,⟨⟨Z883,Z5095,Z7743,Z883⟩,⟨(R u96 Z1655 96),Z5868,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2428 112),Z6738,(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3452,(R (R Z7339 u75 75) u119 119),Z3452,Z3452⟩⟩,⟨⟨Z1101,Z5312,(R (R (R Z7822 u52 52) u105 105) u116 116),Z1101⟩,⟨Z1900,(R Z6126 u89 89),Z1900,Z1900⟩,⟨Z2779,(R (R Z6869 u52 52) u116 116),Z2779,Z2779⟩,⟨Z3680,(R Z7508 u119 119),Z3680,Z3680⟩⟩⟩,⟨⟨⟨Z272,Z4772,(R Z7608 u119 119),Z272⟩,⟨(R u10 Z1327 10),Z5586,(R u10 Z1327 10),(R u10 Z1327 10)⟩,⟨(R u112 Z2065 112),Z6464,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z3081,(R Z7009 u105 105),Z3081,Z3081⟩⟩,⟨⟨(R Z534 u9 9),Z4971,(R Z7688 u89 89),(R Z534 u9 9)⟩,⟨(R u32 Z1533 32),Z5748,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2295,(R Z6634 u105 105),Z2295,Z2295⟩,⟨(R u112 (R u96 Z3306 96) 112),Z7135,(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨Z936,Z5164,Z7762,Z936⟩,⟨(R (R Z1761 u66 66) u97 97),Z5983,(R (R Z1761 u66 66) u97 97),(R (R Z1761 u66 66) u97 97)⟩,⟨(R u112 Z2474 112),Z6794,(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3500,(R Z7362 u75 75),Z3500,Z3500⟩⟩,⟨⟨Z1130,Z5432,(R (R Z7841 u52 52) u116 116),Z1130⟩,⟨Z1941,Z6164,Z1941,Z1941⟩,⟨(R u51 Z2806 51),Z6891,(R u51 Z2806 51),(R u51 Z2806 51)⟩,⟨Z3755,Z7528,Z3755,Z3755⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3761,Z7534,(R u1 Z8 1)⟩,⟨Z1139,Z5437,Z7847,Z1139⟩,⟨Z1953,(R Z6246 u75 75),Z1953,Z1953⟩,⟨Z2856,Z6898,Z2856,Z2856⟩⟩,⟨⟨(R (R Z294 u66 66) u69 69),Z4779,(R (R Z7614 u105 105) u119 119),(R (R Z294 u66 66) u69 69)⟩,⟨(R Z1355 u89 89),Z5599,(R Z1355 u89 89),(R Z1355 u89 89)⟩,⟨(R u112 Z2074 112),Z6474,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z3105,(R Z7019 u105 105),Z3105,Z3105⟩⟩,⟨⟨(R u10 Z568 10),Z4981,(R (R Z7693 u89 89) u119 119),(R u10 Z568 10)⟩,⟨(R u96 Z1548 96),Z5764,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2309,(R Z6644 u105 105),Z2309,Z2309⟩,⟨Z3319,(R (R Z7146 u52 52) u116 116),Z3319,Z3319⟩⟩,⟨⟨(R u51 Z955 51),Z5189,Z7768,(R u51 Z955 51)⟩,⟨(R u51 Z1771 51),Z5998,(R u51 Z1771 51),(R u51 Z1771 51)⟩,⟨(R u112 Z2479 112),(R (R Z6800 u52 52) u116 116),(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3521,(R Z7369 u75 75),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3847,(R Z7551 u105 105),(R u1 Z99 1)⟩,⟨Z1180,Z5484,Z1180,Z1180⟩,⟨Z1973,(R Z6292 u75 75),Z1973,Z1973⟩,⟨Z2965,(R Z6955 u119 119),Z2965,Z2965⟩⟩,⟨⟨Z320,Z4848,(R Z7635 u89 89),Z320⟩,⟨(R (R Z1407 u75 75) u89 89),Z5636,(R (R Z1407 u75 75) u89 89),(R (R Z1407 u75 75) u89 89)⟩,⟨(R (R Z2185 u74 74) u105 105),(R (R Z6508 u89 89) u105 105),(R (R Z2185 u74 74) u105 105),(R (R Z2185 u74 74) u105 105)⟩,⟨Z3154,(R (R (R Z7062 u52 52) u75 75) u116 116),Z3154,Z3154⟩⟩,⟨⟨(R u77 (R u73 Z657 73) 77),Z5022,(R (R (R (R Z7712 u52 52) u89 89) u105 105) u116 116),(R u77 (R u73 Z657 73) 77)⟩,⟨(R u32 Z1582 32),Z5809,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u48 Z2359 48),(R Z6676 u119 119),(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3355,Z7171,Z3355,Z3355⟩⟩,⟨⟨Z1018,Z5240,(R (R Z7786 u52 52) u116 116),Z1018⟩,⟨Z1827,Z6054,Z1827,Z1827⟩,⟨(R u113 Z2557 113),Z6824,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3595,(R (R (R Z7386 u52 52) u75 75) u116 116),Z3595,Z3595⟩⟩⟩,⟨⟨⟨Z184,Z3872,(R Z7571 u105 105),Z184⟩,⟨(R u32 Z1216 32),Z5529,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z2004,Z6392,Z2004,Z2004⟩,⟨Z2998,Z6973,Z2998,Z2998⟩⟩,⟨⟨Z377,Z4912,Z7652,Z377⟩,⟨(R u96 Z1445 96),Z5683,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2232,Z6560,Z2232,Z2232⟩,⟨Z3193,(R Z7100 u105 105),Z3193,Z3193⟩⟩,⟨⟨(R u77 Z766 77),Z5058,(R Z7730 u89 89),(R u77 Z766 77)⟩,⟨(R u96 Z1644 96),Z5850,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2401,Z6721,Z2401,Z2401⟩,⟨Z3417,(R Z7327 u75 75),Z3417,Z3417⟩⟩,⟨⟨(R (R Z1068 u17 17) u53 53),Z5286,(R (R Z7806 u52 52) u116 116),(R (R Z1068 u17 17) u53 53)⟩,⟨(R Z1870 u116 116),Z6092,(R Z1870 u116 116),(R Z1870 u116 116)⟩,⟨Z2734,(R (R Z6850 u52 52) u116 116),Z2734,Z2734⟩,⟨Z3644,Z7496,Z3644,Z3644⟩⟩⟩,⟨⟨⟨Z249,Z4742,(R (R Z7591 u52 52) u116 116),Z249⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z5569,(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨(R u48 Z2038 48),Z6442,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R Z3047 u115 115),Z6996,(R Z3047 u115 115),(R Z3047 u115 115)⟩⟩,⟨⟨(R u10 (R Z484 u9 9) 10),Z4935,(R Z7671 u105 105),(R u10 (R Z484 u9 9) 10)⟩,⟨(R u77 Z1506 77),Z5726,(R u77 Z1506 77),(R u77 Z1506 77)⟩,⟨(R u48 Z2261 48),(R Z6604 u105 105),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3250,(R (R Z7121 u89 89) u105 105),Z3250,Z3250⟩⟩,⟨⟨(R (R Z907 u17 17) u50 50),Z5108,(R Z7749 u105 105),(R (R Z907 u17 17) u50 50)⟩,⟨Z1723,Z5879,Z1723,Z1723⟩,⟨(R u112 Z2433 112),Z6745,(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3460,(R (R (R Z7346 u75 75) u89 89) u105 105),Z3460,Z3460⟩⟩,⟨⟨Z1113,Z5362,(R (R Z7829 u105 105) u119 119),Z1113⟩,⟨(R (R Z1922 u69 69) u97 97),Z6138,(R (R Z1922 u69 69) u97 97),(R (R Z1922 u69 69) u97 97)⟩,⟨Z2784,(R Z6874 u119 119),Z2784,Z2784⟩,⟨Z3701,(R Z7514 u89 89),Z3701,Z3701⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3810,Z7538,(R u1 Z38 1)⟩,⟨Z1144,Z5442,Z1144,Z1144⟩,⟨Z1957,(R Z6260 u75 75),Z1957,Z1957⟩,⟨(R (R Z2887 u116 116) u119 119),(R Z6922 u75 75),(R (R Z2887 u116 116) u119 119),(R (R Z2887 u116 116) u119 119)⟩⟩,⟨⟨(R (R Z298 u66 66) u69 69),Z4804,(R (R Z7618 u52 52) u116 116),(R (R Z298 u66 66) u69 69)⟩,⟨(R Z1359 u74 74),Z5606,(R Z1359 u74 74),(R Z1359 u74 74)⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),(R Z6480 u119 119),(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨Z3121,(R (R Z7024 u52 52) u116 116),Z3121,Z3121⟩⟩,⟨⟨(R (R Z612 u74 74) u75 75),Z4986,(R Z7697 u89 89),(R (R Z612 u74 74) u75 75)⟩,⟨(R u96 Z1558 96),Z5784,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z2329,(R Z6652 u105 105),Z2329,Z2329⟩,⟨Z3325,(R Z7155 u105 105),Z3325,Z3325⟩⟩,⟨⟨(R (R Z984 u81 81) u115 115),Z5208,Z7774,(R (R Z984 u81 81) u115 115)⟩,⟨Z1783,Z6012,Z1783,Z1783⟩,⟨(R u112 Z2483 112),Z6805,(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3528,(R Z7374 u75 75),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3858,(R (R Z7555 u52 52) u116 116),(R u1 Z103 1)⟩,⟨Z1191,Z5503,Z1191,Z1191⟩,⟨Z1977,(R Z6360 u89 89),Z1977,Z1977⟩,⟨Z2978,Z6959,Z2978,Z2978⟩⟩,⟨⟨Z335,Z4870,(R (R Z7639 u89 89) u119 119),Z335⟩,⟨(R Z1411 u75 75),Z5645,(R Z1411 u75 75),(R Z1411 u75 75)⟩,⟨Z2189,(R (R Z6518 u89 89) u119 119),Z2189,Z2189⟩,⟨Z3158,(R Z7084 u89 89),Z3158,Z3158⟩⟩,⟨⟨(R Z695 u13 13),Z5038,(R (R Z7716 u89 89) u105 105),(R Z695 u13 13)⟩,⟨(R u96 Z1603 96),Z5813,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u48 Z2363 48),(R Z6692 u119 119),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3376,(R Z7311 u75 75),Z3376,Z3376⟩⟩,⟨⟨(R Z1037 u116 116),Z5247,(R Z7791 u119 119),(R Z1037 u116 116)⟩,⟨(R Z1843 u52 52),Z6062,(R Z1843 u52 52),(R Z1843 u52 52)⟩,⟨(R u51 (R u49 Z2587 49) 51),(R Z6831 u89 89),(R u51 (R u49 Z2587 49) 51),(R u51 (R u49 Z2587 49) 51)⟩,⟨Z3615,(R Z7390 u75 75),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u67 67),Z3878,Z7576,(R (R Z188 u66 66) u67 67)⟩,⟨(R u96 Z1229 96),Z5540,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2016,Z6404,Z2016,Z2016⟩,⟨Z3006,(R Z6978 u119 119),Z3006,Z3006⟩⟩,⟨⟨Z382,Z4921,(R Z7656 u119 119),Z382⟩,⟨(R u96 Z1456 96),Z5693,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R (R Z2239 u75 75) u105 105),(R Z6574 u105 105),(R (R Z2239 u75 75) u105 105),(R (R Z2239 u75 75) u105 105)⟩,⟨Z3206,Z7104,Z3206,Z3206⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5067,Z7736,(R u48 (R u32 Z793 32) 48)⟩,⟨(R u96 Z1648 96),Z5857,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u48 Z2405 48),Z6726,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3424,(R Z7331 u75 75),Z3424,Z3424⟩⟩,⟨⟨Z1083,Z5298,(R Z7812 u119 119),Z1083⟩,⟨Z1880,Z6100,Z1880,Z1880⟩,⟨Z2754,Z6858,Z2754,Z2754⟩,⟨Z3660,Z7500,Z3660,Z3660⟩⟩⟩,⟨⟨⟨Z256,Z4751,(R (R Z7599 u52 52) u116 116),Z256⟩,⟨(R u10 Z1310 10),Z5579,(R u10 Z1310 10),(R u10 Z1310 10)⟩,⟨(R u48 Z2045 48),(R Z6450 u89 89),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z3052,Z7001,Z3052,Z3052⟩⟩,⟨⟨Z521,Z4946,(R (R Z7676 u52 52) u116 116),Z521⟩,⟨(R Z1514 u89 89),Z5731,(R Z1514 u89 89),(R Z1514 u89 89)⟩,⟨(R u112 Z2275 112),Z6618,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨(R Z3262 u119 119),(R Z7125 u89 89),(R Z3262 u119 119),(R Z3262 u119 119)⟩⟩,⟨⟨Z924,Z5123,(R (R (R Z7755 u52 52) u116 116) u119 119),Z924⟩,⟨(R (R Z1736 u33 33) u50 50),Z5950,(R (R Z1736 u33 33) u50 50),(R (R Z1736 u33 33) u50 50)⟩,⟨(R u112 Z2437 112),(R (R Z6768 u75 75) u89 89),(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3465,(R (R Z7351 u75 75) u89 89),Z3465,Z3465⟩⟩,⟨⟨Z1122,Z5417,(R (R Z7834 u52 52) u116 116),Z1122⟩,⟨Z1927,Z6150,Z1927,Z1927⟩,⟨(R u51 Z2793 51),(R Z6879 u119 119),(R u51 Z2793 51),(R u51 Z2793 51)⟩,⟨Z3719,(R (R Z7518 u89 89) u119 119),Z3719,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z3823,(R Z7542 u119 119),(R u1 Z42 1)⟩,⟨Z1148,Z5473,Z1148,Z1148⟩,⟨Z1963,(R (R (R Z6270 u52 52) u75 75) u116 116),Z1963,Z1963⟩,⟨(R u113 Z2921 113),(R (R Z6928 u75 75) u119 119),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z303,Z4814,(R (R Z7622 u52 52) u116 116),Z303⟩,⟨Z1372,Z5618,Z1372,Z1372⟩,⟨Z2144,Z6488,Z2144,Z2144⟩,⟨Z3133,Z7028,Z3133,Z3133⟩⟩,⟨⟨(R Z617 u74 74),Z4993,(R (R Z7701 u89 89) u119 119),(R Z617 u74 74)⟩,⟨(R u32 Z1573 32),Z5794,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u77 Z2336 77),(R (R (R Z6660 u52 52) u116 116) u119 119),(R u77 Z2336 77),(R u77 Z2336 77)⟩,⟨Z3331,(R (R (R Z7159 u52 52) u116 116) u119 119),Z3331,Z3331⟩⟩,⟨⟨Z989,Z5221,(R (R Z7778 u105 105) u119 119),Z989⟩,⟨(R (R Z1812 u97 97) u115 115),Z6026,(R (R Z1812 u97 97) u115 115),(R (R Z1812 u97 97) u115 115)⟩,⟨(R u113 Z2507 113),(R (R Z6812 u52 52) u116 116),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3557,(R (R Z7378 u75 75) u105 105),Z3557,Z3557⟩⟩⟩,⟨⟨⟨Z149,Z3862,Z7560,Z149⟩,⟨(R Z1198 u119 119),Z5514,(R Z1198 u119 119),(R Z1198 u119 119)⟩,⟨Z1989,Z6372,Z1989,Z1989⟩,⟨Z2988,(R Z6964 u105 105),Z2988,Z2988⟩⟩,⟨⟨(R (R Z348 u67 67) u69 69),Z4888,Z7644,(R (R Z348 u67 67) u69 69)⟩,⟨(R u32 Z1419 32),Z5671,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2199,(R Z6530 u89 89),Z2199,Z2199⟩,⟨Z3175,(R Z7088 u105 105),Z3175,Z3175⟩⟩,⟨⟨Z724,Z5045,(R (R (R Z7720 u52 52) u89 89) u116 116),Z724⟩,⟨(R u96 Z1607 96),Z5830,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u112 Z2377 112),Z6708,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3392,(R (R Z7316 u75 75) u119 119),Z3392,Z3392⟩⟩,⟨⟨(R Z1041 u116 116),Z5256,Z7796,(R Z1041 u116 116)⟩,⟨Z1848,Z6070,Z1848,Z1848⟩,⟨(R u51 (R u49 Z2591 49) 51),(R Z6837 u89 89),(R u51 (R u49 Z2591 49) 51),(R u51 (R u49 Z2591 49) 51)⟩,⟨Z3619,(R (R Z7394 u75 75) u119 119),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R Z192 u67 67),Z3885,(R (R Z7581 u89 89) u105 105),(R Z192 u67 67)⟩,⟨(R u96 Z1238 96),Z5558,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2025,(R Z6422 u105 105),Z2025,Z2025⟩,⟨(R u51 Z3016 51),(R Z6983 u89 89),(R u51 Z3016 51),(R u51 Z3016 51)⟩⟩,⟨⟨Z405,Z4925,(R Z7660 u105 105),Z405⟩,⟨Z1473,Z5704,Z1473,Z1473⟩,⟨(R u48 Z2247 48),Z6582,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3222,(R Z7111 u105 105),Z3222,Z3222⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5090,Z7740,(R u112 (R u96 Z819 96) 112)⟩,⟨(R u96 Z1652 96),Z5864,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u48 Z2410 48),Z6735,(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3437,(R (R Z7336 u75 75) u105 105),Z3437,Z3437⟩⟩,⟨⟨(R (R Z1094 u69 69) u81 81),Z5307,(R (R (R (R Z7819 u52 52) u105 105) u116 116) u119 119),(R (R Z1094 u69 69) u81 81)⟩,⟨(R (R Z1896 u33 33) u53 53),Z6120,(R (R Z1896 u33 33) u53 53),(R (R Z1896 u33 33) u53 53)⟩,⟨(R Z2758 u53 53),(R (R (R Z6863 u52 52) u105 105) u116 116),(R Z2758 u53 53),(R Z2758 u53 53)⟩,⟨Z3668,(R Z7505 u105 105),Z3668,Z3668⟩⟩⟩,⟨⟨⟨Z263,Z4762,(R Z7605 u105 105),Z263⟩,⟨Z1316,Z5583,Z1316,Z1316⟩,⟨(R u112 Z2058 112),Z6457,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z3075,(R Z7005 u119 119),Z3075,Z3075⟩⟩,⟨⟨Z531,Z4961,Z7680,Z531⟩,⟨(R u32 Z1523 32),Z5742,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u112 Z2285 112),Z6628,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨(R u48 (R u32 Z3283 32) 48),(R (R Z7131 u52 52) u116 116),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨(R (R Z932 u66 66) u81 81),Z5137,(R Z7759 u119 119),(R (R Z932 u66 66) u81 81)⟩,⟨Z1752,Z5978,Z1752,Z1752⟩,⟨(R u48 Z2471 48),(R Z6777 u75 75),(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3493,(R Z7357 u75 75),Z3493,Z3493⟩⟩,⟨⟨Z1127,Z5427,(R (R (R Z7838 u52 52) u116 116) u119 119),Z1127⟩,⟨Z1932,Z6158,Z1932,Z1932⟩,⟨Z2797,Z6888,Z2797,Z2797⟩,⟨Z3739,(R Z7524 u105 105),Z3739,Z3739⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z3829,(R (R (R Z7546 u52 52) u105 105) u116 116),(R u1 Z89 1)⟩,⟨Z1164,Z5478,Z1164,Z1164⟩,⟨Z1969,(R Z6284 u75 75),Z1969,Z1969⟩,⟨Z2946,Z6950,Z2946,Z2946⟩⟩,⟨⟨Z310,Z4819,(R Z7629 u119 119),Z310⟩,⟨Z1380,Z5624,Z1380,Z1380⟩,⟨Z2176,(R Z6498 u89 89),Z2176,Z2176⟩,⟨Z3146,(R Z7055 u75 75),Z3146,Z3146⟩⟩,⟨⟨(R u77 (R u73 Z650 73) 77),Z4999,(R (R Z7705 u89 89) u105 105),(R u77 (R u73 Z650 73) 77)⟩,⟨(R u32 Z1578 32),Z5801,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u48 Z2349 48),(R (R Z6668 u52 52) u116 116),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3339,(R Z7163 u119 119),Z3339,Z3339⟩⟩,⟨⟨(R Z1014 u52 52),Z5230,(R (R Z7782 u52 52) u116 116),(R Z1014 u52 52)⟩,⟨Z1818,(R Z6038 u75 75),Z1818,Z1818⟩,⟨(R u113 Z2553 113),Z6817,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3564,(R (R Z7382 u75 75) u105 105),Z3564,Z3564⟩⟩⟩,⟨⟨⟨Z162,Z3868,Z7564,Z162⟩,⟨(R u32 Z1203 32),Z5519,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z1996,(R (R Z6380 u52 52) u116 116),Z1996,Z1996⟩,⟨Z2994,Z6968,Z2994,Z2994⟩⟩,⟨⟨Z353,Z4903,(R Z7648 u119 119),Z353⟩,⟨(R u32 Z1431 32),Z5678,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2205,(R (R Z6546 u52 52) u116 116),Z2205,Z2205⟩,⟨Z3184,Z7093,Z3184,Z3184⟩⟩,⟨⟨(R Z747 u13 13),Z5053,(R Z7724 u89 89),(R Z747 u13 13)⟩,⟨(R u32 Z1636 32),Z5834,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u112 Z2388 112),(R Z6715 u75 75),(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3397,(R Z7322 u75 75),Z3397,Z3397⟩⟩,⟨⟨(R Z1063 u17 17),Z5277,(R Z7801 u105 105),(R Z1063 u17 17)⟩,⟨Z1859,(R (R Z6080 u52 52) u116 116),Z1859,Z1859⟩,⟨(R u113 Z2724 113),(R Z6844 u119 119),(R u113 Z2724 113),(R u113 Z2724 113)⟩,⟨Z3635,Z7492,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4735,(R Z7585 u89 89),(R u1 Z206 1)⟩,⟨(R u96 Z1245 96),Z5564,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R Z2029 u119 119),Z6430,(R Z2029 u119 119),(R Z2029 u119 119)⟩,⟨Z3032,(R (R Z6988 u89 89) u119 119),Z3032,Z3032⟩⟩,⟨⟨(R u10 Z478 10),Z4930,(R (R (R Z7667 u52 52) u105 105) u116 116),(R u10 Z478 10)⟩,⟨(R Z1490 u13 13),Z5712,(R Z1490 u13 13),(R Z1490 u13 13)⟩,⟨(R u48 Z2254 48),Z6594,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3234,Z7115,Z3234,Z3234⟩⟩,⟨⟨Z894,Z5096,(R Z7744 u119 119),Z894⟩,⟨(R u96 Z1656 96),Z5869,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u112 Z2429 112),Z6739,(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3454,(R Z7341 u75 75),Z3454,Z3454⟩⟩,⟨⟨Z1102,Z5314,(R (R Z7823 u105 105) u119 119),Z1102⟩,⟨Z1905,(R Z6128 u89 89),Z1905,Z1905⟩,⟨Z2780,(R (R (R Z6870 u52 52) u116 116) u119 119),Z2780,Z2780⟩,⟨Z3684,Z7510,Z3684,Z3684⟩⟩⟩,⟨⟨⟨Z287,Z4774,Z7609,Z287⟩,⟨Z1329,Z5591,Z1329,Z1329⟩,⟨(R u112 Z2067 112),(R Z6466 u105 105),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z3082,(R (R Z7010 u52 52) u116 116),Z3082,Z3082⟩⟩,⟨⟨(R Z536 u9 9),Z4973,(R Z7689 u89 89),(R Z536 u9 9)⟩,⟨(R u32 Z1534 32),Z5749,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2300,(R Z6636 u105 105),Z2300,Z2300⟩,⟨(R u112 (R u96 Z3309 96) 112),(R Z7138 u105 105),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨Z941,Z5166,(R Z7763 u119 119),Z941⟩,⟨(R (R Z1762 u66 66) u97 97),(R Z5986 u89 89),(R (R Z1762 u66 66) u97 97),(R (R Z1762 u66 66) u97 97)⟩,⟨(R u112 Z2475 112),(R Z6795 u89 89),(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3506,(R (R Z7363 u75 75) u105 105),Z3506,Z3506⟩⟩,⟨⟨Z1131,Z5433,(R (R Z7842 u52 52) u116 116),Z1131⟩,⟨Z1943,Z6166,Z1943,Z1943⟩,⟨Z2807,Z6892,Z2807,Z2807⟩,⟨Z3756,Z7530,Z3756,Z3756⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33),Z3762,(R Z7535 u119 119),(R (R (R (R u1 Z18 1) u9 9) u17 17) u33 33)⟩,⟨Z1140,Z5438,(R Z7850 u119 119),Z1140⟩,⟨Z1954,(R Z6248 u75 75),Z1954,Z1954⟩,⟨(R Z2861 u52 52),Z6899,(R Z2861 u52 52),(R Z2861 u52 52)⟩⟩,⟨⟨(R (R Z295 u66 66) u69 69),Z4783,(R Z7615 u105 105),(R (R Z295 u66 66) u69 69)⟩,⟨(R (R Z1356 u74 74) u89 89),Z5601,(R (R Z1356 u74 74) u89 89),(R (R Z1356 u74 74) u89 89)⟩,⟨(R u112 Z2076 112),Z6476,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z3108,(R Z7020 u105 105),Z3108,Z3108⟩⟩,⟨⟨(R u10 Z569 10),Z4982,(R Z7694 u89 89),(R u10 Z569 10)⟩,⟨(R u96 Z1549 96),Z5767,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2312,(R Z6646 u105 105),Z2312,Z2312⟩,⟨Z3321,(R (R (R Z7152 u52 52) u105 105) u116 116),Z3321,Z3321⟩⟩,⟨⟨(R u51 Z956 51),Z5192,(R (R Z7770 u52 52) u116 116),(R u51 Z956 51)⟩,⟨(R u51 Z1773 51),(R Z6002 u105 105),(R u51 Z1773 51),(R u51 Z1773 51)⟩,⟨(R u112 Z2480 112),Z6801,(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3522,(R (R (R Z7371 u52 52) u75 75) u116 116),Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3848,(R (R Z7552 u52 52) u116 116),(R u1 Z100 1)⟩,⟨Z1185,Z5487,Z1185,Z1185⟩,⟨Z1974,Z6350,Z1974,Z1974⟩,⟨(R (R Z2970 u50 50) u57 57),Z6956,(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩⟩,⟨⟨Z323,Z4853,(R (R Z7636 u89 89) u105 105),Z323⟩,⟨(R Z1408 u89 89),Z5637,(R Z1408 u89 89),(R Z1408 u89 89)⟩,⟨(R (R Z2186 u74 74) u105 105),(R (R (R Z6510 u52 52) u89 89) u116 116),(R (R Z2186 u74 74) u105 105),(R (R Z2186 u74 74) u105 105)⟩,⟨Z3155,(R (R Z7064 u75 75) u119 119),Z3155,Z3155⟩⟩,⟨⟨(R u77 (R u73 Z663 73) 77),Z5028,(R (R Z7713 u89 89) u105 105),(R u77 (R u73 Z663 73) 77)⟩,⟨(R u96 Z1599 96),Z5810,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u48 Z2360 48),Z6680,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3359,(R Z7307 u75 75),Z3359,Z3359⟩⟩,⟨⟨Z1021,Z5241,(R Z7787 u119 119),Z1021⟩,⟨Z1831,Z6056,Z1831,Z1831⟩,⟨(R u113 Z2558 113),Z6826,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3596,(R (R (R Z7387 u52 52) u75 75) u116 116),Z3596,Z3596⟩⟩⟩,⟨⟨⟨Z185,Z3873,(R (R Z7572 u52 52) u116 116),Z185⟩,⟨(R u32 Z1218 32),Z5530,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2007,Z6394,Z2007,Z2007⟩,⟨Z2999,(R Z6975 u105 105),Z2999,Z2999⟩⟩,⟨⟨Z378,Z4915,(R Z7653 u105 105),Z378⟩,⟨(R u96 Z1446 96),Z5688,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R Z2236 u105 105),Z6568,(R Z2236 u105 105),(R Z2236 u105 105)⟩,⟨Z3194,(R (R Z7101 u52 52) u116 116),Z3194,Z3194⟩⟩,⟨⟨(R Z775 u75 75),Z5061,Z7733,(R Z775 u75 75)⟩,⟨(R u96 Z1645 96),Z5852,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u48 Z2402 48),Z6723,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3418,(R (R Z7328 u75 75) u119 119),Z3418,Z3418⟩⟩,⟨⟨Z1070,Z5287,(R (R Z7807 u52 52) u116 116),Z1070⟩,⟨Z1871,Z6094,Z1871,Z1871⟩,⟨Z2748,Z6851,Z2748,Z2748⟩,⟨Z3651,(R Z7497 u119 119),Z3651,Z3651⟩⟩⟩,⟨⟨⟨Z250,Z4745,(R Z7593 u119 119),Z250⟩,⟨(R (R (R Z1279 u9 9) u17 17) u57 57),Z5570,(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨(R u48 Z2039 48),Z6444,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R Z3049 u115 115),(R Z6997 u119 119),(R Z3049 u115 115),(R Z3049 u115 115)⟩⟩,⟨⟨Z518,Z4936,(R (R Z7673 u52 52) u116 116),Z518⟩,⟨Z1507,Z5727,Z1507,Z1507⟩,⟨(R u112 Z2269 112),(R (R Z6606 u52 52) u116 116),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3256,(R (R (R Z7122 u52 52) u89 89) u116 116),Z3256,Z3256⟩⟩,⟨⟨(R (R Z908 u17 17) u50 50),Z5117,(R (R Z7750 u105 105) u119 119),(R (R Z908 u17 17) u50 50)⟩,⟨(R (R Z1733 u33 33) u50 50),Z5883,(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨(R u112 Z2434 112),Z6747,(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3462,(R (R (R (R Z7347 u52 52) u75 75) u89 89) u116 116),Z3462,Z3462⟩⟩,⟨⟨Z1114,Z5389,(R Z7831 u105 105),Z1114⟩,⟨(R (R Z1923 u69 69) u97 97),(R Z6142 u105 105),(R (R Z1923 u69 69) u97 97),(R (R Z1923 u69 69) u97 97)⟩,⟨Z2785,Z6875,Z2785,Z2785⟩,⟨Z3703,(R (R Z7515 u89 89) u105 105),Z3703,Z3703⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3813,(R Z7539 u105 105),(R u1 Z39 1)⟩,⟨Z1145,Z5451,Z1145,Z1145⟩,⟨Z1958,(R Z6262 u75 75),Z1958,Z1958⟩,⟨(R (R Z2888 u116 116) u119 119),(R Z6923 u75 75),(R (R Z2888 u116 116) u119 119),(R (R Z2888 u116 116) u119 119)⟩⟩,⟨⟨(R Z299 u66 66),Z4805,(R (R (R Z7619 u52 52) u116 116) u119 119),(R Z299 u66 66)⟩,⟨Z1360,Z5607,Z1360,Z1360⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),Z6482,(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨(R (R Z3127 u53 53) u57 57),(R (R Z7025 u52 52) u116 116),(R (R Z3127 u53 53) u57 57),(R (R Z3127 u53 53) u57 57)⟩⟩,⟨⟨(R (R Z613 u74 74) u75 75),Z4987,(R (R Z7698 u89 89) u105 105),(R (R Z613 u74 74) u75 75)⟩,⟨(R u96 Z1559 96),Z5785,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u77 Z2330 77),(R (R Z6654 u52 52) u116 116),(R u77 Z2330 77),(R u77 Z2330 77)⟩,⟨Z3326,(R Z7156 u105 105),Z3326,Z3326⟩⟩,⟨⟨(R (R (R Z985 u67 67) u81 81) u115 115),Z5209,Z7775,(R (R (R Z985 u67 67) u81 81) u115 115)⟩,⟨(R u51 Z1785 51),(R Z6014 u119 119),(R u51 Z1785 51),(R u51 Z1785 51)⟩,⟨(R u112 Z2484 112),Z6808,(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3531,(R Z7375 u75 75),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3859,(R (R Z7556 u52 52) u116 116),(R u1 Z104 1)⟩,⟨Z1195,Z5504,Z1195,Z1195⟩,⟨Z1978,Z6362,Z1978,Z1978⟩,⟨Z2979,Z6961,Z2979,Z2979⟩⟩,⟨⟨Z336,Z4875,(R Z7640 u89 89),Z336⟩,⟨(R (R Z1412 u75 75) u89 89),Z5648,(R (R Z1412 u75 75) u89 89),(R (R Z1412 u75 75) u89 89)⟩,⟨Z2191,(R (R Z6520 u89 89) u119 119),Z2191,Z2191⟩,⟨Z3163,Z7085,Z3163,Z3163⟩⟩,⟨⟨(R u77 Z706 77),Z5040,(R (R Z7717 u89 89) u105 105),(R u77 Z706 77)⟩,⟨(R u96 Z1604 96),Z5814,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u48 Z2364 48),(R Z6694 u119 119),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3378,(R (R Z7313 u75 75) u105 105),Z3378,Z3378⟩⟩,⟨⟨(R Z1038 u116 116),Z5249,(R Z7792 u119 119),(R Z1038 u116 116)⟩,⟨(R Z1844 u52 52),Z6064,(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨(R u51 (R u49 Z2588 49) 51),(R (R Z6832 u89 89) u105 105),(R u51 (R u49 Z2588 49) 51),(R u51 (R u49 Z2588 49) 51)⟩,⟨Z3616,(R Z7391 u75 75),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),Z3880,Z7577,(R (R Z189 u66 66) u67 67)⟩,⟨(R u96 Z1232 96),Z5541,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2018,(R Z6408 u89 89),Z2018,Z2018⟩,⟨(R u51 Z3007 51),Z6979,(R u51 Z3007 51),(R u51 Z3007 51)⟩⟩,⟨⟨Z401,Z4922,Z7657,Z401⟩,⟨(R u96 Z1457 96),Z5696,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R (R Z2241 u75 75) u105 105),(R Z6576 u105 105),(R (R Z2241 u75 75) u105 105),(R (R Z2241 u75 75) u105 105)⟩,⟨Z3207,Z7106,Z3207,Z3207⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5068,(R Z7737 u119 119),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u96 Z1649 96),Z5859,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u48 Z2406 48),(R Z6727 u119 119),(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3427,(R (R Z7332 u75 75) u89 89),Z3427,Z3427⟩⟩,⟨⟨(R (R Z1089 u69 69) u81 81),Z5299,(R Z7813 u119 119),(R (R Z1089 u69 69) u81 81)⟩,⟨(R (R Z1892 u33 33) u53 53),(R Z6106 u75 75),(R (R Z1892 u33 33) u53 53),(R (R Z1892 u33 33) u53 53)⟩,⟨(R (R Z2755 u50 50) u53 53),(R Z6859 u119 119),(R (R Z2755 u50 50) u53 53),(R (R Z2755 u50 50) u53 53)⟩,⟨Z3661,(R Z7501 u89 89),Z3661,Z3661⟩⟩⟩,⟨⟨⟨Z257,Z4754,Z7600,Z257⟩,⟨(R u10 Z1313 10),Z5580,(R u10 Z1313 10),(R u10 Z1313 10)⟩,⟨(R u48 Z2047 48),(R Z6452 u89 89),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z3068,(R Z7002 u105 105),Z3068,Z3068⟩⟩,⟨⟨Z522,Z4953,(R (R Z7677 u52 52) u116 116),Z522⟩,⟨Z1519,Z5737,Z1519,Z1519⟩,⟨(R u112 Z2279 112),Z6620,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3264,(R Z7127 u89 89),Z3264,Z3264⟩⟩,⟨⟨Z927,Z5125,(R (R Z7756 u52 52) u116 116),Z927⟩,⟨(R (R Z1737 u33 33) u50 50),Z5954,(R (R Z1737 u33 33) u50 50),(R (R Z1737 u33 33) u50 50)⟩,⟨(R u48 Z2456 48),(R Z6770 u75 75),(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3467,(R (R Z7352 u75 75) u89 89),Z3467,Z3467⟩⟩,⟨⟨Z1124,Z5418,(R (R Z7835 u52 52) u116 116),Z1124⟩,⟨Z1929,Z6152,Z1929,Z1929⟩,⟨(R u51 Z2794 51),Z6881,(R u51 Z2794 51),(R u51 Z2794 51)⟩,⟨Z3722,(R Z7521 u89 89),Z3722,Z3722⟩⟩⟩⟩,⟨⟨⟨⟨(R u10 (R u1 Z43 1) 10),Z3826,Z7543,(R u10 (R u1 Z43 1) 10)⟩,⟨Z1160,Z5474,Z1160,Z1160⟩,⟨Z1966,(R (R (R Z6272 u52 52) u75 75) u116 116),Z1966,Z1966⟩,⟨(R u113 Z2924 113),Z6946,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z307,Z4816,(R Z7623 u119 119),Z307⟩,⟨Z1374,Z5620,Z1374,Z1374⟩,⟨(R u10 Z2145 10),Z6492,(R u10 Z2145 10),(R u10 Z2145 10)⟩,⟨Z3134,(R Z7031 u119 119),Z3134,Z3134⟩⟩,⟨⟨(R u77 (R u73 Z645 73) 77),Z4994,(R Z7702 u89 89),(R u77 (R u73 Z645 73) 77)⟩,⟨(R u32 Z1574 32),Z5795,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u77 Z2341 77),(R (R Z6662 u52 52) u116 116),(R u77 Z2341 77),(R u77 Z2341 77)⟩,⟨Z3333,(R (R Z7160 u52 52) u116 116),Z3333,Z3333⟩⟩,⟨⟨Z992,Z5223,(R Z7779 u105 105),Z992⟩,⟨(R (R (R Z1814 u67 67) u97 97) u115 115),Z6028,(R (R (R Z1814 u67 67) u97 97) u115 115),(R (R (R Z1814 u67 67) u97 97) u115 115)⟩,⟨(R u113 Z2508 113),Z6813,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3559,(R (R (R Z7379 u75 75) u105 105) u119 119),Z3559,Z3559⟩⟩⟩,⟨⟨⟨Z158,Z3863,(R Z7561 u119 119),Z158⟩,⟨(R Z1199 u119 119),Z5516,(R Z1199 u119 119),(R Z1199 u119 119)⟩,⟨Z1990,(R Z6374 u105 105),Z1990,Z1990⟩,⟨Z2989,(R (R Z6965 u52 52) u116 116),Z2989,Z2989⟩⟩,⟨⟨(R (R Z349 u67 67) u69 69),Z4898,(R Z7645 u105 105),(R (R Z349 u67 67) u69 69)⟩,⟨(R u32 Z1420 32),Z5674,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2202,(R Z6532 u89 89),Z2202,Z2202⟩,⟨Z3176,(R (R Z7089 u52 52) u116 116),Z3176,Z3176⟩⟩,⟨⟨Z741,Z5046,(R (R (R Z7721 u52 52) u89 89) u116 116),Z741⟩,⟨(R u96 Z1608 96),Z5831,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u112 Z2385 112),Z6710,(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3393,(R Z7318 u75 75),Z3393,Z3393⟩⟩,⟨⟨Z1042,Z5262,(R (R (R Z7797 u52 52) u105 105) u116 116),Z1042⟩,⟨Z1851,(R Z6074 u105 105),Z1851,Z1851⟩,⟨(R u113 Z2712 113),Z6839,(R u113 Z2712 113),(R u113 Z2712 113)⟩,⟨Z3620,Z7489,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3886,(R (R (R Z7582 u52 52) u89 89) u116 116),(R u1 Z195 1)⟩,⟨(R u96 Z1241 96),Z5561,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R Z2026 u119 119),(R Z6424 u105 105),(R Z2026 u119 119),(R Z2026 u119 119)⟩,⟨(R u51 Z3017 51),(R (R Z6985 u89 89) u105 105),(R u51 Z3017 51),(R u51 Z3017 51)⟩⟩,⟨⟨(R u10 Z471 10),Z4926,(R (R Z7661 u52 52) u116 116),(R u10 Z471 10)⟩,⟨Z1479,Z5705,Z1479,Z1479⟩,⟨(R u48 Z2248 48),(R Z6586 u119 119),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3226,(R (R Z7112 u52 52) u116 116),Z3226,Z3226⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5093,(R Z7741 u105 105),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u96 Z1653 96),Z5865,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u48 Z2411 48),Z6736,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3439,(R (R (R Z7337 u52 52) u75 75) u116 116),Z3439,Z3439⟩⟩,⟨⟨Z1095,Z5309,(R (R (R Z7820 u52 52) u105 105) u116 116),Z1095⟩,⟨(R (R Z1897 u33 33) u53 53),Z6122,(R (R Z1897 u33 33) u53 53),(R (R Z1897 u33 33) u53 53)⟩,⟨(R (R Z2759 u50 50) u53 53),(R (R Z6865 u105 105) u119 119),(R (R Z2759 u50 50) u53 53),(R (R Z2759 u50 50) u53 53)⟩,⟨Z3670,(R (R Z7506 u52 52) u116 116),Z3670,Z3670⟩⟩⟩,⟨⟨⟨Z267,Z4767,(R (R Z7606 u52 52) u116 116),Z267⟩,⟨(R u10 Z1317 10),Z5584,(R u10 Z1317 10),(R u10 Z1317 10)⟩,⟨(R u112 Z2061 112),Z6458,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R Z3077 u52 52),Z7007,(R Z3077 u52 52),(R Z3077 u52 52)⟩⟩,⟨⟨Z532,Z4962,(R Z7682 u119 119),Z532⟩,⟨(R u32 Z1531 32),Z5743,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u112 Z2286 112),(R (R (R Z6630 u52 52) u105 105) u116 116),(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨(R u48 (R u32 Z3284 32) 48),(R Z7133 u119 119),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨(R (R Z933 u66 66) u81 81),Z5156,Z7760,(R (R Z933 u66 66) u81 81)⟩,⟨Z1755,Z5979,Z1755,Z1755⟩,⟨(R u112 Z2472 112),(R Z6778 u75 75),(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3495,(R (R Z7358 u75 75) u119 119),Z3495,Z3495⟩⟩,⟨⟨Z1128,Z5430,(R (R (R Z7839 u52 52) u116 116) u119 119),Z1128⟩,⟨Z1934,Z6160,Z1934,Z1934⟩,⟨(R u51 Z2804 51),Z6889,(R u51 Z2804 51),(R u51 Z2804 51)⟩,⟨Z3741,(R (R Z7525 u52 52) u116 116),Z3741,Z3741⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z90 1),Z3830,(R Z7547 u105 105),(R u1 Z90 1)⟩,⟨Z1167,Z5479,Z1167,Z1167⟩,⟨Z1970,(R Z6285 u75 75),Z1970,Z1970⟩,⟨Z2958,Z6951,Z2958,Z2958⟩⟩,⟨⟨Z314,Z4821,Z7631,Z314⟩,⟨Z1385,Z5625,Z1385,Z1385⟩,⟨Z2179,(R Z6502 u89 89),Z2179,Z2179⟩,⟨Z3150,(R (R Z7057 u75 75) u89 89),Z3150,Z3150⟩⟩,⟨⟨(R u77 (R u73 Z651 73) 77),Z5000,(R (R (R Z7706 u52 52) u89 89) u116 116),(R u77 (R u73 Z651 73) 77)⟩,⟨(R u32 Z1579 32),Z5803,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u48 Z2350 48),(R (R Z6670 u52 52) u116 116),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3341,Z7164,Z3341,Z3341⟩⟩,⟨⟨(R Z1015 u52 52),Z5235,(R (R (R Z7783 u52 52) u116 116) u119 119),(R Z1015 u52 52)⟩,⟨Z1819,Z6046,Z1819,Z1819⟩,⟨(R u113 Z2554 113),Z6819,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3572,(R (R (R Z7383 u52 52) u75 75) u116 116),Z3572,Z3572⟩⟩⟩,⟨⟨⟨Z163,Z3869,Z7566,Z163⟩,⟨(R u32 Z1206 32),Z5520,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨Z1998,Z6384,Z1998,Z1998⟩,⟨Z2995,Z6969,Z2995,Z2995⟩⟩,⟨⟨Z354,Z4904,Z7649,Z354⟩,⟨(R u32 Z1432 32),Z5679,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2209,(R (R Z6548 u52 52) u116 116),Z2209,Z2209⟩,⟨Z3189,Z7094,Z3189,Z3189⟩⟩,⟨⟨(R Z748 u13 13),Z5054,(R Z7725 u89 89),(R Z748 u13 13)⟩,⟨(R u32 Z1640 32),Z5836,(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨(R u112 Z2389 112),Z6717,(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3399,(R Z7324 u75 75),Z3399,Z3399⟩⟩,⟨⟨(R (R Z1064 u17 17) u53 53),Z5281,(R (R Z7803 u52 52) u116 116),(R (R Z1064 u17 17) u53 53)⟩,⟨(R Z1865 u116 116),Z6084,(R Z1865 u116 116),(R Z1865 u116 116)⟩,⟨(R u113 Z2725 113),Z6847,(R u113 Z2725 113),(R u113 Z2725 113)⟩,⟨Z3637,Z7493,Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4736,(R Z7587 u89 89),(R u1 Z207 1)⟩,⟨(R u96 Z1247 96),Z5565,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2030,(R Z6434 u119 119),Z2030,Z2030⟩,⟨Z3041,(R Z6989 u89 89),Z3041,Z3041⟩⟩,⟨⟨(R u10 (R Z480 u9 9) 10),Z4931,(R Z7668 u105 105),(R u10 (R Z480 u9 9) 10)⟩,⟨(R u77 Z1500 77),Z5715,(R u77 Z1500 77),(R u77 Z1500 77)⟩,⟨(R u48 Z2255 48),Z6596,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3235,Z7116,Z3235,Z3235⟩⟩,⟨⟨(R Z904 u17 17),Z5101,Z7746,(R Z904 u17 17)⟩,⟨(R u96 Z1657 96),Z5870,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u112 Z2430 112),(R Z6741 u105 105),(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3455,(R (R Z7343 u75 75) u89 89),Z3455,Z3455⟩⟩,⟨⟨Z1103,Z5332,(R Z7824 u105 105),Z1103⟩,⟨Z1911,Z6130,Z1911,Z1911⟩,⟨Z2781,(R (R Z6871 u52 52) u116 116),Z2781,Z2781⟩,⟨Z3688,Z7511,Z3688,Z3688⟩⟩⟩,⟨⟨⟨Z288,Z4775,Z7610,Z288⟩,⟨Z1348,Z5592,Z1348,Z1348⟩,⟨(R u112 Z2070 112),(R Z6468 u105 105),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z3101,(R (R (R Z7016 u52 52) u105 105) u116 116),Z3101,Z3101⟩⟩,⟨⟨(R Z538 u9 9),Z4974,(R (R Z7690 u89 89) u105 105),(R Z538 u9 9)⟩,⟨(R u32 Z1535 32),Z5751,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2301,(R (R Z6638 u105 105) u119 119),Z2301,Z2301⟩,⟨(R u112 (R u96 Z3310 96) 112),(R (R Z7139 u52 52) u116 116),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨(R u51 Z945 51),Z5177,(R Z7764 u119 119),(R u51 Z945 51)⟩,⟨(R (R Z1763 u66 66) u97 97),Z5990,(R (R Z1763 u66 66) u97 97),(R (R Z1763 u66 66) u97 97)⟩,⟨(R u112 Z2476 112),Z6796,(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3510,(R (R (R Z7364 u52 52) u75 75) u116 116),Z3510,Z3510⟩⟩,⟨⟨Z1133,Z5434,(R Z7843 u119 119),Z1133⟩,⟨Z1948,Z6168,Z1948,Z1948⟩,⟨Z2840,(R (R Z6895 u52 52) u116 116),Z2840,Z2840⟩,⟨Z3758,Z7531,Z3758,Z3758⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36579 ok36579)
