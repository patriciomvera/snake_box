import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1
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
private def s26269 : Store4 := (node (node (node (node (node (node (lf 1122313) (lf 9372062967922403770396) (lf 1122313) (lf 1122313)) (node (lf 16174686377) (lf 725164211931660302) (lf 16174686377) (lf 16174686377)) (node (lf 9003002018649834406036) (lf 909804097925365772) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 69826975227999) (lf 137447141654570) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 44531361898509) (lf 9297996777246626889772) (lf 44531361898509) (lf 44531361898509)) (node (lf 8389107771) (lf 1157536165915082788) (lf 8389107771) (lf 8389107771)) (node (lf 6241869853) (lf 7748380189865518874644) (lf 6241869853) (lf 6241869853)) (node (lf 3162411) (lf 1126008766681956422) (lf 3162411) (lf 3162411))) (node (node (lf 14698127515) (lf 9372062981116543303732) (lf 14698127515) (lf 14698127515)) (node (lf 13826064583) (lf 1157559257807093828) (lf 13826064583) (lf 13826064583)) (node (lf 16644964552) (lf 7305793443383040573466) (lf 16644964552) (lf 16644964552)) (lf 3342701)) (node (node (lf 92919941079177) (lf 9372062999808240975958) (lf 92919941079177) (lf 92919941079177)) (node (lf 61028197556239) (lf 74774173073416) (lf 61028197556239) (lf 61028197556239)) (node (lf 1135043461982863540) (lf 882796790993469478) (lf 1135043461982863540) (lf 1135043461982863540)) (lf 7600842263873569800208))) (node (node (node (lf 900812294652559497) (lf 8043591150937750011934) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 134702322458773) (lf 1157560353694859278) (lf 134702322458773) (lf 134702322458773)) (node (lf 16577650887) (lf 7305649321597894688782) (lf 16577650887) (lf 16577650887)) (node (lf 2105585) (lf 945866977925742642) (lf 2105585) (lf 2105585))) (node (node (lf 679957) (lf 9298140892434703007788) (lf 679957) (lf 679957)) (node (lf 8523341883) (lf 945847192018108454) (lf 8523341883) (lf 8523341883)) (node (lf 8523604059) (lf 7305793440084505690132) (lf 8523604059) (lf 8523604059)) (node (lf 3424567) (lf 9224480037820018114642) (lf 3424567) (lf 3424567))) (node (node (lf 103914386186389) (lf 8043681238323460374586) (lf 103914386186389) (lf 103914386186389)) (node (lf 14564270277) (lf 1126008769299300422) (lf 14564270277) (lf 14564270277)) (node (lf 132507057873069) (lf 9002956948562189631514) (lf 132507057873069) (lf 132507057873069)) (lf 3187075)) (node (node (lf 59926672416811) (lf 137449759055994) (lf 59926672416811) (lf 59926672416811)) (node (lf 7583965263) (lf 6051198665889813790732) (lf 7583965263) (lf 7583965263)) (node (lf 135805995245751) (lf 8707745999584586399782) (lf 135805995245751) (lf 135805995245751)) (lf 9371864802941729341456))) (node (node (node (lf 1207006484530167821) (lf 9298086841542593069086) (lf 1207006484530167821) (lf 1207006484530167821)) (node (lf 3825639465) (lf 1157516374034399258) (lf 3825639465) (lf 3825639465)) (node (lf 16711885001) (lf 945833992576712718) (lf 16711885001) (lf 16711885001)) (node (lf 3326221) (lf 8707755023276515573828) (lf 3326221) (lf 3326221))) (node (node (lf 954862087519273109) (lf 9150422825756193669166) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 499769) (lf 141303082745898) (lf 499769) (lf 499769)) (node (lf 778329) (lf 1107966880113344532) (lf 778329) (lf 778329)) (lf 3211591)) (node (node (lf 270367) (lf 9298276008120105762874) (lf 270367) (lf 270367)) (node (lf 14698537163) (lf 1157562557281550418) (lf 14698537163) (lf 14698537163)) (node (lf 69826572574767) (lf 1107975676205809700) (lf 69826572574767) (lf 69826572574767)) (lf 6862873421732043227152)) (node (node (lf 1062946280693858444) (lf 1157559253780561928) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 50033618231379) (lf 7231871351402665394188) (lf 50033618231379) (lf 50033618231379)) (node (lf 1702429936701104186) (lf 9002956955159259398182) (lf 1702429936701104186) (lf 1702429936701104186)) (lf 9372080980121890029592))) (node (node (node (lf 43433863667727) (lf 9372026945722454507560) (lf 43433863667727) (lf 43433863667727)) (node (lf 1531963) (lf 1157554856941944858) (lf 1531963) (lf 1531963)) (node (lf 138003542139091) (lf 9002956941965119864846) (lf 138003542139091) (lf 138003542139091)) (node (lf 3473693) (lf 1107993268392411204) (lf 3473693) (lf 3473693))) (node (node (lf 10268876937) (lf 9371909855430677545006) (lf 10268876937) (lf 10268876937)) (node (lf 9445588753034933305504) (lf 129753177489458) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 1777825) (lf 9076545766473557393434) (lf 1777825) (lf 1777825)) (lf 3490133)) (node (node (lf 12081004709) (lf 9371927886321861476428) (lf 12081004709) (lf 12081004709)) (node (lf 114912724033677) (lf 639585917232857096) (lf 114912724033677) (lf 114912724033677)) (node (lf 16577880275) (lf 891802893555384356) (lf 16577880275) (lf 16577880275)) (lf 8043492064049366286352)) (node (node (lf 3288719405) (lf 882794047046451212) (lf 3288719405) (lf 3288719405)) (node (lf 64327135043605) (lf 1062926485121548300) (lf 64327135043605) (lf 64327135043605)) (node (lf 9372076526007534436538) (lf 945863679390810154) (lf 9372076526007534436538) (lf 9372076526007534436538)) (lf 9371729701549977747484)))) (node (node (node (node (lf 40134926082057) (lf 7527046288075924013086) (lf 40134926082057) (lf 40134926082057)) (node (lf 1378133375436881971) (lf 141296773971982) (lf 1378133375436881971) (lf 1378133375436881971)) (node (lf 12617996333166656897094) (lf 9002956940865608237068) (lf 12617996333166656897094) (lf 12617996333166656897094)) (node (lf 1153061709118619838) (lf 945863679390810162) (lf 1153061709118619838) (lf 1153061709118619838))) (node (node (lf 82209907429036952849072136) (lf 7896125292435443646508) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 8389107757) (lf 141298250924068) (lf 8389107757) (lf 8389107757)) (node (lf 6241755165) (lf 891794094777778196) (lf 6241755165) (lf 6241755165)) (node (lf 3309867) (lf 945866979804856394) (lf 3309867) (lf 3309867))) (node (node (lf 981886983952629915) (lf 9371783759039157452854) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 40136939708425) (lf 1157536168196784198) (lf 40136939708425) (lf 40136939708425)) (node (lf 136355549610152) (lf 7453376403172240179226) (lf 136355549610152) (lf 136355549610152)) (lf 3375473)) (node (node (lf 12416524455) (lf 9298276025712291807322) (lf 12416524455) (lf 12416524455)) (node (lf 114912858267791) (lf 7453376393276635529224) (lf 114912858267791) (lf 114912858267791)) (node (lf 2023543) (lf 1107976775717437478) (lf 2023543) (lf 2023543)) (lf 7527109330774125920272))) (node (node (node (lf 1269903) (lf 8043618172535514284062) (lf 1269903) (lf 1269903)) (node (lf 9002857885867424645268) (lf 1157516373631746068) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 5973401625) (lf 7305658328797149446158) (lf 5973401625) (lf 5973401625)) (node (lf 3318163) (lf 1062964968028782642) (lf 3318163) (lf 3318163))) (node (node (lf 1220629) (lf 9372080991117006307372) (lf 1220629) (lf 1220629)) (node (lf 8523341871) (lf 141298385141798) (lf 8523341871) (lf 8523341871)) (node (lf 6375989279) (lf 7748524305053594992660) (lf 6375989279) (lf 6375989279)) (lf 3375425)) (node (node (lf 8117414157133615890572) (lf 9371864826031473524794) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 1663051) (lf 1157554860163170378) (lf 1663051) (lf 1663051)) (node (lf 139104396091565) (lf 9224434971037418749978) (lf 139104396091565) (lf 139104396091565)) (lf 3375485)) (node (node (lf 33538124898317) (lf 1157506477221642248) (lf 33538124898317) (lf 33538124898317)) (node (lf 7583965257) (lf 7305577262904345001996) (lf 7583965257) (lf 7583965257)) (node (lf 1144050661371592886) (lf 7453376409769309945894) (lf 1144050661371592886) (lf 1144050661371592886)) (lf 9372062961325334003728))) (node (node (node (lf 11611119757) (lf 8855419026968287068190) (lf 11611119757) (lf 11611119757)) (node (lf 8120639529) (lf 141297579343898) (lf 8120639529) (lf 8120639529)) (node (lf 51133398278219) (lf 7305793436785970806798) (lf 51133398278219) (lf 51133398278219)) (node (lf 3408145) (lf 9224263857341322543172) (lf 3408145) (lf 3408145))) (node (node (lf 14429708441) (lf 8043699246124900122670) (lf 14429708441) (lf 14429708441)) (node (lf 1564857) (lf 137449758998570) (lf 1564857) (lf 1564857)) (node (lf 729169) (lf 7748371185964799000602) (lf 729169) (lf 729169)) (lf 3195211)) (node (node (lf 1319071) (lf 9298077857433082495048) (lf 1319071) (lf 1319071)) (node (lf 59928551710789) (lf 1157562559026380908) (lf 59928551710789) (lf 59928551710789)) (node (lf 69826438094895) (lf 945846087204618276) (lf 69826438094895) (lf 69826438094895)) (lf 6420169578360718196752)) (node (node (lf 1433647) (lf 725157614727577612) (lf 1433647) (lf 1433647)) (node (lf 133605361377491) (lf 747674511339733004) (lf 133605361377491) (lf 133605361377491)) (node (lf 140204713140459) (lf 1107976775717994534) (lf 140204713140459) (lf 140204713140459)) (lf 7600770212876601507868))) (node (node (node (lf 1216014783430770703) (lf 8855220876281263800364) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 67623924949035) (lf 141297579835418) (lf 67623924949035) (lf 67623924949035)) (node (lf 122610245066907) (lf 7748326146669990330388) (lf 122610245066907) (lf 122610245066907)) (node (lf 3408159) (lf 909835983762571334) (lf 3408159) (lf 3408159))) (node (node (lf 32437673631771) (lf 9372026949020989390894) (lf 32437673631771) (lf 32437673631771)) (node (lf 178125984563269) (lf 17247879218) (lf 178125984563269) (lf 178125984563269)) (node (lf 1990891) (lf 1062934181702877210) (lf 1990891) (lf 1990891)) (lf 3391835)) (node (node (lf 1324087980348211239) (lf 9372062994310682837068) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 8707854109071898132676) (lf 7748326140072920563720) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 68727597867093) (lf 7748542328248197529636) (lf 68727597867093) (lf 68727597867093)) (lf 6420241635954756255760)) (node (node (lf 3288702993) (lf 891789700690919436) (lf 3288702993) (lf 3288702993)) (node (lf 119311307530437) (lf 7748515293456293724172) (lf 119311307530437) (lf 119311307530437)) (node (lf 114852675792889672658419772) (lf 945864778902454314) (lf 114852675792889672658419772) (lf 114852675792889672658419772)) (lf 9297996768450533867548)))) (node (node (node (node (lf 92919001391241) (lf 9297933719155262193694) (lf 92919001391241) (lf 92919001391241)) (node (lf 64325524299827) (lf 891801246435426318) (lf 64325524299827) (lf 64325524299827)) (node (lf 122609976631495) (lf 1107962482066833420) (lf 122609976631495) (lf 122609976631495)) (node (lf 2105473) (lf 1126007667169984562) (lf 2105473) (lf 2105473))) (node (node (lf 114908697043081) (lf 9298077842039919706156) (lf 114908697043081) (lf 114908697043081)) (node (lf 16980091067) (lf 1157562554194542628) (lf 16980091067) (lf 16980091067)) (node (lf 16980353243) (lf 1107966880112787476) (lf 16980353243) (lf 16980353243)) (node (lf 3506477) (lf 9076861044835752968266) (lf 3506477) (lf 3506477))) (node (node (lf 51129237069845) (lf 8855364996966898057270) (lf 51129237069845) (lf 51129237069845)) (node (lf 114912455614661) (lf 1062958374515998790) (lf 114912455614661) (lf 114912455614661)) (node (lf 1941613) (lf 9002902905366661087258) (lf 1941613) (lf 1941613)) (lf 3482023)) (node (node (lf 6789194545579406164104) (lf 9372081028500401651824) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 999913480378728646) (lf 7748542312855034740744) (lf 999913480378728646) (lf 999913480378728646)) (node (lf 8121147447) (lf 945847186716246054) (lf 8121147447) (lf 8121147447)) (lf 8855274904083629555728))) (node (node (node (lf 1155085) (lf 7600959365160463040542) (lf 1155085) (lf 1155085)) (node (lf 12416639143) (lf 945844442366623764) (lf 12416639143) (lf 12416639143)) (node (lf 8120901705) (lf 747675610851360782) (lf 8120901705) (lf 8120901705)) (node (lf 3482023) (lf 129749754937394) (lf 3482023) (lf 3482023))) (node (node (lf 46731190542357) (lf 6863008546213539004462) (lf 46731190542357) (lf 46731190542357)) (node (lf 17114325179) (lf 10804936746) (lf 17114325179) (lf 17114325179)) (node (lf 17114587355) (lf 9076689878363098628116) (lf 17114587355) (lf 17114587355)) (lf 3506497)) (node (node (lf 10551960966121102983182) (lf 9371873833230728282170) (lf 10551960966121102983182) (lf 10551960966121102983182)) (node (lf 181425459019851) (lf 1157562556744679498) (lf 181425459019851) (lf 181425459019851)) (node (lf 1135039063399415980) (lf 9076897047244492931098) (lf 1135039063399415980) (lf 1135039063399415980)) (lf 3473789)) (node (node (lf 90673421238059478307651596) (lf 88519813251080) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 14027448521) (lf 7305604284502109274124) (lf 14027448521) (lf 14027448521)) (node (lf 13872528070710125068344) (lf 9002902911963730853926) (lf 13872528070710125068344) (lf 13872528070710125068344)) (lf 7527046284777389129752))) (node (node (node (lf 112710479126669) (lf 9298239963929923944478) (lf 112710479126669) (lf 112710479126669)) (node (lf 12416639129) (lf 1157533966220705818) (lf 12416639129) (lf 12416639129)) (node (lf 52232909840411) (lf 7748524301755060109326) (lf 52232909840411) (lf 52232909840411)) (node (lf 3522833) (lf 8707809066472044118084) (lf 3522833) (lf 3522833))) (node (node (lf 14362591384) (lf 8043708253324154880046) (lf 14362591384) (lf 14362591384)) (node (lf 1548449) (lf 108856349179937) (lf 1548449) (lf 1548449)) (node (lf 1827025) (lf 747682203357724698) (lf 1827025) (lf 1827025)) (lf 3342667)) (node (node (lf 1351717) (lf 9372081006510169096264) (lf 1351717) (lf 1351717)) (node (lf 59928551661581) (lf 141303753916526) (lf 59928551661581) (lf 59928551661581)) (node (lf 13577380161132323012656) (lf 1107975676205875236) (lf 13577380161132323012656) (lf 13577380161132323012656)) (lf 7600761199080276983824)) (node (node (lf 34637770743823) (lf 1157509776025010188) (lf 34637770743823) (lf 34637770743823)) (node (lf 133055538446547) (lf 945832893065019404) (lf 133055538446547) (lf 133055538446547)) (node (lf 139105067163835) (lf 111055640870954) (lf 139105067163835) (lf 139105067163835)) (lf 9371657643955939688476))) (node (node (node (lf 11745353871) (lf 9297969755648862617644) (lf 11745353871) (lf 11745353871)) (node (lf 104466222637210) (lf 1125988427864424474) (lf 104466222637210) (lf 104466222637210)) (node (lf 138003407790235) (lf 7305649324896429572116) (lf 138003407790235) (lf 138003407790235)) (node (lf 3178789) (lf 8707809067571555745862) (lf 3178789) (lf 3178789))) (node (node (lf 50031738724379) (lf 9371765743541136310324) (lf 50031738724379) (lf 50031738724379)) (node (lf 116561924391109) (lf 137449758998578) (lf 116561924391109) (lf 116561924391109)) (node (lf 909351) (lf 891797393312727066) (lf 909351) (lf 909351)) (lf 3408225)) (node (node (lf 11678318759) (lf 9298239990318203011150) (lf 11678318759) (lf 11678318759)) (node (lf 8707854107422429315212) (lf 7748380183268449107976) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 139104664576213) (lf 945846089083928612) (lf 139104664576213) (lf 139104664576213)) (lf 7527046280379342618640)) (node (node (lf 7583703057) (lf 1157540562351046668) (lf 7583703057) (lf 7583703057)) (node (lf 134704470319301) (lf 7453376395475658784780) (lf 134704470319301) (lf 134704470319301)) (node (lf 139105067245805) (lf 945866977925742634) (lf 139105067245805) (lf 139105067245805)) (lf 9298077833243826683932)))) (node (node (node (node (lf 92369178460297) (lf 7600842271570151194654) (lf 92369178460297) (lf 92369178460297)) (node (lf 64325524299813) (lf 1062938032275816462) (lf 64325524299813) (lf 64325524299813)) (node (lf 14430134471) (lf 9076464695083194810382) (lf 14430134471) (lf 14430134471)) (node (lf 1056881) (lf 108859033698354) (lf 1056881) (lf 1056881))) (node (node (lf 7674638256168252850312) (lf 9298086849239174463532) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 16980091053) (lf 141298384650278) (lf 16980091053) (lf 16980091053)) (node (lf 16980353229) (lf 945837291111596052) (lf 16980353229) (lf 16980353229)) (node (lf 3277107) (lf 1108000964973805650) (lf 3277107) (lf 3277107))) (node (node (lf 85837127663781805736280084) (lf 9371927874227233570870) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 14027399367) (lf 108860309094470) (lf 14027399367) (lf 14027399367)) (node (lf 68726792233005) (lf 909811794506760218) (lf 68726792233005) (lf 68726792233005)) (lf 3424633)) (node (node (lf 163831125213227) (lf 88521021857818) (lf 163831125213227) (lf 163831125213227)) (node (lf 999913480378695822) (lf 9224317867551502254088) (lf 999913480378695822) (lf 999913480378695822)) (node (lf 7986667575) (lf 1107976775717503014) (lf 7986667575) (lf 7986667575)) (lf 8043681215233716191248))) (node (node (node (lf 42334217805837) (lf 9298077834343338311710) (lf 42334217805837) (lf 42334217805837)) (node (lf 1107989974287311014) (lf 1107974028952256532) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 14564384969) (lf 945833992576647182) (lf 14564384969) (lf 14564384969)) (node (lf 3211529) (lf 135247849963570) (lf 3211529) (lf 3211529))) (node (node (lf 117110136316053) (lf 9371765740242601426990) (lf 117110136316053) (lf 117110136316053)) (node (lf 12819226783) (lf 141300532297770) (lf 12819226783) (lf 12819226783)) (node (lf 17114587343) (lf 945837292990906388) (lf 17114587343) (lf 17114587343)) (lf 3195205)) (node (node (lf 10671579279) (lf 9298140900131284402234) (lf 10671579279) (lf 10671579279)) (node (lf 129207314784459) (lf 141301337931858) (lf 129207314784459) (lf 129207314784459)) (node (lf 8523751535) (lf 7748380198661611896868) (lf 8523751535) (lf 8523751535)) (lf 3383707)) (node (node (lf 103915460010125) (lf 1157540562082611208) (lf 103915460010125) (lf 103915460010125)) (node (lf 14027432081) (lf 7748371178268217606156) (lf 14027432081) (lf 14027432081)) (node (lf 69827377979483) (lf 909818391576526886) (lf 69827377979483) (lf 69827377979483)) (lf 9371783742546483036184))) (node (node (node (lf 1171471) (lf 9371765736944066543656) (lf 1171471) (lf 1171471)) (node (lf 16711622837) (lf 945844442769276954) (lf 16711622837) (lf 16711622837)) (node (lf 67626072629275) (lf 9076689875064563744782) (lf 67626072629275) (lf 67626072629275)) (node (lf 3490073) (lf 1062957271581818948) (lf 3490073) (lf 3490073))) (node (node (lf 48932092846101) (lf 8855392014166615818286) (lf 48932092846101) (lf 48932092846101)) (node (lf 2105529) (lf 111061479538738) (lf 2105529) (lf 2105529)) (node (lf 2105565) (lf 7453232287984164061210) (lf 2105565) (lf 2105565)) (lf 3227987)) (node (node (lf 160532187676709) (lf 9371900864724097204300) (lf 160532187676709) (lf 160532187676709)) (node (lf 100344827939109294114897932) (lf 1126035157578367094) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 16577896691) (lf 9076680879959936892964) (lf 16577896691) (lf 16577896691)) (lf 6862900443329807499280)) (node (node (lf 855780697969049742) (lf 88520081621004) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 64327135158341) (lf 882782497342373900) (lf 64327135158341) (lf 64327135158341)) (node (lf 9372081034555501134010) (lf 134148203626538) (lf 9372081034555501134010) (lf 9372081034555501134010)) (lf 7527046286976412385308))) (node (node (node (lf 927837191354318991) (lf 7527109346167288709164) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 137451571470490) (lf 141298250432548) (lf 137451571470490) (lf 137451571470490)) (node (lf 9224371956933029609626) (lf 747678904822841364) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3326245) (lf 9224317901636362715206) (lf 3326245) (lf 3326245))) (node (node (lf 6107389979) (lf 9371864822732938641460) (lf 6107389979) (lf 6107389979)) (node (lf 1630279) (lf 1157540566109143108) (lf 1630279) (lf 1630279)) (node (lf 16712081609) (lf 84669777723418) (lf 16712081609) (lf 16712081609)) (lf 3514795)) (node (node (lf 22542605918217) (lf 9298140914424935563348) (lf 22542605918217) (lf 22542605918217)) (node (lf 52232104534087) (lf 882780298319118344) (lf 52232104534087) (lf 52232104534087)) (node (lf 139104933028021) (lf 9076861023945032040484) (lf 139104933028021) (lf 139104933028021)) (lf 9297933711458680799248)) (node (node (lf 16174686383) (lf 1157560353560641548) (lf 16174686383) (lf 16174686383)) (node (lf 121510330671253) (lf 9002902897670079692812) (lf 121510330671253) (lf 121510330671253)) (node (lf 2089087) (lf 1098993765584617514) (lf 2089087) (lf 2089087)) (lf 9150566931048665137180))))) (node (node (node (node (node (lf 22541666230281) (lf 9372080982320913285148) (lf 22541666230281) (lf 22541666230281)) (node (lf 16174686353) (lf 1157509776159227918) (lf 16174686353) (lf 16174686353)) (node (lf 9003002018649834291348) (lf 9076707888363561631756) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 115457138711704186634616894) (lf 1126035154961088554) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 26939175854089) (lf 9371783753541599313964) (lf 26939175854089) (lf 26939175854089)) (node (lf 4094074909) (lf 1157540563961659428) (lf 4094074909) (lf 4094074909)) (node (lf 8389369941) (lf 747678909386244116) (lf 8389369941) (lf 8389369941)) (node (lf 3195179) (lf 9076897071433748742214) (lf 3195179) (lf 3195179))) (node (node (lf 12550660251) (lf 9372080995515052818484) (lf 12550660251) (lf 12550660251)) (node (lf 14362935495) (lf 1157560357318737988) (lf 14362935495) (lf 14362935495)) (node (lf 16644964520) (lf 7748515301152875118618) (lf 16644964520) (lf 16644964520)) (lf 3285391)) (node (node (lf 11342766245) (lf 9372081014206750490710) (lf 11342766245) (lf 11342766245)) (node (lf 61028197523471) (lf 1107960283043086344) (lf 61028197523471) (lf 61028197523471)) (node (lf 1117027414004367540) (lf 891803990382428198) (lf 1117027414004367540) (lf 1117027414004367540)) (lf 9371729694952907980816))) (node (node (node (lf 1171597) (lf 8043600158137004769310) (lf 1171597) (lf 1171597)) (node (lf 846777897163456660) (lf 1157562552718147598) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 9076798002144061571270) (lf 738668411596603406) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3187075) (lf 1062960569982206002) (lf 3187075) (lf 3187075))) (node (node (lf 417819) (lf 9371927868729675431980) (lf 417819) (lf 417819)) (node (lf 4228309039) (lf 1157540564095877158) (lf 4228309039) (lf 4228309039)) (node (lf 6376087583) (lf 7748515297854340235284) (lf 6376087583) (lf 6376087583)) (node (lf 3506487) (lf 1108015258624966764) (lf 3506487) (lf 3506487))) (node (node (lf 103914386137229) (lf 8043699252721969889338) (lf 103914386137229) (lf 103914386137229)) (node (lf 13490495625) (lf 1157562556476244038) (lf 13490495625) (lf 13490495625)) (node (lf 139104127639757) (lf 9076743924857162055706) (lf 139104127639757) (lf 139104127639757)) (lf 3219847)) (node (node (lf 33538124898341) (lf 725156514947497992) (lf 33538124898341) (lf 33538124898341)) (node (lf 5436465169) (lf 6124985642184786214924) (lf 5436465169) (lf 5436465169)) (node (lf 1144050661371822294) (lf 882796793812254758) (lf 1144050661371822294) (lf 1144050661371822294)) (lf 8043708236831480463376))) (node (node (node (lf 10537279629) (lf 9371873817837565493278) (lf 10537279629) (lf 10537279629)) (node (lf 3825639449) (lf 88521021145114) (lf 3825639449) (lf 3825639449)) (node (lf 14564270233) (lf 1062927584633176078) (lf 14564270233) (lf 14564270233)) (node (lf 3162383) (lf 891820485741428804) (lf 3162383) (lf 3162383))) (node (node (lf 116560313385109) (lf 9297996778346138517550) (lf 116560313385109) (lf 116560313385109)) (node (lf 466993) (lf 17247879210) (lf 466993) (lf 466993)) (node (lf 778321) (lf 9224480003735157653524) (lf 778321) (lf 778321)) (lf 3424585)) (node (node (lf 270365) (lf 9372062984415078187066) (lf 270365) (lf 270365)) (node (lf 15772278987) (lf 141303082762348) (lf 15772278987) (lf 15772278987)) (node (lf 62129856700463) (lf 882795691481907236) (lf 62129856700463) (lf 62129856700463)) (lf 9371630615761105649680)) (node (node (lf 1062952877965025420) (lf 1107974028146950152) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 1522266157846528083) (lf 7305658327697637818380) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 1702428837122097210) (lf 9076743931454231822374) (lf 1702428837122097210) (lf 1702428837122097210)) (lf 6346391615862070296604))) (node (node (node (lf 1215997190170869775) (lf 9372080988917983051816) (lf 1215997190170869775) (lf 1215997190170869775)) (node (lf 34638576050203) (lf 84669777584154) (lf 34638576050203) (lf 34638576050203)) (node (lf 121510733439131) (lf 1107963581578461198) (lf 121510733439131) (lf 121510733439131)) (node (lf 3490077) (lf 9076897070334237114436) (lf 3490077) (lf 3490077))) (node (node (lf 7969822190145161560200) (lf 9298140893534214635566) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 1613893) (lf 141303082745906) (lf 1613893) (lf 1613893)) (node (lf 2105553) (lf 84665751126042) (lf 2105553) (lf 2105553)) (lf 3539285)) (node (node (lf 1368103) (lf 9298239989218691383372) (lf 1368103) (lf 1368103)) (node (lf 130306960629957) (lf 6124985639985762959368) (lf 130306960629957) (lf 130306960629957)) (node (lf 16846315731) (lf 9002902910864219226148) (lf 16846315731) (lf 16846315731)) (lf 9297870661063897497616)) (node (node (lf 3288719401) (lf 1157532865769537548) (lf 3288719401) (lf 3288719401)) (node (lf 102762089264516544363790356) (lf 76973196328972) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 2072701) (lf 107759522054186) (lf 2072701) (lf 2072701)) (lf 9371765730346996776988)))) (node (node (node (node (lf 1188989885655154697) (lf 7600833264370896437278) (lf 1188989885655154697) (lf 1188989885655154697)) (node (lf 1482805) (lf 88520215904270) (lf 1482805) (lf 1482805)) (node (lf 119311441748167) (lf 9076743917160580661260) (lf 119311441748167) (lf 119311441748167)) (node (lf 9445881521099733975230) (lf 1062957271447273522) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 82209907429036952849055752) (lf 8043699245025388494892) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 8389107741) (lf 1157559255659610148) (lf 8389107741) (lf 8389107741)) (node (lf 8389369885) (lf 945837291111530516) (lf 8389369885) (lf 8389369885)) (node (lf 3326251) (lf 9002956974950468698186) (lf 3326251) (lf 3326251))) (node (node (lf 1286173) (lf 9371846809433940754486) (lf 1286173) (lf 1286173)) (node (lf 48933166948361) (lf 945864778902454305) (lf 48933166948361) (lf 48933166948361)) (node (lf 16846266603) (lf 7748524308352129875994) (lf 16846266603) (lf 16846266603)) (lf 3408241)) (node (node (lf 11342766217) (lf 9372063002007264231514) (lf 11342766217) (lf 11342766217)) (node (lf 122609439695047) (lf 7748524298456525225992) (lf 122609439695047) (lf 122609439695047)) (node (lf 8523817079) (lf 882796790993535014) (lf 8523817079) (lf 8523817079)) (lf 7600896307069098344464))) (node (node (node (lf 1663119) (lf 8855274911780210950174) (lf 1663119) (lf 1663119)) (node (lf 1499191) (lf 88520618557460) (lf 1499191) (lf 1499191)) (node (lf 5973385289) (lf 7453232281387094294542) (lf 5973385289) (lf 5973385289)) (node (lf 3350935) (lf 115456103563314) (lf 3350935) (lf 3350935))) (node (node (lf 1946361877) (lf 7822230230848925761582) (lf 1946361877) (lf 1946361877)) (node (lf 8523341855) (lf 1157559255793827878) (lf 8523341855) (lf 8523341855)) (node (lf 8523603999) (lf 8707754996888236507156) (lf 8523603999) (lf 8523603999)) (lf 3408193)) (node (node (lf 34636696870927) (lf 8043708259921224646714) (lf 34636696870927) (lf 34636696870927)) (node (lf 50033081294923) (lf 141300801060938) (lf 50033081294923) (lf 50033081294923)) (node (lf 132507057627309) (lf 1098962979259269146) (lf 132507057627309) (lf 132507057627309)) (lf 3391869)) (node (node (lf 59926403964941) (lf 725164211529007112) (lf 59926403964941) (lf 59926403964941)) (node (lf 5436416017) (lf 7748299120674179547148) (lf 5436416017) (lf 5436416017)) (node (lf 1144050111280234678) (lf 7748524314949199642662) (lf 1144050111280234678) (lf 1144050111280234678)) (lf 9372080975723843518480))) (node (node (node (lf 13758603405) (lf 9150566932148176764958) (lf 13758603405) (lf 13758603405)) (node (lf 8120639513) (lf 882794047985975322) (lf 8120639513) (lf 8120639513)) (node (lf 67626206978123) (lf 7748515294555805351950) (lf 67626206978123) (lf 67626206978123)) (node (lf 3440913) (lf 7748542345840383574084) (lf 3440913) (lf 3440913))) (node (node (lf 14429905049) (lf 9298077843139431333934) (lf 14429905049) (lf 14429905049)) (node (lf 1564833) (lf 141304022384682) (lf 1564833) (lf 1564833)) (node (lf 106390194915959185433296928) (lf 738675008666370074) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3244363)) (node (node (lf 1319069) (lf 9371873840927309676616) (lf 1319069) (lf 1319069)) (node (lf 42336231399437) (lf 141303619682414) (lf 42336231399437) (lf 42336231399437)) (node (lf 13503584177088541343790) (lf 1062939679261081636) (lf 13503584177088541343790) (lf 13503584177088541343790)) (lf 6862891436130552741904)) (node (node (lf 26941189349415) (lf 1157503178955145228) (lf 26941189349415) (lf 26941189349415)) (node (lf 119861130461395) (lf 9076545758776975998988) (lf 119861130461395) (lf 119861130461395)) (node (lf 139105067229403) (lf 1125991174495911974) (lf 139105067229403) (lf 139105067229403)) (lf 8043492070646436053020))) (node (node (node (lf 11745239183) (lf 9297942734051098345516) (lf 11745239183) (lf 11745239183)) (node (lf 67623924949019) (lf 1098966830100152346) (lf 67623924949019) (lf 67623924949019)) (node (lf 138003407855819) (lf 693635713857699860) (lf 138003407855819) (lf 138003407855819)) (node (lf 3440927) (lf 9002920943954426413126) (lf 3440927) (lf 3440927))) (node (node (lf 50029859676187) (lf 9298276001523035996206) (lf 50029859676187) (lf 50029859676187)) (node (lf 178126521434181) (lf 141303619682354) (lf 178126521434181) (lf 178126521434181)) (node (lf 1982698) (lf 84669777657882) (lf 1982698) (lf 1982698)) (lf 3539291)) (node (node (lf 100617059377319) (lf 9372081008709192351820) (lf 100617059377319) (lf 100617059377319)) (node (lf 8117504253868195217548) (lf 747672307753074696) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 68727597867061) (lf 909817292064899108) (lf 68727597867061) (lf 68727597867061)) (lf 6641602564839673528336)) (node (node (lf 7583703085) (lf 1157533965281181708) (lf 7583703085) (lf 7583703085)) (node (lf 121510330785989) (lf 8707745985290935238668) (lf 121510330785989) (lf 121510330785989)) (node (lf 114852675792889672658288700) (lf 108859033698346) (lf 114852675792889672658288700) (lf 114852675792889672658288700)) (lf 9371783744745506291740)))) (node (node (node (node (lf 110511187435657) (lf 9371720695450234617886) (lf 110511187435657) (lf 110511187435657)) (node (lf 29140480991253) (lf 1157533965415399438) (lf 29140480991253) (lf 29140480991253)) (node (lf 135804653068499) (lf 6124985643284297842702) (lf 135804653068499) (lf 135804653068499)) (node (lf 1056895) (lf 909835981346619442) (lf 1056895) (lf 1056895))) (node (node (lf 114910844559497) (lf 9371864818334892130348) (lf 114910844559497) (lf 114910844559497)) (node (lf 12685058221) (lf 91270269976614) (lf 12685058221) (lf 12685058221)) (node (lf 14832853149) (lf 882786895388885012) (lf 14832853149) (lf 14832853149)) (node (lf 3457327) (lf 1107996566927294538) (lf 3457327) (lf 3457327))) (node (node (lf 33537051025421) (lf 9371873831031705026614) (lf 33537051025421) (lf 33537051025421)) (node (lf 119310502125765) (lf 1157554859894734918) (lf 119310502125765) (lf 119310502125765)) (node (lf 68727060930637) (lf 9076689881661633511450) (lf 68727060930637) (lf 68727060930637)) (lf 3506545)) (node (node (lf 32438747504683) (lf 9372081032898448162936) (lf 32438747504683) (lf 32438747504683)) (node (lf 8191291231262545068174) (lf 8707809033486695284744) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 66528440148023) (lf 1062940778772709414) (lf 66528440148023) (lf 66528440148023)) (lf 9297996761853464100880))) (node (node (node (lf 24740957921293) (lf 8043681222930297585694) (lf 24740957921293) (lf 24740957921293)) (node (lf 12819292327) (lf 1157554856539291668) (lf 12819292327) (lf 12819292327)) (node (lf 5973286937) (lf 9076545759876487626766) (lf 5973286937) (lf 5973286937)) (node (lf 3514795) (lf 1108015258624950322) (lf 3514795) (lf 3514795))) (node (node (lf 46732801155093) (lf 7896026214343152943150) (lf 46732801155093) (lf 46732801155093)) (node (lf 12819292335) (lf 17247387690) (lf 12819292335) (lf 12819292335)) (node (lf 14967070879) (lf 9224263830953043476500) (lf 14967070879) (lf 14967070879)) (lf 3522881)) (node (node (lf 10551960982613844549658) (lf 8043735281518988918842) (lf 10551960982613844549658) (lf 10551960982613844549658)) (node (lf 120410416455883) (lf 1062964971585765458) (lf 120410416455883) (lf 120410416455883)) (node (lf 1080994218401956012) (lf 9224480007033692536858) (lf 1080994218401956012) (lf 1080994218401956012)) (lf 3506557)) (node (node (lf 90673421238059478307602444) (lf 1157532865501102088) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 16174948559) (lf 693631315811188748) (lf 16174948559) (lf 16174948559)) (node (lf 16712130805) (lf 9076689888258703278118) (lf 16712130805) (lf 16712130805)) (lf 9371765728147973521432))) (node (node (node (lf 112711552868493) (lf 9372026940224896368670) (lf 112711552868493) (lf 112711552868493)) (node (lf 16711622839) (lf 909815645750247450) (lf 16711622839) (lf 16711622839)) (node (lf 67626072694859) (lf 8707754993589701623822) (lf 67626072694859) (lf 67626072694859)) (node (lf 3375385) (lf 945863681269973060) (lf 3375385) (lf 3375385))) (node (node (lf 14362787992) (lf 8855364992568851546158) (lf 14362787992) (lf 14362787992)) (node (lf 2105533) (lf 108862456250418) (lf 2105533) (lf 2105533)) (node (lf 2105567) (lf 747682203894595610) (lf 2105567) (lf 2105567)) (lf 3391821)) (node (node (lf 1315079681447624741) (lf 8855365009061525962828) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 100344827939109294114947140) (lf 141304022384750) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 13577380161132188794928) (lf 7305793448880598712356) (lf 13577380161132188794928) (lf 13577380161132188794928)) (lf 8043483056850111528976)) (node (node (lf 61026049810447) (lf 738678858970333196) (lf 61026049810447) (lf 61026049810447)) (node (lf 1744981) (lf 76973196263436) (lf 1744981) (lf 1744981)) (node (lf 140204578791643) (lf 115454224252970) (lf 140204578791643) (lf 140204578791643)) (lf 8043537106642709839900))) (node (node (node (lf 13892837519) (lf 9371756731943835041836) (lf 13892837519) (lf 13892837519)) (node (lf 137451705696443) (lf 1157562553523453978) (lf 137451705696443) (lf 137451705696443)) (node (lf 9224371956933029675210) (lf 7748371182666264117268) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3195173) (lf 945864780781600838) (lf 3195173) (lf 3195173))) (node (node (lf 3959676955) (lf 8043618184630142189620) (lf 3959676955) (lf 3959676955)) (node (lf 13691846853) (lf 141304022384690) (lf 13691846853) (lf 13691846853)) (node (lf 974919) (lf 909811792090644506) (lf 974919) (lf 974919)) (lf 3440993)) (node (node (lf 12215189671) (lf 9372026966613175435342) (lf 12215189671) (lf 12215189671)) (node (lf 8707854109071898083468) (lf 9076545756577952743432) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 139104664576181) (lf 9076743930354720194596) (lf 139104664576181) (lf 139104664576181)) (lf 7600833256674315042832)) (node (node (lf 11879702701) (lf 1157554856002420748) (lf 11879702701) (lf 11879702701)) (node (lf 117112149942421) (lf 7748524300655548481548) (lf 117112149942421) (lf 117112149942421)) (node (lf 9445872513900345000124) (lf 111058056986666) (lf 9445872513900345000124) (lf 9445872513900345000124)) (lf 9371864809538799108124)))) (node (node (node (node (lf 109961364504713) (lf 8855220868584682405918) (lf 109961364504713) (lf 109961364504713)) (node (lf 64324987297813) (lf 1157554856136638478) (lf 64324987297813) (lf 64324987297813)) (node (lf 16577650899) (lf 6125012664882062114830) (lf 16577650899) (lf 16577650899)) (node (lf 2105599) (lf 1098987168514752562) (lf 2105599) (lf 2105599))) (node (node (lf 7674638256168252833928) (lf 9371873825534146887724) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 4228341815) (lf 1157532867514368038) (lf 4228341815) (lf 4228341815)) (node (lf 14832738461) (lf 81371242840084) (lf 14832738461) (lf 14832738461)) (node (lf 3309875) (lf 1126015363751723090) (lf 3309875) (lf 3309875))) (node (node (lf 85837127663781805736280076) (lf 9372026953419035902006) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 14564270279) (lf 141300532625478) (lf 14564270279) (lf 14564270279)) (node (lf 1639371844329504812) (lf 9076707896060143026202) (lf 1639371844329504812) (lf 1639371844329504812)) (lf 3449251)) (node (node (lf 163831125229611) (lf 141303082745889) (lf 163831125229611) (lf 163831125229611)) (node (lf 999912930287337614) (lf 1107960283043577864) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 140204444672215) (lf 1125991174495420454) (lf 140204444672215) (lf 140204444672215)) (lf 9371846788543219826704))) (node (node (node (lf 1206988891270283277) (lf 9371864810638310735902) (lf 1206988891270283277) (lf 1206988891270283277)) (node (lf 3825655849) (lf 738678859909857306) (lf 3825655849) (lf 3825655849)) (node (lf 16711885015) (lf 882783596854001678) (lf 16711885015) (lf 16711885015)) (node (lf 3326217) (lf 137447141654578) (lf 3326217) (lf 3326217))) (node (node (lf 117110136348821) (lf 7600896323561772761134) (lf 117110136348821) (lf 117110136348821)) (node (lf 17114325167) (lf 141300800765994) (lf 17114325167) (lf 17114325167)) (node (lf 14966972575) (lf 9076743921558627172372) (lf 14966972575) (lf 14966972575)) (lf 3227973)) (node (node (lf 14966579355) (lf 9371927876426256826426) (lf 14966579355) (lf 14966579355)) (node (lf 14698520779) (lf 1157559258746617938) (lf 14698520779) (lf 14698520779)) (node (lf 7584211023) (lf 747687705479266340) (lf 7584211023) (lf 7584211023)) (lf 3473791)) (node (node (lf 130303739076749) (lf 1157554855733985288) (lf 130303739076749) (lf 130303739076749)) (node (lf 14027399313) (lf 9002749775282748817420) (lf 14027399313) (lf 14027399313)) (node (lf 69827377979451) (lf 9076707902657212792870) (lf 69827377979451) (lf 69827377979451)) (lf 9371864807339775852568))) (node (node (node (lf 25840603766799) (lf 8043618178033072422952) (lf 25840603766799) (lf 25840603766799)) (node (lf 12416524441) (lf 945840592800858138) (lf 12416524441) (lf 12416524441)) (node (lf 104576584825608357357961242) (lf 9224263827654508593166) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3375389) (lf 9076861041537218084932) (lf 3375389) (lf 3375389))) (node (node (lf 10330573028833030774804) (lf 9150539919346505515054) (lf 10330573028833030774804) (lf 10330573028833030774804)) (node (lf 1450145) (lf 141300800766002) (lf 1450145) (lf 1450145)) (node (lf 1810593) (lf 7748380193164053757978) (lf 1810593) (lf 1810593)) (lf 3277139)) (node (node (lf 99517413531813) (lf 9298122895628379537484) (lf 99517413531813) (lf 99517413531813)) (node (lf 121509793849541) (lf 1157562559697469558) (lf 121509793849541) (lf 121509793849541)) (node (lf 16846332147) (lf 7453376408669798318116) (lf 16846332147) (lf 16846332147)) (lf 7379409277394614468624)) (node (node (lf 104465417232550) (lf 141296639754252) (lf 104465417232550) (lf 104465417232550)) (node (lf 46734814781461) (lf 891789696731332620) (lf 46734814781461) (lf 46734814781461)) (node (lf 9372081034555501002938) (lf 135247849472042) (lf 9372081034555501002938) (lf 9372081034555501002938)) (lf 9297933718055750565916))) (node (node (node (lf 1187857) (lf 7600896322462261133356) (lf 1187857) (lf 1187857)) (node (lf 137451705688218) (lf 1157532867380150308) (lf 137451705688218) (lf 137451705688218)) (node (lf 6241869909) (lf 747678905359712276) (lf 6241869909) (lf 6241869909)) (node (lf 3211559) (lf 1062958371093446726) (lf 3211559) (lf 3211559))) (node (node (lf 10671595675) (lf 9298113875234985246772) (lf 10671595675) (lf 10671595675)) (node (lf 1468220762757857351) (lf 1157554859760517188) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 16712081577) (lf 1098962979258777626) (lf 16712081577) (lf 16712081577)) (lf 3539297)) (node (node (lf 10920724719606218145800) (lf 9372026969911710318676) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 61028197556295) (lf 891787497708077064) (lf 61028197556295) (lf 61028197556295)) (node (lf 136905641074869) (lf 1107975676206366756) (lf 136905641074869) (lf 136905641074869)) (lf 9371720687753653223440)) (node (node (lf 11879686313) (lf 1157562552583929868) (lf 11879686313) (lf 11879686313)) (node (lf 134704470204565) (lf 9076689873965052117004) (lf 134704470204565) (lf 134704470204565)) (node (lf 69827243729007) (lf 1108000964973576234) (lf 69827243729007) (lf 69827243729007)) (lf 9298140883638609985564))))) (node (node (node (node (node (lf 40133852274697) (lf 8043537107742221467678) (lf 40133852274697) (lf 40133852274697)) (node (lf 3691421747) (lf 1157515273717448718) (lf 3691421747) (lf 3691421747)) (node (lf 1761367) (lf 8707809035685718540300) (lf 1761367) (lf 1761367)) (node (lf 115457138711701987074490430) (lf 891820483057057842) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 44531361898505) (lf 7527172396562072010796) (lf 44531361898505) (lf 44531361898505)) (node (lf 8389107765) (lf 1157554857613033508) (lf 8389107765) (lf 8389107765)) (node (lf 6241820701) (lf 9076545763175022510100) (lf 6241820701) (lf 6241820701)) (node (lf 3244331) (lf 9224480031222948347974) (lf 3244331) (lf 3244331))) (node (node (lf 14698143899) (lf 8043618185729653817398) (lf 14698143899) (lf 14698143899)) (node (lf 14362984647) (lf 1157562556342026308) (lf 14362984647) (lf 14362984647)) (node (lf 16107765928) (lf 882790196742488090) (lf 16107765928) (lf 16107765928)) (lf 3309935)) (node (node (lf 97318121824393) (lf 9298239996915272777818) (lf 97318121824393) (lf 97318121824393)) (node (lf 61029271330831) (lf 7748515291257270468616) (lf 61029271330831) (lf 61029271330831)) (node (lf 1135041812513849524) (lf 945847186716180518) (lf 1135041812513849524) (lf 1135041812513849524)) (lf 6862999522521609830416))) (node (node (node (lf 1269901) (lf 9371765731446508404766) (lf 1269901) (lf 1269901)) (node (lf 1098981675520925860) (lf 725164212334313492) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 5973401685) (lf 747675606824828942) (lf 5973401685) (lf 5973401685)) (node (lf 3219847) (lf 111058056986674) (lf 3219847) (lf 3219847))) (node (node (lf 679963) (lf 9372026947921477763116) (lf 679963) (lf 679963)) (node (lf 4228309023) (lf 1157554857747251238) (lf 4228309023) (lf 4228309023)) (node (lf 8523604055) (lf 9076680871163843870740) (lf 8523604055) (lf 8523604055)) (node (lf 3359035) (lf 1108019656671527022) (lf 3359035) (lf 3359035))) (node (node (lf 8117414157133615939732) (lf 8855355991966666555450) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 14027399305) (lf 945866983227408458) (lf 14027399305) (lf 14027399305)) (node (lf 130307900154029) (lf 9224317877447106904090) (lf 130307900154029) (lf 130307900154029)) (lf 3277179)) (node (node (lf 24741897609229) (lf 1157502079175065608) (lf 24741897609229) (lf 24741897609229)) (node (lf 7583965261) (lf 666609713483513868) (lf 7583965261) (lf 7583965261)) (node (lf 1144050661371822262) (lf 9076680881059448520742) (lf 1144050661371822262) (lf 1144050661371822262)) (lf 9371900831738748370960))) (node (node (node (lf 11611021453) (lf 8043735266125826129950) (lf 11611021453) (lf 11611021453)) (node (lf 8120639541) (lf 141297579278362) (lf 8120639541) (lf 8120639541)) (node (lf 16711884953) (lf 78072707956750) (lf 16711884953) (lf 16711884953)) (node (lf 3211535) (lf 9002902928456405270596) (lf 3211535) (lf 3211535))) (node (node (lf 116560313417877) (lf 9371783754641110941742) (lf 116560313417877) (lf 116560313417877)) (node (lf 96718788214909369626001440) (lf 141303619682346) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 761945) (lf 738675004639838234) (lf 761945) (lf 761945)) (lf 3539273)) (node (node (lf 270361) (lf 9372080998813587701818) (lf 270361) (lf 270361)) (node (lf 1679437) (lf 1157559260491448428) (lf 1679437) (lf 1679437)) (node (lf 8523735119) (lf 891802890870865956) (lf 8523735119) (lf 8523735119)) (lf 5829873768000938803216)) (node (node (lf 1062952877763625100) (lf 1157560353292206088) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 120410953392339) (lf 7748380185467472363532) (lf 120410953392339) (lf 120410953392339)) (node (lf 1702429936633724986) (lf 9224317884044176670758) (lf 1702429936633724986) (lf 1702429936633724986)) (lf 6862900449926877265948))) (node (node (node (lf 1216014782356914191) (lf 7527055302971760164908) (lf 1216014782356914191) (lf 1216014782356914191)) (node (lf 67624193450011) (lf 88521021702170) (lf 67624193450011) (lf 67624193450011)) (node (lf 122610245066955) (lf 693635709831168020) (lf 122610245066955) (lf 122610245066955)) (node (lf 3522845) (lf 9224480030123436720196) (lf 3522845) (lf 3522845))) (node (node (lf 1269787) (lf 9371927869829187059758) (lf 1269787) (lf 1269787)) (node (lf 46734412161093) (lf 7382384673) (lf 46734412161093) (lf 46734412161093)) (node (lf 1712289) (lf 891797393312661530) (lf 1712289) (lf 1712289)) (lf 3359063)) (node (node (lf 30239724216359) (lf 9372026965513663807564) (lf 30239724216359) (lf 30239724216359)) (node (lf 121509793800333) (lf 7305577260705321746440) (lf 121509793800333) (lf 121509793800333)) (node (lf 1126035163149394130) (lf 9076689887159191650340) (lf 1126035163149394130) (lf 1126035163149394130)) (lf 9371657637358869921808)) (node (node (lf 3288719377) (lf 891789696731193356) (lf 3288719377) (lf 3288719377)) (node (lf 102762974726248130400632852) (lf 1107962482066341900) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 68727732084845) (lf 1107993268392067114) (lf 68727732084845) (lf 68727732084845)) (lf 7527109337371195686940)))) (node (node (node (node (lf 1188989886728896521) (lf 8043555122140730982430) (lf 1188989886728896521) (lf 1188989886728896521)) (node (lf 64325255864371) (lf 141296774037518) (lf 64325255864371) (lf 64325255864371)) (node (lf 135804250415303) (lf 9003074034455920082956) (lf 135804250415303) (lf 135804250415303)) (node (lf 1153061709118423230) (lf 107759522054194) (lf 1153061709118423230) (lf 1153061709118423230))) (node (node (lf 79724190736521) (lf 8855355984270085161004) (lf 79724190736521) (lf 79724190736521)) (node (lf 12685107381) (lf 1157560355171254308) (lf 12685107381) (lf 12685107381)) (node (lf 14832853205) (lf 1062930883167993876) (lf 14832853205) (lf 14832853205)) (node (lf 3391789) (lf 9076743951245441122378) (lf 3391789) (lf 3391789))) (node (node (lf 15944730714125) (lf 9298077847537477845046) (lf 15944730714125) (lf 15944730714125)) (node (lf 12101460473106039095304) (lf 945864784204152902) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 15906726091) (lf 8707755000186771390490) (lf 15906726091) (lf 15906726091)) (lf 3441009)) (node (node (lf 12416524453) (lf 9372081016405773746266) (lf 12416524453) (lf 12416524453)) (node (lf 113813078204559) (lf 891787500392595464) (lf 113813078204559) (lf 113813078204559)) (node (lf 69827109511255) (lf 891803990382493734) (lf 69827109511255) (lf 69827109511255)) (lf 7822257235954015617040))) (node (node (node (lf 1663131) (lf 9297996769550045495326) (lf 1663131) (lf 1663131)) (node (lf 65424633258023) (lf 891801246838079508) (lf 65424633258023) (lf 65424633258023)) (node (lf 8120901717) (lf 7748380186566983991310) (lf 8120901717) (lf 8120901717)) (node (lf 3416479) (lf 1108000964973576242) (lf 3416479) (lf 3416479))) (node (node (lf 5704687637) (lf 9150395804158429397038) (lf 5704687637) (lf 5704687637)) (node (lf 12819325111) (lf 1157560355305472038) (lf 12819325111) (lf 12819325111)) (node (lf 14967070935) (lf 891794097462362132) (lf 14967070935) (lf 14967070935)) (lf 3440961)) (node (node (lf 52228882915343) (lf 8855364999165921312826) (lf 52228882915343) (lf 52228882915343)) (node (lf 181424653697099) (lf 1157559258209747018) (lf 181424653697099) (lf 181424653697099)) (node (lf 139104127393965) (lf 1107970178648227866) (lf 139104127393965) (lf 139104127393965)) (lf 3416479)) (node (node (lf 59926403915789) (lf 1157509775756574728) (lf 59926403915789) (lf 59926403915789)) (node (lf 7583965201) (lf 8707529812508821061644) (lf 7583965201) (lf 7583965201)) (node (lf 113643749955258445950812216) (lf 8707755006783841157158) (lf 113643749955258445950812216) (lf 113643749955258445950812216)) (lf 8043483061248158040088))) (node (node (node (lf 13758734477) (lf 9298140884738121613342) (lf 13758734477) (lf 13758734477)) (node (lf 12416639157) (lf 1157532866709061658) (lf 12416639157) (lf 12416639157)) (node (lf 52232909905995) (lf 9224254820455253835790) (lf 52232909905995) (lf 52232909905995)) (node (lf 3457297) (lf 909834884250943556) (lf 3457297) (lf 3457297))) (node (node (lf 14429905055) (lf 9371864819434403758126) (lf 14429905055) (lf 14429905055)) (node (lf 2105535) (lf 107762944606258) (lf 2105535) (lf 2105535)) (node (lf 1827037) (lf 9076536759274302636058) (lf 1827037) (lf 1827037)) (lf 3260747)) (node (node (lf 1319065) (lf 9372026963314640552008) (lf 1319065) (lf 1319065)) (node (lf 59929625469003) (lf 135247849963553) (lf 59929625469003) (lf 59929625469003)) (node (lf 62129856946257) (lf 90167335862308) (lf 62129856946257) (lf 62129856946257)) (lf 7379400270195359711248)) (node (node (lf 25841409253391) (lf 1157506477490077708) (lf 25841409253391) (lf 25841409253391)) (node (lf 133055269994707) (lf 76969169731596) (lf 133055269994707) (lf 133055269994707)) (node (lf 139105067229371) (lf 107756703334442) (lf 139105067229371) (lf 139105067229371)) (lf 8855148809891132719132))) (node (node (node (lf 13892722831) (lf 9371729710346070769708) (lf 13892722831) (lf 13892722831)) (node (lf 67623924883483) (lf 1157559254988521498) (lf 67623924883483) (lf 67623924883483)) (node (lf 120410684874907) (lf 9076491719979493965844) (lf 120410684874907) (lf 120410684874907)) (node (lf 3490079) (lf 9076707920249398837318) (lf 3490079) (lf 3490079))) (node (node (lf 3959660571) (lf 9372062977818008420398) (lf 3959660571) (lf 3959660571)) (node (lf 178126521466949) (lf 135250735710258) (lf 178126521466949) (lf 178126521466949)) (node (lf 974959) (lf 1107970178647670810) (lf 974959) (lf 974959)) (lf 3318163)) (node (node (lf 100067236446375) (lf 9298140911126400680014) (lf 100067236446375) (lf 100067236446375)) (node (lf 8707800064226900869260) (lf 7231871349203642138632) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 66528305913909) (lf 9076707901557701165092) (lf 66528305913909) (lf 66528305913909)) (lf 6862963493724590800912)) (node (node (lf 3288670225) (lf 1157536164304470028) (lf 3288670225) (lf 3288670225)) (node (lf 134705007206611) (lf 9076680866765797359628) (lf 134705007206611) (lf 134705007206611)) (node (lf 114852675792889672121417788) (lf 1107994367903711274) (lf 114852675792889672121417788) (lf 114852675792889672121417788)) (lf 8043699236229295472668)))) (node (node (node (node (lf 110512261177481) (lf 6862972508620426952734) (lf 110512261177481) (lf 110512261177481)) (node (lf 64324987412517) (lf 1157536164438687758) (lf 64324987412517) (lf 64324987412517)) (node (lf 14967038163) (lf 7305577264003856629774) (lf 14967038163) (lf 14967038163)) (node (lf 1056893) (lf 945864778902454322) (lf 1056893) (lf 1056893))) (node (node (lf 7674566190327676371080) (lf 8043708252224643252268) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 12685058205) (lf 141298384584742) (lf 12685058205) (lf 12685058205)) (node (lf 14832804045) (lf 891794094777843732) (lf 14832804045) (lf 14832804045)) (node (lf 3162419) (lf 1062964968163213394) (lf 3162419) (lf 3162419))) (node (node (lf 51129237069837) (lf 9371900852629469298742) (lf 51129237069837) (lf 51129237069837)) (node (lf 13490512069) (lf 108859033698337) (lf 13490512069) (lf 13490512069)) (node (lf 68727060930605) (lf 9224263834251578359834) (lf 68727060930605) (lf 68727060930605)) (lf 3252619)) (node (node (lf 1342104577880981547) (lf 88520082333708) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 936862535504150670) (lf 945830695921139720) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 8523800631) (lf 91266847490086) (lf 8523800631) (lf 8523800631)) (lf 9371783738148436525072))) (node (node (node (lf 42333143965709) (lf 8043699237328807100446) (lf 42333143965709) (lf 42333143965709)) (node (lf 16577454263) (lf 141297177182228) (lf 16577454263) (lf 16577454263)) (node (lf 8120901657) (lf 78068681359374) (lf 8120901657) (lf 8120901657)) (node (lf 3547567) (lf 1126029657402867762) (lf 3547567) (lf 3547567))) (node (node (lf 99516339658901) (lf 8855256906177794457646) (lf 99516339658901) (lf 99516339658901)) (node (lf 12819292319) (lf 141300398063658) (lf 12819292319) (lf 12819292319)) (node (lf 14967038159) (lf 7748542319452104507412) (lf 14967038159) (lf 14967038159)) (lf 3547567)) (node (node (lf 86441664369572614550798350) (lf 8855419042361449857082) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 129206509478091) (lf 1157554860700041298) (lf 129206509478091) (lf 129206509478091)) (node (lf 1135037413930401964) (lf 747687701452734500) (lf 1135037413930401964) (lf 1135037413930401964)) (lf 3539325)) (node (node (lf 97318390243469) (lf 891801246032773128) (lf 97318390243469) (lf 97318390243469)) (node (lf 14027448465) (lf 9076491715581447454732) (lf 14027448465) (lf 14027448465)) (node (lf 9445854497302812229816) (lf 9224263840848648126502) (lf 9445854497302812229816) (lf 9445854497302812229816)) (lf 8043618169236979400728))) (node (node (node (lf 112711552966797) (lf 9372062969021915398174) (lf 112711552966797) (lf 112711552966797)) (node (lf 12416622761) (lf 1157536165243994138) (lf 12416622761) (lf 12416622761)) (node (lf 50033349713947) (lf 891790798927478798) (lf 50033349713947) (lf 50033349713947)) (node (lf 3408153) (lf 9076743947946906239044) (lf 3408153) (lf 3408153))) (node (node (lf 14362787998) (lf 9298086850338686091310) (lf 14362787998) (lf 14362787998)) (node (lf 1515697) (lf 108860308766770) (lf 1515697) (lf 1515697)) (node (lf 1826977) (lf 7231871359099246788634) (lf 1826977) (lf 1826977)) (lf 3490125)) (node (node (lf 160531650773029) (lf 9298086866831360507980) (lf 160531650773029) (lf 160531650773029)) (node (lf 100344237589254090412032012) (lf 1157560360539963508) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16174948529) (lf 7748515306650433257508) (lf 16174948529) (lf 16174948529)) (lf 9371648630159615164432)) (node (node (lf 61026049777679) (lf 1157515273583230988) (lf 61026049777679) (lf 61026049777679)) (node (lf 48933972369477) (lf 1098955282677317644) (lf 48933972369477) (lf 48933972369477)) (node (lf 138004481663163) (lf 129749620244522) (lf 138004481663163) (lf 138004481663163)) (lf 6862963500321660567580))) (node (node (node (lf 13892968591) (lf 9371765739143089799212) (lf 13892968591) (lf 13892968591)) (node (lf 1126004373065261210) (lf 141298250367012) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 8191345281055680184474) (lf 8707601874500905631764) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 3227941) (lf 9002956972751445442630) (lf 3227941) (lf 3227941))) (node (node (lf 6107160603) (lf 9297996781644673400884) (lf 6107160603) (lf 6107160603)) (node (lf 14228717765) (lf 1157533969039278148) (lf 14228717765) (lf 14228717765)) (node (lf 974887) (lf 945840589646479386) (lf 974887) (lf 974887)) (lf 3473761)) (node (node (lf 12215238823) (lf 9372062995410194464846) (lf 12215238823) (lf 12215238823)) (node (lf 1695823) (lf 945830694041763848) (lf 1695823) (lf 1695823)) (node (lf 134706483601589) (lf 9224317882944665042980) (lf 134706483601589) (lf 134706483601589)) (lf 7822194185559232315408)) (node (node (lf 11879702697) (lf 141296640311308) (lf 11879702697) (lf 11879702697)) (node (lf 134704470319253) (lf 8707754992490189996044) (lf 134704470319253) (lf 134704470319253)) (node (lf 9445872513899808129212) (lf 1107996566926999594) (lf 9445872513899808129212) (lf 9445872513899808129212)) (lf 9371873816738053865500)))) (node (node (node (node (lf 109962438246537) (lf 9297942726354516951070) (lf 109962438246537) (lf 109962438246537)) (node (lf 93091568025198314593222676) (lf 141296774529038) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 135804653068487) (lf 7305604285601620901902) (lf 135804653068487) (lf 135804653068487)) (node (lf 2105597) (lf 1107994367903711282) (lf 2105597) (lf 2105597))) (node (node (lf 221205) (lf 9371900847131911159852) (lf 221205) (lf 221205)) (node (lf 4228341807) (lf 1157533967026012198) (lf 4228341807) (lf 4228341807)) (node (lf 6376087639) (lf 1107966880112853012) (lf 6376087639) (lf 6376087639)) (node (lf 3391797) (lf 9076897078030818508882) (lf 3391797) (lf 3391797))) (node (node (lf 85837127663781805736230924) (lf 9372062982216054931510) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 13490512009) (lf 1157559257941311558) (lf 13490512009) (lf 13490512009)) (node (lf 1639378441399271468) (lf 8707809043382299934746) (lf 1639378441399271468) (lf 1639378441399271468)) (lf 3473785)) (node (node (lf 1417261) (lf 17247879201) (lf 1417261) (lf 1417261)) (node (lf 5436465229) (lf 7305550241306580729868) (lf 5436465229) (lf 5436465229)) (node (lf 140204444672183) (lf 7305793449980110340134) (lf 140204444672183) (lf 140204444672183)) (lf 7600977371862391160848))) (node (node (node (lf 1207006483456327693) (lf 8043708244528061857822) (lf 1207006483456327693) (lf 1207006483456327693)) (node (lf 3825655833) (lf 1157515274522755098) (lf 3825655833) (lf 3825655833)) (node (lf 14564368585) (lf 891790796242960398) (lf 14564368585) (lf 14564368585)) (node (lf 3178765) (lf 1126035154961088562) (lf 3178765) (lf 3178765))) (node (node (lf 98966516727957) (lf 8043618181331607306286) (lf 98966516727957) (lf 98966516727957)) (node (lf 516153) (lf 115459526115370) (lf 516153) (lf 516153)) (node (lf 9371950412022486253726) (lf 9224317874148572020756) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 3293509)) (node (node (lf 8191210140627843104910) (lf 9298239979323086733370) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 15772262603) (lf 1108000967859552338) (lf 15772262603) (lf 15772262603)) (node (lf 7584210991) (lf 90163309264932) (lf 7584210991) (lf 7584210991)) (lf 3539327)) (node (node (lf 846773498580074636) (lf 88519813742600) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 16174948497) (lf 747674506776330252) (lf 16174948497) (lf 16174948497)) (node (lf 68727731871803) (lf 8707809049979369701414) (lf 68727731871803) (lf 68727731871803)) (lf 9372026936926361485336))) (node (node (node (lf 43432789811215) (lf 9371783751342576058408) (lf 43432789811215) (lf 43432789811215)) (node (lf 16711622825) (lf 1157540563290570778) (lf 16711622825) (lf 16711622825)) (node (lf 104576584825608357357895706) (lf 7748542316153569624078) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3391773) (lf 9224434994127162933316) (lf 3391773) (lf 3391773))) (node (node (lf 10330573028833030774792) (lf 9371900848231422787630) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 2105521) (lf 115459526115378) (lf 2105521) (lf 2105521)) (node (lf 1777873) (lf 8707610884998695272474) (lf 1777873) (lf 1777873)) (lf 3391829)) (node (node (lf 11544101029) (lf 8855419052257054507084) (lf 11544101029) (lf 11544101029)) (node (lf 130305886871749) (lf 6124949611188743929864) (lf 130305886871749) (lf 130305886871749)) (node (lf 16443662547) (lf 7748524313849688014884) (lf 16443662547) (lf 16443662547)) (lf 7526983229984559317008)) (node (node (lf 104465417232526) (lf 88520081686540) (lf 104465417232526) (lf 104465417232526)) (node (lf 64327403610181) (lf 909804095509250060) (lf 64327403610181) (lf 64327403610181)) (node (lf 9372081034554964132026) (lf 137447141163050) (lf 9372081034554964132026) (lf 9372081034554964132026)) (lf 9371720694350722990108))) (node (node (node (lf 9346855575561) (lf 8043618180232095678508) (lf 9346855575561) (lf 9346855575561)) (node (lf 4094124077) (lf 891802896977936420) (lf 4094124077) (lf 4094124077)) (node (lf 6241869901) (lf 7231871355800711905300) (lf 6241869901) (lf 6241869901)) (node (lf 3424553) (lf 1098987168515080262) (lf 3424553) (lf 3424553))) (node (node (lf 102815008792731) (lf 9298140896832749518900) (lf 102815008792731) (lf 102815008792731)) (node (lf 118211393167559) (lf 107762944950340) (lf 118211393167559) (lf 118211393167559)) (node (lf 16174882985) (lf 1107970178647736346) (lf 16174882985) (lf 16174882985)) (lf 3178861)) (node (node (lf 10920724719606218129416) (lf 9372081013107238862932) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 43435743043599) (lf 909801896485994504) (lf 43435743043599) (lf 43435743043599)) (node (lf 139104664330421) (lf 1125990074984284196) (lf 139104664330421) (lf 139104664330421)) (lf 7379481334988652527632)) (node (node (lf 11879686289) (lf 725160913396727822) (lf 11879686289) (lf 11879686289)) (node (lf 9003002018649834406084) (lf 9224263826554996965388) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 69827243663455) (lf 1099008059235991594) (lf 69827243663455) (lf 69827243663455)) (lf 9371927859933582409756))))) (node (node (node (node (node (lf 40134926016521) (lf 6862963501421172195358) (lf 40134926016521) (lf 40134926016521)) (node (lf 3959857203) (lf 1157516373229092878) (lf 3959857203) (lf 3959857203)) (node (lf 65426781003847) (lf 945832894944395276) (lf 65426781003847) (lf 65426781003847)) (node (lf 1153061709118619870) (lf 909834881834975282) (lf 1153061709118619870) (lf 1153061709118619870))) (node (node (lf 82209907429036952849072140) (lf 7600977387255553949740) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 4094009373) (lf 90170758905892) (lf 4094009373) (lf 4094009373)) (node (lf 8389369933) (lf 81367216242708) (lf 8389369933) (lf 8389369933)) (node (lf 3260715) (lf 8707809069770579001418) (lf 3260715) (lf 3260715))) (node (node (lf 14698373275) (lf 9297996782744185028662) (lf 14698373275) (lf 14698373275)) (node (lf 1646665) (lf 909835987185123398) (lf 1646665) (lf 1646665)) (node (lf 16644636840) (lf 9076680874462378754074) (lf 16644636840) (lf 16644636840)) (lf 3342703)) (node (node (lf 101716168335497) (lf 9372026973210245202010) (lf 101716168335497) (lf 101716168335497)) (node (lf 100949364644900102929465358) (lf 9224254817156718952456) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1135043461982617780) (lf 1062940778772643878) (lf 1135043461982617780) (lf 1135043461982617780)) (lf 9371765723749927010320))) (node (node (node (lf 1663117) (lf 7527109338470707314718) (lf 1663117) (lf 1663117)) (node (lf 1098981675520925844) (lf 747686058761961492) (lf 1098981675520925844) (lf 1098981675520925844)) (node (lf 8120901719) (lf 7231871352502177021966) (lf 8120901719) (lf 8120901719)) (node (lf 3252619) (lf 1107996566926999602) (lf 3252619) (lf 3252619))) (node (node (lf 679987) (lf 9372062976718496792620) (lf 679987) (lf 679987)) (node (lf 4228243487) (lf 91270270533670) (lf 4228243487) (lf 4228243487)) (node (lf 6376054815) (lf 7453376399873705295892) (lf 6376054815) (lf 6376054815)) (node (lf 3350935) (lf 1126035154961088622) (lf 3350935) (lf 3350935))) (node (node (lf 8117414157133615939724) (lf 9298077849736501100602) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 7969930299079227113608) (lf 1157540566511796298) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 139104396091597) (lf 1062934181837635610) (lf 139104396091597) (lf 139104396091597)) (lf 3309947)) (node (node (lf 59926403964965) (lf 725160912994074632) (lf 59926403964965) (lf 59926403964965)) (node (lf 5436448785) (lf 666609714020384780) (lf 5436448785) (lf 5436448785)) (node (lf 1117028513516011702) (lf 9224254833649393369126) (lf 1117028513516011702) (lf 1117028513516011702)) (lf 9372026932528314974224))) (node (node (node (lf 13758505101) (lf 8043744273325080887326) (lf 13758505101) (lf 13758505101)) (node (lf 3825541145) (lf 88521021210650) (lf 3825541145) (lf 3825541145)) (node (lf 1794139) (lf 1107963581577969678) (lf 1794139) (lf 1794139)) (node (lf 3293455) (lf 9076689904751377694788) (lf 3293455) (lf 3293455))) (node (node (lf 12282224793) (lf 7600959373956556062766) (lf 12282224793) (lf 12282224793)) (node (lf 1564861) (lf 141303753916458) (lf 1564861) (lf 1564861)) (node (lf 761937) (lf 7305649328194964455450) (lf 761937) (lf 761937)) (lf 3162443)) (node (node (lf 270353) (lf 8855355999663247949896) (lf 270353) (lf 270353)) (node (lf 59928820162635) (lf 1157560360003092588) (lf 59928820162635) (lf 59928820162635)) (node (lf 8523735087) (lf 909817289648783396) (lf 8523735087) (lf 8523735087)) (lf 6346382602065745772560)) (node (node (lf 8707709976289488437388) (lf 1125988426656464904) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 133605092925651) (lf 8707610877302113878028) (lf 133605092925651) (lf 133605092925651)) (node (lf 140204713140467) (lf 1098969576329035814) (lf 140204713140467) (lf 140204713140467)) (lf 7526983236581629083676))) (node (node (node (lf 1216014783430656015) (lf 7600842279266732589100) (lf 1216014783430656015) (lf 1216014783430656015)) (node (lf 32439015923739) (lf 84671053283354) (lf 32439015923739) (lf 32439015923739)) (node (lf 138003676356819) (lf 7305604288900155785236) (lf 138003676356819) (lf 138003676356819)) (node (lf 3359007) (lf 7748542346939895201862) (lf 3359007) (lf 3359007))) (node (node (lf 2080612379) (lf 9298239972726016966702) (lf 2080612379) (lf 2080612379)) (node (lf 1459212463857270853) (lf 8657944626) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 9445732885817342951584) (lf 945840589646413850) (lf 9445732885817342951584) (lf 9445732885817342951584)) (lf 3359067)) (node (node (lf 3154452519) (lf 9298276018015710412876) (lf 3154452519) (lf 3154452519)) (node (lf 130305886822541) (lf 7748299118475156291592) (lf 130305886822541) (lf 130305886822541)) (node (lf 2007157) (lf 9224263839749136498724) (lf 2007157) (lf 2007157)) (lf 9371702673355143708688)) (node (node (lf 7583703087) (lf 891801246301208588) (lf 7583703087) (lf 7583703087)) (node (lf 102762974726248130400518164) (lf 7305793435686459179020) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 68727732084797) (lf 909835981346619434) (lf 68727732084797) (lf 68727732084797)) (lf 8043618171436002656284)))) (node (node (node (node (lf 1188989886728962057) (lf 8855211861385427648542) (lf 1188989886728962057) (lf 1188989886728962057)) (node (lf 33538661834789) (lf 1157532865903755278) (lf 33538661834789) (lf 33538661834789)) (node (lf 14564384967) (lf 9224434963340837355532) (lf 14564384967) (lf 14564384967)) (node (lf 1153061708849987774) (lf 1107993268392067122) (lf 1153061708849987774) (lf 1153061708849987774))) (node (node (lf 97316510998665) (lf 9150503889449974857772) (lf 97316510998665) (lf 97316510998665)) (node (lf 12685107373) (lf 1125990077601628196) (lf 12685107373) (lf 12685107373)) (node (lf 14832853197) (lf 81371242774548) (lf 14832853197) (lf 14832853197)) (node (lf 3457325) (lf 9224317903835385970762) (lf 3457325) (lf 3457325))) (node (node (lf 33537051025429) (lf 9371864823832450269238) (lf 33537051025429) (lf 33537051025429)) (node (lf 12101460473106039078920) (lf 945864782056669254) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 16846250187) (lf 891797395997245466) (lf 16846250187) (lf 16846250187)) (lf 3457393)) (node (node (lf 11342749833) (lf 9372063014101892137072) (lf 11342749833) (lf 11342749833)) (node (lf 122609439662223) (lf 9224263824355973709832) (lf 122609439662223) (lf 122609439662223)) (node (lf 69827109511223) (lf 909818389160411174) (lf 69827109511223) (lf 69827109511223)) (lf 8043618164838932889616))) (node (node (node (lf 111061010333836) (lf 9371783745845017919518) (lf 111061010333836) (lf 111061010333836)) (node (lf 11437512784544570728486) (lf 1157536164841340948) (lf 11437512784544570728486) (lf 11437512784544570728486)) (node (lf 5973385241) (lf 8707610878401625505806) (lf 5973385241) (lf 5973385241)) (node (lf 3449251) (lf 1126015363751493682) (lf 3449251) (lf 3449251))) (node (node (lf 29139004497941) (lf 9371756733043346669614) (lf 29139004497941) (lf 29139004497941)) (node (lf 12819325087) (lf 1157562554328760358) (lf 12819325087) (lf 12819325087)) (node (lf 14967070927) (lf 9002902902068126203924) (lf 14967070927) (lf 14967070927)) (lf 3473729)) (node (node (lf 52231030431771) (lf 9298086856935755857978) (lf 52231030431771) (lf 52231030431771)) (node (lf 181425459003467) (lf 1157560357721391178) (lf 181425459003467) (lf 181425459003467)) (node (lf 1135039063399416012) (lf 1125984577426145306) (lf 1135039063399416012) (lf 1135039063399416012)) (lf 3441021)) (node (node (lf 90671650296583557193433100) (lf 1157516372826439688) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 14027448525) (lf 9076464693983683182604) (lf 14027448525) (lf 14027448525)) (node (lf 13872528070710259286072) (lf 891803993067012134) (lf 13872528070710259286072) (lf 13872528070710259286072)) (lf 8043492068447412797464))) (node (node (node (lf 95118293082253) (lf 9371927861033094037534) (lf 95118293082253) (lf 95118293082253)) (node (lf 12416639145) (lf 891801247240732698) (lf 12416639145) (lf 12416639145)) (node (lf 67626341195859) (lf 7453376396575170412558) (lf 67626341195859) (lf 67626341195859)) (node (lf 3490065) (lf 9076707919149887209540) (lf 3490065) (lf 3490065))) (node (node (lf 12215107736) (lf 7822347324439237607470) (lf 12215107736) (lf 12215107736)) (node (lf 1548465) (lf 141300398063666) (lf 1548465) (lf 1548465)) (node (lf 1827033) (lf 9224110711864247484442) (lf 1827033) (lf 1827033)) (lf 3293515)) (node (node (lf 1319057) (lf 9372062992111659581512) (lf 1319057) (lf 1319057)) (node (lf 59928551710733) (lf 135248588226670) (lf 59928551710733) (lf 59928551710733)) (node (lf 111225898279995991998988336) (lf 1098968476816916516) (lf 111225898279995991998988336) (lf 111225898279995991998988336)) (lf 7526974222785304559632)) (node (node (lf 61026049810471) (lf 725164211797442572) (lf 61026049810471) (lf 61026049810471)) (node (lf 133055538430163) (lf 891789696731267084) (lf 133055538430163) (lf 133055538430163)) (node (lf 139105067163867) (lf 108856349179946) (lf 139105067163867) (lf 139105067163867)) (lf 9297870667660967264284))) (node (node (node (lf 113811198713999) (lf 9150395803058917769260) (lf 113811198713999) (lf 113811198713999)) (node (lf 94905178124558541550665754) (lf 1107974029354909722) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 138003407855771) (lf 738671706104954900) (lf 138003407855771) (lf 138003407855771)) (node (lf 3522847) (lf 9224281872839343685702) (lf 3522847) (lf 3522847))) (node (node (lf 6107144219) (lf 9372080992216517935150) (lf 6107144219) (lf 6107144219)) (node (lf 117111747322053) (lf 141303753916466) (lf 117111747322053) (lf 117111747322053)) (node (lf 909383) (lf 882790193923768346) (lf 909383) (lf 909383)) (lf 3375457)) (node (node (lf 100067236446375) (lf 9371927887421373104206) (lf 100067236446375) (lf 100067236446375)) (node (lf 8707854109071898132620) (lf 7305658325498614562824) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 68727329169461) (lf 8707809048879858073636) (lf 68727329169461) (lf 68727329169461)) (lf 7379472327789397770256)) (node (node (lf 7583703081) (lf 945844441829752844) (lf 7583703081) (lf 7583703081)) (node (lf 121510330785941) (lf 9224254819355742208012) (lf 121510330785941) (lf 121510330785941)) (node (lf 114852675792886373586534460) (lf 1126008766681628714) (lf 114852675792886373586534460) (lf 114852675792886373586534460)) (lf 8855355975473992138780)))) (node (node (node (node (lf 110512261243017) (lf 7379481342685233922078) (lf 110512261243017) (lf 110512261243017)) (node (lf 64324987412501) (lf 1157540562485264398) (lf 64324987412501) (lf 64324987412501)) (node (lf 135804116164807) (lf 7748299121773691174926) (lf 135804116164807) (lf 135804116164807)) (node (lf 1056889) (lf 1062958370958917682) (lf 1056889) (lf 1056889))) (node (node (lf 7674638256168252850316) (lf 8855364991469339918380) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 16980091061) (lf 91270270042150) (lf 16980091061) (lf 16980091061)) (node (lf 16980353237) (lf 909808493555761172) (lf 16980353237) (lf 16980353237)) (node (lf 3227955) (lf 9076861049233799479378) (lf 3227955) (lf 3227955))) (node (node (lf 85837127537679366701088780) (lf 9298140897932261146678) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 110514274869385) (lf 108862456578118) (lf 110514274869385) (lf 110514274869385)) (node (lf 62129722466349) (lf 7748542322750639390746) (lf 62129722466349) (lf 62129722466349)) (lf 3408249)) (node (node (lf 163830319906859) (lf 141296773898254) (lf 163830319906859) (lf 163830319906859)) (node (lf 999913480378728590) (lf 9076743914961557405704) (lf 999913480378728590) (lf 999913480378728590)) (node (lf 69826975031351) (lf 1098969576328544294) (lf 69826975031351) (lf 69826975031351)) (lf 7600959357463881646096))) (node (node (node (lf 42334217707533) (lf 8855355976573503766558) (lf 42334217707533) (lf 42334217707533)) (node (lf 16577388711) (lf 1157559254585868308) (lf 16577388711) (lf 16577388711)) (node (lf 14564384981) (lf 891790796242894862) (lf 14564384981) (lf 14564384981)) (node (lf 3383707) (lf 134148204118066) (lf 3383707) (lf 3383707))) (node (node (lf 117108525703317) (lf 9150404811357684154414) (lf 117108525703317) (lf 117108525703317)) (node (lf 17114325175) (lf 108862456250410) (lf 17114325175) (lf 17114325175)) (node (lf 17114587351) (lf 909808495971876884) (lf 17114587351) (lf 17114587351)) (lf 3178821)) (node (node (lf 10551960982613844549646) (lf 9150566947541339553850) (lf 10551960982613844549646) (lf 10551960982613844549646)) (node (lf 13893214411) (lf 115459526344786) (lf 13893214411) (lf 13893214411)) (node (lf 1135039063399170220) (lf 7305658340891777351716) (lf 1135039063399170220) (lf 1135039063399170220)) (lf 3359103)) (node (node (lf 130304007577765) (lf 1157536164036034568) (lf 130304007577765) (lf 130304007577765)) (node (lf 14027432137) (lf 738667308058443788) (lf 14027432137) (lf 14027432137)) (node (lf 2056315) (lf 7748542329347709157414) (lf 2056315) (lf 2056315)) (lf 9297996766251510611992))) (node (node (node (lf 918828892453732493) (lf 9372080983420424912926) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 12416622745) (lf 945840589646340122) (lf 12416622745) (lf 12416622745)) (node (lf 67626072694811) (lf 9002902898769591320590) (lf 67626072694811) (lf 67626072694811)) (node (lf 3424537) (lf 9224317900536851087428) (lf 3424537) (lf 3424537))) (node (node (lf 1253401) (lf 9371873826633658515502) (lf 1253401) (lf 1253401)) (node (lf 1515681) (lf 141300532297778) (lf 1515681) (lf 1515681)) (node (lf 1810641) (lf 7305658335394219212826) (lf 1810641) (lf 1810641)) (lf 3359055)) (node (node (lf 160532187643941) (lf 9371873843126332932172) (lf 160532187643941) (lf 160532187643941)) (node (lf 100344827939109294114947084) (lf 1157562559563251828) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1153054011597390000) (lf 882795694300626980) (lf 1153054011597390000) (lf 1153054011597390000)) (lf 6346391609265000529936)) (node (node (lf 91277957943850287122137102) (lf 1157516373094875148) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 51132995625029) (lf 1107962482066276364) (lf 51132995625029) (lf 51132995625029)) (node (lf 9372081034555501134042) (lf 7382384682) (lf 9372081034555501134042) (lf 9372081034555501134042)) (lf 7379472334386467536924))) (node (node (node (lf 113811198828687) (lf 7379535393577343860780) (lf 113811198828687) (lf 113811198828687)) (node (lf 1126004373065261210) (lf 90170758414372) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 9224371956933029675162) (lf 738671710131486740) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3309861) (lf 9076743949046417866822) (lf 3309861) (lf 3309861))) (node (node (lf 50031738740763) (lf 9371783757939645825076) (lf 50031738740763) (lf 50031738740763)) (node (lf 14228750533) (lf 1157536168062566468) (lf 14228750533) (lf 14228750533)) (node (lf 581671) (lf 1062934181702942746) (lf 581671) (lf 581671)) (lf 3490145)) (node (node (lf 1384489) (lf 9372081009808703979598) (lf 1384489) (lf 1384489)) (node (lf 44535523139599) (lf 1107960283043020808) (lf 44535523139599) (lf 44535523139599)) (node (lf 139104933028053) (lf 1062939679395774500) (lf 139104933028053) (lf 139104933028053)) (lf 8043555114444149587984)) (node (node (lf 11879702673) (lf 1157559254048997388) (lf 11879702673) (lf 11879702673)) (node (lf 119311307415701) (lf 891789699415851020) (lf 119311307415701) (lf 119311307415701)) (node (lf 9445872510601273245884) (lf 115456103563306) (lf 9445872510601273245884) (lf 9445872510601273245884)) (lf 8855419025868775440412)))) (node (node (node (node (lf 109962438312073) (lf 9371729702649489375262) (lf 109962438312073) (lf 109962438312073)) (node (lf 101716973625493) (lf 1157559254183215118) (lf 101716973625493) (lf 101716973625493)) (node (lf 16577716439) (lf 738668407570071566) (lf 16577716439) (lf 16577716439)) (node (lf 2105593) (lf 1126008766681628722) (lf 2105593) (lf 2105593))) (node (node (lf 417813) (lf 8855419034664868462636) (lf 417813) (lf 417813)) (node (lf 4228341791) (lf 1157536166049300518) (lf 4228341791) (lf 4228341791)) (node (lf 6376087631) (lf 1125981278890770452) (lf 6376087631) (lf 6376087631)) (node (lf 3424565) (lf 9224471030620763357266) (lf 3424565) (lf 3424565))) (node (node (lf 86322065875085) (lf 9372080996614564446262) (lf 86322065875085) (lf 86322065875085)) (node (lf 14027399365) (lf 1157560357452955718) (lf 14027399365) (lf 14027399365)) (node (lf 132507057873101) (lf 945840591525789722) (lf 132507057873101) (lf 132507057873101)) (lf 3506553)) (node (node (lf 26941055131685) (lf 141303619682337) (lf 26941055131685) (lf 26941055131685)) (node (lf 5436465225) (lf 7748272099076415275020) (lf 5436465225) (lf 5436465225)) (node (lf 136905775308983) (lf 7748515307749944885286) (lf 136905775308983) (lf 136905775308983)) (lf 8043699229632225706000))) (node (node (node (lf 1207006484530069517) (lf 8855364983772758523934) (lf 1207006484530069517) (lf 1207006484530069517)) (node (lf 8120639543) (lf 747686059164614682) (lf 8120639543) (lf 8120639543)) (node (lf 14564368537) (lf 909805195020877838) (lf 14564368537) (lf 14564368537)) (node (lf 3293453) (lf 7748524331441874059332) (lf 3293453) (lf 3293453))) (node (node (lf 116558702772373) (lf 8855274920576303972398) (lf 116558702772373) (lf 116558702772373)) (node (lf 516145) (lf 141301337702442) (lf 516145) (lf 516145)) (node (lf 778333) (lf 1062930883302752276) (lf 778333) (lf 778333)) (lf 3342661)) (node (node (lf 1318945) (lf 9372026955618059157562) (lf 1318945) (lf 1318945)) (node (lf 129207314800843) (lf 1157560358258262098) (lf 129207314800843) (lf 129207314800843)) (node (lf 69826572574799) (lf 90167335796772) (lf 69826572574799) (lf 69826572574799)) (lf 6346364587667236257808)) (node (node (lf 1062952877965025444) (lf 141296371875848) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 1728595) (lf 747674507313201164) (lf 1728595) (lf 1728595)) (node (lf 69827243499579) (lf 945847188595556390) (lf 69827243499579) (lf 69827243499579)) (lf 9372062965723380514840))) (node (node (node (lf 43433863553039) (lf 9371927866530652176424) (lf 43433863553039) (lf 43433863553039)) (node (lf 16711622809) (lf 1062938033081122842) (lf 16711622809) (lf 16711622809)) (node (lf 121510733439179) (lf 945833994456023054) (lf 121510733439179) (lf 121510733439179)) (node (lf 3440925) (lf 1098986069003452484) (lf 3440925) (lf 3440925))) (node (node (lf 84628054252200188107194376) (lf 9150548926545760272430) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 2105505) (lf 141301337702450) (lf 2105505) (lf 2105505)) (node (lf 2105561) (lf 747682207921127450) (lf 2105561) (lf 2105561)) (lf 3424597)) (node (node (lf 12080971941) (lf 9298140910026889052236) (lf 12080971941) (lf 12080971941)) (node (lf 130305886871693) (lf 7748263089678137262088) (lf 130305886871693) (lf 130305886871693)) (node (lf 16846348531) (lf 8707755005684329529380) (lf 16846348531) (lf 16846348531)) (lf 7600770206279531741200)) (node (node (lf 855780697969049742) (lf 141296639819788) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 64327672045637) (lf 945832893065084940) (lf 64327672045637) (lf 64327672045637)) (node (lf 9298289549712696230074) (lf 891820483057057834) (lf 9298289549712696230074) (lf 9298289549712696230074)) (lf 7600842270470639566876))) (node (node (node (lf 26939175854093) (lf 8855274919476792344620) (lf 26939175854093) (lf 26939175854093)) (node (lf 4094124061) (lf 1157533966891794468) (lf 4094124061) (lf 4094124061)) (node (lf 8389369947) (lf 7305658332095684329492) (lf 8389369947) (lf 8389369947)) (node (lf 3506473) (lf 1107994367904038982) (lf 3506473) (lf 3506473))) (node (node (lf 12550643867) (lf 9372026952319524274228) (lf 12550643867) (lf 12550643867)) (node (lf 117661570236615) (lf 141300398407748) (lf 117661570236615) (lf 117661570236615)) (node (lf 16711753897) (lf 1125984577425653786) (lf 16711753897) (lf 16711753897)) (lf 3244397)) (node (node (lf 97318121824421) (lf 9372026971011221946454) (lf 97318121824421) (lf 97318121824421)) (node (lf 52232104534031) (lf 945830694041829384) (lf 52232104534031) (lf 52232104534031)) (node (lf 1135043461982863572) (lf 91262820892710) (lf 1135043461982863572) (lf 1135043461982863572)) (lf 7527055287578597376016)) (node (node (lf 11879653521) (lf 1157506477624295438) (lf 11879653521) (lf 11879653521)) (node (lf 8117540287063797563540) (lf 7748542315054057996300) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 69827243663423) (lf 1126029657402867754) (lf 69827243663423) (lf 69827243663423)) (lf 9372026939125384740892))))))
set_option maxRecDepth 524288 in
private def p26269 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x187c48e891f05b20b4c166890909d6158c78988f10ad63d4c7a349098aba13aa45cc71b0e5d1a3e169868f05b222e430f84e90c3a3d2c11185808d1f186c30f891d0c3a247c484868f0ace15a47a889150a1a188430f861d09c6140c280815b1e6614da347cf4302a2144430d86211236187448f8611006206ec43a81eb051206cc346868f0c5a18c438587310bde131c2a94f43921222e428684e90a22186c30f86211236187448f861109c6136416f82d302521f8c245828b0bde1cac316870b1e8615fc7af8f330a6e243c0ad83a510b207bc2a94909917213a430d861f123a187448f88f10b0215ac7a88f429173144430d861f123a187448f8611015222e40a8890911e205842b58285048a149410e890f0d3e121c317872f0bdd242645c8f5d1ea2142c286861b0c3e2474310861d123e138c16982cd04e624247a98569122a3d7c79985371ec3056c2814f5f8c3e18842804f5d89d23d5e30f861d044216027a3c273121122e630d861f123a187448f8f47117223c42b584e90b0216947a74f478a1a13a4310861f0c3a138c26c82dd05a606f429b836b1e8e0fec2bf4f479eae3d1a45cc50d09d2187c30e8f5d0afe3d5c5a5802311713d76285850d0c3a186c48f84d909a60b4c16680bb0fc6009413b8479121224647adc0f11eb316f45394f578c36187c48e861d123e0b64169856b044a23c27a8cf510152142c01885110c36187c48e86211236187448f82d3059a05440dd887502c207ac14481b30d1e09cc31889090cc23d4c2b48915017202ec3d987e3028a3d56245811c9ea72d5c562826915d53d4601885110c36187c48e86211236187448f861109be13647a58151037621d429b81eb051206cc1b3868f080618c448a87310ad2120c2f74f4b8c36187c48e861d123e0b64169822911e215ac5458f4b146d3d3e5aa84ed16953d3656089f3034a2a1245cc61b0c42246c27184d305ba0b340ee83971172150c4894f438c360b4c26c82df02521f8c4fb8a37021a3d0c5364f4b84262baa7a3cac513ee186c16e82d31e8e2a2a7a4c1c310e93d0e16e82cd1e8600a40ee81749e8f06f40d288749e872aac30d82dd059a00a45628a1f03b2073445c4ed9966a1f6e0538ae28db30d2c76c46858696069403e87708c4f188430e8ac316562d0c297853709d2142c0ce8b53032e1a0434286890c46189c31486710d6e1b6436787db15fe3d0c51a809d014229a459c8029143a0df458d8f4588320c127a1c61f0c360bdc1e983f31672114c1e184050b462d44203830516351f6e310861d0a5e14dc0ce84e90c3e1f6c5a5858104163d0c0ac8a889e87187c30e8581044228d404f8ae88fb7188430e852f0a162d4c29b819d0c3e186c3ed8a89037627d41a5832f05da16e42b489688fb7188430f815502ee140a249c61b0972139a157c4930202049a081c2af020604f20fdc1fb02b6064213ecf43050209f43ed4f438faa0a243f44f418c2e109c24e84ca9e530b142d78f290d593cd61db8f349e7f3c9c08e4f3d859a134c09e4f3b8996180c39b86ee9e7301240b04831906211d279bc55b09d53cd6177832693c327844f182e09e670bbc24a836a86670ccc1c94f2f8d560b12463c3b11e5e139a418c3cb079a158c23c48179062017c02e8816906320c402d88c69e6315642d24f2f86260e4a796c55f0b453cae31a86fa9e5318bc38c4f278996197439686f09e4711ec7914f258e5a1a32791c49d1e45126e0a5849b00aa049a791c4250782132c1f186f10e5a1b7237bc6330dee132a790c2890d23121c28c81b306b21a4436ac6f90da91cde39c87369e3f10b41f34f1d87f6089278dc1fb0526056c4e9c9d513a60b8278cc1fb0526056c0de4a8f951e2a441704f17823a087432f871b0d3d3c562af84ea9e27056c14982249e23142c2754a298c661ac2513ca2714520b82787cab315620b82549ca93152a0b8276ac32d1daa0662393c6ed0e4d1a9639c86a48c0b184c3024f0d8e5a1972785c6190aa23c26162870f0e221aba783c3f3079d3c1626586e70e721bba36bc7090e721b5a37ec7210df93c0e76a832e9e0308840b04eff8c42187430d89770a8225c277ec1cf03aa282277dc6210c3a186c47788e90a26233277cc2dd059a076a761c5611d853af63138ebc9def07340cd4ef587e61a2e07080be8c5718ac3454ef38d160ba431586be9de30cc4777ced50335191639186449ddb106406a46cb8e2a1b2a768ced109e229a40528b388cf318ac33c4ee38c4218747714eeb834e3ba60ac8ee79dbe1a02488c5490a82244236dc7030db53b9618a85009dc70d742974ed18ac63b42770cb5106f62c7a761c61f0c363b0a76fc7210ce13b7630f861d05b20b4c2c08edb044518f6390863c9db7187c30e83f50afd1a6638186988b2f165c4764ec59da60cc2435c6210c3a3b144354ed9865e3b5e76582e89dab1a24769c6ed0d9d3b4627884f71d623b1c58d4ecf865e3b361768ecb8d8e3b2639086b69d8f187c30d84170b453b16310861d0a2e14644734ec38836168a435c86b0a2621a2760c1a715113afe1a482ec8d831c8c3604ebd8d0a066275dc7150d093ae65348b2b08aa2ce275bc4f716353ad62748eb388320f42758c4f509e22d42757c5170a322612756cb2b09da2cba33dc7230cf53aae59c81cf15453aa61d481ef0aa1) (q (ReplayFast.packedGroup 6 0xb7c16e801501351c36027861f0c3625a430e896b0c42259426c82df05a6247447c89611ea2056c38688930fe614540948b45017615a44ac49618c36247447c861f0c42136416f82d3044204a43f985030e1b186c48e88f9009e18744b5862112ca138c16f82dd02b6063c449809b0e1a1e824abc6210c3e060c281491d809e187c30d89690c3a25ac31082d9059a082c2b5891d168a160457185590a062d1c0c1892992362a9248ec2d3009e0b7430d862112ca18744b585150386224a48dc239119b08b404648259e32140a027c825009e187431085370c3e3d844894825809e1874310861b0c3e25a44b584e305be0b7447c89090ad627dc489852f02be142c2868b57104a23340c0809b13821e8448ac07d0052287a466cb4b158a186c16e82cd03b62aac0e788cc9227187431087b38f6614da487c2e912173d1c0aa49098c42187c30e858109d214ba42cc65d0e5a1952027c61f0c3625a430e896b009e15ac42c88f8809f187431085370062144430d89650c22138c26982dd059a14bc285850d12121fcc02787a1028e07c41d685530e2618cc327808700b207741cb88cd00be255a484c61b0c3a25ac30884d909a60b4c166814309160a2c2f787330c66198c08d80e504ee11e449480f112c123c6318870e90b3186c30e896b0c3e25a42b4895905b2188429b81bb05a6159c11480bb0fe60a2c288848b0c22050c0548031023a198c31987330bda14bc2868025104b16dc30d861d12d6136426982d3059a09dc23c89290b7a25823d9c2dd05a606f23c3c2dd05a606fa386c10b033a1454019805713e50b0e310861f0a06005c280408d9ebe138c046800105860b8c30d862112361c3448783a50c3a247c28984870c220b7c16e87b300620d64369862d0e16154c0f887870fc7008c04c47b38c361c34487808d0002138c16f82dd0f650b0e30d870d121e023400084e305be0b7416187b381361f8c3c342c3811a000426f84e3064e186c310891b0c3a247c386890f0a26023400082c309c60b7c16e802500463cf404c8a1b104a1e1c02e891305fa0352386c70d05861ecc5a284e309b223c4177885906e523c6161861f0c3a21d62bf855d1db1216616184e309b20bbc01383688f670b0c30d861f123a187448f84e309b215a448a82ef10b11c3616184e309b2216430d86211236187448f851510ea1c3404680010c3e247430884df09b20b7c16c82d305c60bbc48a8569085a120c2d887170c5a1b741f380a901c61ecc0588f6c8fc7186c310891b0c3a247c28982c305ba0b4c4f980371e911a3e0168126811b0b0c30d86211236187448f84e309b20234289890f0e1a1a3c3f1885986d2009c1b9470d8c36188448d861d123e144c487851510ea0b0c30f891d05ba0b4c124824510b223c40ad804d038d1a3e30d861f123a2454216861d123e15a4310891b011a144c487851510ea0b0c30882dd05a616c438c862f0c961c347b189c10f0e07c42c3868f1ec2071a386c61b0c3e247448a842d0c3a247c2b486110b621c64317864b0c42246c0468513121e145443a82c309c61364484868f06460dca347c03100a61e1c0a3868e811b0b0c30d861f123a188448d861d123e18444dd831d06462424046870d0c5e1c644cd890b122a15a47b4c42d0b61242e30d861f123a0b0c4dd899b063a0c8c310891b12120234386862f0cfa2c4c48584350f66005c42c84f702f5266e124824b10b2005c3d9490b858626ec18e83230c36188448d8909011a1c3431787190cae266c30f891d0c3a247c30884df09b216c42b3856b080623c406e80b90f650236161861b0c42246c30884e309b2134c2a983a507420eb448789130f0e0dcc0468398921307bc0f88859002a1e1a3f1c2c30c36188448d861d123e0bbc4878513064626ea347c3ad01150b0e34785110c36187c48e86211236187448f861109be1364298852f12120b0c26284c9085a10c421a891512161ecc17783fd07fe159c05b87e3051617bc39580e10c5a3d8c3858787123307c42a942c39212188430e868f0a5e144430d861f123a247c30884df09b2134c7b480a90586159c2b4856b122a23c41fe80b901760d743d987e3028a122c1458f710c5a197439581190bda039423a891908ae3dd622c8b269ee3186c30f891d049605147b5c65501b50b0e7b480a90a22186c30f891d0c42246c30e891f0c22138c16f82dd1ed61f8c0a1848b05163d9c2f782c30492092c395873310b21ecc31686330e16198c2a9811d07520eb4018890b0f0e005c04d4f6b9ed202a4310861d0d1e14bc29885110c36187c48e891b0c223dac2d887170e321c7c316862f0c661cac38686591ee21ecc0a280df00023d8c3c38f7383e20eb42a94f718c3a186c48f8611016e02d448a88f109063dbe14285ee9ed7092c12287b3016a23c27b4c9090c421874347852f0a62186c26c82df05a63da47b58f6d8fc601540944f6b8a22186c30f891d0c42246c30e891f0c22137c16f82d909160a2c2f78f670e560b0c124824b0c5a21643d9870b01c6154c00b83a912153da630d861f123a187448f84df09b2159c2b4840112293d9e145848b0b6217bc38b8f658e5a1caa7b1c4e305be0b74029809a921324247a84f4b9e960bb27a8c61f0c42140a7a5c6bf0cf205627a3c6771e871bb435e49098c42187434785310c36) (ReplayFast.packedGroup 6 0x187c30d86111e46128c4c08855019202fa227c3a1075a25d43d4806d072503f624180a90c3e186c30884d909a61bbc37886f30c6e18b431786670cba1b74395865707ce0f8c2f6856f077e16dc4808473131616f422b8453089e250c08c8a55100203f405a88550f7e04cc15e80da8937187c30d82d305160a0414488011286229c07f849a85830b8c24180a90c2215a421683e70dba1b7c316862f0e2e1cbc2f782c10b610b961e982f7043a18743108537009e0f4c30f861b0a5e143417285690ade2404310861f09c6137c28185011e320c9c1618049017d0b9627184d30722186c26f8b1d16022d2c59682e506f6252c19389298e1a13dc55548f98c3a186c4be84e309be2bec1728951064e2c4c38684f7154918a606f885902390876314861d0c3e047c10e86210afe13a42ac852f11f21c3424348f98c421874314861f0afe13a42978587044223e4027462987ea0f4c08f821d0c42187416e82d30c5229e429b89091ec206741058221017206f41838045003205dc4944a79809e3d1c35e8a791eae1e1a53cc04f023e087453c8f470d7a15d43c3818102bd3d1e1fa8ed892d3187c30d896894f318a408f821d009e188430e84d905be0b4c4ef8a7909d215642ba852f090e1af407080cf017a012407d812694f318a44ef8f5714f2187c30d85a494f318a44ef811f043a0384067804f05be29e44898f398046009479e4a7991f2121a4efc61f0c360b6416682390ab225a621085a28c530fd41e9811f009e188430f861d1ebe0c1c4b485590b02140c105822102ee277c3c3862893bf188430e8537033a24a24b4c11f043a1c341fa84df09a60b641668965884608e4449c0e101a518a635e8ed8880f2c4c59a8407168d087602786210c3e187416c82cd0a061404183821d14f2277c31488930b021564581896512ae08e44668a9a92cb2bec47cc7870d79224e02786210c3e140c280830714f208744ef862915f63db435ec6210c3a186c4498969132118a616e8177009e187c30e861b09c60b7c31485810afe26ec105822107a61e1c142809b0d7a2a144f98153007200dc3aa4629809e187430d82d3059a156c2ae8629044223e41a486bd004a009c3c3827515762cc4449826912891af616e82d3038e224c4b246298aba05dc30f861d0b0e0f4c47c804f0c42187430d835106923ce417586bd0c5219dc7a381549e730b741698f3913aa070c0b04f39804e02f479c8a8093bf2b3c4ef804e9e8f145c28c899093bf2b8c1a8834913be009c56d4a7982ee188430f861d0a6e2424297819d041608842748edb0afe0f4c494c92914f2054c567492990ea054c0538a8290eb029c57c415382a63d1c175421d8c42187c30e821d121214bc05c84e90afd087630f86210a020c1c281804f0c3a087457d8929017221d2494c04f043a3c740bb861f0c3a161c2c083d30ab2121c0c18787150a0a1417586bd0c5219dc7a68154890f2b8c5a382d9059a24a210ec2dd1e3a159c05486210c3e187430d84e305be3dc44c8898f0ffe121c449828b1eda23fc1228f6b02a20874018803501361e9a7b8c2dd1e3a159c054861f0c3a186c27182df0a26145c4c98803115212247b68903048a0a0c3c38151043a00c401a809b0f553db611087869ed7188430e861b13221e1c4494f618c42187427184d305ba0b4c29b89090a5e143411081bd06023d5601183969e932c0c1a48b2e9e3b187c30e80b7016a161a78bc61f0c3a186c4c98593130526ee30f861d0b0202ec2bf49698a2e22a24b2c61d0c3618844c884e305be0b74169809b038e1eac45480370a2e27ca449c6210c36224a4b0c24b1ecd2566310861f0a11224e289851911491f8e310861f09c6137c1938500823f0fec17b404f823e013c30d862112ca18744b587e30a2a1e1c44947e38fc620ee0bb8f508fc7013c08f8a850c36187c4b4861d12d61f8c4ac8569168a161c17b8f5f04162bec18387bb05d11f8e0278ae3023e2a1430d861f12d218744b583d310762bec3f1856b04262d1451983f511f3029c59a483b809e2b8c08f8a850c3e186c4b4861d12d620ec47c856b04262d141fd8a3290770b641698f1d04451fce19182f28fc70bb43ddcf4702ad1c36310861f0316140a34fc6350ca11a7616e811f0c36013c30e896b0c42259416981c7112614547a6411f9ea2187c310811f0a0106ce30f861d09be13642c085870aba0ffa08fc70d0062054430d861d12d618844b2811f000200543d0814703e20eb404586490c5a1a3434e88f902b6224c28a828903651a7630d811f002e1eec00a87a10c3e25a430e896b0ad6258208fc70d0c36187c4b4861d12d6136416f82d3023e15ac2b488f912b2056c14280bb13350a1627182df05ba1f8c02b411f8e1a186c27182df05ba047c3f187a0843b050c78b411f8e1a013c30d861d12d618844b284d905be0b4c03d811f02b6224c02b8515004a2d141108124823f188430d8965075a07c40a3870d0062054430f89690c3a25ac30884df05be0b6447c8285048a25843dd80e30152087434e869f0c5a18bc32486ab0cbe021c162811f1eaa1fca08fc0590c3e187430d82df023e02dc79e8587107604ac53649618c361c3426c82df05a6258405480af0fe6266e012812492c3187c30d8969086a091430e896b050a051c0a8821d0d3a18b47b5491d89c6))) (q (q (ReplayFast.packedGroup 6 0x38c12282bf0f4e004428442bf8092188430d81ed03d2218478c88a4848b188430d8013002e1e9c0f6886081071aac33486550c3a186c31089910516050c024861f131e184427182df05ba09140d787bd0dde1304213897f0192032c429808d054a0b1409b8059012e1e9c04186210c360afc03f81370192214a041c61b0c42187c4c786ef08622534213897f098219540d787bd048a1aac334861d13220a2c0a180490c2203240658853011a0a94162813703da020c430801713491bbe30d86210c3e263c122861d132215ac38b86110b6118de37886690c3a186c31089910916050c024861f131e184427182df05ba164c04680c710a6129c265813100b2020404b87a6835f09140a18435015e036a024c61d0c3618844c8861f131e00c431b87bd028a10d412581af11fe216426c82df05a6266c30e861b0c42264430f898f035e23fc2b580490096229429b804f043a1bba326c0eb1eb106be310861f035e140a314c1450c5106be30d86211296214c480861f131e18dc3de824b086a051430e89910c220b640d780a90c9a3c4c452828901b6033c32b816b0c5e23a435682a703c20b12326c1af043a159c054861b0c3e18844c786370f7a092c21a81450c3a264406d8655009618b43ff80bf09160a2c1fd864c835f186c310894b0c6e0b64169822302a2056c45281af019d293630f861b1e6126b630f861d07e21a362ae857e835f187430d862113220a244a588531202187c4c786370f7a092c0a280310c220b4c166816b11d20a9c0f082c50d5618b434681af032624fc4cfc02504e1262e38d865692eb088c0d948598ffe122c057839d10b2036a4a7c6ad0589252e16f8f389203188430e861b05be0b741668023004a252c0ec8f3d11d2214c02d87a7008e011402785370d7a2b044808aa49297187430d86211322136426982d3059a008c0128027140e3b4413b8479144624a649f89198b7a261a480c6210c360b741668059039a076447448b9828a037c04586570e36192a3dfc97b017623fa370c459130d18ce31986e08c6f00c4310861b0c3a264430f898f0c22138c26c82df0c6e008c01280270f7e02a479e87ff10a6050c245828b073a197c331862f0c661b7c3998855123224042f7808d043a1444065836912fe0b8c1fd842707ce25ea42ac61d0c3618844c8861f131e15a42b5897b017223fa31bc0310c42186c16f82d3059a008c01280270f7e3cf43ff885310aa246404680cb12fe129c45c86368ccf074c55446378c3a186c31089910516122c0a1861105a60b3408d865b0cc618dc31986670e6604cc2f5829f0b6e09dc49f49198c3a186c31089910516122c0a1861109b2134c15289190236196c33186370c66199c39981330bd6128c2db8479130d246630d862105a60b3445c49018c36188416f8f3d10a60b4c1668a6d117303a4138893e90ab186c310861d1322187c4c782d905a6159c2b5822711fd1efe30e861b0c42264430f898f09b20b7c169802500960124092804f0a6e087445280b70a3225ec2b48b448ddf14645a2468f8c42186c27184d905be0b74169836b067600ac0168337130e025c0938f3d12e61e9c3ff885300ba03ac501464d8c22138c26c865d0e560e742f780310a220dca318c71f09371be432c4483956a2bfc0e78a9a884b08dc2d2439d85160472172c6210c360e941ce897281fb15ac7b740b581fa1f8c05a856907a6187c30e84df09a60b64166870d05ca15fc2ac855d12c90b964948b1c83d7188430f861d0afe13a429840b581fa02d417281eb07a6138c26c836b0753136416f82d30d1e02fa160c6570e361bca0f5c2e500960f4c05f40b5816a187c30d80fd05ca120c05484e309b20b7c1608801051607ac42a80e109363ce41b541eb8c3e186c27184d905be0b741d4800103d60dac0168425066e00ac5018975012e01743d441eb8c36187c310898f00620134023811d114e1ea433081eb075a022c261c6310c990ea630d861f0c42263c30884e309be13642698327129e10ac1d4849b06d600c40118f3f072612a44ba449b8c3e186c26f84e3064e253c0168425149a294418489ac889f18d4375442581ca187c30d82df067600ac4c58f3d01d62152160c4e309b20b7c169804b0d1e0daa05ac61f0c36050c0a288010f7e3c7405a899f0ade240207ec2e507a6187c30d84e305be0b741b382f5058203f40a281470f7e1ea4009809a81fb187c30d82c105ca0d9c07e84c10992109421789810f7e126c072861b0c3e18844c7861109c60b7c16e80e10196032404d808d10aa1ea4152844e8937186c160861f01fa10944c0842f0f7e13242608621131e0b941b3835d0906184427184d909a60b7c16e82d3024e2004145849b08ea11e42db85ed0e5618b43858ef5013624643d4449b8c3e186c4c5861b0c3e18844c7861109c60b7c16e80e10196032404d808d10aa1ea415280eb089f07c42a981330e120f8e39c866681fb187c30d82c10c42263c172835d05c6120c30884e309a6126c07e83e3089e132a1f1c2e505c60d74160849b06ce136416f82d309861bbc09383e28ddf187c30d84e309a61bbc4c5810510aa12a44ba802907251bbe30f861b09c6134c24f84a312ea2154039839287c7120c054861f0c36184426c84d30dde262c23a8479077e16dc1f185ed11721b7a377c3d30152) (ReplayFast.packedGroup 6 0x40c02480bb048a27da05dc0fd0092186c31080110ffe0b4c26c82df0252187430f80bb0b0e0fec34740bb8c36188400887ff05a6012426c82df02523c7407e84e305ba02ec11083a906de06f40f542458c36188427182dd05be012404d87a70206136416980110ffe049c48a89c081fb186c31084e305ba0b7c024809b0f4e040c26c82d300221ffc0938129043a03f2081c2d30092136416f861b0c4200443ff81290c3a264430f898f0ad215ac3df40fd938224544fb40858a6e1af44f9408394aa0d3c4e84071847e0a8c16240118c36188402482dd05a601c400881bd1149004630e861b0c4226442458143002218b432e82d900e2184430f898f0e56040c28880fd11fe0b4c14585ef0ace08a4054839d0106012427182df05ba067401987a7010a025a081c0710092188430d82dd05b20b4c16681c7114a040c12289d3034e276a122c1030c36188402482d305ba01c40e388a5035606b453a41038c36188402482d305ba01c40e38f4d1149020e03880490c42186c16e82d3009e020c0e388a50d7a00e44f9408380e2187431080490f6501c6008862d0e561b4c32e861d0c3618844c8828b0916012430f898f0c22138c26f84d909a60b7c16e80710106091428885ef0bda159c2b485b712f60afc027852f0a1a0f9c20182e3062e0e444b982e506a60d641958035130e1e9c081847887cf16dc30e861b0c422644145848b0286136426982d3059a02a408c827301ca24fc23c8918857f188430d861d1322187c4c7828b002218b4395848b0c22091428885ef0ad225ec041804905de1a3a122c08300e2004431686dd0c3a186c31089910916012430f898f09c6136416e82d3048a0dcc17182ef12f615a421683e701621ef400b81c302b90916310861b0c3a264430f898f05b20b4c12285670ad623fc15f80a9044d0afe30d86210c3a2644008862d009e1974245814300920b74169839d0072070c4524245802218b4027872b0c3a186c31089910516122c024861105ba0b4c2f781c30d7904c628884e309b20b74169802d03860dbc35e804e820700a404b40858c3a186c31089910516122c024861109c6136426982d3059a00a4015836f0a2214c42f6850b08f209dc494408380e2063c4ac4071802218b432e861d0c3618844c8848b0286012430f898f09c60b7c16e809b0f4e040c2b3856b11fe02141ce8033114a056c4ac861b0c420044316808300e225ea042c6210c36020c4bd84e305ba0b7c024809b0f4e1b4c32e861d1322122c26f84d905b202a404280e308061ef417182ef009e00d41d3813106b1040e310861b002218b4041897b0e56197430e89910516122c30885eb0bde14440818071010904c635e89a502b6000c43040858c36188416f82d909be02a407187bd015e23fc27182dd0092026c3d3894d12b202140ad80331149040e2db861b0c42138c16e82df0092026c3d3861d13220a2c245814309b2134c1ce8119006a039434e837305de253408183fb07e611dc59d8457130d040e30d862109c60b7416f804901361e9c26f82d901c626a400287bc8107186c31084e305ba0b7c024809b0f4e1cac36e865d0c3a2644145848b0286187c4c7861109b215a421685ef0a22020c1ce83e7006a0b8c1b9869c8107188430d84df05be0b6405480b10105021630d862109c60b7416f804901361e9c30e89910516122c0a184df05b204744d280a9000a020e07187bc80e3255c30d862109c60b7416f804901361e9c008862d0da6197430e89910516122c0a184d909a601c417182ef009e00d41d3811b13ae0d540728ed1065227ec23c86e080e3255c30d862109c60b7416f804901361e9c008862d0e56197430e89910516122c30f898f0c22137c26c83270a0601c40198035114a1a740ad837311fe144407e40718286137c26c82df05b2047405480e307fe100c20c89df01a5004630e861b0c42264414581430092187c4c7861109c6137c26c82df05ba195438b808311fe00443de84350496037406d8001015202c404d897b0f4e000c0028861129a01c40a8815b114a00cc0428103080502160f482e305de013c1d3869080e3184416c82d310b10046024861b0c3e188427182df05ba01c43d3809b0022004c28440718c36187c310898f048a25fc213808311fe1bc4334861d1322122c0a180490c220afc03882bd049208fc430808d0dde031c0708853094e132c09b808501022692038c7170c36188404188ff0c3e263c122897f084e0afc37886ab0cd218744c8828b0916050c024861105a60b34162807110aa03842d68593011a031c42984a7053e132c49f827101ca18dc0988085134901c635581430c3a186c31089910516184415f82c50de21bbc03848598452040e2b385b080e30b7c16c84df01c601ec00e861b0c3e18844c784270c3a264424581430092184427184d300e2214c25382a7099623a41d383a30d3a25cc3478075066e0c5c1c940718c42186c26982df018e023414d82a3127e23a403881028ddf0b7c16c84df01c6000430d861f0c42263c21386f10c9218744c8848b0286184400b894d0756132c7a08089094e261c02c8853020a3cf2122c61b0c42020c47f87170d5618744c8828b0286187c4c786110192032c429808d047e0a94162824510aa02e47b4897a848b186c310808311fe187c26f82df05b2)) (q (ReplayFast.packedGroup 6 0x2972025c61d0c3618442b382df05b2012426f80e30f82187c4c982a709b20b4c4be82f70162200c0258128873b187c30d85a2867b0d441b9896a857f00cc45442898492092c43180170f8107ae30881658b621c7c37c865901b901260248f0102ca157476e416583d61c34024811d09be134c16c82cd02ca15644b241658c3a186c024821d05120cf401280310152136426989bb004e252c023880308ea215c3d5816513190a260f583fb04fb0c8c17a41eb8092047430d861d1152087430f84df09b2134c3f189ad07f625f40f5857f1e02156c2ac84231306101c13e898d07822a0c0d38abe84fb0cec23940498512087427184d900920fec1b583730a4a187430d82df09b2134c16982cd00560cec0168271027a049c4a285dd04fa200a024c2890c3e187416e82d30092161a144c04d0439059600883ad03e2051c30e861b0c22138c269848101d6045c52a86630cba1be439687130c921544043838100b20e5c4bb411d843a01c40188025004e012c023811d043a188430f861d0c36138c26c82d3059a140418a827106d225141a98165016904762b380110c36184408e87dd0eaa0a2415f411d843a02a42b380110c3e186c30884e309b2050c245828b023a0e7432f85110a2a18bc1b488a70dbe0b8c1fd8f1f11390e76245839d050217ba1f3c41901a10216310861d010a013a1d4c31705e50cf627184d906d60dcc286833c854f0514125843501b618c42d842818e661be4331416d8ab213aa07bc16d0ffa1fac07b87d082db0a0441780eb1275059630e861b0ab6176a05dc55d1d6502d605a80bb04d609b455940bb9596099c57940718ace136416f82dd05a602ec0938165005601c40e1816d05a60b34138802b06a603f402c861d0c3601cc03a82a3054e200c3e887fd0fd616f41acc0f714e503f630e861b01f90d4e30e861b09b2134c23c84750a16158c2ec42a785a60b3413885110c3a186c15380fd04f90a9e0a1861d0c3618444a2893b105e122c14585ef09460a9c0758735026a0b9631a866e84fb186c14080b5948a29cc1348a4880e3059401580b500b2136416982df0176049c2b386210c3e187430d84e309a60b3417284e90afe0d4c28885370a160dac799847904ee26b4180830300da01cc03a82a304fa0d6403889ed13b627444f8819308aa24ea038c61f0c3a186c30884df05be0b6403880e300661ea43d5879b0e8610c44b043598c3a186c4548813114619344414071828600440f3861f0c3a186c30880010036032c0468359075a00cc04488a9114e193c1458a2900e10d6630f861d0c3618443d487ab0f3608fc2188f6686a700ac27184d905be0b741b7804f048a1af404d806d165227cc180834b062e2bea172c02b016a136416982df024e186c271833d06de013c12286bd05ca01b403587e10022186c5a185430fe90cf6310861d0a61059626c82d305be02ec09386210c3a138c16e82cd012e0594017824506760cdc19e81dd06b214c41a9435989b20b4c16f81270022187430d8359100614543ee435985be3cf427182dd012e004430e861b06b214543d588ef12ee00cc02f89ca86b3004430d889b10da204c451854301d629a21a9c2dd059a077427182df012e186c56089f314362d0c0e987830fc200cc43642458c42187402785370d7a0912172ca6113e60434519427d8022187430d861110061d543ee827d057f0eb40f88515057e1cac316870b0aa50afe30e861b1006184426c84d30bde17a423f85b708f21ff2157cf090aa50a0607880e9109d05b6310861f0a060c0418a84e309b20dac10e816d02b606ca0b6c2dd05a6244c0e3416585ba0b4c0de89570176136416982df024e0b3416e8271005e188430e81c30a1a14bc19d861b0bba077415189df011a05b40b28a951552074c503416d85a60b740de80bb059a09c430d81c3005e1434310861d0a5e0cec2ee833703ba136416f812705460d14771819d0c3e05b42c381b302be0f4c05e8301002e035c183828082db138c16e82df012e186c78c816d0ecd0a8e30d82af0fc10a0624182e70d6e1ae431186250d0218e41408efd001e26fa140caaf14822a54136819882db0b7416682d3038602ec017850d0c421874297833703ba186c19d81bd04e217741108f1902da05c44ef416d811a00440f883ad028e136416982df024e0b7416c82cd03ba05b414082a3055e0afc520810d144d0afe30e861b02ca3bf442f886310ba16f45a942af8c3a186c47788e51eb62312151c61b1396275c4ed89fb13a2073413688c48177188430f861d09c6136416f82dd05a604c40168029012e02d409480bb009e091448488250a6d0a06008861f0c3a186c40088030fd61fd43f0823f05020a6c2a18f0a848b186c16e82d313e6070c07fc0ff0eaa00e43bd40ff806a00dc3ee40bb805a138c310861f01763ccc28040bb89b2138c1b5831505e902d630f861d09c6136416e82d3043a0dbc1b583fb0b0e07ac024c22103790046310861b09c6136416f82dd05a6012400887ff0252049c05d80ff1e3a087405a80290d1e025c081c317003502d6169804909b20b7c30d862100221ffc09480ff043a049c30e899109c604c4016868f06de0fec05a897a81ff0b4c02484d905be186c31080110ffe040c093861d132203fc09882af127e2d144c385bd16ae03f628585dc8177) (ReplayFast.packedGroup 6 0x1401a803310c625444b588a91e6a3c64203401380260a9c009861d0c360b7c27182dd00861eac0948098808702cc02889970022184402183c10062144406e81af1ee5031e48582ea8087187430d80b3018e215c4e58043143602cc4e580510c3a186c16f84e309b20b4c0f581271406200c0758035131a25ac19d836a83d7188430e84e309b20b74169802d019306f41b58536818f02cc028861d0c360b7c26982dd05a60b3409e8025139603ec40181bd057d02ce009861d0c36187c16f84e309a60b741668f5f063a02643d580b303d604f406480c7123e16a478b89c500fa00944fc41eb80263d7c18e82df0c36187427182dd01321eac166885700b623bc0ec861d0c36215c7af801309c60b7416f831d01321eac02e897705fa035402d88ef026305ac7a840b380a20b640098f5f062a02cc02482d309b2137c1fe8225026102ce30e861b0c3e264c3e08435049601440098f5f063a0c5405980a909c60b7416f80990f56051c17c84d3059a0efc20c8f4501b6260c0688653027a1ce43728409093a26342368396826301440098f5f063a0c5406180b38092187430d82df09be136416c82d30452038c216840312061f0451b80b312f901467af805101ae092400980490c3a186c30f89930c420c1c4ab83150a0605dc0988a1f141e003c31d86a70d7e0ba417583450ada0f644818a1702b6106414486bd0a6e121a098c6210c3e004c281831512ae0c1c02880d70c3a186c12484e305ba0b7c09880990f560544166807d03d6252c42b81d900b623ba0f5c1770092187430d861f13260b6416689e313ee003c31d86a70d7e0ba417583450ada021478d890280a3187430d824909c60b7416f813101321eac3e0800310c6060c30d861d09c60b7416f813101321eac0a380510152187c4c984350496036c32b871b0c96196437c8713049200144a88011075a07c4009861109a60b3418a85530aa2010c06e81df11de07ac0ea8397004e275a124c1310026255c12482a7862a3d7a124c249083209244d7828909ea2712144c561073909264d980491382187430d84df09b226e41fe83d912f9010e018861d0c36138c26c851100860dcc401803512d504c60098129863a3d7a028c0130c3a186c30f862105be138c16e80510f56026418e850080a3004c028831d00a201ec0c7801c80a3004c024861d0c36187c4c984df09b20b641698129006204c44a88051146e0c54201897d0ada089c48141ef8ac23b1a028c61d0c3600c4098895105be0b6426f80e30f82004c02484d900a2200c058897d062a100a098c61b0c3a0b7c16c84df01c61f04024861f13260044002813113820b0c4d441298c36187416f82d909be038c3e0815100921364169812903de200c05880af12fa240c2018249006622a40ad8f5084930b8c30e861b0c3e264c00882d9059a2694098800312a2218c1778f1b0109004e16e82cd0c36187427182df002602643d584d3073207740f541ef939a26a403e89fe826310d41d681f1028e0014045830f0ca21ad4362405185be136416980a91335010e16f84d905a604c409340138c3a186c30f89931ebe0a247af81ef0646014430d861d00261eac0a3800100861be432780890116092438787110e3a196430f89930c2220ec4318017031e1f0421a80df0b6202a421642498062004430e861b0c22138c26c85510aa60f84288833d15e9010e30d861d00261eac7af81ef0002187c4c9867f054e058c0c58863049205ea009cf5f0646000430e861b0c3e264c16f84e305ba025c00a801310c61f04124804700860d5402288a886ab186c30e896b002218840ce85170a6e23e2021c61b0c3a011c4b5861f132610d4018804909be136420180a90086011440188a909120a1c31440518002012430e861b0c3e264c00882df09c6137c26c82dd0992131c1d683a50f5625ac04b80150026014c028803110c61f04454880304920a1c31480b106a907be008861d0c3607bc0f88863002a1eaa1f0c61d0c36138c2698383073225da161c0490c3a186c26f84d905c60f8416142a789c6134c16e82cd054d10b6024861d0c36187c4c984df09b20b6416982290806101e481856d12f90f06502861d0c361e1c4548a1b034e28221aac0a90587100c4be42a78732077c0f5c61d0c3625dc00888ef0a86187430d897711de017c50e41af8e26059637c864e81bb07c41d680868097051406e40498092159c30e861b0c3e264c30882df09b20b4c0258001035e04a4401814303d61f04125843502c907ae161804a835f012c7af870d0002187430d861f1326004430882dd059a00c40d787c10026005c3d58863028e07c41d682490116193c37c80230cfe1c4c0ec817b0aa23bf447741af8c3a186c30f8993086a092c0258001028a159c0f5404b8092159c30e861b0c3e264c30882df09c6137c16c80e30f823d7c153804b064e01c430d861d0f820b7c26f84d905a600940928803016225f41ff841912960342025c61d0c36187c4c982df05b2012426f80e30f8210d412585670c2216c438f86f90cb2051406e8f5f0e321c6c37987170e5a1b4c27184d905ba0b4c17189ad00960bbc4b583550252026c40187ab035e000c01a890310c63c64042435580220e9430e861b0c220b7c26c84d305a600c40128125100612242658355065211d44c6844d08a2)))) (q (q (ReplayFast.packedGroup 6 0x1c461a7870f80fa00fa381c0a71a991bfe0508c6e8df70ba437cc6bb0d7e3aec353c6790d4d1bd631f86888de705d40b981c902ee1bba378c30706ea0c02377c1970ddb3b9c0aa46e98cee1a2435346e78d6e0cc2372c3490dc33b5c19646df834e0d2436ec6b706591b4e35d86bd0a391ade36386d11dbe1ad631586a782aa199e0cb862782ee07240b84617869e0cb20a2c8f10d6d02260a0808880870514021460386ea189a2d7c5b70ccd092621782488137185404d41438c2e16ba08dc143023504660a18118822f050c08b41478c26180a045c1470115021e0a380868aa718642a940df828a037a06dc14501b517ae30a85ea8bdb18542f6454f8c32153a332c6b50cc919b637c866c8c831a9c320463f8dda18fa349c7110d251b0e38d86c28d431c6c35046cf8e5a1ba2362c7390dcd1af638a86fe8c731c8c31c44cb8df6132a35bc6f509951ace37984ca8d631bc426542c58d620b12357c6af058904ce0a08132826b050409a4137828204da325c50f0c9508a625782288253187409441fd829e07f20d7c14f035d03760a380dc8133120404c46ad8c323dca355c43d1e6907ee12a81fa8d530edc79946a584aa3c4a34ec33d1dfd02560a78094824b052c0924097829e025a093c14b024d155e31085568d23186475440e3829a038a347c55d1db519fe2868ee28bef18742fb460f8c36183a2dac61f0b6904f60a4813c8c1b186c306460b8c36182a304c61b0c11181e30d86068beb18742fa45f38c3a17ca0bdc17b058a1ab433ec71b0cf919c616284cb1e561aca268c0a71a6909be162826f0d4a1aa21cdc2c50d6a1aca0eac1d503a6360a1cac39b09a20e52337c34905d1199e26c84d305a60b3423c827507c1198e1e982ea8cbf1c343f1465d89ee2aa232cc64f1551195e0b585028cab13bc5544653866217162e287270d9d10b606785a101a1014630e861b00a10f861f084310859194600886210c3a1942216c61d0c3610b2328c92d0b7625c2327cae9045a2d42326c07d00cd192e30e861b08e2157c2eb464987b20baa323c6ed0c8d18ee7608ac28c6f15a446e46358c3a186c23585d68c631c0c392462f814e2bba316c0b5098d18a60538a988c4b0b4c1668ed104ed16b62d885ad1635188e310861d11a6145446a45ef8bde07340ea8ac28bdf199c54a45e9834e06622d8c38107062c222d6c37d1655115e22b8f7514b9115e22b845314a9150e2a18a22889f113c218861d011a113c2dd89168b2f188430e8011130a16ec49a45938e4219c40aa458f88b20cc22c3c0a7167115460538ae88a870b3416c8239143a281c5108a0d0bf62332284c13901a9132619e86210c3624b42a08930898f188430f861b1176231446088bf1162163c29f8b50894f2b1c16e82cd05b20b4c549891b1e1d127645f85bb11cd120e30e861b11ae235423fc5bb0b723bc2122c61f0c36091423f858f0b1a22ca23fc61b0c3e0914046859311c11146551822d15bd113e30e808d120a16e448344318b7e16f4009442d87c225bc2dd896c88132d0c1bd8b12880f0d1419743e18c3a186c49589310b7224ba1e0c61d009e249c2dc892286b321a429f886685bf186c44d84e3065213641b78621110e225c433854106e50b0e16e8059059a077419484d909a60b4c13b847905860b7c45d892b03a60cea16fc32909b2134c23c82df00b23cf41c0833b1052018445e42c386521364269847905be016479e861d0c360ccc0e983810586235c46a88d10b760d621cec9f503562d0a1b9c9f5069e2d0a1aacf0303310cf62a4854300210cee534845916a50cce534826d16a50c3e3bf879d00c21d72161c6210c36210c41f854110310b064af895d0a2a222a15fc04f0c4218744a9853f110e14544aa42899292221428a894684b3205c3cb4249828602c412380de83fb07f404b4245916e165c46f4229875e0cca10dc3b7091e139a0f5c6190aa106be1dd8096825315f424b85f28167187412c85790b69026e14585ec8133050c13f80f102310226099845b089e19ba042c21504363252024c55d07ea0f3a021c24b086a132c16080da8027010c011801280871364271804300920dac015801280a3157c2ec40498026187430d82df09b20b74169896b0092070c45480850072200c014812680931874024862105ba0b4c29b81bd031e3d42024c61d0c360b7c27182dd05a6026c3d58049011201440e140898c3618744b588a9006e0212028c61b0c3a01244b584e305ba0b7c04d87ab028e010c00980590022188430882d3059a144429b8f73037a14bc38989570a1a1be40ed864f11de0374241834b15762a7c0e78b2a8093138c021801309b200ac1b540438026016430e861b0022188430f861105be138c26f84d905ba0b6416982a7004600a401581271006050c024809b0f5607c41d680510a223dcc38986f90c9e022406e803512d6026402180e30f82001405889511e6a25f204cc61b0c3a1364009802905a60b7c01181271006138c16e861f0c4200ac024809b0f5600440a180590c2201442888f730e261be432780dd006622a401a896b054e137c7af85031e6a3c64062405189c6136416e82d303860dbc122404986461402021c013004627340248a370c3a186c26c802905a60b7c0938803054e187c4c984e309be0b7416c809b01c626a43d587c10006) (q (ReplayFast.packedGroup 6 0x255c0de835909de2ae453f81a513d522c627784f1153921b61c0837b142516c60e981cf140d120e278848309de2a72241c86d0c42138c269867f0722187432f83670a5e0bdc285802311622ae45098b230b62074c24148b189c6134c1c8837b1153009426982d3059a206413b83e115960b0c511486d8cfe13bc58443598c42186c1ac40c98c42187427184d905ba0b4c064435991360d64436489b867a188430d88970a82226a33fc67f0a1a188430f861d09c6137c16e82d30a0214c42978503064e0d7c0c781bc90cf013c2dc832e9033123423c47f180ee1d523d4c83901d21fc23aac2b90279096e00b825b01c518ce2b186328e2f1b2c19646418c821b42381c4ed08cf22a43d480990e0613d443387170eaa119c0d58767032e072437c881888cf158c275832908ce008c5f144679e8a3ad420c846706060c641cb47a981321c0c28883290f52219e27984f510cd22a604c8703116e144419484f309ea219c3aa87a90e2e22c445486f891631d5419485110f521c5c46880a3116123460d588c18ece066245bc26701321c0c27984f510ce22dc40c818312ae1be40ae817305660a4c0f9824d03ba0b840148a64916f057c0c18819954e2aa4362471795fe368c0c1815d0e2e057a3d4c5dd0e720c5425a82f505e60fac40c4755868a0d243aa818312ae05740af87a90e2d1d561a48da3062a1d52459c0a31a0922c64428cde915307243b3819a908711bc75a482588de0f5a3dec3490f79200623786908e070264400882510861c0a451c29303e60b82421c18311522ce459b84f31ce6210c4518e52915306740ae48438df2060c0b982b3108605740f981dc914f32a404f8e14914b06ac0cb48a386921d9c0cb489d93e227bc170486994ba296417046d78dae07aa412c80109ea13cc04c882510ce21a40c18da306921d9c052819719be06ac442c025179121a64128f5102ba057c0ce81970e2e0d243b3471785262bf46d186f902e607cc38b48258a2220942798867962e2c6c6d781830df205740af817303e60a4c38bc24d0e2d218e2ad857d0bbd108e21180d090c3029c0508c9490bf027c651445b9e0a116a42cc0a317bd21561be832c9087177439c831507120e3c396483b8146340a1d9c3b30601209619485dd0e720c5425a82f505e6125440cc3af1eaa0dba401c6c71d923afa400c1c901321be427a875d8eba36fa3ffc0a70fbb028463d47c1835600fa3c3c18f063a141237cc18302e102b63c386d0813313b4056809909e635845438a890d8b10647a2830307621b12185c30b198d1b1618183d706361182353c563079e0f342058460815b026405684f3034e158c35386c51c860d2435b832f088e0f3c1e986f905d91b1627986c507e632b404f8e188d8b2c6c58b86b70ac61f743e046a78ffa1ffc1e986a7089a2bfc57e831906361b12353c1a706920bb43b386a70d7d1ffe0d386b70ac60f341e7840b088e0cbc198834906ea2bf457f8301063211823fec4190e711fd62b184ea8fd717842eb82910bed1b760b586f284a7094c2da4099815a02646b881a70dba394c1a484f31ce61d9c36f819706ea072418081710fc70c1c0bb890e8dbb13cc73981a7062a0c041ba87550db91f8675e86748fbb0f3c1e68439063e11823e0c3cf05e2111c20347bf9a8a027c63847bd865e1c6e223871a815b13d4056471b879e0f4c176408989460222362c4610d2310641eb40ad815a34ea319c46f079d146e1a4851b065a0dd47a2451b8d8e3b2438d844d88320c0a0f3c3ef079d02b604c844d09ea16dc0d38349015a19dc33a8f431da63aec35e82e905da0cb41978199032e146c1cf849f08f6079c0f587090d8a03e422d40ad834e0d240ac81550f7a1a243408f431da61bf417482ed065e147428d842b015a11ec2b7869107ca18cc38947bd834e06640ac82071b291d9e34486f19e863b4c17486f106591d0e27a8742889b13d422647218ac60f3a226c44d0e851186230846709cd1136226809908321c0e27a8dbe8df7177c2fb82c70c1d113639c84f51b4511266cf81cd18950f5e2b183d087ab029c662400b8c72002a1d1c189046205ca185c0a31a8905161d98556813313b438184ed0ece069c1eb84f30df61adc0528e4316322c54687834901421b7c1ea8145065e065c2268449004a07245fb817102ee062c0aa8b8d0cee18fc7a18041007e0ba404c83a306163c9a37dc76707ae069c3de86b7065a0dd418083070df61c823dec349069e0f5c05280a717b2009467747b38c8e1a221ebc76707ae069c27987b3014e38623d9c31506020dd436e43d7868a0d3c27983d70f530c5417943d787ae00943d3c0a50f3b029c67843d7814e2f6a0a2c3490d121a047a18ed31dbe1bf417682e9028a0cb21eac349034e066476a86890d023d0c7698edf0dfa0bb41748145865e055428d83d507ae0e7c348844d02891e6e32086be8f2f0c141818375060e1b823b3c4f50ecd1e1e31581968f070c4418045dd862a0c022edc5dd09d2176a3bfc17902a91dee0e981968e8713cc3a1476789da1d760538d948eab0d14179474389da36ba39cc31506051cb617a82f3086e1254273472b887616d2393c21502b11c96070801e8e4707340cb4721814e383238fc0a119351c6e183866e8e3305340a480d08e2f0acc17047158b8e13aa1b2c36505ed) (ReplayFast.packedGroup 6 0x187430d85370a5e067427485a500e2168656384ed158501c600a81c9032e1a0476f815500e10cce1998b028adf136426983c508e5159655f80a7156502b6056832c8a873be400a453d8e122b0a203c0150392188430e81970336067421884070a6d149623f8ee1165d014616982cd00a2192c13844c78ac618d2038c071151111fe28686210c3a14c400a82dd059a076c286861d0c4214bc1af82dd05a622d2199c4ed15fd01c62768a8c802b01c42868014858714e4469407180e2142c00ac01509d501c61618071002a0ccc276896916b50cee2788957155d0b0e03880151e222d4a064c6ed033101c627184d301920e5c01184e301920dd42b2807115fe2b0c59586210c3a13644fa836b069614dc0ce84c71da903262b2833b0586255c06442c38b6e01c45618b2b08fe287401282c288ff0ccc19d8305060205c40ba85930046247219dc071067617bc50e85b709b2134c23f802908f111fe03885b706660b6416982cd04e6193c29e8239089d0cee0388b2b06660cec1ba847f08a63d1459c447f86660cec23f83750c3616dc26c84d311ca3d14239433b80e22cac561833b06621b44315819b098f09a4574433b89c6134c30d847f11ae0e5c0388b2b0b6e00a419d447f80e22cac56183330c3e1874263847f11d614942298b3903de162c5a845258c3a01c45958ac3098e11fc19984d30b6e1364471847303de1492263cb2b002a0ccc28889690a86131c292cb510c3e1874292454396a2187c30e85b90a4b162c47544c78b76180c0cd83451e051276769832e88af188430e849c87ff18742cb854107fe22f219ec4e305ba009404b408d9eca1ac2038c5b70aca0ccc16c82d3059a09cc19e84570e12129c0388ac512ae0324112808c88af0b3416982d905ba0cf4787833303de029c55f43ff8a82168219ec5b705a60b3413984ed0a7a0cf457782690546188429c88be86a73b14344433d8c3614f457782690546231210ec225042a23da046c4e309a602347aa8f44811b004c2db82d3059a09cc30f861b09c6137c26c84d307fa11cc046833d07c20e5c01480b508ae24ea038c61f002a18742bf833309d601c41a984c7043a149408e435389be13640128f5d06a602ec1ff453d802a25a41994055842a082200ac01500aa0a8e2a3853d002103f60538aea80ab0ccc1538054811b023445588da811b15a42a140558666023400a8055054603f458145438ade22b2151c1ef10e903f62fd8b050ac621d202ac33301fa05c404686210c3a13a4298852f0c3e186c26c84d305a60b3400988ed0a862c042ad855d00e20d7c02a802504e611cc15145438ace15ac35288ae81fb0234199861f0c36137c26c80fd002623b42a181ef0ab218dc2b2c2a70665150e04683330a8603f40468333054e159231bcb0107fa18da2b2ca9b05b20b3411c88cd159d03f607e855f0aca0052317c4ed16a9159627884ed155909162788aac81fb023400a833305b20b3407e89df0aca08e40f78305048a18bc43ac875159d18be30e862109d214bc27184d909a60b4c166835d072e11cc014827508ae22f42d0c5bb11c509162788aae81fb023419982450842106407e82a716090916199808d0c3e186c12285a90a870a9c58140fd802a22c42fd862e811b188430e84e90a5e150c19b85a10ac622a42a1808d002a0b4c16680fd0c5b00b413840fd89b20b8c26f83fd116e03f4238862d0cff19fc45d462d8c5a0f6455f8adf04ce297245bc6210c36237446c853f119d18b65628aeb04ce29b22d0c5a11152187431084e90a5e150c19988b70c59237e21083048cff188430d867f118918b64ab82cd05b208e419b82d3059a09cc016862c91a3108418148b788420cdc18245a185a6187431084e90a5e150c1af853105ba06f22b2c5a108321592454c5430c3a1884274852f06be00ac29882dd05a622a445ac957037922a64548014915715ac45548b1967e17ec5a048a985ba0b6416982cd1dfa16c45494709959617ec563454385c6188430e84e90a6214bc27184d90a8519fe29f88be811b0b8c310861d09d214c429784e309b202342a1c04d06d5023630e862109d214bc1af853105ba0b4c04681bc898f0b641698974811b187431084e90a5e15642ad80150666131c4ab862113be02342a185391169150e04686210bde24441c68542898f0b4c1668273045600b419b80b50992131a32ecac70bf6255c25340158666187431084e90a5e00545958ae9014e2ce419b8f448c9f2aa4115861f0c36193c21085a88b0f1c2439b8604802b138c19484d3002a0e5c1998ae91e8a161a00ac329002a197401183330652188430e84e90a5e138c26c873906d5197619986210c3e120e17e8500802b0ccc310861d09d214c42978301060a120c0ba81710b2600547b14593819a01e2241c3330602188430e84e90a6214bc27184d905ba0b647a882a7063a0dac0dd81908667120c58d865d0cfe120c5958ac30c42134c30e84d905ba0b4c16689571512164c2d68a1d115227d40de81a50a6200a4285833b066611e413b887c9153120c33f85930b5a008c50e45938906255c544865f0cfe2cac30f86210a0605dc27184d30722187416e82d30b2606f41b3852f05ee008c28588a88b272b0c310861d0a6e0d141b3832d13ea1b1c0d28592890719fc27184d307220b7416984831162))) (q (q (ReplayFast.packedGroup 6 0x7820a1c1d7054e13d454d400d845a255c0d984e309b200540eb82a706d2188430f8501063a140c2db81250c3a137c269800d16062c040f785e508e60ff457c845312be26144c489790a2e15b445081fb11f9003609281d7054e188430f85010a0605dc18384e309b200541b481b3045a0d2400684e309b200540eb82a706d2188430f8501063a16dc092861d09a627144e081ef0bca11cc4dc800f88a6257a006c3490cde1ae435d86390d96003c00688670c42187c30e896312ce092c21a83ad03e2050c0f588f10e3908b60d981d712ae277c310861f0a020c7416c85b70c3a137c116855d0d1e15fc07180bb0ade034a116c1d712ae277c52684e309b2005415383690b6e049430e84d308e608b42298359167e013c22885b9121908b60eb895713be293427184d9002a0a9c1b4812506f20f0422783491e922a6c1168ace86f316dc46641b3802a3b6400a81d7054e2bec310861f0a020c1c28181770c3a07bc5a384f5154a255c54281b30416055c33b8f4305d60f4c34682d905a608920d9c2d305ba00540eb81ef168e13d45528957037e049415386210c3e2bec27184d906d2140c0bb81b3168a16840eb82a703660b4c16e801503de2d1c27a8aa512ae06fc30f861b08120de4439858b10dd06ce34781b286f300540928ac10b6e13642698409004a0d1c1bc84790c9611644794409802a2d14542821515c50de600a88ba86b3005459a834915f10d1e16982cd050b009413b41e18b16259a0ebc1e1050a075c09284d909a600a43128479068e072427b80150c3a2c4c55c8b2314a209b422c89390336165c344851309390d1e14284d303c200a40eb862509c60d1c1c880b509910d1e75b81d6850b07840eb80291da107860eb812509c6134c1c981e10c6a058c16e82cd03b20054310861d050a13dc46988d5162614542d841e1824a21b42d68a1c83af138c269839103ae195454e41d785a60b7400a8957037e188430f8503024a22a40f0840903ae22ac0d386dd06b1075e0f085ad002a049420486210c3e1404183870d12ae22a416982dd037e140c0bb84e309b22c6c4df8a89143a0de40d381550de619cc33a816b0c723aec0068197033201ec01181e5053a075c2c9836f06e61a4c444804f111e1cec2c6860483c3188430f89571152049416982dd002a06fc28181770c3a07845a18a89034e225c44c81550a2622b20f0c12511520054311865f05c6255c30f86210a0605dc0f0867509de29fc0d3815483c30b4c16e8015037e187430d8ebb0d960cb4198834f068e111c0f082610862176c2d7889b032d07860cd819903c21a740d38f2091532ae42778ac28c6b13dc55c45b1815a144c46942c3802a22a2142c5b10c69049616188d70e1a26dc4ab8a810c42187c28083070a0605dc00a8b291576069c0aa86730c72003432f88db05ee04944f6807d142a00a452a80a5013a2c9c1f98a2e824b0b0c46b865f05ee1c344ab801505a60b740df84d9004a0a1452a812507e6029459348db91ae005427184d906de255c5408b291576069c16982dd037e2cac01188ae85872cac46b80151652187426f84d905b20b4c4ab82a715022bdc16184ed165e07bc2af8559164e0ff456d8b31165a08942f2821507b223ea161c4e309b2005415383690c42187c28085031656235c594861b09da0a8c59785a50b4605ac17e8efb0a8a0b0a46cc1a70de5235e54f84f11655233e21082388ff724e407487fa919b0b4c1668272917f11641368ef0917700945304543802a150c5a443c18c3a013c4af85bb07810b06310861d058122de0d580ac916b0b7416c82d3059a22d41a789e1069222d600a8afb069627ca457c4e309a60b74166839703ba0d62456c32d1da619da2d0c015150a187c30e85a113e605541a586771122223c7a1856905d921d600a8875168922ae540837b14fd109630f861b084922a65a381a71519161e2c381ea90eb069c56248658022144c009470989da2cfa376c4ed168d1a96323867680d3066c3d980688cff069c487464f8b7220ba325c0150b5e09b453081a714791326264867e8c4713bc58942df8a2e145449342bf802a138c26c82dd05a6070c1b782df0c460afc4fa81d313b50afe1a781ab057e2b0a1cec2dd05a600540e1838115860e743b8805f10c918de28c81968c6b17bc50e45af802a0b7416c82d3059a2d2454781a7159516867a685a114ea06ac4ea45a1834e06b44ed412789b20b4c0118029024d150e5988349160914de08d85258266196a1f1c5fb169504ce1f1813285cb0b94265447f84d2066a199ceef0659005600a8071860e3d7a00ac0150c42187416e82d3059a01c419985310a5e0d9c0de895703b50cce30f861b09d218840388503002a0b7415382cd03b605ac2d283330a4a101e27984ed16350cce038801505ba0a9c166833308fe138c269839103ba00a42d743338c3e186c274862100e2140c00a82dd054e0b340ed816b0b4a142c59184f316b501c603883450c3e188428180150a8605ac4ab861d0c36101c55a8a7b0de6067429884e90b4a0cca203c61f0c42140c00a854302d6255c0bb847f0c3a186c29b819d0a6213a428585a505d21aec75d86cb0c6a3ab420385a08c6b2d6c2768b528a6f00540e485371de6065a301cec90d0114de4878a7480e3187c3108503002a150c0b5895702ee) (ReplayFast.packedGroup 6 0x1bb2041c00d068613aa029c8c3118a16e445e404f89d6003c02782d3059a09cc04180150c420b745748ac304d2014c2f28b4b0286049c43f4143809e003400780530bca2d2c5618ae904d20b4c16682730106186c2898143110621e42dc833910f9050e027801505ba0b4c093c1bf1eae027c51a4053809e0034561800f15d209a416982cd04e6020c00a86210c3a0b7449e8881037e070c0298939067e24bc1d0812680a7187400782691102188449e8053124e0e94093c61d0c4224f4009899d0c3e140c4ab815b1df22aa42c088f51186072c5a5820d04220aa4785405380261284223861d1102187c4a08621127a00340078345066a014c1f08793074207c428e87010c5606542c582a90b0d020e00686210c3a13ac31d8ae9158609a40d08083127a0b7c19a833907c224e424f89570c3a188449e83a1001a0ca477c88c30bde1b5c1c34083801a188428a8519002224942dc83390b2d013e275800f0106111c00682d3059a049c2dc8011009e0cd4139853b07c1049e00780830862049c310861d05a60b34139893c824f14e40094083801e188430f861b05ba0b6416982cd04e6020c2f28013024e14f42d284f1054614e4549865708ad049e00780830bca004c2fd82d3059a09cc30f861b023a09a457785a30c42187c27785390a8a2b5c2418650823b179400986210c3a14e449e408385a6003c00a86210c3e187416e82d9010618bc2bf858107a6082c092853d009e129c32e85010e1a06fc111811d0d550496310861f09de13c42768b1f155a140c28082a712ae05dc1838b03151a0b0c0a9408385a60b3413984d909a60b7421281db1d861594041812508ee02d445e4125805a0032041cec3039e18a475540718f760baa007c6210c3e140c310861f001e2c8c280831d16a60cec16e82d902ee06440078b23002a2d2400686210c3e14041538957060e2c1454885af121e0d4401389fa801f13bc5a9400d83ae003c0068071054e150a038c071001a003c0eb86210c3e0b7416c85030a020c740c8833b16a501c6038800f001a020c58289570b5e003c00686210c3e140c4ab8177121e2a42041c2a703ad003e172814303ae049400a84d909a60b7416c82d3059a078401180290386049c1a78083116a0ea417b81ef08ea227422a800e83df075c26f82d908323d141f9807301c60342093c1d703c200a40f784eb05ba0b4c00a80230386049c0a182e5009e0494310822d1e8a3ad403985d503f627445348a4503560cf2116c1d703c200a40f7896905ba0b4c00a80230386050c172804f024a188426c84d308ea003c75c82e7067a06ac116433d857e2232173cabf08aa29120f7c61d0c36136426982d3059a07ba116c1250286276c38189f883c3078416e82cd03ba050c092801505a6009419e81c3045a0d3c435837313b6074c4e541e183ae138c26983971e8a0b3430e861b09b20b4c0f042e583ae138c26c8015054e0da2160c4ab05563cea15fc53f0a8202b2122c7ed106a03a4491422d85ba0b4c00a81c30286138c26982cd072e077411689cb143a22bc0d58a08845b005427184d906de050c092839d057d07ee310861d03f608b416f8924845b188430e87a90a2a20dc07487ee83f721e43ec80e9101103c63e1880d01e2201a0f7c56303c309c423a85da83bf017402d80ac8367046c06e84c30cc1050e00680151692050c59a856303ae13ac57180a3108629820a1c0150fb5003600a81d7028600342768b4703de3b620a1c00d09c6136400a81d7054e0da416e85b7024a134c166804f0bf6050c0d98f49116a07bc239835908a6076c1a383fe8367050c00684e309b200540eb82a706d2013c2fd85b709a6077c0d9847303de09120efc143001a138c26c801503ae0a9c1b4804f0bfe17f4310861f0a02049430e861105ba0b3422584590b72258c4b385410a9a14fc465895503be01dc17e80591072256c0a08135084e0b920d9c04f0c420b74166895d0a82076c4644143801a138c26c801503ae0a9c1b4804f0bf618842db812509a6255c0a18a8d14f607bc1a484731506114c29c895c809f2194027414392ae138c26c801503ae0a9c1b486210c3e1404183850302ee16dc26982dd05a6050c0df800f08e607bc7a48b030cfe2b1a007c6210c3a003c44588a10a26227a0a1c00d09c6136400a81d7054e0da431081250c3a114c0d981ef06b2050a0d9c00d09c6136400a81d7054e0da4310861d1e92050e02785b90a72258a007c19d0c42187475782c0801b04940d981fb0692078400684e309b200540eb82a706d216dc30e84d305ba0b4c0df8143112208b40d382c303de11cc0078a82845b07ec0a1812503660d240f084e309b200540eb82a706d216dc30e84d3158e07bc239800f157d07ee0f082dd03ae00340d982a70b6e049400a84d909a60b4c1668b0314f607bc2398af9159e09cc0df8ab508a609a40d3887c83c3075c1538aff0c3e075c0d984e309b200541538369024a18741a4804f03c2050e006861f0c420b7428081d7024a06cc1a485e50286138c26c8015054e0da402785b9060e16dc30e84d305a606fc16084730aba15fc1e9856f05ce0c1435d83750e2d050e310861f0a020c1c2818177151621d4487400d8366255c116800d028607ec2f284f5155507ee27184d9002a075c1538369024a0d24027861f0c3a)) (q (ReplayFast.packedGroup 6 0x1f9c0a7878f029220a404184e105ae04fc16884db04a6022c123823d0486216c48288f309f6109c49a80f7075a12ac04685f70b6a13fc3fd85891242122c21982c0811b05343da814b0fce0524414813f0ace15ec2bc89330ff61214217808c82fb03b40a488290106052c16884db0c2618544d080f70ff61724098408b81da10f412981ed029a1ed40a587e7029e1e3c0a48829010604fc16884db05b60b14797894f02ca126c0028f650cfa248421c885b0006092449984310bee1fec27c848b013605f449a8151075a1454045887d0062071a21cc0ed087a094c0f68438887b0524414814b05560a9407b84271209094e0a580ed0fce052441482d109b60a0c14588f304a61fea21cc14d0f6a052c3f3814f0f1e04fc162800509fe2482002c49b02ca10cc00244318ace15dc3fd848b0bd507b60a7878f03da07c442d84fb126910260a4824709fe201206fc4e105ae052439e8735028e16242da85670aee037a150c4d50596166c307429b8292052c14d82a11046109c07b42e7848e07b400182c505ce059420442538af217da0f5c149029603a421380f7029e1d841d6827f09c204fc059825307c621342ed856716b217ac398873311e21bdc30081ea884f1354165859d0c1d0eae27282db0aad037e2f5884c800b00141d580df0813043404540ed81da1022173c00303da0b9c06f442589aa0b2c2e4816d0c1d10260a4814b01e703cc3e5440789aa0b2c30643ff81ba043406d40838b6e1354165860d01050f9e3fc80e910950f8e074848b10990f860a4814b029a1ebc07487ac810705240a580f709b60b442db85f50782020c0a488290296039c3f343c18292052c2df85bb024d020e0a4814b0b72020c41643a194a6273c1a78a5e873b09ac22c858f0bf617121c3c2d90025095e0d281548173095c05c843f01c50de618183b106090dce14c81f303790dc62af850b0bc10db6247836e86d306ac1a7835486b30fcc17b40c587a603121a3c3e905e90d0e18a8504867f0b5c0a482cb029a033c46780d0867b05240a68237019d0cee0a4814d07cd0ce62d98580866b149408c42e79316253a172c28b0bd50b7e16f816885c3106c11c42df8456033a153c3b5054d0b760dd816083fb0c7418041c58032007c1dd81fc8383070416781c483d707c41d681ea85b310f421b830285a7104418241b9899a135c1cb41b5836a06e400842cd846605d2006c1730566093400642c385860e041c18e12858738941be8e18854f07dc037809685470aec106427b8bb617842ad85f6809f12b4027427986960ba2046c08d0bd5097e0c18172847f0dc426b836c845b12e4306421b86120ba2106c4b90c1d07ee23583d683df062c0b8404f8872013a0f0c3810661033625d8395072e0ec406683028303053c0a681810031075e24c85f283970d2419641a18b3e094a0cac41b0ac20f320a9c48b1eca3c3479285ed023609b40d84143888a097c0714137826e00d401c876e826f1f5c01b874c82633cdc2fb4123824602f2092c1ab0f821bd40cb411d88d61c82006c00d114503f600686c4816b00343964077801a1a9a028c00d08c1013e006821a802b00344634013801a139a008c00d05c1003e13c82c704f5003600a800d09da013c5a1400d801a003c28780511d6200442ad8013002a187c30e82dd05b20b4c5a88b5515de2ab44ab81bf044a0b0c5468215024a21bc2b48870809f188430f800d001e143c0288501060e140c0bb8eb100ee00442ad801309da101c5748b4b15520a9c4ab8aff15120f640d3804e80ef0034007850f098e01440eb404f842a054a009c00d001e143c263856480230034007850f0c3a186c16982cd0bae17642388270801f04742a882d3059a013c05a82730ab201dc0098011001e005430d82dd09e213b45638b4715de2ab428a826912ae06fc44140b585a60b34139800f00ee004c07e80b51ea6003c03b801301fa02d400a85e5158209a457140fd802a06845a140b580ee004c00880150c360b7416982cd016a2d145628515110606fc4ab81db1556073c46240b580ee004c08e800f002a17943ed4077802a01dc0a18ae280ef047402781310ab2003c03b85e501f901de0068077005a02d203bc00f032a17fc2fe82d3059a04c413986210c3a0b7449e85410a7e230c49781db03ba058c02c8077105a08dc30e861f12821624483823f045e04dc33686a2832b2ba40a1c0a7023904c608e8195001d0476027800f002a072c08e855d0ac2050c0988b430bf62d1a0a1c3e316a904c60e5804f023a158429e800f028609a42f281308287050c574413185a60b34027811d04e615840e586210c3a0b7416c893d0262255c0ed82391186241c2a0865882630b4c166804f023a09cc0e585610a7a003c00a861d05ba06fc44081a7058617ec544411d8396003c00a804f05a60b3455f8b35167204c42ac8b3b04e62b7c134811c8397013c00780150026072c2ac85611676179459a41cb8396075e3848b388397004c027800f002a187c30d82d905a60b342ae827303962b045718b45090e09a44ab8943044a15ac47b41cb809e1574009800f0bca3d3a0d0c5e5169506560538551028717ec577413191622ce2093c7fb1099020e07587e8809f020c00a804f16862b0400782dd05a60b34571827304d213240ed8015009e187c30d81310b4a) (ReplayFast.packedGroup 6 0x19a041c14902960424021808b004628040138a5307022992026c08b006201fc0418149029604240218a5f029e01340138a53069a04c43a9878f04fe0a7c0ad811b0f46196c25481328263010c0a4814b0212022c026802714a60cac52f834d006201fc041814f02b61d44098878a82b7022c013802309aa13941cb4131853e128c098404d80fe052c0a7804d0f121e7c0ad874e838f071c2de85b90f29071e3c985bf0f5506ce0a7878f02fb09a4523404d82fa0134045415b81060a7c251808b0062010c0ad417d811600c403f80430296020c0a7876d0eee1d1c14f84a302b71204098c27f0a6d022e03f80430292052c0848a4314be053c16884e509b60b6c4e781c30356022c1b783a10ee1022e0a4814b0212010c03f82db05a2070c52f8a43139e06ac0a7876d0eee022c2db874704fe120404184a3029a1cfc16b83290a1e11743758665023202a405780b10ed61dd443182268117053c16884db0bea29c42de877880ff010c0a4814b0212020c52f807f068a022c52980270262273c4d583510fe6292a098c0270056273c03e8a0081170d1452f8a43029e052c19483490742292c02b819d00460bcc500805b032e1a0c3608023140201741838315149e0bec20287188103108438c407f8292052c084804314be290c041807f033a069c0d58a3b139e008c0138a0114a6016c02e815d065a1b2433d818302ee05240a682df147d01fe021814902960424521808309ca136c03f808114a60dbc0ef808a810301fc16882db010201340e1410f831e0062040c07f0292052c08480430106043c040802b1402017419b887a821f00ac500805d066e2252040c14902960424021808100562802040c0430292052c0848a430106297c02d81970d021bf428e85bd0102143c53840d9831e0572040c1490296042453882d705a20b6c16585e3021e177a03fc0430292052c0848a430106266409f82d105b6053409889cf03861f643d8888b10f21204251829f04fe056c529817d0b6e00ac22e8a010dd61b3c03f80810cca0e6c35880d9023105f616884db0bea29c42de889082b7077c09a86691e1a02ac08c41319486008c0138a0103be294a096c5b30a0104ae2d98502821f158c087410d8aba043a06dc0a710d102362768a6e8107020c08680db0b92136c16881308117008c50040838106022c13f810d01b602340a4814b0212010c52f84d505962994307855f0bbe143c5298a43025604b4289812f1402008c0a482d109ca136c16d836f03862022097c38103a602b2096c4d5029e052416884e505b621343b188110902070c01881b300b20e041cb8840825709fc0a7814905b60b2c28a8193035621343b1881d090206cc02c81dc8227092c21a8f288223158c16582d105ae0b6c087c869014e291a045c083029220a4240814f0eb2043406d808d029604240218a5f09aa139426d82cb14ca183c045850f0b92294c521882d0516144c28a88271daa0dbc1c080310365022e2af82d109b6022a086c0db011a020c02181490296042416884db04f62994287810d105e15040878814821b05240a581090086023453282d10106053c16d82cb04fe043424081110eca044c0ee8059036600c401981c31025044e521814905a20b6c40f81cf032628fc40986f9037d044629c8a64821f299429f8a4314a6053c0a482db05960774088875f0046273c1d0810e82230b6c165807503b9043e01982be821b29940a48539109d036e02181490296042426a82cb14e2036c076c60d01bb03742de85bb109d0376327882881b705240a58109008629c426d82d10bea1354165884d105a16fc3068856811b010c0a4814b02120b4427284db05b602342fa8a710aae20ac42485bd10a102360a4814b0212010c52f82cb011a03b42fc80db03920eac41f820d14ca03742af85e30a96177c38287070a1e3b4c3158a53148618dc19640db8292036c1d5881a81b703b404680430292052c08484d505a2139416d82cb0aae183c415883f0abe03742f185df0a1e0e5c06d8a4281db023402181490296042426a82d109ca136c16d827b0aae143c415883f14860e5c03a881b01b7064c01181c3101d023602181490296042416884e509b60b6c16580db01ba09ec2ab8a650a1e2124429854914a6206c19581dd011a20da06ec4e505b6155c0a482d109b6214421285f681b7010c0a4814b0212135427284db05b60b2c2f185db0aae299430788490abe177c2878a5306560e0441b8a01011b008c1b740838292052c27282db0106155c3e640838292052c3e587c50212010c52f84d509ca136c16580830f9e16f4289851514e21f1c3e185db0c1e157c2ef850f009a0dba041c149029604240218a6505a2136c2fa85f7084a14e43e84043810603e4021408b82da17dc2ef4083808605240a5808301de1f12041c0f5008703b427282db0086155c49a4043829a03b43da8083126e10d4125817d02961f9c0a7878f029220a409f82d109b60b6c0f883ad00861fec2fa85f7011a022c1418287021e044c479887d1172000c42d815b037d02360a4882902960aac21280f68117022c1d681f10ce20b14088849b01b5022e0f8808a808707c421a824b0516010c045c12f025a0b140b2849b07fd010e145848b075a07c421a824b0ce2132c095869f01ba0434021408382fa03b40a687b50296))))) (q (q (q (ReplayFast.packedGroup 6 0x26c399800510661cc44788003100a13f435680ae8067013407383e101d201e405980090536023421a81490296098c0a7876104fe010c28884d5027e139402b80af075a00cc078852d106a00d424480db0e26059436a86f7010e0d5c1bf805906520e5c41e40db829e05243b083ad0aa500ce1d6803303623c94385855280af05240a787610296149c294883500ae00d44ec40b3829e052402680e701d21d84021814b0c321854057884d0a4e14a441a8057006a265203cc14f0292013407380e90ec2010c26a814b059607a40f880f1015e148429480790c1a183c2af85de80f3053c0a4804d01ce03a43b081f1015e010c0a581e901e214a405585db01ba2b241338af08013052402680e701d209fc1f0813f02960b4426d800909821314214842f086a10cc4238845011a20cc150840901ee0e6c06f85b7078215dc2f940098292013407380e907c2010c288814b00f208f4125824310460234410842701ee02cc05583e30bb60f0404d87330e521cdc06d84a5108e167c00481eb015d036e0a78149009a039c0748761027e1bdc1d68147015e162400440b38086138416884db016615e41b885f280f3053c0a4804d01ce03a43b0827f07c2010c288813f02961abc79782c511e2001408882e701da01e433883e30912091429380db015d01e602680e701d2052440288330086144403c854f09fa02ba03cc0590292013407380e9008613540a584e505960e1441e83970732143417e8847094a03dc306860f0abe01e42ef40ed827e039c13f8f2f02220e6c39a86af0986053c0a4804d01d21d84021851109aa052c165810d010e12fc019803501e2091429680ab0bda16dc0764111829e052402680e701d21d8413f80430a22052c1d383ad048a02bc293852b015603c40198152821b1abc33884c3022a021a073c04d0292039c41440db83e20eb415740af8292052c3fb80e9109100260a4814b009a1354165860b01ee0f840a7814d09f613e401080db015e000c004879881b705240a587d301d22012057c9c7138617ec4de408d809a023449b40ab809a05240a58126811b05240a583e68117157c788404d8292052c0848043009a044478840798a161c52026c149029604240268a4280a7158420d83d0809b02ac0a4814b021229c426a82d109b60b2c306804d011617cc04680af00f2014c2df80da80f3299426a82d7029e052416884e505b60b2c0e98a0100f200ac529839108a621a407fc561082e0f42057c149029604245328a6f0bf602bc06dc0530b7a23ba057c1490296042453284d505ae053c16884e505b60b2c0e98a0100f200ac529839108a60cec434408d8292052c0848a65011a05240a5810914d629944cc813f029a1624523826900a61ed449c893b055207942a081cf0bce24d451f8171022613ec49b40ab85a2136c203808b0be605240a5810914e202ac0a4814b0212291c1348a6b0392138416b8a6f0b6a02bc4a28943033615ac34386990b220822057c1490296042453785fb14c902ae0a4814b021229c45238269080e022c53582d109b617cc02681c905b60b2c0a6858914ca07740ed805902c602bc06d84a10b7217fc3f487b7105a04d4240819b0cd219ac3438f0d0d421a6407f82090156084408c40ff847a08ba06dc14d0f72036c0c089ab0006060c42e40db948e29ac16b82d1043a28ea057c407127605240a5810914e20b4426d85f9011617cc0be81490296042453582d705a2053441487e70f6a24e415584ab0916179c09a86691e1a046405480af044e23ca045c1490296042416b82d105b60b2c086808b008601340a4814b0212045c07f84eb0a3e148406d887c822f05240a5810902fa29c207fc0430292052c084893b126a13ac2868a5314ca150429f8ef0811705240a58109148e05240a5810914e2022c02182d705a20b6c16580ff0a1a13aa07fca5308a621a4024809f1449036e0ce814f0296015c4e7803700661f92045c149029604242ae8a4705960b440a4814b02120b5c16d80da809b05240a5810914e2022c0268a47029e05240a5814d04d21d643a0874b0f2a1e142518481055602bc1418334809b0b4426d814902960424538814f0116071c2f9804d1332010c09f82db029a04a452382690eb21db43a0874b0f1a128c2968529090210bc058811b0f2228941d282210d6206f47868031022d022e0a4814b021206cc538404d833a05240a5810914e2010c16b814f05a2136c16d82cb038e17cc0268a3b034a273c02b835f14a6114c4348049144a291c111826904261e12026c2d109b605240a5810914e2053c0e385f3033a01344e7808b023600e407f85bf0e95046e3c485bf0f41022e0a4814b02123c04512814f038e010c16b82d105b60b2c0458a5306ba292c08d85710aba291c434826907b61e3208dc149029604245258f01144a053c0e3814d023615f452382690e821d2c0578784823705240a5810905ae053c16882db05960f3c43483db0f1a16fc3d2408b8292052c08482d705a2139426d82db05960ca4229836b10d2020e1f8807f8aba0f3a026c04305a2136c2f981490296042453882d7029e0b6c165805705ba0d7c094857314a6114c1e78868808713940458027004613540418397029601340ce808b029e052408480431486009c5298057068a0cb436486450046280403f878b0326) (q (ReplayFast.packedGroup 6 0x2adc01681bd004a2c1c1c989e700fa0204001827301620a0c53e81a503321dcc344832b0c7e1c3a058c3691e222c42040c14f029605341e28107017e1e343a58741016228b2030ca110052028c527405b829e053400d4005800a00e40a4814b029a034420d83c5017e020201ac03905ae053c0a482cb029a033c00c80d103160b82002c2d10596000c13881490072053416b80cf0596034420d823900520b6c00281dd02e100160a48029029a033c002814d029200e40688285078e000c16882cb04e63c440a7833b04ee0b5c067841b04720c3c00d84db09ca00b426a84e1004a0dac0148393037e0b6c27585d10aae140409b85b5038601240308039067613542728393006a016a187c4e1029e13940a6835f064d0a2616882cb0c5909de01c8277029a0524068841b01010a1616882cb00060f3c2b1827284ef052c0a683f3017d020604f8080813700e416b81490596053438c82e1019d02062798a3880c3027c4fe403980c20be4040833d00c20be405380388103138426a8149029a108a030c0a7161a020459e814b029a026c13b809f146202fc05e857509d6018402e427784ee027c518427789c2136c1fe814b029a02fa04dc33f05ae052c16882db0596053404f80a3146221a405e80bf005200b41fd8225037a0a0a02ec05d005a0a1a030c2c10a1e2ccc55e87031649017626a809a807300e4550405b813e269a01cc4f7161900de1a781cd116d00d60a78149006a01f41874035829e052402d8035006e00e43ab80610ed100de0a7814902961d240308744806b05240a5803700ba00d43e1405b84b200d402d4259829e052c3b980390ea1070e16b82d105b60b2c4d189e70612278209bc259029e052c4e48a19026e0a220dfc1bd037e00a413b41bf837e158c0de82d105b6008c0e141bf837a00a414241bd837e06f437c82db059607720dfc2d702920b4416d82cb029a033c0688239083610b40df81c3050d016e0a4814b0fbe016c3e4427789aa0b4426d82cb04ed0a1e26a82d109b60b2c139847300050a1626a82d109b60b2c143427784ee11e400141c39e22070a0dfc4d509b600941b741bd85b60b440de81bf004a0a1428584eb050a135426d856306df11d41a6435386a6065a142c4d509b611e4142435f83160062143c271050d0d760528adc84b3053c0a48258850b000c16882cb05090d5e270814b09b6053405e80bf04420ff212cc81704b21df4030875a84b3053c0a48258869b0b44165899f000505960a7814d02c90d1e1fb83f900250ce61a58ece854f0a9c0104337985630c41bd8c28856b0ad4069433583ee0772101c3bd04050c8620d882480ff0fb403f40c1819603020e2c0e10389060e0c18128819b033425d875502e90bf61c383988407080c04b42998a6614bc14c84970be5013e02782f485cf0d2c197404f85ee013c1e742e5896a0e5a16fc31907661402169c1a717a50aa627b82a8858b00b466842c18ab63c4215fc18b02e509260fe831d04910a7e0fe831d03160a7a15ec38d06090aee2ac8338856f13b473642b18c2618542e042af8a0e08042ab42ab8ab216cc2bf42a989e213d473f42a19cd213c46d4429f82e20a9c00e429b839a317a148c50f1e6d0a1e23a80028507060c0ae427f84d637fa13dc1d3033509d61a581a506a9099622982691de1026e16584db05a209d404d4263871a237a11ec23d09e213d4749423d847a36e212dc4f509e23a62129c25309e213b467042539a5a13d466f40af842a02ba125c4e90b663cb42e48580836706cc2d1413f841604fa124c5b3025a141c1008144848b156412242478a1e3c52122c5b30b05090e1ba88de809716cc0b0858300961602006c6f90306057c006815c847b13b46dd41b18b4e168c0d8830484630ac4307422f86a20bb2116c3490f2d088e28787f4842f085c6b1421d857608b2098c231026108460fa8166841b069c0cb41ff9006072a0fac3490de107c633286e283db0e3c1c4801283d70e0473941e982b20796378867683b735842788d36838f09ac6f741b38b4e06c615b822c834306943794193846e1bca026c1ff0099060600c81af003d05f60d2866704ad05be6c381ad177904fe2f1813e82d701ec00e4167834e1ba20b2c01b0fc600620adc4af103103c60788c2c82a7089414a80be828f08dc46c413f82b2147435e8674826b0e2c1694133899a133c2014131830e05ca093c3cd024e0f4205ec14d029602f2094c23702e5049e24684028237102c18d8302822f1afc176411582ee08ac0b7411389e6311a088c4ef021b13cc63140f5986213bc61440f386120baa078c4f118bd03b618d840f060502ae0558c2c81d313cc61940e78146310206fc19702ce055206ec31d0605036e10a8156815f09a405740b384d20662057c1a71dd217a2055c0a71849026e23b800280870ebc021408d89160b92043c321068d01e621d81a080af110c12d404d876a025a025c299092e17d2021c3b105e500ce11b817480130a442e685f2800b07d4159816b03b1000e026800301f2000c02680ef009a000c0a4814b01ea1f12001c14b00061f9c026814901e5000e02680430a22052407383e101d201e40598009057a099414d808d086a00cc05583e301361cbc4c5804b009a039c0748149029e1d841f080790166002415e80430a22099401983e30156) (ReplayFast.packedGroup 6 0x4a1ddc3750c990ee60d286790d690ed60d2834b000e0d7a09fc245027e0aaa003c6890d0218fc7a18edf007e0ba4003815487672f545dd81a718190ec61d884f509e230421d8cbcb09da2f220d7c1af179613cc5e141af89ee01ae27a8bfa803f007c00c806b03ee06ba1d6cebf06921b4a0bec6770d1205f212bc62706bd07961a581e504ad0eae35f87bc85a706b416943a98702074c77842b58626102c181429d8f66019a14bc45f00250a4e21088df02ca038425d82b4851708dc06a426f87e60bd2058c0b10b550236145808c81d71204075419185260642120c5b30ab215fc14b82448433169c25b85a483c7069c33b868902aa05640cc81970482078c10a8219053a09ba04ac3bb01290abe1578500850f029c6b84281881a004a109c4f7195902161098e1b010a351210bc287034a069c5d6408d811a122c1404213842e084c10a8cae842f085c638405180a20f5a118c4b704610e9e05380a118c90e361c683a588d2004a1d0c46307de0f2a1cdc56107a10e6630b834f00fa1b1c31e87c0816b0c5405a439381c2006a062c63d1d920104176810b01890e460d68710852b027c636428d856a0342100c4990a4617d20c8c28d052a1f52096c5b3025a141c100819086db15841b6438d87a20f3c1c3c411070b0fac009437389e62dda05ac303016a0c021b8c56303b1050e1f882f481a7034c0a185a6808f062c023436f89661d521b6c41706d30f4416cc3cd060a0de4257848d05b2004a075c0eb023109f622085b48087037413e83a903fa10dc24a84b50086004a191c315082e0c0a04bc5b30ab2091424b8580808f05c419187f3003a0ee40358047012d043e39c85dd062a12d4087421b86a2086a1afc1a5032d06d61c081b486bb01f41a7812485e70d2c370410f85e60bd41d7810e859f106c0fd42cd859a08cc15c80ce849b13dc6854205840a055a0a9ccd709ea344a061c153018502ce0d280b2820b04140b242259e860b3a090c4471d9d03ee0d281e8817f038405f80c3024203ec112824d019d0d5e11b81a0869b1e5c1a3c4211ae50d0e13480348303357410a8e74812700640c08093012d079e23181e6867f0fcc319433d87ea18ca167ced30f7902c6182837901610b1e16382cf03b9025e0fb8096867712bc1cb432b87d60bda193c52f06e614ca18bc4f71a190976772834304ba1cac39c430f8aba0fd41e6413d804a04f217ec60d0b8e172427542e188320f2a16dc0a7014a33ca16bc0a7014a33ea168c4f71bd90b2e0538dda856b0ad409e42898dfe3522143cc7503562e82142c0a71bf10a0e0538c8a85030a0408c42778c063afa138c4f11c4909862788e0c84b313c46eb42298142374a113cdd5042a37f210ec1a5178d07b60cc81df8d023b7c39341d987e6000a0e2c4f31d21070e2b082370836035408283d0837f1afc33c86bb1d7605f2022c0e1038a011400c41bd834a1c9a0dac34b0659061e7a28eb3083202f407684af029e0de42318012800b08dc2108305060605d40b984ff000a08742d4416581c203420b0c185030e00420adc31f05e502d625a82f3075e02d20a7c3cd02b60f420a6c55d07e2000a0a5c5631e21036606c818f008a04e20a4c2f306c202d209cc31d003904de0538ce2809f029c6774003879a000c027410f80060d1a083c00305f90036001800c8207000c0f640fd800606d205ec00301f902d600180b480ef000c03b405180060142058c0030925005600180148027000c00940118006004204dc3d91d9d020609c850900bb034412880e280b70c5c2264039882e209201ac1a50fc2095a018c6d1065900162af85a68007001401a8003069a2772001c03500060b441658031005209c2018c005141600c4040803900ba06fc01a800304c2001426a814f09ca2ac453b89b1034a01f40cc87770d1218fc387832b072e0962018c05b0061020601c800515b1016e191805a80c3069476a403189b6139401c803106d601740df8005029e2ac456c8acd14ee282c342834b034a020202ec039037e0a0c0a7814d021e00e401a8003000a13540a782d109ca0b6c1658ab104e22b641a68a97067e26c401489dd07262b4c50581d906fa073403e8780807300d41448002806b05240a68039006a034201cc005007201740308acd15b206fc5588447029213940a68add050e02c40148161004a2774081832f0d9a1b6c04d836d017a0bd41e983c3080a034205ec50b05ae052c168814d05de02fc79b82268137053c05e8ae10356026c3b84103868a0d3c57080bd8a1614d42e584ea816300e402e8287000a01845668ad9037e2ac40028a7709c20b5c16884db004a27740d280b1068a0d3c570850b05ee14d42f88225017a1002058c447000a0cbc363863d007e00a404dc447065e1b4431581970d8e18f40a78149029a282c38781df1362017c40481030452202a02ec46d08e20172030c005007200944ee82e31562053c0a484e509b605340df8ad906d60d2c01480d1141600d40308a77034a1a14040c165136100d6002833b083600d4569406185c62b741ab80a1145500e60028a4706ba001419d8ad302920534068841b006b13cc5764005806a001401c833b0292053404d80d100c20f241e3828480c301840518a4f01020984001846f164209a455b40818146293c02c89b509aa053c16884e50596))) (q (q (ReplayFast.packedGroup 6 0xfc41f4825d00a215540a285dc822f0d2c08b41398ac6061a073c4f7014a039c05d80a5052a04dc1d383c3039a028c71480ff034e1a0476f81550efe05dc5bf81fd02720dd403d80670c8a1a0c364819b01f20cc2048c1fd01ba04e425a8091072d0e9e0518e20827b13c409e437b89ea302a197c4f51d190a5605180a50a160a5218bc2ed1d9606d217ec09d18ed0b7e27b82d789e239ca14acf15049b13d47164185813e322a05dc4f7005a02ea0a9c4f11bed036e2788e2a81770614126829502a60cbc06d846b0175054e28781631e2a054a14ac24d030a0b5c14a832e85af09340c2814b1a150a5623586908503029c132c4f11a9909562788dea849b029c115424989e22f8a118c6a500cd08ae0c2802d09e233e210cc37500cd07ee2788d70830b02940c240ff839a083206dc11d03f6158c235850f01fe104406d418589e2088c09ec0a31c5504de0518e1481b708c424b85df0792175a04bc41b18b101562798cfc809f025c02a804f07c604a4019822502ee072409b813d030a08640538d2508fe1a0476f809f18d205b406d8d20843303540d88cf0830b035401981c9199e33246638cc504ca0dec665413d81aa08dc2af8f11027a08ac05388d91a3904f60c28cc6826f013c04b8225026e339a06ac033046e237c06a84bb0fe1025e09e8097062d04f609e8097812e33f41eb805507a20a5204bc09700aa1ff41264097874e043c02ac09704320152115c14719ed086605381b189de33e204bc055012e013c053800519e1025e02a821909da095202ac0550456340c0278cc904920aac67a8ce71a4a05cc10582151a4215642d9809705be0a040d8424987c6157c67382490557342c151c4ef1a3d09261088f111a3908ae02a804f044b106c2044189844a059a02ac05502eb0c5c09ec4ed09e6343a02ac2ab009e04f412480551a660ffc6988cfd042a33b40b9c26902e608ac10486950d2e3b7c75d81570c4e11fa0b9c17302ea05dc0e481571dce11fa02ac05509da341202ac249009e04f41f183ff09da33ac0c48cf91e8a11341ba830705461a6c6978d2b04d20152151cf431da60bac1fe83308313046c115817302ea06242da85990b2a164420c8f450546260209ec2d7027a0bf4691413d827a0c5e68984ef1a5904f60a583e309da04f216bc0bd0557348c126c4ed1a3d0926665820389da3332027c04f0406013c66d8253009e0c5c66b824189de337a100c36705ed013e0278253049213dc06c879c82db05b408f83fb048208041554249809e094c278840b0646347a096c043062a04b2027c3d5009e0f54124825307c61034126840708a6237c4688375060e0cc43638ec90c920b5a206c40b036715642d988df084206ca1eac25307aa102e27884f71a1d0f5619783178ac2061a124c249009e092418b83d4875b0f641d6431784a6022c1f184f10b6e103467584f1062e0f64205440d99d60e7c693440b9a4e298c53383ad9d7e078e7a181e2873f069c09f431789e234aa126c4f70f3909261298249062e340c6648d21049a157c1f18f11075a3472197c4f11a3d072e1a481e31e863b4c75f82e903960cbc1ee83df073e127c22d43ad94b6295c2db8ce703ea078a18bc253029602f418b840b07c60c461a4812085770734778424984a60c446648249049904fe1a4813f07a60eb47a585e304160aea124c55f1e22347468f824919ce073c5b481a7041a3b9c3bf431184a602f420684f7062233c2206cf1507ea01242e782aa881713dc68043d186b210641e88f448623027c6334077862201da203c0a719fd10061a488548603106416c42fd89e6342a164c15503ea19da12ac0a719f1093e18083028433029c67e4203814e334a09ecd27013233aa067c0e11126008c16680cf083e04f2096c5590b6604b428382c9049e095410c85a505fa0aea06cc31511a101b60c781fd01b21e1c09c806d04050f8e1f180a719e509161e9824487c710041f18d17080e10262b08195046e0e6c2d584eb0962174c40c416589660592200cd1b080213cc68444079a2e1004684841b09e6346a1f1ccd9080213dc68442d98aba0b6405d430187c60c02201c41906d1100668b840106da346a200c4ed1a310ffe2ae818687fb0f4c22382e08527108446f829300e605921fcc237057d06162778cca811f023c0c2801887ef0df477843ed9b6613bc6e443eb89ee32c21f3c0a119390f8e205810287c312e430343d7814e348a1dbc0a71b850e360d381a517c10c4e6c682ff89e2386213fcd91014a334a0a7c14f05fe09fc67442ff84d2099c694414f9baa38d41368cf680bb106402e40e381c6094477640d588420352028c3eb070e01441c6814f05fd017602e80d485df09ac1db82ef06260e941e543d1879a0fcc24784af106109ae24784950795071e1358dcf038e3392135c3d104d609b470f43d199e209a468a43cd87e60f2a099c3d107961574099426b84d6099c6f74385886e0e121e2c3c5180a06946b743c583560f145dc436580260fac1b243af89ae1374200831186220bc41d7878284631fac11886fa8503107414042af862a0aba0a1c31502850f2620b82308243065420d83d302420e6a1d5c6d107550f1e2b081d886370de418d830287830d441e043c5835a069c5e8429788ca0a5a1e1c0a31ba50f0677988a4877b029c6f0431b8636) (ReplayFast.packedGroup 6 0x3002128cc03077237d211cce4d09da393a113c025009e0db4004821f814638940f6c4ed1c4d05ce1ba830705e500261b6800906460ca400480a302c6061c1294145843e057a099c0a30395017e30b834f114a017c3e0410989720e5a022c04502b900261b683290012003409980bd021104ce22683151b16028c0c38cd48213146c1948009001a04242268f4506ea061c18a8da319aa362c6d2839d1b4d04261948009001a01b4171841906f2100c2268f450602061c274839703720cec25d82e101a202e40af84fd02120b741b582988213364c0518cdc819f198c1704009817a0022025c5590095033611b80ce816f0fa41c340af86b60bda01bc151006d005612e82af028a0b542da4009802a002419484030ac2061c02780a300b70fec6ca40098ffa0ca4004805b009d01c61f88e0c80b710641818307060a00141bc837506520cec17083d300e2163c3638ec905d637346f2839d1bc500261b680091a7e13b46a0400986da0ca420c8403060a0c0c1bc82d909d20dd40dc839706760c1c09d813305c23bb4068802507a608cc05b86a90212002413982c7051e05c429a817700b501c670084ed1c05016e02d8071018e0bcc11382d309da2f5a02dcde509da378a00ac329019a07b41d680af065210641818305002a0da4274837505b20de41b681b906760e5c170813b02660f4c77680d1004a08cc05b836b02120024139828f0a6a016c0ff8d7909da35da02dcd5709da356200ac41900b60ad4177835900ba12ec00a40af88320da427482d906da0c141ba8303060e0de419480dd0e7206e419d839705c204ec09983d31dda03440128233016e1aa4084800904e60b1c14781710a6a05dc057823902e6313211cc21105e6303a0b9cb8717de0e6472e40af82e608e40578e5b09da396211cce5f09da398a0b9c17305e6031c10a83b283db033419483ad0652061e0c3856108320de47a2873906760e5c170813b02663bb40688251016e08e4156810881ef09a40d281ec80ff118c03f40cd819a34d4071c0051aa213b46a640cd88320ca4195804f001e0f541fe8225060a0de41ba83e1019a0e5c19d84cf05c2106406880dd01c602dc07b83d709da38f21ebc547117d0f561b68d9508320b641bc8f45089a003c19483a304fa38ec71c83e10676116413689370b1624ea195c32b08320db406e873907aa00941eb43fd8652061c2b083fb89da3662195c44d060e0fec7a24015865600521fdc37508321ce470682f3004a2f8a1ebc3d707e313b470743d787ae0f962768c4687af074c1da84ed17c90f562768b8284af0d2c0f2876704ad0e261c48782875b028c02743ab813a324a07fc02901fd0bfe27b82fe8727029c04f8ca881771c7c7154037806e00a405d42d7814e37a2164c16309ee0a82138c4f1180d037e1a581a50de219dc34480de83e313bc6eb413d814e381a056cdd303fa0dd405641399ba2029c6f840bb89ee07c405e8139017604f402741f18176013c05182fe815b38ac5ef81cf069606940564139817603fe052804e80a32d941b88b8a806f13dc01b80ff0176029c09c805109ea027c06c80e68273029c27a809f0272157c2788e7303b232b20aace7103b232aa09cce7706e232c2073c10f197500e604f8c88806f13dc01b8039189202ec073804f03e2200462540398176039c027802503e209c405d80e7009e03fc01b82c9007204e40aa80bd173d05560d2834b03d2081c4604139973a31440d2834b0c660cf41e9813918ad00e60f880bb01ce013c07f803702aa027c60b803909ea3062164c2c909ee313a164c0a710023172138c03703e213dc61b80bd187107c605380fe827308547a54119883632c203bc0a705ad00de01b80bb01ce01ae012804e806f03fc04f84f70176039c02780ff027207c401b8077014e01ac5f48be7104a105c0a58bed01322faa035c0bb01ce013c03580bd009a2d7c0bc8119078a0b2460241198a163c541bd406b97e6209420d806a80ef01dc27b8bf080ef029c05e8bfe806f07c40e680ff0176039c02781a5014e01dc0cb86890d0218fc7a18ed31dbe13d408c84f7006e209405e82598836391a01bce551c7e157c46f8f1106ea00dc728407781fe029c27b80bb04aa158c278807684ab02ec107c4f11d1101360fe831d0726013439241f5814e2fa20f8c0ff014e13dc05d80e7009e09544008152827303fc05d80e7009e04e40538bab104a106c27a8bae827303fc05d80e7009e04e40e680a703ea0d7c34486810c7e3d0c7698edf09ea04646518321194904660d2834b05ce056402082ed05d211ec10a820f023210ac0f883e483eb32d42b1818709ee329a09cc0ff017613dc0538c890272322a096c4f109ee390a07fc4f7074e09c407f8c45187a30d462181cf034e083434486811dbe1dfc5b0804303ea30ea07fc271074e02ec073804f025a0bfc12c80ff00a2036a07fc3ad01fe069c340862b1dbe1dfc1ea8b7f16f2158c1d543d581fe1a240fe802506ea07d401b8bd8875b04e471442598272374a096c0e70b6e0c8c17f8259025a03642788ae515ce38c470683ad1c6d04b60b1812d09e238c41cf8e0c87933b3419643a78a163c54191c4f509e238e214aceeb041909c605d827082ab027c60a40e789ee039c05d80a309e2158c0c38e1880ef061c73440518296158c191831500ee)) (q (ReplayFast.packedGroup 6 0x13b470e4173800e05c6715816189da38b20afccad09da32c207fc02b01fd056e2798c9082a713cc64e414989e613bc74c4143842e32340d68ba4826b029c04f8cb8823713cc71c40fb90c2229a073c0a707cd037e057806d00121efa05cc0071ad1000e2b0800307d202e41cd846906ca0d840ad40b9882602e40a440af89de353406f84ef015a02bc07380a30642013a06fc4ef1afa34fc0568d4d01be308c07d8d6b06fa09a42798d7b0146013c02981c3088e0aec69d40fb89e635ec073c0a3199611b402940df89de353401580d881bb0ca4223846f0752099c02740cb883600cc094828b0572032a06cc0290759034e20d803300a60dbc145401981c20afc0c581ef04660cd400c40cb858e058205cc31f070902be2798d7a815b13bc6a684ef050d026e2b082370836034a043c2370a1101ce2ae81d880db0a2404f80a718e5013613783f3010e0c7c0578013052e10541e6402191a205cc46f40078012001c04d8bb9013e31cc0878d5506960d3427a8009000e34e400bc0051ae613b46b84007802e0ca4010804d00e6001c04f802500da02b40bc8009017213d40d280d9181502e601b8009019213d413480d91d4102b6004810f16cd01b604f8009021e3202003c073009a005c036809b000e05e401b800909e202b406f8009180d02b672b834317d1001e0048d9f178a0d2c0d280070332081c0f4409b804a005a036c329004200245b88b8501be01b2039c04d001236140048152809b0134004810f013e001403980e6809b013400b8009004a026c12b8005181613b4603409b8012001472a808d89da394a03accbb00e713b465c406d804a2d7a026c009000a01d200ac0150172010c18e84f511a2389a020c1a50772059c1a886bf0e0218fc28e804105da0f6c04640158172010c00a8d8e8087010c03680730172013c0658025015a026c18e80dd01f6046c050804d18dd046e0fe837506960cb4363863d063a06940f2803f02ee05aa07dc4f511a22f9206ec1fd06ea350c5ec8037034a38442298353039e383204dc0b9019601cc02780ad01ba37341a58d3d01f600dc229809b09ea37640d98dda8207028464f40fb9a7a00dc6ee40dd804a2f32056c025001238240568d488197010c0368073009e00a40658073009e009405c80151b16309469a8bbf1b2a03460d280cf869604ba065c0b9002a35fa05cc0210172029c00480dd08420cba05cc0a7004200246db802100e60f8c012829e8043010c053806d0196002405c8021019e034407d834b01be35d413481fd06ea0ccc0e78d7081f7002406e842106f5034601b80dd001213d41a340cf80e601aa065c0a70012008418e84f511a237ea05cc0b9004a029c004804d10bd02e60398009014e340a010c0150042032c05c80cf014e00240128bc5069603440048025178a0d2c2af8dbf09d6142c6de81ab025e00a461640cf814e033a026c0290099033e00480251b862f141a580cf01a33714134806d03fa34e41ba8060819f0d2c00487031b7a142c0368f371a72370410a80fa8197005405380091b0902f604f8c80817300540048073016f029c66d4021802a00240538d9e802b008400a409182161a2a047c17d1da6185a039c0a5014601cc0048e2b004213c46c84081917e38ba010c0dd063a07f401082be80eb37dc2768dfa80e7028c00a80a50012364403980e5001202741498c9880e70024126401581ba0c740fe82bf031607bc0658091054d0046166808f0021002620c8009057a01cc00a83e306da087c00ac075044e005203ac36d002a058c06780738052002200bc3290759005600a801700120db422683071e8a0dd4370834b00460ec2038cbe500bb13b45f140178832005c038800901da0c141c7831b045a09ac181830706d213a4011807300ea01740b883ef09fa0b8422384910db214bc5f040718652005c0068009083203b4040401788320c0c182800900e601d4068801702e1005605b83290012005401483d10832002418282b500e6017200ac01506da00346d184ed1b49005605b836d002a03b4038832900121064040cf4502060eb41d08080816f106406e406f84da11641eb86528043062c0f780cb004100560a1800902360e2418a87390bba02dc178824f06c6005202bc32703ae14c2010c06f00410026004802d083202f403680ed06f2113409a829700260a3417083ef0172015c0af40098012061c712836d03d9061e00480bd001a061c05183e2817b1ff405e4203804a2f72083ccd1004a2ef205ec0bd020e080c6ca822786da0c8a101c107017a13c41b683fa837f11b40244107817a089c016836d019f028c12940bd844e02f406781071a9a0db42768d50820f041c71d836d005a009c6eb8cf917c609b40d280350de605dc0b882b303ba0b540fc844d060209f4281410786da009c08383f1089a3d14183834109da0b845f283d3037e0baa083c4ed1bb5033e11380cf040610641bc8f45005a0e2c1a08ccb05c2041c1f782fc8407033c113836d005a028c10140cf844e08e401680271166028c67580cf176508e6113836d005a009c11c84ed014633b45da80cf889a3d140df83070682033a11cc4ed0146341a113c22706da002411e42278012089c1b682391ad613b46b6423986da002420c8303060a0de4183833b07960f4c11c82eb0d7e09442768df3037e) (ReplayFast.packedGroup 6 0x17401c808d0146013c035803b008202d413480c10092111c1d4802500e70124223807303862fdc13482750121030601c8035011a0174051804f008202d401280c1042a02840e18bfb09da2fda060c1c3051502d60e1826e807739bc5c48de7004a2fc403e80b3034a0284344820b042a18fc3798e6b00760fd4187810b018101ae04f806b02bd028605981a51dd1025e0e184ed1d05024e30b86410721023602e80350072028c053804f1cf202346f4802504d20e4c07080a717e606940648177012607ba046c0350072029c73c805d1cce028c0278de9011a00945f9408d814e2e2c1c980b3034a1a2434086f30c7e3b7c11b870f02b239dc1a2834b0302047c046406d808e377a02ec027006a028c04f80a700ba01b45d88ba9037e2fca036c06d00e3028c038804908da0216069817480e301c40b9406d814e37a40d286f3046e01b202ec0a3006a01740168bb080bb00d401c80a3014e01740168ce501ee3442038c3f900d501b6053814880d7026c1c9405d9a2a39e4020c1c31d0a13b4740403f835a0d4401f4035806a037c01a800900d601b4041806d00ba00d4020800501ba095c0384041806a01b402e80390012010405a80d48083010405080851c0e2f6422981a50d6e07847064085821e177464b8ba706ea114c0d286e680830104708406d806a00240358035012d01ae0b08e2a80bb00d40da4051805a338a020c10f020500d602080090072029c051806b006901060048041014e091a020c0a7000a13b400480a3005a348a01cc0510072351460f80091a92010402e806d01070294035406d9a8e350c0048d49176e01b46a582c11a9e0f6414b8d4c80db1444002823280bb00246a480a5005a3312020c03900a23514004810f00d900e60288039008230f40418e0500ba384c0428e150ac6052c0c48e16810b00e40208051187a020c702805d1c26033c04240ad811602b2067cad115aa16dc0d383490132387409f8e1b07b202940f182ec80bb38640e9805d1c2a052c70b820d023a009c34483d317b63d0c117408380a2010461e8039019e020c042ce1701160932041ce13008e2dec0d381311c2a158c0ec8e190586074c1a98295088e020c04241319c260b0c052839919e200945ed40cf80a201041118e1500bb00b43d3404180ba0b042b3800900a200e405a8291008238a470482111c4101062db8041019e382c12b80a500d62f82067c00504e501067118e07014a0b6c020820280bb033c19480390012014402e813101aa0844714850b02673c540b8405d800a033c1948051007204cc052804f00ba383c12b802517c90176012815504ae01720aac4ed1c1904ce067813186520792067c051019e0014004817081bf00141f28c44812f001404b40cf80a2033c06ece2509da001471340cf800a014404bc02d014a33e42768cfc80a307a402880a71aba052c02881e9014e357401c8c2103d6356c6af85631ac2037c1c080dd079e3c1c1e981ff1aa501460f48051007207ac62780a718a2028c02788250296314c04c809680a301440f580a300d501460f581e9007216dc0538051019e2fcc5f88be713d227940a58bf502660a0c5fc40cf83d20144053803903d60694051804f026205540a580ce82ab069406788250c660f4c08b8e4101320962098ce670233070c10b40cf9c7e033c7394051814e07a40288bf3013e0dc45d44051814e07ac0f480390146027c027828700a2052c045814880a3011c02881310ac620940ec815501320462098ce7102620e62143ce67067e329a141c099073e2fea0f5c0a703d2028c111802d1a1507a60f580a70012001c00281e883d7029c00481eb048f028c0168d1e83d700b400480a3048e13b469141e58012043c39c85dd075e0b9201cc0391b9e00e40dac287000a376a0b0c00502c1024672384ed1c8500e60488039013e0024141413183d63142008c0e102620042048c293012206d405380a3005a339a0dac0a703c9024614982d6803703841a58381036a0bcc36383070c7a3b2400d82ed00f60f4c048803c85270a4c05180091bce00b4672429380120ca414980a3009e0dc43198ddf1bd60f4c61b829786960c5a149c329075a00240128bce851f0d2c062428d810e08b606c802b005208920f6c14b1c6503fe19884f31da607b46ed40d981b203fc0434173813e057a06cc173065203620b9c02b045902b6056817285173a0c2768e7c851313cc2778ea4845b021c0048217845a0adc73440ff801203fc0b9c2171c3903fe00480ad89e613b470c4087815a021c056802b01fe05cc0f440d59c96001c704408781aa1084043428789da375a139c0990422383a119cd3d0466351a137cdeb09da37b2135cd6509da3582133c4f31d1909762798e5480630ee41a5803084a713bc72941178772045a128c4ef1d11093e2798e26849b05f470c41a1804a08dc0d08be2847b13bc08d423989e638ca119cd4b0e063542116c4ef09e63a4a113c1a50de613b411b8e1c843f13cc6ed421789de38e2103c367023d07f62798de483db059c71941e99d1213b474641e59ba6001c6f8413789de37da056c0ff005202b40118136829339cc2768e76826f0aac1e182ab026e05241ab885883af0c241794035800e37c47478e8917fe09a401a84ed02ee04a474640b9817235220c3c4ef1c5502b60568d5c82fb)))) (q (q (ReplayFast.packedGroup 6 0x1340d381671da6100400d404d87f2087a023c0471c1238a46e9802717be0d440c581ef03920f04092830702d5011e01380a500a20e3401680a503260152020c4ef09e60fe471c4035802e00ec0058041014e011c1be803509e6013436f83f91d2d01361fc8dfa806b39446f081a70069011e02f8df0803f062c0f780e1003d0106016800b014e028c04f801918d100ee023800a8073374c1ec8dd8806713bc706400f9b9a382c27981a70326383a005c0170016003c2778dd70342046a00dc193049d002e005800f002e006c020400b8016003c00b8033007601341be855d013e13bc2798039067a01241fa844706621b1c36686d11dbe1a64318862b00ba09a423f85c30392178c2c2820b041204540ab404d813e01341be84ef09e600e41878049080a111c19886c90d820bec030830903862e6a030c4ef1bc501760e18ea6809b15740ec84ef013e323a01dc00b0066003c00b804d08da012404f84ef09e600e60e18cc08067005c007805d0066029c1be803b09de094c01280388077005c005805d0066019404f80a706fa00ec034826909de32e408f8207068a0184603406989e601a201dc017001e002c02e803300ca027c053837d09e601a4134806d1daa03241a28177023e00ea036c025078901a6750816d1979019600b800f001600cc05382c106fa13bc0128e95172a024c603405f9d0e051c133405d802e029c09b402f818a1b1a005c00b005e003c00b801b89de070c086400b802e006c1be800f005e002c02e8215013e017c277806509e6070c012806900623042034ce6501422fb2032c017001e08541be84ef00ca0f1c1f9802505ee13cc1a2832d0d8e3b7c0ac81a51821019610a809f00be13cc0e18025198602845d7405f877e03942db856309de017c1b884f309d6142c0e18e611d462d3c5a681ca80bf070c660814b08ce32fa02ec017001e00bc0e182888017005c00d837d001e00bc0e1800b004a0dcc2798de503ae2f5a005c017001e00bc00d809f004a0dcc02e83f305ee0bd42798345060e2f5c1d1885500fa030c36480d7001501760ad80168037005c007802f0036013617c8118805f005c0178041814e13bc62f403b825232ea01cc031180d00d6379823704b900ce053801b04a2005a017c0170036003c0728035014e00e401d802506fa08542778033005e010433b84f302b2055c0d281770252302a020c6471da60cb4198847d180e01f4050804080670854019867709e605640d283c50116302a019c0330b6e0df43238ed3065a0cc423e8041009a022c603807d09e62e5a026cc0500fa2e4a020c06700ca07440444033834e026414a8159039219dc33a863f1da63aec02f8033181500ee5c8802517fe069403e80831d1100e605380251812069437984f3046e3a7201ac00f004a0a1410a80170036029c6f8837d17a22dd403e84f31bf604a40198177039208c40ab402f96be02845cc401b805a003e01a800f0362005a007c035002e003c038800f007600d400b801b005e0174036803909e608941be8e3d00de38e201cc03909e608940f64039813200e41128e0e80730df418486e4805f00d400d800f0076005c0528b7f1c4238241be83090dc20d2401c84f31c5a00cc0e4808b0101006e007803b006a005c020809d009a089400d807306fa01a4017815280d301a471a4073992e388c017c3f3040200ba00dc22502ce3b4c279801a80d3116407f404d813a13bc026401b9c7a006c713404d8ac6076464d4041806a02940c38016801f00d400b8073001e034c089400f804e005c01a803b00e601340208069011a003c28684eb0ac208f2007c00f1c160e345f081c1029e0c2403e8877012a1db2046c14b010b034c11c4069804e00d4039804d002e0104277808501a601a2042c07d1c1a086c3cd803e8083034c020404d802e01cc01a809d009a034c0a94073806a01cc01a803b002e02945bf802717be01f40d28e2b01070e0c0e9829d0ef500ee01a803b19c501ce0528c4080e302946208225022501b6112824e80d313cc5f2405d844a01062798b82807700d400b80a51ba6034c10f4039814a38a201ac01705f200d40518084806b005c05180a70545006e1be858e802f005c00d8d45006a029c6ae81c304d500d600d830b002f006c07180090036029c00b401b806a006c01c803b004e384c6e78c3d1c3e386416181d3117e0094678403b803600d46e78bdb034a017401d8c3d1c3201a470980d1008204ba034c01b006a386401d802d01a605f202ec01b006a00ec02e809b0499017600d803500763864065817c80830d141ac8e04807700d400d8c3d0072373c01d8e151c3e384c229808317b606947098e190586074c1a9403b9b9e009c5ed82271c31006e01a80390036316c051809f014e307460a8c510386009462c8b9d186e028410a84ed18ae01c40398c4e8037023401d8035013e0174051804f004a00e40488041016a006c6f5807300d208540508bf680d300945fc80bf07a60fcc08b8e448037009400081630702006c13483a903a609ec22380690d021a1c02481411dbe1a6431882b1012e085439381570412067c0d1823b054a05ea00dcbcf003601b205acc89175202cc0d286811dbe1c9c657814d1942034465640919cde329c5f88de7016606943408edf0e4e39ac035c04907ea0404345403b806a) (q (ReplayFast.packedGroup 6 0x36e2038c1d51b5d01be0378da9070236ba037c38306fa36e2036c0bd1b2101a62798d8880cb02ac00480f480c70024034806304463154276806518b101a60318111044601960e1822480c7018c03080651826209404e8c1a80c7106c031406580c2158c03281d9184d0196031806100ca0b3c615406580c2018c0458311185d018e004806101d230a2030c011006e003a02fc0091b21017600980578386007202ac0a71b5501460538d8e809b029c6cd404b8fba3642023c27f014602da022c74307d9010617f8009008200dc27883231c56029405d8cf9006a23440d980431c1a00941838e3717022f8c1ec8179034a031a020c01104c900f60d286ee806713dc6a28011806600f42788011026900f627884f7007a13c400880ba807f027c0538cba806700fc0048011006500fe27b84f1013e00f60048e18806713c4109403189ea0faa017c02f0452321a017c0a70309006e0c780448033014c20d810500a6065420d8165103100460088009006a04b4008800905fe006427b84f1014600440048d0e80330094008802d0012058c27884f705420aa40198bf68023006400884f11c5613c4123401989e20044053802d0061004600882211e02006401781bb003613d401e804b1c5900f600c80110442006c27a8f01005e06ec02580a3004a348a00dc011005e13d4278803d00323c040dd819d044200d402580a71c7a38cc7068e270692006c0128cfc807b006478081bb0442012c165402f802200f401784f509ee13c46fb8e2b1e0206741108019006a394c74d826903321a041478c0b03662fca017c03d00223c040ce8221006a13c40208453014e38345f182e7069600ba01ec20f0272004427a84f7044200d409e80a71c4e091401e4011808e036c0088025008e13c401f4047802213c401280a70061010600c84f1014e38ea01cc0a71bad006e136845906a90046008801b09e238da00dc4f70032004400d803900822f7c70a8e2109ea0084716404187b200f412483d900320d2c19c83c908a60dd470f84f511be38f201ecbdd1c2600f461f802905b500f602681cd00fa13d471388df11a20dd4183806705d63b2432140399bba374401c8dd3179a114c19c40118036006427b80470022029c74f8e8b181239d4134834b014634840148c61039a13d419982431d3900460538271003613dc02380a700a2004405184f10052347a008c01901520d2c02a80110ece010423f401184d20d2c5878b0b18a2073400883330d061a241bf83770c8a18fc7a18ed305da09e417383df07ba1ac43598f0d0d860c3403e870f00c600f40d480ea80ab39e427a80211d41014600c8e8f1cce2ffc13480151722028c1f1802918ba073427a8ef700fa3a3434188df0c8a0862023c0a717a237c46f484f5004237ea00dc01b008e00d405380291075011e27b8035008e07d400c803502c6029c72b8449189638fc23f84f5002a1a0c72a8b850c8a0eec46f40338696048200cc019044600642b18009006a13dc2788f110592390c73d834909e2002427a84f7024239fa011c34b0e360b9a00cc0230032036a011c019004600cc2788051005200c2028c22b074e13c46eb805104423cdc19184210495014602880a519f2009471881ab17c501467128e311c6e31141ec82770e45013600a8b7c808700b400a403380320bfa011c019003700d413040198066029c27884f500a23a64194801b00460064026401b89e237dc00d8029007d006e045801b008501460538254809b03b42af88df11a210840dc8319021202c42d1823509fe03f40ae4047806a0ef2021c04109e2317c74a8c0706ba2e52020c1cf053500d601a800903b21584154403f8146347a01dc4f505a100d608782ff006713dc03b4031814a33e2013c0090171007e146800a803b0364005401b8652010a00cc18d0289005e0a8800a8027021c005400f801e004c00581fb1a71004e140800b09a100460e6847e801f002400580af03b5002e00b80af0022002c0658017001e0442008c00f0022002c00b83f90225003e00780170082002a007c01b002e0be41ca80a3009e002c0088025001e00ec0c582bf03de052c15982c703ba0b540fc81f30a0614141928441003201fc09580130c1211a420a813b09790066220805700f209f4274839b024e079c1d240118016029c04f83f9003201d2007c03b002e003c00f80111c16375400e8e2306fa00c45f08025010900766ea8027071a13cc0c98e32802300ec00f800b002e00cc008803502ce18fc7a18ed3080200745ee8025009e027464b80cd049d00761a8803f05d201ec183818b003900d66e8837d0692100437086c9031607bc1838645039205ac03340119b9a381c0d3816706fa3b4c047833117b20094027803501de03e407080110322048a019c03b003e005c0058027006607c42778be303160afc0f781c9056607741e081f7060e007201ac3ab19dd007e00780170076002c00d8035008e028c04f804f004a01341be801f191a00c45d6404d83860712023c03505f20e54051809f009e009411f80190382050c2778cb706fa0d244434035806a028c02781c309e6396a01ac0a3009e009401a837d008e070c2798bec808f023c0e181fc806b070c2798e4e8037002c04f80a3002e0064277802d18d5003e01a803b0016005c023800f003613cc1fc8e328037) (ReplayFast.packedGroup 5 0x39ac07b8e6e8077007400480448007000404f8009191200945e780031bbe015c6c1803b0012065402983d3088e11b419c8de68007002401a83c7003a360a000c4f70002007c04f80028003007c27b808d000211b41118053009a0124279808b1795012604f80a109e60854642804900f10006000801f09ee0234014806503a60024028837d110a0174029804480bb111c2378331009a1b4431580b2800313dc000801f013e028c046805d16d631e40148107058a0194028837d00d602fc1e983f30132360202ec09f00ba02445b1835f0d023b7c0de8079029a012419e8b6d088e11b404e827500a1017604f8087004a017402d833d00ea01e40ef819680bb0174016805080bb0134134819b0d023b7c0148065004a002419483f7088e012403c81bd003206ba000c0af09ee007c04f8001000731e40128bbd000636041e380688007000c028846d00a601a2001c34b024201a2000c4f70002007c04f8003005a0144044805d09de0ed4442405d805a014402d8da1011e00a41ae80628007008c0578023003e02740cd86811dbe1a247a1809f0136000c02e8c7c800702740cd86811dbe027c0a68079037a2e8c27784f30006372204dc01f0012009402e809b17820f1c0d7409b803e06f403c814d07ea065404d405d801203cc1e981950089008e02e809d03361a0476f86891da63d0c341867b0012008c5b784f11719008e04f8023011a05e410281688047002469b8c7f004a2f0c0de8079029a15740248d9d004611b4028409d84d2027402680a9801a007a04ec2690022002427b8b8f038e359c0128179007a2ff204dc4f31b49024e0048312812300945ae408f804a2f02045c0a3004a3382023c025008d017e1db8d98809b0134004805e80df01bc19b4085826a02ea030c0091ca501660088050801f0164007404d809a371202fcdb509de372a02dc05f014e016c17c80ac80b7018404980910a163c5402d405f80c2142c02f8093029604ca02fc14b030e017c042809b0df2097c159802903b90216030808480bf018404580850116017c030807a80bf0184047809300bd01860148060811f023c6c6409b836e05fc0ae4085814e024c0a580848127142c78a809281330d2c1e44097814e2f12049c093012e00240538dc309da36fa04bc009012b00340094093811e0246006808a811f052c02a408d8052003a045c08b003902262b181d9010f13bc641407f801201fa018c03118fd02162778dbe810701046c6404585520112040c0a700ff363403dc4ef1b2901e66e38d9700f200242778db080f3029c6e04077805a336a03ac16f034e0872028c0511b6e01ce0048da909de))) (q (q (ReplayFast.packedGroup 4 0x29c0008d9f09e20182004c017001213dc0538312802f000416f80098002002427780811b7d00360068047177d003600080970002011a004cd830106000402a40038002025408780350006002401a8d7e8007029c001400b814a00b466940099b2a13bc0414003800200d46df84ef021e36aa000c0010006024c27b807b0007000c0a8822d002d000e0548003000201fa001c0090066000600f801d0002000c014801b001a002c00c8059002201941be84ef09e62214011819500a60f4c22383391b45008e6d281d716e5007e00e801900120f1c022400d800600040148011001200340328071001200040088003003a00940068bc30052006c5b7806500fa360c005807306ba36b402d804d08fe1a0c322806f00cd00760008011013e002400e800d18fd00760008011013e021c00cc00d0001002e0168003814600040018011001a0902001c0010022028c004800d19ad000605180090002013c001801919ae00ac0054019801213c468740038002028c00f84f70481000604f800900020064001801d0061000e0048001013e00640018053088e11b42378ca7196609a40148c15075232b200cc08d00760f1c01280030002002402b819500a60f4c1fa844708da11bc00c802300922f9c72280f71c91012600480491786073c5fb40498672) (ReplayFast.packedGroup 3 0xc025400b8002004c0c1800a801b000401f400b800213cc001800b1976027c716400b89e6000c0734009800601b2003c7ff0007000404a80010012000c008800b0082003c00a800d002e00dc053800717223a3c0bc8342802f010400880a7004d003e001800b008213c4004800d001e0004053825b04c603c2007c001008200440e6800f007a028c0bc80a71a3e010c5ca400d8006002c27880010082028c0538c07004a347a005c001000613c401c8df68007000400680090006002c02880010042017c276875c8017000400b800b1b21005e0538001014601da001c0030032005c6c540198006098400bc0030012)) (q (ReplayFast.packedGroup 1 0x1c0008008800b0004007800b000604d407d84ed000a0032007c011000213c400180848017002c27b800f0023000c05380010179003e000800b09ee) (ReplayFast.packedGroup 0 0x1400180410001000e054800680030004001802e800f))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26269 : (runProg 6 (evenMask 217) (s26269,get4 s26269 0) p26269).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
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
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1257 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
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
  have Z1466 := (m.sepC 28 (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1646 := (m.upC 31 1 [30, 15] (by decide))
  have Z1647 := (m.upC 31 1 [30, 63] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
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
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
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
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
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
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2475 := (m.upC 47 1 [46, 63] (by decide))
  have Z2476 := (m.upC 47 1 [46, 15] (by decide))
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
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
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
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3008 := (m.upC 58 0 [59, 50, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3140 := (m.upC 60 1 [61, 52, 28] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5882 := (m.poolC false [6] [15, 63] 0 1 (by decide))
  have Z5895 := (m.poolC false [12] [15, 63] 1 0 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5938 := (m.poolC false [54] [15, 63] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 12] [63] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [63] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [63] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [63] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 24] [63] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6065 := (m.poolC false [5, 34] [15] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [63] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [63] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [63] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 24] [63] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 36] [63] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [63] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6296 := (m.poolC false [12, 17] [63] 0 1 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6321 := (m.poolC false [12, 40] [15] 0 0 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6323 := (m.poolC false [12, 40] [63] 0 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6333 := (m.poolC false [12, 54] [15] 0 0 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6335 := (m.poolC false [12, 54] [63] 0 0 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 24] [63] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [15] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 24] [15] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 24] [63] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 33] [63] 0 1 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 53] [63] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6490 := (m.poolC false [20, 60] [15] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 33] [63] 0 1 (by decide))
  have Z6497 := (m.poolC false [24, 34] [15] 0 0 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6499 := (m.poolC false [24, 34] [63] 0 0 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6514 := (m.poolC false [24, 53] [15] 1 0 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6517 := (m.poolC false [24, 54] [15] 0 0 (by decide))
  have Z6519 := (m.poolC false [24, 54] [63] 0 0 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6526 := (m.poolC false [24, 58] [15] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 60] [15] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [15] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6573 := (m.poolC false [34, 40] [15] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 40] [63] 0 0 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6585 := (m.poolC false [34, 54] [15] 0 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 54] [63] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6634 := (m.poolC false [40, 53] [15] 1 0 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6638 := (m.poolC false [40, 54] [15] 1 0 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6693 := (m.poolC false [54, 58] [15] 0 0 (by decide))
  have Z6695 := (m.poolC false [54, 58] [63] 0 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 54] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 60] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 53, 60] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 54, 60] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [40, 53, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  intro h9 h50 h51 h67 h69 h75 h85 h89 h114 h116 h119
  have u9 := posOk (f:=f) (i:=9) ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mpr h9)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := posOk (f:=f) (i:=69) ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mpr h69)
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u9 (R u1 Z5 1) 9)
  have u3 := (R u9 (R u1 Z9 1) 9)
  have u5 := (R u9 (R u1 Z12 1) 9)
  have u17 := (R u9 (R u1 Z15 1) 9)
  have u33 := (R u9 (R u1 Z16 1) 9)
  have u66 := (R u69 (R u65 Z20 65) 69)
  have u73 := (R u69 (R u65 Z28 65) 69)
  have u81 := (R u69 (R u65 Z29 65) 69)
  have u97 := (R u69 (R u65 Z30 65) 69)
  have u11 := (R u75 Z512 75)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u53 := (R u51 (R u49 Z2495 49) 51)
  have u57 := (R u51 (R u49 Z2496 49) 51)
  have u115 := (R u51 Z2575 51)
  have u52 := (R u116 Z2628 116)
  have good : Claims4 f s26269 := ⟨⟨⟨⟨⟨⟨Z141,Z5191,Z141,Z141⟩,⟨(R u96 Z1245 96),Z6110,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2185,(R Z7012 u119 119),Z2185,Z2185⟩,⟨Z3228,(R (R Z7684 u85 85) u119 119),Z3228,Z3228⟩⟩,⟨⟨Z357,Z5462,Z357,Z357⟩,⟨(R u32 Z1523 32),Z6372,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u48 Z2352 48),Z7220,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3517,(R Z7793 u119 119),Z3517,Z3517⟩⟩,⟨⟨(R u69 Z653 69),Z5651,(R u69 Z653 69),(R u69 Z653 69)⟩,⟨(R (R (R Z1814 u67 67) u97 97) u115 115),Z6560,(R (R (R Z1814 u67 67) u97 97) u115 115),(R (R (R Z1814 u67 67) u97 97) u115 115)⟩,⟨(R u116 (R (R Z2675 u114 114) u115 115) 116),Z7444,(R u116 (R (R Z2675 u114 114) u115 115) 116),(R u116 (R (R Z2675 u114 114) u115 115) 116)⟩,Z3817⟩,⟨⟨Z1018,Z5861,Z1018,Z1018⟩,⟨Z1993,(R (R Z6835 u89 89) u119 119),Z1993,Z1993⟩,⟨(R Z2994 u114 114),(R Z7568 u85 85),(R Z2994 u114 114),(R Z2994 u114 114)⟩,Z4818⟩⟩,⟨⟨⟨(R Z192 u67 67),Z5242,(R Z192 u67 67),(R Z192 u67 67)⟩,⟨Z1353,Z6164,Z1353,Z1353⟩,⟨(R u75 Z2235 75),Z7086,(R u75 Z2235 75),(R u75 Z2235 75)⟩,⟨(R u112 (R u96 Z3310 96) 112),(R Z7705 u89 89),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨(R u9 (R u1 Z415 1) 9),Z5501,(R u9 (R u1 Z415 1) 9),(R u9 (R u1 Z415 1) 9)⟩,⟨(R u32 Z1576 32),Z6422,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u48 Z2404 48),Z7248,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3575,Z7832,Z3575,Z3575⟩⟩,⟨⟨Z703,Z5712,Z703,Z703⟩,⟨(R u116 Z1858 116),Z6598,(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨Z2764,Z7471,Z2764,Z2764⟩,Z3866⟩,⟨⟨Z1099,Z5951,Z1099,Z1099⟩,⟨(R u48 Z2038 48),Z6903,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z3041,Z7592,Z3041,Z3041⟩,Z4875⟩⟩,⟨⟨⟨(R (R Z272 u2 2) u5 5),Z5290,(R (R Z272 u2 2) u5 5),(R (R Z272 u2 2) u5 5)⟩,⟨(R u32 Z1424 32),Z6300,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨(R u112 Z2285 112),(R Z7121 u89 89),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3380,Z7736,Z3380,Z3380⟩⟩,⟨⟨(R Z508 u73 73),Z5539,(R Z508 u73 73),(R Z508 u73 73)⟩,⟨(R u32 Z1632 32),(R Z6476 u85 85),(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u48 Z2457 48),(R Z7288 u119 119),(R u48 Z2457 48),(R u48 Z2457 48)⟩,Z3644⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5750,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u69 Z1912 69),Z6652,(R u69 Z1912 69),(R u69 Z1912 69)⟩,⟨Z2796,(R Z7510 u85 85),Z2796,Z2796⟩,Z4740⟩,⟨⟨(R Z1144 u85 85),Z6020,(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨Z2084,Z6961,Z2084,Z2084⟩,⟨(R (R Z3127 u53 53) u57 57),Z7615,(R (R Z3127 u53 53) u57 57),(R (R Z3127 u53 53) u57 57)⟩,Z5056⟩⟩,⟨⟨⟨Z320,Z5414,Z320,Z320⟩,⟨Z1466,Z6332,Z1466,Z1466⟩,⟨Z2327,Z7155,Z2327,Z2327⟩,⟨Z3455,(R Z7764 u119 119),Z3455,Z3455⟩⟩,⟨⟨(R u75 Z593 75),Z5576,(R u75 Z593 75),(R u75 Z593 75)⟩,⟨(R u96 Z1658 96),(R Z6514 u89 89),(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u112 Z2483 112),Z7421,(R u112 Z2483 112),(R u112 Z2483 112)⟩,Z3713⟩,⟨⟨(R (R (R Z934 u66 66) u81 81) u114 114),Z5810,(R (R (R Z934 u66 66) u81 81) u114 114),(R (R (R Z934 u66 66) u81 81) u114 114)⟩,⟨Z1963,(R Z6737 u89 89),Z1963,Z1963⟩,⟨(R u113 Z2933 113),(R Z7535 u119 119),(R u113 Z2933 113),(R u113 Z2933 113)⟩,Z4779⟩,⟨⟨(R u32 Z1203 32),Z6062,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z2156,(R Z6987 u89 89),Z2156,Z2156⟩,⟨Z3157,(R Z7645 u85 85),Z3157,Z3157⟩,Z5114⟩⟩⟩,⟨⟨⟨⟨Z161,Z5213,Z161,Z161⟩,⟨(R (R Z1276 u17 17) u57 57),(R Z6124 u85 85),(R (R Z1276 u17 17) u57 57),(R (R Z1276 u17 17) u57 57)⟩,⟨(R Z2211 u11 11),Z7019,(R Z2211 u11 11),(R Z2211 u11 11)⟩,⟨(R Z3259 u119 119),(R Z7690 u89 89),(R Z3259 u119 119),(R Z3259 u119 119)⟩⟩,⟨⟨Z378,Z5475,Z378,Z378⟩,⟨(R u32 Z1534 32),(R Z6388 u119 119),(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u48 Z2363 48),(R Z7229 u85 85),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3524,(R Z7799 u119 119),Z3524,Z3524⟩⟩,⟨⟨(R Z667 u73 73),Z5662,(R Z667 u73 73),(R Z667 u73 73)⟩,⟨Z1822,Z6572,Z1822,Z1822⟩,⟨(R u116 (R Z2679 u115 115) 116),Z7453,(R u116 (R Z2679 u115 115) 116),(R u116 (R Z2679 u115 115) 116)⟩,Z3826⟩,⟨⟨(R u116 Z1024 116),Z5866,(R u116 Z1024 116),(R u116 Z1024 116)⟩,⟨Z2010,Z6848,Z2010,Z2010⟩,⟨Z2999,(R Z7576 u85 85),Z2999,Z2999⟩,Z4850⟩⟩,⟨⟨⟨(R u69 (R u65 Z231 65) 69),Z5263,(R u69 (R u65 Z231 65) 69),(R u69 (R u65 Z231 65) 69)⟩,⟨Z1359,Z6184,Z1359,Z1359⟩,⟨(R u48 Z2249 48),Z7098,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3326,(R Z7713 u89 89),Z3326,Z3326⟩⟩,⟨⟨Z459,Z5508,Z459,Z459⟩,⟨(R u32 Z1581 32),(R Z6436 u119 119),(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u48 Z2410 48),Z7258,(R u48 Z2410 48),(R u48 Z2410 48)⟩,Z3614⟩,⟨⟨Z723,Z5724,Z723,Z723⟩,⟨Z1871,Z6612,Z1871,Z1871⟩,⟨Z2775,Z7482,Z2775,Z2775⟩,Z3873⟩,⟨⟨Z1103,Z5964,Z1103,Z1103⟩,⟨(R u48 Z2047 48),Z6908,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R Z3050 u115 115),Z7597,(R Z3050 u115 115),(R Z3050 u115 115)⟩,Z4902⟩⟩,⟨⟨⟨(R u69 Z281 69),Z5303,(R u69 Z281 69),(R u69 Z281 69)⟩,⟨(R u32 Z1431 32),(R Z6308 u89 89),(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2300,Z7128,Z2300,Z2300⟩,⟨Z3393,Z7740,Z3393,Z3393⟩⟩,⟨⟨(R u75 Z545 75),Z5554,(R u75 Z545 75),(R u75 Z545 75)⟩,⟨(R u96 Z1644 96),(R Z6490 u85 85),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u48 Z2465 48),Z7404,(R u48 Z2465 48),(R u48 Z2465 48)⟩,Z3663⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5759,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1930,Z6688,Z1930,Z1930⟩,⟨Z2807,(R Z7515 u89 89),Z2807,Z2807⟩,Z4754⟩,⟨⟨Z1148,Z6030,Z1148,Z1148⟩,⟨Z2121,(R Z6967 u119 119),Z2121,Z2121⟩,⟨Z3133,(R Z7628 u119 119),Z3133,Z3133⟩,Z5065⟩⟩,⟨⟨⟨(R (R Z326 u3 3) u5 5),Z5427,(R (R Z326 u3 3) u5 5),(R (R Z326 u3 3) u5 5)⟩,⟨Z1484,(R Z6336 u119 119),Z1484,Z1484⟩,⟨Z2334,Z7195,Z2334,Z2334⟩,⟨Z3462,(R Z7772 u119 119),Z3462,Z3462⟩⟩,⟨⟨Z621,Z5583,Z621,Z621⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R Z6520 u89 89) u119 119),(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,⟨(R u113 Z2515 113),(R Z7429 u85 85),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3735⟩,⟨⟨(R (R Z957 u3 3) u17 17),Z5815,(R (R Z957 u3 3) u17 17),(R (R Z957 u3 3) u17 17)⟩,⟨Z1971,Z6786,Z1971,Z1971⟩,⟨Z2958,Z7539,Z2958,Z2958⟩,Z4799⟩,⟨⟨(R u32 Z1215 32),Z6067,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2164,Z6994,Z2164,Z2164⟩,⟨Z3180,(R Z7653 u85 85),Z3180,Z3180⟩,Z5146⟩⟩⟩,⟨⟨⟨⟨Z184,Z5220,Z184,Z184⟩,⟨Z1314,Z6134,Z1314,Z1314⟩,⟨Z2226,(R Z7032 u119 119),Z2226,Z2226⟩,⟨Z3264,(R Z7696 u89 89),Z3264,Z3264⟩⟩,⟨⟨Z392,Z5479,Z392,Z392⟩,⟨(R u96 Z1549 96),Z6400,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u112 Z2377 112),(R Z7236 u85 85),(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3533,Z7810,Z3533,Z3533⟩⟩,⟨⟨Z678,Z5683,Z678,Z678⟩,⟨Z1845,Z6582,Z1845,Z1845⟩,⟨Z2734,Z7458,Z2734,Z2734⟩,Z3830⟩,⟨⟨Z1036,Z5871,Z1036,Z1036⟩,⟨(R Z2024 u119 119),Z6856,(R Z2024 u119 119),(R Z2024 u119 119)⟩,⟨(R u51 Z3008 51),(R Z7581 u89 89),(R u51 Z3008 51),(R u51 Z3008 51)⟩,Z4855⟩⟩,⟨⟨⟨Z247,Z5269,Z247,Z247⟩,⟨(R u75 Z1394 75),Z6206,(R u75 Z1394 75),(R u75 Z1394 75)⟩,⟨(R u48 Z2259 48),(R Z7103 u119 119),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3335,(R (R Z7723 u89 89) u119 119),Z3335,Z3335⟩⟩,⟨⟨Z472,Z5521,Z472,Z472⟩,⟨(R u96 Z1602 96),(R (R Z6450 u85 85) u89 89),(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u112 Z2430 112),Z7263,(R u112 Z2430 112),(R u112 Z2430 112)⟩,Z3618⟩,⟨⟨(R Z746 u11 11),Z5731,(R Z746 u11 11),(R Z746 u11 11)⟩,⟨(R (R (R Z1897 u5 5) u33 33) u53 53),Z6628,(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R (R Z1897 u5 5) u33 33) u53 53)⟩,⟨(R Z2782 u114 114),Z7486,(R Z2782 u114 114),(R Z2782 u114 114)⟩,Z3877⟩,⟨⟨Z1119,(R Z5986 u89 89),Z1119,Z1119⟩,⟨(R u112 Z2061 112),Z6937,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R Z3078 u52 52),Z7602,(R Z3078 u52 52),(R Z3078 u52 52)⟩,Z4957⟩⟩,⟨⟨⟨Z288,Z5308,Z288,Z288⟩,⟨(R u96 Z1445 96),Z6316,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2310,Z7138,Z2310,Z2310⟩,⟨Z3399,Z7749,Z3399,Z3399⟩⟩,⟨⟨(R u75 (R (R Z560 u67 67) u73 73) 75),Z5561,(R u75 (R (R Z560 u67 67) u73 73) 75),(R u75 (R (R Z560 u67 67) u73 73) 75)⟩,⟨(R u96 Z1650 96),(R Z6497 u89 89),(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2474 112),(R Z7411 u85 85),(R u112 Z2474 112),(R u112 Z2474 112)⟩,Z3670⟩,⟨⟨Z883,Z5788,Z883,Z883⟩,⟨Z1943,(R Z6696 u119 119),Z1943,Z1943⟩,⟨(R Z2865 u52 52),(R Z7520 u89 89),(R Z2865 u52 52),(R Z2865 u52 52)⟩,Z4760⟩,⟨⟨Z1162,Z6044,Z1162,Z1162⟩,⟨(R (R Z2135 u73 73) u97 97),(R Z6975 u85 85),(R (R Z2135 u73 73) u97 97),(R (R Z2135 u73 73) u97 97)⟩,⟨Z3140,(R (R Z7635 u85 85) u89 89),Z3140,Z3140⟩,Z5072⟩⟩,⟨⟨⟨(R u69 Z340 69),Z5441,(R u69 Z340 69),(R u69 Z340 69)⟩,⟨(R (R Z1513 u85 85) u89 89),Z6346,(R (R Z1513 u85 85) u89 89),(R (R Z1513 u85 85) u89 89)⟩,⟨Z2341,Z7206,Z2341,Z2341⟩,⟨Z3488,Z7777,Z3488,Z3488⟩⟩,⟨⟨Z628,Z5597,Z628,Z628⟩,⟨(R (R Z1759 u97 97) u114 114),(R Z6530 u89 89),(R (R Z1759 u97 97) u114 114),(R (R Z1759 u97 97) u114 114)⟩,⟨(R u51 (R u49 Z2588 49) 51),(R Z7435 u89 89),(R u51 (R u49 Z2588 49) 51),(R u51 (R u49 Z2588 49) 51)⟩,Z3759⟩,⟨⟨(R (R (R Z985 u67 67) u81 81) u115 115),Z5833,(R (R (R Z985 u67 67) u81 81) u115 115),(R (R (R Z985 u67 67) u81 81) u115 115)⟩,⟨Z1975,Z6811,Z1975,Z1975⟩,⟨Z2978,(R Z7548 u119 119),Z2978,Z2978⟩,Z4804⟩,⟨⟨(R u32 Z1221 32),Z6076,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2170,Z7001,Z2170,Z2170⟩,⟨Z3189,(R Z7660 u85 85),Z3189,Z3189⟩,Z5163⟩⟩⟩,⟨⟨⟨⟨(R (R Z188 u66 66) u67 67),Z5227,(R (R Z188 u66 66) u67 67),(R (R Z188 u66 66) u67 67)⟩,⟨Z1325,Z6150,Z1325,Z1325⟩,⟨(R u75 Z2230 75),Z7051,(R u75 Z2230 75),(R u75 Z2230 75)⟩,⟨(R u48 (R u32 Z3284 32) 48),(R (R Z7701 u89 89) u119 119),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨Z404,Z5486,Z404,Z404⟩,⟨(R u96 Z1560 96),(R Z6408 u89 89),(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u112 Z2388 112),(R Z7241 u89 89),(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3559,(R Z7828 u119 119),Z3559,Z3559⟩⟩,⟨⟨Z694,Z5701,Z694,Z694⟩,⟨(R u116 Z1850 116),(R Z6587 u119 119),(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨Z2754,(R Z7464 u119 119),Z2754,Z2754⟩,Z3860⟩,⟨⟨(R (R (R Z1067 u5 5) u17 17) u53 53),Z5895,(R (R (R Z1067 u5 5) u17 17) u53 53),(R (R (R Z1067 u5 5) u17 17) u53 53)⟩,⟨(R Z2028 u119 119),Z6868,(R Z2028 u119 119),(R Z2028 u119 119)⟩,⟨(R u51 Z3019 51),(R Z7586 u89 89),(R u51 Z3019 51),(R u51 Z3019 51)⟩,Z4863⟩⟩,⟨⟨⟨Z267,Z5283,Z267,Z267⟩,⟨(R Z1408 u89 89),Z6226,(R Z1408 u89 89),(R Z1408 u89 89)⟩,⟨(R u112 Z2273 112),(R Z7111 u85 85),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3352,(R (R Z7728 u89 89) u119 119),Z3352,Z3352⟩⟩,⟨⟨Z501,Z5531,Z501,Z501⟩,⟨(R u96 Z1606 96),(R Z6460 u85 85),(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u112 Z2435 112),(R Z7274 u119 119),(R u112 Z2435 112),(R u112 Z2435 112)⟩,Z3633⟩,⟨⟨(R u75 Z761 75),Z5745,(R u75 Z761 75),(R u75 Z761 75)⟩,⟨Z1905,(R Z6640 u119 119),Z1905,Z1905⟩,⟨(R u51 Z2792 51),Z7494,(R u51 Z2792 51),(R u51 Z2792 51)⟩,Z3881⟩,⟨⟨Z1138,Z6004,Z1138,Z1138⟩,⟨(R u112 Z2071 112),Z6952,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z3108,(R Z7608 u119 119),Z3108,Z3108⟩,Z5011⟩⟩,⟨⟨⟨Z300,Z5362,Z300,Z300⟩,⟨(R u96 Z1452 96),Z6322,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2315,Z7143,Z2315,Z2315⟩,⟨Z3437,(R Z7759 u119 119),Z3437,Z3437⟩⟩,⟨⟨Z581,Z5568,Z581,Z581⟩,⟨(R u96 Z1654 96),(R Z6502 u89 89),(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2479 112),Z7415,(R u112 Z2479 112),(R u112 Z2479 112)⟩,Z3701⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z5801,(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨Z1950,Z6710,Z1950,Z1950⟩,⟨(R u113 Z2921 113),Z7529,(R u113 Z2921 113),(R u113 Z2921 113)⟩,Z4773⟩,⟨⟨(R Z1195 u85 85),(R Z6054 u85 85),(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨Z2144,(R Z6982 u89 89),Z2144,Z2144⟩,⟨Z3153,(R (R Z7640 u85 85) u89 89),Z3153,Z3153⟩,Z5093⟩⟩,⟨⟨⟨(R Z351 u67 67),Z5455,(R Z351 u67 67),(R Z351 u67 67)⟩,⟨(R (R Z1517 u85 85) u89 89),(R Z6360 u89 89),(R (R Z1517 u85 85) u89 89),(R (R Z1517 u85 85) u89 89)⟩,⟨Z2345,(R Z7215 u85 85),Z2345,Z2345⟩,⟨Z3496,Z7781,Z3496,Z3496⟩⟩,⟨⟨(R u9 Z637 9),Z5624,(R u9 Z637 9),(R u9 Z637 9)⟩,⟨Z1765,Z6544,Z1765,Z1765⟩,⟨(R u116 Z2671 116),(R (R Z7440 u89 89) u119 119),(R u116 Z2671 116),(R u116 Z2671 116)⟩,Z3763⟩,⟨⟨Z992,Z5845,Z992,Z992⟩,⟨Z1988,(R Z6829 u89 89),Z1988,Z1988⟩,⟨Z2985,Z7559,Z2985,Z2985⟩,Z4811⟩,⟨⟨(R u96 Z1236 96),Z6096,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2180,Z7006,Z2180,Z2180⟩,⟨Z3211,(R Z7670 u85 85),Z3211,Z3211⟩,Z5184⟩⟩⟩⟩,⟨⟨⟨⟨⟨Z158,Z5192,Z158,Z158⟩,⟨(R u96 Z1247 96),Z6112,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2188,Z7014,Z2188,Z2188⟩,⟨Z3234,(R Z7687 u85 85),Z3234,Z3234⟩⟩,⟨⟨Z359,Z5463,Z359,Z359⟩,⟨(R u32 Z1531 32),Z6376,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u48 Z2360 48),(R Z7223 u119 119),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3519,Z7794,Z3519,Z3519⟩⟩,⟨⟨(R u69 Z658 69),Z5652,(R u69 Z658 69),(R u69 Z658 69)⟩,⟨(R (R (R Z1815 u67 67) u97 97) u115 115),Z6564,(R (R (R Z1815 u67 67) u97 97) u115 115),(R (R (R Z1815 u67 67) u97 97) u115 115)⟩,⟨(R u116 (R (R Z2676 u114 114) u115 115) 116),Z7446,(R u116 (R (R Z2676 u114 114) u115 115) 116),(R u116 (R (R Z2676 u114 114) u115 115) 116)⟩,Z3823⟩,⟨⟨(R u116 Z1019 116),Z5862,(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨Z1996,(R Z6837 u89 89),Z1996,Z1996⟩,⟨(R Z2996 u114 114),(R Z7569 u85 85),(R Z2996 u114 114),(R Z2996 u114 114)⟩,Z4825⟩⟩,⟨⟨⟨(R u69 (R u65 Z221 65) 69),Z5253,(R u69 (R u65 Z221 65) 69),(R u69 (R u65 Z221 65) 69)⟩,⟨(R Z1354 u89 89),Z6168,(R Z1354 u89 89),(R Z1354 u89 89)⟩,⟨Z2236,(R Z7091 u119 119),Z2236,Z2236⟩,⟨Z3318,(R Z7707 u89 89),Z3318,Z3318⟩⟩,⟨⟨(R u9 (R u1 Z423 1) 9),Z5502,(R u9 (R u1 Z423 1) 9),(R u9 (R u1 Z423 1) 9)⟩,⟨(R u32 Z1577 32),Z6424,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u48 Z2405 48),Z7250,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3578,(R Z7844 u119 119),Z3578,Z3578⟩⟩,⟨⟨Z714,Z5720,Z714,Z714⟩,⟨(R u116 Z1860 116),Z6600,(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨Z2768,Z7472,Z2768,Z2768⟩,Z3868⟩,⟨⟨Z1100,Z5954,Z1100,Z1100⟩,⟨(R u48 Z2039 48),Z6904,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R Z3046 u115 115),(R Z7593 u119 119),(R Z3046 u115 115),(R Z3046 u115 115)⟩,Z4878⟩⟩,⟨⟨⟨(R u69 Z275 69),Z5291,(R u69 Z275 69),(R u69 Z275 69)⟩,⟨(R u32 Z1425 32),(R Z6302 u85 85),(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u112 Z2286 112),(R Z7123 u89 89),(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3382,(R Z7737 u119 119),Z3382,Z3382⟩⟩,⟨⟨(R (R Z509 u66 66) u73 73),Z5540,(R (R Z509 u66 66) u73 73),(R (R Z509 u66 66) u73 73)⟩,⟨(R u32 Z1636 32),(R (R Z6480 u85 85) u119 119),(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u48 Z2458 48),Z7292,(R u48 Z2458 48),(R u48 Z2458 48)⟩,Z3654⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5751,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u69 Z1913 69),(R Z6676 u119 119),(R u69 Z1913 69),(R u69 Z1913 69)⟩,⟨Z2797,(R Z7512 u89 89),Z2797,Z2797⟩,Z4750⟩,⟨⟨(R Z1145 u85 85),Z6022,(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨(R (R Z2104 u33 33) u57 57),Z6962,(R (R Z2104 u33 33) u57 57),(R (R Z2104 u33 33) u57 57)⟩,⟨(R (R Z3130 u53 53) u57 57),Z7616,(R (R Z3130 u53 53) u57 57),(R (R Z3130 u53 53) u57 57)⟩,Z5058⟩⟩,⟨⟨⟨(R (R Z321 u3 3) u5 5),Z5417,(R (R Z321 u3 3) u5 5),(R (R Z321 u3 3) u5 5)⟩,⟨Z1480,(R Z6333 u119 119),Z1480,Z1480⟩,⟨Z2328,(R Z7168 u119 119),Z2328,Z2328⟩,⟨Z3456,Z7766,Z3456,Z3456⟩⟩,⟨⟨Z617,Z5579,Z617,Z617⟩,⟨Z1712,(R Z6516 u89 89),Z1712,Z1712⟩,⟨(R u112 Z2484 112),(R (R Z7423 u85 85) u89 89),(R u112 Z2484 112),(R u112 Z2484 112)⟩,Z3715⟩,⟨⟨Z936,Z5812,Z936,Z936⟩,⟨Z1967,Z6751,Z1967,Z1967⟩,⟨(R u113 Z2936 113),Z7536,(R u113 Z2936 113),(R u113 Z2936 113)⟩,Z4782⟩,⟨⟨(R u32 Z1206 32),Z6064,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨Z2158,(R (R Z6988 u89 89) u119 119),Z2158,Z2158⟩,⟨Z3158,(R (R Z7648 u85 85) u119 119),Z3158,Z3158⟩,Z5137⟩⟩⟩,⟨⟨⟨⟨(R (R Z163 u2 2) u3 3),Z5214,(R (R Z163 u2 2) u3 3),(R (R Z163 u2 2) u3 3)⟩,⟨Z1307,(R Z6126 u89 89),Z1307,Z1307⟩,⟨Z2217,Z7020,Z2217,Z2217⟩,⟨Z3260,(R Z7692 u89 89),Z3260,Z3260⟩⟩,⟨⟨Z379,Z5476,Z379,Z379⟩,⟨(R u32 Z1535 32),Z6392,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u48 Z2364 48),(R Z7231 u85 85),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3525,Z7800,Z3525,Z3525⟩⟩,⟨⟨Z671,Z5671,Z671,Z671⟩,⟨Z1833,Z6573,Z1833,Z1833⟩,⟨(R u113 Z2712 113),Z7454,(R u113 Z2712 113),(R u113 Z2712 113)⟩,Z3827⟩,⟨⟨(R u116 Z1025 116),Z5867,(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨Z2014,Z6849,Z2014,Z2014⟩,⟨(R u51 Z3004 51),(R Z7578 u89 89),(R u51 Z3004 51),(R u51 Z3004 51)⟩,Z4851⟩⟩,⟨⟨⟨(R u69 (R u65 Z233 65) 69),Z5264,(R u69 (R u65 Z233 65) 69),(R u69 (R u65 Z233 65) 69)⟩,⟨Z1360,(R Z6190 u89 89),Z1360,Z1360⟩,⟨(R u48 Z2253 48),Z7099,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3328,(R (R Z7714 u89 89) u119 119),Z3328,Z3328⟩⟩,⟨⟨(R u9 Z460 9),Z5514,(R u9 Z460 9),(R u9 Z460 9)⟩,⟨(R u32 Z1582 32),Z6440,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u48 Z2411 48),Z7260,(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z3615⟩,⟨⟨Z738,Z5727,Z738,Z738⟩,⟨Z1873,(R Z6616 u119 119),Z1873,Z1873⟩,⟨Z2776,(R Z7483 u119 119),Z2776,Z2776⟩,Z3874⟩,⟨⟨Z1105,Z5970,Z1105,Z1105⟩,⟨(R u48 Z2048 48),Z6910,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R Z3051 u115 115),Z7598,(R Z3051 u115 115),(R Z3051 u115 115)⟩,Z4903⟩⟩,⟨⟨⟨(R u69 Z282 69),Z5304,(R u69 Z282 69),(R u69 Z282 69)⟩,⟨(R u32 Z1432 32),Z6310,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2303,Z7130,Z2303,Z2303⟩,⟨Z3394,Z7741,Z3394,Z3394⟩⟩,⟨⟨(R u75 Z548 75),Z5557,(R u75 Z548 75),(R u75 Z548 75)⟩,⟨(R u96 Z1646 96),(R Z6492 u85 85),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u48 Z2471 48),(R Z7407 u119 119),(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3665⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5767,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1931,(R Z6692 u119 119),Z1931,Z1931⟩,⟨(R Z2811 u53 53),(R Z7517 u89 89),(R Z2811 u53 53),(R Z2811 u53 53)⟩,Z4757⟩,⟨⟨Z1149,Z6032,Z1149,Z1149⟩,⟨(R (R Z2131 u73 73) u97 97),Z6969,(R (R Z2131 u73 73) u97 97),(R (R Z2131 u73 73) u97 97)⟩,⟨Z3137,(R Z7629 u119 119),Z3137,Z3137⟩,Z5068⟩⟩,⟨⟨⟨(R u69 Z329 69),Z5429,(R u69 Z329 69),(R u69 Z329 69)⟩,⟨Z1485,Z6338,Z1485,Z1485⟩,⟨Z2338,(R Z7198 u119 119),Z2338,Z2338⟩,⟨Z3463,Z7773,Z3463,Z3463⟩⟩,⟨⟨Z622,Z5584,Z622,Z622⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),(R Z6524 u89 89),(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,⟨(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114) u115 115),(R (R Z7430 u85 85) u119 119),(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114) u115 115),(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114) u115 115)⟩,Z3741⟩,⟨⟨Z967,Z5816,Z967,Z967⟩,⟨Z1972,(R Z6806 u85 85),Z1972,Z1972⟩,⟨Z2959,(R Z7542 u119 119),Z2959,Z2959⟩,Z4800⟩,⟨⟨(R u32 Z1216 32),Z6068,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z2167,Z6996,Z2167,Z2167⟩,⟨Z3181,(R (R Z7656 u85 85) u119 119),Z3181,Z3181⟩,Z5147⟩⟩⟩,⟨⟨⟨⟨Z185,Z5221,Z185,Z185⟩,⟨Z1315,Z6136,Z1315,Z1315⟩,⟨Z2227,Z7040,Z2227,Z2227⟩,⟨(R u48 (R u32 Z3274 32) 48),(R Z7697 u89 89),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨Z398,Z5480,Z398,Z398⟩,⟨(R u96 Z1556 96),(R Z6402 u85 85),(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u112 Z2378 112),(R Z7238 u89 89),(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3540,(R Z7813 u119 119),Z3540,Z3540⟩⟩,⟨⟨Z679,Z5686,Z679,Z679⟩,⟨Z1846,Z6584,Z1846,Z1846⟩,⟨Z2748,Z7459,Z2748,Z2748⟩,Z3831⟩,⟨⟨Z1044,Z5872,Z1044,Z1044⟩,⟨Z2025,Z6864,Z2025,Z2025⟩,⟨Z3009,(R Z7583 u89 89),Z3009,Z3009⟩,Z4857⟩⟩,⟨⟨⟨Z261,Z5272,Z261,Z261⟩,⟨(R u75 Z1403 75),Z6216,(R u75 Z1403 75),(R u75 Z1403 75)⟩,⟨(R u48 Z2260 48),Z7105,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3337,(R Z7725 u89 89),Z3337,Z3337⟩⟩,⟨⟨Z475,Z5526,Z475,Z475⟩,⟨(R u96 Z1603 96),(R (R Z6452 u85 85) u89 89),(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u112 Z2431 112),Z7264,(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3619⟩,⟨⟨(R Z747 u11 11),Z5733,(R Z747 u11 11),(R Z747 u11 11)⟩,⟨Z1899,Z6634,Z1899,Z1899⟩,⟨(R Z2783 u114 114),Z7488,(R Z2783 u114 114),(R Z2783 u114 114)⟩,Z3878⟩,⟨⟨Z1121,Z5992,Z1121,Z1121⟩,⟨(R u112 Z2064 112),(R Z6942 u119 119),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R u116 Z3080 116),Z7603,(R u116 Z3080 116),(R u116 Z3080 116)⟩,Z5001⟩⟩,⟨⟨⟨Z289,Z5309,Z289,Z289⟩,⟨(R u96 Z1446 96),Z6318,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2312,Z7140,Z2312,Z2312⟩,⟨Z3432,(R Z7750 u119 119),Z3432,Z3432⟩⟩,⟨⟨(R u75 (R (R Z562 u67 67) u73 73) 75),Z5562,(R u75 (R (R Z562 u67 67) u73 73) 75),(R u75 (R (R Z562 u67 67) u73 73) 75)⟩,⟨(R u96 Z1651 96),(R Z6498 u89 89),(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2475 112),(R Z7412 u89 89),(R u112 Z2475 112),(R u112 Z2475 112)⟩,Z3672⟩,⟨⟨(R (R Z904 u2 2) u17 17),Z5792,(R (R Z904 u2 2) u17 17),(R (R Z904 u2 2) u17 17)⟩,⟨Z1945,(R Z6700 u119 119),Z1945,Z1945⟩,⟨(R Z2866 u52 52),Z7522,(R Z2866 u52 52),(R Z2866 u52 52)⟩,Z4763⟩,⟨⟨Z1164,Z6046,Z1164,Z1164⟩,⟨Z2136,(R (R Z6978 u85 85) u119 119),Z2136,Z2136⟩,⟨Z3145,(R (R Z7636 u85 85) u89 89),Z3145,Z3145⟩,Z5083⟩⟩,⟨⟨⟨(R u69 Z341 69),Z5442,(R u69 Z341 69),(R u69 Z341 69)⟩,⟨(R (R Z1514 u85 85) u89 89),Z6348,(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,⟨Z2342,Z7208,Z2342,Z2342⟩,⟨Z3489,(R Z7778 u119 119),Z3489,Z3489⟩⟩,⟨⟨(R u9 Z630 9),Z5603,(R u9 Z630 9),(R u9 Z630 9)⟩,⟨(R (R (R Z1761 u66 66) u97 97) u114 114),(R Z6532 u89 89),(R (R (R Z1761 u66 66) u97 97) u114 114),(R (R (R Z1761 u66 66) u97 97) u114 114)⟩,⟨(R u51 (R u49 Z2589 49) 51),(R Z7436 u89 89),(R u51 (R u49 Z2589 49) 51),(R u51 (R u49 Z2589 49) 51)⟩,Z3760⟩,⟨⟨(R (R (R Z986 u67 67) u81 81) u115 115),Z5834,(R (R (R Z986 u67 67) u81 81) u115 115),(R (R (R Z986 u67 67) u81 81) u115 115)⟩,⟨Z1976,Z6816,Z1976,Z1976⟩,⟨Z2979,Z7550,Z2979,Z2979⟩,Z4805⟩,⟨⟨(R u96 Z1229 96),Z6084,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2171,Z7002,Z2171,Z2171⟩,⟨Z3207,(R (R Z7663 u85 85) u119 119),Z3207,Z3207⟩,Z5164⟩⟩⟩,⟨⟨⟨⟨(R (R Z189 u66 66) u67 67),Z5231,(R (R Z189 u66 66) u67 67),(R (R Z189 u66 66) u67 67)⟩,⟨Z1327,Z6152,Z1327,Z1327⟩,⟨(R u75 Z2231 75),Z7069,(R u75 Z2231 75),(R u75 Z2231 75)⟩,⟨(R u112 (R u96 Z3300 96) 112),(R Z7702 u89 89),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨Z405,Z5487,Z405,Z405⟩,⟨(R u32 Z1573 32),Z6412,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u112 Z2389 112),(R (R Z7244 u89 89) u119 119),(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3560,(R Z7829 u119 119),Z3560,Z3560⟩⟩,⟨⟨Z695,Z5704,Z695,Z695⟩,⟨(R u116 Z1852 116),(R Z6588 u119 119),(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨(R (R Z2757 u50 50) u53 53),Z7466,(R (R Z2757 u50 50) u53 53),(R (R Z2757 u50 50) u53 53)⟩,Z3861⟩,⟨⟨(R (R (R Z1068 u5 5) u17 17) u53 53),Z5934,(R (R (R Z1068 u5 5) u17 17) u53 53),(R (R (R Z1068 u5 5) u17 17) u53 53)⟩,⟨(R Z2029 u119 119),(R Z6879 u119 119),(R Z2029 u119 119),(R Z2029 u119 119)⟩,⟨Z3031,(R Z7587 u89 89),Z3031,Z3031⟩,Z4867⟩⟩,⟨⟨⟨(R (R Z268 u2 2) u5 5),Z5284,(R (R Z268 u2 2) u5 5),(R (R Z268 u2 2) u5 5)⟩,⟨(R u32 Z1418 32),Z6294,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨(R u112 Z2274 112),(R Z7118 u89 89),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3359,(R (R Z7729 u89 89) u119 119),Z3359,Z3359⟩⟩,⟨⟨Z504,Z5534,Z504,Z504⟩,⟨(R u96 Z1607 96),(R Z6464 u85 85),(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u112 Z2436 112),Z7276,(R u112 Z2436 112),(R u112 Z2436 112)⟩,Z3635⟩,⟨⟨(R u75 Z763 75),Z5746,(R u75 Z763 75),(R u75 Z763 75)⟩,⟨(R u69 Z1906 69),Z6644,(R u69 Z1906 69),(R u69 Z1906 69)⟩,⟨(R u51 Z2793 51),(R Z7497 u119 119),(R u51 Z2793 51),(R u51 Z2793 51)⟩,Z3884⟩,⟨⟨Z1140,Z6012,Z1140,Z1140⟩,⟨(R u112 Z2074 112),Z6956,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z3109,Z7610,Z3109,Z3109⟩,Z5028⟩⟩,⟨⟨⟨Z308,Z5368,Z308,Z308⟩,⟨(R u96 Z1456 96),Z6323,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2318,Z7144,Z2318,Z2318⟩,⟨Z3451,Z7761,Z3451,Z3451⟩⟩,⟨⟨(R Z588 u11 11),Z5569,(R Z588 u11 11),(R Z588 u11 11)⟩,⟨(R u96 Z1655 96),(R Z6504 u89 89),(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2480 112),Z7416,(R u112 Z2480 112),(R u112 Z2480 112)⟩,Z3703⟩,⟨⟨Z920,Z5805,Z920,Z920⟩,⟨Z1955,Z6712,Z1955,Z1955⟩,⟨(R u113 Z2924 113),Z7531,(R u113 Z2924 113),(R u113 Z2924 113)⟩,Z4774⟩,⟨⟨(R (R Z1196 u85 85) u119 119),(R Z6056 u85 85),(R (R Z1196 u85 85) u119 119),(R (R Z1196 u85 85) u119 119)⟩,⟨Z2145,(R Z6983 u89 89),Z2145,Z2145⟩,⟨Z3154,(R (R Z7641 u85 85) u89 89),Z3154,Z3154⟩,Z5100⟩⟩,⟨⟨⟨Z353,Z5456,Z353,Z353⟩,⟨(R (R Z1518 u85 85) u89 89),Z6364,(R (R Z1518 u85 85) u89 89),(R (R Z1518 u85 85) u89 89)⟩,⟨(R u48 Z2349 48),(R Z7216 u89 89),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3500,(R Z7787 u119 119),Z3500,Z3500⟩⟩,⟨⟨(R u69 Z646 69),Z5636,(R u69 Z646 69),(R u69 Z646 69)⟩,⟨(R (R Z1787 u3 3) u33 33),Z6552,(R (R Z1787 u3 3) u33 33),(R (R Z1787 u3 3) u33 33)⟩,⟨(R u116 Z2672 116),(R Z7441 u89 89),(R u116 Z2672 116),(R u116 Z2672 116)⟩,Z3764⟩,⟨⟨(R Z1014 u52 52),Z5849,(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨Z1989,(R Z6830 u89 89),Z1989,Z1989⟩,⟨Z2988,(R Z7562 u119 119),Z2988,Z2988⟩,Z4812⟩,⟨⟨(R u96 Z1238 96),Z6100,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2182,Z7007,Z2182,Z2182⟩,⟨Z3222,(R Z7671 u85 85),Z3222,Z3222⟩,Z5185⟩⟩⟩⟩,⟨⟨⟨⟨⟨Z159,Z5203,Z159,Z159⟩,⟨(R u9 Z1257 9),Z6116,(R u9 Z1257 9),(R u9 Z1257 9)⟩,⟨Z2189,Z7017,Z2189,Z2189⟩,⟨Z3236,(R Z7688 u89 89),Z3236,Z3236⟩⟩,⟨⟨Z360,Z5464,Z360,Z360⟩,⟨(R u32 Z1532 32),Z6384,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u48 Z2361 48),Z7225,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3521,Z7796,Z3521,Z3521⟩⟩,⟨⟨(R u69 Z659 69),Z5658,(R u69 Z659 69),(R u69 Z659 69)⟩,⟨(R (R (R Z1817 u67 67) u97 97) u115 115),Z6568,(R (R (R Z1817 u67 67) u97 97) u115 115),(R (R (R Z1817 u67 67) u97 97) u115 115)⟩,⟨(R u116 (R (R Z2677 u114 114) u115 115) 116),(R Z7449 u119 119),(R u116 (R (R Z2677 u114 114) u115 115) 116),(R u116 (R (R Z2677 u114 114) u115 115) 116)⟩,Z3824⟩,⟨⟨Z1021,Z5864,Z1021,Z1021⟩,⟨Z1997,Z6841,Z1997,Z1997⟩,⟨(R Z2997 u114 114),(R Z7571 u85 85),(R Z2997 u114 114),(R Z2997 u114 114)⟩,Z4827⟩⟩,⟨⟨⟨(R u69 (R u65 Z225 65) 69),Z5257,(R u69 (R u65 Z225 65) 69),(R u69 (R u65 Z225 65) 69)⟩,⟨(R Z1355 u89 89),Z6174,(R Z1355 u89 89),(R Z1355 u89 89)⟩,⟨(R u48 Z2243 48),(R Z7096 u89 89),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3320,(R (R Z7708 u89 89) u119 119),Z3320,Z3320⟩⟩,⟨⟨(R u9 (R u1 Z424 1) 9),Z5505,(R u9 (R u1 Z424 1) 9),(R u9 (R u1 Z424 1) 9)⟩,⟨(R u32 Z1578 32),Z6432,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u48 Z2407 48),Z7255,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3589,(R Z7849 u119 119),Z3589,Z3589⟩⟩,⟨⟨Z720,Z5721,Z720,Z720⟩,⟨(R u116 Z1863 116),Z6602,(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨Z2770,Z7473,Z2770,Z2770⟩,Z3870⟩,⟨⟨Z1101,Z5956,Z1101,Z1101⟩,⟨(R u48 Z2044 48),(R Z6905 u85 85),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R Z3047 u115 115),Z7595,(R Z3047 u115 115),(R Z3047 u115 115)⟩,Z4888⟩⟩,⟨⟨⟨(R u69 Z276 69),Z5293,(R u69 Z276 69),(R u69 Z276 69)⟩,⟨(R u32 Z1426 32),(R Z6304 u85 85),(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u112 Z2287 112),(R (R Z7124 u89 89) u119 119),(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3384,Z7738,Z3384,Z3384⟩⟩,⟨⟨(R (R Z510 u66 66) u73 73),Z5541,(R (R Z510 u66 66) u73 73),(R (R Z510 u66 66) u73 73)⟩,⟨(R u32 Z1642 32),(R Z6484 u85 85),(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2461 48),(R Z7400 u89 89),(R u48 Z2461 48),(R u48 Z2461 48)⟩,Z3660⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5752,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1924,Z6680,Z1924,Z1924⟩,⟨(R u51 Z2804 51),(R Z7513 u89 89),(R u51 Z2804 51),(R u51 Z2804 51)⟩,Z4751⟩,⟨⟨(R Z1146 u85 85),Z6024,(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨Z2110,Z6964,Z2110,Z2110⟩,⟨(R (R Z3131 u53 53) u57 57),Z7617,(R (R Z3131 u53 53) u57 57),(R (R Z3131 u53 53) u57 57)⟩,Z5062⟩⟩,⟨⟨⟨(R (R Z322 u3 3) u5 5),Z5422,(R (R Z322 u3 3) u5 5),(R (R Z322 u3 3) u5 5)⟩,⟨Z1482,(R Z6334 u119 119),Z1482,Z1482⟩,⟨Z2332,(R Z7191 u89 89),Z2332,Z2332⟩,⟨Z3458,Z7768,Z3458,Z3458⟩⟩,⟨⟨Z618,Z5580,Z618,Z618⟩,⟨Z1723,(R (R Z6517 u89 89) u119 119),Z1723,Z1723⟩,⟨(R u112 Z2485 112),(R Z7425 u85 85),(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3716⟩,⟨⟨Z941,Z5813,Z941,Z941⟩,⟨Z1968,Z6755,Z1968,Z1968⟩,⟨(R Z2942 u89 89),Z7537,(R Z2942 u89 89),(R Z2942 u89 89)⟩,Z4783⟩,⟨⟨(R u32 Z1209 32),Z6065,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z2159,(R Z6990 u89 89),Z2159,Z2159⟩,⟨Z3163,(R Z7650 u85 85),Z3163,Z3163⟩,Z5139⟩⟩⟩,⟨⟨⟨⟨(R (R Z164 u2 2) u3 3),Z5217,(R (R Z164 u2 2) u3 3),(R (R Z164 u2 2) u3 3)⟩,⟨Z1311,(R Z6128 u89 89),Z1311,Z1311⟩,⟨Z2223,Z7028,Z2223,Z2223⟩,⟨(R Z3261 u119 119),(R (R Z7693 u89 89) u119 119),(R Z3261 u119 119),(R Z3261 u119 119)⟩⟩,⟨⟨Z380,Z5477,Z380,Z380⟩,⟨(R u96 Z1546 96),Z6396,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u112 Z2375 112),(R Z7233 u85 85),(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3528,Z7801,Z3528,Z3528⟩⟩,⟨⟨Z676,Z5678,Z676,Z676⟩,⟨(R Z1843 u52 52),Z6574,(R Z1843 u52 52),(R Z1843 u52 52)⟩,⟨(R u113 Z2713 113),Z7456,(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3828⟩,⟨⟨(R u116 Z1030 116),Z5868,(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨Z2016,(R Z6852 u119 119),Z2016,Z2016⟩,⟨Z3005,(R Z7579 u89 89),Z3005,Z3005⟩,Z4852⟩⟩,⟨⟨⟨(R u69 (R u65 Z238 65) 69),Z5266,(R u69 (R u65 Z238 65) 69),(R u69 (R u65 Z238 65) 69)⟩,⟨Z1375,Z6198,Z1375,Z1375⟩,⟨(R u48 Z2254 48),Z7100,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3331,(R Z7716 u89 89),Z3331,Z3331⟩⟩,⟨⟨(R u9 Z469 9),Z5518,(R u9 Z469 9),(R u9 Z469 9)⟩,⟨(R u96 Z1599 96),Z6444,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u112 Z2428 112),(R Z7261 u119 119),(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3616⟩,⟨⟨Z739,Z5728,Z739,Z739⟩,⟨(R (R (R Z1894 u5 5) u33 33) u53 53),Z6620,(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R (R Z1894 u5 5) u33 33) u53 53)⟩,⟨Z2780,(R Z7484 u119 119),Z2780,Z2780⟩,Z3875⟩,⟨⟨Z1114,Z5972,Z1114,Z1114⟩,⟨(R u48 Z2050 48),Z6912,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z3075,Z7600,Z3075,Z3075⟩,Z4916⟩⟩,⟨⟨⟨(R u69 Z283 69),Z5305,(R u69 Z283 69),(R u69 Z283 69)⟩,⟨(R u96 Z1440 96),Z6312,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2306,Z7136,Z2306,Z2306⟩,⟨Z3395,(R Z7744 u119 119),Z3395,Z3395⟩⟩,⟨⟨(R u75 Z557 75),Z5558,(R u75 Z557 75),(R u75 Z557 75)⟩,⟨(R u96 Z1647 96),(R Z6494 u89 89),(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 Z2472 112),Z7409,(R u112 Z2472 112),(R u112 Z2472 112)⟩,Z3666⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5785,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1932,(R Z6693 u119 119),Z1932,Z1932⟩,⟨Z2843,(R (R Z7518 u89 89) u119 119),Z2843,Z2843⟩,Z4758⟩,⟨⟨Z1160,Z6036,Z1160,Z1160⟩,⟨(R (R Z2133 u73 73) u97 97),(R (R Z6971 u85 85) u89 89),(R (R Z2133 u73 73) u97 97),(R (R Z2133 u73 73) u97 97)⟩,⟨Z3138,(R (R Z7633 u85 85) u89 89),Z3138,Z3138⟩,Z5069⟩⟩,⟨⟨⟨(R u69 Z330 69),Z5430,(R u69 Z330 69),(R u69 Z330 69)⟩,⟨Z1486,Z6340,Z1486,Z1486⟩,⟨Z2339,Z7200,Z2339,Z2339⟩,⟨Z3465,Z7774,Z3465,Z3465⟩⟩,⟨⟨(R u9 Z624 9),Z5585,(R u9 Z624 9),(R u9 Z624 9)⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),(R Z6526 u89 89),(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,⟨(R u51 (R u49 Z2586 49) 51),(R Z7432 u85 85),(R u51 (R u49 Z2586 49) 51),(R u51 (R u49 Z2586 49) 51)⟩,Z3756⟩,⟨⟨(R (R Z983 u67 67) u81 81),Z5830,(R (R Z983 u67 67) u81 81),(R (R Z983 u67 67) u81 81)⟩,⟨Z1973,Z6808,Z1973,Z1973⟩,⟨Z2962,Z7544,Z2962,Z2962⟩,Z4802⟩,⟨⟨(R u32 Z1218 32),Z6072,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2168,Z6999,Z2168,Z2168⟩,⟨Z3182,(R Z7658 u85 85),Z3182,Z3182⟩,Z5160⟩⟩⟩,⟨⟨⟨⟨Z186,Z5224,Z186,Z186⟩,⟨Z1316,Z6140,Z1316,Z1316⟩,⟨(R u75 Z2228 75),Z7044,(R u75 Z2228 75),(R u75 Z2228 75)⟩,⟨(R u48 (R u32 Z3280 32) 48),(R Z7698 u89 89),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨Z401,Z5483,Z401,Z401⟩,⟨(R u96 Z1557 96),(R Z6404 u85 85),(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u112 Z2385 112),(R Z7239 u89 89),(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3553,(R Z7823 u119 119),Z3553,Z3553⟩⟩,⟨⟨Z680,Z5692,Z680,Z680⟩,⟨(R u116 Z1847 116),(R Z6585 u119 119),(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨Z2749,Z7460,Z2749,Z2749⟩,Z3854⟩,⟨⟨(R (R Z1064 u17 17) u53 53),Z5879,(R (R Z1064 u17 17) u53 53),(R (R Z1064 u17 17) u53 53)⟩,⟨(R Z2026 u119 119),(R Z6865 u119 119),(R Z2026 u119 119),(R Z2026 u119 119)⟩,⟨(R u51 Z3017 51),(R (R Z7584 u89 89) u119 119),(R u51 Z3017 51),(R u51 Z3017 51)⟩,Z4858⟩⟩,⟨⟨⟨Z262,Z5280,Z262,Z262⟩,⟨(R u75 Z1405 75),(R Z6220 u119 119),(R u75 Z1405 75),(R u75 Z1405 75)⟩,⟨(R u48 Z2261 48),(R (R Z7107 u85 85) u89 89),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3339,(R Z7726 u89 89),Z3339,Z3339⟩⟩,⟨⟨Z497,Z5528,Z497,Z497⟩,⟨(R u96 Z1604 96),(R Z6456 u85 85),(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u112 Z2432 112),Z7265,(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3620⟩,⟨⟨Z748,Z5743,Z748,Z748⟩,⟨Z1900,Z6636,Z1900,Z1900⟩,⟨(R Z2785 u114 114),(R Z7490 u89 89),(R Z2785 u114 114),(R Z2785 u114 114)⟩,Z3879⟩,⟨⟨Z1133,Z5994,Z1133,Z1133⟩,⟨(R u112 Z2065 112),Z6944,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z3101,Z7604,Z3101,Z3101⟩,Z5007⟩⟩,⟨⟨⟨Z293,Z5311,Z293,Z293⟩,⟨(R u96 Z1450 96),Z6320,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2313,(R Z7141 u119 119),Z2313,Z2313⟩,⟨Z3433,Z7752,Z3433,Z3433⟩⟩,⟨⟨(R u75 (R (R Z564 u67 67) u73 73) 75),Z5564,(R u75 (R (R Z564 u67 67) u73 73) 75),(R u75 (R (R Z564 u67 67) u73 73) 75)⟩,⟨(R u96 Z1652 96),(R Z6499 u89 89),(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2476 112),Z7413,(R u112 Z2476 112),(R u112 Z2476 112)⟩,Z3677⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z5794,(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨Z1946,Z6704,Z1946,Z1946⟩,⟨(R u116 Z2885 116),Z7524,(R u116 Z2885 116),(R u116 Z2885 116)⟩,Z4767⟩,⟨⟨Z1167,Z6048,Z1167,Z1167⟩,⟨Z2138,(R Z6979 u85 85),Z2138,Z2138⟩,⟨Z3151,(R (R Z7638 u85 85) u89 89),Z3151,Z3151⟩,Z5091⟩⟩,⟨⟨⟨(R u69 Z342 69),Z5453,(R u69 Z342 69),(R u69 Z342 69)⟩,⟨(R Z1515 u89 89),(R Z6356 u85 85),(R Z1515 u89 89),(R Z1515 u89 89)⟩,⟨Z2343,Z7210,Z2343,Z2343⟩,⟨Z3491,Z7779,Z3491,Z3491⟩⟩,⟨⟨(R u9 Z631 9),Z5606,(R u9 Z631 9),(R u9 Z631 9)⟩,⟨(R (R (R Z1762 u66 66) u97 97) u114 114),Z6536,(R (R (R Z1762 u66 66) u97 97) u114 114),(R (R (R Z1762 u66 66) u97 97) u114 114)⟩,⟨(R u51 (R u49 Z2590 49) 51),(R Z7437 u89 89),(R u51 (R u49 Z2590 49) 51),(R u51 (R u49 Z2590 49) 51)⟩,Z3761⟩,⟨⟨(R (R (R Z988 u67 67) u81 81) u115 115),Z5836,(R (R (R Z988 u67 67) u81 81) u115 115),(R (R (R Z988 u67 67) u81 81) u115 115)⟩,⟨Z1977,(R Z6822 u85 85),Z1977,Z1977⟩,⟨Z2982,Z7551,Z2982,Z2982⟩,Z4806⟩,⟨⟨(R u96 Z1232 96),(R Z6088 u119 119),(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2172,Z7004,Z2172,Z2172⟩,⟨Z3208,(R Z7665 u85 85),Z3208,Z3208⟩,Z5171⟩⟩⟩,⟨⟨⟨⟨(R (R Z190 u66 66) u67 67),Z5233,(R (R Z190 u66 66) u67 67),(R (R Z190 u66 66) u67 67)⟩,⟨Z1333,(R Z6156 u119 119),Z1333,Z1333⟩,⟨Z2232,Z7073,Z2232,Z2232⟩,⟨(R u112 (R u96 Z3306 96) 112),(R Z7703 u89 89),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨(R u9 (R u1 Z411 1) 9),Z5493,(R u9 (R u1 Z411 1) 9),(R u9 (R u1 Z411 1) 9)⟩,⟨(R u32 Z1574 32),Z6416,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u48 Z2402 48),(R Z7246 u89 89),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3564,Z7830,Z3564,Z3564⟩⟩,⟨⟨Z697,Z5706,Z697,Z697⟩,⟨(R u116 Z1854 116),Z6592,(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R (R Z2759 u50 50) u53 53),Z7469,(R (R Z2759 u50 50) u53 53),(R (R Z2759 u50 50) u53 53)⟩,Z3862⟩,⟨⟨Z1095,(R Z5938 u119 119),Z1095,Z1095⟩,⟨(R u48 Z2032 48),Z6892,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z3032,Z7588,Z3032,Z3032⟩,Z4868⟩⟩,⟨⟨⟨(R (R Z269 u2 2) u5 5),Z5287,(R (R Z269 u2 2) u5 5),(R (R Z269 u2 2) u5 5)⟩,⟨(R u32 Z1419 32),Z6296,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u112 Z2279 112),(R Z7119 u89 89),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3372,(R Z7732 u89 89),Z3372,Z3372⟩⟩,⟨⟨(R (R Z506 u66 66) u73 73),Z5537,(R (R Z506 u66 66) u73 73),(R (R Z506 u66 66) u73 73)⟩,⟨(R u32 Z1628 32),(R Z6466 u85 85),(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨Z2453,Z7277,Z2453,Z2453⟩,Z3639⟩,⟨⟨Z774,Z5748,Z774,Z774⟩,⟨(R u69 Z1907 69),Z6646,(R u69 Z1907 69),(R u69 Z1907 69)⟩,⟨(R u51 Z2794 51),(R (R Z7501 u85 85) u89 89),(R u51 Z2794 51),(R u51 Z2794 51)⟩,Z3886⟩,⟨⟨(R Z1142 u85 85),(R Z6014 u119 119),(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨(R u112 Z2076 112),(R Z6959 u85 85),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z3115,Z7613,Z3115,Z3115⟩,Z5053⟩⟩,⟨⟨⟨Z309,Z5372,Z309,Z309⟩,⟨(R u96 Z1457 96),Z6324,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2319,Z7145,Z2319,Z2319⟩,⟨Z3452,Z7762,Z3452,Z3452⟩⟩,⟨⟨(R Z590 u11 11),Z5571,(R Z590 u11 11),(R Z590 u11 11)⟩,⟨(R u96 Z1656 96),(R Z6506 u89 89),(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u112 Z2481 112),Z7418,(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3708⟩,⟨⟨(R (R (R Z932 u66 66) u81 81) u114 114),Z5807,(R (R (R Z932 u66 66) u81 81) u114 114),(R (R (R Z932 u66 66) u81 81) u114 114)⟩,⟨Z1956,Z6718,Z1956,Z1956⟩,⟨(R u113 Z2927 113),Z7532,(R u113 Z2927 113),(R u113 Z2927 113)⟩,Z4775⟩,⟨⟨(R (R Z1198 u85 85) u119 119),(R Z6058 u89 89),(R (R Z1198 u85 85) u119 119),(R (R Z1198 u85 85) u119 119)⟩,⟨Z2150,(R Z6984 u89 89),Z2150,Z2150⟩,⟨Z3155,(R (R Z7642 u85 85) u89 89),Z3155,Z3155⟩,Z5101⟩⟩,⟨⟨⟨Z354,Z5459,Z354,Z354⟩,⟨(R u32 Z1521 32),Z6366,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u48 Z2350 48),Z7217,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3510,(R Z7791 u119 119),Z3510,Z3510⟩⟩,⟨⟨Z647,Z5645,Z647,Z647⟩,⟨Z1796,(R Z6554 u119 119),Z1796,Z1796⟩,⟨(R u116 Z2673 116),(R Z7442 u89 89),(R u116 Z2673 116),(R u116 Z2673 116)⟩,Z3810⟩,⟨⟨(R Z1015 u52 52),Z5852,(R Z1015 u52 52),(R Z1015 u52 52)⟩,⟨Z1990,(R Z6831 u89 89),Z1990,Z1990⟩,⟨Z2991,(R Z7563 u119 119),Z2991,Z2991⟩,Z4816⟩,⟨⟨(R u96 Z1241 96),Z6102,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2183,Z7008,Z2183,Z2183⟩,⟨Z3225,(R Z7679 u85 85),Z3225,Z3225⟩,Z5186⟩⟩⟩⟩,⟨⟨⟨⟨⟨Z160,Z5211,Z160,Z160⟩,⟨(R u9 Z1260 9),Z6120,(R u9 Z1260 9),(R u9 Z1260 9)⟩,⟨Z2203,(R Z7018 u119 119),Z2203,Z2203⟩,⟨(R Z3258 u119 119),(R Z7689 u89 89),(R Z3258 u119 119),(R Z3258 u119 119)⟩⟩,⟨⟨Z377,Z5473,Z377,Z377⟩,⟨(R u32 Z1533 32),(R Z6386 u119 119),(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u48 Z2362 48),(R (R Z7227 u85 85) u89 89),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3522,Z7798,Z3522,Z3522⟩⟩,⟨⟨(R u69 Z664 69),Z5661,(R u69 Z664 69),(R u69 Z664 69)⟩,⟨Z1818,Z6570,Z1818,Z1818⟩,⟨(R u116 (R (R Z2678 u114 114) u115 115) 116),Z7451,(R u116 (R (R Z2678 u114 114) u115 115) 116),(R u116 (R (R Z2678 u114 114) u115 115) 116)⟩,Z3825⟩,⟨⟨Z1023,Z5865,Z1023,Z1023⟩,⟨Z2001,Z6847,Z2001,Z2001⟩,⟨(R Z2998 u114 114),(R Z7573 u85 85),(R Z2998 u114 114),(R Z2998 u114 114)⟩,Z4848⟩⟩,⟨⟨⟨(R u69 (R u65 Z227 65) 69),Z5259,(R u69 (R u65 Z227 65) 69),(R u69 (R u65 Z227 65) 69)⟩,⟨(R Z1356 u89 89),Z6182,(R Z1356 u89 89),(R Z1356 u89 89)⟩,⟨(R u48 Z2248 48),Z7097,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3322,(R Z7710 u89 89),Z3322,Z3322⟩⟩,⟨⟨(R u9 (R u1 Z426 1) 9),Z5507,(R u9 (R u1 Z426 1) 9),(R u9 (R u1 Z426 1) 9)⟩,⟨(R u32 Z1580 32),(R Z6434 u119 119),(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u48 Z2408 48),Z7257,(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3613,(R Z7851 u119 119),Z3613,Z3613⟩⟩,⟨⟨Z721,Z5723,Z721,Z721⟩,⟨Z1866,Z6604,Z1866,Z1866⟩,⟨Z2774,(R Z7479 u119 119),Z2774,Z2774⟩,Z3871⟩,⟨⟨Z1102,Z5962,Z1102,Z1102⟩,⟨(R u48 Z2045 48),(R Z6906 u89 89),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R Z3049 u115 115),Z7596,(R Z3049 u115 115),(R Z3049 u115 115)⟩,Z4900⟩⟩,⟨⟨⟨(R u69 Z277 69),Z5298,(R u69 Z277 69),(R u69 Z277 69)⟩,⟨(R u32 Z1430 32),(R Z6306 u89 89),(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2295,(R Z7126 u89 89),Z2295,Z2295⟩,⟨Z3388,Z7739,Z3388,Z3388⟩⟩,⟨⟨(R u75 Z544 75),Z5543,(R u75 Z544 75),(R u75 Z544 75)⟩,⟨(R u96 Z1643 96),(R Z6488 u85 85),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u48 Z2462 48),Z7402,(R u48 Z2462 48),(R u48 Z2462 48)⟩,Z3661⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5757,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1927,Z6684,Z1927,Z1927⟩,⟨(R u51 Z2805 51),(R Z7514 u89 89),(R u51 Z2805 51),(R u51 Z2805 51)⟩,Z4753⟩,⟨⟨Z1147,Z6026,Z1147,Z1147⟩,⟨Z2112,Z6966,Z2112,Z2112⟩,⟨Z3132,(R Z7627 u119 119),Z3132,Z3132⟩,Z5064⟩⟩,⟨⟨⟨(R (R Z323 u3 3) u5 5),Z5423,(R (R Z323 u3 3) u5 5),(R (R Z323 u3 3) u5 5)⟩,⟨Z1483,(R Z6335 u119 119),Z1483,Z1483⟩,⟨Z2333,Z7193,Z2333,Z2333⟩,⟨Z3460,Z7769,Z3460,Z3460⟩⟩,⟨⟨(R u9 Z619 9),Z5582,(R u9 Z619 9),(R u9 Z619 9)⟩,⟨(R (R Z1734 u2 2) u33 33),(R (R Z6519 u89 89) u119 119),(R (R Z1734 u2 2) u33 33),(R (R Z1734 u2 2) u33 33)⟩,⟨(R u112 Z2487 112),(R Z7427 u85 85),(R u112 Z2487 112),(R u112 Z2487 112)⟩,Z3733⟩,⟨⟨(R u51 Z943 51),Z5814,(R u51 Z943 51),(R u51 Z943 51)⟩,⟨Z1969,Z6757,Z1969,Z1969⟩,⟨Z2946,Z7538,Z2946,Z2946⟩,Z4798⟩,⟨⟨(R u32 Z1210 32),Z6066,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z2162,Z6992,Z2162,Z2162⟩,⟨Z3165,(R Z7652 u85 85),Z3165,Z3165⟩,Z5143⟩⟩⟩,⟨⟨⟨⟨(R (R Z165 u2 2) u3 3),Z5218,(R (R Z165 u2 2) u3 3),(R (R Z165 u2 2) u3 3)⟩,⟨Z1312,Z6132,Z1312,Z1312⟩,⟨(R u75 Z2224 75),Z7030,(R u75 Z2224 75),(R u75 Z2224 75)⟩,⟨(R Z3262 u119 119),(R Z7695 u89 89),(R Z3262 u119 119),(R Z3262 u119 119)⟩⟩,⟨⟨Z391,Z5478,Z391,Z391⟩,⟨(R u96 Z1547 96),Z6398,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u112 Z2376 112),(R (R Z7234 u85 85) u119 119),(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3531,Z7802,Z3531,Z3531⟩⟩,⟨⟨Z677,Z5679,Z677,Z677⟩,⟨(R Z1844 u52 52),Z6575,(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨(R u113 Z2724 113),(R Z7457 u119 119),(R u113 Z2724 113),(R u113 Z2724 113)⟩,Z3829⟩,⟨⟨(R u116 Z1031 116),Z5870,(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨Z2021,Z6855,Z2021,Z2021⟩,⟨Z3006,(R Z7580 u89 89),Z3006,Z3006⟩,Z4854⟩⟩,⟨⟨⟨(R (R u69 Z244 69) u85 85),Z5267,(R (R u69 Z244 69) u85 85),(R (R u69 Z244 69) u85 85)⟩,⟨(R Z1385 u11 11),Z6204,(R Z1385 u11 11),(R Z1385 u11 11)⟩,⟨(R u48 Z2255 48),Z7102,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3333,(R Z7717 u89 89),Z3333,Z3333⟩⟩,⟨⟨Z471,Z5520,Z471,Z471⟩,⟨(R u96 Z1601 96),Z6448,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u112 Z2429 112),Z7262,(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3617⟩,⟨⟨Z740,Z5730,Z740,Z740⟩,⟨(R (R (R Z1896 u5 5) u33 33) u53 53),Z6624,(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R (R Z1896 u5 5) u33 33) u53 53)⟩,⟨(R Z2781 u114 114),(R Z7485 u119 119),(R Z2781 u114 114),(R Z2781 u114 114)⟩,Z3876⟩,⟨⟨Z1116,Z5980,Z1116,Z1116⟩,⟨(R u112 Z2058 112),Z6915,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R Z3077 u52 52),(R Z7601 u119 119),(R Z3077 u52 52),(R Z3077 u52 52)⟩,Z4932⟩⟩,⟨⟨⟨Z287,Z5306,Z287,Z287⟩,⟨(R u96 Z1444 96),Z6314,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2307,Z7137,Z2307,Z2307⟩,⟨Z3397,Z7746,Z3397,Z3397⟩⟩,⟨⟨(R u75 (R (R Z559 u67 67) u73 73) 75),Z5559,(R u75 (R (R Z559 u67 67) u73 73) 75),(R u75 (R (R Z559 u67 67) u73 73) 75)⟩,⟨(R u96 Z1649 96),(R Z6496 u89 89),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2473 112),Z7410,(R u112 Z2473 112),(R u112 Z2473 112)⟩,Z3668⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5787,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1934,(R Z6695 u119 119),Z1934,Z1934⟩,⟨Z2864,(R Z7519 u89 89),Z2864,Z2864⟩,Z4759⟩,⟨⟨Z1161,Z6042,Z1161,Z1161⟩,⟨(R (R Z2134 u73 73) u97 97),(R Z6973 u85 85),(R (R Z2134 u73 73) u97 97),(R (R Z2134 u73 73) u97 97)⟩,⟨Z3139,(R (R Z7634 u85 85) u89 89),Z3139,Z3139⟩,Z5071⟩⟩,⟨⟨⟨Z336,Z5440,Z336,Z336⟩,⟨Z1489,Z6342,Z1489,Z1489⟩,⟨Z2340,(R Z7204 u89 89),Z2340,Z2340⟩,⟨Z3467,Z7775,Z3467,Z3467⟩⟩,⟨⟨(R u9 Z625 9),Z5586,(R u9 Z625 9),(R u9 Z625 9)⟩,⟨Z1749,(R Z6528 u89 89),Z1749,Z1749⟩,⟨(R u51 (R u49 Z2587 49) 51),(R Z7434 u89 89),(R u51 (R u49 Z2587 49) 51),(R u51 (R u49 Z2587 49) 51)⟩,Z3758⟩,⟨⟨(R (R Z984 u81 81) u115 115),Z5831,(R (R Z984 u81 81) u115 115),(R (R Z984 u81 81) u115 115)⟩,⟨Z1974,Z6809,Z1974,Z1974⟩,⟨Z2965,Z7547,Z2965,Z2965⟩,Z4803⟩,⟨⟨(R u32 Z1219 32),Z6074,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2169,Z7000,Z2169,Z2169⟩,⟨Z3184,(R Z7659 u85 85),Z3184,Z3184⟩,Z5161⟩⟩⟩,⟨⟨⟨⟨Z187,Z5225,Z187,Z187⟩,⟨Z1317,Z6144,Z1317,Z1317⟩,⟨Z2229,Z7046,Z2229,Z2229⟩,⟨(R u48 (R u32 Z3283 32) 48),(R Z7700 u89 89),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨Z403,Z5484,Z403,Z403⟩,⟨(R u96 Z1558 96),(R Z6406 u89 89),(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u112 Z2386 112),(R Z7240 u89 89),(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3557,Z7825,Z3557,Z3557⟩⟩,⟨⟨Z693,Z5700,Z693,Z693⟩,⟨Z1848,(R Z6586 u119 119),Z1848,Z1848⟩,⟨Z2750,Z7461,Z2750,Z2750⟩,Z3859⟩,⟨⟨(R (R (R Z1065 u5 5) u17 17) u53 53),Z5882,(R (R (R Z1065 u5 5) u17 17) u53 53),(R (R (R Z1065 u5 5) u17 17) u53 53)⟩,⟨(R Z2027 u119 119),Z6867,(R Z2027 u119 119),(R Z2027 u119 119)⟩,⟨Z3018,(R Z7585 u89 89),Z3018,Z3018⟩,Z4860⟩⟩,⟨⟨⟨Z263,Z5281,Z263,Z263⟩,⟨(R u75 Z1406 75),Z6224,(R u75 Z1406 75),(R u75 Z1406 75)⟩,⟨(R u112 Z2269 112),(R Z7109 u85 85),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3341,(R (R Z7727 u89 89) u119 119),Z3341,Z3341⟩⟩,⟨⟨Z498,Z5529,Z498,Z498⟩,⟨(R u96 Z1605 96),(R Z6458 u85 85),(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u112 Z2433 112),(R Z7268 u119 119),(R u112 Z2433 112),(R u112 Z2433 112)⟩,Z3632⟩,⟨⟨(R Z749 u11 11),Z5744,(R Z749 u11 11),(R Z749 u11 11)⟩,⟨(R u69 Z1901 69),(R Z6638 u119 119),(R u69 Z1901 69),(R u69 Z1901 69)⟩,⟨(R Z2786 u114 114),Z7492,(R Z2786 u114 114),(R Z2786 u114 114)⟩,Z3880⟩,⟨⟨Z1134,Z6000,Z1134,Z1134⟩,⟨(R u112 Z2067 112),(R Z6948 u89 89),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z3105,Z7605,Z3105,Z3105⟩,Z5010⟩⟩,⟨⟨⟨(R Z299 u66 66),Z5312,(R Z299 u66 66),(R Z299 u66 66)⟩,⟨(R u96 Z1451 96),Z6321,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2314,Z7142,Z2314,Z2314⟩,⟨Z3434,Z7753,Z3434,Z3434⟩⟩,⟨⟨Z565,Z5565,Z565,Z565⟩,⟨(R u96 Z1653 96),(R Z6500 u89 89),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2478 112),Z7414,(R u112 Z2478 112),(R u112 Z2478 112)⟩,Z3680⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z5795,(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨Z1948,Z6708,Z1948,Z1948⟩,⟨(R Z2890 u119 119),(R Z7527 u119 119),(R Z2890 u119 119),(R Z2890 u119 119)⟩,Z4769⟩,⟨⟨Z1173,Z6052,Z1173,Z1173⟩,⟨Z2141,(R Z6980 u85 85),Z2141,Z2141⟩,⟨Z3152,(R (R (R Z7639 u85 85) u89 89) u119 119),Z3152,Z3152⟩,Z5092⟩⟩,⟨⟨⟨Z346,Z5454,Z346,Z346⟩,⟨(R Z1516 u85 85),(R Z6358 u89 89),(R Z1516 u85 85),(R Z1516 u85 85)⟩,⟨Z2344,(R Z7211 u119 119),Z2344,Z2344⟩,⟨Z3495,Z7780,Z3495,Z3495⟩⟩,⟨⟨Z634,Z5607,Z634,Z634⟩,⟨(R (R (R Z1763 u66 66) u97 97) u114 114),Z6540,(R (R (R Z1763 u66 66) u97 97) u114 114),(R (R (R Z1763 u66 66) u97 97) u114 114)⟩,⟨(R u51 (R u49 Z2591 49) 51),(R Z7439 u89 89),(R u51 (R u49 Z2591 49) 51),(R u51 (R u49 Z2591 49) 51)⟩,Z3762⟩,⟨⟨Z989,Z5837,Z989,Z989⟩,⟨Z1981,(R Z6827 u85 85),Z1981,Z1981⟩,⟨Z2984,(R Z7557 u119 119),Z2984,Z2984⟩,Z4808⟩,⟨⟨(R u96 Z1235 96),Z6092,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2177,(R Z7005 u119 119),Z2177,Z2177⟩,⟨Z3210,(R (R Z7669 u85 85) u119 119),Z3210,Z3210⟩,Z5183⟩⟩⟩,⟨⟨⟨⟨(R (R Z191 u66 66) u67 67),Z5234,(R (R Z191 u66 66) u67 67),(R (R Z191 u66 66) u67 67)⟩,⟨Z1347,Z6160,Z1347,Z1347⟩,⟨(R u75 Z2234 75),(R Z7084 u89 89),(R u75 Z2234 75),(R u75 Z2234 75)⟩,⟨(R u112 (R u96 Z3309 96) 112),(R Z7704 u89 89),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨(R u9 (R u1 Z414 1) 9),Z5499,(R u9 (R u1 Z414 1) 9),(R u9 (R u1 Z414 1) 9)⟩,⟨(R u32 Z1575 32),Z6420,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u48 Z2403 48),(R Z7247 u89 89),(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3566,Z7831,Z3566,Z3566⟩⟩,⟨⟨Z702,Z5707,Z702,Z702⟩,⟨(R u116 Z1856 116),Z6596,(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨Z2763,(R Z7470 u119 119),Z2763,Z2763⟩,Z3863⟩,⟨⟨Z1096,Z5942,Z1096,Z1096⟩,⟨(R u48 Z2035 48),Z6894,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z3035,Z7590,Z3035,Z3035⟩,Z4871⟩⟩,⟨⟨⟨(R (R Z270 u2 2) u5 5),Z5288,(R (R Z270 u2 2) u5 5),(R (R Z270 u2 2) u5 5)⟩,⟨(R u32 Z1420 32),Z6298,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u112 Z2281 112),(R Z7120 u89 89),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3378,Z7734,Z3378,Z3378⟩⟩,⟨⟨(R (R Z507 u66 66) u73 73),Z5538,(R (R Z507 u66 66) u73 73),(R (R Z507 u66 66) u73 73)⟩,⟨(R u32 Z1629 32),(R Z6468 u85 85),(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u48 Z2456 48),(R Z7283 u119 119),(R u48 Z2456 48),(R u48 Z2456 48)⟩,Z3641⟩,⟨⟨Z777,Z5749,Z777,Z777⟩,⟨Z1911,Z6648,Z1911,Z1911⟩,⟨Z2795,(R (R Z7508 u85 85) u119 119),Z2795,Z2795⟩,Z4736⟩,⟨⟨(R Z1143 u85 85),(R Z6016 u119 119),(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨Z2083,(R Z6960 u89 89),Z2083,Z2083⟩,⟨Z3121,(R Z7614 u119 119),Z3121,Z3121⟩,Z5055⟩⟩,⟨⟨⟨Z310,Z5411,Z310,Z310⟩,⟨(R u96 Z1458 96),Z6330,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2326,(R Z7154 u119 119),Z2326,Z2326⟩,⟨Z3454,(R Z7763 u119 119),Z3454,Z3454⟩⟩,⟨⟨Z591,Z5574,Z591,Z591⟩,⟨(R u96 Z1657 96),(R Z6508 u89 89),(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u112 Z2482 112),(R Z7419 u119 119),(R u112 Z2482 112),(R u112 Z2482 112)⟩,Z3710⟩,⟨⟨(R (R (R Z933 u66 66) u81 81) u114 114),Z5809,(R (R (R Z933 u66 66) u81 81) u114 114),(R (R (R Z933 u66 66) u81 81) u114 114)⟩,⟨Z1960,Z6724,Z1960,Z1960⟩,⟨(R u113 Z2930 113),Z7534,(R u113 Z2930 113),(R u113 Z2930 113)⟩,Z4776⟩,⟨⟨(R Z1199 u119 119),(R Z6060 u89 89),(R Z1199 u119 119),(R Z1199 u119 119)⟩,⟨Z2153,(R Z6985 u89 89),Z2153,Z2153⟩,⟨Z3156,(R Z7643 u85 85),Z3156,Z3156⟩,Z5107⟩⟩,⟨⟨⟨Z356,Z5460,Z356,Z356⟩,⟨(R u32 Z1522 32),Z6368,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u48 Z2351 48),Z7218,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3514,(R Z7792 u119 119),Z3514,Z3514⟩⟩,⟨⟨(R u69 Z652 69),Z5649,(R u69 Z652 69),(R u69 Z652 69)⟩,⟨(R (R Z1812 u97 97) u115 115),(R Z6556 u119 119),(R (R Z1812 u97 97) u115 115),(R (R Z1812 u97 97) u115 115)⟩,⟨(R u116 Z2674 116),(R Z7443 u89 89),(R u116 Z2674 116),(R u116 Z2674 116)⟩,Z3813⟩,⟨⟨Z1016,Z5859,Z1016,Z1016⟩,⟨Z1992,(R Z6832 u89 89),Z1992,Z1992⟩,⟨(R Z2993 u114 114),(R (R Z7567 u85 85) u89 89),(R Z2993 u114 114),(R Z2993 u114 114)⟩,Z4817⟩,⟨⟨(R u96 Z1244 96),Z6104,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2184,Z7009,Z2184,Z2184⟩,⟨Z3226,(R Z7681 u85 85),Z3226,Z3226⟩,Z5189⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26269 ok26269)
