import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1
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
private def s41299 : Store4 := (node (node (node (node (node (node (lf 1138821) (lf 878294296514854936) (lf 1108019656671526954) (lf 1138821)) (node (lf 59927477723179) (lf 7600869285471334072336) (lf 59927477723179) (lf 59927477723179)) (node (lf 100344827939109294114897932) (lf 1125976880844259340) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 140204310192311) (lf 9002758787979561713686) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 7527046286980976582788) (lf 963859941058854942) (lf 8707809067571555745862) (lf 7527046286980976582788)) (node (lf 31339638579237) (lf 7527172388865490616350) (lf 31339638579237) (lf 31339638579237)) (node (lf 14295908548) (lf 9002749776382260445198) (lf 14295908548) (lf 14295908548)) (node (lf 17114783983) (lf 7231871359099246788634) (lf 17114783983) (lf 17114783983))) (node (node (lf 118208171548823) (lf 963869287243235380) (lf 118208171548823) (lf 118208171548823)) (node (lf 67623924949035) (lf 8707493781512778776584) (lf 67623924949035) (lf 67623924949035)) (node (lf 1794207) (lf 945838390622994452) (lf 1794207) (lf 1794207)) (node (lf 3391797) (lf 882795691481841700) (lf 3391797) (lf 3391797))) (node (node (lf 270365) (lf 981897981551394894) (lf 270365) (lf 270365)) (node (lf 1564861) (lf 1071931485487251464) (lf 1564861) (lf 1564861)) (node (lf 1648386740367253550) (lf 1062957271447273492) (lf 1648386740367253550) (lf 1648386740367253550)) (node (lf 3309935) (lf 1125991174495420454) (lf 3309935) (lf 3309935)))) (node (node (node (lf 40134926016521) (lf 954852741401444376) (lf 1126008766681628722) (lf 40134926016521)) (node (lf 26941189349415) (lf 6420178589958019465240) (lf 26941189349415) (lf 26941189349415)) (node (lf 61028197523471) (lf 693632409685622798) (lf 61028197523471) (lf 61028197523471)) (node (lf 69827377979451) (lf 1062931982679687190) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 96217938911371) (lf 927833893154439208) (lf 9003083075740035301450) (lf 96217938911371)) (node (lf 1499191) (lf 882782497342234636) (lf 1499191) (lf 1499191)) (node (lf 118211661586583) (lf 1062927584633110542) (lf 118211661586583) (lf 118211661586583)) (node (lf 3211529) (lf 1125984577425588250) (lf 3211529) (lf 3211529))) (node (node (lf 12349284488) (lf 927848737836482614) (lf 12349284488) (lf 12349284488)) (node (lf 4094074925) (lf 747672307484491784) (lf 4094074925) (lf 4094074925)) (node (lf 1990819) (lf 1098962979258581012) (lf 1990819) (lf 1990819)) (node (lf 3178821) (lf 1125990074983792676) (lf 3178821) (lf 3178821))) (node (node (lf 810742502000967812) (lf 981902377450422358) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 117111747289221) (lf 675616911396077580) (lf 117111747289221) (lf 117111747289221)) (node (lf 13577380161132323242032) (lf 1107996566926999572) (lf 13577380161132323242032) (lf 13577380161132323242032)) (node (lf 3187075) (lf 8707809049979369701414) (lf 3187075) (lf 3187075)))) (node (node (node (lf 900812294652502148) (lf 810737553593761820) (lf 1099009158747635762) (lf 900812294652502148)) (node (lf 131404458745999) (lf 9297978751853001097240) (lf 131404458745999) (lf 131404458745999)) (node (lf 5436465225) (lf 6124994650483552600078) (lf 5436465225) (lf 5436465225)) (node (lf 9372081034555501134042) (lf 9224263832052555104278) (lf 9372081034555501134042) (lf 9372081034555501134042))) (node (node (lf 97316510998665) (lf 954870334929666092) (lf 97316510998665) (lf 97316510998665)) (node (lf 135801968320663) (lf 1107967979624341526) (lf 135801968320663) (lf 135801968320663)) (node (lf 67626206978123) (lf 8707745986390446866446) (lf 67626206978123) (lf 67626206978123)) (node (lf 3408153) (lf 9224254827052323602458) (lf 3408153) (lf 3408153))) (node (node (lf 120409073901723) (lf 963877535123947578) (lf 120409073901723) (lf 120409073901723)) (node (lf 9298010295745849426076) (lf 675614714251886600) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 16107765928) (lf 91262820859924) (lf 16107765928) (lf 16107765928)) (node (lf 3293515) (lf 8707773020082839044132) (lf 3293515) (lf 3293515))) (node (node (lf 89462576903014139050622984) (lf 1144052856904466556) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 1646665) (lf 675616913275142156) (lf 1646665) (lf 1646665)) (node (lf 8389599349) (lf 6051225692985136201750) (lf 8389599349) (lf 8389599349)) (node (lf 3473791) (lf 130849266090026) (lf 3473791) (lf 3473791)))) (node (node (node (lf 95117487743115) (lf 878294296917508126) (lf 9224281871739832057924) (lf 95117487743115)) (node (lf 11879702701) (lf 6862945487022662680606) (lf 11879702701) (lf 11879702701)) (node (lf 981902380739748034) (lf 7305604285601620901902) (lf 981902380739748034) (lf 981902380739748034)) (node (lf 139105000128700) (lf 9076897045045469675542) (lf 139105000128700) (lf 139105000128700))) (node (node (lf 1946361877) (lf 963865988708352046) (lf 1946361877) (lf 1946361877)) (node (lf 8120639529) (lf 3355787297) (lf 8120639529) (lf 8120639529)) (node (lf 138003407855771) (lf 9224317870850037137422) (lf 138003407855771) (lf 138003407855771)) (node (lf 3260711) (lf 9224434971037418749978) (lf 3260711) (lf 3260711))) (node (node (lf 86440483642843358226989070) (lf 1135017068199903304) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (node (lf 12819292335) (lf 9224110701968642834440) (lf 12819292335) (lf 12819292335)) (node (lf 68726792233005) (lf 130849266024468) (lf 68726792233005) (lf 68726792233005)) (node (lf 3391835) (lf 9076897052742051069988) (lf 3391835) (lf 3391835))) (node (node (lf 12416524453) (lf 7379400270195359711248) (lf 12416524453) (lf 12416524453)) (node (lf 120410416455883) (lf 8781397853597086302220) (lf 120410416455883) (lf 120410416455883)) (node (lf 1135043461982863540) (lf 7305649325995941199894) (lf 1135043461982863540) (lf 1135043461982863540)) (node (lf 900809545336029200) (lf 1126008766681628714) (lf 900809545336029200) (lf 900809545336029200))))) (node (node (node (node (lf 1597579) (lf 878297595049787416) (lf 945863679390810162) (lf 1597579)) (node (lf 130304007577765) (lf 6346382606463792283672) (lf 130304007577765) (lf 130304007577765)) (node (lf 130305886822541) (lf 8781532961585907662860) (lf 130305886822541) (lf 130305886822541)) (node (lf 1144050111280234678) (lf 882787994900447254) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 43433863553039) (lf 1080953531370700830) (lf 9224317901636362715206) (lf 43433863553039)) (node (lf 29140480991253) (lf 7527109346167288709164) (lf 29140480991253) (lf 29140480991253)) (node (lf 1761367) (lf 7231871352502177021966) (lf 1761367) (lf 1761367)) (node (lf 1056895) (lf 8781397861293667696666) (lf 1056895) (lf 1056895))) (node (node (lf 117658348617879) (lf 1080962877555081268) (lf 117658348617879) (lf 117658348617879)) (node (lf 94905178124558541550600218) (lf 6124958618387998687240) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 2089167) (lf 1107967979624251412) (lf 2089167) (lf 2089167)) (node (lf 3359035) (lf 1062939679261016100) (lf 3359035) (lf 3359035))) (node (node (lf 1368227) (lf 1144027565989544014) (lf 1368227) (lf 1368227)) (node (lf 1548465) (lf 9002893888271801679880) (lf 1548465) (lf 1548465)) (node (lf 132507192090799) (lf 1126007667169984532) (lf 132507192090799) (lf 132507192090799)) (node (lf 3457393) (lf 8707745999584586399782) (lf 3457393) (lf 3457393)))) (node (node (node (lf 1188989886728962057) (lf 981874339165716504) (lf 1098989367538040882) (lf 1188989886728962057)) (node (lf 61026049810471) (lf 7600770210677578252312) (lf 61026049810471) (lf 61026049810471)) (node (lf 13893198023) (lf 78068681179150) (lf 13893198023) (lf 13893198023)) (node (lf 1702429936701104186) (lf 1125982378402398230) (lf 1702429936701104186) (lf 1702429936701104186))) (node (node (lf 927828394321764490) (lf 1080956280485314600) (lf 9224480033421971603530) (lf 927828394321764490)) (node (lf 65425170161715) (lf 1062927584633036814) (lf 65425170161715) (lf 65425170161715)) (node (lf 16577650839) (lf 882783596854001678) (lf 16577650839) (lf 16577650839)) (node (lf 3195149) (lf 945840589646479386) (lf 3195149) (lf 3195149))) (node (node (lf 50031738724379) (lf 963877534855512118) (lf 50031738724379) (lf 50031738724379)) (node (lf 8389107757) (lf 891787497707831304) (lf 8389107757) (lf 8389107757)) (node (lf 892997) (lf 90162772344852) (lf 892997) (lf 892997)) (node (lf 3227975) (lf 8707745998485074772004) (lf 3227975) (lf 3227975))) (node (node (lf 161631296618535) (lf 1117010368419266646) (lf 161631296618535) (lf 161631296618535)) (node (lf 954873085387358340) (lf 76968632680460) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 16175194349) (lf 1098993765584617492) (lf 16175194349) (lf 16175194349)) (node (lf 3309947) (lf 9224317884044176670758) (lf 3309947) (lf 3309947)))) (node (node (node (lf 13624254603) (lf 900827138327379996) (lf 1126035154961088562) (lf 13624254603)) (node (lf 1071961176731410574) (lf 6420178592157042720796) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 7583965261) (lf 7305586271203111387150) (lf 7583965261) (lf 7583965261)) (node (lf 9298289549712696230074) (lf 9076707893861119770646) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 96766755192968) (lf 1116987276527599660) (lf 96766755192968) (lf 96766755192968)) (node (lf 1107986675685179542) (lf 909811792090505242) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 67626072694811) (lf 8707754993589701623822) (lf 67626072694811) (lf 67626072694811)) (node (lf 3375389) (lf 8781541976481743814682) (lf 3375389) (lf 3375389))) (node (node (lf 981886983952621706) (lf 1116994973108994106) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 4228341791) (lf 9002686722688942260232) (lf 4228341791) (lf 4228341791)) (node (lf 15906726091) (lf 945847186716147732) (lf 15906726091) (lf 15906726091)) (node (lf 3490125) (lf 9224281854147646013476) (lf 3490125) (lf 3490125))) (node (node (lf 97318121824421) (lf 6346364587667236257808) (lf 97318121824421) (lf 97318121824421)) (node (lf 12101460473106039078920) (lf 693631311784656908) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 66528305913909) (lf 7231817313704694988822) (lf 66528305913909) (lf 66528305913909)) (node (lf 878285499884830736) (lf 891820483057057834) (lf 878285499884830736) (lf 878285499884830736)))) (node (node (node (lf 86321394720901) (lf 878297595452440606) (lf 9076743947946906239044) (lf 86321394720901)) (node (lf 11879686313) (lf 8043537107742221467678) (lf 11879686313) (lf 11879686313)) (node (lf 1744981) (lf 9002704740385986658318) (lf 1744981) (lf 1744981)) (node (lf 69827243729007) (lf 738675004102967322) (lf 69827243729007) (lf 69827243729007))) (node (node (lf 46731190542357) (lf 1080959579020197934) (lf 46731190542357) (lf 46731190542357)) (node (lf 12416639129) (lf 115454224252961) (lf 12416639129) (lf 12416639129)) (node (lf 6241869901) (lf 9076870019049658892302) (lf 6241869901) (lf 6241869901)) (node (lf 3424553) (lf 9224480007033692536858) (lf 3424553) (lf 3424553))) (node (node (lf 10551816850933027094542) (lf 954875282128011340) (lf 10551816850933027094542) (lf 10551816850933027094542)) (node (lf 17114325167) (lf 9076545756577952743432) (lf 17114325167) (lf 17114325167)) (node (lf 132507057627309) (lf 107756703334420) (lf 132507057627309) (lf 132507057627309)) (node (lf 3318163) (lf 882796790993469478) (lf 3318163) (lf 3318163))) (node (node (lf 6789194545579406164104) (lf 9371648630159615164432) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 8634058123378647646346) (lf 945832893065019404) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 69827109511255) (lf 8781388851895389683734) (lf 69827109511255) (lf 69827109511255)) (node (lf 954852740864573456) (lf 1098989367538040874) (lf 954852740864573456) (lf 954852740864573456))))) (node (node (node (node (lf 13221568645) (lf 837759151089598488) (lf 1107993268392067122) (lf 13221568645)) (node (lf 130303739076749) (lf 6862891440528599253016) (lf 130303739076749) (lf 130303739076749)) (node (lf 1062962225558880396) (lf 9076689873965052117004) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 13872528070710259286072) (lf 1071939182068580374) (lf 13872528070710259286072) (lf 13872528070710259286072))) (node (node (lf 1216014783430656015) (lf 1144003926154002462) (lf 9076870049835984470086) (lf 1216014783430656015)) (node (lf 93091568025198314593222676) (lf 9150512897748741242926) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 65426781003799) (lf 8781397854696597929998) (lf 65426781003799) (lf 65426781003799)) (node (lf 3219847) (lf 84665751126042) (lf 3219847) (lf 3219847))) (node (node (lf 13745439023113) (lf 1135014320561684532) (lf 13745439023113) (lf 13745439023113)) (node (lf 137451705696443) (lf 7453124191697502322696) (lf 137451705696443) (lf 137451705696443)) (node (lf 761889) (lf 84665214124052) (lf 761889) (lf 761889)) (node (lf 3350935) (lf 882795691481907236) (lf 3350935) (lf 3350935))) (node (node (lf 3557105701) (lf 981901280086278228) (lf 3557105701) (lf 3557105701)) (node (lf 1630403) (lf 639588114242846732) (lf 1630403) (lf 1630403)) (node (lf 131407411798191) (lf 1071965570347876372) (lf 131407411798191) (lf 131407411798191)) (node (lf 3211639) (lf 7748524314949199642662) (lf 3211639) (lf 3211639)))) (node (node (node (lf 92919001325701) (lf 1134996726496591896) (lf 1071972167417741362) (lf 92919001325701)) (node (lf 91277957943850287122169870) (lf 9371657641756916432920) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 13893197967) (lf 945833992576466958) (lf 13893197967) (lf 13893197967)) (node (lf 140204713140459) (lf 8707745990788493377558) (lf 140204713140459) (lf 140204713140459))) (node (node (lf 9346855575561) (lf 783720904101576748) (lf 9224480037820018114642) (lf 9346855575561)) (node (lf 65424633159703) (lf 2818842644) (lf 65424633159703) (lf 65424633159703)) (node (lf 5973401673) (lf 1062927584633176078) (lf 5973401673) (lf 5973401673)) (node (lf 3244303) (lf 1107970178647736346) (lf 3244303) (lf 3244303))) (node (node (lf 6107389979) (lf 1135007172595253302) (lf 6107389979) (lf 6107389979)) (node (lf 12685107357) (lf 1071931485487005704) (lf 12685107357) (lf 12685107357)) (node (lf 565285) (lf 909817289648668692) (lf 565285) (lf 565285)) (node (lf 3424585) (lf 9224254832549881741348) (lf 3424585) (lf 3424585))) (node (node (lf 819750800968704162) (lf 1144031966183538774) (lf 819750800968704162) (lf 819750800968704162)) (node (lf 179225630408775) (lf 909804095509004300) (lf 179225630408775) (lf 179225630408775)) (node (lf 16577896691) (lf 1099008059235991572) (lf 16577896691) (lf 16577896691)) (node (lf 3416479) (lf 9224443984833743274022) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1155085) (lf 954870333855924252) (lf 8781541999571487998020) (lf 1155085)) (node (lf 3288719401) (lf 7895918118056491204636) (lf 3288719401) (lf 3288719401)) (node (lf 1728595) (lf 9002686725987477143566) (lf 1728595) (lf 1728595)) (node (lf 114852675792889672658419772) (lf 9002956946363166375958) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 417813) (lf 819750800632234030) (lf 417813) (lf 417813)) (node (lf 3825655861) (lf 945846087204503585) (lf 3825655861) (lf 3825655861)) (node (lf 14698569931) (lf 7748542316153569624078) (lf 14698569931) (lf 14698569931)) (node (lf 3408159) (lf 9224281848650087874586) (lf 3408159) (lf 3408159))) (node (node (lf 85837127663781805736230924) (lf 918844288233209928) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 8523341879) (lf 693629112761401352) (lf 8523341879) (lf 8523341879)) (node (lf 1126030764565946570) (lf 1107976775717404692) (lf 1126030764565946570) (lf 1126030764565946570)) (node (lf 3457359) (lf 9076743930354720194596) (lf 3457359) (lf 3457359))) (node (node (lf 97318121824393) (lf 7526956208386795044880) (lf 97318121824393) (lf 97318121824393)) (node (lf 13490495625) (lf 738667308058443788) (lf 13490495625) (lf 13490495625)) (node (lf 139104933028083) (lf 8707556839604143472662) (lf 139104933028083) (lf 139104933028083)) (node (lf 878288798419763216) (lf 1071964470836232234) (lf 878288798419763216) (lf 878288798419763216)))) (node (node (node (lf 112711552868493) (lf 878304192522305566) (lf 9076861041537218084932) (lf 112711552868493)) (node (lf 16174686377) (lf 6862999530218191224862) (lf 16174686377) (lf 16174686377)) (node (lf 48933972254741) (lf 738668407033200654) (lf 48933972254741) (lf 48933972254741)) (node (lf 14093889002893577404478) (lf 7453223280784909303834) (lf 14093889002893577404478) (lf 14093889002893577404478))) (node (node (lf 30238650343447) (lf 1144009973803499566) (lf 30238650343447) (lf 30238650343447)) (node (lf 16711622837) (lf 945863679390810145) (lf 16711622837) (lf 16711622837)) (node (lf 8389369941) (lf 693636807732150292) (lf 8389369941) (lf 8389369941)) (node (lf 3195179) (lf 7305658340891777351716) (lf 3195179) (lf 3195179))) (node (node (lf 10671579279) (lf 1080976071694614604) (lf 10671579279) (lf 10671579279)) (node (lf 516129) (lf 1071931485487185928) (lf 516129) (lf 516129)) (node (lf 1080994218401956012) (lf 129749620244500) (lf 1080994218401956012) (lf 1080994218401956012)) (node (lf 3473761) (lf 882796790993535014) (lf 3473761) (lf 3473761))) (node (node (lf 163831125213227) (lf 6641539514444890226704) (lf 163831125213227) (lf 163831125213227)) (node (lf 51132458688581) (lf 882782497342373900) (lf 51132458688581) (lf 51132458688581)) (node (lf 1684415537923154006) (lf 747680004334469142) (lf 1684415537923154006) (lf 1684415537923154006)) (node (lf 981891930814890000) (lf 1098993765584617514) (lf 981891930814890000) (lf 981891930814890000))))) (node (node (node (node (lf 882795696314450053) (lf 918823944382414872) (lf 1062958370958917682) (lf 882795696314450053)) (node (lf 1062946280693858444) (lf 7895909108658213191704) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 61028331806795) (lf 8781596011980690964492) (lf 61028331806795) (lf 61028331806795)) (node (lf 16712114361) (lf 882787994900512790) (lf 16712114361) (lf 16712114361))) (node (node (lf 113809185431691) (lf 819747502097350696) (lf 8781596046065551425610) (lf 113809185431691)) (node (lf 1098981675520925860) (lf 7822338331533634011208) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 14430134471) (lf 78068681359374) (lf 14430134471) (lf 14430134471)) (node (lf 3482023) (lf 945840589646413850) (lf 3482023) (lf 3482023))) (node (node (lf 101715094462601) (lf 900819991971561526) (lf 101715094462601) (lf 101715094462601)) (node (lf 4094124085) (lf 9224011622776840503304) (lf 4094124085) (lf 4094124085)) (node (lf 1990891) (lf 909811792090447892) (lf 1990891) (lf 1990891)) (node (lf 3473729) (lf 1062939679261081636) (lf 3473729) (lf 3473729))) (node (node (lf 6641602578041397330052) (lf 1117009268907638868) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 46734412161093) (lf 639588116256112652) (lf 46734412161093) (lf 46734412161093)) (node (lf 1080995317913600174) (lf 945866977925742612) (lf 1080995317913600174) (lf 1080995317913600174)) (node (lf 3424633) (lf 7748542329347709157414) (lf 3424633) (lf 3424633)))) (node (node (node (lf 110512261243017) (lf 878288799225069596) (lf 1071986461069115442) (lf 110512261243017)) (node (lf 131403519221903) (lf 7896017195049270280216) (lf 131403519221903) (lf 131403519221903)) (node (lf 131405532684431) (lf 1107963581577723918) (lf 131405532684431) (lf 131405532684431)) (node (lf 139105067229371) (lf 9224254824853300346902) (lf 139105067229371) (lf 139105067229371))) (node (node (lf 82209907429036952849055752) (lf 837764099630121004) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 135802102669479) (lf 108856349040660) (lf 135802102669479) (lf 135802102669479)) (node (lf 8120901717) (lf 1125977980355887118) (lf 8120901717) (lf 8120901717)) (node (lf 3440913) (lf 8707745992987516633114) (lf 3440913) (lf 3440913))) (node (node (lf 102814874558603) (lf 918836589504331834) (lf 102814874558603) (lf 102814874558603)) (node (lf 16980091061) (lf 5682272789415183171592) (lf 16980091061) (lf 16980091061)) (node (lf 16174882985) (lf 1098968476816801812) (lf 16174882985) (lf 16174882985)) (node (lf 3162443) (lf 8781541981979301953572) (lf 3162443) (lf 3162443))) (node (node (lf 1384489) (lf 1144046257687216240) (lf 1384489) (lf 1384489)) (node (lf 963883583378350274) (lf 1098955282677137420) (lf 963883583378350274) (lf 963883583378350274)) (node (lf 16577880275) (lf 1108016358136594452) (lf 16577880275) (lf 16577880275)) (node (lf 3359103) (lf 108856349179946) (lf 3359103) (lf 3359103)))) (node (node (node (lf 42334217805837) (lf 1116982328255512604) (lf 8707773037675025088580) (lf 42334217805837)) (node (lf 7583703085) (lf 7822338307344378200092) (lf 7583703085) (lf 7583703085)) (node (lf 133605092925651) (lf 6125012664882062114830) (lf 133605092925651) (lf 133605092925651)) (node (lf 139105067245805) (lf 9076861016248450646038) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 679959) (lf 927837191689322542) (lf 679959) (lf 679959)) (node (lf 3825639465) (lf 882796790993436705) (lf 3825639465) (lf 3825639465)) (node (lf 14698504347) (lf 8707809036785230168078) (lf 14698504347) (lf 14698504347)) (node (lf 3522847) (lf 9076743924857162055706) (lf 3522847) (lf 3522847))) (node (node (lf 103364630364300) (lf 954873085252239432) (lf 103364630364300) (lf 103364630364300)) (node (lf 12819325111) (lf 6125057697579801018376) (lf 12819325111) (lf 12819325111)) (node (lf 68727060930637) (lf 108856349114388) (lf 68727060930637) (lf 68727060930637)) (node (lf 3359063) (lf 9224434976534976888868) (lf 3359063) (lf 3359063))) (node (node (lf 11342766217) (lf 9297843639466133225488) (lf 11342766217) (lf 11342766217)) (node (lf 1486237360290627659) (lf 8781388846397831544844) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 139104933028021) (lf 6125057705276382412822) (lf 139104933028021) (lf 139104933028021)) (node (lf 783715955024183312) (lf 945864778902454314) (lf 783715955024183312) (lf 783715955024183312)))) (node (node (node (lf 7526974222789667537028) (lf 927831144039825438) (lf 9224471022924181962820) (lf 7526974222789667537028)) (node (lf 3691421747) (lf 7379517371482252951582) (lf 3691421747) (lf 3691421747)) (node (lf 64327135043605) (lf 7453223274187839537166) (lf 64327135043605) (lf 64327135043605)) (node (lf 140204578889919) (lf 9002749782979330211866) (lf 140204578889919) (lf 140204578889919))) (node (node (lf 5838725143) (lf 918833290969448500) (lf 5838725143) (lf 5838725143)) (node (lf 9150418326558640242840) (lf 1098993765584617505) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 8389369885) (lf 82466727706644) (lf 8389369885) (lf 8389369885)) (node (lf 3326251) (lf 9002758795676143108132) (lf 3326251) (lf 3326251))) (node (node (lf 12819095703) (lf 954876383787122766) (lf 12819095703) (lf 12819095703)) (node (lf 499745) (lf 891787497708077064) (lf 499745) (lf 499745)) (node (lf 69826572574799) (lf 137447141163028) (lf 69826572574799) (lf 69826572574799)) (node (lf 3211631) (lf 1062940778772709414) (lf 3211631) (lf 3211631))) (node (node (lf 33538124898341) (lf 8043492064049366286352) (lf 33538124898341) (lf 33538124898341)) (node (lf 51132458688525) (lf 1062926485121548300) (lf 51132458688525) (lf 51132458688525)) (node (lf 136905775538359) (lf 7453232285785140805654) (lf 136905775538359) (lf 136905775538359)) (node (lf 878287699444989976) (lf 1099008059235991594) (lf 878287699444989976) (lf 878287699444989976)))))) (node (node (node (node (node (lf 1335429) (lf 774708756306296856) (lf 1126034055449444394) (lf 1335429)) (node (lf 59926403964941) (lf 7600977371862391160848) (lf 59926403964941) (lf 59926403964941)) (node (lf 130305886871749) (lf 7453367388276404027404) (lf 130305886871749) (lf 130305886871749)) (node (lf 1144050661371822294) (lf 9076545764274534137878) (lf 1144050661371822294) (lf 1144050661371822294))) (node (node (lf 1171471) (lf 963877533244899358) (lf 8781596043866528170054) (lf 1171471)) (node (lf 33538661834789) (lf 9372062974519473537064) (lf 33538661834789) (lf 33538661834789)) (node (lf 16376307922) (lf 9076536752677232869390) (lf 16376307922) (lf 16376307922)) (node (lf 140204310388927) (lf 7453232287984164061210) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 118209782161559) (lf 963877534721294388) (lf 118209782161559) (lf 118209782161559)) (node (lf 67623924949019) (lf 639585915219591176) (lf 67623924949019) (lf 67623924949019)) (node (lf 1761487) (lf 1062931982679457812) (lf 1761487) (lf 1761487)) (node (lf 3424565) (lf 891802890870800420) (lf 3424565) (lf 3424565))) (node (node (lf 270361) (lf 1080977171206242382) (lf 270361) (lf 270361)) (node (lf 1564857) (lf 1098953083654127624) (lf 1564857) (lf 1564857)) (node (lf 1648379043718479918) (lf 1071964470836232212) (lf 1648379043718479918) (lf 1648379043718479918)) (node (lf 3342703) (lf 7305793449980110340134) (lf 3342703) (lf 3342703)))) (node (node (node (lf 40134926082057) (lf 954870333587488792) (lf 945866977925742642) (lf 40134926082057)) (node (lf 26941189349391) (lf 6641539518842936737816) (lf 26941189349391) (lf 26941189349391)) (node (lf 12322785372643846045710) (lf 738668406630416398) (lf 12322785372643846045710) (lf 12322785372643846045710)) (node (lf 68727731871803) (lf 1071939182068645910) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 113810124955787) (lf 954870334661230632) (lf 9076870052035007725642) (lf 113810124955787)) (node (lf 31339772796967) (lf 891789696731193356) (lf 31339772796967) (lf 31339772796967)) (node (lf 135804116164759) (lf 1071934784022069262) (lf 135804116164759) (lf 135804116164759)) (node (lf 3293449) (lf 882790193923768346) (lf 3293449) (lf 3293449))) (node (node (lf 1269787) (lf 954863187500105782) (lf 1269787) (lf 1269787)) (node (lf 4094074909) (lf 74769609424904) (lf 4094074909) (lf 4094074909)) (node (lf 1597603) (lf 1107970178647539732) (lf 1597603) (lf 1597603)) (node (lf 3293509) (lf 7305793448880598712356) (lf 3293509) (lf 3293509))) (node (node (lf 1368103) (lf 1080981569252753494) (lf 1368103) (lf 1368103)) (node (lf 954875284611965122) (lf 693631310173995020) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 111225898279995991998988336) (lf 1126010965704917012) (lf 111225898279995991998988336) (lf 111225898279995991998988336)) (node (lf 3219847) (lf 8781596026274342125606) (lf 3219847) (lf 3219847)))) (node (node (node (lf 900812294652559497) (lf 819744752848519196) (lf 1108016358136594482) (lf 900812294652559497)) (node (lf 855780697969049742) (lf 9371765728147973521432) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 7583965263) (lf 675618012249899022) (lf 7583965263) (lf 7583965263)) (node (lf 9372081034555501134010) (lf 7748542320551616135190) (lf 9372081034555501134010) (lf 9372081034555501134010))) (node (node (lf 792713258540826760) (lf 963864889196724268) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 855785096552431766) (lf 1107967980363235350) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 51133398212635) (lf 8781532962685419290638) (lf 51133398212635) (lf 51133398212635)) (node (lf 3424537) (lf 7453376403172240179226) (lf 3424537) (lf 3424537))) (node (node (lf 837756402579759242) (lf 981886984287633466) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 1564735) (lf 7305586267904576503816) (lf 1564735) (lf 1564735)) (node (lf 16644636840) (lf 882796790993436692) (lf 16644636840) (lf 16644636840)) (node (lf 3342667) (lf 8781559996377811468324) (lf 3342667) (lf 3342667))) (node (node (lf 10920724719606218145828) (lf 5756068777307456864272) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 48933166964805) (lf 9076473701182937939980) (lf 48933166964805) (lf 48933166964805)) (node (lf 68727597867093) (lf 6125012669280108625942) (lf 68727597867093) (lf 68727597867093)) (node (lf 3506559) (lf 134148203626538) (lf 3506559) (lf 3506559)))) (node (node (node (lf 112709673787531) (lf 774708756708950046) (lf 8707809066472044118084) (lf 112709673787531)) (node (lf 11879702697) (lf 7379454321087469649950) (lf 11879702697) (lf 11879702697)) (node (lf 1089988771796639938) (lf 7453178238191565750286) (lf 1089988771796639938) (lf 1089988771796639938)) (node (lf 139105000063164) (lf 9224470997635414523926) (lf 139105000063164) (lf 139105000063164))) (node (node (lf 3556974613) (lf 963877534318641198) (lf 3556974613) (lf 3556974613)) (node (lf 8120639513) (lf 107756703334433) (lf 8120639513) (lf 8120639513)) (node (lf 138003407790235) (lf 8781713106670514438158) (lf 138003407790235) (lf 138003407790235)) (node (lf 3309863) (lf 9003083049351756234778) (lf 3309863) (lf 3309863))) (node (node (lf 10551681742394114621454) (lf 1135017070347386952) (lf 10551681742394114621454) (lf 10551681742394114621454)) (node (lf 12819292319) (lf 747672308289945608) (lf 12819292319) (lf 12819292319)) (node (lf 132507057873069) (lf 134148203560980) (lf 132507057873069) (lf 132507057873069)) (node (lf 3440987) (lf 9224471005331995918372) (lf 3440987) (lf 3440987))) (node (node (lf 11342749833) (lf 7600761199080276983824) (lf 11342749833) (lf 11342749833)) (node (lf 8634058124478226456770) (lf 9076545758776975998988) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 1117027414004367540) (lf 7453223278585886048278) (lf 1117027414004367540) (lf 1117027414004367540)) (node (lf 918823943845543952) (lf 945866977925742634) (lf 918823943845543952) (lf 918823943845543952))))) (node (node (node (node (lf 106663500660868) (lf 810737553325326360) (lf 1062957271447273522) (lf 106663500660868)) (node (lf 130304007577741) (lf 6420169582758764707864) (lf 130304007577741) (lf 130304007577741)) (node (lf 129756131049668) (lf 9002893890470824935436) (lf 129756131049668) (lf 129756131049668)) (node (lf 2039929) (lf 891795194289405974) (lf 2039929) (lf 2039929))) (node (node (lf 43433863667727) (lf 1116982328389730334) (lf 8781713137456840015942) (lf 43433863667727)) (node (lf 64324987412517) (lf 6862999539014284247086) (lf 64324987412517) (lf 64324987412517)) (node (lf 65426915254343) (lf 7305658328797149446158) (lf 65426915254343) (lf 65426915254343)) (node (lf 1056893) (lf 9002758790178584969242) (lf 1056893) (lf 1056893))) (node (node (lf 963870386419859607) (lf 1116991674574110772) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 138001394393243) (lf 639585916695986184) (lf 138001394393243) (lf 138001394393243)) (node (lf 1695903) (lf 1125982378402168852) (lf 1695903) (lf 1695903)) (node (lf 3391803) (lf 1071946878649974820) (lf 3391803) (lf 3391803))) (node (node (lf 1351717) (lf 963886879429279828) (lf 1351717) (lf 1351717)) (node (lf 1515697) (lf 9224263824355973709832) (lf 1515697) (lf 1515697)) (node (lf 140203907735759) (lf 909835981346619412) (lf 140203907735759) (lf 140203907735759)) (node (lf 3482023) (lf 8781532975879558823974) (lf 3482023) (lf 3482023)))) (node (node (node (lf 84122371432581) (lf 981891931351760920) (lf 1107996566926999602) (lf 84122371432581)) (node (lf 34637770743823) (lf 7895918115857467949080) (lf 34637770743823) (lf 34637770743823)) (node (lf 131405532717255) (lf 882783596853755918) (lf 131405532717255) (lf 131405532717255)) (node (lf 1702428837122097210) (lf 7305793441184017317910) (lf 1702428837122097210) (lf 1702428837122097210))) (node (node (lf 927837190414786698) (lf 1116985077504344104) (lf 8781713144053909782610) (lf 927837190414786698)) (node (lf 30239992635415) (lf 1071934784021995534) (lf 30239992635415) (lf 30239992635415)) (node (lf 135804116066455) (lf 891790796242960398) (lf 135804116066455) (lf 135804116066455)) (node (lf 3293453) (lf 1062934181702942746) (lf 3293453) (lf 3293453))) (node (node (lf 3959676955) (lf 981884785264377910) (lf 3959676955) (lf 3959676955)) (node (lf 8389107741) (lf 909801896485748744) (lf 8389107741) (lf 8389107741)) (node (lf 892965) (lf 90163309215764) (lf 892965) (lf 892965)) (node (lf 3260743) (lf 8781532974780047196196) (lf 3260743) (lf 3260743))) (node (node (lf 161631833489447) (lf 1135024764781297750) (lf 161631833489447) (lf 161631833489447)) (node (lf 954875284410613892) (lf 76969169551372) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 16175194289) (lf 1108000964973576212) (lf 16175194289) (lf 16175194289)) (node (lf 3342715) (lf 8781713119864653971494) (lf 3342715) (lf 3342715)))) (node (node (node (lf 10403045515) (lf 918823944650850332) (lf 7453376426261984362564) (lf 10403045515)) (node (lf 1071961176664227982) (lf 6715326497336932417564) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 7583965257) (lf 7453160223793056235534) (lf 7583965257) (lf 7583965257)) (node (lf 9372076526007534436538) (lf 9224281846451064619030) (lf 9372076526007534436538) (lf 9372076526007534436538))) (node (node (lf 96766755176584) (lf 1135001675037114412) (lf 96766755176584) (lf 96766755176584)) (node (lf 9076653869361651826838) (lf 90163309215777) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 67626072629275) (lf 8781541969884674048014) (lf 67626072629275) (lf 67626072629275)) (node (lf 3391773) (lf 9076689881661633511450) (lf 3391773) (lf 3391773))) (node (node (lf 1286173) (lf 1135009371618508858) (lf 1286173) (lf 1286173)) (node (lf 8523341883) (lf 9076473698983914684424) (lf 8523341883) (lf 8523341883)) (node (lf 16846282987) (lf 1062940778772611092) (lf 16846282987) (lf 16846282987)) (node (lf 3359055) (lf 8707809048879858073636) (lf 3359055) (lf 3359055))) (node (node (lf 101716168335525) (lf 6420151563962208682000) (lf 101716168335525) (lf 101716168335525)) (node (lf 13490512069) (lf 7748326142271943819276) (lf 13490512069) (lf 13490512069)) (node (lf 8389566549) (lf 7305604289999667413014) (lf 8389566549) (lf 8389566549)) (node (lf 734172510832263184) (lf 909834881834975274) (lf 734172510832263184) (lf 734172510832263184)))) (node (node (node (lf 112709673787525) (lf 810737553727979550) (lf 9224317900536851087428) (lf 112709673787525)) (node (lf 11879686289) (lf 9297915704756752678942) (lf 11879686289) (lf 11879686289)) (node (lf 64327135158341) (lf 9076491716680959082510) (lf 64327135158341) (lf 64327135158341)) (node (lf 69827243663423) (lf 738675004639838234) (lf 69827243663423) (lf 69827243663423))) (node (node (lf 46732801155093) (lf 1116988376039227438) (lf 46732801155093) (lf 46732801155093)) (node (lf 16711622839) (lf 115457378631730) (lf 16711622839) (lf 16711622839)) (node (lf 8389369947) (lf 9224443971639603740686) (lf 8389369947) (lf 8389369947)) (node (lf 3457321) (lf 747687700915863588) (lf 3457321) (lf 3457321))) (node (node (lf 87421577519247) (lf 954875284275494988) (lf 87421577519247) (lf 87421577519247)) (node (lf 17114325151) (lf 9224119709167897591816) (lf 17114325151) (lf 17114325151)) (node (lf 139104127393965) (lf 108856349179924) (lf 139104127393965) (lf 139104127393965)) (node (lf 3375457) (lf 909818389160345638) (lf 3375457) (lf 3375457))) (node (node (lf 32438747504683) (lf 6198817656675055681552) (lf 32438747504683) (lf 32438747504683)) (node (lf 8634058124478159274122) (lf 1071933684510441484) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 69827109511223) (lf 9002749780780306956310) (lf 69827109511223) (lf 69827109511223)) (node (lf 963859940119330832) (lf 1107996566926999594) (lf 963859940119330832) (lf 963859940119330832))))) (node (node (node (node (lf 11074117765) (lf 878304192119652376) (lf 1126007667169984562) (lf 11074117765)) (node (lf 130304812884109) (lf 7379400274593406222360) (lf 130304812884109) (lf 130304812884109)) (node (lf 129756131000460) (lf 9002920912068589207564) (lf 129756131000460) (lf 129756131000460)) (node (lf 13872528070710125068344) (lf 1098960780235456534) (lf 13872528070710125068344) (lf 13872528070710125068344))) (node (node (lf 1216014783430770703) (lf 783718705078321192) (lf 9224471024023693590598) (lf 1216014783430770703)) (node (lf 134702591025317) (lf 7896026217641687826484) (lf 134702591025317) (lf 134702591025317)) (node (lf 65426780905495) (lf 9002758783581515202574) (lf 65426780905495) (lf 65426780905495)) (node (lf 3350935) (lf 882790193923702810) (lf 3350935) (lf 3350935))) (node (node (lf 84628054252200188107210772) (lf 1144013272338382900) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 137451571470490) (lf 7748272096877392019464) (lf 137451571470490) (lf 137451571470490)) (node (lf 729121) (lf 84665750994964) (lf 729121) (lf 729121)) (node (lf 3375425) (lf 891802890870865956) (lf 3375425) (lf 3375425))) (node (node (lf 3557138469) (lf 1080980469741125716) (lf 3557138469) (lf 3557138469)) (node (lf 1663171) (lf 6051171644292049518604) (lf 1663171) (lf 1663171)) (node (lf 140203773255855) (lf 1098987168514752532) (lf 140203773255855) (lf 140203773255855)) (node (lf 3252619) (lf 8707755006783841157158) (lf 3252619) (lf 3252619)))) (node (node (node (lf 92919001391241) (lf 1135014318682636312) (lf 1098993765584617522) (lf 92919001391241)) (node (lf 91277957943850287122137102) (lf 6641602569237720039448) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 131405532717199) (lf 1062927584632930318) (lf 131405532717199) (lf 131405532717199)) (node (lf 140204713140443) (lf 8781532967083465801750) (lf 140204713140443) (lf 140204713140443))) (node (node (lf 82209907356971112272592904) (lf 810742501865848876) (lf 9224480053213180903534) (lf 82209907356971112272592904)) (node (lf 93696104730989123407855638) (lf 3355713556) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 8120901719) (lf 1071934784022134798) (lf 8120901719) (lf 8120901719)) (node (lf 3293455) (lf 1125984577425653786) (lf 3293455) (lf 3293455))) (node (node (lf 87421711769739) (lf 1135014320695902262) (lf 87421711769739) (lf 87421711769739)) (node (lf 16980091067) (lf 1098953083653881864) (lf 16980091067) (lf 16980091067)) (node (lf 1603345246266621988) (lf 945846087204503572) (lf 1603345246266621988) (lf 1603345246266621988)) (node (lf 3457353) (lf 7453376408669798318116) (lf 3457353) (lf 3457353))) (node (node (lf 95668787273890) (lf 1135026963804553306) (lf 95668787273890) (lf 95668787273890)) (node (lf 179226167279687) (lf 945832893064839180) (lf 179226167279687) (lf 179226167279687)) (node (lf 16846332147) (lf 1108015258624950292) (lf 16846332147) (lf 16846332147)) (node (lf 3441021) (lf 9076897053841562697766) (lf 3441021) (lf 3441021)))) (node (node (node (lf 24740957921293) (lf 963859940924637212) (lf 9002902928456405270596) (lf 24740957921293)) (node (lf 7583703087) (lf 8855148809891132719132) (lf 7583703087) (lf 7583703087)) (node (lf 50033618231379) (lf 9076473702282449567758) (lf 50033618231379) (lf 50033618231379)) (node (lf 114852675792889672658288700) (lf 9076743922658138800150) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 679957) (lf 837765199141748782) (lf 679957) (lf 679957)) (node (lf 3825655849) (lf 1062939679260966945) (lf 3825655849) (lf 3825655849)) (node (lf 16846119123) (lf 8781559984283183562766) (lf 16846119123) (lf 16846119123)) (node (lf 3440927) (lf 8707809043382299934746) (lf 3440927) (lf 3440927))) (node (node (lf 103914386186381) (lf 927851485340483656) (lf 103914386186381) (lf 103914386186381)) (node (lf 4228243487) (lf 7748326140072920563720) (lf 4228243487) (lf 4228243487)) (node (lf 1941613) (lf 1125991174495322132) (lf 1941613) (lf 1941613)) (node (lf 3539279) (lf 9224317882944665042980) (lf 3539279) (lf 3539279))) (node (node (lf 11879653543) (lf 7600743184681767469072) (lf 11879653543) (lf 11879653543)) (node (lf 110514207752328) (lf 7305649320498383061004) (lf 110514207752328) (lf 110514207752328)) (node (lf 136905641320629) (lf 8781343815899115896854) (lf 136905641320629) (lf 136905641320629)) (node (lf 756694357259911184) (lf 1098986069003108394) (lf 756694357259911184) (lf 756694357259911184)))) (node (node (node (lf 112710479093893) (lf 900809546275553310) (lf 9224434994127162933316) (lf 112710479093893)) (node (lf 16174686353) (lf 7379508364282998194206) (lf 16174686353) (lf 16174686353)) (node (lf 64327403610133) (lf 738668407570071566) (lf 64327403610133) (lf 64327403610133)) (node (lf 14093889002893308969022) (lf 7748371185964799000602) (lf 14093889002893308969022) (lf 14093889002893308969022))) (node (node (lf 47830836387863) (lf 819754099167117364) (lf 47830836387863) (lf 47830836387863)) (node (lf 12416524441) (lf 1098986069003108385) (lf 12416524441) (lf 12416524441)) (node (lf 6241820701) (lf 738672804676943892) (lf 6241820701) (lf 6241820701)) (node (lf 3244331) (lf 7748380198661611896868) (lf 3244331) (lf 3244331))) (node (node (lf 12819095707) (lf 1135019267223158860) (lf 12819095707) (lf 12819095707)) (node (lf 1056831) (lf 1098953083654062088) (lf 1056831) (lf 1056831)) (node (lf 1135037413930401964) (lf 130849266090004) (lf 1135037413930401964) (lf 1135037413930401964)) (node (lf 3490145) (lf 891803990382493734) (lf 3490145) (lf 3490145))) (node (node (lf 163831125229611) (lf 6862900443329807499280) (lf 163831125229611) (lf 163831125229611)) (node (lf 59928551710789) (lf 891789696731332620) (lf 59928551710789) (lf 59928551710789)) (node (lf 1684415537923153974) (lf 747680004871340054) (lf 1684415537923153974) (lf 1684415537923153974)) (node (lf 1080953530431176720) (lf 1108000964973576234) (lf 1080953530431176720) (lf 1080953530431176720))))) (node (node (node (node (lf 1122313) (lf 918841536568459288) (lf 1071965570347876402) (lf 1122313)) (node (lf 1062952877965025420) (lf 8043483061248158040088) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 61028197556295) (lf 8781713105571002810380) (lf 61028197556295) (lf 61028197556295)) (node (lf 136905708437688) (lf 891795194289471510) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 96217938927759) (lf 837761900606865448) (lf 9002956974950468698186) (lf 96217938927759)) (node (lf 134153036562613) (lf 9298113888429124780108) (lf 134153036562613) (lf 134153036562613)) (node (lf 16577650899) (lf 882783596853936142) (lf 16577650899) (lf 16577650899)) (node (lf 3514795) (lf 1062934181702877210) (lf 3514795) (lf 3514795))) (node (node (lf 10268885128) (lf 900827140072210486) (lf 10268885128) (lf 10268885128)) (node (lf 4094124077) (lf 675614712372822024) (lf 4094124077) (lf 4094124077)) (node (lf 1925315) (lf 945840589646282772) (lf 1925315) (lf 1925315)) (node (lf 3506497) (lf 1071946878650040356) (lf 3506497) (lf 3506497))) (node (node (lf 810742502202319010) (lf 1135023665269669972) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 5167980613) (lf 8707502790911056789516) (lf 5167980613) (lf 5167980613)) (node (lf 1144046262788145326) (lf 1062960569982205972) (lf 1144046262788145326) (lf 1144046262788145326)) (node (lf 3449251) (lf 8781559997477323096102) (lf 3449251) (lf 3449251)))) (node (node (node (lf 756688309946753156) (lf 756694358065217564) (lf 1099008059235991602) (lf 756688309946753156)) (node (lf 105015105872015) (lf 7379517368183718068248) (lf 105015105872015) (lf 105015105872015)) (node (lf 16040714383) (lf 1125977980355641358) (lf 16040714383) (lf 16040714383)) (node (lf 139105067163867) (lf 8781541974282720559126) (lf 139105067163867) (lf 139105067163867))) (node (node (lf 79724190736521) (lf 900814494413422636) (lf 79724190736521) (lf 79724190736521)) (node (lf 105015642742935) (lf 115454224113684) (lf 105015642742935) (lf 105015642742935)) (node (lf 5973286937) (lf 7305793436785970806798) (lf 5973286937) (lf 5973286937)) (node (lf 3457297) (lf 8781532969282489057306) (lf 3457297) (lf 3457297))) (node (node (lf 120407060603019) (lf 927843788759089210) (lf 120407060603019) (lf 120407060603019)) (node (lf 12684992669) (lf 6051207670890045292552) (lf 12684992669) (lf 12684992669)) (node (lf 16711753897) (lf 1107975676205760532) (lf 16711753897) (lf 16711753897)) (node (lf 3195211) (lf 9002902910864219226148) (lf 3195211) (lf 3195211))) (node (node (lf 26940786663461) (lf 1135043456478969976) (lf 26940786663461) (lf 26940786663461)) (node (lf 113263121064130) (lf 1107962482066096140) (lf 113263121064130) (lf 113263121064130)) (node (lf 16846315731) (lf 1126030756914511892) (lf 16846315731) (lf 16846315731)) (node (lf 3383707) (lf 111055640870954) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1206988891270283277) (lf 1134996726765027356) (lf 8781560013969997512772) (lf 1206988891270283277)) (node (lf 3288670225) (lf 9298077833243826683932) (lf 3288670225) (lf 3288670225)) (node (lf 133605361361107) (lf 693632410759413774) (lf 133605361361107) (lf 133605361361107)) (node (lf 139105067245757) (lf 9003083047152732979222) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 417819) (lf 927848737299611694) (lf 417819) (lf 417819)) (node (lf 3825639449) (lf 882796795087323174) (lf 3825639449) (lf 3825639449)) (node (lf 16846119067) (lf 8781596013080202592270) (lf 16846119067) (lf 16846119067)) (node (lf 3162407) (lf 9224317877447106904090) (lf 3162407) (lf 3162407))) (node (node (lf 12617752716) (lf 963880282359513160) (lf 12617752716) (lf 12617752716)) (node (lf 12819325103) (lf 738665109035188232) (lf 12819325103) (lf 12819325103)) (node (lf 68727060930605) (lf 111055640805396) (lf 68727060930605) (lf 68727060930605)) (node (lf 3424599) (lf 9003083054849314373668) (lf 3424599) (lf 3424599))) (node (node (lf 97318121808009) (lf 5829873768000938803216) (lf 97318121808009) (lf 97318121808009)) (node (lf 181424653697099) (lf 9002749775282748817420) (lf 181424653697099) (lf 181424653697099)) (node (lf 136905641074869) (lf 738672805079711766) (lf 136905641074869) (lf 136905641074869)) (node (lf 810737552788455440) (lf 1062958370958917674) (lf 810737552788455440) (lf 810737552788455440)))) (node (node (node (lf 7527046280383705464964) (lf 927848736225869854) (lf 7748542346939895201862) (lf 7527046280383705464964)) (node (lf 3959873587) (lf 7600878300367170224158) (lf 3959873587) (lf 3959873587)) (node (lf 102762974726248130400632852) (lf 7748371179367729233934) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 17114816751) (lf 9076536759274302636058) (lf 17114816751) (lf 17114816751))) (node (node (lf 5838921751) (lf 927840490224205876) (lf 5838921751) (lf 5838921751)) (node (lf 1531963) (lf 630578715964833800) (lf 1531963) (lf 1531963)) (node (lf 1794263) (lf 882787994900283412) (lf 1794263) (lf 1794263)) (node (lf 3457327) (lf 9076545771971115532324) (lf 3457327) (lf 3457327))) (node (node (lf 12819095695) (lf 963883580894396494) (lf 12819095695) (lf 12819095695)) (node (lf 466977) (lf 909801896485994504) (lf 466977) (lf 466977)) (node (lf 69826572574767) (lf 891820483057057812) (lf 69826572574767) (lf 69826572574767)) (node (lf 3244399) (lf 1071947978161668134) (lf 3244399) (lf 3244399))) (node (node (lf 24741897609229) (lf 9297870661063897497616) (lf 24741897609229) (lf 24741897609229)) (node (lf 59928551710733) (lf 1071933684510507020) (lf 59928551710733) (lf 59928551710733)) (node (lf 140204444672215) (lf 7748380190965030502422) (lf 140204444672215) (lf 140204444672215)) (node (lf 734173610880778264) (lf 1126029657402867754) (lf 734173610880778264) (lf 734173610880778264)))))) (node (node (node (node (node (lf 1597573) (lf 878296495538143256) (lf 891820483057057842) (lf 1597573)) (node (lf 59926403915789) (lf 5829873772398985314328) (lf 59926403915789) (lf 59926403915789)) (node (lf 112713566560397) (lf 7748515293456293724172) (lf 112713566560397) (lf 112713566560397)) (node (lf 1144050661371822262) (lf 9224119716864478986262) (lf 1144050661371822262) (lf 1144050661371822262))) (node (node (lf 25840603766799) (lf 981874339568369694) (lf 9002956972751445442630) (lf 25840603766799)) (node (lf 33538661834773) (lf 7600842279266732589100) (lf 33538661834773) (lf 33538661834773)) (node (lf 134154714497220) (lf 9224110705267177717774) (lf 134154714497220) (lf 134154714497220)) (node (lf 17114783935) (lf 7748380193164053757978) (lf 17114783935) (lf 17114783935))) (node (node (lf 118209782210711) (lf 981883685752750132) (lf 118209782210711) (lf 118209782210711)) (node (lf 67623924883483) (lf 5534662808028219293704) (lf 67623924883483) (lf 67623924883483)) (node (lf 2089175) (lf 1071939182068416532) (lf 2089175) (lf 2089175)) (node (lf 3359031) (lf 909817289648717860) (lf 3359031) (lf 3359031))) (node (node (lf 270353) (lf 1117005968225271886) (lf 270353) (lf 270353)) (node (lf 1564849) (lf 1107960283043086344) (lf 1564849) (lf 1564849)) (node (lf 1648386740299874350) (lf 1098986069003108372) (lf 1648386740299874350) (lf 1648386740299874350)) (node (lf 3375473) (lf 7453367402570055188518) (lf 3375473) (lf 3375473)))) (node (node (node (lf 1188972293469110281) (lf 963859940656201752) (lf 1062960569982206002) (lf 1188972293469110281)) (node (lf 34637770743847) (lf 6862900447727854010392) (lf 34637770743847) (lf 34637770743847)) (node (lf 12322920481182758551566) (lf 747675606019375118) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 69827243499579) (lf 1098960780235522070) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 113811198828687) (lf 963862690173468712) (lf 9076897073632771997770) (lf 113811198828687)) (node (lf 65424767508531) (lf 738668412871671822) (lf 65424767508531) (lf 65424767508531)) (node (lf 16577650887) (lf 1098956382188945422) (lf 16577650887) (lf 16577650887)) (node (lf 3326217) (lf 891797393312727066) (lf 3326217) (lf 3326217))) (node (node (lf 32437673631771) (lf 954870335600754742) (lf 32437673631771) (lf 32437673631771)) (node (lf 8389107765) (lf 74770146295816) (lf 8389107765) (lf 8389107765)) (node (lf 133056612024482) (lf 1125984577425457172) (lf 133056612024482) (lf 133056612024482)) (node (lf 3162439) (lf 7453367401470543560740) (lf 3162439) (lf 3162439))) (node (node (lf 30239724216359) (lf 1080981571400237142) (lf 30239724216359) (lf 30239724216359)) (node (lf 7822338331541218279556) (lf 738667307118788620) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 13577380161132323012656) (lf 1062964968028782612) (lf 13577380161132323012656) (lf 13577380161132323012656)) (node (lf 3244411) (lf 9002956955159259398182) (lf 3244411) (lf 3244411)))) (node (node (node (lf 9597722763) (lf 837759151358033948) (lf 1108019656671526962) (lf 9597722763)) (node (lf 1071961176731410598) (lf 6198817663272125448220) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 5436465169) (lf 675618012786769934) (lf 5436465169) (lf 5436465169)) (node (lf 9372081034555501002938) (lf 8707773012386257649686) (lf 9372081034555501002938) (lf 9372081034555501002938))) (node (node (lf 79724123619464) (lf 981879287706239020) (lf 79724123619464) (lf 79724123619464)) (node (lf 1107989974287311014) (lf 738675003700289562) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 67626072694859) (lf 9002893891570336563214) (lf 67626072694859) (lf 67626072694859)) (node (lf 3473689) (lf 7748524308352129875994) (lf 3473689) (lf 3473689))) (node (node (lf 981871590655615114) (lf 981891933633462330) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 4228341815) (lf 7453160220494521352200) (lf 4228341815) (lf 4228341815)) (node (lf 16040960235) (lf 891803990382395412) (lf 16040960235) (lf 16040960235)) (node (lf 3391821) (lf 9002920925262728740900) (lf 3391821) (lf 3391821))) (node (node (lf 10920724719606218145800) (lf 5829855753602429288464) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 40136939708425) (lf 6051225687487578062860) (lf 40136939708425) (lf 40136939708425)) (node (lf 68727597867061) (lf 693636808805924886) (lf 68727597867061) (lf 68727597867061)) (node (lf 3539327) (lf 135247849472042) (lf 3539327) (lf 3539327)))) (node (node (node (lf 95118293049483) (lf 878296495940796446) (lf 8781596042767016542276) (lf 95118293049483)) (node (lf 11879702673) (lf 7600815249972386922526) (lf 11879702673) (lf 11879702673)) (node (lf 1089990970819895490) (lf 7748326143371455447054) (lf 1089990970819895490) (lf 1089990970819895490)) (node (lf 139104597409980) (lf 9224480004834669281302) (lf 139104597409980) (lf 139104597409980))) (node (node (lf 3557007381) (lf 981880387217866798) (lf 3557007381) (lf 3557007381)) (node (lf 12416639157) (lf 107760797122610) (lf 12416639157) (lf 12416639157)) (node (lf 1126020317460381850) (lf 9003074035555431710734) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3326247) (lf 9076870025646728658970) (lf 3326247) (lf 3326247))) (node (node (lf 10551816850933027127318) (lf 1144024267454660680) (lf 10551816850933027127318) (lf 10551816850933027127318)) (node (lf 17114325175) (lf 7748380183268449107976) (lf 17114325175) (lf 17114325175)) (node (lf 139104396091597) (lf 135247849406484) (lf 139104396091597) (lf 139104396091597)) (node (lf 3490139) (lf 9224480012531250675748) (lf 3490139) (lf 3490139))) (node (node (lf 11879653513) (lf 7895909104260166680592) (lf 11879653513) (lf 11879653513)) (node (lf 8043708269824413548682) (lf 76969169731596) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1135041812513849524) (lf 7748371183765775745046) (lf 1135041812513849524) (lf 1135041812513849524)) (node (lf 927831143100301328) (lf 1062960569982205994) (lf 927831143100301328) (lf 927831143100301328))))) (node (node (node (node (lf 9463472261) (lf 878300893584719896) (lf 1071964470836232242) (lf 9463472261)) (node (lf 103915460010125) (lf 6641530511643681980440) (lf 103915460010125) (lf 103915460010125)) (node (lf 112713499443340) (lf 7748524300655548481548) (lf 112713499443340) (lf 112713499443340)) (node (lf 13872528070710259515448) (lf 909809593067323414) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 1215997190170869775) (lf 1134996726899245086) (lf 9003074066341757288518) (lf 1215997190170869775)) (node (lf 64324987412501) (lf 7600869301964008489006) (lf 64324987412501) (lf 64324987412501)) (node (lf 65426781003847) (lf 7453232281387094294542) (lf 65426781003847) (lf 65426781003847)) (node (lf 1056889) (lf 9076545766473557393434) (lf 1056889) (lf 1056889))) (node (node (lf 117659959230615) (lf 1116999922052169780) (lf 117659959230615) (lf 117659959230615)) (node (lf 138001528610971) (lf 639585917232857096) (lf 138001528610971) (lf 138001528610971)) (node (lf 2089119) (lf 738675003700232212) (lf 2089119) (lf 2089119)) (node (lf 3473723) (lf 1098968476816850980) (lf 3473723) (lf 3473723))) (node (node (lf 29140078370853) (lf 963886881576763476) (lf 29140078370853) (lf 29140078370853)) (node (lf 104466222612656) (lf 8707809033486695284744) (lf 104466222612656) (lf 104466222612656)) (node (lf 140203907735727) (lf 945864778902454292) (lf 140203907735727) (lf 140203907735727)) (node (lf 3506545) (lf 9002893904764476096550) (lf 3506545) (lf 3506545)))) (node (node (node (lf 92918464454789) (lf 1080953530968047640) (lf 1126010965704917042) (lf 92918464454789)) (node (lf 61026049810447) (lf 8855148807692109463576) (lf 61026049810447) (lf 61026049810447)) (node (lf 113813078204559) (lf 891790796242714638) (lf 113813078204559) (lf 113813078204559)) (node (lf 1702429936633724986) (lf 7453367393773962166294) (lf 1702429936633724986) (lf 1702429936633724986))) (node (node (lf 927837191354310794) (lf 1135014319756378152) (lf 9003074072938827055186) (lf 927837191354310794)) (node (lf 65424633258023) (lf 1098956383061966862) (lf 65424633258023) (lf 65424633258023)) (node (lf 1108003719927611542) (lf 909805195020877838) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 3326221) (lf 1071941381091901466) (lf 3326221) (lf 3326221))) (node (node (lf 6107160603) (lf 1080963977066709046) (lf 6107160603) (lf 6107160603)) (node (lf 12685107381) (lf 945830694041583624) (lf 12685107381) (lf 12685107381)) (node (lf 958533) (lf 882795691481792532) (lf 958533) (lf 958533)) (node (lf 3293511) (lf 9002893903664964468772) (lf 3293511) (lf 3293511))) (node (node (lf 161631833538599) (lf 1135024766928781398) (lf 161631833538599) (lf 161631833538599)) (node (lf 1630279) (lf 882782497342128140) (lf 1630279) (lf 1630279)) (node (lf 16175177905) (lf 1126015363751493652) (lf 16175177905) (lf 16175177905)) (node (lf 3375485) (lf 9003083055948826001446) (lf 3375485) (lf 3375485)))) (node (node (node (lf 13624270987) (lf 927831143905607708) (lf 7748524331441874059332) (lf 13624270987)) (node (lf 1450033) (lf 7379409283991684235292) (lf 1450033) (lf 1450033)) (node (lf 5436416017) (lf 8707538820807587446798) (lf 5436416017) (lf 5436416017)) (node (lf 68727732084845) (lf 8707809041183276679190) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 188437) (lf 1144008874291871788) (lf 188437) (lf 188437)) (node (lf 1107989974220062870) (lf 882795691481792545) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 12765696388745191374874) (lf 9002902898769591320590) (lf 12765696388745191374874) (lf 12765696388745191374874)) (node (lf 3490077) (lf 9224263834251578359834) (lf 3490077) (lf 3490077))) (node (node (lf 85837127663781805736280084) (lf 1144016570873266234) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 4228309039) (lf 9224047651573859532808) (lf 4228309039) (lf 4228309039)) (node (lf 16040943819) (lf 1071947978161569812) (lf 16040943819) (lf 16040943819)) (node (lf 3408207) (lf 8781596025174830497828) (lf 3408207) (lf 3408207))) (node (node (lf 92919941079177) (lf 6641512492847125954576) (lf 92919941079177) (lf 92919941079177)) (node (lf 110514274869385) (lf 9224065668171392303116) (lf 110514274869385) (lf 110514274869385)) (node (lf 8389566517) (lf 7453178242589612261398) (lf 8389566517) (lf 8389566517)) (node (lf 878287698908119056) (lf 945863679390810154) (lf 878287698908119056) (lf 878287698908119056)))) (node (node (node (lf 95118293082253) (lf 819744752982736926) (lf 8781713136357328388164) (lf 95118293082253)) (node (lf 16174686381) (lf 6641611579735509680158) (lf 16174686381) (lf 16174686381)) (node (lf 46734814781461) (lf 9224065669270903930894) (lf 46734814781461) (lf 46734814781461)) (node (lf 115457138711704186634747966) (lf 7231862351899992031258) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 46732801187861) (lf 1135002774548742190) (lf 46732801187861) (lf 46732801187861)) (node (lf 12416622761) (lf 130850541649970) (lf 12416622761) (lf 12416622761)) (node (lf 6241869853) (lf 9076897040647423164430) (lf 6241869853) (lf 6241869853)) (node (lf 3506473) (lf 747687701452734500) (lf 3506473) (lf 3506473))) (node (node (lf 10671579287) (lf 963882481382768716) (lf 10671579287) (lf 10671579287)) (node (lf 9371806279240076607646) (lf 74770146476040) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 1135039063399416012) (lf 111055640870932) (lf 1135039063399416012) (lf 1135039063399416012)) (node (lf 3408225) (lf 945847186716180518) (lf 3408225) (lf 3408225))) (node (node (lf 1342104577880981547) (lf 6346391609265000529936) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 1679437) (lf 1107962482066276364) (lf 1679437) (lf 1679437)) (node (lf 66528440148023) (lf 9076536757075279380502) (lf 66528440148023) (lf 66528440148023)) (node (lf 963877532305375248) (lf 1126010965704917034) (lf 963877532305375248) (lf 963877532305375248))))) (node (node (node (node (lf 13221601413) (lf 900809545872900120) (lf 909835981346619442) (lf 13221601413)) (node (lf 846773498580074636) (lf 7526974227183351070744) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 1695823) (lf 9076707888363561631756) (lf 1695823) (lf 1695823)) (node (lf 16712130805) (lf 1107967979624415254) (lf 16712130805) (lf 16712130805))) (node (node (lf 87420906365067) (lf 878297596123529256) (lf 9224480031222948347974) (lf 87420906365067)) (node (lf 134702859460773) (lf 8855355991966666555450) (lf 134702859460773) (lf 134702859460773)) (node (lf 12618104419557713788950) (lf 9076545759876487626766) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 3416479) (lf 891797393312661530) (lf 3416479) (lf 3416479))) (node (node (lf 84628054252200188107210760) (lf 1144021519816441908) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 137451705688218) (lf 8781289765007005958152) (lf 137451705688218) (lf 137451705688218)) (node (lf 663585) (lf 882790193923571732) (lf 663585) (lf 663585)) (node (lf 3408193) (lf 909817289648783396) (lf 3408193) (lf 3408193))) (node (node (lf 99517413531813) (lf 1080980471888609364) (lf 99517413531813) (lf 99517413531813)) (node (lf 1728707) (lf 6124958620587021942796) (lf 1728707) (lf 1728707)) (node (lf 1144046262788374734) (lf 1107994367903711252) (lf 1144046262788374734) (lf 1144046262788374734)) (node (lf 3277175) (lf 8781541983078813581350) (lf 3277175) (lf 3277175)))) (node (node (node (lf 110511187435657) (lf 1144003925751349272) (lf 1108000964973576242) (lf 110511187435657)) (node (lf 97318524477583) (lf 7600842268271616311320) (lf 97318524477583) (lf 97318524477583)) (node (lf 16040714439) (lf 1071934784021889038) (lf 16040714439) (lf 16040714439)) (node (lf 140204713140411) (lf 9002893895968383074326) (lf 140204713140411) (lf 140204713140411))) (node (node (lf 82209907429036952849072140) (lf 819749701120606252) (lf 9224480056511715786868) (lf 82209907429036952849072140)) (node (lf 93696104730989123407757334) (lf 8657453076) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 5973401625) (lf 1098956382189010958) (lf 5973401625) (lf 5973401625)) (node (lf 3326223) (lf 7305793443383040573466) (lf 3326223) (lf 3326223))) (node (node (lf 102815008792731) (lf 1144014371850010678) (lf 102815008792731) (lf 102815008792731)) (node (lf 12685058221) (lf 1107960283042840584) (lf 12685058221) (lf 12685058221)) (node (lf 16712081609) (lf 1062939679260966932) (lf 16712081609) (lf 16712081609)) (node (lf 3490121) (lf 7748524313849688014884) (lf 3490121) (lf 3490121))) (node (node (lf 100066833784994) (lf 1144034163059310682) (lf 100066833784994) (lf 100066833784994)) (node (lf 179226167328839) (lf 1062926485121302540) (lf 179226167328839) (lf 179226167328839)) (node (lf 16443662547) (lf 1126029657402867732) (lf 16443662547) (lf 16443662547)) (node (lf 3506557) (lf 9224480013630762303526) (lf 3506557) (lf 3506557)))) (node (node (node (lf 42333143965709) (lf 981874339434151964) (lf 9076689904751377694788) (lf 42333143965709)) (node (lf 3288703017) (lf 9371657643955939688476) (lf 3288703017) (lf 3288703017)) (node (lf 1522266157846528083) (lf 9224047654872394416142) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 114852675792889672121417788) (lf 9224317875248083648534) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 221207) (lf 900815593925050414) (lf 221207) (lf 221207)) (node (lf 3825655833) (lf 1098968476816801825) (lf 3825655833) (lf 3825655833)) (node (lf 14698569883) (lf 9076707889463073259534) (lf 14698569883) (lf 14698569883)) (node (lf 3473695) (lf 8781596019677272358938) (lf 3473695) (lf 3473695))) (node (node (lf 10537353356) (lf 927851487487967304) (lf 10537353356) (lf 10537353356)) (node (lf 8523341871) (lf 8707556831907562078216) (lf 8523341871) (lf 8523341871)) (node (lf 7584194637) (lf 3355787284) (lf 7584194637) (lf 7584194637)) (node (lf 3293523) (lf 9003074047650059616292) (lf 3293523) (lf 3293523))) (node (node (lf 101716168335497) (lf 8043465042451602014224) (lf 101716168335497) (lf 101716168335497)) (node (lf 1663051) (lf 7748371178268217606156) (lf 1663051) (lf 1663051)) (node (lf 139104664576181) (lf 9076491721079005593622) (lf 139104664576181) (lf 139104664576181)) (node (lf 878294295977984016) (lf 1107993268392067114) (lf 878294295977984016) (lf 878294295977984016)))) (node (node (node (lf 112711552966797) (lf 900827138461597726) (lf 9003083072441500418116) (lf 112711552966797)) (node (lf 8855234388183685070992) (lf 7600869293167915466782) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 51132995510293) (lf 7231862345302922264590) (lf 51132995510293) (lf 51132995510293)) (node (lf 140204578889967) (lf 8707601877799440515098) (lf 140204578889967) (lf 140204578889967))) (node (node (lf 47832447000599) (lf 837768497676632116) (lf 47832447000599) (lf 47832447000599)) (node (lf 16711622825) (lf 1062960569982205985) (lf 16711622825) (lf 16711622825)) (node (lf 8389369933) (lf 747680004065902612) (lf 8389369933) (lf 8389369933)) (node (lf 3260715) (lf 8707610890496253411364) (lf 3260715) (lf 3260715))) (node (node (lf 105014031999119) (lf 1144026466477916236) (lf 105014031999119) (lf 105014031999119)) (node (lf 499769) (lf 1125974681820938248) (lf 499769) (lf 499769)) (node (lf 1135039063399170220) (lf 134148203626516) (lf 1135039063399170220) (lf 1135039063399170220)) (node (lf 3514795) (lf 909818389160411174) (lf 3514795) (lf 3514795))) (node (node (lf 1417261) (lf 7822131135164449013776) (lf 1417261) (lf 1417261)) (node (lf 42336231399437) (lf 909804095509250060) (lf 42336231399437) (lf 42336231399437)) (node (lf 1684412239320891446) (lf 7231871356900223533078) (lf 1684412239320891446) (lf 1684412239320891446)) (node (lf 1144003925214478352) (lf 1126015363751493674) (lf 1144003925214478352) (lf 1144003925214478352))))) (node (node (node (node (lf 22541666230281) (lf 927831143637172248) (lf 1098987168514752562) (lf 22541666230281)) (node (lf 1062952877763625100) (lf 6198817661073102192664) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 43435743043599) (lf 9003083041655174840332) (lf 43435743043599) (lf 43435743043599)) (node (lf 2056315) (lf 909809593067388950) (lf 2056315) (lf 2056315))) (node (node (lf 113810124972175) (lf 900812295390167080) (lf 9076743951245441122378) (lf 113810124972175)) (node (lf 134152768102564) (lf 639588115115261964) (lf 134152768102564) (lf 134152768102564)) (node (lf 14430134423) (lf 909805195020812302) (lf 14430134423) (lf 14430134423)) (node (lf 3547567) (lf 1071941381091835930) (lf 3547567) (lf 3547567))) (node (node (lf 12349284502) (lf 918834390481076278) (lf 12349284502) (lf 12349284502)) (node (lf 4094124061) (lf 693629111150739464) (lf 4094124061) (lf 4094124061)) (node (lf 1925283) (lf 1062934181702746132) (lf 1925283) (lf 1925283)) (node (lf 3522881) (lf 1098968476816916516) (lf 3522881) (lf 3522881))) (node (node (lf 774711505958748292) (lf 1135023667417153620) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 1459212463857270853) (lf 8781289767206029213708) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 1144045712696787118) (lf 1071967769371164692) (lf 1144045712696787118) (lf 1144045712696787118)) (node (lf 3473785) (lf 9002920926362240368678) (lf 3473785) (lf 3473785)))) (node (node (node (lf 900803498022609028) (lf 774708756574732316) (lf 1108015258624950322) (lf 900803498022609028)) (node (lf 131404458746023) (lf 7600878297068635340824) (lf 131404458746023) (lf 131404458746023)) (node (lf 1071970524325265550) (lf 5682272792713718054926) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 139105067032763) (lf 9002902903167637831702) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 97316511015053) (lf 918828892922937388) (lf 97316511015053) (lf 97316511015053)) (node (lf 135802505322663) (lf 134148203487252) (lf 135802505322663) (lf 135802505322663)) (node (lf 8120901657) (lf 7453367389375915655182) (lf 8120901657) (lf 8120901657)) (node (lf 3490065) (lf 9002893898167406329882) (lf 3490065) (lf 3490065))) (node (node (lf 120409073885339) (lf 954865386523361338) (lf 120409073885339) (lf 120409073885339)) (node (lf 16980091053) (lf 6124994647185017716744) (lf 16980091053) (lf 16980091053)) (node (lf 16644964552) (lf 1125990074983677972) (lf 16644964552) (lf 16644964552)) (node (lf 3244363) (lf 9076689887159191650340) (lf 3244363) (lf 3244363))) (node (node (lf 22542605918217) (lf 1144050655733727352) (lf 22542605918217) (lf 22542605918217)) (node (lf 117661167575234) (lf 1125976880844013580) (lf 117661167575234) (lf 117661167575234)) (node (lf 1126035163149394130) (lf 1108019656671526932) (lf 1126035163149394130) (lf 1126035163149394130)) (node (lf 3408255) (lf 115454224252970) (lf 3408255) (lf 3408255)))) (node (node (node (lf 1207006484530069517) (lf 1144003926019784732) (lf 9002920942854914785348) (lf 1207006484530069517)) (node (lf 7583703081) (lf 9298113862040845713436) (lf 7583703081) (lf 7583703081)) (node (lf 133605361377491) (lf 693632411296284686) (lf 133605361377491) (lf 133605361377491)) (node (lf 139104664527037) (lf 9076870023447705403414) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 679963) (lf 954858789453594670) (lf 679963) (lf 679963)) (node (lf 8120639541) (lf 1062940778772611105) (lf 8120639541) (lf 8120639541)) (node (lf 138003407855819) (lf 9002956941965119864846) (lf 138003407855819) (lf 138003407855819)) (node (lf 3211559) (lf 8781713113267584204826) (lf 3211559) (lf 3211559))) (node (node (lf 1302559) (lf 981894683016511560) (lf 1302559) (lf 1302559)) (node (lf 12819325087) (lf 9002749773083725561864) (lf 12819325087) (lf 12819325087)) (node (lf 62129722466349) (lf 115454224187412) (lf 62129722466349) (lf 62129722466349)) (node (lf 3473751) (lf 9076870031144286797860) (lf 3473751) (lf 3473751))) (node (node (lf 11879653541) (lf 6198808649475800924176) (lf 11879653541) (lf 11879653541)) (node (lf 181425459003467) (lf 747674507313201164) (lf 181425459003467) (lf 181425459003467)) (node (lf 139104664330421) (lf 738672805616582678) (lf 139104664330421) (lf 139104664330421)) (node (lf 819744752043212816) (lf 1071965570347876394) (lf 819744752043212816) (lf 819744752043212816)))) (node (node (node (lf 7527046286980976582794) (lf 954852741804097566) (lf 9002920943954426413126) (lf 7527046286980976582794)) (node (lf 1378133375436881971) (lf 9297978755151535980574) (lf 1378133375436881971) (lf 1378133375436881971)) (node (lf 134704470319301) (lf 8707601871202370748430) (lf 134704470319301) (lf 134704470319301)) (node (lf 140204578824383) (lf 9224110711864247484442) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 47832447049751) (lf 954862087988478004) (lf 47832447049751) (lf 47832447049751)) (node (lf 34638576115755) (lf 5534653800828964536328) (lf 34638576115755) (lf 34638576115755)) (node (lf 1794255) (lf 891795194289242132) (lf 1794255) (lf 1794255)) (node (lf 3522863) (lf 9224119724561060380708) (lf 3522863) (lf 3522863))) (node (node (lf 855771350710796430) (lf 963883583041880142) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 401441) (lf 945830694041829384) (lf 401441) (lf 401441)) (node (lf 62129856700463) (lf 909834881834975252) (lf 62129856700463) (lf 62129856700463)) (node (lf 3260783) (lf 1098969576328544294) (lf 3260783) (lf 3260783))) (node (node (lf 59926403964965) (lf 6641602564839673528336) (lf 59926403964965) (lf 59926403964965)) (node (lf 59929625468997) (lf 1098955282677383180) (lf 59929625468997) (lf 59929625468997)) (node (lf 140204444672183) (lf 8707610882799672016918) (lf 140204444672183) (lf 140204444672183)) (node (lf 878288798956634136) (lf 1099009158747635754) (lf 878288798956634136) (lf 878288798956634136)))))) (node (node (node (node (node (lf 1335435) (lf 783715955561054232) (lf 909834881834975282) (lf 1335435)) (node (lf 97318390243469) (lf 6198808653873847435288) (lf 97318390243469) (lf 97318390243469)) (node (lf 130305886871693) (lf 8707745985290935238668) (lf 130305886871693) (lf 130305886871693)) (node (lf 1117028513516011702) (lf 82466727870486) (lf 1117028513516011702) (lf 1117028513516011702))) (node (node (lf 43432789811215) (lf 981891931754414110) (lf 9076743949046417866822) (lf 43432789811215)) (node (lf 64325524299827) (lf 6862999537914772619308) (lf 64325524299827) (lf 64325524299827)) (node (lf 16376307908) (lf 747675606824828942) (lf 16376307908) (lf 16376307908)) (node (lf 1148555360443678910) (lf 8707610884998695272474) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 100066162573463) (lf 981891933230809140) (lf 100066162573463) (lf 100066162573463)) (node (lf 94905178124558541550665754) (lf 6051171642093026263048) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1761439) (lf 1098960780235292692) (lf 1761439) (lf 1761439)) (node (lf 3424567) (lf 945846087204552740) (lf 3424567) (lf 3424567))) (node (node (lf 1351843) (lf 1135020366734786638) (lf 1351843) (lf 1351843)) (node (lf 1548473) (lf 1125974681821003784) (lf 1548473) (lf 1548473)) (node (lf 140203907735787) (lf 1107993268392067092) (lf 140203907735787) (lf 140203907735787)) (node (lf 3441009) (lf 7748515307749944885286) (lf 3441009) (lf 3441009)))) (node (node (node (lf 1188989886728896521) (lf 963877532842246168) (lf 1071967769371164722) (lf 1188989886728896521)) (node (lf 25841409253391) (lf 7379409281792660979736) (lf 25841409253391) (lf 25841409253391)) (node (lf 12322920481182758518798) (lf 78068144308238) (lf 12322920481182758518798) (lf 12322920481182758518798)) (node (lf 1702429936701104218) (lf 1107967979624480790) (lf 1702429936701104218) (lf 1702429936701104218))) (node (node (lf 783713206245908618) (lf 981877088682983464) (lf 9224471026222716846154) (lf 783713206245908618)) (node (lf 34638307680295) (lf 78073983025166) (lf 34638307680295) (lf 34638307680295)) (node (lf 14430036119) (lf 1125977980355821582) (lf 14430036119) (lf 14430036119)) (node (lf 3178765) (lf 909811792090644506) (lf 3178765) (lf 3178765))) (node (node (lf 50029859676187) (lf 963870386754863158) (lf 50029859676187) (lf 50029859676187)) (node (lf 4094009373) (lf 882780298318872584) (lf 4094009373) (lf 4094009373)) (node (lf 958573) (lf 747687700647411732) (lf 958573) (lf 958573)) (node (lf 3211591) (lf 7748515306650433257508) (lf 3211591) (lf 3211591))) (node (node (lf 1324087980348211239) (lf 1117010366271782998) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 918844288368394372) (lf 747674506507747340) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 13577380161132188794928) (lf 1071972167417741332) (lf 13577380161132188794928) (lf 13577380161132188794928)) (node (lf 3277179) (lf 9076743931454231822374) (lf 3277179) (lf 3277179)))) (node (node (node (lf 10403029131) (lf 900809546141335580) (lf 1126034055449444402) (lf 10403029131)) (node (lf 1071953480082833550) (lf 6346391615862070296604) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 5436448841) (lf 7231799294908138962958) (lf 5436448841) (lf 5436448841)) (node (lf 9372081034554964132026) (lf 9002920917566147346454) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 96766755192972) (lf 1080958479508570156) (lf 96766755192972) (lf 96766755192972)) (node (lf 1107989974287310998) (lf 891797393312587802) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 50033349713947) (lf 7748524301755060109326) (lf 50033349713947) (lf 50033349713947)) (node (lf 3522841) (lf 8707755000186771390490) (lf 3522841) (lf 3522841))) (node (node (lf 981886983818403978) (lf 1080966176089964602) (lf 981886983818403978) (lf 981886983818403978)) (node (lf 4228341807) (lf 8781325793804024987656) (lf 4228341807) (lf 4228341807)) (node (lf 16846266603) (lf 909818389160312852) (lf 16846266603) (lf 16846266603)) (node (lf 3457357) (lf 9076707901557701165092) (lf 3457357) (lf 3457357))) (node (node (lf 10920724719606218129416) (lf 6198790635077291409424) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 12101460473106039095304) (lf 693631311247785996) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 8121131061) (lf 693636809342795798) (lf 8121131061) (lf 8121131061)) (node (lf 734170311808974864) (lf 137447141163050) (lf 734170311808974864) (lf 734170311808974864)))) (node (node (node (lf 112710479093899) (lf 783715955963707422) (lf 9002956971651933814852) (lf 112710479093899)) (node (lf 16174686383) (lf 7895963155152276619294) (lf 16174686383) (lf 16174686383)) (node (lf 1089990970954113218) (lf 8781343811501069385742) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 2089087) (lf 6125057707475405668378) (lf 2089087) (lf 2089087))) (node (node (lf 29139004497941) (lf 981891932828155950) (lf 29139004497941) (lf 29139004497941)) (node (lf 12416639145) (lf 111055640870945) (lf 12416639145) (lf 12416639145)) (node (lf 6241869909) (lf 9003083042754686468110) (lf 6241869909) (lf 6241869909)) (node (lf 3408169) (lf 9224443978236673507354) (lf 3408169) (lf 3408169))) (node (node (lf 10551816850933027127310) (lf 927853686511222860) (lf 10551816850933027127310) (lf 10551816850933027127310)) (node (lf 12819226783) (lf 9002758780282980319240) (lf 12819226783) (lf 12819226783)) (node (lf 139104396091565) (lf 137447141097492) (lf 139104396091565) (lf 139104396091565)) (node (lf 3539291) (lf 91262820892710) (lf 3539291) (lf 3539291))) (node (node (lf 12416524425) (lf 9150287701274697891856) (lf 12416524425) (lf 12416524425)) (node (lf 8634004080183119200394) (lf 891789696731267084) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 2023543) (lf 8707601875600417259542) (lf 2023543) (lf 2023543)) (node (lf 927848735286345744) (lf 1071967769371164714) (lf 927848735286345744) (lf 927848735286345744))))) (node (node (node (node (lf 11074084997) (lf 819744752580083736) (lf 1098986069003108402) (lf 11074084997)) (node (lf 130304812884133) (lf 6715317487938654404632) (lf 130304812884133) (lf 130304812884133)) (node (lf 129756131049612) (lf 8707754992490189996044) (lf 129756131049612) (lf 129756131049612)) (node (lf 113643749955258445950812216) (lf 945838390623158294) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 1216014782356914191) (lf 1135014319085289502) (lf 9003083073541012045894) (lf 1216014782356914191)) (node (lf 64324987297813) (lf 7896134300734210031662) (lf 64324987297813) (lf 64324987297813)) (node (lf 47834326425623) (lf 7748380186566983991310) (lf 47834326425623) (lf 47834326425623)) (node (lf 1056881) (lf 9224119719063502241818) (lf 1056881) (lf 1056881))) (node (node (lf 117659959279767) (lf 1135006073083625524) (lf 117659959279767) (lf 117659959279767)) (node (lf 104466222637210) (lf 7305550239107557474312) (lf 104466222637210) (lf 104466222637210)) (node (lf 1144034166482518174) (lf 747682203089190932) (lf 1144034166482518174) (lf 1144034166482518174)) (node (lf 3506491) (lf 1125990074983727140) (lf 3506491) (lf 3506491))) (node (node (lf 3020234789) (lf 981901277938794580) (lf 3020234789) (lf 3020234789)) (node (lf 1614019) (lf 9076743914961557405704) (lf 1614019) (lf 1614019)) (node (lf 132507191861423) (lf 1062958370958917652) (lf 132507191861423) (lf 132507191861423)) (node (lf 3539313) (lf 7453376409769309945894) (lf 3539313) (lf 3539313)))) (node (node (node (lf 110510650499205) (lf 1116982327987077144) (lf 1062964968028782642) (lf 110510650499205)) (node (lf 61026049777679) (lf 9297870665461944008728) (lf 61026049777679) (lf 61026049777679)) (node (lf 16040714443) (lf 909805195020632078) (lf 16040714443) (lf 16040714443)) (node (lf 140204713140467) (lf 7748515298953851863062) (lf 140204713140467) (lf 140204713140467))) (node (node (lf 1187857) (lf 1144006675268616232) (lf 9076870056433054236754) (lf 1187857)) (node (lf 65424633258007) (lf 90162369667092) (lf 65424633258007) (lf 65424633258007)) (node (lf 5973401685) (lf 945833992576712718) (lf 5973401685) (lf 5973401685)) (node (lf 3211535) (lf 1098962979258777626) (lf 3211535) (lf 3211535))) (node (node (lf 50031738740763) (lf 1116992774085738550) (lf 50031738740763) (lf 50031738740763)) (node (lf 12685107373) (lf 1062924286098046984) (lf 12685107373) (lf 12685107373)) (node (lf 958501) (lf 891802890870751252) (lf 958501) (lf 958501)) (node (lf 3342663) (lf 9076680879959936892964) (lf 3342663) (lf 3342663))) (node (node (lf 100617059377319) (lf 1144031964036055126) (lf 100617059377319) (lf 100617059377319)) (node (lf 47834058006599) (lf 891789696731086860) (lf 47834058006599) (lf 47834058006599)) (node (lf 132507124990128) (lf 1071986461069115412) (lf 132507124990128) (lf 132507124990128)) (node (lf 3391869) (lf 9076870032243798425638) (lf 3391869) (lf 3391869)))) (node (node (node (lf 13624369291) (lf 954852741669879836) (lf 8707755023276515573828) (lf 13624369291)) (node (lf 3288719405) (lf 7600770212876601507868) (lf 3288719405) (lf 3288719405)) (node (lf 7583965201) (lf 8781325797102559870990) (lf 7583965201) (lf 7583965201)) (node (lf 114852675792889672658419804) (lf 8781596017478249103382) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 221205) (lf 810743601377476654) (lf 221205) (lf 221205)) (node (lf 1515577) (lf 891802890870751265) (lf 1515577) (lf 1515577)) (node (lf 12765696388745191309338) (lf 9076689875064563744782) (lf 12765696388745191309338) (lf 12765696388745191309338)) (node (lf 3359007) (lf 9076707896060143026202) (lf 3359007) (lf 3359007))) (node (node (lf 85837127663781805736280076) (lf 918844286085726280) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 4228309023) (lf 693629112224530440) (lf 4228309023) (lf 4228309023)) (node (lf 16846250187) (lf 1098969576328445972) (lf 16846250187) (lf 16846250187)) (node (lf 3440975) (lf 9002956954059747770404) (lf 3440975) (lf 3440975))) (node (node (lf 11342766245) (lf 6862873421732043227152) (lf 11342766245) (lf 11342766245)) (node (lf 13490512009) (lf 6125057699778824273932) (lf 13490512009) (lf 13490512009)) (node (lf 68727329169461) (lf 7748326147769501958166) (lf 68727329169461) (lf 68727329169461)) (node (lf 734173610343907344) (lf 1062957271447273514) (lf 734173610343907344) (lf 734173610343907344)))) (node (node (node (lf 112710479126669) (lf 837759151492251678) (lf 9003074065242245660740) (lf 112710479126669)) (node (lf 11879653521) (lf 6715425577628246376478) (lf 11879653521) (lf 11879653521)) (node (lf 64327135158293) (lf 6125057700878335901710) (lf 64327135158293) (lf 64327135158293)) (node (lf 14093889002893577470014) (lf 7305649328194964455450) (lf 14093889002893577470014) (lf 14093889002893577470014))) (node (node (lf 1237015) (lf 1135014320159031342) (lf 1237015) (lf 1237015)) (node (lf 12416622745) (lf 135247849472033) (lf 12416622745) (lf 12416622745)) (node (lf 6241820749) (lf 9224480000436622770190) (lf 6241820749) (lf 6241820749)) (node (lf 3522857) (lf 7231871364596804927524) (lf 3522857) (lf 3522857))) (node (node (lf 105014032031887) (lf 981896882039767116) (lf 105014032031887) (lf 105014032031887)) (node (lf 516145) (lf 882780298319052808) (lf 516145) (lf 516145)) (node (lf 1135039063399415980) (lf 115454224252948) (lf 1135039063399415980) (lf 1135039063399415980)) (node (lf 3440993) (lf 1125991174495354918) (lf 3440993) (lf 3440993))) (node (node (lf 163830319906859) (lf 6420178585559972954128) (lf 163830319906859) (lf 163830319906859)) (node (lf 44535388921869) (lf 1125976880844193804) (lf 44535388921869) (lf 44535388921869)) (node (lf 69826975031351) (lf 9224110709665224228886) (lf 69826975031351) (lf 69826975031351)) (node (lf 981874338628845584) (lf 1062964968028782634) (lf 981874338628845584) (lf 981874338628845584))))) (node (node (node (node (lf 13221798021) (lf 900827138058944536) (lf 945864778902454322) (lf 13221798021)) (node (lf 1062952877965025444) (lf 7600761203478323494936) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 44535523139655) (lf 8707809035685718540300) (lf 44535523139655) (lf 44535523139655)) (node (lf 16712130745) (lf 1125982378402332694) (lf 16712130745) (lf 16712130745))) (node (node (lf 96216999387275) (lf 810740302842593320) (lf 8707809069770579001418) (lf 96216999387275)) (node (lf 103366442524836) (lf 9298077849736501100602) (lf 103366442524836) (lf 103366442524836)) (node (lf 12618104419557713690646) (lf 9224119712466432475150) (lf 12618104419557713690646) (lf 12618104419557713690646)) (node (lf 3449251) (lf 909811792090578970) (lf 3449251) (lf 3449251))) (node (node (lf 84628054252200188107194376) (lf 837769597188259894) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 1548349) (lf 9002650693891923230728) (lf 1548349) (lf 1548349)) (node (lf 12987084339227268874272) (lf 891797393312530452) (lf 12987084339227268874272) (lf 12987084339227268874272)) (node (lf 3440961) (lf 945846087204618276) (lf 3440961) (lf 3440961))) (node (node (lf 99517145063557) (lf 1117009266760155220) (lf 99517145063557) (lf 99517145063557)) (node (lf 1613893) (lf 639588115719241740) (lf 1613893) (lf 1613893)) (node (lf 1144046262788374702) (lf 1126008766681628692) (lf 1144046262788374702) (lf 1144046262788374702)) (node (lf 3408249) (lf 9076689888258703278118) (lf 3408249) (lf 3408249)))) (node (node (node (lf 110512261177481) (lf 734173611149213724) (lf 1126015363751493682) (lf 110512261177481)) (node (lf 131403519221927) (lf 6715425574329711493144) (lf 131403519221927) (lf 131403519221927)) (node (lf 13893165199) (lf 1098956382188765198) (lf 13893165199) (lf 13893165199)) (node (lf 139105067229403) (lf 9076680872263355498518) (lf 139105067229403) (lf 139105067229403))) (node (node (lf 82209907429036952849072136) (lf 878301994438541356) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 101717107859607) (lf 107756703195156) (lf 101717107859607) (lf 101717107859607)) (node (lf 5973385289) (lf 1107963581577969678) (lf 5973385289) (lf 5973385289)) (node (lf 3375377) (lf 7748515301152875118618) (lf 3375377) (lf 3375377))) (node (node (lf 120407194837147) (lf 900822190994817082) (lf 120407194837147) (lf 120407194837147)) (node (lf 12685058205) (lf 1125974681820758024) (lf 12685058205) (lf 12685058205)) (node (lf 16712081577) (lf 1071946878649925652) (lf 16712081577) (lf 16712081577)) (node (lf 3539273) (lf 8707755005684329529380) (lf 3539273) (lf 3539273))) (node (node (lf 100067236438178) (lf 1135039058432458864) (lf 100067236438178) (lf 100067236438178)) (node (lf 118211393167559) (lf 1071933684510261260) (lf 118211393167559) (lf 118211393167559)) (node (lf 16846348531) (lf 1099009158747635732) (lf 16846348531) (lf 16846348531)) (node (lf 3539325) (lf 107756703334442) (lf 3539325) (lf 3539325)))) (node (node (node (lf 42334217707533) (lf 981891931620196380) (lf 7748542345840383574084) (lf 42334217707533)) (node (lf 3288702993) (lf 7600842270470639566876) (lf 3288702993) (lf 3288702993)) (node (lf 120410953392339) (lf 6051225688587089690638) (lf 120410953392339) (lf 120410953392339)) (node (lf 114852675792886373586534460) (lf 9003074039953478221846) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 417815) (lf 918829992434565166) (lf 417815) (lf 417815)) (node (lf 8120639543) (lf 1125990074983677985) (lf 8120639543) (lf 8120639543)) (node (lf 16846119115) (lf 9224281842053018107918) (lf 16846119115) (lf 16846119115)) (node (lf 3490079) (lf 9002956948562189631514) (lf 3490079) (lf 3490079))) (node (node (lf 12617752730) (lf 954873083104755784) (lf 12617752730) (lf 12617752730)) (node (lf 8523341855) (lf 9224065665972369047560) (lf 8523341855) (lf 8523341855)) (node (lf 7584194605) (lf 107756703268884) (lf 7584194605) (lf 7584194605)) (node (lf 3375445) (lf 9076861023945032040484) (lf 3375445) (lf 3375445))) (node (node (lf 12416524455) (lf 8855121781696298680336) (lf 12416524455) (lf 12416524455)) (node (lf 50033081294923) (lf 8707601870102859120652) (lf 50033081294923) (lf 50033081294923)) (node (lf 139104933028053) (lf 9224065673668950442006) (lf 139104933028053) (lf 139104933028053)) (node (lf 774708755769425936) (lf 1126007667169984554) (lf 774708755769425936) (lf 774708755769425936)))) (node (node (node (lf 6346382602072256233604) (lf 918823944785068062) (lf 9076897070334237114436) (lf 6346382602072256233604)) (node (lf 32439284441139) (lf 7896017198347805163550) (lf 32439284441139) (lf 32439284441139)) (node (lf 64327672045589) (lf 7305649321597894688782) (lf 64327672045589) (lf 64327672045589)) (node (lf 17114816759) (lf 8781388854094412939290) (lf 17114816759) (lf 17114816759))) (node (node (lf 3691241495) (lf 900818892459933748) (lf 3691241495) (lf 3691241495)) (node (lf 16711622809) (lf 1071967769371164705) (lf 16711622809) (lf 16711622809)) (node (lf 6241755165) (lf 82466190835732) (lf 6241755165) (lf 6241755165)) (node (lf 3309867) (lf 8781397866791225835556) (lf 3309867) (lf 3309867))) (node (node (lf 10671546511) (lf 954876381639639118) (lf 10671546511) (lf 10671546511)) (node (lf 499761) (lf 882780298319118344) (lf 499761) (lf 499761)) (node (lf 1957999) (lf 135247849472020) (lf 1957999) (lf 1957999)) (node (lf 3506533) (lf 945847186716246054) (lf 3506533) (lf 3506533))) (node (node (lf 26941055131685) (lf 7895918111459421437968) (lf 26941055131685) (lf 26941055131685)) (node (lf 59929625469003) (lf 945832893065084940) (lf 59929625469003) (lf 59929625469003)) (node (lf 1684415537855774774) (lf 7305658333195195957270) (lf 1684415537855774774) (lf 1684415537855774774)) (node (lf 734172511369134104) (lf 1071986461069115434) (lf 734172511369134104) (lf 734172511369134104))))) (node (node (node (node (lf 40133852274697) (lf 927848735823216664) (lf 1107994367903711282) (lf 40133852274697)) (node (lf 1433647) (lf 6346391613663047041048) (lf 1433647) (lf 1433647)) (node (lf 61028197556239) (lf 675618010907705358) (lf 61028197556239) (lf 61028197556239)) (node (lf 69827377979483) (lf 945838390623223830) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 113811198713999) (lf 918826693899681832) (lf 9003074068540780544074) (lf 113811198713999)) (node (lf 134153036538020) (lf 738667307118895116) (lf 134153036538020) (lf 134153036538020)) (node (lf 135804116164807) (lf 945833992576647182) (lf 135804116164807) (lf 135804116164807)) (node (lf 3178761) (lf 1098962979258712090) (lf 3178761) (lf 3178761))) (node (node (lf 101165338640520) (lf 927841589735833654) (lf 101165338640520) (lf 101165338640520)) (node (lf 8389107771) (lf 738665108095533064) (lf 8389107771) (lf 8389107771)) (node (lf 1990851) (lf 1071941381091704852) (lf 1990851) (lf 1990851)) (node (lf 3547567) (lf 1107975676205875236) (lf 3547567) (lf 3547567))) (node (node (lf 810740302977712260) (lf 1144030864524427348) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 117111747322053) (lf 9076437672385918910476) (lf 117111747322053) (lf 117111747322053)) (node (lf 1974385) (lf 1098989367538040852) (lf 1974385) (lf 1974385)) (node (lf 3539321) (lf 9224281855247157641254) (lf 3539321) (lf 3539321)))) (node (node (node (lf 900812294115631236) (lf 783715955829489692) (lf 1126029657402867762) (lf 900812294115631236)) (node (lf 131403384938639) (lf 7896026202248525037592) (lf 131403384938639) (lf 131403384938639)) (node (lf 5436465229) (lf 6051207674188580175886) (lf 5436465229) (lf 5436465229)) (node (lf 140204578660539) (lf 9076689879462610255894) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 97316511015049) (lf 927836092177694764) (lf 97316511015049) (lf 97316511015049)) (node (lf 135802505322647) (lf 738672804677034006) (lf 135802505322647) (lf 135802505322647)) (node (lf 1794139) (lf 7748515294555805351950) (lf 1794139) (lf 1794139)) (node (lf 3375385) (lf 9076680874462378754074) (lf 3375385) (lf 3375385))) (node (node (lf 102815008776331) (lf 963872585778118714) (lf 102815008776331) (lf 102815008776331)) (node (lf 16980091037) (lf 675614713715015688) (lf 16980091037) (lf 16980091037)) (node (lf 16644964520) (lf 91262283989012) (lf 16644964520) (lf 16644964520)) (node (lf 3260747) (lf 7748542328248197529636) (lf 3260747) (lf 3260747))) (node (node (lf 31338833174537) (lf 1144052854756982908) (lf 31338833174537) (lf 31338833174537)) (node (lf 117661570228418) (lf 6051207673089068548108) (lf 117661570228418) (lf 117661570228418)) (node (lf 2007157) (lf 1126034055449444372) (lf 2007157) (lf 2007157)) (node (lf 3441023) (lf 129749620244522) (lf 3441023) (lf 3441023)))) (node (node (node (lf 86321394720907) (lf 756694358199435294) (lf 9076707919149887209540) (lf 86321394720907)) (node (lf 7583703057) (lf 6420223629252828135454) (lf 7583703057) (lf 7583703057)) (node (lf 8929206034056162730178) (lf 7231817309306648477710) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 139105000128748) (lf 9224443976037650251798) (lf 139105000128748) (lf 139105000128748))) (node (node (lf 679987) (lf 954870335063883822) (lf 679987) (lf 679987)) (node (lf 3825541145) (lf 1071947978161569825) (lf 3825541145) (lf 3825541145)) (node (lf 120410684874907) (lf 9076743918260092289038) (lf 120410684874907) (lf 120410684874907)) (node (lf 3227943) (lf 9003074042152501477402) (lf 3227943) (lf 3227943))) (node (node (lf 17044242358287) (lf 1080973872671359048) (lf 17044242358287) (lf 17044242358287)) (node (lf 17114325179) (lf 9076536749378697986056) (lf 17114325179) (lf 17114325179)) (node (lf 7315497005) (lf 129749620178964) (lf 7315497005) (lf 7315497005)) (node (lf 3359067) (lf 9224443983734231646244) (lf 3359067) (lf 3359067))) (node (node (lf 101716168319113) (lf 6420169578360718196752) (lf 101716168319113) (lf 101716168319113)) (node (lf 181425459019851) (lf 8707610877302113878028) (lf 181425459019851) (lf 181425459019851)) (node (lf 1135043461982863572) (lf 7231862349700968775702) (lf 1135043461982863572) (lf 1135043461982863572)) (node (lf 837759150552727568) (lf 1098987168514752554) (lf 837759150552727568) (lf 837759150552727568)))) (node (node (node (lf 7527046286980775231620) (lf 954870333990141982) (lf 9224281872839343685702) (lf 7527046286980775231620)) (node (lf 1482805) (lf 9297996769550045495326) (lf 1482805) (lf 1482805)) (node (lf 134154714497220) (lf 8781388847497343172622) (lf 134154714497220) (lf 134154714497220)) (node (lf 17114816703) (lf 747682203894595610) (lf 17114816703) (lf 17114816703))) (node (node (lf 100615985504407) (lf 954870335466537012) (lf 100615985504407) (lf 100615985504407)) (node (lf 32439015923739) (lf 630578717978099720) (lf 32439015923739) (lf 32439015923739)) (node (lf 2089179) (lf 909809593067159572) (lf 2089179) (lf 2089179)) (node (lf 3277107) (lf 90163309264932) (lf 3277107) (lf 3277107))) (node (node (lf 270367) (lf 981897979403911246) (lf 270367) (lf 270367)) (node (lf 96718788214909369626001440) (lf 1062924286098292744) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 69826438094895) (lf 945863679390810132) (lf 69826438094895) (lf 69826438094895)) (node (lf 3285391) (lf 1107976775717503014) (lf 3285391) (lf 3285391))) (node (node (lf 33538124898317) (lf 7600842263873569800208) (lf 33538124898317) (lf 33538124898317)) (node (lf 100344827939109294114947140) (lf 1107962482066341900) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 136905775308983) (lf 8781397859094644441110) (lf 136905775308983) (lf 136905775308983)) (node (lf 756694357796782104) (lf 1126030756914511914) (lf 756694357796782104) (lf 756694357796782104)))))))
set_option maxRecDepth 524288 in
private def p41299 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1c2e3d8870a8ebf1eec3af46a18f461a82299c7770a65145e3b885168edb1dbc28b476b8eda145a38dc76b0a2d0dfe38d837e8e331c641bf50fb871e43ea0b1c17f02c505960bf816482cf05fc0b3416182fe058205bc185016d05a60bf8168a3330e4c8cc51fb865e455a32bc3250cad464e0c29192a2e71a3c8b943a7871e0e9a1f3c39307cd0e961c783a488c70e542314461872a118222fc39508bd42de34790b687470e3c1d143bd87220ef21ddc391077511961ca846488cf0e5423343e387260f8a1f5c39307d506ce0c481b287cb0e4c1f243e987260fa20dac189036906de0c481b6836306240d8419d830e06720ccc1870331066e0c3819a8343061c0d046cb871e1b2a374c79b0dd147e673591c71bb91ee633384bf0c9619c417d87b903e21eec10087138e260dfa38ec37f0e3e1c728fbc16b015147d621c83bea3e7378473791f182d645ba8f7c0bb014d471e02591c68497123426290d2848f091c1c2824aa3db0e3c8ac47a98b7614923a0c62d0f521d028f5c00d0f4147a6150848923851ad638886b4a3cf443c0d646b38ed21aca8f2c4930769478e016800a8ebb1d443c5875c8f2b137c1f5477f8efe1e523d3c77f0f4d47861da91df8e4e1bc28eec41d2385476e1da85830ef61ca28ecd0ff0359473e8e983b48f27473c394477b8f261dea8ebc6690c59475626583dea3a71ca48e8c669239f1e4c3bd8584a39b07ec0f847ab82d6043a37cc6f90c5a1c443d551cb806e02a28e4c6690b09471e0b580aca38b1cec2c287798f461de28e1d0f10359470624483b4a37f0fec1019104a37b0a840d65105a20a07c28ddc26b018d46e62c191b787b646d686b8780a3670ab418081ad218207b28d8c273019146be19f8662a35b00340aa45a58d1e16928d5c5dd0cc146a6135821aa34f0cac32a51a58d9e1afa365c0110d95468e08182e9023946862a2859ca33f14d429b803e8ecf0e6422384008d77145c35d81688db3059426687670db1467625a80f30225195e34584f10b9e195a8cdc28b051e35aa8ccc04907c9465e37281aaa32b1e3435ec7750d79464e12f844f0169460627c9181231e195a8c8c4f90656195c0a6918f8f6a1b363ba86cca31b16c4292518b87221492863c3910b6a431a34ec69d0db1441e88385a6a3130f3401f5187860a07c2375c2dd030212f407381128d8b0704362878b0dd51b060c186c08d871e6c36147178e2e0dfa88cd1190121459e8b3837ea30b060c08b80b90d731b0c3cd86b88e0b1eec38247738302049c3b9814ea307013400551818656054235dc6cf0ed51a6634c86ba8ecf1a743b347858f0a1b3e3dd86ce8d83045c36081508f231e8c3c8517f80c2002a0cfc187033d1b2e1e883a68d831b2c3d886c08f131a643c447338f161cca8bec01300151bbe34e86eea2f70e7c2435179809e002a8bbc531038d45d63908724a2e7097c22785a68f5f1ec43d747238ed21c8a8b8c5b50a491b1e34e86c6a2df012c0a4516d86220522877c16b02891e86023800a8db7009c36d869f8f421a7a372c6e521de0eca8b5c4a1077d45a6025800aa29f45348a751678d2e1c5a1dfc391077d04e609c800aa2cb011c03d5163866e055a380c5170e0219ba8b0c5170ce61c0689d876a8d2b1a5438082908f330dfc3cc8716a2bf0cc48aec3590719450e1b09142a1730e2c1c190b8a2b702240438a20a2b316cc292515784c2086a8aac39f07a544061139100a2a70e7c20651519452021451a47158e2a0dfa8a7c1b703d10ea61c783a8a27b44f41bf514d830e06240f443ab871e0eaa8a5c391001545261558d50a28f011c03b51458b6e180a8a1c1af05852a0e344868d15051e6630886978d2e1e623b9c5170d961ec43b6469b8d361dcc28b51419e7a123c7a847498eea1d2289fc2d10bde0dfc339913d8e2644ee3dd87b89ea73d4c2638f48a2730c0c7db51378a8e15ca89ac5470ae144ce1348335032a0852381c79b0e0544c62db8524a25f0cd414c512d866a09a41c6512b8a8e1492894cfbf0a4e3f0a893cf7d224b149c7bc512386b20c3a890cf630a4e3d6288fcd5f0a4e358a88ec5271e81446e1ed90d903e144661ed86af8d5e1e8c39d5117871e14923d4c7690f51445604991138d621ca2888d0bf0e75442e195910aa21f024c36f86b18f261ac2384c7bb0e1144362a5852487730e441dc46738d1219ca885c68b09f20dfc0a887150f621b2a884c68f0b4a441e1bf87890f161c623d2c7930f491d663dd87588e971e143dd874aa20b43641ee51038d2207ba880c69121f943fe87583b08e5b1da439650fd844e07ca87dc04521bd43e639781f30d271a4c37c50f787be43d686c81f2a19f433c1d850f38d261b92878c6e5076a43be349872ea1db1e8c35750eb8e5a1da437150e98e760f7a39ec7930e79439e1c98015080a0eaa3aac7690ea943961e5853ca1c708a40f750e1845e06b286fc01500151a9e3d086a68dff1dfc37f50dd8176011405550dba1ae0f7a86cc6f721af1da43a050d58836434e1ef90d1876a433e393873a8e431e8439046dd845242ec348c6f10d221b740d450cd808a002a393c7a30e4d1bce3c986f2a197430c0f950c98d221b740d650c78942119a862c2292176430e0d690c18de242fe3d186dca17b106c1da50bb845207ca85cc189048542de225825d0b49) (ReplayFast.packedGroup 6 0x379463d80db1ce61eac8e3816b082a04241d882e907820b141d485430cfa0c342eb8642a54712fc1f683dca41742fc90581aca5430f041d98489253f134c906520b843e482a94ec52b247e080477985bb0a4e4a4c77c529b85f6192a940d28107bd4a2e294852b25154a6623e83a8a5174a4494552979e564a567ad929388fa4a32948c4d309324832947c3cb086a0eea946c4d308c9497e23e925ea51708049438f26a51347b42938f4ea50f0f2c923850307754a1623e83aaa5070ab45a05281897e1224906527f8a8214f493ec2f50c3549ee0f3861aa4f30f041d35277879649d600a83a6a4a311f4231520d8b76119a100c5290401437e0eb81b2840314ac100920c977f075c15b81b484032efc86f9251040249be20d83db0e7647ce39390bc84030804295925124de493a86fcbbf040214ac928926f09121234248920f01ba062473790df040649d40f792730dee105420f90d718ee0f743d591c723e60adc11a921aa4eb087c11681b3036e31dc17381d32436499a5dfd27507f60804295925124de062493b86f70abe07bc0f8822d05f603740c480df01b22efc73550df871e437a5dfd1911726499c5df5277871e1cb406e90bd21bf2f4c86f8e6ea4eb0fec100852b24a249bc1c78189091a2f4c00a87a101ba39ba937c5770aa60f2c92383bb0912105493783db0e761e44939821f036606dc0e982a10bea182c2d7853ca4df0fb41fd83a7002a034c5d2526d870a0e2c11b81d3058e06c2935c0d301b233ca928c2010a56149c0c492510a964842934c54b23d949862938f3aa48b08dc903c1d303651d5606f855781a635a222ac6b30ded08069038201248a14ac934822924d649b422a80dd0aae1bc437b90bf21ae0f6c1ee84150836107c7378c7724aa012c6f091f302d6471c18680a904ca09122abc22903de155c8dc841b249d115611483ed07f6157c2aa81ef0de21bdc3bc87550b06106c1eb8bd324c21152936d26b091a493a935c22924d649b4937927387b646e43a1855724e31a4c0f7526f8796469a936c3ed0abe15540f786f10dee1de43aa858307ae115423483cb0745191e1e583ba8c8b191c28c8644a4d7122492352698a564842933c4db23e1499611681eea4c700441d4526188d2497e00a83aaa4ab0ac40d65251a3da037c78e42018402481e2958529241947ce25f84c723e547e636b837e840349148fc80d904060804928852b249e157c913925501be31cc6ee8bd1008a005406e8e6b02d6481c0f986f10dee1c9c86b83b3076a0f741e08415097e0e9c054806f0289481e06e8e6b244e31cc17d84db240d4956913854b043e037c6398ddd24aa1c9c1da925d882a496e33d859ca4ab1cec1ed80dd082a49528fcd24504024944295852701b2152c92d86f10e4e42fc3c880dd249e0ecc1da83c1082a10748fc821f035a06a415681b918e639ac78e85430472186426d9228a3f3167433385f7055a47e292dc1f103de087c113924f01ba0bec06f8c731bba39ac90391c7097e1054869520b8e4e1e4490583b4a4b31a5c3df51f9a3f231ca92ad1c71cd5481e6ee91f11cd50806295854b0c3a0f2c1dd80dd082a10e492a8227240e07cc0f782010abe0f6c39d90ed217e024c0d6834f055a0ac4183870f0dae059292bc6d70e1d481e1c786f721ae0f6c29383ed07f60e9c0018015240e2f1292ac0df18e5494e11381aca4a31224923848d0a56493e06f8f12a49b430c0f7524b81a62eaa924c7510a2d491e1e583bca48b14ac06f8eeca487149c77c52418a5648fe2948eeea47b085c466523b858a48e61748108a46f1bcc0f75235844e07ba919c0df2463034c6b9522f83720672916d05322163312915c1cd033148a690d865aa44f107486883daa44b1d0c1ed522382d6029a910c1b7036605bc90fc2e7058d486e185921a8cb716cc2a5864b0c9219f432d838ca43b0a4c0e5819ea4370c341c65219867e056a3cbc7970f5e194a90bc237242b07240d9521381620172908c0df1e35483e24684911bc1483606f8f10a4171054904c5f70cce1672903d1ed21be2f6a902c489240710541df52018d561bda86fc04721bd47fe11f81b2a3fb0cf433251a7882a0eea8cec23f238d46460238015071e002a3dcc54b0722450a154c32f04350a9630e85f50be20aa415287b8a313471c8f8821f05f607ca8c0c391225b061c896515b802e06828a8c3db07820fb41d35143830e456289fc3fb07b544b600987a0a21710741da47bb8b461e2428b47b1806a03223d1c351227d1b660bf86d88f3706048c0477389da1dca3cac2e722851e2e0c091908eef456c8a847758302442a3b8c04f0f291dbe00891888ed3060c8ce476789de1d9a3b2c68b234d1c7e176912c8c271a3430946118d1a1842306c68d0c19053e0c0814e829b06040a6415183020542337c6890cdd19c634486708cdb1a2433640b3830a02ca307c68d0c1d194634586508173061405c40b5830a02d22d0c68f0b41169e34785a6822f060c08b41138306044a08ac1830229194e34586528c9f1a2c32746558d1619522d1c68f0b451bf638f86fc8e6b1dd43b247118eea1cd236bc7750dad1ab638886ac8d4b1c4435246ab8ed21aaa351c7690d451d463c587508e8f1e2c3a346fb8f161bea3adc79b0eb51cc63cd87308e0f1e6c38347618f621d823a2c7b10e89)) (q (ReplayFast.packedGroup 6 0x17c410081870a4e47b47d281cf242e005c0ce819f036606d419a823d05ca0e322f8d233017a08040c3854b0f724afc96185290a4e17c40029159251517c610085270a5212341d685f1037207840ee81a90dc61b7c39690d70de603740f781f30abe0bec1ee84bf0cb648b475e91f11c6a03346c245f1891a152c0ce819f03ea0cd40f786f10e4e1e4490592b722160ed415683c1082a150c2a0860b05e216ac2f886670b3a32a4120838ca5870804246854b030e0e3c00b80dd23da149c06f8eaf25861bc40f7820323222ff2961c72722164b2295fc7b9017a1d54100854b030e47b429392bf039e4b1295fc017091a06740fa81ef0de21c9c88580df1efa32d411f92708f734afc3dc852925854a5625f865a8f7308043dc9294a57f08042a5818723da4a3c29392bea59f073c0c39159000a067c0ce921d25770cd41c647558a521d5256cc46b1a9d02f605e8ad9257602f456c8201043e49c47d1822719b640c400b838f030e036c8b48ed4a58f393c0668da6a5830bbc08e508584da16ba56cc21f15b2089c8428529255f4024952c0d11afd49760098bf6a45303445d950858a9608040c3838f002e47b42938cdd2066036c8b48ed695b308049388ad915b714a47c34ad9840249c42a5818723da149c7d242a58a9608040c391ed0a4e421205ec201043e49c49528187017a0a942468ad915b64aba764c77f0dc12b6e56d80df01ba3ab256dc201002e0e3c0c3916901be32ca56cc227244e14a406e83fb1f163a248c88be0854b3e5411382a50a524142152cccb0402005c1c7818722d2037476440bd8402149c96380df017a14a406e8ea2817b080429485272582087c24692c724e20a9456d80df2452403c05e82b115b2386205ec54b24161cec92e81870a96456400283db07be0fec25f80bd17e148a606f8ca895b714a4100927101be3dc256cc43b238d0a96246854b0402061c113841d0446442c56d8ad91f1a0374394872b0b66456474086f30e7a1dfc00283df1ee212fc15292290c160774965c5ab0a7d4b1e10f92710a96061c8f692c725964b3606f80dd1d5d4b2e00b838f030e037c964d16919694b1e11392c581be3df2960c5270a52152c95292c1258502f691481dd0b5602f41038274a587037c80252c18402061c8f692bf81be407295ece3d019a364a95ccca9078a2c3295bc48d07654a9610f820124e24a9495b8fa3044e336c95c92bb8a52419295cc4370c8d4ade10087b9251e4ace294852720cd4a969529287255f14a40698d82a54b08043dc928f252b14a4293928b81be403a938c1cf036544f689e8670a4cf166413980aaa45348a492fc1e123e70a4c0cf51c181be3dca8c4c01321992f6e06f80d31a8118ee101805c8beb078c1e78540840314ac294929b0a4e4a2c100852b231217d431d8554979f49c43a145f5a31214ac100928b043e08a41168bcf0a4e16ec5ed8203238217d431dc41b251a3cea2fac3db22361cec17d87270f2247cc2fa91e50c7611f46f59267254918ee2dd8463091242f22fac1890b760e5479d847d036e14942328463054218ec24485f50c16177a8f9c5bb190211f423284e1255d47067788ef9083611f41ed84630e7612248f94bdb8b764a540c492b308360f6c39d872724be43ec5ed847d2382118a92fcb931902005423e83b107820ea25e7c52707da0fec5e7818924be43ec2dd929317b5497e5c9925f19012f3e5e7925f1df14ad61ed855d0b054ace63b90fb17a54a5677c928d88fa4a32100c52b04023c5c939c0d11a65155693985550abe160c0f792898d261e0a940c41b250242f28c4c52b231214a4795852b23124a242dd85272529498e1e89262a563128494f5189a51216ec1ca918903124432957cc5705fe31ca040c00d018d01f6040800100f94ab61b08248a5571924954c4ff0c854a8632586410666199294ec00d00814a5e175861aa5134624100852b1e9a4a242948f26a513152c0c482012511482620e9150a31314ac945929d0a52149c8c485bb24124a5a946c5bb25194826294920925373c4494cc0d11a5948262dd852724120ab49498f1ca41314a4293854b24124a642dd92a10e521cac39786f30efe43cc95481ad0912087c2fb86670b3a10541ed83df0abe12fc94d81f0a54316ec95083dd097e1194955847d1e394a862dd83950a96149400183ed25420e9a955c5bb08ca11f40688d38a53316ec1ca854b0a4a000c39d8727255212241d9920b07820ab478892991e394aa62dd8463241a1384952847d1e224a9e06d8e6ca54b3c7492dc0db1cf148262dd8f2325263cea8c4c5270a524a74945852b04023d347938f351e9e152c78b82ad254a4624394872b0e5e1bcc3bf90f3035a087c1138c7b24b60f6c1ee8415254e482292dc43b24b54626100852b253a3d342948f2725163cd42938f4f254a152c78b82ad0b66445c0019151082a107463d91890de242fc90581ad0926036c10f8de5238e39ca8c4c2010a564a2c79a929d0a523c9c2938f4f0b663d342a5911700064a948a8841d18f6105478b82ad0bce496c1ee84bf254e036c7399189095a0b3649382c9859a0e0c16452a7897e107463d8415092637948c480db1ce5496e2a5855f03de087c92d5151a2a20ec2952c54b1e2e0ab42d991170006179c39d8727217e482c0d681ab0912124c10f82270372) (q (ReplayFast.packedGroup 6 0x19523cbd32b0ce1184e3cb8612a7c316fc30953df8eda4f763ad8494a7b703c416a91f902d14f6618184cb23aa19a43a053d7819e037469953d5a7aa34e42368f2ca7ab11ac2378d2c949b06040c2817f13b600d452653d3845a160a94ec0c7253a03229e8c07502b54f3e13580caa79b100c1f453cb85824dd29adc41f045e4d6a9e4c335052d4f1e19e826104294f162db85470c954c4e98981f2a787151c2d986590c914f06023807ea77f086445e50ef800243ba9dec3930ee2137c9ddc51908cd0f9620283e4a543153c95053b98a0648329dbc54d07d5433600690cca5c74dfc97153b5879615029d9c1cf0a8149e693c83b0a76319d42ca53af8e5a0ec298ec72d26391b2630a85e0829b05340b286cf0d914eb61ab8166a7570cac32953a985da0b940da53a7802608440d053a5809605ac98453a3879e0eea2e9c53f05e2174c14d421da37600ea10cc219071208729d0c2e5033d4e7e12f844f0b491ae617184bd022a1ae405b539d810a0d4c0b4539b85c6183a9ccc499077d083610782090719081e103820d071946ae19c91aaa72f0efc282859aa72b1ebc37353938a9a10cc1f3538d857606da975d21701850a9600781cd260a4bac90b819f047a4e3415252bb839a003c938819f260a4aec0da539181221ac49c7c72907614e36007938b05de067a9c5c0c700754e169c29389a712107c2109014a713409c20e901a832f065c0d953878b8a38929c2ccb31956106c6565383839e0bac0da538184ca027c063537f89fa0fa29bec4fb077d4dee0d082ed03394de600781df03394dde00781df033d4dd611f81b6a6e7067419a819ea6e3073c0da522b801e48aa9b7c03302414db6333864aa6d70bcc083536989fa140c233536789ba48329b2c1d903654d8e20f83dea6c310342b8535f866204f40ab535d883e4d6e1ef86af01254d66285850d0b394d5e134832f07194d560e785428d5315bc19c86608d431a84354535387e60f6a9a8c595013e165a2ffc5ff252d4d262ad9348a69f152c8ac534d894616e4231518f81ce12d4089414f89f201642b0814f231e19529a5c0ff02394d2612c85a2a5c7100c9715347867a15ac331534585ee04829a1c27301954d062b185890b5d4cfe006815aa67b048499dc6cb090d4ce625583bea403080c31d920103dd49d62049274a66f16a429e85d90add4cd62d4933126670da42ca53318b521662997c5a90ae10c560eb82b903690c4e18083051a250a7e189838106290a7614f838705394cb62f78584a6574bb42d2470186ae1c02525c3570ce1283e52580f3141d2a5e89d8670952b2a5c54a53298406446a993c0bb00794c9617184bd0c221e762d287890f394c8e00b819ca64300342f8531f860a07ca98ec3c1076147de02591f6a6371284233531989960c1487b531784062f3a98ac04f09be0fa2989c45501254c46024840507cd2a5e2ae855b152d4c3e1e0930d883a433a985c48907654c160079304a613056c0a15307855a470a981d3030add43d687a83daa60b07340ce530383ea0fb45e753018a8a14925e7cbcf07b51be637c81f2a5ff1e9c37a52fd858e06d297dc22f03514be6478857911d14bde1c881890a4945f60c3917ca5eb00bc06552f38f5e1daa8c9d173232a464a86dc04b028601a405345f3a1b61bda2e0c5c10be54bc620d90cfa19e0f6a977c18921f54bb63c487c0a5d707340d952e98a8e450a973c5490092101c1f352e58a8a1652971c54907cd4b8600b83a6a5bf0cec10d52dd84ce16ba96dc03905e60482957c5bb09c211923aac3c10a8102f605e85290eaa4aba96cceb725af036c80452d586c24b4e17482c4a313061c8c452d181a634523aac0bd0ea94b3e05680a9257f099406552b7815e01722aac41b07b502f605e8201002e4b1495b9287257e4b3c06d8554a20708a488145559eee08a42aa841b202d4b3e74292c91d894afe10080bd256e4afa964c2290836155295fd287002e4b1492e838f030e4afc1148555083645a466352bf830e45a464752b78402005c96292b7257d4b160e792c3a4e206d40ce819f25770984172836125754afe05e80df250e4afc11485550836037475252bf81ba39fa95bc201017a4a1c00b838f030e037c8b4925d1956106c2aa821f045249c464352b386c20b1a94ac16f047602b2949c6ad0e85497620f822d0aa930263d78714817b080492e80bd002e14a4771900c817b302492e80bd0a52149c80685bb25264102946d11107b5302692e852918123b8a60ec0db1d75302692e80bd0402036c9438527030e30249468c1c9dc703446c14c1da11e3b8c270855f241a339c24492269813149c294818707da0fec60e9285181217c475d528f86ba0c3a945c46908c5307660e85f11dc5497605e85bb072a08040c3910ca46716ec1ca920aa45f1224916c4e12419482e0c38524a3db0ac46224adb83ea48ba32dc415076917c61ca87a08abf0e548b440bd8be202f481880d11b4d0a9619a8261071902f62f880bd0402196c1528529256647b437186df21ae1bcc0f781f303ea080c2af82fb15b60f740f081dd252947b60d682ad20112b6e0ce87b9802648a492e42a58402152c0c3838f002e47b494782a50a4e40cc15680db035a3b5c371872d21ae48248b48cdc8cb7152c2f882010cb62b6c9229271047a4b3c959465b8a96) (ReplayFast.packedGroup 6 0x3405d803eaae30bbc14c556f812612fc17d815d029155b625f8148aad713641f5544180925102ab4c5291e6d52fe1c994beaacf16cc2a392f6aacb0cbc18755638cb21902ab0cc23001e2c0aaafc42b077d55760e79412aab74e8c2819438aab30e4c0c4854f22b1555e0ec81b4a153131c8545555830e44aaaa9c1e3001e067aa65c3cf2995554610f9270aa9f0014962554d8a061822a5dc04d085a52eaaa5c18923070e4c8c15549885a0efaa7fd4ff2a1144de32c9136aa8f0ab492955458b5214f2aa1c52f1f8538f62978e3caa8314c4789553f8cb215baa84c727217e0ec4a8481a8a9eb16cca7a54978a9e525aa3cc54f28f154f61589252aa7740ac81e92e717fd54e62a48fbeaa6f067c0d081cb040d54d615e823b036d18a6344868b0c5154ce0dc8540aa6315348c646c98b621b22a97c549231954b63678168aa5714a47fc552982ee02a2a93c5b10c2a177aa92c5292031548e0f19412aa43131c7f6507f899241faa8fc6590ad95476298852d1cf1546e2988f14aa2714a4a8955198a5a3c72a8bc52d0a623c72a8ac52d1ae9544e296903aaa233b249fb550f84de0322a86c6690df1542e2d48540a407480c8e4550983721d52a83c2e705893be62968ef8aa0b14b47b05503845a4c7aa80c52d1e1953fe2cf8582a9fb14b469c54fb8a8e4562a7cc1f50ae153de85f90e0a9eb19642f254f3855a4382a78c5291b3515d629c8574a9df073c0ce54bd8b6252f2a76c52d190153ae2968f62a9d314b47f454e78a5a36a27fdc3031ff55396179811ea9c708b40f954e1898a0c0487b47598eb2125a98cc229263133962968ce4a9bf14b46df54dd8a5a36c2a6dc52d1ca15366294852d1cad535e2968e62a9ab14b470954d38a5a38027cfc4c71f3d534635481a0a46f08a491b4e8d855e3a323d4c54b0f51533e15582af1f4d52f624094bca97752ec1df54cd8a12180aa65c61527da53262a194c784e216baa62c5b12979530e33994c182d21a7634e87c4a97f153c89854bd8c2a178aa5dc42d286952e620a9338a96f08a40f78adb035152d630a8602a967132c1ee54b186023a3a9cbc439047e4e5aa48c54f292151062a694409d1b37541558e8c9e1f0bfc1818f0ea95f153c3d454ad851a3ceaa55c32d053552a61588d76a5d70b4c97554a783fa07baa52c4791ab9528e1c3811ca94310dc1df5083883e420aa4fc4e327e952761c28216a9371294a4cc435077d525e27183e8a92b114405e5493883e46e2a48c4d7291f10a41f5548d86c2090aa45c2ab21c152261818fe0a90f0abc9fb50d3883a434aa42c1d923fd520e18081f2a8171a5ca055481840607c2a3fc28f207551f613780c6a8f711b4a3d47b588da11ac6d847358e6a1ed2363c6c70f6d51de1e09476a8f711ac6b1547989c60faaa3bc0af007d476e116842123b551d63588092a8e73f5c76082ff202551c605d8076a8df0f141d8546d88f242b2a35d427007d51a608e803aa8cf09941c65465891e0ed2a31c48d076951860ab8076a8bf12841de545d84da09cc03d545b87120cdc19a9459819201daa2bc32d05311936326862aa8ab122430352fd870a0e2c0e992fca863102c03f539988524e621d9c3c50765487e0db921f03653376a188cdc94df0d6453754538662055aa27c63d066619829b5c50307d52a4e15b936b036929be1ad81b6946f2a4c53780f3146d31866318c670836318251cd44f14ee03c451c5451988a310c17f8c3ca89f03f407a8a22a89b121c231544b99660a2c673544984ca0322a21d443186e0a2465a421381ae034460f420b8426082c1c6544781a630a2a22c0d301be30a2a21c28b051e30a2a20c42b287f4df41f550bb860a42ea64fc229193d50f627f8594a87713749dc83eaa8730f3c1de543789560ef2a1ac4fb07d53376618847919b950ce1338242a86311ac2368c36a7b7060c9ed47a38d121e8a883c185220d1eee0c287ba8f33060c3cc540986b20b1a99bc545266d1c060bf87008e330d1438c42b585a60ad2975c18528110a9615292eaa85f4dfc1f3479b86561e6a928c5b524a1503e129940ea7430b9c9d052e388064b8a9dfc187277d50b62a59130a31f0b6c8c7414f8652053a993c00d264d1e2e345878aa81712f4a0545a3889e168a9d5c4f927554f362a493cca763152c9d8539b897a4e6a1f2c04907c94cc62a29330a6970ba49a5534184c24d0299ac54526691dc61ca87708ecb13e43b253d186764f42a15c2f7023950a625f848908cd509e179811ca84b16a429f5423852a066aa10c52f0a5a071c1e487110dd9507e210822f238550761c2838b0585506e16081b6a8330984121541785de0a6aa0ac3330c72198238ac18305b61c52a09c01304220672a08c2530b491c6618c82d10e31503e2be85a48e0b098c1b081af04850ad61aa84b501ea17bc0d28115056a1c1435f540d8cca44ac330540b85c61842a04c31b04ae1c72883c25f089e441aa03c545231950161568916a80701241f454018a8e16a429293fd0c5e15b29ffc62f222d4ff62a285a90b2d4fee2dc849f08cd4fe621993b68b47097c2d147bb84be113c3dd53f78cd217da9fac5490092101c1f453f388fa4fc62da8464a7df078c0ce53ed8c2a14f29f5c6150a7d4fa62469306a7cf089c5e753e5883e08b45e7479985c612f43cc53e38f5e)))) (q (q (ReplayFast.packedGroup 6 0x289443295cc93db07d439a888f801e0672432c88f0e091cd65588065074a05fc0c1873510d2287c43287fd0ff604e45588065074a05fc0c1873510d2287c4328185138a1ff43fd89eb818e223e54f916e90d30cec10a486582fe060c0c289c5005a28740178a2700024cfc1988337144a052451181eb031a28849c08a2909f628ac1dc83af159d1cd60c2817f03060e944e28ab1071209ac1328a1f144207ac512933f00ca05fc0c183a50ffa1fec09c470986c2519a1d2c3a524321cd401583a500ca1c240bf815b07120cec432804b018d1f4613582148e131cd4019802b05d207d43848337033a0a5a384c1f50e6a00d4019802b074a468c1748065156205fc00d81990fa20cc43848a7314ee29c40f58a6d270229d41dc88688fa30e940ad470983ea0664381817f06621c24446888f14d629fc54f818d155e2b4c565828d06022b549e18ad68e130cc40fa819902fe1c24530818d155e0344565470986620e040fa81990e06048c288837d06f60de41b881eb0fa219543d687b30e121ba418389eb031a2abc5698ad703820a342a381a315aa0b142d985e10bfa190a4f5c17f14c6297c533938107722994434c3af154607ec56747d183ea06640bf83010c462b2c0c6885f10c22a7c5344735874a468c0328ab1030a05fc00d89f710d227bc0ad838906760cc419f833713da27cc4fd89f10e6a1f44008800f006212044f5922d031a2b5c1808aca8fa305fc0c289f113da0d843e887cf0a220df41bd8379153e45a44fc87050486188c4f5819903460634381887183824e5432a473582fe06144f889fb0fa21f3c091851106f227d42e78a2d153e27e431188710e6a194a54fc13b001528b60bf818513e227ec4fa85cf0022003c0188a2d13d606345578ad508da2b442da85e490e314443118453099921a61d28ab1030a05fc0ad833b066227b40f589f2874b0194023800d153e019417483a51542054c558817f0182457c1c68361156e21c40f58868956f05fc5588047001a47ac9a481eb10cd2a86023800d156d0e96032818502fe01b43e787d123d501961d2806502aa003405d8a9f830a05fc3e787d1001521fe43f887d001521d64398875001528b655081fb15991c0e0fe8203153d0a463d9870305210e96032804502a901965168ac500560194558815500be03041d282e922be05fc55b81eb269321bc438800a956f05fc43243a5958a0554060805f145a00ac55b833707492196431886500150e965628155145a00ac02f80c1074a2ade174817f071a0d8455b43a5945a2b14015815500de030402f803502fe0e0419f83a5156f21a4433800a874b090c0c483a500160e9c1ca8480874b05fc1d293492b7e2adc43f957eab7f0e54abf5349aafe147c2f24ac582aa06140bf8ac52b7e27ca562c065001a2ac40bf818513da07ac4f7870513d6055c19b89f103325742032c18502fe0cec56287cf0fa20564006806500152aa656e8227155128b60c1818502fe27145168ac5867601b40ac4a2d830a05fc0c189c5156214541be837b06e2006c50f95bf144a07ac510870506c209941248243143a15dc0d195d3071a0cfc19b8a2f144606340e086e924562b143df8787060a19c49a48a310b1a28b2ae9c17f0306287c55882e5260a288cae8c18d158a0bfc56555cf86620c3a8ddc06d237557360f58a20ab9701bc0ac40818176030404055c9801a00bc01695b10a81571e09b8af9a35a002a579c03b05ce2b82578c33b267d0206040800a958f01bc2074abd85ca4dda55dc1b305852ae655c80cf158d2ade55b8af1157611e457c4ab7957a2adc2378af2957b11ac2368abcab8b063473855c3866e0a5a570c33b071a09a457052df84d24b7aae0c1352b7f0cc48914ae184d600ea558cae101a22ac2adec33702b556ee0c18181030a05fc502802b13b54aa61a98166a2bb0b948ae5215845206a28fdc23524293ec695493c28c5b4724334862c9f5308f49c64f53858206d251cc20d23f528de51c8a3699a3319466884cb19c13cfe79f84c70992418279fd06b0996415a738cf3f1cfa39cc2628e709e7f3d4c26584c91e7d3e7e00b819e9f333ec474484cb1f353a0e7418fa91d0a132c7cc4e839f3e13242628e829f3f3e7c747462d8c5a1e9c3be55b98ad242127d2c73b1f1b1de48e4470d8f121c3256ccad91f0e3e342378d4295b33e9456c8d489f4b11e42368fa4ab6f029c28580aaab6b0c64ad9c2d90e2556c613980c6ab5f0d84133838ca683073c0cd934124e156b62d485710ada56ae19e8660ab3f567c2ef55a992e64efc2ad8970ab4f0fd41ee55a583123d9c0688d3eab47150cad0c53d04e24532acfc339052d56761b182c4ab3714241f5559985ca0bac2f05597853e0c441ae8144ab2b0cb414b55938a0a192aac8c4fb08c93dbe1818f6eab1f13fc233558d85da0bc42a1558b91ee23ec1d78900ab13050c2808146ab0f10141d355859fa208bc7b45583844e08b47d1558191d222c42ad88ecaaff062400554a588d65292abec227045e3f025abc30116ad46968d28166aaf7013c7345197878a06f48cb53db869e4f6aa9bc0132a6d1eee34787baa20f1a3c88347018d121c02abcc189226155de0c4918ca95f0e4ca57543b8a9e50ea3cdc68b0f354c860c49320a81f110ca0755758a924b8aa4bc04f292d51e60279478aae7) (q (ReplayFast.packedGroup 6 0xd8c07f82c300be018408280ff05d206140c0837b06fa144c0d18363058e179c1d2806700ca0de400581a300c2041407f836300ca020c174805f0a2a0df41b88181030a0284051809513be2aec4f1850713ca00e428689e113d20ebc2bf842704661bf43a943a5803600c4015942b13ba279c2cd861086f31f34019809b03650416032805f030206140bf89db2b7620e441b8105012e002a165c3af078d07061d78426820b05fc0c0805f00ca56ec0c289db106e20e408282cb149d04161bc874f00be06040bf8a4900c206144ed8033148a0194526808315621454289837d06f6006c0e087370dde07141148105084d0de60bf818100be006c03080652b76293428a85130e620de40e08a4e86f306040bf8837107206144ed82cb8132002a0e0c3c7020b0ba41d78a5102060472032c06100be2ac428a837d030206140bf801b020a01944ed8a4d006656c45228a530382293c063938104d6292452382cb0dd21e1c85b85a7045a080c54e42cb86fa0dec0e281c7044e07ec54e41c1830a05fc0c089db0a2a144c1be837b038229541b282cb281e42dc524857704ca0922165c36505d21e343c787110dde0f1c0e283af0346294408186010595070628a851306fa0dec2bc85a50f1a1e3c38886ef22ee0f220ccc51506fa0dc42bc879682674bb43384105820a142c0c0805f02fe01840c289db006629140608035149a04140068ab10a2a144c1be837b003604cc0d1948d1492089c1148aab0a8216a4554819907921cdc377852b038d06660c0817f106e20e40c289db06fa0dec0cc86e9038e07f48bf8a4683332aac0c0817f0a2a1e1ca088a530b5214a45544133830205fc522883710721454289837d06f6071437686e90e221e1c1e483c7075a04cc21e813f8092002a099c18102fe29142bb90b714a6163c0d985a90a522b72082c105030205fc02f80612696468c528410589120efc030805f030205fc0328a4d149e0ebc02f817f030220dc41c91eb157101969a5806180be01940c08183020a1fdc0c289c30ff2002c0998a0904d6018406341338306060402f87f70ff205fc5028ab100ca04140058185138604cc063838904ca282c0f58a11027e448a099c1810306061402f89c30fee1fe40bf8a0500ca041400591eb00c6012450a85010a16286c50b83d71592036c57341058302060c0c295c9138501960c0818300be1fdc0c289c302fe28143fc809d012a285c032810502d6002c50c802f14260ee41d78ab880cb06040c1805f030a270c0bf8a0501360d8c099809500c904ce0c0818300be0b94506813314120b9c503818d030a270c0bf8a05012a1fdc3fc8809001504ce0c08183030a017c4e180bb02660e1c3fe413380be06040c1817f140a06144e1809b012a0d8c032c7f70ff2478c55d405f80ca0d8c02f81c1066e0b941c683a502b204cc384826b156257040cc818306f21cd21d2cab100ca57041b1833705ca0e340cc8183030a0e94570803b04c620121d2c33705ca0de600782968383066402f8065156214441be837b06f2060c0c2801b100220340d1818924560e94198833f1026206c40f87c9139a27244e78805138e276438180a1031a571c0e089d50dce188c9f1481f9036204c1d28331070e01941b1809b157605ac40f481b90260e94198880d100206640328ab1030606140d78805012a00b439a4813874a0cfc19883891002203491581890346066402f8ab10306061440d87051025206e032819900be2ac4288837d06f60de40c1818500364e2c00080052b8e031c4e689c9139e27544e389d90e0606343118870901b017c0328363101a206c415815902d60b0a415c81b101a20040cc806506c62ac40c1818506620b0c0b5881f0f921f1c40280a115f1207e400819900ca2ac40c1809b012a46b439a481b9002066402f8ab1030606141d2838906625234409c0c710090e96032880d1002066402f83631562060c4098159071a04cc99f8139074a0994131803a901b20040cc805f00ca2ac41c5838705ce203499f938a901b0564409816b1019204e09a8158901b203404d809503064cfc39ac139074b0e9439a800a901b060c0c289cd138e272401d818d1013003c55780cd157d20164e589c903d6273a400c19900be01941b1833b0ffa2bc457047fd87162af410a459b838a1bbc3cf4199a6960192040c40d0ae5019e0c482c280bf01949a5800d0306061402f80bb008a1f243e3800a80bf003403283631562060c033806d00be030403795c103320e3419f85010a1604e48cc87fd010255fc401948d0b351ff60c1851b103620ac4028833103e15cc2b083d715e90666558806500ce0304ae0805f00da141c006836303060b9417381990ffa04e4404800b0be20e444138805100220341d2818d04862b3c56882b9056e123c9078dec901342e439a47fd818200341b18ab1030605f415b948d02720e9404087359006166e0f58806874b20140f5880882732044409800a80cf003403283631562060c0c287c915e600ec3e389c905ce1c144e581eb139e457c286800b04e2140428580670092275c2cd89d513a627442be83d715ed01960c183a502fe04e40328047001a1ff43fd800a827306140bf8183074a27143fe87fb00ca1cd400793a10272287c135915f13d504e639a800f02fe060c1d287fd0ff6019455889ed0272) (ReplayFast.packedGroup 6 0xc0424e8943098a3b62641d3bf0a420624003851d1906337c27d85070a0a4e4c123859504ce5234121835b0c9605249f1909515e63b2c2538dd4a12b42542538e64a7c7148428e864b000e05249f193efa77e41245798eb0a7c7148428e864b055624ac49a891701b61894774539399be141464193bf031214742ce93e3199e32dc67484a704524e4a9f1c51d19be14142ce8c83277e062411388d9083e424482184a727274c3c1648ced8556234266fcc83277e148428e83bf199e089c66f88d9083e42442ce867b09fe425423388e5098a421a66fcc83077e407c9c980d71c7d320e2908189030e4f8c10f82470aee4fbc9c98c8327f2107466f897b08ce33b42479437a3c637b29fcccb701ae314a9f7c189048e1484003851d091213ec28385050b2a099c121835b0c960524677841d21a621e44c4893b0c4a04bc7744cefa77e33bc5798c6a990706249f182470aee42e410f85210a3a320c20e897b19be119c4bf8ced098a131c24793931cca4fbc6ea53938312091c28e93950a1a05e4975d4330b2933b69df903519da4e540ae816d26260bfc76c4ceda06a062416493931ca5337e20e821f277e062425f84ff0a0243dc1ef898925aa21e41a4873b0e861a2433982c921da42fc34987c5123e02440d492eb2469320e0c38c8327f2337c976847d0a5e33b29fcc0df196d4fbe33d864b2436099c2ca53e3a77e148428e93e3044e08a465b8ce90b3a141427f846701be337a9f1c5210a3a236420e841b19d2167433d850509fe33bc23388e5098a337a9eac69d0ce54efe7e280d11ac94e560c4851d02124b54087859d05d20d9416253938556247a9c5c927075e24629c0c26304854b560c4810925aa043a987ce27261e4d2e06f8e52a61f061c6f692ed261e38dc23e93178a5e3982987c1870a6237b2976c52113e948fe290922b8932483e50e83bea3c714c471b51d58a4214040b884671baa037472951ad803e007447b853b112d468e07680eb0fed45fe4dd899b0b92243a8bcc521030e0a74177959ea2ef000c0038943024e4d22887c269229942de0038171028a02b40a184db06b641fe1998310a0b3034469a4fa5929a15fc4694c8b800e061c6454acb830e2b2a79fc52d1e213b0e1808d3c980f061c6034c8b9ce22afc0a34c0786f22bda57cd3d51e4e3d3c23c8d3295ef061c7908f0f1cf92b9e0018007030e08641978ae695eb154c10283fb277d2bce265830512852bc62948d6895cf01e4135821695c314c47db4add9f860a3c6aa4ad7a94a3f342378d5695ab51ec7e94ad381a236a2564cd2105123aba3dacad315921ed4a364ad3a0c641bc2378d8095a3061c1978214959f14c48054567867a061c2b38acb84da085a564cd810f6a3692562cac5051251fa562cd71051636c255fc0072b2d2af621f83d708492aee147830511e92ae60c4826104892ade1978146955f14c47b84aa9a91a2392551c5311a8529d653a8f08954348fc77a4a9faa423fd254ece97098a3a6254ac007065a565a544d00b07ea409253fca7718020bfc5e64a77860a0c045e44a758a523c02539c1872b8528265048e9894e314c47384a6d8072453202ac05300aa22f2535c51d030e08642b6826d042929a62988f3e94cf061c14e4a65862204e2032c43f00c9298e0c4858f04892986298905894bf3ca41fa8f4094ab301c2988bd694a706246838d4f055635d2170c2e10c21294612f80b6949f0e241c5829a949b14142ce4a4989fa0efa523c15f221d277e08489df021d29160b58108945b352c0688f78945705141988310944b45ac27e931a9447107c7d283de83ab19a418282290df107460e881d50719288619f8156943f287c5ad8b5d051a2c7a50fca1f17060a3c5924a1f85160a245994a1d89fa119a50dc53125a128662da8a1788fa27d250ac3950b7644aa509c391001a061c43281e322fe28461e7803e941b14a47a54a0b8a623f32504cedb06023aa2503c227262527ee54a8a8893f314a476f49f78a623a4a490c91f1242002a4fad59108c527ce1d583a907da4c3a4f8d0f1035125464a789510a4927be196838c93db01349fc47178d120d4438b49eb802e067497085690a8127a63bd86f3084208b49e981ef0b3e53e24f3c04d2ae915d68d5857493cb012c0b892ce93c7123491349e182d61eac08489df85d204824eec3cd28bd276e26a846693b30a7447a49d78a8e55e24eac49f245927460089182939f10741ed49cd883647524e4c4030a9215b24e3c4c507b9270e3ee81a50fb121c686b855490cb003c9f74839809a4e4a415c2271161207e0fd81ee903706f436d81aa8dcb1b940d6481383f6446a3a9c75321f9203620183a687430e8423248098312445a402c1bd035120061e594368ffb0fec11393168ff3107c11691c88f9b509410d476ba46a1d4e86092528e9f15149054737897e4d8a39ac547222d1c461e892748be717cc0f747038006001429246fd828a0c3a376c22703511b9e1e290ce8b3708a420d8bce8a2b06d413181b68a27151c955451183a208d40d943c786b64e321d2c26f01950df66468c910836322a1bdc1950bc90de61828371860239aa119c38307020a5a082c3a70901028e0518ec320fe41ea051c0a32112132c76240a3898e13147664095872645e2032c3d709d21dac030c761099d017e03082e9020a))) (q (ReplayFast.packedGroup 6 0x15dc2d48665042e20c44018325031a095438b87130dd244ec36781c30ce60ac40b4554d8a420624003851d0a0e05c4280809b061e0fac2338829215e192c74148758c2e0e2c00d80c9235a109430c82f505d60bdc0c180232a9a14d49fc887501ea03c44ad850710e521d6ae3896506a21a241dd85210312001c43a80ad11aa141c0bb8501034a256c23391d490eb020c0018189000e061c167838707160e0c122809b0b5221d4332821702d2258445d86cf064a095438955c78312001c1c583830a1a02b4ae2c58d048955362908189030e24b4a8283bf021a268c07a95970bde26e427f846723aa06f41568ddca35b006c21282f105d60bdc1c5880b235a008c3ed88f70192553429a8908aa9b23ec40588f3031214741c583830b3e09742219505021a240407a954d119e16640d2857d1bfd55360418189048a026c2bb886b0b4a0d3c3c28168aa0b0624003851d07160e0c28285070b2a091405653ef8fb623ec0c48007119e02ac0d2808916113cfea828f2e96cf3cfc78e476d900e00743ec44c389862d8a35fc16b020d130e5b3828b16b1109617a954d1142185c30c842505ee1ffc0c182f1112e0bac44c80070a3a061c16795c50a6a22a434784432b8e043445293ef096a565c08a85ef0d7e1b0c45786cf0eda13fc28683eb114e217cae084c3069e0592ae3c8a911421ffc44c81890a3a061c2828507115e1654083885f0af203c47118dff055a565aae2c003030e010450f554d85e20bd444b861905d60bdcaa655c19c8e378c1458e1c96772cec5a0828b1691512e45487d311420624003851d030e22bc2ca8579048a224c0558089289631fa212c2f105ea225c17b87ff05d6226430c85210312061caa68617084a0efc08688a527de565c2f788af09fe119c8ea95bf855a56ee70d848d1c3d109630c861705ea0bdc17582f1112e553445087ff1132062428e838b0706141c28284fb020e217c45788a701e20d3c212889d0a6a22a42ca85791cba388c260c2ad1bfd1096344885f1142006c0c18189000e0f0425d801f088215043e991b1010602b40b482450daa1b3c36b85770ea21c6c3e18a4b09821092aa6c5210a1255343ff8899030e14242858503115e041c9f188a52b3f17bcacbce271bda0a2c7305591803e22725b4c2af05562da2a90c4570bc9541e0108814a9f30fb400180070a3a061c0fa818d00ae158403d857317ad5296495890504ee250a5bac30305fe2dd2a3fc8a1113a0ebc4524b45803a008c3f04b39969a2d1459f8af3167151ee282864096d70624ad2830116d551b60928dc6a8cf224c0c688b0a8cb0ebc051545f85560ab468453f99132008c48c53ef913203d445253e3a7c6249c07888809033041c1dd8003074e203c40a88191042209440e87fb07320ebc07e8e2aa7c703cc07a886ca727211c42983af1099213e07580e7109d1fde06f8d6a829b000c003880f1016206441088250ff604e43fb84ef23460d3c07e831d024a0532276c931121e20c44d9888d1296216c276834f01e20c7409280e702994d2e04f90b8a627061c44c8c8b2b8a24aa8eacdf71c0612346fd50af8ffe06944034c8b916a01b44214a87916201b441f483b907a210441d8855031a322a193c31d064e0c8c5434cef8a0e041c25642fd85fa33ba774c1892a0d33be17f83010d3b059434e866e99bf1a3c12e871285bb172416e860e999f061c14b4b8f8a422e3c27e85090a16140c2338ccf19be33bc087934a99df2e3c677843b09fa14242858503199e337c2908467277e3ba411480df215d33be5c784fd0a12142c2818ccf19be4efc2908189000e14748ea810f02123ba41748227058a0d640a4864b19dd47565c784fd0a12142c2818ccf19be1484233934aa37b07f45e74ee98a420624003851d0592042496a82e9058a0d6446981490c960bfc1808ee899bf062466f8e27021e042487cc35925a5333e5c785030a16142427e8415277e062407782c9237a43e466780d7196e407c66f843505f6091c98988e101fa2342667c2270452333c21a8ce8a1f3035c8de8521171e140c27e84670a16142420a93bf196e337c81a822705f643e4a3251bd8a422e3c28184fd08ce142c2848415277e10ec8de80d719be40d482182fb28ca08a487c51bd971e10dc06b901e971f46f406b8c83272605dc5c791d4a72746f45c78c830a42001c05692d52726036c06f8dd513b6394a9c9c0d7237b2e3c64193bf000e4e4c8de82fb27c602a4056826525aa389c9f780d901aa40d426a8eb0a7df0624003814919be4fbc1b4867b04894f8e290851d0a0214340b8864b27dd4e4e003851d043e08a40569359208546f65c78c83277e07cc37890bf035a0a848de8e2702ee043a8dec5210006001c06c903508ce13542698501053e24fc07e9348971f320c0c480070a3a061c27d85070a0a02a40568265171e035c78f8cdf06b609142ca85a90a5640f266fc521000e1474325814927dd2e3e0038c830a0e02b410f80a904ca141427d93bf0a42147466f864b0c820bec1ad833303e60e3437890bf272646f45c753939c4e42560688d08971f141c0c3849d020e04645c780df1e3e20145c24b8f9ea220145c74cdf8a0e13ec9df80071d96052466f93ef1cca3ba424e82ff2162131c4a14ecb800e0a7c1ad8a2a99bf141c27d93bf000e052457993ef1baa) (q (ReplayFast.packedGroup 6 0x541e2958edeaa0b034475554a19a42149c68e539f8a5e4072872d0e524fa4ed28cac33307190dc61b88e68a30b113425d801f05b6039c8c24a51a73e465452852f38a16140c084490d921a23fc2e28998921b173c2e1890c8ecb060427c92f30ec95036a068486a9331204a06c39f0d954fbea5083d2a6970d240b352838aca16ba93fc5e90cdd45262eb861a85bb12e416e50ef88a64f7a857c12105d23eb6281810e99df0bdc08f4c8ba1de45a25f3c3a7007e561c93a8ac697a70bdc30d4b458bde19ba2fdc5fb0c352cee347834b0af2188489e4a51889e294259ccb3b16723f6c1028be696773cdc5e982031e052ce60fe81fb181d2a1e0798114946f16e424d84669387503431b866090ff323cac18f6c907708bc1148ca68f0f0cb41ad838c8ee7037c06e8ea68dd316a497244ed89325262261c41b045243da212c0db019e34aa0a6c2f505e20bac17b85210c3210940a684fd0a161424281931308ce130c374880f27f214d427646e98a42182437493e30ff603f441246e9830e1ba43b9801d101620d4acf88248ee7061c3fa87eb2b3e1f6a374c01b030e0e2c9a580c9086e1ba40de81a51bda23c42f788e08dd306240c391d51bb237cc70085a585162402276c01b0a4218240c4851d030e0e2c4078935124e24b49f1801d0fba4d2c064935111a210dc2bd91d5037a37a2261c61905d6053428485210a06182427e846705ee4c4c28584250006147417a82f1098600ec02083d1269614d423f859709da203c4958935124e2344496892327c615ec2298e4e89db1484304818727de06943ba88cf11e223849f1959e898706240c384ed038e130c51b8b3c89db061c40788f327c62cea193cb452a0e1f1a191c2af2291070e7d6828b1ef5054628e86810b2905360e186190006061c17a82f105d60bdc30b93130b4a053429a8041038e287c479414d8b4a0bdc17593131386185c0e184250c320bd4178814d02a2071e8579283169505461c589c305ee0bac17882f50c3210940e186170b4a053406480cb059e0e1c40788f3123e24b40a8809b0ee5053693f93130a42001c28e8187059e0e1c1c5838307a20f3c0e385770b32165485c850509fe143433d80830176119c1f586610622085423f840d0292055c41d814d09da0c9c9f1868b0d9a0c8c479892b123a57041eb891e8d9b097412a88c68647571c9ed8888838f06240c382450eea29940a881a511d209742218323038e1ba43c385a70aa6199410b958086470694467818728ce063410b8215150e4b9c05d80e728be4e120a8c18711e624b4468825d281e1e343c786cd0dde071c0c688b5042a01c40288c8b123a0c8c07384f702a116960e184250c32000c0c4818705ea0bc417582f7059e0e2c1c1887f11e6247c26180410a6a24b412e8443038a1ba43c385a5281e15dc12288d090ff270c30b81c3084a186400182f505d60bdc1c3838b07062ce402083d1079e14d443f8cef090e4bb2a32c8d9130615ec4c4487fa8ca14840c480070a3a21fc122859509fe19ec1f58467062211fc0a48e8315b2263a43fd4650a4214742cc887f09fe51349f7c18927dd21fe00380ad0a42000c0c4851d07d6119c23f8ad912ee237443f808b06f9519629081890a3a141c28685010b2a119c12293ef88fe2b64410899f11ba0ad44c55313820e141c0864b39831203245b18b69167a05dc08349c38c2e070c212861900060624003818705ea0bc417582f70076270c5b184c311e64fbc5b490b92a522cf24e1c2f700060bd401d861703861484003851d05d60e1c1c189c3015246b4283850d02ee05c42808535077e0c3c1f584670c962ce4857891f1232249ca32892aa15f06245b482b11709270e21282eb2172270c17584252172299417b82f5000600ec0e18619030e0bc485788f311a2022458b8b0705162c32857c187143e4fba532c91f034a23623bad0af101d070e21282f505d60bdc0e18775101e20743e38021102a14d441691ad217242bc53251ad8312001c28e838b070602ac05482450a1a1652532c1890a3a42e42cc876d0afa02246484775838646b421286190312147417582f7003a2d143ee87e50c2e14d43f987750a0a141ca8285950fea041c3e790b90af203c43b681a51bfd1dd600e87dd0a4206240038187077e04343f580f52b2e17bc3fa84ff0a1a119c05491d5217206943b64345894a0efa0e1c38b003603248d6842500060624003851d05ea0bac17b82cf070e0e0c0e1859f0eea203c40e8443262602b43fd824502fe15dc2ca83450cf629921a2c25d068a0c6488453138a1a55323bac38b003603240e1859f2a0a109412e80cb235a18642908189000e14740c382f505d60b3c1c3838303061dcc28681710a02026c18783eb08ce192c33088750eea4c4c4bf89a111ca26d42be87a2a6273a0c0de8e708eeb014449a88d112624c4c1aa80e70ee91dce2cf9505084a0974347808300a218642908189000e147417a82eb059e0e1c1c58383015a09142bb85950cf613fc330831107d6119c0a488752b8e247c493886d12564c4c22184b50ee5571e0c1868f0006001c9ed88792692110c1a2910890eb0c64192894a8e2f1f0c36b93ac83870e2c00d80c9010646b421286190312001c0c382f505d60bdc1678387070621d4407882d2b8e20d434483512a9a02b43fd824502fe) (ReplayFast.packedGroup 6 0x4f8c07e880e83a7217441f925910990656a60866c804353d452085b30cb2177c17893c90b6619642a392ab1482074c2b48659032a53d419a85b30bbe14dca09815909de151c5e382f104da0e3429a85a90aa616fc30e82fb06be0d7432b835b2ac612fc27d84fd021e289c53c929d0042193c3d687b30d9e1b0c15a888311c624a43f6882701e24e7215ac2b512b2212448d8817095e58a215ac391072612c43b28a3d0eee1f5401182df022900864b189c111de22b449989ad1066008415a41d38b661964520838f0726151c2b681d306f6504c20641d38cb2151c2b685b30bbe0e3c1c98a4129ea0bc4aeb85b30cb2177c2a3856d29ea0bc4520871f03a629f40028335070a0854038803b13a619fc3218657144d074e52086590a8e15b42d985df000a53d4178853b04d244cc0388a7d007a274c0e98a268e3f151c89185410e3e09a40f48a6f1891448e1c7839107a50656a7a8a41066a16cc32c85df05e2151c891856d2c820654b2293c8832b0cd438f81952c855916004820d2826056c1af836b0285590e004838506be0dac10a8075028559061c783930a8e19642d98643061a575e105840ca247151c32c85b304da486c1c68c498cfe190a53ec4fb14f71414ab14a79801202b405482650f0d290689180050a8e19642b785b30bbe53d417885370b5a06744e984ff2b2a190a4f7d57d11b5274eab193c30cfe27ba4e5c4910562249a4e2c0df190d1dde3bb89d3138a022c4e54a3d9896313c6208c490986310a51dcd0519ee33d467e84c319fd28c62988e2a945f06247d38c83213928a66f285311c5d289ea158501021d283e71f8e49083a314a502c5ef2bae29623b2c76501fa03d45148a27140a59045174765941e29e40798a31147628f4520868908821d9253cca7b14f229f4b20c4410d161d92891c5470cb215bc2d985df29ea0bc489184ff0c860cb4974d2e9052d448e178956327860d7c19685ad0719074e2a386590b66074c26d84ff0c860cb489141d385e2558c9e183650cee195c16285ad03a615022d3c2590896169a5c9cb93040631f29ffc63127fd3e36a71822d1f1a1bc26fec5b908cd010e6fe8df50d960f44432955303c601c49608042a2fb01248be4dfd8a52548c6fe563f872a37ec06f8df2a9a7534c6fa563da27e0fec05887390d4e18eaadbc045017656da348c2270d2248d2b12c26306c206bc12249eb83c60f444f54dd3ac4a036c06b8dd2ac4b388c06a8eaca9c30ab40d5538f8cb2103a2c1c42125f608bc36f877b0b0527a621080010a92203420183c113d24e3a7a7cbf50a9214a45fc4e518c4a161254dc0cf179129761ca85b92601290e7a7828d1e2d28c652180fd14611f2667e87c91a1111ae2358d071c6a11b4728446b88d6340423c8e2e94b71efc3ad849688d711bc2358cfa94b317bcb1247c9891a3402278c41d29c113be27787c909e213cc52d47c989de296427c8a9a89df13bc27a84f714b9008601080230f912186144828f1c491f5643087d5010a22528b0c68922c1176619c85d8ac7715942055639922623ec4359637a4b2233ab1ad467031a218c46688bf24b30d4c92c563381ce03a447e56318cba0e32b17d45f19f158b60c482c912ca255c47b8919102a256c07580f50bde342289ec4410d121d1a3b3c68922791d1e27784b70a2e1d1c3b34ff1845208bc6214ad7949e066a56acad715aa3fc2b15cd6f1aea11ac6b4562981d257d2b13cd331b520a2c6b7562586a219caaebd5d709292be60c68af8952f1a241a58a972b69588e34485ef22c1588631e86628bb30bc42ec8298a1a30d5c33743d9a1a20f6293cc3ed24f12dce2978b72ac3f13f428080ac84e318549f6854304e207a2ab1c5b30a8e558a9bed37d07c558762dc8a24ac37181c282860496df0134a1d43a38a622dba1d0c47d0b6a0e8c1d083a8abd3322caf491f0ac33135451b5617802e4b12b0ac10d268a181ab09d373043558462a593b10b3a099ca46560f897e434a9c6c23b271958361ac836302852c4e58980df1619582e0908106ac1307740ce510d8b760e548865607808e0522b02c2c707020a6a7f1c4c909963f8ab01c52d18a1580606780d51a0147168e2936280c7076403155ff84c2085c9738214abfb0574244810eabf7127c90755f98e160c1aafbd34f0b5d0dfe12a832106fd57d616a80f5022552461ad9356a89300d4a24515d8092524232bc32d22b90a462e7865701da0a42af9c5af0a7d55fe1e5849f07792f1e0c3954f0a49025e024943a80c706cc1c783d100221b2c01f957f012e018c5e355f187020e2412155ef883a0ec29ded5ed0a0e142c9de55ed829257ae0a295e98662056aaf3d2652bcb10848ef83b0abc7098c0f483830485578620f83f507b5577e17282c507020a62aeec4a7077d576e2018e2eabb308b404855d78eb61efaaeac0b107f64802ae9c6b3012157469c682bb06ce041aae6c38907160a62ae4c3f3261952e6a5c8daaa90f14241df51e5a3ca124c395877f290d571e13882e70719555610d95550429570633a854b0b2d567e01a811e838311040e05259811615fca61474b85e607a2213c4430afa503c3a584268c230d442f5866f24b21842ac3c34f02d155361c0838904912f368ab8261070209225e3c265018d0c8ea2f832319e929de5e38a7717994f1e2b693c70ae1))))) (q (q (q (ReplayFast.packedGroup 6 0x17c31e8187228a17640a685210c12179c0c4861d00ce03bc0a5818102fe0664148868906ae43443e1913b0dae05a40419611048e074cb1c833f071a093418e9259127656d4450431d91a656d444942918bce001c0c3894d1312244c42e88af06920c6419f82d90522159cad788cd11e202b4b1a808b03d631c2148c98902fe06249d889b919be1b3c0b480830116091c47841998302017c8a2814d0a421824003861d052225344c4885d067e0e34ae3826904c64ec41fe88cd11e202b4045819885231484304814d00ce03bc2f3835721a21f043e187890dae05a4041870503a60cfc1c695c7049a09bc1fe86150cca154c2d087f3010e260a0c0c187228a017c2ec814d0a4218242f38003000e18749a48891106e21e4435834b067e19bc1c6913b0302217cae3826904c609bc9d88863015a0ff443387cf011206660f58ca283030934344834b2b6a06140cc87cf04e622220a5c5210c1245140a68067021203bc02f863d0bce000c003861d0296060418e82910bce062430e835721a204943e1893b0dae49640b488d301065844123431d8c3a179c077814b0212451429086090006001c2778291a6920d2c33787c10d3221e40c48007268a4b6c00d803510be1f3c054844504b6584412380b70112219a0c0c5e700be18f42908609228a053403380ef0c3a052c08489af11220604257899f0bae50349a241818c7a253409283490c3a0c742908609228a053403380ef135e0594368870b060e1b4c3ad85e7029f037c24a414b829626bc448894d131225941a48125075e12c40b284970eb61b4a0a5c181029624dc0a788728303220449f814f824a13ba0a5c003000e12c40a5934910f20d2c1d78a5b0cdd052e25884ef21a204943df893b0eb60ebc24b405fa28a053429086090bce147430e86430c820d6403380ef00be13f4148814f06f606040a58961135622344c384b1075e296c8684181906e214c9c9884721a212c452d414f827a573a0a5d1450a3a148432186410c120d640a680670212017c27e814b06f613e4195818105221a2407785e7031218740a784ef06ae43443de87c30f5e1b5c32a816901065844091830f2aca0e2404185530312061ca4685af2b02150492c808503d200cc3f2414f910221e40a7887286f713f426d84d7061e55941c480030312001c28e8535276215bc122840f081602b41cf926328b10a4628e85210c824514304814d0c860d64033810900be13f407785e7135e22444df898902fe1a2c26d830f2aca0e2418b832d06622334489885d09f2053c4b28a6d09a622bc16c818d06f60a444cf839f296a11fa1bdc55b0a6a26e20a7c4b1075e11043ac871a80bf14843049145029a1474321835900ce03bc32085e70c3a22b402f8389061e048c09e84f306f613bc466885d029e26fa279c87712ea13be1ab869c80bf017c2bb851d228a053429086430c8218241ac88ad0ae6062412285af09fa0ff2223c55d0ac226da076c0ed11ad0ff6a3283c9a5f215fc2be89b880bf14748a2814d0a42190c304835900ce042402f934d11de4cf2076c893119e22c43ec94f911d9017e30e91450a3a1484321860906b2053403380ef0c8222b402f83fd088e52d40a6851d0a42190c32088ad090612dc1e4891b0a6a255c45d896111ee13f4198884701da01642b085cf0f3512de0c39456888f000c22383ab11de120a223c521296a18748a2851d0a42190c3048359029a019c0778641115a017c1fe85730212179c0c4847f088e0f241c48317065a0cc4122934509de150401a84fd096e58e4431888d10be53e43e744ef829a14ec9b784f2896f05fc9a2847f0bce18742a08933006a0d5c27e963928960b64366876687fb0534290851d030e254443b88bd12e60ca442485bf0a76515c3dd405f8a4252d402f437b90c622340a7883680bf0f0400183a7090e45142908609029a1474321835900ce042402f800307820e9c32088ad0ae6179c30e84470a82589425b915f229a13bc019851707fa25c4225837a8a2f061c79584f58a5e41d21fec39907fa267c1aa88dc896f07949a244478b5e0e241e4c4db061d017e00183c1074e14748a2814d0a42190c320860906b222b42b985e7000e187402f861511f20e348af865712360c5c03f85370fd21eec2698447073213d423f887d0e02267a02fc00307820e9c8a2814d0a3a148432186410c120d6445680670212187447788f9071a195c18b891b0a6e1eec269847f096e457c23f844709ea4d1400d805f07921ccc49986890a2d24ce0c388af133e233457c8912896f12dc258898a923713f49d848f98b56150413195c091df1484a5a48adaaca0cbc09e8a6b04162b9a424c97512e60d5c52587bd0f861ebc36b93ab02ca212c09195ce8fd30f041de8187078612c459c88c289eb13d427b885a8f7721dc4ba889f11f222f40bf835705b209543b3437b92d221dc1bd8974825345dc094812511090ff6223839913161fa443e8993133e12c40c290d122c21f041fe87890b4513ce4a788bb12ae1f84423895b12be13cc257855d0f7520ce003851d26fe10f23cdc1810f36266c4b0898712e644f44df481786d20d6c32147b3938a323a010c6590b66177c01094f50f6629023eac1a50afa32423d9c33505e24ba2213c3af084d1d961ac82c48e3f514451e437b896e1c0215ac15d0912) (q (ReplayFast.packedGroup 6 0x89c4578c5323de45321f0c1871bda38541998659061e39641c281fd247904f64d78dd502ca1b4436987af0d2e0f842df813d0bae109c4de413d8a42147430e8641137e04f49d5885c87c3061c98b8dec8657148428e81870c86253413b832b12250d5629081890a3a061c30e90d10f7e1a5c1f08e031c2a37b41aa82a305fa190c49f852f1cc2175c4a484278966183a1f0c189030e03c407e82ab104a3bec960837b12010d5686887c30dae0d3c0c481871c0638546f684ef02d2048c0418227033206ec1bd88ce837706241ad95f1061d06660c3832d061e0e0c14b407580be06240c3861d110222440cc82c910da0d442f78b450f7e1b0c03a835503761fec9f184b505aa57d408a8e031bda06f4144885f10d60bb4aca41bb80be22440cc807506aa220430e8189059221b41a88b450f8a17bc34492c110d60f840c482c910da0b440c38ac11c0637b4141871d1c2a08840fb81bb10ce218c42f82f329210f864408189059221b42f7818705563bec1bdc28906450d564408189059221b42f780fb1c4d097e0c48f7f077e2e3c214902a80eb220430e889100be06240cc82c910da0d445a287c50bde01d443e86890a42000c003851d030e190c9a4835527c61fec960886b06320b4413b8aef1efe3f1478f871d049a07dc0dd886310be159c3a580331112097c3e74355800e000c9a48189059221b40c38e2704ee21ac195c5dd0539066603a887d1122220402f852100060624003851d0c3a03bc96a810f0212219c17483550522190c9a49149111617a4259927f0f7e1d6c24a80df1efe3f1411481eb2086218c089c5670b2d01d6448888100be14840c4851d08d2118c08980750c962214229819905920b7691c8290833322040c4810f10da17bc81a8fa70556394a089c8911102017c290851d0c862234089814d0522043c43685ef033216fc2e784b710d506662348521030e0664aca85e4852306243b24113911a11a444085210312177c44585c30bd2044c0cc90f9021d066682281891f660b2473082ab10d9044e0c481090ff60b249f18e6080eb14842348463110212bc448805f00060624003861d0c7a4d241a58075111617a493f87bf0d2e1b0c16e886b033204243fd82c927c64e6c1718e5308de044a0ccc46922f101d64488007000618f49a4852108d2118c440805f0312061c0a685d910d601d42f7886d05920b1496a810907020e144338bd30cb2085c43181eb268a06647de8f07051235720ccc48d08d250e49318fc908da356203ac1870bb221ac00380030c7a4d24290846908c6220402f8075021e21b413b8e27206a4f8c24787fb203e052ea1c8cee80eb18744488007000618f49a4834b0cde1f043c481870bb221ac0a6805f03120b2416280ef25aa04241c0838510ce2f4c32c84fd042e4e5443c8863033215fc0f5885f2c6a3c2a02fc5210bce18248a2814d00be052c03a8881052221f427e84af0a42147430e864b110a0ccc1ac830f09ce114c0338123099a03bc9ee87628523052c02f91450bae13f46fe848280eb052c27e85e70a4218248a2814d00be052c03a836100ce0dec19580ef0a3a18743258dfd06660c3c09184ef05210dee1b0806701de148428e861d09fa192c199830f0e1256bc09184ef1372113c3fa432b8a4218248a2814d00ea0d8403380ef02fe017c2f3851d0c3a0cac3258333061e56bc09184ef135e26d44dc84af09ce1a3c877432b89fa052a03ac14b00be148428e807506660b2a03ac05f228a053429086090bce001c30e8075065618f41ac830f00ce0e34091814501de093427788f1115e0d4cae3826f02ca26e43fa86d5010a113c34c80b500a24862195c14b0a4214741654075829645140a685210c12062428e807501de0b0c1ac82ca80eb1484a5a8074859713f432540758296001c165914500be0cac03a80a70106061c2ec814d0a4218242f3861d0cca0f841bd817f06b20c3c1c6812304d613bc0b1891311e226e446686d705b20d4c347837e87c309cc1c6835906f713f49e2432bab8218542d486648597052c02f91450a4218242f3851d0c3a0eb491f84fd0c960d64187812309de26bc478835302ca1b4c3ad8497095e0a464cf85d7090501d68a2805f02960a44003851d087a01d426b83e880eb05fc0a58187228a017c2ec85210c12179c003851d0c3a0f843258359061e048c0a284ef122623c44dc82d906a61a3c0b286d706fe23342b5807504310a4630a85350cca0ef42b288328297052c2874181837a32420a5c187228a017c2ec85210c12179c0018189000e147430e863d02960d0c1c283610b3a02b40c09349112221e443588670cde15fc3e087890332217c1288a9715622aac1138ade833314dca078888830314742ce814d0302453400d853b0a6e0ff414890d10f7e1f043e187310f121b5c0cc88d912a6260c22594108333066447088d50962110416541998332503c4a34291935e262447889651372022c213418182fe14742ce81870bb206044a68989122622bc478825101160a44ada86cf2696048c092831d94422172148c18703222a920c0c17f0312061c34490d10f8644ec36b818103a6022c2bf819918fe324465988f511360a0c0dd82810e25074e4678893063a097412a88e90ace22c20ccc08b0afe4d2c65182ff1965060649d88fb1142236412895b48297) (ReplayFast.packedGroup 6 0x3f6205cc113027a01d402f818901720b2427984ef09f2145c2f7856103a616fc2d3863d0bae24ac49184af08a6139c266875708f603aca15880e899b18743af80db0999169e0c482c909e613bc28b85ef0ac2074c2df814d0a42147430e8641126204749af82b5101e210c9d586c7231d15862f784f309de05340c3959511e5145e0c482c909e613bc0a685210a3a061c49a82ad055e145c48984b70bb2176c32084631492475228bc18703120dee1bd8dd889f304f402f818901720b2427984ef0226148428e81870c86176427c8935129a09dc48944f9827a017c0c480b9059213cc277851d0a42192c52481870c86176403a85ef03a6175c231942b03120b2449188f3056a203c07587c883a7053430d40b9822604f403a805f0a42062428e81870c3a03bc96a810f02120ba414882c50c860d0c1c0838509f2196410b85170ac2074c2ec80b911e9074e2b0817f04fe02e446988b9049e0c840e98a4b0ece1f0c16c86d711364e748a680330fbd074e46985770af616bc4a340b98d1205fc17f81650daa1b3c36b86990f121f0c338860f03a622c48a68a6d006614dc00d88d50fb223a42d38257089a080c05c460f8aee07ac2bd85af118d15864a688f103d6233228bc5170ac217a44a681eb11e115864a481eb11d513e609e805f02122f4c0878189030e577c32882e90a3a1484148864b1492044c26982cb091a125624a82890516364a24ad4ad1a5d0b2e0c396271486061c1449626822704f402f8189030e044c165848d092a043c08482e9052213e42b095df0c1e3c5c8198d6f051e194648985e91215183e02f813d02260b2c24a810f02120ba428e85210bbb0a44269864a8ac3017c09e811305961254084810f05d20a440c482c507020e1427c851d0a42192c321848d030e196410b85170ac23bfc2bec52b1f7d15862b084d3205d15860c381fd09a63c5a28bc8cd0bd2232227cc51d0a42190c246818717a6452432c8463205e14ac78b4495891a124c70f922d1b8e033c67c42cb822604f403a805f0a42062428e849505920b2c1df84f309de0534524861b02961904233865908520ad47108e1d1c0e525470f44f38bd217b449a44ef937a17bc49742cb83120b2470d82cb056a24d42f4942b125d1256089813d00be14840c4851d030e4b54087810905d20a4416286430c960e041c28a491f723c4c24a88f10bd223ac5e986592032085c0fe88b0892b06247b98fb90a3a08a4113901b1956112e21d859c8377034c6b54113827a01d402f8521031214740dd844b25aa043c08488e105d20a44321864b127e29247dc8f7303d608a446181132035112e4d78521031214740c382c9124e17ac16589a7077a0efc524814d0a6a19048a48437134650e421a85d91316091c08f890111c220942bd80f101d63412165c1891c360ac47b941bb80ea04f402f85210a3a06ec165810f02120ba414884d70c950b2e4d781890592249c2f589a7029a186c16689af0bd6269c9b385210a3a03c470f82cb0bae190427183e181ba371a165c1871bba00842958e2084bf38642988ddc837704f402f81890596097c96a82c9124e06ec18ec18923da321a0ddc61d00ea26bc0c482cb04be091c2bb8a4b0f861b5c02f92d506ae148428e831d1c3a05948698123097e06ec325431d80be062412f92d50592249c16590b900ea03c4166c11d1049097e02f8075027a0b2c47083ad135e0d5c0c4861d04be022c4bd843d0aee292c27e87c313421b5c096816501de03dc166425f935e0d5c0c4861d1932321c12f822901de530452542cb827a01d402f8521000e1474041825f25aa043c08480ad05d20a44165425f935e0d5c0c481870c3a0b2449385eb01ee269c70e81691c0e053410086d70c3638843e195630ce212fc86a413d80ea017c09e831d021e389c07b813d00be0c740878e27124e0f84758922d206a123c12f901e87c3017c03a813d063a043c71383e1124e048ca298843024e24ac524901f091e134c81a43e1924e148428e86430c96245c524901f091e40d49168eb1024a2884421431d80be04f47e281891efe01d4290851d0c3a0b2407792d502120ba414882c50c860d0c225812307c2049496a80ef1f8a06247bf831d21a21f0c36b8169044e288441f444b83120b2408482e9058a0e041a1829101de13bc0b2894d0da2333c385891306320c1a09ec521027a118c02f82dc88832e3c724442781fa0aac49f82ff2b490b7606880df1b5506662989068827b01d402f85210a3a187409e81990c860b740878935124e43443e187c522761b5c9df8917084e0ad496088f306320d5c344817f05fe4eb4041811d059e0bcc85c871d0446074a213c2fd1c290b7628e85210332190c03a805f0312187416480ef02120ba416291490686036c16e43e1929a234c114822703290b762778165135e26f436984b30eb6053a0ccc05f03320b740874199827a01d402f81890c3a0b2449380f903310d5677d82891aa10cae14082830ecd06660c482c9126a43443e186d706ae380c70a84ef02d2048c04182270376234209ec07502fe017c0c4818705420d3c0878355135e03f470182a3065604f40918427119a0f84acb819912250f8670a81871bda07f40fb8ac30c3a16fc1f089bf0652302432844279c2a06247018007030e0cbcab28383070a0d6c10a88f1034a))) (q (ReplayFast.packedGroup 6 0x44c64342218312089c1168f7a827b0a04ad240b98312020c116824711c101d6440805f0a4204f405c867900ce249c303822100e90a06abe8c98822708a46594075827a017c05c867900ce249c33a888100ea24fc1a48189030e044c7038ddd1be6388c11488e1048a2ae4131826504ce230c45287eb134607f40fc82d3220d044e03a893f017204f402f867900ce09ec49340b9827a01d449f8189000e061c16489270226269c14080b904ee24040b082ff04ba570c0a14161ab4a0ab470a40b980ea044c4d3805f017218cc140893f13560c7c52488811c3604ac25f83490c3a371c18384e30e1e387436b90d302c10a060c482c9056508860788282817306241648927127e220400389a1029202e4166828082270624164892700ea24fc440805f000e088408986331342052405c82cd825e3a32089c60b03120b24493893f0a4226ac16689010bc209dc2e28112859b22040c482c9124e03c49608824844304f403a893f1102017c00382810c660b341108a73028651b442942219356182c290822112010b360c482c9124e24fc440800704ee2404539814310a6049412e428183120b24493893f1102001c4d08149017204bc12ecdc3055a375209ec88100ea24fc1a4817f00be0e0c1c582cf029a269c09e88250502240417688a504ba0b3418d831f1186139c4d5425d8312094412e88e12b8a268a166c4bd0d1a061c38e879f27c20a72140c13d104a05344d3868d07160e0c4408075127e0d2402f818906320a0416482e70bce19d4452824511c209443cc428184fe04f4412814d134e01d449f805f0a42249c9f1860704ee02e431989ab044317849c3413d829a269c03a893f00be14840c482e905de249c303890104ee02e431989ab0bc2171471281139efa0ac482240b9927e22040c48007134205240978eb11b8e0ac473f407580be18d44d58075022604f49f188250442053417780b8844301d402f86351356044c09e93e30599044e110888100be0d7c31f89a1050218d44d584eb0c3a0c244d3814d00ce249c1a7832b12020c94168811286570cb46674309844201d4440805f06be18fc4d082810c6a26ac275861d0612249c9f1834f05ae20941958113062e0c94667890082271a2c0bf81890ca61eb43db86cf0e3a059c12680830446044a195c68b02fe062417782f31202229419286530f5a1edc367871d02ce094412a808311c2506446143098c6a26ac345835f02fe0624164941d05860b9c2f386750cae091416782e9114a24044708825064a0d4c12891672735088603a805f06be18fc4d08635135613ac0c4861d04420c244d3832b124e50741618657059e0ba44808825064a12f4309432bab4a148415082ab0562181c7e24309829a019c159d3e3050750ac4124221ab4a01d402f8635135604f449382ab056219dc7e2413d83120b24a0e85fd0cae02e64d385c5120101d602f863f0a42119c03a8e0f01be381a03ac88100be0d7c31f89a1050218d44d584eb0c3a02e409e89270b7e0d3c03a82210db10a060918127061e0cc44294221869e13ac30e81650da21b4c3d787610e0e194c32784cf06ea5254159413d80be220405c892700ea061c6ee852f1c4902e631f89a10c6a26ac275835f02fe14840c4861d0592507416185fd0cea195c12282cf134e24042f088e10b8a0c941a982211c0101d61a782a10c7e268431a89ab09d60d7c0bf81870c3a01d405c82a3027a299c4809597064a19d42e682218d1606243298e5b0f6e08a438e88e1049a091209ec9ab09d604f4480832d061e048c06f86d8827b16fc4d5868b02fe14840c4827f064a1784329814d0f5a1edc367871d02d20934110808302270e34af888e0817314840c48e030c0e053430a81870312376470084b70b4901d6290863f08ce0624156828280bf14840c4851d030e017c09e8113017226bc03a82c9124e0ab415785eb134e053414089010bb2190c25b85db08c60a0e06f8dfa850306241648927055e061c0e9c2ad06f501d60e98075017226bc1ab811300be148428e861d01de4b54087810911c20ba41488643127e0bfc0f5816511861b5c2b387c3134615ec33841d380ea02e44d78357027a044c02f81890c3a56941568927059203bc08482e905220b1449f838103a6240418c8309024604940ab885283a7062417482c50702333a05cc13d022601d402f8521031214740c3861d0172074c16480ef25aa04241748291058a190c325834307020e14524845308f62f4c2ec8659042e13e428b828111a6233c18c8309024604940ab883e850303bc14088f511660c6c1848123024a055c420428181de5694140828311720c24091812502ae20f2140c2810d1205fc190824f06561c4c117952c8a2f061c781848d1e0d13e6077894d119a244c1908309024604940ab885c88f7292407784af08f6333c32883190612048c0ab44e78ace14fa266c8f10bd223aa184c16524ae0c2223dc4af000e050c23d812510ba17a442c44af929a17a44a4447b9d2a123474c445380be14840e9818905920424174851d0bb9074e089813d01725694156807500be148428e810f09e613bc0a684530c3645242ed86430c8223cc524847b03a648b408e9453056a203c42180e719ed11ee24684911c15114e29084631246074c246849108a6382c524892a83a7383c24982b50296) (q (ReplayFast.packedGroup 6 0x62400380a9048e13ac3f285670fd20ff4659818718fe148c02885530cb2339c145829d0f911fa6282805e8cdb10ec054456b949619b444585eb10d9148e0c382190a4615ac3f2470b8e1614f23f2c05f0a42147427d947a8a47148428e85230ace09b456892aa8eef037c6b94523830e08643e9805f0a461484003851d0ada0cf4aaa838509f61414325830f24320512275c4eb10f21f9404288d88303041c00380a70312061c2678777030231fa3bbc4eb0eee21e4078891e8fc7183c46c47e199ce14bc63f47d7998614c463f418183022c523e9c50700bd11e6b15846f08f240223e7c14d0a790dd60c483748f970aac23588fd04ee24f23e4c7db232624223e3d58d2b451ede5bb87af8a5a2e0a3cdc189172a2e641568b9e8f33000c00385670aca01ea385c14d0e15015e0c3821903122e745f5805710562f8209bc799026e2102032c8a1150601923b2c495203a466c78947319e3e14c480846b9923e23442bf89348c8306140c187c68ac30aac2b0463d800e147411c92668c1f08bc11695a48b930624123860f130a207446c85c901d61ef46b1822d186d183e0c39385059612542ee87bd08de0a2c69b45dd830e108420d944318f104de3cc9633101504362f1810c81730624ace405f8172017c29080030312001c28e81870a161404286879b077e0fac233864105f60d74199830f026a0e340b8816d049a0b0c304813709de186c2ec85d70cb21d7ca15879905f214d41398567075258b403b840b0c7a183c2ee805523090be60c4851d0b2a091c1fe8d4d1ac230d46b982ad0ea504de0c4851d026e165412383fd0f5904de001800704e6159c03b813700aa1594207413783122f8c6418c148173017c29080030312001c28e83830716053417c82e90c0e1ae491687650a1614340b8816d077e51e4398813709de090c9878a2f26b21eb41fe85af0ace15943d79459019201546088b9f17da123c05c47af8006001c01a807700aa037c5ff47ad83123ebc64190a28ecb0be41798732864f0c9c3e995910ffd0be617c86b980be0e1c3d742f98d72017c17c86590f6d0be60c3829d0f5a053402f876505f11f062b2853e8f7b061c6db904105123d6a3d6d22d0d72053402f82e705da1eb4398813709de1964241810d821a148430387bd0f8220bc4058821101e17243cc8a528f831f0449788f3124617240758dbc8f8306240c380f51c0658bcacb963310811ef608689a7124e262c48085c92346294a3ddc43328f11a761df81890442061c03a80f51c7e37b4713869d2c5d1ede28687308d731ae41c3805f0f5a04dc3d7d28f0f351eb6286805e8f3f20b4401855b10611e6e290851d0a0214343254799a346213c4104653800e000c03b88b31082225c484890f0fb6014c2ad86528ecb14840c4850d0ec705b43abc60305911ae635c814d070e0e2c1c1805f0a42062428e85010a1a192c187817104864d64af94733829a150a35cc05f0a16000c0c383870716085c003805f05da1ccc3ab807f05ce05341c1852103121474280850d07d6192c398840b061e19940b885e304860e7c9ac85af0d711d864308cf88ebf062448088f30eb301d411047578716079c06546b98a3a16641de85210c0e13bc1fe86b88e670b9c086805f0a16001c0018187070e0e2c10b80770a3a1ccc20784d789ae0faa399c0070006061c1c3838b042e01dc290814d0c0e017c02a850d09de2ffc06b8bc28e630e1c1c185210a3a190c3208141061d1c6e0c395708bbb177440e471987120912387c1870702527202bc18717b22fac0fe8c1a80ab015c02a88bc8e17443c2a047078a3a547a09bc5210a3a04dc09a864a8e0306f4363c1fb220513ce0c4836325a513be27984ef134d1ae60c390431eba42446dc869d8512562a279c4f3135e17ac493468f86c63ba22eec187104a20542ee880280cb22ac3e987ff113e229c25e80648c27007435c405580ae015441e405780ae014c30940578f96015c425467f8fba09dc3ef4065830a019233bc43d130624b44a3890904ee4e1232ac8a91132226c44b868f0e31184e02a87e2888f111c30946538312061c5ef8bd7037a2c02328c3d71189015602a80590fad193e3eb801f100518fe0c4818704de00cc0f4463d830e20f49c98b388c67062413382448c27231c2ac88ca8c1f061c3f587d70fca1f842eec3af1671169e0de8a508b4b2af427492488ac3407c24790348a2f234407e886689f306246218c410452313a275c4eb10ce02243e744eb8116021c3ec44e79bf2107462044cf8312061c6ff8de9037a2d1a23dc003233d114e44c80fd10bd0dee1f690f486eb0994121432b9e6a0c96298904c861306647a842b5a2f2178a110d1d504423e5c2478fa6844312442498f9080eb0ab415895ba80bf0884087807500be0624003851d253e521c284867709fe19fc33d959b056602b4184886d123e2344045837d056a0c944e58493198d0c965c78cd48613062418480fd10f24e1415582af299e123c7cb430983124754adf930e856b142415a42cd9ca60ab470f42b5923e21b4003867f0cf60acc46880ad01163fc462742b38312001c122824704ca02a2141c2b527c61fea110c05f0312088417481090cee0b22140c86701e6201a110c05f06ca0624110407580be062403a810f02120d9417482218cee0b12089c2210312) (ReplayFast.packedGroup 6 0x140c2828594865322d40c688f2827b1f4c02f800702790b4e1ad859c85971f9419984d680cb186c2a140538fca0ca41c581890706091402982e905ce0e1c02f850505a617fc13587d3000e1474032834d0a0602b41f380c90d964e8c24392ed12660b2c33e85c911ba21f4045897685971f3c0c387d70792037c16543c991f615fc467434d831209143e9805f000e140c05680c700de04f627d86fd09ad019619483870cca014c173805f0bfe1f043e98329071606241c18245000e029c02982e705d2000c01d838700be14142ff861d0a0613ac27d84d7061e048c032834d027a1db21a6c187160e14bc58b432980be014c0c4834d070a0ca4a0e434d869a014c1c6835909ad0df63bb8da6869b014c02f81890702019c194c4a905890b4e02f8521031214740c395cd05ca577c32b82990c020ce4321405380be140c02942d1820e21ac47988fd101603c4235428b9e16089c77b4257840a07ec7fb40538fa6014c159823186b6135a029c26b0fa6001c0c380ad06fa048c1698231079222c443388d911a21f640bf834f088a095c0b386d50d9e1a6405a8053107e0ca41a688cf06420b443898aad154e0a2c552432991a2219c0838807065203c40fd8c4287930b4c3e98007015a04f21a6c3370e3508c611884d6827b04f4291424f9006330a118c0070fa602b41be82d302460c2c1a682cf029a093c118871b020e0ca41e4813d8a5e04f21e4c0070fa602b4083832904d622c443388d10e0e23ac403868d01e24f6c0fc8c42865306240c38c6f18e6148c6768c3e849f0d340a680070fa602b41698187049e320429185c711d5093e1a6814d05a60df400387d3015a09ac12788b110ce234438388eb28ce0c8434682f327b6201a127c113051604f2118c0070fa602b413588cf11f621ac47988b31216148c0bf834f049e1a3495486d50d9e1bec389832903f2243c11886350afe244a1a6c2d306fa048c00387d3015a09ac0c484b7243609bc139834d079204f4291828b121223ec47987d5112d148e0c481870e1e31fa09ec189027a339a1e4c8b110ce2344467889311d205fc1a782d10642337c3678166869b061c639811328ce233a169c37d28f2001c3e980ad04d6017c275870b05a6044c3e7886711b20d3c28287e509ae0d1419986650e0e15ac2a98523096e486c33e827305a20f241a64523800e1f4c056811300be13ac28288f110ce0d3c46c838b059e0534063834d11d6014420f85eb2a750b4e3e9870b030e0b4c13b852285a71f4c38584eb06fa001c056826b05a6219c469834f0b4e1c1c2b5834d059e0b4425b867c8e0f09ac458824d04aa096490d889311d2079c8d845a791b2234c21087e50fa613ac00380ad030e18d41fe91b127460a7424a867c8ad722c40c383210a470a7433e434d8fa6219c0bf805f0c3a1d9c28288f085a71f4c385837d04d6017c0c481870c3a183c1a685230b4e218c127856b10be069416995a515be3bdc0fc87670e0d15ae13587d310c613ac02f861d04de486c167814d05e60bb444587fb0cfa1a340c183210e2644ec2b587078a0a22422d3c60f0fa61c2c275837d000e02b4135808b117e169c383921b029a14fc0f380c88e0f183c2758189030e09bcae688a10cfa06940c68ef68b4f1f4c0c491b104e6486c0a681e70a86228401a81a5020e20740788dfe8a47148c437437d86fa135a291c08b1275135e02f85210a3a13ecac9437d8b4e148c26b87d304d6017c24485050fca0ff435c83330b3e0c3c1c183850e0e14d430d8537095250ac00380ad07761f3c001837d00824a74155815700fa01541938afc8e0f0ff435c85210c0a514c383437dab4a06241be860f23b6219c40380f11bed0df600380ad03120df400380ad11b221e440e80f109f11c1e00380ad000601fcad884eb00aa1e6a2d3c52300be14143f283fd0666159433244d7800e147426b4523800e147426b8523000e1f4c05685a70e161f9400380ad07761f3c2d38333061e0e0c25b82790cfb233c47d808b10d5148e29183330fc9148e3e9826b061e0e1429145a7830e1f82291c007015a055c291917b25da169c27580c9006a041c6e945a798ce037466d4523800e02b4001807f018e13ac02a8b9c84d71f4c02f85210006001c28e81870a46169c135807100da19f428184fb0a0a1f9432581450ace0cf4573830f0e0e16541c1835b225e02b41fe80c9006a4cec1d5882c90430ab41578dfe8e1721b448f808b11a119f629185a70e1602ec0018071074e01b402f85210a3a061c41085410a7a00cc28184fb0a0a1f9433e864b0b2a0ff42ec8ae70cb2121c416c1371b0614c469b47cfa70a044c46c470b8e1620b488787cf07060e1c0a686332a8a2b2a416c5411043159c3f2467d831219f4123470b8b4e2084385482b9142022c42f48218fa6017c40bc0070a0602b240acd830452355a385d1b10e151f3e3e7910e900708a464d47f583122c2c1148b088cfb14840c4851d2832205c33e85670b29169e3e9805f0312001c0c387e50ace0cf42d3866d0fea0984a0c82170a064cd23fac51d0b321fce28485968e1f31c41148c6e827b32941148c928227044c09e45a780be140c3f2833d0ace1f4c0c48007030e02a412384eb0fd20ff463f8c9119661fcc387821723fa0e2c13493eb058a33a415687dd125a169c44c47f38fa6)))) (q (q (ReplayFast.packedGroup 6 0xf8a4e2c21f26c927062da9300937b45a402591c70152099497a49b788fa00824d6c5bb09a6267e24e84668637089c92692530ea6479c18d86e30692435c1ef83db09d2059436c86d101be57e24c9c50d04ad262e2948e74930714c44bbc0df1cd525d62948f1892e714a471049718a523efa4b4c52d1a0d258e06c8dc692b314ac60b4205840a07f45f449579c9a035c81749538a523e824a8c52d13f1253ea39892f925e0c141808ea2925f44e4749491babb639322fbc2b124aa3b242fb490b9da6033c6d24413a882104a484c5290a4e14ac79648f9851e290a477c0d31ae123a67db8ca9044e3dc2463cb6d161a089c5b1442b81be2d92209c42b0a9a231c474841326f923a62d4854d069a557a465c3ed24252326298906a918f10ac32348bd8392072c1c648ad8392072ca9b82e3852a0e3208ac2e3022902f605e8da4913f0134219817701592256246910a9127129c5244891882a087c8e3488b8b721e6c233488989121eaa43ed219028d21de21091e129c521be20e824a90cf0ab4180875290c713a436c485d809e50ea42cd25127e61224b074853845e291ca45484f806e50b209fc00d027d212e1ad9194909312c4b114847912a224c005484185e600cc08f483f8066041a41ec04b015906be17381ae906f0ae49b848358a8a4cba418c1d1036504fe1c9813e905f107c11690f6905b143427f8148905714a46f348038a5234d23fdcf2f0a523d5a3f4c3051f191f9622a80908fc3141c28583be8fab1f5481b84cb20451f5626384c920591f4e0668e2a8f9f0bec9b647c1a99214f2127c7c1049e32223e0d585044e08b47c5479b89fe18f23cbc037072216cc9804777845e524a3b6c4d703c207741c6476794fe29dc5f2830317dd04ce09985a2835f098c0d781e88e9b098413294608e3b0b04087471b8c2a1c5e1e98542863f0c7c59d470f802a2f9a36dc43d0f9d11e62df847884bb1b6c12e419586ae06521bfc2d906fd1c1e17296048dfb107c8e246fb8a8a56b236dc0ef1d190b4e169915a8ad711a42b546cd896a2a1a364c3932a611a661ad8a388ccb0d5c0b44651872645f2321c0dd2c0118f62d894b48c6b099c531460188720eea2d2c3332c4115d62dc95fa867318542d885df0672531226bc2950cba1b22207d27508120844a0993a70a7244d4169437383ae186429f430f844e107494681a885a74c8c00b83ab0aea4b82165c6db035109ae2958eb884af141c30440b5851231fa02fc40f081601ac1d4405786ce0d84083405383f21c7201bc05304d600dc89b805704ae02d404187d300be147426b823100c213ac13985ae846306241b9403780ae095c05a8083006e014c3e9805f0312001c28e84fb26d61f9426b963b027a46c41b984ea827b498c1e8860080af095c05a808300ae00dc13587d300be062428e861d0a0a0d34123889310ce236447483fd11e21b34221932b149502d602f850300ae014c13587d300be001c16980b509f6141426b9563027a02b41ad82b2827b06240c3824711620ff463f8ce303fa328a05ac2d300ae014c13587d300be001c28e818709f614143f284d705964dacab192dd0b5e22c443380ad11b223c41c2824d04e60d5c18787d9024611140b386d50d3202d4028938f027a08c2169c0530fa6017c0c480070a3a169431a84fb0a0a135c169806126d6558c1ad8ac704ce19b4121463580be14741a645a580be14741a680070fa618d405682410c7a15dc02f861d0b1a13ec26b82cb061e0e34091814d0b4918d602f81890a3a135c1a6806106e70d6ca19413d972607ec0fe8b9a80af017c28e821f00c2001c3e9821f04ae02b402b803700a609ac02f851d0a4613ec28287e505964dacab18373027a0ff46698ce3194607f445f8651117904f602f850500a613ecab182cb0006001c2d7838528ba056c09e437380a6558c00387d3043e02b42908187081618d41cf837307fa16bc1c58535052e178a31ac003075218062eb854284af140c02f4231830e31c464e8ca115ea2e5a02bc21f00be147402b80618a06293202bc60f0106014c135805f0312001c28e8057044e140c27d850526d6558c7cd85c91f56129424c87ad292a560a02bc0372b4a0a2c307821f00a609ac3e9805f0a0613ec28284d72ac620ac0d281bd0e162dc402b8863011622fa02bc4eb0106095c02b818d0cfa030432b403780a609ac3e9805f0912001c28e80610462087c28184fb0a0a02b49b59563298e0ff41b984eb04de032401b83bb0b923f9c7fb8fdd083a260c45f855d244d17261458189044e3eac7cd8f9503fa107445f45c381be336a145c60f0312061c14543738a4609662958ce284631f4c118886704d622c4030805300be187428184fb0a0a2364ab188f106ae531c47483fd04b2110c3cb423180c2062413182310489018602f85030fd215dc3e9805f000e147430e859d0b2a098c29b84fb09ae0b2c16985a706b60c3c1c680830cda048c0f38061074a01bc1b9456b8ad645fc2e1890a8b4f06241ad938085a7017c28e850305960b4c09e45a580c20dce43b89750e2e292a029c05300be140c28287e505961ba4332406180c20dcc0b386d50dae1d443e1867113122af44da406190f222142748abd07ae01843a6437382fe0dcc1ab834f131226f44da8935087e169417484bd106915ae2e7917e869b) (q (ReplayFast.packedGroup 6 0x57fc30488b10ade2ab442d86211372156c466485b821e06244d5893110b622341108075024a3ac2458c14d0c462ae40c385d92292289c09b83131aa9133601b88c5000e03a428e83e7113e287c55c818711e2133431088ed268e17644588193119d231627e8622899b229c470889f1572148430184cd0f833ac41828fc48a7b14f42b287c0914f13ec311489f89fe188a430c8d711ba0e6446a476791b223841d788d48c4703a455c8037053e001c28e83e910c224bc4b188a70c46250c4d08a1f0ece0c147de848d1f8a227c01b8521030e26d4301862113664d1c2ec88c50326241244fc0e90a3a001cacd4767806e0a7c3118943143e03a428e800707d22ae47488767118a4d1c4d986212b3626d2311c037053e2ae407488610a3a001c1f483eb030e2614311889f043e14244a6861f12964d1c45c898f1cd607ec0fe853117923aac2048ea2931f06240c384c9263e3c5c7bb86f1217e063c0d4489f8c4603a443089850a3a001c1f58ab9006e0a7c0c488d3113e13247bb8229044e40c42198cae913f188c01b829f11a624bc49f80e910c226144b188a703123aa473f848f044e08a46e38c5d113e3ab2311c0e910c2261428e800707d22ae450f86250c461d9cacd8037137e4d1c4664767806e07ec0fe876727ea2ab24c2cab91d2213247de49638a3a001ca47492f8a3a001c9b580e8914f03a44308ab9006e0a7c7528341202e13244a148618a42001c28e85e9a6d6119a147c8f111ca189446940e981d213f42f4828f157200dc14f85210312140c2338af512860d0421b84350226091c47245e9851e405491f85e8851f03a42909369051d215629890068fab14c4751428f957200dc14f84e50bd20a3c57980dd1f790a3e01b84e5157217a457a8ac701d210542908ea904960f7c758873b0a5e1c9c75783b50c2a1224a6640e9806e03a414784e510a917a601b84e5053e3a9c2f487d5128521562988ac68bd32ae475383051f750a3e1478ac70a6203a2147c0e9030e13fc28084fb247e4bb4a8d80e9006e0a7c147893f0a62287a147c5e9051d1d8601b829f129625841d783408bd303a40c3863d2a2d0f8649d89890c42261a147cab9006e0a7c14783e11276262431085ef0bd2261c48f898505d645221f0c0e9030e550428e81870836124c2988ddd1e364b542ce428f83122e3c7bf40e981d22ae401b829f0a42062428e892f1d46401c7db8f7112762bcc27284ff09f648fc49f900508360ebc80689370b2a14d42578603171d03a601b81870ec203a478a8abb09ca13ec928886081d31d844ec8ab9006e0a7c4fa84e515ea2b1c4a1897f01d226841df8341083a0a3c1f089b31442215445388850a1a18f44b1817719322bcc62e4963831208841648b8f00ea24aa453c15d024a277c4b18ea887c32b0c55c8af5006e0a7c4a18621136a14344ef811b105204441f08e1e81d32ae457a8ac301d224144c7885502ae0e241c3833b229a23140c688a6931f00dc14f818901ce20a408d8101024204a41798e7f037a229a074c037053e250c55c81871592263c28289b50c4226cc51085d910aa45e40748828959300dc8d589b30c4214144da49f58ec22ae4290818713ea11f414e8861158e119c5648ac290c3061c14e8ab9006e0a7c28084fb13be046c4308ad110d6240440580f31b8e0c147034ad1943e2ae456e830515ce0c4a50fc037030e301c77f4861830e0a74001800711ea4d2449f813901e633e44308ddc93b32ae401b829f030e2d445b68b7b15e60c1427284fb24a2287c4ec476195a21d8455d8aef15852bd626284cb1d512bbe56887611576033c57a80d31d510a3e5618ab9006e061c14e828f15de241426284cb14112bd655c8521030e4fcc2338ac3053a2b26577828f120a18942828912851f2b0c55c8037053e0a3c7e18af315912bbe55c8037053e250c47a84cb15cf0a3c7574abb957200dc14f81871d4e3eec18289430faa4fcc6b6829d15de40a23b0cad1157200dc14f818709ca140427d923f24a20a7457387611d4e3eec6b68abb20512bbe14788f495cf061c14e8037053e0d043b288f48ec3550c55c8037053e1d841828adf8a5e3aba3b0c187053a000c003893b269224fc47a841d075e510c49b80a9006a042407c876095a3061c2128e6a959714bc6ba4ac7957200dc14f81871cd63bfc5798f1495872ae401b829f1a262bcc6aa4ac18a3a167436d4abd8a62404a55cc0371d6600dc0678d7895634dac6fe49c183122702556caad15623fec74d4ab186020bfc7704aad9f7e40fc1828eaa95571424ab14aa783f61a42552d1c9240a4fda54bc4a113bd2a1e9dd93149507153421783e294fb005403f49c98a922724ad5857094ef29dc117822d1ed529de6468229193929ae2bb887f045e327a533c49d02ee277a024c0492ae9298e27f84fd0b39274e26889d308cd296e01b910c94a7560c66d43b9893228741dc406b8022157a016c26f00d600b4065434186823ee4a448e948683294c1a083052041294e75283011d99292e52783350435117e23e85b508bd118623384610b6a121a523d15b26f652aa1a0c30305fe3f82154d37304320a741a04205840a305c0fd8f4a840b080c1028bd484d309a41544a4383fa1a42520c3cb074128f611485f6947300dc8ac4a2fa02619a480649f9806e28524e9c4fb0a06) (ReplayFast.packedGroup 6 0x42e4ad78594846700dc14f893b0a3a234c2ce8fa50116319c6698ceb15e6328a094c37d006e0a7c0018189000e147423f8451098e08cc09c893b269204a44a184fb247e13fc49f894d01e612d43f788d30b3a022c38f47ef8312091c3118577140a245a3f1cc431c1610747064129800e00dc14f84c700064d2449d812911a6022c3f18ca718b6132c64e47e3806e0a7c49d8007098e000c9a4812911a6022c29084bf08ce1fbc40e891701e21f8c5798c4a903b00dc14f893b000e131c001934911a6022c290846703121474164850527f616747d28c6115e6334a3f7c93b11a6022c01b81890a3a325c1148a4d19d504a625f8007006e0a7c263800326920624af88623122e03c409487e381d206246e6825d187a10749fd8dca825304a43e0c1571089139e01b8e0d1b8a132c70b423388fe131c1be80e9006e08cc1ba84e70c461f8cad282ab123e21b40978e970f82316a3f1c0e9006e062417f83011da231b474782ab123e1f0620e923f0681188e0c487c089cf0dd425f84c701d200dc0c4862305fe0c047688c6d1d1e0aac113870b11b2139c16446238a4212fc23380e90a3a188c181862518b614142ce88f10c1e3a72311c37501d2569415584bf098e00dc0c48fed194e3a84385812f059221e4273d3fb083a0d021bac0e9006e0dd417f83031c2d0dd607480371b8a0c046eb423388fe131c311945109ce13ec4bf8885010e1fbc119808b11c908ce0c4851d048e08cc9998374846742e40c495f101d200dc14f818704ce56bc12182332949139ea28847f08a20df407480370a42062428e8467077e0d0427f87e3048e57c485c85770b2a56bc304881d09ce10745078e0d10ce392a40ec003000e25ec4908989103a12d450247e38a3a16743e384210fc51f1e01b8e5f06023842311c47f098e03a401b81890a3a188c91f84ff09f60d043e395a50ab65074a46859d05021f2c41d822f111b0c0c62d47cb81d200dc74e83031ffd0a0614088e08f8f11fc263837d01d200dc0c482ff06023b446368e8f044e10742ad88d90f835074a46462388fe131c1be80e90a42062428e846712fe20a444280f112560b24a0e850527f652344da859d11ca022c2bf8c6105fe328a263c5210a02141c233447f86fa00dc28e84e50856057c3f085070a1a05f41b183670b3a131c29e8761105224ac4d080f508fd131e215803709ca0a7c0018007128604e449f891711a61d8407a822709f1057e01b84e501d20a7c00180070c46250c9a4877302be132c26480d71c85057e3e084c719c2057c72a47c199ae057c7254773806e0a7c272894301d21dcc06f8eda8ee71dcc06b8dce8ee713143b94761806e1d8454e8ea08ec33f8c01b8a9e8c4700dc27280e90a7a188c1818fed1fea385c65384c702be2212311c53d085600dc27280e9031228247508dc51d2e316c26282ab12fe2214495808b283a2aa229ec0e9006e0bfc266c0df141110ae01b84e501d20a7c0c48e832b4a250c17f94b086fb03a401b829f0a420624003851d07d61334a1a84ff0a020efc084837d0c1210acad28221127e249c17f825c88570df421580070a3a1334a1a83eb0a020424074855b0a790df621580070a3a1334a1a83eb0a02042427f83e701d214840c4818705925074301948d029a14d42ce806707fa0e042e184eb2b96031c202879b06f914f6003851d286a0efc1f584ff01d214840c4847f048e57c485c85952b5e14d430484ef0c4511fe01b829f0a3a167423f8ff111b2234c1a0842128a111fe0748037053e170c72f8e110602089c469442b800e1474266943507d6140408484ff07ce03a42908003031210ac29e803d04de031c202806f0ec2165412383fd0b861ecc23f86090e16156c1568e5c88ff14040848189030e0b2417380670f360e041bec47f053204dc1be47b383123a2406e8fa28ec3001c28e83eb099a10aca1a8501021213fc0748521031214dc30182c909de1d8406f8fa68ec304240c482c901d2156c311c0db1ba9156e9f182ab050628fa29ec42b006e001c28e84cd286a0fac280810909fe0f9c074829f0a4206240c395e30b3a543c27585c307fa14dca6387c72b4214f4aba82e70bc21ecc35c84810f9510ae0018041085646c42a0442b80060104003851d099a50d41f58501021213fc19385430a8205341df80e9006e0a7c2908189162610ac27595f12b5e18240e38917095e0d02266c51d000e13441f544afa716247a074c51d0c4603a410f84af0226231427f859c895f03a410f86230353001cb0f40eb927a03ac47a40e98c4613ec31184fd006e0a7c266889f129a188c0d480e90a3a24ec25784d10a6a251c2ca85791d5a037481844af899a00dc14f893b01d224fc3118a49126e0ebc75280dd09a2405a0d4c62309fe00dc14f84cd127e188c0748ab90a42180c2578eb11f8a4c7c37890bf09fa06247bf81871e3e24fc003851d07ce0efc49d901f075e06a449b8531037a40445c2839f24c513363118ab90a42062444f88a7118a1404266855b0c064b5416484ef0f81156e00380e90a3a0f9c55c8037031205342ad85350ec2159432f8663235e18541c082c511611d861df8037053e0f8401b834110b618843b089aa90b726bc1d789648ab7188c00380e90a3a0f9c28084d1077e2ae401b85210312061c2ca8247056602a41c083612b96))) (q (ReplayFast.packedGroup 6 0x7de7f58229214504ce2988e08824f148450b405380a6140c1f3828f024e014c0c4850b085e091c224837508020a040fb813318b511260c48053051e10bc12380570a160f9c0938037053e0bf446984f90c1e1ecc1138e1083ef03a401b82ff03ed0c0e074803714120bfc1818ff485fb000c00382fd0271109e9f18283104910060c4824707ce049c1ba84b50c1e0a021f3c12700a60f9c281805286fb43c40d5428f80a6140c1be842b006e014c1478509024e03a414f85210a160424311855b0c120dd4a028440851f049c029837d08564bcc14743e78a1604221bec05700a50a3e0298503006e0a7c0298127051e0df427e8521143a14f43b08829134203cc285888486fb000c00381390a06142c17ec93f01e64d22147c05309fa00dc14f837511a6250c2738227189630f42658c54846704e449b801f0fbd07de0fb816082675694029841501d200dc18184b506ea214c653412780a6142c093412f8a6239ea093c12700a604cc119812f18b600dc75095a5053e001c28e84fd2b3610bc74e822f051d08ce0998053031210bc123412f8266049c029823305fa015c09742fd806e0a7c0c488d3044e183c2178e888467049c02980e9006e0a7c0c48c6d18b20c044698229085e319a099c12700a600dc14f84fd0466250c0998c6318da131402b8cd082670bf40998037053e08cc4698053044e015c21542fd806e0a7c02984fd0466250c02b87608467049c074803700a6015c26641f78602089c6364133824e014c20a80370312087c12385090b1e04cc21a834102c2140c02b810105421c143aa91d882c303a401b818929625692099c189048e15dc029858f006e1424af884fd053e000c003851d030e4d244a1894d128e05fc1ab816105fa0fb4274844903ee08cc3ef81330b46187c3c6894b0e92198c2008051278d0bf601b829f00a613f44a1821f024e1054281805708561dcc3b0810f21ea0a843a98c62846714244a68189048e15dc85c95f128921c2449b89170a06212449f416180a614849b4816083ef00dc2a985590cc6252a0b0c037053e014c27e8943030e29c20afc18914d6294a094c531129d049e06d80e880af14849b4405381d200dc0c3805302be015c78782ff060604a42808879024a21348b188fb0512359a02bc15f024e015c01b816103ee13943b0897e83ef00dc75081871cd203a414f852125da07dc47d91ab25820f8424e958e83ef0a24688416182be014c01b80e903120c046038c6d1d1e089c46c95f1217203a401b8187052e349414488fa82bf014c01b815f0682049c074816103ee0c04636841d1da107de62d841d1d2d058601b82ff06063fb420e8ca682bf049c91f83bf0a0e129c0af412f81d200dc266412992fe049c02980e905fe04bc3b084c710f1049e093851d000e0fac02980e9006e062426884ff0a0213ec4c48879077e25ec1a0810108fe167446c84b514d6183c247848d05fa223465341278a3a001c1f583e700a6015c01b8521031213ec1df84d109fe14041a0810105d211fc2ce84b507fa1084adc81270a7214d430182c5070a16bc9419575129e12048bc85df126633742bf88dc824f216c2bf8766820303a401b829f0a420624304810f06ea0404493825d084e2202080c0e9006e123c2498a0905fe3fca029c037053e24ec08080070a3a0fac02988d301d2000c26884ff0a0216747d293490116170a029c51d000e04041f584ff09f600dc14f893f000e000c28e810107d614049a4817f030e0624af895ff1172091c2bb80e90a42253423f868906ae245c304810f01fa17bc52c81611c0637b43e281f70546014a080c037053e24ec2908003000e04049a4812709f6292427f893f129a04a423f89170c12043c07e85ef141d04a6093803709fe13ec2728007053e000c080934912761474469859d1f4a022c291852f0a62339c9288cc2824f04a42828057006e0a7c4a18007000604049a48189129a08cc1ab8247217211fc2bb891702fa1f0c36b8127023905f601b829f128603a429081890ce219cc30f85e7055a17ac4a58e8312924524232412781de0624af88357006e0a7c0b281270f8104a60038037053e000c08093490a42119c0af810f025211fc119412982521484233810102be043c0c485fd02fa091ca468705259505f60948037053e148423389430ec210ac46982290d0220ea094c05702021484233815f021e0ba40038037053e000c9a4818925aa0b141b28232820300dc14f893b01d21484263842b02021f84283817d127e0d8c48b8993055601d45074101806e0a7c280894300ae131c3b0850d129a24ec290810101fe0efc49f8609122e028c2f7837d025242a4858437d98d61074767412995e6132484e4057806e0a7c0018189000e14741be81290fde207402b859d0e3e24ec9a488d31f4a14044a18f9910763ffc7f384cb1d3920ee01b829f044e319c6698af319d5015e0c4851d048e015c975471f825220741be851d0e3e167425a481d8a1a1f2e28281088e3f03a401b87cb2b4a20741818fed194e20ec38f47ef82520df4074851d02ba042408384fb0a0a11fc2ce8233096a1f2c3f78303103b3a5c62d860f0e3d1fbead280371d4220ec09788e48f9703a401b818905fe0c047688e8f18da08a438fc41f11b112d607480370f960bfc1808ee688ff062428e82472be2) (q (ReplayFast.packedGroup 6 0x4e600e80e92b4a0bfc0b0411585560df2081c0d706e9040631f854280b30164029801d006e14840c48007020602b405388170a1210dc02b94cd0682040412882c90706042431f8543006a42ba081c053035200740748521000e14749ac850702ee143428584b508ce0dd4200811480b3007402980e90a42001c28e814d00b212d40818507035205ec0bb850d0a16119c0338375022b1ae41f582ab0855040e00e805301d2148400380ad102e287407ec0df060501660298007014614749ac401d80b200743408103003a14843048507006e0a7c4a680fd11a6040c290801d0c12245c1a885e700b215dc029808301d2000c003851d269219b404f867309361f0ca1a86d708560aacac34103803a179c02c857700a6020c01b829f00060624003811506de040c4a4814f0a0a141c4a6934901fa234c33982410f7e1f0c36b866501de0b0c174940b0271040e00e8037053e17f4081894c829f007402c85210c161a043014115806e0a7c08a894d0a1a053a0acc3af03821d7424b414f806e0a7c00e8115129a17f44a48505127e12cc02980590d06001c0a780670212056405680a70b1618fc29f4159803a179c02c857700a600dc14f80070b26163449d80a9128e18fc221889b0f3a0b820a7c007006e0a7c0019349003a04544a685fd12921a34282893f0bce01642bb8053010603a416782e905ca04e417e88f5029e0d4c46985930b1a24ec4a384432649053e0bf81690da61b3c3618713050a1da208ac01d0bce01642bb8053010603a401b829f0a42000c0c480070cce1a2407e88d30482040c4a486030a0e4d240bf83570ce61efc3e1913b0d2e1b5c33280ef05860b3c17482e50e2604e447a82872735040e02c8053006e0a7c07e88d3048200742f385770106000c003814d00ce03bc0bb934906ae530a07ec66700b2014c28e821f0895007602c851d003a4d6400e805900a603a401b829f0a42062407e80ef0592245c2838501055624fc8fa8467044103f601b829f003a014c052893b01361f7c22280830006001c07e84f301721a3c09c814d1136252412d861281fb00dc14f801d00a6029448b8037053e0074286894d00b2014c2908189000e141c2808177127e47d423393b70bde1104110401d80b203a401b829f0a42000c0c48007269200744a681030b260da428284ff290e24fc12892d508ce4edc48b822101fa0ab42204103800e01640518052803b001c02c8053003a028e21d80ac803b001c01b829f00064d2402980830312028c0a78917059203bc33286d30d861b5c1ab868902fe01640c3836125aa08e41628ee902060e1c0a682e5113604e44a488f5097a04541bf86eb003a22e442287df00da08520a7c007006e0a7c001934906ae01642bb8053010603a415785ef0bd6199449f89490dae05343e188170cda027c27d93b702f9028e0038037053e000c9a4835700b215dc029808301d219cc3e186d701ae199202cc3d70146016401b829f078624fc02980e90a4206240ac891707ce25342f7814f0a0205dc233894304ba39942648e52829f00dc14f83c30146056448b83d701d20624087814e87cf00dc003850d0d0e0da405643d781460f0c0298521000e0564304850d0d0a0acc056415980a60ffc0bb840081470f0c29080a302b20a3e284860882b300dc14f80a3122e01641e1893f00a614244a685ef0862142c02b842b021e11020a7c0db04b9028e28582a1082a016401b829f078624fc029808301d21484001800726920564284894d06ae199436986d70eb61f0c12885e70ce610c421b84fd143a10ac4a18761014608a48ec84b1029d09460c4923b0591056601b829f078624fc00380032692016402980830a420d0c1c0838306ca0d840b4894d11a61b3c36b87c302b213f4233894300a600dc218843708561d84051828f045212343388ed5099642620acc94d0d1205fc01b8521030e179ca6686730af6251c29b863d11360a64330825111ea21d4ad94059806e0a7c1e1893f00a603a42908189000e061c07783d70556245c164941d07ce100417e83ff05d2105427e8a1d299a019c4a18cef07020d847388761086e234c05380a3045202ec247821502b2306484c88b9108a0164409440183120b24290850d06c6180c0a682c287ff001c1ff80ac87cf00dc14f80e907ae0aac48b8053000e14741f383eb0a0206a41ffc36105650f9e218805287af03bc01b829f078624fc02983d70a3a52ec2908189000e10c41f584d10a0213fc0d4822105660d8430443d7806e0a7c1e1893f00a61484001800708562874233850103524d2415980fd06c2245a1e1c037053e000c00383e711a6140c283934905660e0c1b08917078603bc078811d10210f0e01b829f09f6250c28e800726d606241e1842b093a370c70284cb1bf10f0e01b829f0a0a25340298083000e000c28393490cca1b5c3e186d50ea21b4c34b86d10e8a140c1f388d305660e1449d84010af2251c2d7855306c2245c344838106ae05fc27d894301d20ab4151866f0c3e252c33092830b7e24e4306843f07ae13a44a4842307fe1aec29a83c3126d100601b829f07ce234c281850705660d8448b83830a0a2534003800326920d5c27d89430a3a4dac029808301d206240be8f990f860aac36b866487cf087c0298507102d0a3e01b81f7277e08a485984cb1dc9) (ReplayFast.packedGroup 6 0x69c52a403980720074003816d050b13f40a242838072007401b816d0352043c12ec3590621079ead28ca1045e3fda04fc56b013e23f20e0c8fd11ea233c45981eb15a905ee515814882bf0e141c48310829700dc1968310813f15ac8bf85c5132d015e01b9045216a0c04800403983ce140c290828f02f6070404f8503006e001c28e850909de13f428580570352053429a8ecb0b2e00e424984910506145c08f80350296029c0af8fd88073027c284851d0a0605ec27785350352142c01b84fd1d96165c02b803903820974496893511a215ec2678e4f2872123471d425d8352142c01b84fd1d96015c0c485ef11e226d40d282211c0a37ec6ff8429086e131453b417b835205ec12dc0fd0239043600e80370a42050409a8a95021905ee281850b084e4c3a01cc09f0a0605ec44c853b0a1213bc987850b0352109c07e8039023d05ee285817a846706242b0822082f7070404f8503003a00dc00384fd0a1206a40a2833106220e140bd930f09de17bc29d88ae82f7109c0bd84528383140c0e08509135d070604f8503124e00dc0c4851d0cce13f40e088a5046613bc29a850b0352268c76588e10b2e06942bd8dff055e3dea119c09f0a06070445284fd0a42199c3048927006e0624003825b046606a428580fd1d962204acf88e10fd6029c0d280851929096e4d0801d006e001c0c38147152a2afc480832f0666230c4d5818d0c3e3d920e0c4fd013e140c33381c10a7613bc119803929c908ce4d085210cce18244938037031208cc49f862520923ed41558e64846714843338609124e0d4400e8123006e062409a84271d96220470a8e0302ca238411493d483830074003850b0289027e04f9427038107de164942b0c0507062a1942b013d06be5c7902b03ee33b204fc5090352061c0c4809f038206bc13781e9003a001c27e850b028a0cc4119932702b508960c48224846706a408185030a16109c01b84fd1d96001c00e81450a4218240d7809f077a062428e947d00de0fa441985970a6e13bc112c4411c0506be0e0809f006e000c01e81af229905f6001803d000e08940b0817d0466000c01e81610c8209dc18c825b0c9e07acad28fbd1f8a272c703425b92ca256c4af857b0f45089632088d11232203c48b89350fba24b422682db068e0c642bd9108838303f40d4401f800600f447988f710161f6c00f816081d338dc2968e60813f079c28181c101d20274213809f0106000c02083bd0312096c112816900ae008c11082cd00ea037c7134023914a2094011895a844b109c0c48b3d044a1dd212dc521051d08960c48b3d167e0074091816111322344493886d05be08948d286cc81d3070400180410a06105401b8521000e0c9c2a0825b014e109c10f850901d2163c5a08b3f169a182425f8b47060218b45a5425b82e200720e0c1890382091c2c785408383000c02081c1064e140c01b8189000e079c2a1850b084e2d0459f8b4d167a2c141808775044e219c3a982d511aa1f644238b4b0976113412d94210c2a2d220f3c1030351071e0818608838300dc06481af870a0e2418881a9803a001c27e850b0291069e28e8571088e56a20bec8d5100e007c3ec4169a7f2203a0b0c189038e2d8c0c481c716d22cf20aad45f295258ba09cc1392b4a00dc0c48b6b060238140888d52827306246f98b6302223502081c0fd06b2019a074c0a5003a03a48b740fd806e0e0c1c3831081d300dc0528eca80b33c4c029c5312009007601b80e900a6007409c8059043e03f420a810306ea0aac0b08489238605520b0c161027203a400e810306ea0aac02c80fd082a087c01b83bd0682470c24780570605058609c80e9003a040c1ba82ab00b2014c07e8415043e00dc1e081608207016402980fd014a105410f8139003a00dc08183c10a06043c1508161a3b2055621b83408207014c07e8059014a10ec281810f06c2589431a854081fb01640c4816101fa0d84081815509523ba439982c482ab01640038053020605dc054826501fa0ffc1b0801d006e05841dd834102fa04e414f800302124b5417486810c7e0e34a3f81bd02d2542c31e80bb0cbe0554154410380b203f41b0816100ce1e5439940fd803a03a4081801d00a603a40bb810f093a03f20b0c17d0272007401b8161037a05a41e8894f0a6205f20b0c05900a6001c0c38161034e1e540d781772395069e0b081a9034e079c0b441a7835204e4074801d02c20164131817b26260dd4155821f034e1b8c35183c100a614e401380af235906a60be801d02c201641318037229a0f44094417b85e629b20b0c139003a014c04180e902f605842bb81a910be0d240e082a105560ab4ac383750dae043c3e185050ce622ba0e0c00700a606a405480af02f605841e0817d00b2087c09c801d006e22640e083752bba0d04372881b091205a401a81088383016410f8139003a00dc290818901de0b2403381a729361a040a686e30682180c396930a835304e400e805301d205dc283837508020aac44c416180b2007425a82b30c6614340b0417b80b204e400e8053010603a40c38381070609041b0817b06d212d444c885f02c209dc15582ad0546561c44b86d30a6a0a6434b88ab0b7e18320bec01d01d200dc0c38f0f06e22bda0b4c01d01d200dc5ba8b57169d058645488af0af222820a7c3c91225)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x17fc08182c905860efc2fe838106c60d840a18149015a16740ad818501d6118c0798ac10226439c140846b11b903ce01c851d0b3a061c2df829d051a21ac480814f101603cc3e34185803a1354241410d830a043414782fc860700dc0c38f1d1ec60c0478642fd83120b2429082d58a0e143430142cf81a640ca14cc0df15a50a3e00e816d030904360c2801d02da0432145c0370312358c6a78dbf186e219c6de410d830a140408641c59aea037c6d440579202171402b410d830a043400e852102e61434b0d814b053104360c2801f0a42178428685072c36119c2778299090604320e1c187067601b43e84185803e00e400e80370a42001c28e8185028a052476580fd066202b453983110bc20d7c1ac86050b3a041c0d780390a3a167400380ad03120714089824d051e0ab433e828b0c1e070a0c2c4fb030903ae0758810854714c4807418589fe061214cc1890592007400381490a3a00e41f5850709de0b3c11240cb803a001cac440b78a5a411200fc0b7003e143427f80ca84eb0c0443b401f853200740b682a3003e0a6428384ef0a42181498782a3003e0a6428384ef0a42181405b8275059f1484170850108ce0b3c5c780d720550b3e01c83bf006e0624ad282211efe3ed4180893e856b062471f8f970556407a151c299003e007429081890a0e1d8a14cc037000e007405b827502860cfc33091af0196007c290851d09f61354301818504a2043c27792c10bc6046c90c811d090249d401a82cd2172298c0d74275806e41fa065c01d006e001c0a28149067e0c4205bc01f016e032c1418274851f071418e82af09f1061629081890212180c16481848507007400384ff06be052213ac38507060e0400e85210312001c13a8359029213ec084875684eb00dc3318039003a14840c48007030e4c4cb0d818509f605244258297015a46840d781c50226093419182ad055e37646ff8289029d093601c8007015a061c47986b90e1602d20e2c8f111d617ac46841af85c200e40c481870f5a08940a781af06aa3dfa0c2c5212c364c4c170842709de0892065c173003902de00e8173006e0e04331801f003a001c05b80cb030a050c0a4815b09aa1c4424041858706032c08e80370702198c00e800706b2043c24e84fb09020514388815a819700dc1c086610a420ad205bc3830241007e05b801f006e0a3c33182990bae00e400e8003000e032c280850702e60efc18883d3028e0eac204815a81970a3c01b8663003e14ec29a814d0072007400380cb06220e34416814325ca056c159820b054609d2065c01f0a6a00dc1478663007206241c293350606032c166824709d60ff4659813d81a230d2065c0b7003e14d401b828f0cc600e400e80c901960a8c85b40b7803e053416781870bb20a642eb828f006e198c29d82e10a6a00e400e8003000e0f3c09e80b7007607140c28385266a0bf415181370505061600e8037000e0c441c681850285071600e8037000e14040b98311071a051c0c2c0c102b502de0a683cf003614ec17092ed0aa600e400e8037031200d416682d50a0e143405c816d02e64b94188838d048e19dc12686db07fa16843d6878d0f1e1e243af86bd0dde19fc0c2844f016e195416c81c5055a299404488d085ab0b34170814d007200dc0c4851d030e0b5420682fd278e0e142cc86db09d60c4416286870cee0ff4528867f0fb50b5616682e1029a007401b8189000e0144a1582d506220b140a484fb021d0b562a980390312061c99a8303048e0ff456084eb016a1f22139c3fd0fad007e00f82990bae000c1d48039077600dc14786630aa6061c2ec814d003a0b5418c803f0a82542c13985670aca0e340b98303068256c40ad90b68683000c17092ed075200e41dd8189030e0144ab982470db60d043eb83478072062433e83470512519c6b082271a990d1e01b81871e860a2c79c8f5f1e9a13c4785434180060ea401c8187029e0d0430788f111aa218446b88dd28ce23643448acd087e1d1a1a0c0030752061c1a0852310c231d21a0c1890512519c613822918490c0e00e800706050c661708553029a00e400e8189000e061c019853703ca0b341c68173266a091c27586db05fa01443e480b507fa0c0e1af882c816b02d461a42fd8a3a061c10a936085c300e400e80070a3a55aa16ad345003d01e62988cba803f00e41dd8037051e198c14c85d7030e17640a6801d000601e40ad82cf25da007c037806d054620d429b827300820e34064817307fe041c2568427103205f4011869d02d105f601c83bb02c212bc5a1401f80720eec01b86630006062428e8187007a1e6416685412bc645348878599070a093418882c50d0e4c4c256817d003d0b3e30a8298859b00e400e8007055305c405442a38a3a01bc036857080f30a6430a81870bb20a642eb8137000600e41dd8037051e198c0a6801d000e42dc03c8041007a0794063838d25ce05cc99a82838286051417d84bf09f6062408482c9084e28ea03cc01d0072061c2ec82990bae04dc85b814d00060ea401b828f0cc6001c28e8079229a09bc29b910f070a451c2b88311081a13640a340798006001c2a091b10ace159403c805505050a3e00e8007051d0a6600e8037000e1984147c33f06665622141c32715f506a60b681088073140c0d48283066200e2143c1870432) (q (ReplayFast.packedGroup 6 0x19c011853701da061c0c4810d029a008c033807503d2000c29d803d00724e8c29b80eb003a001c28e85a70b32017c27d80c707d6141c28286db028a0ff4198806f22be0a5c3659313049a20843d681350c2a04143de811280bf008c086853b00be00e41df810d004614dc03383590271017e03380750006061c0c4810d029a008c0f4803d018e00e41df85370a3a169c2cc82fb003e007401b8521000e0c440a59357066215bc03f808902820fac23386db00be03cc30a816d0a1a1a3c1fe81af10420be43af880f01ce210a044c0390a3a166400e80370a4206240038109028a040c27f84270c120ff472e8e5f1c2237fc7118867189d01d601b815e8047000c03a804100720eec033810d029a147405a829126261504011823123620c9c0b0891f0fba234404487f5161e2c5403084ae8047019c086814d016a0a4498982e1000601d402080390776007401b818902e220f476584fb09aa109c0be822500461d640b440b580ce04340a68039003a00dc29080f5016a20f4076835b1d960acc2c684fb0212071a05ac10d029a03d400180750082019c0758039016a08c48d8832709d6185458b40b58a8201d603380eb021a053401c8037031201d429a80ed016a185409a80f502a2091c093833106220e141af80c907fa13ac6734127821a053403384b701d60714079813681db00e400e8037000e14740b880a9107a0d6c76582b309fe4d4205ac173021a019c0a68291262601d41e9861b024e12b429a82e1003e00e401b852100060624003851d030e04e4188814b02ce57c4198832f0bca166403b856f22a61b6c343865301da069c1fe80b50b92079a09cc067007214741af835d06b616741fe81390a1d05ce08680750a6a019c01c801d006e0624003851d077e0d14253850709f614141a682c91d9605141fe80ad06620c441c280c909d60604627885f113203c43ff4075800601d401d4167806e1484003831102960e24198832f0bca031c1cf8a7c80eb04340338039003a00dc0c4851d274614d41e8807502e220f405f835b1d9650f41224075821a14d4170806701d6053401c8037031214740c3807506220d7c1ae835906b616541fe93130db60a5c12688210f5a185409a80f30f7a0b4209cc2e10db64c4c01c801d0a42062427d84d50b861824213870b09821eb203ac01f0006001c28e838906620cbc063856f2861019e086814d003e00e400e8003000e147403a83eb0292059c0c1817302e2143428380f500ce0efc0e980410a6a04e20e9c10d00ea059c0a6801d000e05240b88173028e000c29d81e5007a0e340a980c683070074003807502da05220b3c01d000e01d40a48039021a05340c1853b0a6e4534887826304de02ac0b680390a3a166400383eb07761b6c00e8149006e14840c4941d0a1a0ff428380f50f5a119c41089351256245c49384af02ce189424890888307007400380750292147401c83eb021a053400f803702da05cc0b8850d0a0e03d403383bf027214d48d8832702c224d44958917095e18945c541398072062428e8595048e2b041fe87ad1042247c4078931126a245c44c892d11a2060c16f8253063d01d6280810d09f6053401c801d0006001c28e8143021201d4033813909fe16742ca853704ce14d4020838d0502054c4f24139800e01d408684fb003a04240a68067084e050c00f8521030e0b8427f84d50c12186c11281392b8617920b3c039123e234448b88b503d61f8a09cc109021a053403385210c1200e415983bf000e02b456084270bb61d7c0c4818703a6093203ac01d09f60424003814300720efc00f85210a3a0e041c28167015220f412081c306c20da4304842705c21354112815b00de02ec2b985af051a1e7c22389fb12da247403a8138851b388406f8e4c82cf13fc1c284fb021200e41df81890a3a059c1b082470b2a0a0608685370a42000c30484270a6a4a74020832702f9059e1c28381000e00740a180eb021a053400f8039031214740c3859d06da059c27591bb018e01bc14b85730cfa16bc1fe87bd09f6042430a82c882cf00e400e816709b22b020b3c01d09b20db401c851d0b3a0e141a1801d024600dc0018189000e0a046518ceb06024d244a681670dae1f0c33985e701be0b2466d810908ae4bb2140c039021a007c01b800307fa14dc29a8041253a0c9c58c8b0f1622106c1f0425d8072061c63f852318f231dc20d88d881d704342df80f301d503d600e852101e904d6b0c801c81eb05b40b98067132503ae07580f48227061c14e801d006e04d4198825d05a103d60c385bf053a007c48781870b7e0a742e588fc81d70434976814d0b7e061c00180eb007200dc0c496270a5a14bc6948d2d1a4e34f469583a90602186c1a282e10a6a1d946988151098a130c69b40eb8b7e043400f8187053a03cc075899b0b9a23f2075c10d0b7e03cc976801f030e0a74075811308ee11bc23988f9021a4bb40a6861b003e243c345880b021a148498980f5035313ec0c2c4ff0c1103d62f3803911f6053400e8037000e03d428385fb029221ac4898ecb01e258da07ac03911f6147400383eb0bce060c29089010c1203d49ef86811c86106472740eb8b7e043400e85ff035203aa089c8f31262173c49140f3829a06142418a370c3503ae0c385bf053a04340a68039003a14840c480070a3a) (ReplayFast.packedGroup 6 0x5360d6841b0297474436f414181ae39aa09fc2ad1cd504e6001934f1cee39a420d93530452432439d4113822639a209bce670a623a0209ac11b143625da093c53104d504862978ebc8237000c08d8e6d1d6e2854135411b8a62046a076c3ed01d9046e0018e73142a262a089c2011ce904362948eaa820b14c473341038a6239ca080d3fd0a124cc207ec6a922b503ce0e79371062a03cc15e80b481eb000ca7d40f3836616c49f58615015a099c2c495f281db07d441a40eb891a0eca073d2972849032e001838f0b6e44ac9f5826d2bed03261e684a50779031e2d8861504e2150c173961a8173108411789f08133000c1c8800f0016003c0f193a3142617d450880992b6102d626b876d071a16b49f540ad8006462a04fc5b9058206146fe40898006149203fd2bb039e585c38d407787a64d5203ac339052e531202fc05f1d4d019e52490c680cb10dc1dd405f81a2346202bd0bd08361e4a02ac003072654ba01cc2c12aad00de001813e804751ac01e401d88ae1202003c41d21ed000e00e805f0006001c00fc16d021d001e011801f0a1a528c003401f803e017c2908003004650ac3038057007214742ce84ef023a0bbc0d7401f8046015c85c811c800f007401b8007050613fc8b6400380be008c290818900ce07dc01c851d00ce015c23f859d00460ba4032805f077e007c00e8521000e061c07f850f05c21354560800307020e141ac82bf052e050c0ad805507fa053c2d78711090217945e98495013e1774145893b05120c0a02ac007004603fc00e800306b2050c174818707020a5c01c805700ce11fc02f83bf05c22b0428784d50a3a167404484eb038618fc1a340038072015c033847f00be0efc032802305c22b0400e80ff0a1e135428e859d05d2007c2908189000e061c16286030006050c03a807714e61794931807f0382015424a84eb0ece18fc30783468113015c01c805f077e1474033847f0b3a0b8409e8ac080ef001c01180ff003a000c0a1805f0a42019c0c482e9058a180c01c805708fe0efc03282e10a3a167400f93d1237613ac23d825d07fa15b412c4075804603fc00e805f0a42019c0c482e9058a180c01c850f09aa01da001c05f0a42019c0c4802305d20b143018039003a03fc28784d5006e01d48af865706220cbc00180778c2a120a001c05f0a42019c301803900ae11fc1df806500460b84560801d01fe143c26a851d0b3a0ba400f81870bca498c03f80030c7e015433e8347092a183c3b3405585c200e428e806700ae11fc2ce805f077e0974a21958b029e332a001c06505c2007c00180070a3a467c03b856f081a0154143407f8072015c033847f00ca008c07f851d0b3a007c0c38535006a0ff42b784eb04b231fa033c02305d200740c4800706ca0b0c07f84ff0292051403a915e80cb017c011801d023605b44ef405f8046007c00e85210312001c0c3850709f605240a280fd00ea0cc4667805f01121794033874b023e12a403240678006017c0448067004600fc03f84a9284d022602b803900be0eec28e80230a0a13ec2838037003a001c0a48ecb0b3a0b8403384eb04ba0514198807501fa04740ad849d090249d42d783fd04b101fe02b803900be0eec28e850509f6141c01b801d000e0524765859d05c2019c275807f04b9019e01182e100ae13ec2838037003a001c0a48ecb00721474282859d00be0eec36d80fd028a0cc46678075003e061c06480c7038618fc387806f023a15cc254849d0b5e12041fe834700fe31fa02fc02309f6141c01b801d000e0524765807500ae00e402f87b109d5017e01184fb0a0e0074003814901fa048402b8067094e00e428e850509f6141c01b801d000e0524765859d05c2097424e805f293201fe00e80230a0e001c27d814901fa05141988ccf0072147428280371d96167402b801f0a4217945e99443013e053c673406780460074283800709f6096c0a4405f803a008c283800709f6052407e81450072147428280371d96167403a915f00ae14840c384a92c36047cacf84eb07a214d413940578072007401b800700ae141c27d883d1d96052202bc023003a015c0b882cd006a277c08d40578046007c01c801d000e017c02b814d019605c41668149107a18fc27f806725aa50aa033c039003a20f40e180830a4206242f3860907fe0d84384857705860c5c19b80ef00fe1a2c05a80e700ce21cc4b289370c42065202bc05f00460074290818900ae181c30182e906ca0b0c27f91f080af00e400e80070112015c0b780ac80af02241b0836900ad022602f80230112015c17480b904a1015e277805681130074003882c80af007c00e87ab0112017c01180eb127e4b044d385210bc2015a075c01d0f56017c01c83bf0046001c0c382e1019605c4166822503864b040a4884109aa114c11983292281022601c83bf130e26ac4b0893113760ebc2f682b480bf00740b8803900be03f40118007020202a202fc07501fa020c00f8039003a048c01b80ed02e214dc41e835b1d960acc2c68787062215dc18b832f00be040c14880ef0bce01fc34580b501ce019c47b887312ca227404488ba81cf00e400e8123131221e447d88a1011222fa05ac01d024622044d7890111862294044c17f02c60d5c16c825523f101fe01c898712c226ac033c4b102b1017e5138023821a))) (q (ReplayFast.packedGroup 6 0x14c42a783a9012e4b5a23dc52d206511de298846e88e7105410f89f088df14ac80544578a624022229c531088d113e298852b20e111362948d70884f109c06e804d28760d12225c52b215511262958d5e888f14bc83344438a563fba213c4270883036c0678c28887f14ac6584427884e10fc22080db019e2eaa220c40101b6033c59280cf01b61b2c201852b1ae110fe298843781b610ae0678d68884f036c211c0cf1aa90fa62dd840307d1106652d8cc2880306f455343ff8842478487143fd8a563f3a1f5c52b1b490fa626e93f307c30f849b343e7884208bc54243e18a0a4a821ebc52f1fa50f3e5c0826f16fd0f3606d832981ba0ca21e4cd7304de35c21e1c5310a5e33121dec531049d0ebe11394a68753101498884fd28050e86297852b21190e7e2958c0e86ff100c36543758a620dd21bec52b20310dd6295904e86e314ac66c436f8a5642021aec0db019e035467c43558a6241421a9c53120a90d26297908e868f14c42979052868b036c19443418a5e40ca19fc52b205d0ca60678d6e864f40bc5be8323837a290a18fc0df1d090c7611791c882e749440b993f282c3131420d822907be17cc0b0873a85b308a420d82d8862f034c68b42d9a17a27c4394818f246d07a6156831a83870d3c36c41af8b6206ba0e0c011001505f60be8e74835f1854b0d418187da433a0b1c0df034d01ae03581c302cd01ae08981af143201aa09fc5a90add04be06b831919e1040e11a920680d7040c50d806a824f18049cb853923fd040e4bb806b820601ac751811b81a23452035c11b0a6201aa090ceab04de3ab2035c06b027e027e251809e8237059c09781630236059c035805f03023ad409383950382270409041c19d7e3b044a78ea31d7619a420d810523ca12fc6e481210b6a267a0b1c167025e059c0b181818a62059a09bc5b5015904be2988eb6820b1d041ef406b80d6070409b806b1cce041474281e9025d04de035813682d314ac755406b822601aa0a6c41b03a643a2035c06b020a017c0a6816705b23b6c75481690b620c5c0c040c7aab60f2c0634317830a3b5474c822901ae520c6e786f11002074c76242d982ce070c0f4c5b9142d061e2978e9e829b0e3c02f85b7109e04d40a6831703d20b640c34319819a03446e342d98b6e185423e83392a4e531414b82d905ca18120f4ce991daa3b4c0f48ec4862f556cabf8b531d323b5476981bd03fa440a0a6c5b7026a0e3c4278e731cd239dc73a957f045239bc0e9841b0de21cec89f83db21c62f141f692b5002a0e9c98e878080d701ac0a692d0827318542d8813882c342fc0c79214829b260c0354139a67212aca66406b80d6041409c8eb71cda049c02f85b9072a09bc7498ebb0452253c75181f30de2074c0b08eb48273053403581050a6204e2181c49f0f364fea09cce731cd2017c2dc83951cfa09bc73b8229027239bc20d81e50de2520c73541398b72289409f406b82724b444c181388007000c03542fd800626f217cc00322e10b860018a5c85b3000c9ff42d1800657a2166c00324d10ad600189c28567000c645429180061b22147c00313a102560018094851b000c8c1428b800644c2143c003295d0a0e00194be8503000ca0042738006501a138c003219909be001930084db000c9a7426b800647aa12ec0032255096e00185f084b3000c2af42538006445a128c0032321093600191688467000c8c6423180061e82112c003229507de00190fa8017000c00541d38452106c0f241398206000c09c8a15024e000c50a89511cd904e609c810382063ada09cc003020a017c1ca8a150f52074c093813883d7128c44541e98452106ca5381e78de207963bc94fe827318542db8e6d1cea39dc73783f302720a84a2a926e83a7000c1ca91310c2a16dc958849f0c7a181c33c86312b320b0a0e0c0d31a1d04160828e7f01a2343a097c52f1d1504160828eb101a2348a082c1050227034c06f8d12820b059c0898105038204bc0e141c781a23482097c1af071e017c2da847d24c6071c1e0812f16a207160688b1c825f06f40e2812f0a56541468e412f80064c040e994e101a21b7c6888d1f0de604ba0e9cead1d4a3a4420d90ff2429071e1d084fb24a1071675980d11a4907060e081c38a5e34840688eae838306540d7cea9034f034468d4195948213f432341898836092a0c2c003071e4c020bec5271cf1059e73580d11a19044e082811302ce05f40c241878a5e541a0c2c52b01a634720bec38f01ea05f20c1d50b24f655120bec52f2599059e0b3817d030314ac769417d871e03d40b4c52f1dad059e02f816702d105ce25f8171891243520b4c003142a0e3c3d4852f0a563b1c76f8edd1d3611f420d822924c62d5492881bd091227c20b3c003256228542958d1d019a374209ac0030e69044e73d805f022625dc7394113800628540894105820a4b44082813500be39b475b81631d6a3a0475b8ebf1d8239b475182ad00060e54297852b1d7a3ae42da93011d26050475d41639d4605862978ebd0b6a289406b8dc882b319a451e41058a6204120a8c34d077d04be1149482820b25dc097813502090536298898a828308a40a6413f82823702082c1052a3a017c298813e829f1284033413f800639cc73e8e69072a16d409f9301131504fe73b8229027e05046e08a251cde) (q (ReplayFast.packedGroup 6 0x16a42a381a30b060e44056879721ca172c11382810b324cd42d14281882a0a04af885a30b420c341b385d903ea08542f980472ad917662d48547106a15bc20686372c0d0a062d4854727fa0a043179302854714bc15145cb8f2e550a2c1d39f059a014a259c4b31966160c21e8cab270a17742ec8caf245a12242e545dd8a8e0a2c65981a3048e326411488da8bb332cc65b848d0b970b6464c45838a8e0e4451c85418a5e32d2259c5470346172c1d6841d087a1764259828b13f2177481844b3896640c4270922d14f6175a259c547045e15042f084b3206a16ec916848910ee1f3c02b44b389661bc439d92650afe07d41f69135031e167c2c14541897e13849b18541206917867de84e1245a29ecaa145d9883a151c0d185d90516091c4f745dd845e091c46d45d9883a176411385dd2086177e44a848d0e5227c4379818f03dd177606982d9091a35da2ecc5d91f8107061c781c08bb3068c1179543083a091c7e2848d21a62a3c25f8a7a8b97151c2e585d9072227e451c83408bb3405c270922d14f64e7a2ebc52f2081172e2e585cf81a62b2a2e6c59f27a5172e2a385b3015a06ea2e4c5b704a602b402945c38a5614bc7fc4597834e0f3403585c309c248b42448fbb195a16ec1ca861d044e165c24b9015195a154c1379027270a07e41da45978b7627e451293fb204a387481585972a7917162ed80208b87069c24ac4952045169e38280e68b4716a42a59419048654fc2d0c2630716186c96543078cf64ff20fcc7290d621bcc3bd842129c649949e980910b0a0d2c0fc91730e1a0c1a2cbd0c1075d164e2958d8e8b1714a4658457f883e0f6a1e6c3cd088115ee2948c328acf311c2948c4c8a7b14bc298905c8a4343aca3743cd81b60f3452d83cd0ace14f406785bb0a4206f46b980b9a5f602e4371848921ae1cdc23345218a42033c592456b8a5e358a29ec1a70a79159e06d83cd0ace15ac1dc80d5019e15e62988cfa877316ec1e583b88ad7159c06a80cf19f9159e1e685bb144a14722b2c52f1c6915862958e3304de38c22afca5b1ac1156e52d8d908a43036c290454189661cea290c521034e15022a1c26f1f81150629e841d0256108a29ec0cf1ad9149613790248a4714c47164521aab614760678d6a8a2f549480244f98a4e32c2279c6150c7a47a430244b189624f7a098c527203104b639384c7078257ba095c227026243b4049812b025a43da098c6f10e7604c487e44c7aa1649f4aa244c18a96094a259c22f083a1c9c85f877922164cb487044a78a62415a24bc52b204912560698d6c83cb108411781e4888f14ac223447f8a563932223c52f215904c609883de88870e4413744278a6232f21f4c5311f950ea615090e086e314bc666428f8b6e04d2141c52f205108ce297906e840b0e4407a41a7850e069c11982050a9e0ea479384951ce6527c50642058466069c102828f0726125473984e305a2035c6f242058466069c24a8e7328f2105402784e3051e081463d822705063d4415684b323cd0a3e0d382331e2d08160d382331e0d069e11981a7040a138ca4b949f080a51e49dc847e840b14c40d384e328f2525c9dc8371040a08cc1c982d10a56035c48d41a786e22dbc2138233034e08161b8804d04660fa4a3c949709c61eec9dc90311f7a14c480493cd080a081488181bd051e2df21f4c37116de109c1198ea886e30dc404b8233084e0dc41f49497293e101423f43e98a62153c1d48eb686e308cc29883e928f2525c27193b9088632fc2018370888708cc29883e909c651e4a4b93b9088630142018958888708cc29883e90886138ca3c94972772013c1c984470806100429581c11719111e26384468887138ca3c949727723f34201844287fb034461043e987fa08cc2138531062e0fa21fec233084e14c41fe83e90a9e0e4c5e58c6503f60a2c76c82ad0ed50fa675485bb0a9e3a8c1f489d287fb109c11983fd034e0c5e18b812e87fb109c7484317893a4d9a119c393092e129ca3c9497293e138c20a8405062e13cc11987bb00e613e47808f111e5613046ef423389e60c5c24b84a7292e1014a3c841509c6527c2a7839307fa3c0463a8f11044e4fa479785b70466142495044f981b220aa279c497094e0c5ca4b840507fa457479143fd81be125c2538317293e25d218bc497094e525c2029479082a138ca4f8393062e13cc3dd80730a620ff4237852b1c62130483644f3a92e1014a4f839304d614c41fe80df064732a45bb8323201501ce1268073056513c629883fc89df14c47e44497892e037c26644eba9da31d2273c52d1eb513360698d2a892f129c266849689af14ac7ed44cd89c61332260c2290981133602695ed02d6132606f80d301b233e2263c54f072628e224bc0d301be0c5c2a784c7094e51e4a4b84e3009e105420184970afa133421f44a7894e044a263c0d301be0c5c26484c7096e0a0c271804f28f21054266c2270999133e0de89f0899b57b46bb815d222a518a264c0df15c1131e06f84a70fa91306155848f238512ee2978c68896f14c465444b58a62317a18bc0df095e0c5ca4b840328f210a41be4317895e129c9438316895f037c25744b382ba57b2257c5310aad129e2288494894b108443b95fd140d126e2938f1c892f16dc1294495884e4f5a23fc5310a56418a213c42701ba) (ReplayFast.packedGroup 6 0x126492345fb9be603346a040bf817e029a2f9c52f17f917c627082d0830310540c045ef809607022f6c47d24c511e6294900688e703441f5446d81be114a1e4d08527d50a0e2958a6084f7155c8044115ac5611e42369032818f09ec1e4922d091213841ca80c70096069c08a8473077207049f98a5b0b960a0c2f685f101a217cc0de85ef01ae34122f9cb1b16620aac2c945f18be2033471e45f181ae33f22f6c1a704f60a0c91684890bda17c42f981bd0bde17d60668e228be703345a045f1964a35cc0de85ef8452106c4f845ed8bda17ae0668e1a85070a0c2d1c0d10b45172e0fb82d08b4714bc6cf447384f60f24916848909c20e5406385a30b9617ac29880d1164e06f406b847319f517ae270839504e20b442efc53101a2035c67d45cb8b460f2422885310b95168e08a80c704f60f24916848909c20e542f585a30b8a14c45bb81bd08e6177a2d1c1a704f6168c2f68531200a4ac42ef45ed9ad627544fc8d77040235c22f5c4e1072a09c416885e18b8a14c42efc0cd1c3117162988d688b47168c42a45978a62035c71644199c3a0e8e0668d6c822b09ec1e4922d091213841ca80c70096069c20c83a303824fcc52d85972a862dcc0de84730b8a0454068841b1ac117162978e128747106413d83c9245a12242708395018e2b842e283a3037a11cc09982ab232e133a239c04b02d6093415982d100d2029c23980a88b8b031c13d83c9072a1384570827105a2035c0688cf6883309ec1e484510b8a0ee429784188b8b14c42e243c98792031c13d804b086e07041c785df0bc2178c0de80d103ee2ecc3638da70a5e09b414c45e381a22cb22f0c5df079203446ae45df81be0f26063827b009610dc0e0838f095e0f242978b7d206606f413690310d8e07dc5fb43c9818e09ec02581c1071e14bc29580d3164a35d40fb81bd0b662eac36383c8895f3ef40698d5485fb05ac17e4437895e10dc2eec4af08ad17167e483910a5e14ac7e980f51f9d164e20d8229238510de29892a487b31714a12427b834e01ac063843704f60ee452d859301b6033c6b68d7303ee106c5d58acb136e4fcc9288d71097e12241fd83d88bb3034480a45978a5e14ac7f489b71fc9164e06d851c84f709ec0d38345868a01aa21bc531034e10dc0354583a8520f7a290c489076513d620d8521242911fe06d900488932a245fc44278a6213d21ebc52b0a6241b21e6c53107ad0a9e298900c815b16cc056427b834e097606e806a825b14ac68140c7834e0a9c09680c701be03441e6806b0a5e30c427093f3186d04b606381a7079a1874096825d04f6037c06b80d11b320ebe4d68cfe84bb04b4153838f018e069c1e6806b01be03441d78d650b6e097422443af855a35749168a5b0912507c6b0412d854e031c1e683af034e037c09683b9084e035c0688dab051e200423f44278796187415680d701a236648d3831a825b037c1c7812d01a236542db825d0b2504b6113838f0c3a0ab4aa380d70dc61b7c86b86f30a5603442cb81ef063643f40fa841f0a5e0bec6c9826d025a422a20ccfd91fbe11f495743af818e037c06b80d1075d0b660688d58854f031c0d383cd00d60a9c2c184270bb214c406f8cbf245a122406f8cbf05b21062153c0c7034e0f3430e85830b46176413dc227083a037c06b831b054e09ec87a90f710c6281a2ecc0c70a62037c2e5c0d701a20f6a2e4ccfd094636522d1c5310b4303446be45979b3627e46cc4583818e152e29884cf81a2355a259ca7b24590fde35588ca87b735ec6bf92b119f50ebe6ac8d5d256233da1bec5311aad0c9e2978b8283f3151c89b953f07da070e2cf91b8825b4f0c951913681f70c8c19f40c7818e152c0968597034e0f3403581f9064e187420e837d03860ebc11380fa875f152c7de85bb245a094c2448fb707e6489a0e1c41d0c3a40bc7df922d044e122488590d3244e470c39484e90d62024c07b81c286fb14ac20e854b1f7e089c1be903d0b6e19d42798253207614b4805437d844e10742ef4327993232c41008cb70b6e094c25b430d8a560c320fcc0c7025a0df4295839104da0c32063c12d0b2e069c1e6806b018e0eb49c2843f0c3a55f4191832703f203ee1d781fd237a1bc492685f307ee1c9c876910b012603ec0e141f98c3a40bc81c922d091207e488543279f823efc7de85bb245a02e424481bd244e2db41f683f30d963eda191c52b11dd06ee0dd9016818f04b421f8597025a031c1be832308ee0ee4aad832686473ef47df83b9050314a47db40c785020f6c063859f099e0c8c400955b096606f42958b7e86470c8c15144cf9f823efc3bb83ed07e60fec7db927717c9031e2be80c7054620049da81b90967290c06c8e20818f068c0638323a99614c419143dba032406c92e8fb8861b14bc81d42818afa0a04183c0d31aed0a0610088ee825b165c0d383cd00d612cc52d8281025a32bc7de80ed883a16a411395090de21cec076412d8a8e04b42db867504a60c34151412d825a150416684b6825b16a420e8583025a1bc439d8307044e03b60f780ed07b50c1e20e8fc51f8612342968fb7098e0f441838b6d043e133a2c1c41d0a8e1964166953f0ada07d41f693e715c10a060d383cd00d6165c259828119561e5c2a042818a8e1724140430d8c7a13ecab14281834e0f3403585970966)))) (q (q (ReplayFast.packedGroup 6 0x10d69158519085250fa1dfc3bf18950a9e1df8de2826f139c09b900d0a623c6a09bc4e709420a9c09b8c72854f139c15384a109a61d6c7908eed0ebe377404a85751cd63c7c21a8efe8ebf08bc06a8e6b09be4fec78f86690bee13ac3aec4890b6a119a3adc4e7026e12823abc549011104de27584770a9204da21ac4350fd1148e06d8e7c854f128426984e7054e3c442948f190a924bdc2da9518854f148c15346d38c3614fa291c575012a12dc3698abd15c214c470c894f0a464042369c0ef0a621b4a273c0d709ce1d6c3ab8c3e8eb7139c06b8531188e1d5e0a783c289cf035c3ad87571e5637a40a784e68eaf1d6c06b84a109a60e442ba809500161d7406d957b1b821d5c73d475d9bde3cc40a794ea8eb712843ad80950a6230723adc0d70942134c2ba80950eb614c44a7875d01b63afa3aec0db1b923a4c291c52322d51d6e29880db1d811d66a8d900685130a246a344a180ce134c2ba875909423d0c78a8de318f23c147a48f470eaf45ac1808523882a3e32250c0670eae1284291475980ce1d5403380d710a91d5e90785b50a79134e14384d28eab035c78a44d38b76289403384d30ea3019c1d1474b9e4a14a47a043a381ae0e8a35ece2d0a523912269ce2d0a62378a24fc5271f1110d620a916a832b34e42938d3480cf019c26981950b72289424f8435188d127eabf8194886b06542dc8a2509a6019c296830318a106560ca92b1032a019c269843513f2313221ac06709a6180421a4195893e16d40ca8a2500ce1af42698c45189e314c62a82ad18863fc42b3d0c32905127e943806709a618d424f44358a52311a0cac60100ce134c0ca84430b6a10d424fd603188d06562698067093e06540a78566893f019c300849e8e8f30dc375c5271865199e37186f7296d134e03380d7019a30a224fc49f1982149c662449f8a523392033c06713f2019c2dd8601093e199c269931a8ccf1bac0688d030a5233ea24fc0ef01ae03346b885290c1d0556a6c8154875336bc2938db681ef149c6c0406780ce0c0c07b80670b7228941d48e250a5a55fc70c43a98e8e03dc03385b9093e1af43a58751045e4fec25f93630dfa1cec33390bf075218223a8c5b9144a55fc719474d81a234123a5c0f700ce16e4512874b0a5a398c709830127f612fc417474b81ee019c2dc8a250e8e197a033c6350e8e03dc35e80670e96389c7148e23083e08bc8e487810f061acc86b90f3012215fc97d80af07da06e43a69413178257840588e190ede2d023a6ce2112e6149c70c8e25002e4a123a5c0f70e961af23a3c57501ee0e443a3874d0b6a09bc0ca814f0dd51d363a380f7086a389429686011c311cdea8987368e8f03dc35e8747029e1d2e068874a8e8f03dc0688747086a4a1c67d474b99ee342c4338d088e9336042938d848e8f034407b843512d11d1629494dc8e6716a487241559c6a149c71840f781ae1ccc35e8155019a4fec25f80f71ae5188e296904082ab1ccc07786bd01ae03346b9822f0c4605548704623883e1b7c3bd85850c4619a43104741833e4b7c0d047338e66035c300860c8e6f403c293900a8e6b1a4c91a473380ce0e4406b80cd0e661d3c2264733819a16d4a8a471f8b6a09ba389c0d71e3d1c460668d2a889f113c3fd470f900634b2386c69321f91c2e0688cfa8e0b035c6f6414b883e08bc0a594f281ef4d8c9ad873b01ee53da377c0cf00d5159637785310ac91bbe6f5852d1bbd13ae1518b6687870f0c275463f8c7e45aa375c9731c3108ce48486eb04663ca2375c52d0a623d5236dc22d26b91b5e75580d51c411b561ae8d128da7386406a8ea28da338940668d748ce319c470346cf8a524042366c301105d1b267b886c381a2350a35ec067022a18d42fd4435886a45aa1edc11501de17ea08ac0990aea0f6c08a463d8a5a3df21edc63d22d50456962801326e2073c0d9836125fa0b1c1c382e505d6066c8ab94250491019e03383db022a15d41dc85291f6e080480843db822a27e49588e21019a35c208ac3b9256211441d680d701a233cc29883da80ef4aec03b40f3872e045203fc0f300fd1aee1ad83108c23100c4e4438987121d3216bc2d70c210c6606783188d73037408946a389be2a1a34ec39513811a5e1ca82f8818f062c063417f82fe1aea347c5b5245518ce77c8eee8bf703e42fd406780ce18ca346caaf1dd91a2e7b886898a523de2319c6010c6519fea758f308cfb14ac839467b8032002a33cc52d1f8519c60668d548c6718cc77f8f010ce216d4a804671944a035c6ed46338ce20efe2508633077d19de7e985271f9d19c62988fb701ae3822337cdf1019a34fa332c5311f11197e2968e5a8cab08b451146539e62193e2948f588c833cac7c68f2e8c7f277431ec50b152d019e0338635894245ac923863389fa1182318d54d2b5d13b606d806a80cf019c27686248c5f107c7c6462581ae034467944ed89da019a2efc61b252e075c0da44ed8c02177a07cc0d701a233d2033c0f9094213b4923806716cd13b607c84a1248e019c15140f98c4a31cc6ee8f210aea3c7c2768f1b083e08b48e487810efa1acc3bf809301ee03e49fb462d8ff24a2493246258c021782311ce27019a35da310ce29019a35e2309c22d0ff24a2440f460f9c3218360668d688c1709bc23b4607a5fa555c95693648c03) (q (ReplayFast.packedGroup 6 0x19ea13cc2790fc24fd43ffc4df02cd1f864ba8627012e1f84327c64f0ff70c040688d3b0fde308a13cc27902cd1fd63fa830109d51fd61e187ef88423e323f0c7e1084b01cc0b3c42502cd01ce1ca84df00e51fae3d08f208fc30064aa547b19e321d5e2da87568f2f04ec94d407380e610c48cc4515a8f202943c840318582506c7a987970a2a00c4ae8816b04911e5e1608f530062041a3c8c04f09c657b20e8d54d03a1171e93587e08b272e9461180b12bb113361e280b1084208b49c84279803202520a6c4bf0fd104ee09d8f1b0f6204ee09d82791dfd04ee3cb85c704f234ac3c882790f2e3c54266814d000631cc42c829d075a4e1421e822d00c6091c5468d2b0382039452b859302761fa62518dfc829b1e5c0a685c7884a01aa2e0d2511e890ed627d8507028905363f484cd04f234ac1da8eed0b2616e40a684bf019a119c2518ddc8b2709e47768229099a34ac0b9829d1e3a106c3cb83ad1e3e164c6ee85c1087a091c54685c701c62a445e98a348b8305cc78e81f70b810ed65ad8d2b076a3c7c3138791819a3772313c5b90582128cb0a43b59a5605cc78e80cd1bba09445e883b50b8231ca1dac41b045a02c404886b10d661ca43c087f9076a48bc79045c188361f1c25f84e107be4354790873b0e7e122433487910f4e1eac31382a10b811fa613c87971e291f8e397874324111a3e379873d0d1d133613c84cd1e2d164e24982b10b251f866f280cd1a651f7e1828104899b09e426647d9a22602423a9c421063708b48e742798f1218943cb84ed0f2e1e743ec875301de0eb40b987df087a091c14e8123083603446118d27045a2a3413c815506351f7e3a981f701a21f1c69384bf09c23b0c26147538ea613b403182510836034458f8c23174a08b405880910d6243b439486f1217a520c244922d1a791d4e3a984ec8fbb2d7c3edc3010cd204123a9c16b03ee106c06887c7097e138486a8d3d09120c04082871d0cd234ea252c753054212923ecc7970fa11f5e7a488671e8d1f460688d308f9f08b405880910f931ac487687290e7648223e3c38f05a11f162d9854710111f0e06f8f068f83100c2a485bb13a51efe26893cc8f7b0c04a4041af858206ba3ddc79d0f33133478b47978f321e5c3c787990efe1e7606880df1a651e5e695879d0efe1e5a3d9cf1b0f63034469b47ad81a2349a3d4cf1d0f47149c78c47a181a234f23ccc7990f1e1e640ca879f809e55d20cac0d103291e6678e8d2b0a4e3c643cc879d819e39aa3ccc4030a9234ac98a879781a63c5a3cac04f03811e3e06880db1a191e3677f878981a234a23bfc4df27e51df611481ac8eef3d5c2938f608eeb149c7864159892605623b9c421045e473a3b7c783063b108418e476d88424f4a3b4c0cf00bd1d9e95f91f68ec736c42d48db68c8b486428686448ec302bc8fb475f912647c23adc0df0c011d460688d488e0f103441a460180ce180493946e19b4e09cc6d54601a50e180235ec0d11b491abe1288bb28c0314c4300468fa6c6107c116956f29c519e603385e28c7b1abc048463583f60fd49f2457fa9e644442bf462189120272300c067254917de02582a88b0315fc86b866680cf18d40334575826e401a215c52d0a623d121dcc42b1d4507b61ea84ec82ab08a42b3409d82d6012c1268a450f56046401582c506c2029a033c57500cd01f604e807c81d325d478840b78a563de2033c06701d21804808868f016d019e07480670c021602033c06702aa03a41dc81ed0c0218f42fb87070c7a07b4158822924aa1b7c370877b0efe2a9407483b90c4117de5179013201a08a492a85f70dbe12243bd92028c7b18040748fb70d1e19e20f6c60101d207b47b8868f0c79197e2988eec87730ee44fc868f0e6d12662948f7081d3019c0748155893247d2074c15501ae1a3c30080e882ab1d4415680d70d7a055434786010eb608a432f8e328eb7159ca6b8e3882ab27e41dc868f02a91d6606d805e8d7b035c34786010d791d460f680d70d1e1804a69474d848a00341c4470b890e4aba306c1f5111d076e0ed888e83db1804033812703da183480687078d1e188a306c1ed01ae1d320f6c60103d9177e330856e83db18340f685819c321a3c2968e2483db1834948868f0bbe1af42b281cf26e249c429f821f0e0e167c0cd81f50e164254a6b86690602160494481ec8d7b5354704460da522035c34785df0cee183435e81cf26e249c429f8707043e167c0cd81f503de02dc37887790b0214b433490468d7b035c34784ea8cef19e47db463f8a9252ea273cae11dfd128629685311e190f6e2b6833d04290efe2788a74860719dc296952a80cf4e640334115819e35ca033c11500ce32b4181811500ce18fc06b8c4a860704540338751077d053e91684e114f50456943875100ce1af408a83db060638740a781368607019c08a86bd0ea20f6c25084e710ce18d472483030eab14b472344e780ce18d472544a19c1a053ca7443db9c5a139cb0e905e826f14b48144115826e04540338f8507b637e40a784a087b70f6c09b46bd80ce4ac44fc87510d79139e803906110ce3f2a21ac7551bc504de3008136854f149c812413780ce04dc2098759026e104c03380d7086a0a9a250c52d1f3910d6033813708260a0c29e85b5088504de09b8001086a1282269c0d51cd5) (ReplayFast.packedGroup 6 0x8fc9b280bf06924f2c23fc4c908fd0d2605f823f089610ec3c640bf817e0d2423fc5e51c3e034468040bf869201f43dd80390896012c0e084a702d602fc5df95570ee612fc464853120d241943209008817f08d405f444b82d6012c3ae8407a3e21d5c0a281530ef90d261a484c9007300e437e435581760034a34434980fa034c06f8d771ae635e40c48d6c856b02ec006803a80fb552c0168349056a01f4388853108fe3ad21a4d54b005a0ad4388807d13ce14ac6c780cf1d8d0ad603e82b52a9600b401b86b90a624b62198c549080e16f215ac07d2a96279c01680370d7214ac485420ba9b638ba018c0310df901f63cb954b041600b403e8f390a56422c02a834880fb552c016820b062a54d43cb82b500fa0cc426492c6856b552c01680370f2e112c1eb402d809a10cc11f802d1071082e3cb820b056a3ce42258354856b0ad42a487dc88974bbc2f787b2856b082c01b8797056a4bbc1eb42b58f2e082c01b844b06621322105c433047e46743c6407d809a0e4c2a492e7080e4fd402a820b0ae6513c15a815300fa050a381c7d31af516f610585730ae21c0c2d696310b790cc6026954b02d60cc43d887b28f2f1e5c3eec431009a55aa3d9c43113c91e5e2a487970db61ecc29589568f671e5c26447b1886247dc01584fb14891e5e026816b09b20cc23c6d2211079179606680d71add0cce14a85e481570ccc43e402d815600b40d9433182920514198877d94de0c423b9c14922be05123b6c04d259d1d9e0268431259d1d7627d89e08eaf05ac02595eb23e11b6e2bb86da8e3b54440d64713a36e4722388c037249e3cd2382c0a52bd91bf60b582c11526582a36dc0370f761b6603386cd9a5e0344789467b8f56128c79e466b8a4e3cda331d2611e6d190618087db11225432312c767238d188623e83390cc6549a2b2c39b0aa913a61e284d387ea4bc2243c52d24b510d626f8ab0884b0f145ae43f18a060d2e28589de83d302c4ae9413b82ba023a03ac31500e904ae0a7870a813b1cbca3740378f6600dc3c6407380e6109201bc1e702761eec01b809d01de04ac0f4848702761eec01b812b013a03bc0f48167045a187420d8451024648b4244887721aa49bc85e805706960fc421a44878a5227e463e41e98c3a106c2288f1118ea08b40f4920d091221dc86a926f217a015c1a582ff09d210d639486d928e907a61ea84bf09c220bc17f806a825700dc04e87bb027610d420d84d3083604ac3f484bf07be1cec3a186930ef243b407785290fd6148c11686fd0db602443b695030cd605943c2917282571594077841b02561fa425f83df0e761c9ca378b0716c21b345ad412b883604ac29187fb045a121a095cc851e423d9477e812b03d110d609d87bb006e106c04e84d3086a15940e8c4a328363d4c38e836703a115961ca852302ce1fac13587fb17a23c7caf091b50ff1134e7888f3118ea0c0432084c3829a20ba21ac41b086a148c313822d0fd61fec243cb5b1e3e474ca3744359e223cc463a83010c4e190204ec09d03cf18943888ddc813b1eec1ca81e704e202742c98166813b1eec01b841b07aa0274035843503da3c8498c8eec886b0f54035841b013e036c79083c71e3d02763dd839503ce09c43cb8037027610d404e8bd107ea13ac93781eb0c4102761ca809d090e16e4251888b28990276138841b0bce027424484c31dfa1f6c25f82d0898708a498344358f760e5412681e7006e106c0188097097e0f7c39d8779086a3c8478f89c5239110d621a848781a234ea04bc395012d10d620d87db0f41079e3cb80370f7604ec0f3843502cd11962dd920d08ca29ec243443589c248b495785050a52121cab190591e31079e20d83d50fd6079c0358379078e273426584c30e761c9ca378b59013e2d7a0f3c41b072a10d40f384bf07be435439d84890e4e42fc3d5946f05421df45ac41e7849a079c00c44358fd6106c31382b3097e0f7c39d872728de1f745ad42b3872a47c4159833106220e0c1c282bb06b6453c0da43c78cd2132c3ef4097a3e20acc19883c7062100de01b8435006e1e5c3dd84d3012d11568ef946e812f059c02784df287619ec04b8ab10a9220ac06b8454812f1594389809701ae31ca2b2cded012e30fa269c0370aca1c142698ddc8e0b035c06d8dc08acb1eec5b787970cf611543dd80370f2e04ec2b287050b7204ec3dd8797006e159426f83950112152451b844e8acb1d5c28c85b50ac91d5e1ca80890a921d5a2b2c771082a47942b2475781ae20aa33dc3950a5a14a47b187571eb117c618087ee806f00dc2f88f148c9f0e5416845f1806e1f422c9c3950be100de3cb80370f76059c26f87e9009e50ec3f58523012e34ec0688f1e812f025c3f7452398e6034461140978602115201bc097006e1eec212816683ff07fc8fc4455872a14a43d89516884b0e5426f82d0812f025c13cc7d11e29079e0b5804523e20acc198806906220d6c05340978f2e1eec09d8279084a115404b852306f2079c5ad8e6b18e63bb41e295e52175079e06d8e6718ae08a421081e729c5025e04b84df27ea1fa4327897488ab11540b345238a463c840d38eec8a47148c0d380db1ccd1156212804f09be50ec3f484551e3e3c846398eed0ee61d743fa445581a234f41808c23163e1084a7184550b2510962128395009a))) (q (ReplayFast.packedGroup 6 0x494425f8171207101a6032822500d20f5401784ed072a09c491684e1009609641e383b506164cfa034c22507aa0194276802f245a096402583b50a0e140c054806913c90196032802f00ce01f47898067012f14bc298901d1432401203ec097047e040403e823f02020194017847714320c3203ec065044a0f5478c8f211dfe14a478892ef00fa2f440358379099646fa04bc127012e0894017803700ca14bc29881ed07aa01ac4e6873f0f4e132c0678d771aaa0c4c8eb4097806e0194112802f012e14bc29881ed0a6214bc30781730da1025e017809709aa00ba0f6d04114324032093c037005e01942978531208e286480940a39432170a032c22507aa13b4032823f020201f413c823280cb0194051802f0a6214bc033812701a235ea093c067143203446c9406583da049c11280a307aa00bc29785310566106c032806b084e28647eb93d91fa9109e80193d920010ace7fe8a191fa1019602580a30a6214bc0818225005e106c21383cd1fae3f548f28e0902d62efc9c6817b071a12fc32e82b307be1cec3bc91c9043e4d94032442794320fa60688d62824f08941ea84ed005e028c298852f044a049c1f48447084e03446db444781a23612213c41b06024bbc0318065043e520c87b86f1097e1de406b809704ba39821f4c0d11b7d049e0518531005e0fa40938a191dc5049e0178225083605cc0688d8701ae1f6c67d84bf024d0fa6051853107d203446dd43e9805e08940b980d11b1107b611283d5005e15441ca80890b6a07b212ec41b239107b605181138a5614bc0688db08147028c1f4825c814708941ea84ed005e019c0f68427047e012c08980a2884f00dc33141ed844a07b413cc22507aa00bc1ca85b50112154411f90df26ca4dd4081804b04b2019408990db0ee616941ac940905660e32112c02f04f227e40178279084e089478a852f0a6240a450c9006844b09e411283e9847e0402112c279084e11cc0178067088e0fa413c842708e600bc03384470a7a09e42138473005e019c223859704f2040c2138bbf271a0e3432e822509da0ace017839504e201142da816b0566054c0a189df065a5482112c279084e11cc0178067088e089425f809709d90896298906120be416c6018301044a0ce2239c02f00ce09e421384470a5e00bc13c84271432429406b8e47214e4bbc0178067088e42846098fe90602473406d86f500be1e9c3e384bf23ad050e0b58142884f00bc4fc84a70a5e129c2a4802f0956109c17cc39505f20a8a213c02f0956129c2a484270a620e5417c9076884f14c401784ab005a109c23980db1d7912ae02687be884f14c42a4804d00ce0e5403984df0ee24f3404484150b6a109c1a38e3523ca41e2253c02d04b911ce017845f8a921a5a225c49d245909e613c844b0a5e4472229c0371e25112e016802f00ce14bc01b866a84f309e42258f450a56427a225c02f005a019c225830d005e14ac06b8e5700e6036c76f444b806e3cea223c0371e6509e6223844b04f2556424b444b84f25564017828308fa4abc276444784f2556401780671e660c8e52d803684f30c8c13c802d0a560a0c03e86ef1b3509e6191802d04f10c8e12e853104ba0c8c01785b5072a15440444323805e0c8c2958477086303446c0432388fa439c031843109a21db4283845e84bb00bc10cc06703af00dc20341118222086451940abaab20d1a017c25d0f760c8c0558457005e1f141a040ab84ba1eec223845301560c8c01781d709d9111e3dd8323088e0cfe2978298864709743dd8323067d0f2e843820121010c8e12e84730f7501f697785ef00f9097605580df06461eec2e783cb04b9111e3e2802e885b14a4802432381be0c8c3dd44078db63ce21e5c02f03af19642d9854702060f2c0da81d724363ec21e5c6590b66566490d8512878f012c0a3864522dd044e11f8406815702ac3dd8113005e5564229411381561eec4f3802f2ab2111a079c469004203ca055c0dd0f76044c055802f07260f1ca4f80f50a5e0f2a055c02f02261eecaa5801908961444026854f09c61e4428a842d02de437c41885b7243602ac324444b872614bc1e380f5079510b63c88515080f05ac91043cb8a623af21e3d5590465044e06e802f0a9e0e4cabc802f022601340e092ef0a2a01921d2ca2f20210d262a48374868b18047de433986024732112d2ff23ad00b6016954a8313404c8088189200d01f611f806580fa05ac0324127809605ac203410589fa279203ec1b7243e0d8c032c04b014e0e940d94039aa6a040c18a8339071900c6321806a805f00e401786011e2e019422b402f8d7200e4093804b044a00bc01884c8805f034c01c802f00fa049c06f8d731aee35b46bc8669098a036467c875f05f6041429884150c8e35a2032c0390796019401c402f805e1ae205fc0dd1a2500be01c802f2a9212ac264409b8a6219f203ec039024e1b6c908402f885a0eec026828d0bee4a54017807d13ca487c034809b09b2051203ec42d2bb900e601c807d1b1a034480b407d8072034c3fb403980fa02fc01c83448267106c1e340bf80fa097401cc04b0f7602fc1a481c11416112c01c80bf00960d240e087bb01b204ca225c0bf06921eec03e948500960704505844b01a635846b381891ac9112e06f8fba869302fc22584c91aba033470740bf817e) (q (ReplayFast.packedGroup 6 0x23c0898169013614ac298828301a230ba141c5b5072a1dfc0448549198109d60688c2a8137023c06880df1861023e0898053011e026c13a88590a5614c406b80d10506360434e89f91b0617c46c442839b0e189c67d427590b2152a04dc113011e16d40b48053067e14c41e6809b05061a744fc905b20c2035c18087ef06e1026e1ca804f2876137c1e5808908ce1524244809b04ea0f5a1e6c52b0efe494423e8489255e03446d18d9b06021a7443b8d9c86e3417c3138e2c867f044c04785b502d214ac298833f1f960e5404485491f9d0cfe3bf815d81a2356a047c11302d2014c194833f01be14c406b80d11afe10741e68dad165a34041288bb303f60ce405886f10dee101439390ed21ae369c904808f07be3ea4000815d06e10f3616683eb026a369a19fc329022605a406880df067e14ac2988d7f01be03442df8d9901be0344091804f030e36b41808da500924f3425f8bb303f60ce405886f70dea1aac3d3805b0f1618aa19fc0df01a2044c0b4852b067e36641e1c4e3155651e219fd559212d0ca606880df1ab9044e089852f01a230da089c169067e014c089852f0a5614c419483c301a2035c6c2841d1b7e36c468383010c4e09446de8bb90c5e204c6db876307da151441a924507b50f0e295852f01a227e46d843298a5e0fa218bcd051a120b8468141138226168a0e3c0150461044e0b48113062e0f0c26f81c727ea08ca0e3c3cd10ba14bc29882331712302c0e3854903f61bdc1fb9314862f044c23641c7a0f20ce4605411382d2013caba8112830f034406f8b2c82d3061c02981c7062e01ac1f287d50d723aa42da816906510f9618b818715bd05a662e840702d10ca61e58eac862f110418b818700a60ca420c83e5019e21646b6441986520c5c0c3841900aa027c29586d68833014c0c383170652071c50c95590a5614c44a7901320221fbc806869d20150ca60c38328880f27a4aba4405884208b43f29264838f061c0e38e9087cb033c2e24317830e033c56541c78846061e0c380db01be319425d8a190969061e276805302c6036c0c381c70b6a0f2c29880d1062e34941808d1f10ee12249288d1487970e4c1e541c781b614bc0e3418781b6058c0c38a1913ed061e06d81868797153404443c78a9a1a5a1dac42128dd058e06d8162838b036c0e2412f81b604ba1aec6971a4108fe06f8da680a7014c366805304f1025e34e80e680a7014c1ae8097047d0e7e296901c86f3137c1a4423f86ba06ec029c35d00a60344616405386ba08fc1cf805301b6034403593211b1635645d7852f1b2617b46bd86350a52364434e8d8e80a70e7c11f835d00a614bc29580d106f2362c6ac8d971b26363c6ca83010d3a18bc6c8439f86ba07b21a4c5b50bd10d1e20284df0d46140c1f2423f86ba0d1c1cf823f073e0d2434b439f81a2036c0f6877f1a2d0d1e1ae834701a2036c0f68d170a56013c26f93cd1b1d0de60f6862700f90dd6033827a86e312fc0bd435d8eb60d74033928708ad0d763ad853106b90dbea238cae86bb4a1c2ab432581a62c92185c0d31af10ace0688c3080f316a49e3405380a601e4789827980ce1eea029c07904f2014c03c82790a5640641c780f5273d09e613c956700f24a1c23b427980f24a1c27540798eb601e415941358a8e107c11681f903ea49949f286f107da1de42e6951e81570764073955680f31d6c05582790b6614ac664813500f109e63ad837101571d6c06f80ab0b6609e44fc8135064909e61b7820194320dd2055c0ab0eb60e844fc8347002a1024096c483075502ae05580df0eb60dd44fc83248157037c3ad80ab181a27e41cf40ab81be02ac3ad812d01b6035c068806b1b1608044fc81ec8403018c594838f061609e49168d8f0402172213cd08104f258f2185ca5b109e0f2a055c75b01561e7406d885d1cdd02ae3ad80ab01be153c1c9875b01b60c2c20187c1292e3b121a2c403292d0c4e1fa83f317ad04b60968fb9025a019c257430b94720e82096c12d1e06019c3e142b3880e037c52d8f34825b0acc277838f0a5e04b47ef42b380ce037c1a24279a106331a11fc53101be41320f6c0d102e3037c6c6412d81ea135a03ec0d701a233f2034c52917e100b67dd877f1d21000e034802d005e019404f80030bc100e6294826f1e3100b60178065013e000c2dc802d030a079c295852f007240ea016c02f00ca000c0168037013e01f4096852f00724102096c173019a2b2a03ece230a5e05cc712402d800601f40168f1510aa000c0168f15005e01942dc8185092d01f603e802f00ca027c1ae407d800600bc032809f083200bc032807d000600dc51b84df02d1000e034802f00ca027c00180d701a20b840964003805e019404f806903da036c06b80d102e201ac001857882e300bc03280d101ae027c0b8806883db01a4032802f01ae03440f686270af2189c06880d71a0a05cc112c52f1a0d07b6017806501a2035c034862719fe05c603e812c807311f401c407d809a15242688ab080d3019401b93cb03cd0196112802f00ce01a403e8fb9203e019410089f9203101f603e806900ca08941ea802f0ce2355422586ee80fb00bc0328a5b044a01a4032807d02e208043674171805e01f40348065064627e4567407d805e01a41128065064614ac03e812793f20c3203ed3f3136e) (ReplayFast.packedGroup 6 0x3d0406b8de30a4e128c2e041958b7200dc0c28859032904f601b811b027a071c0db81af10b21ddc4339120838f04f477a8a19248504f63d6813d0b76130401b413d827a06de3eb8f04827b04f43c4417d803205f407441af9e1221643ba417d82fa3c6450c849a82fb3bb478a8eff027b03b401b40e98db203a4780813d0b6a128209ec3bf006e0e542a9826f1e1103a610c806701d23c8c00c817d2ad103a600c813d072a213c00c817d027a03a411982910e9503a60be813d0b720e5420e8aa1044e03a432982330112520c27986f10b0e54220bec2e1027b296c09e817d01d2113c433865282fb2a8409ec395027a16ec137413d8a8a1a5c27586330cfe219c79f40c39bca019c6f040ab8a92100c4e94093845a476c04880930b0a45cc1ab878502c901e6295852f1b61014e2d381008053011c0b94019803200a403c80ab00a600dca8b869d12e901e600c80290186014c6398f1100c63c545ad841d006e059c77f825117a202c4b1e8f19020201e410f83ed2231046e2dd84c08187006401480ab1e22014c01b83c71e3a1e8c08d80ab80321eea014c0290032148a014c019018605f4055813d00a600dc06d806b0f424a643c4830101a200a499081af05c234c420e8313138a43d20d7c0ab26420c040be813d00a6006401b8529035e4d940ec9557043e025c20e90f514be2f5a014c78901a200dc014841d035f14a4215869d1e8100a618081af0a5a0e6c1d887250e521cac34f86f30f4a1bfc0f981f10c52087c1158223036606dc0dc82a104fa0c8458f802905b61a5438a41af806e06bc34e870e835f14b42158425219d01e62a28079020105f60298019006e1534055817d027a4a6402784df06920344a7e417d80a6006401b813d254e15340558697090d04f6031813c82d30fec994413d82d2005409e838f046213b20b4c13d0186014c00c816901a234c401b8d29083a151469e83010b52040410f837b278d05a609e8053003203443e8841d1a5234d45d2963d163d04f60298019006e153405580fb0156006408d8053006e0f1c06d817c8237014c00c803708060614aba80010756116c54140fb885e1dc2061c0ab00a6006419140ab8f3a006600c811b018612da00cc531027a05a407d8019035e1a7405541af8236006406180fb027a05a40d79007038e404c9908bf1201a3edc30781fb03a218b480841c78a8e0be20d7d3210313013c26f93bc822b045475641738d621a3a09ec11b01861772093c59f27d9046e07d8019027a0e5408d869d024d046e08d8053075a10f406d806b003204f407d80c303b2555c9b289f906c25534124826704c214fc0b993eb0c0e1a1c26a849d02da143a0b9c5df0bfe1464a2640abaaae0764a1282eb248a02ac09385fd00121ba428584fd0ee504f629880c30275046e298811a824f09bc0ec9557015617e4a12411b8032046c07d80c3024e04ee06f92a4824f1a7417080aa823703ec00c854907260764aab936501120d84124838b04ce098429f856f0bf2174430d40fb818603ec23b4113883a44fa07dc0c30a6214ac21840e581b6046a061c0630031023e9258bf680eb132403a402d86321b52012c4dd07c100660168025011e0064061869d0a81030e0478019087d00b6047801906dd00960478019096e00b4012808f003232cc02981730a8100b60478019096e023c00c8caf004a014c1ea83ad270a00b465c824b196e14bc0898cb4805b0e3c00c808f0a5e14ac65a80f5196100960478019195a023c00c84b7011e00640b4852b0f3e32c200cc08f004a00b400c854505f214c4012808f04f500660298019005a00940478169018614c420e900d01ca404c27585b50c1e3edc313822d2022473ca148a2281cb053c15140c380a6023c012802d003214c41ea900d2012036470c84eb0186404c0c484c50b620b0430a945521a5030e09a8fb6803300640168025011e14c4803809b8a920be200cc02d004a023c0b4809b018614c480390090786015406c8e191f5202545df83310031030e04780250545026e0168025011e05a42988053200e403480483930a92108415183c32aee404c808848d239e08b47db402d804a023c23b402580a6023c0b48025005a026c42c838f01f60b342a28273018603946b780cd1c3e3ea41288bf71f7a02c40fd85a9046e2efc1c6865d0ada0fb44e7929300b903961c78273059a039207dc0fb022606bc03a4113835e132207dc38f01ea039481890351f7a40dc31681fb038e2fda072c30710de0c2a071c32516f9026e029802d004a216404d40c396fa2e1c4378b8480eb179470f402d804a014c047816902460eb4061925108fa1dfc24492af205a01d4815852b204a1a749c49027063600b2061c169011e026c3cf84948137023c07d405ba46240c2012c09b011e014c0b4813d02260c9c14e841d024e061413a8fa904a214bc6ba8fc317fa2efc11b80b1071a030c012800113e61f2422c813b13bd009605881fb0506064407280e300b61a84012428393fa2804434832f09fa051a093c1270136023c0b4813d04ea189c128852f208e3f0c82090450c262ff213ac52f0da1049e09e808f024d08de11b8100827b023c1a0808f0b9d044e047830c8137023c0b4852f061a1e7c814408f811e14c413a852b0506023c089805301360cfc34e817302790cfe0688c328507))))) (q (q (q (ReplayFast.packedGroup 6 0x36c5d14265872a09946008bf50a5214b45fc8bfd0b6a09bc5fd8229083651bc04e87290d261cf43bd81f31ca20f7a132c39501a22ef45d88529176a14b45dc85b504de2edc114841b08aa520a0bfc42f027b04f41e28055004e0e54294817f04ca0cfc29680cf00be3abc1fa85b525e2048219fcd791ada344c1fa94b30a5a1d0c349843284cb034429483c5072e036c02f8d1d07ea4bc48678d1f082a16a4374854509fe0d34230417f8a5204f41e28055004e0e540d1834907ca14b4066833f07ea4c3497890cf082a105c22b85b502fe09bc7108cb1049a471c8fb821f047202bc9a192f52a660b2a0bfc395072e388c5768cb302d609348e391f70c9e277c132840d25ea00741228a9915020d0c23a847102fd115e4f28cb4867f0e5481290291c3a16d4137902704520cfc656844f89aa193a1f2cd6d1ae20fd498692f1219e30a46b98415266a1ba428684d505b50d2629483c5072a034406b852d06920fd498692f1219e10541f285b5089e115c1378db488af0e541378d03186605ac8e389df043e128c2b382ad1b65113e6dd8d05186a05ac8e389df043e128c2b382ad1b710f9629689e5186d0d261ca8da31b3e366c67f83010b6a09bc6ce8229067e07cc61786f102d61c9c29089de827b0f1402a8027072a04f47dd89710a5a0fd47e192f10b6a150a09ec3c501a203cc6ad83f5261a433c09e8c26864b2bec0688afe80ab0c9402a802706920f9221fc0cf16a10f9629685291706117c5bf4349838a137c06880d7166e2c6c03987e91606219c59a4055864a009c02a83e5175614b45fe8a9b07aa013c26f8f4f06910f9606880db01ae2e8c2968529035d01561928027072a14a402a83e50a5a10fc0678eab1d5e15242da812104520cfc62e8447809a13441a4443f9aea117c6b84435888231721f2c529009e137c296843f019a0f941a48549086a38841148073067e32c21f2c52d2a2638942a480730ee232d420a83e4887f35d46b88549069110d62a4854d207110ce1ca8d791aea35c468990bb0b6a09bc6b940558a520e5429680d101b6035c0d78d251a42347418080550b6a348c13782ad218a347a0d7c4df035e0ab421986971b7e341c4338073186d10ce28c85490a9a119c6da8daf091208a438e41af89be10cc34b81af1b7910ce28c854908ce36cc2518d02885f2f94215c0d1175110965b6840781a22c8a192c0bf004d048e0678e9081e7034406d8d10817f14a405f95390a5a1a5c7e140bf81a214b46af845f1ac5009e01380bf0bc62df2075c0df0649009e0138123078a03ac07980d1019e2fdc03a84951d520fd498690cf085e32ba079c1bf078a2ecc6b78d991a02036c1fa930d1a36433c2178c3081d7101c06880cf1d5214a407580f3205d101e6b7852901b6369468d80eb08d20084a734123878a009c09184c901be034c24a86b9086a2eaa091c0df01a61ae4075852901e635c2075c3c528f2525c20a83ed28de45d41ce402787ee02fc0758bf716fa0f14212802720460fd498690cf027a32ba013cbf716fa40dc294902f0a5a40cc21281bf00ea015481a8027206208a4334833f195e189420a879328dd009e09183c515d62ba42038415086651bc65780270e5d101e2a4804f2ad503ae05f83f701a2036c68d840701b6346c6d680d71a0214b429482991b4a01546d58867085630c205fc0df07ee034c5d58b25078a036467c80eb017e35b421ac3f5261a433c218cc29085f105431240eb97562c9406c8cf901ba1ae40758c29085705ac3b344278d72106620c84259ade108e0678ea88833034406d8d1a880f2ecc5968d99078a0fd498690cf186204f620a89e481d70f1406c8ab3156a089c013813d0e5e1084075852d1ae635dc1488d7487ef0ca425743eb833a4dcc8d4803a82db0c74808410b893a05b408540fb872a03ea1f2c22702790f8620e841f20a10db6342836c87b7182427d814887af07d42d494d087730ee480643cd84220ee49d343c3860a132c88243b98a8a16a4354439ba00e0d3c7db437b8cce106c9d7437190e2199a1b7c39f20090d5e11391dc869f199c39690d725010d0630d9424867f108409e4339840e0672198c24102ea029a193c20d2c12090a191c41b0cce1cb486b856507610c86825852d20f90c6e05882270cce107cae943198d2643cca5b4313a25209548208527207108ae3f190f30d2608ac376430ba136149c84b430784624062153c2a720510be62938eaa85d71a4c3f142db809605ea152c24d00bd0a8e87987e28507430419c4269a1e61bb2130c36104190956333841b0e5a435c8a8425382ee15142d4834d0876043c99a82c484a306847cf874104d2051a125c54d285d08c6293901c84572b6c91a422383423e7c0fa81b90d21086603385c883ff005c52341d981ca0ee20e8c1a700d5071e1528018805b04bc01641bf81b217920dbc18b0eb506be027843482cb00bc779400380060062032c065003100be017801881d303a429141518b5215140a8408d8c7a0f7a013c0b1044e1a9435a90f30d26009c0469253246a09540df834f03fe05920cac227290503a6074879d01d21e6209ed46f01621f62074c0e90db103ee2dc808881d303a401b813d0a9a03ec3c740e9806e04f42a680e904a6296c2da8f1d0f4605f62d48610827b03a400c817d027a16e401b8185032a) (q (ReplayFast.packedGroup 6 0x7e606d80d101be07e420c805f1a2e349412a8d1f05c2348c17dc2ad0ace087c08041f9871e09320e9c0d101be03946be8bad1af635fc6c48395049a30ac1138195016210743f240f781ae034406f801d004e005c0728d7d1b0a35ec6bf8d8919f6074c07b8d890a8a03ec00281f883a7360c40a948303a61bc2002c005019604e413742dba6624cd4193838b04850b666ba824d0523033c7574287819e3a8a132c16b0f56041c24480cb217a403209cc16b148a041c22e810106c20b6a065d3452a8a4b6ca12401d803a019c01380cb02274a1c13d40cb80ce015606f80d1250e35fa00ec055003a0e3c00b8a1907ee092c06f80d10272044c20c8da5049a080c618876b0d220ab40dc80cb1b55092e00b838f03760814113822b092a023c1c78017040a02c413280d30d7235c40278203240210141f6824b1ae509961c78017040a1064817804f0406480420283ed049640c2089c01714320e3c06f80d103da04e420c8dad1b4a09341018c3110ce08ac0588dab1b3210141488da68197032c991401d80aa009c0d1811303b20994805827b0c1e217400e900684cb04f40ae411380aa009c0d181d90226402c8028fb7202609ec30785b5003a401c26f80730d2e119c3f48ca90a9a12248088753201900761ca8fb717e2099400e824c84cb3edc47495d51951007600085b50c9e05ac25f89df237e007417d8143274a4864199411381be034406b815d1b0236245d68d7b19f635fc3de86f70d56435c0898d7d0433137c03987e903f330ac4338d8682270fec89f81130c7610543b08c2a80ab01540fc8017071e28641fb81bb040a08ac24a879f084d081610280d30d72093461442058832093465741f980aa009c0fc85b30a8e196413d81d909c251ec91641f980aa009c7db9005202609ec30781d9072a16d40fc824d195209bc0f5900d20220c643b741f983b2183c13d901317e22b8c57290050aa616fc0c5800103f240340f59011074a08641029006843315241bc42058452106c02b85330e26122c1f783f90d3507e613d81c5872a1c7a02ac02700aa037c068815d027a0e3c00b89b703da10641a2824d1b3208ac618413d81ae034406f80e51af633ec6bf84e10b26217491687e9185635f4244813d1b0d0156013805502bb0ca40688a191aad05561268d1080ab009c02a83950b6a09bc50b80d701a236246c18cfb03d6361c1568154817f09346184055804e07b406f80d11afe10641c78017049a30c43cf822b1b31009e02a8027017e2de40a8cb2500ce034c5be40bf804e015405f80df0cf102fe0688b2880ab009c02a80bf02a20e44296852902ba034c6b880f51ae905760339033040a40ba0a8cd6b072e14a480c80d3019e405c0958ea4817f015405f80df00ce0e4406885291b4a14b407a8298817f009c05f8055004e05440f680d101b6217468b415183da034406d80d700fa362c68b859307ea48b461682190afe156a02ac02700aa05445d58bf300ce034c5fb4151817e019c09cc0df245102fe0688bae80ab02fc013839700aa05740e28067092a01d41fa81f91ade35e435c84c5138e14a4296873b0e7235c46ba87790d4e04e46bb81511ae608a432a8431239105460a88707087207d49098c2883f3019c24a83f500ea0e441cb80d30a5240dc20c902f0a5a40cc09c903503f240c41148713082a107c1dd82fd195d07e603381510e0e105421c81f527ce32ba0e2d015204235ac1fa852d203a034c06780cd0a52405c7528e1b20320e542da826f203608a40f5901f0e261054312938482bb057403380df01a2035c6cc8dad1a020fd418081c51b4e08a40aa90f5055a52e20e2c0df00ce03446d685291b4a0e442bb852d05321b840a88867087230c20aec1ed01a2036c06b807d1b2e345c2948d8f02ba36440aa82ad02ff14b46ca82191116364a0aec39705c2365415688670ace30b410f804b02d6029c9e7870680ab05740bf806700aa01d20bfcd6b01a6405c29490190a921a5c1cf415d82ba034403381bf01be0154680415d83da03446cb80d719fa036c68b84df00e61fa4616812790ce365205fc02707ee019c16c8fb880ab10a4aee4027817e0c9405f8055004e049c0ae817f16f60fd452d8b8104524b242cd841b16fe07d40fc87ae82ff034406d80d716562c7458d83f5245a164c24492271605057642e815d087e2c920aec85d0389049e21280bf80aa009c05f842f024e05745d585290a5a2fe45fe814f1535057606880d7067e2ec45d0922d09c21fa42c9848917762e4409ec2ad06ad049e42e834310ba0cfa05fc055004e02fc093813d078a14a40ae8a5b022a134c3b48d6c82bb14b41e28397245a4abc244846907661c94390839d07ea2a240a79028827b0e5c26e93672876122400083b30a521cbc52d831908ca40e2093c3c50a520a1c06880db0a5a049c02f83f514b64bc468f4127878a48b495784e1091211a41d987250e420e741fa8d9b0966367a05fc055004e02fc6aa85290a5a3efc7e1814f024502fe1e280bf02ba0fd498680d101ae03cc613859319ed01560138055027a0c941ca842502fe2e1c5bd83f50a5214b45c185b5079e08a420d92f10e2646e41e08127170905fe0688395166e2cac18083f50a5a14a45998b2f0b6a09bc5988229083643d209ec055004e04f4132817e86872a6c5d5433f81a2) (ReplayFast.packedGroup 6 0x5282046c025000a037c06885ef011a028600783d50f3e03ac2f68218811b03440128005001e02340508113018a02f2089c0d701a2003c1158da319fe367418084a4818b035c0688cfd1b2e36446c581ed0602130a050cc2d068630ba046c08d01a20094002800f014202f411583291b4502f60938d968143034406f8025071e001400780550bda02fa046c027000900960028099004a0284002800f004a031406d80d101be21940fa80bd02260454068808d067d0456007811502460a349b3885d184212241ff8d1e8247017c294812b1b3504561ca83f5069e347c916824d0912489c61a411381a2037c0898da6817b554c0f1800f14b602fc0138dab01d60f6405e40c581b603440f6807d175e345c1ca85bb0b2621746168d8b07ea14a42c08d8f04de3642046cbb710ba0c8c5d8405d87b202fa012c02500ba03445d6405d804a03141ca8005001e034419f8baf177a09345c8809510ce2ec41918bbb004e2eda012c0c5072a0014007802501a2035c0ec808d1af6362467d824d1afa0c04615822710ce001c0a68d86804b0e54002800f01ae034406d811500ba009469280951b460c8c2948dbb01da36d202ec3010a52036c068800501ae2194aa981f504fe07c437a852d0dfe09f4156805d024606bc0978d2103d6348a091cda11b3e07ac67f405d90ca07d40f886f721ae1aac0f18395001e0fd419195a7139e446c02e8317097e105405787e9007e348c17e8c38822b036c0688d971a2e0964616886702fd0316062813a804f009c05f40c5800a0314089c00f01a207b419180df01d7106404a8d98818b001400780d70346037c068841903da34046d38529012a36946cc81e3017e009c07691f304a630c205fc00f03c62194aa9937314960a6c1789424804f003c0f188650c2a4dcc96587cc800b001405f8151000a02fc5bc802716ee005c1c78b2516da03ac5be80cf14322d441268b0d04562dec0ff8218817f02fc002811301a2036c06b8b1d08962c6a05fc005080e009c00280bf002e0e3c089806701a2036c50c8b29163a03141268b2b04562c0a089c005030d02fe0688b2680ab02fc20c402581b60344692824d1875007650c8024800b009c002806702260014033802700a9001600e8005024604c400b8115004a04b412583f6822b048c002811507ee355433880cf08963a4208ac1310246001409e8189022a05541d189ad1c39055652d8154822b296c08a4189827a26b40b64155802e08ac12a8cb2822b005c1c781f904aa04546b9844b0be904f600b838f092a06ec11582048263048c002802703b209ec225860e8247001400e80270142005c0918025025a037c0688131053100962dd87c1004904b6201812c8247009c00280a10246037c06880d7027a0fdc0798c271ab233dc270922d0fd212246b282ad283e157a09ec017027a362c6cc8a5b03d104f600b813d045607a452d8c30827b36346168baf0636156a091c027000a028400b838f01be034406d8155049a106402f8d17069e296c68f40a181a204f46ab4005803a009c00280c5031207fc05083f71aaa086409140a18142005c1258219086a088c525932303721a448808aad040629fa10cc017009e08620ffc0170a92100c3cf83ab0d72106401680ab09a211641a583e2831309ec0c481d8818b009c0468017018a0fdc07984df009e1e7c0ff40c5804e023406d80d101420314a508027011a005c04a421989be07fe1288a4b2b7a07fc0a341318a4e369207bc2fb1b25031600b8403101a05f43cf82d30782347c6108d1703ea579a050c0170519023606b80d101be03946ab8d7f1b12086467d4005803a009c00283f7072a02347db8d5517ca3ee43388fbb002e033c748824d193202c420e87c922520be4abe8090811b0e5406880d701e6355c5d48d591ac633dc6ad8017049a309c058841d0f92149c0488d5f045e0be46b04005803a009c07b8005011a028415280c5054e04c411584f8818b007407b80a103460c9c24a83a31ada2fd46568e1d019e089c058805f018a0be4123843d270a27fa193c01d01ee02840138005011a0d2406783271d4a08ac62e43499ad608ac6144327803a03dc0508027000a023406980cd064e3114115816c864f007407b8005004e0234050838f064e09541158cb305f20812193c01d01ee0284002901719562fcc18d901b05f30b84065805302150a96814901d045632d2050c027000a02341c782d903f2028412682f9019e149c6b841f99ada033c15240a1871e020c10281f9005a002c1328255022a032c08080a1093a0422132c51d1d4907e61c7808304b208120b6c5eb1ad50236802827b17e207648079007072a09342938ca920160c6c076900c800b009c0d18017200a09ec8098bf10c1e076480790070a4e402c00288e9195202c420e8091011a03b435984bf201a1e043f4816c800b05ac0e9901120264014002900d045209740a0878105421cb413241d38946277a07bc01d004e034406d80f703a60e3c0fc94a1049a0c9417d83270a4e366a193c22b0dd50bee2938d8e83f3034406f81f9064e07a417d8c3b0456368a0f4c3431b3a2ec461782290cce10840f4434384aa08ac61a42fb85f6366461782e10653219c6d042fb845630c417082fb18710c9e6c68c2d1b16365c5d78867063636541708d90864b367c61b822b1b25))) (q (ReplayFast.packedGroup 6 0x4c12d81d8827b095409e41c5883a1cbc3a185832215069620e81fe827b04f41fb417f808e02ec21d82a880d301a42ec80d102fe01a40128fb882ff03440bf8069035e069409580cf1d49069603481af0a2d05fe034817f01a206ea0bfc0d1035e01a40bf81a500ba16d41ca826f17e6408480d83f51f72001400788650b0207d465583c303c10696068900482ff06bc03480d10a2d01a6068806881430a4c0bf406980d2028481380051f76003c06783190cce08a402f84950e5e1acc12c8cad270a0ec404881e328ed02860348fbb035e401c02e8025072a16d4294852480d303441178005034a003c0e281f907ea06bc034855300ba0e542da80a10256033c09083711d21028600281a5001e07140fc83f510ca07d4034855300ba0e542da80a104fa15541b880cf0e763f1c7488fc50ef2093418e8c9884fb0e547e080cf024209649c28cb32afa2f3a0fcc005001e07e45f241a581a601a40d2827c8447107411381ff861e2b6c5e741c5835e09ec0d78069038a40345f880051f6e003c0ff8222838b01a40d2c1c500b901a606880d3035e00140078069019e06948178fbf15123aac12c8cb1083a0c3c11381b90c1a2f3a0d2c1af00d200140d2822f804a0fda0d2c00f045e0694140422f872a14a4117406980d22fe213fd02f10b232c213ec0251f7909760ef91f284ab286402e421d89be1c143b842038a5a2ff202ec05d0ca20014007828d2aa6078c4329373282e08720b1c09503b103de1ca918880bb017407b816301a2017407b867680bb03dc02e840f223e034402e840f01ee44a2091d181084d03de02e801301ee080c09193a72826084452782ed05360cdc12a825d03c6516406d804700bd09760098d6d092a033c1ca805f008e09aca2c4255a74e504c176829b065a0cdc022857501ae095406d805f02861d5212ace2d02861d62129c0d101be3662101c05d081e048e07b81230406037c1854203824603dc02e801301b6096c02f4123854e03de07b805d0246080c207825181a20a6406f852d1afd080e091825300ba03dc09180130406094412a928705f60c9212ac0d1024509461c7822b0229080e02e801301ee048c1c78083022b037c08a412381ee0174091941303c6080a125c04528e1080e9d3941305da0a6c009820328b6011c2134203a74e504c176829b065a0cdc02280750286109a091c0f704960b3c29380d3205d03de07b805d2a46080a07bc123017e094407b825381a204c207bc12300ce017412980f70026095452d83a884a70344128c7370246019c02e801314b60c4c183412380ce017410193a72826084420782ed03720a6c1e6833704a203440918229242a1b7c37994831b2e094c59b425180ce103c9d3941305da0a6c19b83cd037208443db825106de094e00984f506e207641f693c084a3188c1dc420380ba080c068813101a2019c00981f701ee08ac3a3424b9ae2149c6ba420384061cda117cca9049a0762101c067060e019c02e80130456080c29381f70549080e0fb8cb080bb017400e8fc3000a03ac2968fb680bb017400e8005205203ac296900680bb01740edd55b000902fe2a3923280bb080c0ed8005003a003c02e80bf03fe4074075822e83ff09541b883f5073609ea02ec005001e00745f980eb00ba07fa101c1db000a0074101802501d602fc111836e845f14b4802422384521144007855308360dc4191866706320fe41f790131ad22b9457182230e5a1acc0668783019e097404984b1076102fe00e800501d608bc05f900c845f14b405f904084470a1c12c8ca884070014007801d17e603ac05f81ff97e207e61918bfa83d3034424a41e184b23a920edc1af003a1cda0d7c0eb0009069620e87fc818b099406880c48313004c19c409983c60d5404c417f83c2066a0b1cd6302ab14b46ab415187261524905414d825a35ea098c7450e9104be2d581dd0ba504b62968d9281fb07d42a285a901f9049e1378d8082270d6c08941239b0614b46db4113871a081c0ed4025800a003c0128027812a109a012c01d011e0014075801d03760014013827b00ea12541fa811301a61ae46bb852913c635c40128c28822709ec00784950646016c03a84190a5240bc0768025195d009e00e8005001e09ec24a8323004e016a050c86503c60284089411581a20152079c00f03c6584c4324099801e078caa992c107d5007600e809901e5044e0f18865004e0f2202ec1e300ba554a012c8650412003c0f193732aa605ac9d280250cae0a6c17781068133044c04c8397003a03440ae911e822700144f580998132001405ec00f0129026600e8099060602f4294815c817b03446af4099803a0014007809904b2133c00e842b0a5a00741f483950b6a034406b8d5b19ee309c13783f503d635842bf8d64814303ec2b193ea813300741fb408d914624940d288de804b012c007800b03c62194aa9925f26e608340b7930914f213f4ade8144803b001404c808d004a02f4050801d02c503ae4f5800f03c621941e89373235200fa050c0bd004a001406f80d1014102f604680d7017a03440b180db135a33c2062c0db1a2d02f6002800f004a035c04680d1017a037c2f780c501d608ac1d740eb935a307a062c38f001e015411580ea817b035c67e89ad03d902360128005011a037c06880db083217b4012800513d6) (q (ReplayFast.packedGroup 6 0x3c4c00a853100520054002803700560e542da8038805700143dd4029800a545c00a401d8f5600ac244865b23ed0056002801d01d20054014827b0a56026c8054029803a0054654800501d2031c8099005200e14ac80580ed005240340248161201101262da80b9038a063c39a4015802a06ec50c8015000a00749cf80e8802b0264002801d01d214ac00a805b0a9201240578697084e023c3ca840101c502be00a8005003a03a4295805b0f3e001414e8015003a03a404c852b00b6043411380c703460a7c0be82470a5e2a2c82383051d5d016e6b880d3019e40bc755877f06190056002801d01d202640868227034602bc0828a19092a10740768247087a016c546811b03f6063c04786ed002a0a8a08dc0052bce0f9c1e093c9066a49d41c58214820b007404c80af000a03a4086822703460a740828247087a4e14546410d8322064c34841058a5e03b481440af800a03a429590251ae2034c13f830c813300746148099000a03a450c85408133034c65740258a5603a200ec01d04f60e3c03a8083004a0044102402583ee0e3c0128426812b16a42a2834c80af05fc2724025820a0b4200ec01d072a001401285b5143240448028f11018e404c02b83c7201a056470c807303b1015e0028f11018e404c8089007012a40341d2822902b2050409980571c320a84444806a812b00143058f1080bb0e54138802782d612744ef4025800a13ac00e8025009a009c00281a7061a14bc2a48403279a411c822817d262a12fc02e81d51d5d009e00284530ffe27b2012c395000a00940638027012a17bc138806b0be607ec36583ed0a5e411c1e19028812b00940fb80c7000a0c342978bfd1aea2e0c06681bd1c4a033c363806b2082032c09c4027803a00940638395000a009c2f7806b012a01742979047205240740999044804f07dc01280270a5e41045fe87011705009e1ca8026812b09bc186402784de009a012c00503ae046c00281d71a56026406680951bba009406581390ddd02660028d2b0bde1bba04ac00503ae0e541378024803b00740638395000a213c0eb401d803a02540f5860e812b0074014c00509d5007650c8005003a075c014801114ce09d2014c01d0051017600285d703ad00a600281d7072a14bc16c401d872a00a400e827308de0014788401d8b720e54137801d005316e40c28621004f0c34012c0050f5100761198005804a19440128005001e009c02e801d08be009200ec01d005211340028029003a03ac6b4402981a20094002800f035e00a404a80cf021900a6002800f02c6009601480251ada04f401480251ada094c01480251b16048c6b6801d081e35f4a0981e316560f140dc82110026356c02e83950b6a09bc6ce8229242a036c16586e300be02bc396872322ca0ecc1f6848925160e72034c4430a8a175409f4025813201a40124099829602640148123004a103c009815d03c208fc0f6832307ed0576091821110ca01749d3840f07a64cda0a5c123017e00a41ca812300ba16d41378099004a084443294130372103c0b880d702ba052c6ac8d9106021b720a5c01300ba060407b81eb032a35946b0814b184d06561918301220230d20c0ccf7064634120aec15d1af505c66cb8d891ace36ec27a8b36813300a409180250422219402e8099282606e42078d6b1aaa35a459284f5078a35cc41a8181266905761038d56804b076c00e80291ad62eac091805d1aaa001407588651ad207d41fa859b1ae6151434b8024827b019c12941238052048c09e8d7d0052048ca78413d8052048c6b6805d1432094a091c029024604f40ae81dd02e236046c78d5f00260c8c6d781a100ba16d452d80f71b6a30cc0d2819483bb0574091802903fe057401481dd02ba048c01481e902ba04f40918029044614a46ab4223a59214a41ca805d1b0609b4103c05d0b6a0e546c48301231230ac38681c482e3019c0d0415da50e04f4091802904aa05c40098397071e017408a822b02b907fe03381e98a52078606f8d7e83bb14a46bd41a181be369209ec01d024700a46b88af1250e00a412a8d6f1aaa005c1c7834901ba0934689409d8ba6066a014c09d03b600a204ec02900d3019c0914029805217640688069013a00a40f4840f200e3eeca0981b900ba0e542da81e304de2dec81392150dc603dc396938528dd0276068802903d200a4812825508f10266009925f040e06240d081dd05c500a6068809900d206ec7dc805d072a16d407b8cab013a4064a09826f0372406c06792151d4a00a436f409d80ba2864216409980d204f404e8865042207844b888650422004c04c80d3205e32bc1f982228133078c009805d24be0264ab983c106f6016a0f0c865042225c402e80f70b6a0e5443281f503c248d40d2c6930389027609e8069013a0fdc00980d316fa0f141bd805b034a32bcae480ed205d0696009805d01060814294902f274e08448919336813b04f4034805d072a16d404e8b6d078a03dc64c95c91f7e504c13781b901723f0204ec05d0b6a0e5409e8069019e03dc0d28553282609bc0dc938503fe13d404e8269196507fe1ca8b0d01720f3a0d2c05d0b6a0e5400981a5078a0dec2c595c904b604820d2c1a3161a2dfc46383f3034907e61378cb083c309ac21a413d80d204f40f0409990ca081c1088045013202ec19841e184f6) (ReplayFast.packedGroup 6 0x147c1c880090ee6043c304963f023a088407840578042003404680570012146c04c815301aa01ec3f9800928ba14249fe821681ab0e4c1c7810108150266004828480af146c9ac40218a160e540868023011a00241c98021018202ec121835b09fa02640a4806a804302340118395021a0e3c0048393001a035421d84fd090203a4af8814906b60c4412194190716098c03d82970816008402b40d5811a00341c98009004601ac1c480998b1e0e54086851b08760d34a4680d5013105de0bb8f8f083e3e520bbc421083a3e6a0b7c24707220e4c21e8181071e3e1412783e111b504ee5ed81338ea23dda094c2891ee9029e1ca838f072204ca04cc10f2c7d02360118395021a0e3c21b813880af23fc451818d118101160118395021a06fcb1f4041806e3bc2011c02300520e3c2734023808202ec011800900ae029c022808d01320e540868009001a04ec15f8128827704ec0ba84a9021d04ee1ca810d00121d32094c3890489023605d8395021a002491191f709fa07148f8404580460104022808c814f0234063804100460e4402281d6811b0e4c2764057808202ec0118395021a015c08c808d011e0e540b58426811f00247d680a880af02ec02b408d835e0b1202bc00902ee4bcc0544041872a03a41c78436806304ec13d40238a3e008c1c18387006201bc30b808f0082180c27f817f01d200241c9817b0622015c035404180460034018806f014e0ba417380410782185c17282a102fe03a41c38395021a0e3c28d8489011a1b9410f80610779029e30b851f2c35023e28f82d4811b141427d8395071e0e4424094bd0cc21d944888907122a243430f909280df147c03781b52c3501be17a82f7056900c61ca810d072212b4164803100de00c41ca810d05920e3c5148395072212b41c7808e80630e3ca1b8395021a0b241c884ad011a04a480f8f3d055600c4494408d872a0e3c1844023872a0e3c011808d014e03641844129871e123c49482ab0e61029e1c79436811b0e54011810d05920e44256838f00de0234047c08f14623782047c38f091a24a4156825e811b0e541c78a2880df0e541c78391056224a42498491065500c61ca838f006206641c78391091e0d4a018c38f23c5008e1ca810d0a3e0024018808f004601bc0744023811e00c41ca810d0a3e0024011806f81764374053816f0586142412b4023811e0e54086838f0a3e002428d800d011a0b0cb06836506b20d8c0a484fb023a180c011806f237606a429b8615025106a61c7851b0082185429a81298ae208ca046c0c7011e147c0048993011a05ec28f81a8811b0e5428f8993011e00c41c780090a3600341c0836d06be181430484fb028a50ac240802300de46ec0948041011a185429a846b15aa15c401487b5055607f445b4129852e031c1ca838f0a3614dc30a85710cc204a43da846b15aa07f401482ab116d04a647f896b133a26542ac8ac48047008c29d9468811f00c4adb80e902fe0e4c1ca84e500d60a7c02bc05703aa251202bc38f025100c61ca83930b8e031c0188395021a002404780bb00ad023e1ca810d011e57c435d41d5872a0e3c1c98a68811f0e540868247001a023c12180c104c651a2047c51f00120d84341836707b5015e02b81c5011e05bc05484fd22dd023e0478244838b0d6c38c831080af0e540048393001a08e41208057071a054c55b824a836b0ba417382b4835f00241b08363014d068e1ca8391072610f443f88da822f0b7c360811706ee1b120cac1af003206540d141b1841e08340ad960d03620d9c34c9308835f51141598cae816b073c05a82bd036906560ea85bf035e06540c8c019039e06440e241d582c214b465f85bf035e00640e780d9188e3d4c0e2c1b3177e4dc4aa695af0da506e60da801903660d84124820915ad06be00c81cf035d045608a8204835f06bc7a98194835f06bc00c8237284a4e0c30d820d28460e320d7c23d0201069e0e593a9033506962d98bc6834706140c940258a4e064c0128185830a068621a844107f9061650c8005030216d403383950316061489681a101a230ac6168b9107ea14a461992c50e9e558404d8c34834300140c08395225a06141ea8a190b6a019c6548cab17320fd429481f925764e1495c90ce832b084c61480cd1889061650c819508be06120cacc2f01a232b20c9cc3701a232d20c8d2bb0c4d063e26f804f14324f341a382188307060c00c818f002e4b1400c418f93f206160c2852918660344658418598560344654418382fe060661280d1190d05fe00280c701d105f617f8f6e82e3019c7bb402188d2008456c416387c6116c2414161ac2e00620aed2171f520e3415b815c82370adc08d415d9f5222f40da4159805e189c032414b80324f2c032414185de0bcc0cf413f802648744568188827b454c37d41398db63bda099c485026503c6494882701e2220a099c4ad15b208844c6412389a227b2082cbc70b6e041208dc2bb0419043695d802e820b2f1c0e785b3284a4e0c1a04045817601140b5866c81db0f440c140dd800a1e2205cc867005102be05780db063d02be73f80dd1eed026e20d86e6813305dc053408f8716098c1aa405b8a561992024c5311f0500ae00283be805300a4298802a80731b846d2402b80560dd400a402ba50e0052014c00504f2005600a8531000a)))) (q (q (ReplayFast.packedGroup 6 0x35695d843d26e2140c9f7929726a902aeaae80aa80af030402b40bf8182022c02b808b017e03040208aae81970304024808d02e1030600280c7017f02443dd4015800a005477f40bb81be00a2059c15b2b110266104809583922b5a02bc09501be00ec02b8750812b0104361408f9bb2112c0b2408d811a019c0208031011a023c1c880f50075023e033956700820942046c0410092023c04a8099011a15a404592bb0082024a057d2bb01270f4c9d9408d81260234055c04f28f2138c053c50b2bd902360468093811602440478651012641ea04cd4970641023e2a3808b034a023c045804126e2046c381852d25790246020812a811f0104047809501221c2c01740958a8e053c2d98bc7005d024e228802f0123004ca77408f87aa0236020854713f200bc04094ef178e000431c863710f9022e4fc802e8093023402480bf1de1015e2a3869680930124020c093071e022c0478091012a06dc020805701be3e4204ac093071e022c04780910082151c7b980ad0079024e0488041051e0e3c045808f1de204e4166873280830104048c08b018e015c3dd4041871e022c0478bdb071e022c04780410046015c1668345001a3ddc7d18f6d026a035c0c08dfb09b6172a020c52f01160e3c0478057051e0eb4074816500820b3404a80ed019603645228dd880af0e3c0458057011f275c0324057811628640338a5b00ae075a045c9f9011502368e08f908117585c002813a810f001404380051a81021e2948d43010e037c6a44087800a021650c804280f726b42fd4071a70614fa037c41b0f9d01b62fd806d00de0602036c0671ee601b47bd841b1ece005c11687c924ba02447bc840f17ba03ac0588b6280df0e3c8c480eb14cd01b650c8023224a3d9c036806f07da28647c08017071e1514038824d1cfe0f5c1e140718bf601b4037840905c228646a080cf01d6032c029810b1cfd01be50c8023002e0f541d583a70a4e3de4207813c80db01b452d8f7a80db01b486b872d00ce3dcc00b841b24f21552036cd410bf603bc7b380671ee6005c1c786f70f02296c7bd841b019e39fc916824d0912060493791db24ca1f242ae809280c300a47b94057818e00f2022c52d093d010e2938022807b14bc011403b8a5a008a01ac9cd21b2461a019c24d0301008e6a780d11ef9007e2a4840306fe286497180ab00020eac0b183f10bf50026004826a801b3dd40688d4680130034028801b071e0e54086801f0316001400481df02824de412e9377007601b4038848515b20bc4428882312d6228c4cc84f7097a038408b4009871e0e54086801f000a00240218865042203644a98f86804314a47c94009803e00f40bc80570066018400f8005072a043402281810a360e3c1c8800907260034010810f107e041c0ce803500e201b427d8145090201bc011859d02de05dc4aa8967073225e2037c395071e147c004851b0726192c0438945132225bc4ae8399129d00861c9818107020e4428d87090b3a0082019c061070a146c00f8005072a04341c7851f00120e4c281810f021213f42848359006600d4240807b0c96021ca09895d128a2644205894f073225ba030c01f000a0e5408680450302147c004851b07260184087836106ca0d6403784fd010e239c44380850fe101be1c8851b0726167404540618a06007c0028395021a060428f83910012146c1c9850509f601bc043802300c2022e0bb88db0fce021443d40878c960524741406f9302221c04387f0808b02ec0ba81af011d00f60f181888047007c1ca810d2be2044a010c02102ee037c0d1402187220e4c7b38f751ee610747bd822d11b5007e1ca810d0a3e146c0468021003e008c041803d0b3a1654133948d0c1212a4022403d803e1a040464023803e00840468023072a04340048181017602a403791f7011601bc0468021001202ec054851b001a165404c80ff0079026628d808d0042165405d801f0a3e00348cf860481170e4c0358395071e19d414f8501013101be046802121ba090400480bb0152007c1ca810d0a3e01bc1618992803f0084046857700460e54086838f0722014400d801f010602ec86e808b2c7e12b4164822112fa24a43f6844501661adc89d80a71362163452889a4814f0d4433982af0d19022e010801f001202eca94405786ca1414087401f8116015c010808d072a0434004851b001a029c1c2838b0b560b142cc83890a0a007a053c057004202341ca810d0a36029c2cc83690485029e0458057011a163405381190a0a02bc1b58365021d02be1ca8505021a146c1629359021d029e04680570b1a146c9ac80570f96022a01ec03d0a7200ea045c05700460e54086818100420e4425682210a1a25f4441808b010e238c3f683690182090a02bc023072a0434010808d0a3616742ca95f104ce5234121835b07060e54086818101d20e441c9829700ae12b4110897d125225044818277025210747b9405786ce0d6c1ca810d0a3e002428d8393021e13ec0a4864b00d6055c74180568043008c1ca810d004202ba04cce83128a253c0be865e80af2514443812510ad0086010808d00460e541c780090a36015c060850b00c213f4284848100f60e0c0bd80a70132046497940a78a3e185c30140998c3a0e540868391014e0b241108619125226c44c689a909720b5a03dc395021a) (q (ReplayFast.packedGroup 6 0x14e2a2874f041e0204a0a92190182014a024c00501a202ac04c80231a860c0400b824d030210741ef873f0e861e9c349864d03e203f4516400980be017400d800501a2019c1ca87e900d602ac6a88d3f010e28b401d8099060200245d380791a86005c50c81c1049a2c840c0806f13e601246a64009800a00ec04c8d3f002603dc0049413274e0604176945b0fde0a6c0038d4c80f30014296801d004501ae068801b00be01741ca912d001603bc007806b0b6a001c233864f0912061403c910b244e1ca404581731b060fd45db408b9aae0fd45d440799ab635f45d88d9d099a2caa035c01b072a0174896806b05a20642039cd8107ea2ed2035c01b01de017406887e914b63ea40bd816b00a5017e068805d0036063c033805f1af614a46c7845f0259017e02e84df00be1fa4039885d0036063c00280d100d6355c6a18d891856361c18087ef1b060f2c2da80538262014c9b8406b80ba137c02f87e900e6217400d818f01a214b4294806b1abe36d40988c331b660c042da83cb0fde36ba035c073017a0014033845f0046024c2d4819080bf017400d818f01ae034467d852d0a52341c22f8d0280bb017400d800501a2036c687961701ca14a468e852d0a920d7202ec05d01b6017c06880d719e2006c0028d0f013e4b140e792bb26e2585c0098b1d01ca2e8c29483c509a6347404b8d1e80bb034406d80671a2d006e06d801b00d6034403380c502ce34440018d0f017e3494180852b1a3a152407d8d23055a02e486281a10246347a00dc0d100ce006c07a8d2e80370344001801b011614c4048401b8006035c06880670036349c297853100462864084801d8b6a03fa00dc01b0452006c00e805d03cd007610f80d1072a14c4295801d143216d40938814803b14ac2978db1020236da00dc0d10036007458f852f0a622ccc50c8b26803b01e4068801d1432023c004805d06fa031c50c80d10a6236245d681fb01ba02c202ec05d01d102c650c853103d6361a047c0d701a215e4679401d81ae034400e822519e50076068801d0ad634a200ec00900f2034404782590b2602c418081f30de21c9c85f81ad0542007435f408f81a203a40bf85310a5e02c46c2819306021e5400890fd05d6367a03cc00301a20364693401b8006035c228801b020e01e404780c31dd501e6083800300f214c40208f6880f3041c00d800301a2030c01d807900b5041e00d80d1020e201406386df0de614c40488105820a07ca048c52f0122355a083c003011603a400d80d103ce05ac22581d3020a34ec15690ca8187030c00180d11a4e030c00180d981a2010455140c380ce030c0ac80d8818704140f986f1217e03440338b2901ae03440338d4500ce11440d6880505420ab4074867b0185041608380d70602041404c810b01a2537c962810d802e3622083c0d70602041404c810b01a2036c03383950b6a041c59b8d971a4a0f148968bbd0a5236d40a8826f1b46134c6dd410b80ce000c0ac8e40820f28646c441058602034400280b10b6a28640338d971b120e542988529006e09bc7ac40b1800a36fc2978d3c800f00b42da8a1900ce0e541378697021602b408381cf257649c420891ff2846087c2c88589038e07d419e93b306660f042348007020a03442948d9b165e2ed46c78c3301620fd420e8a02820b25c40f786f70e460e742948448800f286400385a1200d001e1ca826d143200b408580ad039e508c19d810723fe2efc9388699043e4b1400092bb0b6a09bc0338105028e12fc0868d571ad235ec6c48c2b0602001a086ca19021a0344805410d943203445bb8ca91f6e57545f8410b800a286436483950b6a09bc29480051459041e7d4813e820b28640ec40ff893a276a02ec05d089d00b60168105020e079c00280ff0bf5041e0c58a1900ce041c06b80290a623dc40019004821338ac0018df4820f15dc2da8a19072a14c42b041058b6a0e54137810514320efa082c005005a19bc07fc07f01fe13549f840ffa4da073c95d869d1432019c38b93830bb64dc40cf819b058e004c1c0821a80c3019c0308fb88117022c77540f58a5e14c46bd80671432364a079c06704020e82078c2b705760e32077c38f01dd03ae07581a681df005c00540ed81d6073c84286d281d74214038402180423e0a070c0d11eed01c60e5807080f3286403c40dda36600a206cc07d02d9032e0f681ba8183012c0a140bf800a0742056c15d029502ae002800c81132194aa981e301120cd42e9812f0b5203ca04ccd5301a23e02048ca191ac5022e00280dd1dfd015e70f80671c35012637d9155098d010650c803c8077015c06f803b00ae01042a380490116557405592bb2a9e04148a1808d0a5a155a046d04117fa40a45c184e9201d012602b80c117b500ee06080410a8e02340488f71009202b401d409181820234020854701165574aa781050516450c05592bb039e0244802937103724a5c4f293551ad20edc06689e11c310246101813707ea073c95d852d20824dc40d981b9252e087c4f2853f082a070a02bc0c10082151c05f8057011a032c5e389f90b6611ec80440578122015c05f80c10082151c7bb900925760414aae80ab16fa40c45fb84e92045015e05f80410a8e015caa78bc713f20414abc955d0b6602ac04c83ad24e2035495d937106c2092431280d70415) (ReplayFast.packedGroup 6 0x1a2a00ec01b001a019c001801d004e585c03b85b90bfe513200ec01b000601fc00d8a190006073c033801d004200d4a7780a10336508c0cb95af015d00d600d8003001a2f3493840219432006c001800d00ce04fc1c285af015d007600d8003039e003407592712566002ca11832f0676030450c8009001a0764294801d1d55006e01a801b00424dc4032401b80420024033803d062a006c80240358042019c01a82b90012006c802803d80ce0034a92401b813e00242288057001a019c50c80632c2e006c08f8b79053a1d946b58b39022100d6010800d004e2864010800d004e1a5c0328067015e421496e9341032e53ba013c065039e03b404a819b05ca16bc369402180ce00340138021000a00d2010ca19001a019c0104027804e00140068067006b03cc0eb4027801a019c0218f92804b003474d80291d0d007e00680091ef1007600680cf1ae1006e9778018801b0034023800d003e019c00d800900b1006e033800d003600247dc401b801a27e403383950012408400d801d203e009434e845f2036405401a8013004d00d6033801f001a002480289f9004a006c22f9015003a1a7480d901f20420e545f983f5039e1a5c013800124e2087c3899385006a069ca11800a806b073c0d8856306e5009e126803f29dd0096004800d00ce007c1b7401d80ce0034004801f200a0e7c41b80b48037019c0048265001b002401e801f001a00740018025201a1a7400d4025803e00f4006801d000614b401290410037073c2d482e10035009600f803d001a0074001855300ce0e542da869d1ae64aec0e783cf282605441e28bfb204e0fd486780cf270a048406680271c45007603380151dda3dc47bd852d001f008c003c5b50796001a006c049007a019c00a89f90aee00dc00e8099001a2d8c00781e310ca07d40128181051a096405580351cfd0096af394770809003600f803d00ce005400e8f7113f215dc01b852d00460264024800d030213341da8bdd0e5217ec328877b03d602ac3fc8f7e801b007c01e8067002a3dc41e28577006e0e548c48bdd09a600342a48446803b00f42bb8037003e00742a48651004a076426f8771009e029a012c03d0aee00dc95d852d007a15dc01b801d0ca215240248025032a1a5c5c184cd17f9009634b804d24e20874012401d807a15dc01b8049003e0074803852d2576073c8148b7b28262fd46b684cd032a47ec9b880cd1c3a012e08d942301e1007601e8577006e4aec00e805d003e00f42bb803700be35a40678ea30c1e073c033862703222efc025816b0da603549a180a880bf007c2da81d901fe183a02ec03d0aee557401b401d807a15dc01b955d0a5a106c01e8577006e007c4fc8067003a30045fe92bb039e2bfc38d946f17fe1ca433481b30ef6087c2c2401d8a5a106c01e8577006e134c1fa83c124de489424486ad00ba0734982800f0039017601e8037003e02342da869726aa4ecc23185db2681012601e8067002a007c77f8f671f6e14b47e185b50d3a4aec0e781511f822db4a098fbb078a134c5f2403d803e00f4004802915c100f60c58003003e00245574033801200a200fc0491432007c00480330079012600f818b1432019c0018009273d007e00f804900a7585c00140498012007c03396171e2500fe0fa862d0329007e00f803e808f0024030401f80ce007c201800501d220e40eb403f80ce00fc0048014807f0034004806d1dd900ce0149542804b14b41488d74803b00fc0fa92b6803701c4369400b846a08ec1c6400980ce002403e800900be035c0688cff0016002400d80d701a2585c67d852d0a52341c681802d2576073c6828b1b28260f142698ba08017002400d800501f1002602e801d00ce0344004801b0016005c0a6400b80360014068806700124b146a2400980be006c004800100920174004804b00360014068800b030206540128c328017034402e8009008e006c0028033174e1074000804b0016014c1ca8a5b01320c040b48a2d0a8a0b6c04483f080a70014029400b8012000400d800501a2002c029d2c51a7d002e004800100be006c0058049a58a02aa005c00b072e0174004804b008e0344024922d0076060c244852900e6489a024c00b00ba0024025801b000a03440248181032a15ea024c00b00ba0024023800100360014068841d258a35345d38099045a0fd418090f480170174004804b0002017c00d800501a200cc0558d431a9a060403d80990602002a019c00900024b1400d400b85d6538a004c05f00ba006c0688395001212fc270804900a601ac019800b01de003c313810d1afa360c0378d868067001405580991a8635341808017105e00ca035c0d10036017402f804900a6002427084bf000a01ac05580991a9a106c86a87db091214b46a8879b004501ae068801b00ba017c02480530012138425f83950016003c313806b1b4236746d186690602554437c406b81a2006c02e8395225a01ac1fa8bbd17762edc037c41b0fb501ae00d83dd0e8649c4349821f0209014e1ca8d611ab644b400580ef001e355c045809b1645012602f801b01a2001c0248d6301de0552024c05d0036012403c8049072e034402e805f0036001c95d862702620e5489680ad000e014a024c0d100ba0024270805f0036001c25f8395009202b489680ef2576189c6c285271b02))) (q (ReplayFast.packedGroup 5 0x260028029002d001600a8005000600ba002c18b0003000400f8005002a000cb0b802e8003000c00f802100464aec0058013000200242948025003a006435e801a803b073c02585ad0125006e0018019205d0036001818701c5002601282c1056e000c12881cf24e21b4c39b80e70c61000600180210026002c00f8023003a00043dc92c48003000c294801d0002369400180d1205d0006001801d001214b46d48027004a046c0e7800100d2066a004c003003a0344028801b001a108c000c391225a00ec96292710012000200ec019004e0e44896803b00364b149388009001a0006000954d01650036938800d04c21c1a00dc1cf24e20d8400d401981be034c2264013803e4dc4010400b8042007c011937100060064009927100160a540818787066e00ac128801c805703040134025800611fa00cc003039e066c009927104760834005833b00321a6401282c70182109a012d1ff07923d4c09880cd29b1004e0e5802500264b0a012c38707064aec01293712742000493880270076279418880a52611009e0018426804b072c8ff80ea8013057c0e7927126e20d6c32b80090621008e00180308043007c0108023000a2f6a011c003000a3522010c0050006034c070401f80061eea00ec00300e9006e0a8863f08260924aa685ad0412027200cc0132589005e00183f6802b2f6c0018132801f000c065400d800600bc9628013039e06cc1c381a7270650948ab4009841e066a003c2dd0007001c2958007001a00240078a1909e200cc001400f800600340198ff8801314bc00340038006003400c4007802a000c00380e9000a003c001800701d2001400e8a19000e03a400180050046149c0018005003d001e00b8009000e001400d85291e0228643ba401b800e0034002801700663c2200bc00d0012028c00680090056001a004c033000f001c006800300123bd402d800d0006001c00480411de900260018085000e000c92040078012003400380171432000c1ca801b1a96033c12680248037000c02140198012006a003c0210007005400391ff0032073c001401980ce009c04f8009001a406400a802d0461001e0b080090032001c01a402780ca001c0138009006b003439b4027ac2e0192003c00700290076006804480373de40428498802b0054004800d006a1a2400d801d004d00d600d8015003a002401a8a19004e3dc201ac009001a1cdc00d8053002a00240069126804f4dc400140158012003403380290afa005200ec01b001200340138037003a00a42be401d8036009c01b801d0012003405b4027800a0074004800d1ef212640048005001a02147bc4021801a) (q (ReplayFast.packedGroup 3 0xa0c0d540118006004c01880090006034406f801901060e3c00880548033003c0048019071e004400380090016000c00b800501be034408a80b91b59006600280170026000c00580090032037c83580b9197d00660098003001e001400b80bb20d1004e2988000801f00040048005002e000c00a838f001e06f400985e70a5614bc00c830101a20a6436e8038803300240058003002603446d6400f801a000c00a800f071e004408a40158002000c21b400f8002000c29880310002002c00480170006001400980d11b5a0c0487e86f10a5614bc2f3838f019236a46d2800f03ca1b82009c0df0011002e00280c70001) (ReplayFast.packedGroup 1 0xb0022003c00180050012005c00080df01a236b400a800d000e109c0de82ad0d5e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41299 : (runProg 6 (evenMask 217) (s41299,get4 s41299 0) p41299).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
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
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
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
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1257 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1373 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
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
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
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
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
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
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 15] (by decide))
  have Z1631 := (m.upC 31 0 [30, 63] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1634 := (m.upC 31 0 [29, 15] (by decide))
  have Z1637 := (m.upC 31 0 [27, 15] (by decide))
  have Z1639 := (m.upC 31 0 [23, 15] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2337 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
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
  have Z2464 := (m.upC 47 0 [45, 15] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [39, 15] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2475 := (m.upC 47 1 [46, 63] (by decide))
  have Z2476 := (m.upC 47 1 [46, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2548 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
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
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3876 := (m.bitC 61 2 (by decide))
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
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 44] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 62] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 6] [15] 0 0 (by decide))
  have Z6045 := (m.poolC false [5, 17] [15] 0 0 (by decide))
  have Z6061 := (m.poolC false [5, 33] [15] 0 0 (by decide))
  have Z6065 := (m.poolC false [5, 34] [15] 0 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [63] 0 0 (by decide))
  have Z6127 := (m.poolC false [6, 24] [63] 0 0 (by decide))
  have Z6149 := (m.poolC false [6, 53] [15] 0 0 (by decide))
  have Z6153 := (m.poolC false [6, 54] [15] 0 0 (by decide))
  have Z6159 := (m.poolC false [6, 57] [63] 0 0 (by decide))
  have Z6177 := (m.poolC false [9, 17] [15] 0 0 (by decide))
  have Z6185 := (m.poolC false [9, 20] [15] 0 0 (by decide))
  have Z6189 := (m.poolC false [9, 24] [15] 0 0 (by decide))
  have Z6191 := (m.poolC false [9, 24] [63] 0 0 (by decide))
  have Z6193 := (m.poolC false [9, 33] [15] 0 0 (by decide))
  have Z6197 := (m.poolC false [9, 34] [15] 0 0 (by decide))
  have Z6205 := (m.poolC false [9, 40] [15] 0 0 (by decide))
  have Z6221 := (m.poolC false [9, 57] [15] 0 0 (by decide))
  have Z6237 := (m.poolC false [10, 17] [15] 0 0 (by decide))
  have Z6285 := (m.poolC false [10, 58] [15] 0 0 (by decide))
  have Z6287 := (m.poolC false [10, 58] [63] 0 0 (by decide))
  have Z6293 := (m.poolC false [12, 17] [15] 0 0 (by decide))
  have Z6313 := (m.poolC false [12, 34] [15] 0 0 (by decide))
  have Z6317 := (m.poolC false [12, 36] [15] 0 0 (by decide))
  have Z6357 := (m.poolC false [17, 24] [15] 0 0 (by decide))
  have Z6361 := (m.poolC false [17, 33] [15] 0 0 (by decide))
  have Z6365 := (m.poolC false [17, 34] [15] 0 0 (by decide))
  have Z6373 := (m.poolC false [17, 40] [15] 0 0 (by decide))
  have Z6381 := (m.poolC false [17, 53] [15] 0 0 (by decide))
  have Z6389 := (m.poolC false [17, 57] [15] 0 0 (by decide))
  have Z6397 := (m.poolC false [17, 60] [15] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 33] [15] 0 0 (by decide))
  have Z6411 := (m.poolC false [18, 33] [63] 0 0 (by decide))
  have Z6429 := (m.poolC false [18, 53] [15] 0 0 (by decide))
  have Z6433 := (m.poolC false [18, 54] [15] 0 0 (by decide))
  have Z6449 := (m.poolC false [20, 24] [15] 0 0 (by decide))
  have Z6493 := (m.poolC false [24, 33] [15] 0 0 (by decide))
  have Z6495 := (m.poolC false [24, 33] [63] 0 0 (by decide))
  have Z6501 := (m.poolC false [24, 36] [15] 0 0 (by decide))
  have Z6505 := (m.poolC false [24, 40] [15] 0 0 (by decide))
  have Z6507 := (m.poolC false [24, 40] [63] 0 0 (by decide))
  have Z6519 := (m.poolC false [24, 54] [63] 0 0 (by decide))
  have Z6525 := (m.poolC false [24, 58] [15] 0 0 (by decide))
  have Z6541 := (m.poolC false [33, 40] [15] 0 0 (by decide))
  have Z6557 := (m.poolC false [33, 57] [15] 0 0 (by decide))
  have Z6609 := (m.poolC false [36, 53] [15] 0 0 (by decide))
  have Z6613 := (m.poolC false [36, 54] [15] 0 0 (by decide))
  have Z6641 := (m.poolC false [40, 57] [15] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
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
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 54] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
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
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 60] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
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
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 20, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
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
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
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
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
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
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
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
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 53, 60] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 54, 60] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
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
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [40, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 60] [] 0 0 (by decide))
  intro h9 h50 h67 h74 h85 h89 h110 h111 h115 h116
  have u9 := posOk (f:=f) (i:=9) ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mpr h9)
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u9 (R u1 Z5 1) 9)
  have u3 := (R u9 (R u1 Z9 1) 9)
  have u5 := (R u9 (R u1 Z12 1) 9)
  have u17 := (R u9 (R u1 Z15 1) 9)
  have u33 := (R u9 (R u1 Z16 1) 9)
  have u73 := (R u9 Z406 9)
  have u32 := Z1625
  have u96 := Z1626
  have u47 := (R u111 Z2401 111)
  have u48 := Z2454
  have u112 := Z2455
  have u108 := (R u112 (R u111 Z2473 111) 112)
  have u104 := (R u112 (R u111 Z2474 111) 112)
  have u128 := (R u112 (R u111 Z2475 111) 112)
  have u80 := (R u112 (R u111 Z2476 111) 112)
  have u49 := Z2488
  have u113 := Z2489
  have u51 := (R u50 (R u49 Z2490 49) 50)
  have u53 := (R u50 (R u49 Z2491 49) 50)
  have u57 := (R u50 (R u49 Z2492 49) 50)
  have u114 := (R u50 Z2522 50)
  have u52 := (R u116 Z2628 116)
  have good : Claims4 f s41299 := ⟨⟨⟨⟨⟨⟨(R u65 Z20 65),Z4060,(R Z7685 u85 85),(R u65 Z20 65)⟩,⟨Z1104,Z4830,Z1104,Z1104⟩,⟨Z1950,(R Z6991 u89 89),Z1950,Z1950⟩,⟨Z3044,Z7329,Z3044,Z3044⟩⟩,⟨⟨Z299,Z4230,Z7777,Z299⟩,⟨Z1309,Z5268,Z1309,Z1309⟩,⟨(R (R (R Z2184 u74 74) u108 108) u110 110),Z7092,(R (R (R Z2184 u74 74) u108 108) u110 110),(R (R (R Z2184 u74 74) u108 108) u110 110)⟩,⟨(R u111 Z3254 111),Z7413,(R u111 Z3254 111),(R u111 Z3254 111)⟩⟩,⟨⟨Z545,Z4446,Z545,Z545⟩,⟨Z1484,Z6726,Z1484,Z1484⟩,⟨(R u112 (R u111 Z2431 111) 112),(R Z7181 u74 74),(R u112 (R u111 Z2431 111) 112),(R u112 (R u111 Z2431 111) 112)⟩,⟨Z3564,(R Z7502 u85 85),Z3564,Z3564⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4632,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u96 Z1643 96),(R Z6835 u89 89),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R (R Z2809 u51 51) u53 53),(R Z7252 u74 74),(R (R Z2809 u51 51) u53 53),(R (R Z2809 u51 51) u53 53)⟩,⟨Z3824,(R Z7587 u89 89),Z3824,Z3824⟩⟩⟩,⟨⟨⟨Z160,Z4094,(R Z7704 u89 89),Z160⟩,⟨Z1149,Z4923,Z1149,Z1149⟩,⟨Z1996,(R Z7038 u74 74),Z1996,Z1996⟩,⟨Z3109,(R Z7348 u89 89),Z3109,Z3109⟩⟩,⟨⟨Z340,Z4282,Z7812,Z340⟩,⟨Z1360,Z6061,Z1360,Z1360⟩,⟨Z2230,(R Z7113 u85 85),Z2230,Z2230⟩,⟨Z3352,(R Z7433 u85 85),Z3352,Z3352⟩⟩,⟨⟨(R (R (R Z617 u74 74) u80 80) u108 108),Z4484,(R (R (R Z617 u74 74) u80 80) u108 108),(R (R (R Z617 u74 74) u80 80) u108 108)⟩,⟨(R u32 Z1530 32),(R Z6751 u74 74),(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u113 Z2519 113),(R Z7199 u74 74),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3632,(R Z7521 u89 89),Z3632,Z3632⟩⟩,⟨⟨(R Z934 u114 114),Z4674,(R Z934 u114 114),(R Z934 u114 114)⟩,⟨Z1756,(R Z6901 u74 74),Z1756,Z1756⟩,⟨(R Z2862 u52 52),(R Z7270 u74 74),(R Z2862 u52 52),(R Z2862 u52 52)⟩,⟨Z3866,Z7613,Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R Z191 u67 67),Z4138,(R Z7727 u89 89),(R Z191 u67 67)⟩,⟨Z1194,Z5000,Z1194,Z1194⟩,⟨(R u48 Z2035 48),Z7055,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z3152,Z7369,Z3152,Z3152⟩⟩,⟨⟨Z391,Z4344,Z391,Z391⟩,⟨Z1406,Z6285,Z1406,Z1406⟩,⟨Z2303,Z7132,Z2303,Z2303⟩,⟨Z3433,Z7452,Z3433,Z3433⟩⟩,⟨⟨Z660,Z4532,Z660,Z660⟩,⟨Z1570,(R Z6768 u89 89),Z1570,Z1570⟩,⟨(R u116 (R (R Z2677 u114 114) u115 115) 116),(R (R Z7216 u74 74) u89 89),(R u116 (R (R Z2677 u114 114) u115 115) 116),(R u116 (R (R Z2677 u114 114) u115 115) 116)⟩,⟨Z3668,Z7541,Z3668,Z3668⟩⟩,⟨⟨Z1010,Z4732,Z1010,Z1010⟩,⟨Z1818,(R Z6921 u89 89),Z1818,Z1818⟩,⟨(R u50 Z2957 50),Z7293,(R u50 Z2957 50),(R u50 Z2957 50)⟩,⟨Z3884,(R (R Z7639 u85 85) u89 89),Z3884,Z3884⟩⟩⟩,⟨⟨⟨Z276,Z4192,Z7747,Z276⟩,⟨(R u96 Z1229 96),Z5197,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R Z2131 u73 73),Z7073,(R Z2131 u73 73),(R Z2131 u73 73)⟩,⟨(R (R Z3207 u110 110) u128 128),Z7395,(R (R Z3207 u110 110) u128 128),(R (R Z3207 u110 110) u128 128)⟩⟩,⟨⟨(R u9 Z460 9),Z4398,(R u9 Z460 9),(R u9 Z460 9)⟩,⟨(R u32 Z1431 32),(R (R Z6449 u85 85) u89 89),(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2340,Z7157,Z2340,Z2340⟩,⟨Z3503,Z7482,Z3503,Z3503⟩⟩,⟨⟨Z745,Z4582,Z745,Z745⟩,⟨(R u96 Z1603 96),Z6805,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨Z2754,(R (R Z7234 u74 74) u85 85),Z2754,Z2754⟩,⟨Z3735,Z7564,Z3735,Z3735⟩⟩,⟨⟨(R u116 Z1030 116),Z4758,(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨Z1899,Z6967,Z1899,Z1899⟩,⟨(R Z2994 u114 114),Z7311,(R Z2994 u114 114),(R Z2994 u114 114)⟩,⟨Z4010,(R Z7659 u85 85),Z4010,Z4010⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4068,(R Z7690 u89 89),(R u65 Z30 65)⟩,⟨Z1134,Z4906,Z1134,Z1134⟩,⟨Z1969,Z6997,Z1969,Z1969⟩,⟨(R Z3051 u115 115),(R Z7333 u85 85),(R Z3051 u115 115),(R Z3051 u115 115)⟩⟩,⟨⟨Z310,Z4238,Z7781,Z310⟩,⟨Z1315,Z5455,Z1315,Z1315⟩,⟨Z2189,Z7097,Z2189,Z2189⟩,⟨(R u48 (R u32 Z3274 32) 48),Z7419,(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨(R (R Z560 u67 67) u73 73),Z4454,(R (R Z560 u67 67) u73 73),(R (R Z560 u67 67) u73 73)⟩,⟨Z1490,Z6735,Z1490,Z1490⟩,⟨(R u112 (R u111 Z2435 111) 112),(R Z7186 u74 74),(R u112 (R u111 Z2435 111) 112),(R u112 (R u111 Z2435 111) 112)⟩,⟨Z3589,(R Z7507 u85 85),Z3589,Z3589⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4646,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u96 Z1649 96),Z6845,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2817,(R Z7256 u74 74),Z2817,Z2817⟩,⟨Z3829,Z7592,Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u3 3),Z4102,(R Z7709 u89 89),(R (R Z165 u2 2) u3 3)⟩,⟨Z1161,Z4929,Z1161,Z1161⟩,⟨(R u111 Z2014 111),(R (R Z7042 u74 74) u89 89),(R u111 Z2014 111),(R u111 Z2014 111)⟩,⟨(R (R Z3127 u53 53) u57 57),(R Z7352 u89 89),(R (R Z3127 u53 53) u57 57),(R (R Z3127 u53 53) u57 57)⟩⟩,⟨⟨(R Z348 u67 67),Z4298,Z7817,(R Z348 u67 67)⟩,⟨Z1373,Z6149,Z1373,Z1373⟩,⟨(R u111 Z2234 111),(R Z7118 u89 89),(R u111 Z2234 111),(R u111 Z2234 111)⟩,⟨Z3373,(R Z7437 u89 89),Z3373,Z3373⟩⟩,⟨⟨Z628,Z4492,Z628,Z628⟩,⟨(R u32 Z1534 32),(R Z6755 u74 74),(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u50 (R u49 Z2528 49) 50),(R (R Z7203 u74 74) u85 85),(R u50 (R u49 Z2528 49) 50),(R u50 (R u49 Z2528 49) 50)⟩,⟨Z3645,Z7526,Z3645,Z3645⟩⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z4684,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨(R Z1762 u114 114),(R (R Z6905 u74 74) u85 85),(R Z1762 u114 114),(R Z1762 u114 114)⟩,⟨(R u116 Z2867 116),(R Z7275 u74 74),(R u116 Z2867 116),(R u116 Z2867 116)⟩,⟨Z3871,Z7617,Z3871,Z3871⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4152,(R Z7732 u89 89),(R u65 Z227 65)⟩,⟨(R Z1198 u85 85),Z5059,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R u48 Z2044 48),Z7059,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z3156,Z7375,Z3156,Z3156⟩⟩,⟨⟨(R (R Z404 u80 80) u104 104),Z4358,(R (R Z404 u80 80) u104 104),(R (R Z404 u80 80) u104 104)⟩,⟨(R Z1410 u89 89),Z6317,(R Z1410 u89 89),(R Z1410 u89 89)⟩,⟨Z2314,Z7140,Z2314,Z2314⟩,⟨Z3451,Z7457,Z3451,Z3451⟩⟩,⟨⟨(R Z670 u73 73),Z4542,(R Z670 u73 73),(R Z670 u73 73)⟩,⟨(R u32 Z1575 32),Z6776,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u113 Z2713 113),(R Z7220 u74 74),(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3677,Z7545,Z3677,Z3677⟩⟩,⟨⟨Z1016,Z4736,Z1016,Z1016⟩,⟨(R Z1844 u52 52),(R Z6935 u89 89),(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨Z2962,Z7297,Z2962,Z2962⟩,⟨Z3976,(R Z7643 u85 85),Z3976,Z3976⟩⟩⟩,⟨⟨⟨Z284,Z4200,Z7752,Z284⟩,⟨(R u96 Z1238 96),Z5203,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2136,Z7079,Z2136,Z2136⟩,⟨Z3222,(R Z7399 u85 85),Z3222,Z3222⟩⟩,⟨⟨Z472,Z4406,Z472,Z472⟩,⟨(R u96 Z1445 96),(R Z6505 u89 89),(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u48 Z2350 48),Z7168,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3510,Z7488,Z3510,Z3510⟩⟩,⟨⟨(R Z749 u47 47),Z4594,(R Z749 u47 47),(R Z749 u47 47)⟩,⟨(R u96 Z1607 96),Z6816,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨Z2776,(R (R Z7238 u74 74) u89 89),Z2776,Z2776⟩,⟨Z3756,(R Z7568 u85 85),Z3756,Z3756⟩⟩,⟨⟨Z1036,Z4767,Z1036,Z1036⟩,⟨Z1922,(R Z6975 u85 85),Z1922,Z1922⟩,⟨Z3005,Z7316,Z3005,Z3005⟩,⟨Z4022,(R Z7664 u85 85),Z4022,Z4022⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z4078,(R Z7695 u89 89),(R u65 Z65 65)⟩,⟨Z1140,Z4910,Z1140,Z1140⟩,⟨(R Z1975 u110 110),Z7007,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R Z3077 u52 52),(R Z7339 u85 85),(R Z3077 u52 52),(R Z3077 u52 52)⟩⟩,⟨⟨(R (R Z323 u3 3) u5 5),Z4250,Z7792,(R (R Z323 u3 3) u5 5)⟩,⟨Z1333,Z5563,Z1333,Z1333⟩,⟨Z2205,Z7103,Z2205,Z2205⟩,⟨Z3320,(R (R Z7423 u85 85) u89 89),Z3320,Z3320⟩⟩,⟨⟨Z567,Z4464,Z567,Z567⟩,⟨(R (R Z1514 u85 85) u89 89),Z6740,(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,⟨(R u48 Z2464 48),(R (R Z7190 u74 74) u85 85),(R u48 Z2464 48),(R u48 Z2464 48)⟩,⟨Z3613,(R Z7512 u89 89),Z3613,Z3613⟩⟩,⟨⟨(R u50 Z898 50),Z4656,(R u50 Z898 50),(R u50 Z898 50)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6884 u74 74),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2829,(R Z7261 u74 74),Z2829,Z2829⟩,⟨Z3852,Z7598,Z3852,Z3852⟩⟩⟩,⟨⟨⟨Z181,Z4114,(R Z7714 u89 89),Z181⟩,⟨Z1172,Z4936,Z1172,Z1172⟩,⟨(R u111 Z2018 111),(R Z7046 u74 74),(R u111 Z2018 111),(R u111 Z2018 111)⟩,⟨Z3133,Z7357,Z3133,Z3133⟩⟩,⟨⟨Z354,Z4314,Z7832,Z354⟩,⟨Z1380,(R (R Z6185 u74 74) u85 85),Z1380,Z1380⟩,⟨(R u48 Z2247 48),(R Z7123 u89 89),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3385,(R Z7442 u89 89),Z3385,Z3385⟩⟩,⟨⟨(R u9 Z637 9),Z4506,(R u9 Z637 9),(R u9 Z637 9)⟩,⟨(R u96 Z1548 96),(R Z6760 u74 74),(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u50 (R u49 Z2532 49) 50),(R Z7207 u74 74),(R u50 (R u49 Z2532 49) 50),(R u50 (R u49 Z2532 49) 50)⟩,⟨Z3654,Z7530,Z3654,Z3654⟩⟩,⟨⟨(R Z984 u115 115),Z4692,(R Z984 u115 115),(R Z984 u115 115)⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),(R Z6909 u74 74),(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨(R u113 Z2921 113),(R Z7284 u74 74),(R u113 Z2921 113),(R u113 Z2921 113)⟩,⟨Z3875,Z7629,Z3875,Z3875⟩⟩⟩,⟨⟨⟨Z247,Z4164,Z7737,Z247⟩,⟨(R u32 Z1206 32),Z5067,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨Z2083,Z7065,Z2083,Z2083⟩,⟨Z3180,Z7380,Z3180,Z3180⟩⟩,⟨⟨(R u9 (R u1 Z414 1) 9),Z4374,(R u9 (R u1 Z414 1) 9),(R u9 (R u1 Z414 1) 9)⟩,⟨(R u32 Z1414 32),Z6373,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R u111 Z2332 111),Z7145,(R u111 Z2332 111),(R u111 Z2332 111)⟩,⟨Z3462,Z7467,Z3462,Z3462⟩⟩,⟨⟨Z697,Z4556,Z697,Z697⟩,⟨(R u32 Z1579 32),(R Z6782 u89 89),(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R Z2731 u85 85),(R Z7225 u74 74),(R Z2731 u85 85),(R Z2731 u85 85)⟩,⟨Z3684,Z7550,Z3684,Z3684⟩⟩,⟨⟨Z1021,Z4742,Z1021,Z1021⟩,⟨(R u116 Z1860 116),(R Z6948 u89 89),(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨Z2973,Z7302,Z2973,Z2973⟩,⟨Z3984,(R Z7648 u85 85),Z3984,Z3984⟩⟩⟩,⟨⟨⟨Z289,Z4212,Z7761,Z289⟩,⟨(R u96 Z1245 96),Z5236,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2151,(R Z7083 u85 85),Z2151,Z2151⟩,⟨(R Z3235 u47 47),Z7403,(R Z3235 u47 47),(R Z3235 u47 47)⟩⟩,⟨⟨Z518,Z4418,Z518,Z518⟩,⟨(R u96 Z1452 96),Z6541,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u48 Z2360 48),(R Z7173 u74 74),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3519,Z7492,Z3519,Z3519⟩⟩,⟨⟨(R u111 Z765 111),Z4606,(R u111 Z765 111),(R u111 Z765 111)⟩,⟨(R u32 Z1630 32),(R Z6825 u85 85),(R u32 Z1630 32),(R u32 Z1630 32)⟩,⟨(R Z2783 u114 114),(R (R Z7243 u74 74) u89 89),(R Z2783 u114 114),(R Z2783 u114 114)⟩,⟨Z3761,(R Z7578 u89 89),Z3761,Z3761⟩⟩,⟨⟨(R (R (R Z1067 u5 5) u17 17) u53 53),Z4771,(R (R (R Z1067 u5 5) u17 17) u53 53),(R (R (R Z1067 u5 5) u17 17) u53 53)⟩,⟨Z1929,(R Z6982 u89 89),Z1929,Z1929⟩,⟨(R (R Z3020 u51 51) u57 57),(R Z7320 u85 85),(R (R Z3020 u51 51) u57 57),(R (R Z3020 u51 51) u57 57)⟩,⟨Z4032,(R Z7670 u85 85),Z4032,Z4032⟩⟩⟩⟩,⟨⟨⟨⟨(R Z87 u74 74),Z4086,(R Z7700 u89 89),(R Z87 u74 74)⟩,⟨(R Z1144 u85 85),Z4915,(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨Z1980,Z7018,Z1980,Z1980⟩,⟨(R u116 Z3093 116),(R Z7343 u89 89),(R u116 Z3093 116),(R u116 Z3093 116)⟩⟩,⟨⟨Z330,Z4266,Z7799,Z330⟩,⟨(R Z1355 u89 89),Z5754,(R Z1355 u89 89),(R Z1355 u89 89)⟩,⟨(R u111 Z2226 111),(R (R Z7107 u85 85) u89 89),(R u111 Z2226 111),(R u111 Z2226 111)⟩,⟨Z3335,(R Z7427 u85 85),Z3335,Z3335⟩⟩,⟨⟨Z599,Z4474,Z599,Z599⟩,⟨(R u32 Z1520 32),Z6747,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u113 Z2515 113),(R Z7194 u74 74),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3617,(R Z7517 u89 89),Z3617,Z3617⟩⟩,⟨⟨Z930,Z4664,Z930,Z930⟩,⟨Z1723,(R Z6890 u89 89),Z1723,Z1723⟩,⟨(R Z2836 u115 115),(R Z7265 u74 74),(R Z2836 u115 115),(R Z2836 u115 115)⟩,⟨Z3860,Z7605,Z3860,Z3860⟩⟩⟩,⟨⟨⟨Z187,Z4124,(R Z7723 u89 89),Z187⟩,⟨Z1184,Z4985,Z1184,Z1184⟩,⟨Z2022,(R Z7051 u74 74),Z2022,Z2022⟩,⟨Z3138,Z7361,Z3138,Z3138⟩⟩,⟨⟨Z379,Z4326,Z379,Z379⟩,⟨Z1395,(R Z6197 u74 74),Z1395,Z1395⟩,⟨(R u48 Z2254 48),(R Z7127 u89 89),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3394,Z7448,Z3394,Z3394⟩⟩,⟨⟨Z652,Z4518,Z652,Z652⟩,⟨(R u96 Z1558 96),Z6764,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u116 Z2673 116),(R Z7212 u74 74),(R u116 Z2673 116),(R u116 Z2673 116)⟩,⟨Z3661,Z7535,Z3661,Z3661⟩⟩,⟨⟨Z989,Z4718,Z989,Z989⟩,⟨(R Z1812 u115 115),(R Z6914 u74 74),(R Z1812 u115 115),(R Z1812 u115 115)⟩,⟨(R u113 Z2933 113),(R Z7288 u74 74),(R u113 Z2933 113),(R u113 Z2933 113)⟩,⟨Z3880,(R (R Z7634 u85 85) u89 89),Z3880,Z3880⟩⟩⟩,⟨⟨⟨Z267,Z4178,Z7743,Z267⟩,⟨(R u32 Z1216 32),Z5158,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z2112,Z7069,Z2112,Z2112⟩,⟨Z3189,Z7390,Z3189,Z3189⟩⟩,⟨⟨(R u9 (R u1 Z421 1) 9),Z4390,(R u9 (R u1 Z421 1) 9),(R u9 (R u1 Z421 1) 9)⟩,⟨(R u32 Z1424 32),Z6409,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨(R u111 Z2336 111),Z7153,(R u111 Z2336 111),(R u111 Z2336 111)⟩,⟨Z3467,Z7472,Z3467,Z3467⟩⟩,⟨⟨(R (R Z721 u80 80) u110 110),Z4564,(R (R Z721 u80 80) u110 110),(R (R Z721 u80 80) u110 110)⟩,⟨(R u96 Z1599 96),Z6793,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨Z2748,(R (R Z7229 u74 74) u85 85),Z2748,Z2748⟩,⟨Z3716,Z7560,Z3716,Z3716⟩⟩,⟨⟨(R u116 Z1025 116),Z4749,(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨(R (R Z1893 u5 5) u33 33),Z6955,(R (R Z1893 u5 5) u33 33),(R (R Z1893 u5 5) u33 33)⟩,⟨Z2985,Z7307,Z2985,Z2985⟩,⟨Z3994,(R Z7653 u85 85),Z3994,Z3994⟩⟩⟩,⟨⟨⟨Z295,Z4222,Z7767,Z295⟩,⟨(R u9 Z1257 9),Z5248,(R u9 Z1257 9),(R u9 Z1257 9)⟩,⟨Z2156,Z7087,Z2156,Z2156⟩,⟨Z3250,Z7408,Z3250,Z3250⟩⟩,⟨⟨(R u9 Z525 9),Z4434,(R u9 Z525 9),(R u9 Z525 9)⟩,⟨Z1463,Z6641,Z1463,Z1463⟩,⟨(R u48 Z2364 48),(R (R Z7177 u74 74) u89 89),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3525,Z7498,Z3525,Z3525⟩⟩,⟨⟨(R u111 Z769 111),Z4624,(R u111 Z769 111),(R u111 Z769 111)⟩,⟨(R u32 Z1634 32),(R Z6830 u89 89),(R u32 Z1634 32),(R u32 Z1634 32)⟩,⟨Z2795,(R (R Z7247 u74 74) u89 89),Z2795,Z2795⟩,⟨Z3820,(R Z7583 u89 89),Z3820,Z3820⟩⟩,⟨⟨Z1100,Z4779,Z1100,Z1100⟩,⟨Z1933,(R Z6987 u89 89),Z1933,Z1933⟩,⟨Z3029,Z7324,Z3029,Z3029⟩,⟨Z4052,(R Z7679 u85 85),Z4052,Z4052⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z4062,(R Z7686 u85 85),(R u65 Z22 65)⟩,⟨Z1105,Z4868,Z1105,Z1105⟩,⟨Z1956,Z6993,Z1956,Z1956⟩,⟨(R Z3046 u115 115),Z7330,(R Z3046 u115 115),(R Z3046 u115 115)⟩⟩,⟨⟨Z300,Z4232,Z7778,Z300⟩,⟨Z1312,Z5416,Z1312,Z1312⟩,⟨(R (R (R Z2185 u74 74) u108 108) u110 110),Z7093,(R (R (R Z2185 u74 74) u108 108) u110 110),(R (R (R Z2185 u74 74) u108 108) u110 110)⟩,⟨Z3255,Z7415,Z3255,Z3255⟩⟩,⟨⟨Z548,Z4448,Z548,Z548⟩,⟨Z1485,(R Z6731 u74 74),Z1485,Z1485⟩,⟨(R u112 (R u111 Z2432 111) 112),(R Z7183 u74 74),(R u112 (R u111 Z2432 111) 112),(R u112 (R u111 Z2432 111) 112)⟩,⟨Z3566,(R Z7503 u85 85),Z3566,Z3566⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4634,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u96 Z1644 96),(R Z6836 u89 89),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R (R Z2810 u51 51) u53 53),(R Z7253 u74 74),(R (R Z2810 u51 51) u53 53),(R (R Z2810 u51 51) u53 53)⟩,⟨Z3825,Z7588,Z3825,Z3825⟩⟩⟩,⟨⟨⟨Z161,Z4096,(R Z7705 u89 89),Z161⟩,⟨Z1151,Z4924,Z1151,Z1151⟩,⟨(R Z1999 u47 47),(R Z7039 u74 74),(R Z1999 u47 47),(R Z1999 u47 47)⟩,⟨Z3115,(R Z7349 u89 89),Z3115,Z3115⟩⟩,⟨⟨Z341,Z4288,Z7813,Z341⟩,⟨Z1362,Z6065,Z1362,Z1362⟩,⟨Z2231,(R Z7114 u85 85),Z2231,Z2231⟩,⟨Z3357,(R Z7434 u89 89),Z3357,Z3357⟩⟩,⟨⟨Z618,Z4486,Z618,Z618⟩,⟨(R u32 Z1531 32),(R (R Z6752 u74 74) u85 85),(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u113 Z2520 113),(R Z7200 u74 74),(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3639,Z7522,Z3639,Z3639⟩⟩,⟨⟨Z936,Z4678,Z936,Z936⟩,⟨(R Z1759 u114 114),(R Z6902 u74 74),(R Z1759 u114 114),(R Z1759 u114 114)⟩,⟨Z2864,(R Z7271 u74 74),Z2864,Z2864⟩,⟨Z3868,Z7614,Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R Z192 u67 67),Z4142,(R Z7728 u89 89),(R Z192 u67 67)⟩,⟨(R Z1195 u85 85),Z5001,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u48 Z2038 48),(R Z7056 u85 85),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z3153,Z7370,Z3153,Z3153⟩⟩,⟨⟨(R Z400 u80 80),Z4346,(R Z400 u80 80),(R Z400 u80 80)⟩,⟨(R Z1407 u89 89),Z6287,(R Z1407 u89 89),(R Z1407 u89 89)⟩,⟨Z2304,Z7133,Z2304,Z2304⟩,⟨Z3434,Z7453,Z3434,Z3434⟩⟩,⟨⟨(R Z665 u73 73),Z4534,(R Z665 u73 73),(R Z665 u73 73)⟩,⟨Z1572,Z6770,Z1572,Z1572⟩,⟨(R u116 (R (R Z2678 u114 114) u115 115) 116),(R Z7217 u74 74),(R u116 (R (R Z2678 u114 114) u115 115) 116),(R u116 (R (R Z2678 u114 114) u115 115) 116)⟩,⟨Z3670,Z7542,Z3670,Z3670⟩⟩,⟨⟨(R Z1011 u52 52),Z4733,(R Z1011 u52 52),(R Z1011 u52 52)⟩,⟨Z1820,Z6930,Z1820,Z1820⟩,⟨Z2958,Z7294,Z2958,Z2958⟩,⟨Z3885,(R (R Z7640 u85 85) u89 89),Z3885,Z3885⟩⟩⟩,⟨⟨⟨Z277,Z4194,Z7749,Z277⟩,⟨(R u96 Z1232 96),Z5198,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R Z2133 u73 73),Z7074,(R Z2133 u73 73),(R Z2133 u73 73)⟩,⟨(R (R Z3208 u110 110) u128 128),Z7396,(R (R Z3208 u110 110) u128 128),(R (R Z3208 u110 110) u128 128)⟩⟩,⟨⟨(R u9 Z462 9),Z4400,(R u9 Z462 9),(R u9 Z462 9)⟩,⟨(R u32 Z1432 32),(R Z6493 u89 89),(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2341,Z7163,Z2341,Z2341⟩,⟨Z3505,Z7483,Z3505,Z3505⟩⟩,⟨⟨(R Z746 u47 47),Z4584,(R Z746 u47 47),(R Z746 u47 47)⟩,⟨(R u96 Z1604 96),(R Z6807 u89 89),(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨Z2764,(R (R Z7235 u74 74) u85 85),Z2764,Z2764⟩,⟨Z3737,Z7565,Z3737,Z3737⟩⟩,⟨⟨(R u116 Z1031 116),Z4760,(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨Z1918,Z6969,Z1918,Z1918⟩,⟨(R Z2996 u114 114),Z7312,(R Z2996 u114 114),(R Z2996 u114 114)⟩,⟨Z4014,(R Z7660 u85 85),Z4014,Z4014⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u73 73),Z4070,(R Z7692 u89 89),(R (R (R u65 Z34 65) u67 67) u73 73)⟩,⟨Z1137,Z4907,Z1137,Z1137⟩,⟨(R (R Z1971 u104 104) u110 110),Z6998,(R (R Z1971 u104 104) u110 110),(R (R Z1971 u104 104) u110 110)⟩,⟨Z3052,(R Z7334 u85 85),Z3052,Z3052⟩⟩,⟨⟨Z320,Z4242,Z7787,Z320⟩,⟨Z1316,Z5510,Z1316,Z1316⟩,⟨Z2197,Z7098,Z2197,Z2197⟩,⟨(R u48 (R u32 Z3280 32) 48),Z7420,(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨(R Z561 u73 73),Z4458,(R Z561 u73 73),(R Z561 u73 73)⟩,⟨Z1502,(R Z6736 u85 85),Z1502,Z1502⟩,⟨(R u112 (R u111 Z2436 111) 112),(R Z7187 u74 74),(R u112 (R u111 Z2436 111) 112),(R u112 (R u111 Z2436 111) 112)⟩,⟨Z3591,(R Z7508 u85 85),Z3591,Z3591⟩⟩,⟨⟨Z883,Z4650,Z883,Z883⟩,⟨(R u96 Z1652 96),Z6855,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨Z2821,(R Z7257 u74 74),Z2821,Z2821⟩,⟨Z3830,Z7593,Z3830,Z3830⟩⟩⟩,⟨⟨⟨Z178,Z4104,(R Z7710 u89 89),Z178⟩,⟨Z1162,Z4931,Z1162,Z1162⟩,⟨Z2015,(R Z7043 u74 74),Z2015,Z2015⟩,⟨(R (R Z3130 u53 53) u57 57),Z7353,(R (R Z3130 u53 53) u57 57),(R (R Z3130 u53 53) u57 57)⟩⟩,⟨⟨(R Z349 u67 67),Z4302,Z7823,(R Z349 u67 67)⟩,⟨Z1374,Z6153,Z1374,Z1374⟩,⟨Z2235,(R Z7119 u89 89),Z2235,Z2235⟩,⟨Z3378,(R Z7439 u89 89),Z3378,Z3378⟩⟩,⟨⟨(R u9 Z630 9),Z4494,(R u9 Z630 9),(R u9 Z630 9)⟩,⟨(R u32 Z1535 32),(R Z6756 u74 74),(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u50 (R u49 Z2529 49) 50),(R (R Z7204 u74 74) u89 89),(R u50 (R u49 Z2529 49) 50),(R u50 (R u49 Z2529 49) 50)⟩,⟨Z3647,Z7527,Z3647,Z3647⟩⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z4686,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨(R Z1763 u114 114),(R (R Z6906 u74 74) u89 89),(R Z1763 u114 114),(R Z1763 u114 114)⟩,⟨(R u116 Z2873 116),(R Z7276 u74 74),(R u116 Z2873 116),(R u116 Z2873 116)⟩,⟨Z3872,Z7623,Z3872,Z3872⟩⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4154,Z7733,(R u65 Z231 65)⟩,⟨(R Z1200 u85 85),Z5061,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R u48 Z2047 48),Z7060,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z3157,Z7376,Z3157,Z3157⟩⟩,⟨⟨(R (R Z405 u80 80) u104 104),Z4362,(R (R Z405 u80 80) u104 104),(R (R Z405 u80 80) u104 104)⟩,⟨Z1411,(R Z6357 u89 89),Z1411,Z1411⟩,⟨Z2315,Z7141,Z2315,Z2315⟩,⟨Z3452,Z7459,Z3452,Z3452⟩⟩,⟨⟨Z671,Z4546,Z671,Z671⟩,⟨(R u32 Z1576 32),Z6777,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u113 Z2718 113),(R Z7222 u74 74),(R u113 Z2718 113),(R u113 Z2718 113)⟩,⟨Z3680,Z7547,Z3680,Z3680⟩⟩,⟨⟨Z1017,Z4737,Z1017,Z1017⟩,⟨(R u116 Z1847 116),Z6939,(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R u50 Z2963 50),Z7298,(R u50 Z2963 50),(R u50 Z2963 50)⟩,⟨Z3978,(R Z7644 u85 85),Z3978,Z3978⟩⟩⟩,⟨⟨⟨Z286,Z4202,Z7753,Z286⟩,⟨(R u96 Z1241 96),Z5206,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2144,Z7080,Z2144,Z2144⟩,⟨Z3226,(R Z7400 u89 89),Z3226,Z3226⟩⟩,⟨⟨Z475,Z4410,Z475,Z475⟩,⟨(R u96 Z1446 96),(R Z6507 u89 89),(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u48 Z2351 48),Z7169,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3512,(R Z7489 u85 85),Z3512,Z3512⟩⟩,⟨⟨Z761,Z4596,Z761,Z761⟩,⟨(R u96 Z1608 96),Z6817,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨Z2780,(R (R Z7239 u74 74) u89 89),Z2780,Z2780⟩,⟨Z3758,(R Z7570 u85 85),Z3758,Z3758⟩⟩,⟨⟨Z1044,Z4768,Z1044,Z1044⟩,⟨Z1923,(R Z6978 u85 85),Z1923,Z1923⟩,⟨Z3006,Z7317,Z3006,Z3006⟩,⟨Z4026,(R Z7665 u85 85),Z4026,Z4026⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z4080,(R Z7696 u89 89),(R u65 Z67 65)⟩,⟨Z1141,Z4911,Z1141,Z1141⟩,⟨(R (R Z1976 u104 104) u110 110),Z7013,(R (R Z1976 u104 104) u110 110),(R (R Z1976 u104 104) u110 110)⟩,⟨(R Z3078 u52 52),(R Z7340 u85 85),(R Z3078 u52 52),(R Z3078 u52 52)⟩⟩,⟨⟨(R (R Z326 u3 3) u5 5),Z4258,Z7795,(R (R Z326 u3 3) u5 5)⟩,⟨Z1348,Z5592,Z1348,Z1348⟩,⟨Z2209,Z7104,Z2209,Z2209⟩,⟨Z3328,(R Z7424 u85 85),Z3328,Z3328⟩⟩,⟨⟨Z588,Z4466,Z588,Z588⟩,⟨(R (R Z1517 u85 85) u89 89),Z6741,(R (R Z1517 u85 85) u89 89),(R (R Z1517 u85 85) u89 89)⟩,⟨(R u48 Z2467 48),(R (R Z7191 u74 74) u89 89),(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨Z3614,(R Z7513 u89 89),Z3614,Z3614⟩⟩,⟨⟨(R u50 Z901 50),Z4658,(R u50 Z901 50),(R u50 Z901 50)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6887,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2833,(R Z7262 u74 74),Z2833,Z2833⟩,⟨Z3854,Z7600,Z3854,Z3854⟩⟩⟩,⟨⟨⟨Z184,Z4116,(R Z7715 u89 89),Z184⟩,⟨Z1173,Z4953,Z1173,Z1173⟩,⟨Z2019,(R Z7048 u74 74),Z2019,Z2019⟩,⟨Z3134,Z7358,Z3134,Z3134⟩⟩,⟨⟨Z375,Z4318,Z7851,Z375⟩,⟨Z1383,(R (R Z6189 u74 74) u89 89),Z1383,Z1383⟩,⟨(R u48 Z2248 48),(R Z7124 u89 89),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3388,(R Z7443 u89 89),Z3388,Z3388⟩⟩,⟨⟨Z646,Z4508,Z646,Z646⟩,⟨(R u96 Z1549 96),(R Z6761 u74 74),(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R (R u50 Z2548 50) u52 52),(R Z7208 u74 74),(R (R u50 Z2548 50) u52 52),(R (R u50 Z2548 50) u52 52)⟩,⟨Z3656,Z7531,Z3656,Z3656⟩⟩,⟨⟨(R (R Z985 u67 67) u115 115),Z4702,(R (R Z985 u67 67) u115 115),(R (R Z985 u67 67) u115 115)⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),(R Z6910 u74 74),(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨(R u113 Z2924 113),(R Z7285 u74 74),(R u113 Z2924 113),(R u113 Z2924 113)⟩,⟨Z3876,Z7630,Z3876,Z3876⟩⟩⟩,⟨⟨⟨Z261,Z4166,Z7738,Z261⟩,⟨(R u32 Z1210 32),Z5069,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z2084,Z7066,Z2084,Z2084⟩,⟨Z3181,Z7381,Z3181,Z3181⟩⟩,⟨⟨(R u9 (R u1 Z415 1) 9),Z4378,(R u9 (R u1 Z415 1) 9),(R u9 (R u1 Z415 1) 9)⟩,⟨(R u32 Z1418 32),Z6381,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨(R u111 Z2333 111),Z7148,(R u111 Z2333 111),(R u111 Z2333 111)⟩,⟨Z3463,Z7469,Z3463,Z3463⟩⟩,⟨⟨Z705,Z4558,Z705,Z705⟩,⟨(R u32 Z1580 32),Z6786,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨Z2734,(R Z7226 u74 74),Z2734,Z2734⟩,⟨Z3688,Z7551,Z3688,Z3688⟩⟩,⟨⟨(R u116 Z1022 116),Z4743,(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨(R (R Z1866 u104 104) u108 108),Z6950,(R (R Z1866 u104 104) u108 108),(R (R Z1866 u104 104) u108 108)⟩,⟨Z2976,Z7303,Z2976,Z2976⟩,⟨Z3986,(R Z7649 u85 85),Z3986,Z3986⟩⟩⟩,⟨⟨⟨Z291,Z4214,Z7762,Z291⟩,⟨(R u96 Z1247 96),Z5237,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2152,(R Z7084 u89 89),Z2152,Z2152⟩,⟨(R Z3236 u47 47),Z7404,(R Z3236 u47 47),(R Z3236 u47 47)⟩⟩,⟨⟨Z519,Z4422,Z519,Z519⟩,⟨(R u96 Z1456 96),Z6557,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u48 Z2361 48),(R Z7174 u74 74),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3521,Z7494,Z3521,Z3521⟩⟩,⟨⟨(R u111 Z766 111),Z4614,(R u111 Z766 111),(R u111 Z766 111)⟩,⟨(R u32 Z1631 32),(R Z6826 u85 85),(R u32 Z1631 32),(R u32 Z1631 32)⟩,⟨(R Z2785 u114 114),(R (R Z7244 u74 74) u89 89),(R Z2785 u114 114),(R Z2785 u114 114)⟩,⟨Z3762,(R Z7579 u89 89),Z3762,Z3762⟩⟩,⟨⟨(R (R (R Z1068 u5 5) u17 17) u53 53),Z4773,(R (R (R Z1068 u5 5) u17 17) u53 53),(R (R (R Z1068 u5 5) u17 17) u53 53)⟩,⟨Z1930,(R Z6983 u89 89),Z1930,Z1930⟩,⟨(R (R Z3021 u51 51) u57 57),(R Z7321 u89 89),(R (R Z3021 u51 51) u57 57),(R (R Z3021 u51 51) u57 57)⟩,⟨Z4034,(R Z7671 u85 85),Z4034,Z4034⟩⟩⟩⟩,⟨⟨⟨⟨Z141,Z4088,(R Z7701 u89 89),Z141⟩,⟨(R Z1145 u85 85),Z4916,(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨Z1989,Z7027,Z1989,Z1989⟩,⟨(R (R Z3101 u108 108) u128 128),(R Z7344 u89 89),(R (R Z3101 u108 108) u128 128),(R (R Z3101 u108 108) u128 128)⟩⟩,⟨⟨Z334,Z4270,Z7800,Z334⟩,⟨(R (R Z1356 u74 74) u89 89),Z5800,(R (R Z1356 u74 74) u89 89),(R (R Z1356 u74 74) u89 89)⟩,⟨(R u111 Z2227 111),(R Z7108 u85 85),(R u111 Z2227 111),(R u111 Z2227 111)⟩,⟨Z3337,(R Z7429 u85 85),Z3337,Z3337⟩⟩,⟨⟨(R (R (R Z613 u74 74) u80 80) u108 108),Z4476,(R (R (R Z613 u74 74) u80 80) u108 108),(R (R (R Z613 u74 74) u80 80) u108 108)⟩,⟨(R u32 Z1521 32),(R Z6748 u74 74),(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u113 Z2516 113),(R Z7195 u74 74),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3618,(R Z7518 u89 89),Z3618,Z3618⟩⟩,⟨⟨(R Z931 u114 114),Z4666,(R Z931 u114 114),(R Z931 u114 114)⟩,⟨(R u50 Z1724 50),Z6896,(R u50 Z1724 50),(R u50 Z1724 50)⟩,⟨(R Z2838 u115 115),(R Z7267 u74 74),(R Z2838 u115 115),(R Z2838 u115 115)⟩,⟨Z3861,Z7608,Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R Z188 u67 67),Z4126,(R Z7724 u89 89),(R Z188 u67 67)⟩,⟨Z1191,Z4992,Z1191,Z1191⟩,⟨(R u111 Z2023 111),(R Z7052 u74 74),(R u111 Z2023 111),(R u111 Z2023 111)⟩,⟨Z3139,Z7366,Z3139,Z3139⟩⟩,⟨⟨Z380,Z4330,Z380,Z380⟩,⟨Z1403,(R Z6205 u74 74),Z1403,Z1403⟩,⟨(R u48 Z2260 48),Z7128,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3395,Z7449,Z3395,Z3395⟩⟩,⟨⟨Z653,Z4522,Z653,Z653⟩,⟨(R u96 Z1559 96),Z6765,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u116 Z2674 116),(R Z7213 u74 74),(R u116 Z2674 116),(R u116 Z2674 116)⟩,⟨Z3663,Z7536,Z3663,Z3663⟩⟩,⟨⟨Z990,Z4722,Z990,Z990⟩,⟨(R (R Z1814 u67 67) u115 115),(R Z6915 u74 74),(R (R Z1814 u67 67) u115 115),(R (R Z1814 u67 67) u115 115)⟩,⟨(R u113 Z2936 113),(R Z7289 u74 74),(R u113 Z2936 113),(R u113 Z2936 113)⟩,⟨Z3881,(R (R Z7635 u85 85) u89 89),Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R (R Z268 u2 2) u5 5),Z4182,Z7744,(R (R Z268 u2 2) u5 5)⟩,⟨(R u32 Z1218 32),Z5163,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2115,(R Z7070 u85 85),Z2115,Z2115⟩,⟨Z3191,Z7392,Z3191,Z3191⟩⟩,⟨⟨(R u9 (R u1 Z423 1) 9),Z4392,(R u9 (R u1 Z423 1) 9),(R u9 (R u1 Z423 1) 9)⟩,⟨(R u32 Z1425 32),Z6411,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u111 Z2337 111),Z7154,(R u111 Z2337 111),(R u111 Z2337 111)⟩,⟨Z3498,Z7473,Z3498,Z3498⟩⟩,⟨⟨(R (R (R Z723 u74 74) u80 80) u110 110),Z4566,(R (R (R Z723 u74 74) u80 80) u110 110),(R (R (R Z723 u74 74) u80 80) u110 110)⟩,⟨(R u96 Z1600 96),(R Z6795 u89 89),(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨Z2749,(R (R Z7230 u74 74) u85 85),Z2749,Z2749⟩,⟨Z3719,Z7561,Z3719,Z3719⟩⟩,⟨⟨Z1027,Z4751,Z1027,Z1027⟩,⟨(R (R (R Z1894 u5 5) u33 33) u53 53),Z6956,(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R (R Z1894 u5 5) u33 33) u53 53)⟩,⟨Z2988,(R Z7308 u85 85),Z2988,Z2988⟩,⟨Z3998,(R Z7655 u85 85),Z3998,Z3998⟩⟩⟩,⟨⟨⟨Z296,Z4224,Z7769,Z296⟩,⟨(R u9 Z1266 9),Z5250,(R u9 Z1266 9),(R u9 Z1266 9)⟩,⟨Z2159,Z7088,Z2159,Z2159⟩,⟨(R u111 Z3251 111),Z7409,(R u111 Z3251 111),(R u111 Z3251 111)⟩⟩,⟨⟨(R u9 Z528 9),Z4438,(R u9 Z528 9),(R u9 Z528 9)⟩,⟨Z1466,(R Z6714 u74 74),Z1466,Z1466⟩,⟨(R u112 (R u111 Z2428 111) 112),(R Z7178 u74 74),(R u112 (R u111 Z2428 111) 112),(R u112 (R u111 Z2428 111) 112)⟩,⟨Z3540,Z7499,Z3540,Z3540⟩⟩,⟨⟨(R u111 Z770 111),Z4626,(R u111 Z770 111),(R u111 Z770 111)⟩,⟨(R u32 Z1637 32),(R Z6831 u89 89),(R u32 Z1637 32),(R u32 Z1637 32)⟩,⟨Z2796,(R Z7248 u74 74),Z2796,Z2796⟩,⟨Z3821,(R Z7584 u89 89),Z3821,Z3821⟩⟩,⟨⟨Z1101,Z4782,Z1101,Z1101⟩,⟨Z1934,(R Z6988 u89 89),Z1934,Z1934⟩,⟨Z3031,Z7325,Z3031,Z3031⟩,⟨Z4054,(R Z7681 u85 85),Z4054,Z4054⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z4064,(R Z7688 u89 89),(R u65 Z23 65)⟩,⟨Z1114,Z4904,Z1114,Z1114⟩,⟨Z1957,Z6994,Z1957,Z1957⟩,⟨(R Z3047 u115 115),Z7331,(R Z3047 u115 115),(R Z3047 u115 115)⟩⟩,⟨⟨Z308,Z4234,Z7779,Z308⟩,⟨Z1313,Z5423,Z1313,Z1313⟩,⟨(R (R Z2187 u74 74) u110 110),Z7094,(R (R Z2187 u74 74) u110 110),(R (R Z2187 u74 74) u110 110)⟩,⟨(R u111 Z3256 111),Z7416,(R u111 Z3256 111),(R u111 Z3256 111)⟩⟩,⟨⟨Z557,Z4450,Z557,Z557⟩,⟨Z1486,Z6732,Z1486,Z1486⟩,⟨(R u112 (R u111 Z2433 111) 112),(R Z7184 u74 74),(R u112 (R u111 Z2433 111) 112),(R u112 (R u111 Z2433 111) 112)⟩,⟨Z3572,(R Z7504 u85 85),Z3572,Z3572⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4638,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u96 Z1645 96),(R Z6837 u89 89),(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R (R Z2813 u51 51) u53 53),(R Z7254 u74 74),(R (R Z2813 u51 51) u53 53),(R (R Z2813 u51 51) u53 53)⟩,⟨Z3826,Z7589,Z3826,Z3826⟩⟩⟩,⟨⟨⟨(R (R Z162 u2 2) u3 3),Z4098,(R Z7707 u89 89),(R (R Z162 u2 2) u3 3)⟩,⟨Z1159,Z4926,Z1159,Z1159⟩,⟨(R Z2001 u47 47),(R Z7040 u74 74),(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨Z3121,(R Z7350 u89 89),Z3121,Z3121⟩⟩,⟨⟨Z346,Z4290,Z7815,Z346⟩,⟨Z1364,Z6115,Z1364,Z1364⟩,⟨(R u111 Z2232 111),(R Z7115 u85 85),(R u111 Z2232 111),(R u111 Z2232 111)⟩,⟨Z3359,(R Z7435 u89 89),Z3359,Z3359⟩⟩,⟨⟨Z621,Z4488,Z621,Z621⟩,⟨(R u32 Z1532 32),(R (R Z6753 u74 74) u89 89),(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R (R (R u113 Z2521 113) u114 114) u115 115),(R Z7201 u74 74),(R (R (R u113 Z2521 113) u114 114) u115 115),(R (R (R u113 Z2521 113) u114 114) u115 115)⟩,⟨Z3642,Z7523,Z3642,Z3642⟩⟩,⟨⟨Z941,Z4680,Z941,Z941⟩,⟨Z1760,(R Z6903 u74 74),Z1760,Z1760⟩,⟨(R Z2865 u52 52),(R Z7273 u74 74),(R Z2865 u52 52),(R Z2865 u52 52)⟩,⟨Z3869,Z7615,Z3869,Z3869⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4146,(R Z7730 u89 89),(R u65 Z221 65)⟩,⟨(R Z1196 u85 85),Z5057,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u48 Z2039 48),(R Z7057 u89 89),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z3154,Z7372,Z3154,Z3154⟩⟩,⟨⟨(R (R Z401 u80 80) u104 104),Z4350,(R (R Z401 u80 80) u104 104),(R (R Z401 u80 80) u104 104)⟩,⟨(R Z1408 u89 89),Z6293,(R Z1408 u89 89),(R Z1408 u89 89)⟩,⟨Z2312,Z7134,Z2312,Z2312⟩,⟨Z3436,Z7454,Z3436,Z3436⟩⟩,⟨⟨(R Z666 u73 73),Z4536,(R Z666 u73 73),(R Z666 u73 73)⟩,⟨(R u32 Z1573 32),Z6771,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u113 Z2708 113),(R Z7218 u74 74),(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3672,Z7543,Z3672,Z3672⟩⟩,⟨⟨(R Z1014 u52 52),Z4734,(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨Z1822,Z6932,Z1822,Z1822⟩,⟨Z2959,(R Z7295 u85 85),Z2959,Z2959⟩,⟨Z3886,(R (R Z7641 u85 85) u89 89),Z3886,Z3886⟩⟩⟩,⟨⟨⟨Z281,Z4196,Z7750,Z281⟩,⟨(R u96 Z1235 96),Z5200,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R Z2134 u73 73),Z7075,(R Z2134 u73 73),(R Z2134 u73 73)⟩,⟨(R (R Z3210 u110 110) u128 128),Z7397,(R (R Z3210 u110 110) u128 128),(R (R Z3210 u110 110) u128 128)⟩⟩,⟨⟨(R u9 Z465 9),Z4402,(R u9 Z465 9),(R u9 Z465 9)⟩,⟨(R u96 Z1440 96),(R Z6495 u89 89),(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R Z2346 u110 110),Z7164,(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨Z3506,Z7484,Z3506,Z3506⟩⟩,⟨⟨(R Z747 u47 47),Z4586,(R Z747 u47 47),(R Z747 u47 47)⟩,⟨(R u96 Z1605 96),Z6811,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨Z2774,(R (R Z7236 u74 74) u85 85),Z2774,Z2774⟩,⟨Z3739,Z7566,Z3739,Z3739⟩⟩,⟨⟨(R u116 Z1034 116),Z4762,(R u116 Z1034 116),(R u116 Z1034 116)⟩,⟨Z1919,(R (R Z6971 u85 85) u89 89),Z1919,Z1919⟩,⟨(R Z2997 u114 114),Z7313,(R Z2997 u114 114),(R Z2997 u114 114)⟩,⟨Z4018,(R Z7662 u85 85),Z4018,Z4018⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z4072,(R Z7693 u89 89),(R u65 Z62 65)⟩,⟨Z1138,Z4908,Z1138,Z1138⟩,⟨(R (R Z1972 u104 104) u110 110),Z7002,(R (R Z1972 u104 104) u110 110),(R (R Z1972 u104 104) u110 110)⟩,⟨(R Z3074 u52 52),(R Z7335 u85 85),(R Z3074 u52 52),(R Z3074 u52 52)⟩⟩,⟨⟨(R (R Z321 u3 3) u5 5),Z4246,Z7788,(R (R Z321 u3 3) u5 5)⟩,⟨Z1317,Z5513,Z1317,Z1317⟩,⟨Z2203,Z7099,Z2203,Z2203⟩,⟨(R u48 (R u32 Z3283 32) 48),Z7421,(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨(R (R Z562 u67 67) u73 73),Z4460,(R (R Z562 u67 67) u73 73),(R (R Z562 u67 67) u73 73)⟩,⟨Z1508,(R Z6737 u89 89),Z1508,Z1508⟩,⟨(R u112 (R u111 Z2437 111) 112),(R Z7188 u74 74),(R u112 (R u111 Z2437 111) 112),(R u112 (R u111 Z2437 111) 112)⟩,⟨Z3594,(R Z7509 u85 85),Z3594,Z3594⟩⟩,⟨⟨Z894,Z4652,Z894,Z894⟩,⟨(R (R u96 (R Z1658 u80 80) 96) u128 128),Z6864,(R (R u96 (R Z1658 u80 80) 96) u128 128),(R (R u96 (R Z1658 u80 80) 96) u128 128)⟩,⟨Z2822,(R Z7258 u74 74),Z2822,Z2822⟩,⟨Z3831,Z7594,Z3831,Z3831⟩⟩⟩,⟨⟨⟨Z179,Z4106,(R Z7711 u89 89),Z179⟩,⟨Z1164,Z4933,Z1164,Z1164⟩,⟨Z2016,(R Z7044 u74 74),Z2016,Z2016⟩,⟨(R (R Z3131 u53 53) u57 57),Z7354,(R (R Z3131 u53 53) u57 57),(R (R Z3131 u53 53) u57 57)⟩⟩,⟨⟨(R Z352 u67 67),Z4308,Z7824,(R Z352 u67 67)⟩,⟨Z1375,Z6159,Z1375,Z1375⟩,⟨(R Z2239 u108 108),(R Z7120 u89 89),(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z3380,(R Z7440 u89 89),Z3380,Z3380⟩⟩,⟨⟨(R u9 Z631 9),Z4498,(R u9 Z631 9),(R u9 Z631 9)⟩,⟨(R u96 Z1546 96),(R Z6757 u74 74),(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u50 (R u49 Z2530 49) 50),(R Z7205 u74 74),(R u50 (R u49 Z2530 49) 50),(R u50 (R u49 Z2530 49) 50)⟩,⟨Z3649,Z7528,Z3649,Z3649⟩⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z4688,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨Z1765,(R Z6907 u74 74),Z1765,Z1765⟩,⟨(R u116 Z2879 116),(R Z7277 u74 74),(R u116 Z2879 116),(R u116 Z2879 116)⟩,⟨Z3873,Z7627,Z3873,Z3873⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4158,Z7734,(R u65 Z233 65)⟩,⟨Z1201,Z5063,Z1201,Z1201⟩,⟨(R u48 Z2048 48),Z7063,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z3163,Z7378,Z3163,Z3163⟩⟩,⟨⟨(R u9 (R u1 Z408 1) 9),Z4366,(R u9 (R u1 Z408 1) 9),(R u9 (R u1 Z408 1) 9)⟩,⟨(R Z1412 u89 89),Z6361,(R Z1412 u89 89),(R Z1412 u89 89)⟩,⟨(R Z2318 u47 47),Z7142,(R Z2318 u47 47),(R Z2318 u47 47)⟩,⟨Z3456,Z7460,Z3456,Z3456⟩⟩,⟨⟨Z694,Z4550,Z694,Z694⟩,⟨(R u32 Z1577 32),Z6778,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u113 Z2719 113),(R Z7223 u74 74),(R u113 Z2719 113),(R u113 Z2719 113)⟩,⟨Z3682,Z7548,Z3682,Z3682⟩⟩,⟨⟨Z1018,Z4738,Z1018,Z1018⟩,⟨Z1848,Z6945,Z1848,Z1848⟩,⟨(R u50 Z2964 50),Z7299,(R u50 Z2964 50),(R u50 Z2964 50)⟩,⟨Z3980,(R Z7645 u85 85),Z3980,Z3980⟩⟩⟩,⟨⟨⟨Z287,Z4206,Z7759,Z287⟩,⟨(R u96 Z1242 96),Z5222,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2145,Z7081,Z2145,Z2145⟩,⟨Z3233,Z7401,Z3233,Z3233⟩⟩,⟨⟨Z478,Z4414,Z478,Z478⟩,⟨(R u96 Z1450 96),(R Z6519 u89 89),(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u48 Z2352 48),Z7170,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3514,(R Z7490 u89 89),Z3514,Z3514⟩⟩,⟨⟨(R u111 Z763 111),Z4598,(R u111 Z763 111),(R u111 Z763 111)⟩,⟨Z1624,(R (R Z6818 u85 85) u89 89),Z1624,Z1624⟩,⟨(R Z2781 u114 114),(R (R Z7240 u74 74) u89 89),(R Z2781 u114 114),(R Z2781 u114 114)⟩,⟨Z3759,(R Z7571 u85 85),Z3759,Z3759⟩⟩,⟨⟨(R (R Z1064 u17 17) u53 53),Z4769,(R (R Z1064 u17 17) u53 53),(R (R Z1064 u17 17) u53 53)⟩,⟨Z1924,(R Z6980 u85 85),Z1924,Z1924⟩,⟨Z3009,Z7318,Z3009,Z3009⟩,⟨Z4028,(R Z7666 u85 85),Z4028,Z4028⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z4082,(R Z7697 u89 89),(R u65 Z68 65)⟩,⟨(R Z1142 u85 85),Z4912,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨Z1977,Z7014,Z1977,Z1977⟩,⟨(R u116 Z3080 116),(R Z7341 u85 85),(R u116 Z3080 116),(R u116 Z3080 116)⟩⟩,⟨⟨Z328,Z4260,Z7796,Z328⟩,⟨Z1351,Z5721,Z1351,Z1351⟩,⟨(R Z2212 u47 47),Z7105,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨Z3331,(R Z7425 u85 85),Z3331,Z3331⟩⟩,⟨⟨Z590,Z4468,Z590,Z590⟩,⟨(R (R Z1518 u85 85) u89 89),Z6744,(R (R Z1518 u85 85) u89 89),(R (R Z1518 u85 85) u89 89)⟩,⟨(R u48 Z2469 48),(R Z7192 u74 74),(R u48 Z2469 48),(R u48 Z2469 48)⟩,⟨Z3615,(R Z7514 u89 89),Z3615,Z3615⟩⟩,⟨⟨Z920,Z4660,Z920,Z920⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6888,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R Z2834 u115 115),(R Z7263 u74 74),(R Z2834 u115 115),(R Z2834 u115 115)⟩,⟨Z3855,Z7601,Z3855,Z3855⟩⟩⟩,⟨⟨⟨Z185,Z4118,(R Z7716 u89 89),Z185⟩,⟨Z1180,Z4971,Z1180,Z1180⟩,⟨(R u111 Z2020 111),(R Z7049 u74 74),(R u111 Z2020 111),(R u111 Z2020 111)⟩,⟨Z3135,Z7359,Z3135,Z3135⟩⟩,⟨⟨Z377,Z4322,Z7852,Z377⟩,⟨Z1385,(R (R Z6191 u74 74) u89 89),Z1385,Z1385⟩,⟨(R u48 Z2249 48),(R Z7125 u89 89),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3390,Z7444,Z3390,Z3390⟩⟩,⟨⟨Z647,Z4510,Z647,Z647⟩,⟨(R u96 Z1556 96),(R Z6762 u74 74),(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u116 Z2671 116),(R Z7210 u74 74),(R u116 Z2671 116),(R u116 Z2671 116)⟩,⟨Z3658,Z7532,Z3658,Z3658⟩⟩,⟨⟨(R (R Z986 u67 67) u115 115),Z4706,(R (R Z986 u67 67) u115 115),(R (R Z986 u67 67) u115 115)⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),(R Z6912 u74 74),(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨(R u113 Z2927 113),(R Z7286 u74 74),(R u113 Z2927 113),(R u113 Z2927 113)⟩,⟨Z3878,Z7632,Z3878,Z3878⟩⟩⟩,⟨⟨⟨Z262,Z4170,Z7739,Z262⟩,⟨(R u32 Z1212 32),Z5072,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R (R Z2104 u33 33) u57 57),Z7067,(R (R Z2104 u33 33) u57 57),(R (R Z2104 u33 33) u57 57)⟩,⟨Z3182,Z7382,Z3182,Z3182⟩⟩,⟨⟨(R u9 (R u1 Z417 1) 9),Z4382,(R u9 (R u1 Z417 1) 9),(R u9 (R u1 Z417 1) 9)⟩,⟨(R u32 Z1419 32),Z6389,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u111 Z2334 111),Z7150,(R u111 Z2334 111),(R u111 Z2334 111)⟩,⟨Z3464,Z7470,Z3464,Z3464⟩⟩,⟨⟨(R (R (R Z719 u74 74) u80 80) u110 110),Z4560,(R (R (R Z719 u74 74) u80 80) u110 110),(R (R (R Z719 u74 74) u80 80) u110 110)⟩,⟨(R u32 Z1581 32),Z6788,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u50 Z2746 50),(R (R (R Z7227 u74 74) u85 85) u89 89),(R u50 Z2746 50),(R u50 Z2746 50)⟩,⟨Z3704,Z7558,Z3704,Z3704⟩⟩,⟨⟨Z1023,Z4746,Z1023,Z1023⟩,⟨Z1871,Z6952,Z1871,Z1871⟩,⟨Z2979,Z7305,Z2979,Z2979⟩,⟨Z3988,(R Z7650 u85 85),Z3988,Z3988⟩⟩⟩,⟨⟨⟨Z293,Z4216,Z7763,Z293⟩,⟨Z1250,Z5239,Z1250,Z1250⟩,⟨Z2154,Z7085,Z2154,Z2154⟩,⟨Z3248,Z7406,Z3248,Z3248⟩⟩,⟨⟨Z522,Z4426,Z522,Z522⟩,⟨(R u96 Z1457 96),Z6609,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u48 Z2362 48),(R Z7175 u74 74),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3522,Z7496,Z3522,Z3522⟩⟩,⟨⟨Z767,Z4618,Z767,Z767⟩,⟨(R u32 Z1632 32),(R Z6828 u85 85),(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R Z2786 u114 114),(R (R Z7245 u74 74) u89 89),(R Z2786 u114 114),(R Z2786 u114 114)⟩,⟨Z3763,(R Z7580 u89 89),Z3763,Z3763⟩⟩,⟨⟨Z1095,Z4777,Z1095,Z1095⟩,⟨Z1931,(R Z6984 u89 89),Z1931,Z1931⟩,⟨(R (R Z3023 u51 51) u57 57),Z7322,(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩,⟨Z4046,(R Z7672 u85 85),Z4046,Z4046⟩⟩⟩⟩,⟨⟨⟨⟨Z158,Z4090,(R Z7702 u89 89),Z158⟩,⟨(R Z1146 u85 85),Z4921,(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨Z1990,Z7031,Z1990,Z1990⟩,⟨Z3105,(R Z7345 u89 89),Z3105,Z3105⟩⟩,⟨⟨Z335,Z4274,Z7801,Z335⟩,⟨(R (R Z1357 u74 74) u89 89),Z6029,(R (R Z1357 u74 74) u89 89),(R (R Z1357 u74 74) u89 89)⟩,⟨(R u111 Z2228 111),(R Z7110 u85 85),(R u111 Z2228 111),(R u111 Z2228 111)⟩,⟨Z3339,(R Z7430 u85 85),Z3339,Z3339⟩⟩,⟨⟨(R (R (R Z614 u74 74) u80 80) u108 108),Z4478,(R (R (R Z614 u74 74) u80 80) u108 108),(R (R (R Z614 u74 74) u80 80) u108 108)⟩,⟨(R u32 Z1522 32),(R Z6749 u74 74),(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u113 Z2517 113),(R Z7197 u74 74),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3619,(R Z7519 u89 89),Z3619,Z3619⟩⟩,⟨⟨(R Z932 u114 114),Z4668,(R Z932 u114 114),(R Z932 u114 114)⟩,⟨(R (R Z1734 u2 2) u33 33),Z6897,(R (R Z1734 u2 2) u33 33),(R (R Z1734 u2 2) u33 33)⟩,⟨(R Z2839 u115 115),(R Z7268 u74 74),(R Z2839 u115 115),(R Z2839 u115 115)⟩,⟨Z3862,Z7609,Z3862,Z3862⟩⟩⟩,⟨⟨⟨(R Z189 u67 67),Z4130,(R Z7725 u89 89),(R Z189 u67 67)⟩,⟨Z1192,Z4994,Z1192,Z1192⟩,⟨(R Z2026 u104 104),Z7053,(R Z2026 u104 104),(R Z2026 u104 104)⟩,⟨Z3141,Z7367,Z3141,Z3141⟩⟩,⟨⟨Z382,Z4334,Z382,Z382⟩,⟨Z1404,(R Z6221 u74 74),Z1404,Z1404⟩,⟨(R u48 Z2261 48),Z7129,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3397,Z7450,Z3397,Z3397⟩⟩,⟨⟨Z654,Z4526,Z654,Z654⟩,⟨(R u96 Z1560 96),Z6766,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u116 (R (R Z2675 u114 114) u115 115) 116),(R Z7214 u74 74),(R u116 (R (R Z2675 u114 114) u115 115) 116),(R u116 (R (R Z2675 u114 114) u115 115) 116)⟩,⟨Z3665,Z7537,Z3665,Z3665⟩⟩,⟨⟨Z992,Z4726,Z992,Z992⟩,⟨(R (R Z1815 u67 67) u115 115),(R Z6916 u74 74),(R (R Z1815 u67 67) u115 115),(R (R Z1815 u67 67) u115 115)⟩,⟨(R Z2942 u89 89),(R Z7290 u74 74),(R Z2942 u89 89),(R Z2942 u89 89)⟩,⟨Z3882,(R (R Z7636 u85 85) u89 89),Z3882,Z3882⟩⟩⟩,⟨⟨⟨(R (R Z270 u2 2) u5 5),Z4186,Z7745,(R (R Z270 u2 2) u5 5)⟩,⟨(R u32 Z1219 32),Z5176,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2121,(R Z7071 u89 89),Z2121,Z2121⟩,⟨Z3202,Z7393,Z3202,Z3202⟩⟩,⟨⟨(R u9 (R u1 Z424 1) 9),Z4394,(R u9 (R u1 Z424 1) 9),(R u9 (R u1 Z424 1) 9)⟩,⟨(R u32 Z1426 32),Z6429,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2338,Z7155,Z2338,Z2338⟩,⟨Z3500,Z7479,Z3500,Z3500⟩⟩,⟨⟨Z724,Z4572,Z724,Z724⟩,⟨(R u96 Z1601 96),Z6803,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨Z2750,(R (R Z7231 u74 74) u85 85),Z2750,Z2750⟩,⟨Z3721,Z7562,Z3721,Z3721⟩⟩,⟨⟨(R u116 Z1028 116),Z4752,(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨(R (R (R Z1896 u5 5) u33 33) u53 53),(R Z6960 u89 89),(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R (R Z1896 u5 5) u33 33) u53 53)⟩,⟨Z2991,(R Z7309 u89 89),Z2991,Z2991⟩,⟨Z4002,(R Z7656 u85 85),Z4002,Z4002⟩⟩⟩,⟨⟨⟨Z297,Z4226,Z7773,Z297⟩,⟨(R (R Z1276 u17 17) u57 57),Z5256,(R (R Z1276 u17 17) u57 57),(R (R Z1276 u17 17) u57 57)⟩,⟨Z2170,Z7090,Z2170,Z2170⟩,⟨Z3252,Z7410,Z3252,Z3252⟩⟩,⟨⟨Z531,Z4442,Z531,Z531⟩,⟨Z1477,Z6715,Z1477,Z1477⟩,⟨(R u112 (R u111 Z2429 111) 112),(R Z7179 u74 74),(R u112 (R u111 Z2429 111) 112),(R u112 (R u111 Z2429 111) 112)⟩,⟨Z3543,Z7500,Z3543,Z3543⟩⟩,⟨⟨(R Z771 u80 80),Z4628,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u32 Z1639 32),(R Z6832 u89 89),(R u32 Z1639 32),(R u32 Z1639 32)⟩,⟨Z2797,(R Z7249 u74 74),Z2797,Z2797⟩,⟨Z3822,(R Z7585 u89 89),Z3822,Z3822⟩⟩,⟨⟨Z1102,Z4800,Z1102,Z1102⟩,⟨Z1941,(R Z6989 u89 89),Z1941,Z1941⟩,⟨Z3032,Z7327,Z3032,Z3032⟩,⟨Z4056,(R Z7682 u85 85),Z4056,Z4056⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z29 65),Z4066,(R Z7689 u89 89),(R u65 Z29 65)⟩,⟨Z1133,Z4905,Z1133,Z1133⟩,⟨Z1960,Z6996,Z1960,Z1960⟩,⟨(R Z3049 u115 115),(R (R Z7332 u85 85) u89 89),(R Z3049 u115 115),(R Z3049 u115 115)⟩⟩,⟨⟨Z309,Z4236,Z7780,Z309⟩,⟨Z1314,Z5432,Z1314,Z1314⟩,⟨(R (R (R Z2188 u74 74) u108 108) u110 110),(R Z7096 u89 89),(R (R (R Z2188 u74 74) u108 108) u110 110),(R (R (R Z2188 u74 74) u108 108) u110 110)⟩,⟨(R Z3259 u128 128),Z7418,(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨(R (R Z559 u67 67) u73 73),Z4452,(R (R Z559 u67 67) u73 73),(R (R Z559 u67 67) u73 73)⟩,⟨Z1489,Z6734,Z1489,Z1489⟩,⟨(R u112 (R u111 Z2434 111) 112),(R Z7185 u74 74),(R u112 (R u111 Z2434 111) 112),(R u112 (R u111 Z2434 111) 112)⟩,⟨Z3575,(R Z7505 u85 85),Z3575,Z3575⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4642,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u96 Z1648 96),(R Z6838 u89 89),(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨Z2815,(R Z7255 u74 74),Z2815,Z2815⟩,⟨Z3828,Z7590,Z3828,Z3828⟩⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u3 3),Z4100,(R Z7708 u89 89),(R (R Z164 u2 2) u3 3)⟩,⟨Z1160,Z4927,Z1160,Z1160⟩,⟨(R Z2002 u47 47),(R (R Z7041 u74 74) u85 85),(R Z2002 u47 47),(R Z2002 u47 47)⟩,⟨(R (R Z3126 u53 53) u57 57),(R Z7351 u89 89),(R (R Z3126 u53 53) u57 57),(R (R Z3126 u53 53) u57 57)⟩⟩,⟨⟨(R Z347 u67 67),Z4294,Z7816,(R Z347 u67 67)⟩,⟨Z1371,(R Z6127 u89 89),Z1371,Z1371⟩,⟨(R u111 Z2233 111),(R Z7117 u85 85),(R u111 Z2233 111),(R u111 Z2233 111)⟩,⟨Z3372,(R Z7436 u89 89),Z3372,Z3372⟩⟩,⟨⟨Z622,Z4490,Z622,Z622⟩,⟨(R u32 Z1533 32),(R Z6754 u74 74),(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u50 (R u49 Z2527 49) 50),(R Z7202 u74 74),(R u50 (R u49 Z2527 49) 50),(R u50 (R u49 Z2527 49) 50)⟩,⟨Z3644,Z7524,Z3644,Z3644⟩⟩,⟨⟨(R (R Z957 u3 3) u17 17),Z4682,(R (R Z957 u3 3) u17 17),(R (R Z957 u3 3) u17 17)⟩,⟨(R Z1761 u114 114),(R Z6904 u74 74),(R Z1761 u114 114),(R Z1761 u114 114)⟩,⟨(R Z2866 u52 52),(R Z7274 u74 74),(R Z2866 u52 52),(R Z2866 u52 52)⟩,⟨Z3870,Z7616,Z3870,Z3870⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4150,(R Z7731 u89 89),(R u65 Z225 65)⟩,⟨(R Z1197 u85 85),Z5058,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R u48 Z2041 48),Z7058,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z3155,Z7374,Z3155,Z3155⟩⟩,⟨⟨(R (R Z403 u80 80) u104 104),Z4354,(R (R Z403 u80 80) u104 104),(R (R Z403 u80 80) u104 104)⟩,⟨(R Z1409 u89 89),Z6313,(R Z1409 u89 89),(R Z1409 u89 89)⟩,⟨Z2313,Z7138,Z2313,Z2313⟩,⟨Z3439,Z7456,Z3439,Z3439⟩⟩,⟨⟨(R Z669 u73 73),Z4538,(R Z669 u73 73),(R Z669 u73 73)⟩,⟨(R u32 Z1574 32),Z6775,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u113 Z2712 113),(R Z7219 u74 74),(R u113 Z2712 113),(R u113 Z2712 113)⟩,⟨Z3675,Z7544,Z3675,Z3675⟩⟩,⟨⟨(R Z1015 u52 52),Z4735,(R Z1015 u52 52),(R Z1015 u52 52)⟩,⟨(R Z1843 u52 52),(R Z6934 u85 85),(R Z1843 u52 52),(R Z1843 u52 52)⟩,⟨(R u50 Z2961 50),(R Z7296 u89 89),(R u50 Z2961 50),(R u50 Z2961 50)⟩,⟨Z3974,(R (R Z7642 u85 85) u89 89),Z3974,Z3974⟩⟩⟩,⟨⟨⟨Z282,Z4198,Z7751,Z282⟩,⟨(R u96 Z1236 96),Z5202,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R Z2135 u73 73),Z7078,(R Z2135 u73 73),(R Z2135 u73 73)⟩,⟨Z3211,Z7398,Z3211,Z3211⟩⟩,⟨⟨Z471,Z4404,Z471,Z471⟩,⟨(R u96 Z1444 96),(R Z6501 u89 89),(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u48 Z2349 48),Z7167,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3509,Z7485,Z3509,Z3509⟩⟩,⟨⟨(R Z748 u47 47),Z4592,(R Z748 u47 47),(R Z748 u47 47)⟩,⟨(R u96 Z1606 96),Z6815,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨Z2775,(R (R Z7237 u74 74) u85 85),Z2775,Z2775⟩,⟨Z3741,(R (R Z7567 u85 85) u89 89),Z3741,Z3741⟩⟩,⟨⟨(R u116 Z1035 116),Z4765,(R u116 Z1035 116),(R u116 Z1035 116)⟩,⟨Z1920,(R Z6973 u85 85),Z1920,Z1920⟩,⟨Z2999,Z7315,Z2999,Z2999⟩,⟨Z4020,(R Z7663 u85 85),Z4020,Z4020⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z4074,(R Z7694 u89 89),(R u65 Z64 65)⟩,⟨Z1139,Z4909,Z1139,Z1139⟩,⟨(R (R Z1974 u104 104) u110 110),Z7004,(R (R Z1974 u104 104) u110 110),(R (R Z1974 u104 104) u110 110)⟩,⟨Z3075,(R Z7336 u85 85),Z3075,Z3075⟩⟩,⟨⟨(R (R Z322 u3 3) u5 5),Z4248,Z7791,(R (R Z322 u3 3) u5 5)⟩,⟨Z1327,Z5560,Z1327,Z1327⟩,⟨Z2204,Z7100,Z2204,Z2204⟩,⟨(R u48 (R u32 Z3284 32) 48),Z7422,(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨(R (R Z564 u67 67) u73 73),Z4462,(R (R Z564 u67 67) u73 73),(R (R Z564 u67 67) u73 73)⟩,⟨(R (R Z1513 u85 85) u89 89),Z6739,(R (R Z1513 u85 85) u89 89),(R (R Z1513 u85 85) u89 89)⟩,⟨(R u111 Z2453 111),(R Z7189 u74 74),(R u111 Z2453 111),(R u111 Z2453 111)⟩,⟨Z3595,(R Z7511 u85 85),Z3595,Z3595⟩⟩,⟨⟨(R u50 Z896 50),Z4654,(R u50 Z896 50),(R u50 Z896 50)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6867,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2823,(R Z7260 u74 74),Z2823,Z2823⟩,⟨Z3832,Z7597,Z3832,Z3832⟩⟩⟩,⟨⟨⟨Z180,Z4110,(R Z7713 u89 89),Z180⟩,⟨Z1167,Z4935,Z1167,Z1167⟩,⟨(R u111 Z2017 111),(R Z7045 u74 74),(R u111 Z2017 111),(R u111 Z2017 111)⟩,⟨Z3132,Z7355,Z3132,Z3132⟩⟩,⟨⟨Z353,Z4310,Z7828,Z353⟩,⟨Z1376,(R Z6177 u74 74),Z1376,Z1376⟩,⟨(R u48 Z2243 48),(R Z7121 u89 89),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3384,(R Z7441 u89 89),Z3384,Z3384⟩⟩,⟨⟨Z634,Z4502,Z634,Z634⟩,⟨(R u96 Z1547 96),(R Z6759 u74 74),(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u50 (R u49 Z2531 49) 50),(R Z7206 u74 74),(R u50 (R u49 Z2531 49) 50),(R u50 (R u49 Z2531 49) 50)⟩,⟨Z3651,Z7529,Z3651,Z3651⟩⟩,⟨⟨Z967,Z4690,Z967,Z967⟩,⟨Z1770,(R Z6908 u74 74),Z1770,Z1770⟩,⟨(R (R Z2890 u104 104) u128 128),(R Z7283 u74 74),(R (R Z2890 u104 104) u128 128),(R (R Z2890 u104 104) u128 128)⟩,⟨Z3874,Z7628,Z3874,Z3874⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4162,Z7736,(R u65 Z238 65)⟩,⟨(R u32 Z1203 32),Z5065,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R u48 Z2050 48),Z7064,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z3179,Z7379,Z3179,Z3179⟩⟩,⟨⟨(R u9 (R u1 Z411 1) 9),Z4370,(R u9 (R u1 Z411 1) 9),(R u9 (R u1 Z411 1) 9)⟩,⟨Z1413,Z6365,Z1413,Z1413⟩,⟨(R Z2319 u47 47),Z7143,(R Z2319 u47 47),(R Z2319 u47 47)⟩,⟨Z3460,Z7466,Z3460,Z3460⟩⟩,⟨⟨Z695,Z4554,Z695,Z695⟩,⟨(R u32 Z1578 32),(R Z6781 u85 85),(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u113 Z2724 113),(R Z7224 u74 74),(R u113 Z2724 113),(R u113 Z2724 113)⟩,⟨Z3683,Z7549,Z3683,Z3683⟩⟩,⟨⟨(R u116 Z1019 116),Z4740,(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨(R u116 Z1854 116),Z6946,(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨Z2965,Z7300,Z2965,Z2965⟩,⟨Z3982,(R Z7647 u85 85),Z3982,Z3982⟩⟩⟩,⟨⟨⟨Z288,Z4210,Z7760,Z288⟩,⟨(R u96 Z1244 96),Z5235,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2146,Z7082,Z2146,Z2146⟩,⟨(R Z3234 u47 47),Z7402,(R Z3234 u47 47),(R Z3234 u47 47)⟩⟩,⟨⟨Z512,Z4416,Z512,Z512⟩,⟨(R u96 Z1451 96),(R Z6525 u89 89),(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u48 Z2359 48),Z7172,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3515,Z7491,Z3515,Z3515⟩⟩,⟨⟨Z764,Z4604,Z764,Z764⟩,⟨(R u32 Z1629 32),(R Z6819 u85 85),(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R Z2782 u114 114),(R (R Z7241 u74 74) u89 89),(R Z2782 u114 114),(R Z2782 u114 114)⟩,⟨Z3760,(R Z7577 u85 85),Z3760,Z3760⟩⟩,⟨⟨(R (R (R Z1065 u5 5) u17 17) u53 53),Z4770,(R (R (R Z1065 u5 5) u17 17) u53 53),(R (R (R Z1065 u5 5) u17 17) u53 53)⟩,⟨Z1928,(R Z6981 u85 85),Z1928,Z1928⟩,⟨Z3018,Z7319,Z3018,Z3018⟩,⟨Z4030,(R Z7668 u85 85),Z4030,Z4030⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z71 65),Z4084,(R Z7698 u89 89),(R u65 Z71 65)⟩,⟨(R Z1143 u85 85),Z4913,(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨Z1978,Z7017,Z1978,Z1978⟩,⟨(R u116 Z3087 116),(R Z7342 u85 85),(R u116 Z3087 116),(R u116 Z3087 116)⟩⟩,⟨⟨Z329,Z4262,Z7798,Z329⟩,⟨(R (R Z1354 u74 74) u89 89),Z5723,(R (R Z1354 u74 74) u89 89),(R (R Z1354 u74 74) u89 89)⟩,⟨(R Z2214 u47 47),Z7106,(R Z2214 u47 47),(R Z2214 u47 47)⟩,⟨Z3333,(R Z7426 u85 85),Z3333,Z3333⟩⟩,⟨⟨Z591,Z4470,Z591,Z591⟩,⟨Z1519,Z6745,Z1519,Z1519⟩,⟨(R u48 (R Z2471 u47 47) 48),(R Z7193 u74 74),(R u48 (R Z2471 u47 47) 48),(R u48 (R Z2471 u47 47) 48)⟩,⟨Z3616,(R Z7515 u89 89),Z3616,Z3616⟩⟩,⟨⟨Z923,Z4662,Z923,Z923⟩,⟨Z1712,(R Z6889 u85 85),Z1712,Z1712⟩,⟨(R Z2835 u115 115),(R Z7264 u74 74),(R Z2835 u115 115),(R Z2835 u115 115)⟩,⟨Z3859,Z7603,Z3859,Z3859⟩⟩⟩,⟨⟨⟨Z186,Z4122,(R Z7717 u89 89),Z186⟩,⟨Z1181,Z4979,Z1181,Z1181⟩,⟨(R u111 Z2021 111),(R Z7050 u74 74),(R u111 Z2021 111),(R u111 Z2021 111)⟩,⟨Z3137,Z7360,Z3137,Z3137⟩⟩,⟨⟨Z378,Z4324,Z378,Z378⟩,⟨Z1394,(R Z6193 u74 74),Z1394,Z1394⟩,⟨(R u48 Z2253 48),(R Z7126 u89 89),(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3392,Z7446,Z3392,Z3392⟩⟩,⟨⟨Z648,Z4514,Z648,Z648⟩,⟨(R u96 Z1557 96),(R Z6763 u74 74),(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u116 Z2672 116),(R Z7211 u74 74),(R u116 Z2672 116),(R u116 Z2672 116)⟩,⟨Z3660,Z7534,Z3660,Z3660⟩⟩,⟨⟨(R (R Z988 u67 67) u115 115),Z4714,(R (R Z988 u67 67) u115 115),(R (R Z988 u67 67) u115 115)⟩,⟨Z1796,(R Z6913 u74 74),Z1796,Z1796⟩,⟨(R u113 Z2930 113),(R Z7287 u74 74),(R u113 Z2930 113),(R u113 Z2930 113)⟩,⟨Z3879,(R (R Z7633 u85 85) u89 89),Z3879,Z3879⟩⟩⟩,⟨⟨⟨Z263,Z4172,Z7741,Z263⟩,⟨(R u32 Z1215 32),Z5107,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2110,Z7068,Z2110,Z2110⟩,⟨Z3184,Z7389,Z3184,Z3184⟩⟩,⟨⟨(R u9 (R u1 Z420 1) 9),Z4386,(R u9 (R u1 Z420 1) 9),(R u9 (R u1 Z420 1) 9)⟩,⟨(R u32 Z1420 32),Z6397,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u111 Z2335 111),Z7151,(R u111 Z2335 111),(R u111 Z2335 111)⟩,⟨Z3465,Z7471,Z3465,Z3465⟩⟩,⟨⟨(R (R (R Z720 u74 74) u80 80) u110 110),Z4562,(R (R (R Z720 u74 74) u80 80) u110 110),(R (R (R Z720 u74 74) u80 80) u110 110)⟩,⟨(R u32 Z1582 32),Z6792,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u50 Z2747 50),(R (R Z7228 u74 74) u85 85),(R u50 Z2747 50),(R u50 Z2747 50)⟩,⟨Z3707,Z7559,Z3707,Z3707⟩⟩,⟨⟨(R u116 Z1024 116),Z4747,(R u116 Z1024 116),(R u116 Z1024 116)⟩,⟨Z1873,Z6954,Z1873,Z1873⟩,⟨Z2984,Z7306,Z2984,Z2984⟩,⟨Z3990,(R Z7651 u85 85),Z3990,Z3990⟩⟩⟩,⟨⟨⟨Z294,Z4218,Z7766,Z294⟩,⟨Z1255,Z5241,Z1255,Z1255⟩,⟨Z2155,Z7086,Z2155,Z2155⟩,⟨(R u111 Z3249 111),Z7407,(R u111 Z3249 111),(R u111 Z3249 111)⟩⟩,⟨⟨(R u9 Z524 9),Z4430,(R u9 Z524 9),(R u9 Z524 9)⟩,⟨(R u96 Z1458 96),Z6613,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u48 Z2363 48),(R (R Z7176 u74 74) u85 85),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3524,Z7497,Z3524,Z3524⟩⟩,⟨⟨(R u111 Z768 111),Z4622,(R u111 Z768 111),(R u111 Z768 111)⟩,⟨(R u32 Z1633 32),(R Z6829 u89 89),(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨Z2787,(R (R Z7246 u74 74) u89 89),Z2787,Z2787⟩,⟨Z3782,(R Z7581 u89 89),Z3782,Z3782⟩⟩,⟨⟨Z1096,Z4778,Z1096,Z1096⟩,⟨Z1932,(R Z6985 u89 89),Z1932,Z1932⟩,⟨(R (R Z3025 u51 51) u57 57),Z7323,(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩,⟨Z4050,(R Z7678 u85 85),Z4050,Z4050⟩⟩⟩⟩,⟨⟨⟨⟨Z159,Z4092,(R Z7703 u89 89),Z159⟩,⟨Z1148,Z4922,Z1148,Z1148⟩,⟨Z1993,(R Z7037 u74 74),Z1993,Z1993⟩,⟨Z3108,(R Z7346 u89 89),Z3108,Z3108⟩⟩,⟨⟨Z336,Z4278,Z7809,Z336⟩,⟨(R (R Z1358 u74 74) u89 89),Z6045,(R (R Z1358 u74 74) u89 89),(R (R Z1358 u74 74) u89 89)⟩,⟨Z2229,(R Z7111 u85 85),Z2229,Z2229⟩,⟨Z3351,(R Z7431 u85 85),Z3351,Z3351⟩⟩,⟨⟨(R (R Z616 u80 80) u108 108),Z4482,(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,⟨(R u32 Z1523 32),(R Z6750 u74 74),(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u113 Z2518 113),(R Z7198 u74 74),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3620,(R Z7520 u89 89),Z3620,Z3620⟩⟩,⟨⟨(R Z933 u114 114),Z4670,(R Z933 u114 114),(R Z933 u114 114)⟩,⟨Z1749,Z6899,Z1749,Z1749⟩,⟨Z2840,(R Z7269 u74 74),Z2840,Z2840⟩,⟨Z3864,Z7611,Z3864,Z3864⟩⟩⟩,⟨⟨⟨(R Z190 u67 67),Z4134,(R Z7726 u89 89),(R Z190 u67 67)⟩,⟨Z1193,Z4996,Z1193,Z1193⟩,⟨(R u48 Z2032 48),Z7054,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z3147,Z7368,Z3147,Z3147⟩⟩,⟨⟨Z385,Z4338,Z385,Z385⟩,⟨Z1405,Z6237,Z1405,Z1405⟩,⟨Z2295,Z7130,Z2295,Z2295⟩,⟨Z3432,Z7451,Z3432,Z3432⟩⟩,⟨⟨Z658,Z4530,Z658,Z658⟩,⟨(R u96 Z1561 96),(R Z6767 u85 85),(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u116 (R (R Z2676 u114 114) u115 115) 116),(R (R Z7215 u74 74) u85 85),(R u116 (R (R Z2676 u114 114) u115 115) 116),(R u116 (R (R Z2676 u114 114) u115 115) 116)⟩,⟨Z3666,Z7539,Z3666,Z3666⟩⟩,⟨⟨Z997,Z4730,Z997,Z997⟩,⟨(R (R Z1817 u67 67) u115 115),Z6918,(R (R Z1817 u67 67) u115 115),(R (R Z1817 u67 67) u115 115)⟩,⟨Z2946,(R Z7291 u74 74),Z2946,Z2946⟩,⟨Z3883,(R (R Z7638 u85 85) u89 89),Z3883,Z3883⟩⟩⟩,⟨⟨⟨Z275,Z4190,Z7746,Z275⟩,⟨(R u32 Z1221 32),Z5194,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2130,Z7072,Z2130,Z2130⟩,⟨(R (R Z3205 u110 110) u128 128),Z7394,(R (R Z3205 u110 110) u128 128),(R (R Z3205 u110 110) u128 128)⟩⟩,⟨⟨(R u9 (R u1 Z426 1) 9),Z4396,(R u9 (R u1 Z426 1) 9),(R u9 (R u1 Z426 1) 9)⟩,⟨(R u32 Z1430 32),Z6433,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2339,Z7156,Z2339,Z2339⟩,⟨Z3501,Z7480,Z3501,Z3501⟩⟩,⟨⟨Z735,Z4574,Z735,Z735⟩,⟨(R u96 Z1602 96),Z6804,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u50 Z2753 50),(R (R Z7233 u74 74) u85 85),(R u50 Z2753 50),(R u50 Z2753 50)⟩,⟨Z3733,Z7563,Z3733,Z3733⟩⟩,⟨⟨Z1029,Z4754,Z1029,Z1029⟩,⟨(R (R (R Z1897 u5 5) u33 33) u53 53),Z6966,(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R (R Z1897 u5 5) u33 33) u53 53)⟩,⟨(R Z2993 u114 114),Z7310,(R Z2993 u114 114),(R Z2993 u114 114)⟩,⟨Z4006,(R Z7657 u85 85),Z4006,Z4006⟩⟩⟩,⟨⟨⟨Z298,Z4228,Z7775,Z298⟩,⟨Z1307,Z5266,Z1307,Z1307⟩,⟨(R (R Z2183 u108 108) u110 110),Z7091,(R (R Z2183 u108 108) u110 110),(R (R Z2183 u108 108) u110 110)⟩,⟨(R u111 Z3253 111),(R Z7412 u89 89),(R u111 Z3253 111),(R u111 Z3253 111)⟩⟩,⟨⟨Z544,Z4444,Z544,Z544⟩,⟨Z1483,(R Z6720 u89 89),Z1483,Z1483⟩,⟨(R u112 (R u111 Z2430 111) 112),(R Z7180 u74 74),(R u112 (R u111 Z2430 111) 112),(R u112 (R u111 Z2430 111) 112)⟩,⟨Z3559,(R (R Z7501 u85 85) u89 89),Z3559,Z3559⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4630,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u32 Z1642 32),(R Z6834 u89 89),(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨Z2807,(R Z7250 u74 74),Z2807,Z2807⟩,⟨Z3823,(R Z7586 u89 89),Z3823,Z3823⟩⟩,⟨⟨Z1103,Z4818,Z1103,Z1103⟩,⟨Z1945,(R Z6990 u89 89),Z1945,Z1945⟩,⟨Z3035,Z7328,Z3035,Z3035⟩,⟨Z4058,(R Z7684 u85 85),Z4058,Z4058⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41299 ok41299)
