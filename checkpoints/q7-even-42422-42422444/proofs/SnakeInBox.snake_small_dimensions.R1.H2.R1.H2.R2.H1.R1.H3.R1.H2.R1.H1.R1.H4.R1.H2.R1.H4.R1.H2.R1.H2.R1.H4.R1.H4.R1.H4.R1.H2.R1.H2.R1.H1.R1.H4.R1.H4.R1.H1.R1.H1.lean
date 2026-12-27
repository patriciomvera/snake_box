import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H4_R1_H1_R1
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
private def s23842 : Store4 := (node (node (node (node (node (node (lf 1106053) (lf 8855337961075482624028) (lf 1106053) (lf 1106053)) (node (lf 16174686381) (lf 1157540566109143108) (lf 16174686381) (lf 16174686381)) (node (lf 9003002018649834406084) (lf 1126010965704917012) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 16980549821)) (node (node (lf 6346382602072256233604) (lf 9372062977818008420398) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 12685107357) (lf 882780298318921736) (lf 12685107357) (lf 12685107357)) (node (lf 14832853149) (lf 882795691481792538) (lf 14832853149) (lf 14832853149)) (lf 3309863)) (node (node (lf 10551960982613844549658) (lf 9372062999808240975958) (lf 10551960982613844549658) (lf 10551960982613844549658)) (node (lf 118211393167559) (lf 7748524300655548481548) (lf 118211393167559) (lf 118211393167559)) (node (lf 197919609782312) (lf 9076680881059448520742) (lf 197919609782312) (lf 197919609782312)) (lf 3441009)) (node (node (lf 1342130966965354539) (lf 141298653020180) (lf 1342130966965354539) (lf 1342130966965354539)) (node (lf 1695823) (lf 9002893891570336563214) (lf 1695823) (lf 1695823)) (lf 66528440148023) (lf 6198808649475800924176))) (node (node (node (lf 13355786375) (lf 7822203205952626606120) (lf 13355786375) (lf 13355786375)) (node (lf 16443154597) (lf 1157560360539963508) (lf 16443154597) (lf 16443154597)) (node (lf 1108004270019068102) (lf 16778215450) (lf 1108004270019068102) (lf 1108004270019068102)) (lf 1056893)) (node (node (lf 113811198713999) (lf 8855337977568157040698) (lf 113811198713999) (lf 113811198713999)) (node (lf 12819325087) (lf 7453367386077380771848) (lf 12819325087) (lf 12819325087)) (node (lf 17114587355) (lf 1098971775351734298) (lf 17114587355) (lf 17114587355)) (lf 3547567)) (node (node (lf 160531650773029) (lf 10805641224) (lf 160531650773029) (lf 160531650773029)) (node (lf 119310502125765) (lf 891790796242714638) (lf 119310502125765) (lf 119310502125765)) (node (lf 16175128783) (lf 9076897056040585953322) (lf 16175128783) (lf 16175128783)) (lf 3506553)) (node (node (lf 11068316686594672508940) (lf 14093918290) (lf 11068316686594672508940) (lf 11068316686594672508940)) (node (lf 13893165199) (lf 213012) (lf 13893165199) (lf 13893165199)) (lf 1144050661371723958) (lf 7379400274593406222360))) (node (node (node (lf 110510650499205) (lf 7896107275837910876200) (lf 110510650499205) (lf 110510650499205)) (node (lf 8120639529) (lf 639585915622244360) (lf 8120639529) (lf 8120639529)) (node (lf 16711885013) (lf 135251071254566) (lf 16711885013) (lf 16711885013)) (lf 3383707)) (node (node (lf 114908697059465) (lf 8855365006862502707272) (lf 114908697059465) (lf 114908697059465)) (node (lf 1548449) (lf 909804095509004300) (lf 1548449) (lf 1548449)) (node (lf 2105565) (lf 1126015363751493658) (lf 2105565) (lf 2105565)) (lf 3293515)) (node (node (lf 100617059377319) (lf 1098955282677243916) (lf 100617059377319) (lf 100617059377319)) (node (lf 1486246156383649867) (lf 137448483930126) (lf 1486246156383649867) (lf 1486246156383649867)) (lf 1974449) (lf 3539327)) (node (node (lf 11611185293) (lf 134148203487258) (lf 11611185293) (lf 11611185293)) (node (lf 14027432137) (lf 115454224056340) (lf 14027432137) (lf 14027432137)) (lf 69827377979451) (lf 7896107267041817853976))) (node (node (node (lf 909820592747806859) (lf 9150566937645734903848) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 16845873339) (lf 1098953083653881864) (lf 16845873339) (lf 16845873339)) (node (lf 138003676356811) (lf 115462009143366) (lf 138003676356811) (lf 138003676356811)) (lf 3473689)) (node (node (lf 10330573028833030774792) (lf 9371900864724097204300) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 178125984563269) (lf 738667307118837772) (lf 178125984563269) (lf 178125984563269)) (node (lf 1876133) (lf 7453367401470543560740) (lf 1876133) (lf 1876133)) (lf 3490145)) (node (node (lf 92919941079177) (lf 1157536164438687758) (lf 92919941079177) (lf 92919941079177)) (node (lf 12249052440094493458444) (lf 9002749776382260445198) (lf 12249052440094493458444) (lf 12249052440094493458444)) (lf 13724936103172250681396) (lf 981897981551394894)) (node (node (lf 12819226791) (lf 1157518573862993958) (lf 12819226791) (lf 12819226791)) (node (lf 119860996235458) (lf 1125991174495322132) (lf 119860996235458) (lf 119860996235458)) (lf 139105067032763) (lf 8855148809891132719132)))) (node (node (node (node (lf 1597575) (lf 7896161312436369653788) (lf 1597575) (lf 1597575)) (node (lf 12550856885) (lf 1157536168196784198) (lf 12550856885) (lf 12550856885)) (node (lf 65426915254343) (lf 1108019656671526932) (lf 65426915254343) (lf 65426915254343)) (lf 69827243728959)) (node (node (lf 7527046286980775231620) (lf 9372026952319524274228) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 16980091061) (lf 1107960283042889736) (lf 16980091061) (lf 16980091061)) (node (lf 16980353229) (lf 1107975676205760538) (lf 16980353229) (lf 16980353229)) (lf 3244331)) (node (node (lf 999903581619609742) (lf 9372026973210245202010) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 8486430125394151096454) (lf 9002956940865608237068) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7181262891) (lf 9224281855247157641254) (lf 7181262891) (lf 7181262891)) (lf 3178869)) (node (node (lf 102815948431499) (lf 141301337702420) (lf 102815948431499) (lf 102815948431499)) (node (lf 12322848423588720590862) (lf 9002902898769591320590) (lf 12322848423588720590862) (lf 12322848423588720590862)) (lf 69826975031351) (lf 7822176171160722800656))) (node (node (node (lf 891803995215036551) (lf 8855256902879259574312) (lf 891803995215036551) (lf 891803995215036551)) (node (lf 1396149973103861798) (lf 76974940848136) (lf 1396149973103861798) (lf 1396149973103861798)) (node (lf 5973401685) (lf 108862657576996) (lf 5973401685) (lf 5973401685)) (lf 2105597)) (node (node (lf 7600770206283894702214) (lf 8855419042361449857082) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 17114325175) (lf 9002920909869565952008) (lf 17114325175) (lf 17114325175)) (node (lf 14967038111) (lf 945863679390810138) (lf 14967038111) (lf 14967038111)) (lf 3260741)) (node (node (lf 125906229469349) (lf 1157532865501102088) (lf 125906229469349) (lf 125906229469349)) (node (lf 114912455598217) (lf 1107963581577723918) (lf 114912455598217) (lf 114912455598217)) (node (lf 16174932143) (lf 9224281871739832057924) (lf 16174932143) (lf 16174932143)) (lf 3277179)) (node (node (lf 11879686315) (lf 17249026170) (lf 11879686315) (lf 11879686315)) (node (lf 5436465225) (lf 13153894420) (lf 5436465225) (lf 5436465225)) (lf 2039929) (lf 8855139800492854706200))) (node (node (node (lf 6198790635083801870468) (lf 8855364989270316662824) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 12416639129) (lf 7453124191697502322696) (lf 12416639129) (lf 12416639129)) (node (lf 16711884953) (lf 111062083518506) (lf 16711884953) (lf 16711884953)) (lf 3326217)) (node (node (lf 7674638256168252833928) (lf 9150539933640156676168) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 2105529) (lf 1125976880844013580) (lf 2105529) (lf 2105529)) (node (lf 1777825) (lf 7231871364596804927524) (lf 1777825) (lf 1777825)) (lf 3457359)) (node (node (lf 1035927981531660455) (lf 141296773791758) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 113813212455051) (lf 882783596853805070) (lf 113813212455051) (lf 113813212455051)) (lf 8255365235) (lf 900827139132686376)) (node (node (lf 25841409253391) (lf 137447141023770) (lf 25841409253391) (lf 25841409253391)) (node (lf 14027399313) (lf 747687700647411732) (lf 14027399313) (lf 14027399313)) (lf 68727732002875) (lf 8855364980474223640600))) (node (node (node (lf 1206988891270283277) (lf 9372026945722454507560) (lf 1206988891270283277) (lf 1206988891270283277)) (node (lf 138001528610987) (lf 91268592222216) (lf 138001528610987) (lf 138001528610987)) (node (lf 1126021967399051466) (lf 115462277578826) (lf 1126021967399051466) (lf 1126021967399051466)) (lf 3490077)) (node (node (lf 972878685320454280) (lf 9150666037728258162766) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 125907840344261) (lf 945832893064888332) (lf 125907840344261) (lf 125907840344261)) (node (lf 2023655) (lf 9002920925262728740900) (lf 2023655) (lf 2023655)) (lf 3195235)) (node (node (lf 101716168319113) (lf 1157540562485264398) (lf 101716168319113) (lf 101716168319113)) (node (lf 121509793849541) (lf 7305658328797149446158) (lf 121509793849541) (lf 121509793849541)) (lf 136905641074869) (lf 1144031966183538774)) (node (node (lf 3288719405) (lf 1157559255793827878) (lf 3288719405) (lf 3288719405)) (node (lf 46734814781461) (lf 1098971775351734292) (lf 46734814781461) (lf 46734814781461)) (lf 1144052860663316666) (lf 7822176177757792567324)))) (node (node (node (node (lf 11074084997) (lf 9298239962830412316700) (lf 11074084997) (lf 11074084997)) (node (lf 1523894) (lf 1157562556476244038) (lf 1523894) (lf 1523894)) (node (lf 135804250415315) (lf 11140382746) (lf 135804250415315) (lf 135804250415315)) (lf 17114816759)) (node (node (lf 43432789811215) (lf 9371846809433940754486) (lf 43432789811215) (lf 43432789811215)) (node (lf 4228341807) (lf 7305649318299359805448) (lf 4228341807) (lf 4228341807)) (node (lf 6376054863) (lf 891803990382395418) (lf 6376054863) (lf 6376054863)) (lf 3391789)) (node (node (lf 270361) (lf 9298276037806919712880) (lf 270361) (lf 270361)) (node (lf 48933166964805) (lf 9224470992137856385036) (lf 48933166964805) (lf 48933166964805)) (node (lf 16980517069) (lf 7453367404769078444074) (lf 16980517069) (lf 16980517069)) (lf 3162487)) (node (node (lf 102266125508746) (lf 2105370) (lf 102266125508746) (lf 102266125508746)) (node (lf 114912858267791) (lf 9076707889463073259534) (lf 114912858267791) (lf 114912858267791)) (lf 13798732086116386258998) (lf 9150485859658302554128))) (node (node (node (lf 40134926016521) (lf 7822257249148155150376) (lf 40134926016521) (lf 40134926016521)) (node (lf 16577454263) (lf 7231754255613330292744) (lf 16577454263) (lf 16577454263)) (node (lf 5973385241) (lf 135250937036836) (lf 5973385241) (lf 5973385241)) (lf 3252619)) (node (node (lf 7600842271574514024582) (lf 9150666026733141884986) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 9371806279240076607646) (lf 78074720927756) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 106390194915959185433296928) (lf 909835981346619418) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3211591)) (node (node (lf 1026915284316102788) (lf 10805673996) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 936859236700815496) (lf 91268994875406) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 139654084739278) (lf 9224471022924181962820) (lf 139654084739278) (lf 139654084739278)) (lf 3441021)) (node (node (lf 103915460059277) (lf 93467145748506) (lf 103915460059277) (lf 103915460059277)) (node (lf 5436448785) (lf 16375513108) (lf 5436448785) (lf 5436448785)) (lf 1153058410315284664) (lf 7600770210677578252312))) (node (node (node (lf 7379454317793767399558) (lf 9150539916047970631720) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 16711622837) (lf 9126969352) (lf 16711622837) (lf 16711622837)) (node (lf 67626072694811) (lf 137450362978346) (lf 67626072694811) (lf 67626072694811)) (lf 3293455)) (node (node (lf 1946361877) (lf 8855419050058031251528) (lf 1946361877) (lf 1946361877)) (node (lf 9445588753034933305504) (lf 93467883945996) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 942187) (lf 9076545771971115532324) (lf 942187) (lf 942187)) (lf 3424597)) (node (node (lf 1384489) (lf 738678859104550926) (lf 1384489) (lf 1384489)) (node (lf 981896882577490058) (lf 1098956382188814350) (lf 981896882577490058) (lf 981896882577490058)) (lf 66528306159701) (lf 963877534855512118)) (node (node (lf 11879702695) (lf 882795697723179044) (lf 11879702695) (lf 11879702695)) (node (lf 63227757764691) (lf 909817289648668692) (lf 63227757764691) (lf 63227757764691)) (lf 69827243630683) (lf 8855401009271242670104))) (node (node (node (lf 112709673787531) (lf 9372026947921477763116) (lf 112709673787531) (lf 112709673787531)) (node (lf 4094124061) (lf 111059801817096) (lf 4094124061) (lf 4094124061)) (node (lf 6241820749) (lf 134154512400466) (lf 6241820749) (lf 6241820749)) (lf 3195173)) (node (node (lf 15944730714125) (lf 9150548947436481200212) (lf 15944730714125) (lf 15944730714125)) (node (lf 8412634141899923931268) (lf 7231871351402665394188) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16577781927) (lf 9224480012531250675748) (lf 16577781927) (lf 16577781927)) (lf 3342691)) (node (node (lf 828755251310133384) (lf 1107974028549603342) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 13758980237) (lf 9224119712466432475150) (lf 13758980237) (lf 13758980237)) (lf 1135043461982748852) (lf 5829855753602429288464)) (node (node (lf 7583703081) (lf 1157533967294447658) (lf 7583703081) (lf 7583703081)) (node (lf 64327135043605) (lf 945863679390810132) (lf 64327135043605) (lf 64327135043605)) (lf 14020102025499227619420) (lf 9371729701549977747484)))) (node (node (node (node (lf 13221798021) (lf 9150503881753393463326) (lf 13221798021) (lf 13221798021)) (node (lf 12416622757) (lf 1157562556744679498) (lf 12416622757) (lf 12416622757)) (node (lf 135804116164807) (lf 13556596762) (lf 135804116164807) (lf 135804116164807)) (lf 17114783935)) (node (node (lf 1216014783430656015) (lf 9150666024534118629430) (lf 1216014783430656015) (lf 1216014783430656015)) (node (lf 8523341871) (lf 9076545756577952743432) (lf 8523341871) (lf 8523341871)) (node (lf 6375989279) (lf 1125991174495322138) (lf 6375989279) (lf 6375989279)) (lf 3359031)) (node (node (lf 1319065) (lf 1157502079175065608) (lf 1319065) (lf 1319065)) (node (lf 5436416069) (lf 738668406630416398) (lf 5436416069) (lf 5436416069)) (node (lf 131956697825452) (lf 7748542331546732412970) (lf 131956697825452) (lf 131956697825452)) (lf 3309943)) (node (node (lf 33538124898341) (lf 13154656324) (lf 33538124898341) (lf 33538124898341)) (node (lf 113813078204559) (lf 9224317870850037137422) (lf 113813078204559) (lf 113813078204559)) (lf 140204310323415) (lf 9372026932528314974224))) (node (node (node (lf 92918464454791) (lf 9297996775047603634216) (lf 92918464454791) (lf 92918464454791)) (node (lf 3825655833) (lf 9076428662987640897544) (lf 3825655833) (lf 3825655833)) (node (lf 14564384969) (lf 108862791794726) (lf 14564384969) (lf 14564384969)) (lf 3449251)) (node (node (lf 82209907429036952849072136) (lf 9372062984415078187066) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 1564849) (lf 76967558938636) (lf 1564849) (lf 1564849)) (node (lf 2105567) (lf 1126008766681628698) (lf 2105567) (lf 2105567)) (lf 3342663)) (node (node (lf 30239724216359) (lf 1157532865769537548) (lf 30239724216359) (lf 30239724216359)) (node (lf 1663051) (lf 111060204470286) (lf 1663051) (lf 1663051)) (node (lf 139653413453998) (lf 9224317903835385970762) (lf 139653413453998) (lf 139653413453998)) (lf 3359103)) (node (node (lf 11879686309) (lf 141300800765978) (lf 11879686309) (lf 11879686309)) (node (lf 14027448525) (lf 91262015455252) (lf 14027448525) (lf 14027448525)) (lf 2056315) (lf 7600842268271616311320))) (node (node (node (lf 13624254603) (lf 9150548923247225389096) (lf 13624254603) (lf 13624254603)) (node (lf 34638576050203) (lf 765686706262409224) (lf 34638576050203) (lf 34638576050203)) (node (lf 138003542139091) (lf 134153572876356) (lf 138003542139091) (lf 138003542139091)) (lf 3490065)) (node (node (lf 46731190542357) (lf 9372026963314640552008) (lf 46731190542357) (lf 46731190542357)) (node (lf 1728707) (lf 115458116829196) (lf 1728707) (lf 1728707)) (node (lf 1892547) (lf 9002776810074652622884) (lf 1892547) (lf 1892547)) (lf 3318163)) (node (node (lf 3825541157) (lf 882794047180668942) (lf 3825541157) (lf 3825541157)) (node (lf 51132458688581) (lf 6272631653468280750094) (lf 51132458688581) (lf 51132458688581)) (lf 68727597867061) (lf 963880284506996808)) (node (node (lf 11745452199) (lf 1157559255659610148) (lf 11745452199) (lf 11745452199)) (node (lf 12470512453668972429395) (lf 882796790993436692) (lf 12470512453668972429395) (lf 12470512453668972429395)) (lf 67627146502203) (lf 9372026936926361485336))) (node (node (node (lf 95117487743109) (lf 8855337970971087274030) (lf 95117487743109) (lf 95117487743109)) (node (lf 8389107757) (lf 137448081276936) (lf 8389107757) (lf 8389107757)) (node (lf 8389369885) (lf 137455329034356) (lf 8389369885) (lf 8389369885)) (lf 3326245)) (node (node (lf 103364831715468) (lf 9372081013107238862932) (lf 103364831715468) (lf 103364831715468)) (node (lf 47834058006599) (lf 7305793435686459179020) (lf 47834058006599) (lf 47834058006599)) (node (lf 7583899689) (lf 7305793449980110340134) (lf 7583899689) (lf 7583899689)) (lf 3309929)) (node (node (lf 32438747504683) (lf 1318932) (lf 32438747504683) (lf 32438747504683)) (node (lf 121509793800333) (lf 9002776797980024717326) (lf 121509793800333) (lf 121509793800333)) (lf 66528440377431) (lf 7600743184681767469072)) (node (node (lf 11879702673) (lf 1157560355573907498) (lf 11879702673) (lf 11879702673)) (node (lf 134704738771155) (lf 1126008766681628692) (lf 134704738771155) (lf 134704738771155)) (lf 14020102025498824769596) (lf 7822257242551085383708))))) (node (node (node (node (node (lf 1138821) (lf 9298059818845317169180) (lf 1138821) (lf 1138821)) (node (lf 11879653521) (lf 1157559257807093828) (lf 11879653521) (lf 11879653521)) (node (lf 1098999269854716114) (lf 1098993765584617492) (lf 1098999269854716114) (lf 1098999269854716114)) (lf 9445872513900345000124)) (node (node (lf 7526974222789667537028) (lf 9372080992216517935150) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 16980091067) (lf 891787497707880456) (lf 16980091067) (lf 16980091067)) (node (lf 14832804045) (lf 891802890870751258) (lf 14832804045) (lf 14832804045)) (lf 3326247)) (node (node (lf 10551960982613844549646) (lf 9372081014206750490710) (lf 10551960982613844549646) (lf 10551960982613844549646)) (node (lf 113812943986823) (lf 9002902897670079692812) (lf 113812943986823) (lf 113812943986823)) (node (lf 197920146653224) (lf 9224254833649393369126) (lf 197920146653224) (lf 197920146653224)) (lf 3457393)) (node (node (lf 1342130966965370923) (lf 141300398063636) (lf 1342130966965370923) (lf 1342130966965370923)) (node (lf 44535523139655) (lf 9076680867865308987406) (lf 44535523139655) (lf 44535523139655)) (lf 69826975260759) (lf 7379400270195359711248))) (node (node (node (lf 11208351879) (lf 9371729708147047514152) (lf 11208351879) (lf 11208351879)) (node (lf 134702859460773) (lf 1157562559563251828) (lf 134702859460773) (lf 134702859460773)) (node (lf 1108007568621101254) (lf 91270471270436) (lf 1108007568621101254) (lf 1108007568621101254)) (lf 1056889)) (node (node (lf 113811198697611) (lf 9150485882748046737466) (lf 113811198697611) (lf 113811198697611)) (node (lf 17114325179) (lf 7748515291257270468616) (lf 17114325179) (lf 17114325179)) (node (lf 14967070879) (lf 1107978974740693018) (lf 14967070879) (lf 14967070879)) (lf 3178821)) (node (node (lf 160532187643941) (lf 141296371187720) (lf 160532187643941) (lf 160532187643941)) (node (lf 110514274869385) (lf 909805195020632078) (lf 110514274869385) (lf 110514274869385)) (node (lf 16175128751) (lf 9224471008630530801706) (lf 16175128751) (lf 16175128751)) (lf 3187075)) (node (node (lf 11068316686594672459788) (lf 17248698450) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 14966972559) (lf 11006148628) (lf 14966972559) (lf 14966972559)) (lf 1144050661371592886) (lf 7600761203478323494936))) (node (node (node (lf 110512261111941) (lf 8855337967672552390696) (lf 110512261111941) (lf 110512261111941)) (node (lf 8120639513) (lf 6051171642093026263048) (lf 8120639513) (lf 8120639513)) (node (lf 14564368537) (lf 137450094542886) (lf 14564368537) (lf 14564368537)) (lf 3178761)) (node (node (lf 97316510998665) (lf 9150512912042392404040) (lf 97316510998665) (lf 97316510998665)) (node (lf 2105533) (lf 945832893064839180) (lf 2105533) (lf 2105533)) (node (lf 1810593) (lf 1108019656671526938) (lf 1810593) (lf 1810593)) (lf 3342667)) (node (node (lf 96218610196615) (lf 1157559254048997388) (lf 96218610196615) (lf 96218610196615)) (node (lf 1486246157188956235) (lf 738668406630465550) (lf 1486246157188956235) (lf 1486246157188956235)) (lf 7986913395) (lf 963877532842246168)) (node (node (lf 12684992653) (lf 134149076582426) (lf 12684992653) (lf 12684992653)) (node (lf 16174948557) (lf 134148203429908) (lf 16174948557) (lf 16174948557)) (lf 68727732068443) (lf 8855337958876459368472))) (node (node (node (lf 1155085) (lf 9298140890235679752232) (lf 1155085) (lf 1155085)) (node (lf 138001394393259) (lf 1125974681820758024) (lf 138001394393259) (lf 138001394393259)) (node (lf 138003407855819) (lf 134153707094086) (lf 138003407855819) (lf 138003407855819)) (lf 3490073)) (node (node (lf 84628054252200188107194376) (lf 9372026965513663807564) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 178126521434181) (lf 747674506507796492) (lf 178126521434181) (lf 178126521434181)) (node (lf 16443547845) (lf 9002893903664964468772) (lf 16443547845) (lf 16443547845)) (lf 3514795)) (node (node (lf 97318121824393) (lf 945833992576573454) (lf 97318121824393) (lf 97318121824393)) (node (lf 12249052440094493409292) (lf 9076536752677232869390) (lf 12249052440094493409292) (lf 12249052440094493409292)) (lf 13724918087124272185396) (lf 963886881576763476)) (node (node (lf 11745419407) (lf 1157532867514368038) (lf 11745419407) (lf 11745419407)) (node (lf 119861130453186) (lf 882798990016725012) (lf 119861130453186) (lf 119861130453186)) (lf 140204578660539) (lf 6715371533333206204444)))) (node (node (node (node (lf 1597579) (lf 9371900838335818137628) (lf 1597579) (lf 1597579)) (node (lf 12483739828) (lf 1157540566243360838) (lf 12483739828) (lf 12483739828)) (node (lf 65426781003847) (lf 1126034055449444372) (lf 65426781003847) (lf 65426781003847)) (lf 115457138711704186634616894)) (node (node (lf 7527046286980976582788) (lf 9372080995515052818484) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 12684992669) (lf 1125974681820807176) (lf 12684992669) (lf 12684992669)) (node (lf 14832738461) (lf 1125990074983677978) (lf 14832738461) (lf 14832738461)) (lf 3309867)) (node (node (lf 999903581619609742) (lf 9298276025712291807322) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 8486466154191170060422) (lf 9076743917160580661260) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16980517093) (lf 9076897053841562697766) (lf 16980517093) (lf 16980517093)) (lf 3277173)) (node (node (lf 102816082649227) (lf 141303619682324) (lf 102816082649227) (lf 102816082649227)) (node (lf 114912858300615) (lf 9224263827654508593166) (lf 114912858300615) (lf 114912858300615)) (lf 13798732086666477846614) (lf 7895963147455695224848))) (node (node (node (lf 1122313) (lf 9150404808059149271080) (lf 1122313) (lf 1122313)) (node (lf 12416639143) (lf 630578716367486984) (lf 12416639143) (lf 12416639143)) (node (lf 5973401673) (lf 111061680865316) (lf 5973401673) (lf 5973401673)) (lf 2105593)) (node (node (lf 7600842263877932630150) (lf 9150566947541339553850) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 12819226783) (lf 9076707886164538376200) (lf 12819226783) (lf 12819226783)) (node (lf 17114587343) (lf 1098986069003108378) (lf 17114587343) (lf 17114587343)) (lf 3293509)) (node (node (lf 125906229502117) (lf 1157533965012746248) (lf 125906229502117) (lf 125906229502117)) (node (lf 119310502109321) (lf 1125977980355641358) (lf 119310502109321) (lf 119310502109321)) (node (lf 17114652879) (lf 9002956971651933814852) (lf 17114652879) (lf 17114652879)) (lf 3375485)) (node (node (lf 103915460059301) (lf 141298250317850) (lf 103915460059301) (lf 103915460059301)) (node (lf 5436465169) (lf 13288128532) (lf 5436465169) (lf 5436465169)) (lf 8121147509) (lf 9297861658262689251352))) (node (node (node (lf 7379382255801213173892) (lf 9150512894450206359592) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 16711622839) (lf 7748272096877392019464) (lf 16711622839) (lf 16711622839)) (node (lf 1794139) (lf 115460130095146) (lf 1794139) (lf 1794139)) (lf 3178765)) (node (node (lf 221205) (lf 9298113886230101524552) (lf 221205) (lf 221205)) (node (lf 1450145) (lf 9395453964) (lf 1450145) (lf 1450145)) (node (lf 2105553) (lf 7305658340891777351716) (lf 2105553) (lf 2105553)) (lf 3277139)) (node (node (lf 1035923583082487942) (lf 10805690382) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 120410282221707) (lf 891790796242763790) (lf 120410282221707) (lf 120410282221707)) (lf 7986896979) (lf 963877533915988008)) (node (node (lf 11142112670088899674126) (lf 137447611514906) (lf 11142112670088899674126) (lf 11142112670088899674126)) (node (lf 16174948497) (lf 765702099425329172) (lf 16174948497) (lf 16174948497)) (lf 68727731871803) (lf 7896161310237346398232))) (node (node (node (lf 1207006483456327693) (lf 9298275998224501112872) (lf 1207006483456327693) (lf 1207006483456327693)) (node (lf 16845856939) (lf 93467615510536) (lf 16845856939) (lf 16845856939)) (node (lf 1126020867820241098) (lf 134153975529546) (lf 1126020867820241098) (lf 1126020867820241098)) (lf 3359007)) (node (node (lf 32437673631771) (lf 9372026966613175435342) (lf 32437673631771) (lf 32437673631771)) (node (lf 125908377247941) (lf 1098955282677186572) (lf 125908377247941) (lf 125908377247941)) (node (lf 1892551) (lf 9224281854147646013476) (lf 1892551) (lf 1892551)) (lf 3228003)) (node (node (lf 6789194545579406164104) (lf 1098956382188871694) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 13758980293) (lf 7453232281387094294542) (lf 13758980293) (lf 13758980293)) (lf 139104664461493) (lf 1144046259834699888)) (node (node (lf 7583703087) (lf 1157560355305472038) (lf 7583703087) (lf 7583703087)) (node (lf 64327135158293) (lf 1107978974740693012) (lf 64327135158293) (lf 64327135158293)) (lf 138555311210682) (lf 7895963154052764991516)))) (node (node (node (node (lf 13221568645) (lf 9372026939125384740892) (lf 13221568645) (lf 13221568645)) (node (lf 1482805) (lf 1157540566511796298) (lf 1482805) (lf 1482805)) (node (lf 135804250415303) (lf 11408850970) (lf 135804250415303) (lf 135804250415303)) (lf 140204578889919)) (node (node (lf 43433863553039) (lf 9150539923744552026166) (lf 43433863553039) (lf 43433863553039)) (node (lf 4228309039) (lf 7231871349203642138632) (lf 4228309039) (lf 4228309039)) (node (lf 8523604055) (lf 945847186716147738) (lf 8523604055) (lf 8523604055)) (lf 3506477)) (node (node (lf 270353) (lf 9372063014101892137072) (lf 270353) (lf 270353)) (node (lf 4899528773) (lf 9224479999337111142412) (lf 4899528773) (lf 4899528773)) (node (lf 16174915757) (lf 9002893906963499352106) (lf 16174915757) (lf 16174915757)) (lf 3211639)) (node (node (lf 102266259726474) (lf 11007172644) (lf 102266259726474) (lf 102266259726474)) (node (lf 14027448463) (lf 9224281842053018107918) (lf 14027448463) (lf 14027448463)) (lf 140204444672215) (lf 7822347307946563190800))) (node (node (node (lf 40134926082057) (lf 8043618178033072422952) (lf 40134926082057) (lf 40134926082057)) (node (lf 16577388711) (lf 7305541231908302716936) (lf 16577388711) (lf 16577388711)) (node (lf 8120901705) (lf 137449960325156) (lf 8120901705) (lf 8120901705)) (lf 3318163)) (node (node (lf 1187857) (lf 9298239979323086733370) (lf 1187857) (lf 1187857)) (node (lf 96718788214909369626001440) (lf 9076437672385918910476) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 1827037) (lf 945864778902454298) (lf 1827037) (lf 1827037)) (lf 3227975)) (node (node (lf 1026919682362613892) (lf 738678858970333196) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 972888033719779464) (lf 93468018163726) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 139654084739246) (lf 9224480030123436720196) (lf 139654084739246) (lf 139654084739246)) (lf 3473789)) (node (node (lf 12684992683) (lf 141298653020186) (lf 12684992683) (lf 12684992683)) (node (lf 7583965257) (lf 16509747220) (lf 7583965257) (lf 7583965257)) (lf 9445854497302812229816) (lf 7379454317788934766616))) (node (node (node (lf 7379454317793767399556) (lf 9298113868637915480104) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 16711622825) (lf 74768535683080) (lf 16711622825) (lf 16711622825)) (node (lf 67626072629275) (lf 108864805060676) (lf 67626072629275) (lf 67626072629275)) (lf 3408145)) (node (node (lf 5704458261) (lf 9150566955237920948296) (lf 5704458261) (lf 5704458261)) (node (lf 1614019) (lf 107761535320076) (lf 1614019) (lf 1614019)) (node (lf 23757471850) (lf 7231889378995314442276) (lf 23757471850) (lf 23757471850)) (lf 3424599)) (node (node (lf 22542605918217) (lf 747686058359308302) (lf 22542605918217) (lf 22542605918217)) (node (lf 981897982089117834) (lf 1107963581577773070) (lf 981897982089117834) (lf 981897982089117834)) (lf 66528306159669) (lf 1144021519950659638)) (node (node (lf 11879702671) (lf 1157532867380150308) (lf 11879702671) (lf 11879702671)) (node (lf 5839167571) (lf 945846087204503572) (lf 5839167571) (lf 5839167571)) (lf 69827243630651) (lf 9298122867041077215256))) (node (node (node (lf 95118293049483) (lf 9372080991117006307372) (lf 95118293049483) (lf 95118293049483)) (node (lf 8389107771) (lf 115457848393736) (lf 8389107771) (lf 8389107771)) (node (lf 8389369941) (lf 135254024044626) (lf 8389369941) (lf 8389369941)) (lf 3227941)) (node (node (lf 85837127663781805736280084) (lf 9150666041026793046100) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 8412670170696942895236) (lf 7453232280287582666764) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15503777959) (lf 7231889380094826070054) (lf 15503777959) (lf 15503777959)) (lf 3178857)) (node (node (lf 828759099802173576) (lf 1157560353694859278) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 14027432133) (lf 7305676343195658960910) (lf 14027432133) (lf 14027432133)) (lf 1117027413064843444) (lf 6198790635077291409424)) (node (node (lf 7583703057) (lf 1157536166317735978) (lf 7583703057) (lf 7583703057)) (node (lf 102762974726248130400632852) (lf 1098986069003108372) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 14020102025499227619388) (lf 7379517370382741323804)))) (node (node (node (node (lf 882795696314450053) (lf 9372026940224896368670) (lf 882795696314450053) (lf 882795696314450053)) (node (lf 16443187381) (lf 1157559258746617938) (lf 16443187381) (lf 16443187381)) (node (lf 9076798002144061571270) (lf 14093533210) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 9445881521099733975230)) (node (node (lf 1216014783430770703) (lf 9372026953419035902006) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 8523341855) (lf 9224119709167897591816) (lf 8523341855) (lf 8523341855)) (node (lf 8523603999) (lf 882798990016725018) (lf 8523603999) (lf 8523603999)) (lf 3359035)) (node (node (lf 1319057) (lf 725157614459142152) (lf 1319057) (lf 1319057)) (node (lf 5973286981) (lf 747675606019375118) (lf 5973286981) (lf 5973286981)) (node (lf 138554572898476) (lf 9002920928561263624234) (lf 138554572898476) (lf 138554572898476)) (lf 3342711)) (node (node (lf 24741897609229) (lf 17248600134) (lf 24741897609229) (lf 24741897609229)) (node (lf 14966972619) (lf 9076897040647423164430) (lf 14966972619) (lf 14966972619)) (lf 140204310192311) (lf 9372080975723843518480))) (node (node (node (lf 110510650499207) (lf 9371783751342576058408) (lf 110510650499207) (lf 110510650499207)) (node (lf 8120639543) (lf 9224002615577585745928) (lf 8120639543) (lf 8120639543)) (node (lf 16711885015) (lf 111061815083046) (lf 16711885015) (lf 16711885015)) (lf 3482023)) (node (node (lf 82209907429036952849055752) (lf 9372080998813587701818) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 2105535) (lf 747674506507747340) (lf 2105535) (lf 2105535)) (node (lf 1826977) (lf 1107996566926999578) (lf 1826977) (lf 1826977)) (lf 3162443)) (node (node (lf 161631296618535) (lf 1157533965281181708) (lf 161631296618535) (lf 161631296618535)) (node (lf 58829174317131) (lf 115458251046926) (lf 58829174317131) (lf 58829174317131)) (node (lf 1974385) (lf 9076897073632771997770) (lf 1974385) (lf 1974385)) (lf 3383707)) (node (node (lf 11879686285) (lf 115454224113690) (lf 11879686285) (lf 11879686285)) (node (lf 14027448521) (lf 93461307146260) (lf 14027448521) (lf 14027448521)) (lf 69827377979507) (lf 7822239225953552613400))) (node (node (node (lf 11476787339) (lf 9298122875837170237480) (lf 11476787339) (lf 11476787339)) (node (lf 67623924883483) (lf 882780298318872584) (lf 67623924883483) (lf 67623924883483)) (node (lf 138003542139083) (lf 135253084520516) (lf 138003542139083) (lf 138003542139083)) (lf 3375385)) (node (node (lf 46732801155093) (lf 9298276015816687157320) (lf 46732801155093) (lf 46732801155093)) (node (lf 1613893) (lf 134149814779916) (lf 1613893) (lf 1613893)) (node (lf 15436906690) (lf 9076563786369625047076) (lf 15436906690) (lf 15436906690)) (lf 3408225)) (node (node (lf 2751766537) (lf 1157532865903755278) (lf 2751766537) (lf 2751766537)) (node (lf 42336231399437) (lf 7305649321597894688782) (lf 42336231399437) (lf 42336231399437)) (lf 66528305913909) (lf 981894683016511560)) (node (node (lf 12819226795) (lf 1157560355171254308) (lf 12819226795) (lf 12819226795)) (node (lf 120410953392339) (lf 891803990382395412) (lf 120410953392339) (lf 120410953392339)) (lf 114248065300118170422165562) (lf 9372080980121890029592))) (node (node (node (lf 112709673787525) (lf 9150548926545760272430) (lf 112709673787525) (lf 112709673787525)) (node (lf 8389107741) (lf 738665108095582216) (lf 8389107741) (lf 8389107741)) (node (lf 14832853205) (lf 137455463252086) (lf 14832853205) (lf 14832853205)) (lf 3162407)) (node (node (lf 120958896832669) (lf 9150566962934502342742) (lf 120958896832669) (lf 120958896832669)) (node (lf 179225630408775) (lf 7748515293456293724172) (lf 179225630408775) (lf 179225630408775)) (node (lf 8120770601) (lf 7453367402570055188518) (lf 8120770601) (lf 8120770601)) (lf 3342697)) (node (node (lf 58827026571307) (lf 2105364) (lf 58827026571307) (lf 58827026571307)) (node (lf 13758931085) (lf 9076563774274997141518) (lf 13758931085) (lf 13758931085)) (lf 66528440377399) (lf 7822104113566684741648)) (node (node (lf 16174686383) (lf 1157562554597195818) (lf 16174686383) (lf 16174686383)) (node (lf 121510330785989) (lf 945866977925742612) (lf 121510330785989) (lf 121510330785989)) (lf 16980599029) (lf 7600959364060951412764))))) (node (node (node (node (node (lf 1597573) (lf 9371846795140289593372) (lf 1597573) (lf 1597573)) (node (lf 16174686377) (lf 1157560357318737988) (lf 16174686377) (lf 16174686377)) (node (lf 1098999269854716100) (lf 1108000964973576212) (lf 1098999269854716100) (lf 1098999269854716100)) (lf 2089087)) (node (node (lf 7527046280383705464964) (lf 9371864822732938641460) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 12685058221) (lf 945830694041632776) (lf 12685058221) (lf 12685058221)) (node (lf 16980353237) (lf 945846087204503578) (lf 16980353237) (lf 16980353237)) (lf 3162411)) (node (node (lf 104464343359630) (lf 9150666044325327929434) (lf 104464343359630) (lf 104464343359630)) (node (lf 8486466157489772093634) (lf 9076689873965052117004) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 8255266891) (lf 9076689888258703278118) (lf 8255266891) (lf 8255266891)) (lf 3482023)) (node (node (lf 102816082665643) (lf 141300532297748) (lf 102816082665643) (lf 102816082665643)) (node (lf 52232104534087) (lf 7453376396575170412558) (lf 52232104534087) (lf 52232104534087)) (lf 69826975260727) (lf 7379454313390888255504))) (node (node (node (lf 13355835527) (lf 7379517376979811090472) (lf 13355835527) (lf 13355835527)) (node (lf 1098981675520925860) (lf 1157562559697469558) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 1108007568553951430) (lf 93469494558756) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 1056881)) (node (node (lf 113811198697607) (lf 9298059835337991585850) (lf 113811198697607) (lf 113811198697607)) (node (lf 12819292335) (lf 7453376393276635529224) (lf 12819292335) (lf 12819292335)) (node (lf 14967038159) (lf 1125993373518610458) (lf 14967038159) (lf 14967038159)) (lf 3195205)) (node (node (lf 160532187676709) (lf 1157515273314795528) (lf 160532187676709) (lf 160532187676709)) (node (lf 114912455614601) (lf 945833992576466958) (lf 114912455614601) (lf 114912455614601)) (node (lf 17114734799) (lf 9224480015829785559082) (lf 17114734799) (lf 17114734799)) (lf 3219847)) (node (node (lf 97318390292645) (lf 17248977012) (lf 97318390292645) (lf 97318390292645)) (node (lf 8191291231262545068174) (lf 11140382740) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 1117028512710705334) (lf 7822122132363240767512))) (node (node (node (lf 110512261177481) (lf 9298059825442386935848) (lf 110512261177481) (lf 110512261177481)) (node (lf 12416639157) (lf 6124958618387998687240) (lf 12416639157) (lf 12416639157)) (node (lf 16711885001) (lf 107763548586026) (lf 16711885001) (lf 16711885001)) (lf 3211529)) (node (node (lf 7674638256168252850316) (lf 7896161336625625464904) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 1515697) (lf 1098955282677137420) (lf 1515697) (lf 1515697)) (node (lf 1777873) (lf 1126034055449444378) (lf 1777873) (lf 1777873)) (lf 3457357)) (node (node (lf 127004935774343) (lf 1157560353560641548) (lf 127004935774343) (lf 127004935774343)) (node (lf 1486246157188972619) (lf 747675606019424270) (lf 1486246157188972619) (lf 1486246157188972619)) (lf 8255348851) (lf 963877533110681628)) (node (node (lf 6936768500368374268044) (lf 141303619682330) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 14027432081) (lf 135247849275412) (lf 14027432081) (lf 14027432081)) (lf 68727732068411) (lf 9298059816646293913624))) (node (node (node (lf 24740957921293) (lf 9371927866530652176424) (lf 24740957921293) (lf 24740957921293)) (node (lf 12819325099) (lf 9127018504) (lf 12819325099) (lf 12819325099)) (node (lf 999920078253867210) (lf 135253218738246) (lf 999920078253867210) (lf 999920078253867210)) (lf 3375389)) (node (node (lf 101165808427144) (lf 9372062994310682837068) (lf 101165808427144) (lf 101165808427144)) (node (lf 178126521466949) (lf 882782497342177292) (lf 178126521466949) (lf 178126521466949)) (node (lf 16443547813) (lf 9076680879959936892964) (lf 16443547813) (lf 16443547813)) (lf 3539297)) (node (node (lf 101716168335497) (lf 945844441963970574) (lf 101716168335497) (lf 101716168335497)) (node (lf 114912724082885) (lf 9224110705267177717774) (lf 114912724082885) (lf 114912724082885)) (lf 139104933028021) (lf 981902379597906006)) (node (node (lf 7010555477762724118670) (lf 1157536166049300518) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 1744981) (lf 909820588183601172) (lf 1744981) (lf 1744981)) (lf 139654890217690) (lf 7379454319987958022172)))) (node (node (node (node (lf 106661890015364) (lf 8855401011470265925660) (lf 106661890015364) (lf 106661890015364)) (node (lf 1491124) (lf 1157559257941311558) (lf 1491124) (lf 1491124)) (node (lf 12618104422856315822162) (lf 1126035154961088532) (lf 12618104422856315822162) (lf 12618104422856315822162)) (lf 14093889002893577273406)) (node (node (lf 1171471) (lf 8855337975369133785142) (lf 1171471) (lf 1171471)) (node (lf 16980091053) (lf 6125057697579801018376) (lf 16980091053) (lf 16980091053)) (node (lf 6376087631) (lf 765703198936973338) (lf 6376087631) (lf 6376087631)) (lf 3326251)) (node (node (lf 270367) (lf 9372063002007264231514) (lf 270367) (lf 270367)) (node (lf 8486466157489704943750) (lf 9224317869750525509644) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16175112397) (lf 9224471006431507546150) (lf 16175112397) (lf 16175112397)) (lf 3309941)) (node (node (lf 102266259734699) (lf 141303753916436) (lf 102266259734699) (lf 102266259734699)) (node (lf 14027448523) (lf 7748542316153569624078) (lf 14027448523) (lf 14027448523)) (lf 13798732086666477846582) (lf 9297915697060171284496))) (node (node (node (lf 22541666230281) (lf 9371765736944066543656) (lf 22541666230281) (lf 22541666230281)) (node (lf 16577405111) (lf 6051162634893771505672) (lf 16577405111) (lf 16577405111)) (node (lf 5973385289) (lf 115459727441956) (lf 5973385289) (lf 5973385289)) (lf 2105585)) (node (node (lf 7600842271574581174410) (lf 9298140900131284402234) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 17114325167) (lf 9224281838754483224584) (lf 17114325167) (lf 17114325167)) (node (lf 14966972575) (lf 1107993268392067098) (lf 14966972575) (lf 14966972575)) (lf 3342661)) (node (node (lf 810742502202318980) (lf 1157536164036034568) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 972891882211819716) (lf 9529671694) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 17114652847) (lf 9224317900536851087428) (lf 17114652847) (lf 17114652847)) (lf 3391869)) (node (node (lf 95119232770189) (lf 141298384551962) (lf 95119232770189) (lf 95119232770189)) (node (lf 5436448841) (lf 13556596756) (lf 5436448841) (lf 5436448841)) (lf 113643749955258445950812216) (lf 9371648634557661675544))) (node (node (node (lf 7379454313395251101828) (lf 9298086847040151207976) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 12416622761) (lf 9002650693891923230728) (lf 12416622761) (lf 12416622761)) (node (lf 67626072694859) (lf 134151828045866) (lf 67626072694859) (lf 67626072694859)) (lf 3293453)) (node (node (lf 679957) (lf 8855401035659521736776) (lf 679957) (lf 679957)) (node (lf 2105521) (lf 90169349013516) (lf 2105521) (lf 2105521)) (node (lf 1712289) (lf 7453232293481722200100) (lf 1712289) (lf 1712289)) (lf 3293523)) (node (node (lf 1035927981128999046) (lf 17248141326) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 981897982156300482) (lf 909805195020681230) (lf 981897982156300482) (lf 981897982156300482)) (lf 8255332435) (lf 981891932425502760)) (node (node (lf 97318524510375) (lf 141304022384666) (lf 97318524510375) (lf 97318524510375)) (node (lf 1728595) (lf 882795691481792532) (lf 1728595) (lf 1728595)) (lf 69827243696219) (lf 8855392002071987912728))) (node (node (node (lf 1207006484530167821) (lf 9372062974519473537064) (lf 1207006484530167821) (lf 1207006484530167821)) (node (lf 1126004373065261226) (lf 107761266884616) (lf 1126004373065261226) (lf 1126004373065261226)) (node (lf 1126021967331868874) (lf 135253487173706) (lf 1126021967331868874) (lf 1126021967331868874)) (lf 3522847)) (node (node (lf 50029859676187) (lf 9372081009808703979598) (lf 50029859676187) (lf 50029859676187)) (node (lf 117111747289221) (lf 1107962482066145292) (lf 117111747289221) (lf 117111747289221)) (node (lf 1892519) (lf 9076897052742051069988) (lf 1892519) (lf 1892519)) (lf 3260771)) (node (node (lf 828759099802173604) (lf 1098966829294845966) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 112713566560397) (lf 7748380186566983991310) (lf 112713566560397) (lf 112713566560397)) (lf 139104664330421) (lf 1144052856904466556)) (node (node (lf 3288702993) (lf 1157562554328760358) (lf 3288702993) (lf 3288702993)) (node (lf 48933972254741) (lf 1125993373518610452) (lf 48933972254741) (lf 48933972254741)) (lf 139654822838458) (lf 9297915703657241051164)))) (node (node (node (node (lf 11074117765) (lf 9372080982320913285148) (lf 11074117765) (lf 11074117765)) (node (lf 64324987297813) (lf 1157559258209747018) (lf 64324987297813) (lf 64324987297813)) (node (lf 122609976631495) (lf 13153894426) (lf 122609976631495) (lf 122609976631495)) (lf 17114816735)) (node (node (lf 43433863667727) (lf 8855401025763917086774) (lf 43433863667727) (lf 43433863667727)) (node (lf 4228309023) (lf 7305658325498614562824) (lf 4228309023) (lf 4228309023)) (node (lf 6376054815) (lf 1098969576328445978) (lf 6376054815) (lf 6376054815)) (lf 3359023)) (node (node (lf 1319071) (lf 9372081028500401651824) (lf 1319071) (lf 1319071)) (node (lf 40136939708425) (lf 9529622542) (lf 40136939708425) (lf 40136939708425)) (node (lf 138554573095116) (lf 9224254835848416624682) (lf 138554573095116) (lf 138554573095116)) (lf 3252619)) (node (node (lf 1417261) (lf 17248337958) (lf 1417261) (lf 1417261)) (node (lf 122609439695047) (lf 9002956941965119864846) (lf 122609439695047) (lf 122609439695047)) (lf 136905775440055) (lf 7896161305839299887120))) (node (node (node (lf 1188989886728896521) (lf 8855274917277769089064) (lf 1188989886728896521) (lf 1188989886728896521)) (node (lf 135802505322663) (lf 7453115184498247565320) (lf 135802505322663) (lf 135802505322663)) (node (lf 8120901657) (lf 93469628776486) (lf 8120901657) (lf 8120901657)) (lf 3350935)) (node (node (lf 9346855575561) (lf 9372026955618059157562) (lf 9346855575561) (lf 9346855575561)) (node (lf 1564861) (lf 9224011624975863758860) (lf 1564861) (lf 1564861)) (node (lf 1827033) (lf 1098987168514752538) (lf 1827033) (lf 1827033)) (lf 3260743)) (node (node (lf 1026919682631049348) (lf 1157515273583230988) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 972891882211819656) (lf 107761669537806) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 131956832059566) (lf 9002920943954426413126) (lf 131956832059566) (lf 131956832059566)) (lf 3506557)) (node (node (lf 11611234445) (lf 141300398063642) (lf 11611234445) (lf 11611234445)) (node (lf 5436416017) (lf 16778215444) (lf 5436416017) (lf 5436416017)) (lf 1153058410315055288) (lf 8855193843688383250456))) (node (node (node (lf 9597722763) (lf 8043744278822639026216) (lf 9597722763) (lf 9597722763)) (node (lf 16711622809) (lf 738665108095533064) (lf 16711622809) (lf 16711622809)) (node (lf 104576584825608357357961242) (lf 111063828348996) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3440913)) (node (node (lf 5704687637) (lf 9150666034429723279432) (lf 5704687637) (lf 5704687637)) (node (lf 1630403) (lf 108861046964236) (lf 1630403) (lf 1630403)) (node (lf 1892581) (lf 7305676355290286866468) (lf 1892581) (lf 1892581)) (lf 3359067)) (node (node (lf 2751782949) (lf 1157516373229092878) (lf 2751782949) (lf 2751782949)) (node (lf 1679437) (lf 1125977980355690510) (lf 1679437) (lf 1679437)) (lf 64329148440629) (lf 981891933633462330)) (node (node (lf 105015105904807) (lf 1157533966891794468) (lf 105015105904807) (lf 105015105904807)) (node (lf 7718215763) (lf 1125990074983677972) (lf 7718215763) (lf 7718215763)) (lf 69827243499579) (lf 9371909843336049639448))) (node (node (node (lf 112710479093899) (lf 7896026214343152943150) (lf 112710479093899) (lf 112710479093899)) (node (lf 4094074925) (lf 134149546344456) (lf 4094074925) (lf 4094074925)) (node (lf 6241820701) (lf 137453047332946) (lf 6241820701) (lf 6241820701)) (lf 3260709)) (node (node (lf 85837127663781805736280076) (lf 9372026969911710318676) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 8412670172895966150788) (lf 9002758782482003574796) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 8121098313) (lf 7453250308979743342630) (lf 8121098313) (lf 8121098313)) (lf 3211625)) (node (node (lf 828759099802157192) (lf 1125988427059118094) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 114912724033677) (lf 7453250295785603809294) (lf 114912724033677) (lf 114912724033677)) (lf 1135041811574325428) (lf 6420151563962208682000)) (node (node (lf 11879702701) (lf 1157540564364312618) (lf 11879702701) (lf 11879702701)) (node (lf 102762974726248130400518164) (lf 1126007667169984532) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 114852675792889672658288700) (lf 7822239228152575868956)))) (node (node (node (node (lf 9597689991) (lf 9372080983420424912926) (lf 9597689991) (lf 9597689991)) (node (lf 12685058213) (lf 1157560358258262098) (lf 12685058213) (lf 12685058213)) (node (lf 999917878962176198) (lf 16375513114) (lf 999917878962176198) (lf 999917878962176198)) (lf 2105473)) (node (node (lf 96216999387271) (lf 9372062982216054931510) (lf 96216999387271) (lf 96216999387271)) (node (lf 12819325111) (lf 7453250292487068925960) (lf 12819325111) (lf 12819325111)) (node (lf 14967070935) (lf 891806189405683738) (lf 14967070935) (lf 14967070935)) (lf 3350935)) (node (node (lf 1351717) (lf 1157503178686709768) (lf 1351717) (lf 1351717)) (node (lf 4899512329) (lf 765690004797292558) (lf 4899512329) (lf 4899512329)) (node (lf 138553767592108) (lf 9076707904856236048426) (lf 138553767592108) (lf 138553767592108)) (lf 3424633)) (node (node (lf 33538124898317) (lf 17248632906) (lf 33538124898317) (lf 33538124898317)) (node (lf 13893197967) (lf 9224470993237368012814) (lf 13893197967) (lf 13893197967)) (lf 135805189939383) (lf 6198808653873847435288))) (node (node (node (lf 110512261111943) (lf 7600959370658021179432) (lf 110512261111943) (lf 110512261111943)) (node (lf 8120639541) (lf 639585915219591176) (lf 8120639541) (lf 8120639541)) (node (lf 14564384921) (lf 115459861659686) (lf 14564384921) (lf 14564384921)) (lf 3514795)) (node (node (lf 79724190736521) (lf 9298077857433082495048) (lf 79724190736521) (lf 79724190736521)) (node (lf 1548473) (lf 882782497342128140) (lf 1548473) (lf 1548473)) (node (lf 1810649) (lf 1098993765584617498) (lf 1810649) (lf 1810649)) (lf 3195211)) (node (node (lf 161631833489447) (lf 945832893064945676) (lf 161631833489447) (lf 161631833489447)) (node (lf 58829979623499) (lf 134149948997646) (lf 58829979623499) (lf 58829979623499)) (node (lf 1657395039200477232) (lf 9224471026222716846154) (lf 1657395039200477232) (lf 1657395039200477232)) (lf 3473791)) (node (node (lf 103915460010125) (lf 115457378631706) (lf 103915460010125) (lf 103915460010125)) (node (lf 16174948559) (lf 107756703137812) (lf 16174948559) (lf 16174948559)) (lf 69827377979499) (lf 7379535382582227583000))) (node (node (node (lf 13624270987) (lf 9371909852132142661672) (lf 13624270987) (lf 13624270987)) (node (lf 11585104751533025091610) (lf 909801896485748744) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 122610245066955) (lf 137452107808836) (lf 122610245066955) (lf 122610245066955)) (lf 3408153)) (node (node (lf 46732801187861) (lf 9372062992111659581512) (lf 46732801187861) (lf 46732801187861)) (node (lf 46734412161093) (lf 135249326424076) (lf 46734412161093) (lf 46734412161093)) (node (lf 2007269) (lf 9224137738959569895460) (lf 2007269) (lf 2007269)) (lf 3440993)) (node (node (lf 97318121824421) (lf 1157533965415399438) (lf 97318121824421) (lf 97318121824421)) (node (lf 44535388872717) (lf 7453223274187839537166) (lf 44535388872717) (lf 44535388872717)) (lf 68727329169461) (lf 963882483530252364)) (node (node (lf 11745452175) (lf 1157562554194542628) (lf 11745452175) (lf 11745452175)) (node (lf 981902380739748034) (lf 909818389160312852) (lf 981902380739748034) (lf 981902380739748034)) (lf 114248139087094465260372026) (lf 6198817663272125448220))) (node (node (node (lf 112711552868493) (lf 9371909855430677545006) (lf 112711552868493) (lf 112711552868493)) (node (lf 12685107381) (lf 747672307484540936) (lf 12685107381) (lf 12685107381)) (node (lf 14832853197) (lf 747687700647411738) (lf 14832853197) (lf 14832853197)) (lf 3211559)) (node (node (lf 990895282853224588) (lf 9150666042126304673878) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 179226167279687) (lf 9002893890470824935436) (lf 179226167279687) (lf 179226167279687)) (node (lf 197920146980936) (lf 7748515307749944885286) (lf 197920146980936) (lf 197920146980936)) (lf 3285391)) (node (node (lf 1342104577880981547) (lf 91270269943828) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 14832738445) (lf 9224137726864941989902) (lf 14832738445) (lf 14832738445)) (lf 69827109511255) (lf 7895891089861657165840)) (node (node (lf 11879686313) (lf 1157533969039278148) (lf 11879686313) (lf 11879686313)) (node (lf 134705007206611) (lf 1098989367538040852) (lf 134705007206611) (lf 134705007206611)) (lf 16980599005) (lf 7822320292945868685340))))) (node (node (node (node (node (lf 1138823) (lf 8855364982673246896156) (lf 1138823) (lf 1138823)) (node (lf 16174686353) (lf 1157562556342026308) (lf 16174686353) (lf 16174686353)) (node (lf 1761367) (lf 1126015363751493652) (lf 1761367) (lf 1761367)) (lf 69827243728991)) (node (node (lf 7527046286980976582794) (lf 9150539922645040398388) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 12685058205) (lf 1098953083653931016) (lf 12685058205) (lf 12685058205)) (node (lf 14832803997) (lf 1098968476816801818) (lf 14832803997) (lf 14832803997)) (lf 3195179)) (node (node (lf 122058542678175) (lf 9298239996915272777818) (lf 122058542678175) (lf 122058542678175)) (node (lf 7896134315035445444742) (lf 9224263826554996965388) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 8255266859) (lf 9002920926362240368678) (lf 8255266859) (lf 8255266859)) (lf 3506545)) (node (node (lf 96218878664843) (lf 141300800765972) (lf 96218878664843) (lf 96218878664843)) (node (lf 43435743043599) (lf 7748524301755060109326) (lf 43435743043599) (lf 43435743043599)) (lf 65428660084791) (lf 7600815242275805528080))) (node (node (node (lf 13356032135) (lf 7896026211044618059816) (lf 13356032135) (lf 13356032135)) (node (lf 1499191) (lf 630578715964833800) (lf 1499191) (lf 1499191)) (node (lf 1777753) (lf 107763145932836) (lf 1777753) (lf 1777753)) (lf 2105599)) (node (node (lf 6420178585566483398790) (lf 9371846811632964010042) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 12819292319) (lf 7748542312855034740744) (lf 12819292319) (lf 12819292319)) (node (lf 17114587351) (lf 891820483057057818) (lf 17114587351) (lf 17114587351)) (lf 3227973)) (node (node (lf 99517413531813) (lf 747672307484598280) (lf 99517413531813) (lf 99517413531813)) (node (lf 119310502125705) (lf 1098956382188765198) (lf 119310502125705) (lf 119310502125705)) (node (lf 17114734767) (lf 9224263857341322543172) (lf 17114734767) (lf 17114734767)) (lf 3244411)) (node (node (lf 97318390292621) (lf 17248993398) (lf 97318390292621) (lf 97318390292621)) (node (lf 5436465229) (lf 11408850964) (lf 5436465229) (lf 5436465229)) (lf 1144050110474928310) (lf 7895909108658213191704))) (node (node (node (lf 110512261243017) (lf 9371846801737359360040) (lf 110512261243017) (lf 110512261243017)) (node (lf 12416639145) (lf 6272532570977943535624) (lf 12416639145) (lf 12416639145)) (node (lf 14564270233) (lf 108863060230186) (lf 14564270233) (lf 14564270233)) (lf 3293449)) (node (node (lf 7674638256168252850312) (lf 8855392028460266979400) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 1515681) (lf 1107962482066096140) (lf 1515681) (lf 1515681)) (node (lf 2105561) (lf 1126035154961088538) (lf 2105561) (lf 2105561)) (lf 3490125)) (node (node (lf 819750800968704134) (lf 88520215658510) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 120410416455883) (lf 765690004797341710) (lf 120410416455883) (lf 120410416455883)) (lf 7852679251) (lf 963877533244899358)) (node (node (lf 1433647) (lf 141303753916442) (lf 1433647) (lf 1433647)) (node (lf 16174948553) (lf 137447140966420) (lf 16174948553) (lf 16174948553)) (lf 68727732002907) (lf 7896134288639582126104))) (node (node (node (lf 42333143965709) (lf 9298239969427482083368) (lf 42333143965709) (lf 42333143965709)) (node (lf 16845889723) (lf 90169080578056) (lf 16845889723) (lf 16845889723)) (node (lf 1126021967399051474) (lf 137452242026566) (lf 1126021967399051474) (lf 1126021967399051474)) (lf 3391773)) (node (node (lf 118759605141657) (lf 9372081008709192351820) (lf 118759605141657) (lf 118759605141657)) (node (lf 117111747322053) (lf 891789696731136012) (lf 117111747322053) (lf 117111747322053)) (node (lf 15369543845) (lf 9224254832549881741348) (lf 15369543845) (lf 15369543845)) (lf 3162467)) (node (node (lf 97318121808009) (lf 945833995731091470) (lf 97318121808009) (lf 97318121808009)) (node (lf 14027432139) (lf 6272640660667535507470) (lf 14027432139) (lf 14027432139)) (lf 136905641205941) (lf 1135024766928781398)) (node (node (lf 1450033) (lf 1157540564095877158) (lf 1450033) (lf 1450033)) (node (lf 64327135158341) (lf 945849385739436052) (lf 64327135158341) (lf 64327135158341)) (lf 139654890217658) (lf 7600815248872875294748)))) (node (node (node (node (lf 9463472261) (lf 9298122869240100470812) (lf 9463472261) (lf 9463472261)) (node (lf 1523892) (lf 1157560357452955718) (lf 1523892) (lf 1523892)) (node (lf 119311441748167) (lf 11006148634) (lf 119311441748167) (lf 119311441748167)) (lf 14093889002893308837950)) (node (node (lf 25840603766799) (lf 9150485880549023481910) (lf 25840603766799) (lf 25840603766799)) (node (lf 9298010295745849426076) (lf 7231862342004387381256) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 6376087583) (lf 882796790993436698) (lf 6376087583) (lf 6376087583)) (lf 3375405)) (node (node (lf 270365) (lf 9372081016405773746266) (lf 270365) (lf 270365)) (node (lf 1646665) (lf 9076897039547911536652) (lf 1646665) (lf 1646665)) (node (lf 16175112365) (lf 9224480013630762303526) (lf 16175112365) (lf 16175112365)) (lf 3342709)) (node (node (lf 95669055742090) (lf 1318938) (lf 95669055742090) (lf 95669055742090)) (node (lf 14027448519) (lf 9002920913168100835342) (lf 14027448519) (lf 14027448519)) (lf 13798705064518622036022) (lf 7822320286348798918672))) (node (node (node (lf 40133852274697) (lf 7379535391378320605224) (lf 40133852274697) (lf 40133852274697)) (node (lf 12819292327) (lf 6124949611188743929864) (lf 12819292327) (lf 12819292327)) (node (lf 8120901717) (lf 134151425392676) (lf 8120901717) (lf 8120901717)) (lf 3219847)) (node (node (lf 7600842271574581174406) (lf 9371927876426256826426) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 17114325151) (lf 9002956938666584981512) (lf 17114325151) (lf 17114325151)) (node (lf 17114587295) (lf 1126007667169984538) (lf 17114587295) (lf 17114587295)) (lf 3162439)) (node (node (lf 1026919682631073957) (lf 141296639574028) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 7969930299079227113608) (lf 90169483231246) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 15503843503) (lf 9076897070334237114436) (lf 15503843503) (lf 15503843503)) (lf 3416479)) (node (node (lf 11611234469) (lf 93461307203610) (lf 11611234469) (lf 11611234469)) (node (lf 7583965261) (lf 14093533204) (lf 7583965261) (lf 7583965261)) (lf 1153058410315284696) (lf 6420178589958019465240))) (node (node (node (lf 7379454317793297612932) (lf 7896161319033439420456) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 12416622745) (lf 9076437670186895654920) (lf 12416622745) (lf 12416622745)) (node (lf 50033349713947) (lf 135251339690026) (lf 50033349713947) (lf 50033349713947)) (lf 3244303)) (node (node (lf 679963) (lf 9150548940839411433544) (lf 679963) (lf 679963)) (node (lf 2105505) (lf 91268860657676) (lf 2105505) (lf 2105505)) (node (lf 9445732885817342951584) (lf 7748380198661611896868) (lf 9445732885817342951584) (lf 9445732885817342951584)) (lf 3391829)) (node (node (lf 1035927981531652230) (lf 141296773840910) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 927853687049044106) (lf 945833992576516110) (lf 927853687049044106) (lf 927853687049044106)) (lf 2007157) (lf 963877534318641198)) (node (node (lf 11879702699) (lf 1157518573728776228) (lf 11879702699) (lf 11879702699)) (node (lf 50033618231379) (lf 891802890870751252) (lf 50033618231379) (lf 50033618231379)) (lf 69827243696187) (lf 9371900836136794882072))) (node (node (node (lf 95117487743115) (lf 9372080988917983051816) (lf 95117487743115) (lf 95117487743115)) (node (lf 1548349) (lf 108860778528776) (lf 1548349) (lf 1548349)) (node (lf 1810525) (lf 137452510462026) (lf 1810525) (lf 1810525)) (lf 3178789)) (node (node (lf 3959676955) (lf 8855401042256591503444) (lf 3959676955) (lf 3959676955)) (node (lf 8412670172896167502018) (lf 1125976880844062732) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 16577781959) (lf 9224471005331995918372) (lf 16577781959) (lf 16577781959)) (lf 3309923)) (node (node (lf 792726454291169416) (lf 1157559254183215118) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 14832738507) (lf 9002758783581515202574) (lf 14832738507) (lf 14832738507)) (lf 1135043461982748884) (lf 5756068777307456864272)) (node (node (lf 3288670225) (lf 1157532867782803498) (lf 3288670225) (lf 3288670225)) (node (lf 64327672045637) (lf 909834881834975252) (lf 64327672045637) (lf 64327672045637)) (lf 2072701) (lf 7379481341585722294300)))) (node (node (node (node (lf 13221601413) (lf 9150485867354883948574) (lf 13221601413) (lf 13221601413)) (node (lf 11363716799950966136852) (lf 1157560357721391178) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 135804653068499) (lf 13288128538) (lf 135804653068499) (lf 135804653068499)) (lf 17114816703)) (node (node (lf 1215997190170869775) (lf 9150548930943806783542) (lf 1215997190170869775) (lf 1215997190170869775)) (node (lf 8523341879) (lf 7453232278088559411208) (lf 8523341879) (lf 8523341879)) (node (lf 8523604047) (lf 1107976775717404698) (lf 8523604047) (lf 8523604047)) (lf 3473717)) (node (node (lf 1319069) (lf 9372081032898448162936) (lf 1319069) (lf 1319069)) (node (lf 4899528713) (lf 78067070566414) (lf 4899528713) (lf 4899528713)) (node (lf 138554573095084) (lf 9076689890457726533674) (lf 138554573095084) (lf 138554573095084)) (lf 3277175)) (node (node (lf 26941055131685) (lf 17248370730) (lf 26941055131685) (lf 26941055131685)) (node (lf 13893198023) (lf 9076743918260092289038) (lf 13893198023) (lf 13893198023)) (lf 136905775308983) (lf 9298113855443775946768))) (node (node (node (lf 1188989886728962057) (lf 9150422822457658785832) (lf 1188989886728962057) (lf 1188989886728962057)) (node (lf 1107989974287311014) (lf 7748263089678137262088) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 14564384981) (lf 107763280150566) (lf 14564384981) (lf 14564384981)) (lf 3416479)) (node (node (lf 82209907429036952849072140) (lf 9298276008120105762874) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 1564857) (lf 9395404812) (lf 1564857) (lf 1564857)) (node (lf 1827025) (lf 1107994367903711258) (lf 1827025) (lf 1827025)) (lf 3293511)) (node (node (lf 1368103) (lf 882794047046451212) (lf 1368103) (lf 1368103)) (node (lf 972891882211803272) (lf 108861181181966) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 139654084542638) (lf 9076707920249398837318) (lf 139654084542638) (lf 139654084542638)) (lf 3539325)) (node (node (lf 97318390243469) (lf 141300532297754) (lf 97318390243469) (lf 97318390243469)) (node (lf 7583965201) (lf 90162369609748) (lf 7583965201) (lf 7583965201)) (lf 1153058410180837560) (lf 7379481339386699038744))) (node (node (node (lf 11476770955) (lf 8855401018067335692328) (lf 11476770955) (lf 11476770955)) (node (lf 1531963) (lf 747672307484491784) (lf 1531963) (lf 1531963)) (node (lf 121510733439179) (lf 115461874925636) (lf 121510733439179) (lf 121510733439179)) (lf 3457297)) (node (node (lf 29139004497941) (lf 9298239987019668127816) (lf 29139004497941) (lf 29139004497941)) (node (lf 1663171) (lf 111060070252556) (lf 1663171) (lf 1663171)) (node (lf 1876163) (lf 7453250307880231714852) (lf 1876163) (lf 1876163)) (lf 3473755)) (node (node (lf 2751782921) (lf 765700456868823054) (lf 2751782921) (lf 2751782921)) (node (lf 44535388921925) (lf 6125057700878335901710) (lf 44535388921925) (lf 44535388921925)) (lf 68727597867093) (lf 954873085252239432)) (node (node (lf 96218744414351) (lf 1157536165915082788) (lf 96218744414351) (lf 96218744414351)) (node (lf 7718264915) (lf 765703198936973332) (lf 7718264915) (lf 7718264915)) (lf 67627683373115) (lf 9298239960631389061144))) (node (node (node (lf 112711552835723) (lf 9150404811357684154414) (lf 112711552835723) (lf 112711552835723)) (node (lf 8389107765) (lf 135249057988616) (lf 8389107765) (lf 8389107765)) (node (lf 8389369933) (lf 135256305746036) (lf 8389369933) (lf 8389369933)) (lf 3309861)) (node (node (lf 85837127663781805736230924) (lf 9372062998708729348180) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1630279) (lf 9076545758776975998988) (lf 1630279) (lf 1630279)) (node (lf 8121098281) (lf 9076563787469136674854) (lf 8121098281) (lf 8121098281)) (lf 3260777)) (node (node (lf 1400875) (lf 1157562552718147598) (lf 1400875) (lf 1400875)) (node (lf 14027432077) (lf 7748398200965493506062) (lf 14027432077) (lf 14027432077)) (lf 2023543) (lf 7379382255796850196496)) (node (node (lf 11879702697) (lf 1157559256062263338) (lf 11879702697) (lf 11879702697)) (node (lf 119311307530437) (lf 909835981346619412) (lf 119311307530437) (lf 119311307530437)) (lf 14020102025499227422780) (lf 7379535384781250838556)))) (node (node (node (node (lf 11208302727) (lf 6715398561528040243240) (lf 11208302727) (lf 11208302727)) (node (lf 16443220149) (lf 1157562557281550418) (lf 16443220149) (lf 16443220149)) (node (lf 1108007568621101266) (lf 16509747226) (lf 1108007568621101266) (lf 1108007568621101266)) (lf 1056895)) (node (node (lf 113809185431687) (lf 9372080996614564446262) (lf 113809185431687) (lf 113809185431687)) (node (lf 12819325103) (lf 9224137723566407106568) (lf 12819325103) (lf 12819325103)) (node (lf 14967070927) (lf 945849385739436058) (lf 14967070927) (lf 14967070927)) (lf 3522881)) (node (node (lf 1315079681447624741) (lf 141296371138568) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 114912455614661) (lf 882783596853755918) (lf 114912455614661) (lf 114912455614661)) (node (lf 17114734823) (lf 9224317886243199926314) (lf 17114734823) (lf 17114734823)) (lf 3449251)) (node (node (lf 90671650296583557193433100) (lf 14093533217) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 14966972615) (lf 9224480000436622770190) (lf 14966972615) (lf 14966972615)) (lf 1144050661371723990) (lf 6420169582758764707864))) (node (node (node (lf 92918464454789) (lf 7822320299542938452008) (lf 92918464454789) (lf 92918464454789)) (node (lf 3825541145) (lf 78074452492296) (lf 3825541145) (lf 3825541145)) (node (lf 14564368585) (lf 134151559610406) (lf 14564368585) (lf 14564368585)) (lf 3547567)) (node (node (lf 97316511015053) (lf 9371864833728054919240) (lf 97316511015053) (lf 97316511015053)) (node (lf 1548465) (lf 891789696731086860) (lf 1548465) (lf 1548465)) (node (lf 1810641) (lf 1108000964973576218) (lf 1810641) (lf 1810641)) (lf 3244363)) (node (node (lf 161631833538599) (lf 945832896219463692) (lf 161631833538599) (lf 161631833538599)) (node (lf 1486237360290627659) (lf 135249460641806) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 1974481) (lf 9224480033421971603530) (lf 1974481) (lf 1974481)) (lf 3506559)) (node (node (lf 12684992677) (lf 141301337702426) (lf 12684992677) (lf 12684992677)) (node (lf 14027448465) (lf 108856348983316) (lf 14027448465) (lf 14027448465)) (lf 69827377979483) (lf 7822320290746845429784))) (node (node (node (lf 13624500363) (lf 8855419032465845207080) (lf 13624500363) (lf 13624500363)) (node (lf 12685107371) (lf 945830694041583624) (lf 12685107371) (lf 12685107371)) (node (lf 138003676356819) (lf 111063962566726) (lf 138003676356819) (lf 138003676356819)) (lf 3424537)) (node (node (lf 10330573028833030774804) (lf 9372081006510169096264) (lf 10330573028833030774804) (lf 10330573028833030774804)) (node (lf 1459212463857270853) (lf 137448349712396) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 1876165) (lf 7305793448880598712356) (lf 1876165) (lf 1876165)) (lf 3473761)) (node (node (lf 101716168335525) (lf 909815644944941070) (lf 101716168335525) (lf 101716168335525)) (node (lf 51132458639373) (lf 7748371179367729233934) (lf 51132458639373) (lf 51132458639373)) (lf 13724936103172250681428) (lf 954876383787122766)) (node (node (lf 105015105872015) (lf 765703206922960934) (lf 105015105872015) (lf 105015105872015)) (node (lf 117661972979906) (lf 1107976775717404692) (lf 117661972979906) (lf 117661972979906)) (lf 140204713140443) (lf 7379409283991684235292))) (node (node (node (lf 112711552966797) (lf 9372026949020989390894) (lf 112711552966797) (lf 112711552966797)) (node (lf 12685107373) (lf 765686706262458376) (lf 12685107373) (lf 12685107373)) (node (lf 16980353243) (lf 765702099425329178) (lf 16980353243) (lf 16980353243)) (lf 3227943)) (node (node (lf 990895282853224588) (lf 9372026971011221946454) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 179226167328839) (lf 9076680866765797359628) (lf 179226167328839) (lf 179226167328839)) (node (lf 197920146980904) (lf 9002893904764476096550) (lf 197920146980904) (lf 197920146980904)) (lf 3375473)) (node (node (lf 1342130966160048171) (lf 141298384551956) (lf 1342130966160048171) (lf 1342130966160048171)) (node (lf 8117504253868195217548) (lf 7748515294555805351950) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 69827109511223) (lf 9297843639466133225488)) (node (node (lf 11879686289) (lf 1157536168062566468) (lf 11879686289) (lf 11879686289)) (node (lf 134704470319301) (lf 1107996566926999572) (lf 134704470319301) (lf 134704470319301)) (lf 16980598973) (lf 7896107269240841109532))))))
set_option maxRecDepth 524288 in
private def p23842 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x226c3a986290996131c27b84f5105a224402184dd0a2e14542b78dcd05ce0cb2380c4f309b5010e313862d113618ac44e84f5112213dc416875305920b0c108820d00861384112418981c6197c31c87010a79010e3168629059a0b2428b8515024e05d401e8043001a062403b895c9b9f1c7c3984dcd8c5618a416682c909b615c4279812702d9372e01e8043001926362d5898c9b930b846e3c4d30d46371639186e69b7b138428b4db1898e0b3c16480e69b5b13946c34d9b89d214c26c1c4eb061936061ad8d829ab7132c2638017001e0cda321c7230c851a0e3418db105f9354616682bb004e00940f249e18c5a18a428a49df8c4e12ac267430d85aa0c324e8c6270a65273e15d84b902111a4e258869307e91ebe1ef84648127024c04887ae8dc30b4c1dd849f139e1b842678347087e0bd249bc93712720b424e7c47b08fa0bd23dcc34707491ec63d8808f0f71207e2698d5102fd1b861dd86e1099d0bce16982f28dcb049c0ba46e186420e92367c2d506060032363c63f0dc90a664168299103d01fe08b848b00fe03f2349c6db0e5e1b3a23bc63d0dc212c21b1c4b50749068e23b81a306c61a4c37186c68e731cec39c49ab868e11924bfc4450b6925f64e989d105a124d6133822f042124ce0fe8285024e24d449982d092bb07f414281270389253e14281fd05a1039608c80e4924725f44bf82d0921f277c4f082d0917736040c048af89be136a082c11505420412456c4d31b3604ea41ac4eb09b520be27484da8cff19fc327c7150c9d1c9e16b83528d6f184427485a68d371cec34d460f84d6064a182c2d50609176630f860e8ba71c5439345a589d216922e4c4cb059e0b3403e80c48b8f18a431385c70b92174c2ec890e8c5f18b43158837105e13d441a45c78c52189c31788af0b8e22ea317c5d10b7a22b22c3c1370c5a18a431384c109720b3415d85e50bce112c12b826b0b0e14c42998381038e07941d0839d08ca0b6426d862f1246142450484df09c227fc6be86b6924727c426f84e113de273c35bc3131b5918ce36c86b68c5f265c0c1868b0c661b041a2899c8b0f18a431385e704d6095c26a84e909d625742c389b3138e253c317815102ae055449189ab0022361c09889c5032a358c37586318c62356a4a7c9c70c52189c2f3826b13661794316862b0996131c25c82cd058614244dc84630a2a145c6d28371137e106c19689b5038a102c1898d87119e16ac4e2462f89d2161c4e3895d0c52189c2f2862d1b7a26e423189bf0816253c343862f0cfa1ac409d8dbb05fd253e2c386290c4e36f44dc85e704d626cc12b862d1b7e253c1ce8537038e060a6dfc1c9030536f62c386290c4e179c13589b309aa095c2f2844b0c5a36f24c0cd631389161e2748587130136f66de862d0c4e1a1c345862f0c6619f4360813b068a36ee0e383810a6d2606065898c8b0f18a4313895d09aa179c12b862d0c56260429b81c71b8a36ec34386890c5e18c433e86b10dd604fc09d8dc70b0e13e448985851b7d161e4ae86290c4e179c12b84d50c5a260429b81c71b8a36ec343862f0d6219f409f86890c621bac17e85871b7f36fc2694dc78b0213ec17e4dbb8c5a18a46dd817c9b8b18a431385e704d6265a6e1c2131b8304ec0918dab9b1e19ea4c0c6290c4e179c1358dab1301365602a8d949b5736ac25c83810c52189c2f2844b0bce095c26a895d0982119426c8dc30c621a246e08dbf9b5636fa6e1c6b30dd60bec17f8313080e0f7c6df8d631b821a2c31986c1068a28541ff89fe9b8318b43148dbc9b7f142406589869b57033c6df468d8c5a18ac6d546358c6a1a326dfc6290c4e1794231895d09aa179c13582570c5a27d46df81c7039214dc1ce89689b7f27d431686290a2a145c6d28355032a28040be83130d1a0b8431a86ac92bb13ac4db86290c4e179c13584eb13e213a450784d504ae1794225895d1b7e14245048463019e282a6dfc1830d0e1a2431786310cfa1bac09d8d6302aa28346c389d492bb13ac26a862d0c52189c0e381c90a6e25741c0839d141214241a286c10c661a2c6dec1811b77065428b4db98a1236de1a28d81030536d631a86829b671a0c17f8db18c6a1ae26d7c011026136b617d813b0d6e1b6434048998c5a18ac27c84fb113136ae27c84fb11f936a60098d649b0b36142694da78e2a1afa33cc6350cf1369631686291b31368e0928da19b1e1a126cfc62d0c52367a366c6d90d991b2e37e86ca9b3f06bc28b4d9d89a6366e33e87250dd136661b585149b2f05540914d95802e00326c9c0db131536461ff856e9b1f1c8c337464b8e46192a6c6cd790685353e6a786be9b1702f400e8d8980aa02aa440c5891101361e3158629044215c26c2c6ef1afe0d126c1c3431adf35bc1704d818d1635fe36c86c09afb05544eb4d7b82aa274a6bcc6c109a618cc3774d7782aa27626bac055004a00326b9c3431ae30b946b7c6bb1adb1c8c3514d6b8c56189c20c859e9ad319f4113813e9303032c4c04d6780aa359600e800c9ac7150c2694d6189a60bfc6afc6e91abb1c943584d5b8d1206026acc4d31aa2060a6abc7150d11355637584d29aa7134c6a8c6891a9f1c543754d4d8d0e352e392867c9a9318b431381d90a65351e06789f4939f05544e74d458466350e27885a09a830b34164814102d9) (q (ReplayFast.packedGroup 6 0x18a4313862b122e168c120824310de011c3ed45a3864600ac07b854f0c52189c3158917007218742fa87db086a13dc43780450f3607cc1db86370b5a18e447382e711f203644c485a3130918e60878067020118de01c83b703e618a4313862b122e10d4087871d0e421c7c37186550cc602ec071806701b2239c17388f88beb18a4313862b122e00e402385e989ee21ba2d1c6290c4e131c25c85770816106c481448f913e168c247455790de13e446f40f789c603da247cdf1134d01d623c827b00e90ec6191804e8757137426d435385aa137441a42958c52189c2f3427785aa0e641a941ed8c52189c2f441a38c52189c26084b90bce11a2095c63f0cd904a6316862901e7137428b40ed807218ac31388b909ee20ea075c25b0301037e3168627007713ac29840398c5a189c26082cf058600e401d80fd1025027635182e480eb03cc334863d0e6a17e201ec62d0c52146a01dc6290c4e18b448a827b08f218ac489861d05920b0c01d86370e5a00f413b85f91112153c112403d89c2278431686270c522454315891304f600ec31b872d08f218742fc855711ea153c01e84c709820b9c202407380b6003201ec6270c5a25ec6f780731112035c01e40738252049c495406f80ba003201dc6290c4e18b448a827b021e00e431589130996131c16782cd0cba00ec4448db10fb210d412180e101be00ac06c80c911ea1e64016802f10d22364037811d024e21c4032833703da0b6c173812b0762068a037c2cd059205d201dc6270c5618b4489865d007600f66d887d8807708f4087843501ae037a01cc6290c4e18b448a862b1226018c6d887d9022210d4121803b11120274313862d00de00e43b5800d0c5218b4039403b8c4e18b416184c1059e01bc01c876b0076003407d881300b2153c01e881b00c601d40218209132203ac45a403b934a00ec0cf86270c5a00f440d8629122a18ac48984c709820b3c161855711ea100c07d8813052a03ac07688b5121208241ed80431bda23fa14ac5ab138d09e64c6898a833f18ac3138d44828708cc2d040f78c5618a46c840f58e3e197a037c01501e900f603780390c4e18b43b5800d002e00546d887d90c5224543158913098e130416482c301ee00f207ac2cd059203d207bcdad00de00e431686270ed60b34164800d01eb003c6ad81751bdd0276409847901ae03dc33380de80df0b3c702403b807218b4313876b013a003431686290c4e0b3c16682bb00ae015401d81e5139e21fc40d808f0f3201c4037851a813b0b341648015001e05ac6ad8dee807b101411288f51b26222201dc6290c4e18b448a84c109720b0c15d805700aa01644aa858704da11a44bb88b50b96242201cc6270c5a00f404e86270c5618b448984cb059e0b34063803b0072211a01ec6270c5a1e6407a8143007a23641da84b9003a0aec167810b1036007c01582cd059205b40cf81e510fe023c4a6419f823a189c3168db10fb204440318629122a05dc0d6887104f207b40cf80bb0d221cbc32942298c5a27420a1c0f50c5a0b34164814283df189c29840f58c4e18b43cc8db10fb221a407a8def005a132c2638335000e0004316862709720b3c15d86cf004a23ac48e810b0122206a07ac6270c5a1e6443481ef1b621f6401680010c56244c12184350222018c00e802100a603d4080c0bb0caa18e432f80e081eb189c31684cb098e12e41d883ab025623ac1d2836d065901d631486270c5a245413d8479021e187426084b9052a01d407a86650cd2190431e866b0e6a04042fa848f0b7211a44844075852a189c315862d122608ec314891504f611e430e84c1097203b448484690b72161c2fa82290e561cec34c407380ea01cc28d492980ba37a22acc62d0c4e13b40f1853281ef09ec07b42778ab209da0a2cdff12520c5c4fe414382e605140a189d0908f18b4313884709ea37e2423c62d0c4e211c46c4e07859a0b243724e0580aa273a701c73b0cd5373e6e786d09c03017c00647138e4a1c4a6ffc31d125137f610985709bf7016400647538ea60b8a6fcc4fb10d137de2728132908f13dc4234df58c52189c31589170c5a245426584c7066e37ce27a88de9be318ac3148627122e16044814def8c5a18ac313891310d213ec46c4ded8b02269a6c9c5591b2537ae6f082e09bcf0b946f0c7530245353e02d8d6491c7003c00648e19abe134a45fc6290c4e221613585e68e07134c6a7834082571c0c44282130c5218b428d81950c4e18ac47288e711c6132c26384c11bc2155c470812b13c2135426f84010b5613d445f832d1ad6281444d89da825718a4442862d0a3604ac4f04de1910a18a4316851b0c4e18ac47288e31bce04ac28a48858c5218b4313862b11ca239c47188851bc215646f384e113c137a6011800c9bcf18a4316851b032a27644f084df140613d427b8de585c2378e3a981209bc318ac31484dd0ae11c0e26e89e08ccf199c397865c8c7718ec381492b8c5a18a428b4929925224aa6efc62b0c5213742b74ddd8382145a494c3131251376e01c800c9bb30b34164816d02e6027e0088d64813b027404f85369baf0bf46eac2e31ba735b43574dd186fe146a6e6c453142509de13b85f8913b1cbc396489191220b9244dc2df11231ab433c8124905b36ac09e47538cee1aae36c86aa8087189c315889d0c5a) (ReplayFast.packedGroup 6 0x12e416182bb09da14dc4f281c70b0e09b42348a190b8e096c0c186870e4a35a4108461d830e014a2f4c31305c115b62b685ad89aa24aa2b6c195030e10d4284833909aa18b4314862709961304274848f0a6e01540e3817f0a2a1a2c344835506fe1b6438a86c10dd60d0c22585e50ada114c2278a25143e358c07b8a228adb27344e3844d1ac626fc07b89c4830f016c265805f09aa18b43148627097213ac1d28537030e145a21ac62d09aa18a428a843506d627cc1aa82cd05920b0c15d84ed09d2243c4fc89b30b0e27ec229850506861afc38a86eb1ac627dc07b8d468aaf134c6af82fa891f132c25c848e886b132c25c843500b20154247c05309d60e9221ac4d50c5a18a426584c1086a0dfc28a443580ba014c26a862d0c520d261a4851487971304263840505920b0c112862b130e285c4ff89d7142a08541f885ab110d014e3168627059a0aec29b853109da0792028c05300020142071c10f01b208fc071433383fe0312198c877110221ea197c3cb040e031a121c331098a0cca120c3b90f7107b61e0847d099d07ae1e480c4831307ac29e410b8ada121430140ff84f617da07ec249008d037626f82f08177137c17a4065887212941dd84ce808f10f4073403d8c4e18a401e8db10fb500f605d80650216007401e805b008e090431486270eda262c00680110c7102ee02382410c52189c16784c709820b0c202818901fe037201ec04700ca18a431384cb098e00f400e8025065d00f601e80bb00ca015407e41898176019402a86290c4e1db46b2810b808e37d205dc047001e0054247403d808e09043148627059a0b0c05d803d0022071431c887313b2250c0cd89f6807b13042658047007a0dfc032805d0176007407ec6290c4e1db4006403d8c5218b416682c3007902ee314862d059a0b0c05d803d807a071406fc4e10a2902ee265804700ca13041bf80bb0732037a05dc6270c52132c32040b98d0604f2023c6290c4e18ac48b876d0072132c26380bb008e13d427b88df10de372c19a40478176019404686290c4e18ac48b8039059e132c26384c10586015407e8815021e13d427b88df10de0cd4022802b0c7a011c3cd87db076e090c21a80b90cae1c1433080e301b2035c31f88f911160b9c093803c817718a4313862b122e00e405d8df28203075c0c940e9834607b206ec8f901b2205205dc3230592189c314862b122e00e427b886f00ca00943b682cf098e13041618d9501fa205407485570fb6036406b88f901ba222a032c6290c4e18ac48b8039059a0b240808065017613d427b88df10de0c8c0ba40bb8216040412086290c4e18ac48b80bb04f206222d1cde305c502ee085895b048225bc3148627098e130405d8968891f09043148627059e131c26082c9058608940748639080a222c3ed898b01b623e2085c5ad00ca040431486270c56245c01c82cf09720b3416482bb09ee21bc0ba80450f36042c40e808f0122220c4768d410602123a217c1c51ba106264b785ab12e503761738e07007902ee20083e711f1019e2708d9e80cb18a4313862b122e00e416784cb059a01943cd80c71be618a4313862b122e00e402285e880cb040412086290c4e18ac48b8039059e131c26082c300ce02ec07f88150b5a0c8c202818911f2262c4a180dd09ee0194445886f024e21ca05dc02b00720edc0f981130c52189c315891700c602ec32b87050cc237cc0158101048218a4313862b122e00e426384c10646101447c842f09ee21bc02387db048603820c4c6290c4e18ac48b8241098e130420288f903120fac31b8a010b56281413cc4ef1ad506264c5898304f20f9c2778d6b1311019e3148627059e131c16480e90fb6019c00a8189123e00b44378557848218a4313862b122e0b341648279033e05ca0c4c6290c4e168c46f82cf0592131c07487db016609043158917007213040c4881501b223e4202861d0bd1019e3138629059e0b2426380e90fb60474120803909820b0c07f8653102a036406b88f91116101432a806500ce21cc473812705ce155a32ac6290c4e18ac48b803905920aec48c84f5005a237c43782e7126600f22d6c6270c5216b2197c32f028a237a329c92f123e02d44a441018c52189c26581010c8318ac48b8039098e13d419a88de83130b3c26082c301f5040631486270c56245c01c802b09ea13dc46f886f0c7a011c02287db0f3604441218435076e0624080461d848218a431382c90586205406c80d711f2222c1738225024e022a0c4c6270c5200e4315891709ea237c27b886f008a1e6c02387db0c7a00ac16784c10586018c320818901fe205403280d710e6049c445418980720edc31486270c56245c3ed84350486044430e81888c83018c01c86270c5218ac48b84f511be13dc43780470fb60b34164816d0c7e090431486270c56245c0cf82788c7f09043148627059e130416482c301fe089440a80d7111518f601c86290c4e07c40f9886f008a1e6a31bc2410c52189c26384c105b60fc431b4639848218a4313862b122e131c26082c905860894202888b0ab623e231bc40511f117d638386e30cb1090616782c3098203ec12086270c5218ac48b80390996131c27a88df06a60cb2120c6270c5209042d6c8df0b4700e431486270c5613d448b42418c4e18a440a84cb098e09041a983348483))) (q (ReplayFast.packedGroup 6 0x11a41f046598e761a52329c6290c4e1792328c2fb0c733574338461d8a9219622e4c585024116b637384d28203016c080452f9af20d14225852f07c70b641f1457f836a0642297c4071ac1123e6e982fc813b1c8c04e440386260b9e6ea82fa859f374c170412780b602c208fc3e705c503a6021862b0c4e16842cf8227080e18da046c627008618b42988533038e0e046a4862b011a16842cf8227080e265431b899a813f1b64328408d8086132c313862d0a6212e429981dd074a0b5c2bf8d490c52131c16482bb084608dc1f182110482061428d405393e20c4c4f74043808613543168629059a0b2415d84ed09d205b411b820d024e145a021c4ed0086027c04684e9091e197402940918c5618a446d85bf11a5014e15d804305920b0c329404389da18e402184e913d613ac29788bf01d1010e2c3809f011a18e4274861d144a13ac507852f038e014c26c862b0c520b3c021833105ce0e1c50b834f139e16b40ca81850b9208441078663044e084c09f867d0e4a19c408f8091080613dc2e08844823f13e408f461d8b0e18e427584e90a5e03a602180e88b9716ac2c74091902e02443c842e78c5a172c17384fb09ee2302173c62d0c5623a427c88c281d30cc426384b905920aec21182370c3a03a2021c04309d613a402984d90996131c26084b9065a108c1f183df08d20b9c1a7463989d618e232fc157027918e63168627098e12e42748537084618e208fc11f00ce276a31cc043013e023426c84d5097218e232ec0430c8318a431384630bc918f637e87168c730f8c12089e08c5f1bf4394461d8b121902021c4eb09da010a2e5c62d0c5618e2201c62b0cce18ba021c4e90086269a074c62b0c3a172a021c0e9098e12e420d82c9057608dc16682bb013e02340f280430cd2135431e8d870cba131c26084030c560b3416482c30576279c4f4866d124518f604f808d091e135431686290c7a145a32ec1c9132d18f626a862d0c520b3416181c506e21452074c06701d115fe4d180cf132103a625c805309820b2415d865f0a5e03a40c8826b08ce1c9c11b84b9059a0b240b684c7083619a4315865d0d0618f425c84c108ce18ac4d4857f08a223ea074c2c90576197c0c280e88cbf0b2415d82370cbd187631586610d1a187232fc4c70972106c04f808d0c5a189c2658537074a197c16682c902da1904332862b066215fc2c4866a8ccb18ac33283308cbf132c263865f065919962bf8589119d197e26a8da4813f13b404f45cb8cc2233c27b88408b8b04942c2c4d31b8a19ba04fc4eb013d11462288dcd137d1146228844d137100e631586270072243427b88648afb18b43148039120e1704454409f8b0a18a431388850b0a253427481dd0cbe12e4263841b0c5a189c29b85c507020e7404f8a11141e282c4db8a090a9211442828d84813f13640298dd9097213042338691013e15f4332409f89b2014c6ec862b013e279c4d6866108a223ec27b88548afb18ac2e5840b137e0cc4229857d0d0e234c27c88608ccb19944e34691943e033c4e6465f89b2197c34883e28d33352c35246918c5a189c26084b903ba14dc1ce84688ba3371c172409f85fe1ac439286bd0dd20cc404f85cd0ba2134a04fc331013e134c2a48345142d027e31485050b7a027c43146898a0a114c1a246878c5a18ac468890509f6217a333c4f7114519564cd8667134d161632a858509da0b3415d82c90586161c487458589d213b42c246838c5a18ac47e857f112919b61f585ab11e119ae34688588cd3266c333c40b1345198631686608ccb033c50e45858caa199431386290bca161c4d689eb0b0a118c06789e68b0b189c31485e70b0e13ac2f2844b04ae014c26c84d50c56279428485c51bb20cc43338d6313d215c410484d30b0a1902333c5090c5a189c37786eb0db21c543608689068a36ec0c146658caa161c4aa4663866218b431585c70b8218bc45884fb1141171e316862b0c52171a330c8570d1a2332198c62b0c4e00e4423833109f2237232fc4c70972108a32ec62b0c4e00e448084f710b919662a68a1c8caf1bb426946418c5a18ac3208899111a13dc447465589da13a416482c30576194e13680e88c8318b43158829105613d4412463f9b3a04f231ec82709ee225a31cc849109613d441e43318c56189c423886c808718ac3138331008615fc2be88748087189c31583310086160443e46379b6604fa30ec4f510b103de5108a1d01ee28122eac6f109a5173e37484d28b971364203840b07c6284a04fc05309b235f40ab809f1259171e488886709f6235a2e2c05309b2132c263832d1b520cd22b6c5d50b9600f221ac5cf0b8a00f21a4c313140d061e1aa834281d308dc108405381d202340c384d50c5a18a4247834900a503a626a862d0c5215b4074861d00ba13b44f285870a2e187402e80550996130431684d50c52061c161851506fe06542b680e9137210d425c82bb04da11a450c85c704b6060434487150dd613a450b8d63142a033c07b8a128c3b15b407484d50c5a18a41a4896081d30e040c38339091e015426a862d0c52145c2748187086a142419c84d50c5a18a416682c3032a071428a835506821afc36087150db21bac345818104ae03a46c3861d04b628946b18a228c3b26044e3456d8ada187402e89b9030e10d431686270982) (q (ReplayFast.packedGroup 6 0x281c2a2881e929f02344f78507129e281a49cc93b11ae274c2e1808d13de03a411481c706aa0dc449c819b12b62554503495b811a27bc2a2850711b1162e2d5858a92b3235c4aac653129f118c4da80cf1401253620283de92770b5c02188d08b87010c3168627072e14c2074c1ef072e07bc1c088d70b8624ec501808d141a27dc18985070452071c2ab85490286288407489e8929318cc17d4943832a04820a1c0430c56189c2a481431441170e2e1893b89ba0b5c497c04309b5170e51188d7140608a40e380430c5a18a4313892f13ee14c41c08397141a0c4c17d86af0d6635b46ab893b0a3606542e1817c9277235c501893786aa0b82497c65312660d1c4974933845218b431486270a3606142f3492f8d06118c4e280cf1435172e2a185ca90d31b3435583e7125a21a4171492d8a8e0f9c1ec492b80420c2a48fc1b500ae063a48eca230a86151c5128279143d1c5638a818091f705fc0ca88fa920f132c2638907085d246644e869e922f0f9448acdc705c5244e434850290f7134c6bf85d50c6a18b43148703068a0d542b6887b0a3524462c6863d0cad24364848a1b07d2262a484c3e707e22622483c011066d241641681208e13142438449038b9e1afc281490193f627dc2a2855691ff008c34a48fd832a05fa47dc3550a351cf631d873c91f3058446f48f59aae060a2e6c1830b87095c2f343498692284201ec5c30b9a00f2217c62d0c52132c26082cd058610ba476c2cd05920b0c15d897d06262752475c2cd05920b0c15d893b062624da474c3131bc9239e02c8371069d237e00f814a91b302346aa84d31aae1aac0bf89ef00a60b822e4c19b0b91235e26f8da4859f0c4c16748d39ba60bea167c2cf05f5234627084da919b04740a88d7713d207bc02180270296071c4668397142923361c0862d0c520d5428d81950c4e19bc4fb850902fe1a2c6bf83450896179451184531389230e12585b48f5f12f425a8443087a1eba460c47b08d122e6013814e916b10fc21b8304916325644ad84ce89ff16ac27f48a983f20322339c3e50ce5227e1f083e3086e101425984229133101c44bc3e507bd0f761f283dc912b0e0417f488f820e02c2446c28503ea0b42445c4eb061122262d58502910b112c34345618b561582441c195103d220610e873a90ff2d2418a8a4090fb14ec280487b832a060243bc4ed09b521d620582fc90e70b4c26d4871849a05ca437c221041921a618784070615205640a86c290cb13541844861842a2aea045c2270419021e0458003010d217e1f083df081e20ea42ec38f102516ce12585b28dcf0d14339c44b07c10ff61fe83e088130e1c20446318c6219ca204c6e705f50c46188840905f921666aa84d31b4e1aac1a1844b07c20f941724723838e1c8a375c30f0dd521560c08257041d212e20383e2908f101c1ef481b880e206a41dc45908be133a415c43907bd20a622c882787f60f82412ccfd03922dfa40ec3ff07bd206e22583e2902f18cc17e47099aaa1c242d648158c6a05fa409c31f06111f6e0a981208fb3072409f47b991c20bf23d8c257044e08423cdc1c902fd1e66378860c8f230c5c17e476d844e05440a6476b863a2a0a39fc5ab0ac51cee130820e8e5f0e0438146e989ce1ba2396c6150a611ca627681d102ba052a1bcc37905e91c9610985728e47181429c46eb8dd60c22390c15b02411c7e203838106191c266ab8d8f0e111c760a8814a8e2f078c0a547159b420482385c1c70a7614d2384c1210e0f05fc0a881c702951c16169800c8dfb16ac37ac5cf0e26163a379c0cf18211bc623b873e8ddf139c17a46ed844e163a375c38106811ba600c81348dcf0d04187835505e11b8e191802100951b560c082570da91b7e6aa8d570dbb06042e286d984ae1b6236dc245046d1b66109820e8dab083c10981248da70e1c17f44318a7a18ec2584075821e01d2049c0930f61014e046805281c710c407141898c4a06221d8c013076103fe31080fe8d3b09344a7460b8c3e182a306c61f0c1917ce31085f2816f044c05b40e1822203822fcc6210bf117c631085f08bef18842fb453d8c4a14f2324c69d0c91193636c864c8c8f1b6432346c98e0a1b22362c7050d891b4638f86d28d9f1c7c36846c78e761b52360c6fd0e151afe39286f48c8b1c9432246b18e461c22351c7230de5134e37784d289631b7c25846a18dba12c234fc6db096107be316804303dd1a561698d94820704340814241893e0902085c62902151a36315897e8667046c19941eb823607aa023c119008d037616980dc81770b4c05d4229808608a2064c11b0191031e08d80c681f7045c07d42f185a60bc2062c11b018903e608b80f8869f0b5c1a74107822a041a17ac2d305e90f7e16c83de87bb0b641ee46878a120d0a177c2d305dd0c2e16a830a860f0b54183430985aa0c221f0c2d907c10d3616b834c81cf0464073435185ae0d422dbc62b0b6d16d631585b48b6718ac2d945b18c5616c22d7c62b0b5d042608a81088c37189c30d46038c52180a2bfc0570afd0cbe08d832e81fb046407e407f851601fa341c05f0e4d19f604689f08cdf13b46a4466d8a760e0429a42b3856612c4363869e8cd70acc350869e8cd313ac1d080250619199e02a80bd010919960aa813c8cc30f94171465d85b2131c26084b9080a) (ReplayFast.packedGroup 6 0x18da048c09b034600e201ec09b0c52189c26084b903e20f3404880e9007a08a40e3862d0c5207bc1c083dd144613740948515032a0d5421a89fb00ef142403b4435832a08a40e380670cde27744f6841b82aa04846d5813a87bb07bc1c081f1007a28942a580e90452071c2d5834913f6019c33789dd13da0554281813b079736d437d43498452071c31686290a121754381863511f507c601e81f1143e0f2c1a48a22879700f40f8854f143e0b6404d804309b6137c32e41f181d207c41e583dd117e27d21eec229038e18a431385091aaa355c2e643cb81d2189c31485e704ae161c16c8229038e0f2c4cb85091ab10f2e31386290bca112c021893309b60d5426f80430c5a189c298866f0702278c6b7833e83e308a40e386290c4e179c2f2825708960f2c45f81f113f10f2e31386290bca026c26084b908ca150c31386290bca112c2f382570452071c1a488bf13ee07c60f88db886930b64320430385b20eaa074c09b069200f450c804301d2284c16c88d109b613741e540f7844e03b6109820c81d3026c3148627098212e41e6809188ca179201ec091007a141c26f82db01d208a40e3862d0c52220c28b4077902a0d0201ec09100ee00f201cc0f7007101de26384cb065a0b540bb82291aa203b400685070b72026c0e380430c5a189c26084b901be11a42988381060201dc26e83e30c3a1144181868b0306096c43d89b88607010c6bf8345142a27fc4348a1280ef18b4314851700ee1452174c229008618b431382cd057607941d0853081db026c6ad8906812300f4048808d00ce062c16482c306a60894107403981da15b401c418b811a0b5404d82290c5a18a426584c70982062c0c2851b0a2e0ba419b837f030f008447140f78c5a18ac31480f70ada16fc45988b709ee20e207bc6290afa03dc27b88630b8220ca07bc62b0c52242c2e088aa81d3151407b4091807a27e404889f70a9213744f083550c4e010c31685310702026c4f985050e0502462a4809b13e6141411480430c5a189c26584b90b560244298838101d2078c1d28301013627cc2828d550cae369c3608345089616fc226855f07ba27d2074c381059a0aec0f283a109a6252433e40918b5608a4021862d0c4e0b3415d865709a6173c31e86330d7e1634281822702a214c41c0809103ca0e8417d867c8123189c021862d0a62026c11484cb0972078c0a68303074900f60c380e90a8a026c114862d0c5618a4313803d012227fc50b89f30b56236c46e85c10b7a228c26981850d5624dc28d4091807a061c07485450a0a02444f78a0500ce16ac2e786bf0a0619bc6bd89e2812300f407485b9013618ac31384c10972106c04889f88837141407485450b72026c3158627098212e4048862d0c52134c35582e106aa0d6c28d81b5128900f60748545007a08a402181770a0e3544184838110f6106a217c62d0c5213846ee40df813618b431484cb09820dfc06f842e883703a42dc809b0c56189c26084b90122285a0c3c03d09be0b5449740e9807a026c3278a15144214142a480e90b8627dc2ea8d550b5a19e46d38d6d083610d450184df030e278221ac62d0c520b841aa88cd1286146a20dc09b142a08a43168629089610d422681851436146c28b835509be0f8420d8a028c9f00f416a864180860eaa21ac56d0c52189c21a45c393b2019c4fb4435914e16fc452403d807a0d2626f82d3125d03de2a4854d01ed03a628384d30baa35fc31a8348807b026c04680e9007a152421a89f313de27dc28284dd0c5618a448b856e886b141c04d8229038e16b426985d51ada35fc31a834913fe285447e862d0c52146c6ef835508370f9416f43498a0e08a40e3862d0c5205fc0c181950ada061c28d403d811a026c11481c7142e27e428281f110f610d401e8db683e3010c316862703e103a6046809b008618b4313854501d2285c4fc850510f607c61c0853081d3026c2dc862b0c4e130425c80918b5623742348090813718ac31486270996131c46b80e90b8602341968901013616e440f88ed0a0e27e42d588db0b7a237204dc8d701d2170c49c8901069221440f78381098e132c1968229038e18b431586270836190451285ab073a235446e897705f61abc35986a30c9e140c04d809903e20a6c24d83b70c1a1cf429e441b869224042e184c70996235c19680e90a9e130425c84010836224c32a88c4912712e448084c70b86106c46b80e912720d24265832d0c560f9c4674851898e132c196854f0c5613045088a0f0c8216ac20088d914150d2648082290b860234475893901d2153c46b862d0c56189c26384c1097205141a486410802106c49d8a0b141e0f9c2d588f311ee23c427c858910a2224c0b08d4092770c4c49c49018452170c046819f11d523b60298507069123ae021862d0c4e0b3415d81e5073a14c246cc3e71191233e50e85ab0caa233a40fc0e90a8a235c2e18229038e18b4314881f09c2145428b8355032a236240fc0e90a8a24e446b85c30452071c3168629103e146c1aa8371120216b46b682e111d623b40cd88d89203014c6e4481f81d215142dc88d70b8602342a78229059a0b0c0e288e70702207c33e80531201207e0ca81c7103d155e18985569273235c2e1808d01d208a40e3862d0c520b3416189ef127624e428d8195038a01641a8894f12b2)))) (q (q (ReplayFast.packedGroup 6 0x37da0a0c3b9085e0f8c2d983e082370b8419d82fa8233099c1188210822f003c6b341158c22366a047c4c3099a12ec26488b100c6003c19b891b063a023a06bc6870a1222ea047c8cf12620054007808f12f2046c08c8777022e1e0c4c989211332056c06b408f92f224c40478015001e0b1c1658993124205d408c815b0f65023e4678999000600044988015001e023c0168920811f264c16381170596035c3f2816b011e0504106821301a60a6a047c117022a1f7c08d80a70fde023c4a540db9ada363c17180db0245035e06c80d70535233e00b8930919b09842f348c9849a09140a648ab863a16ac17188ab0a0502be00a81c1026902b60568007015d22fe024804f07920cca45cc20d116f09f41084425848a13840994421884a12d4210463186ae0d643504109848e07dc0a08172820b0424082821082130a9c318810909460f8a459c14f029a0834108829f03ee093410f82d0837f10fc21b830a837b06fc0dc82d0836f06dc0de82d082170a2408548ab8d561be2453c05d07320d3a38bc02309da1c5a452c39d069d16be21d85ae9147190c01a4893802a0dc40e08084911b063c00180070296135409841ab8322064c0d581a503aa0b42441c4a10bc6186a43dc2a5053a0232435c2a90c3507b624e81ec90d30d6c1704863835e138428e485f838e063a41dc007000206440c78131026a20e413e883a90a313ac29a483f8136063c41dc29f03ee0b4241cc135049a04c241bc01102d204ca419c31d05c1207e1f183e1086e108a2ddc0270b75205605a80348e3f00440b0871e8edb008c27681e3029d1a7634e80348e7b120c174471f82620a14099470d804e0c32381c28702691bbe2d085a70dc310ec2db469d8c921ab2348c31505c1094e12981748c9f13cc45c45c38b86140a0ebc49f094a0f8a080c05b03ae008c276864f02011a3e23183e28cfb064c13f818e8cdf073410282010296001c0c7466783b2063a331c4ed0a71197631e86f683db10e40f6465984960eac2db46558366098c0c8465388fa0dfa327c14b031e0a74320c2470c5518de0c9862b031d18c615384a9021118b632c868e8c5707f413f82d08c530fc41714627878e0cd230ec11b0232007c00881610091183608d811503ae029a2e6c0190512144408586ee8913145c28c82890912180a2e3c3130a020bec2e1c6330df116ee27983088b6710dc25282e88b2f13a4308859e8b0f118c1a84581854215f625181068adb352c6ae82fd0b0204f22aec5970b65156621d85b489ef0a1413f820e8997129c26544f5815e133e25482a7020d132e154859b0c35131e1b5834e8797055c28183cb0279130622480e68973118c1f0445183b2247a21ac057031e0a7c0c8442f88fa120c1f0403980722232200c03910bd0f7601c883a83db00e40f64065807201921a4c0390dc10cc601c869c85d300e426742d180720b42166c1a9031d0b261aa8381069d0b0e318812485770b94355870c85373784171429587020bea13cc6bf0e26140c3b6858e8453055c09d41f1803204c20f7cd5509a6369c36683450e3e0f620d1c25b0305067e13982b283171524269418581f6021a0a2c1551159050e02b80848253003c33340e98b5a363c09140df804e0532052c6ab05c5028e0a881c711bd026e02f8190811b017c0c94077804e0c2a033c29b0c19014e16c84da80870044051403d8d6216b201cc0390136267201cc039011a265a01cc05305aa010c457807700ce0b34164805305aa00e404d84cb09820b0c15d837f00ae00f44be831d030e249201ec07706aa00f203bc03900ce0b34164866f02da01dc1878331045218b431586290a3624cc0c284350cc6170427c84f5106d00f601e80a50cde07bc1c087030a0a03a409480df13c6161c5034129807a27a42c38a2281d319bc0f783810452071c33d86bb067e112c32980a113d9037e01c8067059a0b24337816d00ee0b0c15d8d8f1ada0b941f8855d0246055449140a58072019c16682c90cde05b403b830f06620294029408d811a07bc1c08348811b014c0bb82e90a1208a40f7838105aa071c02186290c4e136c26e80df011a247206fc545028502962dd88bf123902860aa813a811b17942f3844b04ae36da03bc30f0c5618a42e384f909ea21aa029c039011a014c27084df028a037c00781ef00720c3c04d8229099612e416682c9074a028403b80a502da0132029c05300ee07ba051c161026101de04d84cb097215641d24053811a00e411481c70c5a18a416682c3057607940f789e1014a145c1c080a306aa065403b805305a60dec0e280190019024610a8122807b026c31686290996130426e81290a2a06d41bf4039813608a4021862b0c4e00f4048808d00ce09e40748653031616846a080390d21062e048803d011a09e40338229008618b431586290c4e131c26081850252145c26f85a1080235040c5819f121a280c4848a0107d6260a0cfc62d0c56232441f84f7118d03a60468279098212e42324091807a0b0c15d809104da095c04d8229038e18a431382cd05920b0c15d85e50896067c2c381ef13ca243c1c08db8812300f4048819f05d102460f7803d052a03a4048809b0452132c25c82cd05920e940f180a302da10bc06f82d31bb103a611481c7008618ac313819f13da0ba42cf85a103de284420382270702) (q (ReplayFast.packedGroup 6 0x52a4c0c50908a22d6245dc3970e4e22ec1a74975846608324accb6107ce2d7a4a4c31505c5211e10a865709a6175436086ab0cf2158c17184fb01211bb623d848306a1050e59e897502850b7e5c483f11641050e0a18b2f108e0b7c59b8b3f0dda2ce44a485050a122d0442f8b328ddb2dac5b786ed0a0a14245b8885f16cd1bb62d5865709a618f43558959080e1bb4106497f8a0a14245998931168125f6284834492f7103c1ef4977967a0f9c59d484785be211a4a1c5d51b6a19920a2c14506a1211e4908b3685bf2cbc0a182df07ca23a441f884712ea2e545c78943127314245bc891f038e0554189893892eb0fc458a49739646142458e496186260bf2423c83f07ca25845ca884702aa0c4c04580b892c320fc1f2897312de239c1c082ff0d5e1a8c4b04973880e0f7c59d496f97360fc459448e996de0fc458d42df9662255416f815506260b8c35286bf11d125a61718dd310e925860aa831311110b7e16f8b9092ab239c1c0840292370c546eb485f84d6083a39fc21516511cbe0ca885e87a724c45ac41b1893a108a0bdc4630b0e05160a08726828706c40a28b2f123a05ec1f2891b12aa1cfc4b48155028625841f284d507a614242ea85cf0cf21afc091855b0a060c3c16e872f06091cfe02b81e90afe247c0e3873e92c30f7c5ca495587ca25520bdc91d09ae1354598896112d205ec0a189490a0a14245be8b770d6e165c32cc65908820f7a0a1c1550832050c5bb492b88f60ba20bdcb75171a055420c892b0d4a1ab43558d4b0cf2134c050817b024124ae26a82e30e020c3c4958a4892d32e145b98509129125862bf891f036a071c4b081c700ae07a439fc155115a09ac282873e92c32e145c68419018e1a6405041438a1208342ea82271b6a04f2063c05703d2135417282e306aa0c3c1858305000200841c780c70285256626a870105c62564522495b89aa1c041718a4312b30c3c49543d387a62dda4aacb6907a62db248dc3e5170a2e341e9c41907bd05160d8814507a62dbc5c78b61172a05541898939038e247c48d8b78928b25144964939915a04ec34089378c661aac08d43d38362051449c83d3126e2ce44a489538a122cca4a7c1230ab6140a4a4c5d51b6a08341138664926f2d745af8b591237142446e8407112e24da1e9c1451272015c0f4891f038e246c1e9831301421a64171491b92a2246a49ccb6b16da24e45b3893b0a1225161f2894387be101c46e493992a6015c0f4891a87a70fc44a3891a828b05141e983e7127224ec59c82df82aa022c16f493b96ce24dc5b5493996ba2d6449bc50912590f4e5bc8b8f0a120c4c46e84d30d560f4c17149338a0a14245be4145828a24c6135857e828b05145b78b8f16c22e7428285d51b6a1b2e48f81c7014105161f386cb123e071c49781451682141459c492f96d62dc4282892d86262452365c3e716ba2d9422685050cae134c36586ab1afe24b417182f90689249e0aa8313053506c60d8891d041a083c118892512462cea492c37104da242615f827f0502022602c84d712120d3c04480869247118c3704921872e239a48ec0cf165920fe1f383e9164d1cfe4ba891a8363252c02c81e9107e06c2105c22d041906c602c81e90326026c10581db03621cfa48dc20f107f0834132825f0e7f08b416841e9834e073c0c741a183d2068213cc54304f110c60898430825f1384097408f802e023a0b5c4e502d5158602f883e899b150c2b041f38a861cfa05bc1f3016d1096123842480eb188403a417189ca13320b7c171058a05ba163c1af058d224e02c8892922f0924073410182021db2306c05b0c19198e0ec8662868314241a043b180420ec207fc47901fd1cde27087368ad311042b4470d89e61c32057c4e1015d01de27980768abb10ec2ae44c184aa1302441c2a31105243e16b84da91d30c4c2b6c56d0a0504be0d7812f026a000c008818f02120832380c31d05c50b7e189813d0d02352c31986ab0b9e0bec19d82de8c5b0efc06245f585aa1c02111c4e5044604ba236c8c904190d862388360816f0edc05b85f511d111ae23684b308d5072e23f86028343072c31681a08e6f00540e0813081130efc06380c5001e00340448021048119ae33587370bed24361db88e88bf311e42fc490b835e0632484c05906a109e62d58278919f016c467490789d20eaa480c41907c523ee1ce872691ef15246c248e983e614f2218c1f3076e10c243bc2d710ed1b8602c837106a11b461ff83e08d43055447440678936019a206c6a10da210322b2c233041a08cc30888f709da168435b82510aca23ec2f28267093a1b842b384db05ae002416c8465029e130c47ec1d105a11596276861104661adc2d0843b0aca16da370c4ed046618442d086e10d6d23ee119821091ef09844668289041523ce06580cf17a5120624080fa91e30cdc1e383c10a3523b612f820e91d7066c090441d893a107246ec3130f71236e087811300d123660ad8155124d15a612885690b6d235e0ff80c891ab0dac1a848cf83ba064a45dcd8303da222a268c30b07760c32161c4d1058522c62fd85ea9077087410747df8d7e19c22e6c1c109c202bc1bd85190b9a14723d9c2d911a11906191892a8b670f9c39f44cd844215d21bcc01706f112ee10782cb848a0842163c4e1107505ae14e81350c82) (ReplayFast.packedGroup 6 0x5640a5814d038e08cc0c18b9704b2096c33584cc834f009c047808903de084c48e8b9516ee2e3427d85090b59023e26a88c909ae015c0d3808f0019022626a88c9011208920f7c4d5004e2d7c4ac892116ba26045a1844f03dd069e0d3857e85bf0c3c2038076818f09e40a182131242031c59788e902aa048c3388d8f1a9616b43658952818f050c13c82df1242084c19e83d9018e061c02b81550246363c4a985ac818f055414d8123129619dc33a8d8f0d561b042d68509063a293452381f3036a031c20c8a4e87b3084c5b7892112750cf60a182df04f2084c26a8b5716c225444908b5d1212290c0108187047a015c1598b590a1216b435881f316c610642cf83df07c60c34268847b13bd0b7e0a182790426248419e895905be158c0aa81230ce2363c32286bf0b5a14241ec80570c0e2dda1ecc1870b220c74443433d828609e449082131272251c19e805716721c744d18509019e2dda19ec213030e055414d8de7024619dc6c786ab0d9a16b44a58509067a0c745258a4707b206d420380c692970c74524494796de24ee5b584fb0b5a14142848b7112622d9a49cc279124213545ab8b5f16ba24245218021030e015c5a18b59089e14240f7490982ae0c7438086a50c8a1afc443c035016f02dc280459194960f9c526418789ae061a2b1cb8f07ce2e32219c26504220a940c943d384be0a140c842df96de0f9c5b64279828609e41e942b384a216da13cc4511212158c1f283e108960f7c203821309aa0acc16f888708662324112827d0b22084411982788867007c219831505fa1abc6c7893382b6048a443c08908c6089415b8245110d158e2b18b36850f0c74143456388a2158c4d4492f92662e4c2838b74850f056c14d408986e20afc14381c3011105261158148880b0f841f18437080924264bb895491fb056c09180370c8e19da384c2330291069e13281a68c4707640a445b184be0a1404d43d38286084c2d886230e120f4c5ad8b69170a055409186711b1e352c2d685090d962dca1e9cb310e120f941ef840704260f4c0aa8313024618e417e488784da0842423c26b03210f4e1f283df080e2d7442388dd0a120f4a423cb5d16ca1cfe28288dc8e130f941f0821308c60acc3848b691716055409186711b1e352c2d680a10a0e071c48f8b728e130f941ef84070566084c47383810e120fc458d82ff0d5e19466c78d968597089413582ca8b63050c109862312b216c4328838111ce1cfc1f38b6d171a055418981230ce219dc6c78d5d0d56046c2d6473f96de2e3c49c871d82aa03a2328c70907ce19445b6470996de19460aa83130ca2048a327c1cf05a1188e0a18b370ac62cbc1098927127624c44974587854a00e20d0c91d1675050e0a181a1072a161a304c4d5071e14fc29885df0a350e562c88977072a009c1f283df07c211442038419089609e64b7827901962c9a13cc4d507e22c8c4b985cf1b1a0b7413c4395804e01641ca458787ca25dc16f83df080e161c4c383e512ee0f7c2c3840707e211444c9458792ee0dc422885868c0f0f9c5bc45b197120f9c5c34591962e0fc45a8458f853a0b42261c31505f910ce51e83f114990ace5b083f1163109be5a885cb16a506c614e81b0847b135448441b1853e193a0d0c1430362009c42384d51212050c0d880271296211c228820d045608bc4ba822712b61c24107825705b625fc20384150b6210bc0d0895309aa17544ce8679038e1c7409141a1804e130c2378407045e089c12b822b110e1504168826f04c226440d089730a0a08545c741a18e7e135432b84d30baa17444ce863d0d5619e40e3858f0b220b8c0a58623086608f43038609075a054409085ab0342065c4b582b2910f130c47e45b18b620834107840507c211a413085e101f625344b6894712e216ac10a8886929b10141f082e9129a0ddc4ca470989aa06544b2895f0e12255a47ec51b11fa17f426548fd89aa23f4299495b96c22d745b189810cae134c31e86ab0b96101c4ad42838bc20a0a1cac8e70dc20e2c1ca84571317135c26a800d011e0ba4484c40f037e0f7a2c3c0590b0e083c48489a485070a0c301494b828606c44a5898a9353254c49649a782b622aa4d2c20f041a08bc13649a3969a14245a3499d8cae175431e86350306266e5bc85cb16f526662298d8c932f0a7c0a749958376021c28d80c3065d263625984b50809249625f84c50809220e30885e489931354298850b0bc9075e26a854103a214d20d8c143108e0b6c107820d045625d444f829d110606c41ef897f08f6075a0d8c975041a08ac16d889f041e220c14e81b1097a075e26284c9034e24940eb898d1299261e5c7898711b9264e590897311b926465ce82151655263626a85410a61253614e82d104c22532492c4631249069e02b81a6836325d40d8889e93130e3c29f885091fb146c14188fc8e7f1cfc5cd497f87be0f8c23d8404929b11a425a849d129919f60ec867c834f097c0d381cd05a1075e0eb83a492cb070c0dd82d0834f097c0c781a705a1211e0a18b2f12aa24745ca8027164a211c4b2897f171925964b289889317009c4c4c0591175261e284845116f1254e4a98b38930b14a428d497f8a1211445bb4955966e158c59c831305c61aac4bf84d28ac7255459b44fb9b1e35b4358812305c613ec2b1498383b2))) (q (ReplayFast.packedGroup 6 0x18ae4bc862a807325e401c440192f210021eec97907b901964bc8064869325e41a4433192f20cc2174c97905d10b464bc82d093d70f9c6b9492b92f21354186849f09a20f7c11e892a93d3089c20385ca90cb0d944328003069d219618f8365069e0bc4003886491f725e41b580bb0006000445d43af80ba23ea03ec07d11ad08ee0dc8205075d03160628333047507c627381f093cf137c1b584c700060bc24f2c01300dd278e2258686928f13744a348a580ba2292343c35b0d0d1e6e6d1879a93c3016c0ee818e93bf13b41d5484780ae211a161c25705851a5e0d7869693bb13bc1d549db84d6233a4ecc26b0421275e0a9812293ab066c4a649c7938e36fa35ec6bd0d86352c4e9c6350f631f643d88dbe8cff0dac06e42ed85da0f8204cc0990cfe04ea4e8c5431aa9273e27688d082ff14240bf40d786aa035a4e6c79b138f35343ec49c585aa13ac46849bf8392106a4c7c38705f525e64c78978937314b42f349b785ae20ba4dac4ed13691dee019877a936b0b5c46849b38a561792037c2d700dd26b60e4813a931f032c4c749a985aa20d2037c01d00dd2696151826c93470864106499d8626375a4cdc35b1ae5069615081a4932b10f407348b7846622dc4ba470989e21c224c9c3e307c210dc25284229323108c4bf498b829e007c0ba414d829a07dc0a74851804e07440a5820510a1261e299839f0c35093e127820c887b10f422183de9303350c36d897788760aca2dbc9070b6d25ce21b848505d1180e14486028d2f138409845c783fe07121d7c4e7026109d60fc8536847707e40c7416b844205aa10bc4f30bb106260aa8313059e171c17d82e7075e1abc35c8d8f0d4636d40918503027a04ec13a823b0ab6035410b86970c7606222c7c2450b1d22ce26c80091165183e2a084888b0f091442385870c1d23b62fd88b10bce128423d846487a7015c1e988ec92e3054c6e0464f83b6193a0eac05f04ca07540c94147845e051a4b7c05f031d25b610c820a911b11f423446db846613c42d3444784221b6c10742a78842107c21c8308834b0a9c108415d82ba0692053c0a7088e02aa257c4af020d121e24380fa839b0994135861a834b06940e6888c82d705ac10740db8c86054c06d803692d70f7c00084e303d9257e15281fb05a11f6e2ba856f088a09442da472d89d60e7c396473d8a32145414684850c0507b60f682f286870d6c1a1472f878e14520f6c2f503da0f82371c2f305e210dc39e417d84ae05f2038c1530fb61cbc09d406380c601c2155c4eb055510c631284308b67150c2d945d9803e17622c5c5430b1503ae28380ea818f13b406341e980ae07a2306c0130dc5040608080230c19013600780bd003a01324adc2d71c01256616a8d7492af0764276814a808b009c279804492ab13742fa4953896a11924a8c5fb0bc9253e34c8700929b0554482494b872e360a494c2d71251251e2fd851c9277145428f85e485830c4c16082c98c661aac16449398626055405c42c18cee1a041604921988e141c633491d9b6a0b02022c3a10cd2078c02283090872262419b4909844202ba47cc3c9066d23a6284850518a1234e0da83710a31221e2fd857482fb06540be4667835e199a41fc83f1a32141468f483f8a0e142469c474194c6141452e472586b6066c06b471f8bde1472383cbe10a0a2f72378ccc70a961b3230ec6cf0a9631ea2d4c5a90e49176630e86f082571764081812b0e811bc638f88f902c2010c0a6813303ea0a9446482d08dd715d42b7855984a21562367cc730a9231d2366ccbf0a9233022b9c5a907ca15ca1bbc21503e506661bb81988d971aac6bf86eb05c11b1618d83ed05c517f630884c90bca0e7c1c785fd05d10b060aa82c08d23137468344f58ad6179a155c6690742078c3b68717008a0aac27a40458cd20e840f1876d0e2e13d402283088cd71c9c335834e824f160409340678de2019a335c3470b7607b4386460789be2f32125c24b0b6d164615081068ac709a40c944b18d8a12c2256c4e109ba33a21f9c6cf07e501b6036864d0ced0a5614a8d8a8917138426f8c80889f0fc427d4447895a041a19ec15511d507ae19e85ac809f01240f5804e87df137c56943d989ba30721cac19b0e0e23aa19ecd6d0bd10a6e18a829a85930bec16485e88583048439780a08557080c13c429b91a61a4213cc14b029e091c0ba426f82aa024212cc15b129d07be26f8a8e83870c5417d41a7862a18a20d1c6790121023e0478048830f0c541734085816602120acc38105cd050e155810681cb08cc3b640c783b2053a047c0e501ce111c02640898102021424580fa80e3050c13c80c7004e022426a88c9011e056411e821305b608944bf80e7057e0b0414481c304fa101c20c8415072a0844113895b030e01c401388f102ea16ec0a585290a360e3c0ccc37d05d101c600181c3004e13540cc81510296012402781c700e20c3c28d82e30a4e1a9435388cd0e26355c49781a71336068c13741a7973e172c5ce419983860a6c6f38123061e0d546c785bb0a361494466892f0b59061e013823d09aa061c47881750b76052c294838f0a360df44c54197893e23020acc05707a60892047c1a7004e02242b1808f03de1354109883f172a258c4b38b77169e0fbc28485c50b5a17540cc81971b1e1ac431a812302a2) (q (ReplayFast.packedGroup 6 0x17ec28b83c3012a0e940244207888a0cb2024c49305b2002416982d5000a002c16b894709ba17ec28b83c306aa221c109856f043e05c410882671166130410d820503f6081c044804906fe090c23e8b6f092a196c09c87cb079e1d8209cc74f0ea204e43a543cf85a60b543e583cf0ebd196e3ac8757079e1d6a04ac49309b213742fd856f110e094425a86150b4e16d2049c0930ef21dc404a877487eb11cc1fa8dcf0be10f2e5d18ba907962942087c80f021d127e53b8c310796316a249c4dd0926136a24acc2d187a318462b8a1514e5124e2fd84931726179a249c88704fa13742fd856f0a2e09441338822825711f424f89aa820731946368387167d0386081865b01c21eb43cf85890255040e24a87391c06124c08180950fe11f1e1d482dc8f8312441d4862105b91cd65d784778196306a087c10f01b21f043ea87d30f8e187c2f884770e69203e23a8473101d2e4e26e85fb0a3e145a5c8c033171f11240aa8a92971713bc20c8304902f205c0c54b8992ea08cc278814e8b4b08342b4c3df0ad216925c3c61113492e1624e8423097a11a25bec9d90b0f161c42f421b8436087c1684b7b801e25625bcc46306992dde1b584df0cfe10fc17a4b7580ba009445d489380b2005439b8ddb11252dce16881b702ce04b25b8cba501963042105c21b04152dbe16c86f318792db613482d094ab00944454a2d803a015405e80a694031ab433c86a51a9627ee09e80f70245202e01384f3029503ce2fd80f2828702a40a180aa90130b6441746f180060fae27186f087d30fac5d88c5907d231c21f5c3eb175e0fc462b43eb87d60f9c5d447cf876a1a7a3e5c2f913f51eee3e787cb0b121eea3fac7f510121624405498b931605b24ffc4670699265e00484d9053a265a411c54105a11efe224831d13fd1126547815719910eb65008a54853328b45188155062628bc2fa8a3284eb0eb4238827484ab112412a85b485270a6414b829310451dee3df877b0f1d1efe018802d0f7d1c3e2538950834708540f9815503461c3a5b5c36505d12da61898628910f1374443482d82aa20b25b3c4410ad2230c10646b785b2165c483882f0aba1ada5b2c0010006127c25180b096c718042b74b61841a053e0a78210919311740a248658716219232cc3e71bad157626b84d50aba19620a7c14d029e23245064b5f80ba05ea5aec3e307c22d6e20a83fb05d100f62a1803d03e504ce099820c96b3032c53f4b5787fe005c27181ec9437185c2f34a0b8626286a176c4e307fe0bbc17682f293eb137c0f649c78a0a282a1cfc39f13e91bbe16b82d515491866107820d04ae089c4e342358c3208d43774b4d893a11a25a3c3710a3921d61898874865f138447383710382224c1ce832f0a312c865908d310a9a34aa590c5450a8e34b258ecc13019e2c6e0658be6963303345d04a9181962f8a533c0cf01962eba4d1c22b13450d8e262836284ef017413b4a6589de106448bc3e307be134618684d1093e11ec0df82e88b1f09f42c74133853a04d409982470c55110e4ca8443122e093a527c2b5057e0792526c54309a527c627489f091a709ac04dc20f01360842294c91f11a614a4473490387c20f7c22b841105d121ee2a185ab120505fe0cd817e81370914046809b10f600e24ccc5051331037e27980de8323135c0c8818f026a20e40fb8a0c94970dac62b4a4986d62292523ccb100b22b9a0acc3e502b214c23b5c3130ed5290602f817a81d3056c074482d905a048a512c535123200ea511c3131439288650e84d28a5f0e1c2974a1f863a056c09187df0a05287631986ab14370bf4203889705c52866203848e942f141469142cf870e0b3a50ac31502a637aa1e5c31d02b637aa052c65f07961a042ad80a4925722642e5460b92560f8a247c313091e17a227ac20909e90abe15784ae8927124c3054a13840a091c16849f18c2214ca095c49b012a04aa2f6c2670bda0aa41084919855a186a396c3970e4e0d3400389f106de0d9c2868d8311161cb421c82e88d270a74315416b82d621ba2fcc27b0bf111de24b83a908ed0b760878479123203fa13ac42d05ba1a4a11cc20704e9038611c80e09423120c1e082e880fb0f1403e460b8b12182a507c41707c5283613e829f05a1282e2a6844d1b090d2626384df11aa0d2433f496b87ee0ba2391c54b11c221d22eec3ff12d5060e2ee8723030528261dd82e8940f129c2984a0594ce05545344a0382ae2f22500c15514ad27fe5488313151d27f60678a6493f7314c18e8a6e93f3054c52849f7894a129c29c482b887e20aa4fac38f05d11d4e3a9812493e707f428b43958d5a19e43538d57000e0e52386c4f30e1a134424f82e893e3002c41a48f591ea1a9a254c4a309520f8a0b1c16302ca0b42371c4a505e20ee4371419787be065c1f146f187fe07b2366c6f10a9a1b320f6c1ed07bd27be6d9813a93db0eec1e381148363084410681b104fa0b424bcc157115505ae4bc816a916725e445941ed92f207b2327c9790c9d1b8e4bc86e292e725e44b9495f92f2257a4b5c97912d505164bc81448b0f25e42c3458f92f2163a0ccc979033119ae4bc866a8bfb25e42fe417b92f205ea45dc979117525964bc8964836f25e40db41ab92f206aa0dec97903790b1e4bc82c6828325e40a0463792f218da2b0c9790ac1) (ReplayFast.packedGroup 6 0x83a040c0810106065406b420789aa081a0d8c5ab0a8624420a6c027029a11b40d842938e76083411582d0852308442f5820f0512091416842838642103c185427b86da229213ac39b05d109ce10180a684e3135429c89f70b360a9a134c5070a1234a212ec4d506120c3421c825d0bfa0a9a12ec4a7093a132212ac155184d094633c891c847f115c174423b8ae215d422088c2842f16ac48985ca840f009c0a7c9750466053a0ffc31702ae1afc2b641bf857a16dc346413988f606fc09c41338266083a0fcc56712ed079e476800880cf187c03341b98a861bf20cfc233130101ce0128072811b0234374419389ba2d8a0c8c4dd0ab905c600581908273009c386412b89da2142089c023055500b6126802c82230b5c449410f8022085a086c2c712b503fe26f8d9881f3006411d40f589d62172071c25f1075038600885d881b3091c34940d18742295205dc43f142102a623f8282812b150c2e581f30b5613fc266858b0a060ecc2398297085a0bfc2d684970b7a1e62049c2c70019023600c84e70176042c28e407f8a123422033c10d0936019a03acabb01962b8a036c4a5140d012618981550a1221ea018c0a9074600c201cc3dd07c500c61c982e88013221c0248009040213742fd856f04a20a141688267006100ce58a80cb165900c62fd8a1a805f27e45d1402d83fa1b92004c0d1110e13742fd856f04a20124017803903f216d421384b50fb6156412a851500120a142a785b902e2136c03f806d054609ac1578331020e171c2768051012a064c018802d0f421e0c40087fb0ffe200c3fe8111076e124409c4031806200cc5024031815a043c0498031148a0554521406d8bf6137428a8049110e01fc00484db02e215bc0fc855901a2094401780390b6a109c25a84bd0fb609541aa8285032a084c2a785b90bd6081c1b88d99011a07144ae85c703ce014427684eb00ea02540c980d90f7e01b40788299006600c4087406d91b201b408787a30f4e1e941da849102721eaa036c033024a01b414c40d9805a1e843c188010ff61ffc40187fd0fde1fdc088823f0c4a0edc24884730522067a016c0d90c4217e401681b90eed03663e280d9119500b6398873301ea18ec48687c3118e00b40714095812a03843c288451082210c41e8479025503860708269076a18842fc82dd0e6618ec486885709222122070c78b0f0e1f043c6407580a2038407c80750f0a1dac0ff40f9832603e406c80ff021d03e63bd8a8114f61dac44d40e180a2025407081130be603e413987f882271eac089880281c31cac399869b0c76038448684f90f0503863d480e102271dac5c840958fce1f943c087e90fd61fb424883a90226025203ac26900ea09ec2fc872b0e661a6c31d825d121a03643da425d90622084148825c84d3214c42d884d10ce11d409541ff8f021dcc3c4878d01b20fd20dcc0d90f2a1e4c3cb878f09221f1a070c8a110f20384400412b892210c2087c77d0ede1de43bb87c10efd03fe08787d10fae1ea43e687c90f86188423980ff09222274134410f876e14f437f869b09f21ef43db87a101c30a44138825c81a300bc004852b075500be26e85fb0ade221c12881f90b6a12d426284bd0ab214544a88275005e0d1c095881d06fd00be44384dd0bf615bc12880490a2a07e42ac85b5097a12d42f389510fb601fc213825506aa084c2a785b905420ab415c81b903ea07f40ff805107be08242be8465015a36641e5810f005e034406c8093019a2cea068c0d10f7500be3fa83cf075a0a4c3f387810fc61f743ce802f01c10f3e3f9858910090eb627c87e1100e20440868499075204e2087c3ad021e1fac40684f90ffd0eb642788c509f223ba150c88709ba17ec2b78251009214540fc85590b6a12f425a85e712a21f6c12a8355050a0a8410981b903fa07fc02883df08ca366424f42ad8bf6179c4438049050a13742b782510543099c168427586e2081e1ef846483f317ec26e888700920a142b7825103f20b4430985e7141a27c20fcc04903ea27c20c9c3ad02b6280a09cc429012903e623985f0812b188423982ac8013221c024828509ba17ec2b7825109b20b5c16a82d305b2025407c8009080e04e410081bb0a2a0e940c988830b69064e25e84c506fd04e612882d10b1e0a8c4a885a70b6a12f44a940f98bd6179c2508465097a18442da4095840e0f0439740098bf6221c26e856f04a2012416c82d7050a002415082d10402145425781f8801317ec44384dd0ade09440248285055e002407c851504020b4415184c109ba17ec2b7854f012a09d43b1874501b21d0a004c5fb04a2002c0c982af12ba0b6400482d305ae13641d289510072052c104809502722dba1d2c47d08ca12dc1bf42af84ce2592156c69f113a17c213ac7470eba1d9c3b187590ed2043424d862104e909a6089842b0f9d064e14281a905a209a42f3819300730ab401c41f992a211f42518464809301242fd81f90bce16044a841f9855e012626e85fb0a2e221c02482090bce0aa42a0821a8093221c26e85fb0ade09444a38517092607e404a804883f30b642fd83a5079e179c0958009001602c405481f914190f3e16b847d05b2128423243a58012002c4a888b10a4a09f415180b1015207e4168409585b20b54210843b083a164c4a8404989260b5416b894709ba))))) (q (q (q (ReplayFast.packedGroup 6 0xe5c2758309061e017c16d8b7505ae065426d850f0a6a00ec52784cb01be054461683e90b45064e22d83050176001c4a5849d08ce11fc23d839709d60c2421c834b00be016416b84dd0a2a14742a081c5037e064a182c397069e0d5445d80210cd612bc05d82db09d62dd44738367096a0dbc23a8413060a0c3c61e8b3b14e62b640ab80b50d3a20ca249c2290e16124a25ac4b5093a0cdc1824475872e0d3c16b84750a1a20d225ec699106511d622d839709d614d401d8475123112c611f83e0895f02ec257423f88ba08fa257c45b072e292c1a7834d000e252c24e89ff08f623ec62b449b81962fc205dc45b072e13ac05d8309129610e420c841506de0d3422b849b05d10dbe1b784ae817702ec1cb80070e4e0d3c22e845706ce25ec17440bb872e13ac45a80bb000e1c9c1a786ed08ba12be1b382e881770e5c2758309129610541ed80bb0699126e1e38a2488b7126c22d800702f61cd2255ca850196297a251ca671781126e22d800702f6126a24fc0cf176d12660678ab888c31c4c35f85ab0b1613f4302853b0075116e1cb84eb0612252c21c872d08c6118422d849905d1126e0668a67174112664f6841e892f315c24ac0cf1829124e0ab850088f3000c00088ba88eb0e5c03684a11296001c393447386260b2216fc87b05be06e2238c2e511221a9c1098d5710a911b609288910cee0f946bf888507c10cfe16e835b067d111625485908887033c58c428584be0a120e6c86b039a084221fc4d50a6614d4255861a850b0a140c6408384be020a218c5450a922c3a151c713054510b626a8211041a178c4bb85a08273009c09c43ef808e2b3216ec04709ae13544688acc808f10fc26f8ad30236011c10383ef159e2b6416e841900420f7c51483e5085910ae33c8db502aa27ea023c04707df033c56543bf89aa19dc37c8719024603dc10b4047808e2b62126c6a31b1e0c740ad82591155022e18e808b143d092626a85c51b0a36340ca838106aa146c1e38308808f046c215824d15ba0f8426a83ef02a2056c0aa8047044e05345674047882a103c20384dd008e0ba41ee84570885011e51484d500420c9418483bf00a2092402343ef8856093456e83e1080e13741f7845908ae10c4221cad715be14140dc8ada8863046c26e84d5044e053456d8543159e2b7c56b84278a0a0b121f7c11b08562b7420a840f09ba0ba42138adb0b56089c1068213023613541f78a1f145200841928430884f109c2158add080e137456d85cb0e221c6c6c78db5012204f455d4427823610ac20a840f05d20e3c08d8add09ba16ec1878adb0b560a8c32e8502876b21ac29843018b560ed428142c58b5a17546c78db513f5093656e811b084e10ac26f843f15a616ac01083e509aa11b41268309061e0b8c35286a90d7e1b0428181f302aa2182126c40708da0f9426e811d0602110c15a80d109ba04742228227041a09f411282c5049a18b402844458a8611142e5446d8a860f9415184458e2213ec10a8ab681b3036428d437f87720dfa21fc4dd15b510ee2a485050ba910c61c78308884f0f9426f84dd0876109c218443b95ba0f9426e8adb09be046c21d82a30e321c4435586b103e6085455e8701144d10ee21d8af08857046c26f84dd0c160f7c013802107ca10ac57a8af115ee10ee4d38a2e8857046c01084df09ba10ac218caff161e28e4216c31d01160a1a215c11b00421374213cadb09be2b4c4bc8a28856b083c1088447048a0ad4112441d82aa072445643f58bfe233208dc11b07dd0f4649983b78c721e4208dc4dd15b60fd41e8815906c20edc49f893d161608cc155820d003e084c51b82871266287c6c786790aa2046c2d643b787ce2b7411982ab041a007c10983b687eb0f440ac8361160a2c0426e84df04662c0c57c82ab041a0f9c00f8213050e28ca1e8cad507de056426e831315b62b640cfc3e712d1056626e8adb033e2b741f7836115aa0c4c50e83130b56150c26a86f90e32140c27e815b0a7628a400f82ab044e172c2c684070c0a05641ef43cf82b60c5c2e187908797007c5c4419f86c225d445b8565033d0ede1438a28833f0d84119821109ba0bfc4d2819e86c30d8456743b58df21bdc355863d12560b8a1b0c36115a90b3616682d086c30d8433286810c661aac1da8a0b07dd0ed61b083ef0cca19ec3518d8f0d021aac6da815509ba0c4c49c812305c6140428186250ab62504584811b07a217521d9c05f02890ab615686b886c32b3c113815507de0ecc1b0867101da048a1d9cae701962afa1d3c5450a0e16b21b0cd4b0276071c35f8d5d09aa0c4c17d866d0a01046e35686b906260bec17e85e902360b8c24883a706c211c421484b0875b151439f436d82aa0ab450083478d72282a190c21b05250c3615a82bf04c20a42185c4d505a204ac0e8814b1426261a17fc1d904661c24063820d0422093400382650c6d0b7620c860a82ff1adc30881150822132429f83dc8147135433b868b11d6028c0bf42af83361b52038c6770d0201c214bc00f052d0ab66da867913f50aae26a8b6085471354013814d13d2182a052c247049a0832045c21301160292139c2b904e50a861b888a480fb017c1d788a5073a233c0ee8581031e01f4056424f82c6237a124c249049d0a666ce87d8852f0b5c6fd40d7863a2052041c18d0662) (q (ReplayFast.packedGroup 6 0x181457085ef13c61792024c0ed044e30640248c89192e32fc1c5830119450e2e64b82d9044e14241d58cc302aa20b44a6863f042615540cd861909ae2bb45a98117151101260768c1908b608ec024838b1926014c135858703b615fc02d8c9106c22d14215c35b059d0e2e0768c1908b608ec024833f844e0c06135820f042620b210bc35b10b1012622d82270092324c64a8c8d0a8614242d684d3037209346bf840714fa0f8c1ef844b07ca25f4496891507023244187838a8093089c10b8049060214244a18543196a0c4c3328a1d0d010c066508c9d02aa0aa6189830084932d2c541811715cd085e10b85090402087e2a18c1c842f328421581550b561bec38d808b042e008453f420182aa0b12024cc9f1966012465e4125849209ac2c3820f00ae084c122856b09ea087c2f582a90c9e0b44225818d0402065429a8125070219dc6bf833e847717ec1d584dd04760b6410481e688b732141138c7d08b631fc1358b7d0afe016c5708b4306b6076c1678c8283b72df4003826b00a608f422381db0bda26241ee445b8606321c23382d90a120a640dc89d10b9e2d0c2038da71a96197c53d811707c6278c570424989b6002c2c340ed983209240768cb71912325c656845b197e27641068ca3042614246cb89271b1e0f542d6445b86260834109855c81db09246088c1901da05642a5845b194e055420589d9041a084464d821304ae14246ac841d0b920f442e781c716922b945408d5d112a362a22dc54b13b20834109845b081612bc2ad850911b912be106821300120f94493445b8ab232720acc54b1902320c20584ae81db30640768c8119520b641d584db1956150c0ac89d91935056616c8155194e14242e4841d0b9e05645a481ff08b503b660c80ed181d13ee0aa8a010bd103b607689d9041a084c2ad85090ac232cc27d8cbc8ac31c742a18cb5062615766cb8a1d0ced156e64e8ca109f7055418984fa81db0eac00482d907ca32cc07689268587083410882130585092660c82d50492156c6448c9713b2083465182130a12365c6c785ad0756151c661455b85aa30642ad8c8f0a9627641068c8d0426142432b86c1075616cc64a455b8a9630642ad8c8102aa0b544ec8c9b0a120eac2ea8cab0cf202445de455b9832156c2a582d513b2083410985591b2e19d436085b3075632822adc2d50a9627641068c7f0426142432b86c1075616cc6434249983e305416a8c19181e0eac2ad8c93192a136c2a185ab13b208341088c8d0426142450f803d14fa0f9401083e10802112c2f082488ab70b541d58c19181e30742a189d9041a084c60985598a121c72155c2ab09b5154e18b8722864324d419045518a76146210dc21b041d025609186710cea363c6ae86bf0e261b0404a453d848e05b2298c1530b9e16b46a58d8f0a5704f407b89d68a1f1394110886f041e08ec14e85e10c0204bc136450d802205aa27fc3cf0b520f4227dc8890fbe048a179c419082a103c27183ff06f20bcc17444f991020b4226bc94f0cbd08a63808699045113062fd823a896b154c28144b1931a2302257c31311ba375c32c850507ca321c0048c8a894b0c4c26e8c871916151428284d30d56129408f8c84894b0c4c28284dd190e1514510447b880e11ea1fec45907f9124e01082e9073e0c944454483819a3212195c38109250ca6195832888f70f944ce444189d218442cb8441049511e61f2800888eb1ae46da86af0d46055c32f857b0a05119e6448543190d116e08b8a8088932d4c1c38cba88272ccc62383871891092e2cf824b0b4d0e36481845d07c10d36152853684eb0d341c68274851b0ef41e389e680cb138c1ff881d00ca0bba07fc4df01fe235428c828d03950fa600b805906910f0622b882686a30fec11f82e906ce0f8a0d2c34f06a20e3411f40c9890625aa03dc203078a01ec01f80c8820f0694083438b80420c1a1b4c0130e09097e207841506d2097c207838b16b612c212fc865047e0d3204dc25f01350ee617486ed1205097e052825f04ca18ac2b0437989c61bac23f86d0830b0afc0fe8184863f0fec1bc42f3863e0bcc17780010772204a194c32905d10e5e1b483fb16f2282417843958286032445482b9111d0da61b48b6a86cf1274252834c81bb0dcc194801301b90d2e1ff8008860b0f940f642b38a3206f415282a90a6d04e627983df02720f8a153c4f11202106409c83de84e336d44e94207819e304a0fdcb8f02b611220f2c54d181907161e6854d0c3906fe2a68c5c821f110c01d406d85ae0eaa01dc39700761a0c05d8c4b05ae13ac468810f072e13ac01d8727000e0c244a58439069a0f0402c8683095e0b6c23c8b75066e0dbc4fb806d03f6079415b816d01ce013a087c39709d600ec39380070612252c21c834d07820c3c1aa8059095e02ec16d845b066e06fc270810e837f0b8456c8c75185a141c1ca403b81760e5c2758305000e0c244a5849d087200ec20f41938196301a06fc0cb180900ee01d84e1136d00ee0c980bb060a001c4a5849d00be037c4a5845b072e0b5c275830908720a9c26d81c5099606fc01d41c5842208345c382b30b4106fe116895f04e1037e22d83050176001c4a5849d08ce0e5c2758309087211fc1a5805f16ea037c28e88b9099614e45278207083d037e0c984af01760c1422d80071296) (ReplayFast.packedGroup 6 0x7c14f826c814708ec016c0a3005a30541e68c19029a1b3460f8299023d05360248c19183e0cc4285854b023f134c3198874805b305c60a80a3005a0b540248c19023e0eac0a68cc71986141422689eb06b61144576414d85aa0eac0138c19184214140638983044e054416f8c1c823f0f3436682d518420eac076802709a61aac257830f023e3072016c049029a09ac49a820f03b2202c0c6828502c600b20a6c0a30092306460f814d044e17d44aa850b183a0f9c2a58915061e01dc20383d881470a4c051804904662e2445b8211003e0a7c17f826c853f0adc15c829f02ea1c22149c0a30477159402440a39836307c60a8c190092028c60782d905260c041f2830b04760eac26d8c210a0a085c48a830d07de1dac224c05711c50c2e02482d9183203b461085490876195c48a892d0c6a1b04317876b193a007c5b089df044e307423385ab0362101c2af81970b7e17040c142938092028c16c802716c20a4c041c4db045e08ac01381d91306020c18542938092009c5b082270272101c60c80a301da0f6416c88348147012414980a319110666576811716a5028e65682d918320eac1988cc309b6328c2848199196e0c4c50e857709a6112425a8a89022e028c5764199995a0b640a68c190662328c28484db0756330c2c4819915da0d6c0cd846d0aaa11c225ac15b0cee1be425a89328b13142410b819915d904ae1fe8321073e04aa149c04905260cc65be826b10be24d400381d902960a8e198818c852730540248c190546142c16c83ab043e0b641d58c0f09b60c34149822705550a4e49a8467080e0f8c1ef844b07ca361448a838105f2075c65a8293042600f2233c5cf1aba1bd42d5896119690c3600f876b0b9e17542698a1d122a1afc33c8cb504b22a0a151c0491832142c16c83ab09b604e420382a3004e0aac113846703320b741ad819b0b121b2c2a1867701461c845434199845624d409c8415004e08f44b28199061a074414982d1041217fc2f5860907b90c3609c8415033208ac49a89651016262420083dd12e60c34509851a87b306e41ec446783723282151c467190e31fc28482a30b9d16261ad819b1aa6060436c846c8b0f0b644ef458189ba2022024c049182115f60038b7c8aef0c4c28482e785f60b9c35983e51b4e1b9a2abc2d309c620ba2a8c2d30a03137c41743698bba1bc41b4424b85e6106448083df07ee092c46044d18026137c06e81ed07f60fdc1748417141e092e250824a888311041ef4345870e1af41a2437586ea0bc2252c81b0da510ce00b895884a315342a38cc480930aec02441e79842151460e40498092079c60c8c0f184214142a68200809301240f38c8102aa3064657850519520b641628545075632aa0f5cb49022e2b920f4c05703d20f4c21982d08093079c0248577183213442528c85137626f466085050aae32cc0f5857509ba0c4c0aa83ab1402002c2f4825106aa0d6c37d8ae90a0206d42a8455785aa27742be44a583ce012460c82d90756136c25b84a51832155c28285868aaf0db465c44a5894a320a268c1e7009213442c08589183507ae0f5892d11ba155c1ab8359085216361c2840c8b130b6460c80ed0756161e100836d0af5160616a8c1901da12dc1d5857d8aea08022bdccb90a8a32d22baccc10a8a32f2268cc19190a12dc64184a5101112de20c83e307be065c46084d1171622d425b8021066d0ab650083d505c5079e02482ad181e0cfc60c81e70ade151c60e456f8a1608020facd9701ee18fa0f3c3cd03ce082c130826705a215044f881f501e5142e2848c12855b0ab460d441b8012280433042ad8092303c2b78053055a055465386110d6e05fc2038411070227bc20d81c713e10ab60248c0f0ade1adc20382ac8837142c1de83dd0bc90ab60aa8c17055a25820c4c189083515be024856d88321ada2b5c05b00ae2d0c2158ae08acf325c60c8c990a0a2ee410a803d07ca27d20accc970ace325427181588acf306464b8c99087619e40ad80911771056660c8c990a0a0bb40ac881c8ac32efc0488cb48abb30741378ba085db0ffc176881d05de1274446437987fe207436883791699156e4a682c3844e0b0a184c0130042190419186e306110cfe19f89d88ab30c5c43d404985760122179c2f310390aee16988ae809301246084237853a09b415e82368093303c02482bb079a1b3427acc1909ea3082257c4af061113d6282820089af0d6c36544af8702271a15dc0490576322465f82d91832331c2828c9702aa0b142a283ab19850aee15d8c1088b729f45a282d9022e085c57142bb8092306415d822708b632143668cc10a0a250a22dc049181e306414c822705b208ec4a1438b87ca0c061f08b8507bd0aee0248c1b181e306416c820d0426136c26e81250e3a0a662828c2084770eac0924159880e0c3c40b41258a86152466240ed8a0a14246524049982a03b402481251912325c19f8155044e306465185090476330c2a3863e824b01240768c1902b20a640928301192a0f9c135820f0afe084c15d8ae286030cfc0ac42999832304411381550a96304c284863e82b3089c0ac82d5053231fc1d58c8707ce09ac2c3820f00ae084c57082bb8b660d6c15d429985aa31f42a585090532173c32b84d31686352c3608d7f0756197c6438a7b07ce16ac0d88b7b0abe))) (q (ReplayFast.packedGroup 6 0x32c5d4433f80760632027c16d009d097e19f80cb0076097c0c6430d80420c3212fc25f174d0c364d4823d0c161054249418d81962eb20acc15903190c2e327856305a108ee0aa823a85df032c5fd427589be0bba12fc509035307240aa8dc30c3106362848298823709ac0d481cf031900ee08d803b0313118c13a403b831200ec613828902350626087803b1851046e01d84430616321201dc03b16be00ec08d84430312292465441898236110c01d8b75196622941aa84fa8077097c491825f0236110c5a7803b07d232a201dc349007632cc0e488e70702062212fc44302360d14186836108c6097c5a4827587c60f841fd836b086e09d212fc463067207240cc8ae507c605ec1b5840704be291c5bc838102aa27ba186c11b06190d1608d8443068a0ddc144836086ef0ddc01d8b4a86ef066401d8ae6868b0d1408d844305120d221a2c11b08860d24520834486c32ba40cc8b4e8693234c64f4345821e3272198c2710ba90c4645186ae861b234c60940d782ae035a164c31505910c2e08d88f285331a0434587b0847719dc34089fa8237046c4918a6683d7099c108411b91a6046c524811b03d6033c0658b5f158507ae08d81eb16be033c24d805d16360cf42398676828b19dc340852a8237234c14c811b019e2cd406584df028a2c9208dc1eb05ee0c2c18680cf0236243c11d8ad8861b0664165430b85960a640cc8ad28597032c5d34037806e191433889d68533234c0f580cf05320b2c14481eb05ee0b5c59d8199023620ba165c1eb019e0a6414482ca85bf0f8c23d83e085972cec0e4815503320c4c0508b0b0cf6106c351888916110a6606781eb18960a26347847b097107ae06781ea83ff004c1a441eb83d613ac0ff8c60849316642f241ff83d613ac0f5846307c60f8421b81ff09d2108c30a895083ff13a40ff823b89aa051210fc46307c210bc24289b316f107fe231889e828b118c1f183e1086e0514001836b06ce0e5a0f5c10f18c2243c520892316be04dc1b08b37188e06660cd89be81ef055418b83d101ee02e2051c091005a028c60d80cd09d2152c5e241599afe25f2092c4eb196503ce2768c928147028c048802d09da324c0668bb881473064607833f0add02565e18545178d024604884e90059024601680a3012a02442768c970a923262048cc19005a028c04a80f3012213b464b40f38a0a13b464c4091861a025460780a3005a30642d68d8f01e607ac1bc81250ac202442768158812313542e78d5d1aaa369c2d686b11b1e13640488199002617240f6840904760f946a782de8123294c0488a86824b028c1bc8095181e00b40ad84ed192a29f4009856681e7087c0794095981e028c60c830d03fe0de40928155012a331c5e28cc30a0a16140484095812a10ec33c855c812b27244e58cb9178e025466241ff814607fc1248caf0a9232b2124c30d181e05540518249196e0c4c500838b05c509260518549184107fe60784f5014700b460c80a303fe0a242768249191d0a2627680f304d62df44678057168a10ac57141ff983200b4051885f04262764113882d03fd09265be885f0de20b2c14282890a5a23320ffc26b16fa217c2758c830ad6320437882cb050a0a244dc40f389da13ac64840a3805a13a41248c0f005a30640ff80f3014608ec28480b70b5a134c6aa86b10c6635fc6ab8c150332066c36e419989aa136414c801303da10241f2819905be045c55c837715d50b7e58b837716a10a6626a8a871512294c5158215002e0c1401e423b936226bc6518ca117760a6404ac21502aa068c44c809481e708ec18580f305be13540f583ff103a101c27f41eb89da323a079c4d902aa03cc18881eb0336156a0f5c1eb07d6004c00b8a2a83d707ac54043118a120e1c1a281c90896212c4f740f382aa04dc015855b02de06541a58317195a11d400480f30f222d9c28f85790b0621b2185c23b0a12080405b82df89da323c1b48a7c816f142426986330b5a1a8c321815b062e00d42e4898f016d08ee26a8c9b07fe0fac40e8013080e13fc53f41ff8492303c0168c19061608ec28481ff043e13b4162cc970a86325210fc31309a624b431983e5131e0f7c203879109da116a0ffc50906260f3426c81550aee0b141c2838705be07fc10f8117053e066c1ad8de483ff142460f8155062621ec0ff84751382270c33886a50622275c2f482e30c6203541ac83f28477328c650823b0b560a641898155058a140c49b86f88617303c124802d09aa0c4c180c3fd0bf600241f28b6707f215c41098753032a251c07983c307ba0ba43878038853313b464642878a12066c1ad8470849300b42748c0f005a3064186824909da3242124cc9d0a1213640aa8287194e0d2c149841d0a6217241244287993a142426c84d5050e0a4c20e853106010a1e64e850905b617ec004828716ce0a642b881c904260c2c050430d89d600b2185c6510cf50a1e2fd800907ca2d9c6fe82868603136410b824885bf2d4c2a18b50853f2bac2a18aec8533329c64e824906b6066c00483e508e10a4e65b8543196908ee65185431941087e5448543150d058e337843e824b04946618545198d053e3198d7f0811053626f82d31069047e1db87208147087c60f402d857600b2024c0f516b61002016c02d00920bfc051802d009208cc0a782111172) (q (ReplayFast.packedGroup 6 0x4dc16a84eb01160eac02240bb8a9234c2045c027008e09dc045407f8b9214c451840738a9201ca013c027069a308a013c10f004d011611b82b4804f011405d802702720d3403f8143004101fe283807e82870e840688669061e20ac19b83c9078e105425f833f08d2095c22283e1015a0f940e388f505c504e61a68c36804f011405d8027069a30ec5348509063a056c43d8c3f09ba0c02013c021004a050c61b84f30272009c5b08407044e0e0a0a1c509022633ea022c021008a30d205dc14304aa0a1c61280bb0a860d4c61740bb8176008416185070a1233ac1d080d10cd226a41878325080e0d4425642c380422dec16180bb042e30aa143c0bb00422dec0238391077e0e642a48adf033631bc143835b07ca11b41f082130896083c12b8724877f011c283850918dd0e662ea8679067a0b0a1c8c047072215246284391808e02ec0108b7b07220e564748c4887232b4410b8c4884ab050c0108b7b07223114613839518ba152412a4395821e09a212acad304aa17221c8c143008e309a0a1c021072201740a14391871e00845bd839119ea2bcc6668cfb03360e5468485490a0e1b7a1cac0210742034433489a9061e0c9420383510d210e461c78391072a0e641ec809101962f221cfc0cb01210e6604880cb17ad0e566798cc90a120fcc2a1835319fd0e460108b7b05850e3e0898020870b12f432f4143804200941cc814286a31184352434f8a12141c69f4327839a335a183ca171a3509de010805d0732118c393423f82ce36ba0a1c277069e11740a183c5047e103c183832711ce0e521a6c045004102160128084864b0c3c19282e307ca100211ec549069900864e2810f004104ae1c88c1e804300840c68090804f26a4013823d02550d362a18d3c867f084422384cb069908de11b831b841a22e411282b704d90c661f184b107bd0c3601e8b52837306e45cf854517350b2e1658c1280432714010424b9a5e151469941db8a860cfa03bc1af0d2e000c0c7402180ee00840238b2f004201dc2b6813709d6076c02382d51862309428482710baa150c1d58c2e80430ce41258020854f14242828d148373150c1c2402186a613ac15d802103710736284850519b906e619c808b81b20242033c5051a49008603b802118ee31ec0aa8545084d0086275807705aa06e44d482a70a1214146288c5d02aa16ac045810514f2008448b8449047a0efc20a85af15be1aac24981cd06b611bc21782e11032239418c831b00cd0a9e2a18200837305540dc842718f107462a28c0c8107020c0dcc54306a103d607a8d230a86349207ac5490a8a348206cc0cb1745020e63d854518ed01de5b8895516e2009c2798b61045608bc09c840f05aa020c26d80f50372036415f826109ee17fc11a8459061a01da06cc02709e62d84115822f0272103c168822503ae15040e8820f071e0e7c0a58079085e03620dcc72909f1020e5b8802709e62d84153833905aa020c468809111d22dc401384f316c2089c09c8407054e032c0dc407791e201da0dccbb303722ec21c8c0cb17650e162a48b9c8707316c0dc8c5886a3152463c433f8a92302a197c0cb17b1092e277824a85db0b7440442c385ba26a2125c24b096d0ace1598d0b0a923432159c5450a86343a03bc0770b76103c1cf429189c2202207ac05301ea182c0c1840084e70e0407b425f8a122a7a12ec3810d1109461fb835084771384159420389c60bb20c2c203030903fe1b580fe846b17b41484215842a113a116c1f704e5028e27880a280f312cc03c41c584a215d20c1c3f716b505fe0e286ce82e30b640064005800a05c2088c111065d011e08e804681ef141c0c140a3856e08d2041c4f3010501e623f897307c101ce2a18cee808313ac16a80730742034402d81dd004a14d4055818f078e010403c88d6810b0e44409404982fe2022023c049008e097c01d80a3010a032c1168bad0a1208ec0aa82d9156e045c34a8a510bba03dc18b8bb1080e21ec2208bb284770db45d4422d82aa0fe408ac509175902164ed82ca8093011c204825f0076276c6348c4b02aa14241fc8ad900aa012462b801707d629cc18b82c304760654323803506f60212024c1551342267c189823b0c661aac4b082fb0bd20b8c1c2838306b210a4206887b083631c2023c33f022a097c116802504ba011c1f780d10cd20e84415841500922b4c47c805502850fbe5bd83ef15a5011e12e825f004a0b6c023805516f6034433483a1105623e420a814284bb055412f83fd004a276c068866907420c3c4158407083210546278049188a0974568805516f623e40a1425d86b60b84352846106a63132116c03b0692028a08ac25f0856009401d84eb01a219a41d089a90872097424e841f08ca184426e811508fe14e4466822d085910ae2048c60867f00ec19f80a2881300ec1db43fd8a120fe60cd855b0b910fce6aa85ad1aae363c15743ef86460342023c04713510f5e1ea83d71ae50e5e0668bac8587054c161422d845a257a0a2c1450c661aac1cb84c2828b054c0a242c3920a0b0c29843d9850e19cc1ec43eb85a636a21f4c40b18b50f6628483430d761b0c6c78635055d0ede06780a284bf00ec12f80a2868335c41a04397880e225c4a440638a86018a12fc25f0717032c58a4377857631121b0c0cb14a10d260658baa868b) (ReplayFast.packedGroup 6 0xc4209dc13d0276089c0e382b086a3101c3dc434f960e1514581434d8052256a195c35318e907d60aa81f4862302d4188898e86130fcc56c430789c626da11ecb950a8a2e620edc4eb0655009e0018026816308f4058414383b6050a079c09101e50bfe010881e80c30c1c03042f98042264a03cc4bf00f10bae0078cce8227044c031400f801e018a151c36909a109ce22685070a9a175432b89c70c6a18bc139429789c60c22141c5070661069616c84e909b60a0c1c684c506ca0692141c3f705d60692138c39b0d05086e2fd85e70c2e086a129c545128908ce6da832683f3141429741598a120e1c0ac416384e20c9a074c2ff02c5018e177806280e701cc678854519d9018e0318b2f01d2018c0fc8063184e018c0c580e9185a08cc0b18c24846730c41198c2b070630cc2a4834c8467142429785430b0e30ba0fccc2d03c30084614418b846622e410882ff0aca13c413682b7057207844c5870881d30a0c031c0630147159417f822b046608444ba84f1116e16944d285a103f22022031c0a30456018c074817704a6024449784ed167e2d0459c825b031610ec2a48d7f0c6a195c31780bc84a703a403182ef014608ac0108b35166e2cfc5a085490a0e02040838ab1052e28fa074c063014608ac0748b3280c70bbc051822b05b213b41c181b105462cd45998b3f16720f6416e83510a9e018a10ac5490101058e15180e982c60a8c17c40a3814608cc10880e902ee0f2c2b288b709da2e1c13685a1057207841298708816334ec2a28d3e814703a411580a305de08540588587069e00841c783910a86040c63682e718b50e4662c8c6b070e0b9a1c7c52f09a6288c62a434f8a12063210ac3830b0e020c10a8c21182a0d362838944842b0e0c2c38083042a032c4a28ba8842b0e0c28381e981962ed2074c22b014600840f48975046615941e582ff071e08542098c4901d20b9c62240e98aca0bfc628897504660f2c1c7821504262e242ee8c4d0a8a03a210ac21304be0f44203856883d308ac010821503d202c417c8c51189e0e542098c4908a623da17cc4ed0042076417c8b8507be065c46084a10cc50be601083e313ee207a0f4c2150456028c0b181e9080e0f8c22e840707be0f942768c4f0b0e0bbc1a68c4d188a0e0417c89a70b56287453586f9003e13f45b0853b076907a6051822b042a058c62782ef03d231145118718842b08ac051802105460e0c62784131892085420383df07ca0d3617784031889085615186d30d6a18f40f4c4ed0b0e31342d585cb079e089c535801f16c105262a1852e814708ac0a481e9116e08cc2b282110b0e028c13641e9845600840a48c4718ca0bbc62981e918be14242c38c630a8616b410a8baa83d30084632838318ce1524283834f0b5a0204126834c829313b401082a305fe07646338c6502c605242a48c5f03d2141456a82ef042e314a1c7c233042222dc4ba8877170e1b6c0fc8d42829302940a4416389da026c0b18622870706c40108463103e264c30a84c88457110c39a41d588860e0a0b1c1d900be19f40ea84ed04560b440b188768707043c63043538a8a31c21a8c3ab16790d3e08784ed05ae0eac631434d94de0a5c56a43478aa629b206fc54d01bd019e1a780671a3903a60748a6a84bf0d1c282825e868f2ab42838a9c867f033456442a396fa001c49a81d904d6255c151885e85cf0c4c17343278d5a0d1a0e6c1cd064e141c67543078672142418343378a0e041a190ca1d096902fe18b80be85df13b415d41b58a5213740da419387c6064c1f040bd88a602f20d8c4ed00a5064e20383e51bad056e6e38832817f056c4444089817e0222007c10105de312c177800f0aca31cc00784ed0eda089c38b819300f608bc0f1825d0c0a31a4638850903610bbe007807b076d097629983f51425067e189819e83270c8426e85fb0a8227ca08fc0cb197903de0cd811e81bf152c69940bd84ba03da058c4ed0059020628383f2801f0404089800f18c202ac007c0e500f604dc19b80f3163604dc03d833701e620fc2358c2d05de1c5c0a880810326096c229800f01be152406585c91585020606f81930a92032c05b8a5e801f045c02a80bd001e1d540408997016103ce079802c866f01ec276832b819e00b2192c0cd17690c765d580cd18c107962a581e480f724a4276805d073a078c03d88a4815703345d5407b804602ac03d814a863713840de85188603121c1f04297803e0a5a140c545020d056613881590d721292083c315144102c6140826c8003000c0008b65020e02c2179c41705d101961b586f107820192166c31b042106d60da857e85872e8c4798482856b193c166428786de069207fc52101fd09461b584df0026037412882f484ef0c5c13b41b591ce0dc448f86e1036a02a44c24283819a127a032c065098d07fe02f89e503fd09de19582fa84ab36fc6a689ac81b3036460741d1920e30120c1c02118ad049601082f7024a00b2042c19b0301018668d85071a79009e27080af026a06bc03040218042009453280210082009c0e884e7003207b42758021004a02140c1891683a30e3c27581d0846f011c06c41d1804e0084012828305e6021415a8b5d07ba08da095c0cb17fd009e013812a828707446044139924a0f82045c0cb14b501161ee85ec804f27140108041004e)))) (q (q (ReplayFast.packedGroup 6 0x329c00a8ae706b614141c2815b044e21bc2bd409587e215142e840878112022c03c8089002a0b6404a80111a9e1434043810d015e0c4c04f4087995e2d2404381f9021a306204ac09501ae025c04483b3002a01e416c807d0132139405c4099950e2bac04c8b50812f138404480d701c60ecc2a781cb121e06bc04b896e81af008404a80790ed60054044809f012602be60c8aeb06320d6c50c409f9832153c18c840705fa1abc6b6862910d22ae204ac07901122a0418b8095012632aa04ac079195e022408e854f0a8a025460c83b30136038c0e5848b121e06bc03b80978a4636f204ac3390a0a0d4418c4079813a01e404480cb1762024e110812e80f3022403c808b910209ac42f821906a501e6044808b00220434049854f00f1024e044808b05b200446a780cb17ea2c7c2a281f9021a2fba045c089002a022c04b809511a6276411380cb0126297204ac0890116153c04a807981120c6416f8407093a123c234835500f2218a04bc09713b2276c11380cb013e024c1ad82cf1479027e0498a26812f0ce42a780cb0632101c05783ad1591022e00a80890116032c5f780958136038c097809700ed022e04589db0196296c55e813d163d022e19c854f0632101c0658a5b17ea1e442a2850511c1022616580890a1a004401082d90116025404f8c1900de2d2c06b80210af60a0c65c409f8042329c2868cb5177e0fc400a8ae7079a14241ad899b05ca0d04225848d0d4e1aac1f183e1080a355c492843708de01e4217809f0b7217ac22a82570dae1b1c0c08dbf0d921cac0ce83890bee0ea419688bc813f14242bd84d2812b0224286808b183a022c044850d05b2305404a809f01ae306204fc0150a12027c1798ab8813f142400a850d07e20bcc189899d1442101c220829e812b02240458c150a1a004400a809f183201bc0778bc7012a0a0c58b40ef802201bc16c83f101de141c2708b6902661aa410986c103e623442748cc681df25142a2816316a9027e19c8319080e027c057c35b091d027e1d68aee81170274044808b0a1a032c5d8408b8112022c1a2850d05b202bc065809f01dd02be00a80af01960a2456040af802a1424065831314420a442a18ac6815b0b440de823e8117022400883450196022c283837b00de0c9c2708b2b1b6a18d40e489ad0fb205441138daf02fa0842045c25317690226165808b015a022c044801500420b6460a80af0ed6040c272882f0a1e064a081caeb05be118c04f8c18817320bc28740af802a02240458c15017202bc2a781a707e21a943558d5d0986101c1f1868f0882112c60c85091336293457640b980421dac5298a2b0c520b7c353844b08c6369c3438c188117027404481030116041406580b90a1204ec4378227012504ee1448bfc817302e416c813b10de1394110882f098104ee17982a717f902e600a82d901722b12082c2d90196298405cc4e5105e143c16f408b82060b6404580cb17e621bc2728227105e143c18b815701720f8a081c089068a0d8406580af8a9e005416c8ab7015e1424077cbad01af118c202821f11a102be18a82a70326112c6c08bac813f142417940898596022404f80ad8042305a04fc089013b00841a44089811202b404e8137013e307204ec015013a30842838280813b294c5158a8b0a0e151404e8a2106620d541ad887f114a3062056cc15011304dc1a2808901962ec404fc86f0442083c14e826d057e0af413f817304450226065839901110266193864901ad02260658bb5066e2942043ccaf0a8a32aa02bc1d3047202b200ac01505620054044808700ae06b44b785b1012f086432740898112021c0d68846810f021c1654089852200540b5838c810f044416c8089022e0c7c0bb801502d600841488737015e07040a8816702d2084c10e82d106020e3413385ed0422117c30b8227054a0ca42f383630bde14dc28880870166026459b81c90fb21a0433d8d4b013e1ac404b80ef0a120c442668d3481df09542e780ef052502660828021027619ec6da86b1036e07240ac80990206133463541b7864e2e042668b82814b079c1c58094811306dc44083a700420c7c00a816b026e138439b80af03820294438820503ee022428c851706fa101412085df0a6d0e9e0db81370572099c10788710e6d0e6e0f38baa873315145da439598b2151462e41e78196079a1c8ca790a8a29d2180c48106010e361c68021170a0c621c6c3e1131a0bfa1bac54304950ca60108990836f138400a816b0266087410c8329036e183c1684329802a04cc10c8137057205cc39b408980aa00540db808905a10c7e00a82b189ce07b409983f7043a08642e682b1071a17b418f845f07ba0ca41ba42b1826e0054158438f894e14da1c6c2d1036e08fa1c1c87103e10cd64178bfe85eb055c2ac428d86d62ddc33f82f5066a0a3439e40b9880e02e20bdc00302f50dee283850918010a9e18a8463032502761d383f1013909de5f6850517c909a668a85451a25091e2e786a31b6a357413b418f854e09a4688412d983214145454109804220246324057835a015c1e9812d086a063c106824716e60422179c35b0626123c40d8d8084670bcc01c40938466197a002c1af0d2e0014049436586b60b721a9c64f12150c4668b85091a6d0ac6273837b03821cdc41c851901f205ca09ec157062e) (q (ReplayFast.packedGroup 6 0x365c47e86711aba352c17d80a10702071c6c58a7280f302b427d404d80f20804023804c80ff035c04c4079928a011c0418159008e01fc03c8b4080ff0f6416c804705da045c0a28390809b03b4023832a805b00b403f8017802e005401680d903520214026801501b2011c049801501b2011c2a68549047a0c1c5cb4085802a0364023817701160194042408b802a0364023806509be20240dc4017805a005c03fc01501b206a459a404d802a080406c4017805a005c18e8b370662005406c80470c32084c0268b57073501360e48971008e1e6c0cd8a3306d20d3a00bc02d009a005c19881a0802f005406c804700fe02f400b80930156033469c84df011502ae60380d70156300205ec01501b2011c049861904261e6c0cd833f1619024e0498b988157138c045407f802a03640d4854d16750136026807f16ae05dc00a80d9008e02161668227128501fe026807f0662005406c804707e62ad203fc04d0662013400a80d901022ac2026c01501b2011c0268b5700f22d040ac8c6e80f3151459e815918d50136026801501b206a400a80d9008e021455a404d89be0b4c2a4801501b220bc0d4801501b20214559402d805a01fc03c8c53009a315c16b80ab022e02dc08f404d98aa315c026842107d2011c05e80c1022e11ac3b2844d18b9030602380df07e62b4a05ec34718b5013662a8c57015602dc05e8211044e013408f40bd84ae13a4023827318b902de02381be8157011c0df8ad301023172026c5cf0c7e35746a58151027e01340e3830f052902160cd810d04ae02143428d8f067901fe016855100f201fc05b82d3022e02ac4fe80cd0aa62eca05dc047017902de169811704f60c7405d84ab016e31a205dc04702fd01fe03f8047019a07941f9849880ff011c0bf830880f300b400a82c2805b01e4016807f05b2030408b80bb0229030608a804715a6316c10a8c5c8177011c62d8c5d0a92047a018c01d05d20304018407f827a0194023837880f300b416c801500f200ec0758077027a01fc08b80ba80ff0a8400a803b00ee01fc09e40eb949201e205dc5d50cf20fcc57e826f157901fe00a813703f601fa03bc24b00ee02ea03cc02d002a024411b8015012205dc166822700f2250c065814280f300540488073002a032c6aa85d30baa18d45ea8bd104b62664075845306aa06542ed86070e3d015e02b8078805b1604016812f027a005416c8117007605dc40482cd044e275416e413d802a0362097c02d027a005401d812f022904f602e81a4805b005401680470276309a024c381009104ee16c850081c72b142a28ac8805b00b416c84e9120e0aec08b80e3025f0e5408fc53114d9045600a8c26805b13a415d82d9105e0b744838015005a045462c8c5d0a8a0fca08ac01519c2338c6738545012a3552086c211044e2532071c01519be338c6738a8f0a8a038a036c06d08c625442cc868e82170fb4206410588ba09c2002c0110009040e16885410635027e270809f011206f4130821d0bfe0a3a077c219084a0832076c0cd01ad039e26280e681c7175412385ac81af151c2a68c0a817b153419240b98a8e2e72057c3f1023d02b61ad8ad8813f086441b40158886005204ec82f1809005600a84a3002a11da04ccc070a8a300a04bc0cb0389025612d8d571b4e174c05e4093819a2caa045c14f0531022627080ac80f310c458840778a9e0dd202bc5450a862c4a00ac0150042305c04e8015802a006427381330432087402b8093002a01e402bc077002a00640b58089031230640458ca102b2015c5a8408b802a00642738089031201dc60c8133042607b41f282d9105e015c609850902b20c32044c015003205ac0458077002a022400c816b1839022603b8c1901da005400c84e70266084c0f683e505b220bc01e8c1e80ef005400c84e70266086410e80770112024e13583528113005400c8077031205ac044808701962fa40ac8057164d022600a801909ce01dc0c48133042607b41f2809300ae032c5d3811505b202240ac803d1651024e00c84e70266086410e81ed07ee0fec08c82d1037a03e428c83730465015e00c84e70266086410e81ed07ee0fec02b853f06e60e4c18d808d847607aa02bc2e907ba12a41d186150bda015c1684077802a00640b5807701170064273802104a20a3203bc01500ee01e600c84e70266086410e816b05b206bc468848901f2148c1688265121501de00a801902d601e403b8015003205ac2738079010e018416c80cb17d220bc604814308a610ec6c686350115021e0658bfc80f3005400c84e70266084c0f683e505b2021c00a801909ce04cc10981ed07ca0b64065807917ca0dec044c03d066901e600a84e7003207b41f28133042601e40658505011a00f40448bea811b14142a280151aaa26646ab808b86aa03ac0ca808c811313a41514079802a00642738133042607b41f282d900f2021e0658bed06f600f44178c0c80f3005427382d9019601e452e8be502ae0c5c1bd887b066901e600c84e7026607b408583f70042151400c84e713320d5428a862705e101de0658c0a802b0224045802100f2021c5df8ca7002a2b9c0448cb900ee2a0c008850d196a043460c835b0a0a025203bc087004201e46538089012e306404d8077012632d203bcbbf07e208a40e38076812f021c01080791972) (ReplayFast.packedGroup 6 0x1840428505123e28ea042c061123e28d2020c0370082001c3a040798a0a2a6a020c06100b60fac01b89e1032a010403f800700f214145f78bf718322f745e8836d019e2fea03ccc0117c22f545fa807917f100de1cf822a8017233c13281dd1459001e00388d300c1001e003800b00c206bc270883900062df2003c0070016018401b808f010a06bc270890b000604c40e78172811f00440d784e1121604d4033c21d0c9d00de1358060800f002c030815d000e019c01b81aa80cf268c005400780c2002c003806702be255a033c0610016057401b890b03b2018201bc26316d9002e01b80610016019a042c655056a0ae4185404f82720f841f1898d12e5002e1358b7d0422083c1228003119e15f403f89310236013c5be826b023608d400587af043624c4108820f048a089407e81b3050a17fc466852d0a4e0aec28d897f0749019e030807f14d101860428061008e04f2030c06700c2021400a80d90042023a030c06100cf025c58e4061812e021400a809d04be073413b818f09be004c404806706d2018418281a2813b025c04e8b5914b102761288c44812f141c043408f86da2482043cbb501963082042c087010a023c049c07b00c5023e04389b50109022e04788bf01ce0cca043c0870a120b2a043c0850126025c043803b004213cc045800e813313844d181bd0085021e276808b001e018c177801f16c21c5c0a88227060630641a28087055204aa04bc0850126097c55584ed012e003c03181130606014c3b68717154a2aa426f822702a20aa4550409789da2aac27080970dde136a04bc4ed0f662a9c270809710e62a8204bc40b0626067c6eb84791551024e278818b0116159412f408b89c20382042cc35010a142461d4085986a141c04286f3193229f40458c8f04a2324a045c10f19220a246494085819e30d428380850456022c54d82511a05022e0c4832e810b020c61e8c350512141c6214083821e30e203fc10100c501be1928c74800300545e88bcb0a12000202ec4d51275015e0658c90809b005466f80471a4d00de02380d8803b0774467807d073a0ebc00e8126806313b461b402f88220ee2016c54519b100960188025021e00540ed40258062043c0168025027a00c420e84eb1aaa011c010801517322e3404a8124805b009409e80310042011c16a84eb03520eac0164025827a00c401b8025017614c416a811713f900960188037027a00bc5bd802501a20c3c26986ab004214c452f862900dd0096023802118ea03443348439061e0e8401282db11f236240e385490a8a011c01082d5014219ec03780db03a201fa01bc031027a00bc0268201008e00da026c02f0062043c0188025027a008456c805d09d6135c634403787aa153456f805d01161aac1728c6f06aa229a017c031027a00dc0268495008e05dc01784eb00ad00be21980bb019a020c00a802e8107175433c80cd008e22b409081c902f2043c5958b2309d609ca026c031027a00dc0a6804d033602dc36f404d829a2b4a01bc031027a013401b8b7b002a043c09284eb008e00840bb815500ae34b45bf825b04a9015e00a8137052e190416680fd0c1a0ec4061853c809b13ac023802105aa04dc02b814d154620940a9804d1159015e01b8433030500de01b805709d6011c0108ad903320fcc5bf8297005901be275802105aa0eac5574057804213ac02382d501a200dc1918afb07e601361d58b20806f00dc010815307f22b6201bc021095500c60188201000200da018c001006200dc0238c670a9a318201bc015185100c60008031006e011c026854918cd013626e810880772eac0658c16806f011c1cd4031800200540f04001827a0004100402d847a153405c4001805a04f4026800106da00dc01880150076015c14c806f0a9a2d02037c01500760b5c5cc8549120e2e5a02bc05908e500de016804d027a00041b682d7022e00dc33b868100ae054c2954057802a00ec255854d14f100de1b682d7022e016400a803b006e0b24255854d14c500c600a803b00fe005401d8096800300b409e804d00020db401880bd0a9215340cd805d0c9a236c3558633062613ec0d4896105f60b8c1ae835f164a259c248810a80630db400a803b00ad000600080310cee1be402e815514020b74042405d8d1619dc157405780ae2b0c2a68ac880af033456c4037806e0334255403180ba11ca000c001002a00ec0bb82cd044e00c40cd89cd014900c60f380e28003015c00a803b01da0e741d7806f002a00ec0bb80310d020b34113813f038e0002018c8a506aa0ebc23e805d02ee1aac17283e5012623241ef82cd099e00c42088082812702bc03f4057802a00ec1c8815300ba005401d82d7059219dc4758056809b01341cb804d027a00b41b68c6881170d6c1eb407986b61a8202bc05705ba20ba026c13d040200b409e807906260554156815506260134023836d09ba0b6c00a8137180e1524602809d09f606a4105835506b62c94561808b08d604a40ca81bb02da1d342eb87148117005409b816f04861d2203cc02d027a0db403c8047035213ec189815506ae0d6450086c505c6033406a8b9912ce258c6cb85490ce235744b0858d05f5021618981551b2e140c17182130ae501e6066836d00f100de0a9831514020b8c06980d5006d01e6189815514020b8c03c80d301aa))) (q (q (ReplayFast.packedGroup 6 0x594015824f05ba000c225899506521cec4158213009602cc1a2802718560d9403c86bb0c9635b403580f10bd22f3a013c011024619dc6bf8079059619340cd806901e22eb200dc4ed00c6078c16c8023055624d412e814a802724d4276871703c61db412e80530f66181430a86110026024c03182ff006e1c5c0f184590bbe015405b81d703fa08141bf851a8027006c0108c3f002634146688a991a020c4c1908040802700842a18061004e004c67c824d1529004e2a180130d7e013405f8a92809b150c009871300e222642c5402780422a3466580411991006e2dc8011008e006c0128cd880370084013804d003607ba013c011004e009466d4027802200842a180270c661aac0128a0b19a9020e2a1804080ff151461f405f81f60a2c381405b81060104567802b14d10146664802519a500fe0108b8505f1007600e8b70805300740144037804613b43b6871703c605c4117822d014e00fc05b40298b0e2dc200ec011004a0b2a008c029002a004419c805f003a00341a28088803b00a40088339002a00dc5d880110052005419c808900a2007402f808f00fe022c019805b019629441f58ba8811f15140088029002a0ce40448051008e07a202fc029003a0db4028401d8052004419c801500420d24044401b81363392008c09d020a017c0da82871056023c0148015003a04dc010801100350276014801501b200a405c80150112032c01480471802151404e40b998d60034014803b01720db45f740b98052005401b403b804200ea028c13d0051006e00d834c80230074028400b8022002a000c2f7000102de0118278816b16542b840af85d6008466540238046018a056c01909be03e42898383026902ae28e85170786194a052c0a517be084c0068c3f09ce00640f683e50079029627388088143032c162400d8696155c1ff802107be0f8424e842310560032002c00503e900960028024802f001400b409d800a080204dc00505e9025e00282e6812300140a4408b800a14ba043c00514410216002899a8107001410b407f800a14c201ec005007901f600285c880f300141a14071800a24b2037c0051ae5019e00288dc80cb00142e84061800a16b2021c0051aa901060028106805700ac08b4035802a2dc2015c2d90455009e00284d2802700142e7400d80ca080a005c9a302c2007c04580428013118c0278882800f2514002c005001a0182002c007000a004c2848c470042312a003c0130a12081a002c027000a0c54009800906760b8435286bf0702001c17b85090672002c61a841309da1c5c0f1815110fa14d2004c007000a009c18a80130a12002c0c381c307ca1abc6c786a311d230d400484ed189a0f9c62587b304b23092003c02b000e01fc0028027062a004c0058acf18460d6c434829b0d5a0e1c33c8b3113c20654390402b9262004c282800b000e01fc6214029801a2dc2013c06100261424276800d06ed004e00580270082024c37980270082024c00580830082009c049800b187a0014013802909721a3c1f284071236009c014868f080e248c0c4804101260364009800b000a33cc07b8af08053009c02080930026002c01a4013804e234c013810f000a00ac020807f00fa00a40da805f12b6019c009801a80cf010403f800b187a002c37940418082001e003806180162dc2020c041004e1384115818908c605ec25c868f0bda05ac0778925131a10dc4b981bd06de1472020c4e1004e002c43b80359886141c61a4027831a3062007c90719ed003603f8007835e13840078003026a001c03f82c702ba163c063400b801600345d6800b027a011c2828bb4801b001409e81530056003402f80710c8e009c164804100fa06d459a8ad3016a0c5c01a4041800a003402f813d00e2009c31984c707020c5c17d4027821e00ea006c00b174e04f4023800b0a0e2ed2005c13d0456002c00a839e8017011c005805f0026017c01082d9002a04dc002802b00fa06d4014801b0019004e16c84df098e019407f84da8017011c04385070595001e0ec890a800b001c0058505000a01e463340058016004c282800718ba002c282800700de01840138085000a03641b680668027002c26f806700c214140138085000a0364003801305a62ed44178c7b00de0da40f68c7907ca068a005c00b008230ec00a800b031a0222042c0850a0a002c53840858016001c09680cb14c5009e005802701120214282818c810b002c0138085011302441154085800e07a203cc02100dd019e03380070082326400580cb0e0d019e020800b0a0a30ea013c06100b6000c00581af09c2009c41c807900ce242a03cc00b002a01e4030805b004e09f42708003035e20e4132808880f30104005800700f22a5a020c00b00c201fc163810103b2199c063890b0412009a007c66700fd002e00581b500c1002e02080cf001e002c6084041801e01040058c3c801f0104030800f00be199a020c061001603a4020805114fa032c52b400b810a00540058061013607fc04b84968137018400a80d900be0b040308015010a002c0ea8097836a014602f8105050e1314062809b105610f402840858456005403080d900be0214160810500be0a1c4158a6d011f0dac1fb8274810b043c537400b8016010600e80608017018401b81dd008202140058ac1000e14145644085800e) (ReplayFast.packedGroup 5 0x64012800100220b6400d801d186e003c27689cf0e2e078c0ba82050a690076000803f032d006e15b82bd04da12ea00cc2ef09be006c00c813303da0f940028025014a084c61f8005004a032c01e8c9680370014012801700ea001401280011886020461140178002005c2e6801d11fe018a00bc00d000a00940018c36802b001401282ef16e1004e009807b0039004e16c801d001f273c031400d800e00ea005c4e1001500160098011188a001401d800100220b6400a8c43000e00342a4800e802b00ec1898587001a021a009c2ef0025002e04c800b02c2007c0ef8146802700140088c34801b0014000801101ea028c03f8c42800b00340308d8f000a04f2006c01500760004008800d002609a41b6802d19b9004e0008011001a04ec07a400d802a00ec008800d01b20db45488c9a8013000430180a9041d000e16c89cf00c6015401b40018006004c1e6818901120b6c00880210012006c0008cd5002e02ba000c0cb0001006e004804716e100060008bc88027000c41484df003207b402f83f70026027c06e80448027000c00c80ef1102137c0f683f7002600e41b9853f05e2040c1dd808c8027000c004801901de220426f81ed07b617b40de810305a207c41b980c9015a05040fb838e80130bbc001c2d90006273c16c800311a2138400a8027001230fc2fd8221016a21ba004c003004e25b4440811905a206f416c88d1002600542a78009067200c42258459004600d405482110b3a0f7c1f2807505a21cdc00d8184806b13840558dbd040a1cda018c3e3009e0922004c0091875009e0018013004e0b644688015006a00a461f803100920d541ad8c3b08c6013c02e4049987e0fc40508064806b000c00a8035187e242403a4035804e000c0098015004200c402b8003002a004c01380310a9e02840098003002a009c0188041019629f2018c02117b6295c0418bde804f000c4408301013e24d401a4023810a0fc45d240138006005416c803111a1000e06c80270026000c025804700920084231868f097210dc1f28423094e0d9c4a88355004630fa025c0270026011c001804900da0022024cc3b00220f6461a402780060122009c0030026009c024c047186d009e009800300220142009c0030026308c00880251849004e0238003004e1a3c61d8013005230fc0108c39008e31042a180910091009e20380470006004c0148027187d012602d8b30804f0084620854300ce30e2011c0650a86310200dc35500dd004e02380030042004c61d8c390092025a009c923159d000e03180e500c62d7c0448023004224d400d86150b0e13b40d8871703c6004c01b82ff02a2)) (q (ReplayFast.packedGroup 3 0x8c44b28b470a3613540c883bd0a4a00bc2cf400b800a00941e68339001604740798003000a009405184e9187e00046218545012a010a005c0030276002c0018005004a028c1488cc8801700140128003014630fc00380011886151401d808b008200cc01582911519001e00180a300020014012800b01b2310c61f85450102005400280250006028c0008c43187e151401d800715e1002e148800380020014012800b05660b6400182ef001e13b44e784db00ee01ec16e80b107b201ca005c019002e004c00e800b00c6003400282d909da1c5c26d815105ba01f4613401d801a00640028025186d004e009800d000a) (ReplayFast.packedGroup 1 0x45600a400280250002004400180a3000e002c61d80590dc20dc447381110036117422b8009059a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23842 : (runProg 6 (evenMask 217) (s23842,get4 s23842 0) p23842).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H4_R1_H1_R1.H1 := by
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
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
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
  have Z1046 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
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
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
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
  have Z1254 := (m.sepC 24 (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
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
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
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
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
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
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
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
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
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
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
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
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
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
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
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
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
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
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2904 := (m.upC 56 0 [58, 60, 48] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2910 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3107 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3114 := (m.upC 60 0 [61, 52, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3120 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3224 := (m.upC 62 0 [60, 58, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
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
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 12] [63] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [63] 0 1 (by decide))
  have Z5977 := (m.poolC false [3, 18] [15] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [63] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [63] 0 1 (by decide))
  have Z6073 := (m.poolC false [5, 40] [15] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 40] [63] 0 0 (by decide))
  have Z6089 := (m.poolC false [5, 57] [15] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6141 := (m.poolC false [6, 40] [15] 0 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6143 := (m.poolC false [6, 40] [63] 0 0 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6157 := (m.poolC false [6, 57] [15] 0 0 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [63] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 20] [63] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [63] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [63] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 36] [63] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 12] [63] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6248 := (m.poolC false [10, 20] [63] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 36] [63] 0 1 (by decide))
  have Z6265 := (m.poolC false [10, 40] [15] 0 0 (by decide))
  have Z6267 := (m.poolC false [10, 40] [63] 0 0 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6296 := (m.poolC false [12, 17] [63] 0 1 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6301 := (m.poolC false [12, 20] [15] 0 0 (by decide))
  have Z6303 := (m.poolC false [12, 20] [63] 0 0 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6321 := (m.poolC false [12, 40] [15] 0 0 (by decide))
  have Z6323 := (m.poolC false [12, 40] [63] 0 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6337 := (m.poolC false [12, 57] [15] 0 0 (by decide))
  have Z6339 := (m.poolC false [12, 57] [63] 0 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6345 := (m.poolC false [12, 60] [15] 0 0 (by decide))
  have Z6347 := (m.poolC false [12, 60] [63] 0 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 33] [63] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 60] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 60] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  intro h9 h11 h50 h51 h52 h74 h75 h77 h89 h118 h119 h121
  have u9 := posOk (f:=f) (i:=9) ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mpr h9)
  have u11 := negOk (f:=f) (i:=11) (fun eq => h11 ((cell (p:=z) (x:=10) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u121 := negOk (f:=f) (i:=121) (fun eq => h121 ((cell (p:=z) (x:=56) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u9 (R u1 Z5 1) 9)
  have u3 := (R u9 (R u1 Z9 1) 9)
  have u5 := (R u9 (R u1 Z12 1) 9)
  have u17 := (R u9 (R u1 Z15 1) 9)
  have u33 := (R u9 (R u1 Z16 1) 9)
  have u73 := (R u9 Z406 9)
  have u25 := (R u89 Z1254 89)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u116 := (R u52 Z2628 52)
  have u117 := (R u119 (R u118 (R u113 Z2708 113) 118) 119)
  have u54 := (R u118 Z2734 118)
  have u55 := (R u119 Z2787 119)
  have u81 := (R u113 (R u89 (R u65 Z876 65) 89) 113)
  have good : Claims4 f s23842 := ⟨⟨⟨⟨⟨⟨(R u65 Z19 65),Z5153,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u96 Z1242 96),Z6544,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2183,(R Z7271 u74 74),Z2183,Z2183⟩,(R u118 Z3202 118)⟩,⟨⟨Z294,Z5585,Z294,Z294⟩,⟨(R u96 Z1548 96),(R Z6783 u77 77),(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u112 Z2378 112),(R Z7401 u77 77),(R u112 Z2378 112),(R u112 Z2378 112)⟩,Z3505⟩,⟨⟨(R Z747 u11 11),Z5861,(R Z747 u11 11),(R Z747 u11 11)⟩,⟨Z1796,Z7002,Z1796,Z1796⟩,⟨(R u52 (R (R Z2651 u50 50) u51 51) 52),Z7595,(R u52 (R (R Z2651 u50 50) u51 51) 52),(R u52 (R (R Z2651 u50 50) u51 51) 52)⟩,Z3828⟩,⟨⟨(R (R Z1067 u5 5) u17 17),(R Z6188 u74 74),(R (R Z1067 u5 5) u17 17),(R (R Z1067 u5 5) u17 17)⟩,⟨Z1977,Z7134,Z1977,Z1977⟩,Z3009,Z4752⟩⟩,⟨⟨⟨(R u65 Z118 65),Z5333,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u89 Z1342 89),Z6704,(R u89 Z1342 89),(R u89 Z1342 89)⟩,⟨(R Z2239 u75 75),(R (R (R Z7306 u11 11) u75 75) u77 77),(R Z2239 u75 75),(R Z2239 u75 75)⟩,(R u48 (R u32 Z3280 32) 48)⟩,⟨⟨Z336,Z5713,Z336,Z336⟩,⟨(R u96 Z1601 96),Z6840,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u112 Z2430 112),(R Z7431 u77 77),(R u112 Z2430 112),(R u112 Z2430 112)⟩,Z3620⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),(R (R Z5966 u11 11) u75 75),(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨Z1846,(R Z7044 u74 74),Z1846,Z1846⟩,⟨(R u119 Z2819 119),Z7685,(R u119 Z2819 119),(R u119 Z2819 119)⟩,Z3863⟩,⟨⟨(R Z1119 u54 54),(R (R Z6267 u11 11) u75 75),(R Z1119 u54 54),(R Z1119 u54 54)⟩,⟨(R u119 Z2022 119),(R (R (R (R Z7173 u11 11) u74 74) u75 75) u77 77),(R u119 Z2022 119),(R u119 Z2022 119)⟩,(R Z3047 u121 121),Z4911⟩⟩,⟨⟨⟨Z180,Z5376,Z180,Z180⟩,⟨(R u32 Z1431 32),(R Z6733 u77 77),(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u112 Z2280 112),(R (R Z7330 u11 11) u75 75),(R u112 Z2280 112),(R u112 Z2280 112)⟩,Z3341⟩,⟨⟨Z386,Z5764,Z386,Z386⟩,⟨(R u96 Z1650 96),(R Z6909 u74 74),(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2479 112),(R Z7473 u77 77),(R u112 Z2479 112),(R u112 Z2479 112)⟩,Z3668⟩,⟨⟨Z967,Z6089,Z967,Z967⟩,⟨(R (R Z1894 u5 5) u33 33),(R (R Z7067 u11 11) u75 75),(R (R Z1894 u5 5) u33 33),(R (R Z1894 u5 5) u33 33)⟩,(R u119 (R u118 Z2870 118) 119),Z3886⟩,⟨⟨(R u118 Z1140 118),(R Z6337 u77 77),(R u118 Z1140 118),(R u118 Z1140 118)⟩,⟨(R u112 Z2067 112),(R (R Z7195 u74 74) u77 77),(R u112 Z2067 112),(R u112 Z2067 112)⟩,Z3109,Z5015⟩⟩,⟨⟨⟨(R Z244 u77 77),Z5409,(R Z244 u77 77),(R Z244 u77 77)⟩,⟨(R u89 Z1499 89),(R Z6761 u74 74),(R u89 Z1499 89),(R u89 Z1499 89)⟩,⟨Z2335,(R (R Z7363 u11 11) u75 75),Z2335,Z2335⟩,Z3436⟩,⟨⟨(R Z590 u11 11),Z5801,(R Z590 u11 11),(R Z590 u11 11)⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),(R Z6932 u77 77),(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,⟨(R u118 (R u113 Z2555 113) 118),Z7523,(R u118 (R u113 Z2555 113) 118),(R u118 (R u113 Z2555 113) 118)⟩,Z3762⟩,⟨⟨Z1018,Z6140,Z1018,Z1018⟩,⟨(R Z1948 u54 54),Z7092,(R Z1948 u54 54),(R Z1948 u54 54)⟩,(R Z2968 u50 50),Z4632⟩,⟨⟨(R u119 Z1192 119),Z6404,(R u119 Z1192 119),(R u119 Z1192 119)⟩,⟨(R (R Z2134 u73 73) u121 121),(R Z7226 u74 74),(R (R Z2134 u73 73) u121 121),(R (R Z2134 u73 73) u121 121)⟩,Z3141,Z5069⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z5172,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u89 Z1281 89),Z6572,(R u89 Z1281 89),(R u89 Z1281 89)⟩,⟨Z2197,(R Z7290 u74 74),Z2197,Z2197⟩,Z3224⟩,⟨⟨Z298,Z5649,Z298,Z298⟩,⟨(R u96 Z1558 96),(R Z6791 u77 77),(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u112 Z2388 112),(R Z7409 u77 77),(R u112 Z2388 112),(R u112 Z2388 112)⟩,Z3521⟩,⟨⟨(R Z774 u77 77),Z5865,(R Z774 u77 77),(R Z774 u77 77)⟩,⟨Z1814,Z7019,Z1814,Z1814⟩,⟨(R u49 Z2700 49),Z7611,(R u49 Z2700 49),(R u49 Z2700 49)⟩,Z3842⟩,⟨⟨Z1076,(R Z6208 u74 74),Z1076,Z1076⟩,⟨(R Z2002 u55 55),Z7142,(R Z2002 u55 55),(R Z2002 u55 55)⟩,Z3018,Z4792⟩⟩,⟨⟨⟨(R Z139 u75 75),Z5359,(R Z139 u75 75),(R Z139 u75 75)⟩,⟨(R (R Z1381 u11 11) u25 25),(R (R Z6715 u11 11) u75 75),(R (R Z1381 u11 11) u25 25),(R (R Z1381 u11 11) u25 25)⟩,⟨(R u48 Z2243 48),(R (R Z7311 u11 11) u75 75),(R u48 Z2243 48),(R u48 Z2243 48)⟩,(R u112 (R u96 Z3306 96) 112)⟩,⟨⟨Z348,Z5743,Z348,Z348⟩,⟨(R u96 Z1605 96),Z6860,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u112 Z2434 112),(R Z7446 u77 77),(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z3637⟩,⟨⟨Z924,Z5992,Z924,Z924⟩,⟨Z1857,(R Z7051 u74 74),Z1857,Z1857⟩,⟨(R u119 Z2823 119),Z7747,(R u119 Z2823 119),(R u119 Z2823 119)⟩,Z3870⟩,⟨⟨(R u118 Z1125 118),(R (R Z6292 u11 11) u75 75),(R u118 Z1125 118),(R u118 Z1125 118)⟩,⟨(R u48 Z2035 48),(R (R (R Z7178 u11 11) u74 74) u75 75),(R u48 Z2035 48),(R u48 Z2035 48)⟩,Z3052,Z4917⟩⟩,⟨⟨⟨Z188,Z5393,Z188,Z188⟩,⟨(R u96 Z1445 96),Z6740,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u112 Z2287 112),(R (R Z7335 u11 11) u75 75),(R u112 Z2287 112),(R u112 Z2287 112)⟩,Z3359⟩,⟨⟨Z405,Z5771,Z405,Z405⟩,⟨(R u96 Z1654 96),(R Z6916 u74 74),(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2483 112),Z7491,(R u112 Z2483 112),(R u112 Z2483 112)⟩,Z3684⟩,⟨⟨(R Z984 u81 81),(R Z6104 u74 74),(R Z984 u81 81),(R Z984 u81 81)⟩,⟨Z1901,(R Z7072 u77 77),Z1901,Z1901⟩,(R u49 Z2904 49),Z4276⟩,⟨⟨Z1160,(R Z6345 u77 77),Z1160,Z1160⟩,⟨(R u112 Z2074 112),(R Z7202 u74 74),(R u112 Z2074 112),(R u112 Z2074 112)⟩,Z3114,Z5032⟩⟩,⟨⟨⟨(R (R Z268 u2 2) u5 5),Z5414,(R (R Z268 u2 2) u5 5),(R (R Z268 u2 2) u5 5)⟩,⟨Z1507,(R (R Z6766 u11 11) u75 75),Z1507,Z1507⟩,⟨(R Z2345 u77 77),(R (R Z7370 u11 11) u75 75),(R Z2345 u77 77),(R Z2345 u77 77)⟩,Z3456⟩,⟨⟨(R Z617 u74 74),Z5832,(R Z617 u74 74),(R Z617 u74 74)⟩,⟨Z1750,(R Z6939 u77 77),Z1750,Z1750⟩,⟨(R u119 (R u113 Z2612 113) 119),Z7543,(R u119 (R u113 Z2612 113) 119),(R u119 (R u113 Z2612 113) 119)⟩,Z3767⟩,⟨⟨Z1029,Z6144,Z1029,Z1029⟩,⟨Z1955,Z7098,Z1955,Z1955⟩,Z2988,Z4692⟩,⟨⟨(R u32 Z1203 32),Z6440,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z2145,(R Z7235 u74 74),Z2145,Z2145⟩,(R Z3155 u117 117),Z5081⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z5188,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121),Z6600,(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121)⟩,⟨Z2218,(R (R (R Z7294 u11 11) u75 75) u77 77),Z2218,Z2218⟩,(R u119 Z3248 119)⟩,⟨⟨Z309,Z5671,Z309,Z309⟩,⟨(R u32 Z1574 32),Z6797,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u48 Z2406 48),(R Z7414 u77 77),(R u48 Z2406 48),(R u48 Z2406 48)⟩,Z3528⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5869,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1820,Z7035,Z1820,Z1820⟩,⟨(R u118 Z2774 118),Z7644,(R u118 Z2774 118),(R u118 Z2774 118)⟩,Z3850⟩,⟨⟨(R (R Z1093 u81 81) u117 117),(R (R (R Z6236 u11 11) u75 75) u77 77),(R (R Z1093 u81 81) u117 117),(R (R Z1093 u81 81) u117 117)⟩,⟨Z2010,Z7150,Z2010,Z2010⟩,(R Z3025 u51 51),Z4865⟩⟩,⟨⟨⟨Z160,Z5366,Z160,Z160⟩,⟨(R u89 Z1399 89),Z6721,(R u89 Z1399 89),(R u89 Z1399 89)⟩,⟨(R u48 Z2255 48),(R (R Z7318 u11 11) u75 75),(R u48 Z2255 48),(R u48 Z2255 48)⟩,Z3322⟩,⟨⟨Z352,Z5747,Z352,Z352⟩,⟨Z1624,(R (R Z6885 u11 11) u75 75),Z1624,Z1624⟩,⟨(R u48 Z2471 48),(R Z7453 u77 77),(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3644⟩,⟨⟨(R Z932 u81 81),(R (R Z6038 u11 11) u75 75),(R Z932 u81 81),(R Z932 u81 81)⟩,⟨(R Z1867 u116 116),(R (R Z7055 u11 11) u75 75),(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨(R u119 (R Z2834 u117 117) 119),Z7767,(R u119 (R Z2834 u117 117) 119),(R u119 (R Z2834 u117 117) 119)⟩,Z3876⟩,⟨⟨Z1129,(R Z6303 u77 77),Z1129,Z1129⟩,⟨(R u48 Z2045 48),(R (R (R Z7185 u11 11) u74 74) u75 75),(R u48 Z2045 48),(R u48 Z2045 48)⟩,(R Z3100 u116 116),Z4929⟩⟩,⟨⟨⟨Z192,Z5400,Z192,Z192⟩,⟨(R u96 Z1452 96),(R (R (R Z6748 u11 11) u74 74) u75 75),(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2314,(R (R Z7342 u11 11) u75 75),Z2314,Z2314⟩,Z3388⟩,⟨⟨(R u9 Z460 9),Z5779,(R u9 Z460 9),(R u9 Z460 9)⟩,⟨(R u96 Z1658 96),(R (R Z6920 u11 11) u75 75),(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u49 Z2499 49),Z7499,(R u49 Z2499 49),(R u49 Z2499 49)⟩,Z3710⟩,⟨⟨Z989,Z6114,Z989,Z989⟩,⟨(R Z1922 u117 117),(R Z7079 u77 77),(R Z1922 u117 117),(R Z1922 u117 117)⟩,Z2949,Z4492⟩,⟨⟨(R u119 Z1181 119),Z6362,(R u119 Z1181 119),(R u119 Z1181 119)⟩,⟨Z2086,(R Z7207 u74 74),Z2086,Z2086⟩,Z3119,Z5043⟩⟩,⟨⟨⟨Z277,Z5505,Z277,Z277⟩,⟨(R u32 Z1522 32),(R (R Z6771 u11 11) u75 75),(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u48 Z2359 48),(R (R Z7380 u11 11) u75 75),(R u48 Z2359 48),(R u48 Z2359 48)⟩,Z3489⟩,⟨⟨Z676,Z5840,Z676,Z676⟩,⟨Z1761,Z6961,Z1761,Z1761⟩,⟨(R u113 Z2616 113),Z7566,(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3774⟩,⟨⟨(R Z1039 u116 116),Z6162,(R Z1039 u116 116),(R Z1039 u116 116)⟩,⟨(R u118 Z1960 118),Z7106,(R u118 Z1960 118),(R u118 Z1960 118)⟩,(R Z2994 u121 121),Z4734⟩,⟨⟨(R u32 Z1219 32),Z6460,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2156,(R Z7250 u74 74),Z2156,Z2156⟩,(R Z3179 u54 54),Z5114⟩⟩⟩,⟨⟨⟨⟨(R u65 Z71 65),Z5282,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u89 Z1335 89),Z6628,(R u89 Z1335 89),(R u89 Z1335 89)⟩,⟨Z2229,(R (R (R Z7299 u11 11) u75 75) u77 77),Z2229,Z2229⟩,(R u119 Z3255 119)⟩,⟨⟨(R (R Z323 u3 3) u5 5),Z5702,(R (R Z323 u3 3) u5 5),(R (R Z323 u3 3) u5 5)⟩,⟨(R u32 Z1581 32),Z6816,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u48 Z2410 48),(R Z7422 u77 77),(R u48 Z2410 48),(R u48 Z2410 48)⟩,Z3572⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5956,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u52 Z1830 52),(R Z7039 u74 74),(R u52 Z1830 52),(R u52 Z1830 52)⟩,⟨(R u118 (R Z2783 u117 117) 118),Z7660,(R u118 (R Z2783 u117 117) 118),(R u118 (R Z2783 u117 117) 118)⟩,Z3856⟩,⟨⟨Z1100,(R (R Z6254 u11 11) u75 75),Z1100,Z1100⟩,⟨Z2016,Z7157,Z2016,Z2016⟩,Z3042,Z4900⟩⟩,⟨⟨⟨Z173,Z5371,Z173,Z173⟩,⟨(R u32 Z1419 32),Z6729,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u112 Z2273 112),(R (R Z7323 u11 11) u75 75),(R u112 Z2273 112),(R u112 Z2273 112)⟩,Z3333⟩,⟨⟨Z378,Z5751,Z378,Z378⟩,⟨(R u96 Z1645 96),(R (R Z6902 u74 74) u77 77),(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2475 112),(R Z7460 u77 77),(R u112 Z2475 112),(R u112 Z2475 112)⟩,Z3651⟩,⟨⟨Z941,Z6064,Z941,Z941⟩,⟨Z1871,(R (R Z7060 u11 11) u75 75),Z1871,Z1871⟩,⟨(R u119 (R Z2839 u117 117) 119),Z7802,(R u119 (R Z2839 u117 117) 119),(R u119 (R Z2839 u117 117) 119)⟩,Z3880⟩,⟨⟨(R u118 Z1134 118),(R Z6320 u77 77),(R u118 Z1134 118),(R u118 Z1134 118)⟩,⟨(R u112 Z2058 112),(R (R Z7189 u74 74) u77 77),(R u112 Z2058 112),(R u112 Z2058 112)⟩,Z3105,Z4971⟩⟩,⟨⟨⟨(R u65 Z227 65),Z5405,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1480,(R Z6752 u74 74),Z1480,Z1480⟩,⟨Z2327,(R (R Z7359 u11 11) u75 75),Z2327,Z2327⟩,Z3397⟩,⟨⟨Z472,Z5785,Z472,Z472⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z6925 u11 11) u75 75),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2513 113),Z7509,(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3756⟩,⟨⟨(R u52 Z1004 52),Z6130,(R u52 Z1004 52),(R u52 Z1004 52)⟩,⟨Z1929,Z7083,Z1929,Z1929⟩,Z2959,Z4568⟩,⟨⟨(R u119 Z1187 119),Z6392,(R u119 Z1187 119),(R u119 Z1187 119)⟩,⟨(R Z2104 u33 33),(R Z7217 u74 74),(R Z2104 u33 33),(R Z2104 u33 33)⟩,Z3125,Z5053⟩⟩,⟨⟨⟨Z285,Z5547,Z285,Z285⟩,⟨(R u32 Z1534 32),(R (R Z6778 u11 11) u75 75),(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u48 Z2364 48),(R (R Z7396 u11 11) u75 75),(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3496⟩,⟨⟨(R (R Z718 u74 74) u77 77),Z5852,(R (R Z718 u74 74) u77 77),(R (R Z718 u74 74) u77 77)⟩,⟨Z1770,Z6992,Z1770,Z1770⟩,⟨(R u52 Z2647 52),Z7588,(R u52 Z2647 52),(R u52 Z2647 52)⟩,Z3799⟩,⟨⟨Z1044,(R (R (R Z6170 u11 11) u74 74) u75 75),Z1044,Z1044⟩,⟨Z1968,Z7115,Z1968,Z1968⟩,Z3002,Z4743⟩,⟨⟨(R u96 Z1235 96),Z6488,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2165,(R Z7264 u74 74),Z2165,Z2165⟩,(R Z3184 u54 54),Z5141⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z5155,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u96 Z1244 96),Z6560,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R Z2185 u74 74),(R Z7275 u74 74),(R Z2185 u74 74),(R Z2185 u74 74)⟩,Z3207⟩,⟨⟨Z295,Z5586,Z295,Z295⟩,⟨(R u96 Z1549 96),(R Z6784 u77 77),(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u112 Z2385 112),(R Z7402 u77 77),(R u112 Z2385 112),(R u112 Z2385 112)⟩,Z3506⟩,⟨⟨(R Z749 u11 11),Z5862,(R Z749 u11 11),(R Z749 u11 11)⟩,⟨Z1798,Z7006,Z1798,Z1798⟩,⟨(R u52 (R (R Z2652 u50 50) u51 51) 52),Z7596,(R u52 (R (R Z2652 u50 50) u51 51) 52),(R u52 (R (R Z2652 u50 50) u51 51) 52)⟩,Z3829⟩,⟨⟨(R (R Z1068 u5 5) u17 17),(R Z6196 u74 74),(R (R Z1068 u5 5) u17 17),(R (R Z1068 u5 5) u17 17)⟩,⟨Z1978,Z7135,Z1978,Z1978⟩,Z3011,Z4758⟩⟩,⟨⟨⟨(R u65 Z126 65),Z5339,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1351,Z6708,Z1351,Z1351⟩,⟨(R Z2240 u75 75),(R (R Z7307 u11 11) u75 75),(R Z2240 u75 75),(R Z2240 u75 75)⟩,(R u48 (R u32 Z3283 32) 48)⟩,⟨⟨Z342,Z5714,Z342,Z342⟩,⟨(R u96 Z1602 96),Z6841,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u112 Z2431 112),(R Z7432 u77 77),(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3632⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),(R Z5972 u77 77),(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨Z1848,(R Z7045 u74 74),Z1848,Z1848⟩,⟨(R u119 Z2820 119),Z7686,(R u119 Z2820 119),(R u119 Z2820 119)⟩,Z3866⟩,⟨⟨(R Z1121 u54 54),(R (R Z6268 u11 11) u75 75),(R Z1121 u54 54),(R Z1121 u54 54)⟩,⟨(R u119 Z2023 119),(R (R (R Z7174 u11 11) u74 74) u75 75),(R u119 Z2023 119),(R u119 Z2023 119)⟩,(R Z3048 u121 121),Z4913⟩⟩,⟨⟨⟨Z183,Z5378,Z183,Z183⟩,⟨(R u32 Z1432 32),Z6734,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u112 Z2281 112),(R (R Z7331 u11 11) u75 75),(R u112 Z2281 112),(R u112 Z2281 112)⟩,Z3351⟩,⟨⟨Z391,Z5765,Z391,Z391⟩,⟨(R u96 Z1651 96),(R Z6910 u74 74),(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2480 112),(R Z7486 u77 77),(R u112 Z2480 112),(R u112 Z2480 112)⟩,Z3670⟩,⟨⟨Z968,Z6092,Z968,Z968⟩,⟨(R (R Z1896 u5 5) u33 33),(R Z7068 u77 77),(R (R Z1896 u5 5) u33 33),(R (R Z1896 u5 5) u33 33)⟩,(R u49 Z2895 49),Z4100⟩,⟨⟨(R u118 Z1141 118),(R Z6339 u77 77),(R u118 Z1141 118),(R u118 Z1141 118)⟩,⟨(R u112 Z2070 112),(R (R Z7199 u74 74) u77 77),(R u112 Z2070 112),(R u112 Z2070 112)⟩,Z3111,Z5017⟩⟩,⟨⟨⟨Z247,Z5410,Z247,Z247⟩,⟨Z1501,(R Z6763 u74 74),Z1501,Z1501⟩,⟨Z2338,(R (R Z7367 u11 11) u75 75),Z2338,Z2338⟩,Z3437⟩,⟨⟨Z591,Z5813,Z591,Z591⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),(R Z6933 u77 77),(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,⟨(R u113 Z2556 113),Z7528,(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3763⟩,⟨⟨Z1021,Z6141,Z1021,Z1021⟩,⟨(R Z1950 u54 54),Z7093,(R Z1950 u54 54),(R Z1950 u54 54)⟩,(R Z2970 u50 50),Z4652⟩,⟨⟨(R u119 Z1193 119),Z6412,(R u119 Z1193 119),(R u119 Z1193 119)⟩,⟨(R (R Z2135 u73 73) u121 121),(R Z7228 u74 74),(R (R Z2135 u73 73) u121 121),(R (R Z2135 u73 73) u121 121)⟩,Z3147,Z5076⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z5177,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u89 (R (R Z1301 u73 73) u81 81) 89),Z6576,(R u89 (R (R Z1301 u73 73) u81 81) 89),(R u89 (R (R Z1301 u73 73) u81 81) 89)⟩,⟨Z2203,(R Z7291 u74 74),Z2203,Z2203⟩,Z3234⟩,⟨⟨Z299,Z5652,Z299,Z299⟩,⟨(R u96 Z1559 96),(R Z6792 u77 77),(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u112 Z2389 112),(R Z7410 u77 77),(R u112 Z2389 112),(R u112 Z2389 112)⟩,Z3524⟩,⟨⟨(R Z775 u75 75),Z5866,(R Z775 u75 75),(R Z775 u75 75)⟩,⟨Z1815,Z7020,Z1815,Z1815⟩,⟨(R u118 Z2771 118),Z7630,(R u118 Z2771 118),(R u118 Z2771 118)⟩,Z3847⟩,⟨⟨Z1082,(R Z6224 u74 74),Z1082,Z1082⟩,⟨Z2004,Z7144,Z2004,Z2004⟩,(R Z3020 u51 51),Z4793⟩⟩,⟨⟨⟨Z141,Z5360,Z141,Z141⟩,⟨(R u89 Z1388 89),(R Z6716 u77 77),(R u89 Z1388 89),(R u89 Z1388 89)⟩,⟨(R u48 Z2247 48),(R (R Z7312 u11 11) u75 75),(R u48 Z2247 48),(R u48 Z2247 48)⟩,(R u112 (R u96 Z3309 96) 112)⟩,⟨⟨Z349,Z5744,Z349,Z349⟩,⟨(R u96 Z1606 96),Z6861,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u112 Z2435 112),(R Z7450 u77 77),(R u112 Z2435 112),(R u112 Z2435 112)⟩,Z3639⟩,⟨⟨Z927,Z5996,Z927,Z927⟩,⟨Z1859,(R Z7052 u74 74),Z1859,Z1859⟩,⟨(R u119 Z2830 119),Z7751,(R u119 Z2830 119),(R u119 Z2830 119)⟩,Z3873⟩,⟨⟨Z1126,(R Z6296 u77 77),Z1126,Z1126⟩,⟨(R u48 Z2039 48),(R (R (R Z7179 u11 11) u74 74) u75 75),(R u48 Z2039 48),(R u48 Z2039 48)⟩,(R u52 Z3054 52),Z4919⟩⟩,⟨⟨⟨Z189,Z5394,Z189,Z189⟩,⟨(R u96 Z1446 96),Z6741,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2295,(R (R Z7336 u11 11) u75 75),Z2295,Z2295⟩,Z3372⟩,⟨⟨(R u9 (R u1 Z411 1) 9),Z5772,(R u9 (R u1 Z411 1) 9),(R u9 (R u1 Z411 1) 9)⟩,⟨(R u96 Z1655 96),(R (R (R Z6917 u11 11) u75 75) u77 77),(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2484 112),Z7492,(R u112 Z2484 112),(R u112 Z2484 112)⟩,Z3703⟩,⟨⟨(R Z985 u81 81),(R (R Z6106 u11 11) u75 75),(R Z985 u81 81),(R Z985 u81 81)⟩,⟨Z1906,(R Z7073 u77 77),Z1906,Z1906⟩,(R u49 Z2907 49),Z4292⟩,⟨⟨(R Z1172 u55 55),(R Z6347 u77 77),(R Z1172 u55 55),(R Z1172 u55 55)⟩,⟨(R u112 Z2076 112),(R Z7203 u74 74),(R u112 Z2076 112),(R u112 Z2076 112)⟩,Z3115,Z5036⟩⟩,⟨⟨⟨(R (R Z269 u2 2) u5 5),Z5415,(R (R Z269 u2 2) u5 5),(R (R Z269 u2 2) u5 5)⟩,⟨(R u89 Z1510 89),(R (R Z6767 u11 11) u75 75),(R u89 Z1510 89),(R u89 Z1510 89)⟩,⟨(R Z2346 u77 77),(R (R Z7374 u11 11) u75 75),(R Z2346 u77 77),(R Z2346 u77 77)⟩,Z3460⟩,⟨⟨Z621,Z5834,Z621,Z621⟩,⟨Z1755,(R Z6943 u77 77),Z1755,Z1755⟩,⟨(R u119 (R u113 Z2613 113) 119),Z7545,(R u119 (R u113 Z2613 113) 119),(R u119 (R u113 Z2613 113) 119)⟩,Z3769⟩,⟨⟨Z1036,Z6157,Z1036,Z1036⟩,⟨(R u118 Z1956 118),Z7099,(R u118 Z1956 118),(R u118 Z1956 118)⟩,Z2990,Z4720⟩,⟨⟨(R u32 Z1210 32),Z6444,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z2146,(R Z7236 u74 74),Z2146,Z2146⟩,(R (R Z3156 u117 117) u121 121),Z5082⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z5189,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1307,Z6604,Z1307,Z1307⟩,⟨Z2223,(R (R (R Z7295 u11 11) u75 75) u77 77),Z2223,Z2223⟩,Z3250⟩,⟨⟨Z310,Z5690,Z310,Z310⟩,⟨(R u32 Z1577 32),Z6808,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u48 Z2407 48),(R Z7416 u77 77),(R u48 Z2407 48),(R u48 Z2407 48)⟩,Z3533⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5870,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u52 Z1821 52),Z7036,(R u52 Z1821 52),(R u52 Z1821 52)⟩,⟨(R u118 Z2776 118),Z7649,(R u118 Z2776 118),(R u118 Z2776 118)⟩,Z3852⟩,⟨⟨(R (R Z1094 u81 81) u117 117),(R (R Z6238 u11 11) u75 75),(R (R Z1094 u81 81) u117 117),(R (R Z1094 u81 81) u117 117)⟩,⟨(R u119 Z2013 119),Z7151,(R u119 Z2013 119),(R u119 Z2013 119)⟩,Z3031,Z4876⟩⟩,⟨⟨⟨Z161,Z5368,Z161,Z161⟩,⟨(R u89 Z1401 89),Z6722,(R u89 Z1401 89),(R u89 Z1401 89)⟩,⟨(R u48 Z2259 48),(R (R Z7319 u11 11) u75 75),(R u48 Z2259 48),(R u48 Z2259 48)⟩,Z3326⟩,⟨⟨Z353,Z5748,Z353,Z353⟩,⟨(R u32 Z1642 32),Z6899,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2472 112),(R Z7454 u77 77),(R u112 Z2472 112),(R u112 Z2472 112)⟩,Z3645⟩,⟨⟨(R Z933 u81 81),Z6046,(R Z933 u81 81),(R Z933 u81 81)⟩,⟨(R Z1868 u116 116),(R (R Z7056 u11 11) u75 75),(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨(R u119 (R Z2835 u117 117) 119),Z7768,(R u119 (R Z2835 u117 117) 119),(R u119 (R Z2835 u117 117) 119)⟩,Z3877⟩,⟨⟨(R u118 Z1130 118),(R Z6304 u77 77),(R u118 Z1130 118),(R u118 Z1130 118)⟩,⟨(R u48 Z2047 48),(R (R (R Z7186 u11 11) u74 74) u75 75),(R u48 Z2047 48),(R u48 Z2047 48)⟩,Z3101,Z4942⟩⟩,⟨⟨⟨Z193,Z5401,Z193,Z193⟩,⟨(R u96 Z1457 96),(R (R Z6749 u74 74) u77 77),(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2315,(R (R Z7353 u11 11) u75 75),Z2315,Z2315⟩,Z3393⟩,⟨⟨(R u9 Z463 9),Z5780,(R u9 Z463 9),(R u9 Z463 9)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z6922 u11 11) u75 75),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51),Z7502,(R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51),(R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51)⟩,Z3719⟩,⟨⟨Z992,Z6118,Z992,Z992⟩,⟨(R Z1923 u117 117),(R Z7080 u77 77),(R Z1923 u117 117),(R Z1923 u117 117)⟩,Z2950,Z4512⟩,⟨⟨(R u119 Z1184 119),Z6364,(R u119 Z1184 119),(R u119 Z1184 119)⟩,⟨(R u9 Z2087 9),(R Z7208 u74 74),(R u9 Z2087 9),(R u9 Z2087 9)⟩,Z3120,Z5045⟩⟩,⟨⟨⟨Z281,Z5508,Z281,Z281⟩,⟨(R u32 Z1523 32),(R (R Z6772 u11 11) u75 75),(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u48 Z2360 48),(R (R Z7381 u11 11) u75 75),(R u48 Z2360 48),(R u48 Z2360 48)⟩,Z3491⟩,⟨⟨Z694,Z5847,Z694,Z694⟩,⟨Z1762,Z6963,Z1762,Z1762⟩,⟨(R u113 Z2617 113),Z7568,(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3793⟩,⟨⟨(R Z1040 u116 116),Z6164,(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨(R u118 Z1962 118),Z7109,(R u118 Z1962 118),(R u118 Z1962 118)⟩,(R Z2996 u121 121),Z4735⟩,⟨⟨(R u32 Z1221 32),Z6464,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2159,(R Z7254 u74 74),Z2159,Z2159⟩,(R Z3180 u54 54),Z5128⟩⟩⟩,⟨⟨⟨⟨(R Z87 u74 74),Z5309,(R Z87 u74 74),(R Z87 u74 74)⟩,⟨(R u89 Z1337 89),Z6644,(R u89 Z1337 89),(R u89 Z1337 89)⟩,⟨Z2236,(R (R (R Z7300 u11 11) u75 75) u77 77),Z2236,Z2236⟩,Z3260⟩,⟨⟨(R (R Z326 u3 3) u5 5),Z5704,(R (R Z326 u3 3) u5 5),(R (R Z326 u3 3) u5 5)⟩,⟨(R u32 Z1582 32),Z6817,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u48 Z2411 48),(R Z7424 u77 77),(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z3589⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5958,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u52 Z1832 52),(R Z7040 u74 74),(R u52 Z1832 52),(R u52 Z1832 52)⟩,⟨(R u118 (R Z2784 u117 117) 118),Z7664,(R u118 (R Z2784 u117 117) 118),(R u118 (R Z2784 u117 117) 118)⟩,Z3857⟩,⟨⟨Z1101,(R (R Z6260 u11 11) u75 75),Z1101,Z1101⟩,⟨(R u119 Z2017 119),Z7170,(R u119 Z2017 119),(R u119 Z2017 119)⟩,Z3044,Z4903⟩⟩,⟨⟨⟨Z174,Z5372,Z174,Z174⟩,⟨(R u32 Z1420 32),Z6730,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u112 Z2274 112),(R (R Z7324 u11 11) u75 75),(R u112 Z2274 112),(R u112 Z2274 112)⟩,Z3335⟩,⟨⟨Z379,Z5752,Z379,Z379⟩,⟨(R u96 Z1647 96),(R Z6904 u74 74),(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 Z2476 112),(R Z7466 u77 77),(R u112 Z2476 112),(R u112 Z2476 112)⟩,Z3661⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z6068,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨Z1874,(R (R Z7061 u11 11) u75 75),Z1874,Z1874⟩,⟨Z2840,Z7815,Z2840,Z2840⟩,Z3881⟩,⟨⟨(R u118 Z1137 118),(R Z6321 u77 77),(R u118 Z1137 118),(R u118 Z1137 118)⟩,⟨(R u112 Z2061 112),(R (R Z7190 u74 74) u77 77),(R u112 Z2061 112),(R u112 Z2061 112)⟩,Z3106,Z4995⟩⟩,⟨⟨⟨(R u65 Z232 65),Z5406,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1486,(R Z6754 u74 74),Z1486,Z1486⟩,⟨Z2329,(R (R Z7360 u11 11) u75 75),Z2329,Z2329⟩,Z3432⟩,⟨⟨Z475,Z5786,Z475,Z475⟩,⟨Z1712,(R (R Z6929 u11 11) u75 75),Z1712,Z1712⟩,⟨(R (R (R u113 (R Z2521 u81 81) 113) u117 117) u121 121),Z7510,(R (R (R u113 (R Z2521 u81 81) 113) u117 117) u121 121),(R (R (R u113 (R Z2521 u81 81) 113) u117 117) u121 121)⟩,Z3759⟩,⟨⟨(R u52 Z1005 52),Z6132,(R u52 Z1005 52),(R u52 Z1005 52)⟩,⟨Z1931,Z7086,Z1931,Z1931⟩,Z2962,Z4572⟩,⟨⟨(R u119 Z1189 119),Z6396,(R u119 Z1189 119),(R u119 Z1189 119)⟩,⟨Z2110,(R Z7218 u74 74),Z2110,Z2110⟩,Z3130,Z5056⟩⟩,⟨⟨⟨Z286,Z5574,Z286,Z286⟩,⟨(R u32 Z1535 32),(R Z6779 u77 77),(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u112 Z2375 112),(R (R Z7397 u11 11) u75 75),(R u112 Z2375 112),(R u112 Z2375 112)⟩,Z3498⟩,⟨⟨(R (R Z720 u74 74) u77 77),Z5854,(R (R Z720 u74 74) u77 77),(R (R Z720 u74 74) u77 77)⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),Z6994,(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨(R u52 Z2648 52),Z7589,(R u52 Z2648 52),(R u52 Z2648 52)⟩,Z3800⟩,⟨⟨Z1046,(R (R (R Z6172 u11 11) u74 74) u75 75),Z1046,Z1046⟩,⟨(R u118 Z1969 118),Z7116,(R u118 Z1969 118),(R u118 Z1969 118)⟩,Z3003,Z4744⟩,⟨⟨(R u96 Z1236 96),Z6492,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2167,(R Z7265 u74 74),Z2167,Z2167⟩,(R u118 Z3189 118),Z5149⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z5156,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u96 Z1245 96),Z6564,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R Z2188 u74 74),(R Z7276 u74 74),(R Z2188 u74 74),(R Z2188 u74 74)⟩,Z3211⟩,⟨⟨Z296,Z5624,Z296,Z296⟩,⟨(R u96 Z1556 96),(R Z6786 u77 77),(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u112 Z2386 112),(R Z7404 u77 77),(R u112 Z2386 112),(R u112 Z2386 112)⟩,Z3517⟩,⟨⟨(R (R Z771 u75 75) u77 77),Z5863,(R (R Z771 u75 75) u77 77),(R (R Z771 u75 75) u77 77)⟩,⟨Z1812,Z7007,Z1812,Z1812⟩,⟨(R u49 Z2698 49),Z7603,(R u49 Z2698 49),(R u49 Z2698 49)⟩,Z3830⟩,⟨⟨Z1070,(R Z6200 u74 74),Z1070,Z1070⟩,⟨Z1988,Z7137,Z1988,Z1988⟩,Z3012,Z4789⟩⟩,⟨⟨⟨(R u65 Z127 65),Z5353,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1359 u74 74),Z6712,(R Z1359 u74 74),(R Z1359 u74 74)⟩,⟨(R Z2241 u75 75),(R (R Z7308 u11 11) u75 75),(R Z2241 u75 75),(R Z2241 u75 75)⟩,(R u48 (R u32 Z3284 32) 48)⟩,⟨⟨Z345,Z5715,Z345,Z345⟩,⟨(R u96 Z1603 96),Z6848,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u112 Z2432 112),(R Z7433 u77 77),(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3633⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z5976,(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨Z1851,(R Z7046 u74 74),Z1851,Z1851⟩,⟨(R u119 Z2821 119),Z7687,(R u119 Z2821 119),(R u119 Z2821 119)⟩,Z3868⟩,⟨⟨Z1122,(R (R Z6284 u11 11) u75 75),Z1122,Z1122⟩,⟨Z2025,(R (R (R Z7175 u11 11) u74 74) u75 75),Z2025,Z2025⟩,(R Z3049 u121 121),Z4914⟩⟩,⟨⟨⟨Z186,Z5380,Z186,Z186⟩,⟨(R u96 Z1440 96),Z6735,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u112 Z2285 112),(R (R Z7333 u11 11) u75 75),(R u112 Z2285 112),(R u112 Z2285 112)⟩,Z3352⟩,⟨⟨Z403,Z5768,Z403,Z403⟩,⟨(R u96 Z1652 96),(R Z6914 u74 74),(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2481 112),(R Z7487 u77 77),(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3675⟩,⟨⟨Z972,Z6096,Z972,Z972⟩,⟨(R (R Z1897 u5 5) u33 33),(R Z7069 u77 77),(R (R Z1897 u5 5) u33 33),(R (R Z1897 u5 5) u33 33)⟩,(R u49 Z2898 49),Z4168⟩,⟨⟨Z1142,(R Z6340 u77 77),Z1142,Z1142⟩,⟨(R u112 Z2071 112),(R (R Z7200 u74 74) u77 77),(R u112 Z2071 112),(R u112 Z2071 112)⟩,Z3112,Z5019⟩⟩,⟨⟨⟨Z261,Z5411,Z261,Z261⟩,⟨(R u89 Z1503 89),(R (R (R Z6764 u11 11) u75 75) u77 77),(R u89 Z1503 89),(R u89 Z1503 89)⟩,⟨(R Z2343 u77 77),(R (R Z7368 u11 11) u75 75),(R Z2343 u77 77),(R Z2343 u77 77)⟩,Z3451⟩,⟨⟨(R (R Z612 u74 74) u75 75),Z5815,(R (R Z612 u74 74) u75 75),(R (R Z612 u74 74) u75 75)⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),(R Z6936 u77 77),(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,⟨(R u113 Z2557 113),Z7529,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3764⟩,⟨⟨Z1023,Z6142,Z1023,Z1023⟩,⟨Z1951,Z7094,Z1951,Z1951⟩,Z2985,Z4676⟩,⟨⟨Z1195,Z6420,Z1195,Z1195⟩,⟨Z2136,(R Z7230 u74 74),Z2136,Z2136⟩,(R (R Z3152 u117 117) u121 121),Z5078⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u73 73) u81 81),Z5179,(R (R (R u65 Z34 65) u73 73) u81 81),(R (R (R u65 Z34 65) u73 73) u81 81)⟩,⟨(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121),Z6592,(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121)⟩,⟨(R Z2212 u11 11),(R Z7292 u74 74),(R Z2212 u11 11),(R Z2212 u11 11)⟩,(R Z3235 u55 55)⟩,⟨⟨Z300,Z5668,Z300,Z300⟩,⟨(R u96 Z1560 96),Z6793,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u48 Z2403 48),(R Z7411 u77 77),(R u48 Z2403 48),(R u48 Z2403 48)⟩,Z3525⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5867,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1817,Z7021,Z1817,Z1817⟩,⟨(R u118 Z2772 118),Z7631,(R u118 Z2772 118),(R u118 Z2772 118)⟩,Z3848⟩,⟨⟨(R (R Z1090 u81 81) u117 117),(R Z6228 u74 74),(R (R Z1090 u81 81) u117 117),(R (R Z1090 u81 81) u117 117)⟩,⟨(R u119 Z2006 119),Z7145,(R u119 Z2006 119),(R u119 Z2006 119)⟩,(R Z3021 u51 51),Z4797⟩⟩,⟨⟨⟨Z158,Z5362,Z158,Z158⟩,⟨(R u89 Z1390 89),Z6717,(R u89 Z1390 89),(R u89 Z1390 89)⟩,⟨(R u48 Z2253 48),(R (R Z7313 u11 11) u75 75),(R u48 Z2253 48),(R u48 Z2253 48)⟩,(R u112 (R u96 Z3310 96) 112)⟩,⟨⟨Z350,Z5745,Z350,Z350⟩,⟨(R u96 Z1607 96),Z6862,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u112 Z2436 112),(R Z7451 u77 77),(R u112 Z2436 112),(R u112 Z2436 112)⟩,Z3641⟩,⟨⟨(R Z930 u81 81),Z6000,(R Z930 u81 81),(R Z930 u81 81)⟩,⟨(R Z1865 u116 116),(R (R (R Z7053 u11 11) u75 75) u77 77),(R Z1865 u116 116),(R Z1865 u116 116)⟩,⟨(R u119 Z2831 119),Z7753,(R u119 Z2831 119),(R u119 Z2831 119)⟩,Z3874⟩,⟨⟨Z1127,(R Z6300 u77 77),Z1127,Z1127⟩,⟨(R u48 Z2041 48),(R (R (R Z7180 u11 11) u74 74) u75 75),(R u48 Z2041 48),(R u48 Z2041 48)⟩,Z3075,Z4920⟩⟩,⟨⟨⟨Z190,Z5395,Z190,Z190⟩,⟨(R u96 Z1450 96),Z6745,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2312,(R (R Z7340 u11 11) u75 75),Z2312,Z2312⟩,Z3378⟩,⟨⟨(R u9 (R u1 Z415 1) 9),Z5775,(R u9 (R u1 Z415 1) 9),(R u9 (R u1 Z415 1) 9)⟩,⟨(R u96 Z1656 96),(R (R Z6918 u11 11) u75 75),(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u112 Z2485 112),Z7493,(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3704⟩,⟨⟨(R Z986 u81 81),(R (R Z6108 u11 11) u75 75),(R Z986 u81 81),(R Z986 u81 81)⟩,⟨(R Z1918 u117 117),(R Z7074 u77 77),(R Z1918 u117 117),(R Z1918 u117 117)⟩,(R u49 Z2910 49),Z4296⟩,⟨⟨Z1175,(R Z6348 u77 77),Z1175,Z1175⟩,⟨Z2083,(R Z7205 u74 74),Z2083,Z2083⟩,Z3117,Z5038⟩⟩,⟨⟨⟨(R (R Z272 u2 2) u5 5),Z5416,(R (R Z272 u2 2) u5 5),(R (R Z272 u2 2) u5 5)⟩,⟨(R Z1516 u77 77),(R (R Z6769 u11 11) u75 75),(R Z1516 u77 77),(R Z1516 u77 77)⟩,⟨(R Z2347 u77 77),(R (R Z7375 u11 11) u75 75),(R Z2347 u77 77),(R Z2347 u77 77)⟩,Z3467⟩,⟨⟨Z622,Z5837,Z622,Z622⟩,⟨Z1756,(R Z6944 u77 77),Z1756,Z1756⟩,⟨(R u119 (R u113 Z2614 113) 119),Z7564,(R u119 (R u113 Z2614 113) 119),(R u119 (R u113 Z2614 113) 119)⟩,Z3771⟩,⟨⟨(R Z1037 u116 116),Z6158,(R Z1037 u116 116),(R Z1037 u116 116)⟩,⟨Z1957,Z7100,Z1957,Z1957⟩,Z2991,Z4732⟩,⟨⟨(R u32 Z1215 32),Z6448,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2151,(R Z7237 u74 74),Z2151,Z2151⟩,(R (R Z3157 u117 117) u121 121),Z5086⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z5192,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1327,Z6620,Z1327,Z1327⟩,⟨Z2226,(R (R (R Z7297 u11 11) u75 75) u77 77),Z2226,Z2226⟩,(R u119 Z3251 119)⟩,⟨⟨Z320,Z5694,Z320,Z320⟩,⟨(R u32 Z1578 32),Z6809,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u48 Z2408 48),(R Z7420 u77 77),(R u48 Z2408 48),(R u48 Z2408 48)⟩,Z3536⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5871,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1822,(R (R (R Z7037 u11 11) u74 74) u75 75),Z1822,Z1822⟩,⟨(R u118 (R Z2781 u117 117) 118),Z7651,(R u118 (R Z2781 u117 117) 118),(R u118 (R Z2781 u117 117) 118)⟩,Z3854⟩,⟨⟨Z1095,(R (R Z6244 u11 11) u75 75),Z1095,Z1095⟩,⟨Z2014,Z7155,Z2014,Z2014⟩,Z3034,Z4883⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u3 3),Z5369,(R (R Z164 u2 2) u3 3),(R (R Z164 u2 2) u3 3)⟩,⟨Z1404,Z6723,Z1404,Z1404⟩,⟨(R u48 Z2261 48),(R (R Z7320 u11 11) u75 75),(R u48 Z2261 48),(R u48 Z2261 48)⟩,Z3328⟩,⟨⟨Z354,Z5749,Z354,Z354⟩,⟨(R u96 Z1643 96),Z6900,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2473 112),(R Z7458 u77 77),(R u112 Z2473 112),(R u112 Z2473 112)⟩,Z3647⟩,⟨⟨(R Z934 u81 81),Z6048,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨(R Z1869 u116 116),(R (R Z7058 u11 11) u75 75),(R Z1869 u116 116),(R Z1869 u116 116)⟩,⟨(R u119 (R Z2836 u117 117) 119),Z7773,(R u119 (R Z2836 u117 117) 119),(R u119 (R Z2836 u117 117) 119)⟩,Z3878⟩,⟨⟨(R u118 Z1131 118),(R Z6312 u77 77),(R u118 Z1131 118),(R u118 Z1131 118)⟩,⟨(R u48 Z2048 48),(R (R (R Z7187 u11 11) u74 74) u75 75),(R u48 Z2048 48),(R u48 Z2048 48)⟩,(R Z3103 u116 116),Z4948⟩⟩,⟨⟨⟨(R u65 Z221 65),Z5403,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u96 Z1458 96),(R Z6750 u74 74),(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2318,(R (R Z7354 u11 11) u75 75),Z2318,Z2318⟩,Z3394⟩,⟨⟨(R u9 Z469 9),Z5783,(R u9 Z469 9),(R u9 Z469 9)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z6923 u11 11) u75 75),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2506 113),Z7503,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3733⟩,⟨⟨(R u52 Z993 52),Z6120,(R u52 Z993 52),(R u52 Z993 52)⟩,⟨Z1924,(R Z7081 u77 77),Z1924,Z1924⟩,Z2956,Z4536⟩,⟨⟨Z1185,Z6368,Z1185,Z1185⟩,⟨(R u9 Z2093 9),(R Z7214 u74 74),(R u9 Z2093 9),(R u9 Z2093 9)⟩,Z3121,Z5046⟩⟩,⟨⟨⟨Z282,Z5526,Z282,Z282⟩,⟨(R u32 Z1530 32),(R (R Z6776 u11 11) u75 75),(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u48 Z2361 48),(R (R Z7382 u11 11) u75 75),(R u48 Z2361 48),(R u48 Z2361 48)⟩,Z3493⟩,⟨⟨Z695,Z5849,Z695,Z695⟩,⟨Z1763,Z6968,Z1763,Z1763⟩,⟨(R u52 Z2645 52),Z7570,(R u52 Z2645 52),(R u52 Z2645 52)⟩,Z3794⟩,⟨⟨(R Z1041 u116 116),Z6166,(R Z1041 u116 116),(R Z1041 u116 116)⟩,⟨Z1963,Z7110,Z1963,Z1963⟩,(R Z2997 u121 121),Z4737⟩,⟨⟨(R u96 Z1229 96),Z6468,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2162,(R Z7256 u74 74),Z2162,Z2162⟩,Z3181,Z5131⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z5312,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u89 Z1338 89),Z6648,(R u89 Z1338 89),(R u89 Z1338 89)⟩,⟨(R Z2237 u75 75),(R (R (R Z7304 u11 11) u75 75) u77 77),(R Z2237 u75 75),(R Z2237 u75 75)⟩,Z3264⟩,⟨⟨Z332,Z5706,Z332,Z332⟩,⟨(R u96 Z1599 96),Z6821,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u112 Z2428 112),(R Z7425 u77 77),(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3613⟩,⟨⟨Z883,Z5960,Z883,Z883⟩,⟨(R u52 Z1834 52),(R Z7041 u74 74),(R u52 Z1834 52),(R u52 Z1834 52)⟩,⟨(R u118 (R Z2785 u117 117) 118),Z7665,(R u118 (R Z2785 u117 117) 118),(R u118 (R Z2785 u117 117) 118)⟩,Z3860⟩,⟨⟨Z1103,(R (R Z6264 u11 11) u75 75),Z1103,Z1103⟩,⟨(R u119 Z2019 119),Z7171,(R u119 Z2019 119),(R u119 Z2019 119)⟩,Z3045,Z4905⟩⟩,⟨⟨⟨Z177,Z5374,Z177,Z177⟩,⟨(R u32 Z1426 32),(R Z6731 u74 74),(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u112 Z2275 112),(R (R Z7325 u11 11) u75 75),(R u112 Z2275 112),(R u112 Z2275 112)⟩,Z3337⟩,⟨⟨Z380,Z5759,Z380,Z380⟩,⟨(R u96 Z1648 96),(R Z6907 u74 74),(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2477 112),(R Z7471 u77 77),(R u112 Z2477 112),(R u112 Z2477 112)⟩,Z3663⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z6073,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨Z1879,(R (R Z7065 u11 11) u75 75),Z1879,Z1879⟩,⟨(R (R Z2864 u54 54) u55 55),Z7816,(R (R Z2864 u54 54) u55 55),(R (R Z2864 u54 54) u55 55)⟩,Z3884⟩,⟨⟨Z1138,(R Z6323 u77 77),Z1138,Z1138⟩,⟨(R u112 Z2064 112),(R (R Z7192 u74 74) u77 77),(R u112 Z2064 112),(R u112 Z2064 112)⟩,Z3107,Z5002⟩⟩,⟨⟨⟨(R u65 Z233 65),Z5407,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1489 u25 25),(R Z6756 u74 74),(R Z1489 u25 25),(R Z1489 u25 25)⟩,⟨Z2332,(R (R Z7361 u11 11) u75 75),Z2332,Z2332⟩,Z3433⟩,⟨⟨Z478,Z5787,Z478,Z478⟩,⟨Z1723,(R (R Z6930 u11 11) u75 75),Z1723,Z1723⟩,⟨(R u118 (R u113 Z2553 113) 118),Z7511,(R u118 (R u113 Z2553 113) 118),(R u118 (R u113 Z2553 113) 118)⟩,Z3760⟩,⟨⟨Z1016,Z6136,Z1016,Z1016⟩,⟨Z1937,Z7087,Z1937,Z1937⟩,Z2965,Z4600⟩,⟨⟨(R u119 Z1190 119),Z6400,(R u119 Z1190 119),(R u119 Z1190 119)⟩,⟨(R Z2130 u121 121),(R Z7219 u74 74),(R Z2130 u121 121),(R Z2130 u121 121)⟩,Z3131,Z5057⟩⟩,⟨⟨⟨Z289,Z5576,Z289,Z289⟩,⟨(R u96 Z1546 96),(R Z6780 u77 77),(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u112 Z2376 112),(R Z7398 u77 77),(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z3500⟩,⟨⟨(R Z721 u77 77),Z5857,(R Z721 u77 77),(R Z721 u77 77)⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),Z6998,(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨(R u52 (R (R Z2649 u50 50) u51 51) 52),Z7590,(R u52 (R (R Z2649 u50 50) u51 51) 52),(R u52 (R (R Z2649 u50 50) u51 51) 52)⟩,Z3823⟩,⟨⟨(R (R Z1063 u5 5) u17 17),(R Z6182 u74 74),(R (R Z1063 u5 5) u17 17),(R (R Z1063 u5 5) u17 17)⟩,⟨(R u118 Z1970 118),Z7117,(R u118 Z1970 118),(R u118 Z1970 118)⟩,Z3005,Z4745⟩,⟨⟨(R u96 Z1238 96),Z6536,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2168,(R Z7269 u74 74),Z2168,Z2168⟩,(R u118 Z3192 118),Z5150⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z5168,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u96 Z1247 96),Z6568,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2189,(R Z7277 u74 74),Z2189,Z2189⟩,Z3223⟩,⟨⟨Z297,Z5635,Z297,Z297⟩,⟨(R u96 Z1557 96),(R Z6790 u77 77),(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u112 Z2387 112),(R Z7408 u77 77),(R u112 Z2387 112),(R u112 Z2387 112)⟩,Z3519⟩,⟨⟨(R (R Z773 u75 75) u77 77),Z5864,(R (R Z773 u75 75) u77 77),(R (R Z773 u75 75) u77 77)⟩,⟨Z1813,Z7008,Z1813,Z1813⟩,⟨(R u49 Z2699 49),Z7609,(R u49 Z2699 49),(R u49 Z2699 49)⟩,Z3831⟩,⟨⟨Z1071,(R Z6204 u74 74),Z1071,Z1071⟩,⟨Z1990,Z7138,Z1990,Z1990⟩,Z3015,Z4791⟩⟩,⟨⟨⟨(R u65 Z130 65),Z5357,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1360,(R Z6714 u74 74),Z1360,Z1360⟩,⟨Z2242,(R (R Z7310 u11 11) u75 75),Z2242,Z2242⟩,(R u112 (R u96 Z3300 96) 112)⟩,⟨⟨Z347,Z5716,Z347,Z347⟩,⟨(R u96 Z1604 96),Z6856,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u112 Z2433 112),(R Z7444 u77 77),(R u112 Z2433 112),(R u112 Z2433 112)⟩,Z3635⟩,⟨⟨Z920,Z5977,Z920,Z920⟩,⟨Z1853,(R Z7050 u74 74),Z1853,Z1853⟩,⟨(R u119 Z2822 119),Z7740,(R u119 Z2822 119),(R u119 Z2822 119)⟩,Z3869⟩,⟨⟨Z1124,(R (R Z6288 u11 11) u75 75),Z1124,Z1124⟩,⟨(R u48 Z2032 48),(R (R (R Z7176 u11 11) u74 74) u75 75),(R u48 Z2032 48),(R u48 Z2032 48)⟩,(R Z3051 u121 121),Z4915⟩⟩,⟨⟨⟨Z187,Z5381,Z187,Z187⟩,⟨(R u96 Z1444 96),Z6736,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u112 Z2286 112),(R (R Z7334 u11 11) u75 75),(R u112 Z2286 112),(R u112 Z2286 112)⟩,Z3357⟩,⟨⟨Z404,Z5770,Z404,Z404⟩,⟨(R u96 Z1653 96),(R Z6915 u74 74),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2482 112),(R Z7488 u77 77),(R u112 Z2482 112),(R u112 Z2482 112)⟩,Z3677⟩,⟨⟨(R Z983 u81 81),(R Z6102 u74 74),(R Z983 u81 81),(R Z983 u81 81)⟩,⟨Z1899,(R Z7070 u77 77),Z1899,Z1899⟩,(R u49 Z2901 49),Z4232⟩,⟨⟨Z1148,(R Z6344 u77 77),Z1148,Z1148⟩,⟨(R u112 Z2073 112),(R (R Z7201 u74 74) u77 77),(R u112 Z2073 112),(R u112 Z2073 112)⟩,Z3113,Z5030⟩⟩,⟨⟨⟨Z262,Z5413,Z262,Z262⟩,⟨(R u89 Z1505 89),(R (R Z6765 u11 11) u75 75),(R u89 Z1505 89),(R u89 Z1505 89)⟩,⟨(R Z2344 u77 77),(R (R Z7369 u11 11) u75 75),(R Z2344 u77 77),(R Z2344 u77 77)⟩,Z3452⟩,⟨⟨(R (R Z614 u74 74) u75 75),Z5816,(R (R Z614 u74 74) u75 75),(R (R Z614 u74 74) u75 75)⟩,⟨Z1749,(R Z6937 u77 77),Z1749,Z1749⟩,⟨(R u113 Z2558 113),Z7530,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3765⟩,⟨⟨Z1027,Z6143,Z1027,Z1027⟩,⟨(R u118 Z1953 118),Z7095,(R u118 Z1953 118),(R u118 Z1953 118)⟩,Z2987,Z4688⟩,⟨⟨Z1201,Z6424,Z1201,Z1201⟩,⟨Z2144,(R Z7231 u74 74),Z2144,Z2144⟩,(R (R Z3153 u117 117) u121 121),Z5080⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z5181,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121),Z6596,(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121)⟩,⟨Z2217,(R (R (R Z7293 u11 11) u75 75) u77 77),Z2217,Z2217⟩,(R Z3236 u55 55)⟩,⟨⟨Z308,Z5669,Z308,Z308⟩,⟨Z1570,Z6796,Z1570,Z1570⟩,⟨(R u48 Z2405 48),(R Z7413 u77 77),(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3527⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5868,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1818,Z7034,Z1818,Z1818⟩,⟨(R u118 Z2773 118),Z7632,(R u118 Z2773 118),(R u118 Z2773 118)⟩,Z3849⟩,⟨⟨(R (R Z1091 u81 81) u117 117),(R (R (R Z6234 u11 11) u75 75) u77 77),(R (R Z1091 u81 81) u117 117),(R (R Z1091 u81 81) u117 117)⟩,⟨(R u119 Z2009 119),Z7149,(R u119 Z2009 119),(R u119 Z2009 119)⟩,(R Z3023 u51 51),Z4861⟩⟩,⟨⟨⟨Z159,Z5363,Z159,Z159⟩,⟨(R u89 Z1397 89),Z6718,(R u89 Z1397 89),(R u89 Z1397 89)⟩,⟨(R u48 Z2254 48),(R (R Z7317 u11 11) u75 75),(R u48 Z2254 48),(R u48 Z2254 48)⟩,Z3320⟩,⟨⟨Z351,Z5746,Z351,Z351⟩,⟨(R u96 Z1608 96),Z6866,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u112 Z2437 112),(R Z7452 u77 77),(R u112 Z2437 112),(R u112 Z2437 112)⟩,Z3642⟩,⟨⟨(R Z931 u81 81),(R Z6036 u74 74),(R Z931 u81 81),(R Z931 u81 81)⟩,⟨Z1866,(R (R Z7054 u11 11) u75 75),Z1866,Z1866⟩,⟨(R u119 Z2832 119),Z7766,(R u119 Z2832 119),(R u119 Z2832 119)⟩,Z3875⟩,⟨⟨(R u118 Z1128 118),(R Z6301 u77 77),(R u118 Z1128 118),(R u118 Z1128 118)⟩,⟨(R u48 Z2044 48),(R (R (R Z7181 u11 11) u74 74) u75 75),(R u48 Z2044 48),(R u48 Z2044 48)⟩,(R Z3099 u116 116),Z4923⟩⟩,⟨⟨⟨Z191,Z5397,Z191,Z191⟩,⟨(R u96 Z1451 96),Z6746,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2313,(R (R Z7341 u11 11) u75 75),Z2313,Z2313⟩,Z3385⟩,⟨⟨(R u9 (R u1 Z424 1) 9),Z5776,(R u9 (R u1 Z424 1) 9),(R u9 (R u1 Z424 1) 9)⟩,⟨(R u96 Z1657 96),(R (R Z6919 u11 11) u75 75),(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u112 Z2487 112),Z7494,(R u112 Z2487 112),(R u112 Z2487 112)⟩,Z3708⟩,⟨⟨(R Z988 u81 81),(R Z6112 u77 77),(R Z988 u81 81),(R Z988 u81 81)⟩,⟨(R Z1920 u117 117),(R Z7075 u77 77),(R Z1920 u117 117),(R Z1920 u117 117)⟩,Z2946,Z4400⟩,⟨⟨(R u119 Z1178 119),Z6356,(R u119 Z1178 119),(R u119 Z1178 119)⟩,⟨Z2084,(R Z7206 u74 74),Z2084,Z2084⟩,Z3118,Z5041⟩⟩,⟨⟨⟨Z276,Z5417,Z276,Z276⟩,⟨Z1519,(R (R Z6770 u11 11) u75 75),Z1519,Z1519⟩,⟨Z2348,(R (R Z7376 u11 11) u75 75),Z2348,Z2348⟩,Z3488⟩,⟨⟨(R u9 Z630 9),Z5839,(R u9 Z630 9),(R u9 Z630 9)⟩,⟨Z1759,(R Z6945 u77 77),Z1759,Z1759⟩,⟨(R u113 Z2615 113),Z7565,(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3773⟩,⟨⟨(R Z1038 u116 116),Z6160,(R Z1038 u116 116),(R Z1038 u116 116)⟩,⟨(R u118 Z1958 118),Z7104,(R u118 Z1958 118),(R u118 Z1958 118)⟩,(R Z2993 u121 121),Z4733⟩,⟨⟨(R u32 Z1218 32),Z6456,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2153,(R Z7249 u74 74),Z2153,Z2153⟩,Z3158,Z5105⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z5274,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1330 u25 25),Z6624,(R Z1330 u25 25),(R Z1330 u25 25)⟩,⟨Z2227,(R (R (R Z7298 u11 11) u75 75) u77 77),Z2227,Z2227⟩,(R u119 Z3252 119)⟩,⟨⟨(R (R Z321 u3 3) u5 5),Z5695,(R (R Z321 u3 3) u5 5),(R (R Z321 u3 3) u5 5)⟩,⟨(R u32 Z1579 32),Z6810,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u48 Z2409 48),(R Z7421 u77 77),(R u48 Z2409 48),(R u48 Z2409 48)⟩,Z3568⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5872,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u52 Z1828 52),(R (R Z7038 u74 74) u77 77),(R u52 Z1828 52),(R u52 Z1828 52)⟩,⟨(R u118 (R Z2782 u117 117) 118),Z7658,(R u118 (R Z2782 u117 117) 118),(R u118 (R Z2782 u117 117) 118)⟩,Z3855⟩,⟨⟨Z1096,(R (R Z6248 u11 11) u75 75),Z1096,Z1096⟩,⟨(R u119 Z2015 119),Z7156,(R u119 Z2015 119),(R u119 Z2015 119)⟩,Z3035,Z4887⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u3 3),Z5370,(R (R Z165 u2 2) u3 3),(R (R Z165 u2 2) u3 3)⟩,⟨(R Z1411 u75 75),Z6724,(R Z1411 u75 75),(R Z1411 u75 75)⟩,⟨(R u112 Z2269 112),(R (R Z7322 u11 11) u75 75),(R u112 Z2269 112),(R u112 Z2269 112)⟩,Z3331⟩,⟨⟨Z377,Z5750,Z377,Z377⟩,⟨(R u96 Z1644 96),(R (R (R Z6901 u11 11) u74 74) u75 75),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2474 112),(R Z7459 u77 77),(R u112 Z2474 112),(R u112 Z2474 112)⟩,Z3649⟩,⟨⟨Z936,Z6062,Z936,Z936⟩,⟨(R Z1870 u116 116),(R (R Z7059 u11 11) u75 75),(R Z1870 u116 116),(R Z1870 u116 116)⟩,⟨(R u119 (R Z2837 u117 117) 119),Z7774,(R u119 (R Z2837 u117 117) 119),(R u119 (R Z2837 u117 117) 119)⟩,Z3879⟩,⟨⟨Z1133,(R Z6316 u77 77),Z1133,Z1133⟩,⟨(R u48 Z2050 48),(R (R Z7188 u74 74) u77 77),(R u48 Z2050 48),(R u48 Z2050 48)⟩,(R Z3104 u116 116),Z4969⟩⟩,⟨⟨⟨(R u65 Z226 65),Z5404,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1466,(R Z6751 u74 74),Z1466,Z1466⟩,⟨Z2326,(R (R Z7355 u11 11) u75 75),Z2326,Z2326⟩,Z3395⟩,⟨⟨Z471,Z5784,Z471,Z471⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z6924 u11 11) u75 75),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2509 113),Z7504,(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3738⟩,⟨⟨(R u52 Z999 52),Z6122,(R u52 Z999 52),(R u52 Z999 52)⟩,⟨Z1925,Z7082,Z1925,Z1925⟩,Z2958,Z4564⟩,⟨⟨Z1186,Z6372,Z1186,Z1186⟩,⟨(R u9 Z2102 9),(R Z7215 u74 74),(R u9 Z2102 9),(R u9 Z2102 9)⟩,Z3124,Z5052⟩⟩,⟨⟨⟨Z283,Z5529,Z283,Z283⟩,⟨(R u32 Z1532 32),(R (R Z6777 u11 11) u75 75),(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u48 Z2362 48),(R (R Z7395 u11 11) u75 75),(R u48 Z2362 48),(R u48 Z2362 48)⟩,Z3495⟩,⟨⟨Z697,Z5851,Z697,Z697⟩,⟨Z1765,Z6969,Z1765,Z1765⟩,⟨(R u52 Z2646 52),Z7576,(R u52 Z2646 52),(R u52 Z2646 52)⟩,Z3797⟩,⟨⟨Z1042,Z6168,Z1042,Z1042⟩,⟨(R u118 Z1966 118),Z7111,(R u118 Z1966 118),(R u118 Z1966 118)⟩,Z2999,Z4741⟩,⟨⟨(R u96 Z1232 96),Z6484,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2164,(R Z7257 u74 74),Z2164,Z2164⟩,(R Z3182 u54 54),Z5138⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z5328,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u89 Z1340 89),Z6652,(R u89 Z1340 89),(R u89 Z1340 89)⟩,⟨(R Z2238 u75 75),(R (R (R Z7305 u11 11) u75 75) u77 77),(R Z2238 u75 75),(R Z2238 u75 75)⟩,(R u48 (R u32 Z3274 32) 48)⟩,⟨⟨Z333,Z5707,Z333,Z333⟩,⟨(R u96 Z1600 96),Z6828,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u112 Z2429 112),(R Z7427 u77 77),(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3619⟩,⟨⟨(R (R Z905 u17 17) u50 50),(R Z5964 u74 74),(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,⟨Z1845,(R Z7043 u74 74),Z1845,Z1845⟩,⟨(R u119 Z2818 119),Z7672,(R u119 Z2818 119),(R u119 Z2818 119)⟩,Z3861⟩,⟨⟨Z1116,(R (R Z6265 u11 11) u75 75),Z1116,Z1116⟩,⟨(R u119 Z2020 119),Z7172,(R u119 Z2020 119),(R u119 Z2020 119)⟩,(R Z3046 u121 121),Z4907⟩⟩,⟨⟨⟨Z179,Z5375,Z179,Z179⟩,⟨(R u32 Z1430 32),(R (R Z6732 u11 11) u75 75),(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u112 Z2279 112),(R (R Z7329 u11 11) u75 75),(R u112 Z2279 112),(R u112 Z2279 112)⟩,Z3339⟩,⟨⟨Z382,Z5760,Z382,Z382⟩,⟨(R u96 Z1649 96),(R Z6908 u74 74),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2478 112),(R Z7472 u77 77),(R u112 Z2478 112),(R u112 Z2478 112)⟩,Z3665⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z6075,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨(R (R Z1893 u5 5) u33 33),(R (R Z7066 u11 11) u75 75),(R (R Z1893 u5 5) u33 33),(R (R Z1893 u5 5) u33 33)⟩,⟨(R u119 (R u118 Z2869 118) 119),Z7817,(R u119 (R u118 Z2869 118) 119),(R u119 (R u118 Z2869 118) 119)⟩,Z3885⟩,⟨⟨(R u118 Z1139 118),(R Z6324 u77 77),(R u118 Z1139 118),(R u118 Z1139 118)⟩,⟨(R u112 Z2065 112),(R (R Z7193 u74 74) u77 77),(R u112 Z2065 112),(R u112 Z2065 112)⟩,Z3108,Z5014⟩⟩,⟨⟨⟨(R u65 Z239 65),Z5408,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u89 Z1497 89),(R Z6757 u74 74),(R u89 Z1497 89),(R u89 Z1497 89)⟩,⟨Z2333,(R (R Z7362 u11 11) u75 75),Z2333,Z2333⟩,Z3434⟩,⟨⟨(R Z588 u11 11),Z5788,(R Z588 u11 11),(R Z588 u11 11)⟩,⟨(R (R Z1733 u33 33) u50 50),(R (R Z6931 u11 11) u75 75),(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨(R u118 (R u113 Z2554 113) 118),Z7522,(R u118 (R u113 Z2554 113) 118),(R u118 (R u113 Z2554 113) 118)⟩,Z3761⟩,⟨⟨Z1017,Z6138,Z1017,Z1017⟩,⟨Z1942,Z7088,Z1942,Z1942⟩,(R Z2967 u50 50),Z4624⟩,⟨⟨Z1191,Z6402,Z1191,Z1191⟩,⟨(R (R Z2133 u73 73) u121 121),(R Z7225 u74 74),(R (R Z2133 u73 73) u121 121),(R (R Z2133 u73 73) u121 121)⟩,Z3134,Z5063⟩⟩,⟨⟨⟨Z293,Z5583,Z293,Z293⟩,⟨(R u96 Z1547 96),(R Z6781 u77 77),(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u112 Z2377 112),(R Z7399 u77 77),(R u112 Z2377 112),(R u112 Z2377 112)⟩,Z3501⟩,⟨⟨(R Z723 u74 74),Z5859,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),Z6999,(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨(R u52 (R (R Z2650 u50 50) u51 51) 52),Z7594,(R u52 (R (R Z2650 u50 50) u51 51) 52),(R u52 (R (R Z2650 u50 50) u51 51) 52)⟩,Z3826⟩,⟨⟨(R (R Z1065 u5 5) u17 17),(R Z6184 u74 74),(R (R Z1065 u5 5) u17 17),(R (R Z1065 u5 5) u17 17)⟩,⟨Z1972,Z7130,Z1972,Z1972⟩,Z3006,Z4749⟩,⟨⟨(R u96 Z1241 96),Z6540,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2170,(R Z7270 u74 74),Z2170,Z2170⟩,(R u118 Z3193 118),Z5151⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23842 ok23842)
