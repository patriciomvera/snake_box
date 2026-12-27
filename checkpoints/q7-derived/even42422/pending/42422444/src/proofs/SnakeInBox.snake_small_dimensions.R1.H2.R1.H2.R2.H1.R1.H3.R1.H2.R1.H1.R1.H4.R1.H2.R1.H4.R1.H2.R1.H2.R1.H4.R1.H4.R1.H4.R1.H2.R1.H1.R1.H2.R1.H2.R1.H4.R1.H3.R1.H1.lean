import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H3_R1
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
private def s32118 : Store4 := (node (node (node (node (node (node (lf 1204357) (lf 3350935) (lf 1204357) (lf 1204357)) (node (lf 11879653543) (lf 7527046288075924013086) (lf 11879653543) (lf 11879653543)) (node (lf 8412670172895966150788) (lf 97867339808794) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1810641) (lf 7453232284685629177876) (lf 1810641) (lf 1810641))) (node (node (lf 918828892453707908) (lf 3473785) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 11879702697) (lf 9297996778346138517550) (lf 11879702697) (lf 11879702697)) (node (lf 44535523139655) (lf 945863684692525124) (lf 44535523139655) (lf 44535523139655)) (node (lf 16107815086) (lf 891802890870751258) (lf 16107815086) (lf 16107815086))) (node (node (lf 117110136348821) (lf 5829873768000938803216) (lf 117110136348821) (lf 117110136348821)) (node (lf 93696104703966975552176150) (lf 9150666042126304673878) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 134704470204565) (lf 7748542312855034740744) (lf 134704470204565) (lf 134704470204565)) (node (lf 1693423836756377656) (lf 7748524313849688014884) (lf 1693423836756377656) (lf 1693423836756377656))) (node (node (lf 85837127663781805736230924) (lf 8855337958876459368472) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 12685107357) (lf 738678859104550926) (lf 12685107357) (lf 12685107357)) (node (lf 121510733439179) (lf 1107963581577773070) (lf 121510733439179) (lf 121510733439179)) (node (lf 3547567) (lf 9224281871739832057924) (lf 3547567) (lf 3547567)))) (node (node (node (lf 22541666230281) (lf 3342663) (lf 22541666230281) (lf 22541666230281)) (node (lf 1523886) (lf 9297978755151535980574) (lf 1523886) (lf 1523886)) (node (lf 119310502125765) (lf 137449758998554) (lf 119310502125765) (lf 119310502125765)) (node (lf 1876133) (lf 9076689878363098628116) (lf 1876133) (lf 1876133))) (node (node (lf 9346855575561) (lf 3506559) (lf 9346855575561) (lf 9346855575561)) (node (lf 102816619602099) (lf 7896107283534492270646) (lf 102816619602099) (lf 102816619602099)) (node (lf 14966972559) (lf 1107994370789785670) (lf 14966972559) (lf 14966972559)) (node (lf 16577880275) (lf 882803388063301658) (lf 16577880275) (lf 16577880275))) (node (node (lf 1252047979033116695) (lf 8043537100045640073232) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 9076653869361651925158) (lf 137449759055994) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 119311441748167) (lf 7453160222693544607756) (lf 119311441748167) (lf 119311441748167)) (node (lf 140204578660539) (lf 7305793449980110340134) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 105014031999119) (lf 8855148809891132719132) (lf 105014031999119) (lf 105014031999119)) (node (lf 12819325111) (lf 1157560353694859278) (lf 12819325111) (lf 12819325111)) (node (lf 8389369941) (lf 9224119712466432475150) (lf 8389369941) (lf 8389369941)) (node (lf 3408153) (lf 1108019662040252486) (lf 3408153) (lf 3408153)))) (node (node (node (lf 756688309946753156) (lf 3277139) (lf 756688309946753156) (lf 756688309946753156)) (node (lf 103915460010125) (lf 8855419026968287068190) (lf 103915460010125) (lf 103915460010125)) (node (lf 113263389532354) (lf 1125990077601628196) (lf 113263389532354) (lf 113263389532354)) (node (lf 16712081577) (lf 945838390623027222) (lf 16712081577) (lf 16712081577))) (node (node (lf 7674638256168252850316) (lf 981891932425502760) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 29140480991253) (lf 8043681238323460374586) (lf 29140480991253) (lf 29140480991253)) (node (lf 16174948557) (lf 1157562557281550418) (lf 16174948557) (lf 16174948557)) (node (lf 134705544077493) (lf 1062958370958917658) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 1253401) (lf 9372026932528314974224) (lf 1253401) (lf 1253401)) (node (lf 12416639129) (lf 1157554855733985288) (lf 12416639129) (lf 12416639129)) (node (lf 9076798001593970114710) (lf 7453286323483111211020) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 9445872513900345131196) (lf 8707809049979369701414) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 1319057) (lf 7822230220953321111580) (lf 1319057) (lf 1319057)) (node (lf 1564857) (lf 134151224328212) (lf 1564857) (lf 1564857)) (node (lf 6376087639) (lf 7748542316153569624078) (lf 6376087639) (lf 6376087639)) (lf 3178789))) (node (node (node (lf 42333143965709) (lf 3539297) (lf 42333143965709) (lf 42333143965709)) (node (lf 1433743) (lf 9372026945722454507560) (lf 1433743) (lf 1433743)) (node (lf 114912724082829) (lf 1157562554328760358) (lf 114912724082829) (lf 114912724082829)) (node (lf 1639378441399271468) (lf 7748434234160559046678) (lf 1639378441399271468) (lf 1639378441399271468))) (node (node (lf 1243039678521868309) (lf 963886881576763476) (lf 1243039678521868309) (lf 1243039678521868309)) (node (lf 134702322458773) (lf 9371900864724097204300) (lf 134702322458773) (lf 134702322458773)) (node (lf 133605092909203) (lf 675614712641273864) (lf 133605092909203) (lf 133605092909203)) (node (lf 140204444672243) (lf 1126035154961088538) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 32437673631771) (lf 9297870665461944008728) (lf 32437673631771) (lf 32437673631771)) (node (lf 16845873339) (lf 1157516373094875148) (lf 16845873339) (lf 16845873339)) (node (lf 14564270233) (lf 7453151216593801478158) (lf 14564270233) (lf 14564270233)) (node (lf 1056895) (lf 7748542335944778924082) (lf 1056895) (lf 1056895))) (node (node (lf 1368103) (lf 8043681221830785957916) (lf 1368103) (lf 1368103)) (node (lf 1630403) (lf 891801246972297238) (lf 1630403) (lf 1630403)) (node (lf 14966972575) (lf 1098960782382776340) (lf 14966972575) (lf 14966972575)) (lf 3211569)))) (node (node (node (node (lf 9463472261) (lf 3473729) (lf 9463472261) (lf 9463472261)) (node (lf 11879653541) (lf 9297942726354516951070) (lf 11879653541) (lf 11879653541)) (node (lf 118211393167559) (lf 108862456250394) (lf 118211393167559) (lf 118211393167559)) (node (lf 2105561) (lf 9076545763175022510100) (lf 2105561) (lf 2105561))) (node (node (lf 25840603766799) (lf 3219847) (lf 25840603766799) (lf 25840603766799)) (node (lf 11879686289) (lf 7896026217641687826484) (lf 11879686289) (lf 11879686289)) (node (lf 114912858300615) (lf 141303620337732) (lf 114912858300615) (lf 114912858300615)) (node (lf 1657395039200706608) (lf 134151424737306) (lf 1657395039200706608) (lf 1657395039200706608))) (node (node (lf 7822230220957885309074) (lf 7379400270195359711248) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 101717107859607) (lf 9150666044325327929434) (lf 101717107859607) (lf 101717107859607)) (node (lf 9002984002601856041108) (lf 639588114645499916) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 9445854497302812229816) (lf 7748542328248197529636) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 990895282853224588) (lf 9372026936926361485336) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 16980091061) (lf 882794047180668942) (lf 16980091061) (lf 16980091061)) (node (lf 138003676356811) (lf 7453223274187839537166) (lf 138003676356811) (lf 138003676356811)) (node (lf 3293449) (lf 9224480030123436720196) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1188972293469110281) (lf 3162443) (lf 1188972293469110281) (lf 1188972293469110281)) (node (lf 59927477723149) (lf 7896044219945569435678) (lf 59927477723149) (lf 59927477723149)) (node (lf 14564270279) (lf 801730904430362660) (lf 14564270279) (lf 14564270279)) (node (lf 16443547845) (lf 9076707892761608142868) (lf 16443547845) (lf 16443547845))) (node (node (lf 44531361898505) (lf 981891930814890000) (lf 44531361898505) (lf 44531361898505)) (node (lf 102816619585683) (lf 9298077847537477845046) (lf 102816619585683) (lf 102816619585683)) (node (lf 5436465169) (lf 134153975898186) (lf 5436465169) (lf 5436465169)) (node (lf 16309182643) (lf 1062947375842476058) (lf 16309182643) (lf 16309182643))) (node (node (lf 100615985504407) (lf 9371765723749927010320) (lf 100615985504407) (lf 100615985504407)) (node (lf 9076653868811560468630) (lf 725160912994074632) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 135804250415255) (lf 909804095509053452) (lf 135804250415255) (lf 135804250415255)) (node (lf 1144052860663316666) (lf 9076680881059448520742) (lf 1144052860663316666) (lf 1144052860663316666))) (node (node (lf 999887088878010510) (lf 7379454319987958022172) (lf 999887088878010510) (lf 999887088878010510)) (node (lf 12819292335) (lf 1157507577538592788) (lf 12819292335) (lf 12819292335)) (node (lf 8389369885) (lf 7748434229762512535566) (lf 8389369885) (lf 8389369885)) (node (lf 3522841) (lf 9076743951245441122378) (lf 3522841) (lf 3522841)))) (node (node (node (lf 900812294652559497) (lf 3424597) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 11142112670088899641358) (lf 9298239963929923944478) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 59928820162635) (lf 882796797234806822) (lf 59928820162635) (lf 59928820162635)) (node (lf 136355549839528) (lf 1125982378402201622) (lf 136355549839528) (lf 136355549839528))) (node (node (lf 12013707411) (lf 878301994975412276) (lf 12013707411) (lf 12013707411)) (node (lf 101716973740181) (lf 8043708259921224646714) (lf 101716973740181) (lf 101716973740181)) (node (lf 16174948497) (lf 1126029660020228204) (lf 16174948497) (lf 16174948497)) (node (lf 9150688575524852891828) (lf 945866977925742618) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 84628054252200188107194376) (lf 6641530511643681980440) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 12416524441) (lf 1125988426656464904) (lf 12416524441) (lf 12416524441)) (node (lf 8120901717) (lf 8707754992490189996044) (lf 8120901717) (lf 8120901717)) (node (lf 2089087) (lf 1099008062591434790) (lf 2089087) (lf 2089087))) (node (node (lf 160532187643941) (lf 7896026204447548293148) (lf 160532187643941) (lf 160532187643941)) (node (lf 1548473) (lf 1125988427461771284) (lf 1548473) (lf 1548473)) (node (lf 8523604055) (lf 1098993767329447950) (lf 8523604055) (lf 8523604055)) (lf 3309861))) (node (node (node (lf 95117487743109) (lf 3285391) (lf 95117487743109) (lf 95117487743109)) (node (lf 12819226767) (lf 8043618180232095678508) (lf 12819226767) (lf 12819226767)) (node (lf 130306960629963) (lf 1157533967831318578) (lf 130306960629963) (lf 130306960629963)) (node (lf 130307497500845) (lf 7453376400973216923670) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 99516071190675) (lf 1117012567442522202) (lf 99516071190675) (lf 99516071190675)) (node (lf 9002839869819446395028) (lf 9298140910026889052236) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 8929206034056095482002) (lf 1062924286098096136) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 136905775308983) (lf 8707610890496253411364) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 50031738724379) (lf 8043537104443686584344) (lf 50031738724379) (lf 50031738724379)) (node (lf 1126004373065261234) (lf 891801246301208588) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 51133398278171) (lf 6124994650483552600078) (lf 51133398278171) (lf 51133398278171)) (node (lf 2105599) (lf 9224281861844227407922) (lf 2105599) (lf 2105599))) (node (node (lf 100617059377319) (lf 9371864809538799108124) (lf 100617059377319) (lf 100617059377319)) (node (lf 46734412161093) (lf 945844442500841494) (lf 46734412161093) (lf 46734412161093)) (node (lf 778273) (lf 801722100888059924) (lf 778273) (lf 778273)) (lf 3277107)))) (node (node (node (node (lf 10000375941) (lf 3178821) (lf 10000375941) (lf 10000375941)) (node (lf 11879653513) (lf 7822230222052832739358) (lf 11879653513) (lf 11879653513)) (node (lf 117661570228418) (lf 115459526115354) (lf 117661570228418) (lf 117661570228418)) (node (lf 9445732885817342951584) (lf 7748434233061047418900) (lf 9445732885817342951584) (lf 9445732885817342951584))) (node (node (lf 43433863667727) (lf 3416479) (lf 43433863667727) (lf 43433863667727)) (node (lf 16174686353) (lf 7822320306140008218676) (lf 16174686353) (lf 16174686353)) (node (lf 122609439695047) (lf 909835987185123398) (lf 122609439695047) (lf 122609439695047)) (node (lf 1974481) (lf 882796790993436698) (lf 1974481) (lf 1974481))) (node (node (lf 1237015) (lf 6641539514444890226704) (lf 1237015) (lf 1237015)) (node (lf 100617327796375) (lf 9372063014101892137072) (lf 100617327796375) (lf 100617327796375)) (node (lf 48934106587159) (lf 7305550241306580729868) (lf 48934106587159) (lf 48934106587159)) (node (lf 68727731871803) (lf 8707809048879858073636) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 34636696870935) (lf 6641539521041959993372) (lf 34636696870935) (lf 34636696870935)) (node (lf 4228341815) (lf 909815644944941070) (lf 4228341815) (lf 4228341815)) (node (lf 1126021967399051474) (lf 6567788565847425204238) (lf 1126021967399051474) (lf 1126021967399051474)) (node (lf 3490065) (lf 9076707920249398837318) (lf 3490065) (lf 3490065)))) (node (node (node (lf 92918464454789) (lf 3391821) (lf 92918464454789) (lf 92918464454789)) (node (lf 15906250925) (lf 9297996769550045495326) (lf 15906250925) (lf 15906250925)) (node (lf 13490495625) (lf 891802896977936420) (lf 13490495625) (lf 13490495625)) (node (lf 974887) (lf 1108019658684809236) (lf 974887) (lf 974887))) (node (node (lf 82209907356971112272592904) (lf 981891931620196380) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 837769598330101906) (lf 8043744286519220420662) (lf 837769598330101906) (lf 837769598330101906)) (node (lf 7583965257) (lf 1126010968322555978) (lf 7583965257) (lf 7583965257)) (node (lf 139104664576181) (lf 891820483057057818) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 118208171532435) (lf 7822320286348798918672) (lf 118208171532435) (lf 118208171532435)) (node (lf 8120639543) (lf 88519813054472) (lf 8120639543) (lf 8120639543)) (node (lf 135804653068487) (lf 1125976880844062732) (lf 135804653068487) (lf 135804653068487)) (node (lf 68727732019293) (lf 1098987171870195750) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 1318945) (lf 8043555121041219354652) (lf 1318945) (lf 1318945)) (node (lf 17114325167) (lf 1157516373631746068) (lf 17114325167) (lf 17114325167)) (node (lf 14832853149) (lf 7305793436785970806798) (lf 14832853149) (lf 14832853149)) (node (lf 3440925) (lf 1126034060818202698) (lf 3440925) (lf 3440925)))) (node (node (node (lf 221199) (lf 3359067) (lf 221199) (lf 221199)) (node (lf 1450159) (lf 7379508369780556333096) (lf 1450159) (lf 1450159)) (node (lf 59928551710733) (lf 1157536166049300518) (lf 59928551710733) (lf 59928551710733)) (node (lf 1941613) (lf 7305658333195195957270) (lf 1941613) (lf 1941613))) (node (node (lf 14161436819) (lf 963877534855512118) (lf 14161436819) (lf 14161436819)) (node (lf 134702322573477) (lf 9150566947541339553850) (lf 134702322573477) (lf 134702322573477)) (node (lf 185823237144659) (lf 141304023384186) (lf 185823237144659) (lf 185823237144659)) (node (lf 8523817079) (lf 1062964968028782618) (lf 8523817079) (lf 8523817079))) (node (node (lf 119307280507017) (lf 7895909108658213191704) (lf 119307280507017) (lf 119307280507017)) (node (lf 1531963) (lf 1157506477490077708) (lf 1531963) (lf 1531963)) (node (lf 8120901657) (lf 7748542315054057996300) (lf 8120901657) (lf 8120901657)) (node (lf 14093889002893577273406) (lf 7305793456577180106802) (lf 14093889002893577273406) (lf 14093889002893577273406))) (node (node (lf 125905692598437) (lf 7600896313666168111132) (lf 125905692598437) (lf 125905692598437)) (node (lf 1515697) (lf 738678859641421846) (lf 1515697) (lf 1515697)) (node (lf 14967070935) (lf 1126034056791670798) (lf 14967070935) (lf 14967070935)) (lf 3309863))) (node (node (node (lf 95118293049477) (lf 3482023) (lf 95118293049477) (lf 95118293049477)) (node (lf 7583703087) (lf 9150503889449974857772) (lf 7583703087) (lf 7583703087)) (node (lf 130305886822541) (lf 1157540564901183538) (lf 130305886822541) (lf 130305886822541)) (node (lf 1080994217999302828) (lf 7748542320551616135190) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 117110136283283) (lf 1144052856904466556) (lf 117110136283283) (lf 117110136283283)) (node (lf 34638307680295) (lf 9298276018015710412876) (lf 34638307680295) (lf 34638307680295)) (node (lf 12544200349672429617172) (lf 7453232278088559411208) (lf 12544200349672429617172) (lf 12544200349672429617172)) (node (lf 1144050661371822294) (lf 7305712384087305895972) (lf 1144050661371822294) (lf 1144050661371822294))) (node (node (lf 6107389979) (lf 7896017195049270280216) (lf 6107389979) (lf 6107389979)) (node (lf 8389107771) (lf 141303619878924) (lf 8389107771) (lf 8389107771)) (node (lf 52232909905947) (lf 747675606019424270) (lf 52232909905947) (lf 52232909905947)) (node (lf 3187075) (lf 7453376426261984362564) (lf 3187075) (lf 3187075))) (node (node (lf 12215238823) (lf 8855419025868775440412) (lf 12215238823) (lf 12215238823)) (node (lf 117111747322053) (lf 141303619960854) (lf 117111747322053) (lf 117111747322053)) (node (lf 729169) (lf 945837291111399444) (lf 729169) (lf 729169)) (lf 3424565)))) (node (node (node (node (lf 13221666949) (lf 3293509) (lf 13221666949) (lf 13221666949)) (node (lf 12483674284) (lf 6863008537417445982238) (lf 12483674284) (lf 12483674284)) (node (lf 44535120453641) (lf 16375881754) (lf 44535120453641) (lf 44535120453641)) (node (lf 16242213058) (lf 7748515297854340235284) (lf 16242213058) (lf 16242213058))) (node (node (lf 113261375783055) (lf 3359103) (lf 113261375783055) (lf 113261375783055)) (node (lf 1378133375436881971) (lf 9372080995515052818484) (lf 1378133375436881971) (lf 1378133375436881971)) (node (lf 122609439694991) (lf 1157540566243360838) (lf 122609439694991) (lf 122609439694991)) (node (lf 16846332147) (lf 1062940778772611098) (lf 16846332147) (lf 16846332147))) (node (node (lf 47832447049751) (lf 8043492064049366286352) (lf 47832447049751) (lf 47832447049751)) (node (lf 135802505322663) (lf 141301337702433) (lf 135802505322663) (lf 135802505322663)) (node (lf 65426781003799) (lf 9076437672385918910476) (lf 65426781003799) (lf 65426781003799)) (node (lf 1702429936633724986) (lf 7453286337776762372134) (lf 1702429936633724986) (lf 1702429936633724986))) (node (node (lf 52231030431771) (lf 7600770212876601507868) (lf 52231030431771) (lf 52231030431771)) (node (lf 4228309023) (lf 1157554856136638478) (lf 4228309023) (lf 4228309023)) (node (lf 6241869909) (lf 7748380186566983991310) (lf 6241869909) (lf 6241869909)) (node (lf 3326229) (lf 9076743949046417866822) (lf 3326229) (lf 3326229)))) (node (node (node (lf 92919001391241) (lf 3539279) (lf 92919001391241) (lf 92919001391241)) (node (lf 12684992653) (lf 9371864810638310735902) (lf 12684992653) (lf 12684992653)) (node (lf 5302231115) (lf 134151425761316) (lf 5302231115) (lf 5302231115)) (node (lf 16175112361) (lf 801723200399687702) (lf 16175112361) (lf 16175112361))) (node (node (lf 79724190736521) (lf 981891931754414110) (lf 79724190736521) (lf 79724190736521)) (node (lf 1089973376620322962) (lf 9298140897932261146678) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 14027448521) (lf 134154512769106) (lf 14027448521) (lf 14027448521)) (node (lf 136905641074869) (lf 1107993268392067098) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 963857191877664914) (lf 9298059812248247402512) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 8120639529) (lf 882794046778015752) (lf 8120639529) (lf 8120639529)) (node (lf 8191327264458147414166) (lf 7748380185467472363532) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 114852675792889672121417788) (lf 8707773021182350671910) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 270353) (lf 8043564128240474112028) (lf 270353) (lf 270353)) (node (lf 499761) (lf 1157533965818052628) (lf 499761) (lf 499761)) (node (lf 16980353229) (lf 8707754993589701623822) (lf 16980353229) (lf 16980353229)) (lf 3408159))) (node (node (node (lf 1946296333) (lf 3440993) (lf 1946296333) (lf 1946296333)) (node (lf 11745419407) (lf 7379535391378320605224) (lf 11745419407) (lf 11745419407)) (node (lf 100344827939109294114947084) (lf 134151559979046) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 68726792233005) (lf 9076545764274534137878) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 46731190542357) (lf 981894683016511560) (lf 46731190542357) (lf 46731190542357)) (node (lf 134702591025301) (lf 9372080998813587701818) (lf 134702591025301) (lf 134702591025301)) (node (lf 118211795902611) (lf 1098956383530893320) (lf 118211795902611) (lf 118211795902611)) (node (lf 8121147447) (lf 1108015258624950298) (lf 8121147447) (lf 8121147447))) (node (node (lf 7969822190145161576596) (lf 6862900447727854010392) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 67623924949019) (lf 141296639623180) (lf 67623924949019) (lf 67623924949019)) (node (lf 14564384921) (lf 5534689832924518449166) (lf 14564384921) (lf 14564384921)) (node (lf 17114783967) (lf 8707755013380910923826) (lf 17114783967) (lf 17114783967))) (node (node (lf 1026919682631073957) (lf 9150422815860589019164) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 2105521) (lf 801729254424723478) (lf 2105521) (lf 2105521)) (node (lf 14967038159) (lf 6567716511551922028564) (lf 14967038159) (lf 14967038159)) (lf 3522857))) (node (node (node (lf 774704907479523460) (lf 3375481) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 7583703081) (lf 9372026947921477763116) (lf 7583703081) (lf 7583703081)) (node (lf 8707854109071898132620) (lf 141303620190258) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16174932143) (lf 9076743922658138800150) (lf 16174932143) (lf 16174932143))) (node (node (lf 99516071190661) (lf 6862873421732043227152) (lf 99516071190661) (lf 99516071190661)) (node (lf 65424633159703) (lf 9372081009808703979598) (lf 65424633159703) (lf 65424633159703)) (node (lf 134704470319253) (lf 7453367386077380771848) (lf 134704470319253) (lf 134704470319253)) (node (lf 1144050111280234678) (lf 7453367401470543560740) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 51129237069845) (lf 7379535382582227583000) (lf 51129237069845) (lf 51129237069845)) (node (lf 8389107757) (lf 1157506477624295438) (lf 8389107757) (lf 8389107757)) (node (lf 50033349713947) (lf 909805195020681230) (lf 50033349713947) (lf 50033349713947)) (node (lf 3416479) (lf 9224263857341322543172) (lf 3416479) (lf 3416479))) (node (node (lf 10920724715757726105608) (lf 9372026939125384740892) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 125907840311429) (lf 90170758299674) (lf 125907840311429) (lf 125907840311429)) (node (lf 1827025) (lf 7305649324896429572116) (lf 1827025) (lf 1827025)) (lf 3506487))))) (node (node (node (node (node (lf 1597573) (lf 3375425) (lf 1597573) (lf 1597573)) (node (lf 12416524455) (lf 9371720695450234617886) (lf 12416524455) (lf 12416524455)) (node (lf 1630279) (lf 141299189956634) (lf 1630279) (lf 1630279)) (node (lf 2105565) (lf 7748380189865518874644) (lf 2105565) (lf 2105565))) (node (node (lf 7527046286980976582788) (lf 3506553) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 11879702673) (lf 9371783754641110941742) (lf 11879702673) (lf 11879702673)) (node (lf 52232104534087) (lf 1157540566109143108) (lf 52232104534087) (lf 52232104534087)) (node (lf 139654084542638) (lf 909817289648668698) (lf 139654084542638) (lf 139654084542638))) (node (node (lf 117110136283269) (lf 6198808649475800924176) (lf 117110136283269) (lf 117110136283269)) (node (lf 93696104730989123407757334) (lf 9372026971011221946454) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 9003002018649834406084) (lf 1098989368880218120) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 16712130805) (lf 8707755005684329529380) (lf 16712130805) (lf 16712130805))) (node (node (lf 103914386137229) (lf 9371846792941266337816) (lf 103914386137229) (lf 103914386137229)) (node (lf 16980091067) (lf 747686058359308302) (lf 16980091067) (lf 16980091067)) (node (lf 138003542139091) (lf 1125977980355690510) (lf 138003542139091) (lf 138003542139091)) (node (lf 3383707) (lf 9224317900536851087428) (lf 3383707) (lf 3383707)))) (node (node (node (lf 40133852274697) (lf 3457353) (lf 40133852274697) (lf 40133852274697)) (node (lf 1417261) (lf 9371765731446508404766) (lf 1417261) (lf 1417261)) (node (lf 13490512069) (lf 141304022384666) (lf 13490512069) (lf 13490512069)) (node (lf 16443613413) (lf 9224263830953043476500) (lf 16443613413) (lf 16443613413))) (node (node (lf 26939175854093) (lf 3539327) (lf 26939175854093) (lf 26939175854093)) (node (lf 100617462112403) (lf 9371846809433940754486) (lf 100617462112403) (lf 100617462112403)) (node (lf 8191291231262545068174) (lf 945866983227408458) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16577880243) (lf 891810587452260378) (lf 16577880243) (lf 16577880243))) (node (node (lf 87421443301523) (lf 7379472327789397770256) (lf 87421443301523) (lf 87421443301523)) (node (lf 9076653869361651925142) (lf 725156514947497992) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 135804250415315) (lf 747674506507796492) (lf 135804250415315) (lf 135804250415315)) (node (lf 138005018534075) (lf 7453367402570055188518) (lf 138005018534075) (lf 138005018534075))) (node (node (lf 122606218043535) (lf 9150296715071022415900) (lf 122606218043535) (lf 122606218043535)) (node (lf 12819325103) (lf 1125988427059118094) (lf 12819325103) (lf 12819325103)) (node (lf 6241820701) (lf 7231925395697705566222) (lf 6241820701) (lf 6241820701)) (node (lf 3424537) (lf 1126034060549767238) (lf 3424537) (lf 3424537)))) (node (node (node (lf 900803498022609028) (lf 3293523) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 130303739076749) (lf 9150566932148176764958) (lf 130303739076749) (lf 130303739076749)) (node (lf 119860459299010) (lf 1157562554194542628) (lf 119860459299010) (lf 119860459299010)) (node (lf 16174882985) (lf 1062931982679490582) (lf 16174882985) (lf 16174882985))) (node (node (lf 7674638256168252850312) (lf 1116999921246863400) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 11363464596172608782356) (lf 8043699252721969889338) (lf 11363464596172608782356) (lf 11363464596172608782356)) (node (lf 14027432081) (lf 134156257599596) (lf 14027432081) (lf 14027432081)) (node (lf 9298276040563618513108) (lf 134153706717210) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 13745439023113) (lf 9372080975723843518480) (lf 13745439023113) (lf 13745439023113)) (node (lf 16711622839) (lf 134151224229896) (lf 16711622839) (lf 16711622839)) (node (lf 5973401673) (lf 7305793435686459179020) (lf 5973401673) (lf 5973401673)) (node (lf 9445872513900345000124) (lf 1098993768940060710) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 1351717) (lf 8043591149838238384156) (lf 1351717) (lf 1351717)) (node (lf 1564849) (lf 141303619944468) (lf 1564849) (lf 1564849)) (node (lf 6376087631) (lf 1098989369282871310) (lf 6376087631) (lf 6376087631)) (lf 3195173))) (node (node (node (lf 42334217707533) (lf 3244397) (lf 42334217707533) (lf 42334217707533)) (node (lf 105015105872015) (lf 9372080988917983051816) (lf 105015105872015) (lf 105015105872015)) (node (lf 121509793849541) (lf 882803394304573490) (lf 121509793849541) (lf 121509793849541)) (node (lf 132507057823917) (lf 1098976175680012310) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 1243039680132481045) (lf 981901280086278228) (lf 1243039680132481045) (lf 1243039680132481045)) (node (lf 6936804533563976614036) (lf 9371909871923351961676) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 8929206034056162730178) (lf 7453160220494521352200) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 136905775538391) (lf 7305658340891777351716) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 50029859676187) (lf 6641584554839210524696) (lf 50029859676187) (lf 50029859676187)) (node (lf 12819325107) (lf 801729253753634828) (lf 12819325107) (lf 12819325107)) (node (lf 16711884953) (lf 1098959682468478990) (lf 16711884953) (lf 16711884953)) (node (lf 1056893) (lf 8707773027779420438578) (lf 1056893) (lf 1056893))) (node (node (lf 3691323431) (lf 7600977378459460927516) (lf 3691323431) (lf 3691323431)) (node (lf 1663171) (lf 1157533965952270358) (lf 1663171) (lf 1663171)) (node (lf 17114587295) (lf 9076473705580984451092) (lf 17114587295) (lf 17114587295)) (lf 3162419)))) (node (node (node (node (lf 10000343173) (lf 3506497) (lf 10000343173) (lf 10000343173)) (node (lf 101716168319113) (lf 6715425577628246376478) (lf 101716168319113) (lf 101716168319113)) (node (lf 963883583378350274) (lf 141300532297754) (lf 963883583378350274) (lf 963883583378350274)) (node (lf 1777825) (lf 9224119715764967358484) (lf 1777825) (lf 1777825))) (node (node (lf 43432789811215) (lf 3244411) (lf 43432789811215) (lf 43432789811215)) (node (lf 16174686381) (lf 8855256909476329340980) (lf 16174686381) (lf 16174686381)) (node (lf 14027448523) (lf 1157560357318737988) (lf 14027448523) (lf 14027448523)) (node (lf 1657395039200477232) (lf 1107975676205760538) (lf 1657395039200477232) (lf 1657395039200477232))) (node (node (lf 7822230218758660702340) (lf 7526974222785304559632) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 135802102669479) (lf 9372026973210245202010) (lf 135802102669479) (lf 135802102669479)) (node (lf 9003002017000365523092) (lf 6124958620587021942796) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 2056315) (lf 1098989370759266340) (lf 2056315) (lf 2056315))) (node (node (lf 8117414157133615890572) (lf 9298275989428408090648) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 12684992669) (lf 1157532865903755278) (lf 12684992669) (lf 12684992669)) (node (lf 138003407855819) (lf 7748371179367729233934) (lf 138003407855819) (lf 138003407855819)) (node (lf 3408145) (lf 7748542346939895201862) (lf 3408145) (lf 3408145)))) (node (node (node (lf 1188989885655154697) (lf 3244363) (lf 1188989885655154697) (lf 1188989885655154697)) (node (lf 90673421238059478307602444) (lf 8043618172535514284062) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 13490512009) (lf 1157522971775352868) (lf 13490512009) (lf 13490512009)) (node (lf 16443547813) (lf 1098993767732101140) (lf 16443547813) (lf 16443547813))) (node (node (lf 26939175837705) (lf 878294296514854936) (lf 26939175837705) (lf 26939175837705)) (node (lf 133603213631667) (lf 9371864823832450269238) (lf 133603213631667) (lf 133603213631667)) (node (lf 5436448841) (lf 141303620386890) (lf 5436448841) (lf 5436448841)) (node (lf 9224480056519836713138) (lf 134152364376090) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 118208171548823) (lf 7527109330774125920272) (lf 118208171548823) (lf 118208171548823)) (node (lf 1515577) (lf 1157506477221642248) (lf 1515577) (lf 1515577)) (node (lf 135804116164807) (lf 945832893064888332) (lf 135804116164807) (lf 135804116164807)) (node (lf 1135045111048782010) (lf 7453376409769309945894) (lf 1135045111048782010) (lf 1135045111048782010))) (node (node (lf 999903581619609750) (lf 8043537106642709839900) (lf 999903581619609750) (lf 999903581619609750)) (node (lf 12819292319) (lf 88520618360852) (lf 12819292319) (lf 12819292319)) (node (lf 14832853205) (lf 8707664921597154050062) (lf 14832853205) (lf 14832853205)) (node (lf 3244315) (lf 1099008065007353930) (lf 3244315) (lf 3244315)))) (node (node (node (lf 122893) (lf 3359063) (lf 122893) (lf 122893)) (node (lf 11142112670088899641358) (lf 9372026940224896368670) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 59928551710789) (lf 1157532867514368038) (lf 59928551710789) (lf 59928551710789)) (node (lf 131956697792680) (lf 7453223278585886048278) (lf 131956697792680) (lf 131956697792680))) (node (node (lf 14161191059) (lf 981891933230809140) (lf 14161191059) (lf 14161191059)) (node (lf 134702591025331) (lf 8043735281518988918842) (lf 134702591025331) (lf 134702591025331)) (node (lf 1728595) (lf 1157562559026380908) (lf 1728595) (lf 1728595)) (node (lf 9298262528114529304756) (lf 1062960569982205978) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 84122774184073) (lf 6715317487938654404632) (lf 84122774184073) (lf 84122774184073)) (node (lf 16711622825) (lf 1157562552315494408) (lf 16711622825) (lf 16711622825)) (node (lf 5973385241) (lf 1098987170125365260) (lf 5973385241) (lf 5973385241)) (node (lf 14093889002893577470046) (lf 1108019659892768806) (lf 14093889002893577470046) (lf 14093889002893577470046))) (node (node (lf 160532187676709) (lf 8043600157037493141532) (lf 160532187676709) (lf 160532187676709)) (node (lf 1548465) (lf 1157562553120800788) (lf 1548465) (lf 1548465)) (node (lf 6376054815) (lf 9076743918260092289038) (lf 6376054815) (lf 6376054815)) (lf 3326245))) (node (node (node (lf 95118293082253) (lf 3408241) (lf 95118293082253) (lf 95118293082253)) (node (lf 1450033) (lf 9371783753541599313964) (lf 1450033) (lf 1450033)) (node (lf 121509793849485) (lf 909824992068845618) (lf 121509793849485) (lf 121509793849485)) (node (lf 139104127393965) (lf 7748524306153106620438) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 117108257235091) (lf 1135026965952036954) (lf 117108257235091) (lf 117108257235091)) (node (lf 9002857884217955877012) (lf 9371927886321861476428) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1744981) (lf 1107960283042889736) (lf 1744981) (lf 1744981)) (node (lf 140204310421687) (lf 1098969579549671460) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 3959676955) (lf 7379472332187444281368) (lf 3959676955) (lf 3959676955)) (node (lf 4094124085) (lf 945844441829752844) (lf 4094124085) (lf 4094124085)) (node (lf 67626206978075) (lf 7453160223793056235534) (lf 67626206978075) (lf 67626206978075)) (node (lf 2105597) (lf 9224317890641246437426) (lf 2105597) (lf 2105597))) (node (node (lf 100067236446375) (lf 8043708243428550230044) (lf 100067236446375) (lf 100067236446375)) (node (lf 178125984563269) (lf 1062938032812687382) (lf 178125984563269) (lf 178125984563269)) (node (lf 761945) (lf 882786895388688404) (lf 761945) (lf 761945)) (lf 3309875)))) (node (node (node (node (lf 11074117765) (lf 3195205) (lf 11074117765) (lf 11074117765)) (node (lf 12416524425) (lf 7896017198347805163550) (lf 12416524425) (lf 12416524425)) (node (lf 1646665) (lf 141301337702426) (lf 1646665) (lf 1646665)) (node (lf 1990885) (lf 1098976175545794580) (lf 1990885) (lf 1990885))) (node (node (lf 113811198828687) (lf 3441021) (lf 113811198828687) (lf 113811198828687)) (node (lf 8855234388183685070992) (lf 9371864822732938641460) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 13893198023) (lf 909835985037639750) (lf 13893198023) (lf 13893198023)) (node (lf 1974449) (lf 891803990382395418) (lf 1974449) (lf 1974449))) (node (node (lf 30238650343447) (lf 6862900443329807499280) (lf 30238650343447) (lf 30238650343447)) (node (lf 135801968418983) (lf 9372081028500401651824) (lf 135801968418983) (lf 135801968418983)) (node (lf 65426915254295) (lf 7453124193896525578252) (lf 65426915254295) (lf 65426915254295)) (node (lf 69827243499579) (lf 1098993768805842980) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 52228882915351) (lf 6715326497336932417564) (lf 52228882915351) (lf 52228882915351)) (node (lf 4228341807) (lf 1157536164438687758) (lf 4228341807) (lf 4228341807)) (node (lf 1126021967399051466) (lf 7231871352502177021966) (lf 1126021967399051466) (lf 1126021967399051466)) (node (lf 3522833) (lf 9224281872839343685702) (lf 3522833) (lf 3522833)))) (node (node (node (lf 110510650499205) (lf 3457357) (lf 110510650499205) (lf 110510650499205)) (node (lf 12684992677) (lf 9371783745845017919518) (lf 12684992677) (lf 12684992677)) (node (lf 14027399305) (lf 909817295487451172) (lf 14027399305) (lf 14027399305)) (node (lf 581671) (lf 1126034057194323988) (lf 581671) (lf 581671))) (node (node (lf 82209907429036952849072140) (lf 878297595452440606) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 1089973376620331187) (lf 9371909859828724056118) (lf 1089973376620331187) (lf 1089973376620331187)) (node (lf 5436416017) (lf 1157562556744679498) (lf 5436416017) (lf 5436416017)) (node (lf 139104933028053) (lf 909834881834975258) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 118209782145171) (lf 7896107262643771342864) (lf 118209782145171) (lf 118209782145171)) (node (lf 3825639449) (lf 738678858701897736) (lf 3825639449) (lf 3825639449)) (node (lf 135804653068439) (lf 7305649320498383061004) (lf 135804653068439) (lf 135804653068439)) (node (lf 68727732019261) (lf 9076689888258703278118) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 270367) (lf 9371720694350722990108) (lf 270367) (lf 270367)) (node (lf 17114325151) (lf 801729254290505748) (lf 17114325151) (lf 17114325151)) (node (lf 14832804045) (lf 7453367389375915655182) (lf 14832804045) (lf 14832804045)) (node (lf 3473693) (lf 9224480033421971603530) (lf 3473693) (lf 3473693)))) (node (node (node (lf 614415) (lf 3318163) (lf 614415) (lf 614415)) (node (lf 11879702695) (lf 7822230227550390878248) (lf 11879702695) (lf 11879702695)) (node (lf 44535388872717) (lf 945847192018108454) (lf 44535388872717) (lf 44535388872717)) (node (lf 68727060930637) (lf 7453232285785140805654) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 945853788350218387) (lf 981891933365026870) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 134702322573461) (lf 9298140900131284402234) (lf 134702322573461) (lf 134702322573461)) (node (lf 185823505580115) (lf 1157562559697469558) (lf 185823505580115) (lf 185823505580115)) (node (lf 69827109511255) (lf 134154512121882) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 101715094446217) (lf 8043483061248158040088) (lf 101715094446217) (lf 101715094446217)) (node (lf 67624059232283) (lf 725162012774154252) (lf 67624059232283) (lf 67624059232283)) (node (lf 14564384981) (lf 8707773006888699510796) (lf 14564384981) (lf 14564384981)) (node (lf 14093889002893308837950) (lf 7453367409167124955186) (lf 14093889002893308837950) (lf 14093889002893308837950))) (node (node (lf 99517145063557) (lf 7896044218846057807900) (lf 99517145063557) (lf 99517145063557)) (node (lf 1515681) (lf 1157515274254319638) (lf 1515681) (lf 1515681)) (node (lf 14967070927) (lf 9224480000436622770190) (lf 14967070927) (lf 14967070927)) (lf 3424553))) (node (node (node (lf 112710479093893) (lf 3506545) (lf 112710479093893) (lf 112710479093893)) (node (lf 3288703017) (lf 9298077842039919706156) (lf 3288703017) (lf 3288703017)) (node (lf 8707854109071898132676) (lf 1062947379399721010) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1135039063399170220) (lf 1098989369819742230) (lf 1135039063399170220) (lf 1135039063399170220))) (node (node (lf 86321931657349) (lf 5756068777307456864272) (lf 86321931657349) (lf 86321931657349)) (node (lf 30239992635415) (lf 9372062994310682837068) (lf 30239992635415) (lf 30239992635415)) (node (lf 119311307530389) (lf 1098969577670623240) (lf 119311307530389) (lf 119311307530389)) (node (lf 1144050661371822262) (lf 7453286336677250744356) (lf 1144050661371822262) (lf 1144050661371822262))) (node (node (lf 10404369013426501156891) (lf 8043591147639215128600) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 4094074909) (lf 1107974028415385612) (lf 4094074909) (lf 4094074909)) (node (lf 52232909840411) (lf 801718802353176590) (lf 52232909840411) (lf 52232909840411)) (node (lf 3219847) (lf 7748524331441874059332) (lf 3219847) (lf 3219847))) (node (node (lf 1384489) (lf 9150566931048665137180) (lf 1384489) (lf 1384489)) (node (lf 125907840344261) (lf 1157560354231730198) (lf 125907840344261) (lf 125907840344261)) (node (lf 106390194915959185433296928) (lf 1062930883167862804) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3359031)))) (node (node (node (node (lf 13221798021) (lf 3342661) (lf 13221798021) (lf 13221798021)) (node (lf 12483674284) (lf 7379517371482252951582) (lf 12483674284) (lf 12483674284)) (node (lf 12101460473106039095304) (lf 17248976922) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 1941733) (lf 7453376399873705295892) (lf 1941733) (lf 1941733))) (node (node (lf 927837191354318991) (lf 3383707) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 168228903354419) (lf 8043618185729653817398) (lf 168228903354419) (lf 168228903354419)) (node (lf 13893197967) (lf 1157554859894734918) (lf 13893197967) (lf 13893197967)) (node (lf 16443662547) (lf 134151558971418) (lf 16443662547) (lf 16443662547))) (node (node (lf 1252030385236410391) (lf 9297870661063897497616) (lf 1252030385236410391) (lf 1252030385236410391)) (node (lf 135802505322647) (lf 17248976929) (lf 135802505322647) (lf 135802505322647)) (node (lf 65426780905495) (lf 6124985642184786214924) (lf 65426780905495) (lf 65426780905495)) (node (lf 140204713140411) (lf 7748434242956652068902) (lf 140204713140411) (lf 140204713140411))) (node (node (lf 34636696838159) (lf 7822131141761518780444) (lf 34636696838159) (lf 34636696838159)) (node (lf 8523341879) (lf 134151224279054) (lf 8523341879) (lf 8523341879)) (node (lf 6241869901) (lf 8707610878401625505806) (lf 6241869901) (lf 6241869901)) (node (lf 3211543) (lf 9224317901636362715206) (lf 3211543) (lf 3211543)))) (node (node (node (lf 110511187435657) (lf 3162451) (lf 110511187435657) (lf 110511187435657)) (node (lf 15906349229) (lf 8043708244528061857822) (lf 15906349229) (lf 15906349229)) (node (lf 6107537483) (lf 141303620075556) (lf 6107537483) (lf 6107537483)) (node (lf 16711983305) (lf 882787994900316182) (lf 16711983305) (lf 16711983305))) (node (node (lf 114908697059465) (lf 1080971123556745246) (lf 114908697059465) (lf 114908697059465)) (node (lf 1482805) (lf 9372026953419035902006) (lf 1482805) (lf 1482805)) (node (lf 16174948559) (lf 141303620452434) (lf 16174948559) (lf 16174948559)) (node (lf 139104664461525) (lf 1126007667169984538) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 963870386017198226) (lf 8043699229632225706000) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 8120639513) (lf 1157532865501102088) (lf 8120639513) (lf 8120639513)) (node (lf 9076798002144061571222) (lf 1098969577939058700) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 14020102025498287898684) (lf 1098989370893484070) (lf 14020102025498287898684) (lf 14020102025498287898684))) (node (node (lf 1319071) (lf 6715425576528734748700) (lf 1319071) (lf 1319071)) (node (lf 466993) (lf 909815645347594260) (lf 466993) (lf 466993)) (node (lf 14832738461) (lf 1098987170259582990) (lf 14832738461) (lf 14832738461)) (lf 3473695))) (node (node (node (lf 5167521805) (lf 3473761) (lf 5167521805) (lf 5167521805)) (node (lf 1433767) (lf 8043618178033072422952) (lf 1433767) (lf 1433767)) (node (lf 100344827939109294114897932) (lf 141303620091942) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1639378441600868396) (lf 7231925400095752077334) (lf 1639378441600868396) (lf 1639378441600868396))) (node (node (lf 46732801155093) (lf 981896882039767116) (lf 46732801155093) (lf 46732801155093)) (node (lf 103915996881045) (lf 9371864833728054919240) (lf 103915996881045) (lf 103915996881045)) (node (lf 133604958691475) (lf 9076437670186895654920) (lf 133604958691475) (lf 133604958691475)) (node (lf 66528440148023) (lf 1126029657402867738) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 7969822190145161576584) (lf 7379409281792660979736) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 94905178124558541550665754) (lf 738678858970333196) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 14564368585) (lf 666610811921399822) (lf 14564368585) (lf 14564368585)) (node (lf 17114783935) (lf 1098987172675502130) (lf 17114783935) (lf 17114783935))) (node (node (lf 1026915284316102788) (lf 9297996768450533867548) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 2105505) (lf 1157522970835828758) (lf 2105505) (lf 2105505)) (node (lf 17114587351) (lf 7305586274501646270484) (lf 17114587351) (lf 17114587351)) (lf 3391789))) (node (node (node (lf 918820095555379332) (lf 3408249) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 7583703057) (lf 9372080991117006307372) (lf 7583703057) (lf 7583703057)) (node (lf 8707854107422429315212) (lf 1107983375673507890) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 17114456239) (lf 1108019658819026966) (lf 17114456239) (lf 17114456239))) (node (node (lf 117108257235077) (lf 7379382255796850196496) (lf 117108257235077) (lf 117108257235077)) (node (lf 93694038668630720082395158) (lf 9371909876321398472788) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 119311307415701) (lf 7453376393276635529224) (lf 119311307415701) (lf 119311307415701)) (node (lf 1693423836756623416) (lf 9076680879959936892964) (lf 1693423836756623416) (lf 1693423836756623416))) (node (node (lf 51129237069837) (lf 8043618169236979400728) (lf 51129237069837) (lf 51129237069837)) (node (lf 8389107741) (lf 725162012908371982) (lf 8389107741) (lf 8389107741)) (node (lf 67626072694811) (lf 945833992576516110) (lf 67626072694811) (lf 67626072694811)) (node (lf 3449251) (lf 7748542345840383574084) (lf 3449251) (lf 3449251))) (node (node (lf 10920724719606218145800) (lf 9372080982320913285148) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 125908377182341) (lf 141298250317850) (lf 125908377182341) (lf 125908377182341)) (node (lf 2105567) (lf 7453223277486374420500) (lf 2105567) (lf 2105567)) (lf 3522871))))) (node (node (node (node (node (lf 1597587) (lf 3408193) (lf 1597587) (lf 1597587)) (node (lf 11342766217) (lf 6862972508620426952734) (lf 11342766217) (lf 11342766217)) (node (lf 5839069255) (lf 107762944606234) (lf 5839069255) (lf 5839069255)) (node (lf 1810593) (lf 8707610881700160389140) (lf 1810593) (lf 1810593))) (node (node (lf 1171471) (lf 3539321) (lf 1171471) (lf 1171471)) (node (lf 16174686383) (lf 9372026949020989390894) (lf 16174686383) (lf 16174686383)) (node (lf 12322848423588720623630) (lf 1157554859760517188) (lf 12322848423588720623630) (lf 12322848423588720623630)) (node (lf 17047339182) (lf 945846087204503578) (lf 17047339182) (lf 17047339182))) (node (node (lf 6641530511650192507012) (lf 6641530507245635469328) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 101717107957911) (lf 9298276023513268551766) (lf 101717107957911) (lf 101717107957911)) (node (lf 8117540287063797563540) (lf 9076707886164538376200) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 16712130745) (lf 1098987171735978020) (lf 16712130745) (lf 16712130745))) (node (node (lf 121506572181645) (lf 9371864807339775852568) (lf 121506572181645) (lf 121506572181645)) (node (lf 12685058221) (lf 1157516373229092878) (lf 12685058221) (lf 12685058221)) (node (lf 122610245066955) (lf 6125057700878335901710) (lf 122610245066955) (lf 122610245066955)) (node (lf 3178761) (lf 1108019661906034756) (lf 3178761) (lf 3178761)))) (node (node (node (lf 40134926016521) (lf 3490121) (lf 40134926016521) (lf 40134926016521)) (node (lf 33538124849165) (lf 7527109338470707314718) (lf 33538124849165) (lf 33538124849165)) (node (lf 110514274869385) (lf 747687708901818404) (lf 110514274869385) (lf 110514274869385)) (node (lf 15906676933) (lf 7748542319452104507412) (lf 15906676933) (lf 15906676933))) (node (node (lf 44531361898509) (lf 878288798419763216) (lf 44531361898509) (lf 44531361898509)) (node (lf 133603213615283) (lf 8043699250522946633782) (lf 133603213615283) (lf 133603213615283)) (node (lf 5436465225) (lf 1157540566511796298) (lf 5436465225) (lf 5436465225)) (node (lf 16846315731) (lf 909824986230177818) (lf 16846315731) (lf 16846315731))) (node (node (lf 100615582834835) (lf 7379508356586416799760) (lf 100615582834835) (lf 100615582834835)) (node (lf 9076626847213796245654) (lf 1157502079175065608) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 119311441748119) (lf 882782497342177292) (lf 119311441748119) (lf 119311441748119)) (node (lf 1144052860663513306) (lf 7748515307749944885286) (lf 1144052860663513306) (lf 1144052860663513306))) (node (node (lf 122608365592719) (lf 9297870667660967264284) (lf 122608365592719) (lf 122608365592719)) (node (lf 12819325087) (lf 1157562552718147598) (lf 12819325087) (lf 12819325087)) (node (lf 8389369933) (lf 7305712371992677990414) (lf 8389369933) (lf 8389369933)) (node (lf 3473689) (lf 9224480031222948347974) (lf 3473689) (lf 3473689)))) (node (node (node (lf 900812294115631236) (lf 3342675) (lf 900812294115631236) (lf 900812294115631236)) (node (lf 8707709976289488437388) (lf 9298140884738121613342) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 119860593516738) (lf 801732003941990438) (lf 119860593516738) (lf 119860593516738)) (node (lf 16711753897) (lf 134150485131286) (lf 16711753897) (lf 16711753897))) (node (node (lf 7674638256168252833928) (lf 981891932693938220) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 11363464596172608667668) (lf 9298077849736501100602) (lf 11363464596172608667668) (lf 11363464596172608667668)) (node (lf 16174948553) (lf 141303620665452) (lf 16174948553) (lf 16174948553)) (node (lf 9298276040563618513076) (lf 1107994367903711258) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 84628054252200188107210772) (lf 5829873772398985314328) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 12416622761) (lf 141303619846152) (lf 12416622761) (lf 12416622761)) (node (lf 8120901719) (lf 7453376395475658784780) (lf 8120901719) (lf 8120901719)) (node (lf 9445872513899808129212) (lf 9076743931454231822374) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 29140078370853) (lf 6863008536317934354460) (lf 29140078370853) (lf 29140078370853)) (node (lf 1564833) (lf 1107974028952256532) (lf 1564833) (lf 1564833)) (node (lf 8523604059) (lf 9076707889463073259534) (lf 8523604059) (lf 8523604059)) (lf 3227941))) (node (node (node (lf 42334217805837) (lf 3309933) (lf 42334217805837) (lf 42334217805837)) (node (lf 12819226791) (lf 9371765739143089799212) (lf 12819226791) (lf 12819226791)) (node (lf 130305886871749) (lf 1157532868319674418) (lf 130305886871749) (lf 130305886871749)) (node (lf 139104396091565) (lf 9076599807470062682134) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 1243039680132513813) (lf 981902379597906006) (lf 1243039680132513813) (lf 1243039680132513813)) (node (lf 9002857885867424759972) (lf 8855419052257054507084) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 8929188018558074372242) (lf 882780298318921736) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 140204444672215) (lf 7453232293481722200100) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 3959660571) (lf 6862945483724127797272) (lf 3959660571) (lf 3959660571)) (node (lf 16845889723) (lf 882794047046451212) (lf 16845889723) (lf 16845889723)) (node (lf 1794139) (lf 9076464695083194810382) (lf 1794139) (lf 1794139)) (node (lf 1056889) (lf 1098989371698790450) (lf 1056889) (lf 1056889))) (node (node (lf 3691372583) (lf 8043699236229295472668) (lf 3691372583) (lf 3691372583)) (node (lf 1728707) (lf 909815645481811990) (lf 1728707) (lf 1728707)) (node (lf 778329) (lf 738671705165348884) (lf 778329) (lf 778329)) (lf 3195187)))) (node (node (node (node (lf 11074084997) (lf 3522881) (lf 11074084997) (lf 11074084997)) (node (lf 12416524453) (lf 6862999530218191224862) (lf 12416524453) (lf 12416524453)) (node (lf 113263121064130) (lf 111061479538714) (lf 113263121064130) (lf 113263121064130)) (node (lf 2105553) (lf 7305712375291212873748) (lf 2105553) (lf 2105553))) (node (node (lf 43433863553039) (lf 3342715) (lf 43433863553039) (lf 43433863553039)) (node (lf 11879653521) (lf 9371765743541136310324) (lf 11879653521) (lf 11879653521)) (node (lf 114912858300559) (lf 1157562556342026308) (lf 114912858300559) (lf 114912858300559)) (node (lf 13577380161132188794928) (lf 1125990074983677978) (lf 13577380161132188794928) (lf 13577380161132188794928))) (node (node (lf 7822230220957683957892) (lf 8043483056850111528976) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 135802102669463) (lf 9298276025712291807322) (lf 135802102669463) (lf 135802102669463)) (node (lf 9003002018649834291348) (lf 6567680478356856487948) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 69827377979483) (lf 9076707901557701165092) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 1302559) (lf 9372080980121890029592) (lf 1302559) (lf 1302559)) (node (lf 16980091053) (lf 891801246435426318) (lf 16980091053) (lf 16980091053)) (node (lf 9224371956933029675210) (lf 1098968478561632270) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3440913) (lf 8707773038774536716358) (lf 3440913) (lf 3440913)))) (node (node (node (lf 1188989886728896521) (lf 3260747) (lf 1188989886728896521) (lf 1188989886728896521)) (node (lf 11879686309) (lf 8855274911780210950174) (lf 11879686309) (lf 11879686309)) (node (lf 14027399365) (lf 882795697723179044) (lf 14027399365) (lf 14027399365)) (node (lf 15369543845) (lf 9076743921558627172372) (lf 15369543845) (lf 15369543845))) (node (node (lf 44531361882121) (lf 981891931351760920) (lf 44531361882121) (lf 44531361882121)) (node (lf 133602945163411) (lf 7896161326730020814902) (lf 133602945163411) (lf 133602945163411)) (node (lf 7583965261) (lf 1107996569813041226) (lf 7583965261) (lf 7583965261)) (node (lf 139104933028083) (lf 1107983372787269658) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 118209782161559) (lf 8043618164838932889616) (lf 118209782161559) (lf 118209782161559)) (node (lf 3825655861) (lf 725162012505718792) (lf 3825655861) (lf 3825655861)) (node (lf 118211661586583) (lf 134149814042636) (lf 118211661586583) (lf 118211661586583)) (node (lf 1144052310303523002) (lf 7748524314949199642662) (lf 1144052310303523002) (lf 1144052310303523002))) (node (node (lf 999903581619609742) (lf 7379472334386467536924) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 17114325175) (lf 141297176494100) (lf 17114325175) (lf 17114325175)) (node (lf 14832853197) (lf 1098976175143141390) (lf 14832853197) (lf 14832853197)) (node (lf 3375389) (lf 9076861044835752968266) (lf 3375389) (lf 3375389)))) (node (node (node (lf 221197) (lf 3424599) (lf 221197) (lf 221197)) (node (lf 1360121175480778766) (lf 9298275992726942973982) (lf 1360121175480778766) (lf 1360121175480778766)) (node (lf 42336231399437) (lf 891803996489564198) (lf 42336231399437) (lf 42336231399437)) (node (lf 136354744303784) (lf 6567788570245471715350) (lf 136354744303784) (lf 136354744303784))) (node (node (lf 12013723795) (lf 1135014320561684532) (lf 12013723795) (lf 12013723795)) (node (lf 134702859460787) (lf 8043744288718243676218) (lf 134702859460787) (lf 134702859460787)) (node (lf 50033618231379) (lf 135256306098294) (lf 50033618231379) (lf 50033618231379)) (node (lf 9298276040562678857908) (lf 134153975185434) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 119307280507029) (lf 6862891440528599253016) (lf 119307280507029) (lf 119307280507029)) (node (lf 16711622809) (lf 725157614727577612) (lf 16711622809) (lf 16711622809)) (node (lf 8120901705) (lf 9076689873965052117004) (lf 8120901705) (lf 8120901705)) (node (lf 14093889002893577470014) (lf 1126034058402283558) (lf 14093889002893577470014) (lf 14093889002893577470014))) (node (node (lf 99517413531813) (lf 9371765730346996776988) (lf 99517413531813) (lf 99517413531813)) (node (lf 1548449) (lf 88520752578582) (lf 1548449) (lf 1548449)) (node (lf 6375989279) (lf 1099008060980822030) (lf 6375989279) (lf 6375989279)) (lf 3162407))) (node (node (node (lf 112710479126669) (lf 3441009) (lf 112710479126669) (lf 112710479126669)) (node (lf 3288719405) (lf 7527172396562072010796) (lf 3288719405) (lf 3288719405)) (node (lf 130305886871693) (lf 1157536166854606898) (lf 130305886871693) (lf 130305886871693)) (node (lf 1135039063399366860) (lf 1098987170796453910) (lf 1135039063399366860) (lf 1135039063399366860))) (node (node (lf 99516339626131) (lf 1144034165206794330) (lf 99516339626131) (lf 99516339626131)) (node (lf 9002857885867424645268) (lf 9150666036628746534988) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 46734814781461) (lf 6125057697579801018376) (lf 46734814781461) (lf 46734814781461)) (node (lf 135805995245751) (lf 9076545771971115532324) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 6107160603) (lf 6715425574329711493144) (lf 6107160603) (lf 6107160603)) (node (lf 4094124077) (lf 1157554856002420748) (lf 4094124077) (lf 4094124077)) (node (lf 52232909905995) (lf 1098960781980123150) (lf 52232909905995) (lf 52232909905995)) (node (lf 2105593) (lf 1108019660698075186) (lf 2105593) (lf 2105593))) (node (node (lf 11678318759) (lf 8043735265026314502172) (lf 11678318759) (lf 11678318759)) (node (lf 178126521434181) (lf 1157554856673509398) (lf 178126521434181) (lf 178126521434181)) (node (lf 761937) (lf 891794094777647124) (lf 761937) (lf 761937)) (lf 3326259)))) (node (node (node (node (lf 13221601413) (lf 3227973) (lf 13221601413) (lf 13221601413)) (node (lf 6789194545579406164104) (lf 8043591150937750011934) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 44535120453701) (lf 129753177489434) (lf 44535120453701) (lf 44535120453701)) (node (lf 1876163) (lf 9076599806370551054356) (lf 1876163) (lf 1876163))) (node (node (lf 95668115996815) (lf 3473789) (lf 95668115996815) (lf 95668115996815)) (node (lf 1466419) (lf 8043735278220454035508) (lf 1466419) (lf 1466419)) (node (lf 113813078204559) (lf 1157536168196784198) (lf 113813078204559) (lf 113813078204559)) (node (lf 16175177905) (lf 909818389160312858) (lf 16175177905) (lf 16175177905))) (node (node (lf 47830836387863) (lf 7379409277394614468624) (lf 47830836387863) (lf 47830836387863)) (node (lf 135801968418967) (lf 9372081032898448162936) (lf 135801968418967) (lf 135801968418967)) (node (lf 65426781003847) (lf 7748272099076415275020) (lf 65426781003847) (lf 65426781003847)) (node (lf 13946306041455445753914) (lf 7231925408891845099558) (lf 13946306041455445753914) (lf 13946306041455445753914))) (node (node (lf 34636696870927) (lf 6862900449926877265948) (lf 34636696870927) (lf 34636696870927)) (node (lf 4228341791) (lf 945844441963970574) (lf 4228341791) (lf 4228341791)) (node (lf 1126020867820241098) (lf 7305658328797149446158) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 3178773) (lf 8707809067571555745862) (lf 3178773) (lf 3178773)))) (node (node (node (lf 92919001325701) (lf 3490125) (lf 92919001325701) (lf 92919001325701)) (node (lf 11611185293) (lf 7896107270340352737310) (lf 11611185293) (lf 11611185293)) (node (lf 7969930299079227113608) (lf 945846092506480676) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 16712081637) (lf 738672804676976662) (lf 16712081637) (lf 16712081637))) (node (node (lf 82209907429036952849072136) (lf 878304192522305566) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 1089971177462849682) (lf 8855419040162426601526) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 7583965201) (lf 1062964971585765458) (lf 7583965201) (lf 7583965201)) (node (lf 139104933028021) (lf 945863679390810138) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 118209782210711) (lf 8043681215233716191248) (lf 118209782210711) (lf 118209782210711)) (node (lf 8120639541) (lf 747686057956655112) (lf 8120639541) (lf 8120639541)) (node (lf 135804116066455) (lf 7305658327697637818380) (lf 135804116066455) (lf 135804116066455)) (node (lf 14020102025499227553884) (lf 9224263840848648126502) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 270365) (lf 6715398554930970476572) (lf 270365) (lf 270365)) (node (lf 516153) (lf 882794047583322132) (lf 516153) (lf 516153)) (node (lf 16980353237) (lf 7453376396575170412558) (lf 16980353237) (lf 16980353237)) (node (lf 3490077) (lf 1099008065544224850) (lf 3490077) (lf 3490077)))) (node (node (node (lf 614427) (lf 3375457) (lf 614427) (lf 614427)) (node (lf 11879702671) (lf 7379517376979811090472) (lf 11879702671) (lf 11879702671)) (node (lf 59928551661581) (lf 1157540564095877158) (lf 59928551661581) (lf 59928551661581)) (node (lf 68727060930605) (lf 7748380190965030502422) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 1220629) (lf 1144021519950659638) (lf 1220629) (lf 1220629)) (node (lf 101716973625493) (lf 9371927876426256826426) (lf 101716973625493) (lf 101716973625493)) (node (lf 185823505596499) (lf 5460875831733246869512) (lf 185823505596499) (lf 185823505596499)) (node (lf 69827109511223) (lf 1108000964973576218) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 119307280490633) (lf 6198817661073102192664) (lf 119307280490633) (lf 119307280490633)) (node (lf 67624193450035) (lf 1157507577001721868) (lf 67624193450035) (lf 67624193450035)) (node (lf 14564384969) (lf 1098989369148653580) (lf 14564384969) (lf 14564384969)) (node (lf 17114816759) (lf 7453376416366379712562) (lf 17114816759) (lf 17114816759))) (node (node (lf 99517413499013) (lf 8043618171436002656284) (lf 99517413499013) (lf 99517413499013)) (node (lf 2105529) (lf 747686058896179222) (lf 2105529) (lf 2105529)) (node (lf 17114587355) (lf 675621309711040532) (lf 17114587355) (lf 17114587355)) (lf 3457321))) (node (node (node (lf 112711552835717) (lf 3539313) (lf 112711552835717) (lf 112711552835717)) (node (lf 7583703085) (lf 9371864818334892130348) (lf 7583703085) (lf 7583703085)) (node (lf 8117504253868195217548) (lf 1157554858552557618) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 17114734799) (lf 9076707893861119770646) (lf 17114734799) (lf 17114734799))) (node (node (lf 99516339658901) (lf 5829855753602429288464) (lf 99516339658901) (lf 99516339658901)) (node (lf 65424633258023) (lf 9372081008709192351820) (lf 65424633258023) (lf 65424633258023)) (node (lf 134704470319301) (lf 9076545756577952743432) (lf 134704470319301) (lf 134704470319301)) (node (lf 1117028513516011702) (lf 7748434241857140441124) (lf 1117028513516011702) (lf 1117028513516011702))) (node (node (lf 1286173) (lf 7379517368183718068248) (lf 1286173) (lf 1286173)) (node (lf 8389107765) (lf 1157562552583929868) (lf 8389107765) (lf 8389107765)) (node (lf 67626341195803) (lf 882783596853805070) (lf 67626341195803) (lf 67626341195803)) (node (lf 3318163) (lf 1098987173883461700) (lf 3318163) (lf 3318163))) (node (node (lf 22542605918217) (lf 9298140883638609985564) (lf 22542605918217) (lf 22542605918217)) (node (lf 112713432342661) (lf 1125988427595989014) (lf 112713432342661) (lf 112713432342661)) (node (lf 1827037) (lf 134150350913556) (lf 1827037) (lf 1827037)) (lf 3424567)))) (node (node (node (node (lf 7231862348606289805445) (lf 3162439) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1425580) (lf 8043600158137004769310) (lf 1425580) (lf 1425580)) (node (lf 12101460473106039078920) (lf 135250735710234) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 2007269) (lf 7748524305053594992660) (lf 2007269) (lf 2007269))) (node (node (lf 113261375897743) (lf 3441023) (lf 113261375897743) (lf 113261375897743)) (node (lf 168229171789875) (lf 9297996782744185028662) (lf 168229171789875) (lf 168229171789875)) (node (lf 14966972615) (lf 134153707462726) (lf 14966972615) (lf 14966972615)) (node (lf 16443662515) (lf 1107976775717404698) (lf 16443662515) (lf 16443662515))) (node (node (lf 1252047977422454807) (lf 6641584550441164013584) (lf 1252047977422454807) (lf 1252047977422454807)) (node (lf 135801968320663) (lf 141303753916449) (lf 135801968320663) (lf 135801968320663)) (node (lf 103367511432038939215151126) (lf 7305577262904345001996) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 139105067032763) (lf 1098976176753754150) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 86441664369572614550798350) (lf 7895918118056491204636) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 4228243487) (lf 141303619895310) (lf 4228243487) (lf 4228243487)) (node (lf 8389369947) (lf 1098969578073276430) (lf 8389369947) (lf 8389369947)) (node (lf 3326231) (lf 1099008064738918470) (lf 3326231) (lf 3326231)))) (node (node (node (lf 110512261177481) (lf 3195219) (lf 110512261177481) (lf 110512261177481)) (node (lf 15906218125) (lf 9298086841542593069086) (lf 15906218125) (lf 15906218125)) (node (lf 1486237360290627659) (lf 1107975679092113444) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 15369576617) (lf 891795194289274902) (lf 15369576617) (lf 15369576617))) (node (node (lf 97316510998665) (lf 1135014319085289502) (lf 97316510998665) (lf 97316510998665)) (node (lf 31339638579221) (lf 9372062982216054931510) (lf 31339638579221) (lf 31339638579221)) (node (lf 14027448465) (lf 1108000967859552338) (lf 14027448465) (lf 14027448465)) (node (lf 139104664461493) (lf 909835981346619418) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 963870386419859607) (lf 9298077826646756917264) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 12416639157) (lf 891801246032773128) (lf 12416639157) (lf 12416639157)) (node (lf 9076770979996205891734) (lf 9076545758776975998988) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 139105067245789) (lf 9076707902657212792870) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 1319069) (lf 6862999529118679597084) (lf 1319069) (lf 1319069)) (node (lf 96718788214909369626001440) (lf 945844442366623764) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 16980353181) (lf 9076689875064563744782) (lf 16980353181) (lf 16980353181)) (lf 3490079))) (node (node (node (lf 5167620109) (lf 3490145) (lf 5167620109) (lf 5167620109)) (node (lf 12819226767) (lf 7822320299542938452008) (lf 12819226767) (lf 12819226767)) (node (lf 114912724082885) (lf 1107976778603741222) (lf 114912724082885) (lf 114912724082885)) (node (lf 1639371844329504812) (lf 7305712376390724501526) (lf 1639371844329504812) (lf 1639371844329504812))) (node (node (lf 46732801187861) (lf 1144026468625399884) (lf 46732801187861) (lf 46732801187861)) (node (lf 134702859460773) (lf 9372026963314640552008) (lf 134702859460773) (lf 134702859460773)) (node (lf 133605361377491) (lf 666607513386516488) (lf 133605361377491) (lf 133605361377491)) (node (lf 8523800631) (lf 135256305745946) (lf 8523800631) (lf 8523800631))) (node (node (lf 7969822190145161560200) (lf 8043492068447412797464) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 11585104751533025091610) (lf 1157515273583230988) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 16711885013) (lf 6124985643284297842702) (lf 16711885013) (lf 16711885013)) (node (lf 9445881521099733975230) (lf 9076689894855773044786) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 1026919682362613892) (lf 9371783744745506291740) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 9445588753034933305504) (lf 882794047717539862) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 14967038111) (lf 7453160227091591118868) (lf 14967038111) (lf 14967038111)) (lf 3359023))) (node (node (node (lf 918828891648401540) (lf 3424633) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 91882494582086001678942224) (lf 7379508373079091216430) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 8707854109071898083468) (lf 1157560356110778418) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 17047617742) (lf 747687700647411738) (lf 17047617742) (lf 17047617742))) (node (node (lf 117110136316053) (lf 7895891089861657165840) (lf 117110136316053) (lf 117110136316053)) (node (lf 93696104730989123407855654) (lf 9372026969911710318676) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 134704738771093) (lf 7748524298456525225992) (lf 134704738771093) (lf 134704738771093)) (node (lf 13872528070710259286072) (lf 9224254832549881741348) (lf 13872528070710259286072) (lf 13872528070710259286072))) (node (node (lf 85837127663781805736280084) (lf 7822320290746845429784) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 12685107381) (lf 1157507577135939598) (lf 12685107381) (lf 12685107381)) (node (lf 67626072629275) (lf 1062927584632979470) (lf 67626072629275) (lf 67626072629275)) (node (lf 3482023) (lf 1098989372906750020) (lf 3482023) (lf 3482023))) (node (node (lf 10920724719606218129416) (lf 7379454321087469649950) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 8412634141899923931268) (lf 91270269943834) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1826977) (lf 7231871355800711905300) (lf 1826977) (lf 1826977)) (lf 3359035))))) (node (node (node (node (node (lf 13020315780) (lf 3440961) (lf 13020315780) (lf 13020315780)) (node (lf 97318121808009) (lf 8043564129339985739806) (lf 97318121808009) (lf 97318121808009)) (node (lf 1468220762757857351) (lf 141300398063642) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 1777873) (lf 1098969578475929620) (lf 1777873) (lf 1777873))) (node (node (lf 2080514063) (lf 3187075) (lf 2080514063) (lf 2080514063)) (node (lf 11879686313) (lf 9372080992216517935150) (lf 11879686313) (lf 11879686313)) (node (lf 12322848423588720590862) (lf 134153573244996) (lf 12322848423588720590862) (lf 12322848423588720590862)) (node (lf 1974385) (lf 1062939679260966938) (lf 1974385) (lf 1974385))) (node (node (lf 7822122132367603810436) (lf 6862891436130552741904) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 135802102669491) (lf 9372081014206750490710) (lf 135802102669491) (lf 135802102669491)) (node (lf 9003002018649834406036) (lf 9224281838754483224584) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 16712114361) (lf 9076689887159191650340) (lf 16712114361) (lf 16712114361))) (node (node (lf 990895282853224596) (lf 9150666008041444212760) (lf 990895282853224596) (lf 990895282853224596)) (node (lf 12685058205) (lf 801729253887852558) (lf 12685058205) (lf 12685058205)) (node (lf 138003676356819) (lf 7305649321597894688782) (lf 138003676356819) (lf 138003676356819)) (node (lf 3211529) (lf 1126034060415549508) (lf 3211529) (lf 3211529)))) (node (node (node (lf 40134926082057) (lf 3539273) (lf 40134926082057) (lf 40134926082057)) (node (lf 59926403915789) (lf 7600896314765679738910) (lf 59926403915789) (lf 59926403915789)) (node (lf 14027399367) (lf 1157516374705487908) (lf 14027399367) (lf 14027399367)) (node (lf 15906676901) (lf 1098989369685524500) (lf 15906676901) (lf 15906676901))) (node (node (lf 26939175854089) (lf 918841536031588368) (lf 26939175854089) (lf 26939175854089)) (node (lf 133602810945683) (lf 9150503894947532996662) (lf 133602810945683) (lf 133602810945683)) (node (lf 7583965263) (lf 1157554860163170378) (lf 7583965263) (lf 7583965263)) (node (lf 16846315699) (lf 945853783786012698) (lf 16846315699) (lf 16846315699))) (node (node (lf 118207768879251) (lf 7379517363785671557136) (lf 118207768879251) (lf 118207768879251)) (node (lf 9076653869361651826838) (lf 725157614459142152) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 135804250415303) (lf 891789696731136012) (lf 135804250415303) (lf 135804250415303)) (node (lf 1144052860663513274) (lf 1098986072358551590) (lf 1144052860663513274) (lf 1144052860663513274))) (node (node (lf 855771900802154638) (lf 9371657643955939688476) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 17114325179) (lf 725162013311025172) (lf 17114325179) (lf 17114325179)) (node (lf 6241755165) (lf 7453286324582622838798) (lf 6241755165) (lf 6241755165)) (node (lf 3490073) (lf 1098993771355979850) (lf 3490073) (lf 3490073)))) (node (node (node (lf 900812294652502148) (lf 3391829) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 1433647) (lf 9371927861033094037534) (lf 1433647) (lf 1433647)) (node (lf 1679437) (lf 1157522971909570598) (lf 1679437) (lf 1679437)) (node (lf 136355549839560) (lf 1107967979624284182) (lf 136355549839560) (lf 136355549839560))) (node (node (lf 10134659219) (lf 981891932828155950) (lf 10134659219) (lf 10134659219)) (node (lf 101716973740197) (lf 9371864826031473524794) (lf 101716973740197) (lf 101716973740197)) (node (lf 14027399313) (lf 1157560360003092588) (lf 14027399313) (lf 14027399313)) (node (lf 9298276040563618382004) (lf 1126008766681628698) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 84628054252200188107210760) (lf 6198808653873847435288) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 12416622745) (lf 1107974028146950152) (lf 12416622745) (lf 12416622745)) (node (lf 5973401625) (lf 7748524300655548481548) (lf 5973401625) (lf 5973401625)) (node (lf 9445872510601273245884) (lf 9224317884044176670758) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 160531650773029) (lf 7379517370382741323804) (lf 160531650773029) (lf 160531650773029)) (node (lf 2105535) (lf 1157560354097512468) (lf 2105535) (lf 2105535)) (node (lf 6376087583) (lf 9224281842053018107918) (lf 6376087583) (lf 6376087583)) (lf 3260709))) (node (node (node (lf 86321394720901) (lf 3342701) (lf 86321394720901) (lf 86321394720901)) (node (lf 11745419407) (lf 7527109346167288709164) (lf 11745419407) (lf 11745419407)) (node (lf 112713566560397) (lf 891810593559330866) (lf 112713566560397) (lf 112713566560397)) (node (lf 132507057627309) (lf 7453367393773962166294) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 86321931657363) (lf 1144031966183538774) (lf 86321931657363) (lf 86321931657363)) (node (lf 9002857885867424759956) (lf 9150566957436944203852) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 8929206032956583854226) (lf 909801896485797896) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 140204444672183) (lf 7748380198661611896868) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 6107144219) (lf 7379454317788934766616) (lf 6107144219) (lf 6107144219)) (node (lf 16845856947) (lf 1157532865769537548) (lf 16845856947) (lf 16845856947)) (node (lf 51133398278219) (lf 9224038647673139658766) (lf 51133398278219) (lf 51133398278219)) (node (lf 1056881) (lf 9076707909254282559538) (lf 1056881) (lf 1056881))) (node (node (lf 1324087980348211239) (lf 9298077833243826683932) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 1613893) (lf 1157536164975558678) (lf 1613893) (lf 1613893)) (node (lf 778321) (lf 747678904554307604) (lf 778321) (lf 778321)) (lf 3227955)))) (node (node (node (node (lf 13221568645) (lf 3547567) (lf 13221568645) (lf 13221568645)) (node (lf 11342749833) (lf 7379508364282998194206) (lf 11342749833) (lf 11342749833)) (node (lf 117661167575234) (lf 141300800765978) (lf 117661167575234) (lf 117661167575234)) (node (lf 1712289) (lf 7453286327881157722132) (lf 1712289) (lf 1712289))) (node (node (lf 5301854223) (lf 3391869) (lf 5301854223) (lf 5301854223)) (node (lf 16174686377) (lf 8043618184630142189620) (lf 16174686377) (lf 16174686377)) (node (lf 14027448519) (lf 909835981346619425) (lf 14027448519) (lf 14027448519)) (node (lf 1974509) (lf 801731996492808218) (lf 1974509) (lf 1974509))) (node (node (lf 7822230220957885309060) (lf 6198817656675055681552) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 105015642841239) (lf 9372081016405773746266) (lf 105015642841239) (lf 105015642841239)) (node (lf 1761367) (lf 7231763265011608305676) (lf 1761367) (lf 1761367)) (node (lf 69827377979451) (lf 9224281854147646013476) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 17044242358287) (lf 6420178592157042720796) (lf 17044242358287) (lf 17044242358287)) (node (lf 16980091037) (lf 1157533965415399438) (lf 16980091037) (lf 16980091037)) (node (lf 999920078253867210) (lf 9076536752677232869390) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3457297) (lf 1098989373040967750) (lf 3457297) (lf 3457297)))) (node (node (node (lf 1188989886728962057) (lf 3293515) (lf 1188989886728962057) (lf 1188989886728962057)) (node (lf 11879686285) (lf 9150422816960100646942) (lf 11879686285) (lf 11879686285)) (node (lf 14564270277) (lf 1157532867380150308) (lf 14564270277) (lf 14564270277)) (node (lf 974919) (lf 1099008061383475220) (lf 974919) (lf 974919))) (node (node (lf 44533509398537) (lf 878288799225069596) (lf 44533509398537) (lf 44533509398537)) (node (lf 133603213598867) (lf 9371900852629469298742) (lf 133603213598867) (lf 133603213598867)) (node (lf 5436448785) (lf 1157560357721391178) (lf 5436448785) (lf 5436448785)) (node (lf 139104664576213) (lf 1125997771565187098) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 100615985488019) (lf 7527172381168909221904) (lf 100615985488019) (lf 100615985488019)) (node (lf 3825655833) (lf 1157507576733286408) (lf 3825655833) (lf 3825655833)) (node (lf 135804116164759) (lf 1107962482066145292) (lf 135804116164759) (lf 135804116164759)) (node (lf 2072701) (lf 8707755006783841157158) (lf 2072701) (lf 2072701))) (node (node (lf 8191210140627843072142) (lf 7527046286976412385308) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 12819226783) (lf 747686058761961492) (lf 12819226783) (lf 12819226783)) (node (lf 16980353243) (lf 9076599803072016171022) (lf 16980353243) (lf 16980353243)) (node (lf 3391773) (lf 1108019662308687946) (lf 3391773) (lf 3391773)))) (node (node (node (lf 614413) (lf 3539287) (lf 614413) (lf 614413)) (node (lf 11879702671) (lf 9372080983420424912926) (lf 11879702671) (lf 11879702671)) (node (lf 59929625469003) (lf 909818394999078950) (lf 59929625469003) (lf 59929625469003)) (node (lf 136355549610152) (lf 7231871356900223533078) (lf 136355549610152) (lf 136355549610152))) (node (node (lf 14161207443) (lf 1144021519816441908) (lf 14161207443) (lf 14161207443)) (node (lf 99517816152213) (lf 8855419042361449857082) (lf 99517816152213) (lf 99517816152213)) (node (lf 1522266157846528083) (lf 141303754948726) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 2023543) (lf 1107996566926999578) (lf 2023543) (lf 2023543))) (node (node (lf 101715094462601) (lf 7379400274593406222360) (lf 101715094462601) (lf 101715094462601)) (node (lf 9150418326558640242840) (lf 725160913262510092) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 5973286937) (lf 9224263826554996965388) (lf 5973286937) (lf 5973286937)) (node (lf 115457138711704186634616894) (lf 9224480013630762303526) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 95119098552453) (lf 7527109337371195686940) (lf 95119098552453) (lf 95119098552453)) (node (lf 2105533) (lf 141297310711830) (lf 2105533) (lf 2105533)) (node (lf 8523603999) (lf 1108019658282156046) (lf 8523603999) (lf 8523603999)) (lf 3211559))) (node (node (node (lf 112711552868493) (lf 3457393) (lf 112711552868493) (lf 112711552868493)) (node (lf 3288719377) (lf 8043699245025388494892) (lf 3288719377) (lf 3288719377)) (node (lf 130306960629957) (lf 945853789087875122) (lf 130306960629957) (lf 130306960629957)) (node (lf 1135039063399366828) (lf 9076689879462610255894) (lf 1135039063399366828) (lf 1135039063399366828))) (node (node (lf 117108525670547) (lf 1144046259834699888) (lf 117108525670547) (lf 117108525670547)) (node (lf 1499191) (lf 9372026965513663807564) (lf 1499191) (lf 1499191)) (node (lf 12544200349672429731860) (lf 7453223270889304653832) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 140204310192311) (lf 9224119724561060380708) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 50031738740763) (lf 7379508360984463310872) (lf 50031738740763) (lf 50031738740763)) (node (lf 4094124061) (lf 134151224262668) (lf 4094124061) (lf 4094124061)) (node (lf 67626341195859) (lf 738668406630465550) (lf 67626341195859) (lf 67626341195859)) (node (lf 2105585) (lf 1126034059207589938) (lf 2105585) (lf 2105585))) (node (node (lf 12215189671) (lf 8043744272225569259548) (lf 12215189671) (lf 12215189671)) (node (lf 178126521466949) (lf 134151224344598) (lf 178126521466949) (lf 178126521466949)) (node (lf 1056861) (lf 909808493555564564) (lf 1056861) (lf 1056861)) (lf 3391797)))) (node (node (node (node (lf 11074183301) (lf 3260741) (lf 11074183301) (lf 11074183301)) (node (lf 12550791341) (lf 8855247890182446678046) (lf 12550791341) (lf 12550791341)) (node (lf 40136939708425) (lf 141303082745882) (lf 40136939708425) (lf 40136939708425)) (node (lf 1990851) (lf 7453367392674450538516) (lf 1990851) (lf 1990851))) (node (node (lf 113260302041231) (lf 3506557) (lf 113260302041231) (lf 113260302041231)) (node (lf 32439284441139) (lf 9372026952319524274228) (lf 32439284441139) (lf 32439284441139)) (node (lf 14966972619) (lf 945864784204152902) (lf 14966972619) (lf 14966972619)) (node (lf 16577896691) (lf 945847186716147738) (lf 16577896691) (lf 16577896691))) (node (node (lf 47832447000599) (lf 7895918111459421437968) (lf 47832447000599) (lf 47832447000599)) (node (lf 105015642742935) (lf 141296371245064) (lf 105015642742935) (lf 105015642742935)) (node (lf 47834326425623) (lf 1098956383799328780) (lf 47834326425623) (lf 47834326425623)) (node (lf 1702428837122097210) (lf 7305712385186817523750) (lf 1702428837122097210) (lf 1702428837122097210))) (node (node (lf 52228882915343) (lf 7379409283991684235292) (lf 52228882915343) (lf 52228882915343)) (node (lf 8523341883) (lf 1062938032275816462) (lf 8523341883) (lf 8523341883)) (node (lf 1126021967331868874) (lf 7453232281387094294542) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 3293461) (lf 1098993771087544390) (lf 3293461) (lf 3293461)))) (node (node (node (lf 110511187370117) (lf 3440975) (lf 110511187370117) (lf 110511187370117)) (node (lf 15906218149) (lf 8043699237328807100446) (lf 15906218149) (lf 15906218149)) (node (lf 1663051) (lf 1157554857613033508) (lf 1663051) (lf 1663051)) (node (lf 16175112393) (lf 747680004065935382) (lf 16175112393) (lf 16175112393))) (node (node (lf 82209907429036952849055752) (lf 927848736225869854) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 1089973376486105234) (lf 9150566945342316298294) (lf 1089973376486105234) (lf 1089973376486105234)) (node (lf 14027448525) (lf 1157554860700041298) (lf 14027448525) (lf 14027448525)) (node (lf 136905641205941) (lf 134153572483098) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 819742003801809042) (lf 9150485859658302554128) (lf 819742003801809042) (lf 819742003801809042)) (node (lf 3825541145) (lf 801729253485199368) (lf 3825541145) (lf 3825541145)) (node (lf 9076798002144061571270) (lf 7453232280287582666764) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 14020102025499227422780) (lf 7748542329347709157414) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 270361) (lf 7379481341585722294300) (lf 270361) (lf 270361)) (node (lf 516145) (lf 891801246838079508) (lf 516145) (lf 516145)) (node (lf 14832803997) (lf 7748524301755060109326) (lf 14832803997) (lf 14832803997)) (lf 3359007))) (node (node (node (lf 1155085) (lf 3408225) (lf 1155085) (lf 1155085)) (node (lf 12819226791) (lf 9371765736944066543656) (lf 12819226791) (lf 12819226791)) (node (lf 100344237589254090412032012) (lf 1157554857747251238) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 62129722466349) (lf 1098969578610147350) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 29139004497941) (lf 981891933633462330) (lf 29139004497941) (lf 29139004497941)) (node (lf 134702591025317) (lf 9372026955618059157562) (lf 134702591025317) (lf 134702591025317)) (node (lf 120410953392339) (lf 7453124191697502322696) (lf 120410953392339) (lf 120410953392339)) (node (lf 8121147479) (lf 134156257165338) (lf 8121147479) (lf 8121147479))) (node (node (lf 119309428007049) (lf 6641539518842936737816) (lf 119309428007049) (lf 119309428007049)) (node (lf 67624193450011) (lf 88520081489932) (lf 67624193450011) (lf 67624193450011)) (node (lf 16711885015) (lf 9076707888363561631756) (lf 16711885015) (lf 16711885015)) (node (lf 17114816703) (lf 7748524321546269409330) (lf 17114816703) (lf 17114816703))) (node (node (lf 125906229502117) (lf 8855274910680699322396) (lf 125906229502117) (lf 125906229502117)) (node (lf 1450145) (lf 1157516373765963798) (lf 1450145) (lf 1450145)) (node (lf 14967070879) (lf 6124994653782087483412) (lf 14967070879) (lf 14967070879)) (lf 3506473))) (node (node (node (lf 112711552966797) (lf 3252619) (lf 112711552966797) (lf 112711552966797)) (node (lf 3288670225) (lf 9371927868729675431980) (lf 3288670225) (lf 3288670225)) (node (lf 8707800064226900869260) (lf 134152365285426) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 17114734767) (lf 1098993767866318870) (lf 17114734767) (lf 17114734767))) (node (node (lf 117108525703317) (lf 6641512492847125954576) (lf 117108525703317) (lf 117108525703317)) (node (lf 65424633258007) (lf 9372026966613175435342) (lf 65424633258007) (lf 65424633258007)) (node (lf 117112149942421) (lf 9224119709167897591816) (lf 117112149942421) (lf 117112149942421)) (node (lf 1144050661371592886) (lf 7305793448880598712356) (lf 1144050661371592886) (lf 1144050661371592886))) (node (node (lf 15944730714125) (lf 9371765728147973521432) (lf 15944730714125) (lf 15944730714125)) (node (lf 4094009373) (lf 725160913396727822) (lf 4094009373) (lf 4094009373)) (node (lf 67626072694859) (lf 891790796242763790) (lf 67626072694859) (lf 67626072694859)) (node (lf 3350935) (lf 9076689904751377694788) (lf 3350935) (lf 3350935))) (node (node (lf 26940786647049) (lf 9371927859933582409756) (lf 26940786647049) (lf 26940786647049)) (node (lf 117111478853765) (lf 1157562553255018518) (lf 117111478853765) (lf 117111478853765)) (node (lf 1827033) (lf 1107966880112656404) (lf 1827033) (lf 1827033)) (lf 3473719)))) (node (node (node (node (lf 1122313) (lf 3211591) (lf 1122313) (lf 1122313)) (node (lf 1523884) (lf 9150404802561591132190) (lf 1523884) (lf 1523884)) (node (lf 114912455614661) (lf 141303753916442) (lf 114912455614661) (lf 114912455614661)) (node (lf 1876165) (lf 1098987170662236180) (lf 1876165) (lf 1876165))) (node (node (lf 1187857) (lf 3473791) (lf 1187857) (lf 1187857)) (node (lf 168229171806259) (lf 9371783759039157452854) (lf 168229171806259) (lf 168229171806259)) (node (lf 13893165199) (lf 141303620354118) (lf 13893165199) (lf 13893165199)) (node (lf 16846348531) (lf 1125991174495322138) (lf 16846348531) (lf 16846348531))) (node (node (lf 1252047979033067543) (lf 7379454313390888255504) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 7010591510958326464662) (lf 141304022384673) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 103367511432038939215052822) (lf 9076464693983683182604) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 140204578857179) (lf 9076599816266155704358) (lf 140204578857179) (lf 140204578857179))) (node (node (lf 86441664369572614550765582) (lf 8043492070646436053020) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 8523341855) (lf 1107974028549603342) (lf 8523341855) (lf 8523341855)) (node (lf 6241869853) (lf 9076545759876487626766) (lf 6241869853) (lf 6241869853)) (node (lf 3375385) (lf 9076861042636729712710) (lf 3375385) (lf 3375385)))) (node (node (node (lf 110512261243017) (lf 3227987) (lf 110512261243017) (lf 110512261243017)) (node (lf 97318390243469) (lf 8043744273325080887326) (lf 97318390243469) (lf 97318390243469)) (node (lf 120410416455883) (lf 1157560355171254308) (lf 120410416455883) (lf 120410416455883)) (node (lf 16712081609) (lf 909809593067192342) (lf 16712081609) (lf 16712081609))) (node (node (lf 114908697043081) (lf 878301994170105896) (lf 114908697043081) (lf 114908697043081)) (node (lf 33538661834773) (lf 9372080996614564446262) (lf 33538661834773) (lf 33538661834773)) (node (lf 14027432137) (lf 1157560358258262098) (lf 14027432137) (lf 14027432137)) (node (lf 139104664330421) (lf 945864778902454298) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 963870386419851410) (lf 9371864802941729341456) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 12416639145) (lf 945844441561317384) (lf 12416639145) (lf 12416639145)) (node (lf 9076798002144061472918) (lf 7305712370893166362636) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 139104664527069) (lf 9224281855247157641254) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 1319065) (lf 7379508363183486566428) (lf 1319065) (lf 1319065)) (node (lf 1564861) (lf 1157554856539291668) (lf 1564861) (lf 1564861)) (node (lf 9298154428528259072156) (lf 9224263827654508593166) (lf 9298154428528259072156) (lf 9298154428528259072156)) (lf 3522847))) (node (node (node (lf 24740957921293) (lf 3514795) (lf 24740957921293) (lf 24740957921293)) (node (lf 1564847) (lf 9371864816135868874792) (lf 1564847) (lf 1564847)) (node (lf 130306155323595) (lf 1157560355305472038) (lf 130306155323595) (lf 130306155323595)) (node (lf 13429788193594314162220) (lf 7453286328980669349910) (lf 13429788193594314162220) (lf 13429788193594314162220))) (node (node (lf 1243022086335823893) (lf 981897981551394894) (lf 1243022086335823893) (lf 1243022086335823893)) (node (lf 134702859460757) (lf 9372081006510169096264) (lf 134702859460757) (lf 134702859460757)) (node (lf 120410953375891) (lf 7453151213295266594824) (lf 120410953375891) (lf 120410953375891)) (node (lf 69826975031351) (lf 137455329034266) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 2080612379) (lf 8855148807692109463576) (lf 2080612379) (lf 2080612379)) (node (lf 12685107379) (lf 747686058225090572) (lf 12685107379) (lf 12685107379)) (node (lf 14564368537) (lf 7305577264003856629774) (lf 14564368537) (lf 14564368537)) (node (lf 2105473) (lf 9224263847445717893170) (lf 2105473) (lf 2105473))) (node (node (lf 1026919682631049348) (lf 7527172387765978988572) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 1614019) (lf 1157532866440626198) (lf 1614019) (lf 1614019)) (node (lf 17114587343) (lf 7748308132271480815636) (lf 17114587343) (lf 17114587343)) (lf 3457327))) (node (node (node (lf 918828892453732493) (lf 3449251) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 11879702701) (lf 8043618181331607306286) (lf 11879702701) (lf 11879702701)) (node (lf 1695823) (lf 891820489163980868) (lf 1695823) (lf 1695823)) (node (lf 17047617710) (lf 882795691481792538) (lf 17047617710) (lf 17047617710))) (node (node (lf 99516339626117) (lf 8043465042451602014224) (lf 99516339626117) (lf 99516339626117)) (node (lf 93696104730989123407855638) (lf 9372081013107238862932) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 121510330671253) (lf 9076689871766028861448) (lf 121510330671253) (lf 121510330671253)) (node (lf 13872528070710259286072) (lf 7453376408669798318116) (lf 13872528070710259286072) (lf 13872528070710259286072))) (node (node (lf 85837127663781805736280076) (lf 8043681219631762702360) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 12685107373) (lf 88520215707662) (lf 12685107373) (lf 12685107373)) (node (lf 104576584825608357357895706) (lf 134149948260366) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3514795) (lf 9076707919149887209540) (lf 3514795) (lf 3514795))) (node (node (lf 11342766245) (lf 7895963155152276619294) (lf 11342766245) (lf 11342766245)) (node (lf 8412670170696942895236) (lf 141298384551962) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1810649) (lf 7305658332095684329492) (lf 1810649) (lf 1810649)) (lf 3506491))))))
set_option maxRecDepth 524288 in
private def p32118 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1dac55f83f11556194c2188b40a12317ac3b4876d157a1dbc55d876b157e1d7c306860307b60f3c06a8187139a1c04845817710fa1954329877b14ca2aac3c6847d00de24a4846c27b153f12d405b45eb8c3619443b4876d157a1dbc55d876b157e1d7c30486030bf619bc3368a9f211a17ac2f885450a9215342a88ab3155e2a8c4bb83f10a06141407b80fd139a1b141bd86970e7614ec447814b0ef24214435892904f61a32652c57d1949423684680d50ca21da43b68abd0ede2aec3b58abf0ebe18341ed83d9212227340da85a906f6422c39d83bb06720cec447889714ae25dc3bc877f10d61ed43468181096212d402b8aa3125200fc0625091a11a03543b7876b0cda19bc32887690eda2af455d875f21221c0443d887d11061de43bd877f111e21b43d3909512ee06dc0a4801f210a24a484bc27b096a1a3284ac76b0ed22afc3af80f701ea2abc54685a121270dd439d509186760cd44bb80f5151942363b7876b0cda19bc3b4860307b60f3c846908f939a01dc0c5508d8ca21da43b68abd0ede2aec3b58abf0ebe18241ed83d50b520dec39d908b111e0eec19c833b0ef2295c4bb886b02ba1a3401f84b11545422e1bd85a90e021cec844c87b210f224444750858c1a0f6c1ec806f018940e62a485a10e0213bc81c887aa10741fc1f750818eda1dbc324507f90361ddc0e5507d8f9241ee4298818953f1da446a90790ede1dac337823d153d41e634d86188f531e043d450778e22308a83ac5a9030140ce3b483cf0c060f6c0c589cd16e22f0c0bb8c1a953f2a7c8198c9f16e21da446a860d0c12180c1ed83cf183606244e681771786001c0058019168a322421a8417154540ce5b887691f82273460d81771786032c06390749f83180c1ed83cf03112a7e5b887690c060f6c1e78fc1153e06244e64a9f8ed217ec1ed83c720662a7c60d817702c22f0c5119073818e06aa819c7690bf60f6c1e38c1b02ee2f0c06480c71f9e2fc40d58c5b1446063c0f8825917393f063b488d5000e306c5b887690c060f3c1ed8189139a05dc5e1860d07b2002c00c9033018a41cc4bb892901f2018402f8aab14ca11d424a809904b2085c1588fc0a0672dc43b4860d07b60f641ea800b002e2d1406290731252008452b821504b240ca83acbf119761da430485fb193e14e428b8ab2a0e72e743b4860d07b60f645a280c3014224a27e7c3cf078e2e841b44fc18ed2182430183db07aa0f3c7e0800d002e3f3c009815d1786062c557897701b227327e0cc5b18f21da41ec83d5079e30ec1728a8d05822f0c0058b45042a07d452b4b098c561a747e04ae78ede1db457386531611221e3b787690cf91e163e688870f0941c664d863318ad41be2968feea0db15dc269506b8ede1dac33645df8ed2177c3085069850e07348195051897e4142833c7690cfd419625c800720360f7c21a5063878e17ec0d650618c42076a3a7c5f30e9e226442a505f87ca14e282ec7ef0589416e0de838107420f7282cc62103b9415e34c8618a0a30fc421a504787be12e42e99051208e184421f855b08012d9e5b28b6707b9415634f8322a0a70fc42d98474a0a316ac2d68400a09f20141de504d856e1aa434e8506a08f12e48238610a0970f7c1ff5035a06a0ef2824c6970de5411e21084a2a08b1a8c15b50438d3e1bc2820c78110c140fe0f4831ea07b1dec43e503b837a16ec03b8188a0732244423485d8efe21742f950378bee128a41ac85f106940d64018899913622623cdc8890f3540ce0f882148f5721dc3d54c2f985e30b41ee50318c3e0ffa817c50105c92d6e5ae8b5b07b940b66208c4307b940ae0df90110c120f72814c181058a1ec443f87f0a04f1a7c30c5025839a0e1417250238c361862810c6270c5a11ca0d3c1bb034d407e5d78bb107b940760dd81bf12a9406e1f08006a033157c8085017859e041280ac61f0c31404e0df856102b540460df815aa01f0f7c003500d87c61112805c6210c3140260658006a00f1a9c30c47fd91361ff2802c3670441102e1f0840aa0071d5433e47538ec21d4a800c8910f5d20263b3868b077a21bc43888088cb71d8c3b3865a9fff22444354ffd907e222e43b888a9ff70f7c211840a9ff308d403c4ff78c5618627fac6a30c313fce06480069fe3226c4254fef87c210427f6c62105c2077a7f5c60d0c06001c0078fe9801211f27eac3d9079e006c00a824497431dac3b48ba118d31a9c1b38726974307843b7876d0ed61da430185fb17421a7c39287271faa19f437886f30aca0d442c7850f05de124c6348fdb0c663262634c63318d12e863b787690cfe09843188c1f00a22e827f3c3e51fcb1a9430c4fe3802e001a415c87710551f2e063815c8eef1ddc3e54fe187c6005423384009fbf3efc41d4795910e1e52434c29d1fb2134a421c8531085210643488409fbb031c0034fdb89aa0a7c7ecc84310a61faa7ebc015000d3f563b6876907aa0f1c37886f30a5e0c7a7e9c17701c93f4606d8bc29f9f18243018017003614327e6c2f317e53f2e17a829e9f931f8c7e3c8870f813f163b6876b07aa0f3c36282e31f871db43b584f90d851fa643487e89f831db43b582d10d8920be429882e9f7f221c4084fbd8eda1da429586f09f7702e404c4fb9819a001a40fc889103d1f3e44487ce9f6f1dbc3b4825b0cfd) (ReplayFast.packedGroup 6 0xf6c1e782e1031627a48198648a0bb05744c250338ed20bc45498a8d0ed62bd43b78aef0c1a0f6c1ec81cd03a6083c53a80c5139a24fa55ec6210ede1db40ff86488db340cc62b42f18eda1da457983350ed62bd41ba82bb0c421dbc577860d07b60f641ea83c7157a2c2436286970c92083c0ff80c5064224fc0fd81b904f612d436c8c7d18be0bc4404503386423f5617a81fa957b2dc4310876f0eda1da430683db07b2192410780c5168a24fc0508b9d04c219fa0ebc1d70c912aee1f58ab3a0fa071a555c62320d52a8e3d788910f412a3630d906a94cb1df44374a57958e1c4457541d587b20f3c00381d51447002412249cd82ea088c32a805f01062db24bbc76f0eda192401f864692531dbc3b6864690471db43b486f28d9b1c0420e888110e2208a363c6cd0c261b1a46ac6a30de517ae009800688b7002400341fb8ed21dbc55d876b157e07ec532865508b617ac66243e981e2040c00341fb8ed21db455e83e912ee0cec22d876f157607ec551854d096217ac3b58abf0ebe18343018cc50e02194c4408aab0efa208c46a841d14ae0f9c23e48d58ed20fa44bb81fb1546007c011908512510fa61f487690eda2af40fd8aa30a9a17ac3b58abf0ebe0f641e78ab311aa035407e80f7151a27341ba83350e02288c43d82450ef2070c82e48d58ed2116c2f58ab307d22354304860307b60f54286850702b23f54812c0cf000d2ace22d87690ede2aec2f5876b157e2994557c65519892a7e10781da88b71dbc3b681fb08b5295e02b87690ede2aec3b68abd03f62a8c2a684b10ebe0cec380887d0ef6288c0db878d139a01ac494827b016d288e02b87690ede2aec3b68abd03f62a8c2a6876b157e1d7c8458a230ca624a40378aaa912b18241ed83d51f7205621f4c76903f623541f49031002a0064419903287d31dac3b48abf0eda2af4557876f157607ec55185eb11aa183430183d5079e0fa4555847d00ae20cc662865514ca01bc03a8077125227348488339066a295c5469025039a3fcc17648338ede1db422dc61d0c8d0fa632983e9190907ee2f587690eda1dbc55d876b157e23545598aab0ca607ec5578cc50772321430e86490d9a1b0c0f982bb0d361a7465b8c7509da0a6c5df87e305c21dc461b87c103910ee63b6876b07aa0f3c31486cd0d86100434e801900360b8a0fdd08f07ce1da43b78abb15662aac256876b157e194c2d2875f03f6015c22d883110661de43be886b112a1a341dc873a83f71da45598aab03f6007c30683db07b22a7a847c76915662aac0fd801f0c1a0f6c1ec908f153f031454f8928a11f423c0fd801f0c12183421a87690ede2aec3b58abf15662aac32985eb0c060f6c1ea8bbf02ba14144bb814317da033c84ac52d0275423e3b4876f15761dac55f8ab31556194c84a4ab38bd61da446a876f0eda18343048603211e2acc1f8847d0c921874281850d0196426e008800695671da43b78abb0eda2af48478a57067207ec00f85eb0ed62afc46a875f0c1a182430183db07aa2abc2a485a10e0221ec3bc8847156619545329085125200844bb815d2022035406384f107ce11f484cc075000d2ace22385eb198a1874559508fa11e17ac66284470c1a180c31e8ab307e2426423e4ab3882617ac3b4876d0ed618242fd86cd0d860aec34b869b0d3a331c65b8c7505361f8c3b8881107d632142118c9b0a6e145455950998bd6423c31e8cc50ed22354304860307e2425483c8504a12b1da43b68abd0ed62afc46a875f0022425400380f101de2a344e683352115423e0fd801f0bd61da43b78abb0ed62afc30686030caa428453290851252423c23e805700ea01dc4e69091155e288c84ac1fb003e1da43b68abd11aa18241ed83d50aa225dc84c815c94471dac3b48abf06f616a43b78abb096a09ec0dc876d157a1d7c1ed8a22a1231dac3b48abf06f616a43b78abb096a09ec0dc876d157a1d7c1ed854914471c0443d887d0ef21dec3d7878d10b205fc05985f3032e02148318a22a11f1da43b78abb0ed62afc32a8a65214207ec00f876d157a1d7c304860307b60f541e783e707e22abc2a485a10e0221ec3bc884709e203540ae897701b2423a54fc7690ede2aec3b58abf0ca617ac5b680611f8227320fdc5eb0ed21db455e876f15761dac55f88d50c1a182430181fb0caa194c5328aab2142427484a847d00ae01bc03b8929139a06e413d85a906f62a7c3c587790f5e05fc0c080d5212214142a28551156625dc26c8feb213542863b4876d157a235430483db07aa0cec19a90a312ee2a340ae901101f23f7284ec7690eda2af455785490ed62afc3b78abb03f6194c555865514ca17ac3af83d9079e1c0443e877b0f1a42748428b451252187413d86cd153e09140e68648a13b1da43b68abd155e15243b58abf0ebe1c0443e877b0f1a1dbc55d81fb0ca62aac32a8a650bd61834301909d153e10c423e4a9f80ae01bc49481b9153d1a262a4870083f71da43b68abd0bd62d04851842b0ede2aec84e868910da1dec3e98c9b214215444bb803f14ae18cc0fd50a386720cec52b803f12ed42862f58b410ed21dbc55d909d0d1221b43bd887d0eda2af484fc75f0e011a263b4876f15761d7c344509d84f209ec52b803d1251426e3b488d50c120f6c1ea815d01f642660758006a12b17ac3b4876f1576)) (q (ReplayFast.packedGroup 6 0x1da43b583cf07b2019c46e876d15e61d7c30485fb07b60f541718a930d8a08ac34b86990d360ff421184310a6e08540ae8ae303c226142a281b70e0221e444187830efe1fcc3d38a8d03f6045c36d8145187e0b041804a8d879e0f1c0f486d786d208822b7c0f70ed2019c46e876d15e60f541e7833b066a0cc44c28a9303f6001c07482a305c513363b4806711ba13347f9856f099a03dc3b4806711ba182430183d5079e0bb444a8507152626147e88ae08adf13343b4806711ba40a2266c76f0ed22bbc3b58af5127e195407b876d15e61d7c1ea83cf05ca2a4c19a8c3b18f20b045e186d703e61334265903915c213dc6448ab307dd133636b876d0ed22bcc3b58af501ee0f541e782e515260cd41ba806711ba1d7c30486030bf632ec2b78ae30a8a1c0443d8779111e2a342818ae10b42133439b8aeb0e161642546c76d0ed20f641ea861f07fa108c2188c9f042a145428b8ccf17e20c7437b456f8ed203dc1ea83cf05ca2a4c61d8c7905822f0c03388dd0c1217ec287856f0c3e0ff42118fdd0a7115be3b6876915e61dac57a80f707aa0f3c1728a9319761b5c0f98b1b18760cd41ba876f15de24fc32a875f0c12180c644850315c2071c2a485a10f821f2438087710eea21ec43e883b10321de43bd84d507d6223c42c84b10e6e15bc2f946d78eda1da43b580f707aa0f3c1728a93187631e41608bc30ede019c46e864f0c92104c309861f19120fac408877110761b5c2879009197613542b284430e4a32ac2bb8cd08daf1da43b68af30ede192430986f115c61b5c667493f951a331449f81f3158d2efe30e8648927f2a3407b8c370ed223743b6876b127e331436383b910660aec6428413162e0faa49fca8d127e31d407b8c370ed21db4579876b15ea13ac7dc8c8507de2d0440882bb05821dc46628bbf0fc620ec30e86c509f21a5c34c8cb7198e332c26884d30db61c4414f4fb9951a24fc63a80f7186e1da456d8a93058233142808bbe95b70f541e7902f05c524fe54680f7186e019c3b488dd0eda1dac49f8cc50c3a1a7436286c3057613ac56d81f31682321421883fc96830fbc58bd07d03912b6e5468cc5158f187484049cd8ede1db41028648927f019c3b488dd1f722a345a080670ed223741ec83d5079e0f1c5f6902b130a050c00380c9177d0bc603380f7151a1da43b58af50ede2bbc1ec83cf048a29d4178893f139a3f044f44a5f85e607ea178c0f7151a1dbc3b48aef0ed62bd41e783d9048a29d432a806711ba18342fd83db078e031406080071f8227a417880c70192305c0d58a3902c22b1c7e78c57040a1e2e12c81ec85e31da47e089e9151a1dbc577876b15ea0f3c1ec80f7048a29d432a819b96da2efc0bb8c1680cf03dc54687690ed62bd43b78aef0eda180c1ed83d9079e019c0cd824514ea19545b68b410016062c4f4805f127e00c4019864e8337019c546876d0ed22bcc3b58af50ede2bbc3af860907b60f5402b800900222d0458b815d0caa261453a8551067601a4380893f110a09ec25a80b701ff1e043c940678eda1da4579876b15ea1dbc577875f0c120f6c1ea801f033600440ae89850aa20cec033876d0ed22bcc1ed83d5003e18240cd801102ba261419d8551002a03fc52f876b15ea1dbc577827b096a008c56d863d05e229d403889e90f162a4c11587db81ae2f0a3c5c3cf01ee1da446e83d505c60bb41bcc69d0c310bc63af86550d1a075e43681d18ef621f4380419b803e0f6407b8769151a1dac57a876f15de183430183db079e09140628a75127e19545b6805f031227a207fc01f01ee2a343b4876b15ea1dbc577860d0c120f6c1ec83d5079e066c12280c514ea24fc32a8021186e2db44c281c500be057454980ff13d1066e3b6876915e60ce400f876b15ea1dbc577875f0c120f6c1ea801102ba26142a8802100cf24fc034806714ea27a432a908a81ef0bc400980f720c2066c07b876d0ede075a0cdc0f705e2004c82c40f785e2015c0e187690eda1dac57a876f15de1d7c07b8adb0962066c53a81d10c8d08ae3b6876b0c12180c36286c70d3614120cdc2750caa0de4115868d1ffe1f6a07bc2f100ae070c3b4876b15ea1dbc57780f7003e00f449f81b904f612d405b878b0ef21f6c0cd8a93039a29d432a83790455066e3b480f7007e261401e819b127d417628382e72053034400340f785e2004c02b81c30eda1da4579876b15ea18241ed83d501ee24fc83a89e9010216a41bd81cd15260cd481480d501ae4172814c1b5205141d61ed82f100262a343b4876b15ea1dbc5778603079e01ac53a8655198a18ac0ef82e1030d03de1788013013e03dc0e6807c81ef1dbc3b48aef096a09ec0dc82f100ae070c3b68af30ed62bd43af860907b60f545498375066a066c4c2815d01aa0b143f787f10ef21dec3c588050f6202cc1de80f720ea27a207bc0850eda1dac3b483db01ee418c3638a39032a306a0cdc7690c060f6c1e7819b01aa035c0c389e883371db43b48af30aa20cd43b58af506ea1dbc57784b504f606e4178805703861d7c2fd83db078e0b143f787790f161e8440280b3028a0ef40428111033606bc51c50338aa20522557c60d07b60f6401e80c485e32a343b4876b15ea1dbc57782f1152640cc84281cd155e29d2842c621210140ce3b482f1152618843b6876f0c06) (ReplayFast.packedGroup 6 0x424658d8b2f0ed21dbc4c488ef1fa2001c83a90850eda1dac81c908f8c3a1b1281cc76f0ed218242fd83d5078e1a5c34d83270a7640e2842c76f0ed217ec1ed83d5079e0f1c171907d854607ec0d58113149541d63b787690bf60f6c1ea83c7019206ac18f8a4b022607ea838c3d5079e0b9406482ec9fa31da43b78b1b13121db4304860307b20f541e780130022002400a82150c9218745f3c50d05da2f8e57e8fd1152d2cbe5978be30ede1da433e849317ce014c5be50698c3e191a597cbe316362cbc00480b90856010a597cbd70ede1da44778b2f002608d4003821f0c4218640ef82a71f9d2f8e5eb863317c52cbe5978bd70ede1da41ec83d5042a2f4c0fa8a60a0cf1dbc8335061836e052405b87a310fe1e3281ccb03022e07ea7e1c60d0c0600b47e186230c5211ca817c57d16153ffe310864696372c6c3fd8fb91fab1dbc3b48caf91de001a3fdc1110ede1da43b68b110ebe048c6578127024a033452589f9160607ec37b85450db60cc41cc8c1f02c22b5c37e8fcf110a0c0c3c087fa9f9b226c3f94fb98c120f6c1ea80110012057258dc3d907aa0f3c1e38b1b205532be30183db079e039c0c34b1b8012015c3b7876911de001c1ed83d50c12056406a876b0ed21dbc589876d0ebe180c2fd83c7019603ac07480e703562bf454b86c713f2292c2d0837516362d7460d87b502c61dfc5858897194f1644385873699371d7c30686030f5e223c5ae873b00ae322e328847c98db0cec37e814918b7220c617c85f0f4d30ae5a2841719112fb63b7876904ce19fa5aec37b03012cee06584e495e70cd43804a5f98f2316c1ea83c717e20c7c52f48e78ede1dac311866e8f1f1e8c43f88588efb1df43c740f981d203e23dbc89b0f6d1f0e30485fb0196031c29c477380321002016c61d00590c060a48aa3030100b63e1876b0eda1b1c1698301005a1dbc36186970cda1dcc4e686d88ee71dac3e1876d0d861a6c34c869711ce1b1c1698301005a002c03383d5078e1dca473c76d0ed6185430b86c28f87019c3b7876b0ed218242fd84eb09f21f0c1f0861511de23c4667866d0ca6326c65b8c7515de14dc663851511cd1f0e180802d0f8618744e64aef8eda1dac3b486970de21bcc362850f05de0aec51cc4d11fb20a6a46ec76d0ed228e240ccbed18ea0f541e38323198e0bdc0fd47c38f86187466747c391ba13e4180802d0016019c3b7876b151a07ec40c86130d2e19b436c8fdd0c1217ec29d87c30999206646e8a8d03f613e403386090bf6208c577853b10312bbe180802d018e2bae0058006951b1db43b483d5078e0c7c1908697147314d437848dd860200b400580670ede1db43b588330c3a273446e86970d8a040432482e1007a41ac51c80f720e128e61ec83cf00f6091246ec61d199e0c0401689cd09f2019c30485fb07aa0f1c29b832103f6204440cc4cd0f862aac36c48118296031c09d47c38ede1db43b48a388ee7001c063832303f61f0c2258c650ee6322a3e1c6030bf60c04016800b0b22110c5798c6c86030f7c180402d805a1dd6304860d086a20ca016c0670ede1db43b583d5078e0f8430e86490c8e07cc209906b199e2bac3ba802d0d8a1a5c34c8c8b0f862af41908fd518951f0e6458c8507aa0f6410a88190022001c54680c703f61dce17b8bde805b019c30e876f0eda1924323841320d60f840f983d507b22bac3ba8c8516760f3c1e382bb05c230bc40c801103921f0c3b98787000e03b403d809f005903de3b7876b0ed203dc46e8b128eeb18743b6876b0eea0fa636283e90d851dd630e8ccf03e6019c34b86990d361dd415d82e11022112c615881987b20f3c12280f70df520466658c3703921f043b887e3053a0d6460b47758d361a6434b861d199e07cc3b6876b0d8e13ac3ba8cb719960fb440887711076134c2b285770886329a3bac0670ede1dac3b4845508962d741f688190eea1f2457781c696bb30ac5ae801715e530ae0088af38c0617ec1ea83c7000e031c2c88323088607ec65782f717cd2bae66780670eda1dac30185fb18ea31942258aeb15e631b427c8c2b05c21b1422186990b21333e3b6876b0d3a0b4c3624af380ce1dbc3b6876b0ed22bac27583ed10321dd43e481c9038e0aec362869d18ea2bbe32b865916252bae3b6876b0c0617ec36386c305a61a6434d8c75089631b42c8844295c741f41f646d998ea331c1ea83c70db12b860628940956703ec00340f981f2001a549c62b03b929d6645844b195d28e64c28653162227a636d8b02930b1db43b58769162a1b6c58341018eda1dac36281010d85237632b8a7a8df71dac3b4876f162618341ed83d9079e0314122894314f6018c32b8b6c81ef1dbc3b480f68adf1dbc3b6864e899b31f47e68c5e81ef194c32c8a7880cf1da446e8067000e03dc06a856f099a0bc402b876d0ed22bcc3b58af50ebe18242fd83db078e032c06381ab147206cc07689e90b520dec0c087af0ef221ec38086fb0a8a1b3c29d8ae281db1db43b580ef01da1b1a49fc76f0eda183430484350c8d0c0628083b881ef133430e876f0eda192403380f70ed21dbc577876b15ea24fc32a8a7511ba001c266861d079e0f64178876d0c1a182430183db07aa0c0434e80d10d8a1b0c0c382a30a0a01ec1fe84310186085412c9068860315bc266861d01ee))) (q (q (ReplayFast.packedGroup 6 0x292c091800682571da43b6876f213e2c42053c7690ede028c54b887b100a1dac589837b036a1db4588875f0256049c0968a4b03f60cc41cc83bd014e03f43448afc814f1da43b7876d0c120f6c1ea815d014e09b44a080390c9d09b63b7876911de09dc5308035000d029e3b78769007600fc4a0827714c1028e40287b90f421dac3b4876f16260dec0da81010eda2c443af860d07b60f6419a812f131209b42f285450a9215345818afd15ba0b0c1db812b025a292c0fd8399077a067c04280c11282028c05343b78ede1da4477860907b60f545598158858718241ed83d5024e03ac0ac40a38ede1da430483d5076e09dc0518a61033e00fc525812b2021029e3b4876f0eda2c44136854d15ba151458185e50f4204bc4c48335100a1ee43b58b1306f606d4080875f16aa04ac0968a4b03f60e641de819f04ee029c530803f164909b63b4876f0eda2c4419a887b213d04be19a81b50aa2035c0a241018ed61da43b78b130eda2c4402b8b1b131206dc2a8833b02022a5c09790390c060f6c1e78187025e1da43b7826d11de001c06380ed17e104be3b587690ede2c4c3b68b1102022a5c0978a4b1636262419d855100ae1d7c1ea83c70222044c0fd8adb06461b3c37e887b0ef21ebc1ba82c313f10dd60db85a901ae2d72161c7690eda1dbc5888b1b13120cec2a8875f0ed62c4c0808a97022204bc525811303f60f541e38adb06461b3c37e887b0ef2223c3f7837504da23bc30183db079e061c06a82c3000e03b40778c1b15fa168439b870b06b2307a56dc76f0ed22c6c4c4812f14960454581811104da2cbc47786090bf62354814853a93d3058c83b48d58eda1da418988d4820309b459787690ede23bc55e810120e2001a080cb2f157a04043b4876d0ede2c6c4c4876b0d3a0b4c30e86c315b61fcc5df80cd054642140fd8ac713d12efe3b4876f04da32ba56dc26d0ed21dbc47786090c061f56814850482032cbc3b7876d07aa0f3c0808abd177e0b923e0c7a50ee321c43ea4301836e0c02080c3d502022cbc1e78abd05c904065e380d503e60aec3b4876f025e292c3b68b111636262419d8551036e1dac589875f07aa0f1c170802d088e2f9c56d8771022607ec19186cf0d2e1bf443d87790c3a04044fc85a906f6326a3b8c7690eda1dbc588833b0aa206dc3b58b130ebe05145ed8bd317be1e843d38b410ef21dfc0e485a1108e220c3e084ef0dfa1dc426586cf0fc627a414d4adb8ed21dbc0978a4b163626243b6876b07aa0f1c3148adb0fe61b0c34b832303f6044c4f44be784da1da43b788ef1fb92f1e59783d5079e2af41714ac78eda1da482449e98ed21db43b78b110c1217ec5f9853b13d11fce3b6876b09ea1a6c36142fb90fe1e8a136c7690ede2c6c4c483d5079e004c0088015150a187411582e30ed21db43b78b11163626240098011002a2a1419d85510ebe2b1c380887d0ef6201c43c87830fe61874115812f14962cbc0f0829504da07ec089839905f52a163b4876f0c12180c1ea83cf17cd04be3b7876911de04bc5e3800700221da43b788ef025e2f1c003801500262c6c4c486090c060f541e78a8517cd2f1e2fd83db078e03340d54a85978e04bc34e87690eda1dbc5888b1b13120cec2a8876b0ebe182430185fb07b60f1c0008009002a2b1c30e87010d8624fc43e85050ef6201c1369095035509b659787690eda1dbc5888b1b13120cec0db876b16261d7c15081e915ae2a141b88393077a09bc136894100d229e25e3c12f0d3a1db43b5908e825f1dbc3b488ef07aa0f3c1e38bc718560c8c09780070026004400a82e3152e30ec30e822a987730ec5e182c118f130ae5e38b2f0bf60f6c1e3831d03552f8e6158c9e978f1da43b78b1b131223bc3b681fb178e1b3c37986970d422f8c0088c3f000d2f8e3b4876f0c12180c1ea83cf05ce141c5f14bc783f62cbc3b4876d0ede2c4458d8989067615440db80570ed62c4c477860307b60f541e78c5f000e004c0088009002a2f1c17186db152e2c0c63e8111030e40e64fc85a901ae2d7455181449fa3201c1de4c7d8c1217ec1ed83c7035e14fc0f781f10126103431e822b17e22d140a18bc298bf1da43b6876f162217ec1ed83c7187e1b6c5818131035530fe2fd83db078e317c0d54bc798fa1dbc3b483d5079e004c00882e3187e2f1c1608a9698bf044459781e10ed21db43b78b111636262419d85510ed62c4c3af860307b60f3c1e380c7030e27e437e85a906f621e443d87830ef21fcc44783030e6e0e443858c1f86d22b5a597c76f0ed223bc3b68b111fa22cbc00380cd2072292c097813103f62c0c37b86db183e317c63e8ba11f9e334c1ac8ad6a0731da43b78b1b13121db4588833b0aa21d7c81c877910f61c0281cc76b0ed21dbc58983cf165e3f4447780070c060f6c063818713f20dec2d48b1b1312033c0db80570ebe17ec3d7888f02fe1cdc0b1870b0b222c2a597cfd10ed21dbc58d898911de17ec1ed83d5079e0f1c597800720ea424484e882320fa0b9a411c76f0eda1dac3b486090bf60f541e3862b161240e418f86c303f6045c58184d9104614ea84ed0750ede1db43b58769152e427431590390d8942763b4876f0c060f6c1e7909ca1231da43b78b1b13122cbc4778fd1000e41d430183db079e421454b9091213b2f0c06b818713f1) (ReplayFast.packedGroup 6 0x1d7c1ea83c709d6036460d817d175a1b1c16987af05860c8a054c0a30ed21dbc1e385fb02220f6c0d58a4b022604543b68b110aa2029c2b2876b16260dec2d481b506a203ac57e80d9183605f45d686c705a61ec4601877b1fb6212427740a78ed21dbc47780a70152001a075c7690ede0f1c2fd80a302220f6c0d58a4b0ed62c4c3b68b110ebe182430185510676045458184d70a761644367870b06f616a439b90890df9029e3b4876f078e17ec051811107b606ac525816115ae064c3b58b1306f616a43b68b110ebe18241e780a706d21c2c2c580d301aa04b457e80f101d62a5c4c483350aa2045439b8b03111e14ec161c7790d9e21ec37e412d8ed61da43b78b1306f616a40da81010eda2c443af860d07b60f642a48737111e224c44b87790ef61dfc3d0885710921ed42f984f116ba114c178843f15ee12a4252894115ba0314557803b003e29844c48339029102a63b4876f078e17ec051811107b606ac525816115ae064c0c881b50ed61db4588875f0c120f5416182c515fa152409681590152262400f800f022603646368a8503f61b3c36382a1064504b63b4876d0ede2c442a480a302221dac589837b0b5206d4080875f0c1a0f6c1ec83d5079e0f1c06a800b018a40ac096894113121de419d87a1100a215c0a483bd015e17ca162c7690ede0f1c2fd811107b606ac52581010eda1dac30686090c060b1407d81030032262408a8b0309ae164429d85030d3e00b436283758c4611f2162c7690ede0f1c2fd811107b606ac525876d0ed6182430183d5079e05644c481151606135c2c885050a76141c34f836707f60b8c36242c3814604443b787690c12180c1ed83d5002e003400d81591312045458180a915fa02ae26b850481531da43b6876f16220f6c1ea80a3022218240ac8989067618341ec8101018a25043b58b1306f606d43af812d01521de45a88b2b100a02ac1de40a782221dbc3b4860907b60f5415480c903f60564053412b86f616a43af86030bf618a43f98ca6814f044c4c440a38ed61da43b78b130b52028c3bc875f111e029c328837b0e75029e16180a30ef21ebc080876f0ed223bc306860308fa0b140538feb025a04ac57e83f115b9029e0da876b0ed21dbc589837b0b52028c3bc87af030203540808b55014e0f541e787fb019a26241718375152d0b1616287690ede04041e783d9014e091453c860d058623bc1ed805f044e25045e980c1018a3fac10e821f019a09647e78c26858b1da43b780a30ef2223c3b58b1306f616a43af873a8587029c080876f0ed20f641e780670586091453c80f700ca2db2161c0a30ef2223c3b587690ede2c4c1bd85a90ebe0b0a053c76f0ed21dac589837b01461de444785a90ebe029c161c6510e75029e16180a701461de4423876b0ed21dbc58985a9020223bc3b68b110c1a180c1ff847d07ce0fc457e854909e203644c482c51fd50ffe053800d01461de4304860307fe15142d08fd50bca140c01685048bcb032c0678ba902ee2f3a2d0c54501461de405383ff001a1ebc3b587690ede2c4c1bd85a9036a040447786090c062d540c080d50adf40942824545814e10c416144af8f4e1dfc441870087ff019c006888f0ed61da43b78b1306f616a43b68b110ebe2bf42a4873b07fe211c3d785a9036a2d7422a84f087ff1dbc3b488ef01b226241628006876f18b41ff43b588f203dc03342c587b60f5406a86090ff60562161c0a7041e15ba136c3350589029e3b7876901461de40968afd111e1ebc3b58b1306f616a43af87370e76194413680a70ed21dbc1ed83d50c1203540ae898901ae2a5c30683d9020203144a08add0ade04ac0e6805f14f109b638587690ede18341ec83db020203144a0876b16260dec2d481b50c0617ec5ae817d00c20bc423e83f115ba09b428084f70b2232ec2bd8b0a84db1da43b7860d07b20f6c08080c5128218241ea815d1656008c4c4412d8ed21dbc30683d907b604040628941111e211c3d7876b16260dec2d481b50eda2c443af86030a921cec32880a916ba13c403083e708fa0bc2054c76f0ed218241ed83d501aa0364054412b8ed21dbc30683d907b6040406289410ed62c4c1bd85a9036a18241ea8181164a035401180a982ba2622053cabd0ed21dbc30683d907b60404062894101461de441887af0ed62c4c1bd85a9036a180c2fd80a707ce0fc40338061095e05fc5b08457174210dc5ba8593205d029e3108abd0ed21dbc30683d907b60404062894101461de444787af0ed62c4c1bd85a90eda1d7c3048603086a1924053805f00c229e417881cd08fa2a5c3289092814f06d4304860307b60f545aa818101aa0574282850d019e14b45848a8d0275028e3b4876f0eda2c4443d80a3131202962a8833b213d028e3b4876f01462a5c43d876d162218241ed83d907aa0f3c1e380a502b240ac07e8bf115fa1524095833914c200fc41940a582021da43b6876f0c1a0f6c1ec80a51282031401c803b0c9d02963b4876d0ede2c440538b030a8a215c3dc876b162616a40da81010ebe09b41da8339066229840fd812d0252052c52585cb0be6067c05480a5164909b63b4876f014e2c0c3b4876f0ebe21ec3b68b110a8a1c02096c3db07aa18240ae87690eda1dbc588854510ae1dac58985a9036a23bc3af803f006a2b7425985f30b96)) (q (ReplayFast.packedGroup 6 0xfa401680fb094913d63b5876911e2111422980c7156513c6208802d0eda0dd43b586c30d8e333c3b488f101f212964c685fb0c121a6c34b85370ed61da447883db078e05042298a4f094a13be8398006894b0064005877488a7063422280c7027110463b5876911e20f6c2fd83c70022001c06580c9018e06ac527844503371a5c0c0c61d0c3105f6439868a81db0f84016801101aa015c3b587690ebe180c2fd83db079e0f1c00380ed0196032406381ab11ce066c53d89b306f606d42d481810f6a1dfc44b87370e160da42c8817c83370f1c2fd83db0356028c3b587690336195452784450d2e1042222c76b0ed21db458a86090bf60f541e3853b06462c1c0fd86db02322fca208c7690eda1bcc7db8a8c87ff096404e419b8eda1dac40c8c75196e1a5c30e819a87f714b409c40eb8ede1dac075806685e30f84007842507f90b0e31487f2814f1dac3b48985014e2c1a112c69703372bbc27586c2825706dc19d8551095e051207bc6970c31029e08b8bf2805b0f841e783c7014e0bc41b48b090d3a180c1e783db0312028c3b7876b0ed21d7c1fd82c30ce6019c01684ad01ee066c5b68c3713f626cc11285a504ea04ac39d42f187c21a6416186990e160f8401683fb0146019c2568603079e0f6c0c4876f0ed61da43af867301ee066c4fd89b30b4a1cd413a812a8587183430183fb11ce11f4096c6290c31029e30183cf07b606241f0876905e2029c1ff8613043e0884111812d088e0b0c0818453046e1112081c10313ee27740b789a685870f8430686030bf60f6c1e381ab20c6024c1618411081a11d409883f5000d114e3b7876d17f6192432381f30826108c55d8c06888b0f8417880a707fe184c096860d0c0611e41dac4932019040e0818a3302c62b52096c603079e0f6c0c480a30ede1dac3b48067005a110c33684450336194c1da812c888b028c3b5876913f627dc4ee87110ca6332a1ffc3e1043e0fee1ba8618876b2c3c0b48ad886eb0f641e7862b0c460912178c76b0ed21a6439340a78c1a180c2fd85910d36087c05382f10c520dd2178c6030bf6164434d82c587c21862053c3e11fee029a161c3e1092a1112136c7810f7d05f63b5876914f6280c53b89e914d504ae447877910d61a32081c16902c2291a080c3591fb5029e1ec83cf15560912052c4250085028e08087690ede028c7e089f8814704043b4876f0c1a0f6c1ec83d5079e0f1c0518111014a031481589411312029c0338061164a050c5a8802d16e103ae33980f716d902a61ec83cf039a18f48358244814f183408080a70c0611e432887690eda1dbc58883d9078e0f3c1ea80a3022202948158989067615443b58b130ebe422a052c0a7014604443b587690ede2c4c1bd85a9020223bc3b68b110ebe183430486030bf6007c0548afd025626242a8833b02fa0294178905308f211d432884f50e76223c3bc887b0dfa1b3c29d8b030a32146c2078c98814b05f40da876b0ed21dbc58985a906f6007c0548afd01d602940bf812b13121db458885510676040c06b8a970146044408088ef0c1a0f6c1ec83cf00c201944a08a79018209b4122800d039a001c3c5882284db111c555817d8ed61da43b78b130b520dec00f80a915fa03ac09589890eda2c442a8833b0206035430486030a1a0f5406b8a97079e003c28382e701a23f52052c7af0ef221ec3b4876f003e02a457e812b13121db40528b10825b303c2288b58820706d4081412b81d6029c05181110ed61da43b78b1306f616a40da81010eda2c443af860d0c12180c1ed83d907aa0f3c0ac80fd01aa2a5c0be87b10f6a1dec3bf87f1112e09b439d81c30ca209141da40eb814e028c08881010ede1da430686090c0617ec1ed83d5078e06ac525816102c62b5c58585930b1e1c8c075898902b23f0c27b8b71191232ac23a844d00cd02a605380a302221dac3b4876f16260dec2d4876d16221d7c30486030bf60f6c1ea83c70a9204ac0d58a4b02c62c2c2c9858f0e16132c39b88930ef6212427780d501b202a2095c7690eda1dbc58885490ed62c4c05380a302220dec2d481b502021d7c30686090c060f6c1ea812b1312056406a817d0f621ed43bd877f1092225c278873b07ce11d4033802d08aa2dc2095c549036a0cec06c810382922a8c0be40ad8eda1dac304860307ee14142818103211d02a60ac8988814f10dc051811102021dbc3b587690bf60f6c1ea83c70356292c0538b0b02c6171c5ac80a91312044c0fd80ad01ae2a5c0958c230e521c94150905482571dac3b4876f16260f3c1e3870b0e222b5c078c2a106d102b63b4876d0ede2c4419d85510ed62c4c1bd85a9036a04043af860d07b60f640be87af0ef21e8442b81490be6007c0568ae081531da43b783c70bf6028c08883db0356292c2e381630ed62c4c1bd85a9036a04043af860d0c12180c1ea83cf02b203540be8c1b0f5a1ed401687830efe214444b857f0e761c2c388865115ae11f41b48629199d029e05181110ed61da43b78b1306f616a40da81010ebe1834304860307b60f5405380a91312056406a817d18361ed4016877f112e1cec0958c8a8153029c3b4876f078e17ec051811107b606ac525876b16261db458886090c0604540898b0303f602a40788afd09ae164429d86ed0e4d03c619d855106f616a40da876d0ed6) (q (ReplayFast.packedGroup 6 0xf1c2fd81cd035a293c30f80ef018e1f0c06580c9015a3f8422986f703d2128c01b41cd87b6180c1e7818682fb0f6c30183cf01aa061a041c0d5005a1dac3b483d5079e27ec06c80d715fe2a641f882ed039a020a053c02d0ed61da41ed860307aa0f3c06a818b05da27ec06b8a9880db1dac3b4876d162a029c20880a701d610c405487690ed601b44a181b9003e05f442f8791016e09d443a880f0fb221bc43888810eda2c543af81d514c600fc4c685510e0109d6051875f0d1507560f980570ede1db43b587690c1a180c1ec83cf03fa070c324861b08fa091457a806314f505f60538431015203ac051875f02f901b6053843101d6007c016876b0ed21db458a88f107b618341ec8033018200f401d805714c6263419c81b70aa201b40ea8aff03ae29ec03589fb000e0364097814906e61e9c54c885f20e21f5c0e181fc83af1da43b58af5005a028c3b782230cae19cc66241d58ed21dac01688f10c12180c28690090a0501b63b587690eda2c542a88057005a23c4304860300de01b40038a7b13f60ddc0978aff0a1a032c281412f81b2168c18040a9803e00b43b587690eda2c5405183db0c1a182430183d90be217b425a84ad12862bd4060803d007601bc036805714c6263453d89fb06720ddc18080d9015103ae051876b0ed209e413d8a63007a250a053c0a70ed21dac075898d02961db458a8adf0a9a028c258802d0ede1d7c1ea83cf0c9e083c01c82ed12862a6413d833503ae1a2a075c0a702221dac3b4876d162a2b7c2a6801f0ebe06dc19d84af028d029e3b4876b025e263456f801f11e21dbc3b6864f040a083c0758aeb0ed61da43b68b15067600b4051875f0c12180c1ea83cf05da2a641f48bc307ce036c05340eb8ed61da42fd83c707b606bc527802d0c1217ec52f8bf101a214e4075412f8ed61da42fd83c707b606bc52788f10ede1db430483d502b2002c3278205015a001a076c651212d03ae3b6876b0ed20f541e38b0702322afc193831f0d461bc2056c76d0ed20f541e380cb01921f0c18f86f7088902a606a80a78a1a2bfa01bc7690ede1a0a01ac85f0f2100c613d84b5016500b630e80ed0ed61da43b68b150ede1d7c1ed8603079e00b40188833006a062c4fd8037131a0cec2a8870110fa21fc3c6886d014e2abc32440a7836a007c051876b0ed21d7c1ec83cf1286010413d84b5212e083c05380b6806f00b430e8976806b00b430e876b0ed200d44bb898c806b015c016801f0ed61da43b68b1501461d7c0db833b0aa21c0443e887f0f1a00d48468942806b1db401688330c3a1dbc01e8648806300b400f861d01da1dac3b4876d162a23c4051876f0ebe0f6c30183cf0002003c004822b031627ec0da803715be193c258854d006a00c44c68943067609ec380887d10fe1e3443680b7212e017c32881d514f500de3b58769079e03b430183db0012062c4fd81b5001a007c3b68b1501461d7c1ec8037006626344a1833b0aa209ec25a870110fa21fc3c6886d016e425c053c05f0ca2091453d402d8c3a03b43b587690eda2c543af83db0c1a182430183d907aa0f3c0ae898d1066029c088812b015208ac21a802d210202b4000801305c6085434e83110d8604ec2968504815b1da43b5898d11e20f6c3048603079e061c4fd80d90ade2bfa054c76b0ed21db458a83db07aa03b4304815d131a154419d875f0e02220c42f87a7036e029c0888147106621f443f885910f62244418860d0c060f641e783e7058602b41f88af504ea062c06289fb128604bc01080611532298c05480ea84eb028c256876b0ed21d7c1ed86030bf60f3c02b818713f6169c2f98457086e163c587856d0ae6304a056c76b0ed21d7c1ed83d501da18240ae898d0eda2c5405381110256180c1e78aff01b2061c4fd40a790661dac3b488f10c1a182413a80a7086a0fd41fb83b8814f09d4419876b0ed21db458a83db07aa03b4304815d131a0cec3af85510e0221f443f880710b206dc30e80a307b20f3c01684232102004c11582e3042a1a7446a86c3015a0a8c0538abf054207a456c8a8704e20e4c1de836f06da27ec0388a7a8547028c3b587690ebe102426b8af9161e129c2e185f30b3e166c4fd807315e909d6419876b0ed21db458a83db07aa03b4304815d131a0cec3af85510e0221f443f886d0c3a23c430182a308464204277840915f209d434e86c30a0a136400342758146129c30e80ed04561dac3b4875f07aa0f3c17181cd14f609d434544ef854620cc21187690ed60f6c1ea80ed0c1205744c6861d11e21db430184ef0d3a1f5436142a390661dac3b4876d07b60f54076860902ba263430e88f10c1a17ec21a82c30a7213c434e86c509ea029c55f82a3000d13d63b687690de113c630485fb0a721db43b484ef86ea1a5c37843758ed61da41ea83c706e9104619c833b14c600fc4c643e989621534366437586461042076c61d06ea333c277800b1fda03b434d8fc481db13bc4e68ccf06ea03b43b587690c1217ec1ea83c707d21a5c4bb85370642263455f8811014d0fa63b5876911e21db41f444ef86ea03b43b7876d07b20f543ba80191fda1924252cfb7042910460538abe86eb10441ba8ccf0ed61da4478876d07b618242fd83c7005a13c427c83e90d2e14dc27a8a4f09de1dac3b6876911e210441ba8ccf09e2) (ReplayFast.packedGroup 6 0x32c06481ab149e111436786fe810b039c016876b0ed20f6c3048603079e0354286812b014101ce073802d0ed61da43b68b1507b61834304860307b20f3c03980c5128606e4056811101da263419d8551010a21fc3d1814501aa1434050c18b014103b6306860901ce02b43b4876b07b20f6c03980c5128600b43b68b1511e2028c3af860307aa057407c80c71532001c19a80f301f627ec57f854916e21c04030887d15ea21fc23e886d01d902b63b4876b07b60f54304815b131a1db458a875f0aa20cec0e880858ed21dac30683d907b601cc062894301ce028c0dc8037010a1d7c3c6886d006203bc84b4073806e039c3b587690eda2c54478875f07b6183430485fb07aa0f1c039812b01aa001c06480c70196056c0d580ad131a293c0db833b0aa21114367817d15be10d437f888310be1e9c0a28113022a2afc583831f08120ffa0bec76b0ed21db458a8551067606dc01b808501461d7c1ea83c7004e1bfc53188791106226c42f87dd0f4e05140898abf207e0c7c54381e104e20e74124412b8ed61da403981cd025627ea039c0e70012004c00880728257039c016876b0ed223c4304860307aa0f3c2868aff01d6037406c8a99131a225417340e781ce00b43b5876907b6182430183d5079e003c00a801b0032062c176815d13f62a643ed898c81cf1dac3b488f1000e01c430f876b0ed21dbc3b683db0bf60f541e783c701ce032406380cb0f8606ac527844509ea1bdc324869f207e1b5a073c0e701d700b45e140e78ed61da41ed860907aa0354073843102ba26340758aff01b205f44fd40eb805a1824301850709b6034426c80cf09ea0dd2073c61f125102a612c822081432bfc06c89fa80e31dbc3b6806d884641a201bc02d173a00dc03680710856108c03983db07aa1824054815b018e1da43b5860d07b2030c4a1802d11e202b4050909b16e102a63b4876b131a00dc03680710856108c03980d507b600b43b68b150ebe17ec1e3812b022206bc527818f183501ce016876b0ed20f6c304860307aa0f3c176815d0a1a2a644c68bc301b62bfa038c07101461dac3b48adf09621db458a854d00da100c20d882510be220c01b802d0ebe0f541e7807305da2bcc54c40738eda01b43b5876911e2103c0518adf09622c542a684030836209442f8873110600b403980a901962d143b5876911e22baa054c76b0ed21db458a80a30ebe18242fd853b0d9e1bfc1dd868a80e71dac3b488f1018e2bac05640718ed61da456f802d07b6183430483d907aa007c06189430142008c038898d02b62dc4063876b0ed223c484d40378ed61da44788073002e3f7407387690ed618341ec83db0152030c4a181b900e6005c06a806d080623c430485fb07aa0f1c0ad81af131a293c011802115be298c075840915f200dc0458b7d02262afc7f9903e81d71dac3b4876d162a154419d83d5078e2c1c08a85cb028a1e7c44d884b0a3e1b3c4c28abf157a0c9a073c0a9015b00b45a240a980e603540e1876b0ed21db458a801f015a03ac054803d0076298c4c6833901ce06dc2a887c1029103be02b876b0ed2183430186511f8211f44fd806115e902a63b4876b128606e4056806d084a02a4075801f00e603540e1876d162a028c3af868b10de21d4438880f0f4a1f640738a63007e263419d903281cf0ce40fe40ad8ede1db47ff407380da1dac3b4876d0ede0f6c30683d900e6250c061842b1ffd01ce0368073085601cc006809f041e0112039c02d00e62f0a053c6a11f7901ce3b5876900e22b7c1ed83d50c1205744c6806d005a180c0be89fb01b22bfc211850c80e31da43b583db07aa18240ae898d005a008c5a2406d805a1dac3b488f107b61834304860307b20f541e7806d0186250c03880a7015a05740c5898d13f601cc06c80d715fe417454c40ad815a3edc07383d900da187c3b7876d07aa085432440ad814e1da43b583db11e217ec1e38abd000e031c0d680ad149d039e038860d00da1dbc3b68609086a3ffc07340a780e201b40538019002e039e306876b0ed2180c49f861b08fa1bec57a40a780e21da43b5860d07b20f6c03680c31286182430183d5079e05740c5898d13f6039c00d80a700e72d4459580a116f101c63b5876907b617ec1e381d500e218341ec83db00da030c016876b0ed223c4304860307aa01cc00880ef0106001c06380cb015a056c281810f157a41c2077c7690c1a1dbc2fd84a30cf9020e233807a80e71dac3b4807113f6015c30683d907b601b406189430eda2c54051860907aa05744c6807301ce0f9c0778adf03ae00845318083177218cc7db8bb083af01b43b4876b0c1a0f641ed80c3128601c44fd80e70c12028c3b68b1500ae0f540ae898d07ce03bc56f861f00e61dbc59580830c9103be2a884b504f606e401180b7083a1e4c407882681cf1da43b583db07aa18240ae898d005a183430184350a1a2b7c57f802301b22caa039c02d0ed61da43068609002a10d45f18ade80e31dac3b488f101ce001c039807103ae29ea073c76b0ed203bc1ed85fb078e073407381d5835a293a073c76d0ede039c3e180cb0192114c27a86130c8d03be036876b0ed223c43068609086a00540e6800701ce26343b4876b0c1a0f641ed806d0186250c02b80a304f612d43b68b150aa2182421a817d067641840108a630282))))) (q (q (q (ReplayFast.packedGroup 6 0x9844d781ad02c62802438c833079e0f6412280670ed615f43868bfb14e6089c5ac415b8ede1dac0ad40c190660f3c1ec824510da180c2fd880b0b26062430684790ede1da433f8b6d182e332c2be8a6f13ca017c13080c1127521b630f886c90df013c5ba486d87b20f541e783c710da11445b3844b10db20cc642844d16d90c46188813687ef00241fb486b8eda1dac578865514e1218e81e854c90c31fa414d41018c2a3f72051c57b020100b605186530059137e5148a19022e256203ac075000e137c7f7485f88ce110242dc0410c7a010a42cc2470cfd215e11a801303b5215617783b890a71a941624851888e0bc4424484d8d3e14ea425c01907f92126659844b191920ce419884780e20ce2419c80b0ede1dac30686030c3619bc3368831847a11d2413cc950c663142412c6230c31208e30183cf078e0da406481868603035c18048198eda1dac586870f15a1204630485fb01a2033429d480f9f7e0fb2405c80b0671203683f83ea90171dbc3b484930cf9201e0f98223038d201611e821c900703442664549a10e1522400c57709a90eee29a86f685f711fc21e41b988da110205ac1b90ade15343be82fb016a0eec0a447ff8b56164a3fdcfdd03551fd635380c9059e0ada3f9c01b07f91fc61d781ac82bb00fc1a4815c8fdf156c2a9840a8fdb2e245c586108fc3027404b87df850603123eec1ff0f4a07bc0ee833d07520c8a3edd087209d1f6617781ee8faf191436447d5870a09fc1ee47d3982630441ee47cb88961d123e1c6050c1e06f40e0847300f51f0629b81388db740f436d47bfa06a1aea3dec2d105690b5e10682d715251ed617080848f5f13443d3c4130a1e103a3d2c1ff03d91e3e218878e8b0714b4837840f0972160a31cc6390d011e7622583ee8b07103c3ce84290b051c963968725070613223d1c6790c9d1e861a184b0884f123c213840c86530bdc14f432586520f0419245878c3e108c1fe45838b06161c308479f802a0ff23cec6a509991e6610181ec8613080c18481ee8f2f1a640c04793884610323c8c1f5038d1e3e00784e48f1b1e6c090478990821352344c6890ffd1e1e211840e8f070f7c80a4781817201123bfca6501dd1dee31687088ef3130c06147758ac6042a16dc2db03bd1dce22583ea8ebb1d243424751889613b41f7474d8a1e11fc7f7474b893e10323a3c2c10e851d1627687008e870a6c3a0cfc903951cee40a859b0cc11ce61ef869902591cde31684008e6b1a1c33e47278c5a006c20047098036077a380c4d11fbe0fba37fc6991fed1bf6280862909e11bee2d68590806f06dc01b412f8a9604ba095c54b025503ae3b180ea8db71d9438046cd8eca1bfa0bfc1b502fd1aee3b087508d5f1d843a5468d8ec21d32058c1b9016102de0dc80b6816706e40594149836e05220a2c1b70289051e0db81468d171d8c39b468990be1ef2341c8010fd917ce400879c8be320043cc45ed90a61e5a2f2c8530f11169e43887de8b4321fc426459f90fe1fd22cdc87710c509f6444827c8aff22243c3457390c217ca2b7c85b0be5153642c85f28a93215c2f9454590aa17ca1dec80b077909f63f0827c83670f7c7eb419d8366067205ac1b90169067e0d9819e81f31dac07c410983820422041c015010503b61f280ec876f006c1db44f5802e3fb2018c1b9006113c61ef877289df0f9459d44e98ab64142273c0131ff113961ef9030818b070406240c38382030a0c3c1bd030d0ff61ef83fc818307040604189837a0622220c3e3088106be0dd81ae835706ec0d5440187be1002271c3e509c9136e1f284e2881f0f84207440d87c2103226cc3e509cd13361f284e882bb06fc0ae4159837e0562221c3e3088513263b5874689631db438441a9837606a20d6c1bb035912be3b4875c895b1dac3a244a78ed61d0a22bc76b0e8103ee0e080fa88a70e2c81d444590fe1f4a212c3bd0be64104406441d90060ef220dc3bd101e2032208c49f1fdd0fde05c807c87eb02e404a43f191361f721edc3db0c120f5409f87cb02790fa611e821e877309640f8437586a23f6a19cc7690ede19fc1308fb706720db65c2805117fd0ce63198b8f00a2302a19ac76b0ed231a2161c3db0c1a0f64061800901810a8e1ed9062852301a412241fb83f6329460941fb8af615dc60741d58c0617ec2c941d183aa07443b581fb03aa1c3c55c427584ea2f5c26682f7188d09d626682f505f22f6a124cc5505ea31c20ebcc57198e0bd463a41d58ed607ec54d870d153907463898711005907365738b0c83171dac0338ac50e1a2b0a0becb7508a2332a0adcae915ca1954537412b836a036419b8148821f1abc35d861882130a2406040fb89920a4406140f9871e1d12079c4bf0b5a1842077c7670d1503b635180d109d103ae1bd873881cf043c0008108815b17d42fc8478814315542ec84b90c21021600b905880e71a6c1f280cb09f2139a01bc33b0aa217cc3c78144805b0f3c1ea86030c120f6c3b4876b11e200b40738073010a263401b850d025603ac57f818b13f6037454c82ed05ce003444a40378ed21dac042898d006e01cc01688f107b617ec1e3800b0296001c06481ab14be09640f6803901290216039801f0ed61da43b68b1511e21d7c1ed85fb078e06dc19d8551010a05243d3885f110603ac0058007018e) (ReplayFast.packedGroup 6 0x12b2030c06300c201944914063935a018c48444798ac60562227c4ad08931e5c26443dd8306004408243d98a6a3fba1eac6b10c310f3e30a8648878f162c221433988e21e7a19ac21d0746087a175c68f0c8e1ad433742e98d1e09d41d8867c84eb1a3c34042318d1e19c2115c203061607ba016c02d0fa907ee016858281e700b407940a1805a02820ebc02d208d0756016905a83a300b4308418b805a0f720bec2eb07920ba20adc2310439029e0608a4480e3058c4ed406795022a0c3868a7e80772c5c1f6402d901620cc30686030672075c19c84a50316133c252818b108e323405380670316129463081d1005a2fdc0ad833900761dbc3b687690c9207cc3b988130f9e18c466981fb05de21640f34067814e12940c58847191a019c0168bf706720f8430183cf157a01c4111864f0102001c063818680e312940c5803b0ede1db43248abd03e62aec621406782b612940c5886f00ce12940c5803b002a00440098c8d188601c405383eb10361ddc0e48cd1057608aa053c03b0ede1db4209864680e300ec3b7876d03a9019e252818b02b620cc23c801502f900b603380710eda1dac19c8111014e00b4582803b04e901c6053802d03a201c40338111067200ec3b7876d0ca62c0413ac275058907362e7839f0e9d029e038844700ce04440e8818b0672056c01d88330eda1dac30486030bf60f5423c817d10a200548088b4b0802029c0a18bcb09ee308c2c98cc10af20732053c76f0eda1dac19a402d80e2111c033811103a2062c19c815b007620cc3b7876d0ed618241ea80a70a3200b423c817d10a2330400a90111696100427b8bcb02860cd64c38653131500b60e88071005a029c36f85130a321b3c2e4815b089e1124033811103161db43af83d5078e1b4c58c885d066a22841ec8323143e0e7c35d40a78a1e062c19c86af0a221b5405386d319a51b5666086d5197d1abe0c5850f0db20744038802d0b92056c22784490ebe217445086ae8db32c7c36a8b1c80e30ce4419860d0c06075c03846d58eda1da482146d3867200ec42942758c1217ec352884c80e309d4038806702b607440c588330ede1db43068603108e11cc576886b046a21ba038c3391066183430181d700ce07440c5833900761dbc3b6876b15da2bc432a827518861924323807103e6104c55d8c8c84eb019c088833907c200ec3b683d5078e0cd430c869f06462a9c7db82748c9f07440c58b75044e310a2c6c99d02262542112c993022a252a033c33907c200ec0339027031608940ad44cf80e211e2112c0551845019e033818b044a12967db815b174201545ff43db93ca28dc0b08ac287b317ec1e381aa849302e402142258da2334a033c3390c1a180c41981d100ce075e038847283a30ce4419818b199600ec36a86990589019e016806683170ce401d876f0eda191c324842b07b20f54252815b0316014c83382611739062e0eb833900760f8483c8339157a2c245468ac70c1a180c419807108e61c2c0ad876b0bf616340c5857707b632fc03382490e1a2aa20c5c339157a2c245468ac70c1a180c419807108e6056c112818b03a2112c53a8c4b05ea3192112cb090e160f3c1e3836883af1c2c19c815b10661db430185fb099e163465b85770c9e2af436a8b0918ea2a341128cc703ae1b6455b81d10da60dd236ac8331989193e3b6876f007619241ec8647067210ac1ea84a4899f20cc19c80a7198e3edc3188c56844b00ec3b6876b04490f6e4198cb70896320a1ddc74d099d0db683d83ec82b73edc0ad42c38d3e0b120adc15b104e127c44342a38a6a0c820fdc76d0ed20eea0eac1f30c910306569816113e900ee3b78769101619f401d80c1093e056e5c98051181d0306405803b0ede1da433e860d0bf6128c5f6882680771dbc3b4867f04c200ec0ad8053174900ee060880b0c1a180c385803b2042004c11a8823043d00ee7db833901821da43b7867d0c261db41ec83d5078e00ec00080091f7208540ea88dd05460c840fd813a85471dbc3b4867f04c200ec16180c1002200041b6861307b60a8c15b43db8c060f3c10b818700fd0a8e1ea80c1007600441e7861d05d907561ec8fb707aa030401d8009042a1dbc3b483390cfa1db40ea81fb8812193a0eac0c100760044000861f06da1c2c7db880b0c261db43b486090c0617ec1ea83cf078e1bc4193861d0a1a0bb427182b50b1a09d40ea857719750756419876f0ed62a9455c8ab50ca6331201dc36d0e163edc30a86130eda1da41ea83c71046075400381fb0de200ec19381d104ea0acc30e907080770ce420786130ed21db4378876f0cfe098430a80c1000e0a8c7db860307aa0f3c1e38101019a061c190807b027a00ec1ed41fb8c2a001c38581d506da208c30f8fb7101620cc1ea83c71092204419081d103ae09d406781fb031629d401686d5103121263b4876f06721c2c0ea836d1046187c33f82611016029c0fd818b00a620cc30686090c0617ec5cc844b0fd9208e060876f0ed219fc30a82170102208c003436d8c1a202c301883306d911e641988491995075640581d486db187c239418b8ed6019c574870f03150306060815b8ed22e843b7867f1f6e09841b640c18c4221b430185fb1016164c1e781891066183423c876f0ed219fc1ec83d5078e0914060815b10e240b46118b75044e)) (q (ReplayFast.packedGroup 6 0xc44150821514b227f40b08bf8839f06ec0e781bd0f0a265a0e7c1c1037a073c3c28908839f25d440e877316ca0f4c1e683d7078a0c9c493891f16be073c4ee836d05de2c8c0f3800d0f9a259c5ad4975969e002c591878506d9259e7df8fc707da036c0e44927838206fc0f9802100922c8a40ec1c1037606f40df88fb129e256c48f81ce901f203c40e491f810e1db45a647d181b2035c01d4785839e1db4267cb4d03a701445ab41cf8ee62d9400083d3038206ec1e683d7078a06fc5af81cf00922c8c0e98b4f002e2d6c0fa891f13fa259c19384cf03ce0bbc089813716a5133e0de81bf0fa21f3483d8fc707da072427582bb01cd0c9e0e081bb0f09074e0e081bf039e01245918b5f0ee60f4c1e280d5003a074c3a68621099e0c9c326870316dd133e4ba897f039e07040df804916462d7c3b980d5003a074c3a68b6500020f4c0dd83c5027202ac4be84ed01ba2dbc5b5896f099e249a055c60b0c0a02aa4bfc1bf0376256c4bf816316ad25d60e781c1037e01245918b5f0ee6035400e81d30e9a000430581bb0c0a036406b814316a604e44ba802114ba18cc282852d16d125d630583d3038218141e28931124a1414286852f124f0b44190474d838206fc52a89750042249a0e9c001037606fc177813716a60bcc17c8b6316e61a8c15a82d116dd073e5af800300020f4c0dd83cd037e276c5a781cf05de04dc5a982f305f22d8c5b986a3056a074c0cd82ec839f07cc0e081bb037e073c47d895b0e9a1e161238089012a2d323a6c77316ca0f4c1e683d7078a1d34591800d16b6079c3e887cd20f63f1c1f680dd03911d36017878503cd073e0f9877316ca000430583d303760f3430283d7078a06fc06c80d700762d6c00681cf03a62c8c54881430e9a2d4c09c852d13d318cc5b449db87a60f5c00b800b04290db600f877316ca0f4c0e081bd07ae06fc484894f004226a44ed824713ba0bbc0f4821516be005c0e981e7169e26fc3e880db06d927760df81bd129e06ec4cb8001026e271c0898b5293b706f40dd89970382276c484477380020f4c0e081bb037a0f5c0df801b001e005400c8b4f16461dcc4848997129e050c0108b53135204dc10a81e913b702544f489b68ee7003c00a8b23078a0f5c1e983cd00362d6c3b981f303ea276c5af4773801e00545918019169e006c00083d3038206ec1e683d7037e27740a180d716a604dc3b982e3124a283c528821503d2025453e89e981122d323b9c001037e06ec00a8b53026e1dcc18a863116e52776007801500360f4c0e081bb07ae06fc47d896712b60854043874f1699276e00a801b0032078400180010c16276c30f864d03de27744f4831306f21e824f4cb4f078a0f5c1e983cd16b606fc1718b63058225ba4eecb4f00020f4c0e083cd0286035c010877305c624924edcb4f07a60f340df89670286035c3b982e314a101761e981bb037a0f341eb83c500ba006c00a8b5b042a2c8c5af81f5135227f40af8b5680bb0f4c0dd81bd079a0f5c1e28b6718922ce40098c2d042a07d44d489fd02be301202dc1c1037a016c02e8908939b0d1419e81ee9367004c12181de935f0b3c04249ad8af6135248bc42b081923f648b811311f9269e02380410aaa131c0e84993851a0a0404c498d85020a141e7498b84f612d407748bf8c2e185436186c907120d140c54541867a0d1445f453d8a8217dc29e498987ca0f842aa8536930f185c001861505ba1b141c681de930b0f841f184b9094525de2bd84d292a3156c2a9840e8483184c15381de847f08fc120818a929713444a1cfdf07d9250624d8440862f0c5c0f8493f8a2e1342494c1ef07520cf401649238c5a07720d6c3b30bc606b2478c5af0959237611a88dc91df08dc313867091cf18ac07b48dd843a087c19a887a912316e444848d5846a08dc23e489b87620e9c110489787520e8411048958e521cb434c84c89127006c31688869123018c2568383043d1cde220801b0c5a1cdc22187f30ab6174c2d584b903a1223e220900d081a3fbc079c5d101e521fe2ee87f090f7004c11a885710f621fc0ef45498a921a2a444c2470439221e10f821d03b6077c43e837d110d21fe1be887e910f0e8c43fc281031521f60ef834503b5082e006820b03b921ee11a801310ae0d140ef48778bba06b2438c5b303a111ee29a813a88ef11ec300847690df0e0403c486d882e0faa435c143005d206612c881901512166110837f0439214e12d821c81f703ec428c20503d903ce2aa80f2909311d43384847847620ce1b0821e904f08f41f4807f00fa0e0400881868843118c21081d09047088440cc1ed043a0e84408c33f0f3d202e1d087d5844208743cfc28706fe062a3b9cb5f06222d4a3b7cbfd02ee2eba188c1bb037e0c423b6c1c103761d3a3b5c017037a06fc06490168ed31b641f7475f86ce16423a7c25901291d3628184f50a091b7e36a8b8700a2300236ccfdf09a51b5613081c103760252369c019020d1abe35484e28cd716e4253464f84b607c2308c5dd035118362ec81d08c131d543784603874a175c0d5429185120a422fdc6a70569172605c800907ee01ec1c581868b070314141821c8a271ba43d045118aa6135c29d44cf819e14bc35084e2875b176c1d686ef095d1296110821d06fe0a24122406588ca1102031c38d0cd6) (ReplayFast.packedGroup 6 0x104c287894a85db032406685e103560efc1e083ab074a0bb415949fd80aa014c6b749fb86be087a4fcc797095d04d609a89f78bba06aa4f4c289018927761308220938f103c25c8fee89b715642af84da936f1a5c412480f901e101a4d4c443096e40324c1c0e502d20a724c0c4ed12ff0fb440b88410fd925f62f184ae92f30974127818a92eb0b044b7c1cb053a088c4b3c351043d24ce1d081df10222a4a3f6c4ed09a51a262958fee876f0f7c1db435d89a63ff438b4075872a0d74344819c80b718142fe80750996163c499805b038206f4041897480b725bc4b38403126610fc30585fd038206f43078605099e01ec004843500b61fb42018417164e014441349758936133a4b7c49b1265259e499849b1266259c4b5c4931719259e499805109263022151c3d303760f140df8137054604e202dc05b00b9256e28c8fda926724cc30285fd00ea132c1f187970b21253e5cf80511839247e287813883a7012c0e944cf923e133a49ccca10c62313249bc6330c5e317249ac63318b124ce47d8b9b00a23062498c31d026d0dde28b82f31fb501d63e880750e6a0dda03ac075123f01340258b7e80eb01d426748fb838206ec04b437780ea07040dd88fb00a201341bb8b4c91f701d40e081bb16ae30240258b7f0e9e23ea02dc1c1037a016c497805913bd0dde3a78376864f07040dd83268e6b07040dd8495012d01d63e883e300ea002439a90290fa21cd42c581bd038201d4004807904461b5427381bf0dbe247c0288b8117460d643a082bb05822ddc0658104923f06f40e08075001201e411184e7037e2fe448f81c703e6010248fc931038206f403a800900f6111c0df87c920f60fac209804280eb01d439ac6d5124d0db63188c5280eb24c448f86d50fa217f41e2858b00ea01442498fef0a5612bc5cf868504b618c45c140758fa2162c498891f06da305403a849317fa07040de84e716622fe41f185fd079a0f1422084470e6a088c10f83690d523fbc20686190a5612bc31b867c8e6b17f41e289090f22104c3e2840b0b3614ac32e84af0e6901d63e88931123e24cc03a88529267124c220407587c610fc03a49318daa1f440e081bd0106182c2fe860f0c0a1fb63f680511809249e5ca892580a2304248fc6d5123e182c3e881c1037a020c307843506da139c02b892500a22e045cb8b27082e017403d8079088e088c1f58abb102a07cc2cd865d0d0e192c30e8b9a924b182c0e081bd0106183c21a805717f23054413805d00f601e4223822307d62aec40a81f30b361974343864b0c3a306248fcb8d00a2302248acc97082e24260fa8aba91f718cc5fe48279812105c59847418e820a723e8c6d50fa22e440288c0c8fa301540298b7e8f9b105c02e47b384c202523d8c2c105391eb659681f517a10fee0dd81bf019e0fea3b9cbfd0d8318cc60446bf8e061b121bbc9e916bd0d6e6298633192d07a63db87ac839f182c2fe860f0c0a1fb42768b94815730243178c1c80bb182c0e081bb037a18140df80010ee6073c009801100ba242447d891503d2036406b8931124a143435c86bf0d8224dc49c833b0aa20dec2d4835b015624d40b1817f0db61ec21adc1c1037624540df88fb037a242409c8933022a2f445ee87d103e619320f4c1bd0376073c00881c100ba24543d9890880bb00040e780130022002402e835b0f9a2ca401083d3037606f41eb81bf132e26a410a837703d204dc4e38113174d0dde0de81bb132e070404a8377136d1f360e7801100120174594835b00420f4c00983d703761ecc4fe8215038206ec3e687fd8e9e2dda3e6c05117551ece0af8baa86b706ec0de81bf129e256c0af835a86ef02245bb436d83821814236882686b7073c008805d17550c9e24d809680bb073c00487730c1617f40e081bb0c1e18140df832712b6021c1ad805d0e9e1fb21adc1bf03760c9c4ad81bd129e073c0af801317f206fc0dd832712b606f44a781cf02be002459881bf03760c9c4ad81bd129e057c04381c116fe0d6c1b683ed102615fc01781f50e9e2ff21b6c1c1037606fc193895b037a253c0af808716fe025404b85a306da05fc1bb821712d50db60df87b30efa00c433c898086b706fc0dd895b037a253c0e78011002600041e983cd12f20e541b7836d09d6168c06e84ed02fe30644b78c110f5a1a6c17186af0f6e1ff414a82b9033a0d6c2e7870b075a260a1b6c60b0c0a06fc4be83ed103617c407182bb058241346004327800206fc0dd836d0ee6073c0048b3902862f7409b802100260044193860b0bfa0f4c0e083cd0c1e181402e831118c60b8c1608a0f14a2021c0f480950fd90db60e7800100260044004836d0042247c59a81c10376249c3e6491f8002073c009801100120db4010891f124f0144598491f838206ec59380970c66127c59e481d8c3a1c0c32647cd8e9e2c9a1b6c32707a606ec0de83d7037e1f444cb89a9042a0db40f48137138e044c04383b916f51e1634e82b486db06f40dd8997064e0f4c0e083cd012a26dc0448b2702862dec1888b8705c60b044df432787a607040dd81bd07ae06fc599814300422f4409b8327132e26a410a81e9012a0db44db4327837e06ec599814317a204dc01083d303820f5c06b832714a2283c10a81e9012a29f41b6c08917010c9e0df81bb026e0f4c1e683d705c6))) (q (q (ReplayFast.packedGroup 6 0x6c42f384a9096626644cb86750cf218fc081898f13460e5c137833b0f7d00c601081bb037a00c40b38994814f1aec3bf889e80e30f343028894806305b4010c1bb037a01c45158031159e00841cf839d020619dc53f4021837a01c44ea81bb1456235c0188acf006e03041bd85a9037e25ec0108ad10aa20cec05781c1125a019c0d880a70206173c35d88a11146217420d84a904de2b2433c8a7e814f070449681bb145606c433b867514fe2b2413785cd0952109201bc3cd0c0a113a018c1bf00e225ec0108ad10aa20cec05788d7037a27540e0892d037628ac0d883cd0c0a00dc06084ad09921a64053803106e62a3c35e8618814f235c0dd8a2b037a0e7c0538102806302dc25a827b084a0ef40bc817b006a30bc018818f028902de13d80b6806f09ec2a8833b06f600dc05bc199032e064c1de8035185e0bfa01bc37b0b5212d413d8551067610942b98195032203fc0188177006d0086057807111ae06fc4bd81bd13aa070449681bb1456019c30583d303620f3430280ef00420cdc197833314b62a6c5478641016a2b3c08184b50b9e02dc26484b10c8a03043678ac10b52153c0e640b7837e25ec0de89d5037628ac0d886b90d6a2b2c06085a30a961522057c07111ae06ec5158067037a0f34302876316421124060402180e20d5c077824b037e25ec0de89d5038224b40dd8a2b00ce06c41e6860507ae0ef48278fd1006a30bc0579087088a2b041a98a5b004204ac56582b30992030431f85a901d607f456781c3096a195405b8a6900ae09121a9c07106ae03bc125835286af235c0dd8a2b037a0e7c1cc8103016a2a6a077c1bd00e227540dd8a2b079a18141b9837b151e03bc0604353837e25ec0de89d5038224b40d883bd015e191456040af985e00d42a780ae85671acc06085a90d15092e0e0892d04ee09ec52d8641159d052630585fd07a60f1437289f9096103be35a84c8816b182c2fe83c50dce27e43d040af804612cc0a48177016d01c60b281bd00e227d40de8605079a12b426488b10f2d029e2fe83c5033627e2038c1bb037a267c1ca81c1121a03bc397837100e227cc19d8551014e1ca4057826f04f626e433b89f0815f1cbc394833b0ec606f40e0890d0376267c0d8841b083a20e443a83f10da220244f886750cee27ac4dc85cd0116121c319824a814f06f40dd80670bfa0f1405384af020606ec0de899f0b9e1aec36d889c814f1d8c0de81c1121a019c0dd81b10d9e1b3443c88851132106c137827b137227c433b868d020501c639780ef00e21ca40338cc9037a070448681bb014e27c4329865507b626c40578b49004600844f08645135502be0e0860f0c0a06fc057864508623fa402040af83820f341eb81bf0092010c1078a22814f06f40e0890d037e190431f89ab009200845a440718e5e182c2fe83d3078a01c425784b10d321caa038c1bb037a267c0778067037e1b9c37289cb027a044c3aa8bf480cf17f40dd81bd078a06fc3858067095e029c37086e70dca04f403880af06b203bc1598161116227bc4e5811901690ace0dd81bf027a22e450e8a3f022e02d65ec82b317de1adc30c40af837606fc09e8a2b159a2a6c08c870317dd01c638585fd078a12bc3678605079a12b40dd81b1037e15ac2bd8575016a0d4c0388763015e058c1ab84df1452151c2a685a10a3902be3b181bb037e04f40e081b1037a265448389c513a6044c19783990a8e14745f5884f1fe21ccc3d4841d0a8a02bc0a340b5837606f42b740a780ce18141e6870b095a06ec0de80a7016a15be0b781690e22269205ac70b0bfa0f1425786cf038206f42b780b506ae058c48384b50952275c33a89d0816b02d41a9456f837606f4517816313b101c60dd81bd00e10d5e0e081bb122612d42548a2d0cea289a1a9c1bb037a06fc4a6816312b102d62ba856b036202d217fc03102ee0512053c70b0bfa0f1403384af0d9e18141e684ad037606f4053835906a60d5c2b782ff13e6058452142ff81de1b3c0e081b1037a1d9419d85510d9a21e444088851f9a299420d8731016a1d840b085cd0b96064c48689eb13de0bfc137867b0dde26d23b0c1c1037624644c5826f148219dc5034731838206ec36881611232262c2548a410cea28ea368c1c1037a24344c584a913e219d44f5456f8c0a0f3438584ad037606f42b788b113ea1cc40cd8cc28adf05842d48a4481df06ec0de81bf12ba05844a940b58eca0cec2a888630d99029e0e081bb036206f40df8a2b125a2b4c4ea897b15a21d8c2d4833b0aa21b34440888314ca262c567867515921734254885c80cf18141e6870b095a07040dd81b1037a06fc0818761014e2864515892d15a627544bd85cf0b5203bc13d827704de2b3c52d80670c82190c33c8ad115822b242a880230966022c2b780b50efa05dc05840ef837a275430283cd0e1612b456985a906f606ec51585cf073e06fc4bd81c1125a1d840d880ef0836228c3a98a1f159e1b44568863f158212cc2a78424943f06c420d88750382262c49640ef837628ac2e781bf12f60704496876103620cdc19d8a5b15a2190456784b50c8a03bc56088730a9e2172053c1bb037a1c4c38780a6943306ec0de870d00e301c45184a0f838206f41e683d7048a005403d4451981a2d5c2288c1481bb03741f74a0384fe0912500c40d1fde) (ReplayFast.packedGroup 6 0x134420283ec8a23096c428402f83ea00ba285c5ab0b66110a284c011203513266cb80551ae112d63188d9c8967122c23084408963088c44444878b56074223cc41301b51146215840e889f107c6e180551afd11261118967053110ee83d884307de10ec269444583c60a6a212c50b0bfe1422210c6130cfa18d4379439f8eaa0e7a20fc41f1b762e6c1aa438d97060e3220fc6331b39106e20b81f500750fc6111874687b708e441943d588d607421e3c59100410ef61ac857b10d10e7e2c583c7009211ac392410d820a406408643978882403422385650ed10e562cd8814872313b46b1436f8aca0dba1c6c3551b290dc62498a0086df111c2214357845e094410e43558926223a1a9c3e30ff502de1a880b6867318ac4994337874621ea197c41f08410c464f4858285ff208c0f8424980120922075c55101d50ace31480190a02412a13dc6a910050906000824084df20641dc42538ba21442125c0cd0621091e34f86088453096c34240ef819a03ba09ac3ab026907f631389b2839b0ecc4be41b18aae144a0ccc6250671065e06886ae832b0d3423c40638b72018a0aec56102b9064e31687f281f316f407c419187c618620bdc34902b105e61c685b509590526347864882570d7c4bc410f8b2e17d42ca410384a607c207fc31d03e103be3518315056903b634e86c881d70cec36640db8a6a103a053c2370435026e0b089c2811b06ec0df80010271022e30d868f0c8d01fe3188c1c80430884130802107d2133a038c68f0cfd019e24d900c809311b422140378c1e18141f183df08e500c6602860b0c1e209c21a805c8043012404d81bd004201c401b81c1079a1814111807f16ae019c02f89e5139e00c43858711095a279a018c031013606f40108071006e0704111807f16ae019c02f89e50b8e273c60a8229079a18146108075112a022c10d867b13c5019e010809b038201c401b892b1276019c0e083cd0c0a1c2c38884ad1279019e0de802100e200dc04d81c1114e3054111807f16ae089c5fc8067079a18140534049837a00840388c0d038201245fc84e7011902de06d8ae90e262bd2053cc210e561bfc2644049804230640e1809b00ce0084038803700921cac61080a7180a283c5378a730e22299a053c02100ce01243958c21013630540388c0d006e029c05b866101b7295c386870f158502de0108c1500e2303401b80670092029c32e86870e5617f41e284af016e1f2483d83eb0826030630e87030c8d02de0e381f3015d02d612d81ec815f18743818648814f2194433907b0eee1e740e584eb057618743654049813606f40108c1500e2303401b81c1079a18140df872f095a1984432886720f61ddc39c8c050f3a0fac0e381cb09d6104c0f982bb0092039c5988bab004a0374485409b8c0a01c43078473014e18a41ef861900cf00840338697183102360278b5680cf008460e802100cd01c6110900d0042124c12d8772806f303460a81c1037a111c228844b00fe139c5078c048063008401880370eaa3074033c22104b618c45fe403780e200c60dd80211842305401b8c190062194c2fe860f0c0a0f14033809b145622d45128a050e1a0234519409b8bfa06ec3078605078a1c4438788b9146e281c523808d895e19ec34b86190c5240342394067848e088201bc1bb0042308430283cd095a00c403385fd07a60f5c1e28a4514621c4c1b78a4f095e00dc046839307220d545048a21180219ec37780ed201a1f4c2bb8c0c811b06ec0e080b7123500de0df81bb12c222f4197833b144202d45264031804206ec0e083cd0c0a00c42568c21011a026c5228a3112361c4c52786770cea00dc0578a08813706ec0188021184217f41e28c19018228ac45a870d013628ca060c5fd03760f14388870f1172291c04dc19b095d02365168a410e222922018c071011a019c01081bb037a0f3430281bf006200dc4af88bb1492036c2644037837619d445b8037147900c63978030811b019c01080c100e211fc0e081bb01d619dc04d8b7f01de246c0468a0881df07040dd83cd0c0a1324077808d114a00da077c8b30f2d02be04d80ae81d718141e681bb1492132445d81bf12be06f406dc0eb021e285c07380d717550306397872b0d32029e0108c1880cf06f40dd802100ce029c4d240af811a2dfa053c605079a13240de81bb115e06fc4a280eb021e26444cd80e701b62eaa033c1bb037a267c4ca80210e5e1c4461080318e561a6460c4021838206ec0de8067004200c40b78169120202bc4d0827b096a03040778103072e029a077c0c1037a0084018816f038206ec0b48901015e268425a8767115e06c41e6860501de262c439885d0b3a16644d2899b021e1322077c1bd037622bc0df89450a8e15444ce8149134503060de8021006205a40b781bb115e0f3430280c106e20dac4d28991099203ae35e83d4818300c4010816f02d206ec0de85c50206170c4cc867b131e0e4c0df8945115e17044ce814913460cec0e08901015e268405bc4b504f606c440440af804200c40b4816f037606f405785c50b86040c33a8998815f0084018816f02d202dc05781bb037a22bc01b89a506e216743b180670362152205bc1bb037e06f44a2854f0aa2265c31f89a2815f00c40dd802102de05a40de88af006e26941b88763038224040df894500ce)) (q (ReplayFast.packedGroup 6 0x18746fa45c589da14742e248bb8c3a3e9a45bc61d1d9922d630e8e2691670d444ee48af80a234aa44fc89f018e0334708489f9cc203246ef4883913e031c44148a78c3a3782452c61d1c8922866f880c71c81227e30e8e76913317840d5488d9afa1e2474c48898c36187476b48858c3a3b4a441c61d1c5522066f880c91d4d21ee3198de690f337c40688de890eb35fc3c48e9a90e717b47e9477989da1de2436c89706860c7a433ce910f1235d2432c4ed1c5d20667e4829c824720640918633009a18745b782ff1a75218e69d87891a2d2186177864e903318cc30e8c191031144e276851d0a8e206c28987ec90bb301417f8e9090b713b428e840490330bfc74d439f84b6165410e81ed050e0912091c1230c3a0e7a3d0c0511cf90a6616081cb1f920a621cfc85d0f4218bc1cf885a8f431c6c3d0849b04c201bc04c439f81a2184c3048819073e333242ec0010d6e182410e82610e36216e31980511d351ace06486090d6606fc30281bd0c16203e28180e68247203c0918051182218243198e96909f0b040e4468d8e5e1a32413c6331d21208e3e487eb12dd2066304825b0b2a0f1436b446b800211ac22185b1010114763bb851c901f1c6c390871b0f42126c130846b201a02742eb85908e43126c4ee8261201a1c8434247af8c66393a2a6c2c10a991e6630e8c868c731fac3e489748c13182412d87988c1b1ebc80641238c1a1e8438d863308ce048c30e8f27093618e23c6c78d0fc9183609186330c5e014430f8e91180a183475c4779901e03243bc480f9bc203347094809817201e2091c62102451fce71a80c71bc9048e20181230c3a1fca401c0511d111fee72280c71be91fce319862f00a23a6c60c860d1db91f4e6f980c71c851f2e0a080e28247187409147898eda09ba091c7a10e36048c3c447bf8eee1a0c4b74789893618e48068565088e18cc3948e0719e6031c4368e57102e145c3c447af93ba0984301809c8c73099c31c878a8f43250438d4779818e398a398c0430082104c0f98aba8b9320f47ed879b09b705ac0904155863a07ba03bc00100fa01ec1c580768247048c22789410172031c3bc8731201a06fc0aa87a087ab13b41608b4082470aa422786130172172409180d30e6206fc3bc900d0932136c1ea4779887e1de23d4c6831119048e05c85c90e6206fc0918151012e1e8624c83d48e63000442d45c98172000422187a10b910aa638d82ed0c3a0aa47c780551d850e5e77f80551d010bb638d82a905da18741cb45f784461dca176c0c9019a1c6c15482ed02f6187406680c90bee1cc42fb80cd00aa39123d1c4ed07d91cc63d487310c3e152c3df47318c3e186c3d145f7819a39cc0648e271a06152c30f8f7c8a97105c27683f38a960fb20bdc7310bea17e42fb85c902f60fcc30d847282f702e4000817a85db187417682a9072f03447d380d100aa3b4a189c367043d0bb630d861d08fe0aa430982ed072e187c06680c90f461ebc1898e3b00aa399a189c4170626377402a8dd4862713b440785150c660c4c02a8bcd04de38da189ce750626394a3d7c7af1efa1efe02a8eb68f5f145c20b880f09da389c3d4c0551be91e8e3d18ce300aa33823d1c7a319f2015467247a38a2e1e8c6748cdd0f96339a3d1c0551a051dfe1cb85e103560e94049822082f709240bd8044872f02e43d942a981a20e5c15487338c3a3e5a154c39701a2184c24d900d08821ccc23586cd0b22175c2ea83ff012e01bc10f82a90df20344317877e8f4316c403d477f8c663d121cbc61d072d1de605c87310bae025a399c4410e6640323b2c4ed1c3d0e5e30f83971eea0e5c0648e1f0e4b13b43924397872e1d92399c5890e651dce130821c8ecb187c319862f1e4e0c4c7c2476182ce0392399c0cd0e650e5e06486330c5e126c1cb84ed1c620c4c703473386ce401412e821f035601bc04b473181723eec04b872b875e06aa394c4ed072d1c9624d839686270c4c1dc471b8c3a113a03bc18700ee16c42214713847227ea388c71b0de51c3e2fa85ff0a711c2e03c807d0b76061a2cec5d30ffd06c648b820503da07bc0d8859c8dcf41ec42186e58f5e0fb2370c50f08a11b6e309836305721b461d482208d9b403422085d10df51af603c877901011aee000842b008d1ae61728387020d1ade0de81c100f11ace2ca86b28d6b08040c546b3939a0b92357c93f082e250a0c2c185020d1a360e586610b361f12343c0d1019605f233acfd909a119ce1d4802c8cab18cc6de463587621bca306c22b0c13165412d835703e20884230c3a103150f5623083d48a4308140f7416f872237220b4c6130a41026e304809b132205a450a409b82de026a304c9bd151e058c50645e78e3a179a290c52112a2138a2f3c383094d172e80689a90c19171e14d811701c5171640d83ec8b872a24505811512d906a62eb81a88b831704509811312e1170608c811712ad06be1d781ae8b4706fc0de81048b43358c1608dac8b3b10243d145998392165e43087c68b2b096c42c444f889e162e5cd82fe8b072e7c3178b8c8aeb1d2437945498eee1a0c2a442ff84b60bfa2b9c413128515be33c86728ad7061428145618446214a2a6c7c90fd615262a481c88a97205c420893e8a9307cc3ec829a8a8f20ec4228fc70a3b1a0c4ba451386de0fba202c8451036) (q (ReplayFast.packedGroup 6 0x3246ea41018202033409a813d11490406080897b027b221402a805113e6264207fc3d9027a024c07f49cb8a6a10424c8c0cd020204c46d348bb8eee218a442c13500aa0144442888f1175221630e8d6c9107014c6b9471b9cbe034473841019106221438d8001020222f2442c1350e362292441c88313ce1c6c09a8885019e2292441c90d0e37015438d47f18fe203fa09ec31d0a6a04f406d471b93221c6c09a8883092640342068fef08821594209850f088e229e26a8fdf07d5220e44180cb019e229a4c8c71b026a187449e495d9c02031c7294131893e09842088131013922ee4ce8d6a906708cc41947f1863a14d406d84910fe204f60f7815d02791c6e4f9871b1176279c483486389da1b9238dc135019e18747398bef06a904d6310813489a718346dd41358e3604d40178e8100aa00bc09a871b1d0204442698efe8e371c6c310813502220154029899d1add1c6e09a86211322241a293c11113410aa66bd80d11ae5099e61a82fe826b0aa402a8267026a034444242a98552099c09a886301a222ec068888f0a4d0aa61338135052a0344431871b038600bc154888d809a351a38dc02f1d7e1c6c6bd486380a2218c09a80d1052a099c608805313d5218e09a80d104ce00bc0288ebe8e37223c4ae460998020bfc747458b8c363e5214cc9f31285038e0a180e2826b0a6409a858b0c121c6c447861d0f8701547b2471b8c3a36b2304c2991395162e0288134853304d4446858b0532014402a8111133a27cc30e8dc28533014438d82f30532032c01789b08b171f0c09a886300a204442c5899d1b36188c6ce458b8f8604d402881c30f121824311858a93c3186c4f047c3826a218c02889f70f8604444ce80551b2d1f0e3e189f793e6218a4fac44707d527ce1aa849313e3016c80647c38ca2070c3e14863826a014443149d78c36275a4f7c4931fdd223609a8267111a015445d45278c3a372209ac13513e225ec444802f13660bcc293844b00a6032c45e89ef05820a6c3f5907b07d6104c3a549f184ce22124f7c61d1afd04d609a861d1d3504d6293802f0c3a3b0c029813493d70d544ae49e7934618e22a6c9a30a9918265cb86091b3527960e889e38a6212747f749e18c3a37324ecc1bf079a06f41e982e501cd275e30e8f9c93ab013468943bb877610f24e9c99d1af127460268d44939f3b0c4e6c0511b75272e01789c58c3a3d6a4e1c0b900f526f602a8ea2836306c422849b99eaa01443068da4936b127c5004135826a35fa133c267136a0444029861d00aa26746bf49b584ce00bc02a89b38c3a3b0a4d8c61d1c3d26ae30e8d628b8f1d141f7881b0be21a0c2e349a980a23622447c4950e6a223a4d2c49306aa1104302860f037a0704273847c8dcb211440d86e4934713b437349a181aa034a4cfc49b1b0d227e249872889a718340288d8686df0fbc1b784d284cf227c29341358822099c1dc849f026a02723e1c3e700020e7e30487c3073d227e44f802f133604444ce861d0d65267624f89dd0822098404e83a513ed266e30e8f8e932300bc43a861d18720d5243ac61d1e09218e01788630f1221d244fc4cb111b0444446849306aa40342208fef081a17f430586fb0a7618dc801488d82221834017805110eb18746dd460d89361832431c61d1e61149e45b861d005e3b0c60c8354885310a4293840e805f18840174449889203440648e2488933d840658e0e85db227c0688874824726446f4402f90c600bc02a863300a6186c446402f824600bc431899b0892100c026861b05da354a224c1230891266e30d8f629333397c0678f60932b397c0638e0e9323031c71c498f9f76025411085e113170e940d54875913e033c0658dd885db0144176486390ea218a4bec0cb1bd125ee30e8eaa90eb014c02a887492e33a940648dee92bb2574764496f8c3a3cea4aec0d11d49218e32881230c6625bc4ae8403009a0144176861d10c525764ae8e9492df18cc017812318d6182478c496d9d0a033c71a496786ca08824b0c961019e031c70149619caa032c6eb495f9c6e031c6f349598f1a0a7a433cde701963a5a017c95900aa2564319802f00a6187c433495d981a18224acc61f005e048c759802f024618cc0288f230f1236ca4a9cf231d661e240288db28c1318241cf49519e12033c72549078c42241a486c6211219246e76480cf1c7d051e0758c5b028d228630d891a8b8b171406588a0929b253406580c71ce1253671280cf1bb9250e6f780cb1d9121be437870a927b39cc0638e26927737bc0638e3e92673b440658df2925b0984402492b9da2033c721491b8c3a3d222e2c8a1019e3752017c02f0b8a1dfe02a88888bcb37ec0638e4a8b8b048c0bd44498c363b2a0bdc61b0c3a3eaa017c77f00aa1884017861d02461944319839f1e7500be3bf81230c3a241c2e28fa7019e032c7398e270582246c79d82f3089217940288dc302f600bc681491b8246244e3c486b380a2370a2e2c123120e18743bf83e70d66389c27685c50c720b0420984170bda014468180e31226113a359c4cb0246187431986b31e7500be20b8143005d05ee091817a853327741308351043a088c14c491382820922486c61d1d11242e1308684920f1874785477f824622dc029887482f71dfc0bd44498f921fac22481ca90eb18cc30e8874917b) (ReplayFast.packedGroup 6 0x1e9c74f832385fe0c8c327493b905a1b3c4af8a3f12760d5424983c50bfa12bc1144a3f8f4e0bfc5e480c717e920b6080882d147e20a4265868b0262281a345c0050236031c3454a3f905a28fc41680530262360251fc9f31d9d20b608080050c321a5c416882913e628a2453c0511b4120b608080050c321a5c34f8edf0f4e27cc76647a78aee1e9a414c5790f4f112c453847f087a20a44168fbf10820fac3d384d4914f10347f784130a1e229a346c2bb0d1903fe06380fe9477317451d4a3d947a03340648de2947b38540638e649477237469e4a379e3e03247044a339c12031c72c4a319c8e03347564a2f9e3e033472c4a2d9c8e031c6fb4a258192379a510cdf701923ab2500c111023501d64f9807493a71c0c37942db84660b6a451c04b1a450e7e02a8e3680eb01d440a839e9107228c0638be505fd205640a8882932b013c69146758a3219d41944883940a220a451cbbb05fd220e080800113d604c469b804b1b2d21361b48020902b2814409c101000227ac09887db80a6013c685475199620bfa2f2c04b1a6d0e7e03a865100020f9c2f2839f1cf9179602a807518660bfc77242fb8d2e196a03ac5e505f601d2345cbc506a9067e3a9819f04da228a32ec4ed14010eee72480cd1d5d0bee32883e713490656002811b89260d547f786190d9a17f4305884c80eb17940ca807505f6046c49d83bb018e18c46fb83d9093e014c6ad43bb80ea0bec7228631000a066c723411b89da1974225875100a6205440b882b10820eec2bb8a010c62046c24f8d828cbb13b408080011402127c6bc804b13d634a22b9cea5019a38fa17dc0750bca065402a82fb0ae6031c3188e29144e24f232dc7030d9115ce080800113d601346904479932a03340648ddc85f713b402a8a0105f611e427686310cb603347b38f6901b615cc4bb465b893e01446b5447985f601540808631000a0e4e1c980cd204e3d9a1c9d0271ce90bee2768a0100aa0354265829501a6014451082fb12ee20ec3188fbf016e11e41f642fb893e371a05bc49f1b8901d605b81950bca044451289d300ea18c42658101000a04c430c82fb0192220a17dcdf70d46034a05bc5e5032a044451289d30c620bcc08d8295089607842658651020200041f3810f016e0c9477089eb0aee11dc55240b78996043c22586510202001400083e7026227ac30c84770d2e0e4c2bb82fb154a0d44375821f016e08cc22b439380a6360a138c23509e9046e0808005204e307446e81311a5e012c6c0407593a6112c080800509da1d440298813102a206c40b879b0f9e20ac2cd868310820eec2bb85670ada2804318807514562214803849f1b5d01d6276810100020bcc2e3829f05760afc15e81dd03be01d40f982230236079c330865d0cb606dc1c9868b04e21f6a515c1311b05289e002819a93a70444080800113d6274c0258d28944b17940ca8a2500aa289c514c1310d65289e08881e10996040400286190d3a1a5c069832509ea08d4511865107ce11dc265810f05e618c47d98d570af611545524a258bca288602a8a20944718c47b34a21820200148138631195a237450fc04d1aad25b611a81de8bcb06542f284cb12da27de24989ef8d9a3fba4b6c1010bca001430c869f0c6230f41aa45e592da27bc2f280550fe527be4fb89ee85f70a7c7ed87eb0a1e20bc17d8fee93ef25b450f805513ed287e0ca810100aa0bcc00286311e1a409c787857b06b20a7c7ed87e70a1e222c38c8f0b0e92287634b87030de127de6fd80c91de525b64f9896d13df3a0c02981311add25b64f9819509da0154500849f1351250e33c864a832b27cc4b68194848301542244195848227dc4a8894281d3083c21580e9032a1aea4b6c9f7054d03a6107808501d21aea153c05500a204c46e0424193e609044fb82a71237246c4a8c053026235ea153c2a713ee040402a8ca311ba01346a842a7848225444b6424193ee27bc4f98101000a00042939007021e18641538241055e0774119822d04420084106825f0315286608880d2855304c402982a8942f1c0c0ef81798d9205e4362473d8d921b1439e850493df27dc4f78f0900a604c46c54195832a193250ac0511ac127de08089f7138b00144e24323878a0f4c1914a0f9d4a014c4ce82a893f318c472349f7820227e400289f7141e281450a863120f23a6a50ac101000a41e476e4a139d9e18c474a4a0f820227e400290791d1128267f789fb893e01446d3495180aa25424fcc9f713f2282402a8631140a033c4ce89fa941301545044a0d893e245a504c0cf133a281e0288dc4940b07fc05a49fb80a2365a4fcc101000a186434d80551e1527de080800512531a8430c47a58f4a07fc0ee892903b527be61a835493d7237411a86b68fe3014c6cc41318262267207fc0ff0fe20f62099c1330c9d271630c84e113dd26460808885800a409a09ace4705e63a72080c02f020204d444280c7136125ee23f84470881208e41180c7019e3872411ce6b0196376a3b0c0cd1c7904f671e80cf1d7d04d609a8761019a00bc080813c8ec3040401789c5020200bc442897b13ad151e41185470bda1d843f6497b819e25ec4c88101005e1474289881b0ea2266a4c8c101005e1cca4bdc02f020221d63108874914b015477f4885820204d4017813d8c3a39b2091c123019a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x153409981950202001440a82f70a3204c4416905710ca028c4534865826604c44f98e951093014c6b8482d9d3620a60288d9c902b3a7409880511b3d153609981310a9a01444af465d8f7e1b922a6cd5d018e35a2099c6bb0ff613b4099854d0cba0eee1ac8977108a1a0c1dd454d8a9a1aec5fc82fe82671aec0ca8101000a186434c88150a9a04cc44f8828826713b414a85790fda20ec7df83ed082604cc207482998660bfa40ac54d1d111fee14a81950ff5204e73d80c71c611fee080832305fe096c2ca80c7078a08845e087dd06d11fce17b851914711f7600290568fa71a6481146bb8d760a5408083e703220d5424989a5078a0f348068237043e1c8c1b446bb902a065435d87d30c62040465682ec8fa701d43188fac8dd7050c08f46bb80aa0654502881300ea18c43758ed8824f0d644bb8fd91f9503a60748451041e049c35d46eb8d1e04041f3800105da08dc37547a780021f723a2c3c5079a0da410f46eb8c0a183c35b88488a930b042a445058d2e1412343c23710a519762a68c4105fd195e17985c785820a6c341886289c3182c302850313b1112617684e10c0a16421ddc861053d06560ca81110202001408d84490775138617683c500020bb416d884c8893040400286190d2e0f6602a8a288777040400281950222046c08080050c321a5c1b7c131053335fc0298ecc832b0dbc0ca83d90532040400286190d2e124c02a8fa686df0a6403a8005125626dc769429986de040400286190d3e1a5c2248195018e0f641dd83c709260a621ddc4e1111e279c1dd44e1852a070c0be83e7084a043c71982c109da218c54a85f10d06260a224c101000a186434b836f13ce1fea1e3c2c109da0ef21b7c075020200141b786190d2e3ed40808cb905da3c4a1b7c19501b6104c1ec8101000a186434f869709260dba1ddc0511acd0dbe063807506de0eec1e3844909da0ef415d804d00aa35540fe8f0a8893040402a8bbb05da37ea1e3c10100aa3c3c65882ec877701d4063836f02020f1c22483bb1d0630341764449818e04043f98bab05d90f1e0808e8d18420bb21b7c86506de01547d5436f9d963b6c1b787d2877713b41b7c57712fd0bb60008237110d065614a8101000a065406980d50c321a5c08d829980aa24f20cac101000a186434b829513421fea09ac3c50c0a0f341b483c681cb15e479f4075820203944e2819500ea0394080800502360d5424980cd0cba31ba072c2ed00ea0a6406881351e32288c14c82ed01a201d4072852b14110bb617681350532001408086190d461a7479d86311f5d0bb614c807501ca06547b089fb0cb90a6602a80e4826b01d4072810107760bfc066805518d501d609a8005020201d406780e5133a271430c86a10d36015450382418c623cea09ac10100ea033c1dd40ff89da0dba03ac9f301fe0a6403a80e500aa3ea43188f3680eb03fc0ca80d501ca0a540698101000a036c02a8413204e01d407b8fa680eb01d40ca82c101ca13b4431803b077a1a0c2228f3e81ff0a5408080ff01ca090417f80551945039608080e5138a0bb2072c0e501a2033c2658a0f01ca0344067819500ea0b0422485c7064a1bac09a874305361fac83d822300ea070c08080050c320874270869b1fde103c343867908262a2c32b83ea8dd727e471b45c7800a040449480e4826b0bdc09a444981ca033c22442ed93e60392154c2f305ee3d12072c0e505da0aa476445058e06196c36285b50a09165e2cb884e85db065406a82ed0ae7044414a80d281cb0bb42b980e50202001430c85c71d2a1bac35186311d9d1bae17680e50ae6171c74a8101000a18c476780f71ec9171e09881950202001422580530f4e1d145158519200e409c6d7457385da0444224c1010777193c16282ad0dd503960ca84ed00ea0b0412085c7088e11542258863058200042f887770d0603940e5829b02ea088c17980811a6d0bb648d8101000a0a642b987a70776401c30c86991d550a660ca886300ea14740ca424180ea15340cac1950532032c0688bb306aa065414c80cb0996090443c4299832a0404002829910520bb4088805502361122414c829020200145008a249053065414c8829026220b251fcf1901923802512c299032a20a44f98478905b01444ae40ff800a046c07f882c92bb369c0648d60853327cc0ca897100a604c414c45c5944a3a3a14ccd730192356a0cac101000a18640ca84e101960a644e2841100aa28520cac2990b8a0654153c101000a044408d82a692a30154376c0511b811bae327825b06461bb437581ed0cfe190c20742998202001430c829901961a6c6fa4299832a0a640ca8950929b3b540658df6927712547f745c5832a17144f9894c905b124c0998fee8ea31d4406580cf1bc51d4673c80c71c5917160ca80550b8904ce0998322832b20b4318893b12ba20b417b85191052028c08886cf09960a540808751022206523a8c0050c3228fc34c87511e7d28fe1918f3a92bb20b4318895c93ef381c0638e5692bb24ec4148101000a1864441895d0d32132c080800506aa046c0638bc092bb132c4fb48839106257249dc82d0c6220b43678295127628fc08883231d3528fe3fd893b8202001430c8699147e24ec4f98e949277040400286190d3220b449d81110d9e0a541914a3f905a24ec08886cf052a) (ReplayFast.packedGroup 6 0x38a22cac595000a040401a902706060ca43cb8ccd0b92080c0288dcf04b202a440583b88b931e2c2d3c0511b9d16560db8303065200d4080800520ae1652194c51705ee16940b8816d0f1a0ca22d2c5170b9213522cac6331e95116631786330f2e3d2a20ac62f0c661d721cdc633200e3c7a1bbcee3189a237469a4303806a040400290570222165215fcf311f4219d40288351015236ea15ed027055b18c47c841b7932200d20dac1b5036e0382131c62f1cb109360258d7683f3154c37a40fb8632098c0f840778aee093201ac077006a0ab415e81f901f609f215ec035055a040400286190d2e07e407d8e9a84fb18bc74e41f98c6601de091803500ee07e4749424d8db21e7203bc123006a040400286311d8a03dc7614035855a03ec03b80350c660404002862f1e9e03dc7a64077806a048c03b81f91e6901de01a8123020200143188fa501ee3e8a01ac1f9006a01dc1568101000a09343178633145e03dc78e424d8222015402886331e3218346c841f9855a03ea01ac2ad01f600d2058c51710c2028a01ac7c30e8a01dc338837706b215ec3bc84ed0fda0ef441e883f1076211415e82bf11163efc3418051009a1c6414f839b06b215ec1ae87630c5e0fb41f78303082e10542d287f90fee3f342cf8055006a20d43b885a7113a02c422c81f9049a1d4c32c86530bd209f420e477982021de23e1c74500ee19c41bb8101078e1de6002862f01ee28ca3a2c63300ed0dde1ac857b08d60ddc3a2475d94763bb23a2c11100aa0144080800501ee3cf43068d9e8ce301dc338863302023bac62c88dd009a34ea338c35900ee15ec1e387450ce11d46130849b0eba1c623a2c11106ee01540288f3b0c1a3672338c63313ed134e34b87030d8501de03b82ad024603ec2698e0d018e19c236ec6311eb919c609180551371134e0918101000a134c0638dff0c62388407b8e1e89a7048c080800509a603dc3384679994223746a6467186b215ec33c846b0ce119e61aa860d08f1165609184d380aa01442698f8e81f7193c2ca825b01f60882338c6311ca10fc612c885907e111ae17b895a87e302a41dc80fb87420da203bc671055a01dc091800507e23e740cd80fa87e313b42bd87ed10763efc1f7812302021e7422a8f55192235141e388dd114903ee27681230e8a281407d407789da15ec3f6883b1f7e0fbc22382ad000a132c39484430ba616441f8819b00ed0fc630284ed0af61fb441d8fbf07de048c08083f111ba3e7422a8d4a87e3048c3a88f0480ef1ca424d860509da15ec3f6883b1f7e0fbc0918101000201dc46e87a501f61154093c0511a2103ee7cf8f59024e3cba03bc729093613b42bd87ed10763efc1f7844707da104c4228683107e222c06a81230e8a115436e807708d6088c07d8ef11e0e0d641f8829e81f715ec3f6883b1f8e048c08083c7038e3d740f986310c963c5c33c80fa8e8b3d641e38f028ce3001409182ad02021d142bd87ed10763efc7e384ed07da0fbc20984470ce11d461e38f5a8ce3408c347864b0c8e19c433681f304461ab40e38f048e8b0bb411b87448dbb34fc1e38d328d771a8c0c842ad820200147fa82ac86e315ec2bc8f92855b0dc408082ac8d1701346a642ad800a193c156861887b315ec7c9437186e2048c06483d90cf718c43198e2087b30dc409180c9052a37fc3178a3686e30dc41ec863102461826319854d9d8a11e602a8f9087b30dc41ec8e9d0893015479e43d982460404002862f0c323a4c157805113ba36521b8c101000a1864157837107b22774091863306dd0f6631883718202001430c82af06e23a7402889dd1b3d0dc60668729099604040028619055e088433d80c907ce1a7421282ad09da048c29e83710c5e39421b8c519155a1b7457d436f9d8a0d560288dbc8247132c0914323809a014468c41238202001409180cd0236048c00281010c321a741ec836e8247048c06a8a1902660c8c1aa837113de124c1b8c13100a201546d3435582660404002905706aa223c0288dac86ab001408090570f850c8e0998371146218c4304412386aa0444080800502360c8c091813300a204c46d34355864604cc2a6835508f10c8e02a812386e204cc510812302220c8c31885c486e30404002902702661a2c30c89b70d461aec1b880d509da034c06d841307da205c42089771edd0dc608080050d16186435189b7204e04cc1f3875106e20444069844909c20d5408080050c321a8c4db8f6486e31de41b8847888930bb42fe84488ea3015435dc68b0266040400286190d4626dc755468b820200147fa8267826601d4133813300ea014c0988daa8d0f0a34061454d9766031c5ec426798e60d547b141338a9a04ca0cac68f0c9504ce0ca8267026604c44f982a71b32014c79b43f18dba1c62153c64f04b60bbc1f8821c84cf040403a8133102a099c0808075026620543438001196a1e9478841958202065409986bb054e18c4098868b12a11aee3fd82a78d761d4409982a6902b314c7a082ed1dcd1aee0ca8133052a1aec43347fb82660654318894c8ea304cc0ca87510ff6205235dc3230d760bfa40ac63112c11aee0638bbc888b1114427413382661536318854d00aa15340ca813113e6281a2a6c195026227cc6c080531d9d04ce35d81330a9a279c612813106aa36140298ee48a9b)) (q (ReplayFast.packedGroup 6 0x79e3bb868303960a741118351043105c634b861d0322313c0888009017227ac772817109d613b4269865b1c020e2416c8979131d05c605c80090a2e24fc380894b1076111c2098fc707ee201c022416d8a2e0bcc2d2817102da25620c2c11b030a079a184c16d0611061608d8633030a145c679841700a2367417b89ad0e423d32184c5f30d060a7408e82bb0282042a17bc83d1076207c7df840712f60faa120c4db053d061608d818503cf01543198f3a830b046c01a83e3000e002402686331a7505be31087a48237061428c82f7014601440f3824107c20444265878902de187482b80550236371a0b7c1e704821e2402883e1006a001c02682950996345c00980111b1a05bc2d0865c830b06140f3824107c21e24184861d20ae0f8401a800700a2374c0268d19002600446c783c71ac90c260c281e70f120c2402880551b890c26120818500a2223c6e742bf87c61e5a120c1e7030a0a54120851905ee014405182bf061201547c980a91b690c261f1879706110afe15f80551f1d0afe1f1804d03c200d415f8d4b21361d92184c3f11b7d09060f381851f4218742a6829507c6415c1f8835483cf09040c2832307c2187482b81e70a320bdc05180510c6236844478f3f0af222cc23541e783ce01446cf888f0891079e30e83e120ae00d40f3830907c2013402a8d570bd63c32184c30907c200d41e3804d00aa355c84d8e28861301547d941e785e618741f09057111e0e6c287845107760c240f3829f06b20e4a0f3c1f50fca1f8c3e78fc703ce12c43c843bb80a2336a1cdc0a3072701446e94323830a0904191851905ee028c31882f7052a044419284cb0a7a1464468861d20ae3cd2191c241030a3ccc23c83e30f2e0bcc7d2857b06b20d5414f87e711161d42184c051111e363c5cf862111ba0c8a120c18506120e4c1cd805504810e6e02a8fae8727223c2d3805109690c260c28fa10c623cc2181c3e115d50b0e1f08796836f40442ff8188830b01540c281b706060c2448382c2862f109c4f2430986120b0c30e891286130b0c30e896f05e60f8401a830909da150c45a430987c200d4372804d0d06355414d909b0582389a181c185036e266c0c281b7060601446da4303830a06dc648811109963e3c38180a18d3e1d54123826113ba1a14379870f014208741b288110c9906de0f681b70926400c31b840c83db0f8c3cb8721139906de1f19026830b06140f6861d1f6218740db41ed830a07b47c983e101ee3ec2115c0511b8d07b628981b79f46132c1c980511ba106160888035060618740db8f8f0a3e06c41dd822b0852109c4f184eb09da40447138ca9061207440088184836f187418b849303da10347f7863d0a1e06da18bc61306b215ec0888295062e12ac79889ad05e6143c14f87e711161c643a486f910da1bc2181c3590af60e6c2a283030e061a5c1ac857b12ee0ef441f88450576222c3418123053e1cbc17785750e290c0e27583028a8f063c45c4545806a3e3c1f0851f077613b47138543a1360c2228fcf3b05e6028c28780510822370a1cdc39b0a270f8c07b439b8736132c08883e3023507b6265835908821b3422381ed08160bcc209829f0fd641ec1f5439b862e0e6a255c8450d060a7c1798f3087df013469a439b86b215ec79882f3053e1f9c44580510ea236ea1c9c4950d9a24ea18bc29507e22732184c04d1aa90c0e34b865b09a60aec397829d0f521c5a137c3e3000d07b6798893b105106de3ec80a282471a5c35f403583da0c0c01a8123061100d60db8317052a07b418180350202001400086330c5e28b474e80d509da10142a4826f1d150dde3188ec4862f048c0f6803502021f747614309861200d44c8862f14610c263b08ea284df0ddc2ca41ed83da09bc18180350246040402a825b000a18bc1c9425b9eaa033473441ed800a040401a900704b600d4394826f03da0404028862f0955096e181826f07de07b601a8101000a401c091830304de0e6c72e8c6704b60c2418b81ec87370014080803504de0e6c28944ab800a409c255439b8c5e409c1cd4513800a0404091803504de409c80385e91e2d12ae24d8dae87df04040028035204e0fba18bc3170fa91056422881b01fd0fbe3178a3c854f409c7c8426f84de0a54265865301aa034c01a8101000a00041bb803504de013415381c302020014813841486ef1e940ff8309079a077437f82e6854f09bc153804d0202048c00089eb16d21e92153c26f0386048c08082a7009a18c41bb42a784de048c080804d036e19e2137c2a709560fbc01a8101000a18bc81380511dda30f41378d8e854f0fbc289851f0ca6048c16087bf108a1fb42bc82a71e55147e0918005020200d482b8f0487df18cc1f744ab8ca613b4160854687df0154289865309da0c0c0918c93191e3bfc16087bf108a206c3f684d107de0fb42b885690956150c2a28ff10c62147a289c65302461ca42898051133d0966806871f0cf902a63b6825901521e2c10e836504061e7a329c6530c5e00d41818101000a415c00290271025194e01a83030246040400290571cda031c70f4595800a401c3d343038b2a18bc0db8303006a00143cb8edc8bd318c48038f5c8b2b00d408087dd0606048c761434f84260d3a181c303006a04042ca8005204e18643cb86a70c5e3db22e4cf670192) (ReplayFast.packedGroup 6 0x138630586050a0606f40df8107002e138209ac5fd02690db62e0836d1979170614a82a3026632042d2c42301b50d6e0dd81bf026e04e418e853506b516562fe86050b1e008229fc1bb037e0c7a08ac5111542045450d4511822e044c51a443f8c662f8218fc315026d0a963188b9e84b3313c629857917f9021e00186188087182c2fe81bb037e0f8400283e5026e04e418e8536803b088c22381c10376183c30283e711aa0a9400e80350086021c06780cd167e30d460885c10e9e03760288b94810f088c02183e70c160f4c30783d7078a10fc10a8595063e021c5998bd11852096461282f30e6a10d461884170e99021e1eb83d3042a07041e6851101960b8c0438b2d17aa1eb45ec8ba71212037416080231239144601a85c1167d021e1e983cd07ae0f1417185111652407c5d98909010e105c2d2451187a60f1418f81bb037a144459b8b3505820bcc5988a0b02be26ea288c3d3078a0c7c1eb821507c6182c2fe81bb037e050c06e8c4518b2021c160819b0e6a14fc28840dd837a06fc0fa8791128e258c3e4907b01b9170601a8c5318de04cc48a459587ae0f4c10a8035037a06fc06480d1167e30d45de8c5317d230440a181f5203a057c4a3443f806a07040dd874f087e0344493443f838206ec3a78259087e15d65bd8051179910fe0e081bb0e9e1b7c043c03507a606ec0de83cd037e021c5938b7f172a032c1718b7702860b044ab815f1291021e01a808701962492043c3d3038206ec1e681bf05c601445988bab02860b0447b808712ad09665c0805117f1010e00081c1037606fc021857517f209643a7805117010966612842b0b29007615283e3003a09640108217038206ec0038009012a133a12cc2a507c6001c00e82a5087e0f9c307860511aa0f341eb8009048a19a433381910bfa18141e282590cfa164435084ae803b0a9402d801c8b7b0aec3a042a587ce183c302883108e500761f1909907ce183c30288d5079a0f5c122866900420f9c1e683c504de00742de83690322182c0de8605037e1a7415286a9101d16f6010836703221a6435284e08b6f005c17085a28b4f07040df80428b4b1cd45db45958c6630c22bac1c1037e1cc22b8c4fb09fe07422b4c6a30569157e34e87bc8a9b13ac1f940ed8a0218a407644598d5203441d2845881fb157c07e454b851a03122a4c621153d15162a985b503a111de25b847508ee16e433743d98a8a3af41ec8f8a8a8b15147cd857d1d7d15162bc85771d8d150e31381da83130a040204109871601ac0848601031104260358108840f08b410381da824b049400343398d3a0b4419c4461867a1182189c33d062619cc80242c9860e0b2415a40a987c2188422880a90dc61862290c105021616dc0c441318262001a28fc69d056d14462e085c282b316ac2ea81d081fb03f40ac411b84be046a26dc4db0a2215e42bd8f808a233e0c2be8f7a89b73aec75a85771d65134e00d8922896b3ce479184551a6d03960728f471d2e15f479b40e581ca15ec2bb8e9481cb039474f43bb8a160eea258c261013912ae7938e0709da3d0a23cc53d0a7615542064289851201ac122445987560ae2224c233043d109e04a889901310fc635182b881f303e42de83e903110ce619c82b6878f187c81343bb8aa6172a1cdc5ab0aa617440e843938eea1b221aad04b07fa154c43843298eb21bca191c46707f90c5e30e83788613083c4d742f788520c5a175c62305d5048e30e812285db187426942db802e0b6a15fc62705d9052630d8148814b003c052422b80121e02114c345042908663188d4c83cf201c1fb4171892e403208dc251031503ee20989f4816308dc27a40a9841e10ac32640a18162046c02a832901420a5407d80511b8a02a41f840fb8162046c19480a10a2e0a5407d82bf07e20e6c177852100a2374c10c8cda81f702c408d83290142079c02880a91b9d02c617b811b00aa028418480b10c3a1a5c19184170a960fcc27584d30cb60e2407d817105c228520b8c0a10162187408d82f706120c8c20b83f309d6134c34b865b071203ec02a8355045626a4058861d0142046c17b83090646105c1f984eb0d2e196c15d851708060f9c0b8882104510d5605080b10c3a046c17b83090646105c1f984eb09a61a5c32d838901f6015402883551b1108ae02a822a86ab02c430e86970236028417b83090646105c1f984eb0cb60aec28b840307ce26b40b8884481f71e2c3b680fb04061ad2191c0550a2e0d5468380a906450d5602880a310aa335a114c40708fe1d54114432380a2335a058c2f70236015405080b11f6202a435943098a22028217bc3e30142066c3c48051089d079e050811b0a2e0a541f881e705de14840288cd91ba2086620b82f71359079e02880a31ba106163178eec8143028408d8633065206147768621009a28ea0c2c0a10236015431983291e7a0f8c28b803503ce17cc3bb8683009a1efc0c28975048234f414b8cf51c12105c00882f707e61354275830883cf0f8c42289ad08b23d3a0c2c04d08b634f20b8c7030d2e18742f987770d06072412081f305de02bc32686f5098a155421a40a1823605b40c287030d2e187402a8517080604442658191189e01440268d971a6e05c467884170a9638041388ee5129613ac269865b07120aec16c897903ce21144d680a11e7d))) (q (q (ReplayFast.packedGroup 6 0x1a740b1cca900aa306202fc05f06ce1a9434c8c771972028460c40dd980a014436a8b8881071aa427c82d30d9501ee3e8805b0885017e01281c10376058c5f2807b16a6016c025900d16f61d3c24a805e80f700940b18be5038206f402b808317ba01ec06e8be10e6a15d203dc1c1037a01ea0b0c00902c20c720b3c0030d6d058e01286d500a62dea03dc07b02c3007435b40dd804a2d4c5ee800900c22cb2046c413076d01fe111874080bf10fc5ea405d846e150a021c3e1004a182c2fe861f0f0e409c7f3853a806f1a9c1b382b8804b010c06681bb037e0c7c01280370826017460e8b470b4e00240268b7280bb18c401280370826010c1258b3517fa169c004807e804b00dc021824b0bfa07040dd81bd0c0a06fc02f8bfd00ba0094013808d11e623d41fd80dd02c60584626876f11fe23e420b8b5f06ce3124041859280bb010c125805f17fa07040de805d189201546278083026b0c9c267405d80be010c125805d006e2ff40668417189a0f8484d807e81bb00dc02180cd04960fec0bb813480bb00dc1eb804304960f4c00f80dd042a059c02f8bfd0ede2d7c0e7802300b9073e01b81670086092c5fe85fd038206ec0de8605037e25540b1816112d225941b385910b260fec0418135989a105c62440dd8086092c02f8bfd038206f4273807f809a2d7a02fc05f0d8200dc20980db00fd017e00f8037037606fc02f83fb011a04d40b380dd0046057c4aa4167838206f40df89030046251a09ac1bb037e010c066813707f60f8412585fd07a618141eb82150c42401c2c880210556186206ec05f07f602340dd81bf0086033409b83e1003e092c2fe83d3038218141eb80dd02be243c10a81c30ed6188480385910042246415082ab1222064406b8bbb0af2096206ec1c1037606fc0af88f4811b00dc02185fd038206ec0de8605037e009401388f311ea058c0b088ff0ebe23e202fc63301b9017602d81c1037a240c0b38920806f010c06681c1037a017402f801100f61adc11e80372135017e0e981c103761ecc02180cd04962e0c29f82a480bb0174267808d07c2017402180cd00be001a046c08d01b90176046805d01bb04d4021824b1271017602b8043019a06ec0df83e10a7e04e4003805d081223ec4a78043019a0f840038015037e06ec09c850f07f603741ad8c1081bb06fc0dd8043019a04e402b83e1000e017420488fb002a143c1fd824b07a60f341eb83c501ba18c480f40dd81ba18c462440dd81ba01440e740dd87da205c42084d101b90d6e5d58c0509da252a02fc1bb037e010c066813702720fec1f081c10c1e181447d80950812017439a85950556085c02f861907f211d212ccc350ed62ef2046c043011a04d602180cd0a7d010e021825907c60d6c633836d019e00bc09a862f204e31ea1b6c04306b6319c0dd81bf0c5e18cc63d893118890d6e12c849313e2096218ec1c1037a002403d4259808631ac36a8053170d0236125893680c3182c3078403086a1f3202fc1c1037a01844ef892f00be29b2021c05b04b2010c06783e5052a0f341e2802106d21a9426c835b011a182c1e983cd0c0a18643cb831c86b7010c06786a509b20f9430583cd0c0a0f5c30c90230f2e1884286909b048a214a18ec62105ca168c28642a38582165a12cc043019e06ec0df82590546135c09c42a380420a541e680430c3e0f941e28fe506d1096602180cf052a0f341e2825900421364352836884b3010c06781bb037e04e426e878282ef06f40df84f70da5023602180cf052a0f4c0dd83c5037e023409b852f064102968138134808709640bb80a5052a04d449a81bb037e010c18e8137005e409a12cc177014a18bc6664177852a04d4052840302ee140c14a813502ee06ec0df8137063a0a5409a81770c3a1a640c885fd0c0a163c0108351037e06ec09c850f026e0bbc052835b0c6609647ed4177814a00bc3ee40a586da05dc0528035052a04d400287390f32415c09a4177837606fc09b837507c60a8c2708bb7014a0db414a83d303760f340df85030d2e04e437481350dfe0b8c61882c102ee13ac27686c90c5231fa281c60b0bfa06ec0df87c086eb140c17783748a0706ec0df813686eb13841b681bb037e247c64885fd0c0a30242c7857906ea0082270c4e101490a8e05282a309c30f8414a879702690a8e06380a50b6e182c2fe81bb037a06fc61882a3020e039c046800b057604dc29b8b3d05de0c742cc81f518990a8e06380a506da182c2fe81bb0c1e06fc275850118fe0a8c2d18011011a002c09b8b690a1e14dc21a86e90e020c7422a89db13ae1932151c4eb018e0a8a052c36d052a06f40df80a5018e138400c81070b4613ac151c2bb02ef06ec0df813702720bbc2878a38814b0db414a860b038206ec3028507014a2edc5d58177054601443fe4177800200d45da80d988461392052cc1906da07040de80a5058230e464e80d902ee139c5b740d9858230e4302860b0a0e036428185650af20ed46544503837a016c4f640d98c0a182c28384ed190e108c1db40a5852a0f341e982e70c0a182c28381c1037a06fc28184ed190e32740528b4301b225244828023084626fa06cc5fd038206ec0de8605037e03640bb895716de058c041858f12e5140e0dd81bd138228440b1816110d10db664b836d038206ec492874f1729) (ReplayFast.packedGroup 6 0x16674a800500020c8c30c8d3d0d2e34ea014c2bb003e016401481f309a63a740028ff501ee027c2d08d84813f098404a80430439023e0028e091fea034a046c83f10560014027805500a610f42b385770ada023470490271d3d023641d8795107a1e6c0a180e101c6047c08e8373073206740f4817e8057145c41e879b0afe00bc23f808f009e015421c80530902120c319826d0286047c08e8399033a1ee43dd87b720021df4046841310d600ac13b80b2811b050c41d87950002412c1fe84eb01c2038c0da832d06e60dec0bf85ef083a023404b8d70811b09ac0a1883b0f2a20fc2cd883d0afe007c04f84c3008600a4062808d04e607dc13c81990cbe3ba2136c4b11ab9023e319847f0a2e132c0478e0110be346c0268de6811f044441e879b0afe050c08f811d0b9a023c1368485083212a4015426d873220ec3ca88371072167c136819d02be034c06f8295065a18bc17e433b8bb20eea0dec21303790bd625b8680828f0bcc17a8146822f045c7ad40eb867603aa18cc4c307f908961bc82251e66145c7a242258a32146c796414586b6396208bcf050582387a08ac1171b31009e0138114823336cc01a8dc0822f35c46c88d690142364a010c021044a046408b894481d703ac2a88c5b02890c2e18c830b0149157616582cd0149154e004901a899b1a84266454b89e2212c25c82a482d3189c1f481691009152671b83e300aa394a24ec261043a010c04c44918172109a145c28b015d12261ef8019093a135a0b0c4910912006415284d702c210020d7c423035d0e7604b872b01310b9e1f28928834b12840d2826901390a5e46588d7052e234a048c39d012107660ed81d9002e0b9a2a2c5550aae022a299c5f90c0e14e2294c45d015513e63fa82cf09f217ea292c5d30bae0272260c0c9003218b416784f905690ed634d871d0769123625c84c7012d103e294853301550c4e2468440835f187c20783130819024e04981ae855713041554151819e14940a8813a8a87052c09b449d805e001a1b6c49d06d914fe00c900e8a5b00d4296453b85a603ba29bc00d20350996169878483d709940f5452f8ba2164a296c3e11fc5148e10481da8a2b181c81b44ef8d4e13ba0fdc37d03f51436116889b0149141e140818b87a20f0c0c542f18c3e003c228878f05e2245c2a985b30bb20c7405545038e061a5c17d85b50d8913e61d081df03ba0cfc0bb41f98aba07e227bc467128113be1b384e5856e139415c408d803618b438481db057607cc071886b09d60232273c7870f26108c2ec84d689c71a8426c84e30b02148c05544e5867a088410f889700591386066830f06c60ac21dbc01705b607740ef8287014903f6269804701fa0eda02ec23700ba087c10e81df10fa0a041eb44dd90fa046c10e44d780320ff482584b705490f3604a83cd0139134635c810a88ab1154113880c80cb184c03284cc87f313e4271419f87660fe2078c37d074203c2048c5cf0122067a267c34904290dee2d4837b02fd12be1b483a304390ec61d884ae878b0f1404a4493809a34da247c5550155121e1c180a4827300142f085d90271007600e855e88c31854325864705020d2c052443f86fe10b61b280a488171a6c27c84ee881310bc27243fb869a158c80843f98bc606aa1f8c5b3097e02aa021c4c300850f5e1be83a301490f4e347867c879b12f42a543c58342024c110885906d1065630d81948777176c33e43b589ae1b2a1cdc5d90bb61a121bcce511cb2145472a42798ece09e420e43758c663e621b6c48f01550d6e3198e6e86ab2b8c0e543399c4e0b047b243378856036a197c63307b10b9e1e583d105cd0c9e017861882b341bc296815905fd0c7e045898504e907460e8826e863b12dc21683fc862717641fe84b705550bfe271859d09990bde1e483450a410afe74886311d71007600e83388237007408d42ab803a0d52152c01d0ae1096600e854484a700741dd424b803a0c4a11fc01d073507ee00e846083af007417b416f803a05ba0e9c01d05fd074600e82be839f007446e412b803a04aa0e0c01d047d06fe00e88be837b00744d341bb803a25e2079c01d01e5062e00e87d482ef00743cf4169803a0cda0b3c01d1125058e00e873682c30074197402d803a00b20acc01d03f504d600e81d681bb00742ef40ab803a0742052c01d031501ee00e85ab03a205642e986f10c76102a032c01d1fde174c4e384e302d2121a030c31507e1010e03789e8804b0f7c31480f6804316344e4401d80c2007436a858300a2007403080aa803b0074012801b002a0f1403d85fd079a181402183690042164c110821f1406124c032404380860072012c07b003a0f341e280250042010c1b4402580c20074012878704a6036203dc0610bfa009430580a50a7601ea052c6a90f060072030c01d07be01847fa861f0039018600e861f00c101ee3c3801c80c300741ef85fd079a18141e280a50d42064481385931099017e347866e80b7188c1bc4031801a152200ec05f00b6007403384ce803b018402d805f00f6037400e805702c21adc1da803080c3016c02f807b01ba00740268051026a058435b8163164e4034030896a82c70c9c02f4135826a017e302805f0c1e01ec23a80dd003a059c239882502c5017e307860500f611cc23a83e901ba0f341e2805f06d2)) (q (ReplayFast.packedGroup 6 0x117c75e44818d421e0a0ffcd29009635e20b7c1ff02de004c694804b0f1635e200dc01b035d11e676488b7058a1a6c766446983ea0bcc2cc445f8c5e3b3a22cc6331d79114e31581ce8893187416244398c5e3af2105c2d5041510762e8848e883318cc08b44078c663d52129c6a109b2094c26643ff848608c21f8c6a109c6161426c429d86b20a721e3c4b901b9073624f8685039a02721ddc441026a110a1dcc4410886122c0b941ab88b206aa031c063095a0e243bd439b9c4637b41ac8e0c87331aec7cc439386b206d21bdc01304dd0de6231852886a70ae41be82b4865b18840e741738b0a05ca193c46908be02aa0e4c1f503910c7e18f811b0e0a084c0a4431f80e21d643ad8985063e02941a5819485bb0b74052432388461d2a18ec0930d1a0bb218cc2d30a3d093e127825d005a0f5c10f42fd80a2342a17dc05500a6342217cc2f90c66086217ccd3d0c5e34d2094c12901290b261af815b014909e624d8278851b1e74225873a85070f940cd4065805e14ac032427984c20874331868082f709e43bf817a84f3222402889e10f12223c450863313ad09de1d1848684e70f8482f426d8472087a135c5550a7108ce1e182328463186c11842578c5641e2120c36301c6029211fc02f1fc2037c42f850b0ab612640554233851a109a103c559049107de0fb8f6b0afa3d820fbc5790af63da2017c61f005d07be4f98f2083d31a141cd86ef08f106d61608819109d06a602a8f52833b18ec1234199800221ba0c6c1d31e4104061d28094805f1874080802f1eea18740c6805502023ada0c6c61d020227cc7be417f9cfe01544f98ef881cf114c0734175895e087a0b9c581015505b6349864882d709fc141870a82cb08841ed81ba82bf1c0c30e80af01fb19342628434801f003c07e407b8c2601ea0acc3df078d050e27e839282431874282411f84661432047c0c7011d04760678158822b126c25841038c3a140a02ec62700b903ce30f84e681db001419340e98c3e0c72071c0c90591038616980ec81bf0054191400d801a081a062c35f0891030e31080e88127187417d40618ab60fc202cc5af0bcd010e0668060807b1a6439e402b8e061a5c30e86c307120bea014c6190d5a19b2013c4c7007a1a1a011c001035d008641e881f006a145c014802108fe101c20986330046009c0e98e951d22014c24484a11ae1009e41e881f08fe18cc28b8407082600d402a805112a6122425081d31b2d008e2098111005e00d401180510192132c24b849b09ae074c08a4023882600bc0e9849709ae3a42010c0230056009c028802b107a1e6c28b80230042047c177802901920444265804302da193c306811510be342a021c83d0a2e00d400f80290192008c3cd8021023a0634015863301bd00ae41e879b0a2e008c010811d031a031408f40238052032441e85170f36007c017803500ae0134025804f00563a947598d790046063409082ef05e60ee474a402b8c66012c02680570052044400f80350056023c017802303a635c2011c001004500ae7488d75011e0ffa010c0930042009e319802710be074c6914027806a2172010c6330041008e04e809700560c643ef402180a2024c02c80290192007c017803501be0644049900d0aca110402c814100520324422851702221a0c41f87ab003e00bc20184cb000203841778113004205cc14e81750576039c27480e309be14440138723004627fc37d88fd051a17e4061804307fe077c25783c90429038e299823e8043044c1778141003e0d440b2821f0086114c4808021004603cc4cb40e1908a1a0c41e879b0481037e22080e110be117406f40e19e2a0ffc6d140df8622025c686409380b200a406a8845107a145c3cd80df024218cc0708051012503860e98e9500a6038206fc059018b00a417780c501be014c327863301c312c46b840df85de032475282f30c9e3a52062c02905de016400f805500a2031431984b11b2d031600083ff03e2040c0f78d1304ae080c05282390167060c35e40938d0601540b5829f147e0ffc4ae40598c5e0162047c001201a175c0d4860306a6097411040598a2e20f43cd818d02420bbc088863300b207c41d783b9034d016628b883d0f36063409082ef022200bc04780591d3a34f402a885f1e7901660cf84030996027c34f84cb00b2024a04fc6f90de61c3c29985dd0aae02aa049c6971e760154029890b1ae1023e01a84cb000a3a4479480551e46409c02cd00d0882175c37d4029907a145c3cd802f00520634090811d0286023c02c81d301260444265804d009e15cc2e282f912e2288435d80d2812718cc68d408f8a2e20f43cd8029031a048417781110bc2023c04981f0811f20f431985170c5e1e6c014818d023a050c088802f0996023a02cc035107a145c3cd8029031a048408e81d300b2217c0a1802f013e015443d409f800a380417982f91c1e3fd42e4405982860162015c48d0fc100a60e98029006a00ac02cc6331bf900ae014883d0a2e1e6c01780350996050c08e802b09d618cc255805905760bec046c62f1e51016641d8795006a037c0af8e90805720f43cd8143023a20ec3ca80e102be209a014c83d103e145c088883b0f2a1e6c2bf802f0996000401584070c5e104c319904b07fa13ac223808d011e050c07080e3023a057c02c804b0051) (q (ReplayFast.packedGroup 6 0x18bc76140ef840a21440d8842b122e18744a140e78d36112201bc6a701da00da03dc0e700f603ac0128e9a81d701ec00e811d01ce05b4265810f1d3639f47488e9f01d63a6403b81eb09d613b411182270056024c6f38d2305b20cd41ab80a481d739f4748816f1d261c0c74f8577136e062c0778e8f02b6216c088870311d21b3c6f380eb115a052c0a684cf02bd056e4c6815a831715dc71b851711ca1514139868f067505be74d83e1006a3a7c34b90231d3201dc0f584ed044e379c84d8d2282db01ec0738e9705063a6a0acc3e503010476073807b023a0564748411d80f6039c73e811d1d3600d434f801d0c3a415c043824b1d3207ac02982230ee635c208ec07b1d2e071c74d407b80f6039c319811d004a3b0a08ec02508461d2c14c407b81ce01ec75b819b07c2065203dc16f00f6132c08780e7003a04740b68edf051a062c00e80351dae01dc02784ed1a5a14246fa418b85920a620b6c6970c3a07fc0c585770c6618640f8816d1d8107c612880531aed062e0ff81f0823b0474265810f003a09ec0c5828d03163b7c351803507c21864123807709da22f4071804f033a34b2123c6a307c205ec30c418b8d461874123857703fe18cc760861902db112c03b88db09d6224417640ef8c3a1c0c0778043059a0b2c1b1811b014a062c0b642479db607ac1118227048e34c213dc61b0d460b1400e863300a6013c6bb892d1a4d05562768076823b04740aa425193ba098442c80710eb60da208ec11d0d2e3a220cbc23d046104761f0890d0c3101ee0b780e7032e3ad473f807b1d4204740ca41e985820a6a08ec6a1023a14ac71d845105e633940fa82a31bd6102c75b407b80f606520cbc0e7032e07a410042478c3a1c0c3518357043e0cd42ae835f0d8a07ee08184ac83d307a434b8ed283d30f840c08ed2833b0d5c38986db0149065e0f4816f01ce07ec0cb86a107ca18cc4d98618832f1a8408e852b08a201ec0ce8ea91c8633a417981f5054624cc6f983f91dad01ee29586a107ca034413d819705fe1ffc3f785f900f618620fdce8702aa0676350852b00ea06720f4c0e703d200720f8c6331d8d07a60f4820107ca1a8481141e98c360b1435082c900a635ea0cec2ff0d1105be073816f0d3e06542248eb682df039c0f8816f003a09440ce828d0d3e1c0c3cb86331d82112c0f58755048e088c379850f043e0874380898d09d607ec049419d81ce132c00e83e1204e1e5c3aa819d03d2014c22741e98822127c13081e90841094601a869f0c36408c043824b908e1a7c30d82c50eaa1a3c1e9807104c2097c128851508c20c7c832422b842601020f3c1e7045505be0aa83e102de3a220f8c1f104963b4a0cec535033a036a125c1f104960a363198ec280ff2774130835100fe0872125c0e700ca3f9a0f8c1c7058608020f5c44b063a13ac1469083039b1cbc15d8122806f07ac01b41c78c3a3f9a0cac6331d6105563198e8081cf055474e80e7003a071c211824a828f15440a340a9856610c4054415581ce007431881f1009e06bc00a8d2e81cf0afc00e819501ce3a2c74e81f107c23a7401a81cd1d5a0c2c67581f502aa3b64225804f07aa34bc84d8df682ab0b240aa41cd87c20d9a073c0e7003a18c43178e9300a635c413081cc8593127c1308274832b065474e8ed503e20b242248edc86cf0c5c76e430b88561d2c0aa42c98d363b72125c74b109106563188e97038e06542248e9a832b1a6c74d40fba0f607cc111819501f608c2101c1331d4d08063198ebe83d707ac002900683d71a9c0f541f18c663b120f5c36704960ada073c0e703d63b143198e9c83d7039c31881c78c5e3a4a0b7c90d20ad05560298d8081cf0b0c76e82c30c623a6a05ac13710fe04ea014c2e109ea0acc80980e6803b00a40b7801c80533b3405a80251d9a3b3c21c80b51d0603cc0d78def002a34a40148ecb044e0b2420d82ef0e8e3a92014c79308461e1c31483df0d1e022c2a2802908de0db205ace831d6602d47668eb303fe3af40f58697003a117c3818155040608040e38777080a13ac015830b014a18d40f841eb83e607fc75e8155803a055471f845f015e1c0c30e864d08260fcc27584ed0056024c6f782d90d260c2c0f580a483ff1a5c22440b59d063b3c05a8439038e1f2422f83e107f613b46f7845f006a00743c4909b03fd106e1f0831687f71b9c22f41c7803a15840e342c98c9e007205ac1f3016a007201fc2e109ea0acc01f80e6803b284c00e80251d99049616784e1076d039e28080e70e4d03860958363059102a6064801907be038413282d30a02042c09283fa803b3a5400e8a13083602a422c441b9d061164759845f006a3b3420d8ea5085237bc16084ed0cae171c4318e3f05de17c43e5847a8853117c01a830288371a8c224401d9d9a00745098e9508b20c5631581d787c203da00ececd1d063a5400e8a1319ce07d418a85990576116408181d6862b1c0c34b82ef05e61bd471f853508b10b462758092803b3b347528a1319ce117c759803509960c54168801d01de005c71f8def09da1abc75e842902410c56752841b062a38fc67386a308be120c35784788907117c27584ed01260b4c6f7441b9d2a339c74186a308be00d42b48265057637bc276841b08f3112475e44758b7211d222fcec908be0a0c766445f88f2) (ReplayFast.packedGroup 6 0x18e28082b30f6a1bf4170864500c61b1a1dcc6311f49090603283b88407019410141958d46090206fc19501bd00560e18014835b0f940d6439d80120e72133c06504cd0fce1f988808893074c7734245886e028a042c20d010904ce032813283db09140e98d850c6609144fe81ed1b1109160e982450f410a9631282a4848b1124225880300a63bfc1f186310489112e401805313e60f843188f0d120e03da0cec19d1fe9039e30880e6854b11bc27f84f08157006422e8463054a1024055412d87ca1a6c09644498c66074c3d0419d81c606720c2c633030910be0268d7486f3125c1bc43eb80a2012c69243958cc20e541f54253885e135a041c08304a5111630e851288870f8c0c0443b9ad602846d944399af6013468a442b9f3600d47bc441b88363e5a214d0271eb910866d480351b45037e017885f08ce037c221441b806a3dd2205c04b00a2349a203c04b115d0b7e16f83dc87e30f9434d818087730afc7bd433780aa3dc2193c04d00f50c8e05c8009008109160cd8f0683730f9481241b3845e08720d5ca03048a08841e1836882e7185c00340eb8a4a06ac04e404980920fa202cc327077101260dc846d100a012411e80590add020e0b984f307e101ce0398082802b0054075804f00a6008c0d983231a31005631880eb03a6108c0d7874b002a1f6a075c33703c210dc02a80ea866f0cdc0e982bf080e00cc3ed440780ca04cc1f0909b13ce014c0198d5c866f074c01980531b250afe15f803300ca0f8402986311b96066c6e442bf80ca00cc0e987f0857b1a3c205823081df0b043f940c383760882051c0a3018601ea051c2f100aa028c7a98407006a0af2051c055080e106c05180ef07c2114429a80f7014239ca077c05501de028c1f080650266116c3188a1e814703bc20d840700aa0afc1f090271f020cdc17986e101450afe02a82bf01df108402a83e100ca04cc22d80ef0925108602a80ef1e45106e01783e108b600cc1284337866e399a203c05500ca00cc376439d8b5a16c44e140658066019205dc47d01760e72202c04d00390f4e009896c8763032c29f430b84ea0ec41e941ad81963f8a073c1ad034e0eac37c406593e6039c203830b00ca3712185c40701ce0c2c5028404880f0c2c31080e700ca0b1434d84071f5d102e23a866e880f18c4073830b140a18840e785e4880b18c46cb430b861627cc03443fd85820a721fdc2c11c010fe60278d1882d308dc0b4847711dd04c6350900a810b0b5404240e781ce04c4032c6a107c20192098c1310c62014c6e7406580ca1862098c131140a0e3a1ddcd9300a23a421c7c43700a61322061c0c30a6d0cc634b8330810718740414203806a080a1a4c3bb07f909061af824084670a04119416b879605aa17bc34905ed0676017819c80c716e403140f9871e03e2039c0d100e500fe01f87b485f7013c17d425787ca095a1f9c0d112f90e2e063854285130e2c14443db805e1b6a132c0c904c90c66064831881c71a8c071400b8386002a198c621142d051e19881468557108c30f82ab0b0d04c621b824c80d3014403d403387c204c424f874b04c21a0404c821d098a00cc03489e887ab13ac3e5419981720662164ce1d02663862148c29101a2033473542919eae033c72e400b8522002a153c999019a1c6a005c00b005e00140d882a70c623f9c8138fa8854f002c0178005036200d431882a7204e3dfa153c0230c6600bc00282a6801718cc005427b8d260912115c2c11c41002e0d8807b00aa0f5400581b100f60a3411583e1000e098424f82c904f508ae026822a80170a3400581b100f628347c583e508b627421eac00b036213bc7b08f550d4a0b140328a22857b154c1ea400b836201ec02a800b0c660a340d883230c3e0f7c15e400b80160a460d8824d80aa01ea005c63307e606c403d828d001609347b883e1093e0984164813104f7087442c829101310936026822b07c210443a58797049a143c209850904f6252a115ccfb1a8a09844ee8357043a0d440b282230e821e4415d87c713363e3c3f486990e0e18c414f86c51f220bbc388400b941a3dc4050822b049a028473483f904c227740a5800b043a21641a882230b7a1482115c0090aa639a41ed822a849b09346a243f99c360b0427688730c710a2e108828a87e706c403d8055036213bc20383e10f2e3d921edc14b01720104283821302c90f560268d4084570f6c05c870b045e05940a7822a82cb0f6c2168164876b18cc70d43678c661b7219dc41310390c7e27682c108761f243f58444863b18cc7c5428d83620a3403d4313805e2212185c0e7089d0bfe160846880e701cc205861d06320b4c1da42ed82360b364b380a4858718c467f42bf8c623dfa146c63305190a6611780a4851b01440d880551b6a0f843cb8dc2850700540d7427b89da389a128c05500a22752126c3e10f2e3552125c6331e0104d63198f5681bf005409a80de848f13dc0c541b1836218cc4f983e30f2e3b0a11fc24d1a4d08164f98eb083e3126c24e894082c3187c0b041ed93e6361a0e3c5010f1d06c631981b082c305843c941b193e607b20cac467062608fa0c5c01508ce217c221861f026a0ff20b7c0c70c1905b62268aba829b00b4110408381a2020c0398319029a0e0c478414d810601cc205873f0a5d01ee0e9807a823b))))) (q (q (q (ReplayFast.packedGroup 6 0x5aa062c09d0c660034079409d8c62036431581cf019202740628d570066012c6e240c5818a032200dc01b02d1027606c862b039e18c406480d90c560f8401980f70139031618a80d88027004c16b862b038203140ef820905b90326064817388a60362064c633019210146a240c9819205c406c40c982e603640b48633019206b40278d4f1a9205546a341ad84ae0362064c173019105c634c862b0c32000c16b817110660bb20b4c2370c561a3c11882bd02d217e425f80c10615047e30b80030c561c0c16b89870de6047c26e41a181ee1e5c7c4417387be0364315863302e618c407b8f9082e718cc02783df01b218ac07b821882e308b4291416b85ce19ea06cc16b01b2073c017837a82d703644f986331a96013476141318e422504033849b0b5a16442eb84b081fb16140b840dd8372183206cc32d01b218cc6aa8f8f0066012c6e140d9865a0364027803300a6345a06cc63308bd0326319804f1a85031600980d8814302844f98621039e1aec3198631054a013476240a1801a0284105800d0142188406286330c620784130803313ba08741b1822d014a03f40018ff501b902860098235018a073c1ed821d014205ac06441258c6218cc7bb41158c6218cc1cc410d8af6007207ec621058e08340ee40f3809e347206ec2f9009e3e42064c2c7014902ae07e8648814f00d409e408f89360c2a041c4b30196020a031c06507ca24a47ae400d835a003202ec3e50261005e03282e71cdd003600b83090019005e00680c90155003631086330032037400b800d04ba023c02e8eb1065a27746a183a5022a0154202405d802e0374006825d011e18cc0928ebf065a223200bc0dd0066018c00b80dd00ba18cc31880a700323ddc0f881b708c23dc2031c01701ba0174319810d00c60cb40f88d47009e3e2a06ec1cf01e60372092c0350606018a079c019024a0cb407941258a5a018a04ec05307f1023e18180a3092a023c04e410d84ce406a055c621002e0b3c05082db0342049408640a18c420f4a031c0a700c618c43198f5d0c4202140e782db03a23b140508e6f00a236f44ee8173074202aa086c10d0a4105ce0ba822d02e5068600b82d505ee07720b9c1bb014a06840ec406380c618843198035014e005c0b9800d000e09bc12e822107b2043c1d088c703b70794469417385b6005c01a81cf02e6077417b83b70376076c1104173814e0b6c0ba822d039e0b5412780a504420e940ec40638c420b6c01a801700c60f4c0ee81df050e0bdc052811b0eb608841d0867f0c8205cc379406385c2073c31980630816345a105c25105f600720edc3a50799076604e8095097a0c420e8c11b06d20294116821a836f0b8400b83308323129c337416180a20072086c1b70219029e0b080a7032218841f186330c6227cc21441918c4218cc31880a703a20f848138f6700aa06420e8c9bd1ea906468138eac82c318840b0416393e63d4a0b0c017019213e2093c9f31ef5029e053829507c21bfc310808502c20b6c17640f387d610bc68740d98382076a058c63113e63dfa006c2db001a082c05240ab85b600341058252814f0a54310808505b602ac0588161014a0d9405340ab8c420b6c04280ab0d3213d4170822d087e0edc061819103a102ae31082db010a0a540b082ec80c7012c0268d7e8033018c00c80ab00160f7c30f81af204e0612055c0f300c6049c06c862d010a0b6c0b08163014a02ac1b281d1014f046c05341d186ca1d5c12f867f015a1a4425185f50ba622520c9c2f9009636f20b1c2db010a05840dd82cc824f1a64316850105661ed417087d681d311c41ff40d98d4e03a2056c11b0d0902ae31682db010a058c232846302ce02ac116811f0b1210fc44a406d8c6218cc21e40638762036403680b100c501b606c82b101b201b431682db010a058405281bb003206bc1ef8fdd13ba1e0c26e811f07421a14355867f0942135c135845080db036431682db010a0ac40b080a5024e0064196878302361aac036875b00e219fc3428691094602b42ec81930c8618fc0ee86f701e208820b0c22d04120762093c0d902c6119c00c81d1038611340b086331a92012c6dc40dd880e10e206cc3df0032036422c80d9031627cc31980dd009601346bb40dd824e349a055c0190c3e02ac1a440d981ba0db428080250032036422e40dd86da037401285010032036415640dd8c660db4280878f0032036401280dd077215dc30f846f04c2277410e835104460aac3c882c288df18c421ec0531b790db63c1846f0d5601b412686331f1d0aae3e487c5105e222c38c87490d0a11fc250843d088e152a036c01901b213ec27f836d1ff614c437182ab00d911be31983df0c3e3fd4318824d1f2200cc0348dc488a318fc37b42ad8c660ab2152c6bb1a99094e05281a1071503a616780c908dd037623681ed089a114413082a50c4a006413a8071094203a412980dc88db00cc0f644518c663c0a226c4510ca2018c226846c88df130415b446d8c5a03cc3198f8f08c318cc0e7845f809e352a007c20f0862003a158c62d05b6006416781df045a032426983d305ee02941b186d105611176318837488b718c432a44599fba1832228c0f308a218cc0798f0488a300940c2c1e10c620614783444d810a18b416d811b02c6059c055811f092e1a12225c62d039d) (ReplayFast.packedGroup 6 0xb7c0c1838909a201e404080bf00bf16cc02f847280fb1c141a7404580fa0a2c05e80950012084407a804480fb02f41e58095026e0f7c30a83e300120404143828f00fa01e42dd866b0cde0bd423941018012025405e8045045e03d204dc419013503d61ef83e3052601f403c84c50b761a542394095826e0f7c30a83e3001202541e580bd04fe0a04142804500fa01e42dd84bf015e06442394095812a04dc0f683e5000a0f841f18009014a08e4136810f07020df403c80f50132232c0a688b1007222b41ee863301ae387a04cc137013103d6052826d06fa0e0c0914095812200140a781b68123010c30b800901220f041e4809501ce1c14080833f01ea1bc408b8677079d045e09b86d681eb02440048043012a039c0808341067e011c02080bf067a04dc1e485550c6603d2080c3e10e0a0f9430b86f506521c3c1398157037903d61f081ed07ca00141f183ad0e1e107407a810507b204240a640f587ca0f7c1f08121094e045c46688cb119e1c347d140e787ca185c1f0809f03be1bd4194853904d6081a04fc34b069a0c8a04ac63107c20d6c1f281d300860c941f0853d012218cc7ae8f0705e62344073821301c20c8c46481530455024602183e503a60f840488325012a18c404f837500860f941f083e30c663d747d28f9105e615dc08788d281cf0f841f2809f06ea0f841f185171b7a014c7c8409f87c20d6a04ac137012a02842484095826e02e41f2861707c609a40d28757012a262c396839d0b1d024607a809f026e024204fc3e50c2e0f8405c8491012a07940cf809e8123010c07a81010c2e039c1f083e307ca043c3678113044221641b483a70de61be42ab85390bb20cbc46388b911a623b446f82f3012104061f183e5021e01ec0fb88c70226076a07ac04301ea028600481bb0472028410f40f587c601ec1f283df07c6014402a89510876369a04cc3e507c20f8c19740438086026408080f5025202e40f28427000a185c127812b056d04a61f1807b0c66225c1f083e5026e0f8c1ec810f034e22e409483e107c603a4734412987c20f8c0c780e91b69044e1108859043a0e8414c40f58202185c00282b906a60ad40048363014a02f4117870b00f2087407a81888203026402183e507c20f8c1e0810101c20b2c1a3833d026e069c087863307b222e445688d3022639b2080c3d100860f8c03d83e5000a185c1f08009056a0adc1838341067e0d0c0ea804103da04dc0878101025205343198370829b232c46081c5118904a61f283e108b904061f0813707ca001430b8615047a0a240bc810508ba0f7c1f0812507ca0f7c21283e3021e0f8431983d90eca238a04cc0050c2e040404c830501c20ad2080c0050c2e040415c82b7061e053410f410180120d8c1af80a5017a08bc385821d02960622021c3e300f6074c021806180a20762021c04302020f0c0f382a102520f441e180b9000a00240b48233050205dc4c9814b012a0fdc2f0824900c2042a0f3c0430202001430b82b504220f2c191822f0172002440480f50e1504a61918255017204a42484101800a185c08082b503ab07540efc341067e0c8a0eac3a100120754052837f1011040605c837d01c20f5c08080a481c30d1c1a2832280870f8c03d805507c601ec0028617056e0ae40e983e103be010c07041df83a60cf402881d90172077c0f2c3a9075602520efc24f092107761b9830083b313241c6844f0c5e18742898d9e83030f943548181089d05466e181d3083d04de006828c81fb13b47d3409d813a0da2075c2170882199c34040e19e7a03363178f2a8187028c7af409987820334182814f027621dc09b40678d2e1c0c049812301820ca437a843304b10166098826100ce126c07e80eb013212940618059060a0542061c1d901c208ec06141d9843a04ac10f41d1805e00144ee82af0c31070674b80511b3106e61b0842c836f0c3405a41ad884a14f4255822511c1041e0a9810705120102047c61b05ce019c2c2808e832b003477b800b1ef105ce3178f1e82e339444f98e531ca2014c0198d6882d738dc30680511ad105a61e582870e15047e03282bf1e6d04360cd8f4c82073d2c079c62f1e6103c607888a31ae103c602682fc81c718cc351800b001a01ec3c18f7101c63e2c1ec8035009a35140168e1b09da1fb44c087691076104c2238fc700a236d43b981e704461e4467d40e38c66266c173402d86ae038c0ca821f0442411412f802c81931dcc130849b019103a621b80d9801a0932064c27504f61a02062c02f01a20452038c68f04ea01c408183c7018102ee006807a81430e04404409d84d20402043c577021900c60068184803700bc173400d81b2114c00689f30c66006c318868b1d89006e00683e311ce0362009c067093606e44a085850b0202ea006c00d07c2004c064400d801a02741da8013810e0364315801b03fa090c00982c50d62017a009c01b001a027404382430062036400981fd01d20bac11882e9097e10d428a826900e21d6c33d401b810e036406283e10fa6006a043c0a107c2021c064c09d01b218ac006863101ee38a2050c09d001a0ed4043c173010e0f8404e8631009e0364315800d01ee347a043c09d01b218ac050800d019218cc70e867b0d2e05c407b80871c46047c198857701e2043c1cd88d68193027406c862b001a)) (q (ReplayFast.packedGroup 6 0x74c03980750c6205c203ac1d30c5e01ce4f9814500e6074c0b54073805e18cc4f985131cd9019e73080651cb9016e00080dc809304c40f64043809201cc02180d1005e27cc08a404983a6010c068807300ce037c792800500923d0403a8f2d005e18bc35d8f448093016c0244067808603440e98d39009a019a039c067008603440e8895080cf010c0e980d11d2e003403d804313e603440e980c51d2d010e021869d005e001430c4043806a01cc021802f000a3fd431881251d720154058404380e600d40e98e9100ce010a039c07300ee01e2021c055008501e60e981d100c101de03b8073005e00147fa81d100aa18c4503407781be01cc0e9802f000a3fd44f9804d05f101ce039802f000a3fd476e4073800206bc08e4071803e01be265813100c1019e0338f290d76188401786a309ca0d7c1dd81f1000e0322033c62f03dd017e78d80351e29017602a89d0808b112c01e404193e6047a01ec04d1a7100de02a8994804f08d43b9401d9d36007400fc0550005007600f801d1dd6009c02e8f4a804f0194079401d803a007e098882c803b007c78e80d11d36014400e81d9000e07c200fc01f1c0e0b0403f882c803f070c01b8f43003e007401383e3033900de00e80651e6218bc0418f4a803f007c78e84cb07c63bac09881d9006e3c9c01a804b10b634ec84d8e06806f01140c58d3a804f27cc081401d803a34ea00fc9f31e6100760268e9a8007000c0138f19006e3c8c01e801c8007007c79b80651e5600dc0018f22804f007c79b802700823c8a01bc01f00823cda013c295003e3cdc01b805e803f019c013801f1e45019e01387831e45010e0138f2307be0c5c79d40278086009c795403d9e76019c34e81591e6d007e01e801f1e5500f679d86970079007e141801e806f028c01b8f2a80bf0194795800380063cea01bc037004e3cda01bc3f11e75009e79d800300ce0072001c02700060fc479b40278c5e3cf46788417004e380429d82d300e6394c049854d1e6d009e67884170c3a00dc1f880e513023cda001c05f00de3c64001802700fd000e201800280df3b9401cc32d007101ae019806080cf00d402680071a6d011602581d8808700cc02f400380ce3cac67880031e3202a41698f230c5e3cf429d8e5305a21aba001cf2b007a3b94795800306ae004434b802501da010c15d807f00bd010e7958cf11e46105c34b861d0126050c275815f0d5e252c26782151ca6143c022400399e23b9469b806b1e4600d420b862f1e7a000c79c8455039a010a001c697104a000c31186970e0605240ad821500960b640ec814304c201c2035c0250079019e138803880bf05840ec4057819600d479b40439e46194469b84b5044e0e52020c04109023cf2020c065019900f63178f3c8073101469b401f9a6e012c01981d8800f00240038615039e007a013c3fb1e31007e01383c9078200f4015804307ca074c00283e300f6043c072836913ba088401c814f115a02d400f833d119500e60ec8549034e151a00fc02b007a0f8c1f281d301ca043c01383c90782010c1b488d706d60aec1ef83e9065600140048057003e050401c88b1020a035c09781c11bfa382c70080771c0900e615d83c902ea0f041b483e307ca074c072810f0c2e185408480f900820d2c19f86c5052e3c72013c35707ca074c015803d07c60394087807b0012015c00f805f04722164037821f04ee07b41c0837d11d601e445888cb029a16a4013803911b222b42a7833303b9017e052811b0442044c03383a7117202b433f84bb07ea074c00283e107c60764251818f0bb204fc2a4403d8056074c01e81d907c601a201ec02b00d6038404f805f01ce00f41098322807b0f940e983df07c218540ab8153007a06b202fc06b029e017a035c0a10366059202fc0430646017c2838165061a01aa015c043012200ac03e89dd06ae06e40ea814f00d6017a03ec26101720f147dd406f8792028442c406d8ee6277411c809c80d70c8c12486170eaa1914379405f8172074c0028323049201ac4c4813b00be0794190406b834604e404b402b805601ac1f0806c80d70f841f182ac80cf216411083a50149017e002814f008b0cfc09d402b8122010c30b802b077e0f0418d804505ca0b8c1c583b313a501160158335012200ac18d813703da010c1f2800507c6011402f806700f6043c037807d07460e94035813f017e103a03ec3e104420ebc04d406f877e04dc11e845707be0f9421281ed07c20f8c03d810f0b7e01bc03583af0746026a035c3e3026e0f94087807c80cf04dc048802b06360114021805f03da01ac03385b104be01f611083a50132232c45488c7117202242d04067877e061a02fc3e5000a0f7c30b80090296042c08281f90ad5011630b86150e06048c0bc866500cd00ae0488095008a00ac03e8859014900ae022809100860f7c30a83e30012030c0528385070e0e2405e808100f205f405f805f0055030e04a8091008600240a78705068a0f3c347821d03da0d14023841305760f9400283df07c20f8c111822106a2030c08384eb06aa18cc7b881951ee615dc4348f50818704dc1f283df07c20f8c00f80f50c66030c7ab8e0d1eaa3d440aa8f5881eb0aec0f680f503c61d0a03ec30d029e01f207ac3450a82230c0a388aa817b052c021800507be18541f180090792) (q (ReplayFast.packedGroup 6 0x5c0888043005233b421882b301a500a600080350026132c00b811100860b5c01480d2801f010c00984cb002e04444d080170026074c0008035035e006479a851700363bbc2658111005e382c042800f19ee008449f84d509d6159401f80e4803700640e980130996005c088803d0a2e00e400d84d51d3e0144072860d03b1006e0e98019007200f401a801b0026005c002802119ee10c43c784eb003a04341598f4f01de382a01cc01903a600e400e4041802e004c28b80350032074c0178001008100e600b8013007a145c01a801903a600bc0008039008324fc40084d509d6000c2b2803f880210241bc900c8073006400b81d3022200fc001860d007203c201fc8450d06004c00b8021000a00bc00c80f7006a074c00d80530aee07644ee83510f6211ac70481c719e900f60008035035e00640e98f3503a6000401a81af00323a4c0008035035e00640e9801b0026005c1ac857b08d600fc00e4039848e00d6009801903a600d40388e90803300f400c800d002600d401c804102fd00e600c86330c6200e43f3888b1086006c0098035099606540928eb106b226b42bd87190a1e1d2450e841a8083210c4f9800b001a004c01a84cb09b601ec26a80550a1e10440288118807b006431987eb0c6200e60068013006a00e4102807a8073004c00d801705e60a7c0068035005e00141ac8039001606847c34039802600d477d83131df9006e00980350996010c00d863300723d440b1803300a6108201cc01b003300640218013099600e200dc1d30026132c021802f000a000402f81af1e2e18bc78f80f70039004e020803d002601940218367003600f2011c00d03c2085411483c903f6048a009c02f007a0104006806500260b9c0c24013808218cc020803d00ca00bc00982e706ed004e023802307ce010400b82c100160bcc01e80650002014423487470c620134039822300920174688808f0025012601e80cb00ca00bc10f82e7033236f2023c017007a032c03281111bda014402a8d5f0c1a386a020c1d3007a019401780411d260b9c13e4041807a007c02d8060807f00bc00280f71e6500f6020803d040200fc020805500a2011c7c5816f1b6d011e319803d83a600f4792803f01aa219c02a805100ae05bc0ec403d807e074c06a8867007a010c02081d3008e005c088800501be012439c819b021e0394192853d055208945584041808e04cc01f81d300820afc00c8126808f010c01f80d507e601540288f6102de36a2022cf01001a3cb201fc043007100a601f80288073286400b4023802e008c02282c1008e01b4179863305361fac2f6863108d20a8c0f9803900e701940178005125233fa036c12d0093074c00e404780ca00bc023818d03a60b9c0464047802e0bcc03286331d6201443a385f71b6101160118043008a0194021802f03a60b9c1b38f16808b00bc0e9863305ce05ca01cc00108621e3c1ea80468047005c0218526802f005c0678049004601cc01c80230092005c06380cf0086011470886330591011601c800d0092005c0678043008a3bd4099824a808b012403b804500ea0a444f9804900aa0a9a022c2c1026601dc01c800b00da012400b80cf00ea01147cd40778072010c03b406d8072008c0248017019e010c0368eb500ef080c31980a680db008c0248017019e01b4039c0751ee627cc120406d80720124021826700e6010c13380390092005c06781350086099c01c800d0046012400b80cf00ea3c04005842b06b206d402681f500a2351c67e8db7017201b203ac6330073008c02481d3002e033c021896100be3a5c01c8449058201fc030404587fa0d643f5874101f606d201cc1d3002e033c0248e97008a014402a81d903e200e2022c20f002e033c02481d31d2e00bc42b803c8047074c00b80cf008a0124011806b82620702011c023009201ac00b80cf0092008c02280df0c662232035c633027901160118049002e033c0358045001a092a022c06b0092074c00b80cf1d2e0114224406b83a6070c03d801f038601ec02a806a80e718cc411406b8092005c06780230639019e7b082c11c4901260248001035e019c024801713e600d402180c7001a01ec0d48043014600d4006846d0016015470b8cf91f0207d41c9406783a600d4748806b0093074c03380710c660122033c0490c66074c0338e9d03a6289c00e40678c5e01260e9802f00923a4c03386311d86144c762406783a602ec7494049806a074c00b80cf00923c8420d8337006a00bc31885131eed01260e98049001a019c0b3404980e6074c02480df07dd012600b80cf00e601240288043002e033c03980750262369203ac017019e01cc03a81b1026236fa03ac017019e01cc06380750262357a03ac02f05820ef42758fe1009a04c4688407383a6005c063807300a2015477f800304b636d470d800b05823e4c14e87e31f8e17dc0e5407383a6003400f4067846a0fba00bc067002e01cc03a80771cce04cc734407780aa01d403380770266029a03bc0171c7501d60e980170f5e00d40e9802f0c6601e2033c0170086396c01a806703a601d200bc0730086005c26580d301aa006444181d3002e010c26580d300320e7a00bc017005e01dc0e980799caa0b9c13140778c66005a03ac6331c99005e0e98171002e010c00c80d2802f00bc318801680e7) (ReplayFast.packedGroup 5 0x82002c0030c66000411186970ee600340748005088a01a2002c4431b69000600180050c66000400b80111ea204940ca80271ee23dd42bb80350576024c09184eb0e5e0d741a889dd005d00d60298741116636c2017c0531b61009e1f1801983363dd2008c0030c6600040088367004e3d5400c8da500a23a8a013cf5b03d61c0c7ac808b0292104c0f9804f157634fc22381968023000400883e30032008600186310c66273c0cd836e802300140018011000618c4304401d800618c431980551d8900460058633001a09347c980110e820aec7c7812301261cbc275808706b900461ac807a800b002400186310c66000400b8f57008a3e640058f9b003a351c75f8359000a088c3a08f970e660aec34b8703047a05e2002c0090c66005c3188f99003a351c005801106ae1dcc0ba8005016500760048f73003a088c3b98026803b002400e858b1f2a1a3c0108f96804f012c6db40218012144c06080af1f16104c0f9816c803b00247cb87330a2607ac7c5400180060074000800d064d000600e80210c660034000824d1a89008600e8017000618cc31882ad009e0be47d0835700221a7413282d30632187418b802107420d7c00380a50e0e0cfc055401d804e000c00686330c6200741b74027800618cc0068027003a000411f4027809a009c015c0090261009e319802700023442013c6330002102a00fc6210c3e3bda00cc003036200343b989dd04c2126c0f8837f01d63eec0d5400f800618cc00680191dfd00260018633003e009c01a89dd0ee60dfc1f2802f0c320034032802b005a002c00c801d001e09e40f88009035500d603281811b4900be01380030c6618c430986a900c500b621b80d9000500ae01380030c66003403281ed1de200740154027800618cc318800d00ca0f940138f070d4221d430c402b81b23bfa013c01f004e00ac30e807f089d009e16080270057000c319863100ca0b9c1f88fa0804f007c0018633001a01941f2861d1362113c01581f1049a266a00fc051000618cc03283f11d8500660018633055a038c7aa400383a600b400c8003003e00dc013838e803f007c73e402d838600641268002803f006400f401d83e2001402c401983a600641f8801c803300640e9806a80030004016402b80022baa014c00108f5008600081428037000484d401983a6132c09881d913e6006400e83e30c5e01bc0cd8e9c803301447494017800214fa009c0b10249003e06e8130800f00340154005800e000600080050f2e074c00c801c8003074c00c801d005e00a4007801b000200d40d7801903a6004c00b8ee300420102017c01b006a00640e980130996)))) (q (q (ReplayFast.packedGroup 4 0xa542d089ab03ad006e00b80150016000415f80db0826006c4e5802107da205c029884120da359a010c017002a000415f89cb03fe007602983908037005c00a80db0826008415f4017804e0a5400b89f301460004318801d1c523414160801a803b00744f9800101b6104c01481ff1c4d00a6013801700430b0427689a300761fac010401d804e0a544f980a307c20074014802f033639ca017c2c108d2066c6814029803a0a540008cdf1bba11a40cd8338804f0a5400b89f3014618c4006800119de07b46fd8f0d0822272c431850f1c9617cc17986ea8043078c0f4401b9176072200bc9f300120f9c318800d052a00047848fa9014638940338d0103ea11a42cc8e7105de07fc06d8029084a05f407e815d14a5004e001802d002e27cc00981ff1ef9005e211874b0006005c02589f3001a07b41788631052a000400d801d004a39cc681833908d1007631880011c5239d417f8d04803716941418d56802f108c0018631002e16944f980b70819005e001800d03da000400b82c105e227cc00681ed1ad611a466b401793e63582008c0011ab211a466a40058c66000a000c1d300020f8400d8001006627cc10540018012000c0068633000207b40988396800300041118773000a000c31989ce800b000411187730006001400e82ad07c6) (ReplayFast.packedGroup 3 0x5ec1568f8f1f1a1c0c07b8805047a0524045800704be08c427481be80170d5c00980090a3a206c422802d0006002c00880050ca2005c156899b1f1e03dc01280071ee2008c19d87a2802f0f8c07f8247002b001400c8124801300240168003002218c40028f991f160f8c0cd8f96802700140088003001a00c4009801f1dee0f7c07b8011000600340028f0480270024001800d000a00040088df903da011401687251dfd0046001800d08da000c0098017057e0c7c0018013002e0afc0008011002a0f84019819b0039004600180130036005c15f8295048a26d40108053002100860018013002e014c00b80150002)) (q (ReplayFast.packedGroup 2 0xf8c21b805108b6066c0a8400783a60006001800500220004003867b005a386c1f1819b1c3d001e00982c100fe0024009802d000a004400186310a3a001c0c9800b0c2618544cd84150f060052005c00b009636d4289844e801735142898d4a800f004c004851d1036211401680110006002c1ab8005002e) (q (ReplayFast.packedGroup 1 0x26002800707c200240198317089d0026001800d00d227cc0028007800600340038009049a003a004c0030056002400186311d8a0f8c0cd8ec28013) (ReplayFast.packedGroup 0 0x607840008631005a0024002800707c227cc7b3819b1ec9)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32118 : (runProg 6 (evenMask 217) (s32118,get4 s32118 0) p32118).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H3_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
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
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z641 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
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
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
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
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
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
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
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
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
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
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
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
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1479 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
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
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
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
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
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
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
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
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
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
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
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
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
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
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2463 := (m.upC 47 0 [45, 63] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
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
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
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
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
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
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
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
  have Z3128 := (m.lowC 60 0 [61, 62, 56, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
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
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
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
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 62] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [15, 63] 0 1 (by decide))
  have Z5926 := (m.poolC false [40] [15, 63] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5946 := (m.poolC false [58] [15, 63] 0 1 (by decide))
  have Z5950 := (m.poolC false [60] [15, 63] 0 1 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [63] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 60] [63] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [63] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 12] [63] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [63] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [15] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 60] [63] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 12] [63] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [63] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [63] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 36] [63] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6296 := (m.poolC false [12, 17] [63] 0 1 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 24] [63] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [15] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [15] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 33] [63] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6514 := (m.poolC false [24, 53] [15] 1 0 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6522 := (m.poolC false [24, 57] [15] 1 0 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6526 := (m.poolC false [24, 58] [15] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [15] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 36] [15] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [63] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [15] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 57] [15] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 60] [15] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6634 := (m.poolC false [40, 53] [15] 1 0 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6642 := (m.poolC false [40, 57] [15] 1 0 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [15] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6702 := (m.poolC false [57, 58] [15] 1 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [12, 36, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [12, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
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
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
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
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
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
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  intro h5 h9 h50 h51 h57 h58 h67 h77 h85 h116 h119
  have u5 := posOk (f:=f) (i:=5) ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mpr h5)
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u5 (R u1 Z4 1) 5)
  have u3 := (R u5 (R u1 Z8 1) 5)
  have u17 := (R u5 (R u1 Z13 1) 5)
  have u33 := (R u5 (R u1 Z14 1) 5)
  have u69 := (R u5 Z194 5)
  have u21 := (R u85 Z1042 85)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u53 := (R u51 (R u49 Z2495 49) 51)
  have u115 := (R u51 Z2575 51)
  have u52 := (R u116 Z2628 116)
  have u117 := (R u119 (R u113 (R u85 Z2720 85) 113) 119)
  have u55 := (R u119 Z2787 119)
  have u81 := (R u113 (R u85 (R u65 Z875 65) 85) 113)
  have good : Claims4 f s32118 := ⟨⟨⟨⟨⟨⟨(R u65 Z21 65),Z3613,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u116 Z1022 116),Z5213,(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨Z1763,(R Z6306 u77 77),Z1763,Z1763⟩,⟨(R u112 Z2478 112),Z7219,(R u112 Z2478 112),(R u112 Z2478 112)⟩⟩,⟨⟨(R Z298 u69 69),Z3862,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u96 Z1232 96),Z5540,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z1978,Z6542,Z1978,Z1978⟩,⟨(R u119 (R (R Z2836 u115 115) u117 117) 119),(R Z7402 u77 77),(R u119 (R (R Z2836 u115 115) u117 117) 119),(R u119 (R (R Z2836 u115 115) u117 117) 119)⟩⟩,⟨⟨Z504,Z4751,Z504,Z504⟩,⟨Z1384,Z5857,Z1384,Z1384⟩,⟨Z2182,Z6856,Z2182,Z2182⟩,⟨(R (R Z3078 u52 52) u58 58),Z7532,(R (R Z3078 u52 52) u58 58),(R (R Z3078 u52 52) u58 58)⟩⟩,⟨⟨Z697,Z5017,Z697,Z697⟩,⟨(R u96 Z1548 96),Z6114,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2326,(R Z7080 u77 77),Z2326,Z2326⟩,⟨Z3339,Z7747,Z3339,Z3339⟩⟩⟩,⟨⟨⟨Z158,Z3651,Z158,Z158⟩,⟨(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),Z5256,(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117)⟩,⟨Z1846,(R Z6346 u77 77),Z1846,Z1846⟩,⟨(R u116 (R u113 Z2552 113) 116),Z7263,(R u116 (R u113 Z2552 113) 116),(R u116 (R u113 Z2552 113) 116)⟩⟩,⟨⟨Z354,Z3885,Z354,Z354⟩,⟨Z1281,Z5666,Z1281,Z1281⟩,⟨(R u119 Z2023 119),Z6594,(R u119 Z2023 119),(R u119 Z2023 119)⟩,⟨(R u113 Z2933 113),(R Z7434 u77 77),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z4794,(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨Z1408,Z5951,Z1408,Z1408⟩,⟨Z2217,Z6924,Z2217,Z2217⟩,⟨Z3147,Z7588,Z3147,Z3147⟩⟩,⟨⟨Z767,Z5069,Z767,Z767⟩,⟨(R u96 Z1599 96),Z6164,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u48 Z2360 48),Z7106,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3433,(R Z7794 u58 58),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R Z188 u67 67),Z3703,(R Z188 u67 67),(R Z188 u67 67)⟩,⟨Z1138,Z5303,Z1138,Z1138⟩,⟨(R (R Z1920 u69 69) u117 117),Z6398,(R (R Z1920 u69 69) u117 117),(R (R Z1920 u69 69) u117 117)⟩,⟨(R u116 Z2672 116),(R Z7300 u77 77),(R u116 Z2672 116),(R u116 Z2672 116)⟩⟩,⟨⟨Z403,Z4296,Z403,Z403⟩,⟨Z1315,Z5712,Z1315,Z1315⟩,⟨(R u112 Z2070 112),Z6652,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z2992,(R Z7456 u77 77),Z2992,Z2992⟩⟩,⟨⟨Z565,Z4900,Z565,Z565⟩,⟨(R u96 Z1445 96),Z6012,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2241,Z6984,Z2241,Z2241⟩,⟨Z3206,Z7613,Z3206,Z3206⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5120,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u96 Z1644 96),(R Z6222 u58 58),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u48 Z2402 48),Z7145,(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3488⟩⟩,⟨⟨⟨Z262,Z3764,Z262,Z262⟩,⟨(R u119 (R u85 Z1190 85) 119),Z5414,(R u119 (R u85 Z1190 85) 119),(R u119 (R u85 Z1190 85) 119)⟩,⟨Z1954,Z6448,Z1954,Z1954⟩,⟨(R (R Z2759 u50 50) u53 53),Z7346,(R (R Z2759 u50 50) u53 53),(R (R Z2759 u50 50) u53 53)⟩⟩,⟨⟨(R (R Z481 u2 2) u9 9),Z4652,(R (R Z481 u2 2) u9 9),(R (R Z481 u2 2) u9 9)⟩,⟨Z1353,Z5801,Z1353,Z1353⟩,⟨Z2125,(R Z6764 u77 77),Z2125,Z2125⟩,⟨Z3026,(R Z7488 u77 77),Z3026,Z3026⟩⟩,⟨⟨Z621,Z4935,Z621,Z621⟩,⟨(R u85 Z1501 85),Z6052,(R u85 Z1501 85),(R u85 Z1501 85)⟩,⟨(R u112 Z2286 112),Z7045,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨(R u48 (R u32 Z3274 32) 48),Z7705,(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨Z936,Z5152,Z936,Z936⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6258,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u112 Z2436 112),(R Z7185 u58 58),(R u112 Z2436 112),(R u112 Z2436 112)⟩,Z3546⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3617,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u116 Z1028 116),Z5233,(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨Z1796,(R Z6314 u77 77),Z1796,Z1796⟩,⟨(R u112 Z2482 112),Z7225,(R u112 Z2482 112),(R u112 Z2482 112)⟩⟩,⟨⟨Z308,Z3868,Z308,Z308⟩,⟨(R u96 Z1241 96),Z5592,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2004,(R Z6560 u58 58),Z2004,Z2004⟩,⟨(R (R Z2862 u52 52) u55 55),(R (R Z7408 u58 58) u77 77),(R (R Z2862 u52 52) u55 55),(R (R Z2862 u52 52) u55 55)⟩⟩,⟨⟨Z508,Z4758,Z508,Z508⟩,⟨Z1394,Z5863,Z1394,Z1394⟩,⟨Z2186,(R Z6886 u77 77),Z2186,Z2186⟩,⟨Z3101,Z7539,Z3101,Z3101⟩⟩,⟨⟨(R Z721 u77 77),Z5053,(R Z721 u77 77),(R Z721 u77 77)⟩,⟨(R u96 Z1558 96),Z6130,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z2335,Z7087,Z2335,Z2335⟩,⟨Z3357,Z7768,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R (R Z162 u2 2) u3 3),Z3661,(R (R Z162 u2 2) u3 3),(R (R Z162 u2 2) u3 3)⟩,⟨Z1115,Z5262,Z1115,Z1115⟩,⟨(R u116 Z1852 116),Z6358,(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨(R u113 Z2556 113),Z7270,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z360,Z4032,Z360,Z360⟩,⟨Z1292,Z5678,Z1292,Z1292⟩,⟨(R u48 Z2039 48),(R Z6618 u58 58),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R u113 Z2939 113),(R Z7439 u77 77),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z544,Z4848,Z544,Z544⟩,⟨Z1412,Z5962,Z1412,Z1412⟩,⟨Z2225,(R Z6938 u77 77),Z2225,Z2225⟩,⟨(R Z3155 u117 117),Z7595,(R Z3155 u117 117),(R Z3155 u117 117)⟩⟩,⟨⟨(R Z772 u77 77),Z5078,(R Z772 u77 77),(R Z772 u77 77)⟩,⟨(R u96 Z1603 96),Z6172,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u48 Z2364 48),Z7121,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3439,Z7801,Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R Z192 u67 67),Z3710,(R Z192 u67 67),(R Z192 u67 67)⟩,⟨(R Z1169 u21 21),Z5308,(R Z1169 u21 21),(R Z1169 u21 21)⟩,⟨Z1927,Z6410,Z1927,Z1927⟩,⟨(R u116 (R Z2676 u115 115) 116),(R Z7306 u77 77),(R u116 (R Z2676 u115 115) 116),(R u116 (R Z2676 u115 115) 116)⟩⟩,⟨⟨(R u65 Z440 65),Z4424,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1336,Z5727,Z1336,Z1336⟩,⟨(R u112 Z2076 112),Z6686,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z2996,(R Z7461 u77 77),Z2996,Z2996⟩⟩,⟨⟨Z591,Z4908,Z591,Z591⟩,⟨(R u96 Z1456 96),Z6026,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u48 Z2254 48),Z7004,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3211,(R Z7624 u58 58),Z3211,Z3211⟩⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z5132,(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨(R u96 Z1648 96),Z6230,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u48 Z2407 48),(R Z7155 u58 58),(R u48 Z2407 48),(R u48 Z2407 48)⟩,Z3495⟩⟩,⟨⟨⟨Z285,Z3823,Z285,Z285⟩,⟨(R u119 Z1194 119),Z5459,(R u119 Z1194 119),(R u119 Z1194 119)⟩,⟨Z1958,Z6500,Z1958,Z1958⟩,⟨Z2779,Z7362,Z2779,Z2779⟩⟩,⟨⟨Z488,Z4700,Z488,Z488⟩,⟨Z1357,Z5809,Z1357,Z1357⟩,⟨Z2135,(R Z6788 u77 77),Z2135,Z2135⟩,⟨Z3035,Z7496,Z3035,Z3035⟩⟩,⟨⟨Z628,Z4947,Z628,Z628⟩,⟨(R Z1515 u77 77),Z6066,(R Z1515 u77 77),(R Z1515 u77 77)⟩,⟨Z2302,Z7055,Z2302,Z2302⟩,⟨(R u112 (R u96 Z3300 96) 112),Z7711,(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨Z967,Z5164,Z967,Z967⟩,⟨Z1723,Z6266,Z1723,Z1723⟩,⟨(R u48 Z2460 48),(R Z7191 u77 77),(R u48 Z2460 48),(R u48 Z2460 48)⟩,Z3559⟩⟩⟩,⟨⟨⟨⟨(R u65 Z66 65),Z3632,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u116 Z1034 116),Z5240,(R u116 Z1034 116),(R u116 Z1034 116)⟩,⟨(R (R Z1817 u67 67) u115 115),(R Z6322 u77 77),(R (R Z1817 u67 67) u115 115),(R (R Z1817 u67 67) u115 115)⟩,⟨(R u112 Z2487 112),Z7241,(R u112 Z2487 112),(R u112 Z2487 112)⟩⟩,⟨⟨Z320,Z3875,Z320,Z320⟩,⟨(R u96 Z1247 96),Z5610,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2014,Z6570,Z2014,Z2014⟩,⟨(R u119 (R u116 Z2872 116) 119),(R Z7413 u77 77),(R u119 (R u116 Z2872 116) 119),(R u119 (R u116 Z2872 116) 119)⟩⟩,⟨⟨Z512,Z4771,Z512,Z512⟩,⟨Z1400,Z5870,Z1400,Z1400⟩,⟨Z2193,Z6892,Z2193,Z2193⟩,⟨Z3115,Z7547,Z3115,Z3115⟩⟩,⟨⟨Z736,Z5060,Z736,Z736⟩,⟨(R u32 Z1573 32),Z6138,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R Z2344 u77 77),Z7096,(R Z2344 u77 77),(R Z2344 u77 77)⟩,⟨Z3397,Z7774,Z3397,Z3397⟩⟩⟩,⟨⟨⟨Z179,Z3672,Z179,Z179⟩,⟨(R u85 Z1125 85),Z5266,(R u85 Z1125 85),(R u85 Z1125 85)⟩,⟨(R u116 Z1860 116),Z6366,(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R u51 (R u49 Z2590 49) 51),(R Z7290 u58 58),(R u51 (R u49 Z2590 49) 51),(R u51 (R u49 Z2590 49) 51)⟩⟩,⟨⟨Z375,Z4172,Z375,Z375⟩,⟨(R Z1301 u81 81),Z5693,(R Z1301 u81 81),(R Z1301 u81 81)⟩,⟨(R u48 Z2047 48),Z6626,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z2979,(R Z7444 u77 77),Z2979,Z2979⟩⟩,⟨⟨Z551,Z4861,Z551,Z551⟩,⟨(R u32 Z1420 32),(R Z5970 u77 77),(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2232,(R Z6945 u77 77),Z2232,Z2232⟩,⟨Z3166,(R Z7602 u58 58),Z3166,Z3166⟩⟩,⟨⟨Z777,Z5097,Z777,Z777⟩,⟨(R u96 Z1607 96),Z6184,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u112 Z2378 112),Z7128,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3454,(R Z7816 u58 58),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u5 (R u1 Z205 1) 5),Z3733,(R u5 (R u1 Z205 1) 5),(R u5 (R u1 Z205 1) 5)⟩,⟨(R u119 (R u85 Z1178 85) 119),Z5342,(R u119 (R u85 Z1178 85) 119),(R u119 (R u85 Z1178 85) 119)⟩,⟨Z1934,Z6420,Z1934,Z1934⟩,⟨Z2734,Z7323,Z2734,Z2734⟩⟩,⟨⟨(R u65 Z452 65),Z4492,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1342,Z5744,Z1342,Z1342⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),(R Z6708 u58 58),(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨(R u51 Z3004 51),(R Z7469 u77 77),(R u51 Z3004 51),(R u51 Z3004 51)⟩⟩,⟨⟨Z600,Z4915,Z600,Z600⟩,⟨Z1466,Z6036,Z1466,Z1466⟩,⟨(R u48 Z2261 48),Z7009,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨(R Z3235 u55 55),Z7688,(R Z3235 u55 55),(R Z3235 u55 55)⟩⟩,⟨⟨Z922,Z5140,Z922,Z922⟩,⟨(R u96 Z1652 96),Z6238,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2428 112),(R Z7171 u58 58),(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3505⟩⟩,⟨⟨⟨Z290,Z3830,Z290,Z290⟩,⟨(R u32 Z1210 32),Z5478,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z1969,Z6508,Z1969,Z1969⟩,⟨(R Z2783 u117 117),Z7370,(R Z2783 u117 117),(R Z2783 u117 117)⟩⟩,⟨⟨Z495,Z4732,Z495,Z495⟩,⟨Z1371,Z5814,Z1371,Z1371⟩,⟨(R Z2162 u58 58),Z6810,(R Z2162 u58 58),(R Z2162 u58 58)⟩,⟨(R Z3046 u115 115),Z7513,(R Z3046 u115 115),(R Z3046 u115 115)⟩⟩,⟨⟨(R u5 Z638 5),Z4985,(R u5 Z638 5),(R u5 Z638 5)⟩,⟨(R u32 Z1523 32),(R Z6092 u58 58),(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2308,(R Z7069 u77 77),Z2308,Z2308⟩,⟨Z3318,Z7733,Z3318,Z3318⟩⟩,⟨⟨(R (R (R Z988 u67 67) u81 81) u115 115),Z5183,(R (R (R Z988 u67 67) u81 81) u115 115),(R (R (R Z988 u67 67) u81 81) u115 115)⟩,⟨Z1749,(R Z6284 u58 58),Z1749,Z1749⟩,⟨(R u48 Z2465 48),(R Z7195 u77 77),(R u48 Z2465 48),(R u48 Z2465 48)⟩,Z3566⟩⟩⟩,⟨⟨⟨⟨(R u65 Z70 65),Z3639,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u85 (R (R Z1089 u69 69) u81 81) 85),Z5247,(R u85 (R (R Z1089 u69 69) u81 81) 85),(R u85 (R (R Z1089 u69 69) u81 81) 85)⟩,⟨Z1825,(R (R Z6338 u58 58) u77 77),Z1825,Z1825⟩,⟨(R (R (R u113 (R Z2521 u81 81) 113) u115 115) u117 117),Z7250,(R (R (R u113 (R Z2521 u81 81) 113) u115 115) u117 117),(R (R (R u113 (R Z2521 u81 81) 113) u115 115) u117 117)⟩⟩,⟨⟨(R (R Z349 u67 67) u69 69),Z3880,(R (R Z349 u67 67) u69 69),(R (R Z349 u67 67) u69 69)⟩,⟨(R (R Z1275 u9 9) u17 17),Z5652,(R (R Z1275 u9 9) u17 17),(R (R Z1275 u9 9) u17 17)⟩,⟨Z2018,Z6576,Z2018,Z2018⟩,⟨(R u113 Z2924 113),(R Z7418 u77 77),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z531,Z4779,Z531,Z531⟩,⟨Z1404,Z5926,Z1404,Z1404⟩,⟨Z2205,Z6899,Z2205,Z2205⟩,⟨(R (R Z3131 u53 53) u57 57),Z7580,(R (R Z3131 u53 53) u57 57),(R (R Z3131 u53 53) u57 57)⟩⟩,⟨⟨Z740,Z5065,Z740,Z740⟩,⟨(R u32 Z1578 32),Z6152,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u48 Z2349 48),Z7100,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3420,Z7780,Z3420,Z3420⟩⟩⟩,⟨⟨⟨Z184,Z3688,Z184,Z184⟩,⟨(R u85 Z1129 85),Z5284,(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨(R u5 Z1875 5),(R Z6390 u58 58),(R u5 Z1875 5),(R u5 Z1875 5)⟩,⟨(R u116 Z2667 116),(R Z7296 u77 77),(R u116 Z2667 116),(R u116 Z2667 116)⟩⟩,⟨⟨Z380,Z4236,Z380,Z380⟩,⟨(R Z1306 u81 81),Z5700,(R Z1306 u81 81),(R Z1306 u81 81)⟩,⟨(R u112 Z2061 112),(R Z6642 u58 58),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z2988,(R Z7451 u77 77),Z2988,Z2988⟩⟩,⟨⟨(R Z560 u67 67),Z4866,(R Z560 u67 67),(R Z560 u67 67)⟩,⟨(R u32 Z1431 32),Z5990,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2237,Z6964,Z2237,Z2237⟩,⟨Z3182,Z7607,Z3182,Z3182⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5110,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u32 Z1633 32),Z6200,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u112 Z2388 112),Z7140,(R u112 Z2388 112),(R u112 Z2388 112)⟩,Z3462⟩⟩,⟨⟨⟨(R u5 Z249 5),Z3760,(R u5 Z249 5),(R u5 Z249 5)⟩,⟨(R u85 Z1186 85),Z5363,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨Z1948,(R Z6438 u58 58),Z1948,Z1948⟩,⟨Z2754,Z7330,Z2754,Z2754⟩⟩,⟨⟨Z472,Z4572,Z472,Z472⟩,⟨Z1349,Z5752,Z1349,Z1349⟩,⟨Z2113,(R Z6745 u58 58),Z2113,Z2113⟩,⟨(R u51 Z3008 51),(R Z7481 u77 77),(R u51 Z3008 51),(R u51 Z3008 51)⟩⟩,⟨⟨Z614,Z4926,Z614,Z614⟩,⟨Z1485,(R Z6044 u77 77),Z1485,Z1485⟩,⟨(R u112 Z2275 112),Z7037,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨(R u119 Z3254 119),Z7700,(R u119 Z3254 119),(R u119 Z3254 119)⟩⟩,⟨⟨(R Z931 u81 81),Z5145,(R Z931 u81 81),(R Z931 u81 81)⟩,⟨(R u96 Z1656 96),Z6250,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u112 Z2432 112),Z7177,(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3515⟩⟩,⟨⟨⟨(R Z294 u69 69),Z3858,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R u32 Z1219 32),Z5505,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z1974,(R Z6524 u58 58),Z1974,Z1974⟩,⟨(R u119 Z2823 119),Z7381,(R u119 Z2823 119),(R u119 Z2823 119)⟩⟩,⟨⟨Z499,Z4740,Z499,Z499⟩,⟨Z1380,Z5837,Z1380,Z1380⟩,⟨Z2172,Z6840,Z2172,Z2172⟩,⟨(R Z3051 u115 115),Z7523,(R Z3051 u115 115),(R Z3051 u115 115)⟩⟩,⟨⟨Z678,Z5002,Z678,Z678⟩,⟨(R u32 Z1534 32),Z6104,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2313,(R Z7074 u77 77),Z2313,Z2313⟩,⟨Z3331,Z7740,Z3331,Z3331⟩⟩,⟨⟨(R Z1013 u52 52),Z5189,(R Z1013 u52 52),(R Z1013 u52 52)⟩,⟨Z1757,(R Z6294 u77 77),Z1757,Z1757⟩,⟨(R u112 Z2474 112),Z7206,(R u112 Z2474 112),(R u112 Z2474 112)⟩,Z3578⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z3614,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u116 Z1024 116),Z5221,(R u116 Z1024 116),(R u116 Z1024 116)⟩,⟨Z1765,(R Z6308 u77 77),Z1765,Z1765⟩,⟨(R u112 Z2479 112),Z7220,(R u112 Z2479 112),(R u112 Z2479 112)⟩⟩,⟨⟨Z299,Z3863,Z299,Z299⟩,⟨(R u96 Z1235 96),Z5541,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z1988,Z6544,Z1988,Z1988⟩,⟨(R u119 (R Z2838 u115 115) 119),(R Z7403 u77 77),(R u119 (R Z2838 u115 115) 119),(R u119 (R Z2838 u115 115) 119)⟩⟩,⟨⟨Z505,Z4752,Z505,Z505⟩,⟨Z1385,Z5859,Z1385,Z1385⟩,⟨Z2183,(R Z6860 u58 58),Z2183,Z2183⟩,⟨(R u116 Z3080 116),Z7534,(R u116 Z3080 116),(R u116 Z3080 116)⟩⟩,⟨⟨Z714,Z5020,Z714,Z714⟩,⟨(R u96 Z1549 96),Z6118,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2327,(R Z7081 u77 77),Z2327,Z2327⟩,⟨Z3341,Z7753,Z3341,Z3341⟩⟩⟩,⟨⟨⟨Z159,Z3656,Z159,Z159⟩,⟨Z1095,Z5257,Z1095,Z1095⟩,⟨(R u116 Z1847 116),(R Z6348 u77 77),(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R u113 Z2553 113),Z7264,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z356,Z3886,Z356,Z356⟩,⟨Z1283,Z5671,Z1283,Z1283⟩,⟨Z2025,Z6602,Z2025,Z2025⟩,⟨(R u113 Z2934 113),(R Z7435 u77 77),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z539,Z4803,Z539,Z539⟩,⟨Z1409,Z5954,Z1409,Z1409⟩,⟨Z2218,(R Z6933 u77 77),Z2218,Z2218⟩,⟨Z3150,Z7589,Z3150,Z3150⟩⟩,⟨⟨Z768,Z5070,Z768,Z768⟩,⟨(R u96 Z1600 96),Z6166,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u48 Z2361 48),Z7118,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3434,(R Z7795 u58 58),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R Z189 u67 67),Z3704,(R Z189 u67 67),(R Z189 u67 67)⟩,⟨Z1140,Z5304,Z1140,Z1140⟩,⟨(R (R Z1922 u69 69) u117 117),Z6400,(R (R Z1922 u69 69) u117 117),(R (R Z1922 u69 69) u117 117)⟩,⟨(R u116 Z2673 116),(R Z7302 u77 77),(R u116 Z2673 116),(R u116 Z2673 116)⟩⟩,⟨⟨Z404,Z4304,Z404,Z404⟩,⟨(R Z1330 u58 58),Z5720,(R Z1330 u58 58),(R Z1330 u58 58)⟩,⟨(R u112 Z2071 112),(R Z6678 u58 58),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z2993,(R (R Z7458 u58 58) u77 77),Z2993,Z2993⟩⟩,⟨⟨Z567,Z4903,Z567,Z567⟩,⟨(R u96 Z1446 96),(R Z6018 u58 58),(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u48 Z2247 48),Z6992,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3207,(R Z7615 u58 58),Z3207,Z3207⟩⟩,⟨⟨Z883,Z5122,Z883,Z883⟩,⟨(R u96 Z1645 96),(R Z6224 u58 58),(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u48 Z2403 48),(R Z7149 u58 58),(R u48 Z2403 48),(R u48 Z2403 48)⟩,Z3489⟩⟩,⟨⟨⟨Z263,Z3813,Z263,Z263⟩,⟨Z1191,Z5417,Z1191,Z1191⟩,⟨Z1955,Z6494,Z1955,Z1955⟩,⟨Z2773,(R Z7350 u58 58),Z2773,Z2773⟩⟩,⟨⟨(R (R Z483 u2 2) u9 9),Z4656,(R (R Z483 u2 2) u9 9),(R (R Z483 u2 2) u9 9)⟩,⟨Z1354,Z5806,Z1354,Z1354⟩,⟨Z2130,Z6771,Z2130,Z2130⟩,⟨Z3028,Z7492,Z3028,Z3028⟩⟩,⟨⟨Z622,Z4939,Z622,Z622⟩,⟨(R u85 Z1503 85),Z6058,(R u85 Z1503 85),(R u85 Z1503 85)⟩,⟨(R u112 Z2287 112),(R Z7050 u58 58),(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨(R u48 (R u32 Z3280 32) 48),Z7707,(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨(R u51 Z945 51),Z5157,(R u51 Z945 51),(R u51 Z945 51)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6260,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u112 Z2437 112),Z7186,(R u112 Z2437 112),(R u112 Z2437 112)⟩,Z3553⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),Z3618,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1029,Z5235,Z1029,Z1029⟩,⟨(R Z1812 u115 115),(R Z6316 u77 77),(R Z1812 u115 115),(R Z1812 u115 115)⟩,⟨(R u112 Z2483 112),Z7226,(R u112 Z2483 112),(R u112 Z2483 112)⟩⟩,⟨⟨Z309,Z3869,Z309,Z309⟩,⟨(R u96 Z1242 96),Z5594,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u119 Z2006 119),Z6564,(R u119 Z2006 119),(R u119 Z2006 119)⟩,⟨(R (R Z2865 u52 52) u55 55),(R Z7409 u77 77),(R (R Z2865 u52 52) u55 55),(R (R Z2865 u52 52) u55 55)⟩⟩,⟨⟨Z509,Z4759,Z509,Z509⟩,⟨Z1395,Z5865,Z1395,Z1395⟩,⟨Z2187,Z6888,Z2187,Z2187⟩,⟨Z3105,(R Z7543 u58 58),Z3105,Z3105⟩⟩,⟨⟨Z723,Z5054,Z723,Z723⟩,⟨(R u96 Z1559 96),Z6132,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2338,Z7088,Z2338,Z2338⟩,⟨Z3393,Z7769,Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R (R Z163 u2 2) u3 3),Z3665,(R (R Z163 u2 2) u3 3),(R (R Z163 u2 2) u3 3)⟩,⟨Z1121,Z5263,Z1121,Z1121⟩,⟨(R u116 Z1854 116),Z6360,(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R u113 Z2557 113),(R Z7275 u58 58),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z365,Z4060,Z365,Z365⟩,⟨Z1293,Z5679,Z1293,Z1293⟩,⟨(R u48 Z2041 48),(R Z6620 u58 58),(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z2942,(R (R Z7441 u58 58) u77 77),Z2942,Z2942⟩⟩,⟨⟨Z545,Z4850,Z545,Z545⟩,⟨Z1413,Z5964,Z1413,Z1413⟩,⟨Z2229,(R Z6939 u77 77),Z2229,Z2229⟩,⟨(R Z3156 u117 117),Z7597,(R Z3156 u117 117),(R Z3156 u117 117)⟩⟩,⟨⟨(R Z773 u77 77),Z5083,(R Z773 u77 77),(R Z773 u77 77)⟩,⟨(R u96 Z1604 96),(R Z6174 u77 77),(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u112 Z2375 112),Z7123,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3445,(R Z7809 u58 58),Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u5 (R u1 Z195 1) 5),Z3716,(R u5 (R u1 Z195 1) 5),(R u5 (R u1 Z195 1) 5)⟩,⟨(R Z1173 u55 55),Z5309,(R Z1173 u55 55),(R Z1173 u55 55)⟩,⟨Z1930,Z6412,Z1930,Z1930⟩,⟨(R u116 (R Z2677 u115 115) 116),Z7312,(R u116 (R Z2677 u115 115) 116),(R u116 (R Z2677 u115 115) 116)⟩⟩,⟨⟨(R u65 Z441 65),Z4452,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1337,Z5733,Z1337,Z1337⟩,⟨Z2083,Z6688,Z2083,Z2083⟩,⟨Z2997,(R Z7463 u77 77),Z2997,Z2997⟩⟩,⟨⟨Z593,Z4909,Z593,Z593⟩,⟨(R u96 Z1457 96),Z6028,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u48 Z2255 48),(R Z7006 u58 58),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨(R Z3232 u55 55),(R Z7630 u58 58),(R Z3232 u55 55),(R Z3232 u55 55)⟩⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z5133,(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨(R u96 Z1649 96),Z6232,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u48 Z2408 48),Z7156,(R u48 Z2408 48),(R u48 Z2408 48)⟩,Z3496⟩⟩,⟨⟨⟨Z287,Z3827,Z287,Z287⟩,⟨Z1201,Z5463,Z1201,Z1201⟩,⟨Z1959,Z6502,Z1959,Z1959⟩,⟨Z2780,Z7363,Z2780,Z2780⟩⟩,⟨⟨Z489,Z4704,Z489,Z489⟩,⟨Z1358,Z5810,Z1358,Z1358⟩,⟨Z2136,(R Z6791 u77 77),Z2136,Z2136⟩,⟨Z3038,(R Z7498 u58 58),Z3038,Z3038⟩⟩,⟨⟨(R u5 Z632 5),Z4956,(R u5 Z632 5),(R u5 Z632 5)⟩,⟨(R u32 Z1520 32),Z6074,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2305,Z7060,Z2305,Z2305⟩,⟨(R u112 (R u96 Z3306 96) 112),Z7717,(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨(R (R Z984 u81 81) u115 115),Z5167,(R (R Z984 u81 81) u115 115),(R (R Z984 u81 81) u115 115)⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),Z6274,(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,⟨(R u48 Z2461 48),(R Z7192 u77 77),(R u48 Z2461 48),(R u48 Z2461 48)⟩,Z3560⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z3633,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u116 Z1035 116),Z5241,(R u116 Z1035 116),(R u116 Z1035 116)⟩,⟨Z1818,(R Z6324 u77 77),Z1818,Z1818⟩,⟨(R u113 Z2508 113),(R Z7245 u58 58),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z346,Z3876,Z346,Z346⟩,⟨Z1250,Z5624,Z1250,Z1250⟩,⟨(R u119 Z2015 119),Z6571,(R u119 Z2015 119),(R u119 Z2015 119)⟩,⟨(R u119 (R u116 Z2873 116) 119),(R Z7414 u77 77),(R u119 (R u116 Z2873 116) 119),(R u119 (R u116 Z2873 116) 119)⟩⟩,⟨⟨Z518,Z4773,Z518,Z518⟩,⟨Z1401,Z5871,Z1401,Z1401⟩,⟨Z2199,Z6893,Z2199,Z2199⟩,⟨Z3121,(R Z7549 u58 58),Z3121,Z3121⟩⟩,⟨⟨Z737,Z5061,Z737,Z737⟩,⟨(R u32 Z1574 32),Z6140,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R Z2345 u77 77),Z7097,(R Z2345 u77 77),(R Z2345 u77 77)⟩,⟨Z3399,Z7775,Z3399,Z3399⟩⟩⟩,⟨⟨⟨Z180,Z3675,Z180,Z180⟩,⟨(R u85 Z1126 85),Z5267,(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨(R u116 Z1863 116),Z6370,(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨(R u51 (R u49 Z2591 49) 51),(R Z7291 u58 58),(R u51 (R u49 Z2591 49) 51),(R u51 (R u49 Z2591 49) 51)⟩⟩,⟨⟨Z377,Z4200,Z377,Z377⟩,⟨(R Z1302 u81 81),Z5697,(R Z1302 u81 81),(R Z1302 u81 81)⟩,⟨(R u48 Z2048 48),Z6628,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z2984,(R Z7445 u77 77),Z2984,Z2984⟩⟩,⟨⟨Z554,Z4862,Z554,Z554⟩,⟨(R u32 Z1425 32),Z5974,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2234,Z6950,Z2234,Z2234⟩,⟨Z3167,Z7603,Z3167,Z3167⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5101,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u96 Z1608 96),Z6190,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u112 Z2385 112),Z7129,(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3455,Z7817,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u5 (R u1 Z207 1) 5),Z3756,(R u5 (R u1 Z207 1) 5),(R u5 (R u1 Z207 1) 5)⟩,⟨(R u119 Z1181 119),Z5345,(R u119 Z1181 119),(R u119 Z1181 119)⟩,⟨Z1937,Z6422,Z1937,Z1937⟩,⟨Z2748,Z7324,Z2748,Z2748⟩⟩,⟨⟨(R Z455 u77 77),Z4496,(R Z455 u77 77),(R Z455 u77 77)⟩,⟨Z1343,Z5745,Z1343,Z1343⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),Z6712,(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨Z3005,(R (R Z7471 u58 58) u77 77),Z3005,Z3005⟩⟩,⟨⟨Z605,Z4916,Z605,Z605⟩,⟨Z1476,Z6038,Z1476,Z1476⟩,⟨(R u112 Z2269 112),Z7011,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨(R Z3236 u55 55),Z7689,(R Z3236 u55 55),(R Z3236 u55 55)⟩⟩,⟨⟨Z923,Z5142,Z923,Z923⟩,⟨(R u96 Z1653 96),Z6240,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2429 112),Z7172,(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3510⟩⟩,⟨⟨⟨Z291,Z3831,Z291,Z291⟩,⟨(R u32 Z1212 32),Z5479,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z1971,Z6514,Z1971,Z1971⟩,⟨(R Z2784 u117 117),(R Z7374 u58 58),(R Z2784 u117 117),(R Z2784 u117 117)⟩⟩,⟨⟨Z496,Z4733,Z496,Z496⟩,⟨Z1374,Z5815,Z1374,Z1374⟩,⟨Z2166,(R Z6815 u58 58),Z2166,Z2166⟩,⟨(R Z3047 u115 115),Z7514,(R Z3047 u115 115),(R Z3047 u115 115)⟩⟩,⟨⟨(R Z641 u9 9),Z4986,(R Z641 u9 9),(R Z641 u9 9)⟩,⟨(R u32 Z1531 32),Z6094,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2310,(R Z7071 u77 77),Z2310,Z2310⟩,⟨Z3320,Z7734,Z3320,Z3320⟩⟩,⟨⟨Z989,Z5184,Z989,Z989⟩,⟨Z1750,Z6288,Z1750,Z1750⟩,⟨(R u48 Z2471 48),(R Z7197 u77 77),(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3572⟩⟩⟩,⟨⟨⟨⟨(R u65 Z71 65),Z3641,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R u85 (R Z1090 u81 81) 85) u117 117),Z5248,(R (R u85 (R Z1090 u81 81) 85) u117 117),(R (R u85 (R Z1090 u81 81) 85) u117 117)⟩,⟨(R Z1843 u52 52),(R (R Z6340 u58 58) u77 77),(R Z1843 u52 52),(R Z1843 u52 52)⟩,⟨(R u116 (R u113 Z2549 113) 116),Z7257,(R u116 (R u113 Z2549 113) 116),(R u116 (R u113 Z2549 113) 116)⟩⟩,⟨⟨(R Z351 u67 67),Z3881,(R Z351 u67 67),(R Z351 u67 67)⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z5658,(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨(R u119 Z2019 119),Z6584,(R u119 Z2019 119),(R u119 Z2019 119)⟩,⟨(R u113 Z2927 113),(R (R Z7420 u58 58) u77 77),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z4782,(R (R Z533 u3 3) u9 9),(R (R Z533 u3 3) u9 9)⟩,⟨Z1405,(R Z5942 u58 58),Z1405,Z1405⟩,⟨Z2209,Z6904,Z2209,Z2209⟩,⟨Z3135,Z7581,Z3135,Z3135⟩⟩,⟨⟨Z741,Z5066,Z741,Z741⟩,⟨(R u32 Z1579 32),(R Z6158 u58 58),(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u48 Z2350 48),Z7102,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3424,Z7781,Z3424,Z3424⟩⟩⟩,⟨⟨⟨Z185,Z3697,Z185,Z185⟩,⟨(R u85 Z1130 85),Z5287,(R u85 Z1130 85),(R u85 Z1130 85)⟩,⟨(R u5 Z1880 5),(R Z6392 u58 58),(R u5 Z1880 5),(R u5 Z1880 5)⟩,⟨(R u116 Z2668 116),(R Z7297 u77 77),(R u116 Z2668 116),(R u116 Z2668 116)⟩⟩,⟨⟨Z386,Z4240,Z386,Z386⟩,⟨Z1307,Z5704,Z1307,Z1307⟩,⟨(R u112 Z2064 112),(R Z6644 u58 58),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z2989,(R Z7452 u77 77),Z2989,Z2989⟩⟩,⟨⟨(R Z562 u67 67),Z4871,(R Z562 u67 67),(R Z562 u67 67)⟩,⟨(R u32 Z1432 32),Z5992,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2238,(R Z6968 u58 58),Z2238,Z2238⟩,⟨(R Z3184 u58 58),(R Z7609 u58 58),(R Z3184 u58 58),(R Z3184 u58 58)⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5115,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u32 Z1636 32),Z6202,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u112 Z2389 112),(R Z7142 u58 58),(R u112 Z2389 112),(R u112 Z2389 112)⟩,Z3464⟩⟩,⟨⟨⟨(R u5 Z251 5),Z3761,(R u5 Z251 5),(R u5 Z251 5)⟩,⟨(R u119 (R u85 Z1187 85) 119),Z5368,(R u119 (R u85 Z1187 85) 119),(R u119 (R u85 Z1187 85) 119)⟩,⟨Z1950,(R Z6440 u58 58),Z1950,Z1950⟩,⟨(R (R Z2756 u50 50) u53 53),Z7343,(R (R Z2756 u50 50) u53 53),(R (R Z2756 u50 50) u53 53)⟩⟩,⟨⟨Z475,Z4604,Z475,Z475⟩,⟨Z1350,Z5760,Z1350,Z1350⟩,⟨Z2119,Z6746,Z2119,Z2119⟩,⟨Z3009,(R Z7482 u77 77),Z3009,Z3009⟩⟩,⟨⟨Z616,Z4927,Z616,Z616⟩,⟨Z1489,Z6046,Z1489,Z1489⟩,⟨(R u112 Z2279 112),(R Z7038 u77 77),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨(R u119 Z3255 119),(R Z7702 u58 58),(R u119 Z3255 119),(R u119 Z3255 119)⟩⟩,⟨⟨(R Z932 u81 81),Z5146,(R Z932 u81 81),(R Z932 u81 81)⟩,⟨(R u96 Z1657 96),Z6252,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u112 Z2433 112),Z7179,(R u112 Z2433 112),(R u112 Z2433 112)⟩,Z3528⟩⟩,⟨⟨⟨(R Z295 u69 69),Z3859,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R u32 Z1221 32),Z5508,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z1975,Z6526,Z1975,Z1975⟩,⟨(R u119 Z2833 119),(R Z7395 u58 58),(R u119 Z2833 119),(R u119 Z2833 119)⟩⟩,⟨⟨Z500,Z4741,Z500,Z500⟩,⟨Z1381,Z5842,Z1381,Z1381⟩,⟨Z2177,Z6848,Z2177,Z2177⟩,⟨(R (R Z3074 u52 52) u58 58),Z7529,(R (R Z3074 u52 52) u58 58),(R (R Z3074 u52 52) u58 58)⟩⟩,⟨⟨Z680,Z5007,Z680,Z680⟩,⟨(R u32 Z1535 32),Z6106,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2314,(R Z7075 u77 77),Z2314,Z2314⟩,⟨Z3333,Z7741,Z3333,Z3333⟩⟩,⟨⟨(R Z1014 u52 52),Z5192,(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨Z1758,(R Z6296 u77 77),Z1758,Z1758⟩,⟨(R u112 Z2475 112),Z7207,(R u112 Z2475 112),(R u112 Z2475 112)⟩,Z3579⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z32 65),Z3615,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u116 Z1025 116),Z5224,(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨(R u51 Z1773 51),(R Z6310 u77 77),(R u51 Z1773 51),(R u51 Z1773 51)⟩,⟨(R u112 Z2480 112),Z7222,(R u112 Z2480 112),(R u112 Z2480 112)⟩⟩,⟨⟨Z300,Z3864,Z300,Z300⟩,⟨(R u96 Z1236 96),Z5583,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R Z2001 u55 55),Z6552,(R Z2001 u55 55),(R Z2001 u55 55)⟩,⟨(R u119 (R (R Z2839 u115 115) u117 117) 119),(R Z7404 u77 77),(R u119 (R (R Z2839 u115 115) u117 117) 119),(R u119 (R (R Z2839 u115 115) u117 117) 119)⟩⟩,⟨⟨Z506,Z4755,Z506,Z506⟩,⟨Z1389,Z5860,Z1389,Z1389⟩,⟨Z2184,Z6861,Z2184,Z2184⟩,⟨(R u116 Z3087 116),(R Z7536 u58 58),(R u116 Z3087 116),(R u116 Z3087 116)⟩⟩,⟨⟨Z715,Z5028,Z715,Z715⟩,⟨(R u96 Z1556 96),Z6120,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2332,Z7082,Z2332,Z2332⟩,⟨Z3351,(R Z7766 u58 58),Z3351,Z3351⟩⟩⟩,⟨⟨⟨Z160,Z3658,Z160,Z160⟩,⟨Z1112,Z5259,Z1112,Z1112⟩,⟨Z1848,Z6350,Z1848,Z1848⟩,⟨(R u113 Z2554 113),Z7265,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z357,Z3984,Z357,Z357⟩,⟨Z1287,Z5675,Z1287,Z1287⟩,⟨(R u48 Z2035 48),Z6604,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R u113 Z2936 113),(R Z7436 u77 77),(R u113 Z2936 113),(R u113 Z2936 113)⟩⟩,⟨⟨Z541,Z4828,Z541,Z541⟩,⟨Z1410,Z5956,Z1410,Z1410⟩,⟨Z2219,(R Z6936 u77 77),Z2219,Z2219⟩,⟨(R Z3152 u117 117),Z7590,(R Z3152 u117 117),(R Z3152 u117 117)⟩⟩,⟨⟨Z770,Z5071,Z770,Z770⟩,⟨(R u96 Z1601 96),Z6168,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u48 Z2362 48),Z7119,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3436,Z7796,Z3436,Z3436⟩⟩⟩,⟨⟨⟨(R Z190 u67 67),Z3706,(R Z190 u67 67),(R Z190 u67 67)⟩,⟨Z1147,Z5305,Z1147,Z1147⟩,⟨(R (R Z1923 u69 69) u117 117),Z6406,(R (R Z1923 u69 69) u117 117),(R (R Z1923 u69 69) u117 117)⟩,⟨(R u116 Z2674 116),(R (R Z7304 u58 58) u77 77),(R u116 Z2674 116),(R u116 Z2674 116)⟩⟩,⟨⟨Z405,Z4352,Z405,Z405⟩,⟨(R Z1333 u58 58),Z5723,(R Z1333 u58 58),(R Z1333 u58 58)⟩,⟨(R u112 Z2073 112),(R Z6680 u58 58),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z2994,(R Z7459 u77 77),Z2994,Z2994⟩⟩,⟨⟨Z588,Z4904,Z588,Z588⟩,⟨(R u96 Z1450 96),(R Z6020 u58 58),(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u48 Z2248 48),Z7001,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3208,Z7616,Z3208,Z3208⟩⟩,⟨⟨Z894,Z5127,Z894,Z894⟩,⟨(R u96 Z1646 96),Z6226,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u48 Z2404 48),Z7150,(R u48 Z2404 48),(R u48 Z2404 48)⟩,Z3491⟩⟩,⟨⟨⟨Z267,Z3816,Z267,Z267⟩,⟨(R u119 Z1192 119),Z5453,(R u119 Z1192 119),(R u119 Z1192 119)⟩,⟨Z1956,Z6496,Z1956,Z1956⟩,⟨Z2775,Z7351,Z2775,Z2775⟩⟩,⟨⟨(R (R Z484 u2 2) u9 9),Z4676,(R (R Z484 u2 2) u9 9),(R (R Z484 u2 2) u9 9)⟩,⟨Z1355,Z5807,Z1355,Z1355⟩,⟨Z2133,(R Z6783 u77 77),Z2133,Z2133⟩,⟨Z3031,Z7493,Z3031,Z3031⟩⟩,⟨⟨(R u5 Z626 5),Z4941,(R u5 Z626 5),(R u5 Z626 5)⟩,⟨(R u85 Z1507 85),Z6062,(R u85 Z1507 85),(R u85 Z1507 85)⟩,⟨Z2295,Z7051,Z2295,Z2295⟩,⟨(R u48 (R u32 Z3283 32) 48),(R Z7709 u58 58),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨(R u51 Z954 51),Z5160,(R u51 Z954 51),(R u51 Z954 51)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6262,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u48 Z2457 48),(R Z7188 u77 77),(R u48 Z2457 48),(R u48 Z2457 48)⟩,Z3555⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z3619,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u116 Z1030 116),Z5236,(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨(R (R Z1814 u67 67) u115 115),(R Z6318 u77 77),(R (R Z1814 u67 67) u115 115),(R (R Z1814 u67 67) u115 115)⟩,⟨(R u112 Z2484 112),Z7239,(R u112 Z2484 112),(R u112 Z2484 112)⟩⟩,⟨⟨Z310,Z3872,Z310,Z310⟩,⟨(R u96 Z1244 96),Z5597,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2007,Z6568,Z2007,Z2007⟩,⟨(R Z2866 u52 52),(R Z7410 u77 77),(R Z2866 u52 52),(R Z2866 u52 52)⟩⟩,⟨⟨Z510,Z4763,Z510,Z510⟩,⟨Z1396,Z5866,Z1396,Z1396⟩,⟨Z2188,Z6890,Z2188,Z2188⟩,⟨Z3108,Z7544,Z3108,Z3108⟩⟩,⟨⟨Z724,Z5056,Z724,Z724⟩,⟨(R u96 Z1560 96),Z6134,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨Z2342,(R Z7092 u58 58),Z2342,Z2342⟩,⟨Z3394,Z7771,Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u3 3),Z3666,(R (R Z164 u2 2) u3 3),(R (R Z164 u2 2) u3 3)⟩,⟨(R u85 Z1122 85),Z5264,(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨(R u116 Z1856 116),Z6362,(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨(R u113 Z2558 113),Z7276,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z366,Z4104,Z366,Z366⟩,⟨Z1296,Z5687,Z1296,Z1296⟩,⟨(R u48 Z2044 48),Z6622,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z2973,(R Z7442 u77 77),Z2973,Z2973⟩⟩,⟨⟨Z548,Z4854,Z548,Z548⟩,⟨(R u32 Z1414 32),Z5966,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2230,(R (R Z6943 u58 58) u77 77),Z2230,Z2230⟩,⟨(R Z3157 u117 117),Z7598,(R Z3157 u117 117),(R Z3157 u117 117)⟩⟩,⟨⟨(R Z774 u77 77),Z5092,(R Z774 u77 77),(R Z774 u77 77)⟩,⟨(R u96 Z1605 96),(R Z6176 u77 77),(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u112 Z2376 112),(R Z7125 u58 58),(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3451,Z7810,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u5 (R u1 Z199 1) 5),Z3719,(R u5 (R u1 Z199 1) 5),(R u5 (R u1 Z199 1) 5)⟩,⟨(R (R Z1174 u21 21) u55 55),Z5310,(R (R Z1174 u21 21) u55 55),(R (R Z1174 u21 21) u55 55)⟩,⟨Z1931,Z6414,Z1931,Z1931⟩,⟨(R u116 (R Z2678 u115 115) 116),Z7321,(R u116 (R Z2678 u115 115) 116),(R u116 (R Z2678 u115 115) 116)⟩⟩,⟨⟨(R u65 Z446 65),Z4464,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1340,Z5738,Z1340,Z1340⟩,⟨Z2084,(R Z6702 u58 58),Z2084,Z2084⟩,⟨Z2998,(R (R Z7465 u58 58) u77 77),Z2998,Z2998⟩⟩,⟨⟨Z595,Z4910,Z595,Z595⟩,⟨(R u96 Z1458 96),Z6030,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u48 Z2259 48),Z7007,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨(R Z3233 u55 55),(R Z7631 u58 58),(R Z3233 u55 55),(R Z3233 u55 55)⟩⟩,⟨⟨Z920,Z5137,Z920,Z920⟩,⟨(R u96 Z1650 96),(R Z6234 u77 77),(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u48 Z2410 48),(R Z7164 u58 58),(R u48 Z2410 48),(R u48 Z2410 48)⟩,Z3498⟩⟩,⟨⟨⟨Z288,Z3828,Z288,Z288⟩,⟨(R u32 Z1203 32),Z5464,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z1960,Z6504,Z1960,Z1960⟩,⟨(R Z2781 u117 117),(R Z7367 u58 58),(R Z2781 u117 117),(R Z2781 u117 117)⟩⟩,⟨⟨Z491,Z4708,Z491,Z491⟩,⟨Z1359,Z5811,Z1359,Z1359⟩,⟨Z2145,Z6793,Z2145,Z2145⟩,⟨Z3041,Z7499,Z3041,Z3041⟩⟩,⟨⟨(R u5 Z633 5),Z4979,(R u5 Z633 5),(R u5 Z633 5)⟩,⟨(R u32 Z1521 32),Z6084,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2306,(R Z7065 u58 58),Z2306,Z2306⟩,⟨(R u112 (R u96 Z3309 96) 112),(R Z7730 u58 58),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨(R (R (R Z985 u67 67) u81 81) u115 115),Z5173,(R (R (R Z985 u67 67) u81 81) u115 115),(R (R (R Z985 u67 67) u81 81) u115 115)⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),Z6276,(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,⟨(R u48 Z2462 48),(R Z7193 u77 77),(R u48 Z2462 48),(R u48 Z2462 48)⟩,Z3561⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z3635,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1036,Z5242,Z1036,Z1036⟩,⟨Z1819,(R Z6330 u77 77),Z1819,Z1819⟩,⟨(R u113 Z2509 113),Z7246,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R (R Z347 u67 67) u69 69),Z3877,(R (R Z347 u67 67) u69 69),(R (R Z347 u67 67) u69 69)⟩,⟨Z1254,Z5633,Z1254,Z1254⟩,⟨Z2016,Z6572,Z2016,Z2016⟩,⟨(R u116 Z2879 116),(R Z7415 u77 77),(R u116 Z2879 116),(R u116 Z2879 116)⟩⟩,⟨⟨Z519,Z4774,Z519,Z519⟩,⟨Z1402,Z5872,Z1402,Z1402⟩,⟨Z2203,Z6894,Z2203,Z2203⟩,⟨(R Z3128 u57 57),Z7578,(R Z3128 u57 57),(R Z3128 u57 57)⟩⟩,⟨⟨Z738,Z5062,Z738,Z738⟩,⟨(R u32 Z1575 32),Z6142,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R Z2346 u77 77),Z7098,(R Z2346 u77 77),(R Z2346 u77 77)⟩,⟨Z3412,Z7777,Z3412,Z3412⟩⟩⟩,⟨⟨⟨Z181,Z3677,Z181,Z181⟩,⟨(R u85 Z1127 85),Z5271,(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨Z1866,Z6374,Z1866,Z1866⟩,⟨(R u116 Z2665 116),(R Z7293 u77 77),(R u116 Z2665 116),(R u116 Z2665 116)⟩⟩,⟨⟨Z378,Z4212,Z378,Z378⟩,⟨(R Z1304 u81 81),Z5698,(R Z1304 u81 81),(R Z1304 u81 81)⟩,⟨(R u48 Z2050 48),Z6634,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z2985,(R Z7446 u77 77),Z2985,Z2985⟩⟩,⟨⟨Z557,Z4863,Z557,Z557⟩,⟨(R u32 Z1426 32),Z5978,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2235,Z6962,Z2235,Z2235⟩,⟨(R Z3179 u58 58),Z7604,(R Z3179 u58 58),(R Z3179 u58 58)⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5103,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u32 Z1628 32),Z6194,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u112 Z2386 112),Z7137,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3456,(R Z7824 u58 58),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u5 (R u1 Z212 1) 5),Z3758,(R u5 (R u1 Z212 1) 5),(R u5 (R u1 Z212 1) 5)⟩,⟨(R u119 Z1184 119),Z5353,(R u119 Z1184 119),(R u119 Z1184 119)⟩,⟨Z1943,Z6424,Z1943,Z1943⟩,⟨Z2749,Z7325,Z2749,Z2749⟩⟩,⟨⟨Z459,Z4512,Z459,Z459⟩,⟨Z1347,Z5746,Z1347,Z1347⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),Z6731,(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨Z3006,(R Z7472 u77 77),Z3006,Z3006⟩⟩,⟨⟨Z606,Z4921,Z606,Z606⟩,⟨Z1479,Z6040,Z1479,Z1479⟩,⟨(R u112 Z2273 112),(R Z7013 u58 58),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨(R u119 Z3248 119),Z7697,(R u119 Z3248 119),(R u119 Z3248 119)⟩⟩,⟨⟨Z926,Z5143,Z926,Z926⟩,⟨(R u96 Z1654 96),Z6242,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2430 112),(R Z7173 u77 77),(R u112 Z2430 112),(R u112 Z2430 112)⟩,Z3512⟩⟩,⟨⟨⟨Z292,Z3832,Z292,Z292⟩,⟨(R u32 Z1216 32),Z5480,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z1972,Z6516,Z1972,Z1972⟩,⟨(R u119 Z2821 119),Z7375,(R u119 Z2821 119),(R u119 Z2821 119)⟩⟩,⟨⟨Z497,Z4734,Z497,Z497⟩,⟨Z1375,Z5816,Z1375,Z1375⟩,⟨Z2170,Z6816,Z2170,Z2170⟩,⟨(R Z3049 u115 115),Z7515,(R Z3049 u115 115),(R Z3049 u115 115)⟩⟩,⟨⟨Z671,Z4992,Z671,Z671⟩,⟨(R u32 Z1532 32),Z6100,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2311,(R Z7072 u77 77),Z2311,Z2311⟩,⟨Z3326,(R Z7738 u58 58),Z3326,Z3326⟩⟩,⟨⟨Z992,Z5185,Z992,Z992⟩,⟨Z1751,Z6290,Z1751,Z1751⟩,⟨(R u112 Z2472 112),(R (R Z7199 u58 58) u77 77),(R u112 Z2472 112),(R u112 Z2472 112)⟩,Z3575⟩⟩⟩,⟨⟨⟨⟨Z87,Z3642,Z87,Z87⟩,⟨(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),Z5253,(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117)⟩,⟨(R Z1844 u52 52),(R Z6342 u77 77),(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨(R u116 (R u113 Z2550 113) 116),Z7258,(R u116 (R u113 Z2550 113) 116),(R u116 (R u113 Z2550 113) 116)⟩⟩,⟨⟨(R (R Z352 u67 67) u69 69),Z3883,(R (R Z352 u67 67) u69 69),(R (R Z352 u67 67) u69 69)⟩,⟨(R (R (R Z1279 u9 9) u17 17) u57 57),Z5661,(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨(R u119 Z2020 119),(R Z6590 u58 58),(R u119 Z2020 119),(R u119 Z2020 119)⟩,⟨(R u113 Z2928 113),(R Z7421 u77 77),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z4786,(R (R Z534 u3 3) u9 9),(R (R Z534 u3 3) u9 9)⟩,⟨Z1406,Z5946,Z1406,Z1406⟩,⟨Z2212,Z6908,Z2212,Z2212⟩,⟨Z3141,(R Z7585 u58 58),Z3141,Z3141⟩⟩,⟨⟨Z748,Z5067,Z748,Z748⟩,⟨(R u32 Z1580 32),(R Z6160 u58 58),(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u48 Z2351 48),(R Z7104 u58 58),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3430,(R Z7788 u58 58),Z3430,Z3430⟩⟩⟩,⟨⟨⟨Z186,Z3699,Z186,Z186⟩,⟨(R u85 Z1131 85),Z5290,(R u85 Z1131 85),(R u85 Z1131 85)⟩,⟨(R (R Z1892 u33 33) u53 53),Z6394,(R (R Z1892 u33 33) u53 53),(R (R Z1892 u33 33) u53 53)⟩,⟨(R u116 Z2670 116),(R Z7298 u77 77),(R u116 Z2670 116),(R u116 Z2670 116)⟩⟩,⟨⟨Z391,Z4248,Z391,Z391⟩,⟨Z1310,Z5706,Z1310,Z1310⟩,⟨(R u112 Z2065 112),Z6646,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z2990,(R Z7453 u77 77),Z2990,Z2990⟩⟩,⟨⟨(R Z563 u67 67),Z4874,(R Z563 u67 67),(R Z563 u67 67)⟩,⟨(R u96 Z1440 96),Z5994,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2239,Z6969,Z2239,Z2239⟩,⟨Z3190,Z7610,Z3190,Z3190⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5116,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u32 Z1642 32),Z6206,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2390 112),Z7143,(R u112 Z2390 112),(R u112 Z2390 112)⟩,Z3465⟩⟩,⟨⟨⟨(R u5 Z256 5),Z3762,(R u5 Z256 5),(R u5 Z256 5)⟩,⟨(R u85 Z1188 85),Z5375,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨Z1951,Z6442,Z1951,Z1951⟩,⟨(R (R Z2757 u50 50) u53 53),Z7344,(R (R Z2757 u50 50) u53 53),(R (R Z2757 u50 50) u53 53)⟩⟩,⟨⟨Z478,Z4620,Z478,Z478⟩,⟨Z1351,Z5785,Z1351,Z1351⟩,⟨Z2121,(R Z6749 u77 77),Z2121,Z2121⟩,⟨(R u51 Z3017 51),(R (R Z7486 u58 58) u77 77),(R u51 Z3017 51),(R u51 Z3017 51)⟩⟩,⟨⟨Z617,Z4932,Z617,Z617⟩,⟨(R Z1490 u21 21),Z6048,(R Z1490 u21 21),(R Z1490 u21 21)⟩,⟨(R u112 Z2280 112),Z7040,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3260,Z7703,Z3260,Z3260⟩⟩,⟨⟨(R Z933 u81 81),Z5147,(R Z933 u81 81),(R Z933 u81 81)⟩,⟨(R u96 Z1658 96),Z6254,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u112 Z2434 112),Z7180,(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z3536⟩⟩,⟨⟨⟨(R Z296 u69 69),Z3860,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨Z1224,Z5511,Z1224,Z1224⟩,⟨Z1976,Z6528,Z1976,Z1976⟩,⟨(R u119 (R (R Z2834 u115 115) u117 117) 119),(R Z7398 u77 77),(R u119 (R (R Z2834 u115 115) u117 117) 119),(R u119 (R (R Z2834 u115 115) u117 117) 119)⟩⟩,⟨⟨Z501,Z4745,Z501,Z501⟩,⟨Z1382,Z5849,Z1382,Z1382⟩,⟨Z2178,Z6849,Z2178,Z2178⟩,⟨(R Z3075 u58 58),Z7530,(R Z3075 u58 58),(R Z3075 u58 58)⟩⟩,⟨⟨Z694,Z5014,Z694,Z694⟩,⟨(R u96 Z1546 96),Z6108,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2315,(R Z7077 u77 77),Z2315,Z2315⟩,⟨Z3335,(R Z7745 u58 58),Z3335,Z3335⟩⟩,⟨⟨(R Z1015 u52 52),Z5198,(R Z1015 u52 52),(R Z1015 u52 52)⟩,⟨Z1761,(R Z6298 u77 77),Z1761,Z1761⟩,⟨(R u112 Z2476 112),Z7217,(R u112 Z2476 112),(R u112 Z2476 112)⟩,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u69 69) u81 81),Z3616,(R (R (R (R u65 Z34 65) u67 67) u69 69) u81 81),(R (R (R (R u65 Z34 65) u67 67) u69 69) u81 81)⟩,⟨Z1027,Z5230,Z1027,Z1027⟩,⟨(R (R Z1787 u3 3) u33 33),(R Z6312 u77 77),(R (R Z1787 u3 3) u33 33),(R (R Z1787 u3 3) u33 33)⟩,⟨(R u112 Z2481 112),(R Z7224 u58 58),(R u112 Z2481 112),(R u112 Z2481 112)⟩⟩,⟨⟨(R u5 Z302 5),Z3866,(R u5 Z302 5),(R u5 Z302 5)⟩,⟨(R u96 Z1238 96),Z5586,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R Z2002 u55 55),(R Z6558 u58 58),(R Z2002 u55 55),(R Z2002 u55 55)⟩,⟨Z2840,(R Z7406 u77 77),Z2840,Z2840⟩⟩,⟨⟨Z507,Z4757,Z507,Z507⟩,⟨Z1390,Z5862,Z1390,Z1390⟩,⟨Z2185,Z6862,Z2185,Z2185⟩,⟨(R u116 Z3093 116),Z7537,(R u116 Z3093 116),(R u116 Z3093 116)⟩⟩,⟨⟨(R Z720 u77 77),Z5051,(R Z720 u77 77),(R Z720 u77 77)⟩,⟨(R u96 Z1557 96),Z6126,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨Z2333,Z7086,Z2333,Z2333⟩,⟨Z3352,(R Z7767 u58 58),Z3352,Z3352⟩⟩⟩,⟨⟨⟨Z161,Z3660,Z161,Z161⟩,⟨Z1114,Z5260,Z1114,Z1114⟩,⟨(R u116 Z1850 116),Z6352,(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨(R u113 Z2555 113),(R Z7269 u58 58),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z359,Z4016,Z359,Z359⟩,⟨Z1290,Z5677,Z1290,Z1290⟩,⟨(R u48 Z2038 48),Z6612,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R u113 Z2937 113),(R Z7437 u77 77),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨Z542,Z4839,Z542,Z542⟩,⟨Z1411,Z5958,Z1411,Z1411⟩,⟨Z2223,(R Z6937 u77 77),Z2223,Z2223⟩,⟨(R Z3153 u117 117),(R Z7594 u58 58),(R Z3153 u117 117),(R Z3153 u117 117)⟩⟩,⟨⟨(R Z771 u77 77),Z5072,(R Z771 u77 77),(R Z771 u77 77)⟩,⟨(R u96 Z1602 96),Z6170,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u48 Z2363 48),Z7120,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3437,(R Z7800 u58 58),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R Z191 u67 67),Z3708,(R Z191 u67 67),(R Z191 u67 67)⟩,⟨Z1148,Z5306,Z1148,Z1148⟩,⟨Z1924,Z6408,Z1924,Z1924⟩,⟨(R u116 (R Z2675 u115 115) 116),(R Z7305 u77 77),(R u116 (R Z2675 u115 115) 116),(R u116 (R Z2675 u115 115) 116)⟩⟩,⟨⟨(R u65 Z434 65),Z4404,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1335,Z5724,Z1335,Z1335⟩,⟨(R u112 Z2074 112),Z6684,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z2995,(R Z7460 u77 77),Z2995,Z2995⟩⟩,⟨⟨Z590,Z4905,Z590,Z590⟩,⟨(R u96 Z1451 96),Z6022,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u48 Z2249 48),Z7002,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3210,Z7617,Z3210,Z3210⟩⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z5128,(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨(R u96 Z1647 96),Z6228,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u48 Z2405 48),Z7151,(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3493⟩⟩,⟨⟨⟨Z284,Z3817,Z284,Z284⟩,⟨(R u119 Z1193 119),Z5455,(R u119 Z1193 119),(R u119 Z1193 119)⟩,⟨Z1957,Z6498,Z1957,Z1957⟩,⟨Z2776,Z7354,Z2776,Z2776⟩⟩,⟨⟨Z486,Z4692,Z486,Z486⟩,⟨Z1356,Z5808,Z1356,Z1356⟩,⟨Z2134,(R Z6785 u77 77),Z2134,Z2134⟩,⟨Z3032,Z7494,Z3032,Z3032⟩⟩,⟨⟨(R u5 Z627 5),Z4942,(R u5 Z627 5),(R u5 Z627 5)⟩,⟨(R u85 Z1510 85),Z6064,(R u85 Z1510 85),(R u85 Z1510 85)⟩,⟨Z2300,Z7052,Z2300,Z2300⟩,⟨(R u48 (R u32 Z3284 32) 48),Z7710,(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨(R (R Z957 u3 3) u17 17),Z5163,(R (R Z957 u3 3) u17 17),(R (R Z957 u3 3) u17 17)⟩,⟨Z1712,Z6264,Z1712,Z1712⟩,⟨(R u48 Z2458 48),(R Z7189 u77 77),(R u48 Z2458 48),(R u48 Z2458 48)⟩,Z3557⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z3620,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u116 Z1031 116),Z5237,(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨(R (R Z1815 u67 67) u115 115),(R Z6320 u77 77),(R (R Z1815 u67 67) u115 115),(R (R Z1815 u67 67) u115 115)⟩,⟨(R u112 Z2485 112),Z7240,(R u112 Z2485 112),(R u112 Z2485 112)⟩⟩,⟨⟨(R u5 Z315 5),Z3874,(R u5 Z315 5),(R u5 Z315 5)⟩,⟨(R u96 Z1245 96),Z5603,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u119 Z2009 119),Z6569,(R u119 Z2009 119),(R u119 Z2009 119)⟩,⟨(R u119 (R u116 Z2867 116) 119),(R Z7412 u77 77),(R u119 (R u116 Z2867 116) 119),(R u119 (R u116 Z2867 116) 119)⟩⟩,⟨⟨Z511,Z4768,Z511,Z511⟩,⟨Z1398,Z5868,Z1398,Z1398⟩,⟨Z2189,Z6891,Z2189,Z2189⟩,⟨Z3109,Z7545,Z3109,Z3109⟩⟩,⟨⟨Z735,Z5059,Z735,Z735⟩,⟨(R u96 Z1561 96),Z6136,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R Z2343 u77 77),Z7093,(R Z2343 u77 77),(R Z2343 u77 77)⟩,⟨Z3395,(R Z7773 u58 58),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u3 3),Z3668,(R (R Z165 u2 2) u3 3),(R (R Z165 u2 2) u3 3)⟩,⟨(R u85 Z1124 85),Z5265,(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨(R u116 Z1858 116),Z6364,(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨(R u51 (R u49 Z2589 49) 51),(R Z7284 u58 58),(R u51 (R u49 Z2589 49) 51),(R u51 (R u49 Z2589 49) 51)⟩⟩,⟨⟨Z372,Z4124,Z372,Z372⟩,⟨Z1299,Z5692,Z1299,Z1299⟩,⟨(R u48 Z2045 48),Z6624,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z2978,(R Z7443 u77 77),Z2978,Z2978⟩⟩,⟨⟨Z550,Z4859,Z550,Z550⟩,⟨(R u32 Z1419 32),Z5968,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2231,(R Z6944 u77 77),Z2231,Z2231⟩,⟨Z3158,Z7600,Z3158,Z3158⟩⟩,⟨⟨Z775,Z5093,Z775,Z775⟩,⟨(R u96 Z1606 96),Z6182,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u112 Z2377 112),Z7126,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3452,(R Z7815 u58 58),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u5 (R u1 Z201 1) 5),Z3724,(R u5 (R u1 Z201 1) 5),(R u5 (R u1 Z201 1) 5)⟩,⟨(R u85 Z1177 85),Z5312,(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨Z1932,Z6418,Z1932,Z1932⟩,⟨(R u116 (R Z2679 u115 115) 116),Z7322,(R u116 (R Z2679 u115 115) 116),(R u116 (R Z2679 u115 115) 116)⟩⟩,⟨⟨(R u65 Z447 65),Z4468,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1341,Z5743,Z1341,Z1341⟩,⟨(R (R Z2105 u9 9) u33 33),(R Z6704 u58 58),(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,⟨Z2999,(R Z7466 u77 77),Z2999,Z2999⟩⟩,⟨⟨Z599,Z4911,Z599,Z599⟩,⟨Z1463,Z6034,Z1463,Z1463⟩,⟨(R u48 Z2260 48),Z7008,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3234,Z7632,Z3234,Z3234⟩⟩,⟨⟨Z921,Z5139,Z921,Z921⟩,⟨(R u96 Z1651 96),(R Z6236 u77 77),(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u48 Z2411 48),(R Z7170 u58 58),(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z3500⟩⟩,⟨⟨⟨Z289,Z3829,Z289,Z289⟩,⟨(R u32 Z1209 32),Z5476,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z1967,Z6506,Z1967,Z1967⟩,⟨(R Z2782 u117 117),Z7368,(R Z2782 u117 117),(R Z2782 u117 117)⟩⟩,⟨⟨Z492,Z4720,Z492,Z492⟩,⟨Z1360,Z5813,Z1360,Z1360⟩,⟨(R Z2159 u58 58),Z6798,(R Z2159 u58 58),(R Z2159 u58 58)⟩,⟨Z3044,Z7500,Z3044,Z3044⟩⟩,⟨⟨Z634,Z4981,Z634,Z634⟩,⟨(R u32 Z1522 32),(R Z6090 u58 58),(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2307,(R Z7068 u77 77),Z2307,Z2307⟩,⟨(R u112 (R u96 Z3310 96) 112),(R Z7731 u58 58),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨(R (R (R Z986 u67 67) u81 81) u115 115),Z5178,(R (R (R Z986 u67 67) u81 81) u115 115),(R (R (R Z986 u67 67) u81 81) u115 115)⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),(R Z6282 u58 58),(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,⟨(R u48 Z2463 48),(R Z7194 u77 77),(R u48 Z2463 48),(R u48 Z2463 48)⟩,Z3564⟩⟩⟩,⟨⟨⟨⟨(R u65 Z69 65),Z3637,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u85 Z1070 85),Z5243,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨Z1822,(R Z6332 u77 77),Z1822,Z1822⟩,⟨(R u113 Z2518 113),Z7249,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R (R Z348 u67 67) u69 69),Z3878,(R (R Z348 u67 67) u69 69),(R (R Z348 u67 67) u69 69)⟩,⟨Z1255,Z5649,Z1255,Z1255⟩,⟨(R u119 Z2017 119),Z6574,(R u119 Z2017 119),(R u119 Z2017 119)⟩,⟨(R u113 Z2921 113),(R Z7416 u77 77),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z522,Z4778,Z522,Z522⟩,⟨Z1403,Z5874,Z1403,Z1403⟩,⟨Z2204,(R Z6898 u58 58),Z2204,Z2204⟩,⟨(R (R Z3130 u53 53) u57 57),Z7579,(R (R Z3130 u53 53) u57 57),(R (R Z3130 u53 53) u57 57)⟩⟩,⟨⟨Z739,Z5063,Z739,Z739⟩,⟨(R u32 Z1576 32),Z6150,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R Z2347 u77 77),Z7099,(R Z2347 u77 77),(R Z2347 u77 77)⟩,⟨Z3418,(R Z7779 u58 58),Z3418,Z3418⟩⟩⟩,⟨⟨⟨Z182,Z3683,Z182,Z182⟩,⟨(R u85 Z1128 85),Z5280,(R u85 Z1128 85),(R u85 Z1128 85)⟩,⟨Z1871,Z6384,Z1871,Z1871⟩,⟨(R u116 Z2666 116),(R Z7294 u77 77),(R u116 Z2666 116),(R u116 Z2666 116)⟩⟩,⟨⟨Z379,Z4224,Z379,Z379⟩,⟨(R Z1305 u81 81),Z5699,(R Z1305 u81 81),(R Z1305 u81 81)⟩,⟨(R u112 Z2058 112),Z6636,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z2987,(R (R Z7450 u58 58) u77 77),Z2987,Z2987⟩⟩,⟨⟨(R Z559 u67 67),Z4865,(R Z559 u67 67),(R Z559 u67 67)⟩,⟨(R u32 Z1430 32),Z5986,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2236,Z6963,Z2236,Z2236⟩,⟨(R Z3181 u58 58),Z7605,(R Z3181 u58 58),(R Z3181 u58 58)⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5105,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u32 Z1629 32),Z6198,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u112 Z2387 112),Z7138,(R u112 Z2387 112),(R u112 Z2387 112)⟩,Z3460⟩⟩,⟨⟨⟨Z247,Z3759,Z247,Z247⟩,⟨(R u85 Z1185 85),Z5362,(R u85 Z1185 85),(R u85 Z1185 85)⟩,⟨Z1946,Z6432,Z1946,Z1946⟩,⟨Z2750,(R Z7329 u58 58),Z2750,Z2750⟩⟩,⟨⟨Z471,Z4536,Z471,Z471⟩,⟨Z1348,Z5749,Z1348,Z1348⟩,⟨Z2110,Z6740,Z2110,Z2110⟩,⟨(R u51 Z3007 51),(R (R Z7480 u58 58) u77 77),(R u51 Z3007 51),(R u51 Z3007 51)⟩⟩,⟨⟨Z611,Z4924,Z611,Z611⟩,⟨Z1482,(R Z6042 u77 77),Z1482,Z1482⟩,⟨(R u112 Z2274 112),Z7014,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨(R u119 Z3252 119),Z7698,(R u119 Z3252 119),(R u119 Z3252 119)⟩⟩,⟨⟨Z927,Z5144,Z927,Z927⟩,⟨(R u96 Z1655 96),Z6244,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2431 112),Z7175,(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3514⟩⟩,⟨⟨⟨Z293,Z3854,Z293,Z293⟩,⟨(R u32 Z1218 32),Z5502,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z1973,(R Z6522 u58 58),Z1973,Z1973⟩,⟨(R u119 Z2822 119),(R Z7380 u58 58),(R u119 Z2822 119),(R u119 Z2822 119)⟩⟩,⟨⟨Z498,Z4738,Z498,Z498⟩,⟨Z1376,Z5834,Z1376,Z1376⟩,⟨Z2171,Z6817,Z2171,Z2171⟩,⟨(R Z3050 u115 115),Z7522,(R Z3050 u115 115),(R Z3050 u115 115)⟩⟩,⟨⟨Z676,Z5001,Z676,Z676⟩,⟨(R u32 Z1533 32),Z6102,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2312,(R Z7073 u77 77),Z2312,Z2312⟩,⟨Z3328,Z7739,Z3328,Z3328⟩⟩,⟨⟨Z1001,Z5186,Z1001,Z1001⟩,⟨Z1753,Z6292,Z1753,Z1753⟩,⟨(R u112 Z2473 112),(R Z7200 u77 77),(R u112 Z2473 112),(R u112 Z2473 112)⟩,Z3577⟩⟩⟩,⟨⟨⟨⟨Z141,Z3644,Z141,Z141⟩,⟨(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),Z5255,(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117)⟩,⟨Z1845,(R Z6344 u77 77),Z1845,Z1845⟩,⟨(R u116 (R u113 Z2551 113) 116),(R Z7262 u58 58),(R u116 (R u113 Z2551 113) 116),(R u116 (R u113 Z2551 113) 116)⟩⟩,⟨⟨Z353,Z3884,Z353,Z353⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),Z5662,(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨(R u119 Z2022 119),(R Z6592 u58 58),(R u119 Z2022 119),(R u119 Z2022 119)⟩,⟨(R u113 Z2930 113),(R Z7422 u77 77),(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z4789,(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨Z1407,Z5950,Z1407,Z1407⟩,⟨Z2214,Z6915,Z2214,Z2214⟩,⟨Z3143,Z7586,Z3143,Z3143⟩⟩,⟨⟨Z749,Z5068,Z749,Z749⟩,⟨(R u32 Z1582 32),Z6162,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u48 Z2352 48),Z7105,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3432,Z7789,Z3432,Z3432⟩⟩⟩,⟨⟨⟨Z187,Z3701,Z187,Z187⟩,⟨Z1133,Z5298,Z1133,Z1133⟩,⟨Z1899,Z6396,Z1899,Z1899⟩,⟨(R u116 Z2671 116),(R Z7299 u77 77),(R u116 Z2671 116),(R u116 Z2671 116)⟩⟩,⟨⟨Z392,Z4268,Z392,Z392⟩,⟨Z1313,Z5707,Z1313,Z1313⟩,⟨(R u112 Z2067 112),Z6648,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z2991,(R Z7454 u77 77),Z2991,Z2991⟩⟩,⟨⟨(R Z564 u67 67),Z4875,(R Z564 u67 67),(R Z564 u67 67)⟩,⟨(R u96 Z1444 96),Z6002,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2240,Z6983,Z2240,Z2240⟩,⟨Z3201,Z7611,Z3201,Z3201⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5117,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u96 Z1643 96),Z6216,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2399,Z7144,Z2399,Z2399⟩,Z3467⟩⟩,⟨⟨⟨Z261,Z3763,Z261,Z261⟩,⟨(R u119 (R u85 Z1189 85) 119),Z5389,(R u119 (R u85 Z1189 85) 119),(R u119 (R u85 Z1189 85) 119)⟩,⟨Z1953,Z6444,Z1953,Z1953⟩,⟨(R Z2758 u53 53),Z7345,(R Z2758 u53 53),(R Z2758 u53 53)⟩⟩,⟨⟨(R (R Z480 u2 2) u9 9),Z4632,(R (R Z480 u2 2) u9 9),(R (R Z480 u2 2) u9 9)⟩,⟨Z1352,Z5788,Z1352,Z1352⟩,⟨Z2122,Z6756,Z2122,Z2122⟩,⟨Z3018,(R (R Z7487 u58 58) u77 77),Z3018,Z3018⟩⟩,⟨⟨(R u5 Z620 5),Z4933,(R u5 Z620 5),(R u5 Z620 5)⟩,⟨(R u85 Z1497 85),Z6050,(R u85 Z1497 85),(R u85 Z1497 85)⟩,⟨(R u112 Z2281 112),Z7044,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3264,Z7704,Z3264,Z3264⟩⟩,⟨⟨(R Z934 u81 81),Z5148,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6256,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u112 Z2435 112),Z7181,(R u112 Z2435 112),(R u112 Z2435 112)⟩,Z3540⟩⟩,⟨⟨⟨(R Z297 u69 69),Z3861,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R u96 Z1229 96),Z5537,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z1977,Z6534,Z1977,Z1977⟩,⟨(R u119 (R (R Z2835 u115 115) u117 117) 119),(R Z7401 u77 77),(R u119 (R (R Z2835 u115 115) u117 117) 119),(R u119 (R (R Z2835 u115 115) u117 117) 119)⟩⟩,⟨⟨Z502,Z4746,Z502,Z502⟩,⟨Z1383,Z5852,Z1383,Z1383⟩,⟨Z2180,Z6854,Z2180,Z2180⟩,⟨(R Z3077 u52 52),Z7531,(R Z3077 u52 52),(R Z3077 u52 52)⟩⟩,⟨⟨Z695,Z5016,Z695,Z695⟩,⟨(R u96 Z1547 96),(R Z6110 u77 77),(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2319,(R (R Z7079 u58 58) u77 77),Z2319,Z2319⟩,⟨Z3337,Z7746,Z3337,Z3337⟩⟩,⟨⟨(R u116 Z1019 116),Z5202,(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨Z1762,(R Z6300 u77 77),Z1762,Z1762⟩,⟨(R u112 Z2477 112),Z7218,(R u112 Z2477 112),(R u112 Z2477 112)⟩,Z3595⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32118 ok32118)
