import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1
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
private def s37378 : Store4 := (node (node (node (node (node (node (lf 1122313) (lf 3178869) (lf 1122313) (lf 1122313)) (node (lf 12416639129) (lf 8855256906177794457646) (lf 12416639129) (lf 12416639129)) (node (lf 1777753) (lf 141303753916442) (lf 1777753) (lf 1777753)) (node (lf 9298276040563618513108) (lf 1126027458379579406) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 14362787992) (lf 8043681215233716191248) (lf 14362787992) (lf 14362787992)) (node (lf 2105535) (lf 9150666024534118629430) (lf 2105535) (lf 2105535)) (node (lf 8523604047) (lf 1157560357452955718) (lf 8523604047) (lf 8523604047)) (node (lf 114248139091603013227069530) (lf 1126027458379579418) (lf 114248139091603013227069530) (lf 114248139091603013227069530))) (node (node (lf 100617059377319) (lf 9298086840443081441308) (lf 100617059377319) (lf 100617059377319)) (node (lf 8560262142083443769480) (lf 8855392031758801862734) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 66528037642313) (lf 74771757154312) (lf 66528037642313) (lf 66528037642313)) (node (lf 3293449) (lf 134148203823154) (lf 3293449) (lf 3293449))) (node (node (lf 104465417232550) (lf 9150395800859894513704) (lf 104465417232550) (lf 104465417232550)) (node (lf 8855378520966094717072) (lf 1125988426656464904) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 9298240007367613317292) (lf 1044950569250865164) (lf 9298240007367613317292) (lf 9298240007367613317292)) (node (lf 3260741) (lf 9224435001823744327762) (lf 3260741) (lf 3260741)))) (node (node (node (lf 900812294652559497) (lf 3219847) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 4094124085) (lf 8855364992568851546158) (lf 4094124085) (lf 4094124085)) (node (lf 16711885013) (lf 141298384650278) (lf 16711885013) (lf 16711885013)) (node (lf 13798732086666477846614) (lf 91262820859930) (lf 13798732086666477846614) (lf 13798732086666477846614))) (node (node (lf 6107160603) (lf 9372062961325334003728) (lf 6107160603) (lf 6107160603)) (node (lf 178126521434181) (lf 8043744288718243676218) (lf 178126521434181) (lf 178126521434181)) (node (lf 761937) (lf 1157560358258262098) (lf 761937) (lf 761937)) (node (lf 114852675792889672658419804) (lf 1107975676205875236) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 89464347826477860678565896) (lf 7895963155152276619294) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 59928551710733) (lf 9298140914424935563348) (lf 59928551710733) (lf 59928551710733)) (node (lf 128108474212521) (lf 1125974681821200392) (lf 128108474212521) (lf 128108474212521)) (node (lf 3473689) (lf 1126034055449444402) (lf 3473689) (lf 3473689))) (node (node (lf 11879686289) (lf 9371864816135868874792) (lf 11879686289) (lf 11879686289)) (node (lf 133055538430163) (lf 141303082745868) (lf 133055538430163) (lf 133055538430163)) (node (lf 7584194641) (lf 134148203429902) (lf 7584194641) (lf 7584194641)) (lf 3293515))) (node (node (node (lf 1187857) (lf 3539327) (lf 1187857) (lf 1187857)) (node (lf 16980091037) (lf 9371765743541136310324) (lf 16980091037) (lf 16980091037)) (node (lf 138003676356819) (lf 141300532297778) (lf 138003676356819) (lf 138003676356819)) (node (lf 9150697582724241866934) (lf 134148203626522) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 10551960982613844549646) (lf 6862900449926877265948) (lf 10551960982613844549646) (lf 10551960982613844549646)) (node (lf 127007486189767) (lf 9298086864632337252424) (lf 127007486189767) (lf 127007486189767)) (node (lf 1777825) (lf 74770146230280) (lf 1777825) (lf 1777825)) (node (lf 8523833439) (lf 1125991174495420454) (lf 8523833439) (lf 8523833439))) (node (node (lf 8560118009301034123428) (lf 9371765731446508404766) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 5302214727) (lf 9372063014101892137072) (lf 5302214727) (lf 5302214727)) (node (lf 876619) (lf 90162369609740) (lf 876619) (lf 876619)) (node (lf 3326245) (lf 9224480030123436720196) (lf 3326245) (lf 3326245))) (node (node (lf 11363716799950966136882) (lf 8855419032465845207080) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 134705007206611) (lf 127554154201102) (lf 134705007206611) (lf 134705007206611)) (node (lf 7986896947) (lf 115454224252942) (lf 7986896947) (lf 7986896947)) (lf 3408225))) (node (node (node (lf 679987) (lf 9371702673355143708688) (lf 679987) (lf 679987)) (node (lf 17114325179) (lf 9297996782744185028662) (lf 17114325179) (lf 17114325179)) (node (lf 14832853197) (lf 1157552660737228868) (lf 14832853197) (lf 14832853197)) (node (lf 9445854496202495295672) (lf 1107994367903711258) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 160531650773029) (lf 9297942725255005323292) (lf 160531650773029) (lf 160531650773029)) (node (lf 119310502125765) (lf 8855365009061525962828) (lf 119310502125765) (lf 119310502125765)) (node (lf 15638241445) (lf 882780298318921736) (lf 15638241445) (lf 15638241445)) (node (lf 2105599) (lf 945863679390810162) (lf 2105599) (lf 2105599))) (node (node (lf 59926403915789) (lf 8043744273325080887326) (lf 59926403915789) (lf 59926403915789)) (node (lf 7583965263) (lf 141296371187720) (lf 7583965263) (lf 7583965263)) (node (lf 13429734148749316948012) (lf 107756703334412) (lf 13429734148749316948012) (lf 13429734148749316948012)) (node (lf 3424565) (lf 1108000964973576266) (lf 3424565) (lf 3424565))) (node (node (lf 12819292327) (lf 9371846803936382615596) (lf 12819292327) (lf 12819292327)) (node (lf 12618104422856315822150) (lf 141300532297754) (lf 12618104422856315822150) (lf 12618104422856315822150)) (node (lf 64329148440629) (lf 1062958370958917646) (lf 64329148440629) (lf 64329148440629)) (lf 3342697)))) (node (node (node (node (lf 40134926082057) (lf 3342709) (lf 40134926082057) (lf 40134926082057)) (node (lf 16711622837) (lf 8043618181331607306286) (lf 16711622837) (lf 16711622837)) (node (lf 5973401625) (lf 882795697723179044) (lf 5973401625) (lf 5973401625)) (node (lf 9298262528114529304756) (lf 1126035154961088526) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 10330573028833030774792) (lf 9298077826646756917264) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 2105533) (lf 9372080996614564446262) (lf 2105533) (lf 2105533)) (node (lf 14967070927) (lf 141302814277706) (lf 14967070927) (lf 14967070927)) (node (lf 140204713140459) (lf 1108019656671526938) (lf 140204713140459) (lf 140204713140459))) (node (node (lf 1035927981531660455) (lf 9298122869240100470812) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 58829979623499) (lf 9371909873022863589454) (lf 58829979623499) (lf 58829979623499)) (node (lf 1621361844068098120) (lf 1098953083654127624) (lf 1621361844068098120) (lf 1621361844068098120)) (node (lf 3293453) (lf 1062964968028782642) (lf 3293453) (lf 3293453))) (node (node (lf 7583703087) (lf 9297978760649094119464) (lf 7583703087) (lf 7583703087)) (node (lf 6107603027) (lf 17247191052) (lf 6107603027) (lf 6107603027)) (node (lf 8523751503) (lf 1126015363751493644) (lf 8523751503) (lf 8523751503)) (node (lf 3211591) (lf 9224435013918372233320) (lf 3211591) (lf 3211591)))) (node (node (node (lf 42334217805837) (lf 3375485) (lf 42334217805837) (lf 42334217805837)) (node (lf 8389107765) (lf 7896161322331974303790) (lf 8389107765) (lf 8389107765)) (node (lf 16711884953) (lf 141298384846886) (lf 16711884953) (lf 16711884953)) (node (lf 140204444672231) (lf 945847186716147738) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 33537051025421) (lf 9297870665461944008728) (lf 33537051025421) (lf 33537051025421)) (node (lf 125908377215173) (lf 9150566947541339553850) (lf 125908377215173) (lf 125908377215173)) (node (lf 106390194915959185433296928) (lf 1157560359734657128) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 139105067245805) (lf 1062939679261278244) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 128104447402149) (lf 6862963501421172195358) (lf 128104447402149) (lf 128104447402149)) (node (lf 130306155323589) (lf 9372081013107238862932) (lf 130306155323589) (lf 130306155323589)) (node (lf 136904835670185) (lf 9224317867551502254088) (lf 136904835670185) (lf 136904835670185)) (node (lf 3440925) (lf 8707755023276515573828) (lf 3440925) (lf 3440925))) (node (node (lf 16174686353) (lf 9150512894450206359592) (lf 16174686353) (lf 16174686353)) (node (lf 51132995625029) (lf 10804740110) (lf 51132995625029) (lf 51132995625029)) (node (lf 132507057856689) (lf 91262820859918) (lf 132507057856689) (lf 132507057856689)) (lf 3391829))) (node (node (node (lf 26939175854089) (lf 6198817656675055681552) (lf 26939175854089) (lf 26939175854089)) (node (lf 4228341807) (lf 7600977391653600460852) (lf 4228341807) (lf 4228341807)) (node (lf 137453853442267) (lf 141301337702450) (lf 137453853442267) (lf 137453853442267)) (node (lf 66528440393833) (lf 107757106135066) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 270367) (lf 8855148809891132719132) (lf 270367) (lf 270367)) (node (lf 126458200129735) (lf 9298122893429356281928) (lf 126458200129735) (lf 126458200129735)) (node (lf 942187) (lf 74770146246664) (lf 942187) (lf 942187)) (node (lf 140204578889951) (lf 891803990651093030) (lf 140204578889951) (lf 140204578889951))) (node (node (lf 8560118009301034107016) (lf 9371783745845017919518) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 6375989319) (lf 10805583898) (lf 6375989319) (lf 6375989319)) (node (lf 2056427) (lf 108856348983308) (lf 2056427) (lf 2056427)) (node (lf 3260711) (lf 1098987168514785350) (lf 3260711) (lf 3260711))) (node (node (lf 16443220149) (lf 9150666016837537234984) (lf 16443220149) (lf 16443220149)) (node (lf 16443416787) (lf 135250735710222) (lf 16443416787) (lf 16443416787)) (node (lf 16577896691) (lf 135247849472014) (lf 16577896691) (lf 16577896691)) (lf 3514795))) (node (node (node (lf 14295670941) (lf 8855220860888101011472) (lf 14295670941) (lf 14295670941)) (node (lf 12819226783) (lf 7822347328837284118582) (lf 12819226783) (lf 12819226783)) (node (lf 16980353237) (lf 1157560357318737988) (lf 16980353237) (lf 16980353237)) (node (lf 69827377979483) (lf 129749620441114) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 125905692598437) (lf 9371765730346996776988) (lf 125905692598437) (lf 125905692598437)) (node (lf 128107668906183) (lf 9371900864724097204300) (lf 128107668906183) (lf 128107668906183)) (node (lf 16443547845) (lf 1044909887320178696) (lf 16443547845) (lf 16443547845)) (node (lf 3187075) (lf 1107993268392067122) (lf 3187075) (lf 3187075))) (node (node (lf 15906250925) (lf 9150566932148176764958) (lf 15906250925) (lf 15906250925)) (node (lf 5436416017) (lf 891801246032773128) (lf 5436416017) (lf 5436416017)) (node (lf 139104396091621) (lf 127550328553484) (lf 139104396091621) (lf 139104396091621)) (node (lf 3522871) (lf 1108013059601662026) (lf 3522871) (lf 3522871))) (node (node (lf 1107989974287311014) (lf 7896134299634698403884) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 14564384967) (lf 115459526115354) (lf 14564384967) (lf 14564384967)) (node (lf 68727329169461) (lf 115454224449550) (lf 68727329169461) (lf 68727329169461)) (lf 3309933)))) (node (node (node (node (lf 1188989886728962057) (lf 3277175) (lf 1188989886728962057) (lf 1188989886728962057)) (node (lf 1531963) (lf 8855337970971087274030) (lf 1531963) (lf 1531963)) (node (lf 8120901705) (lf 1157540563961659428) (lf 8120901705) (lf 8120901705)) (node (lf 66528440377431) (lf 891802890870751258) (lf 66528440377431) (lf 66528440377431))) (node (node (lf 1777817) (lf 9298086833846011674640) (lf 1777817) (lf 1777817)) (node (lf 1450145) (lf 9371846811632964010042) (lf 1450145) (lf 1450145)) (node (lf 17114587351) (lf 141303753916490) (lf 17114587351) (lf 17114587351)) (node (lf 9372081034555501134042) (lf 7748380198661611896868) (lf 9372081034555501134042) (lf 9372081034555501134042))) (node (node (lf 1384489) (lf 9371927859933582409756) (lf 1384489) (lf 1384489)) (node (lf 1486246157188956235) (lf 9371927887421373104206) (lf 1486246157188956235) (lf 1486246157188956235)) (node (lf 136905372803303) (lf 8707745983091911983112) (lf 136905372803303) (lf 136905372803303)) (node (lf 3293455) (lf 1062977062656868402) (lf 3293455) (lf 3293455))) (node (node (lf 3288670225) (lf 9371783751342576058408) (lf 3288670225) (lf 3288670225)) (node (lf 7718264915) (lf 17247387660) (lf 7718264915) (lf 7718264915)) (node (lf 7181295663) (lf 90162369609742) (lf 7181295663) (lf 7181295663)) (lf 3342663))) (node (node (node (lf 25840603766799) (lf 3473789) (lf 25840603766799) (lf 25840603766799)) (node (lf 12685107381) (lf 9371909855430677545006) (lf 12685107381) (lf 12685107381)) (node (lf 67626341195851) (lf 1157554857747251238) (lf 67626341195851) (lf 67626341195851)) (node (lf 136905775440055) (lf 1107976775717404698) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 10478164998020239958028) (lf 8043618169236979400728) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 125358554316997) (lf 9372026955618059157562) (lf 125358554316997) (lf 125358554316997)) (node (lf 2105567) (lf 1157562559026380908) (lf 2105567) (lf 2105567)) (node (lf 139105067049149) (lf 882796790993535014) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 128104447402121) (lf 8043564129339985739806) (lf 128104447402121) (lf 128104447402121)) (node (lf 129756332400836) (lf 9372081014206750490710) (lf 129756332400836) (lf 129756332400836)) (node (lf 9150634525732254580904) (lf 9224470989938833129480) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3408159) (lf 1107993268392116292) (lf 3408159) (lf 3408159))) (node (node (lf 7717953587) (lf 8855392010868080934952) (lf 7717953587) (lf 7717953587)) (node (lf 12544200349672429731908) (lf 10804936718) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 9445818463007429755056) (lf 1044926379994693646) (lf 9445818463007429755056) (lf 9445818463007429755056)) (lf 3539285))) (node (node (node (lf 82209907429036952849055752) (lf 8043492064049366286352) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 4228309023) (lf 9150512901047276126260) (lf 4228309023) (lf 4228309023)) (node (lf 6241869901) (lf 141303753916466) (lf 6241869901) (lf 6241869901)) (node (lf 113643749955257345633878072) (lf 1098986069003108378) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 1319071) (lf 7600815248872875294748) (lf 1319071) (lf 1319071)) (node (lf 57729259987013) (lf 9371927884122838220872) (lf 57729259987013) (lf 57729259987013)) (node (lf 1990885) (lf 945830694041534472) (lf 1990885) (lf 1990885)) (node (lf 9445881521099733975230) (lf 1062940778772906022) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 1925293) (lf 7600977379558972555294) (lf 1925293) (lf 1925293)) (node (lf 122059751022790) (lf 141303082745889) (lf 122059751022790) (lf 122059751022790)) (node (lf 68726792478765) (lf 129749620047884) (lf 68726792478765) (lf 68726792478765)) (node (lf 3457321) (lf 8707809067571555745862) (lf 3457321) (lf 3457321))) (node (node (lf 31339772796967) (lf 9372062974519473537064) (lf 31339772796967) (lf 31339772796967)) (node (lf 16443416773) (lf 91270269943834) (lf 16443416773) (lf 16443416773)) (node (lf 16577880275) (lf 945863679390810126) (lf 16577880275) (lf 16577880275)) (lf 3228003))) (node (node (node (lf 14228553884) (lf 7600878292670588829712) (lf 14228553884) (lf 14228553884)) (node (lf 516153) (lf 9298086854736732602422) (lf 516153) (lf 516153)) (node (lf 16980353181) (lf 945864784204152902) (lf 16980353181) (lf 16980353181)) (node (lf 68727732002875) (lf 1044950569250865178) (lf 68727732002875) (lf 68727732002875))) (node (node (lf 125355869667493) (lf 9371783744745506291740) (lf 125355869667493) (lf 125355869667493)) (node (lf 128107668906181) (lf 9371927886321861476428) (lf 128107668906181) (lf 128107668906181)) (node (lf 16577798375) (lf 1125974681820807176) (lf 16577798375) (lf 16577798375)) (node (lf 3350935) (lf 1044943972181000242) (lf 3350935) (lf 3350935))) (node (node (lf 130304007577765) (lf 9372026940224896368670) (lf 130304007577765) (lf 130304007577765)) (node (lf 16174948559) (lf 945844441561317384) (lf 16174948559) (lf 16174948559)) (node (lf 132507057627309) (lf 137447141163020) (lf 132507057627309) (lf 132507057627309)) (node (lf 3440961) (lf 1126029657402867786) (lf 3440961) (lf 3440961))) (node (node (lf 8120639543) (lf 9298122878036193493036) (lf 8120639543) (lf 8120639543)) (node (lf 135804116164807) (lf 141302814277658) (lf 135804116164807) (lf 135804116164807)) (node (lf 134706483601589) (lf 135247849668622) (lf 134706483601589) (lf 134706483601589)) (lf 3285391)))) (node (node (node (node (lf 92369178460297) (lf 3449251) (lf 92369178460297) (lf 92369178460297)) (node (lf 11585104751533025091610) (lf 8043699246124900122670) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 14564384969) (lf 1157560355171254308) (lf 14564384969) (lf 14564384969)) (node (lf 69826975260759) (lf 1062939679260966938) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 3959660571) (lf 9298122862643030704144) (lf 3959660571) (lf 3959660571)) (node (lf 1613893) (lf 8043708259921224646714) (lf 1613893) (lf 1613893)) (node (lf 17114587295) (lf 1157554860700041298) (lf 17114587295) (lf 17114587295)) (node (lf 9298289549712696230074) (lf 945846087204618276) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 57727112241161) (lf 9372080982320913285148) (lf 57727112241161) (lf 57727112241161)) (node (lf 59928820162635) (lf 9372062995410194464846) (lf 59928820162635) (lf 59928820162635)) (node (lf 136904835915945) (lf 945830694042025992) (lf 136904835915945) (lf 136904835915945)) (node (lf 3490065) (lf 1099008059235991602) (lf 3490065) (lf 3490065))) (node (node (lf 11879702697) (lf 9298059825442386935848) (lf 11879702697) (lf 11879702697)) (node (lf 133605361361107) (lf 17247584268) (lf 133605361361107) (lf 133605361361107)) (node (lf 1648379043382935598) (lf 108856348983310) (lf 1648379043382935598) (lf 1648379043382935598)) (lf 3539273))) (node (node (node (lf 1215997190170869775) (lf 3383707) (lf 1215997190170869775) (lf 1215997190170869775)) (node (lf 12685058205) (lf 9298239972726016966702) (lf 12685058205) (lf 12685058205)) (node (lf 67626072694811) (lf 141300398063666) (lf 67626072694811) (lf 67626072694811)) (node (lf 135805189939383) (lf 4966465562) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 34636696870927) (lf 9298239960631389061144) (lf 34636696870927) (lf 34636696870927)) (node (lf 179225630408775) (lf 8855355999663247949896) (lf 179225630408775) (lf 179225630408775)) (node (lf 2105565) (lf 1126035157578367094) (lf 2105565) (lf 2105565)) (node (lf 9445872513899808129212) (lf 1044926379994791974) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 128105521160357) (lf 8043591150937750011934) (lf 128105521160357) (lf 128105521160357)) (node (lf 1695823) (lf 9298276025712291807322) (lf 1695823) (lf 1695823)) (node (lf 893035) (lf 108856348885004) (lf 893035) (lf 893035)) (node (lf 3195173) (lf 9076743947946906239044) (lf 3195173) (lf 3195173))) (node (node (lf 33538661834789) (lf 8855401018067335692328) (lf 33538661834789) (lf 33538661834789)) (node (lf 12544308438262711230532) (lf 141300532297742) (lf 12544308438262711230532) (lf 12544308438262711230532)) (node (lf 7852679251) (lf 1125991174495322126) (lf 7852679251) (lf 7852679251)) (lf 3539287))) (node (node (node (lf 936845490254913672) (lf 7600815242275805528080) (lf 936845490254913672) (lf 936845490254913672)) (node (lf 8523341855) (lf 9372026952319524274228) (lf 8523341855) (lf 8523341855)) (node (lf 6241820701) (lf 141300398112836) (lf 6241820701) (lf 6241820701)) (node (lf 9445854497302812360920) (lf 945864778902454298) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 1351717) (lf 9371702679952213475356) (lf 1351717) (lf 1351717)) (node (lf 99135754527527676485877828) (lf 9372062992111659581512) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 133056612319460) (lf 1125974681820708872) (lf 133056612319460) (lf 133056612319460)) (node (lf 1056895) (lf 9224317884044176670758) (lf 1056895) (lf 1056895))) (node (node (lf 128655344124076) (lf 9371873817837565493278) (lf 128655344124076) (lf 128655344124076)) (node (lf 14899863750) (lf 88519812956168) (lf 14899863750) (lf 14899863750)) (node (lf 62129722466349) (lf 90163309215756) (lf 62129722466349) (lf 62129722466349)) (node (lf 3506477) (lf 9224471024023693590598) (lf 3506477) (lf 3506477))) (node (node (lf 11437512784544570728498) (lf 9297942734051098345516) (lf 11437512784544570728498) (lf 11437512784544570728498)) (node (lf 65427317907539) (lf 17247387674) (lf 65427317907539) (lf 65427317907539)) (node (lf 68727597867123) (lf 1126007667169984526) (lf 68727597867123) (lf 68727597867123)) (lf 3178857))) (node (node (node (lf 14429905055) (lf 8043618164838932889616) (lf 14429905055) (lf 14429905055)) (node (lf 1564861) (lf 9371900852629469298742) (lf 1564861) (lf 1564861)) (node (lf 6376087583) (lf 1157552660871446598) (lf 6376087583) (lf 6376087583)) (node (lf 69827243630651) (lf 1126015363751493658) (lf 69827243630651) (lf 69827243630651))) (node (node (lf 30239724216359) (lf 9371864809538799108124) (lf 30239724216359) (lf 30239724216359)) (node (lf 8560262142083443769540) (lf 9298276018015710412876) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 16577781927) (lf 7748380183268449107976) (lf 16577781927) (lf 16577781927)) (node (lf 3514795) (lf 1126008766681628722) (lf 3514795) (lf 3514795))) (node (node (lf 3288719399) (lf 7379481348182792060968) (lf 3288719399) (lf 3288719399)) (node (lf 14027432081) (lf 1157554855733985288) (lf 14027432081) (lf 14027432081)) (node (lf 9298240007368016167084) (lf 1107994367903711244) (lf 9298240007368016167084) (lf 9298240007368016167084)) (node (lf 3547567) (lf 8707908153360427843666) (lf 3547567) (lf 3547567))) (node (node (lf 8120639529) (lf 9371756733043346669614) (lf 8120639529) (lf 8120639529)) (node (lf 14967038151) (lf 141303082745882) (lf 14967038151) (lf 14967038151)) (node (lf 136905641074869) (lf 1098993765584617486) (lf 136905641074869) (lf 136905641074869)) (lf 3457393))))) (node (node (node (node (node (lf 22541666230281) (lf 3195253) (lf 22541666230281) (lf 22541666230281)) (node (lf 16711622839) (lf 9150404811357684154414) (lf 16711622839) (lf 16711622839)) (node (lf 5973401685) (lf 137449758998554) (lf 5973401685) (lf 5973401685)) (node (lf 9298276040563618513076) (lf 1126029657402867726) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 14362787998) (lf 8855337954478412857360) (lf 14362787998) (lf 14362787998)) (node (lf 1548473) (lf 9298239977124063477814) (lf 1548473) (lf 1548473)) (node (lf 6375989279) (lf 1157562556476244038) (lf 6375989279) (lf 6375989279)) (node (lf 114248065300118170422165562) (lf 1099008059235991578) (lf 114248065300118170422165562) (lf 114248065300118170422165562))) (node (node (lf 127005875314855) (lf 7896161312436369653788) (lf 127005875314855) (lf 127005875314855)) (node (lf 8560262142083443753096) (lf 8855401038958056620110) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 66528037642281) (lf 945830694041829384) (lf 66528037642281) (lf 66528037642281)) (node (lf 3326217) (lf 135247849668658) (lf 3326217) (lf 3326217))) (node (node (lf 1450033) (lf 7379517376979811090472) (lf 1450033) (lf 1450033)) (node (lf 1728595) (lf 1157562552315494408) (lf 1728595) (lf 1728595)) (node (lf 8523751531) (lf 1062964968028782604) (lf 8523751531) (lf 8523751531)) (node (lf 3293509) (lf 9076897078030818508882) (lf 3293509) (lf 3293509)))) (node (node (node (lf 24740957921293) (lf 3244411) (lf 24740957921293) (lf 24740957921293)) (node (lf 4094124061) (lf 9150512897748741242926) (lf 4094124061) (lf 4094124061)) (node (lf 14564368537) (lf 882796797234806822) (lf 14564368537) (lf 14564368537)) (node (lf 13798732086666477846582) (lf 882796790993436698) (lf 13798732086666477846582) (lf 13798732086666477846582))) (node (node (lf 50031738740763) (lf 9372080975723843518480) (lf 50031738740763) (lf 50031738740763)) (node (lf 178126521466949) (lf 9298122885732774887482) (lf 178126521466949) (lf 178126521466949)) (node (lf 1056861) (lf 1157562557281550418) (lf 1056861) (lf 1056861)) (node (lf 114852675792889672658288700) (lf 1125990074983792676) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 97318121824421) (lf 8043537107742221467678) (lf 97318121824421) (lf 97318121824421)) (node (lf 59928820162629) (lf 9371927890719907987540) (lf 59928820162629) (lf 59928820162629)) (node (lf 136905372803273) (lf 8560235080896750436360) (lf 136905372803273) (lf 136905372803273)) (node (lf 3490073) (lf 1126035154961088562) (lf 3490073) (lf 3490073))) (node (node (lf 16174686381) (lf 7822347321140702724136) (lf 16174686381) (lf 16174686381)) (node (lf 133055538446547) (lf 141303619682316) (lf 133055538446547) (lf 133055538446547)) (node (lf 62129722695761) (lf 135247849275406) (lf 62129722695761) (lf 62129722695761)) (lf 3342667))) (node (node (node (lf 9346855575561) (lf 7600761199080276983824) (lf 9346855575561) (lf 9346855575561)) (node (lf 9298010295745849426076) (lf 7600896326860307644468) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 1126021967399051474) (lf 10805133362) (lf 1126021967399051474) (lf 1126021967399051474)) (node (lf 9372063017957162926262) (lf 135247849472026) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 14966841503) (lf 7526983236581629083676) (lf 14966841503) (lf 14966841503)) (node (lf 127008023060679) (lf 9371873840927309676616) (lf 127008023060679) (lf 127008023060679)) (node (lf 2105553) (lf 1062924286097981448) (lf 2105553) (lf 2105553)) (node (lf 8523800671) (lf 882796791396335654) (lf 8523800671) (lf 8523800671))) (node (node (lf 8560081976655523119240) (lf 8043618172535514284062) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 43435743043599) (lf 9372081028500401651824) (lf 43435743043599) (lf 43435743043599)) (node (lf 8255266891) (lf 91262015455244) (lf 8255266891) (lf 8255266891)) (node (lf 3162407) (lf 945864778902487110) (lf 3162407) (lf 3162407))) (node (node (lf 11363716799950966136868) (lf 9150566937645734903848) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 14832804051) (lf 141302814277646) (lf 14832804051) (lf 14832804051)) (node (lf 8255332435) (lf 127550328553486) (lf 8255332435) (lf 8255332435)) (lf 3440993))) (node (node (node (lf 12147990681) (lf 7379481334988652527632) (lf 12147990681) (lf 12147990681)) (node (lf 12819292335) (lf 9371783759039157452854) (lf 12819292335) (lf 12819292335)) (node (lf 16980353243) (lf 1157554859760517188) (lf 16980353243) (lf 16980353243)) (node (lf 2056315) (lf 1126008766681628698) (lf 2056315) (lf 2056315))) (node (node (lf 160532187643941) (lf 9371729701549977747484) (lf 160532187643941) (lf 160532187643941)) (node (lf 128106595147973) (lf 9150512914241415659596) (lf 128106595147973) (lf 128106595147973)) (node (lf 16443613413) (lf 891787497707880456) (lf 16443613413) (lf 16443613413)) (node (lf 2105597) (lf 1044942872669356082) (lf 2105597) (lf 2105597))) (node (node (lf 59927477723149) (lf 9298122870339612098590) (lf 59927477723149) (lf 59927477723149)) (node (lf 7583965261) (lf 88519813251080) (lf 7583965261) (lf 7583965261)) (node (lf 13429788191944845393964) (lf 108856349179916) (lf 13429788191944845393964) (lf 13429788191944845393964)) (node (lf 3506485) (lf 1126015363751493706) (lf 3506485) (lf 3506485))) (node (node (lf 135802505322663) (lf 7600977387255553949740) (lf 135802505322663) (lf 135802505322663)) (node (lf 119311441748167) (lf 10805133338) (lf 119311441748167) (lf 119311441748167)) (node (lf 68727597867093) (lf 1098987168514752526) (lf 68727597867093) (lf 68727597867093)) (lf 3178861)))) (node (node (node (node (lf 1188972293469110281) (lf 3162487) (lf 1188972293469110281) (lf 1188972293469110281)) (node (lf 12416524441) (lf 8855274920576303972398) (lf 12416524441) (lf 12416524441)) (node (lf 5973385289) (lf 1157532867380150308) (lf 5973385289) (lf 5973385289)) (node (lf 9298276040562678857908) (lf 747687700647411738) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 10330573028833030774792) (lf 9371864802941729341456) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 1515697) (lf 8043681238323460374586) (lf 1515697) (lf 1515697)) (node (lf 17114587355) (lf 141303082745930) (lf 17114587355) (lf 17114587355)) (node (lf 139105067163867) (lf 1126034055449444378) (lf 139105067163867) (lf 139105067163867))) (node (node (lf 126455515512999) (lf 8855419025868775440412) (lf 126455515512999) (lf 126455515512999)) (node (lf 12175328519692063703115) (lf 8855419053356566134862) (lf 12175328519692063703115) (lf 12175328519692063703115)) (node (lf 1621361844068098088) (lf 1107960283043086344) (lf 1621361844068098088) (lf 1621361844068098088)) (node (lf 3326221) (lf 1098993765584617522) (lf 3326221) (lf 3326221))) (node (node (lf 3288703017) (lf 9371765736944066543656) (lf 3288703017) (lf 3288703017)) (node (lf 7718215763) (lf 90170758299660) (lf 7718215763) (lf 7718215763)) (node (lf 8523751471) (lf 1099005860212703244) (lf 8523751471) (lf 8523751471)) (node (lf 3227975) (lf 9224471044914414518380) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1207006483456327693) (lf 3391869) (lf 1207006483456327693) (lf 1207006483456327693)) (node (lf 4094009373) (lf 9298113871936450363438) (lf 4094009373) (lf 4094009373)) (node (lf 9150562459341049888920) (lf 945847192018108454) (lf 9150562459341049888920) (lf 9150562459341049888920)) (node (lf 140204444672215) (lf 1044926379994693658) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 51129237069837) (lf 8855193843688383250456) (lf 51129237069837) (lf 51129237069837)) (node (lf 116561924391109) (lf 9298140900131284402234) (lf 116561924391109) (lf 116561924391109)) (node (lf 1827037) (lf 1157562558757945448) (lf 1827037) (lf 1827037)) (node (lf 139105067245789) (lf 8560235096289913225252) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 128104984289447) (lf 8043555122140730982430) (lf 128104984289447) (lf 128104984289447)) (node (lf 130306960629957) (lf 9298140915524447191126) (lf 130306960629957) (lf 130306960629957)) (node (lf 9150666052579048063176) (lf 9003056017858387312648) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3473693) (lf 9076689904751377694788) (lf 3473693) (lf 3473693))) (node (node (lf 32439284441139) (lf 9298086847040151207976) (lf 32439284441139) (lf 32439284441139)) (node (lf 64327135158341) (lf 17247191054) (lf 64327135158341) (lf 64327135158341)) (node (lf 1153054011597586608) (lf 882796790993436686) (lf 1153054011597586608) (lf 1153054011597586608)) (lf 3424597))) (node (node (node (lf 44531361898505) (lf 7379409277394614468624) (lf 44531361898505) (lf 44531361898505)) (node (lf 4228341791) (lf 8855355988668131672116) (lf 4228341791) (lf 4228341791)) (node (lf 137453719216338) (lf 141302814277682) (lf 137453719216338) (lf 137453719216338)) (node (lf 113643749955258445950943288) (lf 945863679390810138) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 270365) (lf 9297870667660967264284) (lf 270365) (lf 270365)) (node (lf 126458200178887) (lf 9371909869724328706120) (lf 126458200178887) (lf 126458200178887)) (node (lf 23757471850) (lf 882780298318823432) (lf 23757471850) (lf 23757471850)) (node (lf 140204578889919) (lf 7748524314949199642662) (lf 140204578889919) (lf 140204578889919))) (node (node (lf 12550791341) (lf 7600959365160463040542) (lf 12550791341) (lf 12550791341)) (node (lf 5302181903) (lf 17247584289) (lf 5302181903) (lf 5302181903)) (node (lf 1941613) (lf 4966268940) (lf 1941613) (lf 1941613)) (node (lf 3309863) (lf 1107994367903744070) (lf 3309863) (lf 3309863))) (node (node (lf 16443154597) (lf 9298239969427482083368) (lf 16443154597) (lf 16443154597)) (node (lf 14564368581) (lf 141303753916430) (lf 14564368581) (lf 14564368581)) (node (lf 16846332147) (lf 137447141163022) (lf 16846332147) (lf 16846332147)) (lf 3539297))) (node (node (node (lf 12080873624) (lf 9371729694952907980816) (lf 12080873624) (lf 12080873624)) (node (lf 17114325167) (lf 7896134305132256542774) (lf 17114325167) (lf 17114325167)) (node (lf 14832803997) (lf 1157562556342026308) (lf 14832803997) (lf 14832803997)) (node (lf 69827377979451) (lf 134148203823130) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 125906229469349) (lf 7527109337371195686940) (lf 125906229469349) (lf 125906229469349)) (node (lf 128106595147913) (lf 8855401037858544992332) (lf 128106595147913) (lf 128106595147913)) (node (lf 16443547813) (lf 1062924286098096136) (lf 16443547813) (lf 16443547813)) (node (lf 3219847) (lf 1126007667169984562) (lf 3219847) (lf 3219847))) (node (node (lf 12684992677) (lf 9298140884738121613342) (lf 12684992677) (lf 12684992677)) (node (lf 7583965201) (lf 1157533965012746248) (lf 7583965201) (lf 7583965201)) (node (lf 132507057823917) (lf 129749620244492) (lf 132507057823917) (lf 132507057823917)) (node (lf 3506491) (lf 1126027458379579466) (lf 3506491) (lf 3506491))) (node (node (lf 3825655861) (lf 8043708252224643252268) (lf 3825655861) (lf 3825655861)) (node (lf 122609976631495) (lf 115457378631706) (lf 122609976631495) (lf 122609976631495)) (node (lf 13724936103172250681396) (lf 127550328750094) (lf 13724936103172250681396) (lf 13724936103172250681396)) (lf 3162479)))) (node (node (node (node (lf 110511187435657) (lf 3309943) (lf 110511187435657) (lf 110511187435657)) (node (lf 67624193450035) (lf 9298059828740921819182) (lf 67624193450035) (lf 67624193450035)) (node (lf 5973286937) (lf 1157552658589745188) (lf 5973286937) (lf 5973286937)) (node (lf 69827109511255) (lf 90164919828506) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 2080612379) (lf 9371873810140984098832) (lf 2080612379) (lf 2080612379)) (node (lf 2105521) (lf 8043699252721969889338) (lf 2105521) (lf 2105521)) (node (lf 14967038111) (lf 141304022384714) (lf 14967038111) (lf 14967038111)) (node (lf 9372081034555501134010) (lf 882795691481907236) (lf 9372081034555501134010) (lf 9372081034555501134010))) (node (node (lf 26940786663461) (lf 9298239962830412316700) (lf 26940786663461) (lf 26940786663461)) (node (lf 1486246157188972619) (lf 9150666037728258162766) (lf 1486246157188972619) (lf 1486246157188972619)) (node (lf 132506789404873) (lf 9224254817156718952456) (lf 132506789404873) (lf 132506789404873)) (node (lf 3326223) (lf 1099005860212703282) (lf 3326223) (lf 3326223))) (node (node (lf 7583703081) (lf 7600959370658021179432) (lf 7583703081) (lf 7583703081)) (node (lf 12470512453668972429395) (lf 107762944606220) (lf 12470512453668972429395) (lf 12470512453668972429395)) (node (lf 8523472943) (lf 91262015455246) (lf 8523472943) (lf 8523472943)) (lf 3375433))) (node (node (node (lf 43432789811215) (lf 3506557) (lf 43432789811215) (lf 43432789811215)) (node (lf 12685107357) (lf 8855419035764380090414) (lf 12685107357) (lf 12685107357)) (node (lf 67626341195803) (lf 1157559255793827878) (lf 67626341195803) (lf 67626341195803)) (node (lf 136905775308983) (lf 1125991174495322138) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 14832607389) (lf 9298059816646293913624) (lf 14832607389) (lf 14832607389)) (node (lf 1630279) (lf 9298276008120105762874) (lf 1630279) (lf 1630279)) (node (lf 1826977) (lf 1108019659557224564) (lf 1826977) (lf 1826977)) (node (lf 9445872513900345131228) (lf 891803990382493734) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 97318121808009) (lf 8855220868584682405918) (lf 97318121808009) (lf 97318121808009)) (node (lf 129757137731789) (lf 9150666044325327929434) (lf 129757137731789) (lf 129757137731789)) (node (lf 9150666052579047833768) (lf 9224479997138087886856) (lf 9150666052579047833768) (lf 9150666052579047833768)) (node (lf 3490079) (lf 1126007667170033732) (lf 3490079) (lf 3490079))) (node (node (lf 7717969971) (lf 9298113868637915480104) (lf 7717969971) (lf 7717969971)) (node (lf 12544308438262711230546) (lf 17247387662) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 1990771) (lf 1062940778772611086) (lf 1990771) (lf 1990771)) (lf 3359063))) (node (node (node (lf 96767761850504) (lf 8855148803294062952464) (lf 96767761850504) (lf 96767761850504)) (node (lf 8523341879) (lf 9371873829932193398836) (lf 8523341879) (lf 8523341879)) (node (lf 6241869853) (lf 141304022384690) (lf 6241869853) (lf 6241869853)) (node (lf 136905775554793) (lf 1107993268392067098) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 1319069) (lf 7822176177757792567324) (lf 1319069) (lf 1319069)) (node (lf 40136939708425) (lf 9298239987019668127816) (lf 40136939708425) (lf 40136939708425)) (node (lf 1925351) (lf 1044909887320080392) (lf 1925351) (lf 1925351)) (node (lf 1153061709118423230) (lf 1098969576328740902) (lf 1153061709118423230) (lf 1153061709118423230))) (node (node (lf 1532079) (lf 8043699237328807100446) (lf 1532079) (lf 1532079)) (node (lf 13960339654) (lf 141303619682337) (lf 13960339654) (lf 13960339654)) (node (lf 59930564993069) (lf 134148203429900) (lf 59930564993069) (lf 59930564993069)) (node (lf 3506473) (lf 9002956972751445442630) (lf 3506473) (lf 3506473))) (node (node (lf 65424767508519) (lf 9372080988917983051816) (lf 65424767508519) (lf 65424767508519)) (node (lf 9003002018649834406084) (lf 3355713562) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 16846315731) (lf 1044942872669356046) (lf 16846315731) (lf 16846315731)) (lf 3260771))) (node (node (node (lf 12282224793) (lf 9371765723749927010320) (lf 12282224793) (lf 12282224793)) (node (lf 516145) (lf 9371873831031705026614) (lf 516145) (lf 516145)) (node (lf 1826911) (lf 945864782056669254) (lf 1826911) (lf 1826911)) (node (lf 68727731871803) (lf 1062964968028782618) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 125356406538405) (lf 7600977378459460927516) (lf 125356406538405) (lf 125356406538405)) (node (lf 119310502109321) (lf 9150666036628746534988) (lf 119310502109321) (lf 119310502109321)) (node (lf 15638257863) (lf 738665109035188232) (lf 15638257863) (lf 15638257863)) (node (lf 3416479) (lf 1062958370958917682) (lf 3416479) (lf 3416479))) (node (node (lf 130304812884133) (lf 9298275992726942973982) (lf 130304812884133) (lf 130304812884133)) (node (lf 14027448465) (lf 1157540562082611208) (lf 14027448465) (lf 14027448465)) (node (lf 139104127590573) (lf 891820483057057804) (lf 139104127590573) (lf 139104127590573)) (node (lf 3473729) (lf 1108019656671526986) (lf 3473729) (lf 3473729))) (node (node (lf 3825639449) (lf 9372026947921477763116) (lf 3825639449) (lf 3825639449)) (node (lf 14430134471) (lf 129749620105242) (lf 14430134471) (lf 14430134471)) (node (lf 139104933028053) (lf 137447141359630) (lf 139104933028053) (lf 139104933028053)) (lf 3309935)))) (node (node (node (node (lf 109961364504713) (lf 3473785) (lf 109961364504713) (lf 109961364504713)) (node (lf 16845873339) (lf 8855355985369596788782) (lf 16845873339) (lf 16845873339)) (node (lf 16711885015) (lf 1125990077601628196) (lf 16711885015) (lf 16711885015)) (node (lf 69826975260727) (lf 1098968476816801818) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 6107144219) (lf 9371927853336512643088) (lf 6107144219) (lf 6107144219)) (node (lf 46734412161093) (lf 9298086856935755857978) (lf 46734412161093) (lf 46734412161093)) (node (lf 778333) (lf 1098993768604794962) (lf 778333) (lf 778333)) (node (lf 9372076526007534436538) (lf 1044925280483164196) (lf 9372076526007534436538) (lf 9372076526007534436538))) (node (node (lf 57727649128485) (lf 6420223629252828135454) (lf 57727649128485) (lf 57727649128485)) (node (lf 51132458688581) (lf 9372081009808703979598) (lf 51132458688581) (lf 51132458688581)) (node (lf 128108608430249) (lf 1062924286098489352) (lf 128108608430249) (lf 128108608430249)) (node (lf 3522833) (lf 1108015258624950322) (lf 3522833) (lf 3522833))) (node (node (lf 11879702673) (lf 9371846801737359360040) (lf 11879702673) (lf 11879702673)) (node (lf 133605361377491) (lf 115459526115340) (lf 133605361377491) (lf 133605361377491)) (node (lf 1648386739964330030) (lf 4966268942) (lf 1648386739964330030) (lf 1648386739964330030)) (lf 3162443))) (node (node (node (lf 1216014782356914191) (lf 3408255) (lf 1216014782356914191) (lf 1216014782356914191)) (node (lf 16980091061) (lf 9372026949020989390894) (lf 16980091061) (lf 16980091061)) (node (lf 67626072629275) (lf 108856349179937) (lf 67626072629275) (lf 67626072629275)) (node (lf 9372063017957968363734) (lf 115454224252954) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 52231030431771) (lf 9372026936926361485336) (lf 52231030431771) (lf 52231030431771)) (node (lf 179226167279687) (lf 9371864833728054919240) (lf 179226167279687) (lf 179226167279687)) (node (lf 1810593) (lf 1157562559697469558) (lf 1810593) (lf 1810593)) (node (lf 9445872510601273245884) (lf 1062940778772709414) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 128104447385737) (lf 7379517371482252951582) (lf 128104447385737) (lf 128104447385737)) (node (lf 5436465227) (lf 9372063002007264231514) (lf 5436465227) (lf 5436465227)) (node (lf 8255283307) (lf 115454223958028) (lf 8255283307) (lf 8255283307)) (node (lf 3227941) (lf 9224317900536851087428) (lf 3227941) (lf 3227941))) (node (node (lf 64324987412517) (lf 9150548923247225389096) (lf 64324987412517) (lf 64324987412517)) (node (lf 119311307530437) (lf 17247584270) (lf 119311307530437) (lf 119311307530437)) (node (lf 7852679219) (lf 107756703334414) (lf 7852679219) (lf 7852679219)) (lf 3539291))) (node (node (node (lf 936845490254913672) (lf 8043537100045640073232) (lf 936845490254913672) (lf 936845490254913672)) (node (lf 12819325111) (lf 9372062981116543303732) (lf 12819325111) (lf 12819325111)) (node (lf 6241755165) (lf 945863684692525124) (lf 6241755165) (lf 6241755165)) (node (lf 9445854497302812360888) (lf 1044943972181000218) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 29140078370853) (lf 7600842270470639566876) (lf 29140078370853) (lf 29140078370853)) (node (lf 99135754527527676485877768) (lf 9372081006510169096264) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 15906709733) (lf 738665108095582216) (lf 15906709733) (lf 15906709733)) (node (lf 1056893) (lf 9224480013630762303526) (lf 1056893) (lf 1056893))) (node (node (lf 1417261) (lf 7896161313535881281566) (lf 1417261) (lf 1417261)) (node (lf 1712209) (lf 74775447846920) (lf 1712209) (lf 1712209)) (node (lf 68726792233005) (lf 91262820859916) (lf 68726792233005) (lf 68726792233005)) (node (lf 3277107) (lf 1044950569250865226) (lf 3277107) (lf 3277107))) (node (node (lf 11437512784544570728486) (lf 9371729710346070769708) (lf 11437512784544570728486) (lf 11437512784544570728486)) (node (lf 65426781003847) (lf 107762944606234) (lf 65426781003847) (lf 65426781003847)) (node (lf 66528306159669) (lf 108856617779214) (lf 66528306159669) (lf 66528306159669)) (lf 3211625))) (node (node (node (lf 12215107736) (lf 9297996761853464100880) (lf 12215107736) (lf 12215107736)) (node (lf 1564857) (lf 9371909859828724056118) (lf 1564857) (lf 1564857)) (node (lf 6376054863) (lf 1157554859894734918) (lf 6376054863) (lf 6376054863)) (node (lf 69827243499579) (lf 1062977062656868378) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 161631296618535) (lf 7822347314543632957468) (lf 161631296618535) (lf 161631296618535)) (node (lf 7969930299079227113608) (lf 9372062994310682837068) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 15503777959) (lf 8707610875103090622472) (lf 15503777959) (lf 15503777959)) (node (lf 3547567) (lf 115454224449586) (lf 3547567) (lf 3547567))) (node (node (lf 3154436111) (lf 7822203205952626606120) (lf 3154436111) (lf 3154436111)) (node (lf 16174948553) (lf 1157559253780561928) (lf 16174948553) (lf 16174948553)) (node (lf 8855504637150434525356) (lf 1126008766681628684) (lf 8855504637150434525356) (lf 8855504637150434525356)) (node (lf 3178821) (lf 9076843034835289964626) (lf 3178821) (lf 3178821))) (node (node (lf 8120639513) (lf 7379517380278345973806) (lf 8120639513) (lf 8120639513)) (node (lf 16577716439) (lf 134151224066074) (lf 16577716439) (lf 16577716439)) (node (lf 139104664461493) (lf 1108000964973576206) (lf 139104664461493) (lf 139104664461493)) (lf 3482023))))) (node (node (node (node (node (lf 40133852274697) (lf 3277173) (lf 40133852274697) (lf 40133852274697)) (node (lf 12416622761) (lf 9297978763947629002798) (lf 12416622761) (lf 12416622761)) (node (lf 5973401673) (lf 141304022384666) (lf 5973401673) (lf 5973401673)) (node (lf 9298276040563618382004) (lf 1108019656671526926) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 1253401) (lf 7600977371862391160848) (lf 1253401) (lf 1253401)) (node (lf 1548465) (lf 9372026953419035902006) (lf 1548465) (lf 1548465)) (node (lf 8523603999) (lf 141301337702474) (lf 8523603999) (lf 8523603999)) (node (lf 114248139087094465260372026) (lf 1108015258624950298) (lf 114248139087094465260372026) (lf 114248139087094465260372026))) (node (node (lf 127005875364007) (lf 8855392004271011168284) (lf 127005875364007) (lf 127005875364007)) (node (lf 50033081294923) (lf 9150548944137946316878) (lf 50033081294923) (lf 50033081294923)) (node (lf 62129453998121) (lf 1044909887320375304) (lf 62129453998121) (lf 62129453998121)) (node (lf 3178765) (lf 137447141359666) (lf 3178765) (lf 3178765))) (node (node (lf 3288719405) (lf 7822239234749645635624) (lf 3288719405) (lf 3288719405)) (node (lf 50033618231379) (lf 17247092748) (lf 50033618231379) (lf 50033618231379)) (node (lf 7584178255) (lf 1098993765584617484) (lf 7584178255) (lf 7584178255)) (node (lf 3342661) (lf 9224471030620763357266) (lf 3342661) (lf 3342661)))) (node (node (node (lf 42333143965709) (lf 3277179) (lf 42333143965709) (lf 42333143965709)) (node (lf 4094074925) (lf 9298086850338686091310) (lf 4094074925) (lf 4094074925)) (node (lf 16711885001) (lf 1157532867514368038) (lf 16711885001) (lf 16711885001)) (node (lf 13798705064518622036022) (lf 891803990382395418) (lf 13798705064518622036022) (lf 13798705064518622036022))) (node (node (lf 6107389979) (lf 8043483061248158040088) (lf 6107389979) (lf 6107389979)) (node (lf 117111747322053) (lf 9371909862027747311674) (lf 117111747322053) (lf 117111747322053)) (node (lf 729169) (lf 1157554862176436328) (lf 729169) (lf 729169)) (node (lf 114852675792889672121417788) (lf 891802891139465252) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 101716168335525) (lf 8855193846986918133790) (lf 101716168335525) (lf 101716168335525)) (node (lf 59929625468997) (lf 9298239993616737894484) (lf 59929625468997) (lf 59929625468997)) (node (lf 136905372803241) (lf 8707809033486695284744) (lf 136905372803241) (lf 136905372803241)) (node (lf 3522841) (lf 891820483325509700) (lf 3522841) (lf 3522841))) (node (node (lf 11879653521) (lf 7896134297435675148328) (lf 11879653521) (lf 11879653521)) (node (lf 1744981) (lf 141303753916428) (lf 1744981) (lf 1744981)) (node (lf 111225898279994892218925104) (lf 137447140966414) (lf 111225898279994892218925104) (lf 111225898279994892218925104)) (lf 3277139))) (node (node (node (lf 26939175854093) (lf 8855139796094808195088) (lf 26939175854093) (lf 26939175854093)) (node (lf 1564735) (lf 8043618184630142189620) (lf 1564735) (lf 1564735)) (node (lf 122060556427474) (lf 17247584306) (lf 122060556427474) (lf 122060556427474)) (node (lf 9372058511608756486326) (lf 137447141163034) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 122058542678175) (lf 7600770212876601507868) (lf 122058542678175) (lf 122058542678175)) (node (lf 117661570236615) (lf 9298113886230101524552) (lf 117661570236615) (lf 117661570236615)) (node (lf 1712289) (lf 1098953083653816328) (lf 1712289) (lf 1712289)) (node (lf 8523800639) (lf 9076680881059448520742) (lf 8523800639) (lf 8523800639))) (node (node (lf 8560118005452542083208) (lf 8855274911780210950174) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 6375989323) (lf 9372081032898448162936) (lf 6375989323) (lf 6375989323)) (node (lf 16846266603) (lf 3355656204) (lf 16846266603) (lf 16846266603)) (node (lf 3211559) (lf 1044943972181033030) (lf 3211559) (lf 3211559))) (node (node (lf 12416622757) (lf 9298140890235679752232) (lf 12416622757) (lf 12416622757)) (node (lf 134704470319301) (lf 141303082745870) (lf 134704470319301) (lf 134704470319301)) (node (lf 8255332403) (lf 129749620244494) (lf 8255332403) (lf 8255332403)) (lf 3473761))) (node (node (node (lf 14295474329) (lf 7527055287578597376016) (lf 14295474329) (lf 14295474329)) (node (lf 12819292319) (lf 9371846809433940754486) (lf 12819292319) (lf 12819292319)) (node (lf 14832853149) (lf 1157559257807093828) (lf 14832853149) (lf 14832853149)) (node (lf 69827377979507) (lf 115454224449562) (lf 69827377979507) (lf 69827377979507))) (node (node (lf 160532187676709) (lf 7379508363183486566428) (lf 160532187676709) (lf 160532187676709)) (node (lf 110514274869385) (lf 9298086866831360507980) (lf 110514274869385) (lf 110514274869385)) (node (lf 15906676933) (lf 74771756957704) (lf 15906676933) (lf 15906676933)) (node (lf 2105593) (lf 1062957271447273522) (lf 2105593) (lf 2105593))) (node (node (lf 11068532865974057410572) (lf 9371909846634584522782) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 5436448785) (lf 882794046778015752) (lf 5436448785) (lf 5436448785)) (node (lf 132507057873069) (lf 4966465548) (lf 132507057873069) (lf 132507057873069)) (node (lf 3359031) (lf 1062977062656868426) (lf 3359031) (lf 3359031))) (node (node (lf 16577454263) (lf 8043699245025388494892) (lf 16577454263) (lf 16577454263)) (node (lf 135804250415315) (lf 17247584282) (lf 135804250415315) (lf 135804250415315)) (node (lf 68727597867061) (lf 1107994367903711246) (lf 68727597867061) (lf 68727597867061)) (lf 3195245)))) (node (node (node (node (lf 1188989885655154697) (lf 3211639) (lf 1188989885655154697) (lf 1188989885655154697)) (node (lf 16711622825) (lf 9371783754641110941742) (lf 16711622825) (lf 16711622825)) (node (lf 8120901717) (lf 141298250629156) (lf 8120901717) (lf 8120901717)) (node (lf 2023543) (lf 90163309215770) (lf 2023543) (lf 2023543))) (node (node (lf 1253513) (lf 8043708236831480463376) (lf 1253513) (lf 1253513)) (node (lf 1515681) (lf 9150485882748046737466) (lf 1515681) (lf 1515681)) (node (lf 14967070879) (lf 141303619682378) (lf 14967070879) (lf 14967070879)) (node (lf 140204578791643) (lf 1126035154961088538) (lf 140204578791643) (lf 140204578791643))) (node (node (lf 126456052383911) (lf 9150566931048665137180) (lf 126456052383911) (lf 126456052383911)) (node (lf 1486237360290627659) (lf 9150566958536455831630) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 1621357445551554600) (lf 1125974681821003784) (lf 1621357445551554600) (lf 1621357445551554600)) (node (lf 3211535) (lf 1108000964973576242) (lf 3211535) (lf 3211535))) (node (node (lf 3288702993) (lf 8043618178033072422952) (lf 3288702993) (lf 3288702993)) (node (lf 6107619411) (lf 141298250317836) (lf 6107619411) (lf 6107619411)) (node (lf 7583948847) (lf 1126027458379579404) (lf 7583948847) (lf 7583948847)) (node (lf 3260743) (lf 9224480052113669275756) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1207006484530069517) (lf 3416479) (lf 1207006484530069517) (lf 1207006484530069517)) (node (lf 8389107757) (lf 9371900848231422787630) (lf 8389107757) (lf 8389107757)) (node (lf 1794139) (lf 1157540564095877158) (lf 1794139) (lf 1794139)) (node (lf 140204444672183) (lf 1062940778772611098) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 10478164998020239958042) (lf 9297915701458217795608) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 125358017413317) (lf 9371927876426256826426) (lf 125358017413317) (lf 125358017413317)) (node (lf 1827033) (lf 1157559260491448428) (lf 1827033) (lf 1827033)) (node (lf 139105067245757) (lf 9076743930354720194596) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 101716168335497) (lf 7379481342685233922078) (lf 101716168335497) (lf 101716168335497)) (node (lf 1062970472298815684) (lf 9371927891819419615318) (lf 1062970472298815684) (lf 1062970472298815684)) (node (lf 9150666052579048063144) (lf 9003074032256896827400) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3490077) (lf 945863679390859332) (lf 3490077) (lf 3490077))) (node (node (lf 3691421747) (lf 9371873823335123632168) (lf 3691421747) (lf 3691421747)) (node (lf 64327403610181) (lf 141298250317838) (lf 64327403610181) (lf 64327403610181)) (node (lf 1153054011597390000) (lf 891803990382395406) (lf 1153054011597390000) (lf 1153054011597390000)) (lf 3473749))) (node (node (node (lf 82209907429036952849072140) (lf 7526983229984559317008) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 8523341883) (lf 9371864822732938641460) (lf 8523341883) (lf 8523341883)) (node (lf 137453853434066) (lf 141303082745906) (lf 137453853434066) (lf 137453853434066)) (node (lf 113643749955258445950812216) (lf 1044942872669356058) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 270361) (lf 9371657643955939688476) (lf 270361) (lf 270361)) (node (lf 1646665) (lf 8855419050058031251528) (lf 1646665) (lf 1646665)) (node (lf 1892581) (lf 891787497707782152) (lf 1892581) (lf 1892581)) (node (lf 140204578693311) (lf 9224263840848648126502) (lf 140204578693311) (lf 140204578693311))) (node (node (lf 1433773) (lf 8043681222930297585694) (lf 1433773) (lf 1433773)) (node (lf 6375989263) (lf 141301337702433) (lf 6375989263) (lf 6375989263)) (node (lf 68727060930667) (lf 115454224056332) (lf 68727060930667) (lf 68727060930667)) (node (lf 3326247) (lf 1126008766681661510) (lf 3326247) (lf 3326247))) (node (node (lf 1098981675520925860) (lf 9372026945722454507560) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 16443449557) (lf 141304022384654) (lf 16443449557) (lf 16443449557)) (node (lf 16443662547) (lf 891820483057057806) (lf 16443662547) (lf 16443662547)) (lf 3162467))) (node (node (node (lf 14228357272) (lf 7600869285471334072336) (lf 14228357272) (lf 14228357272)) (node (lf 17114325151) (lf 8855364996966898057270) (lf 17114325151) (lf 17114325151)) (node (lf 16980353229) (lf 141300532330566) (lf 16980353229) (lf 16980353229)) (node (lf 68727732068443) (lf 135247849668634) (lf 68727732068443) (lf 68727732068443))) (node (node (lf 125906229502117) (lf 8043618171436002656284) (lf 125906229502117) (lf 125906229502117)) (node (lf 128107132035269) (lf 8855419052257054507084) (lf 128107132035269) (lf 128107132035269)) (node (lf 15369543845) (lf 1098953083653931016) (lf 15369543845) (lf 15369543845)) (node (lf 3252619) (lf 108856617779250) (lf 3252619) (lf 3252619))) (node (node (lf 15906218149) (lf 9371927861033094037534) (lf 15906218149) (lf 15906218149)) (node (lf 14027448525) (lf 88519813447688) (lf 14027448525) (lf 14027448525)) (node (lf 139104396091597) (lf 134148203626508) (lf 139104396091597) (lf 139104396091597)) (node (lf 3350935) (lf 1099008059235991626) (lf 3350935) (lf 3350935))) (node (node (lf 3825655849) (lf 8855364991469339918380) (lf 3825655849) (lf 3825655849)) (node (lf 135804653068499) (lf 141301337702426) (lf 135804653068499) (lf 135804653068499)) (node (lf 13724918087124272185396) (lf 129749620441102) (lf 13724918087124272185396) (lf 13724918087124272185396)) (lf 3211631)))) (node (node (node (node (lf 110512261177481) (lf 3408249) (lf 110512261177481) (lf 110512261177481)) (node (lf 67624193450011) (lf 9371846805035894243374) (lf 67624193450011) (lf 67624193450011)) (node (lf 8120901657) (lf 1157554857613033508) (lf 8120901657) (lf 8120901657)) (node (lf 69827109511223) (lf 945846087204503578) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 32437673631771) (lf 8855391997673941401616) (lf 32437673631771) (lf 32437673631771)) (node (lf 2105505) (lf 9298077849736501100602) (lf 2105505) (lf 2105505)) (node (lf 17114587343) (lf 1044950573076250706) (lf 17114587343) (lf 17114587343)) (node (lf 9372081034555501002938) (lf 891802890870865956) (lf 9372081034555501002938) (lf 9372081034555501002938))) (node (node (lf 22542605918217) (lf 9372026939125384740892) (lf 22542605918217) (lf 22542605918217)) (node (lf 1679437) (lf 9298239990318203011150) (lf 1679437) (lf 1679437)) (node (lf 132506789404841) (lf 891787497976676360) (lf 132506789404841) (lf 132506789404841)) (node (lf 3440913) (lf 1108013059601662002) (lf 3440913) (lf 3440913))) (node (node (lf 7583703057) (lf 7896107275837910876200) (lf 7583703057) (lf 7583703057)) (node (lf 120410953392339) (lf 141300398063628) (lf 120410953392339) (lf 120410953392339)) (node (lf 1648386740367212622) (lf 3355656206) (lf 1648386740367212622) (lf 1648386740367212622)) (lf 3457353))) (node (node (node (lf 43433863553039) (lf 3539325) (lf 43433863553039) (lf 43433863553039)) (node (lf 16980091067) (lf 9371927869829187059758) (lf 16980091067) (lf 16980091067)) (node (lf 67626072694859) (lf 1157560355305472038) (lf 67626072694859) (lf 67626072694859)) (node (lf 135805995245751) (lf 107756703334426) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 120958896832669) (lf 9371864807339775852568) (lf 120958896832669) (lf 120958896832669)) (node (lf 47834058006599) (lf 9372062984415078187066) (lf 47834058006599) (lf 47834058006599)) (node (lf 1810649) (lf 1157560360539963508) (lf 1810649) (lf 1810649)) (node (lf 9445872513900345131196) (lf 91264431570982) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 128104984289445) (lf 9371729702649489375262) (lf 128104984289445) (lf 128104984289445)) (node (lf 129757137707204) (lf 9298239996915272777818) (lf 129757137707204) (lf 129757137707204)) (node (lf 9150666052578913616040) (lf 1744945164) (lf 9150666052578913616040) (lf 9150666052578913616040)) (node (lf 3522847) (lf 8707809066472044118084) (lf 3522847) (lf 3522847))) (node (node (lf 11289920815357227335731) (lf 9371900844932887904296) (lf 11289920815357227335731) (lf 11289920815357227335731)) (node (lf 12544308436063486623812) (lf 107762944606222) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 7986913395) (lf 1098969576328445966) (lf 7986913395) (lf 7986913395)) (lf 3424599))) (node (node (node (lf 114359947894920) (lf 9297870661063897497616) (lf 114359947894920) (lf 114359947894920)) (node (lf 4228243487) (lf 9150666023434607001652) (lf 4228243487) (lf 4228243487)) (node (lf 6241820749) (lf 891820489163980868) (lf 6241820749) (lf 6241820749)) (node (lf 136905775554777) (lf 1126007667169984538) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 1319065) (lf 8043537106642709839900) (lf 1319065) (lf 1319065)) (node (lf 57729259986953) (lf 9372026963314640552008) (lf 57729259986953) (lf 57729259986953)) (node (lf 1990887) (lf 1098953083653832712) (lf 1990887) (lf 1990887)) (node (lf 1153061708849987774) (lf 1107976775717699622) (lf 1153061708849987774) (lf 1153061708849987774))) (node (node (lf 1925295) (lf 8043708244528061857822) (lf 1925295) (lf 1925295)) (node (lf 14899871951) (lf 141296371073032) (lf 14899871951) (lf 14899871951)) (node (lf 68727060930637) (lf 135247849275404) (lf 68727060930637) (lf 68727060930637)) (node (lf 3522857) (lf 9224317901636362715206) (lf 3522857) (lf 3522857))) (node (node (lf 65424633258023) (lf 7600842279266732589100) (lf 65424633258023) (lf 65424633258023)) (node (lf 1761367) (lf 10804936730) (lf 1761367) (lf 1761367)) (node (lf 1126035163149394130) (lf 1062957271447273486) (lf 1126035163149394130) (lf 1126035163149394130)) (lf 3309923))) (node (node (node (lf 14429708441) (lf 7527109330774125920272) (lf 14429708441) (lf 14429708441)) (node (lf 466993) (lf 8855392018564662329398) (lf 466993) (lf 466993)) (node (lf 6376087639) (lf 1157540566243360838) (lf 6376087639) (lf 6376087639)) (node (lf 69827243696219) (lf 1098993765584617498) (lf 69827243696219) (lf 69827243696219))) (node (node (lf 125356406571173) (lf 8043699236229295472668) (lf 125356406571173) (lf 125356406571173)) (node (lf 128106595131529) (lf 9298239989218691383372) (lf 128106595131529) (lf 128106595131529)) (node (lf 15638257831) (lf 738665110645800968) (lf 15638257831) (lf 15638257831)) (node (lf 3449251) (lf 1098987168514752562) (lf 3449251) (lf 3449251))) (node (node (lf 1062952877965025444) (lf 9372080983420424912926) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 14027432137) (lf 1044923633363648520) (lf 14027432137) (lf 14027432137)) (node (lf 139104127393965) (lf 1126007667169984524) (lf 139104127393965) (lf 139104127393965)) (node (lf 3506497) (lf 1126034055449444426) (lf 3506497) (lf 3506497))) (node (node (lf 8120639541) (lf 9372080991117006307372) (lf 8120639541) (lf 8120639541)) (node (lf 16577650899) (lf 129753177489434) (lf 16577650899) (lf 16577650899)) (node (lf 139104933028021) (lf 1044950569250865166) (lf 139104933028021) (lf 139104933028021)) (lf 3408241)))) (node (node (node (node (lf 109962438246537) (lf 3506553) (lf 109962438246537) (lf 109962438246537)) (node (lf 16845889723) (lf 7896134300734210031662) (lf 16845889723) (lf 16845889723)) (node (lf 14564384921) (lf 1157562554194542628) (lf 14564384921) (lf 14564384921)) (node (lf 65428660084791) (lf 1107975676205760538) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 50031738724379) (lf 9298239956233342550032) (lf 50031738724379) (lf 50031738724379)) (node (lf 1459212463857270853) (lf 9371873833230728282170) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 778329) (lf 1157559258746617938) (lf 778329) (lf 778329)) (node (lf 2072701) (lf 1062939679261081636) (lf 2072701) (lf 2072701))) (node (node (lf 57727112224777) (lf 7379454321087469649950) (lf 57727112224777) (lf 57727112224777)) (node (lf 59928551710789) (lf 9298122900026426048596) (lf 59928551710789) (lf 59928551710789)) (node (lf 132506789388489) (lf 1098953083654324232) (lf 132506789388489) (lf 132506789388489)) (node (lf 3408153) (lf 1126029657402867762) (lf 3408153) (lf 3408153))) (node (node (lf 16174686383) (lf 8855355982071061905448) (lf 16174686383) (lf 16174686383)) (node (lf 119861130461395) (lf 141301337702412) (lf 119861130461395) (lf 119861130461395)) (node (lf 1974385) (lf 115454224056334) (lf 1974385) (lf 1974385)) (lf 3195211))) (node (node (node (lf 1216014783430656015) (lf 3441023) (lf 1216014783430656015) (lf 1216014783430656015)) (node (lf 12684992669) (lf 9372062977818008420398) (lf 12684992669) (lf 12684992669)) (node (lf 104576584825608357357961242) (lf 108862456250418) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 9372063017957968363702) (lf 127550328553498) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 10551960982613844549658) (lf 9372080980121890029592) (lf 10551960982613844549658) (lf 10551960982613844549658)) (node (lf 179226167328839) (lf 8855365006862502707272) (lf 179226167328839) (lf 179226167328839)) (node (lf 1777873) (lf 74767730311176) (lf 1777873) (lf 1777873)) (node (lf 2089087) (lf 1098969576328544294) (lf 2089087) (lf 2089087))) (node (node (lf 128105521160329) (lf 8043600158137004769310) (lf 128105521160329) (lf 128105521160329)) (node (lf 44535523106831) (lf 9372081016405773746266) (lf 44535523106831) (lf 44535523106831)) (node (lf 7315742795) (lf 129749619949580) (lf 7315742795) (lf 7315742795)) (node (lf 3260709) (lf 9224434994127162933316) (lf 3260709) (lf 3260709))) (node (node (lf 11363464596172608782372) (lf 9298122875837170237480) (lf 11363464596172608782372) (lf 11363464596172608782372)) (node (lf 14564368595) (lf 115457378631694) (lf 14564368595) (lf 14564368595)) (node (lf 8255365235) (lf 108856349179918) (lf 8255365235) (lf 8255365235)) (lf 3318163))) (node (node (node (lf 417819) (lf 8855193839290336739344) (lf 417819) (lf 417819)) (node (lf 12819325103) (lf 9372080995515052818484) (lf 12819325103) (lf 12819325103)) (node (lf 8389369885) (lf 1157540566109143108) (lf 8389369885) (lf 8389369885)) (node (lf 9445854497302812229816) (lf 1062958370958917658) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 1315079681447624741) (lf 7822203199355556839452) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 99135754527527676485861384) (lf 7822347340931912024140) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 16443580645) (lf 747672307484540936) (lf 16443580645) (lf 16443580645)) (node (lf 1056889) (lf 891820483057057842) (lf 1056889) (lf 1056889))) (node (node (lf 59926672416781) (lf 8043735266125826129950) (lf 59926672416781) (lf 59926672416781)) (node (lf 5436465229) (lf 141296371089416) (lf 5436465229) (lf 5436465229)) (node (lf 13429788193594314408012) (lf 91264431472652) (lf 13429788193594314408012) (lf 13429788193594314408012)) (node (lf 3326259) (lf 1062964968028782666) (lf 3326259) (lf 3326259))) (node (node (lf 12416639143) (lf 9371765739143089799212) (lf 12416639143) (lf 12416639143)) (node (lf 12617996333166656897094) (lf 141300398063642) (lf 12617996333166656897094) (lf 12617996333166656897094)) (node (lf 68727329415253) (lf 945864778902454286) (lf 68727329415253) (lf 68727329415253)) (lf 3228009))) (node (node (node (lf 14362591384) (lf 9371783738148436525072) (lf 14362591384) (lf 14362591384)) (node (lf 1564849) (lf 9298140897932261146678) (lf 1564849) (lf 1564849)) (node (lf 8523604055) (lf 1157559257941311558) (lf 8523604055) (lf 8523604055)) (node (lf 67627683373115) (lf 1099005860212703258) (lf 67627683373115) (lf 67627683373115))) (node (node (lf 161631833489447) (lf 8043708243428550230044) (lf 161631833489447) (lf 161631833489447)) (node (lf 8560226109437932765320) (lf 9372081008709192351820) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 1108013067185733798) (lf 882780298319118344) (lf 1108013067185733798) (lf 1108013067185733798)) (node (lf 3178761) (lf 127550328750130) (lf 3178761) (lf 3178761))) (node (node (lf 11879702695) (lf 9297942731852075089960) (lf 11879702695) (lf 11879702695)) (node (lf 14027399313) (lf 1107974028146950152) (lf 14027399313) (lf 14027399313)) (node (lf 9298240007368015970476) (lf 115454224449548) (lf 9298240007368015970476) (lf 9298240007368015970476)) (node (lf 3195205) (lf 9224416987425234813010) (lf 3195205) (lf 3195205))) (node (node (lf 12416639157) (lf 7600878309163263246382) (lf 12416639157) (lf 12416639157)) (node (lf 16577650887) (lf 141303619682330) (lf 16577650887) (lf 16577650887)) (node (lf 139104664330421) (lf 1126015363751493646) (lf 139104664330421) (lf 139104664330421)) (lf 3506545))))) (node (node (node (node (node (lf 40134926016521) (lf 3309941) (lf 40134926016521) (lf 40134926016521)) (node (lf 12416622745) (lf 9371765740242601426990) (lf 12416622745) (lf 12416622745)) (node (lf 8120901719) (lf 141298250432548) (lf 8120901719) (lf 8120901719)) (node (lf 9150688575524852891828) (lf 1126034055449444366) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 1261056277933719577) (lf 8043699229632225706000) (lf 1261056277933719577) (lf 1261056277933719577)) (node (lf 1548449) (lf 9372062982216054931510) (lf 1548449) (lf 1548449)) (node (lf 14967070935) (lf 127554154201162) (lf 14967070935) (lf 14967070935)) (node (lf 140204713140467) (lf 1126029657402867738) (lf 140204713140467) (lf 140204713140467))) (node (node (lf 100067236446375) (lf 9371900838335818137628) (lf 100067236446375) (lf 100067236446375)) (node (lf 58829174317131) (lf 9298122896727891165262) (lf 58829174317131) (lf 58829174317131)) (node (lf 66527500509225) (lf 1062924286098292744) (lf 66527500509225) (lf 66527500509225)) (node (lf 3244301) (lf 1044950569250865202) (lf 3244301) (lf 3244301))) (node (node (lf 3288719401) (lf 8855256902879259574312) (lf 3288719401) (lf 3288719401)) (node (lf 5839167571) (lf 10804740108) (lf 5839167571) (lf 5839167571)) (node (lf 7584178223) (lf 1108000964973576204) (lf 7584178223) (lf 7584178223)) (node (lf 3162439) (lf 9224480037820018114642) (lf 3162439) (lf 3162439)))) (node (node (node (lf 42334217707533) (lf 3309947) (lf 42334217707533) (lf 42334217707533)) (node (lf 4094074909) (lf 9371873826633658515502) (lf 4094074909) (lf 4094074909)) (node (lf 14564270233) (lf 1157533967026012198) (lf 14564270233) (lf 14564270233)) (node (lf 13798732086116386258998) (lf 91264431472666) (lf 13798732086116386258998) (lf 13798732086116386258998))) (node (node (lf 1286173) (lf 8043492068447412797464) (lf 1286173) (lf 1286173)) (node (lf 125907840344261) (lf 8855419042361449857082) (lf 125907840344261) (lf 125907840344261)) (node (lf 663585) (lf 1157559260223012968) (lf 663585) (lf 663585)) (node (lf 114852675792886373586534460) (lf 7748524313849688014884) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 92919941079177) (lf 9297915704756752678942) (lf 92919941079177) (lf 92919941079177)) (node (lf 59928551661581) (lf 9372026969911710318676) (lf 59928551661581) (lf 59928551661581)) (node (lf 132506789159081) (lf 9076743914961557405704) (lf 132506789159081) (lf 132506789159081)) (node (lf 3391773) (lf 7748524331441874059332) (lf 3391773) (lf 3391773))) (node (node (lf 16174686377) (lf 8855364989270316662824) (lf 16174686377) (lf 16174686377)) (node (lf 48933972369477) (lf 141304022384652) (lf 48933972369477) (lf 48933972369477)) (node (lf 132507057856721) (lf 90163309215758) (lf 132507057856721) (lf 132507057856721)) (lf 3375445))) (node (node (node (lf 44531361898509) (lf 9371648630159615164432) (lf 44531361898509) (lf 44531361898509)) (node (lf 4228341815) (lf 9150485879449511854132) (lf 4228341815) (lf 4228341815)) (node (lf 1126021967399051474) (lf 115459526115378) (lf 1126021967399051474) (lf 1126021967399051474)) (node (lf 2039929) (lf 891820483057057818) (lf 2039929) (lf 2039929))) (node (node (lf 1318945) (lf 8043492070646436053020) (lf 1318945) (lf 1318945)) (node (lf 126457663258823) (lf 9371900862525073948744) (lf 126457663258823) (lf 126457663258823)) (node (lf 9445732885817342951584) (lf 74768535633928) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 115457138711704186634616894) (lf 9224254833649393369126) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 8560118009301034123400) (lf 9297996769550045495326) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 5302214671) (lf 10805583884) (lf 5302214671) (lf 5302214671)) (node (lf 1941739) (lf 107756703137804) (lf 1941739) (lf 1941739)) (node (lf 3227943) (lf 1062958370958950470) (lf 3227943) (lf 3227943))) (node (node (lf 12685058213) (lf 9371927866530652176424) (lf 12685058213) (lf 12685058213)) (node (lf 14295916741) (lf 141303619682318) (lf 14295916741) (lf 14295916741)) (node (lf 7718199347) (lf 134148203626510) (lf 7718199347) (lf 7718199347)) (lf 3490145))) (node (node (node (lf 14295670937) (lf 7600842263873569800208) (lf 14295670937) (lf 14295670937)) (node (lf 17114325175) (lf 9371864823832450269238) (lf 17114325175) (lf 17114325175)) (node (lf 14832804045) (lf 1107993271278157892) (lf 14832804045) (lf 14832804045)) (node (lf 69827377979499) (lf 127550328750106) (lf 69827377979499) (lf 69827377979499))) (node (node (lf 99517413531813) (lf 8855256896282189807644) (lf 99517413531813) (lf 99517413531813)) (node (lf 128107132035271) (lf 8855392030659290234956) (lf 128107132035271) (lf 128107132035271)) (node (lf 15906676901) (lf 945830694041632776) (lf 15906676901) (lf 15906676901)) (node (lf 2105585) (lf 1098986069003108402) (lf 2105585) (lf 2105585))) (node (node (lf 11879686309) (lf 8855419026968287068190) (lf 11879686309) (lf 11879686309)) (node (lf 7583965257) (lf 1157532865501102088) (lf 7583965257) (lf 7583965257)) (node (lf 139104127639757) (lf 115454224252940) (lf 139104127639757) (lf 139104127639757)) (node (lf 3424567) (lf 1099005860212703306) (lf 3424567) (lf 3424567))) (node (node (lf 16577388711) (lf 9371864818334892130348) (lf 16577388711) (lf 16577388711)) (node (lf 14564384979) (lf 115454224113690) (lf 14564384979) (lf 14564384979)) (node (lf 66528305913909) (lf 1126008766681628686) (lf 66528305913909) (lf 66528305913909)) (lf 3244397)))) (node (node (node (node (lf 1188989886728896521) (lf 3252619) (lf 1188989886728896521) (lf 1188989886728896521)) (node (lf 16711622809) (lf 7600959373956556062766) (lf 16711622809) (lf 16711622809)) (node (lf 5973385241) (lf 945846092506480676) (lf 5973385241) (lf 5973385241)) (node (lf 69827109511283) (lf 882795691481792538) (lf 69827109511283) (lf 69827109511283))) (node (node (lf 1515673) (lf 8855364976076177129488) (lf 1515673) (lf 1515673)) (node (lf 2105529) (lf 9298059835337991585850) (lf 2105529) (lf 2105529)) (node (lf 14967038159) (lf 135250735710282) (lf 14967038159) (lf 14967038159)) (node (lf 140204578660539) (lf 747687701452734500) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 126456052433063) (lf 9298140883638609985564) (lf 126456052433063) (lf 126456052433063)) (node (lf 1486246156383649867) (lf 9298140911126400680014) (lf 1486246156383649867) (lf 1486246156383649867)) (node (lf 1621361843598065704) (lf 882780298721918984) (lf 1621361843598065704) (lf 1621361843598065704)) (node (lf 3244303) (lf 1126015363751493682) (lf 3244303) (lf 3244303))) (node (node (lf 7583703085) (lf 9297996775047603634216) (lf 7583703085) (lf 7583703085)) (node (lf 7718232147) (lf 10804936716) (lf 7718232147) (lf 7718232147)) (node (lf 8523702319) (lf 1126034055449444364) (lf 8523702319) (lf 8523702319)) (node (lf 3293511) (lf 9224480056511715786868) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1207006484530167821) (lf 3441021) (lf 1207006484530167821) (lf 1207006484530167821)) (node (lf 8389107741) (lf 9298122879135705120814) (lf 8389107741) (lf 8389107741)) (node (lf 67626206978123) (lf 1157552658723962918) (lf 67626206978123) (lf 67626206978123)) (node (lf 136905775440087) (lf 1098969576328445978) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 85837127663781805736280076) (lf 9371765728147973521432) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 125358554284229) (lf 9298239979323086733370) (lf 125358554284229) (lf 125358554284229)) (node (lf 1827025) (lf 1157560360003092588) (lf 1827025) (lf 1827025)) (node (lf 139105067180221) (lf 9076897052742051069988) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 128105521160359) (lf 7600842271570151194654) (lf 128105521160359) (lf 128105521160359)) (node (lf 120960239378628) (lf 9372026971011221946454) (lf 120960239378628) (lf 120960239378628)) (node (lf 8855486620552901755048) (lf 9224434961141814099976) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3359007) (lf 1062957271447322692) (lf 3359007) (lf 3359007))) (node (node (lf 63225610018867) (lf 7896161319033439420456) (lf 63225610018867) (lf 63225610018867)) (node (lf 64327672045637) (lf 141298384551950) (lf 64327672045637) (lf 64327672045637)) (node (lf 1153054011328954544) (lf 91264431472654) (lf 1153054011328954544) (lf 1153054011328954544)) (lf 3490133))) (node (node (node (lf 82209907429036952849072136) (lf 7600770206279531741200) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 4228309039) (lf 8855364995867386429492) (lf 4228309039) (lf 4228309039)) (node (lf 6241869909) (lf 141303619682354) (lf 6241869909) (lf 6241869909)) (node (lf 113643749955258445145505848) (lf 1062957271447273498) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 270353) (lf 6715371533333206204444) (lf 270353) (lf 270353)) (node (lf 48933166964805) (lf 9298140907827865796680) (lf 48933166964805) (lf 48933166964805)) (node (lf 1925349) (lf 74771756859400) (lf 1925349) (lf 1925349)) (node (lf 1153061709118619870) (lf 1044926379994988582) (lf 1153061709118619870) (lf 1153061709118619870))) (node (node (lf 1532077) (lf 8855337962174994251806) (lf 1532077) (lf 1532077)) (node (lf 122059751022790) (lf 141302814277665) (lf 122059751022790) (lf 122059751022790)) (node (lf 68726792478797) (lf 127550328356876) (lf 68726792478797) (lf 68726792478797)) (node (lf 3424553) (lf 8560235114981610897478) (lf 3424553) (lf 3424553))) (node (node (lf 1499191) (lf 9298275998224501112872) (lf 1499191) (lf 1499191)) (node (lf 14832804037) (lf 90170758299674) (lf 14832804037) (lf 14832804037)) (node (lf 16846348531) (lf 107757106135054) (lf 16846348531) (lf 16846348531)) (lf 3195235))) (node (node (node (lf 14228553880) (lf 7379517363785671557136) (lf 14228553880) (lf 14228553880)) (node (lf 9371806279240076607646) (lf 9150512902146787754038) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 14832738461) (lf 945864778902454305) (lf 14832738461) (lf 14832738461)) (node (lf 68727732002907) (lf 137447141359642) (lf 68727732002907) (lf 68727732002907))) (node (node (lf 98967590600869) (lf 9297996768450533867548) (lf 98967590600869) (lf 98967590600869)) (node (lf 114912455598217) (lf 9298140910026889052236) (lf 114912455598217) (lf 114912455598217)) (node (lf 9003074085041038983332) (lf 1107960283042889736) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3318163) (lf 945864778902454322) (lf 3318163) (lf 3318163))) (node (node (lf 15906349229) (lf 9298239963929923944478) (lf 15906349229) (lf 15906349229)) (node (lf 14027448521) (lf 141296371580936) (lf 14027448521) (lf 14027448521)) (node (lf 139104396091565) (lf 135247849472012) (lf 139104396091565) (lf 139104396091565)) (node (lf 3408193) (lf 1108015258624950346) (lf 3408193) (lf 3408193))) (node (node (lf 3825655833) (lf 9371873825534146887724) (lf 3825655833) (lf 3825655833)) (node (lf 14967038163) (lf 127554154201114) (lf 14967038163) (lf 14967038163)) (node (lf 13724936101522781667380) (lf 134148203823118) (lf 13724936101522781667380) (lf 13724936101522781667380)) (lf 3244399)))) (node (node (node (node (lf 110512261243017) (lf 3424633) (lf 110512261243017) (lf 110512261243017)) (node (lf 67623924949019) (lf 7600977388355065577518) (lf 67623924949019) (lf 67623924949019)) (node (lf 14564384981) (lf 1157559255659610148) (lf 14564384981) (lf 14564384981)) (node (lf 66528440148023) (lf 1044925280483049498) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 50029859676187) (lf 9298113855443775946768) (lf 50029859676187) (lf 50029859676187)) (node (lf 9445588753034933305504) (lf 9371864826031473524794) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 14966972575) (lf 1157552661676752978) (lf 14966972575) (lf 14966972575)) (node (lf 9372081034554964132026) (lf 90164919943204) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 57727112241189) (lf 9372062967922403770396) (lf 57727112241189) (lf 57727112241189)) (node (lf 44535388921925) (lf 9298276019115222040654) (lf 44535388921925) (lf 44535388921925)) (node (lf 136904835915977) (lf 9224263824355973709832) (lf 136904835915977) (lf 136904835915977)) (node (lf 3457297) (lf 1126027458379579442) (lf 3457297) (lf 3457297))) (node (node (lf 11879702701) (lf 8855337967672552390696) (lf 11879702701) (lf 11879702701)) (node (lf 133605092925651) (lf 141300532297740) (lf 133605092925651) (lf 133605092925651)) (node (lf 1648386740367212590) (lf 107756703137806) (lf 1648386740367212590) (lf 1648386740367212590)) (lf 3490121))) (node (node (node (lf 43433863667727) (lf 3359103) (lf 43433863667727) (lf 43433863667727)) (node (lf 12685058221) (lf 9150666020136072118318) (lf 12685058221) (lf 12685058221)) (node (lf 50033349713947) (lf 1157562554328760358) (lf 50033349713947) (lf 50033349713947)) (node (lf 140204310323383) (lf 108856349179930) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 1302559) (lf 9298122867041077215256) (lf 1302559) (lf 1302559)) (node (lf 1468220762757857351) (lf 9372080998813587701818) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 1810641) (lf 1157562559563251828) (lf 1810641) (lf 1810641)) (node (lf 9445872513900345000124) (lf 945847186716246054) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 101716168319113) (lf 7379508364282998194206) (lf 101716168319113) (lf 101716168319113)) (node (lf 1062970472298815684) (lf 9372026973210245202010) (lf 1062970472298815684) (lf 1062970472298815684)) (node (lf 1925227) (lf 3355557900) (lf 1925227) (lf 1925227)) (node (lf 3178789) (lf 9002956971651933814852) (lf 3178789) (lf 3178789))) (node (node (lf 1482805) (lf 8043744278822639026216) (lf 1482805) (lf 1482805)) (node (lf 12544308438262509879364) (lf 141300398063630) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 8255348851) (lf 1107976775717404686) (lf 8255348851) (lf 8255348851)) (lf 3490135))) (node (node (node (lf 114361021759633) (lf 7379454313390888255504) (lf 114361021759633) (lf 114361021759633)) (node (lf 8523341871) (lf 9298239976024551850036) (lf 8523341871) (lf 8523341871)) (node (lf 8389369941) (lf 1157533969039278148) (lf 8389369941) (lf 8389369941)) (node (lf 136905641238745) (lf 108856617779226) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 1319057) (lf 9297915703657241051164) (lf 1319057) (lf 1319057)) (node (lf 57729259970569) (lf 9298276015816687157320) (lf 57729259970569) (lf 57729259970569)) (node (lf 1990891) (lf 1107960283042791432) (lf 1990891) (lf 1990891)) (node (lf 2105473) (lf 9076743931454231822374) (lf 2105473) (lf 2105473))) (node (node (lf 1925307) (lf 8855364983772758523934) (lf 1925307) (lf 1925307)) (node (lf 122059751022790) (lf 74769005395976) (lf 122059751022790) (lf 122059751022790)) (node (lf 68727060930605) (lf 137447140966412) (lf 68727060930605) (lf 68727060930605)) (node (lf 3391789) (lf 9224434995226674561094) (lf 3391789) (lf 3391789))) (node (node (lf 65425170161703) (lf 8855220876281263800364) (lf 65425170161703) (lf 65425170161703)) (node (lf 52232641470535) (lf 8657453082) (lf 52232641470535) (lf 52232641470535)) (node (lf 2007157) (lf 1107993268392067086) (lf 2007157) (lf 2007157)) (lf 3342691))) (node (node (node (lf 14429905049) (lf 7600896307069098344464) (lf 14429905049) (lf 14429905049)) (node (lf 96718788214909369626001440) (lf 9298113876334496874550) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 6376087631) (lf 1044943976006484038) (lf 6376087631) (lf 6376087631)) (node (lf 69827243630683) (lf 1108000964973576218) (lf 69827243630683) (lf 69827243630683))) (node (node (lf 1368103) (lf 9298077833243826683932) (lf 1368103) (lf 1368103)) (node (lf 128107132035209) (lf 9372026965513663807564) (lf 128107132035209) (lf 128107132035209)) (node (lf 16577781959) (lf 747672309900558344) (lf 16577781959) (lf 16577781959)) (node (lf 3482023) (lf 1107994367903711282) (lf 3482023) (lf 3482023))) (node (node (lf 1433647) (lf 6715398561528040243240) (lf 1433647) (lf 1433647)) (node (lf 16174948557) (lf 1157552656710696968) (lf 16174948557) (lf 16174948557)) (node (lf 9298240007368016167116) (lf 945864778902454284) (lf 9298240007368016167116) (lf 9298240007368016167116)) (node (lf 3522881) (lf 1126035154961088586) (lf 3522881) (lf 3522881))) (node (node (lf 3825541145) (lf 7600869301964008489006) (lf 3825541145) (lf 3825541145)) (node (lf 135804653068487) (lf 129751030005786) (lf 135804653068487) (lf 135804653068487)) (node (lf 136905641205973) (lf 1062964968028782606) (lf 136905641205973) (lf 136905641205973)) (lf 3441009)))) (node (node (node (node (lf 109962438312073) (lf 3187075) (lf 109962438312073) (lf 109962438312073)) (node (lf 137451705696443) (lf 8043708253324154880046) (lf 137451705696443) (lf 137451705696443)) (node (lf 14564368585) (lf 91270270042150) (lf 14564368585) (lf 14564368585)) (node (lf 69826975031351) (lf 1125990074983677978) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 3959676955) (lf 9372026932528314974224) (lf 3959676955) (lf 3959676955)) (node (lf 178125984563269) (lf 8043735281518988918842) (lf 178125984563269) (lf 178125984563269)) (node (lf 761945) (lf 1108000967859552338) (lf 761945) (lf 761945)) (node (lf 68727732084845) (lf 1098968476816916516) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 89464347826477860678582280) (lf 7600815249972386922526) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 42336231399437) (lf 9371909876321398472788) (lf 42336231399437) (lf 42336231399437)) (node (lf 136904835899561) (lf 1107960283043282952) (lf 136904835899561) (lf 136904835899561)) (node (lf 3424537) (lf 1108019656671526962) (lf 3424537) (lf 3424537))) (node (node (lf 11879686313) (lf 9298077839840896450600) (lf 11879686313) (lf 11879686313)) (node (lf 133055269994707) (lf 141302814277644) (lf 133055269994707) (lf 133055269994707)) (node (lf 7584194665) (lf 127550328356878) (lf 7584194665) (lf 7584194665)) (lf 3244363))) (node (node (node (lf 1216014783430770703) (lf 3506559) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 16980091053) (lf 9372080992216517935150) (lf 16980091053) (lf 16980091053)) (node (lf 138003542139091) (lf 108860308766770) (lf 138003542139091) (lf 138003542139091)) (node (lf 9372063017957968232630) (lf 129749620244506) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 86441664369572614550798350) (lf 6346391615862070296604) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 118211393167559) (lf 9150512912042392404040) (lf 118211393167559) (lf 118211393167559)) (node (lf 2105561) (lf 74768535617544) (lf 2105561) (lf 2105561)) (node (lf 8523833463) (lf 1107976775717503014) (lf 8523833463) (lf 8523833463))) (node (node (lf 6789194545579406164104) (lf 9297978755151535980574) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 52232104534087) (lf 9298276037806919712880) (lf 52232104534087) (lf 52232104534087)) (node (lf 1007723) (lf 137447140868108) (lf 1007723) (lf 1007723)) (node (lf 3309861) (lf 9224471022924181962820) (lf 3309861) (lf 3309861))) (node (node (lf 93091568025198314593337380) (lf 9371909852132142661672) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 121510330785989) (lf 141301337702414) (lf 121510330785989) (lf 121510330785989)) (node (lf 7986896979) (lf 4966465550) (lf 7986896979) (lf 7986896979)) (lf 3375457))) (node (node (node (lf 679963) (lf 9150341744470226436112) (lf 679963) (lf 679963)) (node (lf 12819325087) (lf 8043618185729653817398) (lf 12819325087) (lf 12819325087)) (node (lf 14832853205) (lf 1044942876494856260) (lf 14832853205) (lf 14832853205)) (node (lf 9445854497302006923448) (lf 1098987168514752538) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 1315079681447624741) (lf 8855220867485170778140) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 114912455614661) (lf 8043708269816829296716) (lf 114912455614661) (lf 114912455614661)) (node (lf 15638241477) (lf 74770146344968) (lf 15638241477) (lf 15638241477)) (node (lf 1056881) (lf 107757106135090) (lf 1056881) (lf 1056881))) (node (node (lf 59927477723173) (lf 8855392005370522796062) (lf 59927477723173) (lf 59927477723173)) (node (lf 5436465225) (lf 88519813054472) (lf 5436465225) (lf 5436465225)) (node (lf 13429788193594314407980) (lf 1125991174495322124) (lf 13429788193594314407980) (lf 13429788193594314407980)) (node (lf 3391797) (lf 1098993765584617546) (lf 3391797) (lf 3391797))) (node (node (lf 135802102669479) (lf 8043618180232095678508) (lf 135802102669479) (lf 135802102669479)) (node (lf 12618104422856315822162) (lf 108862456250394) (lf 12618104422856315822162) (lf 12618104422856315822162)) (node (lf 68727329415221) (lf 1044943972181000206) (lf 68727329415221) (lf 68727329415221)) (lf 3309929))) (node (node (node (lf 117659959279768) (lf 7600959357463881646096) (lf 117659959279768) (lf 117659959279768)) (node (lf 1564833) (lf 9371927874227233570870) (lf 1564833) (lf 1564833)) (node (lf 6376054815) (lf 1107994370789785670) (lf 6376054815) (lf 6376054815)) (node (lf 67627146502203) (lf 1108013059601661978) (lf 67627146502203) (lf 67627146502203))) (node (node (lf 161631833538599) (lf 8855364982673246896156) (lf 161631833538599) (lf 161631833538599)) (node (lf 8560262138234951729288) (lf 7896161339924160348238) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 1908841) (lf 891787497708077064) (lf 1908841) (lf 1908841)) (node (lf 3211529) (lf 129749620441138) (lf 3211529) (lf 3211529))) (node (node (lf 12819226791) (lf 9371729708147047514152) (lf 12819226791) (lf 12819226791)) (node (lf 16174948497) (lf 1157560353292206088) (lf 16174948497) (lf 16174948497)) (node (lf 9298226494919463764140) (lf 129749620441100) (lf 9298226494919463764140) (lf 9298226494919463764140)) (node (lf 3227973) (lf 9076861049233799479378) (lf 3227973) (lf 3227973))) (node (node (lf 12416639145) (lf 7822239238048180518958) (lf 12416639145) (lf 12416639145)) (node (lf 9076798002144061571270) (lf 135250735710234) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 134705544077493) (lf 1108013059601661966) (lf 134705544077493) (lf 134705544077493)) (lf 3539313))))))
set_option maxRecDepth 524288 in
private def p37378 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x202e05a88e887b31b843728a87082a07ec3738a8506d6033c2eb85010dc62a2436b8a7908ae022c38e871f0e461bcc37a86f90f521f0c40e83b9076612a4326829f07b2189c3bd881f1015422637386e30a8e138c2bb85790dc22a143728a870a022994281898b09fe1b5c25f84b909620a4c1478299054a18043058a790b92172c0738443029229fc00a82e510e60ffc067836b076229ea843ccab191210d464b5085813a19cc6025083996a319465b85bd21030a7c83fc4cb0ef641f640f87cc94c717940e68a4092832e8c37084c309720a54149828917fa02d44748bc720ca015c4a08873012a008c0188a6313ba052c503507b85120a04308821ea0f30d046415077993201846264fdf863e3f7a37ec81f0df9403e3a6900f057541d61f982caa0e7072c30150718dce1b8c2a38576a0df1b8424a84c6a0db119405a506b84be0312834c19f01ce04fa327c4070dba07c4127861704ee193c833c9770ee141561ba9054889f113c0585065850212c4062506389be0ac2830c4a90d8e06f43df505f8ebe070a82ec0d30466096c14b505b9296111282cc4e101e5415e2e584d8a0ab0a9417d4643891241443214b9397262e5414b5053854a119c19745b18dce16c2828c45f08c20ac2827c76f04ed41362cf85988c870dbc32184c692970e741cf85d3089124b64a58035006624b24a5c94b0062283a825c0e70291190e17083508c7f18fc26a8642a08f1bec3e549778dea205a227c4a90e4e20b43e042579316095c4bb43b1889e0ec23abc82d0ead0ec623a83b08357091c0d5483781a611bc05a43b188060e1425483b10f821f1e41687a884431be43e384a8837b20e441b41ab844207ac0d58277208e06f2824c277208f1d7c416876ea08b109432f4c099816302414b504389be0aba820c5450afd40fe29486609717067c11b80e7171a2e2c14b4c1b9836307414b503d8162070c39488190ec140ee2e784d8a073152426c503781ce08dc0e6503589ea1362819c4db09b140c627384ed065940be2a284d8a05b11b435d502b838a0494079470d8e1a20843ce48278f7a209a7cec4cb1f3a03ea814c03f204f1c3c3c550259f461e72811c03f20431d1c387c80f0e1d407e13b87f90ff61dca80ec3c70741208e40788229fdf13ac26c47b390721eca3f1c81f0fc519fe2db84ca8cdf1b8c370866f0ce219e433f8b3c8cef17447f7466f8dc61b8433b8aad0cde2ada33bc6770cce2aaa80dd00705711e3e3de878ea03303ec07190179fea1d0a80ac08d00d9404e7e682b88de31bc43a650118e9a0af4807c6f10f214036410870ca0170fcc0414fbb86863eea804c6e70dca14ac29682cd02220ae407d90078f1e1ef43a55005859a0b441568c6897c301745f04fbb8a7a2f667dd84ca8f3f203c3cf46118dc61b842a486110d22174c5ec8f9b97da01746244bd980c22f623a0c6f10e8118467cd861118922f6602f8bd89fff1b9c3718ffe9f3718447cd50038b26162c536500189961f4c3d2c7f10f493ffe0b685789ffb132c7cec74510421f3a7cdc0611f353e5608b80e28ddb05ec07f4611885a15242e98f9509b23fbc3088fc11fee1504376805d1f3a2f823e8c34119011bb63ce879f0dd61bb43c487d1099616ec2e08cb5190213742748341195231a47cfc2d10571184607b8281051e3fbc0f4842d0dca130c2588c450a8231447e0834f1f3e31043ce879f06821bac37687890fa20af4265861d0c2229ba7f7c6e50dc23ee27cac5490dc6174c21686e7099a3e5462285411fde31342bb8579062a056c0b68311180e3f9c3cd879f189e1ba437687370fa2038426581170b6a312c2788c509fdf10b46228541099a2e4419083110f3e1bb43e88fef18a23ecc7f38c4e9fdf31145c883210a9612e426183330dce12c427b84f1069e310462583410b3e2b827cac5490ba610b47f78f9500ba2f945fe8b890b760c847f64ffb899a1b9c37284c3097e13cc17d85349ff3053c07a4f95899a1b943718f950c013fbe7f78ff780ba2f927fac81f0e6d3fbe26686e70dc615047f783150aee3fc27f7c4cd0dce1b9437183110f361e7c37486ed0ef61f447f785771fea32b430083a5078a0a8c6314ff58b76132a7f7c4cd0dce1b8c26184b9052a0a3c1448fe71fde3fce26184b906653fc602e8bf88e0b207c3824fef8af205b40e680b5065e0f1c0384fed8a7a3fae37783109fd33e943cf4fe78dca1b8c1e486008eb71fc43ad4fe58c3e3f8e30b8b189f771f547ed831293b31b9c3718fbb13b13f863e88fb29fbf0c447eecfc7053d3f6e3de87a09fb3303408b8c888ddf1e8426586ef0fa93f5e60b8117194d3f56374877b05413f4e1a08fd186263f3e15e8fcd9f5a1e727e5c31d1f930c441518fc78f363f1640f877a9f871b9437083f10c753f0626184b107e63efe1aa82ca9f7b073c07f4fbb8dce1b8c2ac855b14713ee61fa863a9f6f170462249d993b215544eb4fb5863a0a8a7d9c5b509953ec626582bd1f5f1f3c7d6c8210f113eae3e884ca93ef1b9437189f7144617945124fa99622162c5854fa787e60e8a7d2c80f0fa13e8e41087449f433e842e385b9189d3e8664e85bb18913e7e6228c410a823e761a083129f3701745f64f9989f218f27cbc06103ce30b27cac06100ba0f245f64f9385260a3c08081409f23130c25f82bf05f1) (ReplayFast.packedGroup 6 0x1b8c3708a89054a29e43728a870bc60a9c3738a8507b200042ab89dd05260a3c0a480e70c16167c65343d982f21b843728a870dce2a143718a89098612fc149828f07b213fc281898b102e2de418181490aae155427689dd14ce039c1528a410c1617945bd48178dc21b9c54286e5150e0f64281898b002a21cc40b8a6710171b843738a850dc62a242aa817909720a541448ba1004a202a40bc1791fe519fe02887150dea1c7c04443d982f21b843738a850dc62a2426184b9102e15545338a7f0cfe0f6419b4a7f8dc21b9c54286e31512155c4ee81790dca2a1c149828903f207d44c58a4114c7039c0ba467f8dc21b945438a790dc62a242f186e7150a205c2ab89dd02f20a4c144867f16ee2dec26e860b0c0213540ba80e70a5919fe37086e5150e29e420686e31512178c36b865110361bdc3a886e7150a205c2aa8a670aae27740bc84c309720a4c144867f066e05d415382f501b2329c090860b01ce262a40bc1790dc21b9454386e7150a1b8c54486d716f2329417a867f14c61fdc37a8817212a29fc53c85e3081a194253fc6e10dca2a1c0bc8b79212a329417582f518c631ec16683a514fe101c84dc2bb21330a8484bcfc50f0d42560fc81fb1316005c4574a7f82f22de465282f50dc21b9c542867f14c61fdc37a88170e3e2d443728a870dc62a2436b86510bca2904044909694c705e437086e7150a1b5c26184b90b4a0d8c416c33714cd19fe0c981951316005443943d982f21b843738a850dc62a241528a670aaa2de417a8ca482f31b843728a870dc62a24147828907b205e427384db09c6298c653417987b2151c2a586e10dca2a1c3738a850dc62a2436b84bf097215dc0bc867f093e12942068411082a29e453288af054a0f4c2eb806511d208bc353882b011a1bcc7fd87f510e606542d2467f82f21b8c2a586e10dca2a1c54486d7097212c433f85e30bca29e4520806700d222bc47480cd08ba08bc41686f30e4e20ac05686a5088a29fc21c8a7b88763212416c6e10dca2a1c0fd80cd0e3a021a33fc3d90a961b843728a870dce2a143718a890dae130c14a8293105a23a422e822f0cfe1a9c13a81f903f620ac4c588af0de61fd42d2836706d62994439801700b520b637383d90a961b843728a87150a1b5c4168651102a205c40e86f30dea1be441587f70e4629ec45780cd011600047fd8873212706541b585a494f71b8c3708a890dae01940318a791482115c11486a6905b07ec0fa88af00c6290233fc22f08ba194435384a7902a0b0e416882a82f31b843728a8702f2262c0fc83830dc60f6454486d7212629e433f9095058619442f28a41094e29ec7fd88730006425e03388ae9ff7130c14a829300b529ee37386e516ee0f1c7fd852c894f1b843738a8503261b9454381f907b2152c36b800102421d3c3a886f50dee1fdc39085a5094e0d9c1b5808b14ca21cc00988ae85871b5c37186e115121b9454383d9070605e44c581f9212619fc53c86e7150a064c2a385770a96130c25f84a5080e10442d28a7b14ca1fdc1cb82a50dea13643a782c30242000417d50958dc21b9c54281930dca2a1c0fc83d90a961b5c26182950526205c40d86f50dee1fdc3a885a502420dac000805b10e5424e2f1840d08ae19441d987c7102919fe0bc86e70dc6151c2bb83150af2056c1ec86e10dca2a1c5448a790cfe0f241e38ca718c21794841d08f054519fe3708a790dca2a1c18a86e315121b9c29684f509e214d426a82cd054a19fc0db85e50c0630cc3088cb70a7e420a33fd091184a3f9c3088c6518d614fc33f87cd0dd21cdc0725091853a423e3c2908d8e8203920bcc179202f17347f34a07a02e03f24a0c73f0f071ef43c141798dc2250437386e30a8e15e4147908f0dc21b945438a6508221b9c54283670dc60f642a58a890dae0a4c14085e503ea329c328852b09ea205c61986f50fee16940bc8181140d250637386e30a8e15dc2bc86e10dca2a1c544828f211a40dc4a0508fa06e2902846c6e50dc6130c25f85cd0c021364152851b211a0be21ecc5470dc21b9454386e7150a1b8c26184bf09fe140c280898b14ca0f6484784e30b9a15e42bb8601211a0a9417c508f8dc21b9454386e30dce2a14281898b051e151c8478579206e1b843728a870dc62a244a0ca410bca2502847c6e10dce2a143728a870a022994281898b09fe130c25f84b9052a0a3c14484e509ce0c0c0e68017211302d403543d987b21b843738a850dca2a1c2808a650a06262c27f854b0dc62a2436b84c3097e12e414782892112139427383d30606073453c8001002e29042f1840d08ae22bc11481f516a61a9c41a808b0e4b1bec392508987b21b843738a850dca2a1c2808a650a06262c2a3854b0dc62a2436b828f0af215dc81b8a410bca08a48448299054a29e420684570d4e20bc37a87ab0771422637086e5150e1b9c542850114ca140c4c584ff098612fc25c83d30606005c03743d98dc21b9c54286e5150e14045328503131613fc2a3854b0dc6130c25f84e30af215dc18a908905f20f64846c6e50dc60a4c14784d90c0613ec845c0e702810f6637086e5150e1b9c542850114ca140c4c584c309fe12fc1818017115e10540fd801510e6033c00085d70dc62a2436b84b9052a0a242d983d90be22904114808b0e3a1bcc41586a708ba)) (q (ReplayFast.packedGroup 6 0x18fa4eecc4f00c232724d0c061193123e617a82ac916b0a8c416c94101c514d637386e509ea04c429641bf837e20b437086e315fa1b9c57b84b9052a0a4c144817513ce14d4445c29309860a5402b471b8df61c6a29ac88b0a6a02d447c477b9f5e132a3afc6e70dca1b8c6528cad0a5613543014229819640f20dfc0d90dca1b8457d86e715ee06fc2808503157626843bd888b13ba033c53180e701d2293437286e115f607d43718afd04521b9c57b85031342140455d882d03861d7c379871d14ca000400b88b5150f10540454a6589fe130c25f830305620f442cf8cac94c7277437086e715ee20b43718afd13ce155c6568a4189d6072c07a49dd8dc21b9457d86e715ee06fc2808abb0a0626843bd888b105a1b8c57e85e50bc6293457480e713ce14d403488f88ef7130c14a8293002a016a0dfc82d0dca1b8457d86e315fa1b9c57b81bf149a298c3bd80e713ba279c47c8557195a01a42f18ae88ef7262c32786e109c220b43728afb0dc62bf43738af70a6614b416684f11482178c574828f050207a40bc8a650ef630c40ea8cae8ef717642f1854d0d3e132c3e686e90ef60a745338c25078e29fe0308c2c94cf07543088cba94cb3134610869f0c22314a520c98b0dce1384372852d14c629046274a638dc206fc0e58a4c93bb1b840df8a4d131620b43718afd0dce2bdc26182950526039c09d89e700b614d4445464f89c21b9c37284f5025214b20dfc98b09c220b437286e115f61b8c57e86e7051e0a040db85e5037e32b43018c4d09aa17242968caf0252192e4ee8c30837f1b9437086e315fa06dc4c584e10dce2bdc14782810a9a06fc30184d50b661724296852b025207a40bc84cb059a06dc37186e5031e0e943e686e90ef60a740d683d1187106fe37086e715ee1b8c57e854d0dca2bec0fa82290bca06dc4c584e101b21b5c53181bf0ebe1d8437986f5102a20bc328864b093e10443518abb0b7a132c079851b0c9d298e4c586e50dc22bec3718afd0bca1b9c57b854d1482193c2658fa10b8219dc65a4a41851e0a0427a84f1186632d44eec1e90e8b07540bc464f8f9e1bac3c487450f9a1ba43bd86e50dc22bec3718afd0bca2d4c114898b09c21b9c57b84c3052a0a4c296852b022204ec09482cd00b630cc44580fb01fa065414f864f18ca0aec1718c7c9317312c02e8bf0915f132c7f4830e905b20b4439c4e320e120b643981b70dc61b9c2be815b0dc21b9457d8afd15ee130c25f84b9105a178c57488af20e2133426884db09ca0f4c4c586490a022aec17c8fc318d2424460c498b9826420c63048af8dc61b9c0b6857c905b21cc37186e70afa1b843728afb15ee20b407380ed134215dc28184d30a5a329a439c6e30dce15f437086e515f62bf457b8a4d0ff217940b6882d8dc61b9c2be815b182e41c426d84e5194e31942808503102f0a7c4a080e08ff31b9c37286e309c6180c26b85768fef1bdc3fc4581952e19cc578457d8b02133c2be47a989860a54149860b01ce015c00e460b85260a240ba45358aae008c5d045338a6a1334299460596d62d9c1688b7687731fec3ca418f8c16134430241798dc21b9c54283b914ca0d9c3728a870a021b8c544817913ba155c36b818f0b4a1fdc37a871f0f5222bc0fd80cd0822021a0bcc6e10dce2a143728a870772299428081790dc62a241498289102e1794520882d14ce155465281750dce1b9407680e70a6920b641686e10dca2a1c3718a89102e179452087a9115e07ec3738a8507722994280841106ce05e426184b905260a2419b81750532036407382dd13161e640c9812110371bec3aa48178dc21b9454387a9115e07ec40b86e7150a0ee4532850108220d9c0bc86e315121b5c26184b9195a19442aa881b14ce1bdc3ca882d212a0b72416c6e10f5222bc1dc8a65000200147fd88728f531ea437086e7150a1b9454383b914ca140420881790dc62a2436b82930512298c4168067148208a40fa8651102a05d437980d920bd20b63d486e10dca2a1c371882d1511298e40b87a90dc21b9c54286e5150e05e43718a8913ba155c656882d8bca019c52048178f521b843738a850dca2a1c1dc8a650a020d9c3718a890dae175c40b84dd0a561354301882d13ba063c2ab822d0b4a1fd4379882b0d4e117403488e8905b205c26e86e50dc61b9c1dc852b09aa180c29a817905260a2453148178dc21b9c54286e5150e0ee4532850102f21b8c54484c3097232942aa8a67066e0f443d4c6e10dce2a143728a870772299428086e3151229e42f187a9055e410c2748ca68f531b8c3708a8914f21b9c54283b914ca05e426184b90f5220b2405c4d50a551ea62aa829b18c50f6627482b087731b841dc8a6707b2000426182950526016c4058872877305e426184b914fe1b843738a850dca2a1c40b898b0a0607e40bc86e315121b5c26184b914f2178c20684570ca2205437987a90772425614c832c902f0f6400081790dca1b8c26184bf05260a3c40b9095195a427427f830302920a9415381cb0c15427640b8179212a32b426184b9194a148453f81790dca1b8c30085cd20ed42560bc86e10dca2a1c3718a89098612e42f18a7914ff0a94196481782f2130c25c832d0dc21b8c5448a7f0dca2a1c36b8299054a29e42f1840d08ae205c27f8651102a1bcc3d483b8902f) (q (ReplayFast.packedGroup 6 0x64402489cd002e2d520e1c6e10dca1b9c5a081f50dc62d0c2f286d7102a194438e906711761f0411484ff0dc21b943738b4103ea1b8c5a185e5036e08bc22e80cb014e1b5c26184b909620a54149828f011a016c44f8025037e41cc56a872f06d2052425480d900e2070c7f38761078e1bd4394882f015a1a8c2198b36a0e7130c25f8303054a01c2114c4ff0dc21b943738b4103ea1b8c5a185e5045e1174149828f0452023406c8b55029204744e6506783ea032c20a80868ea31c843fd8750a0971b9437183c50b9a180238fc8190e3d1dc63b88276966f198c2238b36a07b19cc59b500589be14aa7fdd06704ed1ebe066867e8df31be43d7483989c214aa3b4c6e30dc21b9c5a186e51682178c2f28b2700ce296237dc6fb0ed11d9641c87649fcf130c25c832e9f431f243914c2d83121692603cb7b05a631925a8c50518592b1e63c834119112aee0f3863c93c308bc05846059576181462b82d518c120362a385788f771b9c37286e309c6180426b85788e5f1b9c370872f0a02420a397c6e70dc23e8456a471785260a3c82546f786c61efa374c71f10321f0a2f8c6f70e2d0f5e37d87ba86c720e4397434989ca0ac206ec08d117900a60df86e70dca1b8c37086d7098612fc2eb83d901ba063c0db81cb0052138c26e85f118c62d4460a8ca5101a31ec17c82d1158e2b6456a8adb08aa10341b1850301c61cdc37487870692182c4f04349845a1a9c415882f0de61bd43e087ab09520ecc1a483d7056d20362f8802909a203744068afb87e60e7a2f8c02909c6037437186e50be121ce37386e30dc225d42aa8970901b00a427190768dd72084406402981ba1b8c372818f039606dc1ec80290dce180426a84d70b6617242e5857710e6192c6578cb1182a02344d0853f09961f343e786e90dd61cdc40680e3022204341ea81cf0c4d268614a906500f921ce37386e301ba1b9430084d70aee17c60c781cb134206fa06ec873037e301c03480dd15f6182a06ec1bf07b200a406e8c0700d217c4305812720bd301e1e4907694cb130c14a829300ae006a3afc6e50dc21d7a06ec3d9005212e414a828901ba17c4046908881bb03744cd8afb14ca2e4637286e109ee18f257dc6e50dc6072c578c4eb0c0529960df88731342192a4cdc6e50dc20a3c14081e90b9213dc3afc3fd0c7503761e483a507b206fc37386e50dc6130c25f875f059a0be426e899b0b9213c4301852d036e072c0888a650c160372532c6e70dc615f40ad8c06933713741ec80290a6a0f2425f84b1051e0a041ff81e90f530234040475f87920f6401481bf0dca1b8c25f84b1051e0a0443987a90ebe13ac82f86030276049c2e481e907fe29943258179133632a48028c8093371b9c37286e115f51d7e0df83d9005221cc3d483c90dce1b943708293051e1d7c26684d109ba2b2c0348c6318f632941688ad515b22994281863d1336079c0a04acb90e6182a3afc3d90bae06fc37286e30c061724532875f1343182c034475f98c631ec168875e8f530f243d480dd80d241da014c1bf0dce1b9437186e1098612fc25c84b105260a3c01482fb108e268455d8ad515b2037427187f90aee15140e584d702923f9c4cd84430a06421c56840dd897e130c17d80dd108e1b943718293051e40f40a481cb09d6063c30183c90b92299255dc60505ae2aea532c4b1097e0ffc37080dd1596298e63d8c9907b632ba4d0c029108e12fc26182fb037e1b9c37286e105260a3c5b38c5718c20b5456a8ad901ba140c631899b1ff61fe2423c4bf09860bec37386e50dc61374299852b149a135483940dd8dce1b8c3708adb0aaa2b52014c1bf0dce1b94371828f0502299426e84f30a5a14ac1669095172200a406e86030b9231a4423864f03d21d146124847a122318a06ec1bf14ca137427986e70dca14b429582cd212a2e44014909d18c501a637386e30dc2298c5788b4280530a4c08884dd037e1b9437186e109860a544d086030c0201a40db81cb074a016c8488c15174203740148027108d26862e689a1037e0c9c18e8b98972330e40df8c4d064e2e4284ac1110dce1b94371857d0ff215dc0ad81b70396135c7f38601074a301e84a8c0701ba30e284aca9701ba01846084a9780c2317206ec0dd12832504150464b989a32bc14782810c9529960df84c3097e0c0c4398a65152e40f484a909d83964246848855515d1425637186e120be42442aa85590c1627d2848c6e70dc61b845a1860b14c540f626184bf06061b9c37286e1207a32945a08ad52107141c4e6505f89d603ca54bc293051e05240a381cb09d603d427d82c900ee05340874a6589720a54149828f051229940a481cb2111299626184bf06061b9437186e1152e40f42aa8b4515b622f44e9850114c940f626184bf06061b943708ca518c62de416b8fa115b13fee0e581489fd331a418e8c909f43140c4cd4c2d800e2dda57dcaf70aaa2d0430b8b2e95ef1b9437186e1168a185c59840698dca1b8c30180690c0125de254865112ee1f0a578c55913e92ba637186e10dce2d0c261829505260a2402d8175114627d401385591741298e37386e114c52aee1698c78952f1b9c37285330dc22d0445d89cd15aa141c532c00916ed298e2aa855b13e5293637386e5098612fc149828f027e0bec27a852a87b30f441ec49e783ce) (ReplayFast.packedGroup 6 0x3f0a06ec38505260a0437086e309860a5406e8059114612c41ab87bb16360cdc44d84df0dce05340aa80c50af225d40198914870b130c06e84bf0c0a0e1418046058dc21b8c2618293052a037402c88a30dca2d140228adb0a020e145e18b770763010c5cf43378dc21b8c2618293052a037402c88a3097e0bec19b8adb0c0a0e163278910866f12fc26182fb0dce1b9437186e10972226c2998a4d09b60cdc5748afc81bb1b8c37086e5168a011400080dd0a02140c56d89d31322005c00a88bd114603340fd841506d619fc02286e10dc61b945a280dd0a022b6c28189d3002a228c00b84c3097e13fc17c829509720a241c280b500d90e1637186e1052a12e414482a515fa009405a891881bb1b8c37086e5168a03741c280dd1322278417a89f30dc21b8c44588a3019e00043a987c90e32013c02883b10ffe1de43aa87230dca2d1450689d3002e2a1c45e43b1808a1b8c37086d7098612e42d289170a960ec462b4a0d823e03dc48847538dc21b8c06e89e1132200043728b450ea6244407b813113a607e408f49f38dc61b84022829509860a4c1b58057114527865e1891718f1264602286e30dc2064c0ca89d3002a228a06ec6e30dc2264406e49178dc61b8426184b10696245a488c4c309620a4c140891093230214532491786ae2c6a48acbad0dc61b8430589f5178a05845c2491186ae06043dd4847830228fa3ddc6e30dc22c6c022858d147d1dbe5b58043172d1da63e487188113033404445a38dca1b84278863a87630c9c19b8afc870b07e40fd89d3002e22f2014c0290ed20e1426684cf09a21dba1c2c0291fce211c3b481c30dc61b8402286e50dae12fc25c84b1053220ac1e88b290f76180415785cb0b920bd422183ff167a2cc41c28a63169a325c2d183b0908f070c37186e1098612fc423830115b61814478c3d1055d211e3b481c30dc21b8c02286e50dae12fc25c84b1108e0a6441583d116521eec30085cb0b920ffc5988a6308862cf41c28b4d0b420ec23b4c029098612e43b483d1065d1da63b486e50dc61b8414a84c3097212c41498289050218042e6814f029a111405a8057018a028c51f88a312ea00c45d548e38b92137445dc4f109b1146e28d84d8913f0f44036489b808a1b8c37084c3097e0a4c14781490602274c5a88ada90e70fcc03e41f58dce1b8c0fa81be90c30b94156482b89d2412a396c7c90e5920562e484d8901b1b9c37284f30a591dbe26184b90dea136427483368e3b13a426c40a38e3a244447880a311991c7638e8949012e2ab23b4c293051213ac2718174809313a402447618b9a3e9a114c6e30dc208a2394c6e30dc212e42588449088a15142e986928deb1b9c37187288387070c37a472989c615e237ac4c309721bcc19980288de71b9c37184e3101909d680f85a483870a5483284c30526015c25c8289016a011437286e30dc212c41478151029e0d5437a81c302ea2b2c271832f0de6412c0a084450d2e1cc413a87610e52245c28188d88ec3011437286e11142140c430473185ca0072394c4b90962111414a90650dc209d4393871d17122eac0218b608e4f011437286e1156a140c4c8471d813a02544b641c3898612e40b6899b066606fc0e1864b0b922e420e1c4b905120a5405a80450dc61b842aa81c310e6246404a8ab68de713cc16382e30de51bd625884c3029a0d540a7815109720a2414a80b505260a3c27d82c702161bcc274904b05ca0b8c26c84450292172c0b6843304ea0114370859f0b1a2fe46588c8b08762c42379c4c309720cbc01444338dc2238c37186e1147e28d48428a0c86d302746024275896212e422184c305260a5402b86e1173e32245bb8bc3192e32ac0218435113509ce6178ca903aa312a114c5450d2d011637086e7052a12e41448045016a24520fac57d00d22e820e1cbe506422e22024c4e3066d011637186e10dce2d0c117845d0dae0114379882b0386152c352804913e6198c37186e10dce2d0c25c84b1029e07d2024c6e30dc21b9c5a1845d01960114379872713c2130c14a8293004601220e1c4b909860ccc0e141f59562112481e41c38dc21b9c3718b43008a1bcc0df872708ba032c2618295052627840128048809713b4157404980ae227a023c0670041011637086e701961b945a0871d008a22ec20a81fb010d011637086e709860a541498045113e023402d40458dc21b943738b4103862cbc20387c10e621b8c5a1845d01961b5c022827103e205e4039808d12e211fc25480c10096011c5aa4045902a1b84373804514b21b945a081c3165e101c024876f0dc62d0c11780cb0dae09dc3b4864d0c2e05e4039897104aa092c51d81531561012637386e104ea06440c689cd13e61b8437286e716821b5c3b4808d009219420e1c6e10dce011452c88150ede1b8c5a1822f01961b945a086d709860a54149807500ee25c40bc81f104a209dc3b4808d00ce016c593889f081a06440c68651139a27cc024c4ff0e2d01163b787310e3a1b8c37086e7168608bc06586e516821b5c2618295052607d483388bb038612742038b2f00ea01dc4b8817904a209dc02b889f00921b9c3708273008a030403a897080931b8437386e51682070c2088ad5080e2cbc24e871d20ce22ec0fa876f0e621b8c5a1822f01961b5c03a807712e205e412882770182)))) (q (q (ReplayFast.packedGroup 6 0x15e419984b1170a2eec5d78bc509f60c841aa8bb90682226a488cc8319620d0c1908adf11e6025c4a84877898612e419984b108921b9c3718b8517762eac5e68bc508760c8447c486b897212c4224829520ca0a2405a82930986015c370828106aa21dc5f28c93177621ac0a98181014613e435f8c9090d71b9c3708911122e30a40bd886910ce162443549178dc213ec27c8c6d19220d2c35f889292231b9c3708917006600d44998589126921de25c84b1089221dc1a386e105260a045d58bcd068210ec5dc84fb09ee06045e586bf008a163451a48778962130c1aa84b90962112414a9065051202d414984c300ae24445e68c05125e05340a78915122e21dc04a8842925f2e9c26984cd0dce1b8c26184b90af20ccc65883211135245e48a803111b6025c50f49158dce1b844ac89570b1624ba488c4d5122210ec21a8bed203a10ec5c486e3098612e41978bdd063e06fc3348ae492231b9c37186e116162c3c588858b0cd6287c0a98a9891f32bbc576855713c922f62658faf0571226e0df86e70dc62b842c489e30aae2b92445ca0f1586162c55e4847925a21fa045c0cb03ee022a41cc6df032614142d2480d8342015a3f9c5410b320c3c7ed87f28ff7122c36a42ff89220ffa17ec2fd097a0bfa3ddc37508c2131a3cac37d00ad17f62fe84690d6d1d5637182090bea19723a9c22f0d491d4626d849904da1b5436985cf09e240ba39ac4df11f11c8627282ac8e3312ac25783328def1064247836f098d10f625486f701810f5e05e843d07ae1cd2374c575069102c6067802508b602c233fc0cb0456008c058464b8b9a0f241d0444f83f61054203c4a90dd2021a06ec5cf0d2501a680780fc80530aac15784e50665005637186e10dca2d140228293051e037400a806900520ec45e185010a062b6c4e982e502910ec637386e509e60e161719004805301a406e80290dc61b843728b45052a130c1498407066e211c1d888a300b200041758384866f13dc19b440780d22edc0148bc70dc61b8425f84b90e322efa1d8c069170a1b8c3708295098612e414480b5123200941978afc80d30a542588281018a037403483b105d60a5437086e309860a4c02c88a3050225d40188a3f03021b8c370897500d203742618293052a0ec41758059114600cc58d82bf166211fc3728b45080e0054171828f0cfe020c0188a3f008a0dac06780290dae12e41448101039a203452e84d109b6192c032860b123227d41138023089e0cb422d8afc8c97037403483b105d60b8c14a86e10dc6130c1498059114600a43728b4516520e7c2f3864b0ea119fe00a828f01ba01a41d882e30e4200a414484b9097e0f4c0e6867e8e43037414a84b105020fcc3aa467f8dc21b8c52e80dd00d20ec417584c305260a5402c88a300521b945a28b290bce2dec325c04317450ec603486e30dc21b945a280450762140c4e9801505260a3c0a480dd002e0a54258828110723e4c3dd82bf13410ec600a8029194e304c37186e1051e0a240e68c4b03762972034c0dd05661b8c37086e5168a011456d83670a02104403482db0f2a1fec3908385169e0ec445e81fb01150ec637086e3008a1b945a28adb0a0201a41c2808d16ed0e1637286e701ba13cc29584df05920fcc3a8808d14c901a637186e115b6005406e80290dca1b9c14a84c3097e12e4149828f000201644518043000e274c0a484f3059214ac1f984df07a62ca45ca8ba307562e7200ac0dd0dc61b843728b45008a0a542618293002a0164451867f00d22b6c1c28501076101a63a980850cfe037401486e30dc21b945a286e7059a222c44d84f309c20b8c296811112222f1c5db80110e061db43c2829f05420c542f383ab14ba2efc07383f30b4601a42be864a92231b9c44d84e10dca0374279852d05c60b343a980850dc61b8433f84c305260a5400a805911460364021811100521b8c37086e5168a0a3c1408b9517460044381876d0f0a0a7c15083150bce07d45c58a5c9137222c37186e10cfe130c1498295002a016445186e5168a0114147814713a6140c1d8c3b11785222e14a80dd09620a0444582bf018a193c37186e10cfe130c1498295002a016445180290dca2d1402289750106079c4238043006228fc08089d30a062e7a445c64f01ba13ec3a986e10dc6130c1498295002a016445180290dca2d1458d82cb00ea0ff44ba8033108f2f1c5e1864917951d4e37186e10cfe130c1498295002a016445180dd09620a0445e800500062b6c4e9875313420afc3dd81011073031403d4755818a01f233fc01501ba19fc327875505c60e123aac67f0ea20fcc3a886e30dc20a3c14085a316fe2bdc0f48a888b4717442d1475196ce00a45bd86e30dc212fc25c8b730e330f4c1d58b288cff00a45bd86e30dc21b945a2804505260a3c5bb85030c92274c5bf814707fa279a302c5470e45005606c86e30dc21b945a28045000219fc4c88605002a004c4e988bd0a0607e438c80cd082a1d4404546058dc21b8c3728b45008a181428189d3024e1d4e26184b105260a040c083550f751c8e2738ffe8e3307e4090460581ba19fc1758605024e023400c460597861b8c37082930502181233fc0dd0dc61b843728b45008a0a4c1408adb0a020e145e1888b003a049c302cc2f02f6211a1c2c6e70dca13cc41c43378ba2) (ReplayFast.packedGroup 6 0x2d82391c61114b119de168866fa1320ae2139d097053d03760fa827301ba19dc55840dd98f2198c06e84cf01ee130c25f8293051e32044fa86bf0e4613940a082f90e5d09ce0fa82730cee2752139c66301ba12e425889a1089241ec33784e304e5275683d89d494f719dc52c444780f618d403e40dd888e07d437286e114f6037426b85490c7a18ec6498c83039e0f5483c8a0b154305ec5e640dd94f6130c258834f088e07d433b84b920f6037465184431926314c2e385411956301421b90790dce1b943708b11161a2c2c281858b1f39037637186e101b929ee22381f50cee2ac4331844703ea19dc536c2890502087c4eac4b90962198c22184c3069e1f4448bcb4106822eea3e8c91712ae1f424c8cc8512a3018462247d18dc61b844a8444781ee1b9c26184b909620a3c140861103d241ec2238547069e11241398c9318a632ec6558cb120f207542cf8a6c84e7130c258834f01ee0a0414781e9132209cc4ea859f008a2cd435f87d11665111e22381f509b216cc2e6866f81ee18445308281051e07a426184b1069e19bc6498c53197632ac65b907903aa19245378b508cdf12e430884b1089203dc83d8281052619bc26587cf10421e240c080f705020a3c0f4907b0972184425884491322130c1a78a6114c629ec5a08abe94f712e430884b10892130c1a78c01179632445a0817b0876287a223c4470a92151c25c84b1088603dc147828114b229ec0f4907b13222cd4139859f13a927d66408c7919062dec4f2c6bf0089111e0fa84d90b6641ec07b84bf09620ffc3088a61154205dc4c58a59096212e4308844701ee0a0414781e90dce1b9433789e5132227d46008ca118a2085c21c8aa9154e140c7ce4aa1896212e422384bf07fe1b8414a84c305120d5c8328a59016a2a844f283db0d7e028c5f64ba385a22e5e1d582a0972b02dc01f4b9185a20a724fac3db13e9037e0dd80de8e271db43894b8ba04603fa388c7bd0e212e2626184bf05520be23a6c74d06261db43d14b8582f630d25bfc9590062224a537c6e50dc229bc7f1817894df184c30f8a6e96f7167c63d4b6196c2282a55fc6e50dc23f9415e4abd8c9218924d4c6e713522afc283850315792afe37386e51626141455f4b77823203f25b5c5e314592d9e2a0831296c3184c5374b51857a18943c688118fe22042412c7f110492d360308c5094d729ac58449a98dce1b944d44b3799062cdc65d4a6794ce314a4f4c6e70dc62c0c583855713d12d162818ca496830d1c1a58c6c967b1a7c63e4b3b863a3fb259bc3db194529f60728737899641f439b4a7b94fa29ec5f64a7d887210d45f249c78dca1b840228b3b0a06271a4c8c99112ae1b8c0bc89910cd629f259ac6e70dc6011459a866b154d2cce37386e3008a19a458a4b2f8a721f4a596caf70f152cae2f189b0954b052c2bc488b8dce1b844454aa3a03603fa4f2c6e30dc227944ab8aa50cd22a8a543ca870f152bde40787ee95d3207c39b80e095431b9c3708c9119420d0421a8aa095b73e8c3be4ad58aaa06fa566d07f05452b2e21d8bd8956f150c21d831295433ea450f49e58dc61b844f28aa0956331040308c74955b3e5c6104a7f94fe308254ec53f1f612a6e37386e5159a2ccc28389c094c30a0414781e9190632046138a6118812a2629f86bf150f203c3f7859a9467162c5894a1d8dce1b845198a1c94c7298c5e64a6b94d618545824a6580c22efa3e8c7d11921288e3c782bc8e5f1b9437080450e5e288c2828ad894c70a0414781e9175e2f2c5d98a618d7e1d1252ec7cf1f651f4e3e984ca94b3314c0308ca294773ff407e49a9934e26a4280899294471b94370872f13a1288635f859a941f1b9c3728a23144214045074a339612162c58147ed90421fb2506c28f050207a413981789417404407f49f583aa31224f9ccb5194220ac63449e5965619ac59649e39ffa03fa3ebc7d7099527863e784ca93af0f5415e49d5986232bc0ea8c4c934316f42e28c5093231b8c0bc8a5f0cd229824abc67b0ce600524a8c917162219ac5874935868231ea497c3150621245e37186e115322a743348a9a91bf1b8c0df8a950cd22a4a46dc9d70b122752447c58914652216168829e90d72e9c1908cb086d30da4432c5930b1a01121b4c6e70866162450588df0cf60da20fac4c309620d5443586110dc2135426986e30d26053c48b84cd0dce15e425c8289052a02d414984c300ae07d45cc8c29191613d427d8c8918da167c1a588ff13da008c44741f58dc2135426986e310d61a4c0a986e70c22053c48b84c3097213342bc8333052a4194149805711b621344328ba103ea27641a3886d8b16223a432c293052a130c02b90650dc2135426986e310d61a4c0a984b9099a1b9c0a785790666184448b88db109a12c43488445097e21b40788321063e30c463184f509f6049c18082ac909b21944428037109921b626684d30dce1b8c2bc828f0512405c0e68935182a31346568347037621b246dc6e109aa134c371886b0d26054c3738611029e245c26184b9099a15e4199829520ca236c5d0892f068e25444ec48db8dc2135426986e310d61a4c0a986e70c22053c48b84c3097213342bc8333052a419414480b5068e24540188a17004a236a4a8c031122924d6190892f868e226a48bc4c30972133426986e70dc6)) (q (ReplayFast.packedGroup 6 0x203e18a82ac900b172c7f7480185ca006a3f8c321061d1f9e1a182bc8f931fdc3e14369885a0da21ebc0c907ad113e066844e8ea31b843a8408b881e022a3a9c6db0ea51ef636f8c2c8f6f1b9481f46518dba1942057c0cb015d02b606580ac8d8f1b64363464d8dba1932028c0cf00a10136067804c8b4b1b7c2d24087819a021a351c6db0d451a9e36d86a68d431b6c35046a58db61a923cbc7c90f6d1db63e487968e671f24399475d8eda1d72385c76d0e151c0e3b687028e131ef438447018f7a1c023dac8190f691eae40c87aa8ecf20643b347db8fe220123ecc80f0fcd1c1e40787068fab20843ed46ff90421bfa3e5c81f10011f1640f87d889971f5426544a98f9612a23e1c7c509511f063e184a88f7f1f0425447758f7e12a213bc77504ed1dce3b98276904f1afc29f859a817b032405e40bf819202fa027c0cf009d030606480c086cf0d9c41c47fb8dc21fea2fec6e30bf9203637290448fdf035c406479581ae1e523e7c6df21251d7e0fa875e8f43107c82a478981a641b23bcc0d120d51dde10290688edf0dd4829474f8dc640b2391c205206d016e06b805a80ab035c02a405381ae014a02bc0d700ad02d606980b48b5f1b9c2d745ad8dce16b22d5c6e70b551aee37186ba8cc31b9433046d58dc21b5232fc6e50cbd1976372865c8cb71b9432d46598dca1962062c0d101891b4e37086d28da31b8436846cf8dc21b3a35cc6e30d711ade37186b68d6b1b8c35a46b38dc61aca327c23d106d168e40c874e8a6b09dc25490470eed0e6e13b87790eed0d6608b80fc852b0a541ac8f230b8e3e1a1acc5c30b8a3c321a9c54307b610d47e842958b7e17042de8f0e82af132c7d287ee81bb0d64257835280b30374391805907ea168a0aac31d053d016639180dd03ea1b8c37081550a92174c34884d9085a136c26f8059190231046368c7b18ae170459d405982aa152406e81f50e46174c26c86e10dc61a4426e84db085a245c1ab839b10421e244eb87230dc2152437185d3122e12c41408295018a0a2406e81f509b2138414784dd039a130c1a784df09b61a4c37384bf052601f4046860b00b20bec0a981571116245460389f716fe00c4436439b8f3a1f3c4c584cb0b8216ec65a43578a8214e464541578972130c1968bbb178a2edc18e889a82ab03743708295098612c4149882706ae05545dc8c8319021afc00a89a10a6a01645a0876f1125055625884c306ae1c8c14a84b905120e6c26b854702aa193c03c815702a2112443b80b506662d043e889108c9f12e425889e882ab209c0fa839b02aa043a1cdc0dd104e193c25884c306ae245c4ea83d50736136c26f84dd0f420a2414781cd0972130c19682930502314c6498c1b18d632dc65881bb063a29221cdc3d501ba193c39181f50dce1b9414482810a5614b429a84d9149a0b341cd8397056e0ac410f8789062a1f444108c930f3a283e2a0830e93ab1c8c25c84b113aa13444f4c4490745275639180dd0c9e07d437386e5097212c42968535149a0f1c4a54827904e29824d0c4db09ba2cf463d4911992630144888ba6904f130c258834f14c62d0441380dd0e46268425c84489343268429f8281051e07a458681f5074629ac2688c35170a4022413c281051e07a441347238dc61b8425c84b113aa152439185cf088a1a42391cab1096212e4222872293cf3eb439c47238e4627542a48917098612c41a780dd097e0ffc0fa86e70dca1b8c370829505021a4426880c50a5a020c0808a1d1f360f6c5a6472393aa1c8c3088c268e4727543318723166527565588a6d14b1209e4ea8c3681bb03745f08c408f9b1f3426540dd83ea1b94370882701ba17447dc498b96ce311206ec82701ba07d437286e11316173c31e81e71559262e41381f50dca1b844c589e707aa079c31e85b314b214fc4f484cb0f9e20843c482bd069629924f4cbb306963ec24f3c82713161b9437089e69317037453f4827904e03740fa86e30dc2130c258834f166627a41c18917160a15242e984d90d2210b4507898b07aa10b45198ac39fee3112519c5411fa1283e6548c5119221504189879d0dde20842dd87891f3e27ca4c5c4b90962252c5c4898b14d61b9c37289a91586040450e8a0f0c2628ca582ccbb1956324c62985410b821bbc189830f085a0c545828b0d07452c1637386e509a217348388cb7196219242cf8b12960715045ec49e9904e130c258834f01ba2ccc48b8b370a921b8c37084b9088a1a442d989e9194232446008541086e2f624f4c827098612c41a780dd1666245c59b86e10a921b8c25c84450d22134434b84bf07fe29ac4f483db1f3527a637386e50dc62c1450e8b030202052c4d289e90af22d1259bc4bf09620ffc37386e5197632ac59b8a6b160a2874581850302022692599c4c309620d3c37186e1097e0a3c1408c35185230dc2a083410a9207a461085c114d60ffc2e98b198d2229be2168bd894d729bc37286e114d52b0e37286e1008a2c642808ac2904f12e433184b1104e130c1a7891708921f42413c66305120a0410f47a193422a72342c685104e1e82586c3d51f612afe84b82ba93eb3f3418940dd81ba27d43088c8294f717642ef8a5493eb27d40fa80dd0c2229ea4fac0dd01ee0a3c14081e90c22275665d8a6702f21b9c37284c309620d3c649900320f2) (q (ReplayFast.packedGroup 6 0x299c35f8c35192203e421a89c102da050251ec6e7098612c41aa90028e2f436c02c8a3d07621c5a51ec5cd152d1c5e0fa805902161b9c37184d109ae15e42bb86e50e2d28d626886e30dce135c2bb8c8d0c6a219418a854113df0c3c7ed90ca8e2f27bc17282a50e2e063a4f7c3d113dd18d602c81f5098612c431a8a1586aa0b1a4f7c4c3097200a231ac9ef00b20ec40fa863502160a4c14782e50c0a0522501c3d50c4927be02c90db13de28145018c68940b0cdc54b4a038d7e31ac2e98a9693fb018461c49f98b96172463586bf18d127be0fa80590c6a042c86d86e70dc6134426b85790dca1b8400a8a3d13de070c63249ef8bae179439189f88c6b436c02c86e50dc212fc25c8635002a28f44f78a05066e17244fe80590dc212e425883b1088628d484383b10dca1b8451e804505260a3c5014a058dca1b8431a8a3d008a436c02c8293051e281463483b1140632a2502c6e50dc218d451e804521b60164149828f0e8a0ec45068a038a0614044bf9093142927f663283d316d51d16612828f050207a43a28c3893df18d486d828f0502173c4f781e9184a30e43a28c688c6b436c37386e50dc612fc25c828f050218d42e585d30b9e07a44f78c25187231a41e98c6503aa437450185e3140927be26886e30dce135c2bb80590762173c2e583150b6627bc3088c3293df184461a8c2f1852150432489ef115d18d602c81f513fa266c31a8fbe952f2a5c61c4b4d89862806258835493fb436c02c86e70dca43941fe83f321c6280c5008589169a27f463582bf076243844fd50e580b207d47dfc4c309623efa871c05907fa0fcc5a68a6794ce30da5a6c4330d7e2d32870c5011955437e64b83ab194d437653a858b13fd223e1fe82ca8c6b18d41f985d48867328435f8ca286d31b9c4328369111e10ca86dc2991fcf1b9c37184d109ae3f9c2bb50d999561afc65450d78b06132a86aca0701c1434e4f087d50a1d43461a085412027404c1874a378e061e4246dc6e70dc2236a38ac1270215013e02781fb082a1c5438f808894370c5445749ef90ca1b9c37286e1146e162451e49ed8b12286a33ac79f0cca3eaa336c66d0cea00524edc3d51841236e4f688db13b527b643286e70dc227b42c589eea19f029c035427385a209ca866d097057109ce13982b8a19716cc2654fd781b204447eb8c3303ea042c37386e3062a05342be50c98406197a863c05700aa069400f50c5816a08e403750c388d608cc05a50c188be112285fc19d0b5942f613480c4a177167c6408560976f2ed45db84c68a17192428550b9859a14ba85bc3db057942d672590b380ba3b82858c3db177142be1a0830ea15b1c2c3d150ab9b2a017c6e050a98d460b0c82750a7806a013a852c5290c0d428e0ea80fca1430f5484fc3a5073d427602e8d969fdb10b43254fb9863a3ee27d7c31d1f5d2fb611b8197052d2e7634d869308c63fb25cdcb9d17360a5a5f4cbed17d20a5a84cc6490a1d425632485eaa1270b940a3509186420c746b050899f56132c3cf878f1031412e27a904aa10b365c1698cc6a10736ec1698cc8a0fb01846de507b811a01ba83cc1cf01f941ce02e8d66a0db3674835c05d1b8141a61a1830ea0cf0b4c674506587b60aea82ac05d1c95414e1b882c6a09704a40855047840a051a822c05f1b2d40fe1bc87eea07b138409d82eb0a5d40de16683d5059140b618785590b31408e27982c6a03f10b462b83d51771403e17a90429f630c747d84fff87e641d4164836f1ffd40261d283a0a00b017474a4fff8592315c1748c7c9fef0fcc5c24fef8d321a4c13387fa846b1a6c34882350d753fb611d86ba9fcb080c32e4fe380ba3a6240cc34310320ae27eec31d1fa33eac265879f0f063ee6188842d1f713f361e390429f870f5415d4fb987423ece1d282a2922b0ce448a43d788f20f5a7d8cb5109960ce43c189149f5f0c3c7d4c33920e93e961f982c89f370f0c1d04f9789d20f14158481f859a207a63dc3d518f53e4e2e983a09907083432e4c818fc61f3263ec43f0882131a63dc42d18ad31e634c86bb04f21b5263ac3c5073d31b6189842d0745315e2e983a287133eac265879f0f060e22620c2cd058d04be27a812e985b132c1a18a22825f04bc0ee810c984f0d044574c218f1e0aea60dc59f0a19301e2e58c0589ba1362600c05f17f3018471b4be585960b245f0c339059a21da5eec2e5055d2f3616f82c68d2f13cc17182c68d2b1a5c26b8694979704540704bbf8ef62ee25ddc36d05592e162798b8497730d0415e4bb386820ada5d7c42d06252eae16683a520851dae399876a9713075407f4b8585c60b225bdc77b05752d861d282b096a30c744574b45a0fe05525a0c41b0cb92cf60dd80e4966f137c26c4b33811a007a586cfc7061d2c1608c8f9c956304547ce4aad85a20aea1c4c2a307120c4253fc2d5057529b6088810c94d70b5c6714a65824e03ba531c6490bd929860308edc949b0d0c7e7830e94930b3415d4a3389da03d250ec42900dd27de0e380f493d30c844ebc0430059275616982ba903f207c16349a1823a03824c5c1890ee1245e088810a922b0b1c166829e92230b3419c82c691170c7443bcfdd061d1c762e5871c90db19244f086eb0c4920e602f8e20906f1a742ce855c904313b4158481f86720c3a40cc30f059a) (ReplayFast.packedGroup 6 0x12fc25c864915f217642f183d30f9a0cdc7e2829d18d12be637386e515e6178c57345038dce1b943718af5133e140c57c4b6b863a2ce614f87830a7a132a59acc810ac52c8628280e095771b940fa86e109a22aea4f1c9e3185e137461949e38b16278a56cc0450aaa005256bcffd0dd92b4608a8068959f1c4439f49498cd2252255ec3c9073d25460bc85b50b722542559c7d518352abe1a19012954b0c548094a91992605e44354a8f83ea2a362e9903894b70fcc0bc907694b30b344e24a55824e007a528cc93063a31aa51ec2cd140301644e2c4c30962263e1aa86668c431afc310498182f2170c2de895199320cdc65747cb8f961f32497c32717311fe61668fa482f301642618a0102f11f8608b80fa82f305e4166866783ea0b1a114c12701e105e611484e502f21b9c3718547029a15e2302c5b50b7232a419b8c968867324464683998b6a132a114c6e70dc6130c25c85470452136c21942298c0a08a41cc8ca68c0b151c37386e3098612e42718433865e15da1ccc22918c2181414f8fc508660e6465485b50f991816644831f173d10ce2a08c888733175c1148c611912016437186e1097e12e419b86f5192e437c3fc83d3195610d45918b210cd624bc54f42298dce1b8c26184b9073201642a38229065e1c9c2bb42298fc2151c1cc86f50452016419b84ff0cce181402c81f5098612c4149828f08651f862a3839900b205e437386e3029615e4393c4d10ebd1bd602c833709721c9a333c66714b10e661cc85450dea08a425c83830e4f12c422246f3a0fe0a722c7c6f10fc10e661cc858f130232da2c7c3990b1e1bd465d85bf12a207d426184b909c6016430286f320e230740ad8315065e22bc53e8339036e1c9c16346f587321bd465189c5131e32da4e2c3990dea26063028c1d197619242eb828f0512314c0e681bb0dca1b9c52a86e114b6130c25883550b12294237ac4ff0dca0a4c1478289138a28f465086f5193a192402c86050ff230440e68c490376291c1728b73029204744c046f58a8a05e437186e10b961bd40a58692947b25442e986e10dc61514348842d154a0c542a08fea938b2714650898f147927162e08c490b6a1704627898f89c6405a4abc4e309b125461cc8c930a8a1b8c3708951190a174c49786928ff3151426184b9065e2a92393c6e50dc61fe4152818e8ccf199c3934399873205e42a3814d131d1c9e3938957138d263e37386e3098612e42be8579054e0cba497c15302f1199e37386e50dc6199c4ab8669155e2acc281898e8ccf1b8c59a86670a062714335898c8ccf1b943718b390cd62aa21ccc399125e16dc0bc86e70dca1b8c3708a8f18b232443248ad715b219ac3338a8d0996052c3c18abd0af92a3e1cc892f0dca1b84547900318d12a3e2a1892f0b6e175c0bc86e70dca1b8c370828f05121814547864915ae2b64265866b0f062a340a5857d039a0c5452385e905392a3e2658783053e0c7c5d2439989ca05e437386e30a8e0e642bc814b151d0e66272866302f207d437386e3097212c42a384d90af2052c567844307320aba497c4ff15a2323465a85430b7a2a443eb8fab0f9a1d043cf8fc51fce2dac63284e5125e41c25b5c6e70dc60a7c18a8fd716d615f27f3c547191a05e437386e3085a2a3c21a814b193a15f42bc831509a213941d08fe718c92a3e4ab86e30dc22a3a568c4e30cc605e40fa86e30dc212e425885470de613640a585cd08862b3c4ab8a8e959f1b8c3708a8b15a219ac5674a918c0a305a547ca910cd22a3a801c6490d7e2b627f3c3a505393efe16888bc98a319243104b3d967a30e261ac53f09953096847829e93bb277465a4ba78f1e0ae25b5c15b01c1277619b89dc95d31afc5d24abd862a0a7a552c1790dce1b8c370857d0aee052c2688692845305e437386e30dc21a4411484d115492a5e39f80e0940b28146344a818b6a2af23e8c4bf09720e541e9472982f603ea1b4c5b907560e4a0bcc6e70dc601640bc854703ea136427284c309720cbc2be84e30dc212c4144814f016a1a4c394835506d2163c3e88ba718d6324c65b831f141a22ba533ca0d196d28f665a8a358b76314250ac31f0b6a22ba506c5b50b7232ec19b8ca293f327e465d83371946171c62949f98b82314a4f7c4e709b1270616187be933741fc1504745a06e143a38bc6230c6b20443e9417980b23f9c1d884d10dc61b9c26b81f502f2042c2bc84c309620a4c147816d086705241728a1482f31b9c37184d109ae15dc26184b9065e134437186e709ae15dc31a8865062a16cc0bc85cf0b1e10cc4578c288b1f150429f8c92886701641d887170dce1b8c26884d70af2056c2d9816d0f9a3f645748c0c82f3134437186e709ae15dc02c83b1086618d443283150b661b94147828103d205e42c5858f0e8a266c6228c29191207543248a80933701642d984d10dc61b9c26b8577062a18d421983b102f221942c788ae8e2f134437186e709ae15dc31a8865062a27ba0bcc28f050207a44328045141a05e42c387170e8b22bc648471783ea192426587d313c23f6c40887d50c420f5416482cd0a1e03e41878c288867436c02c8a350e2e1d141d884328e8b17244fc874518d110ce02c8a350e2e266c2e485cd0b9618d437386e309a2135c2bc81c3097212c42218433147a162c3738293051e))))) (q (q (q (ReplayFast.packedGroup 6 0x32242cf834f023601640bc8357098612c47d587cd15ee1f148268177131e32240fa82cd0a1a042c7ec8c2885530d3c606822d18b20164281817906ae1b9c37284ef191a10cc29987270f060b34379855b053d08b602c834f0dce1b9426f84e9045a0aa46068c89191a0d14648864913921f444e24345866e2642154c22d008a13a408d805905520c9465b8345094f1b8437184d1099e1a4437a8c4f0b8232d2192c6bf13b90aa61a7850300b2046c26f84e9045a0aa40bc83570d3e0c945068fab15ee41340bb81f502162a8461b432582f20d5c19243458dc21b8c26884cf0d2210b40bc835717b10cee37386e514f50c9637086e309a2133c348842d0dea0c4c3cf8fab064716d451a42a98dce0a3c1448c13194e312c0e681bb169a293a116c4e909be046c02c850302f20d5c26884cf0dc61b842cf85551912329c34f860519561a442168b728237140c08d8347045a137c154859f17850aa6191822d09d2137c08d8347067201641a786e70dca2eb45e18bc70cce0aa4172875f16b90c8e11684df02360d1c19c80590a060d3c0fa86e70dc600542c489cb058e0a9c1728af506422f0c5c6811d16a908b60bc86e70dc6130c25c832d064606fc116858915e90c8e26184b902360d1c28184bf09620c8a116c503098612e40bc832d0e5e01141a7832509de046c1a3833900b20d5c26884cf03ea1b9c37286e30dc20a4c14782890502267457982c7059a08b4604829f0f06132c332860f183a0cec60c422d898612e40bc832d0dce1b945798045097e12c406d829f176d036e0fc85d70efe1e0c3ec84cb0ac21994307822d01b6292c2ff8ae708ae103435184a70c990cee37a8690864b130c25c8179065a046c02c8503069e1b9c37284ff09ba14cc16683250e5e130c25c8179065a0d1c19d834506ae0a4c1478289050212a46048c17063a1762254c4c3097205e419683570dce17742af899d13620c7425445dd808a130c25c8179065a1b9c37285dd063a2bcc2ec8ba48bbb130c25f84b909622eda2afc6e7098612fc25c84b10abe0c8c573455f8dce1b9436b845709520c745798af903f210345a989768953319457c85dd0bd2156c53e4325868e1b9c37184c3097e12e425880150b122bd4191c31d176d046e19c80590a060d3c0fa86e70dca1b8c14782891696303431a80150b12120459f89cb058e0b343e88c590236322426e8c8d02be2c942f381cd14ad057e62c805902f20d5c25f84b9074a0f4c15083370f0610ca08dc6e70dc6130c25c8179065a2bd419183250dca2cfc0fc835709fe046c277815f074a17fc1508a570efe036c3ec855e82bf175c37186e50dce2cfc00a86d7164a063c20681b7044212a440e864d0c1e1b1453e815f07351f4626f82e5191204745b74635869e303419c80590a061b9c372863509be13a46448c8d0b3e199c15482e516de1d7e08e8b2b139118d62818179098612e419686350e5f162456a4635869e303462c84c3097205e419680590a060d5c37386e50c6a32342778533059a17642ad86f30e4f16e42da8c85066e3242379c7d70f9a1d047e280e50bd20a822ecc6e70dca2bcc14f85d920fd18d61a78c0d0672140c31a8161173118d60228c59069e303402c817906ae134426786e30dc218d43328c930d221bd462285c1192118d60fa86e50dc61f3453e8fc5036e063c1d28c410541140e281805882af209c2de81568a0705e43938caf0a0632c431a817906ae1d7c7d5450382f21c9c65785031916134437084bf097212c433186bf002a296c379872f0886271c65284df09ba0f4c65685e316451cbe0fa8fc08de705e4216843507463262281c179069e30541ab84d10a06137c2748ca5195a25447d5872f0de605e43af892e8e5f05e437286e113a21cbc08e82e516f1140e0bc834f182a0d5c0fa86e50dc2140c26e8ca50e4e32bc31a87d31f5620443af8cb10d7e188c4e881cf022e0434618475f8f3e05e4645835709a2133c0fa86e30dc212e42588691085a11147d483128c6b05e42e08c4c8c4316f431a86208a0705e41a78c630dce1b942778cad0a660b344a8817919160d5c3e68fc50c260a7a1a7c17909a213b427584e10a06318c656834f0ebe0e941d58afb19311d7e27684eb0a0605e4270834f195a25441ab875f0fa21f32497c6bf19611f460bc84ed1faa318a3afc4ed0a06138452c834e8de71d7c6574613863e2e821a7c179194a322c26184bf09620d3c17c89351351140e30984ed18b205e41ab84c3097240c42758c8d09c232242cf892f0dce1b942818af3133a17642f185070de5184e26184b92062138427584ed09a2133c37386e50dc61b8455c8ca718c20c740df8ac70c0a1c9c65486bf19561a446088af515e62be430987d115d5304637086e309a2133c348842d02f20d5c2c48b738dde0c2a563c4c3097240c40df84e109d6329c0bc83570dce1b9437184b1069e2b1c572830f15c62b847ed85d921ad2ae655c828f05260a0418e84ed05120c845c94ab98b3e011426184b92062138427584ed02f20d5c26881f50dce1b9437086d7097e140c579899d03f2141c55c82f916e62d4c5d28ae7081a115c6088cb50c9a18ec40e8f9115c2120419d8220982307e435f86c50c1e42ec116818b21512e9663284bf09720e941e9829d066e1e0c65a860f09952dce37386e515e6) (ReplayFast.packedGroup 6 0x150c00a83b1065a016c4c080db037e1afc65783371932055621a8fea81b7016400a83b101b62b0a02dc4c3097205e402c801507620cb40a586bf00b5052e56c81be80b7055400a84c3097205e402c83b1065a2b0c02d814b063a3fa419b89fd06ad052e37381bf054e0b64576814b0b1628620aac4c3097205e402c801507620cb402286e703ea1b9429582cd15861b8c21a866d05020cdc1ab8c5d02aa070c0df42818cda130c25c817900b200541d8832d008a1b9c0fa86e50a560b343718fe918d206fc14f81c38cd21e0c86b8af480b712e433184b10891005602c8281066e05e400a8caf0512011456186e50dc2130c25c82930d7e0ccc0e18ba1037e32b406d864910c2016c5bc88a100862f1200ac05905020cdc1448179008a28f41c18ac30a861b9c37286e3098612e400a834f13e632d414c831d0b9a180419681bf074a0a743c1859f15ea1994265434f8512167c4f24345823203ea00ac69f002a16dc02c8281066e0a2456185430b3e3eac3ec855d06422ba2144c05905020cdc0bc8ca519520a24653869f0d7e0052144c05905020cdc6548179194a2b0c26184b910560cb4630831d0d7e06fa140c4b90cc612c42218ac30a8605e4261833308220a042e18ac302f2130c25c833300b201140fa8feb068a2d8406d42818a8605e43718293051e0a241408c9917360c841a7441182f2130c25c833315861b9c3718293051e0a241408435192e32645cd8321037e19a42cf8af486af05e464c831d18b90d3e18881bf0cea2bba1a2d00107260f54165833917b10cee2de84ca864b0ff40f443239556025448742d98dc606fc577866b11bd0a9e37386e311f1057e3f1879a823714f445740db85260a3c144828106460c845c9831d0645011650082a7008a0b6406d833b1731036e0bc834514020a9c02282d9097e148426184ed06060d5c25c84b10892049c17c80eb09d60444373832502be046c06d89810cda31942cf831d15d9057e0bc86e3194a329c6308bf10d3e0c7421d8aee823705e4373811b195a31945fe859f063a10ec576411b82be0c8c2cf831d02350c8e0bc861318c5057e0bc81bf02be167c2c58322864b05e465b886b19620c946554345808a280429082d9097e130c27682f909a2133c0fa86e30dc212e425886911f82111216cc05903ea3f04500828f008a0a4c290814905b2005c0a084d1099e1b8c37084b909620a241408445018a1a4410f8159020201ea19dc179191613b427584e101d631646468c89064e0c962cf815e86473e7461842d982f2182a154c73701c508b618f88ae82bf1b9c37286e315ea2bcc2f28a4a82371b9c3718293051e0a241408c6b17261a7c1908af481b705e42db80db0b3e32c43088c3081b71b9c37286e30676295c2ed8b3e808b1b9c372850301b6167c11680450a6632241908b9e808b140c06d822d0ab2167c02c834f008a0c845cf831d09be13746058c65023616d4502411b863a05e41ab87d70e822cf2022c2cd0a06036c1168559008a167c08d8059069e05e41ab84d10dca1b8c6068c8909be137462c8c8d0e4e057c26587d70f061d0415080e50756179c6428b17057e0e7a116c0db0a06167c02c817906ae1b9c372822d1912137c26e853318b23234166829f0e4e41fa116c04502361b8c26184b1055208b4153c179098612e4153832c8553011408d86e50dc6130c25882a906aa2c5a154c6e70dca14cc022811b0dc6130c25882a906aa2b02154c50301b6167c1a78b4f008a00542d0811b00b20acc0bc83570dae1044154876d0772207416c84e9194e18147d58c110f3e32ac18586c1085e1f0a16cc1790dc6130c25c832d09de267c2eb81f90ca10aa60bc86e3098612e425882d905320cb4116c35515c9036e022811b0dce1b8c26184b106aa2c52022c11b00b2140c1a784d102f21b9c37284c3097208b419682a901b613bc2998323008a0c941a28b4d15c10d160bc8357063a3fa463286bf0b6a10cc528432583ea1b9c37286e1097e12e431d8337057e0f4c5898ae116020c742f18c6486470b3426184b902f20cb426884cf03ea1b9437186e1097e15540df858b064618ec19b82bf07a6285c44d8ae315ba052c2f18693064a32da191c5570aaa130c25c8179065a06fc1ab84a9064632dc6358a670de63072191c4d1099e1b8c3708691085a0c2c3cf8fab0646129a06dc2a9098612e40bc822d065a140c26e80db0b3e15540df834521b232a460885c118950d1628180db0b3e13742aa84c3097205e4116832d037e175c1ab84d1099e07d437286e30dc218f437a81cf0d2232ac3328abb13c5036e26e84d1099e1b8c37080db0d221bd437086e309a2133c348842d0552130c25c8179045a0cb408d850306ae0d1418e8fe90866170461c44338dc21b8c26884cf16310d1602286e70dca2bcc4ce830b0f361e7c7e28fab0c1e32a42198c6881b7011426e82a9098612e40bc822d065a046c02c8503069e0d5c37386e5068a436406d84a982f20d5c35f86650cd23fa45b94345808a137426184b902f20cb437384b1066e110c1a28c6119560c743348aec868b12e42588337088613440fa86e10dca18ec02284c302f20cb41ab86e7068a19a406dcc6b14a23074579899d01b610ce283829e868b1b9c2198b0a855301641a282a888670afc54d42a999220aa426e8fb70a06)) (q (ReplayFast.packedGroup 6 0x3e844b482c30b462a2c573898d0006022c54f8ae50d76198419184ff0a4611743a98121154e03642ab817513bd2b9e04c8ae915b22b8c0a58ae695d303444a180d304b20944051862d14bd2b66069809911da03444a182870976089c1178a4515b20c8a573c0d51162034c47680d710f203444a184c1018e09dc8278fa1058625a4545850315ca2a7c207808692d33e84209896895cb175c2f9832308ba1a8a571c0d710f206440ca898d0b622a9a570c4c101a207dc0f98923127217e42814ac389820a340688841106a1b1c306865d0bae17cc561462b896609fc31586d495bb03440698247049a24f431680a295b317d435d46c381a2034c04a862d0146035c428836b0446130406387551fca229c4b586950bae32e435188330d860882316c4b304fe18b436a4ad58b9e2b1e2a4869895871a8c4b54969800a022204cc09912d12aee259827f0d12238c36a496981a2034c04fc09f118d1f063e087b507bd052e33184b304fe1b4c0a547258e4a021a486c90d012a25a2453c09508ba25aa452c0d101a603544538095114916c626282910a4a16c20a5c0d101a6028c25d82870cc61ae455c814b01a2250c069809311d92ae606880d30cf619ac0a7414b81a2034c334814b128d2ace25984c506a92aae5f18b8706422fd2342c541042e10ec55b86bf0d092a862e085bb1d5d2a6e135818109f21b5246fc36f11bd2a461688b7a8c270d1c0bd861286df0b241b782ca8aa315442f749578b92255a547c5cf0a8a1a6a53dc5450b961aa434c4a6788c20cca52dc7d50e71296627683c70561295e17282c894a30e940384a4f85c20aba525c29f147b0c1c15c4a358776410a50cc5390f99285e1de83e707391dae2788b3684333eac57b904c817f092c10c876b017d14be27982e309be14ba506c16101c128160bb8826864b0a34068827f01aa01ec192807c940314fc7ce487381a2035443949fd8ca6180a4fcc69f0b6e2cd24f9c0870e3e1dc24f6c4dd0ca614c24f2c2d705a22da24f1c2010219277610281fd0219276616b864905420cdc28741c388be121c0e149d185d60b1a3f7c019003e0df43f749c9803e006420c837d052d271e1a58f9e938b150485749a980620954060499f86ca11543e0499d83fe066408081469323097c06283ef091a0e8a4c7c41f082e0b224c0c4ab096e0d520b9c17302e20a4a2fec23b0bf90cde3c187de857f0afc19b82ad08ce012a4bbc6f320a616ba4a8c4fb0b1e0b2c20c83028bbb06742ee86f30b1d24d627a852e8dd31ba40c7492f89f240ea495c41b0cb124a60f0810e921f13d408648f9824e138427a904b01e608a4086826303fa0052362c4ed01e5081e477820704021b1407948ef80321e5452a48df86060b22447c88f11b70d1c1a58eec893309b424c80c4917f118c35c48a182161334078489b82fe0a4a447cdbd068236fa435c12909c203c40a6904a90cb05b4273857a905b1384415c4f1050120562758814903b122c34786d08fa31094210804a8f771a5434d85cb0d750cde19b848f0096105c14b434f890e0d3a3dbc31f053d1db60b684e70afd1d7e24990bc8e5f2704351472b863e2c34151472781ea0814078470d826e03ca37bc2d7053d1bd6021800e8de70dec2d746e5824e1b92373c467052d1b96078823701e51b8e1fe80808dc304a4078456b89ce151c0b5828504f2056407a80f1030208ec094856a8daf08a409386c5899a043219ac36d06a90cc619a84b706611b0631e86450836198224ac4950da519d638187848cdb0b4c14f466789f6043a332c5a10a1d1946098810a869f10641a74643868e0c4a31ac54709b101e624b80dd06aa13ec1b780790591184e189870d007d184609484f50a61183e15f83508c17035c06a81270031181627b888e8bff29041e945e5847615b42fe88208bc715e42bd823b08da1ada2eec371033a16ba2edc2d10a1a176615c85a18f1e1f7a2c7c4fb058d162e26984cd0ad715fc2afc5790a430ddc2d7451d9f463eb415d861701f9146e3198fe48a27106c32f450787ea17441cf4503841a1eda263c75702c9130e11f85750d7112fe08c850f0b1e03f225cc419084e0202258c5210a3512a625484b109b2144c2d744b18aca16b2254c56b0a3a16c2253c4930ef1110e21486608867118423383a0882315148194015802a2fb21d8c0151ffd0d5e00a8c7c869f00543dd4337802a1bda196c0150c850a9e00a905c852f00542634293802a0a5a147c61f0b350a263a080e282f31f2c2f5414f864625aa0a5c09711dd016e3c1880680b317bc8468808808b20b4150401582f2130c25c833302960054548814b002a01644fc8a3d00b601146358b39158501160a5801500b2053c4fc8045055a0b341d88cab1586016c29e828902b603c4088829c8513052c00a805913f2016c1d88cab158614f485d41bf8b3e15820a7c05b0296005402c83b11956011443086e705260a3c0a482a70b3e26720a5c05b065a052c37386e30dc2130c25c84b10512111434a814f02a60d540df88db1136156c2ac8b14865b05e47f942d9890a096483042a799562e0c08e8c1c853b2acc4f04289808a2a3a140c5cf207107d647a8953012a2a4a04ec8bf1256027449441c3872a11120dfc86513b21b9c43289ec81b717c4395405b82f23fc4626401580b22b0c0bc84c30972) (q (ReplayFast.packedGroup 6 0x13c2a584b301a609fc055804d0936008c012809d03ea15d40a786a50cc602ea1b2c0d701a200c423c809510a2088c027854b01a60d941b581f5060a15c404e8023098d02ae3b985350be202ac026448588ba1a9a23cc03101a2024c4a14275832a0dac13a444f86d61f243e7430581a2034c485809512cd002606880d3006212cc13f86d101461304146865f114a035c06a85250a460084227830500060024440444f81a2034c46a809512450c165c086bf16f9048601881211551053e01880d101a6053a0abc16d02b1048606880d3121900c65c38031051a0a1c148827f024200c402785450d3612cc13f86d50062013c2a28be3060a055c53d8bfb09f213642a084e517b60c7c2278acc88a713e426c444f851a0a1c148827f074a0eac7c98be8860b2f8c0ab804f006215142628291060a0c5418f8bdb09ca113c22985af0af5114e0698bd1009e00c42a28157089e2fbc14680d70522056c0b68bcf0282045c0708ff50f9a0c2446a802510b5113e18f8bdb17a2114c0ad83150e6a2d7c27282ad059a0b8c5ef844f179e2f2c39c8ff51f5a28f43e64453852209fc0c08158889f05b407885270af50c165f181570a820c1445743238d0e2cda0abc04f006229ec5fd85bb17a900c60688c0300622ffc259827f0da2035c2628ba906460d5435f815716fd0c8e5d4815700622ffc06d8c0282af0d1c5f140db8a7e055a018c4b304fe1b4c0188ab3170e300c5f180db060b0d1c5d440db809e035c069888d16222a6447e866b0046009458789eb0aea2b7a018cba9180612cc13f86d30062013c5c38547051a035c14384bb0522060427c895717aa1adc5fd80db00862d7c3058bcf039a06ec5f184b3098a0d1c1aa8a530cf6290a018cc03051a0a1c148827f17c62ea45598347006210d45f482d98ba20fd41d1403181ae03444aa888d0062287a113c5d107e20e8a109c6bf0c4d058e1e2814b8b9a0e8206dc0db0ce619a443e40db90f619ec45140bf8b823eaa054c0db00a1022e09d80f0809f084c0a580d3009e2aac14384bb170e02a401188f511d6022c33186730d7223da045c08b0296034c0278aab170e02a401188f508f223ac5fa8163017e00cc55988f28153013c0a580d7155612cc2628875110e089c1aa80a8844f035c14384bb0cc619cc35c88888153022c068804f1556052c06b888708f221d45fa8b8702c22f3c0b180a909660a1c25d8291180602fc2a487bb158e213411386ba842702a40278bf517c614f4555808b170e084c6018ac70d3a158c3f487091fb60c3c01680331751084e027814b155612cc14384bb04fe198c35c82d90da6084c577867b15f90b6633184b304fe2a543698212844f2a6c40242138b0219a43358a9283ef1374329852a82eb1374329852c8297131425d833281731fb42cb40a9809e2aac5f18bf5051a0a1c26284bb052209fc05485cf0b92174435c8c0317f62fa434f8435017102a6027828d050e0a4413f80a90243174c09040a9809e2aac5fa84b3050e131425d827f0d72300c36880a917f61a7c0a5833315f9052e0278bf50d3e2aac26284bb029619ec1998a948297013c5fa869f1556131425d80b986662bba054c27f009e0a1c14682910b9a048204cc53b13f1022e25d828701721aec04c80a90116013c5fa859f15762fba05cc099015212cc13f80b882432fa40308bd481330264054c04f01a212cc13f8c03015202ee36980af815e19cc335896c815f25244a140a981a2013c5fa8c030a7612ec14386b9011602a45a4896b128e114c33d82230cfa25d405d80af04262f52057c0d101ae21540ca80c704ee1cb40578023004a2cd205dc0d501a222a40f781fb127e18b44b9408b809e034414384c509760a4404586b9180616b44a289670ce625ba056c2770e5a02b2045c099011602a402784b304fe1b542e780bb0d3a2b1a05dcbf50a72034406b84c5052216b442986bd0b2a1fac3f1855d004a2e1a04cc28709760262045c0a9009e0a1c25d80bb0132131414885ad01ae03444298121011624ca090c0d101ae214c4b386bd17ea05dc29c85970fd61f8c2ae8025060a352a05dc4b304fe1a7405d40a981a2034c2628291015216b446440a981a2034c46388c1009e12cc13f80a9119619cc60180bb8d2a02e656a86d48153013c5fa859f17de0a1c25d86b90d762aec04cc5490f75022e01a8ba8809f022c052804e8117013c06880d30116026c460408b8142013e04c84c50522048406a80991162022c554841503f605d406988ed01ae21e40688943051a031c14384bb052206541b580bb06461ae435d85cb009e052c113822b015229144ef87af0bf60004001898d01ce1ddc0a484f52071013e06a88b101ae21e4068894301a6096405c825504a2028c0278a0914be2aec0008003133a26320a5c19513e502ee0ca841503f608bc0a580bb13e5052e22e836b089d022e0ba809901aa22c406988ed01ae21e406889430296130414680c7050e12ec56c808b03ee07bc0f9898d14be29142d8862d154e028c1b584850aae1aec32e850306461834545845d08260b622abc0d51162034c47680d11286031c2eb85f90bea2a7c1918459081e1cba0bac099098a0a4436f81218b5a2a9a045c09915d22b6457180d51162034c47680d710f203444a1814b09820a34063828709760a4413b904f0ee2) (ReplayFast.packedGroup 6 0x399a384c7090e7d274673584dd1ccd267670684e71c7d25b64ce84e712d9267e27584e91c1d267670784e51c3126364c684db09ba3a0a4c6ce7d09c639ea4a4c949005925ce6ac84ed1ac125b62768e4e92d73a742768ee492d3386c2768e5092cf351c2768d4092ab3b8c2768e9a903725543e640bb834a02ea3ffc0190f2a007a08fc11f10361ffa4b0c3271109257681482b892ab3f1444249538b7617147c2494d8dfe004249cc2d3127125260888947808200724a2cf070b8a3df24a1c6470a1d24fe09b81c501dd24f62e385b91e2524e6866866c9267042c08781ff029117c608e85f09263171c2df8ee892470b4c15c48f589963eac3e687830fb23fd447a829e8e771cec2b049179b8217146fe490d8b86171c6e5490b8b72171c74f48fd8b72171c6e348f98b3202543f048f7822e047467c48f5964215822acc2d11fea3f143e280e1110a156428648f389124302478c3d504ed23be16683390b1d23b616683d504e123ae08b811519a5235602d85ec9197073411c806c918f082433048b18a822efa453c2d7114d22a683f8120914f047402248a5823a228e07180110e021cfa44dc0e50aa619b2444c11101c5221e16880e313ce0aea341c69f0d0522062a0834117b121f62168b3a90f703942b1873b8fb21cea43cc11705510e0606e838087ef0fdc1aa48758ef6275242dc25b0525215612d8854909b1344266884c90ab097433348538e8205dc48b80e290a312dc4c08950909b0f8c4c7839e905702340478077021a043c0cc8148903b14f41698b448fd714e418e8c268f9310ec7f547af80ba1dc2096c12d02191dce268839e8ee3366c1a08d988ed314e46f647598a72132a3abc1e702191d5613586d28d67118c359475387ea1902397c54109951cb653680e28dc304c400f46d180ba36fa361c34117720f5463646a797721a961ea8a6f07451a1e16982a085d30ba41f482c88d0b0c74185467d80ba36f233dc0611b2919ce0ea8a808cd70f9c1de839e8cd31e1c15d463787ce0e7a316cd9300ba36a2315c2a1212e4192310c2d32135184e22f82968c230bac16445fb80c236fa2fcc3fd059117d61f8839e8be71e3c3c18a4a8be3038c2d8c5e70a1d168e08b85698376038a2adcadb054115462b485968a9f06ec02cc55b00b20a8c3c287810e821f6c2a880e480b3154c2a780588ab71f4c3eb8acd0fb61d042f7855b01c9165e29e831d15991606168899a8aeb15d42a1853b1bd915d66f9853d1c0515ce02e8d988adb045c16880448ad30e94283456580be36522abc2d3022a0112292c53d2059147609388ee843314e410c451b8a7e188204ec09d02b1113e36f844e8a07150430944c78a7242ea254c19d09510a7629c829c898714f45a843b189e60ec2253c5c10d09081e093820688f3033c4cf42bf89da0afa22dc5b5212911362da8a628897173463a41578a8e055a0fbc4f103ed05d62788174828b13a44784143828a0a2c0a1444385e228d21b5c4e10dc10d962708610869b13cc81e430588ba1d4a13bc4fb059509d627989d084e313ec164424d8c1623e2124c4250a05091e10784428447106c28d421584c22072109c46d098507ee27682ac83eb0b440b2c51d0a1d053e21683d50745048616b82a0818f043408781250246226a05dc37300ad02c611f84690d7102be27d84d881570d2c0bd8a0a814716f4109409f889a12ac225409d811a1ea4253807a812b2bdc3a3404f89f2079c087404d88c61ada018cddf068237aa012c48b0da500260188009014a0024018809b0062002406880d301422302004c0d3001223b401880d1013d0026018804f0a96034423c88a5012a0134012800904e2085456e8121082a02740a788a70ea620bc38f8089006211e404a80d101ae2144452804d004a0024138804f0a96085404e88a7029e1d4c4198969129a20c43fb82491262091c49e80010006248c4ce84ff0a4e1f3c182409d806211e44528095009a009400480d101a6093405182491262091c49e80d710a2088c027854b01560c14057809d0ae612cc13f86d30daa18dc14040af86d6008c0b287590eae1da43fa80510b4a000400184ff133a248a055c4b3098a0a4413f85690b5e1b4c41586d4804b035c068803108f20254428804f0dbe1b6c182896b0ada254c0128b46809b035c068803108f20254428804f0966034c13f818d032a027418285650ade013436986d50b9e1a62026c0d701a200c423c809510a20654182804f01a6063404e857112a615bc453814f0446152c057875310661cb4058400981a200c423c80950446229406380d3050e12ec004849d093e10242078415082625844ae8121129a18ac57080a307362b0c3318ab90be61ada004c0d1006211e404a88a5009e152c069804d03de07ec0f9893d024224e431680a30156053c453869515721d4c4198829037a02ec23e89610c66002436183048177035c068803108f2025442880c704420dac36383050c1a0022055c04f09820a1c25d87550bea2a3c35b404d81ae03440188479012a214411188a5009e152c26080c701a6131482782771f4225a44a68365009a02ac29a88a708b611640fa808912ba15b400082a5060a0c0c27f8274815703440188479012a12cc262834d06aa2552026c0c708f2088c8278365073620d43b985f101ae0344018809510a2)))) (q (q (ReplayFast.packedGroup 6 0x13d481c8411180e1b544fc414b96b22ffc43984c101ae131406a82f900362d644398bff1096131426082f9050e002413f821f18ae0fd42e983a1074a0f540a584b301a20a4406a886306a22e2403d81cf02a6211c5da89331792182c3be4b8996b209fc1438009043e174c62b83f510e612cc262835117fe212c1d083a507aa0aec3c387911f8a1bc45da81770542319c5c48c2290c72d644398bff1096131426082f904fe0a1c004821f18ae0fd4259835110c613f25dac84b098a130417c884705422ed2431c0d101aa01ec082884710c5279626080d7098a03544f282fa97ff2d645fec0d301aa0f1c0364bfb878e141a5f4c34b05712f06380800e975300f481080fa96e3045407d4b6d898212cc06880d507fe01f24abc54512ad2d660308b5896cb0b8c8214b59851a0a1c148827f00ba2fa2319c4e9161d052e2e085c70c66052c64f8b7101a2035403d807d039e079c1ea83fd185631c444fc0d701aa006400d863982220b34034414b8b76170406880d50c72052c5ac807c8c73034406a8cb307ea01f20a5c5c10b6613241e4814b073e141c21683d5191e27d45e446338c66170402e8bfe8c6716ec3198507079201745fd46338b8e16ec64d85c1193e034406980d500f601f40e781e707aa0ff431c86331856227c63880010982131417d8c5b133e0b4c607806909d6044408c853119292d6643983f518fd212e5b2884b18a9042609484f50211182e3058fad0dd618943238b6d16b20aec16682d506ca2f025b6c60b0fce0aec5b682cd05aa0d9464344bf8c9212fa5b2c84b18be0b545b24b758a8a27ba1cac0d101a6035403e839500d9279600c813105f124b602f8c4690c701745d4484781ae0344423484b93ca2dd41698c76908f24b44238863006e212a423c0d701a2211a5fac091079a01b25f8c3cb079e0a5a02dc12100b611325a4c4e11691287610688c7833e051a3e8c7d104920b8c46386c48343137c298413388422872010c4ed026606840104bef85a2426a45fc31f1f911ad60868199021d103635a88bf081a1ae2211c41d08460e7a5f6c12920b12f8e6d783411b5903a607380e90c11022e270808a97b709940404bd184761ada5e7c36d065e0cc42368578978f139c0784bc58b9a18225e1c4ed01e106a61bf81a8976f059c5d6c13301e12c461328b108343068407845db89f6065a206c3c1029507c608b82d104e6176c15c866f0f0e1e447d684551fea1f1437880e30a1e03f407d822503e210342f381ad03821d8c37c83b30b0e0e2c4f0485b83fa216a5d2c6a90a8a29ec349848b08be11125d0c7010f0600441508085074a01ba3f7c08d0fdd2e7e035806f08d602d25cdc4f309b12e6608a90189727152434d407981ba01e424b90bd0ccd2e361f783a2970f0dc485f476d8a8e1db25c1c4e70af12e063ce87ed104d2dfe35f8e1c9143048c45048418df62102238c471016906a60d480569143059c0be88a088d3109432c423f8af615dc11f84690d6d0d3e1a782ae96fb0c7c188420383fa080c301434f85620d3c1d04b7989120a5a5b9c48f06a923561d288d505411b9e15782ad082e1b9a568c1cb20bd267e1698ad0889f033c22744a986f612a24b4c99f12d1081e145820696df16d462849fd89ba27f2590c4dd1641254e2e3895285d313cc174461189e618422fcc4f70bf12da629e8fb896bf172c2a284e3015d1a46354869096bb2b6c0904b5589c6415a5a9c2d7023a1bd2013c9a1004e003a5a8c16d14812d3e1bd841905f52d360db808500dd2d2e27a813102192d2609d80f2962714e47a349fd8b9227f2586cb0d16252d1e354904096273eb47d182b9162603ea5a2c5411d492cfe27c8280967b13c481d4b3985a2045c034490f8252243a59bc4170c812cae29881a70b592c8e2a08df29643172432986008d0714ec34144538b92114a58cc6a90aed2c5e35f86808b1713543548a7b0d26162c13e87fa9627044485c4b1183fe07a2136c26d0da92c3e2e59038814714fc0514b0d8b3a1662585c5cb08212bf60ad857a95671aa45598a7a95f71aa43044af995c240ac1494af583aa1bb2579c11101f92bbe2a3895695db150429f8f7095d7352c2a18d5695d3150429f8e6e95cf06dc4a1860695cb0bac6734ae38bc603d2505c5c10b8e3b5a502ce8d0b7e2a6a39dc73b01c119367fd864c8a6b0ce450243a9941618ea1d3c3a9074e14d2051c7d31022028a570c16b13ed065e305819695bf1724329860695bb0ce430247978f2e1d8a56cc6530c752b5621d83108dcb194c07a82e78c0e02c6058860284530b9c2d641978dca1c540938229021a03cc0cb826313ba0a4a561c37512a12aee6e585b71b8d2ae64ee8014900b15244024ab38d222aae13086d49553182430085138412144a553c53d063a2f9254fc2cd05892a6e73b85bd1cf12a6678685b51e152a566e485bd1b952a4e76085bd1d7d2a3e7218a8b8b7a3912531c53d1f95297e2df8f0294a7134426683fd0c8123d6193816111e9292e0bd803e91f314e447c4a458a821f5a521c31d0a7a207e3c18fdb103e0a7a51ec541068e2f6251ace5d09c6397a50fc5c31df11fce1a387f294171904133849493e727cc27484e51d052826101866093eb0d0c4fa87e691f3167c47c49f989a2133c11a49f39ca2138c72749eb8f560eca4efce6909b6) (ReplayFast.packedGroup 6 0x142c2a6845a98db13346368e2903ce0434615c111185531b608b8c2b9856038a635cc1f1c4a147c7304c69822e319e0ea8a0690f70c9c0b0887a98cb0b5c6284c6389a2298e1d1839f085a0e94531489b85a6275462587870e7e132c7e2889a98c3192462c46178bda17bc30b86710369317e2e285bb1ee931761a186a698b717142dd8f8e98b30b5c08e8c5581c6314e52d850e982b13443c18c1498a3075425f4c4f8a7a13441fa8c4f0a0d1d4e26884cd0ea5281e50380e2989f0c741d283a3189b10b47e44c4b89a21e3c3c182bb18930f5484f82a0872b0e7c2168394988f0d0c1394c45885a3faa621c28505160732620c34104e530a608e8c28922b14f43e68fc5122930f629e831d103530e618e8aae986f0d1c6ee4c3386822e9c3974915899a0c7448a84c298630ff40f38081048e1902612c32702c23092617c5870a19009e08e86fd1fea009a614c0e318521cda615cff5143130a608e82d501c61ce47d687d50572309e2c2850c8d4f132c3c784d10d4d147e26883f50a3e141a611c5c50b763cfa60fc3f303b530761a1811a898f0c842634a7d8b761cda43ec7cb0bd919fe0b08a7c86cf17142e08f4084a321f433f836704a213a402e83f307ea192c7238e53085a1704609ce491f76365a43ecc130cfe0d9c12883d500ba307418e8abf07e60fd4730864b0b8221f260ec36704a20fcc609867f07aa017472b84131a952afe1688abf1109306629e84d11fb9305e2658fc5182b3f6c5b44c1389ba13a402e8e4d0cfe0d9c12884dd00ba192c1fa842d1cfe170459d8e6697cb4314036467f89ba138c02e8e7b06ce09441f9825109c60f542eb805d1cba27cc16882bb0f0e3f144428e690cd30c7c6a845f785aa30821b3c4e300c201741b38e7288270b4455f896086cf017403083671a99101e16b811d0ab219a21b3c06100ba13a4725832704a20f5426685391cca36745268e5907fa207c73b85c1099500d607d8035001d094655e84e300c2094402e8e7284a32af4274806100ba14e47258abd00c20174128831d1cc9094655e806100ba0d9c72c82511cc90d9e55e84dd00c201741b382d11ce10d9e55e836700c201747324367853e1dfc3cf89c484a313345f241db89a217dc1d140a98462096c10f404d809a2f441208070804719fc01180a8823f07b407c81da819b033422c8406800f0d9c0038505023d04fe105813e8113094424180c0800b00140f78413011130460cd8056981f12241aa4c0d8b86171c7224c0b89922932604c5b90b8e3422601c21d05252af62e68abc890b08bc24249c1819611744e083048de7069c29386f2901b148c4064bff85e2410a5fec3f3073927ae24680c4887b120c21e498b8852083c32e46a38dbe262a124c6a313d620ba024c3750a52092432f85c9009218225f8c5d107da0e8a5efc23104ba0a4a0aac5c302a9218e2e188628e7715040b083210b3e1cea3eec06100be38e22b0c59f0a72306c2b087d90fb92f6e27d810b021a1b145e1884b84c6212a5eac06100be39025e4c5bf0ef641925e3c34b02f62ea25ddccfd05a233fa5dac2d505ae3b725d8c1171a092e3e249807a928325040724b8980c23d0a5c0cbdb01892de618e85b915992db617585f896c73b9418f8efe96b30f1c0044b4789f609dc1b78489052d2be6046806b047a2e7a56bc48908be0eec14b832d17752ae6279907507e60ec44794a9b8a7e2b5a502c53f068e2e0418940b98b3e02e44f049f9811a01f24f2c36d05da0ab24ebc48f055a0db437348f3873e23cc1d149c98b9a24ce1e28008925b174c208489f85d60072446ca050b862a6a439c283040a2e7a433c49706e6031413e805690c710d45ec485b9c960da60308e34861316e43f387870f1a3eb47e287a513c20a8c1848368909f2f641ea842d07390026004839e909b404407d434f82322762004c009069d212e0048ab88dcf0024373484780122fc2421c00910b51fc60048af8818f00240634173801205ca395c00913910afe00482be802b002400a43b180120ec21abc00906ad0cb6004832c8e130024837429780120a5a149c009052519861d58fc88c27023437045f780121334165848906de0e7c42686128a3f13340f3810d0c82147c10685f7084219820b8c171034e2f0a341c4c90e550b0600482e507e60b1416484cd09aa0b041578fa708660db41dd8b788c171c244eb42c1899a0b0415645e58a76132a262c4e5055d13061a08ab6897716dc34144b389c62d1a1cac3a51f910d462f280f4864b05ec43342878b9e190213fc16d178d035e27b8aee81ab14f43f840d382f6036a068c11501c5025e2e6839e801300245c780091762025c2168009188612cc06884bb01aa11142a0828700f9025e0048bd5012e21cc496409781aa034400480d3183e2ec403d81e717aa310c25984c5187a2db41a88343012e010c5b18bfd13ca09fa069c00917aa310c25980d1098a035407b8325187a2ec41a88343012e010c5b1807b00fa073c1ea889e812f035c06880d31086213c04b888c85231e344088a80851b25f44d58037124d0a1e1ea800910e627d461e400980122d64439805d17bd09fe06b80d500350026004839516b1052e2a481531fdd00265ac828d01a20a1c13f80d50012087c62b83f502960a440f4807a85232d6462b83f50ba6152425984bb04fe)) (q (ReplayFast.packedGroup 6 0x23423283a5077a011408882f880cb16ec26d813d039a147c188825109a2133402e83af1056262c1cf83a500ca019c02282a11282291c47281110f0a1e040c586dd03f2032c115810d0eba1f6c0e780730bde06d449b845d049602b21d7c3af074a15b64b4839e875f0a843be8fad05760f541d189dd00f9073609e831104a21334030805d1cea38542dd81bb039a39642b6867309b639c41688c29075e339a339ce15053239cc27789d105a6184c673456d859a31c41668e750532133417e83af811a0ebc03d810f0ebe1ea21d7ce711cb20a640f38e770c920ebc0888c54875f023417c8c6d095a2e044fc41cd9c2a39d426681cd0222043408581e71cee15b416689d11ce6136c738811d0c92339c46a83ae8adb044426682c7059201dc111801f19ce047473884db170e14ca0e6ce151cea038c39e8ff50fb6073416685f91cee286473984db1ce2113416b83a5075e339a0e6ce1501c61ce437f8045074a0ebc0e68ce6827b0944030805d0ada39d470a8e29037619cc1d2813d1cb20d7407187390dfe3e8c1d78ce70ea60b340e6c011010a07323a9c06100ba17e407e81d51ced0736037806d0472073413d81fd00f6020424980c4875f0234037806d0472073413d81fd0f5201ec1fc80c486bb045c08a875315ca39c209ec31100c2094402e856d1cea38547148673075e0eb41d281bb17d62f9c09e835d022e39c4638c4db1ce627466128d4c86bb0c4403080e30e721cfc7d68fa30f0603f40ea835c8ea7044408a872b9666339a09ec2cd02790d7615d82b9053e11ec1ae87c0827b0b441698e7119ce023400f806f00da04f4638467380c2094402e8e75037616ec188872b01c6011439c82cd1f4603f40ea8e770bf2396416886728e57045c339ce7109b60164739456d86220a6402e8c1f0e5613fc2b68e0b1c220b44625874b100e19cc1d283bd0ea603f45bb81111542336a3a9c05d04a2386c2dd81cf035a07542f687531c3919ce188805d183e384412882d11896204c70d84d1073e141c1ea86731c3915b612883110e56017426889d105a2312c39f87df0ada0e7c23283d505761e1c7e282a118ee045c59c8c7d835a038a63bce2f0be233722b6c31113a2017412882d118961d2c39f84ff183e0a641d283bd0ada38bc2dd81bb1852038c66e8c1182222a8604682f88adb15b40d6835893a301741288c1f1cbe38942dd81bb022e31a40718e610e721cf42838fa30fb60e9407e85ed133f073c3a9c6470ea51cde2dd8c191cad1cae5508c1107ea0fbc1ea873709b60c4412884d100ba267c0468465074a0f0c395811118fa0c44128805d18ee038c0d881bb1d06165c4e84c7780ba1ce47fa8fa301fa06cc0ea87cd1d0a14f47364aa198220fd439b84db0622094402e8e1915423064709499f983e017463f899f1cba338c6a48e61022a05840ea90d4933f0c44128805d18ee33b44cf8e8898ef01741888c8104a213442dd81bb18ee226c8044c8199d63a144cfc1d5133d226e2168b3b1136339263fcc1f0622094402e8e2f1c5a337471285bb0376226a609c3271599304626883a30e6e136c188805d1822304c70c8c631c25304e268839f074a0c44128805d182631f67178e2d0b76153a609cc1f0622094402e8c13036e06c40dd8e831cbe31d467684cb05a604545d04c1389a20e7c1d28c1f0622094402e8c771cbe304c72e4c778aae33ac633cced182716ec02c4737983e0c4412884d100ba39f470b8e2b1cb606ec39b83a3073e0e942ab8ce91823023452ac9f913bb12345c04737983e017472d82511cfa06ec188829907aa0f9c1fa8e7f03aa267c674808d05f20444503431184a21344266806100ba0c4439b84df09da39f470b8e7103760f1c1cf850708ca39fc67489691c5625b608a8c6692d320ac037806d13ba31c239bc31104a201747288e4d0b76136c2708e4f1c1e31dc0dd873701ca05846a3431184a2018402e84ff062225b44b4854b0b76153460f8c1109de391c63b84cb13c21e3c3758c1307aa0fd415d8e53059a0b545408ce103aa023452a8e2298270174030831112d216ec4b6854d1822307c72384d1074610b46094c778a7a3922608cc1f0b76017412884d109da0f1c708839f08ca0f5466d82d505763eb44f0853d1c25153672584ed1c290c4602e806104a20c444f985bb0376153472584e51ce515364f98c1f0a9a391c6088c2919c1304660f80d909fe13440468465074a0ef417c811101c61ce439e8fa30fb611342f68e530c8e147c3a990791c450be600f801906fa0be2232c08d07420e7c037806d07de08e423281cd040a1caa2a6c4d109ca304407183c70e723fd41cf85070faa1bac3e683d51d0a142c2c18b6e8623036402e806104a213fc268854b09de153473a901d078e307c216839f0a0e397c1ea8e890b8231d4265878f1fb60aec16682ab062a0c447354c758a7a39aa2a6c4ff04a203642a584ef00ba01842dd81bb0a9a3044071845b1fea1f3429e8bfb1cd9304606c84ff09a21334088811d022e304408681dd078e0e7c41588cb919601ba638c239039931b60e783d500ee2a0400f8813059a3082608ccdd203a0f1c046806f00da08e43c4454d89fe03642a584ef18da39dc22d8111023a339c2a681171c51153604684cd0216007c00c82ef1821116e07187390e7a3fd43ea87db0f9a) (q (ReplayFast.packedGroup 6 0x125c0a3808f00f90afe02e806101be392c03280f301ea067c1818e59016a218467382b107a239d415682cd02ee3144714866703c21fc205ac05d00c2019406f8e4b060639640bb84ff016a0e9415283d10bf239d473b83af0c920d7470a82390c26339c238850b0bda06dc07980f500d6067c04781470b1e09c41b682be8a170f4473a88030fb61f543e985870a15184e152808d10020086010837900ad0d7602e806103761134404874101c604441ae8e290b0713ec08540b580ba018403280df1c960c0c72c82af149e2f7416682df19ce02d473a85bb0b0611bc14b83f9047238540dd88a5010a02042c2c06f03fa232a11cc64f08de08e407a458380e201b40db8085114a385423880110dfe1c044f087df185d11c6088811917b638a205ac06100ba019406f8e4b060639645ee8ce7055e0b3405a807100da06dc0e58085114a385205ac05d00c211bc3278a411c2a11c40e480b488e3018402e806501be392c1818e5917ba339c08e82af059a01bc04280110e021f7c2878647031e090612084708607017403083031b3912e625a809117c90c0e02e8061060612e473283430a9f150445744b982ee017403085c11cee013c0bd8e2886ff14e44f08fad17d10c0e030805d01be392c032831505620f4473a85bb055a0b34125cc331cc908e611c80b481bf018402e80651cca092c72c830301be39dc2e0837f115e1f344f083391f8a3e8c14f82cd0b1e38a41e1caf51b390dfe030805d0623150473242f985f20b2206fc0df09ee150c1408e788607017403081f91cc90be64fc807d01220c0a128c1e7009e42f4041424b80c2017462081f9863e35320a5c3410571037e2fc8be10c0901ce25c88de80cb018402e825106220194270807301be39d473885bb0296396448a8e64829730f473240df8622307c03284e100ba037c056807304a2052c0fc8e6b0b761d620fcc0730622094402e8c4f075e30620a5cc4b182a395a06fc0df0b8218340328c1f00e61384188829909a201740a583d51832352c73384131cad052e1cf87a913f2052c1328127026e07a206fc06500e61384188805d01be39fc6278e6681bf0c440328c1f09c20a6426880df02220736550863702970ef455040df8622017403980df183e39846278e5681bf01cc18882d118961f7c60d407380ca138426884cf099a27bc188829900c201747398e7b183e39741688c4b0e961f7c0398e8507ea141c28f83bd1c5a037c67587a9154204f60e78af281bf04645bb899f0a1d01ce02e806104a2134426784cd00ca27bc2708e7b1d0616ec1888e73183e39741688c4b0996204c3ef86490a1e142408881f9039e07540868e2c80cb1344128813d039a0c4414c806509de092c039812f183e133402e814b07aa0be415083a51196021403b810d0222037c72e8ceb057628dc00840df827a13342688251039a0c4414c806509de092c0a5812f00e60f5417c82a1074a232c03b810d0222021414f805d0a3e0ebc60f831d1cae0aec3c3878f09961bf47fa8c750aa6004406f8cda829704f402e8251039a147c1d78073062213441cf83a505421e0c0a58c6306fd0ebe2e085bb1d110dfe188825100ba132c63a854f1c25052e0398311039a13441cf83a505421e043ed87850eba0be43c18065027a147c12884cd00ba38647418e850b7606ec02285ef0996044434e8617021a042c0a58e8685f301cc03281cd183e0c44128805d05f2397c7088e5d037630946a442f98efa3eb403982ba8497023423281310032007c1de83c306fa062c1f7829680e70944188829900ca13bc09e82cd0c26073426882f9073e0e940328c1f0622094402e807304960dfc18881cd18c6307c02e8e5685f301940e68c1f06220944268805d05f20e84232842d00e60ebc72f85bb1676395a1d7c05d04a20c440e68c1f09a20be4232824b00ca01cc1d083d505a6336c67685bb11350be6128813d06220a6403284ef039a0b3460f84cd00ba0e9417c810d00ee007c03983af0e6e397a1d7c31104a201741698ced19ca16ec60c42f9822204c4039824b05f20dfe1698c6719b50be670888b5064e3522125c24b05a6397c0dd8e108497336c0dd8cec845724a40f0826900f501ce72e82d319d501960e68c1f06220944268805d09b601940db8073059a02b4046846515f201ac00d83bd0786062c1f78b9f052e09041bf83790af901ce03281b1035a136c09e81cd0a3e307c188825100ba01cc70d8e171c2238743248c4b09961f7c409850903f3160c311407380ca06c426d854b039a307c188829904a2134402e81bb146a263462584cb0fbe01cc676808d08ca0e941de866f05f204446134073823a1434039839f074a1614337407387aa0aec55f8787004e354a032c4db0a9604f40e6851f183e0c4412884d100ba019470d8a35131a3a2416885c100e630a4676406589b604f40e6851f183e0c4426884cd00ba16ec0328e171c223874168864918961f7c40388130a1e17b408883a5021a0e7c0e78a0280cb16ec26d81cd183e0c4412884d100ba019416680ad011a119400f801b074a0ef41e18111116a038c18a873d0fb617bc34e818b07de0a5c1bf857d0e462be20c5c08d14aa0e8a056c0ad05a2419a056ca6b1cb5019626d81cd183e04f407b831105320944268805d00e60bf40328c6b1cb6318467140738532) (ReplayFast.packedGroup 6 0x138c354857906ee0cba41bc34b153907de590883703ed0a1e610833a837f14e40df404785ea403c5a4813b008d078e2fc83fd09e6079c0278757010614a4134828683bf078c0ef82928d1316f458b43238d120c8a56bc2cd05392b3e2e883a294d7072c0384a5585aa2e9c19d4a5185a2306a24ac54704fe1bcc43242878c0a0ff427b8287092a18fa527c4f305c6137c295842116c91d4e3a988268b330d2c394817b0e8e2bdc2cc494d85c625324f4c08d003500be3828fc5005e0a8c0538a508e4b05844f441f383e60ecc39287b092ff1b24527865e8007061c00190a688fb2e0403e425788f611f44d6420f8852083c32f425384ae094c127897e82f316ec0dd8178949f0a2c2d7456788da159c35c425984b21b1a523cfcf061928de2e9839e946b1e747d68bb89447172c2718afa943b045c5034a1b8b861f32348c5cb0a8a1a424a0c60507fa13dc2e88507183e3e9c56b89409433072c5208ad1143a181a501c4df16b11f2e1df8296831b16d43e5844c8047063401149c989d227224f2c5cf167a136427b830093bb1d641a58a2293a313444cfc2d1131b3124556494d89be0b2416389e509be161a4a0c98f1572237a49bc5d316b1245627483c5055d23de1ea87a891cb0e941ce48d58a7a27d2452c773055d218e2a188629137295c4eb82c688cf119c14b43d388d60f4a43bcce5063a33aa425c4d509a20434079810b020a03c2421c54119e917962db85e4905710ec59d4809890e1122401c53d1871200616890648f931dd47c285bd1f051dd62e185bf1f1d1d4e59682bc8e6f0d0c50d82b08c87150432146e789ee0fc4367c3a30d3b0e7c33fc2cb06de122422f898f052d19ce2de8c34810f07bc04346378462210a1eec7750f660f72311c48906da0a5a30bc6cf091612441ce45ed884a1972114c4f30a6208a42964587891e1b9a25cc4df0c22403c4308275082e119c24789e5052d11c6270903488b7108459b445189e22b621f4c34305710c46193866c860716d432490d285c30d1c2a0831f061d0afe2a187c8820b041442542ad89f60432144c1d516ed092e2e085bb1f0508e6105814684570dd418040df836606c450340bf822e02d64f087cd1f463fd463e80fc8017010c0054039863e21da010c0210972018402e84ff01be392c01c802100ca0abc1588e6506ea0b3405a846f065601c40368e7303960214046853d1cea339c18085bb08e225344f040b580c2017427f80df1c9600e40108065055e0ac47328375059a2f94042808d19ce0c042388239002201c438081cb1cea16ec3974021816a008402e806101be392c6738e5905aa0f4473a85bb049502d6030805d0042339c06f8e4b07a239d42dd8039016a019423880bf055a0b3416f884707f208ac24b807d010a0c4415f422b80ba018430282771cee314471440bf854a08ac1fc83030b1e02fa115c271017f0b8471440218072017403080df1c9601940108e590c262182010c05d00c2037c72580b500420bbc4238d9d06960b34159895d057202dc3c689f910220fa2010c05d00c200e406f8e4b011a01941568021003500e605a805d00c2037c7258e15017e39641158289028a39d42dd81bb1852339c04689f9003e006c6ce80b7022201040718acf00710a26115806100ba385405f8e59016a13fc1668289095e12b418089f9016e36741a5895c86bb0a945f2428980ba018406f8e4b1c2a02fc1ae8451045602d4032845b1cee161c1d283d1108e39d4177844d19ce202408e82888b0f0ac4036850b88de4312228c05d00c211421aec2cd00ba018403280df1c9613fc0428091011a0c046738375114a0ac40dd835c88b701740308e1501be392c04081e71c52045c3f087431fea038c228c1b7037601bc1aec3d11ce908ae030805d1c2a02fc72c80b501be392c27f83d506ba0b3420c82bb0f1a1e4440886f10fc238a41f483ff03ce13e4415822b018a01ea1f4c41907aa13fc25584af07f60c0473b808d171e073c5408e7507a22f921aec3d500c2017405f8e5901be392c03282ad028a0abc73a83a50b7606ec1ae86e707f6124c73b844d10063eb437582bb15020b540e78ce707af023403d435d865239946a68e730a7a19fa05fc05d00c2019406f8e4b017e181473b85c107ae0fa41fc835d055a05142c786e71cea38a419481bb022e116c739435d859a0b9416f8ce7108e0a5c158846f06ba01b21ebc06100ba02fc3028e770b8202d406f8e4b058a09dc1728e2911ee0b861888f9c817f017403080df1c96019417083f9017d0b8618182cd05be211c15882e1052e11bc172806d19ce0d760428091114a0a5c0db846f00e10c0e15682af06da211a15fcf9d13c238a437f8271059a004205fc33900ba018405a84971b3a39944fc807d010615046738085057e39dc2e080db017e28f4457870f15ee114401f859b04b20f5a15fc11d016a017403085f903ce0b3471488a503623e7205ac05d00c2019406f8e4b02ee0c0c72c80b5055a0ac443082cd05be0e941e88ce7108e39d41fc82bf1c2a06ec1ae88a51cee0214302849700f90afe02e806100ca037c72583031cb202d415882ad05be211c1fc82bf00ce071403e8081092e030c302827703d10afe02e806100ca037c72583031cb202d415882ad05be211c1fc886102ee13fc07980f5033e0afc73b8605009e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1c6c3fb81c9113a28e400188b88327103c20588b2800f2b145928a77112e001c51540cd8196175c22c8221032603343fe86f90766102c118c58d142508864b78ad3113a28e45a182550066102c36c843c82d3152c22e8305105220bc41883630f561fdc0b481c9032a0ecc24e840b110628444d4894e832b2c044af8a75032a22520b4c25f02d20a4a10ac9910bae06f60de8215023e244c2c688e0842b098448288fb0b1a23720dec82910620d8c3fb81bd0393064c2d241bd91fe239c4648845032b00cc0444183830612bc354854509c615dc2e580371642030457d8ab283071aa42a284e30aee172c30080371642030426c851720860cba08fcac114e2289444880071629033e34c848b0d2503361b085a48193138c28c8b0e80ff0db431187090d2100162e584e30d52180401b8657164213fc2a285771446004c11b82090a96175c331807f09b213d428b80630182033c3498691002a193c011835b06f2032403a825f0526060c002811f1366274c4cc898911ae22b436c840b03de26ac24080cc823f098424288d2800b20bc418871f0fee16944cb88ab10ba00144c340cf89fe152c331875101f2124414b835b06f2193c064c0c90936033c3fa82c30d4226ac2418926819f033c24188590f9e269a067c9250f7a246a064c0c911a2264c42c89a7134626ac22e840b089d032606780c90429033e067897a8193032413082591052102c1b1891d12f226a442b407f806e172c27186a90c02151403f851709b101fe2e586a9144615142718601041215dc009854b0bae198c03f819506b60de408f80f9019207244d28921132a26bc4de8483037907260e4847b08fe247a0e4c1c9076e26ac10ac9cb0b1a25f20e4c97b1346033e2c689b0819303240678848823f06541ad803709c601fc2e586a9144615143008209164224d403185770026152c2eb86630d26005432782530392095c146811f0db6085430f88cf13060ed44c24215893e26d20e4c9a5137e16244dc41bd881609620cac03709c6051435485450aee2c84060832e823f274c30f8988818315142e5823080ff00dc354854509c615dc2e58751073e0852031cfef04b607a200ac25d002900de35484e31446172c3008209006e197c1078513095a018c13686d504ce01fa031c5cb1446138c35486010412004c2a280370a261a4c107823702d2018a01bc6a90a8a138c2bb8a23002608dc2e586010412100414986cb0d22118401b8507088900de51185cb09c61aa430082090026151422985770caa1004845823705261b2c349864f0d221184311825f17be18dc122860d0a96175c3318473090e0a3420d8195037a100c0e480cb08b2047c0608975147e2d0c01b86df06c210f2060c6d90d8e20f441f87b50e6608841f0833d06c203044b7411f94e22c6c51286c71082047a0dec40304c220a40de83630eca1ecc36384a108ae0324060825907c2047c19e8a2688af1b6c466897108ae2562250c6db14e623a422b8a84832b08dc1048293048a175c0ca8261105206f41b186c7161225945188037018106565178b310b262c1a003c195000d106e11b82090526091420d81ed09421b1c4838a2d16522c9c117811f0ece032c35144a1907620f41618767023e23741828a2a883729e44ff859314d10a3620d849f0d8e20ec41f82c30e6609844c48927051a02244d5449f937e274c4d689cd11b2100c36d845786c2270220dc9b512f6164c4d1440182d2004a1dbc40304b10ed620589c084c3115c35042598db6115c3df82c30d4108c62558461156503e61358014800f07b407c8006842b1a44230848d0889008e2308487052d004e2a284e30d5215e42e586010026144420840138966008c34884610026151427186a90af20ddc14b848d033a172c3008a230412197c31786310105072648089190b262382009c4b300461a440098383095a1184222419d8a8a2d52011c4b30a8a138c354857906ee172c3008a230046118424582970cae195410a84d8804712cc2a284e30d5215e41bb82090b9629ec1188261052616a40118ae48027151427185cb00261362011c4ad12fd004e2e584e30d5218042a285790a22004c1ea84b306ee008c214820f0c5218c43488461052e123404140239446172c27186a90c0215142bc8511096608240ce80230d2106762308be480c70a4c31b825f00fd008e314865f095a2aca009c54509c61aa42bc85cb0c02288c10481c9033a1004009869114f6098414985a915b2197a009c19d093e12742008a230966151427186a90af20ddc2e586010412152c2eb866308c20a5c245848d090e004c58e895b163e1a8426c88290a2206f432f860d04b1004e1bb840108c20a5c24384a5093e175c331840b081e004c350882f0f560edc14c832e8027082456489f1116e20344f280630026000448480231131067651181c90966151427186a90af20ddc2e586010412152c2eb8663083611cc54e8299028a2034291860d0d921a44246848709121e242d7819d0942128c1da87a70df206f441986a112c6096459844a394522bfc2c98b1e8943128c250858b163a2704481441b8966151427186a90af20ddc2e5860115e6118414b841b15f70e7c222458b88b2115c48442158a8a08542c54af38a8a138c35485cb0c021a44572ca7b04c21b5456cc62909b12a7625584b30a8a) (ReplayFast.packedGroup 6 0x18ee31d8a090c8919961fe80828cc701341ce465f87e6195e1e38773056112261e388a488c319441e384610912416a32ac2130d7208ec5194651878e0e72219c4170f9508d627485cd1552118c0b14029809608d482182af0556050c26884330b1e0db4014423585ca08d45ee82ab0052134421942df85be0aba104c209168108d616f8bdd055613341b68bcc802b08d400a8c788c9f0bbc14b463785c62452318c4f3180d18be35f8eea8c5713cc49646298c92314a311c32905de1c82307c31502a9182627689368c0713b45ac45fd82da28ca2fac4e5126d0d5e2e9829706ae2e322f3c50707ea0e946268ace8bbb28d44e243dd8f460f721cac3f1072a089a2d4c5d116b10a3627d839f051a0e8a2d2c4f9044e0fc4146839e8b270b940a24453822a114a2c6cd0d0a76341a14ec5c70539162e08c850c8b0f0184706457d8a4615e6770852b80be38d2291c06120a9048e09181250525144e0218bc68a230c0c47682488937172c35686028907307c1f99075151a23ca22cc3db0fcd113629c8aec87a716d43e442918ab21d0a05cc5bd0d7e02e20cdc0651ad601940cd84cd09a2133c4f78d5884af0a44556419b80ca066c27182571ad90eb61d2812084af11340cd83ad0906019427284e309fe13446b085110936330422c82571ab6045c1e9449b89ca3584288811d09ca3584090877d1f46138c27f84d104ae126c83c8d5a8a2313441d283ab0bea359a226c19b09ca138c1d6848300ca35bc2268c1f1acd11366b08d6d07561274660844d0f06144c5cb444d9ada35841d5849d1982201c22681b70706144228bc2cd16650f4e04683d3036e0114289c2cd0979144604683d2897b2ccc26682c7017627a2259c5bd0a861f5a24ec11d13b1120e1d684830939127e12c89e714fd120e03284831ada12f425984a3093e01946b382d109a213345d1877d1f5a1f546b7875703ce044428786471f86190225ec0651ac512ce0328d63093a128c032848305a235b46b384ab875618aa251c065090635b425184ab00ca35ba255c19b09b6127414c806509a20eb43248d6305a2312c3ef850f022204740e68cc0894b047416a866514fd128e28f849e894302345cf449f875a01946ad8065093a120c08b8d6d1ac60b4424f87390efa038c5d182a11ace179c33289d0893f3e8c07d87d51f5a0b4415c858d0a19127624e80651ac1127603284e51ad50f4e26683d2818b02344f4801f034a050413d80c487a701bc035898f07a5126e371824714a5125616685f889230a641f38aa0890b0f5455e448389c6066e0328d6a8033007c00c819b0f2912062e883a309e2009223fc34306a511ce1e3873688bf0f5421689f488bb17043e6445987e2076a1d6c0650759115e1698b96875b35ac26d8d68859f0eb416782a0883b02dc1eb43dd8f0a2da2011c41d00450ad623d82b5080a0f72229c32702c2182c506445185ae1bd2227c6490b6a1c5a21ec4fb042910e61e8806e886f1abc2bc4219821a043c08881770431108610589e2817314e405c441b88363c3c21d8efa883710dc21c8f04853b16e42e18f2084330864488829c880305ec47c43ff868e08621f0c43714790ede0bd8218876b05fc14941df83be031a1cdc1190e510df6098818702fa02343ff41f7863a3ed414f83a5059a07da012c653037a1904133802486f706ec12c43618c06182421090c886a319243a28a80867b0ff430289f9011a125c5c0430982f61fca0b2c2d502321f540b24305822a281a17fc36d0b0e123c30742c383ce020a146c45f131e2d1a136c65309ba13c40ba82618a620dec17d425d85a22e4485082ba84b30474071404d88c6013212bc4f91861094e1d5830884972e9400142498b6a21b2122c5411fa507ce20781f282ab150c0aa4237976a2eea118c4ed06a1060e2a281828197032c5194013895e004a117c19f2115088629f8688842b0b9444d41ed8a7a1a12043c409010d07262dc8774837b172422841a38b82316a0cac5c70495064e2a388648323137456f418789ea19420c1c5cb1565028e2de80a282d322843f8411f8ca6172426e860104762b7a07cc641092218f2066c5dd0b05032e5e1834903f617f4379857c819312540fd40c189e6253202ac37d00a902260b08bca80ff09a4131807a806f2cac2954033979e15ea009c4bd03ca0ffa003c9e701c100167fe83588007004c00184e3144608dc2e586a90c0208240d182930a8a136428885af097a197c365821d0d25000e51180130b96138c3548601041215142a585d70cc615dc01b84ff1642195c060807f0192001426c8b9b09ea145c03180030d321a4c067875101f21fec14b903f048a0d6c0c182ff0706193c0de800708b2032c08f80cd07661e9c3d683630fee07244b78a83011200cc44e40cd881608c456940cb88b2032c066822f060a07b41248829093a102c1b1886f127626a44fd40cd8db608bc1828831106a1fdc1cd81c9030e06444344075891a1de2003c007060a20a441883630fee07240ca401589222aaa001c5cb006e1aa459085450306000c34884911565000e0c185cb09c61aa43008a230412004c11b85450aee00dc32b8b21018201fc00a903f09b213d403185171736032400284ff0a96175c3318023090e1a3c327835b07fe0e0c10a8169023e001c22c80cd00ea064c1d987b10f5a)) (q (ReplayFast.packedGroup 6 0x93412b8e668213048473582991cda01dc00480ab07aa02bc72b8ce505a6275484d878d074a204454082091cce1384084412180ee39942e684eb024224cc724412180ee02ac090812d824e2b42090c29900ee13ac73285cd015e395c736800901560f5467289d50f0e1e347e288111c72170431286470212399c09083a50396181a084c4f5025214b45a7836480ef39941fa8077015639940848e49025a38e40328b59078e13544b4412d8e5a042673680771cce00241ea80af1cae042412b8e6a821304240888174821339b41ea8e1300ee399c0848ce5015e395c73283c9025a221a0bace6d07aa384c03b8e670212339473280af00ee1242096c1b720f504260578e571cca12943248e6b0b9a101a03bce6507ea02ac1be8e1302123994672807702ea04b47248a03072e1612096c1751cd638e40dd8e6d0b8202bc72b812d015505d60578e571cda38e405584f507aa39942e684dd09b214dc3bc81da8213399413880ab09ea29b40ba8e49015e395c0848e6b1c7206ec1ea87731cc905d60578e57021239ac71c81bb0b7602ac5a58ce5025b13d427f800907aa39942a989d50ef2174c3c68e6f0eb620440da86790c4d042673285cd09ba1e545ac8e48801302ac0e780090212049c36b814d020d04260048e3901560f540578e571cca33940848e6b0b7604b47338a7f05aa1e1c3c68fad0f1e1f1440889e10a6e05d473685d109f227bc3da41758b7619245b790d70a1104b60e7890e821302bc6728009039e02ac73285cd09d604b427c83e5102a14dc0848e6702ea39241e28f970456012a0bac0af1cae02ac71c83d51522171459f8e6e821313e4094810906d6194c13681a1095205d2096c009039e38e40558e651cda17041f7890f025a2724724412d87aa02bc72b8e6714fe1e1c7e284eb1cca2a4409083a50a621ed2004ce6507ea060c72480af1cae0f5470981cf1c721eb473581bb0f62399c24f8ce50b763994736864907de04b426684d500120e94219887d0c461ed629c8e68825b02bc72b83d51c2638e473581bb093e339473280ab025a0f1c04688ca8f670f1c23247b19c26060c72480ab015e395c27a87ad1cd6073c71c81bb07aa399408681110ee7038c39c8fad0ee60aea3d6c1830e5b39241f5c9c91cc9060e7098e3907aa02bc72b8e6505321cb473382d107d639b40c18e6b03760f9c24f8ce518221eae84c8a5b01c5060e73283ef1c7201940578e5707aa399c7328e6d1c7217043d58e690a620e940e1858103062ba2298c5cd15520e8400185308f5702bc72b89dd1b351e9e08684d9022214dc154440785a21294203849f2136191c73481b7074a138c303472d9c26073c71c80ab07aa02bc72b84f5169633943ca8e6b0376073c4ea87871fea1cb23cac0ab1696339427a8e3907aa02bc72b8e650b9a137426c853704e21de62e088748aa702bc72b82d30b6a27543c38fad1fea3f144f080e5053e14dc2a989df09b11dce1668fcc87830f1c80740ab9cca09c471383d51c72075405542099316082403740ab815e395c0558d9a844f0f0411343eb87ea3992138c3f51cd9089e17b829683b7280c72440af9cca1dcc73382271c920fac27d87a704e2295c22581db059a38e473587951c262f6c08880af06061de2057c537015e174c574479599ca0dec08e87390faa42643ca43eb844e392473283eb0d9f133420fc4d516b10fae7328773044e392471383f31cce295c672844b1cd638e43ca83e398a20b3424442df87e20fac1f184e9078a08d416f8296844f1dcc73282990d9e089c27d87a704e2076c2ed88df096a12b420f894a844f1b3c3b98e671cca389c3d3822709ee39b455e8e6b1c7231943d5467f96ba2dda113ce67157a39ac16482cd0f5a39b4283867f044d1eb671c860d03aa12fc3d5c74519c91a762e6869d0ec11e9e1f98e648d9f1dcc7338e651c2638e436784fb09ee389c1f98e6d157a39ac0dd8c688d9f38e43b986cf1cc91de62d28e6c8d9f399c70983f30f4e39ac2dd81bb0d9e09dc19c85a5051a1de473647a78d9e173414646cf9c4e0fcc3d385b30d9d1e9e08b8abd1cd606ec07187391fea307c16487d50f9a0b3429b850f09b219242e88e6c868b048456d83448ee738e473287731c2613cc1f98ab907620b2c2e88e6f067239b43d38e27209605dc06d47a79572174473683b11cde16cc0ea8a9b1b351dce73283f31cca18443b98795928239b23b9ce650ee606ec3088ce512da389c3ca84d705191e563088ce5037625b471381db04ee0ce42dd84f317361de62e98e6f0eeb14fc06d88530fad1dce7328e6b0ecf173455c453188c6112200fc01f131614c22d2c5d10b491d9626e8b9a8ea30e942168bfc8e8b307c1f985db0f5227e413281e90e1b0714386473797720d045434733821642fc0ba47178b0e3852384c0651c191bd616888028dbf0d1c26146dd82f62802327c53d0fa50bce179864e8db7171470646d9862a0b34868455b9c3a16d470d446781fa0b442ad436d86da119a018c03106960d1c7a246d580c23772364c34104591b1e6618d11063e346a326c9db0e9506e636e81bb0372193235cc48f052d1abe80880fc8d5b018473b46a39b460d0c73642b586360ad2350c8391d6d1a4621a843b1c751a3e02f8e448d130b5480d8344872b17441ca468589164302065c16d0195) (q (ReplayFast.packedGroup 6 0x1504255c1bb12da339c2e081d508ba27847fa8fa301ca03fc0ad8177013905be25586410c8e18a41b480090b0e19fc0b7872d80c216fc71f853d11ea35120b7c5870cfe067403081171c820eac097834f059a05bc66f467f80c238f2320c6410d1a39da320c6410d1a392a320c4ab0012190436b867f1c5638b429e8e210b8223d46a1467f80121524362867f161e1ba42e08c1f1c751ba660f8e711c7639cc08b81d50a7a28ea371c1d50b8214f400246d79c2a19c63848a8c8c83151433886411c5119c60ce86710a8a19fc362c6c503aa06ec0328a1d151a39c2362ce3b0d1b307c546467f8c8239d233cc0651c8119c62a28e150c83174c60f84d8895712ac320864780c2390a320c0090a3e12ac31283688c53018471046258b7e1504309cbd507562b3418f80611a8912ae2558e770bdf2a340328e428957147c25580088b43019471a45918aa612fe29e8fb0895712fc2a083c30956154c7d845859c5215fe710857180ca2a322a9c5c10b6a3902298c5d316d10f0e31584111c5216cc4f08e3b1f460f0a28fc549180d142e0308e3e897f0ec472544ab876239ca254c115093f075451d4491822a28ea221c3a5000510ce0468af900d601bc8618158885301ec3af808084a318141fe8665092e0942203c1cb14820f4437443fb89f218f407c8755009d0fae3eb87cd13361d043e283a515ce038a1f1c4f90ead028e2c182ad02ee073c06d80a3072f0ce447843658396051400b8438869b026434f831516c217ba1a2c5fd04fe05b429385e2866f13b42e481cb07a2064450c432389d202341e882b10a164052182c2e30bf10bc6278814507a2238c17882ed20c62c8408f846d0ace0a5c19183fb03790a2e27688610c262f72130c26120c909c617281a484cb0f6c16a8a7f04c3168484c422b869605ec426420987b612920ffc13b069a06a444f418393d2060c59941a593d22ccc0b78183834a07fc0a0416f8f520f5c1fc80c4825f2e5c19b909882130f5c43389e8809b13dc1fe86e311be10a432040098fba0022022c2d3095500260228e65009a00240954045809a01147328009012f13e42e8850703ce147c5678645015e1362022c04d008a339404b84ed0b523992057c48b015d025e7138e491cca002404b8abd1cd502be34690c0812f39940268507074a02bc72b82d30ba238e402285bb0cde0a843c184cb0a6e01dc7338591068901de27088ba809b0114732804d012e13b40c18076812f011402680af1cca01dc093824d1096073203bc045009a002402dc7a913f209940f481c515f224fa026c04d00b6389c02280af0012399443583c714b21944244812f0455016e732804d008a339473680091c72112c73583e31cce110c27685c11406296449b84d51cde016c08890a31f462ba44f0405b862a39ac27686c5178607140ad865d013214b42b88e68809b39b46728e49009a01dc7328e67015e395c1698e39008a002455e8e6b012e0e944ec805b022206dc03280f2812f399c0048e65157a39ac022839f146e212c0888ae9060501de4358044809b39246728e6d1c7200247328e2703aa013473380770cfe39ac1d28096809b39240848e6b1c7239b471381d519ca02bc72b82d3009a0e9433782a10efa1e0c7d183990b2203fa026c0451c92042473284e11c4e33940578e5705a638e473685c100120e7c1ce8a37009a135426b8e6f025e05bc08890a30e963e8c3c18ba113c20a7c3bb853b062a15fc734416f89c241640e2865d04c104be25a84ad20b501de0578e5719ca0b5403b84be80b3019426c40459cca002402c8045025717440c540459cca01642e88009073e0e940228e6719ca38e470980091cca2af41e38e6b1c9206ec453404580b2339473285d100120e7c1d2805909e238e473285d11c2600240578e57157a280c7358e4903760b4c2ab80451c4e04443ab40ab8902238c34681bc80b3016472483eb015600240ed8e648157384c71c8e6d00b239241f58e6b037602bc72b8ce50156399c08e825905aa18a2055c0ab1cca016472484df09ea384c0578e571c7239b41f58e6b037624dc73785c11b360d2c3ba40599cda38e40558e13001202bc72b8e65053201640958e6705a2042473581bb0f5604443d481dd154202341de88ca825701641be80aa80b338e47368e1319ca042473581bb00b2318473340598012399470980af1cae39b471c85c119ca02ac0848e6b09ea0b4c0dd8209039e01641d2839f09ae07840978a371cde09c4088812b0202038c149873d1fea1d6c22e81b50a760844734816f02b109c60048e651c2602bc72b8e6d1c72170467280ab021239ac27a82d3037608240e78059074a0e7c268839d03c20a64138898b01220986130852c84e327ac03e4059837602bc72b82d31cca1a1c4cd80590f0a1e04734875d0fb624b40da85ef0ce239ba104c10d0102044404288a283b702343d483c70b0902ae7098e391cda389c05581d5021239ac0dd8009140e0686088817593f202343d4826503d20a2c3ff4121891a27e2084ce6500122af2055cce500ee38e40048e65157a39ac0dd830480ef075471c40099cca0fd403b800901560f540578e571cca39b40908e6b0212392427681751cce2a04409878f14fe33940c1c12710962d620bac07710d602aa084c1211cd639b403b800901560f540578e570212) (ReplayFast.packedGroup 6 0x5bc00482030a2e17cc42286c5052216f425989e10e821bc43ae81f51026135c2e680bf109239f2148ce811d0e1dcc731811705211b1642281cf0d3a001441d45f3839e002436287f90a863a043b98e630e960b442f947f980121b1441f81cf13c212447d18833107212d43bbc4ad0892285a362c6c50a863a0408b8e4509060fcc2e682c91d160b343bb46c5907e073c41a451782de2ba40b7869d001205bc10181cf13c23e8c3fc86c510a603f40888517063a19a2429c4cb1fb61f347e284910012338c43b829f20d24212426cb691cb91b163eb875d0e8227847d181cf0922151c3a185cd0d8a03f407f811102ee145c18f8d451aa606ec0da45178f9a3f1428b829e90931ff407f46c599c6337c3628ced0ffb06ec0bb81b48ff300240e7849120ea0fcc19c8611045a32fa0d0c3f303411d263d8874389b618d2108c16f0ff2164400487430ffa1a743a488450421210618e90688e9321143a48840908b150c29e8e869083132c7ed883b022e28ec0ea8faf1c7d20ee2658a431cf51ff600487fd107e20ec2a18e631d0239140ea8c69167206ec1ea8abd1d1520fe2d986d7107b138c31a483b8a8e27843eb8fa30e821d740fa81d5017e03fc0bb81b51a9e06ec18f8feb1fda39f241ccc1101f91ff60048ae90ff920d6265881f14760c7c08b8d4e90670d6467447fd8d3a41d419c87fd045a00146a747438012385c70f85bd09661bc4706828919b61d0c708882f85a230ca3fcc16f00121fe440ac88d1cf2150c40a882e906341a46ce482f9cb220a61a0880c902b150c26581f9103d20361168d4c8ff31a745748203100200243fc821193c23e8c108881309ae1734406481389963f6c3e68fc50dd22da46a846c58d8a33c23fcc54709b613642e6854713c23e8c406821195ea1fe20dac1b501ca08440ad81588ff338dc1a187f8901b1f5c3a089e11f46201c6ca81d51b42331c07f81bb02ee03940ad809c900f04548518d94900341d480583f3092e0dbc1aa47fd83aa41d419c87f9845a35123e5c3f30c211ec65b48e188407387c10185bd153636423d6cfa9115d1eae2e686348f2b0b5c12c811d0f1b06dc5d0477987aa09223b9c3591d0107d63ea8e3d1c6e045c0fa47498b66120a3a1c3f30f511cf618e87f9053d1cb61ea82cd050d1b8e4cd83a517f91b5e2da85bd1d151b161a080da8d3b1704545425787e61a72125ca890e8d080e0ea8e0c82df05bc42d864102df095c3238257049605bc00486290b0e080c0e7867f0d8a045c07e874b0e861e3c7fa88010b451b160e7811701fa1d0c3a487c510220d445ea420384061cb433f4257849605bc0e782571c3a38c473b8e7f0ba6045c54680fd0e961e3c3c189d1090639822c2c1bb1c85095e2c2816f04961b5c12b86e30d8a307c3b946e9863e3f42371ca8d0d8b39d436287788c4b174c2c8ce71004238ea12bc0090406095c7148e2d1c562a3460f8e250f1a388212bc2030b962c3c12b85910dc61eb43d88e708b23120c3f986e884af39cc24187ad1cb9080e2a485cb0d52138c1018062849705bc12b83690c8e002412585910a7a16fc2cb89e109960eac7d68a432162397a2c8c5cb0a921d9429e879517f1092e00486250496142a12bc00904ae394c73b851f0762398472183af0f55095e39e800904ae1f2c714455b8b82388212bc16f04ae073c004855b0b22147c3fe8e731cea14f418e85b5073228ec3c18111022a0a7c28b8ce68ffb00240b782570ab6164428f8531951a154c3fb853d0f9a132c7e28fdb0ae214c23fbc0651c7d1fce2e08e3a8b23073c004892d09b639641258e751c7606ec4b68a0719ce04442a083410732007e3c782b9059a007a125c4db125a172c354824b04b6080c0f4455b9c2a0f0e2e9892d1c320f0c2ad8c1915190f0e26e903884af00241d882571ce61524318859084af00242a083c282df00240b782571cc238747188e530fe639fc3fb87fb8c8e39da3fbc1171c861fdc742831d187a156444287430f0a0d643a081af1f291fde2e982d10a8a067426c8e890feb312c0dd873f1f291fce3238e771c861eac1d787f189ba2a323d5ce77125a1fac742425782de002412b8e0b1c461fc43e78e251c4638ac16885d31c42170461e8e2d033a38bc32481bb0f56316408881cd19b91fc63e587cf8c5238a23e5c5d3125a38b429e8e210b82305c22e47bd81c61e060888b3284af1e0412b47b58756165a3cac3db0b7e2efa3c0c00917f213be1ed85bf116112ae18f8d4484af002425582571c9a383c725811709de393c29e87951c6913be2e985450b42136212bc4ab0012095c3c087b509de2a343bc47b5801212ac12b8781161e1b8c3d68e711ce61ec63c68e3a8f5b1d6c08b82d118961cfc3a580e1214607c41a18d948dc7396c72e86e31c6d1e560ea85c114751e362e08c3c8f0306743b987799cb239c473a8e3b022e0b443bbc1bb0f551dce546875f0eb6045c1688c4b0e961f7c85190991c811d7e0328e368eb7019471e45a39cb6397c2d18e368eab075471d42579c2e384416882571c320c748684257833a386c70681d518ca095c47b8cda895712ac39ece4b0c8315c471a44ab80121b5c320851f095614f473985711c7d12ae2a485530f9a132c7e28fdb0a6215c42558e748a6338ec2988e3e8c831b5c4968e3b125a2c2c73a85450012)))) (q (q (ReplayFast.packedGroup 6 0xf54216865084133fdc09741db801238cc2a189150e5a112a0a5c12f09be2a32002c12f001208240028e8d1c3a150c72185c5029602fc73f414b9c86052c35641d787a2418a0a5ce8d0b8a00242a1829b1d1206ec0a583c119dd052e08a82a8813f0b8c7d24005841204bc00483eb000a0e0c04f849315d2052c14881d70b7e27847d1867f022e10d437581db08d201847208303059a0e4a0edc06104e2337a0ebc5bf0cfe045c14889e11f4614bc1448e4106060b3430f414b80122ba414881db03ae16fc14884350fa61e944f08fa3022a428c0a580c11c6d124e004829109d20f4430782b088d3050c6718ced106633a41ed81170c2a2dba1c9c1830925076e3078734829716fc1ed828717560e4a002c3eb041204bc004814b08d21b5c0028e791ce238ec2a180be800b00242308ae90a5e1b5c0ed800509963f6c4f08fad1cb638f403288191b3d076e0e781d51c7a390466f81170606076c1eb82cd07de0312297c6d70a5e15542a181d513c238f40b28e368aab1b5c29785430921118632f83f308c241d2249c3d70f52124c0624469825e08241f5814b00121a742348e791ce238ec2a18117093d11a6104812f07d608d40a5c0090d3a0304234814b1cf238ec2a181d5092228ec673811105ea2cca0a5c69d001215542bd854313c23eb47e682cd05ea052c671457b878233c22aac1151f9a0f1c166852f09661c0c3a08011169a038a297c1151c8a3a2c0ea81bb140d11a634e8009053639e471d85430952339c17a814487d7161c1f543858a5e0e145278c8286a70d041a943eb8412387c0048543025e0fac70b8e0d03aa11a470d8b7f089d11a611a8e14878b139431a4235878a112c0b1823510110fae70a80090412387c2a1812f078e3f348318b65059a0c547088aaf1b210a6e2e68a02841304bc00482210536082473f81170c663a241f58e850a7a11a473b85b90fae1d045068d5488d30fac742853d0c663a242e98e43075e15ec3d98cee87d705bc2e987fa84130a6c110800907d616fc104867f022e018471f853d0fae09863a08a0d1a890826097822105360fac31984690412188c33f811717aa018471b8261059a17ca104c67f17aa19240308e370412337a234c12f09ca088414d83eb0c6608540a1867f022e2f54324806119be35146ca804305fe11a402a885e85ff139439082c905fe0b1a1f5c29b044204bc00485550c4a05bc1f58585207201943d98e3a8b0b154c36290390b0a19c429e89e11f461d5466f81d510651d560b2875e8ce333ac1858e3e8b0b39ec67486711c790fae097822105361554312816f00120fac52b82e5058e275c24180651c750fae31285530d8a120c1f58ce68aab18cc097429b825e155414d87fa8af71f5c3a081150b0a038a2aac12f044200242bd85548d8b3a0c6768e410ce314f4254457b8af6018439a8315018238dc1ed85dc8af7075c03080c11c6e15042df89e11f5a3e8c22c88068aab137c004829b0aaa339c25c87351cb20c542bd8e730a7a2c3c73a83991fb620c22bdc2f5161639d471d81d503761e04503455589be1554739853d161e39d42da8755092115565858e7507d738ec185c1bb12d90b7e21683d504890a6e26f8936844319c438b41d385be112a0b7c4e5205d04be097816f0012388c7298e551c6a12cc3788af51b2d06862a186bf068208842ca8555061504be0d0812f0c8d06d621a8b3a825f0684314816f034204bc1c1888d00120a445fc85430fa61e9421a83db17920e4c14d8154825f06d40b781a10706223400481d30522150c50d8fc5025e187c166829f063a142a097c543086a132c7ed8b7d14361f147e28ff50c3e0b3414f83150cfe045c070850d02b6167409784e307d6135c2bd461f8d8a0b1a097c12f1aa5185630a861f138624ac4db475d863e207a0e9c383111a00241488543086a286c2598ff50de21d743b987cb022a428c71f87b503a51f2e59d8cea8ee70e0c44685430eba12cc3788a1b1fea1d0c2ea85d703a6075e0308cde83a7045424880d11796428c7ce81d303ae08940e0818517ae2f4c824475d84ea1b1619c88628be7023486389e88523018472241b58b0e06860b7800903423a3470e8e311cee150c0da8e61052239fc29a8517817e390a148ce770a860a4474285170a6b17147214517863a150c2658fdb20d2368a148ce311c3a1d0c2d985cd13c21f5c7448e431f5a1d040dd80d101c633bc0888bb907aa05d20dac0091d1a150c71881b51cfe084672185c50fae1d047ca81bb07e62af474441b59d1a06d4718420380ca2e6a0dac0090a862ae42d985cd0fae3a247218741037603443e58cee834305bc00482031c6638a42a185bd036a38ac4f08fad0342389416883e91b2506862de854309663ec471687411c16388410885cd1c5e0dec0dd8cdd0342038a108c0650c6906d61018e2902de38cc00485431c1608440da8e2506763f6c1488e2d063a145a148ce330b7a150c4f087ed09661d743a081cf0a8e1d0c2e686bf068238bc71087fd0b3506d67058e330b7a00242a184b313c21d043ae87ed036a0a4471641b5839e38cc2de85470e8617347178e21037641d429a81b48423080c1088e288a2f41a46c9421182de0842148c0090b7a150c7d842119c6600242a188011c4a0cec7ed8d931a860c7c834420382de00241088815039e) (ReplayFast.packedGroup 6 0x5e43148e291c4638cc2348e250012150c1a08e210b8a3efa0bcc0250c5205e20c4c34110c505e60128e2b1c16388c00481851c66150c0028e290d8a38b40c48e2502f238bc34f8e21037621ec6a141798d8a38b40bc8fad09450626004831d1c66150c1ca4185830a00943144185804a38a42bf80258312009400481b903a206140ed80610af6132c7ed89e11f5a391471b843504b238fc7dd8d9484b313941d441858312074400281850011076e2a1829083a306240128005001207440ed85870b9e05bc03084011c6d076e0c482810cfd07460048005004a0a040c481b90b9e05bc33f85870a82076c2bd87cd1fea27847d1811704b20744741837b19d5096666f839b1b29076e1fe8a56837306240128009037218cc03083f11c8906e601280050b9213a426c853703120a0410a8549078a303433f81b919b6386408c81d195ae17e20dcc9e10faa045c0ed418985020094002860d0012122c2ec8e1517ce39c472c8e3b022e0efc73c850b0a8627843e68f9d14763eb437f87d51fea093c0e781d10312339c3d483d514920e4a0c4c11705aa0964008858b0a1e10540c481b8877f39c408b85cf02de18cc7398e750a7a16ec3e68ff5141a35321ddc5d10a0e0fd41df83bb07460e9c22444019c7e36541a084008bb300945fd800489170a042c8846900090e9e245863a860b0d042ec8c1a85030e9c012800500120a0418280610acf303426f8e451c6e150c4f084cb1f5a3f6c1d4c8191b29075e47181d707a2047c2b38b20874f009426f800500120a040fb8e790a16150c4f084cb1f5a3f6c1828e59067f20646ce428189be0a020fbc4df0b5106163128290804b00940c2836883b717e41d482cd12850616002802503b630340fb80090b0e0a44312867f0a86286c7fa8f95022e038411289e11f4601843f08a3b02aa218c5eb8bd31c6e093c0c281eb062e0cfc1d3858083ef00941b481db004a001400481f70522002421a854300c22f5425586608c4b2b7443141f78522150c26e85c914363f143f181f700c218d471f43f180c2218c1a08e36875318141fe83a8804b076c0028009004a383c7258e550ba2150c1f88e4d022e38d42e28a3b039e141c1fa83a30d0a19122a8c1170e76351a1f8c0091caa150c72586c51c9e38d42e282611c8e3eac3cf812b868203546a3402583b600241f88845004a04ac7388e730a16132c61e8a431cb104ae012800903b60fc400283c10255124e3748c3d1a9d052e0a58e5a84133a042e28e3c82970c742cf83091b3104ae2e88009108a183473d8bf717e6124c18d84831cb9009600481db07e2211400280251c2a39cc18e812b1cb238ec28584cb0f9a1e0c7fa87e30cda0a7c0fb8ce7059a39d40dd87bc825739cc4228e3b0a1604ac32f8e7482573eac0a584ca804b0fc40ed8005041204ac01284b3896619c474544b38b6e16ec72240258ba20fd401283a28257098400485510012211472e8e3f0f9a3fd42598e8307ea06ec068812b19d512ce004884509961e3c251cbb907aa1202104c5d10012211470f8e0d0b8a0822249ce870b8a38fa1f8c1db000a18340048493094638545f38beb1cf239c42a183f11cb2142c18d43f19ce2035c2598e7507e238ea297c1170c49128e2a581db000a00242e88aef0c6a11a4384852f0a86128c2db86718b8a3902297ce8b1c8a398c2978e8089471ba425144938ce21b1472c850b09251b162e887428ce3136c2a38b9b0ba239e42a186050bf20ce416680391a99197e0dd87cd1fea03445b68ce68637206c2c08a911f7e0c5c18d8403067e1f02312c2d106820ae40f880068c2b0084738460f9cc6171471b45a38792141a285ce790b8a38ea259ce790b6e39d2234c5d1090509862e88ab883b7076c1b481db0b0e0024259846904c219fc285831d0b46171c6208e368b4714f461e88f51a91098623484b303b6161c004867f022e12fc2e38e3f04c20e2c7da426184c21e1225fc4bf0a1511a6259800503b6161c00485a312ae19fc2bd8469075620bc72f44698a82160423445a392ae15ec5ea8541075612544cd44b3800a076c208851f096600222c2c3eb17a915ee2dc85c71c8112ce5ea83eb0a1510462e7841087d714f41d58b7883b7076c1f5859087e306ec43c43eb951a0fac2d042a983760aa21f5c009000a076c1f583f1151a12cc1e087f68aab0c742f344b3951a255c00484b30eb514be16887f48967045c2a0846905a20d0462581f1152d11a672f8e3714fa168a1f8c0050b9e120a1f5ce0f1c2e0fac70c831d07e2310470843f18b9e0fc453143eb8b9e151438484d883b7001400481db07d6392c73a84691cb238ec2dd84938a8220a2234c5cf001210447398e3b0b7612fa1f5c005125a2a343fb85a100120f0618e853d0bcd0a1e72f85bb1c6d08263e684cb1f8a3f6c3a441db800a137414041798a7a1df43f281f681570fd405583a282971f643c181f6825f1fb45864005800a1f3c0028e31029638ac705812f001215fc71985430b7a0a1c71281db19ba08d471786491c4206ec0bc818d0d3e0e9471684c506920c541958feb05e610b41f7839c83b738c410481db1c5d0a1e0e98e2f04120b0466e4209801238c47158e3309661d041bd8e20829700143e78005025e38c4004814b1c66082471285bd0a86137c7e683c705620b3418a82871fd6)) (q (ReplayFast.packedGroup 6 0xd440e783c700520ab2200c421029108860ce8a8f004a067406084df001239147218e371b2a150c23f84731c7506760028221167e01940ce80250a921c741108401050e00242bd8e3b0b9e0f0a200c0050442009459f85cf078a0674004806505ff38dc6ca8e3f183a0c846a24221804a152438e8259033a0094004822105fe100420ac0610c29100611085490e3a150426f8395872a1ab40308e591b3a0e643c78fdb10310e565ea8e7485ff0024012819d0ae208861108e371c8638ec6ca84591f5a15044f04221951a088429e8d9518ba38da0cec00504a21524012871d04b20672110c5d3078a38fa0cec0250d1a067400280250a921c741b882210012390c1ca854119be365472080091fc2278438387d506d20b346a282ff0e4a38fa1b8c385170a1a5c1b88b72831b40240c643fb8ca60fea0cec06103390fe627483d1028a0ac41668aa487870f1c1cf82df20390b3e16783c709a20ac44b48315077f311432843a989d205141e8832305620dd418084b5012243145fa41d38c6e074a1cac2e50b1e295c060808d003625a41fc8373108d0da666f8e3d062f192408e850e859f280c1e3856c8503170471b42598aa60ebc721419d804203047384025804a0da4004819d004a0a0403081891c8906761408025001206740308e3f063a17741c787ea833b00140ce84110eae079c12c804e850300940ce800500c2094471b419d804a067400486470a8216fc265878f08b219ea0cec02517f200940ce836884b31ad42148421011a0522101c34710c5067601282030012191c1488061033a19ca101c0250012080c25f82198b7e171c7214203804a00145af80090a8215ec3094025804a08641018e4a84a3079c1284203800a1644004820303c6396428582590fd639ca12cc2030012078c72c850b1cf22fac5f3860d1b3a2bbc73a83430a8620dc3e68bd9115e3f142178431062e0b3c3e042038012173c71d85491b3a080c72c84111ce614f418e90690f363f143368ce702621d5a10cc02503f3016400241d18cde0ae41d2878b02f30e843cf8bae82571b6c70f4097868620dc5ec83d5085a2b3a02cc3f5012d00960128591004a01640958e531cfe0a040bc85351d1905e60048e611d1a150c40d831f1aa904ae02c8025001205e40e88e551c9e07e40958e4683f3393400488451caa16f44f086eb1c9e001410c86bf039e113c31384851ca10746004805902f22114012800503f2074434e8259072a132c7ed8783075230f442685cd077d0ea672e866910350e567318c3d1d0d09662658fdb1cb639ec18e90691b3d07e64228e171c32387c2de84cb0f0607e470889611a8107e618e85bd0f5905e602c8025001205e40fc8e551c9a150c2de84cb0f1e09647238e35072a06ec6cb818d06861f9c1d2884e84b316f42a182591c690e562a58e5113e61eaa12cc48307e641d42e683391ca22f6432481bb085a239443e41f980120014012805902f20744574800904b21a74265878f03f217341ca83bf05a2206c1f4831f1a6907e6265878f075218d40fc84e30cf10ea671b82d107d2365212cc69d09963f6c6cf82e11a9d07e60dd8065031a1e9c1d281cf0ef20e7a0e8c05915d21a7412c419d9fb607e20bcce0f02f2387a02cc025001206747298e7f1c860164742868d1cc21bd46d140598ba6151402c41b9887e3e6a0cec5d3004a00240ce8a8d0d1a16843fb853d0fee06e40e885c11b2a1bd471b41d18fee124c3af41b99c7a396c2e08492833b174c004854509b216842a0819d0aa6174c2a284d90a961ba40cd4025800a00240e881b9004a39dc725888d1cf20f0c72c402583720744012800500120ea47298e471caa1004727812b8a860cec7ed812a8803394c72a85bd0e8617347288e3503760d043ba43f183761dd21d4c1b903a20094002800907523984746854307e23a1418e8da320d23f6c29a875887e3002474685431cc21d0c2d9800513c23eb4351892306fa33ba1d4c009075221141f8840106761e3c3c18fdb082a0c743369069198e061c0bb877101b510561a080db124605dc0c38cea880339742de84cb0f063f6c2de83bf0b9a2da21f8c8451d0e398c18e869d09963f6c8348da4875300243a1883f0b9a0ea41df83c38a860cec3c7834101b608b44918177030e32fa1dfce370777397c0dd8775068e36621d4c00915d20e5674583991fb636941708d5683b70d0c49141b983a200240ed8e4b1cf2150c44681b91b39076e0e881db0503394c0048e8d0a86368c00483471f4a0b3401c8d5483b700140e8802503b639541408e4f0ece394471a81bb0b7a30ac05142819caa16f400280090a8e365c1ca8e511c6a06ec1a3877483b700140e88025050200243b386d7108a132c3eb87830e821cf47438e8303b638fa1cac5cd0ec90a060e8883f15d209661f990751f4a0dbc60782cd0dc507e66ca81f785c235120edc0a3037622220e8c1db03ee39dc7258e7503a200220fbc5ef03b6190449685310011076e0ed80090fe239dc7258e5903ee39cc1a08e3b0b82130a0fbc00900060e942a087f303f22b320edc0090a3e0ec47258e771cea07462da8d9d0a8206e61a3880c804b38547078025030b387c70e800902f336443398fdb05c23502012ce0f07860022002c0250c5205e40128185000a38a40fb83bb139205e60128185000a) (q (ReplayFast.packedGroup 6 0x390a0a5c06903da001427d814b030b020403481ed001204ac52286f1022e1ca420a8d9482971054710412b80d207b420a8e3c8103383403481ed082901a6002818d00d213e4040812b1c661714710412b831a0204259800500d213dc30780090256082429789c91caa171471a4081831a0024002806915d213dc27c820909aa13340408e25067e0b7a040c00509aa1334004820900d202040c68ae909ee124c05f847281030634004800500d22ba427b820909aa133411a40698412063400284d5099a00240348ae90502052c0408e61067e0fc2040c009000a07b40c6820900d206140a58ae90502135426684fd16b21f4c40884d51caa391c1a083690d7e33840e6808d020602045ec83d5085a2dbc3258e50830b052c57482810309052e1408ae909f6052c1dd4185867e13542514069841206140c681ed000a1354266800904222d6414080691d1a150c28b40698502045c0348e551c6a150c24f40698502045c26a81f503aa02fc2a18e6305a2119c850806884230014367821085032a3c34e85c51d1908460c68ae9030a0824108869d031a08240c28009000a2ba41088281022e27847d190a308b108461088e8c85032ba405f8e34846b384414083411f7d061600284d5099a0a040c68184841307b400284d5099a0d440f6818d1d020014004823509ee082472d83411d02150c22542358a8639fc2de82351c5613ec2278e5a846b10fc73f418d80120014224802506361354266843100120014012844906361354266818d04b20fec4e48e34831b002400281ed046a1124012831b060e135426684210e5e3f6c1a0854109aa133449b8e531a8e03545ec848b085a06ec0c6430787761334183431b863613e427b8e2505a215041a080391a850c6e18d84c9075e0b441a08c41007212ac2e08d5486370c6c23f84d50a82128e3748d4888ff150419f431b856613ec2a083af029713543748d42804b002400281ed046a112423f84f7004a128c26684d5084216ec26685a90aa2122a012c31b0a5e0a1c012814b1cb911ce2978e36863718341c1847317ae2f4c71b8541063511fe2248009000a07b423f8234891724dc72780251ca10c1e49b8e4683eb045c7218e3703ea0b4439c877d13c20a7c070830703e111fe07b84fd08fe122c251c4d5099a124e239842088ff03dc27e847f09170964242c3f3157911fe22c84738a8202fa22cc4d50a821ba46a24449801200140f68448889f0d042a0844b845a353a224c4490896396c71e85bb059e39f2225c449033a396a224c4f709f638ac73f84490b8238f2224c541087f27847d18e3d15ea367a11ac4d5099a0a0470b8e0d087e38441688c331c220b441a082b90f161e7c3c38fc51c1a16ec70d84d5046a1ec221fc4f709f63874705854103aa17044f08fa30dda3642218c4f905bd10865ac8e3487f717041f8cb591ca50eee26a84cd09f60b7a1d7c02909f638dc2e08e60872b10b41cf8bd9074a0ce454f899a86d30b54619435196b2393219fc2d109aa132c2c0878f074a0e7c1ea8bb28583047439d428196b2383a11ac003074a19da0f6c00509ea13c427981ed046a38c4712800909de38a211ac00503da1c5c27887fb09e213cc11a800903f215041a084cb13c21e3c7d18bb905720f6c1668e3b03aa428c24881110e5507b600284f309e213d426a84cd001207b457482c11c62389471983410b7a0a0416fcb591c450b0600281ed09aa13345ac800915d213c416082df1d1a394c72183410b8a08b46aa42df95d21a742658fdb0f1e135436142c189e613c47308e631c6e183c0ea8a9b1b310a6e0bd882683db001427984f109ea1354266800903da38945ac83410a8238c47118e210b820a061168d4283db001426a84cd05022d6427984f11cc200247298e4305360ebc1a0864b157a0f2421683d500062ee4742878b0f3e07b214dc4f309e239842a084cb0f1e3f6c5dc83d518ae10b43218da28503001426a84cd16b20a020b1c44b05be058a140c009000a13cc140829b0b8238d41608d951a8a1bb481282e085ff1a0c85085dc859f192c16f8abc8583170426481d302f6365214dc009000a13cc140819d8a820672140c2810a8227847d18e3715ea366211acbf91cb107e610c87f283a7187430d8736833b0d042658bd90f1e407a014c55b1c6100961e48002800b0014014819d001210540128d9503a63912014c1f900510096606850a800b00940028029033a00240f3805904a208d417f829b12a62ba426f89e11f563eb43cf8061067d0a6e2e483fa846b067400480050052094402c80250ace38ea014c235053610540144235853600940ce82350012001412c8ae9059d0a6e014819d004a0024160829b0d5a137c574839505fe0d441a183f886a336941a98d9c85ff018472c429b85820094014819d00120a6c7308da31d1a17142a184df08e50a6e002819d00521a7417f82c1004a137c0048ae905360d44239869d1b4a36843b883f086a31a741dd8e6285ff0b0401284df033a002470f8e11025636442a18472858303040124029833a009400480291c8a38dc547854313c23eac7d6879f1b2a0fa483482cd062a1c8417f42218d4e2062014c221033a009400280091c1a39146ca8a8f0052074e3488a3c805300247228543151e390c4f086eb0faa074c72082c11c7a337c1b4811d059a) (ReplayFast.packedGroup 6 0x2adc3cd8fdb1f8a0a8402e86731dd1008600380211d3111ce2a088be88cf0174002441580ba1052231c1651a01112e3c1898c87cf13241f34449903e132a06fc341071902d606f80b487df018468c438d93c22f647d6838d05790f9e1c4838b07223f221e0c1b906ad0eb618f813d938a43442ee879d059a0f547d1813c832b065454c439396c635aa1b6c5bb1ee50d6e29c8d1a869f017c002430d87aa0b3409e412f82f60d2c09789e085e7173c27b806520710b7e35489fc84a701846f4413d966604f43d4418b86721814447418587b6094a003c0070009026e27b9038803b0d1c5074007803a174c00381850136062c36882f300ba36ec6e183c716b20e7c28384e907aa37246e386490949062e04d8185000e00742e9818b14060b7c179c5d3056b0b4c0f8c3410a82074204dc01d0372174c3358357030a001c07b809b031601746648dc307260bbc2978dba8317001c368409b8ba60acc50186d100ba36ec2a48d37111e026a0c2c007003a061433e818b0002174c4a08c1f07e62d641cf8abd074a0b7c02e8dc71b860d3c6e4418b803a001c1d8867c830b001c00e80f7030a333c66683b1028623ac66981b916ae2d6c2e983830cd6250460f8fa707e60d5c66b8b59085a0e7c55e835b19960e9466a86590b6a19242a08acd21a626ec15a8bd8830b001c00e84530cf9001e0c5801d05e6001c0c285d3022a08aa0c2c01d03160bcc003805d0ba60c3477e81f1078e2d64272839f030a0f542fb41f1822a07c2186c1150ba6280c0f8cedf0566236c39490071245001e02e85d3061a3404682800719fa0f1c80e8b5909ca0e7c21681f11a0d0c3602e836d0ba6280c67e82cf1a120a3c68584f1125a0f04683428f8a820a3c52e42f380ba062c00e82f307ce04541868eed0ba63bf41cd8c1f07e61d2c5ac839f0f060eb476f43e786da0bcc02e8bb106190db602e8d0085e70bcc08a836d061b05ec1a3830d0e510db602e844885e701742e982f2861b1d2c3888fdb007e028432142f3957233fa115c72904561d2c1ea8fdb074610b432141c38b6a3b9a0c5c05d061a0074225818b037215242e9808d0cd60bcc5f2835709322644257869b03862e020c5c343037215242e9808d0cd62f941ab83c905ee27a45998041031604445d483d502ee1abc21981cf0e460272186c01d089606e42e9808d0cd62f941ab83a5078e12bc76f830d1dfa0bcc5f783d517010c360dc85d30cd60d5c17b8b3313d204440208bc6814b07a4214409b8ba60c7c186842d0142026c05283a30742264486183e707de230c1b688c4861b0c7c523830d08b30f543cd839f1f8a3eca0f8c3d511a9001e08b834305a207c400383e885e703dc4fc845907260fbc1794459856603dc4fc83d7039a0f541c981cf0c71112e00e8453089505060a087fe8897112c00e85d301ee06e404683930cd60d5c5f282ef079207344398141050b0a146218b9e88a7174c7d383f3011a113c2208b80889f0fcc4fc444b803a174c501801d0ba62ae400e84491dba06e42e9808d0cd60d5c5f282f71ac60e9459989e9063e0a8c08880410efe22d438381b7219e00aa0dcc5d3037111262e98ab91dd910fe0bd85411f390e1634984630d750c4e2df85b91e3d0bae2dc8ef4803b017c835805f003a03dc11182eb00ba0e147838313022e0fa4210c7910de21ca21c2c5490b9e13c43b58ee1068605ec2a087431e120c7449c89c5149a340c3ce83d513f240345ca4313859a3c1c16a83931a050bae02e805f003a088c786834302f61504147879d13c20c4c0e980a117150a3e0bd83431f5a3e8c3f687e7051e1bb2140c53d108106a627889ec830b1cfc77f8efd022e02265068d6481030d2c0bd812e803b017c835805f030a00740408281035202246b380211b01022607b8223064202241388d230042340a140c4b9035241cc111832101120a02120c5b91ad9061602f906b00be0074040816f01ee0614120822300ba3c3478585b504e2340c13ac17b0a822ac2120c16f05c613cc1c2859d0446139440783088447017477d42158b7e171c6e4416f8b9e13dc0b7414b89ee0852084c0611a01007600e80bb80be42ca00ec24100be01746b3805d00be3704210805d00be3bec18f8f09029605842a480bb0c620bac13a8611003a088c08440bb81ee3c1c0d28117059a205a00ec2eb04ea27a405d801c8843017402f8d6700ba017c6e0805d00be3bec2108f07022e10c617090250e5110862a284db173616cc20ec2e10a821bba1fdc2a31f8e0b821f8cb530cea1bda120c05f0101029621680a50142026c34d86990932090446043bb83762e62044c1610c1602221dbc34b02f62a8c4ae81cf08390ebe08c845086a316ec6fc433f8b723b9a18dcd691ade238c6b6430786960eda16fc05d1b750a0602e8d02846b34ec1938df68423045449182d3006906a602e8f08803b00740d4853283f314e447a41f58b7e171c77b418d89aa3e9a0a5cd671e123b842298d02810301747774005829601a40f680050b2202042df85c7031902060a5800903da01a40fa85910102171c1a082b3099215ec71e847307f238d20fac14b000a07d42e3821909ee38da0fac069000a396427b814b00d207e473b418d9c4213e4721418587a2000a0a5c0090e5e1e3c0c2814b00d207b400284151c76388471b84f92162))))) (q (q (q (ReplayFast.packedGroup 6 0x1742a080251d3207f475b832d1acd0b8e01290b2832b0c4c0ca428d92623ce42e08ee08177009405d42778a823b4212bc4c316d60ce41669022831b06342ca4175863e0afa019c5b51b8d00960198025032e36fa03ac539182500ce12b803300ea07fc0ba8941004a065c781417584ee05ec0ba807509e63ea406d417582ea00940cb8f0484ef01d4019886b004a028a0bac3b100eb122c03a802504ee05d47b48f77004a3c0c2e280330dba04643a28d1e84ef009403a800905c60174781424b86da3c0a11fc5bd0b823c1205cc53b1e5d01d603a81750066009411f8efd1e0a05ec2de86dd0172044413f8efe847f00940cb41f98a7235fa0bac02500660fcc60f81750145065e02e800882eb13ec0cb84fb02ea09da03ac075006501a62e080688147016c004403384ae00ca034c5b51e01016e02e8eb480670094034803300b6009427e8eb51e0a36fc29f817b09163c0c2de80db1f3a0ce408b907509e63bf2019c025006601a627e8e968067009427d805b0b4a13f46b28f051e0614fc05185bd0fae04443a08a0d01c23bfc0ad8c1f1f4a41d42a386f30065016e012823f00d2016c031c05d1d2d016e2e983f3073e0e942458ab9183e00940038eb51d8635747678ed50b8207e476880631da6016c24e8cf6847f174c27d848282eb0dbc25f40758ba60fcc146807480b70fcc22787a9162205d2014c5cd07920822012c48b0052009407b805b00eb0fcc2e98fa7088211f41cf8c1f076201d202dc48500b5034e0698a9480b7095c03c805b0452092c84e8dba831b167411f405b831a0b8c02d40638a8a18ac2e9806280eb114c047806705d1018e354807500c60d8203ac5d300e9016e0c685d3004a00a407b83f307623e9c1cf844108fa016c033808f183e0ba607988c701e909862a3816d019209fc5c181a70a410636245802904ae09840c682e90ec210b4197418d8a823bac197842d08760632130c2f904ae00a402e832f0a8210b40c6c18d04c10cbe0bd86430a061e7405b8fa31f7a402a17cc3f3157a0ba62a0807904970fcc19784d50495098683a826106721d1c57b8e531caa05ec510426187e60dbc83a8355092e402c0e786ec84af307c20f846084970e541d142018a7a150c79e41e9838a416203ec34714950096014807d03fa07a401282571d250096014807d00ba00920f4c02900fa07f42e9802500ba0fcc7d38541073e10b41d288bf1ab1069684f8fb481a717042e28e0880fb121401480f700fa133426a84f709e601e427e85410f9a1f140698dc91b86372c6d38dc70c92045c28d850f07aa0b341cf81a516b20e9466489d91b75034e03e84fd0a8213cc27b8079005207a41008ea101a63a8a100c0290fae1bc40bd87e083d33c540698f16827f0d1c0bd824b15e901f62348261027e00a407b83f3183e120c1b78fa520ea135c607835513022ff424b900b00fa08040f4827904fa1adc4bb876f0aed0986130807907e641d45c2833903da01742a08bd9065e10ec77542298a862c8a09fc13f07e60dbc83a8355092e0be209fc261005203dc09f40d3868e034a09fc3f3183e0ba41b790750c220d5424b900b00fa3f9410081e904fa04fc11445179e36222c774450b8a7a150c7c644e39e2e16dc78944ab8b8a16ec703409f8a7a150c78e4079834612aa014c02909f6027c83a807905f30fcc23082f888933ba42de8eea865b0c7c3e68fc5115e23bc14f42c5863e1122150c4fb021e042c0e781110a2100a6162802905420b8c75f42a180520b142e983f304ae3e9c1cf842d074a150415085b5157a3af2014c2c500520b8e27b868c8053017416285d31f4e10b46c9802914790b1624582c51b523b04549854305c6135428542e38a8641d419c8bd908763882162c06509460b8c26a854107e63e9c1cf842d074a2d64150c7cd17b23f1419c82c5059a0a8451e8daa85c7128c19682e31b72138c6d5432d80ca0fcc7d29075065a1942171c05d05c6150c71942e389460cbc1718ec48a173e9c1a38a6e89fb017403441c383863ba2277c5c10b763812271c543065d12fe46f84ad06a912ae25585b70b6a3c8a255cf1f0b7a3c82252cf1d0b6e3c62197c4cb0f063e9483a82cd06720a843a88bd885c73b1c1a38299894e388a12bc5d3183e2d6203acfa72016126403a8692813f027c0ff8941013e21ac14c83b104ad0a662798fa505c63ac402e8e2284af095c29e84f3063a3e945f0907484af027c43584f304ae3e9483a833905c6388c7588ec5094e3b1a12bc09f10d61384279829907e60dbc2418fa520ea095c26b83551302303c24b8bfd00fa019c0798527094a0cbc11f44a59d76017471644a38b82171476d409f89fe0ec404f41b58b8606d217cc36f05f10b2e2e482ca8417082c439449389ea1042055c5d101550cde1b2833688db11b432a42318ade08c2245c5d10dcd0c4e2e3831287a713c4362436586ca2b42117c60d07a50816102822e88ff150c56a41fd81b2001a024c20d0091018e0fe806285971384372420989d6286204fc4f3013e0b2c27984830ba2082402e8da91d82150c5498eb1068e08b46ad42cb9fee13cc10483f305960b241b781e306720b34607848b17fa0e9423f8dd9164600e469f448b87e60b2416682cb06720dbc6078bfd074a11fc24582a10efe1e7c02e82e11ae1122e02e8eea88ff) (ReplayFast.packedGroup 6 0x185c02188370d7e0f54449805509110d461b88d00862f0b5418b415588ce055402f8ee11df6009c68182d31e160cbc2a088030f1e0e642658f091e1a10f424983fe82ab119c013805f1a063bec1a18d670086055478484e5068615041a4803b007a02840bb8881009e0652197c34b12450b8626784d716b10a862e3835084db174c1e389c9126e280c51b84cd12d1080e2e385c11bf501ce1a18ab6804f009c03990051c2101ce01380250802009428780278406009c2338dbd00e63be477685431c6e10ec02c8ef70b7a3bb446d8bd88407009c23381ff98023bba0f1c8db10c505f602781e70851055606a90ad0e49047627a874281270f94136402d82c20c9c016402b884e0c02013c467005634dc233802b00e6372c6df80071992009c6dd80930a8613ec3ae81e30ce63722049c543004a370421a8dc305ae3f7c69b4027818200ac2338dc300e6001c6648dcb1b7e00946e08d370a8610d42e184fb14363fac30f82cd004d00ae08e834f000e00942338d031ace030424e8efb063e010c1a382e10f3a1e6c8068705007600ac0498004823b05f4003802508ce340c77d8d67004a3c1c0aa8ee1023a13ec39d80cd1e120f142a384e50b66291406d8741062a2bf44d0417d82fa080c3ee417d80e6119c012868f1e1d05be18f8f2882930b34370407388ce01cc0b781491dde36f474a8edd02fa33fc6b180411dd905f67768d630ba6055477883b11de60f74385872482df119c039816f1dde272477a8eed1ac617d4779832100b23bb46de8ef70b6a236c08d416f88ce01cc0a4c05f1c6d01ce233814900e600941a78dc080e7001c012816f069e3bec2a48631004a3b84039832e82df001c012834f1dc20e5c7838efb1a0605546b3414988ce13ec01285490e3a052474c8da712163a5c1f0800482930094003834f1df613ec2a4871d004a3c2c0ff82c102923c240b78f0c829315040128f071a06047428882a1039e05f40a482ac8a2f0174708450f80c20e5a25cc4f509710a8e06084148293082c0a440a780c2017472c407383c601ca020c08d063e15041a382e100721e6c16687051f8a006c1518041074a029c01543fb863e0fea017c31f005d140e6b785b51ad913ce6b586c91dc912fe77c85bd1ded12f66b4836919810bee17d864a89731734602423f847e3c0c11f85c51eed129e83f86f6893b119c77042c19a06359c1608f06892f150429c8f5c86b7150458941bf8a820d6a0afc1bf02be2712245cf7f0fd63ce2242c54101be09161c783910489120e3178ee88523017c148447d8a8214fc7b1446985a600e2230c2731e0d114e7b48a911e6108be11787c90b6e3e1a227c5c7143d10f64a98f0f0b6e3c2a20fcf071dc23c244b08d6685ef04c40d482f70e65033627d80cd034e25da006c043001901f621e841f08ce369c6ac854106820b8418f879d155e2934139900d1f460b3416983d51d3633cc2278e8f00fa1bb405b81cf0105113e0c3813102ee251c01e4441863e434221ec411083e10f427e8e92887b0dc4208441f88ce3a5a208c46708030d3c74c43ff89f2079c02783e30d6a100421443f385a20f0a1f8c2d3078727847d682bb2142266a04acaf5012a0a2a1d8c4f512590bee2168880806f0bec01b43979fc638521cac77b12450e26813803c86e727241e3808d0f6640545f284d108de0ac21b8c3c3078e134415886d9055d0d86278841086931c3c806878b0f3a206219ec3c706910a6e1a5817b0ea50a2e1a5829a806b0b5408c803505710976265878f0f060972138c2d51179088e1a5817b0d1101ce27b85f907fa079c03941ff89be13cc2a48b3f0c620dc20aac31f07e1001e19e8007051607fc1388007800e088c1b9836102aa38d210cc54106d9055611180071b2a351418f81551c8a10742bd821909ee20121b6c31f071107fe1b9836d0446001c71084fb0e2a05dc2ed84eb03fe036471e899d0af60ffc6ca4373800e00121b6c223000e0d860128e3a867b001c004401d95ea409400e4271897203dc1384223800e00941118414865b0c840aa42e5863e0552163c0611c51088e0ff81ec800f001c3ee8222814f029c80a4223800e00941114249852600860bf8928800f017c003828b000e12e4012805d0a823a64124814b087a218475b83150042106c14a8fea8493009425c8f0705ca133427282c705923c242478d6706aa1cec1b981110e61036e1a3854e804300840fe8eaa800f017c02e8007004a3b846e08249067a009427385db1d6e3c341a3817b01b63c3c196832f832a10746b3432d868e000c1d28d670d061072124c33d004a3c2418e853d03fe3c1c12483091d6d09260ff80251e0e3c3427d85db024e13ac0868f0b032a073c457839704910c262cf83088177139c0b680f4800f001c05d805d00be0cf40128f0f052a0c4e15f831f1acd0b8e1a384a6800f017c0038b6d000e00941718eab0042094474842e3800e07f4012825100ba3ada003c02505c6065400385490c61001e1718025032a0a3426483130b8e16fc10a8ea1000e0d1c75f84fb16be145c16684bd161d0c4e01283131d5a170474c4313804a07f41898a0b1d6d0c4e012819509f62d7c189831d14861fa419685c11e0e06fc0b08d66865b00947bd81bf02c2361a189cf090b823dfa171c05f05c50be614281418282082c3ff42e385c6)) (q (ReplayFast.packedGroup 6 0x100419c814a869b14f4276908903c601847a9433989da03dc19b853d06fd052e29e840109da42241a68ef881ab061c07b833708020cec06a83970a760ce407b833709da052c4f08fa307233d9c1cd8d1c86bb34241ae8f128673179438084ed02961f747ad8d191afa04640218495001d03560c380f7066e100419d83910c4a03546c2832115ba046a06ac5e51fb603543028339156e35321c8c53d09da052c07b833708020e447be835d1a510e46276814b00c214f478b8d0d06bb05ec58240d595ba035219dc1870a96063c19d835d039307241c883979ec60184782435d8a96063c0e484ed0a7a03041bf835c871313b41bf433b830e152c0c7840106760e241c8c39100c20b0c7af43919e020b0e2768b2f0dba1f6c08880f301e206dc0ad82c287130cec2a5818f080214ec27680c106ff42240f180611ea606b629d89e10fda193c3ed85e51fb613b461b817b153614940d682c283c7078c777433b8a72152c0c78401067613c4276812e808f1cd4045903f008d0d7629e854b031e100427690890675063e1e8814515a20f640e5852908da063a1a6c0611ea90cee19d80c11ea90cee03080c11df10cbe2a086c8865700941cb424b8a8a2c62034c06904950c3e2518a9285ef12ac55d422f8a3a007a0e4c1c9045d0bc606c8466840f072c21c41e9840e007a09cc13903d10b0e2db834c83a713240e94049884a01220c3c18708210a16272832b079e0ac20a0c01f011a17cc14282f5028108a61a18bd883a3248c02183888313211c5ff8296830f009403e8e95004a145a0a4c6f1004d04c616881d0804f1e143c8899e803f009c00f807c808302341ae85f2803f010402c8131003e05246e5830f1b7636fc2a18dc906763f6c002854308762df469b414989fa0102098c04100b2119c00f802700820c3c6dd8dc90a9236fc69b85410d920c7c2da8c411b8e12e46e14097831236fa020c01f08ce42aa01fc22905e100b62a08768803f009c23382b3111e025c020803f005a151c0c383dd058613fc27a813109b60f4c25c8149003e132a161c3dd0566223c16182d11f7e19bc2d983a5073e0e841ea842d13ea016422f41878762061c161c2f71df9061e2e982d10cde0e940018464812f0104233803f004e0c3c02c8ee91dbe0b3c77380970b6a0672020c467061e00b4002857900be3bec0208d6681bf171c2dd8f36807f0c3c06f803f004e061c7728d6b1dfe2d8c21a84f30bba0fec2d990a0830f009c016830f007e037c0c3837d0566223c16186f505ef01046b442c39aca3bf41938272830f3b7c6b0853d2122058405b879b1fb63fd43f180e50ac6120c16785df1dcd05260a4807909723c520a4c60d0b7a01e425c8f1681bf13f401f40b78686035201fc0df09920c3c2338027005a05247708f091df60d0c37a831d1e0e302c834818707aa1e740bb900d0fda166c01f8619016e0b0c7864149804e05242dc84c9004e0e441c7838b13ea426c1a88f0105a213e417b8efc8293091476f40df861e119c01380df1dc23c243f58efa81bf0c3c2338027005a0acc21a888f065e3efc06f8eff1dfa02340a4837e865f0cbc76f44838eb23b921b9c5391e5d0c3e187846706e6120c6e08059139200ce0198dc8890723f4486821509d22cfa187c46706e6124c6e08483004e0acc6df888f0a821cbc7ed830f062a0cf2249c02708ce0dcc6df82b3111e0cba241c46706e6371401382b30eb23f6c6df888f01aa34da1fccd6d0b6e35c21b9c3730b6600b41fc89c90f650fe6013802d08ce0dcc00282b3111e132402f8efb011a0fe40be8194871b3c042a18f2084430d0c7d589e10f3e3eb41104373871a0dcc01643dd8a820f7221ac54108690e36013846709060e3427280a0871b0d0c2a0838d115e3c241908d668907119c1cec7dd1df506362e28f6282f3150416989230cde0e543c583a50b6605e204bceeb0a820d0c77385b704da22bc3538bd9185a278404b84d7062a10b41ea87ed090606341ce445f847e0f0a21ecefb0b863c1221ac5391dfd109e78085b71e09100614e843c87ff0f54216854113e90f7629f8f04878b3c8c29d8f1a86a3297c77d432f8a820e3218bc34307190bc629f8df284db0d0c3528c2c82ab22c40a78880823f194c2e68601023e103208ecd8300863492050c5412111015655e845f0c9500e61a182d3111500b60028467004e00b466480391b7e017c6e085cd02c60ad46dd4039804e119c6648dc71b7e017c6e08039210636ec02c8dc91a6e16d418f87b716d60afc3be8dc51b961f541d883171b8500e623380271b7e017c1b88dc0805b119c0138055014200e416785cd1a023b7c55e83d51aca275402187870dfa1c145a9802d1dfa047477f403980be3bec7708d0305a60d0c2a080391acd02864e484e90566017c77d83d105620ea418a84f505e22c3c14a82bf1e1d0156013846702aa01541a5826d0a820d4405085b30ba62204265843b0f1e0cbc77540a1869609b42a08351056a3b9c02c8ee9014235821a8cd0919fa01646858a15198109b61a58d011e023b7c13682d30f0e1e3c02c866f1fea3f143e28f030be20a7c6b286731dfa0c9c78283b11dfd09b6680832f1dbd01560aa802708ce0d441b88054814316d41cc804311021c44050803a80ab009c15980dd0696119c1e380591e0609b46b280691e0a) (q (ReplayFast.packedGroup 6 0x6c00b804a808f015c00681fd030e0e7402390aa80af008c20a401b89da2edc2fe80c90c46019c15280570035011e2769088804700340fe8187008e04e4276854915c2030c06282ed004620841e78847019207f40c384ed02120a4c366882d0bda0bb410e81950a921aec3dd80cf091a13542d6806d0a5a04447fe80708047003441681390a92030c2f682ed059a13b457081090526087415987a10045031600681fd030e13b457081390a92030c0848293043a20b402581fb07960f3c32e80c50bfa055c033807e818b1c64199874f088a0ddc4058ac68187172c0a284b115a101c607e80fb039e05dc137406d892e010603084348047008c13f8157022205dc134826301f61934041402395c204e40848293043a152453383330e9e1a64237869509aa09ac2d681590a5a1c8c038400d818a01041e380250096035452c8375001a0c0401184b517c900ae061826e801b01041e380c5009629641ba80d505c2272406b802b09da0ccc237806d010a0f545ac85b3059a0c54012844d0019047623f805d1fb63bcc2f28ef4801b3eac4f0879f1f5a1bfc15d81e30286003408e847f1df1050e69c8de11b32052c6f3411d80ba0036671800d1a91036e196853d0a863d5a06bc4ed0689035602080c5078e012c52c837501aa0a1400bc27f002e2f9206ac3c701a900ae244865706ea00aa06ac33308de4052015c65714ce1942011c3c7004a00ac24482af05561344011901c818b061c06d804113920f1c01280f701aa0a1419e8329098a03143bb830081ab0354020802501b6060c4e48079078e03dc06281430312035c26889e1073e40741ea892b0d6601940b2811d1dee33fc7798ef11df2192408a869f139d04764f08fad04420aec6e182d51991035606d804113920f1c01280f701aa0a1419e8329098a031418084ad142e106482d40d581b601044e48025030601e407b80c5023a035429d89e1047201940c4c3c7004a0ac41578375060212d4199418397f601020b8c5b71de9038e62f842681af14f406b40db81b615040b880db808200940c38a030b66135426f85a9078e403c4e482ef0a7e278406d80811b7e14fc4f0808101c612a46f8417180820f1c8078025030e418c18a8a030b663f3416689e11f5a1bfc0b883d505760ce415f81ec82e30f1c8318315140616cc1df411d9eee3484782830b1ee9035e2a1809f0a1634bc1858f8a81ab3bfc7b68d1b06163dba020c0f701ae01045a8818e8083100406b80d901aa13b407b811d0082060c7bc8f5d1f0237dc2a189e121123e8c7a880071e1234941448b771efe073c2fc83fd0cca1f4424c863e808313b413f82850a8e17f40b680cb0652082c2f181710082051a08ec0d709da2b8409c8109052606240c680d7008e036406a8f5d1f0237dc2a1834702f613b408e803d069203047a8418d81ae13b4570813902120a4c0c1818984fe0a142a385fd02da07242f181890de6145402589ef00ce175406184468307035c06c80d5027d04260b3813501e1035e06b8109028310f42e3818c8213035c08481870fba11f477d8f6307a202fc7ad81d716ca3d847a180951bd1038e66780951a3d036e68a8ddb022a1b7206bc109030e036c14a83370282035c1918187066e251408b85b3028a0f641ba83d109d20c042128607036e038c39c8fa30e52245a06bc59305e2035c1608f0882830f6418a8145059a0504868844e8283170c19b85c71e2e045c14a80d71e3a1cec6b840db830e04241a783d9062a0bc406d8dc08213061c0a0810908fa3d8c1838de902f61b7455881171a320bd47ad41098282061c07b818305de042413a8115067600fc6df82a91bdd0cee08a82750db90bbe7ba8f051be634840bd83ba84eb170c2dc8f748283061c07b834f08fa05040c1c2f501890506200827502820bc46814141822a060c3eb8f9d02821d040bd8df906f637020a0c1150281060e08a84df01820bbc84487d71bf2060c6e042ef8dba377213acdfd04ea34a20c1c7410ad1050605a8f06818b050425782ef018a060c1eb432d9e8e14ec7a642f585ea1cd419685f28673379c6bd8d170086045400743378802075c14a432d86f227a2183cf630b6e3d7a161c5c30b8e3c72109cdf90b6e37f20f1c1971dd9072619482ed0e41012614283d11482051456883d90396101c1098048827f018402f8e3e81ab03dc2a580d5030e04fc0c7c365031e081a09fc13f1bd237f46fc85b71a76052c6ce413f827e17ec030832d1a6d06b602e8d4882970c8415f413f80c2372a06ac1870676035409f82c306ca0a540a581e3039214ec276834d211201840d641e3852a072429d84ed2112078a0b2cef51e263c7c0b28d08858703dc1038295029614ec07b820713c23eb437f8fa3071208e45c48411058605941f742c3806a347a11cceed1e06118c77e414b82960e5a09fc0d50676061c00380f7040e0a542a5844d027e27847d1839105863ddc7b58f050512348209fc0f7040e0a5411c830700c204fc1618f82860f03dc10382c306b908e614a89e11f461fb411c83fb15ea0e6c69942399e2e0d1c0bd904c840f29045688207033e08e206ac33b030e03541bf833901ee0cdc200845f060e0b0c7a4445f85863d9a21cceed060e3bf2208c0611eb50dfe07b8337067210041bf43fb80c23df21bfcf4d060e3daa19cc0f7066e) (ReplayFast.packedGroup 6 0xdc01284c9001a01c404d8edd1dea3bb46b185b5063e179c77b409b80e2004c07b801d0b6600dc006809b00d2070c281831f03e20ad409e90831a160a3c684409b80e2004c012801d0b661324416888f01f6074404d81311ad103ee07b8013105a01c4570801d0b6600dc0068edf1dc636ec1158223022233f413f816480e3004c07b801d0b6600dc012807100ba0a1a038c01d002603dc2d9803700e2017412c407195c2004c07b801d0b6600dc264882d032e0d040c4814901ae087403886cb04fe055c5c9811102ee10b43a680fa829316ec2d984c9033a362c0a48cc4833b057c15a8d2a8313004c07b801d0b7616cc01b800d00ba39420afc31f05a22afc63d8fde829316cc0d98148818b13242f34037879200dc0c4409b863e179a009c01d01ee004c0628a4115a2067c0ce809b0a9216cc0d680071736060a04dc00d018a06740af8ad10222004c00e85b301363b746b184311b7906b60fa8eee833b00742e3819d0b82057c0628ad1022206b46c38431040506b6062801d0b8e06740af8ad10222004c2d9809b1aee10c46ee419d802600742d9800d1e4e026c146415f802600742d9815f1dda026c1a8415f802600742d985c10b8e3d8404d8f42818b004c00e85b30189008e01185c70b763d7a009c01d001a004c0d681ff16a22904568815b0222057c0ce82071ad235ac1688304840f0d0418f824508c1067677e8eff033a35920afcee31dbe3b94848815e83ff06b4009801d001a037c0fdc02300ce0b4422081db8482359a0d6c01308290676193803985a21582009c2b3003a00340ce81ad16a22b440098111027600e41a882451ace10c46e04039899217042e38f7f1ec2080c01c8d26835b20b40ca419d851a037c009c1cb05be004a06fc0df067e3b820a4c14916ed00760ed819d09ce0074012800d035a3b747768c191de5076e0ce801d0ba607ec0ed806509c2139c0c781ff0a7a3c4413983431b8907fe136825d1b85076e0fd819d09c206b477e82d109ce00742e98435078506b6032819d803a0094006819d035a3b747768d63083a36f20d6c19d003a00942b9801d03b606740128197083a06b20edc19d003a00940068016833b00740ed81fb033a07462e98d6503a23bf46df82d1004e1c0c1d783b71a0107466b28025111e36fc0bd81d11a0204ec02b41fb83b600742e9800d02aa3b7a0fbc3c914d5076e00e85d302aa065a0dbc04310e2098c1924191863a0972074c541032d00de2e983c90c96290456881cb01d2181c345851909b1007601b801d1df600347708d67083a370201bc01d001a00dc2bc813989d6139c0ed4037803a00dc09c800701ee06dc0c881f6839307246e241f783f609fc088856502f607da0dbc01d001a15e209ccae102720424149821d036e07fc13f8157022205dc2b281f781f61d2c7ed805f03ee00220ffc5490c6207ec0db41db83b604fa0fdc43503b63bfc1b68d6a83b716143ee41b7801a14aa0c2c18f036e3bcc6238f10806f076c00e803716a209fc088818503f6159413f8111087d07ee7768dbf01aa3bf20c2c111027620b40f6805f1c82390c71b81851b2907b67768dbf1aca144c6804037801a07b401b81b71de63c446e28d6b16c6311a0dbc53d03f606dc6de41fb862e0db46b141ed905a10d444789e11f5a07b42618393115d07b677690b71e05076e006801d0a55075e004836d1a8907266e383eb1b7d06de61e8dc2806f3bfc21c8dbe803b06dc0cb801d04fe04442a087d70de2428c01b401d832e018400e800d20aa06f602e841504ae39ca0dbc2f30039064656881cb04160ba20c7c31d063e066a0c6c08d15f201bc035846b0bfd007600e84148313072c83d82088307082c0a3416580e2035a0a2c08d0852027209ac9e11f46132c3c78c2d061a0fa206bcae1176e1c3414940718b9e152410e86cb00e1035621089c6819f162428440a7863e2712038c3850d35007600684e102722b8400e816d04fe04240458111052608740ab817701f61d2c030805d0012367472c878f0a46076c038403780ba1ab200ec00d006e2b440098111014e00741ad80c9893e37946bc84311e95029e01b8ad10222003400980a703aa018424b8a3a814f01842458f60806f00dc053401d9b9a3c947948f2b1ae60c8400e407180ba339a01bc82d001a00dc0388061092d01c60308fab0f3e017473980090502367201bc03700c23cdc6e8828f1e5900de0308f38803715041b9401395a204d409d81cb027213842e584f10322194c1e6849b05261b2c0de863d002600da00bc05d1c8d003600681fd002e24dc2768186802f00340fe818700e216cc00b800d01ee13b400d80c5832a026c061c0c305d63bba061c5c70b763d4a060c1fd030d01c606080c3018a001c2a0807113c203247d18dc11e0e0e6c68140c980be27847d18d951c7a0e6c66f40c580e2005c7778dbd07c238da061c071073903060388017018207fa038c2a3002e029a025c2a10095008e78085b91df5006e2e5801b0045015e3f780f080470f441b28208803713b41e8814515a2072c8524017801a07f40c384ed003616cc2a48ae100460d943868bb7032a0a4c10e86cb0d361a4c82880170d75008e00d8023001a07f40c380f7040e1054023805700cf24f478340578446012e47e8dc0808f3024681401b808e015c2a0839c802f)))) (q (q (ReplayFast.packedGroup 6 0xdc04d803f001a004c00e802909d6139c27080370136009406c803512aa33f47758ee71dca25cc11b811900862f042f24035806e004c01484e1003a139c2758025001a00d47788ef519fe3be47798d630bca1c041d74035804a00d427184a50dea038a01fcdbb004a33246de82f707e100de0328029808a00a400983dd002600740768029004a003401b8dbb1b7a420c17b84cb0f0634dc3db8dbe806f03dc009801d01da00a4012800d006e0ba404a803f1dba33f47758ee71dbe3b8c1a185b704e100fe009801d01da00a4012803f0966138c25280e30dea0c7408e8ef8807f0034009801d0052009401a403780260074076802915c200940068109052600dc76e8eeb1dce3b7c71a83430b6e2b2a01bc029002600740768025001a00dc13f83d3022201e421f81ec806f009401a807700f100d601a81e31c6e3be44158ef2806b132c3c180350686340477f83111ac900d601a88af072a130c36340359dbe3bb41ca8d008053011401a8029001a427201ac0f7002600740768029001a00fc1748095006e003400e8025002e0034009801d01da308c01a40958a8e03aa01fc0290212003400e8025002e007401280dd15c20a4c006801300a602a401f8343012a344c7a08d7503aa06da04ac05d012902a600e807789e201dc2e883f50a0e0b640f280ae806b1f5c4f087030de23eb402e8e4d006a338204ac0951ca500fe79980951e6100a6022803f0152004c07b801d00520bdc17481390a6e03ac2ba40a9808a03dc00e803f0052009400982e9015a14dc075805d027e02a406d40eb82da09fc2f181a7030502b607b801d007e00a45708025002602b406f80eb028e09fc09740eb84fa059c10f80f10332055c09740ad807e03dc00e8029004a004c07589e11f5a0174056813c81f716ac1c0403f803a004c07680fb05ee00fc09cc01d004a15cc2658fdb002604e46638ccf0982336209cc01d004a1ebc1ca40fb827203ea09fc0090a8633c2054c00915d60d0c05441398026017457440fb8026007407680fb00f204e40098079003a00943eb86f100ba2bd473041398fae27847d686f102720b4c02e813d87d2002209ccaf500ba33ba07dc013003a03b401284f101f6037c00e83d3002603b401284f101f604be02e80090dbe397207dc0eb025d03b6520864b03ee08f43c440af815e1912075c05d096501de2e8807681bf16ec2e28f58818b3bd42db8ef8817317441fa8644816f34242db8d0c81530c7c49c409f8b761714698408b87fa2a9a00ec00d003a022c85a4037840200da045c00d003a01842bc403781723cca00ec013001a0074054801d00262edc01b816d0a8e2d4403dc08b0073031407a4037806e00e2033c07b094100de00e8007006e004c14a840103962b441658111128a011c06a8916807300dc00e8013016e015c09d8414803b03dc009801d006e019c27384e101d600e200ec295003a1002033c037002603dc033816d0a8e2d4413f80f50222178c06f859d034e13542ea81830b4e149c23e809f20460fdc164409f813e01747778d031ace144c6e0409f9b3a166472c4067806e004c033809f016f3c3c7848d671df6052c71d409f806e06f40cb4067806e004c04f806700ba02da075c0b700ba3c3c29d8f08816f39e429d8e7280cf132c02e8fdb00ce367204fceef1e12340c40e8efa80cf35347398e59016e002201cc7d70e0601946818d671b820ebc7834037806e004c07b800700720a5414e801d96a2007201cc139006e001c00980f7007205b42a38b5104fe02ec2f180df034e175482385270bf100e6033805f00c2075a01bc013006e113c2e18295053a171c5a881cb14822b4416182cb1ae2056c088832700723c5a022c1c5041603ca01bc03709c2139c0098c01008a15d40308185073900de5708037094200dc04f8013176e072c0b685470bc6022c061409f98020114033c01300cd026e04f8eff0a763c1201bc013006e03d40b68c0100ce0116030809b0ac900de01b801301ee072c2ea80df008a300206fc1cb0a8e05b413f85e3034e136428a8182808b072c00980610392026c1e2858d008a0e3201bc0370026003406f80a9899e023400c806f031a10cc20b84ad217a27e200cc08d099e03ac0768019013a02a40ac40df806e2b84250807b006d03162f180c38b5e148425b8bd10ed901ee0e5870d01ae02340f2807b00fe126402b80e70276027426984d70d8102c62568487074d00de00980b109ce113405884eb006d023e0478b9e816302c400980f502da019c07b8013016203d40b6801d006d02c6058801300c20f72058c1cb006f300401b809b862e1f72033c2910a7604fa01bc4cb0f06018401b40479dde17147aa401d83962b4452084eb0b920b2c00e40379992371c22b8dbc8047370c4548cc8803b0ba4104820d0161004e00984eb09ce007400680370136008c0128edd1de63bd4776831d0b6a031477b4023813600dc00984e109d6007400680df0186019c0118007008e012c08c81db05ae114433a87b6813700dc00984e109d6139c00e809b01f60b4426481fb027a063c0af8aaf1a6d04f66b280691dfe0c9c0c5827281f7138427584e709923bf449e8f071e263c442da831d0bce3c5204dc00d002600dc76f84e101b22554273896b21220c246dd4071801a3b7a01bc065002703dc00e85b30026) (ReplayFast.packedGroup 6 0x36f403080591bb9020e06e8de50bae007c2738ddf0c9236f4815865b003e006c0f086d50066379c28d86bf07aa020c24c825f1b32085c55a401b89ce40ac0b9801a819f000484040c19586163a018c00113c1000e001907d1bb9000e06080d701d200c400182d305a2335c1be8dfe800700040018215133500c600180cf00020f6c2df89e121363eb416990b1057a00c41be8cce80070e941d58002819f0f6c2df82d1019e426c221805a81d337ec6e0800101ba37d4168801f09ce170422e87c501d20444181850d00b6167440d8315049503a613f801e81af007c06b8dd11bf621ac0748df51bd2016c2da801f09ce0da402b8cd081d3007c2a280ea81af151400f80d71bae03a402d80eb8b961aa4238826081d3007c27385b901ba37fc074805719ad03a61b48df081bb21ac00f40d787b616fc03088b11b7d033e00083990c921f4c4f0878f10221f5415b80cf16dd03062a2801f09ce24ba001c00300b502c636882cf00021b4401982f71f561e7c02e80330982372a057c0251bc237540b18dec80db0b4c16a8dd280c700cc014405b9b4201746e34045825205b4078404185ee00ce020801f0c1200940198041003e373402d8127008a2b446f14045804a00cc0318de50082007c6e6805b024e16d4022827f1bc1018e01280330082007c6e6805b024e0f8a02dc0330082009402d806300b23792031c025006617046de405b800201040198025199a376c0228de10762377c253831f1a71011600080250066376c2e98fdc8067174c0198155000200cc020801f0ba600943048dcf07e20114667812703990116000801f049a280c66783f11b9d00ce022805b059e00ca02dcdf10b8236fa022c059008100ce2778032808300940208dad008a36ac1b88dae808b01046d7804100b636c40008041008a0d842aa8db280b7000402080251b5a174c0988041004a2f8a022c0411b5e01040228db5004a0b3c6d64045808236dc2da80251b5a174c0aa8dae808700041f940418026030201cc12701e500de45080df1142055c2b583b48003000401b81fd00b500de2a080090002004c0314001800203a42a08eb4800300040208537003e01145a8886b114205b401b80388083139c00f4037914205a406f817f02ad006e00d80f0805b367c6cc8da104ca368a00dc4e7015d000601680ed06b6035c0588541006e000416a801b09ea0422000c0ed01ba0d6c07580d7016222842a0844d006e000429b8041092e174c238806d05fa07e40298043069621fa036c44d0ba6180c075401b81da0d6c075844d006e0b4c00d84ed151a01b2084c5391ec903b6012806c81d7007c06b84671d6a119c00f80d70a7a3aea06bc44d002607f42a085391d5100de01b805a819335ec0128d8880cb139c0b6855f0ed9016e07483dc806f00dc075805b0026032409b827f01ae14f40328eba81af004c75a806584f6019406b40c9806e03ac02d801319ee14f40768cfa806f016c29b803701d6004c05880c902da139c0ab8bad0302098c0a2403781d6016c009821b043a02c401b80c881db139c02240eb8a6e016c06280eb024a09fc0df40eb80b614dc06288a101be03ac0ab81be81d722840bf82930ad606fa06fc21b180503164508127109607a402b84cd0e2a04340bf814d02a60a4c532823b07c63fba02dc0c50a82007c02d8004818b07f406280071085036e04682f88193150467b40c580fa2d12058c53904ed02be091817313ed015e0938056815b018476040a98d42017416340a586e23ac204ec44f1ddd026e6b68d6708ae330204cc5b11f290256009807c80f7084c2e1807a8127024c240408f822a0b4c3c680d0808f171c023407f864205ba03dc5b91c0d00de273803680ef02c45f84067868211a201bc29302e62eb200ec2bb057a00c41688a7f19960d1c687401787ea1202009c013003a00a400680670032005a014c4eb006d00666118eeb0b6e3b9a00bc067003a009400680191dba003400e8025002d00660068077002600a400e80f7003101de009800d00ce01dc7758edf0a8636ec71a86ef00e501de03b802880cf0074012801300ce01ec27584e709c201fc25284e3018a0fe416884c909a2104c1ea83a3085a3f7c071407f80f6004c033801d004a01fc77c84e71de614ec3e987db09d63bd42708ef11f56208c3ec85e50f061a7c61f8c3b09a203646b18c13064e0a7c1d280990aba0e840ae85010a0a10b42f584bb035628ea03fc01d00f6138427384d100ce004c04d807f099609b43c18d651dfe258477e407f9b7e37140c88dc280f7019c00e8025002600dc03f8ef91ac63bd42db807b1c6d01fe0148013003a00dc03f803f00f101fe033807f00260f7203fc06713c23eb4014801d004a015c0888a3b039e1ea41ea888f057901ee0ba8eec80cf01940338029003a00940098bb7006e01fc29b80db02da01ea03fc0670052004c00e8025006e037c02b803f02220322033c06500cd006627084d1099e00940468019039a10cc09b803f00fe0292033c029003a004c570803700ee019c0d1403795c22d44206803680ef2b8406b801d002603dc046805700fe2e7c01f81110276081403b853702b2096c04e4077801a28ec0e781d50f520f544588452807f0b6428383f50242430201bc3c903962f1201ac283011d00a601484e709d6134400e8013001a)) (q (ReplayFast.packedGroup 6 0x3cc07a8ff9173e05fc0888103010a0244107802b001701a406b870100ba35946df800b1a01006e022801f002a00e426680ac802b007c02288a1002a02341174015803e071402288a1038e0a4c00d817f009e005200dc01f008a13d4014836a802b007c0e58003008a00dc00a88a1038e071414980a900ee01140bf801f0042039c2c1801b00110086022817f02b200840044029808a041400f4015808a007c45081c7038a0054149402190aa006e02e8eed111e3c146808efd019a3c0a00ac17f09a624a2001c045003e00845f68029114202a4016827902d62b8400d8a4114ca28cc2668003002a094402781e702fa014c0a98091048e03e402c802f852e1ac40598242802b133c2668045003e0364017885100ca12bc1b78445002a0654266803500be026c09b857c8137066c6a983eb12cd00d601a8d891ace35341718d86806b133409b854d1e6a052c79d402f832a035c20a857d0f06033c25e8219083d00b600f8021006a01140548bed11420a4c5cf810b02fe0784494808d0122083c33384cd01ea3fe40b6802d00572bc417383a90d56014c14b86cd005500b600f8021008a228401a829302fe24a426680f502da056c0f081070222199c5cf808d02162fb4014802f032a00b404d805f1aee3d442638f4e8137396c6a484c71cb900b60ca80a120da017c0168cc6805f00a400f80450216065401088a1006a0a4c0bf8929099a03d40ad81e10cce2e7c0468bed01ae01b43c184150afa033c017809a80b303e43698f98804302a40148045003e22840e281c70526072c43580370216065401084d309f601dc20a888f16061a4402c4077808a05fc00f88a101be2e740ac826701ce041a02cc41b1c890086010804480af01dc14b83bd08460f94099842a8053011400f803710d6228405d80a900b2015c301866b004a014c1e08029014d02ee022801f114200944358037099a02b4276805309d6134402c866b0782029a056c01f008a22840f481270e2a05fc0a68293038e03ba053c15505ee006409c809e806f007c022886b114205b42738b510176029c3938037018502a600f804509aa134403fc02102d10166012801f008a21ac02c88a10c0619ac03f81b906ae014c2a480c480a70cc402982fd01f501fe012802900f201fc1a3814280ff019c3cf80250706153c03f8d49156e0322053c01f008a05b42738b5101d21c9c01b401f803e01160548025008a3acc012804500ba3892051c5b301da1164605404b86860c7414084c318161e6c2d983d51f8a0692022c0a3008a0b3c0254045814601142d985b50b76356c75f81450a0e0f1c7584045808a028c44081550ba602b4052c43b0009011605285d3015a17442d980a7004a028c02281311d620a6476241318c5a04c405140a5814e04fc2dd80a50145029e05180a70682055409785b70b6a16ec75c80ad105a3afa0a2c31f06820bfc0aa40a7814616cc06b8fdb014e356c02e8d42818f133414181dd018d04264a480e0815b051476380ad004a3b3405181090b660cbc6af41099abe051476380ad01460c7c084830f0239051605680251d9a028c0a2862c818b031400f4045808a2f8a05bc3670891027e04f80b6828b02b41e381310b660e7c1ff83a0815b02b476c410d9d4e004c765410b914213e40ef410581ce0434082810a8047004c01181fd1d4d033e7788ef51ac63bdc76e8eed046e16d418f80ce827f0554051411f87a6047a09ec115016904ee2d98295080213dc41e4139868605e2000c001045104de00082c4826b000409a405580020152098c001044104be0008130825b00046164129800209b2092c0011151048e00083c28103000404041218002266a08ec0010dd102d600080b48233000424841098002179a078c0011f7d03b6000906881d700045be40dd800208b2066c00114a902fe00080be8197000418140c18002160204ec0011669025e0008acc810700043eb407b80021f4a036c0010f99019e0008faa80c70004340404b9d7a0174717404980020e52023c00107e101161a583471d9100ce0008b7a8047011c04e401d857a0c3415c4003803e13340018a65029a1c52001c01f09d6012c02d84e1000600741d5800100c2008a00ec01f09da4112001c001003e13ac02584e109da000c6688dd11bea08d42534003806600740018dbd0066007400186d4803b007402d8063003d00ce019801d00b60374024804480cb214427d895106aa12b435c88de8093007c5af8048808b033400f80c10325000e00e805b000613e45774003803e007402d80330566000c02280010092018469d8cd11ba2019c6f440458566000c6e58dc11b920d4c6df4033803a016c096801e803b007c273805700f600cc2eb82f70106007c02288a10a8e019404b801d046203a200ec0010066175c17b82b309961e3c00e83d501d6000403685d700660bdc4cd83a50cc5025e0008cbd199e0d044578315063e032c665407b81060acc00180ed003e21ac2eb807b012e094c0308cd106d237d204bcdcb012e3702076c01f09ce015a075cccb1b9e0da46e940d78002132a041c08301ae007c2eb886b019a03a2060c4fb01820cd424784ad11bd03a6273816d0a8e2b8a06bc01f01ae0ab4092803681af13ec00f8b751096007c02280cd03c204942a284e7024605cc21b4045803e139c02240838106) (q (ReplayFast.packedGroup 6 0x6bc00dc3df03b21bec3dc401985a60064090801905a60e3c84d401987160b4c1c38032802f0c7c1f38218802b000c0068c01000200547778001000603dc030810d18e631bc6bb802303fa3d5403380d701061e7c3c187411e860c7c3db80dd01d6025c205847706be10bc3df87c30f8e0ee41d981bb1f2a034416d401580022984793400b802633cc0fe8d0c801307041d986f90ec500060158003001a002c00480010032009402a8ee680170024012800106860064001801509aa13442d985cd01e200c40058f12802b0094000800900361bc41a18003002a0064094812f01460c7c0bd86ed03a60c6a000c0010032000c012802903fa002402d89c9004e37146dd8037002d009e00c805b0b9a009400481550032016c00a8003005207f406985c511c606c40d98a1d1c0100060018013004a00040588004802f034c17d40018032009400483430002005c094811b0b9a0c846b640178002005c00c8003004e00347734027804a01540044001805e0094014800900361c4c1a18003003e00c4000812d0236130c7d6847506420c641f4840500ba02d401a811305ba1e4c3cc83630e36014401d803d04aa02f200ac0250012135c01c802702520054017c041002f00940238008802b135c00480290072009401381290686005426784d30032000c0fe82d9085a2d9c3ce80171392002c0bd88f909c5005e01480150a0e0e9401c8009004a009c1a182d9085a2d9c3cd8fc51f6a006400181fd1dce005c0bd88f91dc5009e01c801509ae00640128003005207f4004805b1392009c6dd8017005d009e00c805b139200a400181fd007e009c6ec403f8b8a010a01cc547000600a40fe8039008a37142e28e02807300542a384d7009600240128019000600a40fe822b022a00e401f8d2c807300a40018117022200940fe800900723e242e28128809700542a384d700320094001802903fa002478c80170456045c78840158a8e135c0128003005207f400480210096371478e80151e35012e025802109ae000c012802903fa0024018807b01ae04a47d687ed104a3f6c6e58dc91772053c0d0404b8042151c0018025005207f400480d300f2006c4e4817b0de202dc07f81d300963c6a023c31d014501162a384d70032002402d8d3d023a02ba013c0090a0e0e9401482d9085a11cc2e88019004a000c0fe85970b8a363c05580268083000c01481fd001a308c2d183668033000c0098009000a0084014802503fa006406b806d1fb63fd40068041011e011409a8dcb02ea34da020c003002600240028021004a00a40fe8eeb00e636ea00cc009000600a42eb802503fa01e4020803f0686003404f81790031011667e8d0d02ea3302021c00902aa0096012802b8056000a012c025000600a40fe8009001a3b7402185cd0792141c25f80448087000c0068029004a010c778811703fa3be400980f71dea16dc0238ef70196036c11b404780860094001800d1dba3bc401481fd0a0e00fc1d2812519fd011608e8d628087010c0128003005207f477c84bf0012004c05280d71fb6009400486431b79010e001802903fa00941e984f10086073c77c8ef305b202e421686bd01563bd42db869f00f620940314043800600a40218003005207f40128ef9002e05c2021c119000600a40fe8025007e33fa01cc9c9000600a40fe80250126000c01481fd09ba120408f81a907da0f941134027800600a40fe80271b1900de0128dbd0052002400183d3005f14bc6e140298006004c0c340278006010c01387410de23e540d78358801300840018071001200e426b80371dfe000c01781fd0052038c11f89c91dbe011400b8efc808b045c168855914a21e1c22587de8073000c01780371dfe07f401480390b66038c11f89c911c63b7c77e8117004e1d040444039800601c4004c02f006e3bfc01c85cd1e0200246b24039805e00dc77f80830e821c2c0148047024634041668d6502c20c9c0844037800600bc0fe80290a8e00dc4e485cd00423c1476f80450062010c3f68efd11c600e47814045805e00dc4e480211dbe000c0fe8547005208fc4718efd022e03546df40378042000c01781fd01c600dc041874100621f540148f01008a045c168809901810116014802f000607f40718f0500621fb477e83d31e06000c01cc28b1b7d00de001802100e100d605f8002805f00a4016c095000500ae00984fc805300940f140218006004c233401f827a000a00dc3430f221e8c04187e716ce16cc0a7401582f628140a7829a8017020402d400980da3fd40b0832700ea03942f4809c8007007c0228003018e40aa001c01b008a007c00a8bed0152008401584ed005a05ac07780030016040402680088017000c02780448013007c00a80a9005201145f684cf09da0024123816b01de09e401b88a102a6040402980f900b202440174009808a007c00a8bed05fa05ac0778037114201ac037823301660564080805308b6015c2ff4003802a007c016816b01de04440228003015200840148009003600d4080800b010a10a201ac003008a007c00a802d005605ac0778111099e02a401080290012006c450810f02b20a9c0358085001500b6010801f008a2284124402b8042007c03f8044805313ac520815109b100860018009002a02a400d8045003e00dc5f688a1099a13ec27c8ae102d2) (ReplayFast.packedGroup 4 0x3001a00042be8001000a000c01080070016340c68082e51981001e0008003000e00540048efb075a359a004c0010006001c00a800903fa003c0a080d701061e3c378888f0039003e003848500290026001801300fa33cc0038014800b00140078017000600a40fe8009000a007c6b881b51ad500260008029000607f40028009002a004c09d80d700da3fd402f87950255003e3ee80058002002400a8003001e07f4009800500220bc4787801902760a5478484f701150066000831280230004001800f022a02d477d400f80120054001801306550026001801300fa008c00c82d3000604540078923009224e43c3879108aa1bf47fa86f10022034407080fd081e07bc2f08225035e0022007c0030046006400782d3004a0a7c22a80310e7203442f0811503e6004438086fd0e961e1c5b880fd0576093c0f5861d035e100c23d801a801f0b4c00180190046009414f81151f5a1bfc7d182bb0422004400780fd080611ec01384790e3e021a013c0011779009608a82d30efa1e143c18fad0dfe3e8c3a080d70576004407e80d101c21784201847b03de18740d7822507be1e5c0e0402380320b4c001802d0c42155c08a81210d0e19bc3be847b0dfe3e8c0088b7101fa10240f7824f0c3a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37378 : (runProg 6 (evenMask 217) (s37378,get4 s37378 0) p37378).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1.H4 := by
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
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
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
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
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
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1084 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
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
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1257 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1264 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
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
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1479 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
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
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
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
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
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
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1991 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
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
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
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
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2463 := (m.upC 47 0 [45, 63] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2469 := (m.upC 47 0 [39, 15] (by decide))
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
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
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
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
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
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2904 := (m.upC 56 0 [58, 60, 48] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2910 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2911 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2913 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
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
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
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
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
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
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3114 := (m.upC 60 0 [61, 52, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3120 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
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
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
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
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5895 := (m.poolC false [12] [15, 63] 1 0 (by decide))
  have Z5922 := (m.poolC false [36] [15, 63] 0 1 (by decide))
  have Z5926 := (m.poolC false [40] [15, 63] 0 1 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5957 := (m.poolC false [3, 6] [15] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 6] [63] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 12] [63] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [63] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 60] [63] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 24] [63] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [63] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [63] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 24] [63] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6143 := (m.poolC false [6, 40] [63] 0 0 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6305 := (m.poolC false [12, 24] [15] 0 0 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6307 := (m.poolC false [12, 24] [63] 0 0 (by decide))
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
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6329 := (m.poolC false [12, 53] [15] 0 0 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6331 := (m.poolC false [12, 53] [63] 0 0 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 24] [63] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6496 := (m.poolC false [24, 33] [63] 0 1 (by decide))
  have Z6497 := (m.poolC false [24, 34] [15] 0 0 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6499 := (m.poolC false [24, 34] [63] 0 0 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [15] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [15] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6573 := (m.poolC false [34, 40] [15] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 40] [63] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6630 := (m.poolC false [40, 51] [15] 1 0 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6642 := (m.poolC false [40, 57] [15] 1 0 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6702 := (m.poolC false [57, 58] [15] 1 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 60] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 60] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [12, 36, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [12, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 51, 60] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 60] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 60] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 60] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 60] [] 0 0 (by decide))
  intro h9 h50 h51 h55 h69 h74 h75 h85 h89 h119
  have u9 := posOk (f:=f) (i:=9) ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mpr h9)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u69 := posOk (f:=f) (i:=69) ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mpr h69)
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u9 (R u1 Z5 1) 9)
  have u3 := (R u9 (R u1 Z9 1) 9)
  have u5 := (R u9 (R u1 Z12 1) 9)
  have u17 := (R u9 (R u1 Z15 1) 9)
  have u33 := (R u9 (R u1 Z16 1) 9)
  have u66 := (R u69 (R u65 Z20 65) 69)
  have u67 := (R u69 (R u65 Z24 65) 69)
  have u73 := (R u69 (R u65 Z28 65) 69)
  have u81 := (R u69 (R u65 Z29 65) 69)
  have u97 := (R u69 (R u65 Z30 65) 69)
  have u70 := (R u85 (R u69 (R u65 Z226 65) 69) 85)
  have u71 := (R u85 (R u69 (R u65 Z232 65) 69) 85)
  have u77 := (R u85 (R u69 (R u65 Z237 65) 69) 85)
  have u101 := (R u85 (R u69 (R u65 Z239 65) 69) 85)
  have u10 := (R u74 Z459 74)
  have u11 := (R u75 Z512 75)
  have u21 := (R u85 Z1042 85)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s37378 := ⟨⟨⟨⟨⟨⟨Z141,Z3842,Z141,Z141⟩,⟨(R u96 Z1445 96),Z5528,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2242,(R Z6344 u77 77),Z2242,Z2242⟩,⟨Z2993,(R Z7162 u71 71),Z2993,Z2993⟩⟩,⟨⟨(R u75 (R (R Z562 u67 67) u73 73) 75),Z4863,(R u75 (R (R Z562 u67 67) u73 73) 75),(R u75 (R (R Z562 u67 67) u73 73) 75)⟩,⟨(R u96 Z1647 96),Z5702,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u48 Z2409 48),Z6596,(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3126,(R Z7478 u77 77),Z3126,Z3126⟩⟩,⟨⟨Z967,Z5170,Z967,Z967⟩,⟨Z1869,Z5819,Z1869,Z1869⟩,⟨Z2645,(R (R Z6831 u89 89) u101 101),Z2645,Z2645⟩,⟨Z3357,(R (R Z7709 u89 89) u101 101),Z3357,Z3357⟩⟩,⟨⟨(R (R Z1199 u71 71) u119 119),Z5349,(R (R Z1199 u71 71) u119 119),(R (R Z1199 u71 71) u119 119)⟩,⟨Z2079,Z6026,Z2079,Z2079⟩,⟨Z2786,(R Z7016 u70 70),Z2786,Z2786⟩,⟨Z3637,Z7826,Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R Z193 u66 66),Z3868,(R Z193 u66 66),(R Z193 u66 66)⟩,⟨(R u32 Z1520 32),Z5562,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u112 Z2280 112),(R Z6408 u89 89),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨(R Z3020 u51 51),(R (R Z7412 u77 77) u89 89),(R Z3020 u51 51),(R Z3020 u51 51)⟩⟩,⟨⟨(R u9 Z631 9),Z4902,(R u9 Z631 9),(R u9 Z631 9)⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),Z5738,(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,⟨(R u48 Z2462 48),Z6648,(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3179,(R Z7520 u89 89),Z3179,Z3179⟩⟩,⟨⟨Z1015,Z5202,Z1015,Z1015⟩,⟨Z1934,Z5845,Z1934,Z1934⟩,⟨Z2670,(R Z6862 u101 101),Z2670,Z2670⟩,⟨Z3436,(R Z7731 u89 89),Z3436,Z3436⟩⟩,⟨⟨(R u96 Z1241 96),Z5389,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R (R Z2134 u73 73) u97 97),(R Z6084 u70 70),(R (R Z2134 u73 73) u97 97),(R (R Z2134 u73 73) u97 97)⟩,⟨(R u55 Z2843 55),(R (R Z7079 u71 71) u77 77),(R u55 Z2843 55),(R u55 Z2843 55)⟩,Z3668⟩⟩,⟨⟨⟨Z353,Z3886,Z353,Z353⟩,⟨(R u96 Z1561 96),Z5597,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨Z2333,(R Z6500 u89 89),Z2333,Z2333⟩,⟨Z3049,(R (R Z7441 u77 77) u89 89),Z3049,Z3049⟩⟩,⟨⟨(R Z749 u11 11),Z5062,(R Z749 u11 11),(R Z749 u11 11)⟩,⟨Z1797,Z5766,Z1797,Z1797⟩,⟨(R u112 Z2483 112),(R (R Z6720 u70 70) u89 89),(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨(R u55 Z3225 55),(R Z7587 u89 89),(R u55 Z3225 55),(R u55 Z3225 55)⟩⟩,⟨⟨Z1037,Z5257,Z1037,Z1037⟩,⟨(R u55 Z1989 55),Z5870,(R u55 Z1989 55),(R u55 Z1989 55)⟩,⟨(R u55 (R u49 Z2693 49) 55),(R (R Z6932 u70 70) u77 77),(R u55 (R u49 Z2693 49) 55),(R u55 (R u49 Z2693 49) 55)⟩,⟨Z3496,Z7768,Z3496,Z3496⟩⟩,⟨⟨(R Z1330 u10 10),Z5408,(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨Z2168,(R Z6146 u71 71),Z2168,Z2168⟩,⟨(R u49 Z2908 49),(R (R Z7121 u71 71) u89 89),(R u49 Z2908 49),(R u49 Z2908 49)⟩,Z3759⟩⟩,⟨⟨⟨(R u9 (R u1 Z426 1) 9),Z4798,(R u9 (R u1 Z426 1) 9),(R u9 (R u1 Z426 1) 9)⟩,⟨(R u96 Z1602 96),Z5661,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u112 Z2376 112),Z6548,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3104,(R Z7459 u77 77),Z3104,Z3104⟩⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z5113,(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨Z1846,Z5792,Z1846,Z1846⟩,⟨(R u113 Z2552 113),(R Z6783 u77 77),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨(R u112 (R u96 Z3300 96) 112),(R Z7690 u89 89),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨Z1114,Z5298,Z1114,Z1114⟩,⟨(R u48 Z2038 48),(R Z5972 u77 77),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R Z2757 u50 50),(R (R Z6982 u70 70) u89 89),(R Z2757 u50 50),(R Z2757 u50 50)⟩,⟨Z3566,(R Z7801 u101 101),Z3566,Z3566⟩⟩,⟨⟨(R u75 Z1403 75),Z5472,(R u75 Z1403 75),(R u75 Z1403 75)⟩,⟨(R Z2214 u11 11),(R Z6316 u77 77),(R Z2214 u11 11),(R Z2214 u11 11)⟩,⟨Z2956,(R Z7140 u71 71),Z2956,Z2956⟩,Z3800⟩⟩⟩,⟨⟨⟨⟨Z161,Z3849,Z161,Z161⟩,⟨(R u96 Z1452 96),Z5537,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u48 Z2249 48),Z6362,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z2997,(R Z7172 u71 71),Z2997,Z2997⟩⟩,⟨⟨(R Z590 u11 11),Z4874,(R Z590 u11 11),(R Z590 u11 11)⟩,⟨(R u96 Z1651 96),Z5707,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2429 112),(R Z6608 u101 101),(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3133,(R Z7486 u77 77),Z3133,Z3133⟩⟩,⟨⟨(R Z984 u81 81),Z5181,(R Z984 u81 81),(R Z984 u81 81)⟩,⟨Z1879,Z5827,Z1879,Z1879⟩,⟨(R (R Z2649 u50 50) u51 51),(R Z6836 u89 89),(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩,⟨Z3378,(R Z7713 u89 89),Z3378,Z3378⟩⟩,⟨⟨(R u32 Z1210 32),Z5361,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R u9 Z2090 9),(R (R Z6044 u70 70) u77 77),(R u9 Z2090 9),(R u9 Z2090 9)⟩,⟨(R u55 Z2795 55),(R Z7021 u70 70),(R u55 Z2795 55),(R u55 Z2795 55)⟩,⟨Z3644,Z7836,Z3644,Z3644⟩⟩⟩,⟨⟨⟨Z267,Z3873,Z267,Z267⟩,⟨(R u32 Z1532 32),Z5566,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u112 Z2287 112),(R Z6420 u101 101),(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3030,(R Z7416 u77 77),Z3030,Z3030⟩⟩,⟨⟨Z679,Z4935,Z679,Z679⟩,⟨Z1752,Z5744,Z1752,Z1752⟩,⟨(R u48 Z2471 48),Z6668,(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3189,(R Z7541 u101 101),Z3189,Z3189⟩⟩,⟨⟨Z1019,Z5211,Z1019,Z1019⟩,⟨Z1962,Z5852,Z1962,Z1962⟩,⟨Z2674,Z6868,Z2674,Z2674⟩,⟨Z3454,Z7736,Z3454,Z3454⟩⟩,⟨⟨(R u96 Z1247 96),Z5394,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2141,(R (R Z6110 u71 71) u77 77),Z2141,Z2141⟩,⟨Z2879,(R (R Z7096 u71 71) u89 89),Z2879,Z2879⟩,Z3708⟩⟩,⟨⟨⟨Z359,Z4768,Z359,Z359⟩,⟨(R u32 Z1574 32),Z5617,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R (R Z2345 u77 77) u101 101),(R Z6508 u89 89),(R (R Z2345 u77 77) u101 101),(R (R Z2345 u77 77) u101 101)⟩,⟨Z3054,(R (R Z7445 u77 77) u101 101),Z3054,Z3054⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5069,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R (R Z1815 u67 67) u97 97),Z5777,(R (R Z1815 u67 67) u97 97),(R (R Z1815 u67 67) u97 97)⟩,⟨(R u49 Z2499 49),(R (R Z6737 u71 71) u89 89),(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3249,(R Z7597 u101 101),Z3249,Z3249⟩⟩,⟨⟨Z1041,Z5267,Z1041,Z1041⟩,⟨(R u55 Z1994 55),(R Z5895 u77 77),(R u55 Z1994 55),(R u55 Z1994 55)⟩,⟨(R u113 (R u85 Z2725 85) 113),(R (R Z6937 u70 70) u77 77),(R u113 (R u85 Z2725 85) 113),(R u113 (R u85 Z2725 85) 113)⟩,⟨Z3503,(R Z7773 u101 101),Z3503,Z3503⟩⟩,⟨⟨(R u74 Z1352 74),Z5412,(R u74 Z1352 74),(R u74 Z1352 74)⟩,⟨(R u74 Z2172 74),(R Z6162 u71 71),(R u74 Z2172 74),(R u74 Z2172 74)⟩,⟨(R u113 Z2921 113),(R (R Z7126 u71 71) u89 89),(R u113 Z2921 113),(R u113 Z2921 113)⟩,Z3763⟩⟩,⟨⟨⟨(R u74 Z504 74),Z4822,(R u74 Z504 74),(R u74 Z504 74)⟩,⟨(R u96 Z1606 96),Z5680,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u112 Z2386 112),Z6564,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3108,(R (R Z7463 u77 77) u101 101),Z3108,Z3108⟩⟩,⟨⟨Z922,Z5137,Z922,Z922⟩,⟨Z1852,Z5801,Z1852,Z1852⟩,⟨(R u113 Z2556 113),(R Z6787 u77 77),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3318,(R Z7695 u89 89),Z3318,Z3318⟩⟩,⟨⟨(R u85 Z1125 85),Z5304,(R u85 Z1125 85),(R u85 Z1125 85)⟩,⟨(R u48 Z2048 48),Z5994,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z2771,(R (R Z6986 u70 70) u89 89),Z2771,Z2771⟩,⟨Z3579,(R Z7806 u101 101),Z3579,Z3579⟩⟩,⟨⟨(R Z1408 u89 89),Z5482,(R Z1408 u89 89),(R Z1408 u89 89)⟩,⟨(R u75 Z2224 75),(R Z6322 u77 77),(R u75 Z2224 75),(R u75 Z2224 75)⟩,⟨Z2965,(R (R Z7145 u71 71) u101 101),Z2965,Z2965⟩,Z3816⟩⟩⟩,⟨⟨⟨⟨(R (R Z165 u2 2) u3 3),Z3855,(R (R Z165 u2 2) u3 3),(R (R Z165 u2 2) u3 3)⟩,⟨Z1466,Z5547,Z1466,Z1466⟩,⟨(R u48 Z2259 48),Z6376,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3002,(R Z7402 u77 77),Z3002,Z3002⟩⟩,⟨⟨(R u75 (R u74 Z595 74) 75),Z4881,(R u75 (R u74 Z595 74) 75),(R u75 (R u74 Z595 74) 75)⟩,⟨(R u96 Z1655 96),Z5716,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2433 112),(R Z6624 u101 101),(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3152,Z7494,Z3152,Z3152⟩⟩,⟨⟨Z989,Z5186,Z989,Z989⟩,⟨(R (R Z1896 u5 5) u33 33),Z5831,(R (R Z1896 u5 5) u33 33),(R (R Z1896 u5 5) u33 33)⟩,⟨Z2659,Z6843,Z2659,Z2659⟩,⟨Z3388,(R Z7718 u89 89),Z3388,Z3388⟩⟩,⟨⟨(R u32 Z1218 32),Z5372,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u9 Z2102 9),(R (R Z6060 u70 70) u89 89),(R u9 Z2102 9),(R u9 Z2102 9)⟩,⟨(R u55 Z2803 55),(R (R Z7068 u71 71) u77 77),(R u55 Z2803 55),(R u55 Z2803 55)⟩,Z3651⟩⟩,⟨⟨⟨Z308,Z3877,Z308,Z308⟩,⟨(R u96 Z1546 96),Z5576,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2309,Z6432,Z2309,Z2309⟩,⟨Z3034,(R Z7421 u77 77),Z3034,Z3034⟩⟩,⟨⟨(R Z697 u10 10),Z5007,(R Z697 u10 10),(R Z697 u10 10)⟩,⟨(R (R Z1763 u66 66) u97 97),Z5749,(R (R Z1763 u66 66) u97 97),(R (R Z1763 u66 66) u97 97)⟩,⟨(R u112 Z2475 112),Z6688,(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3194,(R Z7578 u89 89),Z3194,Z3194⟩⟩,⟨⟨Z1025,Z5230,Z1025,Z1025⟩,⟨(R (R Z1973 u70 70) u101 101),Z5862,(R (R Z1973 u70 70) u101 101),(R (R Z1973 u70 70) u101 101)⟩,⟨Z2678,Z6882,Z2678,Z2678⟩,⟨Z3462,(R Z7746 u101 101),Z3462,Z3462⟩⟩,⟨⟨(R u9 Z1264 9),Z5399,(R u9 Z1264 9),(R u9 Z1264 9)⟩,⟨(R Z2158 u10 10),(R (R Z6126 u71 71) u89 89),(R Z2158 u10 10),(R Z2158 u10 10)⟩,⟨Z2892,(R Z7101 u71 71),Z2892,Z2892⟩,Z3715⟩⟩,⟨⟨⟨Z379,Z4779,Z379,Z379⟩,⟨(R u32 Z1578 32),Z5629,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u48 Z2350 48),(R Z6528 u89 89),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3078,(R Z7450 u77 77),Z3078,Z3078⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5080,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1821,Z5782,Z1821,Z1821⟩,⟨(R u113 Z2508 113),(R Z6741 u71 71),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3260,(R Z7607 u101 101),Z3260,Z3260⟩⟩,⟨⟨(R u85 (R u69 Z1078 69) 85),Z5277,(R u85 (R u69 Z1078 69) 85),(R u85 (R u69 Z1078 69) 85)⟩,⟨(R (R Z2025 u71 71) u101 101),Z5934,(R (R Z2025 u71 71) u101 101),(R (R Z2025 u71 71) u101 101)⟩,⟨Z2743,(R (R Z6941 u70 70) u77 77),Z2743,Z2743⟩,⟨Z3512,Z7777,Z3512,Z3512⟩⟩,⟨⟨Z1362,Z5416,Z1362,Z1362⟩,⟨(R u74 Z2182 74),(R Z6298 u77 77),(R u74 Z2182 74),(R u74 Z2182 74)⟩,⟨(R u113 Z2933 113),(R Z7130 u71 71),(R u113 Z2933 113),(R u113 Z2933 113)⟩,Z3769⟩⟩,⟨⟨⟨(R u74 (R (R Z510 u66 66) u73 73) 74),Z4841,(R u74 (R (R Z510 u66 66) u73 73) 74),(R u74 (R (R Z510 u66 66) u73 73) 74)⟩,⟨(R u32 Z1628 32),Z5685,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u112 Z2390 112),Z6574,(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3114,(R Z7468 u77 77),Z3114,Z3114⟩⟩,⟨⟨(R (R Z932 u66 66) u81 81),Z5147,(R (R Z932 u66 66) u81 81),(R (R Z932 u66 66) u81 81)⟩,⟨Z1858,Z5810,Z1858,Z1858⟩,⟨(R u113 Z2603 113),(R Z6792 u77 77),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3328,(R Z7699 u89 89),Z3328,Z3328⟩⟩,⟨⟨Z1134,Z5309,Z1134,Z1134⟩,⟨(R u112 Z2064 112),Z6002,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z2776,(R (R Z6991 u70 70) u89 89),Z2776,Z2776⟩,⟨Z3616,(R Z7811 u101 101),Z3616,Z3616⟩⟩,⟨⟨(R u32 Z1420 32),Z5497,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2229,(R Z6328 u77 77),Z2229,Z2229⟩,⟨Z2982,(R (R Z7150 u71 71) u101 101),Z2982,Z2982⟩,Z3823⟩⟩⟩,⟨⟨⟨⟨(R (R Z188 u66 66) u67 67),Z3861,(R (R Z188 u66 66) u67 67),(R (R Z188 u66 66) u67 67)⟩,⟨(R Z1490 u21 21),Z5554,(R Z1490 u21 21),(R Z1490 u21 21)⟩,⟨(R u112 Z2273 112),Z6396,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3011,(R Z7406 u77 77),Z3011,Z3011⟩⟩,⟨⟨(R u9 Z624 9),Z4892,(R u9 Z624 9),(R u9 Z624 9)⟩,⟨Z1712,Z5727,Z1712,Z1712⟩,⟨(R u112 Z2437 112),Z6636,(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3156,(R Z7515 u89 89),Z3156,Z3156⟩⟩,⟨⟨Z999,Z5192,Z999,Z999⟩,⟨Z1927,Z5836,Z1927,Z1927⟩,⟨Z2663,(R Z6856 u101 101),Z2663,Z2663⟩,⟨Z3397,(R Z7724 u89 89),Z3397,Z3397⟩⟩,⟨⟨(R u96 Z1232 96),Z5380,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2115,(R (R Z6072 u70 70) u101 101),Z2115,Z2115⟩,⟨(R u55 (R Z2810 u51 51) 55),(R (R Z7073 u71 71) u77 77),(R u55 (R Z2810 u51 51) 55),(R u55 (R Z2810 u51 51) 55)⟩,Z3660⟩⟩,⟨⟨⟨(R (R Z321 u3 3) u5 5),Z3881,(R (R Z321 u3 3) u5 5),(R (R Z321 u3 3) u5 5)⟩,⟨(R u96 Z1557 96),Z5582,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨Z2314,(R Z6496 u89 89),Z2314,Z2314⟩,⟨Z3045,(R (R (R Z7436 u77 77) u89 89) u101 101),Z3045,Z3045⟩⟩,⟨⟨Z738,Z5052,Z738,Z738⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),Z5757,(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2479 112),Z6710,(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3208,(R Z7582 u89 89),Z3208,Z3208⟩⟩,⟨⟨Z1030,Z5242,Z1030,Z1030⟩,⟨Z1977,Z5866,Z1977,Z1977⟩,⟨(R u55 (R u49 Z2682 49) 55),(R (R Z6892 u70 70) u71 71),(R u55 (R u49 Z2682 49) 55),(R u55 (R u49 Z2682 49) 55)⟩,⟨Z3489,Z7752,Z3489,Z3489⟩⟩,⟨⟨Z1312,Z5404,Z1312,Z1312⟩,⟨(R Z2162 u10 10),(R Z6136 u71 71),(R Z2162 u10 10),(R Z2162 u10 10)⟩,⟨(R u49 Z2901 49),(R Z7106 u71 71),(R u49 Z2901 49),(R u49 Z2901 49)⟩,Z3724⟩⟩,⟨⟨⟨(R Z404 u71 71),Z4791,(R Z404 u71 71),(R Z404 u71 71)⟩,⟨(R u32 Z1582 32),Z5649,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u48 Z2361 48),(R Z6540 u101 101),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3099,(R Z7454 u77 77),Z3099,Z3099⟩⟩,⟨⟨Z883,Z5087,Z883,Z883⟩,⟨Z1839,Z5787,Z1839,Z1839⟩,⟨(R u113 (R (R Z2521 u81 81) u97 97) 113),(R Z6747 u71 71),(R u113 (R (R Z2521 u81 81) u97 97) 113),(R u113 (R (R Z2521 u81 81) u97 97) 113)⟩,⟨(R u48 (R u32 Z3274 32) 48),Z7617,(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨(R u85 (R Z1090 u81 81) 85),Z5291,(R u85 (R Z1090 u81 81) 85),(R u85 (R Z1090 u81 81) 85)⟩,⟨(R (R (R Z2029 u71 71) u101 101) u119 119),(R Z5958 u71 71),(R (R (R Z2029 u71 71) u101 101) u119 119),(R (R (R Z2029 u71 71) u101 101) u119 119)⟩,⟨Z2750,(R (R Z6948 u70 70) u89 89),Z2750,Z2750⟩,⟨Z3533,Z7795,Z3533,Z3533⟩⟩,⟨⟨(R Z1383 u11 11),Z5429,(R Z1383 u11 11),(R Z1383 u11 11)⟩,⟨Z2201,(R (R Z6308 u77 77) u89 89),Z2201,Z2201⟩,⟨Z2947,(R Z7136 u71 71),Z2947,Z2947⟩,Z3793⟩⟩,⟨⟨⟨(R u75 Z557 75),Z4854,(R u75 Z557 75),(R u75 Z557 75)⟩,⟨(R u96 Z1643 96),Z5692,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u48 Z2405 48),Z6580,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3120,(R Z7473 u77 77),Z3120,Z3120⟩⟩,⟨⟨Z941,Z5164,Z941,Z941⟩,⟨Z1865,Z5814,Z1865,Z1865⟩,⟨(R u113 Z2616 113),Z6811,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3337,(R Z7704 u89 89),Z3337,Z3337⟩⟩,⟨⟨(R u55 Z1155 55),Z5330,(R u55 Z1155 55),(R u55 Z1155 55)⟩,⟨(R u112 Z2071 112),Z6012,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z2782,(R Z7007 u70 70),Z2782,Z2782⟩,⟨Z3620,Z7818,Z3620,Z3620⟩⟩,⟨⟨(R u32 Z1431 32),Z5520,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u75 Z2233 75),(R Z6332 u77 77),(R u75 Z2233 75),(R u75 Z2233 75)⟩,⟨Z2988,(R Z7155 u71 71),Z2988,Z2988⟩,Z3829⟩⟩⟩⟩,⟨⟨⟨⟨⟨Z158,Z3843,Z158,Z158⟩,⟨(R u96 Z1446 96),Z5529,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u48 Z2243 48),(R Z6346 u77 77),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z2994,(R Z7166 u71 71),Z2994,Z2994⟩⟩,⟨⟨(R u75 (R (R Z564 u67 67) u73 73) 75),Z4864,(R u75 (R (R Z564 u67 67) u73 73) 75),(R u75 (R (R Z564 u67 67) u73 73) 75)⟩,⟨(R u96 Z1648 96),Z5703,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u48 Z2410 48),Z6600,(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3130,(R Z7480 u77 77),Z3130,Z3130⟩⟩,⟨⟨Z971,Z5172,Z971,Z971⟩,⟨Z1870,Z5824,Z1870,Z1870⟩,⟨Z2646,(R Z6832 u89 89),Z2646,Z2646⟩,⟨Z3359,(R (R Z7710 u89 89) u101 101),Z3359,Z3359⟩⟩,⟨⟨Z1201,Z5353,Z1201,Z1201⟩,⟨Z2083,Z6028,Z2083,Z2083⟩,⟨(R u55 Z2789 55),(R Z7017 u70 70),(R u55 Z2789 55),(R u55 Z2789 55)⟩,⟨Z3639,Z7830,Z3639,Z3639⟩⟩⟩,⟨⟨⟨Z261,Z3869,Z261,Z261⟩,⟨(R u32 Z1522 32),Z5563,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u112 Z2281 112),Z6410,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨(R Z3021 u51 51),(R Z7413 u77 77),(R Z3021 u51 51),(R Z3021 u51 51)⟩⟩,⟨⟨Z634,Z4903,Z634,Z634⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),Z5741,(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,⟨(R u48 Z2463 48),Z6652,(R u48 Z2463 48),(R u48 Z2463 48)⟩,⟨Z3181,(R Z7521 u89 89),Z3181,Z3181⟩⟩,⟨⟨Z1016,Z5203,Z1016,Z1016⟩,⟨Z1936,Z5846,Z1936,Z1936⟩,⟨Z2671,Z6863,Z2671,Z2671⟩,⟨Z3437,(R Z7732 u89 89),Z3437,Z3437⟩⟩,⟨⟨(R u96 Z1242 96),Z5390,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R (R Z2135 u73 73) u97 97),(R Z6092 u70 70),(R (R Z2135 u73 73) u97 97),(R (R Z2135 u73 73) u97 97)⟩,⟨Z2852,(R (R Z7080 u71 71) u77 77),Z2852,Z2852⟩,Z3670⟩⟩,⟨⟨⟨Z354,Z4760,Z354,Z354⟩,⟨Z1570,Z5600,Z1570,Z1570⟩,⟨(R Z2342 u101 101),(R (R Z6502 u89 89) u101 101),(R Z2342 u101 101),(R Z2342 u101 101)⟩,⟨Z3050,(R (R Z7442 u77 77) u89 89),Z3050,Z3050⟩⟩,⟨⟨(R u75 Z769 75),Z5064,(R u75 Z769 75),(R u75 Z769 75)⟩,⟨Z1799,Z5767,Z1799,Z1799⟩,⟨(R u112 Z2484 112),(R Z6726 u70 70),(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨(R u55 Z3228 55),(R Z7589 u101 101),(R u55 Z3228 55),(R u55 Z3228 55)⟩⟩,⟨⟨Z1038,Z5263,Z1038,Z1038⟩,⟨Z1990,Z5871,Z1990,Z1990⟩,⟨(R u49 Z2698 49),(R (R Z6933 u70 70) u77 77),(R u49 Z2698 49),(R u49 Z2698 49)⟩,⟨Z3498,(R Z7769 u101 101),Z3498,Z3498⟩⟩,⟨⟨(R Z1333 u10 10),Z5409,(R Z1333 u10 10),(R Z1333 u10 10)⟩,⟨(R u74 Z2169 74),(R Z6148 u71 71),(R u74 Z2169 74),(R u74 Z2169 74)⟩,⟨(R u49 Z2910 49),(R (R Z7122 u71 71) u89 89),(R u49 Z2910 49),(R u49 Z2910 49)⟩,Z3760⟩⟩,⟨⟨⟨(R u74 Z497 74),Z4816,(R u74 Z497 74),(R u74 Z497 74)⟩,⟨(R u96 Z1603 96),Z5662,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u112 Z2377 112),Z6552,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3105,(R Z7460 u77 77),Z3105,Z3105⟩⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z5114,(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨Z1847,Z5793,Z1847,Z1847⟩,⟨(R u113 Z2553 113),(R Z6784 u77 77),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨(R u112 (R u96 Z3306 96) 112),(R Z7691 u89 89),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨Z1115,Z5301,Z1115,Z1115⟩,⟨(R u48 Z2044 48),(R Z5986 u89 89),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R Z2759 u50 50),(R (R Z6983 u70 70) u89 89),(R Z2759 u50 50),(R Z2759 u50 50)⟩,⟨Z3569,(R Z7802 u101 101),Z3569,Z3569⟩⟩,⟨⟨Z1404,Z5473,Z1404,Z1404⟩,⟨Z2217,(R (R Z6318 u77 77) u101 101),Z2217,Z2217⟩,⟨Z2958,(R Z7142 u71 71),Z2958,Z2958⟩,Z3810⟩⟩⟩,⟨⟨⟨⟨(R (R Z162 u2 2) u3 3),Z3850,(R (R Z162 u2 2) u3 3),(R (R Z162 u2 2) u3 3)⟩,⟨(R u96 Z1456 96),Z5538,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u48 Z2253 48),Z6364,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z2998,(R Z7398 u77 77),Z2998,Z2998⟩⟩,⟨⟨(R Z591 u10 10),Z4875,(R Z591 u10 10),(R Z591 u10 10)⟩,⟨(R u96 Z1652 96),Z5712,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2430 112),(R Z6612 u101 101),(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3139,(R Z7487 u77 77),Z3139,Z3139⟩⟩,⟨⟨(R (R Z985 u67 67) u81 81),Z5183,(R (R Z985 u67 67) u81 81),(R (R Z985 u67 67) u81 81)⟩,⟨(R Z1892 u33 33),Z5828,(R Z1892 u33 33),(R Z1892 u33 33)⟩,⟨(R (R Z2650 u50 50) u51 51),(R Z6837 u89 89),(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩,⟨Z3380,(R Z7715 u89 89),Z3380,Z3380⟩⟩,⟨⟨(R u32 Z1212 32),Z5362,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R u9 Z2093 9),(R Z6046 u70 70),(R u9 Z2093 9),(R u9 Z2093 9)⟩,⟨(R u55 Z2796 55),(R Z7024 u70 70),(R u55 Z2796 55),(R u55 Z2796 55)⟩,⟨Z3645,Z7847,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R (R Z269 u2 2) u5 5),Z3874,(R (R Z269 u2 2) u5 5),(R (R Z269 u2 2) u5 5)⟩,⟨(R u32 Z1533 32),Z5570,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2292,Z6422,Z2292,Z2292⟩,⟨Z3031,(R Z7417 u77 77),Z3031,Z3031⟩⟩,⟨⟨Z680,Z4948,Z680,Z680⟩,⟨(R (R Z1760 u66 66) u97 97),Z5745,(R (R Z1760 u66 66) u97 97),(R (R Z1760 u66 66) u97 97)⟩,⟨(R u112 Z2472 112),Z6672,(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3190,Z7546,Z3190,Z3190⟩⟩,⟨⟨Z1022,Z5217,Z1022,Z1022⟩,⟨Z1967,Z5855,Z1967,Z1967⟩,⟨Z2675,Z6871,Z2675,Z2675⟩,⟨Z3455,Z7739,Z3455,Z3455⟩⟩,⟨⟨Z1255,Z5395,Z1255,Z1255⟩,⟨Z2144,(R (R Z6112 u71 71) u77 77),Z2144,Z2144⟩,⟨(R Z2888 u119 119),(R Z7097 u71 71),(R Z2888 u119 119),(R Z2888 u119 119)⟩,Z3710⟩⟩,⟨⟨⟨Z360,Z4774,Z360,Z360⟩,⟨(R u32 Z1575 32),Z5621,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R (R Z2346 u77 77) u101 101),(R Z6512 u89 89),(R (R Z2346 u77 77) u101 101),(R (R Z2346 u77 77) u101 101)⟩,⟨Z3074,(R Z7446 u77 77),Z3074,Z3074⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5071,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R (R Z1817 u67 67) u97 97),Z5778,(R (R Z1817 u67 67) u97 97),(R (R Z1817 u67 67) u97 97)⟩,⟨(R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51),(R Z6738 u71 71),(R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51),(R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51)⟩,⟨Z3250,Z7598,Z3250,Z3250⟩⟩,⟨⟨(R u85 Z1070 85),Z5269,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R u55 Z1996 55),(R Z5922 u101 101),(R u55 Z1996 55),(R u55 Z1996 55)⟩,⟨Z2734,(R (R (R Z6938 u70 70) u77 77) u101 101),Z2734,Z2734⟩,⟨Z3505,(R Z7774 u101 101),Z3505,Z3505⟩⟩,⟨⟨(R u74 Z1353 74),Z5413,(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨(R u74 Z2177 74),(R Z6164 u71 71),(R u74 Z2177 74),(R u74 Z2177 74)⟩,⟨(R u113 Z2924 113),(R (R Z7127 u71 71) u89 89),(R u113 Z2924 113),(R u113 Z2924 113)⟩,Z3764⟩⟩,⟨⟨⟨(R u74 (R (R Z506 u66 66) u73 73) 74),Z4825,(R u74 (R (R Z506 u66 66) u73 73) 74),(R u74 (R (R Z506 u66 66) u73 73) 74)⟩,⟨(R u96 Z1607 96),Z5681,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u112 Z2387 112),Z6568,(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3109,(R (R Z7465 u77 77) u101 101),Z3109,Z3109⟩⟩,⟨⟨Z924,Z5139,Z924,Z924⟩,⟨Z1854,Z5803,Z1854,Z1854⟩,⟨(R u113 Z2557 113),(R Z6788 u77 77),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3320,(R Z7696 u89 89),Z3320,Z3320⟩⟩,⟨⟨(R u85 Z1126 85),Z5305,(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨(R u48 Z2050 48),Z5996,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z2773,(R (R Z6987 u70 70) u89 89),Z2773,Z2773⟩,⟨Z3595,(R Z7807 u101 101),Z3595,Z3595⟩⟩,⟨⟨(R u32 Z1414 32),Z5483,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2226,(R Z6323 u77 77),Z2226,Z2226⟩,⟨(R Z2968 u50 50),(R (R Z7146 u71 71) u101 101),(R Z2968 u50 50),(R Z2968 u50 50)⟩,Z3818⟩⟩⟩,⟨⟨⟨⟨Z185,Z3856,Z185,Z185⟩,⟨Z1479,Z5549,Z1479,Z1479⟩,⟨(R u48 Z2260 48),Z6380,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3005,(R (R Z7403 u77 77) u101 101),Z3005,Z3005⟩⟩,⟨⟨(R u9 Z619 9),Z4882,(R u9 Z619 9),(R u9 Z619 9)⟩,⟨(R u96 Z1656 96),Z5720,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u112 Z2434 112),(R Z6628 u101 101),(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3153,(R Z7512 u89 89),Z3153,Z3153⟩⟩,⟨⟨Z990,Z5188,Z990,Z990⟩,⟨(R (R Z1897 u5 5) u33 33),Z5832,(R (R Z1897 u5 5) u33 33),(R (R Z1897 u5 5) u33 33)⟩,⟨Z2660,Z6847,Z2660,Z2660⟩,⟨Z3390,(R Z7720 u89 89),Z3390,Z3390⟩⟩,⟨⟨(R u32 Z1219 32),Z5374,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R Z2104 u33 33),(R Z6062 u70 70),(R Z2104 u33 33),(R Z2104 u33 33)⟩,⟨(R u55 Z2807 55),(R (R Z7069 u71 71) u77 77),(R u55 Z2807 55),(R u55 Z2807 55)⟩,Z3652⟩⟩,⟨⟨⟨Z309,Z3878,Z309,Z309⟩,⟨(R u96 Z1548 96),Z5577,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2311,Z6440,Z2311,Z2311⟩,⟨Z3035,(R Z7422 u77 77),Z3035,Z3035⟩⟩,⟨⟨(R u74 Z716 74),Z5019,(R u74 Z716 74),(R u74 Z716 74)⟩,⟨Z1765,Z5750,Z1765,Z1765⟩,⟨(R u112 Z2476 112),Z6702,(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3205,(R Z7579 u89 89),Z3205,Z3205⟩⟩,⟨⟨Z1027,Z5231,Z1027,Z1027⟩,⟨(R (R Z1974 u70 70) u101 101),Z5863,(R (R Z1974 u70 70) u101 101),(R (R Z1974 u70 70) u101 101)⟩,⟨Z2679,Z6883,Z2679,Z2679⟩,⟨Z3465,(R Z7747 u101 101),Z3465,Z3465⟩⟩,⟨⟨(R u9 Z1270 9),Z5401,(R u9 Z1270 9),(R u9 Z1270 9)⟩,⟨(R Z2159 u10 10),(R (R Z6128 u71 71) u89 89),(R Z2159 u10 10),(R Z2159 u10 10)⟩,⟨Z2893,(R Z7102 u71 71),Z2893,Z2893⟩,Z3716⟩⟩,⟨⟨⟨(R (R Z400 u70 70) u71 71),Z4780,(R (R Z400 u70 70) u71 71),(R (R Z400 u70 70) u71 71)⟩,⟨(R u32 Z1579 32),Z5631,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u48 Z2352 48),(R Z6532 u89 89),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3080,(R Z7451 u77 77),Z3080,Z3080⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5081,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1822,Z5784,Z1822,Z1822⟩,⟨(R u113 Z2511 113),(R Z6742 u71 71),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨(R Z3261 u119 119),(R Z7609 u101 101),(R Z3261 u119 119),(R Z3261 u119 119)⟩⟩,⟨⟨(R u85 (R u69 Z1082 69) 85),Z5280,(R u85 (R u69 Z1082 69) 85),(R u85 (R u69 Z1082 69) 85)⟩,⟨(R (R (R Z2026 u71 71) u101 101) u119 119),Z5942,(R (R (R Z2026 u71 71) u101 101) u119 119),(R (R (R Z2026 u71 71) u101 101) u119 119)⟩,⟨Z2744,(R (R Z6943 u70 70) u77 77),Z2744,Z2744⟩,⟨Z3514,Z7779,Z3514,Z3514⟩⟩,⟨⟨Z1369,Z5417,Z1369,Z1369⟩,⟨Z2183,(R (R Z6305 u77 77) u89 89),Z2183,Z2183⟩,⟨(R u113 Z2936 113),(R Z7131 u71 71),(R u113 Z2936 113),(R u113 Z2936 113)⟩,Z3771⟩⟩,⟨⟨⟨(R u75 Z544 75),Z4848,(R u75 Z544 75),(R u75 Z544 75)⟩,⟨(R u32 Z1629 32),Z5686,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨Z2401,Z6575,Z2401,Z2401⟩,⟨Z3115,(R Z7469 u77 77),Z3115,Z3115⟩⟩,⟨⟨(R (R Z933 u66 66) u81 81),Z5157,(R (R Z933 u66 66) u81 81),(R (R Z933 u66 66) u81 81)⟩,⟨Z1859,Z5811,Z1859,Z1859⟩,⟨(R u113 Z2604 113),(R Z6795 u89 89),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3331,(R Z7700 u89 89),Z3331,Z3331⟩⟩,⟨⟨Z1139,Z5310,Z1139,Z1139⟩,⟨(R u112 Z2065 112),Z6004,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z2778,(R Z6992 u70 70),Z2778,Z2778⟩,⟨Z3617,(R Z7815 u101 101),Z3617,Z3617⟩⟩,⟨⟨(R u32 Z1425 32),Z5505,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u75 Z2230 75),(R Z6329 u77 77),(R u75 Z2230 75),(R u75 Z2230 75)⟩,⟨Z2984,(R (R Z7151 u71 71) u101 101),Z2984,Z2984⟩,Z3824⟩⟩⟩,⟨⟨⟨⟨(R (R Z189 u66 66) u67 67),Z3862,(R (R Z189 u66 66) u67 67),(R (R Z189 u66 66) u67 67)⟩,⟨(R u85 Z1501 85),Z5555,(R u85 Z1501 85),(R u85 Z1501 85)⟩,⟨(R u112 Z2274 112),Z6398,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3012,(R Z7408 u77 77),Z3012,Z3012⟩⟩,⟨⟨(R u9 Z625 9),Z4897,(R u9 Z625 9),(R u9 Z625 9)⟩,⟨Z1723,Z5730,Z1723,Z1723⟩,⟨(R u48 Z2456 48),Z6642,(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3157,(R Z7516 u89 89),Z3157,Z3157⟩⟩,⟨⟨Z1002,Z5194,Z1002,Z1002⟩,⟨Z1929,Z5837,Z1929,Z1929⟩,⟨Z2664,(R Z6858 u101 101),Z2664,Z2664⟩,⟨Z3399,(R Z7725 u89 89),Z3399,Z3399⟩⟩,⟨⟨(R u96 Z1235 96),Z5381,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2121,(R Z6074 u70 70),Z2121,Z2121⟩,⟨(R u55 (R Z2813 u51 51) 55),(R (R (R Z7074 u71 71) u77 77) u101 101),(R u55 (R Z2813 u51 51) 55),(R u55 (R Z2813 u51 51) 55)⟩,Z3661⟩⟩,⟨⟨⟨(R (R Z322 u3 3) u5 5),Z3882,(R (R Z322 u3 3) u5 5),(R (R Z322 u3 3) u5 5)⟩,⟨(R u96 Z1558 96),Z5583,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z2315,(R Z6497 u89 89),Z2315,Z2315⟩,⟨Z3046,(R (R Z7437 u77 77) u89 89),Z3046,Z3046⟩⟩,⟨⟨Z740,Z5053,Z740,Z740⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),Z5760,(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2480 112),Z6712,(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3210,(R Z7583 u89 89),Z3210,Z3210⟩⟩,⟨⟨Z1031,Z5248,Z1031,Z1031⟩,⟨(R u55 Z1980 55),Z5867,(R u55 Z1980 55),(R u55 Z1980 55)⟩,⟨(R u49 Z2686 49),(R (R Z6894 u70 70) u71 71),(R u49 Z2686 49),(R u49 Z2686 49)⟩,⟨Z3491,Z7753,Z3491,Z3491⟩⟩,⟨⟨Z1316,Z5405,Z1316,Z1316⟩,⟨Z2164,(R (R Z6140 u71 71) u101 101),Z2164,Z2164⟩,⟨(R u49 Z2902 49),(R (R Z7118 u71 71) u89 89),(R u49 Z2902 49),(R u49 Z2902 49)⟩,Z3741⟩⟩,⟨⟨⟨(R Z405 u70 70),Z4794,(R Z405 u70 70),(R Z405 u70 70)⟩,⟨(R u96 Z1599 96),Z5651,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u48 Z2363 48),Z6542,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3100,(R Z7455 u77 77),Z3100,Z3100⟩⟩,⟨⟨Z894,Z5107,Z894,Z894⟩,⟨Z1843,Z5788,Z1843,Z1843⟩,⟨(R u113 Z2549 113),(R Z6779 u77 77),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨(R u48 (R u32 Z3280 32) 48),Z7632,(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨Z1095,Z5292,Z1095,Z1095⟩,⟨Z2030,(R Z5959 u71 71),Z2030,Z2030⟩,⟨Z2754,(R (R Z6960 u70 70) u89 89),Z2754,Z2754⟩,⟨Z3559,(R Z7797 u101 101),Z3559,Z3559⟩⟩,⟨⟨(R Z1385 u11 11),Z5430,(R Z1385 u11 11),(R Z1385 u11 11)⟩,⟨Z2203,(R Z6310 u77 77),Z2203,Z2203⟩,⟨Z2950,(R (R Z7137 u71 71) u101 101),Z2950,Z2950⟩,Z3794⟩⟩,⟨⟨⟨(R u75 (R (R Z559 u67 67) u73 73) 75),Z4857,(R u75 (R (R Z559 u67 67) u73 73) 75),(R u75 (R (R Z559 u67 67) u73 73) 75)⟩,⟨(R u96 Z1644 96),Z5697,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u48 Z2406 48),Z6584,(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3121,(R Z7474 u77 77),Z3121,Z3121⟩⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z5165,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨Z1866,Z5815,Z1866,Z1866⟩,⟨(R u113 Z2617 113),Z6813,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3339,(R (R Z7705 u89 89) u101 101),Z3339,Z3339⟩⟩,⟨⟨(R u55 Z1167 55),Z5333,(R u55 Z1167 55),(R u55 Z1167 55)⟩,⟨(R u112 Z2073 112),Z6020,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z2783,(R Z7008 u70 70),Z2783,Z2783⟩,⟨Z3632,Z7821,Z3632,Z3632⟩⟩,⟨⟨(R u32 Z1432 32),Z5522,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u75 Z2234 75),(R Z6338 u77 77),(R u75 Z2234 75),(R u75 Z2234 75)⟩,⟨Z2990,(R Z7156 u71 71),Z2990,Z2990⟩,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨⟨Z159,Z3847,Z159,Z159⟩,⟨(R u96 Z1450 96),Z5530,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u48 Z2247 48),(R Z6348 u77 77),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z2995,(R Z7170 u71 71),Z2995,Z2995⟩⟩,⟨⟨Z565,Z4868,Z565,Z565⟩,⟨(R u96 Z1649 96),Z5704,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u48 Z2411 48),(R Z6604 u101 101),(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3131,(R Z7481 u77 77),Z3131,Z3131⟩⟩,⟨⟨Z980,Z5174,Z980,Z980⟩,⟨Z1873,Z5825,Z1873,Z1873⟩,⟨Z2647,(R Z6833 u89 89),Z2647,Z2647⟩,⟨Z3372,(R (R Z7711 u89 89) u101 101),Z3372,Z3372⟩⟩,⟨⟨(R u32 Z1203 32),Z5356,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z2084,(R (R Z6032 u70 70) u71 71),Z2084,Z2084⟩,⟨(R u55 Z2790 55),(R Z7019 u70 70),(R u55 Z2790 55),(R u55 Z2790 55)⟩,⟨Z3641,Z7831,Z3641,Z3641⟩⟩⟩,⟨⟨⟨Z262,Z3870,Z262,Z262⟩,⟨(R u32 Z1530 32),Z5564,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u112 Z2285 112),Z6412,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨(R Z3023 u51 51),(R Z7414 u77 77),(R Z3023 u51 51),(R Z3023 u51 51)⟩⟩,⟨⟨(R u9 Z637 9),Z4916,(R u9 Z637 9),(R u9 Z637 9)⟩,⟨Z1749,Z5742,Z1749,Z1749⟩,⟨(R u48 Z2465 48),Z6656,(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨Z3182,(R Z7531 u101 101),Z3182,Z3182⟩⟩,⟨⟨Z1017,Z5204,Z1017,Z1017⟩,⟨Z1941,Z5848,Z1941,Z1941⟩,⟨Z2672,Z6864,Z2672,Z2672⟩,⟨Z3439,(R Z7733 u101 101),Z3439,Z3439⟩⟩,⟨⟨(R u96 Z1244 96),Z5391,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2136,(R Z6096 u70 70),Z2136,Z2136⟩,⟨Z2866,(R (R Z7081 u71 71) u77 77),Z2866,Z2866⟩,Z3703⟩⟩,⟨⟨⟨Z356,Z4764,Z356,Z356⟩,⟨Z1572,Z5603,Z1572,Z1572⟩,⟨(R (R Z2343 u77 77) u101 101),(R (R Z6504 u89 89) u101 101),(R (R Z2343 u77 77) u101 101),(R (R Z2343 u77 77) u101 101)⟩,⟨Z3051,(R (R Z7443 u77 77) u89 89),Z3051,Z3051⟩⟩,⟨⟨(R (R Z774 u71 71) u77 77),Z5065,(R (R Z774 u71 71) u77 77),(R (R Z774 u71 71) u77 77)⟩,⟨(R (R Z1813 u67 67) u97 97),Z5772,(R (R Z1813 u67 67) u97 97),(R (R Z1813 u67 67) u97 97)⟩,⟨(R u112 Z2485 112),(R Z6728 u70 70),(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨(R u55 Z3229 55),Z7595,(R u55 Z3229 55),(R u55 Z3229 55)⟩⟩,⟨⟨Z1039,Z5264,Z1039,Z1039⟩,⟨(R u55 Z1991 55),Z5872,(R u55 Z1991 55),(R u55 Z1991 55)⟩,⟨(R u113 Z2712 113),(R (R (R Z6935 u70 70) u77 77) u89 89),(R u113 Z2712 113),(R u113 Z2712 113)⟩,⟨Z3500,(R Z7770 u101 101),Z3500,Z3500⟩⟩,⟨⟨(R u74 Z1347 74),Z5410,(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨Z2170,(R Z6152 u71 71),Z2170,Z2170⟩,⟨(R u49 Z2911 49),(R (R Z7123 u71 71) u89 89),(R u49 Z2911 49),(R u49 Z2911 49)⟩,Z3761⟩⟩,⟨⟨⟨(R u74 Z498 74),Z4817,(R u74 Z498 74),(R u74 Z498 74)⟩,⟨(R u96 Z1604 96),Z5671,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u112 Z2378 112),Z6560,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3106,(R (R Z7461 u77 77) u101 101),Z3106,Z3106⟩⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z5117,(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨Z1848,Z5794,Z1848,Z1848⟩,⟨(R u113 Z2554 113),(R (R Z6785 u77 77) u101 101),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨(R u112 (R u96 Z3309 96) 112),(R Z7692 u89 89),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨(R Z1119 u21 21),Z5302,(R Z1119 u21 21),(R Z1119 u21 21)⟩,⟨(R u48 Z2045 48),Z5990,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z2764,(R (R (R Z6984 u70 70) u89 89) u101 101),Z2764,Z2764⟩,⟨Z3572,(R Z7803 u101 101),Z3572,Z3572⟩⟩,⟨⟨(R u75 Z1405 75),Z5476,(R u75 Z1405 75),(R u75 Z1405 75)⟩,⟨Z2218,(R (R Z6320 u77 77) u101 101),Z2218,Z2218⟩,⟨Z2959,(R Z7143 u71 71),Z2959,Z2959⟩,Z3811⟩⟩⟩,⟨⟨⟨⟨(R (R Z163 u2 2) u3 3),Z3852,(R (R Z163 u2 2) u3 3),(R (R Z163 u2 2) u3 3)⟩,⟨(R u96 Z1457 96),Z5541,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u48 Z2254 48),(R Z6372 u101 101),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z2999,(R (R Z7400 u77 77) u89 89),Z2999,Z2999⟩⟩,⟨⟨(R u75 (R u74 Z593 74) 75),Z4878,(R u75 (R u74 Z593 74) 75),(R u75 (R u74 Z593 74) 75)⟩,⟨(R u96 Z1653 96),Z5714,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2431 112),(R Z6620 u101 101),(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3145,(R Z7488 u77 77),Z3145,Z3145⟩⟩,⟨⟨(R (R Z986 u67 67) u81 81),Z5184,(R (R Z986 u67 67) u81 81),(R (R Z986 u67 67) u81 81)⟩,⟨(R (R Z1893 u5 5) u33 33),Z5829,(R (R Z1893 u5 5) u33 33),(R (R Z1893 u5 5) u33 33)⟩,⟨(R (R Z2651 u50 50) u51 51),(R Z6838 u89 89),(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,⟨Z3384,(R Z7716 u89 89),Z3384,Z3384⟩⟩,⟨⟨(R u32 Z1215 32),Z5368,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u9 Z2096 9),(R Z6048 u70 70),(R u9 Z2096 9),(R u9 Z2096 9)⟩,⟨(R u55 Z2797 55),(R Z7026 u70 70),(R u55 Z2797 55),(R u55 Z2797 55)⟩,⟨Z3647,Z7848,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R (R Z270 u2 2) u5 5),Z3875,(R (R Z270 u2 2) u5 5),(R (R Z270 u2 2) u5 5)⟩,⟨(R u32 Z1534 32),Z5571,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2295,Z6424,Z2295,Z2295⟩,⟨Z3032,(R Z7418 u77 77),Z3032,Z3032⟩⟩,⟨⟨(R Z694 u10 10),Z4950,(R Z694 u10 10),(R Z694 u10 10)⟩,⟨(R (R Z1761 u66 66) u97 97),Z5746,(R (R Z1761 u66 66) u97 97),(R (R Z1761 u66 66) u97 97)⟩,⟨(R u112 Z2473 112),Z6680,(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3191,Z7550,Z3191,Z3191⟩⟩,⟨⟨Z1023,Z5225,Z1023,Z1023⟩,⟨(R Z1971 u101 101),Z5856,(R Z1971 u101 101),(R Z1971 u101 101)⟩,⟨Z2676,Z6875,Z2676,Z2676⟩,⟨Z3456,(R Z7741 u101 101),Z3456,Z3456⟩⟩,⟨⟨(R u9 Z1257 9),Z5396,(R u9 Z1257 9),(R u9 Z1257 9)⟩,⟨Z2150,(R Z6116 u71 71),Z2150,Z2150⟩,⟨(R Z2890 u119 119),(R Z7098 u71 71),(R Z2890 u119 119),(R Z2890 u119 119)⟩,Z3712⟩⟩,⟨⟨⟨Z377,Z4775,Z377,Z377⟩,⟨(R u32 Z1576 32),Z5624,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R (R Z2347 u77 77) u101 101),(R Z6516 u89 89),(R (R Z2347 u77 77) u101 101),(R (R Z2347 u77 77) u101 101)⟩,⟨Z3075,(R Z7447 u77 77),Z3075,Z3075⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5072,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1818,Z5779,Z1818,Z1818⟩,⟨(R u113 Z2506 113),(R Z6739 u71 71),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3253,Z7604,Z3253,Z3253⟩⟩,⟨⟨(R u85 (R u69 Z1071 69) 85),Z5272,(R u85 (R u69 Z1071 69) 85),(R u85 (R u69 Z1071 69) 85)⟩,⟨(R u55 Z1997 55),Z5926,(R u55 Z1997 55),(R u55 Z1997 55)⟩,⟨Z2736,(R (R Z6939 u70 70) u77 77),Z2736,Z2736⟩,⟨Z3506,(R Z7775 u101 101),Z3506,Z3506⟩⟩,⟨⟨(R Z1355 u89 89),Z5414,(R Z1355 u89 89),(R Z1355 u89 89)⟩,⟨(R u74 Z2178 74),(R Z6168 u71 71),(R u74 Z2178 74),(R u74 Z2178 74)⟩,⟨(R u113 Z2927 113),(R Z7128 u71 71),(R u113 Z2927 113),(R u113 Z2927 113)⟩,Z3765⟩⟩,⟨⟨⟨(R u74 (R (R Z507 u66 66) u73 73) 74),Z4830,(R u74 (R (R Z507 u66 66) u73 73) 74),(R u74 (R (R Z507 u66 66) u73 73) 74)⟩,⟨(R u96 Z1608 96),Z5683,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u112 Z2388 112),(R Z6572 u101 101),(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3111,(R (R Z7466 u77 77) u101 101),Z3111,Z3111⟩⟩,⟨⟨Z927,Z5143,Z927,Z927⟩,⟨Z1856,Z5807,Z1856,Z1856⟩,⟨(R u113 Z2558 113),(R Z6790 u77 77),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3322,(R (R Z7697 u89 89) u101 101),Z3322,Z3322⟩⟩,⟨⟨(R u85 Z1128 85),Z5306,(R u85 Z1128 85),(R u85 Z1128 85)⟩,⟨(R u112 Z2058 112),(R Z5998 u101 101),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z2774,(R (R Z6989 u70 70) u89 89),Z2774,Z2774⟩,⟨Z3613,(R Z7809 u101 101),Z3613,Z3613⟩⟩,⟨⟨(R u32 Z1418 32),Z5484,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨Z2227,(R Z6324 u77 77),Z2227,Z2227⟩,⟨(R Z2970 u50 50),(R (R Z7147 u71 71) u101 101),(R Z2970 u50 50),(R Z2970 u50 50)⟩,Z3820⟩⟩⟩,⟨⟨⟨⟨Z186,Z3859,Z186,Z186⟩,⟨Z1482,Z5550,Z1482,Z1482⟩,⟨(R u48 Z2261 48),Z6384,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3006,(R Z7404 u77 77),Z3006,Z3006⟩⟩,⟨⟨Z621,Z4885,Z621,Z621⟩,⟨(R u96 Z1657 96),Z5723,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u112 Z2435 112),Z6630,(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3154,(R Z7513 u89 89),Z3154,Z3154⟩⟩,⟨⟨Z992,Z5189,Z992,Z992⟩,⟨Z1924,Z5833,Z1924,Z1924⟩,⟨Z2661,(R Z6848 u101 101),Z2661,Z2661⟩,⟨Z3394,(R Z7721 u89 89),Z3394,Z3394⟩⟩,⟨⟨(R u32 Z1221 32),Z5376,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2110,(R Z6064 u70 70),Z2110,Z2110⟩,⟨(R u55 (R Z2808 u51 51) 55),(R (R (R Z7071 u71 71) u77 77) u89 89),(R u55 (R Z2808 u51 51) 55),(R u55 (R Z2808 u51 51) 55)⟩,Z3656⟩⟩,⟨⟨⟨Z310,Z3879,Z310,Z310⟩,⟨(R u96 Z1549 96),Z5580,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2312,Z6444,Z2312,Z2312⟩,⟨Z3041,(R (R Z7434 u77 77) u89 89),Z3041,Z3041⟩⟩,⟨⟨(R (R Z721 u70 70) u77 77),Z5028,(R (R Z721 u70 70) u77 77),(R (R Z721 u70 70) u77 77)⟩,⟨Z1770,Z5751,Z1770,Z1770⟩,⟨(R u112 Z2477 112),Z6704,(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3206,(R (R Z7580 u89 89) u101 101),Z3206,Z3206⟩⟩,⟨⟨Z1028,Z5234,Z1028,Z1028⟩,⟨(R (R Z1975 u70 70) u101 101),Z5864,(R (R Z1975 u70 70) u101 101),(R (R Z1975 u70 70) u101 101)⟩,⟨Z2680,(R (R (R Z6886 u70 70) u71 71) u77 77),Z2680,Z2680⟩,⟨Z3467,Z7749,Z3467,Z3467⟩⟩,⟨⟨(R Z1276 u17 17),Z5402,(R Z1276 u17 17),(R Z1276 u17 17)⟩,⟨(R Z2160 u10 10),(R Z6130 u71 71),(R Z2160 u10 10),(R Z2160 u10 10)⟩,⟨(R u49 Z2895 49),(R Z7104 u71 71),(R u49 Z2895 49),(R u49 Z2895 49)⟩,Z3719⟩⟩,⟨⟨⟨(R (R Z401 u70 70) u71 71),Z4782,(R (R Z401 u70 70) u71 71),(R (R Z401 u70 70) u71 71)⟩,⟨(R u32 Z1580 32),Z5647,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u48 Z2359 48),Z6534,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3081,(R Z7452 u77 77),Z3081,Z3081⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5083,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1828,Z5785,Z1828,Z1828⟩,⟨(R u113 Z2512 113),(R Z6745 u71 71),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨(R Z3262 u119 119),(R Z7610 u101 101),(R Z3262 u119 119),(R Z3262 u119 119)⟩⟩,⟨⟨(R u85 (R u69 Z1084 69) 85),Z5287,(R u85 (R u69 Z1084 69) 85),(R u85 (R u69 Z1084 69) 85)⟩,⟨(R (R (R Z2027 u71 71) u101 101) u119 119),(R Z5956 u70 70),(R (R (R Z2027 u71 71) u101 101) u119 119),(R (R (R Z2027 u71 71) u101 101) u119 119)⟩,⟨Z2748,(R (R Z6944 u70 70) u77 77),Z2748,Z2748⟩,⟨Z3515,Z7781,Z3515,Z3515⟩⟩,⟨⟨Z1375,Z5423,Z1375,Z1375⟩,⟨Z2189,(R (R Z6306 u77 77) u89 89),Z2189,Z2189⟩,⟨(R Z2942 u89 89),(R Z7132 u71 71),(R Z2942 u89 89),(R Z2942 u89 89)⟩,Z3773⟩⟩,⟨⟨⟨(R u75 Z545 75),Z4850,(R u75 Z545 75),(R u75 Z545 75)⟩,⟨(R u32 Z1636 32),Z5689,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u48 Z2402 48),Z6576,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3117,(R Z7471 u77 77),Z3117,Z3117⟩⟩,⟨⟨(R (R Z934 u66 66) u81 81),Z5160,(R (R Z934 u66 66) u81 81),(R (R Z934 u66 66) u81 81)⟩,⟨Z1860,Z5812,Z1860,Z1860⟩,⟨(R u113 Z2605 113),(R Z6798 u101 101),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3333,(R Z7702 u89 89),Z3333,Z3333⟩⟩,⟨⟨(R Z1147 u70 70),Z5312,(R Z1147 u70 70),(R Z1147 u70 70)⟩,⟨(R u112 Z2067 112),Z6006,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z2780,(R Z7000 u70 70),Z2780,Z2780⟩,⟨Z3618,(R Z7816 u101 101),Z3618,Z3618⟩⟩,⟨⟨(R u32 Z1426 32),Z5508,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u75 Z2231 75),(R Z6330 u77 77),(R u75 Z2231 75),(R u75 Z2231 75)⟩,⟨Z2985,(R Z7152 u71 71),Z2985,Z2985⟩,Z3827⟩⟩⟩,⟨⟨⟨⟨(R (R Z190 u66 66) u67 67),Z3863,(R (R Z190 u66 66) u67 67),(R (R Z190 u66 66) u67 67)⟩,⟨(R u85 Z1507 85),Z5560,(R u85 Z1507 85),(R u85 Z1507 85)⟩,⟨(R u112 Z2275 112),Z6400,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3015,(R Z7409 u77 77),Z3015,Z3015⟩⟩,⟨⟨Z628,Z4899,Z628,Z628⟩,⟨(R (R Z1733 u33 33) u50 50),Z5731,(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨(R u48 Z2457 48),Z6644,(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3158,(R Z7517 u89 89),Z3158,Z3158⟩⟩,⟨⟨Z1005,Z5198,Z1005,Z1005⟩,⟨Z1930,Z5841,Z1930,Z1930⟩,⟨Z2666,(R Z6860 u101 101),Z2666,Z2666⟩,⟨Z3433,(R Z7726 u89 89),Z3433,Z3433⟩⟩,⟨⟨(R u96 Z1236 96),Z5386,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R (R Z2131 u73 73) u97 97),(R Z6076 u70 70),(R (R Z2131 u73 73) u97 97),(R (R Z2131 u73 73) u97 97)⟩,⟨Z2840,(R (R Z7075 u71 71) u77 77),Z2840,Z2840⟩,Z3663⟩⟩,⟨⟨⟨(R (R Z323 u3 3) u5 5),Z3883,(R (R Z323 u3 3) u5 5),(R (R Z323 u3 3) u5 5)⟩,⟨(R u96 Z1559 96),Z5585,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2318,(R Z6498 u89 89),Z2318,Z2318⟩,⟨Z3047,(R (R Z7438 u77 77) u89 89),Z3047,Z3047⟩⟩,⟨⟨(R Z747 u11 11),Z5056,(R Z747 u11 11),(R Z747 u11 11)⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),Z5764,(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2481 112),(R (R Z6713 u70 70) u71 71),(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3211,(R Z7585 u89 89),Z3211,Z3211⟩⟩,⟨⟨Z1035,Z5253,Z1035,Z1035⟩,⟨Z1984,Z5868,Z1984,Z1984⟩,⟨(R u49 Z2687 49),(R (R Z6896 u70 70) u71 71),(R u49 Z2687 49),(R u49 Z2687 49)⟩,⟨Z3493,Z7762,Z3493,Z3493⟩⟩,⟨⟨(R Z1328 u10 10),Z5406,(R Z1328 u10 10),(R Z1328 u10 10)⟩,⟨(R u74 Z2166 74),(R Z6143 u71 71),(R u74 Z2166 74),(R u74 Z2166 74)⟩,⟨(R u49 Z2904 49),(R (R Z7119 u71 71) u89 89),(R u49 Z2904 49),(R u49 Z2904 49)⟩,Z3756⟩⟩,⟨⟨⟨(R u9 (R u1 Z423 1) 9),Z4795,(R u9 (R u1 Z423 1) 9),(R u9 (R u1 Z423 1) 9)⟩,⟨(R u96 Z1600 96),Z5652,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u48 Z2364 48),Z6544,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3101,(R Z7456 u77 77),Z3101,Z3101⟩⟩,⟨⟨(R (R Z904 u2 2) u17 17),Z5108,(R (R Z904 u2 2) u17 17),(R (R Z904 u2 2) u17 17)⟩,⟨Z1844,Z5789,Z1844,Z1844⟩,⟨(R u113 Z2550 113),(R Z6780 u77 77),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨(R u48 (R u32 Z3283 32) 48),(R Z7688 u89 89),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨Z1111,Z5293,Z1111,Z1111⟩,⟨(R u48 Z2032 48),(R Z5960 u71 71),(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R Z2755 u50 50),(R (R Z6963 u70 70) u101 101),(R Z2755 u50 50),(R Z2755 u50 50)⟩,⟨Z3561,(R Z7798 u101 101),Z3561,Z3561⟩⟩,⟨⟨(R u75 Z1394 75),Z5453,(R u75 Z1394 75),(R u75 Z1394 75)⟩,⟨(R Z2211 u11 11),(R Z6312 u77 77),(R Z2211 u11 11),(R Z2211 u11 11)⟩,⟨Z2952,(R Z7138 u71 71),Z2952,Z2952⟩,Z3795⟩⟩,⟨⟨⟨(R u75 (R (R Z560 u67 67) u73 73) 75),Z4858,(R u75 (R (R Z560 u67 67) u73 73) 75),(R u75 (R (R Z560 u67 67) u73 73) 75)⟩,⟨(R u96 Z1645 96),Z5700,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u48 Z2407 48),Z6592,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3124,(R Z7476 u77 77),Z3124,Z3124⟩⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z5167,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨Z1867,Z5816,Z1867,Z1867⟩,⟨(R Z2626 u119 119),(R Z6829 u89 89),(R Z2626 u119 119),(R Z2626 u119 119)⟩,⟨Z3351,(R (R Z7706 u89 89) u101 101),Z3351,Z3351⟩⟩,⟨⟨(R u85 Z1175 85),Z5338,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R u112 Z2074 112),Z6022,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z2784,(R (R Z7009 u70 70) u101 101),Z2784,Z2784⟩,⟨Z3633,Z7822,Z3633,Z3633⟩⟩,⟨⟨(R u96 Z1440 96),Z5524,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u75 Z2235 75),(R Z6340 u77 77),(R u75 Z2235 75),(R u75 Z2235 75)⟩,⟨Z2991,(R Z7157 u71 71),Z2991,Z2991⟩,Z3831⟩⟩⟩⟩,⟨⟨⟨⟨⟨Z160,Z3848,Z160,Z160⟩,⟨(R u96 Z1451 96),Z5531,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u48 Z2248 48),(R Z6360 u89 89),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z2996,(R Z7171 u71 71),Z2996,Z2996⟩⟩,⟨⟨(R (R Z588 u10 10) u11 11),Z4871,(R (R Z588 u10 10) u11 11),(R (R Z588 u10 10) u11 11)⟩,⟨(R u96 Z1650 96),Z5706,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2428 112),(R Z6606 u101 101),(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3132,(R Z7482 u77 77),Z3132,Z3132⟩⟩,⟨⟨(R (R Z983 u67 67) u81 81),Z5177,(R (R Z983 u67 67) u81 81),(R (R Z983 u67 67) u81 81)⟩,⟨Z1874,Z5826,Z1874,Z1874⟩,⟨Z2648,(R Z6834 u89 89),Z2648,Z2648⟩,⟨Z3375,(R Z7712 u89 89),Z3375,Z3375⟩⟩,⟨⟨(R u32 Z1206 32),Z5359,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R u9 Z2087 9),(R (R Z6042 u70 70) u77 77),(R u9 Z2087 9),(R u9 Z2087 9)⟩,⟨(R u55 Z2791 55),(R Z7020 u70 70),(R u55 Z2791 55),(R u55 Z2791 55)⟩,⟨Z3642,Z7832,Z3642,Z3642⟩⟩⟩,⟨⟨⟨Z263,Z3871,Z263,Z263⟩,⟨(R u32 Z1531 32),Z5565,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u112 Z2286 112),Z6416,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨(R Z3025 u51 51),(R (R Z7415 u77 77) u101 101),(R Z3025 u51 51),(R Z3025 u51 51)⟩⟩,⟨⟨Z671,Z4932,Z671,Z671⟩,⟨Z1750,Z5743,Z1750,Z1750⟩,⟨(R u48 Z2469 48),Z6664,(R u48 Z2469 48),(R u48 Z2469 48)⟩,⟨Z3184,Z7532,Z3184,Z3184⟩⟩,⟨⟨Z1018,Z5206,Z1018,Z1018⟩,⟨Z1943,Z5849,Z1943,Z1943⟩,⟨Z2673,Z6867,Z2673,Z2673⟩,⟨Z3452,Z7734,Z3452,Z3452⟩⟩,⟨⟨(R u96 Z1245 96),Z5393,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2138,(R Z6100 u70 70),Z2138,Z2138⟩,⟨Z2878,(R (R Z7084 u71 71) u89 89),Z2878,Z2878⟩,Z3707⟩⟩,⟨⟨⟨Z357,Z4767,Z357,Z357⟩,⟨(R u32 Z1573 32),Z5614,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R Z2344 u77 77),(R Z6506 u89 89),(R Z2344 u77 77),(R Z2344 u77 77)⟩,⟨Z3052,(R Z7444 u77 77),Z3052,Z3052⟩⟩,⟨⟨Z777,Z5068,Z777,Z777⟩,⟨(R (R Z1814 u67 67) u97 97),Z5773,(R (R Z1814 u67 67) u97 97),(R (R Z1814 u67 67) u97 97)⟩,⟨(R u112 Z2487 112),(R (R Z6733 u71 71) u77 77),(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3234,Z7596,Z3234,Z3234⟩⟩,⟨⟨Z1040,Z5266,Z1040,Z1040⟩,⟨(R u55 Z1993 55),(R Z5879 u70 70),(R u55 Z1993 55),(R u55 Z1993 55)⟩,⟨(R u113 (R u85 Z2714 85) 113),(R (R Z6936 u70 70) u77 77),(R u113 (R u85 Z2714 85) 113),(R u113 (R u85 Z2714 85) 113)⟩,⟨Z3501,(R Z7771 u101 101),Z3501,Z3501⟩⟩,⟨⟨(R u74 Z1350 74),Z5411,(R u74 Z1350 74),(R u74 Z1350 74)⟩,⟨(R u74 Z2171 74),(R Z6160 u71 71),(R u74 Z2171 74),(R u74 Z2171 74)⟩,⟨(R u49 Z2913 49),(R (R Z7125 u71 71) u89 89),(R u49 Z2913 49),(R u49 Z2913 49)⟩,Z3762⟩⟩,⟨⟨⟨(R u74 Z501 74),Z4818,(R u74 Z501 74),(R u74 Z501 74)⟩,⟨(R u96 Z1605 96),Z5679,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u112 Z2385 112),Z6562,(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3107,(R (R Z7462 u77 77) u101 101),Z3107,Z3107⟩⟩,⟨⟨Z920,Z5134,Z920,Z920⟩,⟨Z1850,Z5798,Z1850,Z1850⟩,⟨(R u113 Z2555 113),(R Z6786 u77 77),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨(R u112 (R u96 Z3310 96) 112),(R Z7694 u89 89),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨(R u85 Z1122 85),Z5303,(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨(R u48 Z2047 48),Z5992,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z2768,(R (R Z6985 u70 70) u89 89),Z2768,Z2768⟩,⟨Z3575,(R Z7805 u101 101),Z3575,Z3575⟩⟩,⟨⟨(R u75 Z1406 75),Z5480,(R u75 Z1406 75),(R u75 Z1406 75)⟩,⟨(R u75 Z2219 75),(R Z6321 u77 77),(R u75 Z2219 75),(R u75 Z2219 75)⟩,⟨Z2962,(R Z7144 u71 71),Z2962,Z2962⟩,Z3813⟩⟩⟩,⟨⟨⟨⟨(R (R Z164 u2 2) u3 3),Z3854,(R (R Z164 u2 2) u3 3),(R (R Z164 u2 2) u3 3)⟩,⟨(R u96 Z1458 96),Z5543,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u48 Z2255 48),Z6374,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3000,(R Z7401 u77 77),Z3000,Z3000⟩⟩,⟨⟨(R u75 (R u74 Z594 74) 75),Z4879,(R u75 (R u74 Z594 74) 75),(R u75 (R u74 Z594 74) 75)⟩,⟨(R u96 Z1654 96),Z5715,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2432 112),(R Z6622 u101 101),(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3147,(R Z7490 u89 89),Z3147,Z3147⟩⟩,⟨⟨(R (R Z988 u67 67) u81 81),Z5185,(R (R Z988 u67 67) u81 81),(R (R Z988 u67 67) u81 81)⟩,⟨(R (R Z1894 u5 5) u33 33),Z5830,(R (R Z1894 u5 5) u33 33),(R (R Z1894 u5 5) u33 33)⟩,⟨(R (R Z2652 u50 50) u51 51),(R Z6840 u101 101),(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,⟨Z3385,(R Z7717 u89 89),Z3385,Z3385⟩⟩,⟨⟨(R u32 Z1216 32),Z5371,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R u9 Z2099 9),(R (R Z6058 u70 70) u89 89),(R u9 Z2099 9),(R u9 Z2099 9)⟩,⟨(R u55 Z2802 55),(R Z7035 u70 70),(R u55 Z2802 55),(R u55 Z2802 55)⟩,⟨Z3649,Z7852,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R (R Z272 u2 2) u5 5),Z3876,(R (R Z272 u2 2) u5 5),(R (R Z272 u2 2) u5 5)⟩,⟨(R u32 Z1535 32),Z5575,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2303,Z6428,Z2303,Z2303⟩,⟨Z3033,(R Z7420 u77 77),Z3033,Z3033⟩⟩,⟨⟨Z695,Z5001,Z695,Z695⟩,⟨(R (R Z1762 u66 66) u97 97),Z5748,(R (R Z1762 u66 66) u97 97),(R (R Z1762 u66 66) u97 97)⟩,⟨(R u112 Z2474 112),Z6684,(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3193,Z7564,Z3193,Z3193⟩⟩,⟨⟨Z1024,Z5227,Z1024,Z1024⟩,⟨(R (R Z1972 u70 70) u101 101),Z5859,(R (R Z1972 u70 70) u101 101),(R (R Z1972 u70 70) u101 101)⟩,⟨Z2677,Z6877,Z2677,Z2677⟩,⟨Z3460,(R Z7743 u101 101),Z3460,Z3460⟩⟩,⟨⟨Z1258,Z5397,Z1258,Z1258⟩,⟨Z2153,(R Z6120 u71 71),Z2153,Z2153⟩,⟨(R Z2891 u119 119),(R (R Z7099 u71 71) u101 101),(R Z2891 u119 119),(R Z2891 u119 119)⟩,Z3713⟩⟩,⟨⟨⟨Z378,Z4776,Z378,Z378⟩,⟨(R u32 Z1577 32),Z5628,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u48 Z2349 48),(R Z6524 u89 89),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3077,(R Z7448 u77 77),Z3077,Z3077⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5076,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1820,Z5781,Z1820,Z1820⟩,⟨(R u113 Z2507 113),(R (R Z6740 u71 71) u101 101),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨(R Z3258 u119 119),(R Z7606 u101 101),(R Z3258 u119 119),(R Z3258 u119 119)⟩⟩,⟨⟨(R u85 (R u69 Z1076 69) 85),Z5273,(R u85 (R u69 Z1076 69) 85),(R u85 (R u69 Z1076 69) 85)⟩,⟨(R (R Z2024 u101 101) u119 119),Z5930,(R (R Z2024 u101 101) u119 119),(R (R Z2024 u101 101) u119 119)⟩,⟨Z2742,(R (R Z6940 u70 70) u77 77),Z2742,Z2742⟩,⟨Z3510,Z7776,Z3510,Z3510⟩⟩,⟨⟨Z1360,Z5415,Z1360,Z1360⟩,⟨(R u74 Z2180 74),(R Z6294 u77 77),(R u74 Z2180 74),(R u74 Z2180 74)⟩,⟨(R u113 Z2930 113),(R (R Z7129 u71 71) u101 101),(R u113 Z2930 113),(R u113 Z2930 113)⟩,Z3767⟩⟩,⟨⟨⟨(R u74 (R (R Z509 u66 66) u73 73) 74),Z4839,(R u74 (R (R Z509 u66 66) u73 73) 74),(R u74 (R (R Z509 u66 66) u73 73) 74)⟩,⟨Z1624,Z5684,Z1624,Z1624⟩,⟨(R u112 Z2389 112),Z6573,(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3113,(R (R Z7467 u77 77) u101 101),Z3113,Z3113⟩⟩,⟨⟨(R (R Z930 u66 66) u81 81),Z5146,(R (R Z930 u66 66) u81 81),(R (R Z930 u66 66) u81 81)⟩,⟨Z1857,Z5809,Z1857,Z1857⟩,⟨Z2574,(R Z6791 u77 77),Z2574,Z2574⟩,⟨Z3326,(R Z7698 u89 89),Z3326,Z3326⟩⟩,⟨⟨(R u85 Z1130 85),Z5308,(R u85 Z1130 85),(R u85 Z1130 85)⟩,⟨(R u112 Z2061 112),(R Z6000 u101 101),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z2775,(R (R Z6990 u70 70) u89 89),Z2775,Z2775⟩,⟨Z3615,(R Z7810 u101 101),Z3615,Z3615⟩⟩,⟨⟨(R u32 Z1419 32),Z5487,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u75 Z2228 75),(R Z6326 u77 77),(R u75 Z2228 75),(R u75 Z2228 75)⟩,⟨(R Z2971 u50 50),(R (R Z7149 u71 71) u101 101),(R Z2971 u50 50),(R Z2971 u50 50)⟩,Z3821⟩⟩⟩,⟨⟨⟨⟨Z187,Z3860,Z187,Z187⟩,⟨Z1485,Z5551,Z1485,Z1485⟩,⟨(R u112 Z2269 112),Z6392,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3009,(R Z7405 u77 77),Z3009,Z3009⟩⟩,⟨⟨Z622,Z4887,Z622,Z622⟩,⟨(R u96 Z1658 96),Z5724,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u112 Z2436 112),Z6632,(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3155,(R (R Z7514 u89 89) u101 101),Z3155,Z3155⟩⟩,⟨⟨Z993,Z5191,Z993,Z993⟩,⟨Z1925,Z5835,Z1925,Z1925⟩,⟨Z2662,Z6855,Z2662,Z2662⟩,⟨Z3395,(R Z7722 u89 89),Z3395,Z3395⟩⟩,⟨⟨(R u96 Z1229 96),Z5378,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2112,(R Z6068 u70 70),Z2112,Z2112⟩,⟨(R u55 (R Z2809 u51 51) 55),(R (R Z7072 u71 71) u77 77),(R u55 (R Z2809 u51 51) 55),(R u55 (R Z2809 u51 51) 55)⟩,Z3658⟩⟩,⟨⟨⟨Z320,Z3880,Z320,Z320⟩,⟨(R u96 Z1556 96),Z5581,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2313,Z6448,Z2313,Z2313⟩,⟨Z3043,(R (R Z7435 u77 77) u89 89),Z3043,Z3043⟩⟩,⟨⟨Z724,Z5045,Z724,Z724⟩,⟨(R (R Z1786 u33 33) u51 51),Z5752,(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,⟨(R u112 Z2478 112),Z6708,(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3207,(R Z7581 u89 89),Z3207,Z3207⟩⟩,⟨⟨Z1029,Z5237,Z1029,Z1029⟩,⟨(R Z1976 u70 70),Z5865,(R Z1976 u70 70),(R Z1976 u70 70)⟩,⟨Z2681,(R (R (R Z6890 u70 70) u71 71) u89 89),Z2681,Z2681⟩,⟨Z3488,Z7751,Z3488,Z3488⟩⟩,⟨⟨Z1307,Z5403,Z1307,Z1307⟩,⟨(R Z2161 u10 10),(R Z6132 u71 71),(R Z2161 u10 10),(R Z2161 u10 10)⟩,⟨(R u49 Z2898 49),(R Z7105 u71 71),(R u49 Z2898 49),(R u49 Z2898 49)⟩,Z3722⟩⟩,⟨⟨⟨(R (R Z403 u70 70) u71 71),Z4789,(R (R Z403 u70 70) u71 71),(R (R Z403 u70 70) u71 71)⟩,⟨(R u32 Z1581 32),Z5648,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u48 Z2360 48),Z6536,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3092,(R (R Z7453 u77 77) u101 101),Z3092,Z3092⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5086,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1834,Z5786,Z1834,Z1834⟩,⟨(R u113 Z2515 113),(R Z6746 u71 71),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3264,Z7616,Z3264,Z3264⟩⟩,⟨⟨(R u85 (R u69 Z1088 69) 85),Z5288,(R u85 (R u69 Z1088 69) 85),(R u85 (R u69 Z1088 69) 85)⟩,⟨(R (R Z2028 u71 71) u119 119),(R Z5957 u71 71),(R (R Z2028 u71 71) u119 119),(R (R Z2028 u71 71) u119 119)⟩,⟨Z2749,(R (R Z6945 u70 70) u77 77),Z2749,Z2749⟩,⟨Z3528,Z7790,Z3528,Z3528⟩⟩,⟨⟨Z1378,Z5427,Z1378,Z1378⟩,⟨Z2200,(R (R Z6307 u77 77) u89 89),Z2200,Z2200⟩,⟨Z2946,(R Z7135 u71 71),Z2946,Z2946⟩,Z3774⟩⟩,⟨⟨⟨(R u75 Z548 75),Z4851,(R u75 Z548 75),(R u75 Z548 75)⟩,⟨(R u32 Z1642 32),Z5691,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2403 48),Z6578,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3119,(R Z7472 u77 77),Z3119,Z3119⟩⟩,⟨⟨Z936,Z5163,Z936,Z936⟩,⟨Z1863,Z5813,Z1863,Z1863⟩,⟨(R u113 Z2615 113),(R Z6810 u101 101),(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3335,(R Z7703 u89 89),Z3335,Z3335⟩⟩,⟨⟨Z1148,Z5328,Z1148,Z1148⟩,⟨(R u112 Z2070 112),Z6008,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z2781,(R Z7002 u70 70),Z2781,Z2781⟩,⟨Z3619,(R Z7817 u101 101),Z3619,Z3619⟩⟩,⟨⟨(R u32 Z1430 32),Z5513,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2232,(R Z6331 u77 77),Z2232,Z2232⟩,⟨Z2986,(R Z7153 u71 71),Z2986,Z2986⟩,Z3828⟩⟩⟩,⟨⟨⟨⟨(R (R Z191 u66 66) u67 67),Z3866,(R (R Z191 u66 66) u67 67),(R (R Z191 u66 66) u67 67)⟩,⟨(R (R Z1515 u77 77) u89 89),Z5561,(R (R Z1515 u77 77) u89 89),(R (R Z1515 u77 77) u89 89)⟩,⟨(R u112 Z2279 112),(R Z6406 u89 89),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3018,(R Z7410 u77 77),Z3018,Z3018⟩⟩,⟨⟨(R u9 Z630 9),Z4900,(R u9 Z630 9),(R u9 Z630 9)⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),Z5733,(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,⟨(R u48 Z2461 48),Z6646,(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3163,(R Z7519 u89 89),Z3163,Z3163⟩⟩,⟨⟨Z1014,Z5200,Z1014,Z1014⟩,⟨Z1931,Z5842,Z1931,Z1931⟩,⟨Z2669,(R Z6861 u101 101),Z2669,Z2669⟩,⟨Z3434,(R Z7730 u89 89),Z3434,Z3434⟩⟩,⟨⟨(R u96 Z1238 96),Z5388,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R (R Z2133 u73 73) u97 97),(R Z6080 u70 70),(R (R Z2133 u73 73) u97 97),(R (R Z2133 u73 73) u97 97)⟩,⟨(R u55 Z2841 55),(R (R Z7076 u71 71) u77 77),(R u55 Z2841 55),(R u55 Z2841 55)⟩,Z3665⟩⟩,⟨⟨⟨(R (R Z326 u3 3) u5 5),Z3885,(R (R Z326 u3 3) u5 5),(R (R Z326 u3 3) u5 5)⟩,⟨(R u96 Z1560 96),Z5586,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨Z2327,(R Z6499 u89 89),Z2327,Z2327⟩,⟨Z3048,(R (R Z7439 u77 77) u89 89),Z3048,Z3048⟩⟩,⟨⟨Z748,Z5058,Z748,Z748⟩,⟨Z1796,Z5765,Z1796,Z1796⟩,⟨(R u112 Z2482 112),(R (R Z6716 u70 70) u77 77),(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨(R u55 Z3222 55),(R Z7586 u89 89),(R u55 Z3222 55),(R u55 Z3222 55)⟩⟩,⟨⟨Z1036,Z5256,Z1036,Z1036⟩,⟨Z1988,Z5869,Z1988,Z1988⟩,⟨(R u55 (R u49 Z2692 49) 55),(R (R Z6900 u70 70) u71 71),(R u55 (R u49 Z2692 49) 55),(R u55 (R u49 Z2692 49) 55)⟩,⟨Z3495,Z7767,Z3495,Z3495⟩⟩,⟨⟨Z1329,Z5407,Z1329,Z1329⟩,⟨Z2167,(R Z6144 u71 71),Z2167,Z2167⟩,⟨(R u49 Z2907 49),(R (R (R Z7120 u71 71) u89 89) u101 101),(R u49 Z2907 49),(R u49 Z2907 49)⟩,Z3758⟩⟩,⟨⟨⟨(R u9 (R u1 Z424 1) 9),Z4796,(R u9 (R u1 Z424 1) 9),(R u9 (R u1 Z424 1) 9)⟩,⟨(R u96 Z1601 96),Z5658,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u112 Z2375 112),Z6546,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3103,(R Z7458 u77 77),Z3103,Z3103⟩⟩,⟨⟨(R (R Z905 u17 17) u50 50),Z5111,(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,⟨Z1845,Z5791,Z1845,Z1845⟩,⟨(R u113 Z2551 113),(R (R Z6782 u77 77) u89 89),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨(R u48 (R u32 Z3284 32) 48),(R (R Z7689 u89 89) u101 101),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨Z1113,Z5294,Z1113,Z1113⟩,⟨(R u48 Z2035 48),(R Z5970 u77 77),(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R Z2756 u50 50),(R Z6970 u70 70),(R Z2756 u50 50),(R Z2756 u50 50)⟩,⟨Z3564,(R Z7800 u101 101),Z3564,Z3564⟩⟩,⟨⟨Z1395,Z5459,Z1395,Z1395⟩,⟨(R Z2212 u11 11),(R Z6314 u77 77),(R Z2212 u11 11),(R Z2212 u11 11)⟩,⟨Z2953,(R Z7139 u71 71),Z2953,Z2953⟩,Z3799⟩⟩,⟨⟨⟨(R u75 (R Z561 u73 73) 75),Z4860,(R u75 (R Z561 u73 73) 75),(R u75 (R Z561 u73 73) 75)⟩,⟨(R u96 Z1646 96),Z5701,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u48 Z2408 48),Z6594,(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3125,(R Z7477 u77 77),Z3125,Z3125⟩⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z5168,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨Z1868,Z5817,Z1868,Z1868⟩,⟨Z2628,(R Z6830 u89 89),Z2628,Z2628⟩,⟨Z3352,(R (R Z7707 u89 89) u101 101),Z3352,Z3352⟩⟩,⟨⟨(R u85 Z1185 85),Z5339,(R u85 Z1185 85),(R u85 Z1185 85)⟩,⟨(R u112 Z2076 112),Z6024,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z2785,(R (R Z7011 u70 70) u101 101),Z2785,Z2785⟩,⟨Z3635,Z7825,Z3635,Z3635⟩⟩,⟨⟨(R u96 Z1444 96),Z5525,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2236,(R Z6342 u77 77),Z2236,Z2236⟩,⟨Z2992,(R Z7161 u71 71),Z2992,Z2992⟩,Z3832⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37378 ok37378)
