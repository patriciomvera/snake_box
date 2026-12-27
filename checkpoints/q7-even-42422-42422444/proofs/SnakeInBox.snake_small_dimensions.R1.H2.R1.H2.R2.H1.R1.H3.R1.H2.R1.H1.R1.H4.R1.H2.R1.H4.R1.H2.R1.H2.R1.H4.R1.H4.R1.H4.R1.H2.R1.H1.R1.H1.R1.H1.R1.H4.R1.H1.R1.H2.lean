import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1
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
private def s35837 : Store4 := (node (node (node (node (node (node (lf 1204363) (lf 3326235) (lf 137450362978346) (lf 1204363)) (node (lf 128104447402121) (lf 9150404802561591132190) (lf 128104447402121) (lf 128104447402121)) (node (lf 2105535) (lf 1157503178955145228) (lf 2105535) (lf 2105535)) (node (lf 778329) (lf 130851011411976) (lf 778329) (lf 778329))) (node (node (lf 96217938927759) (lf 3293523) (lf 137455329034356) (lf 96217938927759)) (node (lf 131403384971431) (lf 9372080988917983051816) (lf 131403384971431) (lf 131403384971431)) (node (lf 1062970472298815628) (lf 141303216979988) (lf 1062970472298815628) (lf 1062970472298815628)) (node (lf 68727060930605) (lf 91268994875406) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 118209782210711) (lf 6862891436130552741904) (lf 118209782210711) (lf 118209782210711)) (node (lf 1499191) (lf 9371783759039157452854) (lf 1499191) (lf 1499191)) (node (lf 64327403610195) (lf 1062940782329954342) (lf 64327403610195) (lf 64327403610195)) (node (lf 69827109511223) (lf 6272631657866327261206) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 17044242358287) (lf 9297870667660967264284) (lf 17044242358287) (lf 17044242358287)) (node (lf 138001528610995) (lf 9372081006510169096264) (lf 138001528610995) (lf 138001528610995)) (node (lf 67626341195803) (lf 1157555959674814538) (lf 67626341195803) (lf 67626341195803)) (node (lf 139105067180253) (lf 9224173767756588924964) (lf 139105067180253) (lf 139105067180253)))) (node (node (node (lf 110512261177481) (lf 3326247) (lf 9224443987032766529578) (lf 110512261177481)) (node (lf 837765199746654346) (lf 7896134291938117009438) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 118211393167559) (lf 945844441829752844) (lf 118211393167559) (lf 118211393167559)) (node (lf 2105565) (lf 9395404812) (lf 2105565) (lf 2105565))) (node (node (lf 44531361882121) (lf 3539297) (lf 44531361882121) (lf 44531361882121)) (node (lf 3288702993) (lf 9371864818334892130348) (lf 3288702993) (lf 3288702993)) (node (lf 131405532717255) (lf 1062938032812687382) (lf 131405532717255) (lf 131405532717255)) (node (lf 69826572574799) (lf 738675003700232212) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 828750302635278472) (lf 9371765723749927010320) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 135801968418967) (lf 9150566945342316298294) (lf 135801968418967) (lf 135801968418967)) (node (lf 65426781003847) (lf 1157554858015686698) (lf 65426781003847) (lf 65426781003847)) (node (lf 139654554370230) (lf 134150485868566) (lf 139654554370230) (lf 139654554370230))) (node (node (lf 105014031999119) (lf 8043591149838238384156) (lf 105014031999119) (lf 105014031999119)) (node (lf 8389107771) (lf 9372062995410194464846) (lf 8389107771) (lf 8389107771)) (node (lf 138003407855819) (lf 1126027460996972648) (lf 138003407855819) (lf 138003407855819)) (node (lf 9445881521099734106334) (lf 9002920925262728740900) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 13624500363) (lf 3326259) (lf 127556637229126) (lf 13624500363)) (node (lf 103915460059301) (lf 9372026940224896368670) (lf 103915460059301) (lf 103915460059301)) (node (lf 1044953874766045382) (lf 10805690382) (lf 1044953874766045382) (lf 1044953874766045382)) (node (lf 66528037642313) (lf 7748398199865981878284) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 12013756563) (lf 3162487) (lf 12013756563) (lf 12013756563)) (node (lf 32439284441139) (lf 8855364992568851546158) (lf 32439284441139) (lf 32439284441139)) (node (lf 5436465225) (lf 1157540563290570778) (lf 5436465225) (lf 5436465225)) (node (lf 62129856946281) (lf 1062940778772611092) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 102815008792731) (lf 6420223625954293252120) (lf 102815008792731) (lf 102815008792731)) (node (lf 8120639529) (lf 9371864826031473524794) (lf 8120639529) (lf 8120639529)) (node (lf 135804116164759) (lf 1157559256599134258) (lf 135804116164759) (lf 135804116164759)) (node (lf 69827377979483) (lf 8781415875692177211418) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 29140078370853) (lf 9371783744745506291740) (lf 29140078370853) (lf 29140078370853)) (node (lf 4228341815) (lf 9298276037806919712880) (lf 4228341815) (lf 4228341815)) (node (lf 8389369933) (lf 6272523563778688778248) (lf 8389369933) (lf 8389369933)) (node (lf 3318163) (lf 9224137740059081523238) (lf 3318163) (lf 3318163)))) (node (node (node (lf 774704907479523466) (lf 3227975) (lf 134154512400466) (lf 774704907479523466)) (node (lf 8707709976289488437388) (lf 9150422822457658785832) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 113263389532298) (lf 141297310679060) (lf 113263389532298) (lf 113263389532298)) (node (lf 1117024664621220008) (lf 7748542315054057996300) (lf 1117024664621220008) (lf 1117024664621220008))) (node (node (lf 47830836387863) (lf 3391869) (lf 47830836387863) (lf 47830836387863)) (node (lf 64324987412501) (lf 7379535397975390371892) (lf 64324987412501) (lf 64324987412501)) (node (lf 16174948497) (lf 1157552658589745188) (lf 16174948497) (lf 16174948497)) (node (lf 68727329169461) (lf 15570108436) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 8043618172539944263818) (lf 9372026936926361485336) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 34638576050203) (lf 9150666026733141884986) (lf 34638576050203) (lf 34638576050203)) (node (lf 8120901657) (lf 17249026170) (lf 8120901657) (lf 8120901657)) (node (lf 138555311210682) (lf 6567806592340562624548) (lf 138555311210682) (lf 138555311210682))) (node (node (lf 12215189671) (lf 8043537107742221467678) (lf 12215189671) (lf 12215189671)) (node (lf 17114325175) (lf 141296371138568) (lf 17114325175) (lf 17114325175)) (node (lf 8523604055) (lf 7453223270889304653832) (lf 8523604055) (lf 8523604055)) (node (lf 3490065) (lf 9224443984833743274022) (lf 3490065) (lf 3490065))))) (node (node (node (node (lf 303113) (lf 3490077) (lf 8560199070791429079082) (lf 303113)) (node (lf 6789194545579406164104) (lf 7600896314765679738910) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 2105533) (lf 1157509776025010188) (lf 2105533) (lf 2105533)) (node (lf 729169) (lf 8707773004689676255240) (lf 729169) (lf 729169))) (node (node (lf 113811198697611) (lf 3473749) (lf 8781713139655863271498) (lf 113811198697611)) (node (lf 105015105872015) (lf 9371729710346070769708) (lf 105015105872015) (lf 105015105872015)) (node (lf 61029271330891) (lf 1157515274254319638) (lf 61029271330891) (lf 61029271330891)) (node (lf 16175177901) (lf 97866064740366) (lf 16175177901) (lf 16175177901))) (node (node (lf 963870386419859607) (lf 6346391609265000529936) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 65424633159703) (lf 9150503894947532996662) (lf 65424633159703) (lf 65424633159703)) (node (lf 12544200349672429731860) (lf 1107976778603741222) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 1684415537923153974) (lf 6272640665065582018582) (lf 1684415537923153974) (lf 1684415537923153974))) (node (node (lf 52228882915343) (lf 8043537106642709839900) (lf 52228882915343) (lf 52228882915343)) (node (lf 138001260109995) (lf 9372062994310682837068) (lf 138001260109995) (lf 138001260109995)) (node (lf 67626072629275) (lf 1157562556744679498) (lf 67626072629275) (lf 67626072629275)) (node (lf 9445872513899808129212) (lf 127554355527716) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 109962438246537) (lf 3522857) (lf 111062620389426) (lf 109962438246537)) (node (lf 102266259726474) (lf 9371873817837565493278) (lf 102266259726474) (lf 102266259726474)) (node (lf 14362935495) (lf 1098966829160628236) (lf 14362935495) (lf 14362935495)) (node (lf 1777825) (lf 82472767504396) (lf 1777825) (lf 1777825))) (node (node (lf 82209907429036952849055752) (lf 3506539) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 7583703057) (lf 9372080991117006307372) (lf 7583703057) (lf 7583703057)) (node (lf 131405532717199) (lf 1098966829831716886) (lf 131405532717199) (lf 131405532717199)) (node (lf 8523735087) (lf 801730896981164052) (lf 8523735087) (lf 8523735087))) (node (node (lf 972878685320454280) (lf 9371864802941729341456) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 135801968320663) (lf 9372026953419035902006) (lf 135801968320663) (lf 135801968320663)) (node (lf 65426780905495) (lf 1157559256062263338) (lf 65426780905495) (lf 65426780905495)) (node (lf 66528440393785) (lf 8781559988681230073878) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 8191210140627843104910) (lf 8043600157037493141532) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 8389107757) (lf 8855419057754612645974) (lf 8389107757) (lf 8389107757)) (node (lf 9224371956933029675210) (lf 1157559260491448428) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 9445881518900173848766) (lf 8781596025174830497828) (lf 9445881518900173848766) (lf 9445881518900173848766)))) (node (node (node (lf 42333143965709) (lf 3522871) (lf 135253218738246) (lf 42333143965709)) (node (lf 130304812884139) (lf 7895990182247599030312) (lf 130304812884139) (lf 130304812884139)) (node (lf 8560262142083443769480) (lf 1157540562485264398) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 1621361844068098120) (lf 7305712370893166362636) (lf 1621361844068098120) (lf 1621361844068098120))) (node (node (lf 1946361877) (lf 3309943) (lf 1946361877) (lf 1946361877)) (node (lf 168229171806259) (lf 9150548926545760272430) (lf 168229171806259) (lf 168229171806259)) (node (lf 7583965257) (lf 1098966830100152346) (lf 7583965257) (lf 7583965257)) (node (lf 132507192107241) (lf 11408850964) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 102814874558603) (lf 6715425574329711493144) (lf 102814874558603) (lf 102814874558603)) (node (lf 12416639129) (lf 9150512904345811009594) (lf 12416639129) (lf 12416639129)) (node (lf 8191327264458147414166) (lf 13557309514) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 68727731871803) (lf 115459056353306) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 12148088997) (lf 8043708243428550230044) (lf 12148088997) (lf 12148088997)) (node (lf 4228309039) (lf 88519813898248) (lf 4228309039) (lf 4228309039)) (node (lf 14832853197) (lf 765686706262409224) (lf 14832853197) (lf 14832853197)) (node (lf 3482023) (lf 115459861659686) (lf 3482023) (lf 3482023)))) (node (node (node (lf 918828892453707914) (lf 3457353) (lf 130857453863016) (lf 918828892453707914)) (node (lf 61026049810447) (lf 9371846801737359360040) (lf 61026049810447) (lf 61026049810447)) (node (lf 12249124504285802504204) (lf 91270269943828) (lf 12249124504285802504204) (lf 12249124504285802504204)) (node (lf 892971) (lf 9002920912068589207564) (lf 892971) (lf 892971))) (node (node (lf 1252047977422454807) (lf 3506557) (lf 1252047977422454807) (lf 1252047977422454807)) (node (lf 93091568025198314593222676) (lf 7896161325630509187124) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 185823237144659) (lf 1125990077601628196) (lf 185823237144659) (lf 185823237144659)) (node (lf 139104933028053) (lf 16509747220) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 33537051025429) (lf 6420178592157042720796) (lf 33537051025429) (lf 33537051025429)) (node (lf 67623924949035) (lf 9372080998813587701818) (lf 67623924949035) (lf 67623924949035)) (node (lf 14564384921) (lf 1062958374515998790) (lf 14564384921) (lf 14564384921)) (node (lf 68727732084829) (lf 7748398213060121411620) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 57727112241189) (lf 9371720695450234617886) (lf 57727112241189) (lf 57727112241189)) (node (lf 516157) (lf 765700456466169864) (lf 516157) (lf 516157)) (node (lf 8523603999) (lf 91268592222216) (lf 8523603999) (lf 8523603999)) (node (lf 3293463) (lf 7748434245155675324458) (lf 3293463) (lf 3293463))))) (node (node (node (node (lf 1122313) (lf 3522847) (lf 9076707904856236048426) (lf 1122313)) (node (lf 8560118009301034123400) (lf 8855274911780210950174) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 1450145) (lf 765700456734605324) (lf 1450145) (lf 1450145)) (node (lf 106390194915959185433296928) (lf 8707809033486695284744) (lf 106390194915959185433296928) (lf 106390194915959185433296928))) (node (node (lf 927837190414786698) (lf 3539291) (lf 9224480033421971603530) (lf 927837190414786698)) (node (lf 7010555477762724118670) (lf 7527109346167288709164) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 100948774286038799349235726) (lf 1157522970835828758) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 16980484301) (lf 130851414065166) (lf 16980484301) (lf 16980484301))) (node (node (lf 31337759301653) (lf 6346436645261274316816) (lf 31337759301653) (lf 31337759301653)) (node (lf 101717107957927) (lf 9150512902146787754038) (lf 101717107957927) (lf 101717107957927)) (node (lf 134705007206611) (lf 11408850977) (lf 134705007206611) (lf 134705007206611)) (node (lf 140204444672183) (lf 7453250300183650320406) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 52231030431767) (lf 9371720694350722990108) (lf 52231030431767) (lf 52231030431767)) (node (lf 9224227824150620029098) (lf 9150548944137946316878) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 121510733439131) (lf 1157559258746617938) (lf 121510733439131) (lf 121510733439131)) (node (lf 69826975227999) (lf 135250937036836) (lf 69826975227999) (lf 69826975227999)))) (node (node (node (lf 10403029131) (lf 3506477) (lf 130853829984306) (lf 10403029131)) (node (lf 59926403964941) (lf 8043744273325080887326) (lf 59926403964941) (lf 59926403964941)) (node (lf 12101532535098123534344) (lf 1157507577135939598) (lf 12101532535098123534344) (lf 12101532535098123534344)) (node (lf 1941737) (lf 7305649320498383061004) (lf 1941737) (lf 1941737))) (node (node (lf 114908697043081) (lf 3457393) (lf 114908697043081) (lf 114908697043081)) (node (lf 16174686383) (lf 8043618181331607306286) (lf 16174686383) (lf 16174686383)) (node (lf 131406606491791) (lf 1157562553255018518) (lf 131406606491791) (lf 131406606491791)) (node (lf 132507191861423) (lf 945846087204503572) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 50031738724379) (lf 5829873772398985314328) (lf 50031738724379) (lf 50031738724379)) (node (lf 9076626847213796245654) (lf 7600959380553625829434) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 135804250415315) (lf 11946696754) (lf 135804250415315) (lf 135804250415315)) (node (lf 136905775554793) (lf 90170288537626) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 270365) (lf 7527109337371195686940) (lf 270365) (lf 270365)) (node (lf 12685107357) (lf 9150666042126304673878) (lf 12685107357) (lf 12685107357)) (node (lf 9224362949183415074970) (lf 1157559260625666158) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 1056889) (lf 9224434976534976888868) (lf 1056889) (lf 1056889)))) (node (node (node (lf 95117487743115) (lf 3408193) (lf 129755928952906) (lf 95117487743115)) (node (lf 130304007577741) (lf 7896026211044618059816) (lf 130304007577741) (lf 130304007577741)) (node (lf 5302231115) (lf 1071945231530573838) (lf 5302231115) (lf 5302231115)) (node (lf 16175145161) (lf 111060070252556) (lf 16175145161) (lf 16175145161))) (node (node (lf 5704458261) (lf 3424633) (lf 5704458261) (lf 5704458261)) (node (lf 102816619585683) (lf 9372080992216517935150) (lf 102816619585683) (lf 102816619585683)) (node (lf 14027448521) (lf 747687708901818404) (lf 14027448521) (lf 14027448521)) (node (lf 9445818464107210014928) (lf 1107978974740693012) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 120407194820755) (lf 7822230218754297856024) (lf 120407194820755) (lf 120407194820755)) (node (lf 16711622837) (lf 8043744288718243676218) (lf 16711622837) (lf 16711622837)) (node (lf 9076798001593970114710) (lf 15570575464) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8255135803) (lf 137449289236506) (lf 8255135803) (lf 8255135803))) (node (node (lf 1324087980348211239) (lf 8855419025868775440412) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 8523341871) (lf 141303082745889) (lf 8523341871) (lf 8523341871)) (node (lf 16980353237) (lf 909801896485748744) (lf 16980353237) (lf 16980353237)) (node (lf 3211535) (lf 134151559610406) (lf 3211535) (lf 3211535)))) (node (node (node (lf 43432789811215) (lf 3457357) (lf 130857722298476) (lf 43432789811215)) (node (lf 97318524510375) (lf 9150512894450206359592) (lf 97318524510375) (lf 97318524510375)) (node (lf 121509793849485) (lf 2105364) (lf 121509793849485) (lf 121509793849485)) (node (lf 1007691) (lf 738668406630416398) (lf 1007691) (lf 1007691))) (node (node (lf 100615582834835) (lf 3408255) (lf 100615582834835) (lf 100615582834835)) (node (lf 134702859460787) (lf 9150666023434607001652) (lf 134702859460787) (lf 134702859460787)) (node (lf 118211795902611) (lf 1157522971909570598) (lf 118211795902611) (lf 118211795902611)) (node (lf 136905641074869) (lf 1107996566926999572) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 85837127663781805736280084) (lf 7379409283991684235292) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 94905178115550791936065562) (lf 9298086864632337252424) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 16711885001) (lf 1126008769299300422) (lf 16711885001) (lf 16711885001)) (node (lf 68727329366109) (lf 9224137738959569895460) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 89464347826477860678582280) (lf 7822203200455068467230) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 499769) (lf 1157552656710696968) (lf 499769) (lf 499769)) (node (lf 14967070879) (lf 8707628889501600137224) (lf 14967070879) (lf 14967070879)) (node (lf 3424537) (lf 108863060230186) (lf 3424537) (lf 3424537))))) (node (node (node (node (lf 40134926016521) (lf 3211559) (lf 8781713122063677227050) (lf 40134926016521)) (node (lf 102816082665643) (lf 8043681222930297585694) (lf 102816082665643) (lf 102816082665643)) (node (lf 1630279) (lf 17248124940) (lf 1630279) (lf 1630279)) (node (lf 2105567) (lf 8781289767206029213708) (lf 2105567) (lf 2105567))) (node (node (lf 9346855575561) (lf 3440993) (lf 9346855575561) (lf 9346855575561)) (node (lf 8781505959783715618958) (lf 8855274919476792344620) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 131405666967755) (lf 1157536164975558678) (lf 131405666967755) (lf 131405666967755)) (node (lf 1135039063399170220) (lf 738672804676943892) (lf 1135039063399170220) (lf 1135039063399170220))) (node (node (lf 84628054252200188107210760) (lf 7600833256674315042832) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 135802102669463) (lf 8855401025763917086774) (lf 135802102669463) (lf 135802102669463)) (node (lf 134154915848402) (lf 1157533967294447658) (lf 134154915848402) (lf 134154915848402)) (node (lf 139654621749430) (lf 108861718052886) (lf 139654621749430) (lf 139654621749430))) (node (node (lf 86441664369572614550798350) (lf 7600842270470639566876) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 9224227823600260169882) (lf 9298140911126400680014) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 122610245066955) (lf 1157554862176436328) (lf 122610245066955) (lf 122610245066955)) (node (lf 140204578889967) (lf 8781541981979301953572) (lf 140204578889967) (lf 140204578889967)))) (node (node (node (lf 11476787339) (lf 3195187) (lf 9224281861844227407922) (lf 11476787339)) (node (lf 90673421238059478307602444) (lf 9298140884738121613342) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 114912455614601) (lf 1157516373229092878) (lf 114912455614601) (lf 114912455614601)) (node (lf 1941669) (lf 9076536751577721241612) (lf 1941669) (lf 1941669))) (node (node (lf 7674638256168252833928) (lf 3178869) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 11879653521) (lf 8855337970971087274030) (lf 11879653521) (lf 11879653521)) (node (lf 8781650092566125297806) (lf 1157522971104264218) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 131957436039342) (lf 1125990074983677972) (lf 131957436039342) (lf 131957436039342))) (node (node (lf 1270064576834273307) (lf 6420178589958019465240) (lf 1270064576834273307) (lf 1270064576834273307)) (node (lf 8120639543) (lf 9150485882748046737466) (lf 8120639543) (lf 8120639543)) (node (lf 122609976631495) (lf 1157540564901183538) (lf 122609976631495) (lf 122609976631495)) (node (lf 9445854497302006923448) (lf 91269800181786) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 1319069) (lf 8043618171436002656284) (lf 1319069) (lf 1319069)) (node (lf 16980091061) (lf 9372081014206750490710) (lf 16980091061) (lf 16980091061)) (node (lf 8389369947) (lf 1157560360539963508) (lf 8389369947) (lf 8389369947)) (node (lf 2105593) (lf 8560054953404329705510) (lf 2105593) (lf 2105593)))) (node (node (node (lf 95118293082253) (lf 3522881) (lf 137452510462026) (lf 95118293082253)) (node (lf 130304812884109) (lf 7379535391378320605224) (lf 130304812884109) (lf 130304812884109)) (node (lf 120410282221707) (lf 1107974028549603342) (lf 120410282221707) (lf 120410282221707)) (node (lf 136905372803273) (lf 134149814779916) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 46732801187861) (lf 3539321) (lf 46732801187861) (lf 46732801187861)) (node (lf 102266796662930) (lf 7822239241346715402292) (lf 102266796662930) (lf 102266796662930)) (node (lf 16174948557) (lf 891802896977936420) (lf 16174948557) (lf 16174948557)) (node (lf 2007157) (lf 909824986230177812) (lf 2007157) (lf 2007157))) (node (node (lf 120409073868947) (lf 9371756720948718764056) (lf 120409073868947) (lf 120409073868947)) (node (lf 9150418326558640242840) (lf 8855419042361449857082) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 8120901717) (lf 17248927854) (lf 8120901717) (lf 8120901717)) (node (lf 139654890217690) (lf 91270471270436) (lf 139654890217690) (lf 139654890217690))) (node (node (lf 100617059377319) (lf 9372026939125384740892) (lf 100617059377319) (lf 100617059377319)) (node (lf 12819325087) (lf 725156514947497992) (lf 12819325087) (lf 12819325087)) (node (lf 6376087639) (lf 8707538817509052563464) (lf 6376087639) (lf 6376087639)) (node (lf 3375377) (lf 8781559997477323096102) (lf 3375377) (lf 3375377)))) (node (node (node (lf 1216014783430656015) (lf 3162451) (lf 134156391448686) (lf 1216014783430656015)) (node (lf 131403519221927) (lf 9371909852132142661672) (lf 131403519221927) (lf 131403519221927)) (node (lf 990906280989769868) (lf 141302814277652) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 1941613) (lf 1071934784021889038) (lf 1941613) (lf 1941613))) (node (node (lf 118209782161559) (lf 3539327) (lf 118209782161559) (lf 118209782161559)) (node (lf 1098981675520925874) (lf 7379535399074901999670) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 117661972979858) (lf 1157536166049300518) (lf 117661972979858) (lf 117661972979858)) (node (lf 16443416757) (lf 1071986461069115412) (lf 16443416757) (lf 16443416757))) (node (node (lf 846764701413228684) (lf 7895918118056491204636) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 103916399583387) (lf 9371909869724328706120) (lf 103916399583387) (lf 103916399583387)) (node (lf 1794139) (lf 1044946175029739594) (lf 1794139) (lf 1794139)) (node (lf 114852675792889672121417788) (lf 8707664933691781955620) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 92919941079177) (lf 8043591150937750011934) (lf 92919941079177) (lf 92919941079177)) (node (lf 1564861) (lf 1098966828892192776) (lf 1564861) (lf 1564861)) (node (lf 17114587343) (lf 108860778528776) (lf 17114587343) (lf 17114587343)) (node (lf 3195163) (lf 129753781469226) (lf 3195163) (lf 3195163)))))) (node (node (node (node (node (lf 1196170) (lf 3375389) (lf 7453376411968333201450) (lf 1196170)) (node (lf 97318121808009) (lf 9371765731446508404766) (lf 97318121808009) (lf 97318121808009)) (node (lf 1548473) (lf 88520081440780) (lf 1548473) (lf 1548473)) (node (lf 778321) (lf 134149546344456) (lf 778321) (lf 778321))) (node (node (lf 113810124972175) (lf 3342675) (lf 137455463252086) (lf 113810124972175)) (node (lf 105015105904783) (lf 7527055302971760164908) (lf 105015105904783) (lf 105015105904783)) (node (lf 1695823) (lf 141303619682324) (lf 1695823) (lf 1695823)) (node (lf 62129722466349) (lf 93468018163726) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 819742003801809042) (lf 7600761199080276983824) (lf 819742003801809042) (lf 819742003801809042)) (node (lf 30239992635415) (lf 8855337975369133785142) (lf 30239992635415) (lf 30239992635415)) (node (lf 64327672045651) (lf 1157554857747251238) (lf 64327672045651) (lf 64327672045651)) (node (lf 66528440148023) (lf 90170020102166) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 34636696870935) (lf 9371657643955939688476) (lf 34636696870935) (lf 34636696870935)) (node (lf 138001528610987) (lf 9371900864724097204300) (lf 138001528610987) (lf 138001528610987)) (node (lf 67626072694859) (lf 1157560357721391178) (lf 67626072694859) (lf 67626072694859)) (node (lf 139105067180221) (lf 108862657576996) (lf 139105067180221) (lf 139105067180221)))) (node (node (node (lf 110512261243017) (lf 3424553) (lf 9224471008630530801706) (lf 110512261243017)) (node (lf 102266259734699) (lf 8043708244528061857822) (lf 102266259734699) (lf 102266259734699)) (node (lf 117661570236615) (lf 1157552656979132428) (lf 117661570236615) (lf 117661570236615)) (node (lf 1810593) (lf 891789696731086860) (lf 1810593) (lf 1810593))) (node (node (lf 44533509398537) (lf 3178857) (lf 44533509398537) (lf 44533509398537)) (node (lf 7583703085) (lf 8855364991469339918380) (lf 7583703085) (lf 7583703085)) (node (lf 113813078204559) (lf 1157554856673509398) (lf 113813078204559) (lf 113813078204559)) (node (lf 69826572574767) (lf 10334978068) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 972865490711134344) (lf 8043618164838932889616) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 105015642742935) (lf 9298140897932261146678) (lf 105015642742935) (lf 105015642742935)) (node (lf 47834326425623) (lf 1071950180607967274) (lf 47834326425623) (lf 47834326425623)) (node (lf 2039929) (lf 135249997512726) (lf 2039929) (lf 2039929))) (node (node (lf 7010483411371519295630) (lf 9371756723147742019612) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 4094074909) (lf 9372081009808703979598) (lf 4094074909) (lf 4094074909)) (node (lf 120410684874907) (lf 1157562558757945448) (lf 120410684874907) (lf 120410684874907)) (node (lf 9445881521099734106302) (lf 9076707901557701165092) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 7453250302387237781643) (lf 3391797) (lf 129755660517446) (lf 7453250302387237781643)) (node (lf 95119232770189) (lf 9372062969021915398174) (lf 95119232770189) (lf 95119232770189)) (node (lf 972891882211819656) (lf 1157533965415399438) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 66528037642281) (lf 8707628891700623392780) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 14161240211) (lf 3211639) (lf 14161240211) (lf 14161240211)) (node (lf 1378133375436881971) (lf 9150512897748741242926) (lf 1378133375436881971) (lf 1378133375436881971)) (node (lf 5436465169) (lf 1157552657918656538) (lf 5436465169) (lf 5436465169)) (node (lf 111225898279995991998988336) (lf 1098969576328445972) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 120407194837147) (lf 6641584554839210524696) (lf 120407194837147) (lf 120407194837147)) (node (lf 8120639513) (lf 7896134307331279798330) (lf 8120639513) (lf 8120639513)) (node (lf 135804653068487) (lf 1157560356110778418) (lf 135804653068487) (lf 135804653068487)) (node (lf 69827377979451) (lf 97866870046746) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 1315079681447624741) (lf 8043681221830785957916) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 4228341807) (lf 9372063014101892137072) (lf 4228341807) (lf 4228341807)) (node (lf 6241755165) (lf 76974940848136) (lf 6241755165) (lf 6241755165)) (node (lf 3350935) (lf 97867675353126) (lf 3350935) (lf 3350935)))) (node (node (node (lf 918820095555379338) (lf 3260743) (lf 135254024044626) (lf 918820095555379338)) (node (lf 1433647) (lf 7600959370658021179432) (lf 1433647) (lf 1433647)) (node (lf 119860459298954) (lf 141297579147284) (lf 119860459298954) (lf 119860459298954)) (node (lf 909421) (lf 8560199054298754662412) (lf 909421) (lf 909421))) (node (node (lf 47832447000599) (lf 3416479) (lf 47832447000599) (lf 47832447000599)) (node (lf 33538661720085) (lf 8043618184630142189620) (lf 33538661720085) (lf 33538661720085)) (node (lf 1728595) (lf 1157554857613033508) (lf 1728595) (lf 1728595)) (node (lf 1675405039931916340) (lf 15838576660) (lf 1675405039931916340) (lf 1675405039931916340))) (node (node (lf 8043618172539877081226) (lf 9372080980121890029592) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 67624193450027) (lf 9298239979323086733370) (lf 67624193450027) (lf 67624193450027)) (node (lf 14564384981) (lf 1157536168196784198) (lf 14564384981) (lf 14564384981)) (node (lf 139654822838458) (lf 93469494558756) (lf 139654822838458) (lf 139654822838458))) (node (node (lf 12215238823) (lf 6862963501421172195358) (lf 12215238823) (lf 12215238823)) (node (lf 12819226783) (lf 725162012505718792) (lf 12819226783) (lf 12819226783)) (node (lf 6376054815) (lf 7748371176069194350600) (lf 6376054815) (lf 6376054815)) (node (lf 3522833) (lf 97867943788586) (lf 3522833) (lf 3522833))))) (node (node (node (node (lf 172045) (lf 3359007) (lf 8707773023381373927466) (lf 172045)) (node (lf 8560118009301034123428) (lf 7822257243650597011486) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 1515697) (lf 1157515273583230988) (lf 1515697) (lf 1515697)) (node (lf 1056857) (lf 8781559980984648679432) (lf 1056857) (lf 1056857))) (node (node (lf 113811198828687) (lf 3359063) (lf 9076861044835752968266) (lf 113811198828687)) (node (lf 131404458746023) (lf 6862999537914772619308) (lf 131404458746023) (lf 131404458746023)) (node (lf 61028197556239) (lf 1157516373765963798) (lf 61028197556239) (lf 61028197556239)) (node (lf 139104396091597) (lf 108861181181966) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 963870386419851410) (lf 6862900443329807499280) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 93694038668630720082395158) (lf 9371864823832450269238) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 102762974726248130400632852) (lf 1157560355305472038) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1684412239320891446) (lf 91269531746326) (lf 1684412239320891446) (lf 1684412239320891446))) (node (node (lf 52231030431771) (lf 6862963500321660567580) (lf 52231030431771) (lf 52231030431771)) (node (lf 138001260109979) (lf 9372081008709192351820) (lf 138001260109979) (lf 138001260109979)) (node (lf 104576584825608357357961242) (lf 1157552661676752978) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 9445872510601273245884) (lf 129753378816036) (lf 9445872510601273245884) (lf 9445872510601273245884)))) (node (node (node (lf 109962438312073) (lf 3375405) (lf 115460666966066) (lf 109962438312073)) (node (lf 1417261) (lf 8043735266125826129950) (lf 1417261) (lf 1417261)) (node (lf 14362984647) (lf 1157559254048997388) (lf 14362984647) (lf 14362984647)) (node (lf 2105553) (lf 84671790792716) (lf 2105553) (lf 2105553))) (node (node (lf 79724190736521) (lf 3285391) (lf 79724190736521) (lf 79724190736521)) (node (lf 11879702701) (lf 7896026214343152943150) (lf 11879702701) (lf 11879702701)) (node (lf 131406606491847) (lf 1157559254720086038) (lf 131406606491847) (lf 131406606491847)) (node (lf 69826438094895) (lf 11006148628) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 1269787) (lf 8043708236831480463376) (lf 1269787) (lf 1269787)) (node (lf 7010591510958326464662) (lf 9298276005921082507318) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 103367511432038939215151174) (lf 1107978977626996778) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 113643749955258445950812216) (lf 9224281846451064619030) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 8191210140627843072142) (lf 9150404801462079504412) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 8389107741) (lf 9150566962934502342742) (lf 8389107741) (lf 8389107741)) (node (lf 8191345281055680184474) (lf 1157560360003092588) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 2105473) (lf 9224317882944665042980) (lf 2105473) (lf 2105473)))) (node (node (node (lf 42334217707533) (lf 3359035) (lf 137452242026566) (lf 42334217707533)) (node (lf 130303739125901) (lf 6715425583125804515368) (lf 130303739125901) (lf 130303739125901)) (node (lf 1044953874766045320) (lf 1157552657113350158) (lf 1044953874766045320) (lf 1044953874766045320)) (node (lf 1621361844068098088) (lf 7453286323483111211020) (lf 1621361844068098088) (lf 1621361844068098088))) (node (node (lf 29139004497941) (lf 3342711) (lf 29139004497941) (lf 29139004497941)) (node (lf 102816619602099) (lf 9371909855430677545006) (lf 102816619602099) (lf 102816619602099)) (node (lf 5436416017) (lf 1157559254988521498) (lf 5436416017) (lf 5436416017)) (node (lf 132507192107217) (lf 909820588183601172) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 120407060603019) (lf 6862999526919656341528) (lf 120407060603019) (lf 120407060603019)) (node (lf 16711622839) (lf 9298086856935755857978) (lf 16711622839) (lf 16711622839)) (node (lf 9076798002144061571222) (lf 17248632906) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 8523833435) (lf 129752707727386) (lf 8523833435) (lf 8523833435))) (node (node (lf 12148121765) (lf 8043735265026314502172) (lf 12148121765) (lf 12148121765)) (node (lf 4228309023) (lf 88520082333708) (lf 4228309023) (lf 4228309023)) (node (lf 16980353243) (lf 801715503818244104) (lf 16980353243) (lf 16980353243)) (node (lf 3514795) (lf 127554489745446) (lf 3514795) (lf 3514795)))) (node (node (node (lf 918828892453732493) (lf 3490121) (lf 134155988795496) (lf 918828892453732493)) (node (lf 34637770711055) (lf 9371864816135868874792) (lf 34637770711055) (lf 34637770711055)) (node (lf 130306155323595) (lf 97867339808788) (lf 130306155323595) (lf 130306155323595)) (node (lf 1007727) (lf 9076707888363561631756) (lf 1007727) (lf 1007727))) (node (node (lf 1252047979033067543) (lf 3539325) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 101716973740197) (lf 8043735278220454035508) (lf 101716973740197) (lf 101716973740197)) (node (lf 185823505580115) (lf 1157562554194542628) (lf 185823505580115) (lf 185823505580115)) (node (lf 139104933028021) (lf 16778215444) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 51129237069845) (lf 6641539521041959993372) (lf 51129237069845) (lf 51129237069845)) (node (lf 67623924949019) (lf 9371864833728054919240) (lf 67623924949019) (lf 67623924949019)) (node (lf 14564368585) (lf 1157554859894734918) (lf 14564368585) (lf 14564368585)) (node (lf 68727732084797) (lf 8707628904894762926116) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 57727112241161) (lf 6715398556030482104350) (lf 57727112241161) (lf 57727112241161)) (node (lf 516153) (lf 10805641224) (lf 516153) (lf 516153)) (node (lf 14967070935) (lf 7453232278088559411208) (lf 14967070935) (lf 14967070935)) (node (lf 3326231) (lf 8560090984400371990570) (lf 3326231) (lf 3326231))))) (node (node (node (node (lf 1677860873) (lf 3178789) (lf 9224281857446180896810) (lf 1677860873)) (node (lf 8560118009301034107016) (lf 9150422816960100646942) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 2105521) (lf 1157518572118163468) (lf 2105521) (lf 2105521)) (node (lf 1827037) (lf 8781713103371979554824) (lf 1827037) (lf 1827037))) (node (node (lf 927837191354318991) (lf 3318163) (lf 9224444021117626990696) (lf 927837191354318991)) (node (lf 8781505959783715651750) (lf 7600896322462261133356) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 100949364644900102929465358) (lf 10805755926) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16980484269) (lf 134149948997646) (lf 16980484269) (lf 16980484269))) (node (node (lf 48929945346069) (lf 6420223621556246741008) (lf 48929945346069) (lf 48929945346069)) (node (lf 135802102669491) (lf 9371873831031705026614) (lf 135802102669491) (lf 135802102669491)) (node (lf 1098999269854716114) (lf 11409825834) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 136905775308983) (lf 8781415873493153955862) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 86440483642843358226989070) (lf 6715398554930970476572) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (node (lf 9224227824150620029082) (lf 9298122896727891165262) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 138003542139083) (lf 1108000967859552338) (lf 138003542139083) (lf 138003542139083)) (node (lf 115457138711704186634747966) (lf 137449960325156) (lf 115457138711704186634747966) (lf 115457138711704186634747966)))) (node (node (node (lf 11476770955) (lf 3522861) (lf 134152364916786) (lf 11476770955)) (node (lf 59926403915789) (lf 9298122870339612098590) (lf 59926403915789) (lf 59926403915789)) (node (lf 99135754527527676485877768) (lf 1157509776159227918) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 2007273) (lf 7453223273088327909388) (lf 2007273) (lf 2007273))) (node (node (lf 7674566190327676371080) (lf 3482023) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 11879686313) (lf 8855274920576303972398) (lf 11879686313) (lf 11879686313)) (node (lf 8781650092566125297862) (lf 1157515274522755098) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 140203773255855) (lf 1062939679260966932) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 50031738740763) (lf 6641530511643681980440) (lf 50031738740763) (lf 50031738740763)) (node (lf 9076653869361651826838) (lf 7896107285733515526202) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 135804250415303) (lf 17248436274) (lf 135804250415303) (lf 135804250415303)) (node (lf 136905775456441) (lf 7453223280784909303834) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 270361) (lf 7600896313666168111132) (lf 270361) (lf 270361)) (node (lf 16980091067) (lf 9372026971011221946454) (lf 16980091067) (lf 16980091067)) (node (lf 9224371956382669815962) (lf 1157560360137310318) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 1056881) (lf 9224443983734231646244) (lf 1056881) (lf 1056881)))) (node (node (node (lf 112709673787531) (lf 3440961) (lf 130855440597066) (lf 112709673787531)) (node (lf 103915460010125) (lf 8855256902879259574312) (lf 103915460010125) (lf 103915460010125)) (node (lf 6107553867) (lf 1157555955648282638) (lf 6107553867) (lf 6107553867)) (node (lf 16712016073) (lf 115458116829196) (lf 16712016073) (lf 16712016073))) (node (node (lf 46732801155093) (lf 3449251) (lf 46732801155093) (lf 46732801155093)) (node (lf 102266796671155) (lf 7379517383576880857140) (lf 102266796671155) (lf 102266796671155)) (node (lf 16174948559) (lf 1157518573728776228) (lf 16174948559) (lf 16174948559)) (node (lf 9445818464107209818288) (lf 1125993373518610452) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 102815008776331) (lf 8043591147639215128600) (lf 102815008776331) (lf 102815008776331)) (node (lf 12416524441) (lf 9150548933142830039098) (lf 12416524441) (lf 12416524441)) (node (lf 8120901719) (lf 17248878696) (lf 8120901719) (lf 8120901719)) (node (lf 140204713140411) (lf 8707809043382299934746) (lf 140204713140411) (lf 140204713140411))) (node (node (lf 161631296618535) (lf 9150566931048665137180) (lf 161631296618535) (lf 161631296618535)) (node (lf 8523341855) (lf 141303619682337) (lf 8523341855) (lf 8523341855)) (node (lf 16980353229) (lf 945830694041583624) (lf 16980353229) (lf 16980353229)) (node (lf 3244303) (lf 135251071254566) (lf 3244303) (lf 3244303)))) (node (node (node (lf 43433863553039) (lf 3539277) (lf 134156257230956) (lf 43433863553039)) (node (lf 97318524510351) (lf 9298086847040151207976) (lf 97318524510351) (lf 97318524510351)) (node (lf 130305886871693) (lf 108862456250388) (lf 130305886871693) (lf 130305886871693)) (node (lf 1007659) (lf 765690004797292558) (lf 1007659) (lf 1007659))) (node (node (lf 118207768879251) (lf 3441023) (lf 118207768879251) (lf 118207768879251)) (node (lf 134702322573477) (lf 9372026952319524274228) (lf 134702322573477) (lf 134702322573477)) (node (lf 120410819158163) (lf 11141390374) (lf 120410819158163) (lf 120410819158163)) (node (lf 16980549845) (lf 1126010965704917012) (lf 16980549845) (lf 16980549845))) (node (node (lf 85837127663781805736280076) (lf 7526983236581629083676) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 103916399648939) (lf 9371873840927309676616) (lf 103916399648939) (lf 103916399648939)) (node (lf 14564270233) (lf 1157562556476244038) (lf 14564270233) (lf 14564270233)) (node (lf 68727329366077) (lf 97867541135396) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 89464347826477860678565896) (lf 8043564129339985739806) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 499761) (lf 1157554855733985288) (lf 499761) (lf 499761)) (node (lf 14967038159) (lf 9224137723566407106568) (lf 14967038159) (lf 14967038159)) (node (lf 3473689) (lf 111062083518506) (lf 3473689) (lf 3473689))))) (node (node (node (node (lf 40134926082057) (lf 3227943) (lf 9003074050948594499626) (lf 40134926082057)) (node (lf 96218878664843) (lf 7600977379558972555294) (lf 96218878664843) (lf 96218878664843)) (node (lf 179225630408775) (lf 891801246301208588) (lf 179225630408775) (lf 179225630408775)) (node (lf 1826977) (lf 675616911396077580) (lf 1826977) (lf 1826977))) (node (node (lf 26939175854093) (lf 3473761) (lf 26939175854093) (lf 26939175854093)) (node (lf 8781505959233624260750) (lf 9150422824656682041388) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 131405666967751) (lf 1157540563022135318) (lf 131405666967751) (lf 131405666967751)) (node (lf 1957999) (lf 10066509844) (lf 1957999) (lf 1957999))) (node (node (lf 84628054252200188107194376) (lf 9371720687753653223440) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 105015642841255) (lf 9150548930943806783542) (lf 105015642841255) (lf 105015642841255)) (node (lf 134155184283858) (lf 1157540564364312618) (lf 134155184283858) (lf 134155184283858)) (node (lf 1144050661371592886) (lf 111060741341206) (lf 1144050661371592886) (lf 1144050661371592886))) (node (node (lf 86441664369572614550765582) (lf 8043564128240474112028) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 4094124085) (lf 9371927887421373104206) (lf 4094124085) (lf 4094124085)) (node (lf 138003676356819) (lf 1157555961688080488) (lf 138003676356819) (lf 138003676356819)) (node (lf 140204578824415) (lf 7748542328248197529636) (lf 140204578824415) (lf 140204578824415)))) (node (node (node (lf 13624270987) (lf 3227955) (lf 8707809056576439468082) (lf 13624270987)) (node (lf 97318390292645) (lf 9371927861033094037534) (lf 97318390292645) (lf 97318390292645)) (node (lf 128107668906183) (lf 765700456868823054) (lf 128107668906183) (lf 128107668906183)) (node (lf 2007205) (lf 91268860657676) (lf 2007205) (lf 2007205))) (node (node (lf 10403111059) (lf 3277173) (lf 10403111059) (lf 10403111059)) (node (lf 16174686377) (lf 9371846805035894243374) (lf 16174686377) (lf 16174686377)) (node (lf 8781650092566125265038) (lf 10805788698) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 1144046262788145326) (lf 11140382740) (lf 1144046262788145326) (lf 1144046262788145326))) (node (node (lf 1270064576834289691) (lf 6641539518842936737816) (lf 1270064576834289691) (lf 1270064576834289691)) (node (lf 3825639449) (lf 9371846811632964010042) (lf 3825639449) (lf 3825639449)) (node (lf 122609976631447) (lf 1157552659529269298) (lf 122609976631447) (lf 122609976631447)) (node (lf 9445854496202495295672) (lf 9224119719063502241818) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 1319065) (lf 8855274910680699322396) (lf 1319065) (lf 1319065)) (node (lf 12684992669) (lf 9298239996915272777818) (lf 12684992669) (lf 12684992669)) (node (lf 6241869853) (lf 1126035157578367094) (lf 6241869853) (lf 6241869853)) (node (lf 2105585) (lf 8707628905994274553894) (lf 2105585) (lf 2105585)))) (node (node (node (lf 112710479126669) (lf 3547567) (lf 127557442535506) (lf 112710479126669)) (node (lf 6936768500368374268044) (lf 7600896320263237877800) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 120410416439435) (lf 1157560353694859278) (lf 120410416439435) (lf 120410416439435)) (node (lf 136905372803241) (lf 135249326424076) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 5704687637) (lf 3187075) (lf 5704687637) (lf 5704687637)) (node (lf 1482805) (lf 8043600170231632674868) (lf 1482805) (lf 1482805)) (node (lf 14027432081) (lf 1157536165915082788) (lf 14027432081) (lf 14027432081)) (node (lf 68727597867093) (lf 13288128532) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 6862900449933387776138) (lf 9371765728147973521432) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 1531963) (lf 9150566947541339553850) (lf 1531963) (lf 1531963)) (node (lf 5973385241) (lf 16375881844) (lf 5973385241) (lf 5973385241)) (node (lf 139654890217658) (lf 7453232293481722200100) (lf 139654890217658) (lf 139654890217658))) (node (node (lf 100067236446375) (lf 9372062967922403770396) (lf 100067236446375) (lf 100067236446375)) (node (lf 17114325179) (lf 1157502079175065608) (lf 17114325179) (lf 17114325179)) (node (lf 6376087631) (lf 84671522357256) (lf 6376087631) (lf 6376087631)) (node (lf 3408145) (lf 9002920926362240368678) (lf 3408145) (lf 3408145)))) (node (node (node (lf 1216014783430770703) (lf 3195219) (lf 135255903092846) (lf 1216014783430770703)) (node (lf 131403519221903) (lf 9298239969427482083368) (lf 131403519221903) (lf 131403519221903)) (node (lf 1062963875027697804) (lf 129753177489428) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 8389533805) (lf 82472901722126) (lf 8389533805) (lf 8389533805))) (node (node (lf 100615985488019) (lf 6641512492847125954576) (lf 100615985488019) (lf 100615985488019)) (node (lf 1098979476296319140) (lf 8043618185729653817398) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 119860996235410) (lf 1157540564095877158) (lf 119860996235410) (lf 119860996235410)) (node (lf 1135043461982617780) (lf 1126029657402867732) (lf 1135043461982617780) (lf 1135043461982617780))) (node (node (lf 990895282853224602) (lf 8043492070646436053020) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 138001394393259) (lf 9298239987019668127816) (lf 138001394393259) (lf 138001394393259)) (node (lf 67626206978075) (lf 1157552661139882058) (lf 67626206978075) (lf 67626206978075)) (node (lf 114852675792886373586534460) (lf 8781451909986754379812) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 97318121824393) (lf 6863008537417445982238) (lf 97318121824393) (lf 97318121824393)) (node (lf 1564857) (lf 1157559253780561928) (lf 1564857) (lf 1564857)) (node (lf 14966972575) (lf 111059801817096) (lf 14966972575) (lf 14966972575)) (node (lf 3244315) (lf 130853293113386) (lf 3244315) (lf 3244315)))))) (node (node (node (node (node (lf 106505) (lf 3391773) (lf 9224263843047671382058) (lf 106505)) (node (lf 101716168319113) (lf 7379535385880762466334) (lf 101716168319113) (lf 101716168319113)) (node (lf 1548465) (lf 141296639574028) (lf 1548465) (lf 1548465)) (node (lf 761945) (lf 135249057988616) (lf 761945) (lf 761945))) (node (node (lf 113811198713999) (lf 3391829) (lf 9224281872839343685702) (lf 113811198713999)) (node (lf 131404458746027) (lf 7600842279266732589100) (lf 131404458746027) (lf 131404458746027)) (node (lf 61028197556295) (lf 141303753916436) (lf 61028197556295) (lf 61028197556295)) (node (lf 68726792233005) (lf 7453250295785603809294) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 963857191877664914) (lf 8043483056850111528976) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 65424633258023) (lf 9150485880549023481910) (lf 65424633258023) (lf 65424633258023)) (node (lf 64327135158293) (lf 1157555957258895398) (lf 64327135158293) (lf 64327135158293)) (node (lf 69826975031351) (lf 7453223278585886048278) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 52228882915351) (lf 6641584557038233780252) (lf 52228882915351) (lf 52228882915351)) (node (lf 138001528610971) (lf 9371927886321861476428) (lf 138001528610971) (lf 138001528610971)) (node (lf 50033349713947) (lf 1126010965704917025) (lf 50033349713947) (lf 50033349713947)) (node (lf 9445872513900345131196) (lf 111061680865316) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 92369178460297) (lf 3457321) (lf 9224480015829785559082) (lf 92369178460297)) (node (lf 95669055742090) (lf 8855364983772758523934) (lf 95669055742090) (lf 95669055742090)) (node (lf 117661570236615) (lf 1157554856002420748) (lf 117661570236615) (lf 117661570236615)) (node (lf 1777873) (lf 945832893064839180) (lf 1777873) (lf 1777873))) (node (node (lf 82209907429036952849072140) (lf 3211625) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 3288670225) (lf 9371873825534146887724) (lf 3288670225) (lf 3288670225)) (node (lf 131406606491851) (lf 1071945232067444758) (lf 131406606491851) (lf 131406606491851)) (node (lf 62129856700463) (lf 747687700647411732) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 972878685320454294) (lf 8043681215233716191248) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 135802505322663) (lf 9371927874227233570870) (lf 135802505322663) (lf 135802505322663)) (node (lf 65426781003799) (lf 1157555957527330858) (lf 65426781003799) (lf 65426781003799)) (node (lf 66528440393833) (lf 137449020801046) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 8191075032088930599054) (lf 6863008536317934354460) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 8389107765) (lf 9372026969911710318676) (lf 8389107765) (lf 8389107765)) (node (lf 138003407855771) (lf 1157555961956515948) (lf 138003407855771) (lf 138003407855771)) (node (lf 9445881521099733975230) (lf 9224281854147646013476) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 1155085) (lf 3424565) (lf 130855172161606) (lf 1155085)) (node (lf 130303739125925) (lf 9372080983420424912926) (lf 130303739125925) (lf 130303739125925)) (node (lf 1044949476249747592) (lf 1157536164438687758) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 62129453998121) (lf 8781415867995595816972) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 14161436819) (lf 3252619) (lf 14161436819) (lf 14161436819)) (node (lf 168228903354419) (lf 8043744282121173909550) (lf 168228903354419) (lf 168228903354419)) (node (lf 7583965261) (lf 1157554856941944858) (lf 7583965261) (lf 7583965261)) (node (lf 111225898279995991730552880) (lf 1125991174495322132) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 102814874558611) (lf 6641602569237720039448) (lf 102814874558611) (lf 102814874558611)) (node (lf 12416639157) (lf 8043708259921224646714) (lf 12416639157) (lf 12416639157)) (node (lf 135804116066455) (lf 1157562555134066738) (lf 135804116066455) (lf 135804116066455)) (node (lf 8389615707) (lf 108861986488346) (lf 8389615707) (lf 8389615707))) (node (node (lf 99517413531813) (lf 8043699236229295472668) (lf 99517413531813) (lf 99517413531813)) (node (lf 4228341791) (lf 9372081028500401651824) (lf 4228341791) (lf 4228341791)) (node (lf 8389369885) (lf 6272532570977943535624) (lf 8389369885) (lf 8389369885)) (node (lf 3416479) (lf 108862791794726) (lf 3416479) (lf 3416479)))) (node (node (node (lf 918828891648401546) (lf 3293511) (lf 137453047332946) (lf 918828891648401546)) (node (lf 25841409253391) (lf 7896107275837910876200) (lf 25841409253391) (lf 25841409253391)) (node (lf 119860593516682) (lf 90170758299668) (lf 119860593516682) (lf 119860593516682)) (node (lf 1007725) (lf 8707773006888699510796) (lf 1007725) (lf 1007725))) (node (node (lf 47832447049751) (lf 3441021) (lf 47832447049751) (lf 47832447049751)) (node (lf 64324987297813) (lf 9371864822732938641460) (lf 64324987297813) (lf 64324987297813)) (node (lf 50033618231379) (lf 1157555957124677668) (lf 50033618231379) (lf 50033618231379)) (node (lf 1675407238955171892) (lf 15972810772) (lf 1675407238955171892) (lf 1675407238955171892))) (node (node (lf 1286173) (lf 6198817663272125448220) (lf 1286173) (lf 1286173)) (node (lf 67624193450011) (lf 9372026955618059157562) (lf 67624193450011) (lf 67624193450011)) (node (lf 14564384969) (lf 1157540566243360838) (lf 14564384969) (lf 14564384969)) (node (lf 2072701) (lf 7305676355290286866468) (lf 2072701) (lf 2072701))) (node (node (lf 1384489) (lf 8043555122140730982430) (lf 1384489) (lf 1384489)) (node (lf 17114325167) (lf 738678858701897736) (lf 17114325167) (lf 17114325167)) (node (lf 8523604047) (lf 8707601867903835865096) (lf 8523604047) (lf 8523604047)) (node (lf 3211543) (lf 7305712387385840779306) (lf 3211543) (lf 3211543))))) (node (node (node (node (lf 303117) (lf 3408159) (lf 8781559999676346351658) (lf 303117)) (node (lf 8560081976655523119240) (lf 7896044219945569435678) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 1515681) (lf 747686058225090572) (lf 1515681) (lf 1515681)) (node (lf 729121) (lf 9002920909869565952008) (lf 729121) (lf 729121))) (node (node (lf 783713206245908618) (lf 3424599) (lf 9224434997425697816650) (lf 783713206245908618)) (node (lf 131403384938639) (lf 7822230229749414133804) (lf 131403384938639) (lf 131403384938639)) (node (lf 61028197523471) (lf 1157518572789252118) (lf 61028197523471) (lf 61028197523471)) (node (lf 139104396091565) (lf 111060204470286) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 1253401) (lf 7526983229984559317008) (lf 1253401) (lf 1253401)) (node (lf 93696104730989123407855638) (lf 7896134305132256542774) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 12544308438262711230484) (lf 1157562554328760358) (lf 12544308438262711230484) (lf 12544308438262711230484)) (node (lf 1684415537855774774) (lf 7453232285785140805654) (lf 1684415537855774774) (lf 1684415537855774774))) (node (node (lf 34636696838159) (lf 8043555121041219354652) (lf 34636696838159) (lf 34636696838159)) (node (lf 138001260044443) (lf 8043744299713359953998) (lf 138001260044443) (lf 138001260044443)) (node (lf 121510733439179) (lf 1157554860700041298) (lf 121510733439179) (lf 121510733439179)) (node (lf 2089087) (lf 130852890460196) (lf 2089087) (lf 2089087)))) (node (node (node (lf 900812294652559497) (lf 3391789) (lf 127555295051826) (lf 900812294652559497)) (node (lf 24741897609229) (lf 8855392005370522796062) (lf 24741897609229) (lf 24741897609229)) (node (lf 1646665) (lf 88520215658510) (lf 1646665) (lf 1646665)) (node (lf 1712289) (lf 6272631652368769122316) (lf 1712289) (lf 1712289))) (node (node (lf 97316511015049) (lf 3408241) (lf 97316511015049) (lf 97316511015049)) (node (lf 11879702697) (lf 9150404811357684154414) (lf 11879702697) (lf 11879702697)) (node (lf 122609439662223) (lf 1157560354231730198) (lf 122609439662223) (lf 122609439662223)) (node (lf 140203907735759) (lf 891802890870751252) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 32437673631771) (lf 9372026932528314974224) (lf 32437673631771) (lf 32437673631771)) (node (lf 9076653869361651925158) (lf 9372062982216054931510) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 103367511432038939215151126) (lf 1157560355573907498) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 113643749955258445145505848) (lf 9224443976037650251798) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 1318945) (lf 9371765730346996776988) (lf 1318945) (lf 1318945)) (node (lf 12685107381) (lf 9298140915524447191126) (lf 12685107381) (lf 12685107381)) (node (lf 9224371956933029675162) (lf 1126029660020228204) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1056895) (lf 8781713118765142343716) (lf 1056895) (lf 1056895)))) (node (node (node (lf 42334217805837) (lf 3350935) (lf 115462277578826) (lf 42334217805837)) (node (lf 97318390243469) (lf 7822230227550390878248) (lf 97318390243469) (lf 97318390243469)) (node (lf 1663051) (lf 1062938032275816462) (lf 1663051) (lf 1663051)) (node (lf 1621357445551554600) (lf 8707664920497642422284) (lf 1621357445551554600) (lf 1621357445551554600))) (node (node (lf 46731190542357) (lf 3375481) (lf 46731190542357) (lf 46731190542357)) (node (lf 100617462112403) (lf 9372026949020989390894) (lf 100617462112403) (lf 100617462112403)) (node (lf 7583965201) (lf 1157560354500165658) (lf 7583965201) (lf 7583965201)) (node (lf 132507192107185) (lf 1062942977795899412) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 120409073885339) (lf 7527082313574408159256) (lf 120409073885339) (lf 120409073885339)) (node (lf 12416622761) (lf 9371873833230728282170) (lf 12416622761) (lf 12416622761)) (node (lf 9076770979996205891734) (lf 14094180434) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 8523833403) (lf 130852219371546) (lf 8523833403) (lf 8523833403))) (node (node (lf 98967590600869) (lf 8043744272225569259548) (lf 98967590600869) (lf 98967590600869)) (node (lf 8523341879) (lf 88520216551438) (lf 8523341879) (lf 8523341879)) (node (lf 14832853149) (lf 9126969352) (lf 14832853149) (lf 14832853149)) (node (lf 3547567) (lf 129753513033766) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1171471) (lf 3539273) (lf 135255500439656) (lf 1171471)) (node (lf 61026049777679) (lf 7896134297435675148328) (lf 61026049777679) (lf 61026049777679)) (node (lf 114912724082829) (lf 141299189956628) (lf 114912724082829) (lf 114912724082829)) (node (lf 909387) (lf 9224281840953506480140) (lf 909387) (lf 909387))) (node (node (lf 1252047979033116695) (lf 3359103) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 134702591025331) (lf 8855392017465150701620) (lf 134702591025331) (lf 134702591025331)) (node (lf 185823505596499) (lf 765703206922960934) (lf 185823505596499) (lf 185823505596499)) (node (lf 16712114389) (lf 1062960569982205972) (lf 16712114389) (lf 16712114389))) (node (node (lf 33537051025421) (lf 6715326497336932417564) (lf 33537051025421) (lf 33537051025421)) (node (lf 67623924883483) (lf 8855365006862502707272) (lf 67623924883483) (lf 67623924883483)) (node (lf 16711885013) (lf 1157555959406379078) (lf 16711885013) (lf 16711885013)) (node (lf 68727732019293) (lf 8781415881189735350308) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 57727112224777) (lf 6862972508620426952734) (lf 57727112224777) (lf 57727112224777)) (node (lf 516145) (lf 17248092168) (lf 516145) (lf 516145)) (node (lf 14967070927) (lf 93467615510536) (lf 14967070927) (lf 14967070927)) (node (lf 3375385) (lf 9002812842170206535722) (lf 3375385) (lf 3375385))))) (node (node (node (node (lf 22541666230281) (lf 3260709) (lf 9224317886243199926314) (lf 22541666230281)) (node (lf 1400875) (lf 9297996769550045495326) (lf 1400875) (lf 1400875)) (node (lf 2105505) (lf 1157522970164740108) (lf 2105505) (lf 2105505)) (node (lf 1827033) (lf 9224434961141814099976) (lf 1827033) (lf 1827033))) (node (node (lf 927837191354310794) (lf 3375457) (lf 9224444023316650246252) (lf 927837191354310794)) (node (lf 8781442908838841073806) (lf 7896044227642150830124) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 100949364644900102929432590) (lf 17248206870) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 15906480301) (lf 135249460641806) (lf 15906480301) (lf 15906480301))) (node (node (lf 84626873552489231146975240) (lf 6420241635954756255760) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 101717107859607) (lf 9371900852629469298742) (lf 101717107859607) (lf 101717107859607)) (node (lf 120960776315090) (lf 17248370730) (lf 120960776315090) (lf 120960776315090)) (node (lf 140204310192311) (lf 9224137731262988501014) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 86441664234464075638292494) (lf 6862972507520915324956) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (node (lf 9224227824150619963546) (lf 9371909873022863589454) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 121510733373595) (lf 1157560358258262098) (lf 121510733373595) (lf 121510733373595)) (node (lf 115457138711704186634616894) (lf 7453376408669798318116) (lf 115457138711704186634616894) (lf 115457138711704186634616894)))) (node (node (node (lf 13624254603) (lf 3359023) (lf 135251876560946) (lf 13624254603)) (node (lf 90671650296583557193433100) (lf 8855419026968287068190) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 12101532535098593320968) (lf 1157515273717448718) (lf 12101532535098593320968) (lf 12101532535098593320968)) (node (lf 1908901) (lf 7748371178268217606156) (lf 1908901) (lf 1908901))) (node (node (lf 7674638256168252850316) (lf 3506545) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 11879686289) (lf 9371783754641110941742) (lf 11879686289) (lf 11879686289)) (node (lf 8191291231262545068174) (lf 1157516374034399258) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 139654084813006) (lf 1071946878649925652) (lf 139654084813006) (lf 139654084813006))) (node (node (lf 1270046982769180699) (lf 6862891440528599253016) (lf 1270046982769180699) (lf 1270046982769180699)) (node (lf 9076653868811560468630) (lf 8043681238323460374586) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 119311441649815) (lf 1157533967831318578) (lf 119311441649815) (lf 119311441649815)) (node (lf 9445854497302812360920) (lf 7748371185964799000602) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 270353) (lf 7822257242551085383708) (lf 270353) (lf 270353)) (node (lf 12685058221) (lf 9298276023513268551766) (lf 12685058221) (lf 12685058221)) (node (lf 6241869909) (lf 1126030759531855982) (lf 6241869909) (lf 6241869909)) (node (lf 2105599) (lf 93469628776486) (lf 2105599) (lf 2105599)))) (node (node (node (lf 95118293049483) (lf 3473729) (lf 134153975529546) (lf 95118293049483)) (node (lf 130304812884133) (lf 9150404808059149271080) (lf 130304812884133) (lf 130304812884133)) (node (lf 120410416455883) (lf 1098966829294845966) (lf 120410416455883) (lf 120410416455883)) (node (lf 16712016041) (lf 129751768203276) (lf 16712016041) (lf 16712016041))) (node (node (lf 3557007381) (lf 3473785) (lf 3557007381) (lf 3557007381)) (node (lf 100067639189650) (lf 7527091336166825705524) (lf 100067639189650) (lf 100067639189650)) (node (lf 14027448465) (lf 11007172644) (lf 14027448465) (lf 14027448465)) (node (lf 9445818464106941382832) (lf 11945787412) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 120407194820747) (lf 8855247886883911794712) (lf 120407194820747) (lf 120407194820747)) (node (lf 16711622825) (lf 9298122885732774887482) (lf 16711622825) (lf 16711622825)) (node (lf 5973401625) (lf 15839010924) (lf 5973401625) (lf 5973401625)) (node (lf 139105067032763) (lf 6272640672762163413028) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 161631833489447) (lf 9298140883638609985564) (lf 161631833489447) (lf 161631833489447)) (node (lf 12819325111) (lf 134151224172660) (lf 12819325111) (lf 12819325111)) (node (lf 14832738461) (lf 82472499068936) (lf 14832738461) (lf 14832738461)) (node (lf 3260687) (lf 137450094542886) (lf 3260687) (lf 3260687)))) (node (node (node (lf 43433863667727) (lf 3359055) (lf 135255768875116) (lf 43433863667727)) (node (lf 131403519221931) (lf 8855401018067335692328) (lf 131403519221931) (lf 131403519221931)) (node (lf 130306960629901) (lf 141300532297748) (lf 130306960629901) (lf 130306960629901)) (node (lf 614443) (lf 9529622542) (lf 614443) (lf 614443))) (node (node (lf 100615985504407) (lf 3473791) (lf 100615985504407) (lf 100615985504407)) (node (lf 846777897163571364) (lf 9372062981116543303732) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 120410953375891) (lf 17248337958) (lf 120410953375891) (lf 120410953375891)) (node (lf 16980549813) (lf 1062964968028782612) (lf 16980549813) (lf 16980549813))) (node (node (lf 85837127663781805736230924) (lf 7600770212876601507868) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 103916399648923) (lf 8855401035659521736776) (lf 103916399648923) (lf 103916399648923)) (node (lf 16711884953) (lf 945866983227408458) (lf 16711884953) (lf 16711884953)) (node (lf 114852675792889672658419772) (lf 7305712384087305895972) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 97318121824421) (lf 6862999530218191224862) (lf 97318121824421) (lf 97318121824421)) (node (lf 1056825) (lf 1071945231127920648) (lf 1056825) (lf 1056825)) (node (lf 17114587351) (lf 97865662087176) (lf 17114587351) (lf 17114587351)) (node (lf 3490073) (lf 115460130095146) (lf 3490073) (lf 3490073))))) (node (node (node (node (lf 92919001391241) (lf 3260711) (lf 9076861027243566923818) (lf 92919001391241)) (node (lf 102815948431499) (lf 8043699237328807100446) (lf 102815948431499) (lf 102815948431499)) (node (lf 179226167279687) (lf 909815644810723340) (lf 179226167279687) (lf 179226167279687)) (node (lf 1810649) (lf 765688905285664780) (lf 1810649) (lf 1810649))) (node (node (lf 44531361898509) (lf 3490145) (lf 44531361898509) (lf 44531361898509)) (node (lf 3288719401) (lf 9297996777246626889772) (lf 3288719401) (lf 3288719401)) (node (lf 114912858267791) (lf 1044923634303172630) (lf 114912858267791) (lf 114912858267791)) (node (lf 8523751535) (lf 909809593067159572) (lf 8523751535) (lf 8523751535))) (node (node (lf 101715094462601) (lf 7527055287578597376016) (lf 101715094462601) (lf 101715094462601)) (node (lf 100617327796375) (lf 9298122883533751631926) (lf 100617327796375) (lf 100617327796375)) (node (lf 134155184308437) (lf 1157552658992398378) (lf 134155184308437) (lf 134155184308437)) (node (lf 136356019486902) (lf 129752439291926) (lf 136356019486902) (lf 136356019486902))) (node (node (lf 87421577519247) (lf 6862999529118679597084) (lf 87421577519247) (lf 87421577519247)) (node (lf 4094124077) (lf 9150666037728258162766) (lf 4094124077) (lf 4094124077)) (node (lf 138003676356811) (lf 1157559260223012968) (lf 138003676356811) (lf 138003676356811)) (node (lf 140204578824383) (lf 8560199067492894195748) (lf 140204578824383) (lf 140204578824383)))) (node (node (node (lf 11476885643) (lf 3277107) (lf 111063962566726) (lf 11476885643)) (node (lf 97318390292621) (lf 9150666011339979096094) (lf 97318390292621) (lf 97318390292621)) (node (lf 119310502125705) (lf 1157518572252381198) (lf 119310502125705) (lf 119310502125705)) (node (lf 134156258181284) (lf 93467883945996) (lf 134156258181284) (lf 134156258181284))) (node (node (lf 12013723795) (lf 3309941) (lf 12013723795) (lf 12013723795)) (node (lf 16174686353) (lf 7896134300734210031662) (lf 16174686353) (lf 16174686353)) (node (lf 8781650092016033906830) (lf 1157533966220705818) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 139654017433774) (lf 891803990382395412) (lf 139654017433774) (lf 139654017433774))) (node (node (lf 87421711769747) (lf 6862900447727854010392) (lf 87421711769747) (lf 87421711769747)) (node (lf 8120639541) (lf 8043699252721969889338) (lf 8120639541) (lf 8120639541)) (node (lf 135804116164807) (lf 1157554858552557618) (lf 135804116164807) (lf 135804116164807)) (node (lf 2056315) (lf 93468823470106) (lf 2056315) (lf 2056315))) (node (node (lf 1319057) (lf 9150422815860589019164) (lf 1319057) (lf 1319057)) (node (lf 16980091053) (lf 9372026973210245202010) (lf 16980091053) (lf 16980091053)) (node (lf 8389369941) (lf 1157562559697469558) (lf 8389369941) (lf 8389369941)) (node (lf 3219847) (lf 9002776811174164250662) (lf 3219847) (lf 3219847)))) (node (node (node (lf 112711552868493) (lf 3162439) (lf 129756465823826) (lf 112711552868493)) (node (lf 8707709976289488486564) (lf 8043618178033072422952) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 119860593524939) (lf 1125988427059118094) (lf 119860593524939) (lf 119860593524939)) (node (lf 132506789159081) (lf 137448349712396) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 1237015) (lf 3219847) (lf 1237015) (lf 1237015)) (node (lf 29140480991253) (lf 9150404814656219037748) (lf 29140480991253) (lf 29140480991253)) (node (lf 16174948553) (lf 1157540563961659428) (lf 16174948553) (lf 16174948553)) (node (lf 68727597867061) (lf 13556596756) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 8043492070650799079562) (lf 8043618169236979400728) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 67624059232283) (lf 9298140900131284402234) (lf 67624059232283) (lf 67624059232283)) (node (lf 8120901705) (lf 17248977012) (lf 8120901705) (lf 8120901705)) (node (lf 1144052860663316666) (lf 8707610890496253411364) (lf 1144052860663316666) (lf 1144052860663316666))) (node (node (lf 100067236446375) (lf 9372080982320913285148) (lf 100067236446375) (lf 100067236446375)) (node (lf 12819292335) (lf 725157614459142152) (lf 12819292335) (lf 12819292335)) (node (lf 8523604059) (lf 8707556831907562078216) (lf 8523604059) (lf 8523604059)) (node (lf 3440913) (lf 9224281855247157641254) (lf 3440913) (lf 3440913)))) (node (node (node (lf 87420906365067) (lf 3227987) (lf 137454926381166) (lf 87420906365067)) (node (lf 105015105904807) (lf 9372026945722454507560) (lf 105015105904807) (lf 105015105904807)) (node (lf 8707854109071898132620) (lf 141303082745876) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 7584194637) (lf 6567779558648170446862) (lf 7584194637) (lf 7584194637))) (node (node (lf 118208171532435) (lf 5829873768000938803216) (lf 118208171532435) (lf 118208171532435)) (node (lf 1098981675319574692) (lf 9150422830154240180278) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 119861130453138) (lf 1044926383820439590) (lf 119861130453138) (lf 119861130453138)) (node (lf 2023543) (lf 1126030756914511892) (lf 2023543) (lf 2023543))) (node (node (lf 8117414157133615939724) (lf 8855148809891132719132) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 138001394393243) (lf 9372026963314640552008) (lf 138001394393243) (lf 138001394393243)) (node (lf 52232909905947) (lf 1062960569982205985) (lf 52232909905947) (lf 52232909905947)) (node (lf 139105067245805) (lf 9002812838871671652388) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 101716168335497) (lf 7896026205547059920926) (lf 101716168335497) (lf 101716168335497)) (node (lf 1564849) (lf 1107974028146950152) (lf 1564849) (lf 1564849)) (node (lf 17114587295) (lf 115457848393736) (lf 17114587295) (lf 17114587295)) (node (lf 3277083) (lf 134151828045866) (lf 3277083) (lf 3277083)))))) (node (node (node (node (node (lf 172041) (lf 3440925) (lf 7748542331546732412970) (lf 172041)) (node (lf 128104447385737) (lf 7527109338470707314718) (lf 128104447385737) (lf 128104447385737)) (node (lf 1548449) (lf 1157507577001721868) (lf 1548449) (lf 1548449)) (node (lf 761937) (lf 137448081276936) (lf 761937) (lf 761937))) (node (node (lf 96217938911371) (lf 3424597) (lf 9224317903835385970762) (lf 96217938911371)) (node (lf 131403384971407) (lf 8855220876281263800364) (lf 131403384971407) (lf 131403384971407)) (node (lf 43435743043599) (lf 1157509776696098838) (lf 43435743043599) (lf 43435743043599)) (node (lf 16980517101) (lf 8781415869095107444750) (lf 16980517101) (lf 16980517101))) (node (node (lf 963870386017198226) (lf 9371648630159615164432) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 65424633258007) (lf 9371846809433940754486) (lf 65424633258007) (lf 65424633258007)) (node (lf 64327672045589) (lf 1157559255793827878) (lf 64327672045589) (lf 64327672045589)) (node (lf 1684415537923154006) (lf 8707601875600417259542) (lf 1684415537923154006) (lf 1684415537923154006))) (node (node (lf 34636696870927) (lf 6862945485923151052828) (lf 34636696870927) (lf 34636696870927)) (node (lf 102816351084699) (lf 9372026965513663807564) (lf 102816351084699) (lf 102816351084699)) (node (lf 67626072694811) (lf 1126010968322555978) (lf 67626072694811) (lf 67626072694811)) (node (lf 9445872513900345000124) (lf 115459727441956) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 109961364504713) (lf 3506473) (lf 108863597101106) (lf 109961364504713)) (node (lf 102266125508746) (lf 9150512888952648220702) (lf 102266125508746) (lf 102266125508746)) (node (lf 13826064583) (lf 1157555955514064908) (lf 13826064583) (lf 13826064583)) (node (lf 2105561) (lf 1125976880844013580) (lf 2105561) (lf 2105561))) (node (node (lf 82209907429036952849072136) (lf 3309929) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 7583703081) (lf 9372026947921477763116) (lf 7583703081) (lf 7583703081)) (node (lf 122609439694991) (lf 1157555956185153558) (lf 122609439694991) (lf 122609439694991)) (node (lf 8523735119) (lf 765702099425329172) (lf 8523735119) (lf 8523735119))) (node (node (lf 7969822190145161576584) (lf 7600977371862391160848) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 135802505322647) (lf 9150666024534118629430) (lf 135802505322647) (lf 135802505322647)) (node (lf 65427317907479) (lf 1098971778372239402) (lf 65427317907479) (lf 65427317907479)) (node (lf 66528440393817) (lf 8707773012386257649686) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 8191210140627843104918) (lf 7896026204447548293148) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 4094009373) (lf 9372081013107238862932) (lf 4094009373) (lf 4094009373)) (node (lf 138003407790235) (lf 1099008062255956076) (lf 138003407790235) (lf 138003407790235)) (node (lf 9445881521099197104318) (lf 8707809048879858073636) (lf 9445881521099197104318) (lf 9445881521099197104318)))) (node (node (node (lf 24740957921293) (lf 3359031) (lf 134153707094086) (lf 24740957921293)) (node (lf 103915460059277) (lf 7379481348182792060968) (lf 103915460059277) (lf 103915460059277)) (node (lf 1044953874296258696) (lf 945844441963970574) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 66527500509225) (lf 97865930522636) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 945853788618670227) (lf 3277175) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 168229171789875) (lf 8855401021365870575662) (lf 168229171789875) (lf 168229171789875)) (node (lf 5436448785) (lf 1157555956453589018) (lf 5436448785) (lf 5436448785)) (node (lf 111225898279994892218925104) (lf 801734195516096532) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 120407060603027) (lf 6641611576436974796824) (lf 120407060603027) (lf 120407060603027)) (node (lf 12416639145) (lf 8855364999165921312826) (lf 12416639145) (lf 12416639145)) (node (lf 9076798002144061571270) (lf 17248600134) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 8389615675) (lf 111061009776666) (lf 8389615675) (lf 8389615675))) (node (node (lf 11611218085) (lf 9371864809538799108124) (lf 11611218085) (lf 11611218085)) (node (lf 8523341883) (lf 9372081032898448162936) (lf 8523341883) (lf 8523341883)) (node (lf 14832853205) (lf 693629111150739464) (lf 14832853205) (lf 14832853205)) (node (lf 3449251) (lf 111061815083046) (lf 3449251) (lf 3449251)))) (node (node (node (lf 7527046286980976582794) (lf 3342663) (lf 129757942218856) (lf 7527046286980976582794)) (node (lf 61026049810471) (lf 8855337967672552390696) (lf 61026049810471) (lf 61026049810471)) (node (lf 100344827939109294114947084) (lf 141298250317844) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 893003) (lf 8781559983183671934988) (lf 893003) (lf 893003))) (node (node (lf 1252030385236410391) (lf 3473789) (lf 1252030385236410391) (lf 1252030385236410391)) (node (lf 93091568025198314593337380) (lf 9150512901047276126260) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1522266157846528083) (lf 1157559255659610148) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 16980582645) (lf 16375513108) (lf 16980582645) (lf 16980582645))) (node (node (lf 15944730714125) (lf 6346391615862070296604) (lf 15944730714125) (lf 15944730714125)) (node (lf 32439015923739) (lf 9372062984415078187066) (lf 32439015923739) (lf 32439015923739)) (node (lf 16711885015) (lf 1157552660871446598) (lf 16711885015) (lf 16711885015)) (node (lf 68727732084845) (lf 7453250307880231714852) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 22542605918217) (lf 9150359766565317345310) (lf 22542605918217) (lf 22542605918217)) (node (lf 17114325151) (lf 747686057956655112) (lf 17114325151) (lf 17114325151)) (node (lf 6375989279) (lf 8781388844198808289288) (lf 6375989279) (lf 6375989279)) (node (lf 3277079) (lf 7453286339975785627690) (lf 3277079) (lf 3277079))))) (node (node (node (node (lf 303125) (lf 3490079) (lf 9002920928561263624234) (lf 303125)) (node (lf 8560118005452542083208) (lf 8043618172535514284062) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 2105529) (lf 1157516373094875148) (lf 2105529) (lf 2105529)) (node (lf 1056849) (lf 9076707886164538376200) (lf 1056849) (lf 1056849))) (node (node (lf 927828394321764490) (lf 3539287) (lf 9224444004624952574026) (lf 927828394321764490)) (node (lf 131404458745999) (lf 9371765739143089799212) (lf 131404458745999) (lf 131404458745999)) (node (lf 61029271330831) (lf 801729254424723478) (lf 61029271330831) (lf 61029271330831)) (node (lf 132507057627309) (lf 129751902421006) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 13745439023113) (lf 8043492064049366286352) (lf 13745439023113) (lf 13745439023113)) (node (lf 93696104730989123407757334) (lf 8855364996966898057270) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 134704738771155) (lf 1157522972178006058) (lf 134704738771155) (lf 134704738771155)) (node (lf 140204444672215) (lf 93468555034646) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 52228882882575) (lf 9297933718055750565916) (lf 52228882882575) (lf 52228882882575)) (node (lf 7010609527555859234970) (lf 8855401038958056620110) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 138003542139091) (lf 1157555960211685458) (lf 138003542139091) (lf 138003542139091)) (node (lf 69827243729007) (lf 134151425392676) (lf 69827243729007) (lf 69827243729007)))) (node (node (node (lf 9597722763) (lf 3457325) (lf 129754318340146) (lf 9597722763)) (node (lf 59926403964965) (lf 9371900839435329765406) (lf 59926403964965) (lf 59926403964965)) (node (lf 57729259986953) (lf 141296773791758) (lf 57729259986953) (lf 57729259986953)) (node (lf 9445732885817342951584) (lf 90169349013516) (lf 9445732885817342951584) (lf 9445732885817342951584))) (node (node (lf 97316510998665) (lf 3441009) (lf 97316510998665) (lf 97316510998665)) (node (lf 11879702673) (lf 7600896323561772761134) (lf 11879702673) (lf 11879702673)) (node (lf 131405532684431) (lf 1125988427595989014) (lf 131405532684431) (lf 131405532684431)) (node (lf 140203907735727) (lf 909817289648668692) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 50029859676187) (lf 9372080975723843518480) (lf 50029859676187) (lf 50029859676187)) (node (lf 9076653869361651925142) (lf 9372080996614564446262) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 119311441748167) (lf 1157562554597195818) (lf 119311441748167) (lf 119311441748167)) (node (lf 113643749955257345633878072) (lf 6567779565245240213530) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 270367) (lf 7379535384781250838556) (lf 270367) (lf 270367)) (node (lf 12685107373) (lf 9371927891819419615318) (lf 12685107373) (lf 12685107373)) (node (lf 9224371956933029609626) (lf 1157562559026380908) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 1056893) (lf 9076861023945032040484) (lf 1056893) (lf 1056893)))) (node (node (node (lf 86321394720907) (lf 3375425) (lf 127556905664586) (lf 86321394720907)) (node (lf 130304007577765) (lf 7379517376979811090472) (lf 130304007577765) (lf 130304007577765)) (node (lf 50033081294923) (lf 1157554856136638478) (lf 50033081294923) (lf 50033081294923)) (node (lf 1621361843598065704) (lf 108861046964236) (lf 1621361843598065704) (lf 1621361843598065704))) (node (node (lf 3556974613) (lf 3408249) (lf 3556974613) (lf 3556974613)) (node (lf 102816485367955) (lf 9372062977818008420398) (lf 102816485367955) (lf 102816485367955)) (node (lf 14027448525) (lf 1157562553523453978) (lf 14027448525) (lf 14027448525)) (node (lf 132507192074417) (lf 1071950177184858132) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 102815008776339) (lf 7600869289869380583448) (lf 102815008776339) (lf 102815008776339)) (node (lf 12416622745) (lf 8043735281518988918842) (lf 12416622745) (lf 12416622745)) (node (lf 9076798002144061472918) (lf 17248698450) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 69827243499579) (lf 134150754304026) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 1368103) (lf 9150548916650155622428) (lf 1368103) (lf 1368103)) (node (lf 4228243487) (lf 10805583892) (lf 4228243487) (lf 4228243487)) (node (lf 14832804045) (lf 891787497707831304) (lf 14832804045) (lf 14832804045)) (node (lf 3383707) (lf 130853024677926) (lf 3383707) (lf 3383707)))) (node (node (node (lf 25840603766799) (lf 3391821) (lf 137454523727976) (lf 25840603766799)) (node (lf 91277957943850287122169870) (lf 8855364989270316662824) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 130306960629963) (lf 1318932) (lf 130306960629963) (lf 130306960629963)) (node (lf 909355) (lf 8781713105571002810380) (lf 909355) (lf 909355))) (node (node (lf 87421443301523) (lf 3383707) (lf 87421443301523) (lf 87421443301523)) (node (lf 103915996995749) (lf 9371900851529957670964) (lf 103915996995749) (lf 103915996995749)) (node (lf 120410953392339) (lf 1157518573862993958) (lf 120410953392339) (lf 120410953392339)) (node (lf 16712114357) (lf 1071967769371164692) (lf 16712114357) (lf 16712114357))) (node (node (lf 51129237069837) (lf 6862900449926877265948) (lf 51129237069837) (lf 51129237069837)) (node (lf 94905178124558541550665770) (lf 9150512912042392404040) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 14564368537) (lf 1157560357452955718) (lf 14564368537) (lf 14564368537)) (node (lf 68727732019261) (lf 9002776810074652622884) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 57727649128457) (lf 7600842271570151194654) (lf 57727649128457) (lf 57727649128457)) (node (lf 1056831) (lf 1157540562082611208) (lf 1056831) (lf 1056831)) (node (lf 17114587355) (lf 7748398197666958622728) (lf 17114587355) (lf 17114587355)) (node (lf 3408153) (lf 9076599818465178959914) (lf 3408153) (lf 3408153))))) (node (node (node (node (lf 40133852274697) (lf 3309861) (lf 9224416965435002257450) (lf 40133852274697)) (node (lf 32438747504683) (lf 9371783745845017919518) (lf 32438747504683) (lf 32438747504683)) (node (lf 9445588753034933305504) (lf 10805673996) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 1827025) (lf 78074720927756) (lf 1827025) (lf 1827025))) (node (node (lf 1187857) (lf 3408225) (lf 9224471046013926146158) (lf 1187857)) (node (lf 8781505959783715651726) (lf 8043618180232095678508) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 114912858300615) (lf 1157533965952270358) (lf 114912858300615) (lf 114912858300615)) (node (lf 139104127393965) (lf 8781559984283183562766) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 84628054252200188107210772) (lf 6862963493724590800912) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 135802102669479) (lf 8043744286519220420662) (lf 135802102669479) (lf 135802102669479)) (node (lf 1098999269854716114) (lf 891806195512819754) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 139654621749462) (lf 97866601611286) (lf 139654621749462) (lf 139654621749462))) (node (node (lf 86441664369572614550798358) (lf 7527055294175667142684) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 9224218816401005428890) (lf 8855419053356566134862) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 138003542139035) (lf 1157562557281550418) (lf 138003542139035) (lf 138003542139035)) (node (lf 115457138711704186097745982) (lf 8707755005684329529380) (lf 115457138711704186097745982) (lf 115457138711704186097745982)))) (node (node (node (lf 10403045515) (lf 3162419) (lf 137450899849266) (lf 10403045515)) (node (lf 90673421238059478307651596) (lf 9150566932148176764958) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 128107132035271) (lf 747686058359308302) (lf 128107132035271) (lf 128107132035271)) (node (lf 2007277) (lf 8707601870102859120652) (lf 2007277) (lf 2007277))) (node (node (lf 7674638256168252850312) (lf 3539313) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 16174686381) (lf 7600959373956556062766) (lf 16174686381) (lf 16174686381)) (node (lf 8781587041621250719886) (lf 1157518573057687578) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 139654084812974) (lf 1107975676205760532) (lf 139654084812974) (lf 139654084812974))) (node (node (lf 1270064574955225115) (lf 8043483061248158040088) (lf 1270064574955225115) (lf 1270064574955225115)) (node (lf 3825655833) (lf 8855337977568157040698) (lf 3825655833) (lf 3825655833)) (node (lf 135804250415255) (lf 1157536166854606898) (lf 135804250415255) (lf 135804250415255)) (node (lf 9445854497302812229816) (lf 9224110711864247484442) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 1319071) (lf 7896044218846057807900) (lf 1319071) (lf 1319071)) (node (lf 12685058205) (lf 9372062999808240975958) (lf 12685058205) (lf 12685058205)) (node (lf 6241869901) (lf 1157562559160598638) (lf 6241869901) (lf 6241869901)) (node (lf 2105597) (lf 7453250308979743342630) (lf 2105597) (lf 2105597)))) (node (node (node (lf 112710479093899) (lf 3506497) (lf 135253487173706) (lf 112710479093899)) (node (lf 130303739076749) (lf 9371765736944066543656) (lf 130303739076749) (lf 130303739076749)) (node (lf 113813212455051) (lf 1157559254183215118) (lf 113813212455051) (lf 113813212455051)) (node (lf 15638012073) (lf 130851279847436) (lf 15638012073) (lf 15638012073))) (node (node (lf 5704491029) (lf 3506553) (lf 5704491029) (lf 5704491029)) (node (lf 102266662445202) (lf 7600878312461798129716) (lf 102266662445202) (lf 102266662445202)) (node (lf 14027432137) (lf 17248321572) (lf 14027432137) (lf 14027432137)) (node (lf 9445818463007429755056) (lf 891810587452260372) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 120409073901723) (lf 9297969744653746339864) (lf 120409073901723) (lf 120409073901723)) (node (lf 16711622809) (lf 9371909862027747311674) (lf 16711622809) (lf 16711622809)) (node (lf 5973385289) (lf 17248911468) (lf 5973385289) (lf 5973385289)) (node (lf 140204578660539) (lf 6567788577942053109796) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 161631833538599) (lf 9371927859933582409756) (lf 161631833538599) (lf 161631833538599)) (node (lf 12819325103) (lf 137449759055994) (lf 12819325103) (lf 12819325103)) (node (lf 16980353181) (lf 7453160220494521352200) (lf 16980353181) (lf 16980353181)) (node (lf 3293455) (lf 8707773021182350671910) (lf 3293455) (lf 3293455)))) (node (node (node (lf 1215997190170869775) (lf 3457359) (lf 137454792163436) (lf 1215997190170869775)) (node (lf 97318524477583) (lf 9150548923247225389096) (lf 97318524477583) (lf 97318524477583)) (node (lf 1062970472298815690) (lf 141300800765972) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 13355992209000642461738) (lf 909805195020632078) (lf 13355992209000642461738) (lf 13355992209000642461738))) (node (node (lf 118208171548823) (lf 3506559) (lf 118208171548823) (lf 118208171548823)) (node (lf 9002857885867424759972) (lf 9372080995515052818484) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 119861130461395) (lf 1157533967026012198) (lf 119861130461395) (lf 119861130461395)) (node (lf 139104664330421) (lf 1071972167417741332) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 103914386186381) (lf 7822131141761518780444) (lf 103914386186381) (lf 103914386186381)) (node (lf 138001394393267) (lf 9150548940839411433544) (lf 138001394393267) (lf 138001394393267)) (node (lf 9150562459341049888920) (lf 1157540566511796298) (lf 9150562459341049888920) (lf 9150562459341049888920)) (node (lf 114852675792889672658288700) (lf 7453286336677250744356) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 101716168335525) (lf 7822230222052832739358) (lf 101716168335525) (lf 101716168335525)) (node (lf 96718788214909369626001440) (lf 1157555955245629448) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 14967038111) (lf 7453286321284087955464) (lf 14967038111) (lf 14967038111)) (node (lf 3522841) (lf 127554758180906) (lf 3522841) (lf 3522841))))) (node (node (node (node (lf 110511187435657) (lf 3309863) (lf 9224434979833511772202) (lf 110511187435657)) (node (lf 102816082649227) (lf 9371864810638310735902) (lf 102816082649227) (lf 102816082649227)) (node (lf 179226167328839) (lf 1157536164304470028) (lf 179226167328839) (lf 179226167328839)) (node (lf 1810641) (lf 801717702841499660) (lf 1810641) (lf 1810641))) (node (node (lf 26939175854089) (lf 3514795) (lf 26939175854089) (lf 26939175854089)) (node (lf 3288719377) (lf 9371783753541599313964) (lf 3288719377) (lf 3288719377)) (node (lf 122609439695047) (lf 1157552657650221078) (lf 122609439695047) (lf 122609439695047)) (node (lf 7584211023) (lf 1044917583901540372) (lf 7584211023) (lf 7584211023))) (node (node (lf 119307280507017) (lf 8043564121643404345360) (lf 119307280507017) (lf 119307280507017)) (node (lf 135801968418983) (lf 9371909859828724056118) (lf 135801968418983) (lf 135801968418983)) (node (lf 1761367) (lf 1062942981353209898) (lf 1761367) (lf 1761367)) (node (lf 1144050661371592886) (lf 130851950936086) (lf 1144050661371592886) (lf 1144050661371592886))) (node (node (lf 105014032031887) (lf 7822230220953321111580) (lf 105014032031887) (lf 105014032031887)) (node (lf 4094124061) (lf 9372026966613175435342) (lf 4094124061) (lf 4094124061)) (node (lf 122610245001371) (lf 1157560359734657128) (lf 122610245001371) (lf 122610245001371)) (node (lf 140204310388959) (lf 8707773020082839044132) (lf 140204310388959) (lf 140204310388959)))) (node (node (node (lf 13624369291) (lf 3309875) (lf 115462009143366) (lf 13624369291)) (node (lf 130304007577771) (lf 9298239963929923944478) (lf 130304007577771) (lf 130304007577771)) (node (lf 128106595147913) (lf 1157522970298957838) (lf 128106595147913) (lf 128106595147913)) (node (lf 1908841) (lf 7453250294686092181516) (lf 1908841) (lf 1908841))) (node (node (lf 14161207443) (lf 3342709) (lf 14161207443) (lf 14161207443)) (node (lf 1466419) (lf 8043708253324154880046) (lf 1466419) (lf 1466419)) (node (lf 5436465229) (lf 1157536165243994138) (lf 5436465229) (lf 5436465229)) (node (lf 1974385) (lf 909818389160312852) (lf 1974385) (lf 1974385))) (node (node (lf 87421711769739) (lf 8043492068447412797464) (lf 87421711769739) (lf 87421711769739)) (node (lf 3825541145) (lf 9298077849736501100602) (lf 3825541145) (lf 3825541145)) (node (lf 118211661586583) (lf 1157555958064201778) (lf 118211661586583) (lf 118211661586583)) (node (lf 8523849851) (lf 7748398207562563272730) (lf 8523849851) (lf 8523849851))) (node (node (lf 1351717) (lf 9297996768450533867548) (lf 1351717) (lf 1351717)) (node (lf 16980091037) (lf 9372081016405773746266) (lf 16980091037) (lf 16980091037)) (node (lf 6241820701) (lf 5239505895649074839560) (lf 6241820701) (lf 6241820701)) (node (lf 3252619) (lf 9076563787469136674854) (lf 3252619) (lf 3252619)))) (node (node (node (lf 112711552966797) (lf 3211591) (lf 130855977467986) (lf 112711552966797)) (node (lf 8707709976289488486540) (lf 8855274917277769089064) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 981897982156300426) (lf 1157562552718147598) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 136904835670185) (lf 7453376395475658784780) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 30238650343447) (lf 3375485) (lf 30238650343447) (lf 30238650343447)) (node (lf 64324987412517) (lf 9371765743541136310324) (lf 64324987412517) (lf 64324987412517)) (node (lf 14027399313) (lf 1044925284308811812) (lf 14027399313) (lf 14027399313)) (node (lf 66528305913909) (lf 14093533204) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 8043618172539944263826) (lf 9371864807339775852568) (lf 8043618172539944263826) (lf 8043618172539944263826)) (node (lf 67624193450035) (lf 9371927876426256826426) (lf 67624193450035) (lf 67624193450035)) (node (lf 5973286937) (lf 17248993398) (lf 5973286937) (lf 5973286937)) (node (lf 1144052860663316666) (lf 9002758795676143108132) (lf 1144052860663316666) (lf 1144052860663316666))) (node (node (lf 11678318759) (lf 6862945487022662680606) (lf 11678318759) (lf 11678318759)) (node (lf 12819292319) (lf 88519813005320) (lf 12819292319) (lf 12819292319)) (node (lf 6376087583) (lf 90169080578056) (lf 6376087583) (lf 6376087583)) (node (lf 3457297) (lf 9224434977634488516646) (lf 3457297) (lf 3457297)))) (node (node (node (lf 96216999387275) (lf 3277139) (lf 135256305746036) (lf 96216999387275)) (node (lf 96218744414351) (lf 9372062974519473537064) (lf 96218744414351) (lf 96218744414351)) (node (lf 1062970472097464460) (lf 130852689133588) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 68727060930637) (lf 90169483231246) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 118209782145171) (lf 6420169578360718196752) (lf 118209782145171) (lf 118209782145171)) (node (lf 1098981675520925860) (lf 9297996782744185028662) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 1744981) (lf 1157552658723962918) (lf 1744981) (lf 1744981)) (node (lf 69827109511255) (lf 84672461881366) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 990895282853224588) (lf 9150296715071022415900) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 105015911276715) (lf 9372062992111659581512) (lf 105015911276715) (lf 105015911276715)) (node (lf 52232909840411) (lf 1157554860163170378) (lf 52232909840411) (lf 52232909840411)) (node (lf 139105067245789) (lf 9076599815166644076580) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 128105521160359) (lf 8043600158137004769310) (lf 128105521160359) (lf 128105521160359)) (node (lf 1564833) (lf 1125988426656464904) (lf 1564833) (lf 1564833)) (node (lf 778333) (lf 129751499767816) (lf 778333) (lf 778333)) (node (lf 3293467) (lf 135251339690026) (lf 3293467) (lf 3293467)))))))
set_option maxRecDepth 524288 in
private def p35837 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2b7c8cec6dd1a82467467351afa35e103c20480c505aa18e417f51b1838a0bfa8d7c6370f6a1ee459687b7165e189c3108513162a1b6c6ae51ad8f9a1fda642cc850e4a31e28d5c749199d46a688488cea34f3484612822d19c546963108415081205fa8d1c03d000546860618002a33f102420080890725467616e8c82a3030e2c8c0519b9ae612146db519986d220ea8cbc03702c543c63db87b50eb216940444821904243c420e51958a7e10aa8c9c0c3232300dc001518f8f6a17e4317415387b2054c0d4518d8cb61cea4c7d18d07420e744c7518d93160ea44df518b8f62154c2ec8610a313135c22151698c321ed48b44b258e061bfc4d68b0102622c928c3c4010c3206a28c2c6351d55460e0dc817aa303030416c517f8002089a8bec6110f2a23b444a517b806a000a0a5c1470296000a0a4c1450292000a599c1b907620f5420b4af995f20394599517989f216aa8bbc2ab04bd45d6018800282c315ac28b415f82c200040af46d78f76137436b4c19982e306420b51738c32186c20b51718b9e11e28b7c7bb0dad45b622a84b4a2d721441fb5155a2aa0fda8b4c6b70975459e0188060a2cb1c5c197516386d20b228b0c7cd114143860ec832a8fcb43843f2515f8f8e23428aec8e31059456e0dc85d500be05f28acc8e3110922763e5889d0c21455e30a84b4a28307148a05155909e23b647788eca2a71fe47d5c8dd0fc923167d585851f4921f647188428ff704ec43e88c50ff5454666b8cd5082d453e1b58fe2a29b09f4114514b87020c6c169514987020c6c16c51478cbe1cea675c2b3076a071412d4ce999d233ac20b51458376049c3138416a28705d41748807108b234c42251418cae084a89fc1c5076a0bda89ec3b50566105a090c1bb024144ee2e9878aa2731e7435b4cef99da33bc20b5137800e00247555135800e44ce76491318cd23b8a897c4ed21d343a43f2512d838e077a895c6750cce3b32894c6751d91449e3349050824f06ec09351258cd23e7a891c0071db9068e0db83d90345218603d87d310c14486003911f800a388288ec07b2237206c3e9c8c50fa544660038ec8a22f14f427e511591de212a889c0c51d6144461c48228a21f1e64390510d8486092c7c5510b8f5e17141fb817510a244264718804a20f1ecc362910587ee22c44598854a207238c45651018066090c030488b91de222a43ac8ef10e91f0627588810dca1f0445e4a618cea40a252fc53d0e39296640e87e791561f9a3dec6210c32031406085ac8ea3161c877474b8c561054209805d01691cfe3db87b50e7e1d1c3a68751177d1d163dd87b914c229643208a5e8e7f1edc3da873f16be1d145b4473f8e9604e639f8b5c8113073c3dd87b70f6a188430c8413080204e43de87590eb60e2435a86b70522022425485ab21ff03140014c77912621923e1c82109da1f0c4414c1f98ee002c60f50f38f761ee487950fd8f86208287bc821083e43c63e188668f7b04e40e787bb0f721edc3da86210c3243c43ac875b21ae1ad438b87190af20d6c2d584830a3e0c0425090f7059220ec41c8d650f7a43ee42f841ea1ef34e48768d34a1e304e40e787bb0f6e1ed43108619082a103c2048401065a1ad435b87590eb6120c131857906b60e3c14381a91abe433c65c8c3f21e216ac87b8c9121f3060409d807b0ff21f4646e87d0a1ef18ac30c85a1017e12d429f810aa1ab43540eb50cf860a433c8634b278f761ee43228647164d43c624185790b4212848788d38a1eb43ac20f50f38c8a191c5d850f19a6a43be29090ed883e13b4875c85f21d3237443d41398f6e1ed409c87589af7145c58a41398f6e1ed409c875b1a660e246bd4b0f8d561a8c58750e78f721ed418083050e3636e2872c3050a4220ea871c6411b35437e36e86db217f0b1c3df84ea99b7224c440487f915621fa525c7bb0f721ed45968b270d422c4209cccdb0c4218642d585790f721edc3da875b06b604e418083050e32357a41dc4ed05921efe4408893107d04e63dc87b5059220fc3e088811a9e13b409c851f0e2d04e6164883f0f82220441d87bf0ff620e43de881909d613b45258cc70272035c6404a4b8a3e073c15f8401081e0cb43318d5f0a42292c6b5842b0946313c85dc26d03ad292e15f81cf0f721ed4209840f081218dc31c863105ee082c52590bb14aa1bfc52b4a4b881e104c0e7820b19ae42fc16f8a4a99b7073c3db87b50b421d6c1ad8d7b0712435c66d90dea1c3237441c4cdba1c236046c183050592198c41c8d7f0f7a18e4318881919b60752870c66d1ab1437e69f90dd8cda34da86dc4830855436601c8002a1af1ee43da840f08021c5c38c85410655435640c87bd10720b22869c0d31905434616190cf83ae43368518838a19720e43de881903a943261818caca18f0c14164481391b6204a862c2df058d430e455883c959f1c1456750c18e062e826bdd0bd1ab1336e66d81e91af542fe66b81e91aa542f63378d14a177339c0f48d9ca17319b46bd50b78f721ed429e8716a16b0d9c16450b3805e02ac04850b1818a0b62857c30903a942b605e8002a15700bc00150a991ba217a5cbcb9b0d462e5a853c71706421522852c53f09f9428e46e8818a1431eec3da82810d6d427e18f8718a13b132415386450d89426e0ec820aa13318ac31384210881) (ReplayFast.packedGroup 6 0x5fc4e351b38f6e1ed41828dbd235f1d6c1c680889b53235439743638c6a0d8a5e9c305032122be14386b686c7308c0058c7884af18dc12b87b70f761ed43dc8b8917162e1c31586270c420d8c36d8b83115e18c42898bd30e4a19045b584411a5342dc6af4bd39846003467048af8f6e22bc3dd81cb0d310d8e45782570f6e1eec34c81cb06c522be12b87b70f6a1ee45c48b8b15ca18dc36e863906c730ac0068ce684af1edc3dd86990cf21ed43dc8b8917162e1c3d58621082a10240228257049622bc0088b150c6236a457283a5067a18dc6948d9d17a619043218b6b14d6008449482a9099a02a43ed87df0f8a1f2447088550ef61dd41fb85c506c6271c0bd909982922d026d4c6370f6e1eec34c8257160d2c563dc87b517121edc5c5840f08121b6436e82ff15c9238e40288e30fdd22be3dc87b517121edc5c588af0dba2c5457248af8f6e1eec34c82570f6a104c2078631042629ac3db87bb0d3219e43dc87b517122e2c5c387ab06820a9c32188af00b2271c2e283ab23821dec30488e70d8e2cb63e488b0915f1ee43da8b890f762e1c32182a7068219e43d58627082a103c49484cd0d8e22bc3e388d10e5e1584594c12912bd2c563db840f0f761a6412b840916271b6417f4b0b8e7a1ed43db8b8b0c4218642048401072a16bc5a0874917092c1e207840905fd2b7e3158415082610240018a8f038a00a402880b50072097a547c41308120984019825c94af05941158681008e01ac61249ad8f761ee46ce8ce7040e1982434c8b310d1268e06980cd1345256e0df82fe8a4f1f3441441918322149c490c6270c4214720c8c633032121be17a84898c4e105420790ad0249064636c87b50f762ca43dc8b2d03222c1c320855d235e1edc597862b0c423664340867f151e2c2c240804500ba017c49089ad09120d0419e8a5715be07148da45278f6e1ed459787b9165a2c5436d87bb165206445838641235e18ac310840f081221bc5858481008a256c3198da90d022a3c02e805f124226b42938341067a46cc52b495b8c4218ac8d787b50f6e2cbc3dd8b2903222c1c4378b0b0902011423b80350f722cb43208627082a103c2048d990d022a3c02e805f124226b4293834106860cf452b895b15be07140018125017a0bd2437c67f1aad06468d787b50f722cb43dd8b290f6e2cbc3158627032200444378b0b0cfe2c4c58a86db1b522c7e319844a9627064400886270c56110c3da87bb16521edc597886f161619fc8d78621082a103c63e81290a2a256c0878ca3017e14fc083486f8322004431586270c4221bc22586330a3921be3da87bb165221bc52b819100221edc5978627082a103c589868123762a3a589c7b70f6a2cbc3dc8b2d162a1b6c3dd8b2910de295c32191af1b3218cc6d4486f83220044315862710de18fc2254a038176000a437c86f235e195c6cc486f832200448d787b50f762ca43db8b2f0c56189c310868123aa2a3c8db89210902112c022805f0c7e26b42938b1510de4734244486f832200443da87b9165a189c20a840f0ac246e2244c7b70f6a2cbc1d585c50f762ca426682a9036a1ee459687ab082a1222293c7b70f6a2cbc1d585c50f762ca426682a9036a1ee459687ab082a1b6c2ac84898e5e233c46887c50f8e20143ee889902e60294308812b031201b48c38a02832318ac31391c70c7e112c3da87bb16521ee459691c70c86295c31f91af0f6e2cbc3d591cb239e008c010895b124206cc2b084cd03222c2c2e0867f2392011405487db0fba1f7c3f087c50f8e1f243e5886f0fe2226c45a84670232184436184891626426458f871b0a4e36aa8e4c7b50f762ca43db8b2f0cfe46bc6128049239106463da87bb16521ee459691c70c86295c01089210046256c8e791cb235e18ac3108191090147268d289ac9af700fc00141918f6a1eec59484cd0f722cb42b081b3235e1edc59787ab0c421054204804501521f6c3ee87df0f8a1f1c3e48805105a23843f88855113604640c889ad00be015c0bd8a8f0006030c06081450d020ea411b8d7b1a7a2c041b48774832303743db87b5165e1eac30c8415080217141d5861102e60fdc0c8812b034e280a8e3d1af0f6a1ee459687bb16521edc597862b0c4e18848e886810cfe2a3c58591d523a611dc2408035008a017402f8921135a06d415485c50756471c3ed87c5100a05cc0ba91c90a2a154c58f84f1000547563da87b9165a189c20a840f0686473c8dc51d38f6a1ee45968b150f6e2cbc36d91d317e218cc5fd51d38f6a1ee45968b150ab21edc59786db0f561cbc46887c70fba1eec59491d10cfe2c2c3408a8f235e18ac31091cb0902471e022805d124206d48e351d1a35e355a8e7c3410686295c011895aa39b1b6428e51cb854e0aa452b80211241472609591af0f6a1ee459687bb16521edc59787ab0c56189c3108415081214740bd86d9135a1cbc8e0816711a21a0433f87c7151e2c2c3ee848100ba248415491c7899a02a26bbc5891aed471615484cd0d8d470e1d2877a9af71ed43dc8b2d0f6e2cbc31386210db21b6c6bd51c187561714397877b237f233c8dec8e311c146ee8db8921002a46e6094895aa36f18ac20a841300ba02e28acc50b22b2233a8dacce1001e31e28d9d1b115bd46be31b91af0f6a1ee459687b7165e103c204863905ee)) (q (ReplayFast.packedGroup 6 0x1b748e14bed867a1cba594cbed1a8e10bc6a943a99a82341c207840119560cac1d44a698f761ed45348641165129a63dd87b514d22df25e8cbd111292fc630887df8fe2234c44c47c98f921f7a448c7cd11212f46477880a9713046c4718174970f1c345c2c8391187237446147bf89d21efc1624b83994634f42078401065e36ac183819096d700c48c34aa19ad636342908daa85471eec3db87b505462a845e24b41817224b2594c64714f929a63218a68803300645f84b158a921c5a585c70317652b963dc87b70f6a2f1c3818bb895431a0c5544a6b8f6e1ed43dd8bc50c5610542098409017209844978aa900961a0c6124a1f86660b52151c7bb0f6a0a8a4afc7bb0f7219843da8bc312c229f45be864700362fc2342cd432192342a151c67f0d0a2a9a0c6c2a30c660632494c0df0e0632b2425c40f0812100419781d90176095e1c98228831b287c494818d04ae1ed43dd8b870f6e2e2c425868115422a3c3dc8b890c4e1884207840905fe122428b8ae512be2e0c52bc6dd21a5287e494818d04ae1ed43dd8b870f6e2e2c42586811542271e54790fe92531ed43db8b8b031a1ee45c4840f08120bdc8ce8ae49097095c0c68ce3001e31f21b1c18d04ae1eec3da8b870f6e2e2c204841304c22a841b1892914ae46944e343a9860606421b1c18d04ae1eec3da8b870f6e2e2c204841304c22a8434091a70c56105405a803900061ed48d289c704ae1eec5c387b717161024209818d04c22a843408c2519c6103c63e8167198a03041b18d3c86bf1f343f142a386be063412b82a306e32a3c001435f86e21ee43da8b890f762e1c1af8a6b0c8634ec0c68ce1081e102463c836385ea0d8a1b8c7b90f6a2e243dd8b8706be29ac321818d04ae0a8c5478409082609843108619082a100406080bd091231e40bd8cc3193e069c4af8063021e287c4258bf086bf063412b82a3151e102420982610f6a1ee45c487bb170e186420a840f0802084c001835f16d619041b88cc3075234ec05e8489193e069c0138a1f109702ac0c08c4a875306342078409057e0bd40c684130546103c10987b90f6a2e243dd8b8706be2dac3208ce115ca0b7463c4371831a1ee43da8b890f762e1c1518413081e084c1af8b6b0c82338412b8409151e000c0608c7905ea34ec1b1c2dd15c90d7e12b8409082606341308a8f0f6a000c0228011162a097410a87b917121edc5c587bb170e1eac3108415081e100401080231252018c4af81b505521334054856106861f643ee87cf0f8e212c3f888d102321cac06e86fd02f604ac0608149028e0bd41978b41170a2b940c883a105821d241b842a3831a095c3da87b917121edc5c587bb170e104c2078aa10d023664320864316d629ac1098011004224a452b89c7234a1eec3da8b871252133412b87b717162a843408bd107520a8c0c687ab008a019458a80a9006600d401887db16161f144708774831b095c3da87b917121edc5c587bb170e0634535864306be2a8434086351b310d7e0e587b90f6a2e243dd8b87031a29ac32187b717162b9436e863b0c6a36720c6c363008a06fc3da87b917121edc5c587bb170e1eac0c68b6b099219041af81c715410d7e1518681075208e43639103105906361b18045037e1ed43db8b8b0f762e1c1af8011004224a40da82a9099a02a43ed87c5105a063457281c515421a041d48238831b1ed41af802312be008449487b917121edc5c586dd03190d7e1b187b50f722e243db8b8b0c4e188420a840f08120d7c36c86dd0db62b945c181c5105605ec28b82f9006243fa415c62b082a104c0358069005e02da1afc363008a06fc3dc87b517121edc5c5862b0c4e1054209840f06be24a405b802f1056271c03485c507560714572833d17e6032c5944bf38362450a415c62b0826105405b806d06c601140df82570f6a1edc5c587bb170e1eac3138621081e102402c8aa105461a041d48bd117e608e4415882f0f9e1f2440588e7025231f40bd877b12be043c09585ff194606540ce8a1e86bf0d8c31084150812025c1af81c500d6019443ec03102f50d7e3da8627082a103c5728b29031b1ee43da8b89067a1edc5c583a50f762e1c15481b506c606fc3d58621082a103c20484010ac2063406589c702f600c443e87c51086238417382bf06be0fdc42987c711a21cac37e814900062d0405d82c1065e06421afc7b50f6e2e2c3d59099143e05040a18b41170a0d7c2dc8776a1331ed41e2909890fb1ee43da8b89067a1edc5c583a50f762e1c15481b50f5621441fb814900062d0409e83c5143d06363dc87b51712158419e87b717160e943dd8b87099a0aa40da8363008a06fc3d58619082a100417488430f8a1f6c3f78851014a045c1fb806d01ba06340d58a1e86c706fc12b87b90f6a2e243db8b8b0f762e1c3138621082a104c207840906c618fc320864316d629ac8dc8929237606d48db825f038a2b941d2817f138e21f4108812912be42840658c810d8231f243ec33d0022008c4af85610196046c174887d0fdd46de3da87b917121eec5c383630c822dac3218a6b237224a412b87b71716188420a840915421a046128047236d46ee3da87b917121eec5c383630c822dac3218a6b237224a412b87b71716188420a84090dba2b940e28aa114ae46da8dcc62b082a104c01080b8a36f) (ReplayFast.packedGroup 6 0x1ed43dd81ef1482188420a8409006600bc018803518ae05ec665818113b2470c655492980a6426484f91cb0f6a1eec0f78a410f9625843db8bc50f722f0c3138621082a102436d8ba50a2e031400190ab006200d40bd89d92376474c096812f16ca2ef416584ef032224a45d951d399861c946664c85990a320a84fc7b90f6a427a8e7c7bb0f6a18ac20a8413081e004410980b714fa005449651cb881e10248e4c635235318cc17f4825916620925c4c1b317114266207840919cf0bd431d82f896171ed43dc87bb1786189c30c8cad0a962c2a5b5c0bb22e9295e07f800290a70fdc08c88530fe3234c3f841ef875207bc0018619082a100405e80c1034d07be1d4840f080207bc52b8b25865e03ec0014a578752295c00149a38f721edc31386211346145437d4a578f6a1eec2008619082a07bc0298329034e04ac37e87b917861f2c4b083430ac206cc02287b7178a1eac18780c313b2268c2e283ab0db205cc8d4872a83df1ed43dc871903dd268e3db87b50f762f143dc8bc30c4e1884207840905f2145c52b41ef83220ea40f78002908f27642e280cb19c6238c08b44f390a60fda0f7c7b50f721eec5e186270c32105420081ef0e062ecc07e854b0186069a1d4c415005e2daa0f7c7b50f761f2c4b086270c3207bc05d80c3195a152c8e941ef8c32105420081ef034d0c3e3108415081204f40bd41ef81ba014c0e787b50f721eec5e187cb12c20d0c2b087b7178a1eac310841508121004279817b0db2276439585c50756233446787cf0f8a211c470830f0eee0f0439e839316c9014e3dd87b50f722f0c1d48053000602f405d81ef148203ec07e819117661c6c3818ccd1a16350c044919f1b7a0dac5b241ef8f6e1ed43dd8bc508120ea402980030176188420a817b13b20eac3e5896109e61b6405e80dd0f722f0c1a1856103661eac209840f0802268c3e287ef10a2233c08c872f0e56004431f86fd04220cb453e819103de42624d1c7b70f6a1eec5e284090752014c00180bb0c4210540bd89d9075617143e5896109e61b6405f81b3008a1eac30c880511c205cc3bb812f0e7a16b45de40538f761edc3da841508261004019802f0062472c1489187159a2904037892d00a601440c68699054634848dc8d0289e71edc3da87bb178a1ee45e186270c4210542078409017a02fc05d82f90a2e05ec5798ba513461b7464143a98f6a1eec3e589610c3210542078409080232548e491cb000613cc1d4863b239e0be21d4c7bb0f6a2bcc31d87b70f6a1eec5e287b917861b74310841508120ea2279c7b50f761f2c4b08c952392472c00187b7178a1ee45e18621082a10248e88af30dba13cc1d4cc830752032c0608b1f82f62762279c7cb192a1ed43dd89612392472c00191d1163e1ee45e187b70c4e188420a8413081e102420086fb0c66082c28a802509e6030c27880c521ae02ac3ac817b07262ecc1958c33164a316a58fc7b70f6a1eec5e287b917862bcc36e862b0c4e104c207820914fa257c58f8ce6a3a7038c5d951d18f761ed430c8415081e102420082f5239f0b340608191034e037c52051cd81be0642673cd0719ce079c5fd4a57974a295c57951cb8f6e1ed43dd8bc50c4218642048401006600bc0188035187202241ca85af18be2d943a48bbca39332543da87bb0f96258430c8415081e100403681ab1482037c0c08191065647240018033006232dc8dc8cb4a3931eec3da8621082a102416680c115e605ec63180cb13b146e63dd87b508261004036826505222b3243ec7bb0f6a18ac8b486ba909306cc08d80a910071fc446987dc8f9746dc3e587cd81ba1eec3da87b7178a1ee45e187ab01de46e407980f1017a02fc05d8a4113b22ecc0c8871b0aa61c0c19c83cb199a36546a1812f025a437c5b2872b233e236418787cd10911f2e8db80dd008a1eec3da86210c321054209840f081210040018033005e00c401a887d230e276452091bb0616064407c8bb30bc61f2c097812d177a2d942d7838f01120c741488c3919de2b3435b82691a091f2e3db87b50f762f141d585c503621eac204840102e6200c40487cf0f96202c47481970eee0f1439e839516c90c2e3db87b50f762f141d585c503621eac310861907960c2c0b9880310121f3c3e5880b11d2065c3bb85df0e7a16bc5de430b87961ed43dc87bb17860ce43db8bc5075617143d586210c321024200812f025a2ef45b285af071e1cf404482bf0eee0c2c46f91c791de211a8e1c7b70f6a1eec5e283ab0b8a10548c38a4101ba1ee45e187ab0c42186420484011996315c097812d030e2ef45b285af071e1cf404482bf0eee341c46f831d0f9e06444238339061546ee3da87bb082a461c52087b7178a1ee45e186270c42186420784090db21b6c36e8ba515e6145c17c91bb021613f418e82cb0b5e2d94044812d196946ee3da87bb082a461c520862b0c3213bc29f8bbd096a04bc5cf8c33197e121c65e51b98c42105420491b7017605ea43ec621082a102443e51b7882a103c3138124a33b1eec3da862b0c421054209840908f2116401d803f08ae2ef405a817d230e2e7c49689d9148201c40978c32a2871eac3158621100a2384671877b008a19e42405103913e1fd2869c5211a9d432601d80028033191400c509987960fda69ec3290e31338e1d5817497e7))) (q (q (ReplayFast.packedGroup 6 0x3d412f8aa683270afc39e87b70f6a1eec5e286210c321024200839316ca1d241b58369177a32dc02085ae82ab105420786270f9a049207bc09d00a61eec3da87b9178618ac20a841314d2198464f8c2302ce00a466180b5006e280a07ac7b70f6a1eec5e283ab00a618ac20a8413016a24b402382a1181e08d460082152371027e04e81bf010e1f1442187b70f6a1eec5e283ab0f722f0c04f8af301ea1b6407b82070f721ed43138621081e102463082f90a2e32142a083210e3503de3dd87b914d2198463c40f58f6a1eec3db8bc5010e1f143dc8bc30756210c0df809f15e6072c3db87b50f762f141d580870f8a23842e287ab0ef606c402982a322860d8a04fc6dd067a0ba204ec0870f8a027436c87bb0f6a026c4908ba4813b1eec3da80870f8a18ac47088050f6e2f141d585c50f56189c3bd8679013e027431a844a813b1ed43dd8415081e189c094896101962bcc315841300a602e44968b7d12be02740e28047154d027e3da87bb0c56104c20a8053017224b43db8bc50b8a06c4310809e81371ed43dd862b0826105402980b9125a238440287b7178a0eac2e281b10f722f0c3d586210db61dec33c809b013f338c024848106c5026e3dd87b50c4e105420780cd013502763da87bb0c56104c20a8053017224b4313840f17b6005c04dc12912c1021e3da87bb0362014c3dc8bc30f5618ac3138621082a104c3f788cf010e25842b083430232045c00880cd01722e94496801716fa112c28e86d90c7e1cba043c627082a103c09288cf00a61ed43dc87bb17861eac31584150826027c5d98553010e24b405c830b003a007c53e86610682308c63c872d02ce0272043c7b50f721eec5e1809f1766026c57980f7010e0d040aa8a7c810f1ed43dd809b15e6027c5d9885103621edc3da87bb178a0eac3d588cf01ee0fdc44b840f0f6a1ee43dd8bc30aa61eac2048087000612243ae82f90db21caa043c7b50f721eec5e185530f6e2f142e281b100a61eac0438a410bc61f3c30840878f761ed430c841501ea06441e083c916ca2b34043815282ab10542078627025200443da87b90f762f0c2a988970fb61edc5e285c503621eac0118b7d099618448c580a70bc62ef40368a4101de461c0aa800281ef014c3dd87b5081e102415282a1053e29f45538acd038a33ac10d886e813f1ed43dd88510f6e2f141d581b10f722f0c3d580f701e603e4520819106720f2c1fb87b50f76026c579880d0362014c3dc8bc30c56189c20a8413081e04a404f8195125a007405a830b0cc201b463c8c2302ce064a0cac0530f761ed415282a1053e29f45538acd19d6086c001409f8f761ed400f8023125a0a9453e409b90a220343f787b70f6a1eec5e283ab0362014c3dc8bc30f5618ac20a8413067a07bc4b081950c02154c2ae8bb316fa46dc07b80f9148206441e583f7033601b405a892d013e1eec3da8627081e0fb4152809b14fa066c0118a4101ee049a04fc7b50f761ee45e181950aba2df42a98bb30c021fbc0f78961067a214440687b7178a0eac0d880530f56301c07b80f9148206441e583f703360a9404f8a7d00462f6a0cac7b50f761ee45e187ef03de258419e87b7178a1b7446787db0362014c3d58627082a103c395872f02520494008875d00060654185892d108e30ac3e580a8908f014c3e7c4c7233a0d8a3e5c0530f761ed4209840905420a7c5538acd043618ec12d430b803a007c5344195882a103c3da87bb0f722f0c3f781ef12c2189c1858125067a1edc5e286dd0f56233c3958851101a0eac0d880530c56104c0b3809d176603dc07c8a4103220f2c0c983f700da026c3e5409d912e20343db87b50f762f142e281b100a61ee45e187ab0c5610542098703032203d452085e30c220654036809d0f9702d4496475d8f6a1ee43dd875d17850c2e3da87b90f762f0c19e87b7178a1b743d588cf0e561fbc0f789610c4e1054207812519060c2c3aec0f301e22ecc38181908617000c029919d0c7618dc0c68a8f054631f20f7c33d03621584065811680a71edc3da87bb178a1ee45e180450f9625840d9856106860c2c5798053108e014c3da87bb03de29043e589610366188420a840902f604ac01881490eba000c5b288df028e0f143e78bbd1016177c0cb475d8f6e1ed43dd8bc50f722f0c1858af30dba0e943d580310292000c5b28147177a16e43a4877680a71edc3da87bb178a1ee45e1830b15e61b740f78a410f9625841a18561008a1eac207840101ba037c0c88053065e1bf439588cf0f8a201449489d90eba00c400180c3134524a60d985c50196338a3aec621082a10240bd40538f761ed43e5896103de29040708bb301ba0c2c57980530c4e188430c84150812427c2a580c5000600bc0188b1f0196318c0c08c2e86171ed43dd81ef1482014c3dc8bc30f9625841a18561008a1edc5e286270c42186420a84092132472c84f89290c762c2c001802f0062473c0bd89d90b8a0eac5c480cd174a0c2c06e80e101be2ecc0c8854b09de0b2c5de875d16ca04bc8d5430b8f6a1eec2048621082a1f2c4b0909900a6427c494863b1616000c018817b13b200d401986d903de2904022830b03220c741658c87025a2d92585c0bd018a0b348e88b0b032124a684c87b50f7607bc52087cb12c224a48dd8003017a0b348e68caaa377) (ReplayFast.packedGroup 6 0x2e043208ce118f207040658a81003a258a3aec63b0c661edc3da87b9178e014c01082a315021be43218af70753070467042f584561edc3da87b9178e014c5c5882b00d61a0c6cc86410c862e040108a80813f1edc3da84150c42102404e809f02fe2aa45c580a1009a2772151c71b0812103c31d87b70f721bec17a80c50c6618dc3da8bc700a618ac313837100062aa41518441170219046708d99046608bc61180331a390a8e38d87b70f6a1024207863b0f721bec17a80c509f213ec20a86270c421864151853f006a0ea40188125192a29142d7896301be1d6c1658b2e8e3718cc31d87b70f6a1ee45e380530c56189c310840f081214545d386fb05ea354c320864317022a042258023004200444b1892f0552014c26687b70f6a1ee45e383430ab2105431084090546011442480cd13ba05ec018850c87930f24597401980a61edc3da862b0c4e104c207821308922a0400c8b808a171714671850b0ef5154e29f810481431eec3db80a1031914360608002854702743dd87b7013e063434c82a31aad0f263db87b515ca0f245dc450b91d213be44f880888fb350c41d8d948793038c656409f8c56188404f417182e2275c4e08133130505c60b88a17025e2d7a1b1cc231986059c63c43398f6e1ed43ad430b89461192173c0bf214908d611a82e706d60db468742e79a5e0d9c6a24235996e333c1b48cb8810f1eec3db818d0d320a8c04341efa20a1b1a04ec63b013905c6098812d1475027620984090c6e098204dc7bb0f6a1ad2043c7b508261024612825f010e241c026891a810f0124025899080a71eec3da8621082a1024029808702fe2762043c0530f6a1eec31584150826103c2048401010e037404e80b9228a24b44b0809b031a01245ed810f1809028634c82a31849026e31580530136188423c409d8f6a1eec008809d174a0c2c4b087b7178a17141d580a10f722f0c2b08343019206c40b840a1810e03743dd87b50c4e186420a840f080204ac0d38a41025e08d45de409d8136021c06e87b70f6a1eec5e283ab0b8a1ee45e187ab0c4e188430c8415081e100436d8559013a04ac0d38a41025e2ef42d785ab0e7a138c3bb88e50f8e221c28580cd03dd02763da87b90f762f0c3db8bc5010e03741d585c50c4e105420782e68137021c06e87b70f6a1eec5e283ab0b8a1ee45e18627082a103c04e812b013600440508ba505cf07bc2ac81b1068603340b8c11b11c605c2050c09d0f761ed40508bbd0b46189c3108514813702743dd87b501422ef42d186270c42026c28a8ba482ab01c4627409b8f6a1ee43dd8bc308261004204840f010e03748a2896106861584315841500a602e449687b7178a06c43d586270db6033404d87c50fde233c08d872f002e18fc2258b7c8143027401f808701ba1ed43dd86270c32105420080a10bb6177c2ec8b9f14822ecc0d584a323421522050c09d014203046bd809c814302740958155010e037402987bb0f6a189c20a840f024a3014050896082ab021c06e87bb0f6a189c20a840f081204944b080cb19ce2bca07bc7b70f6a1d6204ec08701ba014c3dd87b70f6a186420a8401034e290404e8bbd025e177c604830b12c2037c0c880a101962bcc07b8759199d03de3db87b50f762f1420484010e7a1d245b282cb072502863da87b90f762f0c1a185610f6e2f141d585c50362014c3d5862b082a104c0b888050f8a1fbc44b811b0c2200440508b40813b021c06e87b50f76189c20a840f03de1ed43dd809d02aa2e940668c62813b1ed43dd84010c32021c06e8415034e2904204812d16ca02741738ba50616258406680f70e7a064c1ca430b810e03748db42e78f6a1eec04380dd082a189c207823582aa07be092896082ab1ed43dd84010c32021c06e8415034e29043db8bc50f722f0c3d586270c4215841a180e1176613bc2a585ad0dfa1cf40aa86d90a2505561d585c50eee46fc395409d8f6a1eec2008619010e037420a81a7148204b45b28409013a0e4c2d080c681ef1edc3da87bb178a0eac2e287b917861eac36d85590eee23943e388870a19027e31b8480813b03743dd87b50c4e105420782d10322049406f8960810f1edc3da87bb178a0eac2e287b917861eac2078409010e1f14470809d013e19e45f9877b16262bca04fc09f00a618ac3108480813f027402987bb0f6a104c204818d013e098455382a3009a309204fc09d010e1f1447087b70f6a1eec5e285c50f722f0c3d5840f081219e431b8bf305fe2bca04ec63900a618ac3108481013e027404387c50c4e18840c680f703de055428a80bf018631840b38c8683df014c0cac413081e10242008c1883270104001415580a61eec3da862b082a104c2048049009a24b455380b521b2097a07bc18d0f6e1ed43dd8bc50f722f0c5d286db0ab203dc44285c50a1903de02987bb0f6a104c2078409080203344b0801f125a012460c409f810e1f1447088850f6e1ed43dd8bc50756171402987b917861eac315862116fa157404f8ba50db61dec33c8481031a0a8c6ae850d0df6071407b40f58cf218ac3108413081200f401f825f08fa0a8c0c6409f813a06fc04387c511c2210c41687b70f6a1eec5e283ab0b8a014c3dc8bc30f56104c204809f01ee07e40e48af30dba0cf45f980cb0eee0b9c33c896102aa000c0c98037007a)) (q (ReplayFast.packedGroup 6 0x227c46b801d013e1eac207840905fe141c5f68af681eb1edc3da8b81082a18ac2098011016e24bc04c815480ab0d040f9401d837e006404f87b70f6a1ee45e38053082a18ac209801d125e02dc07a8b810c8226b431a805481eb027c3db87b50f722f1c029843f0042015454086431b39007600c809f0f6e1ed43dc8bc700a610543138621081200740b0817f13ba03d421f851d00aa2e9c6ce8c8318560364321804715ee2a040e28aa881eb1edc3da84090c42105400e816102fe27740088053099a025c00c84190f722f1c3d58627081e2e0401380290c821574092820706c610cc05d886b0006227c07a88b5238905860088053099a0aa40da801908321edc3da87b9178e011405487e310b621b40b08b810c82157421941618032027c21f8d5d00ab1edc3da87b9178e027c31386210a3a2e9c63885051a9e354c3928d28803b00643db87b5082a189c207812912c6015400e8be1002a2a0431a809f19061edc3da87b9178e189c3108413081e10246428211213e0be457b86df174e42dc28b401d8f6e1ed402281551702105420786270252258c04f862102c200720aac7b50f6e105420786270252258c3dc8bc702aa014a02ac7b50f6e105420786270252258c04f8621081205fc0c7801d8f9a277200cc0550f6a1edc3158413082a007405b892f0c4e110c00c8b810c6a2ca200cc62b0f6e1ed431080190c6212045358b8a831f30145f08099185d015e01a806280ab1edc3da805513ba18ac2098415003a02dc02b892e82ab158426682a9036a190400b80a9086a1f8c42d886c80af1ed43db8415081e189c0948963013e18ac31084430a3a2e045d38017019a2f8202ac7b70f6a015c0aa8a4500aa000a0aac4150c3210040d58b6b0351015e3db87b5031e2e043158413082a007405b892f013e1edc3da84150c4e188430c840f081204a40bd896316d6030c0a380170a2e15245df8bef174e13945dc40558f6a1edc3158413082a007405b892f00a61eec30c803500aa015c25a8aa90d322e2c5d1868302a9063e00e86270c5605843da87b70826105405b892f0c4218642078409080204a45f08c2f18ea05ec4b180150f8e2dac0188a81190206ac630800310fa291406f80c121c22cba0b0c09f0f6e1ed420a86270c42103c204812902f6258c0188003018603040b082f9174e034c57b401d8f6e1ed43dc8bc700a618ac313801d0c7e19042208b80803f027c3db87b50f722f1c2078409190a320c17f8c67213e2bdc16f8c6c803b1edc3da87b9178e0074151801d031e1f2c26287b50f6e007c49781b500221aec44f87e1014e02a43e788b710b620a445888b311aa1ee45e387ab0eba2a04011820712c61584283872e8f9f014c3d586c50f8e351a3aec0450f6e1ed43158621082610240f981bf0c6212041308b8b00962aa235dc7b50f6e007c497801d0f9613140c780110f722f1c02987ab104e22d4362869b0d76073c1008a81068207c200fc01d031e004404f87b70f6a1ee45e384150c56104c05a8021003e01145408963068206cc2b0875d0f9e2e9c3f78aa900b22774066860902360e8c3fa8af7113e2c1c41381bf03e51fbe3da87b71716014c3dd822b0d061a646ab47cf813e24823aec7b70f6a1ee45e38561008a027c313862100ba016c55489dd074e1d74304c0cd0b7e2e22262c011013e1edc3da87b9178e014c20a862b0c4e188420986090c0e1334262892f171602d4010801f00ba016c0228a8112c62aa44ee8341074e2e243e6c0cd0eb91f2e00e87c58c56189c22042a798f20bfc1728af6831f014c3db87b5054e0aa45408021125d007600887b70f6a1ee45e380530f562e04264855d031e258c3e28c4b1ace10d4435889f116a1f1c362909d05522a0400e892e8f8f1edc3da862b0c321a6c24684bb17451f163da87b7031e258c3dc8bc71702157402984c9013e1eec3d5840f081219841008207003a0bfc4978af705520cf435d869b0d8a22c445985071b511aee31586190826100435d4507813e1edc3da87b9178e189c310840f08120bfc28e8af70dbe2e9a0c7c18f00a61edc3da8b81099200443dc8bc70aba03740d9834302321fdc42d886d0869063e3db87b51702004404f84150c3210040d58a45236e258c2838d9d1896063c64f45078f6a1edc8db8963170200443dd87b90cc2081c3e287b70f6a027c3138621081e102417f8af70a0e320c069875c8f8b1ed43db91b712c618642008415035629145c08011013e26b4644818f1869141e3db87b50c32100420a81ab148a0b946308c2f031f063c0d787b70f6a1ee45e3855d00a61904264809f0f56189c3108619068603845dc854f0dfa1cb446888d711a6227c44c87f50c22046c283875d8a3a2e9a35dc4bb05321edc3da8ba300a62b4435287b70f6a2e8c3dd8ad10d7601cc629471b913e1f821e4c2a9099a029217ac7b90f6a1c5a151c34106862a040118962813f1edc3da87b9082a189c20784010c7618dc38d82a3013e2aa41b880c5017e13c4092871712c60cbc1e441c18b46118a04fc7b50f6e0a8c37c8af70c7618cc04f871b082a188420482f5038205ec1d4c03123410bd63db87b50f722f1c31586270826103c109844b150229a41d441c1813e18ec319822b0c6e18ac31082f508ee00d403087b70f6a277415186f915ee1ee45e380530eba) (q (ReplayFast.packedGroup 6 0x342a555d1b31a892aa66b38d9f0a42362a542c409080202241ca4a75950a29d46b64aa78f6e1ed43108619172a2e4c52887430b5a0e1c5a14a8f99ee148467d4a659a36148468c48098f7220245324a87a1de33ea542c48b091a358a540c3890eb529fe1848c9b0ea2321a53eccf70612325a53dc5211b2d29e66868309196129de30c862b00da12ec6db8d6d1b0224742438a50923b35b42908d8e90131ee448e90f3101129d62438d8094cb24745bb864314c929be3c78d051a7e363c6c0830514dd29ce5398d77198129ce2c38583197d29266c78db31a0a189c30c840f08020ccc2a58a49194d29c631086190b5e030c2d44917922e317a3f7c7ef0fc61edc0c887ef0e862c8a537c1910f721edc2c18b2316421d0c37f883a94d71eec3db805317761d0c5ac4a698af213b2531ca730c8a2dc252ac639049633940068c2694a71a8c350880a91631eec3da88b11986362c2c38ac5175e1a8c5d446bb8f761ed435d4a518f6e1ed45c98b950e822e323fbc7b70f6a1fdc3f18b570e822d52527c585171929261848525162d29166c78751198d27be3dd87b51b66360c6ca84850b0627ba512ca2523363622520ccfb0ea232d2512cdbd1b2e333c6c4858521dd27be5cb8abe8fef1edc3da87f716a127763328da493b3190c59c49d78802103c19687b71b6e34146d98d3f1b1e0c142908191163a1d0c4e0c741107526b6200840f065a35b46b98d6f19ee243469a49279b7a342c6a18927199924b6182892786d64352490c921125a35ba490c927124126463dd899093471a8c5ce48118f761ed44088abc932343544c1cb0f0321258e13190d492c31ee43da8053176e19045bc495f961a1c045c8492f8f761ee45d88701163124b66b28525192d22c641688b10d462472493c5210a52326a48ec7bb1239221e380883a8d0b221c6458685060e33c23fac82d0f761ee43fa87430e8a2d843238b368feb1eec3dc87b70fe924866ca85231959247e63b841e923b29d48798b7492371864313854f18be314c6258c5b188630c43c7852911c520b63dc87b500a629a4416864516fd22c63dd87b91161245e200840f065a314c61c8c5b187e24363c78bd2920f02ec0ce810a91c71ee43da8053176e190c53c48e19b7a35cc3dd86270c32153c6588529060e2c62468c0bb033a058a458cac91492190c563474d8d4a1eec3da8b470d462d323a3c7470e9a0062437c7bb0f7221bc5938b030c862c12440c893110213b2448cdbd1a8a365c18285210f86075a443c685060a0c2464848859b7a433c6a2486f8f761ee45298a550c82293a436cc4318b61eec3dc86270c3230c42a783090a522c6c58c86430c82007a428cb1914a2190c58d48479b06358c3da86270c32203464c854f0a522b2a421ca6f14e21904531482d8f721ed45348a7e905735cc31386190a9e32c42948307161913263dc87b5099120a63dd87b915862b043208ab690431864313854f0f761ed46db8dbd1ae6466c658852910232e543518b8e8993132440887010dfe2aaa408c7b50f7213240c88703159520360ce8094901743dc0eb48098c8229da402c3051a711fde5d68743175d1fd65e08a7b0c8e2dea3f7c7b703222bec3a08afe8fc71d3c3a480188fc31f7c5cd874317311f7e3db87b5168a2d343a08b4a8f9f2a1c3508a848f9b2a444c58049122d1aae61382311b491a9635586a500a51f2e663836d1b6d1f1e48e892700ea24323d5c75d121e01d448f475d80e201cc4f946c58f761ed45148a250d4627ba35dcab716e61a8c5b6458b8362033419f811a8abb005c15080471091141e15a80b489cb17bc3d444c9955a2b3c564444782c613f42fb81aa888b11143128446898b133c8b6448989ae172431743638f661b121a0c4df01690c3e37b85d10f0d0a9e3db83510dd61cda0bfc1b902fd0a8e10c9176840f0ad412f4199818a13f20cbc3ab0ef1063e07c8349013d05d63088bd1033505560cb858b1122204207ac1b1074e011c0ba40d98686158430887df022d028601a845e813f15a409240198f6a1edc04f8019014200e407a40a18142027e00c802f00da1edc3da8053082a1884204809f002202ac001892f01b206d415484cd014e27743ec817b02920c3c0a388ef02562da45228bbf10160f142ef8198813f1edc3da809f0c4e188428e8ba7082a103c094896302aa27740668c7082ab027c20784090f6a1edc31386210a3a2e9c3dc8bc702aa1b7c57b82f9082a0064017850d02f505563da87b7082a103c313812912c6027c310851d174e10245fd8c83019a043c4ee8cab16d605ea050c6210c56028423c801900761edc3da80f5a34a277406cc09f0f6e1ed43138621081e102428e8ba718e203640668af712c6122417c40a18f6e1ed42098409171603d412f8aa9014201348d289dc81eb1edc3dd841308121a6431c825a803f20840ea401d84fe08a200cc09f0032315c00e85068033007400c80f5003e10fc0aa41618066000a0aac09f0f6e1ed420a86270c42103c20482ff0252141c28e8af712c60554641401f81ea007404f87b70f6a1ee45e380530c4e1884209840f08120bfc0b08af70c862a04109820b0046007c28e896302ab034c5d340f581ea05520b0c09f1b3a33843db87b5081e1024153415580a61edc3da8b8109921ee45e3855d00321064320843310d6) (ReplayFast.packedGroup 6 0x21463368d889013290c5208dbd039e189c30c840f0802151c53d8a6f0082202443682d905a602f40608a8110a120260208a431482368c3708db7039e104c20787c51012082c001863905a22adc6d74a6f8dc222145124a6b8cd635b240cc85f1032107c35281d6948719ac4e0c6e11ab126b637089ac905b18e41058441105926b633586711b0113268cf86e110ca13224d3c6e121b2314a468c089071a0ce23f0c6210c321cf42d4862b0dc212cc3ef8a75090a34dc622803911a2188430c873d0b521ed45398cbf14d60dac3508b5e8fbf1f7c3f187b70f6a1f824c8c63b0415224601c8094910b00f42864865839e1004207832d0c4e18642a3841304c60a64483873f839e1a140eb881f11262194200840f065a189c30c85470f72248458d87bb16320644560841d0d42438a38fc1cf0802103c19686270c32151c37086210826102404485ad135a1c7c13182990072089c39f8d45144a333c6de888514f6224423183050262456c4d3473f8c32188404485ad0e7d218685689208e3f186431085ad0c4e151c37087b5082a18ac20482290072010401984bb230e28940be89ef0fee2474290878f02e23302264c1cf0dc2467c1c686270c32151c4d689d7007a1004207832d06b61c7c430846502ae05644e086a5091a132448b8d43120e1a144c849c1839e26b431386190a8e275c4308401081e0cb44e0810b124121860e78401081e0cb431386190a8e1eec315848322d2241c3428921158220160c886a316311c7e0e786270c32151c4d689d70802103c196862b09661c7c6a28dbd060a264238fc6210c3216a40e789d70802103c19689ef14de13240c886a5100a2702370d0a10f6a1eec35b82870c561ad430c84b510c21b8438f8041082a100486b80c30b460e1c16c8321088d1d1e85488388e3f218485086e10e3e1bec05d862b0f6a1eec35a86190d6e0a1c0c984b48e3f1b8443087b90f6a189c30c83870182429c16c46fb8f721ed43138619081e100419585490e3d1b86850874719e913fe6858cf70f6e1ed431386190a8e33ec547841f10be237441c887b09da13a42bc84ff058e0d6c3f1875f1a1913fe27f87b90f6e0b6c37d8d070e4a1b845da474790c218ac3da87bb0d6a186435b8287096a010413184832142290c58387471617468458547479ade35cc69a830503ae206446e88390e8e431a585ca0315812c1e3db87b5071a2b143af48058a422012560c6851242202a52bc40f081218d431982ff05ad290e31587b50f761ad430c86b7050e12d40208861070e4284060840f08020b64436d0ad0665218631587b50f761ad430c86b7050e12d402090a110c221b44edc7b90f6a103c20087190e2e295c195492d86d6161c493cb5b21be2d72436d0a119ea21843da87bb0d6e098c4368089125921b685087b50f761ad435b828701121004430840f065a10548c382630906188420489db1016249c0bd886c93b7428431587b50f761ad430c86b7050e12d40208861233e02243108685000602fc2d6873f1555070e16f81c293571ee43da87190e2e0c0428f880a925b35bc6b98d35125a32f2436d19f01121ee43db870503221bfc57e8a01165626ac3a1812d199d1c168cf87b90f6a0c1438287031972276c5b3812d148521863da87bb0d6a1adc1438263090642843dc886d0e321c5c18083210a3e2b0461c8cf7191632d420f818110c12b064058c43197a325c0c0911d03ad1f5e44987d690db1ed43dd86b7050e18ac35a8619096a0104856886c93fb1be428e486d8f6a1eec35a86190d6e0a1c4fe80c5148242843db8627081e1024200854f066613f427c82d505b2131437c82190d3221b4519c63505fd21b637c8415230e21b43e28a81146636f43328daa94671864313854f15e628ca540c413081e07241054a338f6e359c6d18cc3193e36746cc81810a521d9c519486d881e10041998c3910da312a4fec7b90f6a189c30c89fd14fb429c38c49fda1421ed43dd86b509061adc1318415050e461c5208a7d13fa18ac30c84b5008242b2437c86f105927f631386190a8e18842d6892113fa36546de8cad199a06045604a7d988630cc6248c5f0ea2316a520c7b70f6a2a024fec921081e100419986270c3215244fe8a7f148234324feccbd192e29f40c089fc94ff202c53f8a78960b161c2764851881e100419986210c3216b43fb8dbd1b4629e44284b038f721ed458190c103212c0e37f870516212bfe27a800295ef12346ac4ad195a2202a421c7250e1519163dd88430c8a191c3218b6c8c8b1eec3dc8b9d0c8a2dba579c82d0c4e186420784010a9e0ccc437c86f10112b962d1846495a31bfc5884acf8c56188431c824309012b363db87b5159716843ac4ac99072431a563c41f0e16218c463c8ab118d21be382886e958b169c0444ac3940616b2560c58714612ade4b086c1125d296e6d98d3f060e329a3fac7f5105a1a8452d4aad8f761ee43db87b516862e3c5ca8b91172629b432187431b45257e4af8b94923b24746d949c18f721edc3da8b9517222e4c4088db31a7e363c6db8701138129964088aa71b6d210e3dd87b91085298e036840108260a6430c862b0976189c2a389ad13ae123440849d994ca34b2428c7bb0f7221423a2c7b913b21d1252dc7f50f721edc531874314b6190c5a44a7b9ae629ec6de4a8f951e))))) (q (q (q (ReplayFast.packedGroup 6 0x15e441e84ff11c6186431385471abe1f1441448e39b66363c6298af721dd23862468c5e907b02744708aa709ff189c30c854709921b846828cff151e13fc40ac7c50d4e25820bdcd391b220b2441e86631156363440a86390386337204ec6e11042238430c862b0976120c27f88190602010413f822906b6212c1c6822503be1edc3da8413081e1d642bc81c70426357c04e8d3b155220ec6c5409d80060d6c2078401065e0c0431386190a8e03ec04680ab013a434c0bd883b1a9d05ee20484150c4205ec3dc8d41197231b460a872502ce273a27fc8e1099233fc27f8cf091c3208402090ff09920dc45208d0d0dc236dc410862b0c32238425d8c5f091a238a470c04111a309fc40c822905a30b44001482186e2132437087b70f6a18ac30c84b3105a234441088e1154e246c4288759149e257c27a8003006619b460f495f8f8a42e4414c74b0f761ee43228a5503b2204441486ff1345238641088d109920dc4416862b0dc2186425987b70f6a238448d88e312be29961c6875a949f19b46c1495f86e218ac37086190966132441688d11042238448d88e30f6a1edc31085ab0eb1238e31386190a8e1eec3dc8dbd1b4629ec3a58b9110222e3c32181d914d9238631586e10c3212cc3db87b50c4220342d58759110f18ac30c84b31b12466c471482189920dc4416862b0dc218642598627148236f46c488e12336031444382d9063a153c65888210a522af40ec8aac91c30dc45208dbd11a21324416862b0dc2186425986270a8e238448d8a7b14ca238c3a581d9070e2ab2471c6190c4216ac31385471b12365c53d8a4f199d238631386190a8e18ac37084b3007209fc8888d8914f6466c53248d189920dc4416862b0dc2186425987b9081e10246cd8db71b6636045208d3f154e314c53a86671b4a18e431b8ce51b620bdc39288d0905b1b84682866d19f11d2e58187b90f6a257a1b8c6e10c56186420484010e7a0dc44e088e3008220b453888e1072608a4113827f097611843a58003082a189c209840f080202fc197812503c2071c3e28027042529c6471804121fe0dc252ac7b90f6a014c5d0864116e520b6264862b0c4e104c2078cff1a161e3c02986c1105a340a471c6210e7a1864539862b0dc212cc4e084c911c62954553891b0fbe16bc01e8a7100052a9e2078401007209fc40c8b25112129ce1b88a550e7a1024200839314b7030c8d14a5589920dc44e0862b0dc2186425988e30e7a189c31080c5110e0b6418e854f09fa468c2d749dd8496089a4c1cc5b0a5230c248dca75090a3112471c7b90f6a18ac3138cff1a1633e43c7848500a62e84320844116e5238602086e10c561864572884b0975234616f8ae6901b103c2008819101a0cba458c6671b49221e06286270c4218641c385af09fa153c18e81e3043e000a437cac308c921b6501839286e319ac1b8484b84fe20640ef884b000521861c9803d1405203601e827f1019211e31586e10c3212cc39e8409080229443fb8a750d4a12141c98c451b0600f413f878f108d1cfe31086190e7a16a43138547151e33e42428a5086e30dc431386190a8e1cf426486e11a0a363c69f8db3123a1cfc0208861044e29544ee48618082103c204840107262184432ca03065d21861ad80410dc234fc3158619103212ec232857902b2055c41d810b14b51cfe6c7873d0f721ed431086190b5236043fb858306b62eac4438bae86e3270439f8809008221844e0873f1012010431386190a8e1cf4370862b06e21fdc11487bd04fe0b6425d81d9063a2a9c246891a86e3010439e86e10c56188430c83870b5a119423184bb0f8a09fc458822503c6071c34a82d106e1206613f81e29013189c30c85470dc2105431584b31012248418e80bd03c6042c13f9187070e0b62404c6210c321cf42d487b514a21fdc24283871b0629cc3c78bae8e7f189c30c85470992104c2078cff1a162a3c3c7873f11c61c94105863b1a0d1cfe39e87b90f6e1ed43108619176a2edc3a1874116a62eac354c3870b5913263db87b5148613248d78d7289931cfc0208a43099223443dc87b50e2e1c64180851f0dc236dc40c88dd107221ec35481cf21fe435a39fc4c9039e290c46887b90f6a1c6418087170a3e1b846db881911ba20e443d86a921ae03146c4919b135609b486c8c5e8d531b846db87b90f6a1c5c28f87190602189c30c8549064235146cb82c909da0d6c2bc866d0cc636246d7804108c61a5411344c99486073c370840f0802202419684c921e236f46db8d451556064438f873f017e219428f86a70d52202a432c041148643c46d181cf0826103c27e85a30f8a467c4378227038e082a39fc1911b7a32c4470852914a51c7e0c88db70f761ee4315861909663624587919b15a1132643284c9160e0222264c6e1101221b439f86270c32151c0e78401081e0cb45218a25120e132438f473f8c4e18642a381cf0802103c19687bb0d0a2484402873e90cb21b431386190a8e073c200840f10120cb452186e10c5612cc4c18a1f10ca241c5128a6f807a0e341144a2594f6298c48b4a1f811228924c1c1cf0802103c19687bb0d0a260c39f486d9012290c37087b70f6a36dc264875a9013073c40480c5148629046de886d0082287c6d187c5215a2bca50fc40f08022a048568a1e90db290c52086e11b6e) (ReplayFast.packedGroup 6 0x18c419c866d0cc635fa19cc8b11b010bd64e0866b1ac10b461318228832323bc41a40f78f721edc3da86270c4218641688a4101ee0ce43ac87170e320e342a485ab065201044ed40f781ee1b846b6809d0cc618c46b540f788fa13241b882d10082186431586e101ee12ec2328579013a18c423e8a4103220bd43318d8d15420c043db87b510760d6c3ad42f59a8643bc69c419181ee1864200841506e20b44020862b0dc212ec23285a7035215e40c886270a8e02743a58d9521da248417a817b8402078207bc47d06e201041688a41013a064413f8819003a077c112830106b6079411580f70af218cc6af817b0a4220ec699447d86e201041688a41013a064431a86e10f761ee431586191a7e363c48e8ce508fa12ec232857909da21ec46e885f083a10b4004866104022fda23ec04110320074180835b10760b242bc883908ca237424190fa86e3186416887b70f6a18841b88a650b550dc607b82d085eb1054313840f025204220c8c6270c32151c1688a410dc218ac2078401065a0bd46b68d351ade33dc182808903222c1c259874b14961a8437f892e85eb0b445208401081e0cb431386190a8e1b8431582f500820dc425d8465158a34146858c39091a1d2a1b8c37105a22904200840f065a189c30c85470dc2241c0448d051a1603dc2bc84c9150d0dc617a82d114821004207832d0c4e18642a386e10f762484342819116320dc42bc8ac51a0a342c67d86a121dd0dc63db87b50ebe0e34044869d1a090bd6168873d0dc21edc3da882d14ca287a168c2d11ae61b8453542d18f720b443da82f51a7a186416887b90f6a189c58a42f585a21b841b88db71a1a0bd462f848d08f90dc62d4804105a20dc437d8a030c8a0b441b886fb0b521a7c241809d0c661ee43db86210c32102420085ad07261f8413189ab19f633c4683892d1969191616883710df616a434f84830dc234144d582630c891a7e02086210c3221ba322c0410812100443682288b530b4437082f5135a36dc6868c5f123611f613689aa85eb0b441b8803913b50b46370862b0c421864207840105a212ec17a864508fa010423285ad14060cbc5218db71a8a36f462f848d105511f630c862b0dc212ec3138547081e100423e891b0b5236f4443874b007a21922d4c6e108fa246c31086190b5218ac25d86270a8e102420088470fbe2184490464585ea186431586e105a212ec322804108ca1ef400146458c3218ac37084bb0c4e151c20a8621080216a423e8809123636f4443874b007a0e1c060831d0356058a23ec6210c3216a431385471b6629dc62942f58c321b8416886270a8e104c204840105320bd44eb8a25122e11f4531848d0fc22a3c1c9826d007a2c2a17ac2d10dc2100420982990c3218ac25d862105ea010423286a904510bd616886e10802104c14c86190c5612ec313854705ea36dc53d891b10210bd631086190b520b44370840108260a6431584bb0c4e151c33589ef14ee1a7a168c03905ea206400e82d110950bd631386190a8e1b843dd840f080219144eb832d05ea34346a28dbd14f60c140c88a5316310bd6200840f0c8a0cb437086270c32151c4eb82f500720274310840908fa241c2d6839308c61f8411387f722b62a3c23287ef0fee241c3dc87b701161c146ca8d43199a18cc2c3836b124e439a23ec401081e0cb431386190a8e1edc342892103222c743c787430e8211f2322c2f50072186404e86210c8a11942d687bd070e295a322c0390c4e18642a384830c8a22143538a7b215a34346de87bb081e10041998a79100a29fa353c66b0c8b02743708db71b6629141c380c114ad0bd6370862b0c32102420084b30d4e206400e864505ea20341c942f5882a186420082f48d4f188430c85a90c561b8425986270a8e103c20086a713ae0cb43628d0d1a8a36f4182871e8d8b1004207832d0e7e1b142428d83121a34da362c6270c32151c52887df1242241c8cf46a78dc200e4036869f0cd61434443469f8c4218642d486e11b6e363c6c08583149202f44d344ff89fe1c62264c6a70d3e014a04ec09d1a8d0bd61c3831d034d027617a809d0f721ed438b85410a3e1c6418086e10f6e105431586190802132452083390eb2435c1ad838d0af216840d384b30c8a1b1448d841f10be237441c82c921b91b166538cc718a629d40c0841f0276217c46e87f88c8b00e413f809489932704264866b1b45132630c862b0dc20bd404e84c921ae1b1425d89c10f721ed438c8409080220f40208ae507261f1411481d90fea2384322483d8cd62142362c409080200e400e91a10725007601c801c89930bd404e87b90f6a1c5c2a084c90dc2105431586190826100484f80c51a0a322c86c84bb053230e40d5848d0d8a060465a8821807a0e1c11442f5813a13243dc87b70f6a189c30c837105ea0ce43ac87190e2e0d6c2bc83010a3e15241948cf1107633ea17ac09d0f721ed43138619104220f417a809c907b34f42a448298b0643b2410c6e1099234143358d0c8fc31f8440ac041045113fe1948b1486e31ee43da86270c3229f204ec7b70f6a208404e8acb06e2358204ec82100821b8404e84650af220f447184ff1b3e362c625848d21dd13fe3708821008202742328579107a238c31386190a8e13fc2468c4918b6148440a44ff8dc22084020809d08ca)) (q (ReplayFast.packedGroup 6 0x2220cac0250cae009a044c4130802026c14b86bb1502189c31584410136000c01580351652065404446bb813618ac3138635039211040158b290d7602224fec0bf0c4e18844fe84f896571dcc34f4b27955e104c2078409080236bc674822f1a5d2c9637e87948467469c1198cd30462302a119c22f0466304a591c1f900552c860f481d2963f18e41094b1d849611e255dc82921892ad61c686e08f9f1f3c36148db91b6107a559c7bb0f6a104c2008293052212a435a4aaf8c72335c0078c708e0f1c943834aa58f761ed425086b4954709b40e94a89849600cc1124a8581e6027a07dc0fb034d299e8de87c48e8b2abc3dd87b5156a1a8455946a38f761ed435140899b3634943dd81df1a0a2c740448a8514ce1f2c3a247cf965a23d2352c0a90016046a0cac409013a104c12d87bb0f6a212c0ca86a5045a1a8e35187cf15111a96209840f081210048a846a38d4a1eec3da8aa30d462a9255cc03508e6118235dc7bb0f6a1aec3528ab90d422aea58ecbf71b3607ac6824b1b8dba36c258cc6b30f1102ce05a80b3057200aa58bc61d0c2a15bc2b49178962b171c2d74b1387c606a2011c02306a604a2211c56b0ac6108a587c5a5018613ea325c7250c952c3615780b8961737a40038eba960f0b340e64b038a42107a57bc74705892bce1a2832e95cb0f741974ad1993e327420b4acb8eee2b168de916a95870c040f04ac1a3260ea470c4abd8b4a030c27e4ab783f2077a556c30705912aae0d3809495530ed41558416954f1d8c3ad85cb14a12a861459138951f1bdc3b04a87860a0b1226cc4d922dd29fe17788d294fb0adc3694a7b918e207253cd16f0d7129de3b985b90d3d29d618082d2935714944d54a738a421072538c4d3084d29b68aa879694d740c405e8f1e94cb001c75e4a6389f613e42978a1e94af003c7724a558ec21d6c1f084e494a71d8c3ac83b30f1529461dc878a949f0d2c39b4a4b893610dc2134a49818a0b5a19ac00f1dbd0cc619a83fb0661291603182ab07760972521c30903ae1c3444fc263113d1afe39286be944b1344220856b0aca13da50fc58f0b3618ba501c353041527be3b0878b07f21e224eec5d10ec1276e21f89d99d56001c6ef49d7801e00246e7464d8d8219324e7c505208d270628284e8935b0c1c48349ab861203b24d3c0d109d1268e1a1869e92c30c14386495f8612075a497c80f07ed24b613281d6924f208c3f049219eb224760078eba9237159c39b49179eb224360048de8920f0b7c16248ef910e1d6a323c70b0c8e0752471c30103ca0782470c1f90399237639286e291b743ac27448d386ee0b5a467c1e303be067c45dc347065d0e161be838491730b8416248b389b602da1c2c385082d22c60fb832e9157233c8de8776915309e4452c1f503bd228e16286e311431fd441b489989a6226244fc78d0d79226e2828eaa91330aec8b74897801e3b6a342c5210d09225628f90da9127003c770488d851a077a443c3bd0f1521de28282e10f7d21c60f2802a90df02f4436c31d05b121ae44e88f690cb0c1c421486185e6217a35fc7070c921e3435f86b490bf0e2c42dc0c105ad1f963f280ea90b302bc01248578b0a13b242ac487083d214659687e0888f030c2234155835e05522aec4cb0ab903660d980d88a1706c4285484f8f5e4702426c1b1221518262ad86089097027468a4847807e2b92420c09d13b1162e2ad858a832f1ebc0cb483d8f622fca41ac7b9231920ce1a6913c905f1ee48a3472f8f621cba396c7b10e5905ce0d881728f2b1eb43ca47978f5a1e5a3c9c7ad0f251cae3d8872a8eeb1ebc3ba40a9836a02a2052c1b501491b1e3d986c6823706cc08d41178366045a08ac1b3022904660d981188eef1ebc3bb477b8f5e1dea3bcc7af0ef11b0e3d986c2905b216c419482b913e21aa407c89f101d20a642688409003213440047eb909a1faa3ffc8930ffd1fa644987e8904722cc43b4811916621c2406c8b3105d2026469888c900b22ac45d47fd91561ff23fcc8dd11491fd646d88b88fdf236c4514677915219da308c8a10c211f8644d86108fbf226430847c5912e18423dec8950c210fde42b83f68f5321541fb40a7836a029a0cdc1af03350bd633582f4898b17b426244e58f6a1392187c7b7061d141e0de8506868306f41a0409f8376027a151c3af05450f260da83c88f4f1ecc8e247a58ad646220a9c1b702a5135e26b91708f471edc89d47a1869a44fa05cc1bd017102ce0de80b2816f06f405b40b5837a02d20bcc1b902f105f60dc817c835706dc0d541a7836e069a36ac7bb0da91b4e3dd86d28da31eec3684129837604a2091c1bb024504960dd81248f171edc3c5473b8f721cea3c4c7b50f511ce63dc87388e6f1ee439b47358f721cd20d2c1b7034906a60db81a88f0f1ed43d347858f6a1e923a5c7b50f451cfe3da87a08e3f1edc3c447058f6e1e1a37dc7b70f091b8601989dc831f06ec0c746c580821192354c09d1a311a9e46988228d3f0fdc308916110b11a1638684ed0f1a15e43b14645909e0fda2d4c3f710b62162264c70d0f1a1d8a25ec02f0156019225bc7650ec111f605d819d232d0dc6257842a867319c4339866520150bd63378663203d0a6e2908828852b12f430b84b681ef0a541fe829a813b0bd404e80f70f6a1edc3ac85a10dc2) (q (ReplayFast.packedGroup 6 0x89a355c6c90d711aa62e485cf09f51a8e3e88fab00f62254076468383fe193e18b81e080330064554462f8032298a315c019143d0e1600c8384891300642444627803220ca20bc01916650e6600c862e872f006420b42fd872e0fe41cc42fb85fa100c17d46218daa1b44158823f04491866239907289ff08bc0e14447811228e2221c12f137d105666d88bc882707e40f0440f8bd20f4c8be440987a61e5a200c3010723147c43b4235938a28740968b3c8467259c4f2813113c508c6055802683830e34113418d83ca193a0bec7f91186193c471870a82930c0c162408996ba04b44ea401980321ed404481490cea1edc3ad8667155e34848508a41071a467c6814149955e19c43338dae824f0c74081409da2be1f7a00ccd4b155e1edc3da814901122a9404e8d21003215e43ac86651a5d00660a48089154a1aa43da87bb0d6a120c04e80190d6e2acc0be884121da049a0bec7b90f6a189c30c84fe82932abc3348d56811302246ac41278032353a07cc041044902263318b2e810f00ec04a40538a3e247a00cc019217a049a00cc127159a2abc00c86631b5d006604e8127216e021c0208aaf003236ac3c790ff17050066044809d094605245668127216e05f40438619080206ac3da81c10f1e014c00c867f0d021d9c118818d1956332c22a8181147627a43f180f9142d0706044809d094605245668127216e05f40438619080206ac3dd87b7195a33340c082331b721d9c00c869d147d05260a481c08467027485b8d5f0463049c319863b0f1e014c36091b482fb2abc6278c5f18b61e3c02980190d821d9c625863318ad049e0be80890722116c11981c1010e2b34557841308121004093839504622acc11a825d0396071c52487b90f6a103c200800303c213d48b242358c4210248c1806884632abc3dd87b50d6e110a093c127013905f6044839108b615e411981c10906021c5668409080210540368447072a1a0c250887d04c605f487f823482fb104c2048aaf04be18ac03680b50c4205f435190f9198a30241188cb68d47104c2048aaf04be328c6468c07046308c43e6468388261024557825f08020e5430c81a7194e331c69286ab03021f2c4f14447959a2abc04e8aa51b4a19946db44158112105404e8aa50946314a20ac233038202240438acd155e189c30c8413081210041ca825f082a111c25484a1186630f46218c4f18be30042a7836d130608c454a4447955e110e6d286691a4910563dc87b507221c5c27a89fd01110e461198acd08c601043518d14838300fc0e0423381122abc315862104661204022814900da12a45604149811211540618457010e105430c84010356111c0a4815c8467022422a8087159a1edc3da8619081210040d38127013a0e541c8868308861a8c6978cb7191a060411946a3955e19cc3348dae8d071eec3da8235213e2acc35b87cb1a49110e0938d59013a022455784a9187a19a46274391959a10042048127013a0e540438619034e022422b8455155e18ac31386210826103c2a784fd09ee03141978235024a460c28e84810c6618ec512825d00c20e4422182f715f22ca46b080ab0fee260c6214443994e12a461843918c4e18642a78401034e32542008409013a0e5417b81811ac232f466685290fed0bde50689fb01c624f2119ca0f142a05563a08a16824f2a946ac40f9955e1024200839507262b3c4e34089959a1024200884701120e541c9804121fd026e02082268113026c56680f9024e022404e41278e8a349207cc0f9010e1004423809b159a2abc209840f081208543e58235018a29248588127216e0ccc213823321920a5c55b81548467026c315862708261004225865703be432414b4127959a211c10a8235018a026c3e58087024d055612e86a3042a2abc593836d198a08bc65941278c56189c2078409024e47242204127955e049c56f917b01362abc315862108261004240846100760a5c05a86a30052072411941278802026c557862b0c4e1884209840f0812049c8bd848104be118401d82970d461aec11940f9810e18642008847034e026c5668aaf0f761ed431586270c42104c1c882f70d06085414b803b011e119423084810156000c27a80c50856110c0aa821501362ca4319863501f219ac59346838d06212a0aac155166d1a0e1c8842b159a1a0c3a2c66b1a5d1a0e0208aff0d890e4604d8d5881130104362800309ea10aa043cacd0826102420080bf010e026c4239195013a0e54044823521920a5c6ac82f78e9a1d120aacb310d422cea044c087232a027405f90c9011103e62048413155e097420083950f761ee43db87b5081e08d417b8a93153e2a6454d8a9d15161a8458d4087817e037456684e3155e1eec3db862b0c421864209840908022a0429f809d01f20e44001803f007600d422b845b046a45a40d480b522ee05f40438155013a08d4204840107221eec3db868316c62d643a08d6082ab2a4454e898b152e278c2e085dd0e8204bc1e981548d07027411a840908020e4455787b71aae1a0c3408b3e965f2abc6ab4a81817e13f44fec45b000503e654080bf13fa1be407c4a818a7e027405f8acd081210045248d7b072927f605f86270c42147407cc00308b613ea044c0bf159a104c20784090802026c4239195052e0e5452490b113fa0c7407c86bb2352) (ReplayFast.packedGroup 6 0x45a1aec1bd036e06b41ae8365127e04b451b8a39121e264c51a4c0f837a06b40dc81bb137227544e98905126e27441ae836513271ebc1a18561055213342d4876d91b222dc39587670d850c3639e861b07fe04e43c286fd0f0e188c203871f036e06e431f8c0f06d60d741b2876d061a23564e9812d146d0c3649f86fd037a06b40dc87b10686158439688cd11aa23648e38b2d0b52305404e8c19025a179c2f18185120a27244e6830d053e1acc38a899298331a6c0de81b7121e200c14f8a350d5e27ca60ac69b037a06dc60a812d121e200c2618a350d5a288a60ac69b037a06e448288030986274435689c88edb188c203873d0e3e06dc0dc8c1313aa1da43b686331b4d304e09685c5147124fe0db81b9037624fc0968936813b1ec41a18561013a1cb2607c69b037a06dc0d681b90376283c4918b5d137225745ad87af0b8a0d0c2b0872d11aa235c596880316b21ab45a285e709862272605c62d0822196c8b74139836e06e409c81709813029c3e487a88273188c203873d0e3e2e445668138925f037c19b892f03352e460db81b90e9e1d0c2234acd836e06e43a0844388862852542c61b0c5a00e402084b894670c7c3cc910f0e322e442b38a3322960b5406280bd03c6078413c83550caa0e5c8b98a85181206f42a4863b0c6e2b3436b802708421ad2519c31f0f322e4438c910f06a2159c3778a330e75302618f87990e32443c2b386550e752e461bb8b9107720b4a603c34506651b162d086c515961d8a602c5211381300600085a1123e13dc2e78bfb96f60e625fbc2ab04c12e0e5c18e9897e7226c7c748478b9a211a5f7c0bd018217ec0d383f907f60f7c1ec82ff05a52fb61b9917f05ad2f862f5854897b715bc0944bd384fe077a234c00d08d115662ac86db0e552f462fb81a6978f00ac05b4b2980be2ca25e2c3510de21cea5e1c2b501712f061438228977f0ca442e4bbd885213442154bbb8ad215bc27b4bb98302039a5dbc463099e11925dac77d0ec109ce1418273072d05160a28068976708a43b18283050e1e224c2c4cf0d5213f44c284fa97630104888838901360aac3628bad0ec60e5c5658baf86260bb41694bad87062d4c3b14bab86b642fa273c41f21d6139a5d4c7990d692e9e1ad82c6974b0a0435c4ba38a460c0c43b4ba1860620ea5cfc62d0c4618c42404b9d837a06dc251808e944b03045124b9b8606075a5ccc43f0415154e0db81bb017e154a5cbc7f109e52e561d58776972711cc01a86990eaa118a5c8c3770eb52e3e1a6834503c12e3613f8289071d2e2e21f8426970739c40c08ea09703102c201834516ff073412fc63904bd2df601580250aca137c1cc4803855213341b145518686158408c8803014d15362a886150a9917f61a382ad03b2084229dc3430e55068e2fe81aa8203031408082d903460f640d4853b16f9040606283df020206a45bec5f109f92dee2b585630851095639087190a661cea129c6130c3e12e2127c255049e0e5a126c24d04a60e5a5bcc3e10bea1c543c44a718076128c23046d78dae29c48b74b198562279458c842696ef12a42304b758646078a5b9c52309d1175e2eb918296e32c8c5b7c34903c12db60198b6b8486089a591c02506822c8a5b4c6fb0f16184c2e587890ec52d9e1f385fd03512d96470834508252d8e1138229048208ec5b0c27d072d2d7e26989e5044a08ec122916e96af0d2c1cb4b558bde1d5c3c24b5387ca0f6c40a4b4d87ba0f5440a4b4b87ca2b2a5a4c5f9168f0f843c24b438d6a2d0635e8b3f856245ba59dc47f0d8a2ce6213842b091317ac2444b378bee2c4a599ca670eed2cc61318224965f026c11283d7055a0e5a594c5d502fd2c9e275841511b92c6e2b1854e9633137436a4aff8ae21cea42ec28d03c5193642e87ef0c9911fe020846088f711fc30f847a95f3440403481cd09b607e405b4adf8e321c842b3873a959f17e43c34acd86aa19541094acb8bf22c62560c3530205008e2b980229567197c1094aaf8bda17cc27e4aa9807209fc545ca8b00392a962d084fc953f08a41d78224953b09c415d81de95370a041124a998402077a244c56509112a561408a6e95270d2c31b873a95230924540c37b044d05360ef8a810451019e12586e100ce0ec40a691829517077c540c22507aa0d1c51f4a63845228fc112410187be04042fb81aa9483098c03d41538502293452083d902a606ac11281e303be0c5451f4a41850229344f1822907be2902526c5fb0bfa1af2520c03d035128fe15983af072d287e0de81bb143d049e0db81bb024d28960db81b9070e056a50fc1f90049285e0de81b704fe02324f4c52321d9279626986b105621b524f1c28103c51b4626e86d0938f17dc0d249c581da107c3f58866930b158c4c1c5f30731250e3cc871691331adc35e889903bd247e2d0846291c70f642f88157034d21f601780ab097a212e03188478776460a420c03b08c520ce1a5882f8c621cea3fbc713149d1f8e2b387388c1b1814305860d0e860f1c56547cd86aa20ba0b9c5c5237a44248ae877902e60db411b433d867a1b7439547bb8bea1eea3e5c093012217dc08083df006e069a3ddc3e10e2a1e12328c6890ca245ba3dcd16f0f6f18cc3c547b58a8a10aa2bac5750e751d364a18a4d019a26123a2c28115111aee019822507ae)))) (q (q (ReplayFast.packedGroup 6 0x59c47c871b0152180c2668797146a1a6c36940e5836e038c09681bd121e24fc05181ad0372101c31182e901ca0fac19b8343067627fc51b89f9181628d4266819102e219ec37e8713146217843ca88f7113a304c388c6eb0f1519ee0db81b9025a06440b881bd121e13341cf8629081a06b41538739149e304c51c875f0c7e1b646dd877711ce23a4596889d0f22200a0c8c629081a1c4439c8633149d0396071812d036e028c0dc819107860f041e389f313fe05c41b78a350ee228e43c9867b0c360ffc072467b8f3219ec6d647938c360ffc3b7477183b21034203862308221e2c31989908edf1d843c3436f8c5a104435786d28323038c09682e9037a06dc48780a3035a06e4203862d0c4610440c8829f055227cc51a86d30e5a1a6c35886af1432288c0b887630996179438f8797182621aa0c8c0e3025a0ba40de81b7121e0e7c49f80a30c5206b42d484f307ee23ac3f8871b0bc628640c889f906de28dc3e686d90dd6304c3b5c77714710dbe071812d036e06444fc893f037a243c0d682e9073e13cc3f883f70e36178c50c872d146a191488a85a911d6101c311836f0f161bdc3b38a2a832306b4071812d05d20e7c27987f1127e032c0c8811a8ecf0334009811a86df038c1cf812d014606dc0dc84070822304c51c81970eee1b7434086d913f208cc3d081c5057e097410a836e8e5b18b4208865d22dd178e00b84cb0ab3046c296c16701510ba60db87b30f6228d46058a368323038c0db812d127e06f4009890e81c724fc20681bd036e06b40dc84070c4610444bd8905078a038c4ea878b0db2064437586e91342272c1cd833b01a6156c5e7826f1312302c4e882a909e61fc4422811b05d2004400b81bf1566270a137c015054a2e5c08d41918c46101c0dc80e313aa1e2c0db897b078a24fc316841113a612dc8b789d10a5a06441cd86f5134106460dc81bd120a1334154856106861ec436c81b712f6186c0d683ff0b5219141fb88d9116e064438d872f0a76190432186fd138626243c4869b0d86178c334826f00de01c44cd8acb139109be34d81b7037225ec0d6892f04de26a42ac899a8bc706e40de8905036e25ec314862d0bce178c0c489c9139a029c2108581802211222acc40d082207644c8452d8372038c4ea8623080e144e3b1871e896f188c20387b681c706dc0dc897b078a24fc1d080e313a60d0c2b084b70f5e06e40de8905036e25ec051861b035a18b420883ff1b5a144c3c281710bd214b431f916f13a20aa43608a6c8a5b06dc0dc897b0bd21ebc0de8905035a14b44e882a9099a16a434f88d90ee21cba296c1b7037225ec2f487af037a24140d6862d08221b4c34d879711e623dc47c915f0b521cbc14f87711336227435884c31391144e3d781b9037a241405181b7035a18b437e85130c7e1cb446688d911da16a4150829f055226344cd89d114fa1abc34d879302e1144e37e80a31b5a1ebc0dc81bd120a18a40db81ad0c5a188c208916f1b42274436082a90c861a042d48989131a23e446c87930e56156419e81710db2272c4d087a10a26031416c87150331038e1d087af0eca06dc0dc897b078a06f4482893f014618a420681ad0c5a1044071875f02e236b4296916f0e721cec6d089d10dfa1b6436082a90f2623c447c91bd0b521ddc19d85bd134215ee37889ca8a5b028c0dc81bd120a0c345ff8017002a270c32f8988861b06f40dd82f70cbe009217bc1bd0376009a09cc02d002a2ffa071c7650c360ffc07180e58ec21e12071c765036e06e44bd893f014606ec388870f1352042406f8761195d028e30d81b70372101c31183ff03761cf438f81390f0a0c34388870f0212028c17b836b127e038c0968089139a26a4072852c81c706dc0dd81090c46101c39e871f147227fc51880e30a5b3284647876705a61bbc65442f7836e06ec0848623080e1cf438f81bd035a06e43168411141e248c5ae89b912ba2d4457d87af0b8a0eac07285550bc60cdc1e58ca10ece32a4398916f16b20aa4266869e81471cf430d83ff0f0a1bf43c38623080e1c7c0db81ad037615ec2c3858106ba0fbc22187af014604bc3b682f7141a15543ef88090a59028e3d781b7037604240de81ad037225bc48089a5136e037c19b83cb0aaa14b4650888f11161dbc8d686450f7a028c08c435d836e06e43b5430d8272188c203873d0e3e06dc0dc830d06ba1dae09981310e9226021aec73d0c360ffc3c286fd0f0e06f40dc8c1506ba1dac3b6812f1202133426189bb0d5a26ca3b5c3ef0ac20d0c31184070e7a1c7c22187af0b0215ec0de81ad037218b4208809d113a18fc46b916f0e561dac34f8935025e240415489ba926b06f40db890b055228421aec623080e1cf438f844307de186c1ff87870d361e1437e893506b930560db81b9142604bc4de4443836e06e42214935837a06e43b6812f079e24044ca84cd0d5e26ea3b6c1bd036e242c26684c314221ab450443ef836e06e40dd8935025e24f21aec3ed07d60fbc2c0857b036e06b40dc862d0822158404e889d0c7e235c45a916f0e561d9c3618a11025e26ea186c73d0c360ffc09c87870d361e1437e8623080e1c7c0de81b7035a18b420881bb061a45bc607835d141e248c5ae895d16b62d643d783ab0686158415484cd0eda0d7c8d685a9030e060c4c9c3c902ce) (ReplayFast.packedGroup 6 0x19644ef8a05054a0cfc2f140e5811206dc0dc80e312de16ec0de890b07de028c314840d080e18b431182a901ca1b643c5873b0886065c33f8681140e08cc09c89f5125201142404139836e06f4485840d080e04e402280a9002a0bfc0e289de8273101c208863504c103960db81bd121606e44b784070c462e5450a878b0dd21bac50589f506761d9a071c4070c4603942898175037a06e4044812f120204e44dd84cd055206dc07281710f5a038c2ef83ef014606b4221875f0b7236b46da86c11b420c3460a83430ac21a7c44e877311ae1cba186c1bd037224041868bff002e00544d7865f130d05d60de81b9011204bc48081391376133415481b701ca05c43d680e30bbe0fbc0518629081a06b420386230d361e5c47a88f7165a0d8c31f87630e3e110c2dc889d0ac2305439d86d911e246f447b81ad037216e43bb889d074a156c4ce86f1136904e60db81b901ca05c43d680e3037a022409789010bbe0fbc051862d082206ec369916f0d3618fc25b879708861d7c47988f711f216e46d6915f02ea305460586590272261a0bac1bd037224040d683430ac21cbc44e8773098616a44d9829f0d622652072c0e3037a06e4044812f1202177c0518629081a06dc0d6862d082203944dd86d322de0dbc35684b7132a26cc049840f08860a7c03784c3189a31743d787990c66316439b8c55182a1c9c3948b2a81cb06e4044812f07de028c314840d036e06ec07281750d4e30540c8870f134a042406f8caf0f321dc2353c1bd037204bc480899500de133415487b30bbe0fbc0d68561081e18441af8013014d05d6044812f01c6186c1ff817481cb038c044812f0c360ffc07281758f121e1c37e8175182a103c04483ef0ac20d0c0de81b9025e240426687b30bbe06b42038623113a235c39586d90b7f1e2c3b041758c360ffc3c481bd037204bc48084cd05521ecc2ef83ef081a06dc0d684070c4610440dd81910e1e269408489b701be0cdc6508555194a1b0456887310f1632a453b844281cb06f40dc812f120213343d985df07de06b434d86b3136601c420780e5182a064438789a5136e037c2aa817481cb1584072440f8372101c31185b90b6a26fc4da818b8de61e2a072c1bd0372240426682a90f6618a40d6862d113a1ef430888b510ea0d7c1b18495014e18fc3208419002211244d740e3837a06e4044812f12020fbc0db83ed07a6061c0c183cf079605c44ca89a506de06444dd8c15099a004c2a84089836e06e40718a0f03162d6404483d3079e05c41b78ab0811306e407189b9036e283c316841103162d64369916f096e02241d585c50d3606ec4ae80e516b615841a186a7037a248c05181ad081e05c42f4879711ee23e444e85a909860a7c5a286b11561103e31684110da606f449181b7141e06b41b786ad15622d1414f85e709861a7a204c5e908110f26455872e831706ec071895d01ca2d6c2b083430d4e06e44dc81bd124606dc50781ad080e188c15484cd01b202243c5818b02ce0e8c37a8ae2831706ec4ae81bd124606dc507818703060f3c1e5855115622bec3198011002a17f452e416782ce1334154869f07ee05ac0b7871b22060f240c0811682cf0aa40b340d9855215841a183ab01b2059e0c58189030a0fdc38d9103132503661d585c5099a0aa42b083430d3e18440c3818306be0f240b380d881cb1a9c07181bb12ba06e44dc81bd124606dc50780a30c5210340d684070c461c44072833f066e0cec52e8afb15c6302c0c88b5902e213342f485bf0f161cdc3e680890dfa2cd42e2855f081d16fe0dd895d037226e40db8a0f035a1b6437886eb169e02242df855b16651a9e07181b7141e06e4203862d0c4610443d987af16b21ee404440e581c6211438880e5037625740dc89b9037a248c0db8a0f014618a420681ad080e188c20883f722d613cc38d9103101246f43538b35104a297400a858b169e1edc3c5873b011218fc32c85c5032e07cc5ac81bf099a1a040548a97008a0982412c0e3108a1c4407281bd1246028c6058825099a2d62422c1b7141e06e41e983cb02e2064457d47118372038c4dc81b7141e101c31183a307562b8c3888088904b06ec4ae81b9137206f449181b7141e18a40d683f722d6440c8de8809166a1f343db8b4f0b7e156c066869f030a045a404d1030e36157c2f147b78db21ba404485c50eed03960de8923054a0aa452e8c0b16b1038e05181bd036e06b40dc893f01c604b41cf890f01ca180430586050ab615542af8561145628c450c8a370a5a1c3c0b8876b0f2216a415282a913c21cb451a47918c5206dc19f833b13c227e437887cc8ed718a420681b711f223ac3ca86fd0e6e1b64374876a8e1f18a4206870f0ee31ce431987368a5b06dc0dc83c1078e27fc174c19102e103960db80e3025a06f4487839f127e028c20681ad0372101c07289e1002a0a9419f82e902e21dc451a87b3099a09bc1e089ff032228dc321852d109202a406587dd13f2457c353872f00aa1b644ad452d867e0a9400a81b70372101c2088045008e059c119811b04c21fcc0df882500a909be19f82a5002a0fdc137871b0a591dc60de81b7121e06b431684110da61ab41b78a23012627cc261875d07862f3460442e9927e0cfc0de81b7025a243c1528015073e06b431684110f5a0f1c13785a907ee)) (q (ReplayFast.packedGroup 6 0x1b0a072c63700a9038e2b089a281a700d4239846281970314524830f09f5028e31b870480ab015404ec1b70372057c65d408981121d243a18a3a8113055450740558c5210340de81b7035a06e420386230376028c04480cb026604c449888fd00aa25f43d982a9099a038c04e869b01a605c43b183c70e3e1e5c4c088f111ea23b42dc83a1237a2cb43de877706c6158436c863f0e7625fa069c09d0d36038c0dc8089019604cc0de81b7026223f402a897d099a1ecc0d684070c46034c0728803116a062c44e40e58112032c099813101a6027407181b9037a06dc47e805512fa133415487b3037624c40518629081a06b42038623082218fc07286fd0f321c7c6d689810b720e8434087c50fbe227411991bd22be1ddc36c873b12fe0d0c321833d07ee25944b583c1038a1e844b6831f0415039631f81b9036e06ec4988629081a101c311873912fe0d0c0728175031716e42da8981031625da0bac0d3037206f40db88fd099a0aa43d981bb126206b43ef87e10fe21f2435240e5837206f40db88fd0376004c498409d81c606e404480cb026606f40db813111fa01544be84cd05521ecc0dd89310146101c311809d0f1626042dc83a101ca05c43af83c71b5a36d43608da102ea157c2b089710ca625fa0bac1b7037606e44988629035a1ef434f88ed066e0d0c3ca896d12fe1bf452740e58c46101c3c5879281a706e40db81bb126215542b089790e1e25fa04ec0e3037202240658133037a06dc09888fd00aa25f426682a90f6606ec49880a3035a1b6404e89810b720e843bb88e9113a156c2aa856112ee25e44bf86f10e1e25ac0b8833b0c19027637a8623080e1c7c07181b90112032c09981b7026201544be8763037206dc4b581bd11fa13340dd89310c3606b41ff87890dfa1bcc373897712fe16d40698c7b013a1b0463f40e38112032c09981b9036e04c40dd89310c36101c31183ff0bb217744bc817101c61e243c3871512da1d843c586f30dea25dc4b582d301a60b0463540e3837202240658131026606dc203862301c60e841cd898112d61bd43c540e3819602240998131036e06e42ee81710bb625d4359896907861a6c0dd89310bb225e4387897f068618040de88fd00aa25f426682a90f6618a40d6862d220e0fdc31f86410e36440c4b884210892004435240558112032c0988133036e06e431684110da601542ee85db02e21ab44ba40558112032c099813101ca038c0db81b90c5a1044369916f096e26041d085b90f5e06f447e81bb1262028c314840d035a227447488270eee1b6402a8971002e05d44bf8c0b0e6e00b45ff87990ebd05d636c81b7037218a431186db0a3a25da02ac6d9036e06e4316841122de12dc4c0863f037a23f40dd8931081a101c0ba872d12fe259436e8015054a01544ad896a81cb06dc0dd81b91262157c2b0897102ea25fa071c0cb036e02240998131037218b420886d322de12dc4c083a10f5e1a6c0de88fd037624c405181ad0c06130c265897512e20c34358817502e225a44bf83c7053e0d0c53640cb8112028c0de81b7035a06e4203862d0c4610441f780e312de242c1e680e5182a0d0c0658603099a130c5088a090da60c3435887b90d3605c44f6844307a20a7c1d58a6c819702241f780e5182a15841a183cd036e06e4071896f0b7606f448580a3035a18b420880cb02e2177444e861111ee0d7c8d6836f0da61a6c3cb83ed0bc604e450280150e5a277a1b7c08907de039460a8561035a06dc0dc80e312de16ec1e680cb02e217741e440cb879a02241f780e5182a15840db81b901c625bc2dd81ad019618441af81bd121614ec504855906de27b414f8073081e02922acc1b701c60f3404483ef01ca30542b081b912de16ec0d680cb079318441a181bd0792242a29dc3cd01120fbc0728c150ac206dc0dc80e312de16ec0d680cb0c220d0c0de890b061a0f2649a8013027346b41af8558819702240728c15036e06e4071896f0b760fbc05184070c4610442ec857f0afa176c5068a09061a284409c80cb0d66144c1e4871f1b5a361c6d084430d022054321823313be071c12e43c98f320f22289c1b70842128450286411af10f26314861b080e188c2a3854f017e1d840c584fa819715840db81b912de186c203862307fe1e243c386fd0ec21e2c37a86d90de627d429d8a0b019645621d2c61b0c5a12cc29e8d748273038c0db80890bb62824186861b080e188c1ff81390f0e18cc2df41398c7e038c49a81b7142202241f780e5182a15841a181b912de16ec0de890b01461a6c25b8803088622d445683ab0e3646f41e481970db21b7434089f5027208ca186c62d08221ab436940e5879a06dc071808903720c341d280e50bb21774506870f02e10f360db80e3080e18b431184110f661ebc50887b914290e960db80e3037225bc04483ef014618a4206855b0aaa157c5058a0d140a1c3c0b88175126a103c28987390e762f1438986e913ea27ec22183a501960cec1e6884c8a2706dc38781bd121606ec32f89df002a1d8c0128bfe881f06dc0de890b037225bc3168623008a01242408a0682eb18b42088174861b06dc0de890b0c5a104426684cb142228140bac65922dd039604481b70372038c4b785bb037a242c1f781ad0c5a104444e87c50c2223a4884835f235a0394508916f1816) (q (ReplayFast.packedGroup 6 0x6e400d89b907421ebc0b481b712f60f140dd8937013a015433c8629081a06b43bc88df11d223ac47685a9066e0d0c19d89a9067a26840c881710bd21e5444e86fd0ab615ec39b41698372006c4dc81b712f60f140dd8937037a241404e80550cf218a40d6860f0c0e131c26684c3046a0f244e4868f0d160dbc4c780cd0ef223ac2d4833f066e0d0c4c489a9067a196c54940cd813a186c0db81b907fe1cf43a1808982e21ab43c3401b813a015433c81b7019a24fc096808902d2006c1f583650a5a0cf42b0816b06de304c0cb88e50fe205bc064811a82df0274066812d036e06f4487893f011205a400d83eb00aa19e41b2816b18260dbc0cb88e9101228644738b2d078627cc1e089ff002200544f085fd0c7e19743d383c882d70274066893f025a02240b4801b036e06e41e189f3078227fc1b081bd121e0e7c02a86790d0e0f240b5816d8d2608ca0b5c4cd008e08dc418915d0e3622b405486c70022005431f85fd13c105a60de81b7013a0334096890f00aa06e43d987af079228e4345868d143a01ac0248bca82cf1abc3b74089837a06dc04e80cd025a243c15483c900aa06e415086890465006e0db809d019a04b41cf893f035a06e420386230036180430285550ab615842af8a3114560cf450c870f0f2205c42d4876b0e7a2e443748704803706dc04e80cd025a24fc02a86790372022419b8343067627fc19e89f9032205c408b836f18261d7c5c8819711d2237c47681670bc228c4389801b0cf60f220b3c1bd036e0274066812d121e06b444e84cd0f2a0f2437e801a822f101c31186eb01b31d8c3824089837a06dc04e80cd025a243c1cf893f00aa19e431481ad037218b43d485a922d60fdc4068811165a23ac88188091432045c13780d901121a7c60985c302d608d408d868b00220f24225863f03dd022604e80cd025a06dc4f08a19037a243c1cf80550cf218b420885ff02ce1b0c1e4865d0daa05a41b7877901121ab4357875d144505a60de81b7013a0334096890f073e015433c81b90d1a1a2c1198a1d008e11a411c41678bfe01b40db809d019a04b40de890f00aa19e430d81b90c5a0ffc34d848f144612e425d844d084228c42f081710f0e1d843488a1d0092119a06cc1ad019a0e7c8b581170b5223ac3d48b2d0f9206f40db809d025a243c02a86790c3606e41ff80d9014a17fc0238049046608d434b868f06de0f243bc81550e7a022434d8786822f06f40db809d019a04b4487839f00aa19e40dc84c7099a08d41e4868b0d1e0dbc119804702e5033602a8637019903663d4869f0f9205bc05240cd8376257408b833d0ac21ec40668169037a248c0db8a0f013a06b406c8b59055213340b3818703060f3c1e5855115620c3c0088015002e297459a86570bf903660db8a0f013a01540dc862d082203641e983cf02e22ac407ac6af0c621b5206cc1bb12ba045c19e85610f62033407a8169037a248c02a8679035a06e43168411074618fc36a816d0b5203644758a97008e30a4035868b06de17143bd416d8376257408b833d0ac21ec407a8169037a248c0db8a0f013a015433c81ad03720a8414f8a97156205b434786af06de2cf40b885c50ef6131c2f48a6687471ec433c884f0e5e2d7446c868d0b520a8454b4117819a03d40b481bd124606ec4ae809d00aa19e4314840d035a21140728bd50e7618fc0f78b59106a196452e802d002a2fe2066c0f502d206f449181bb12ba06dc507809d00aa19e40d681b907ea0cdc1a1833b061e0cf4571819102e217a408b86eb0de20dbc5a785c50ab603343bd850b11d2011c024889d152e08d4266868f16b1045e0dd895d06860cf419b830f00aa18a441940f58376257402a86290db203d419b8343061e20cc19e40f58c461b640dd895d0c5203d4066851d169d03d60de892307462a5c15081690376257404e81ad022e182c302856101ea0cf4277884507ed045e0de892307462a5c02382a103762574314862d0aba2cd408b86071092004400a8a5d0cae112a08bc1bd124606ec4ae83a3152e157459a804705421b640b481b7141e027431481ad01ea2e2440384ef002a1fc452e81170f9a060c19e87b107ed0e8e36c81bd124618a4206840702da0dbc06c82a5055229745ac8835067a1b748d88ae281b301540b6836f01b21a245ac40d98b8a1ebc0b481bd124606ec4ae81b7141e027402a86790c5210340d681b901b2133419e873b108a18fc3d388b5116e2cb438d85a9079a0cdc52e830f0f9a064459a81710abe17a43f0416d8d2601520b4c09d00aa0fc41f983a702da0e8c0b483ab152e2b8c5ae868d16b212dc0de8923099a06ec4ae80550cf218a405488490e36156c2b088b5169e0cf4363863f178912de0de89230376004c4ae41ef855213340f74447899a21443d343c9836e06e44e8812d1469006e0db81b9013a186c1ff878502e218a42068739127e01540de81bb0d92196c32c802d081e0f2400a801b1249103e0db81b9131204b44f043cd802a0cfc054816d0b510f265ff8bfd0f1e2fd219ec09d067a2d6a1b7c09d036e06e4223436388220ffc113822300720a62122c24504450cf60db81b911a90c3e04e81b703722bec4fd812f13490c3601a846282fb1c940be42c18d661e4a0e2c1bd036e288c495806f157d062e36486b682eb12a423241558552) (ReplayFast.packedGroup 6 0x1e1c1d287150ec218e4348820b108205bc0f14093836e06e44b781bd12160d0c2b086290c5a1a6c2898155116a22dc40481390b022812022c62d08221ab436a402d8036027402a86790c5210340de81b7035a06e40dd802d025e16ec098890b127a284c02280e50f9a1cec41a8a050c7e024c50889350abe1ecc3d388b51012227419b85dd05d20c3a022c01b013a00b409781b7026201544ef8637013a006c0168131037606dc097893d037a242c00a82a5142618a4206873b0126037c054804500922e7c50340df836e06f44858629037624f400a86230fba1fc42c580cd8a3a282a049c4cd0996284432c8a04805b006c04e80550cf218a420681bd0372037c07280cd0e76024c07183ef120200b408a84cd099626ec32c89ae822b06f40dc8901130e00541528117014d00b60de81b91202261c00a82a5067e06dc4b7840d0c521cec31f8679035a101c036818100e2061c4d9802d13761ecc3d381ef116a22dc8818527022a07cc0df82e305fe2672016c61b037a18b40dd86590d9200b425d8be3023715142144117837a06e44808987002a0a940db896f0bbe1034314873b0c7e06b431181bb0e360d7c45a86c71376196401689af1792157c30885b50a3a26d2071c40d0c52006c072873b0c7e027402a81bd036e06e420381bb026623f44988965067e0a9400a80e312fa1964364802d12e22fd45fc855f0996045c41381f303e206fc0b480a70fba1fc408d82e505fe25aa0b4c1cf036e06e420883ff00da09b414c8968822f06e40de81b711fa132c0dd89310abe186c316871b1056029c219806d0832123425d897481c706dc0dd81b9013a006c0998931037a23f400a82a5067e015433c84cd0f4e22d445b871b0a4e02a400681f28127027400d80df081a18a4072873b0c7e015433c80930f9a045c0de81b907de24044dd80e3135d045e20686290036039439d863f013a015433c81bd036e06e40dd813311fa24c44be897101c713343d3855f002e22d4415843481bf06dc0dc8c15026625fa066c629081a039439b40938c5210340dc80cd012626f2066c01b013a18a420681b7037204cc4bf809381ca20d200dc09d00aa06f40dc801b1372241404982a10552263434483c8814b06040c48bf10231024e0db81b9003625ec0dd8937037a24144dc809d00aa10342088093019a01b40c0806f00e2266c4e4816f014a0fc41ce839b131a268408b833d0ac2037c08c8011002a005c4c491411385037e02a81b90036024c066806d036e25ec0de890500de266c03889c902de26e4052839b1342045c19e809d073a263434683c902e2037c0c48169078a19e43f687f311da2cb407186c70c86103a052c1b70372027402a801b01260334036897b037a2414037899b00e227240b781710f5a037c0c4818113720f140dd89370c5210340d6816b02e60cf4052864509e623b43f8879502321bf42ad87370dd2272a0b9c5610686214a0b7c61b0c5a10441ff86b3052e12e43488a8508c505ae0dc801b037a24140dd8013126d038e0dc841107fe1e543cb87010d3626a40ec829881bf024c02a84070c46037a070c013023103360498055080e188c06680df8e7a028a066c1b9003606ec49b81bd120a004c04981690372006c4dc81b712f60f140de890500aa18a420681ad014e1c6c06680df067a1cdc05282a7176a26845eb839b07ed037e0dc81bd003624140b480a70e36024c4dc81b712f60f140dd893700aa06b43d8834301c503360dc81bd003624140b480a70fb223b438d89b9036e25ec1e281bb126e027437e80cd067a154406f80e1030a26a44e687950e2a05c2066c0930372006c4dc81b712f60f1402a81ad014a0334071c3f7073a1a4c4c640cd8372006c4dc809d00aa1ecc34383c8814b06ec0dc801b126e0cdc19d89a91342064408b409382d206e400d89b9013a06dc4bd83c5037a241407185ff012602940b880cd02de029c3ec816b11da2c920b7c1bb037224dc0de8013120905ae07180930372006c4dc836f07421ebc0db897b078a06ec49b80550cf218a420681ad0fb61c6c8de83f70eea0d0c36c873706790336052875f036e06e404e80e30126006c1b785bd139625ec0de89050c52186c316862300da06040388caf1392033425d85530a29033600d81b9036e25ec0de890500e22724037899b013a02940b880e3012605a44dc80550cf21a6c35884090f9e0f22052c1b9036e006c4bd81bd120a02944e480cd00de0b044cd40cd803606e405289c906de038c2de89cb036e02742e082350bfe26e41d087af02d225ec1e281bb126e06f448281ad125e26a40c8833d06861ea41fb87c9101e029c0cd8011002e03844e189cd08421e92052c1b900360dbc07185bd139606dc04e85c1046a17fc4dc83a10f5e05a44bd83c5037624dc0de8905035a01c449789a903220cf41a187a90f92208c05380a50022005c02289c309ae1e9422684190921024e1b781b70372006c4bd81bd120a26e404e80550c360ffc39e836d0e861da4066817113921e1c038863718aa349c143809281c706e400d89b906de0e843d78169036e25ec1e281bb126e06f4482809d035a05ac3a18171019a272403885e7125e038c4d481910679033639e861b07fe06dc0dc809d06de006c4dc874302e21e1437e87870d360154314840d019a18dc4178c0e82d7)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3961dd8b2881c700e45e040e180762e7206fc3e70345036601e8a24819b15c43e640cb86ae15d2054c5670fed029e01e81c0814b031427c40a387b62d5204ec1e103c607dc0fa8b6081270d4c092408989aa02d2035c0bd05a901562d986130b61011619481e2805b0c8416a401b8806101484d401580da12ea009c61b036e06e41ff80550cf2027400d8015026204cc0098171011201142ff86030bb625d4016898107421de44738b2d0ede06e40de81b711fa1a6c356815512f900b60db81b9013a006c00a81330262015404480450afe180c2ff802d037624c41a181bd11fa1ec433c81ad0d2225cc349823300d6012c60e8467013621cc60883610125022620386230e7a028c1ae4045836e06e404e801302e200b400d8015026206ec09989310ac206f447e87b100aa19e430d81ad07fe01141f483c312d202a404489810ef223a444e84cd02ce25f2044c055005a1ec404e801b002a04c409981b7037606e44988561008a0fa41e0896d078625a405480a7105a0d841f681bd11fa19e40d680890fc22cb4052897302da012c11b40a5811219e40db81b90d161a5c052897c815306dc0dc80a8814b06e40de81b711fa10441ff80df0d86259434d81d906c60a4a022c1b703720274016801b002a04c40dd8133126215843d88055008a0294119839d014e02a62dc85b713021a444b940a791d619e40db81ad037218443bc8089130102960dc81bd036e23f40d680a50c22131c26689730d1e25f2052c1b703720292022c02d013a006c00a8131036e06ec0dc813312620d0c0de88fd0f6201540d6809304660114052c5b90b6e260434b8972808b02740dc81b70036005409981ad005a1ec409881bd11fa06ec4988343012608cc02a80450d262602049c39d054216a2022c02d013a006c00a8131036e06ec0dc813312620d0c2b081bd11fa1ec402a8679035a0e843bc85a911d20aa4150889d12fa08cc263868f12e5004e016809d0036005409881b7037606e40998931068615840de88fd0f62015433c81ad0e9e17741e38013130216e41d0877911d223ac44e85a9098e1334150897312fa1a3c1194013802a0f1c00d85dd0e9e00b404e8131036e06ec0dc813312620d0c0de88fd0f62015433c8629035a18b400985b712e61a2c34b897d04660aa41ce81ef0b5218fc32088f912e21e5c3ca86a10dfe11044ba842112f1004e02a809d00360054098813301120f1c2ee874f0f1a00b40db81bb037224c41a18561037a23f43d8840d035a101c1ff87bd0c2223b48d687950dfa1c0437f896d12f2024c009811901ba0112049c1b7037606e449881bd11fa18a430d854b01ba0382044c1b9037a06dc47e84c7099a25cc345897c808b0cbc3b180ca802b015431b809d00360054049812f037216d44da86290c46147200ac1bd0372006c04e8093025e240400a89bb099a0aa42ef802d07de0d0c2b087b1035a18441af8013014a029a00ac1bd0372006c04e8093025e24042ef802d07de0d0c2b087b100aa186c0db81ad07fe038c00a8987008a184444e835f11d203344c582a1015226c434580890886263c39e87410d3e05c41e787870d5e2652066c0e3037219e420684070d1a110c41e91b1133902a60de81b9120218a431682a1009602a40088017135e1974225408981c619e40dc868f0d16263c3bc8442808b006c04e8093025e06e400a8987037a240401683ef06861ec402a81b7098e130c26589b1136626bc347865d13160114150817107a60394066401580aa027400d812f01c606f40dc89010bbe00b41f783430ac21ec430d81b7035a0ffc06c84c7098626c44d9868b0886005439e87410111005609781b9037a24040d683ef0bbe038c06c84c713621a2c221868f131e00541528679019a1de40c188e50fe20462071c1b90b7216dc221868b1361036600a82a5014a18441af80a6819b06f40dc89010cf206b430384c713621a3c345898f088616a44758778812700b404e801b07de0d0c02a8629037a06dc0dc8623121625bc04989df002a038c06c84c7099a281c508868f04660e9c02386090199038e0db809313be06f4485802d0036027402a861b07fe038c26384cd0eda281c50887870d161d82071c3ef036e06f44858015054a06e44b785bb068615843d88679035a04e445b86110bb6282406f8a110c62011206fc6430f4d024e0db81bd1216027402a81b90c5a1044049893505420a7c11989ed0d1e281c26380f501b1024e00d81b7037225bc2dd81bd121600b404e83ef068615843d880550cf206b404981710bba037c50280e301ca036426384cd0986281c5088a090d1e1a2c4f28233088627b41d3877907a22b1206cc09d003606dc0dc817101ca17744b785bb005a0fbc2b087b100aa19e40d684070c462274474819701b2110a072c4070c461cf43828acc81c706dc0de890b035a18fc32e80e281bf005c26581390c21024e00d81b7037225bc2dd802d013a0fbc1a185610f620154049863101bd038e2238a1081bf06dc0dc896f037a242c31481ad0c5a104406f8a110daa011434d876d0d5e28243de861113da21d41af91ad027201cc24a85e3002210642248a0481bf10340d68411099a184409c8011163d024e0db809d00360fbc01680550cf2186c206841107fe180c2bf857d0bb617645048a0d0c62011450880930f12) (ReplayFast.packedGroup 6 0x18420183b709ce0b4c00d860884a302ac25e887d0c3a187c31184b308820a3c118802906a609422eac0010156023430784cf08ee187425985d504f6018412e8403024a0652307c0ab0002291425e4581800202ac04682870966160443e44b38c26187c2594609824200921abc0010c1105c60b883570c1b031419a45cd8b9a018a305c7a30ec105c61ab8171112d182605585c30be2023a141c2af072d05c6141817106ad181e004800f1b99170e00085c28c0b0c7c38e46038c6e18cc300c79916822ea22ffc523083d05c631b85e302e2000423280c1017a00240078dcd015642cc047828f0be2069a139c6370c660a1c0c38a7882e3120c25384a914ae18dc05e81710cc63c720b8c6370002148c87685790cde198c3358ff91aaa41dc1c4827302e117f6239863c85070a0c44b835685070d5c14180bd001e179e0cb84830c7a3a6c069836f8a460dba141c0010bce11942308631001e3b8c33486651d923bac2ce82828bd30a1c11245e7895218c42f1c00f0bc33b8c2efc6631dc9177683985d78cc641e22e7c52321ea2dca141c0c1017a0004141435786ae171a141c38922220a0c11381a700ba023a2e3c0c51f0d0d5e1ab8f8284e7083c1c49111175e09ca2e1c0ab216616fc047435786ae18dc31980c1017a00047c48f031f16148c2e1886310fe13b42bc8465095217163318f8c8b873c0c29180010b76107c21784831bbe119485980ab011e17c42dfc3e3034d0d5e7c180bd0b7e3c0c31e8bf308e6148c1ab45bf8c623e2c2df85c18cd23d8a2dfc6311f16198c3328f8d1f260e2407145bd96d229520c8c00103220e2488882ed0dde0b34113871916a600622ddc523083916e614085130622078a1b1d0a906c515ce73f8247801e39d202fd18300be17341864121824204942b98028847b091c5f64191871244441698191047a0f7414c45498c2618742a445b380c201942ea91828b6315245f085f308c908f611e82268b5317b458a42b1971608040ef81e101520ac22aac0010aa9162e01a81f10732125c2304581899e11da2bfc37f05b20f7411443b586e60ed4113457d893e07c22bdc061116601a22bac43f0055157e1a8873a80cf11cc0338ab88abb06e40de80608ab70c440ee45598ac614722aac2fb059e2e3c11383b505fd019e2f6874500ce187c25d4551876a0eb404d453b8b9a01a2296c0c505f5149e1ee80188a3700d4231876108e2294228ccb8510851456113851509ce11dc0344515844e139c03484db00c1144e00083e70502061c0f1822907aa0e5a0f8c46d03e1142e0f188bb03bd0eae01a846d08c213541d544b7806a13d4298846308e212da279c439004d13be1ea83d703c5139e1d89182899b1d5426643b38d3201a41d985d689af14bc5bd84f8899b0ecc38244cb8a52210a261c4c31d2e19bc74244c786ce0b1a261c66d0cea3a1a25bc035093311945db8982892b0c5456081e089230a2c0f183e10d79123e1cb8317088511a630986150a39119e30f86250a39111e3cc8758888707f40f044358d6a1a1c3ac44338be2069220ac6310c2a1e7c207c72115261c5a204c34902490fce27c83f309f90fde091895083570f8c0d543f589361b2c35c42b188420ac4210866109a61ac436943f38b8e14721f8cbdd07df001c61643ed806a0f2a1f5c033041d0fa61f2878685630ac433043e785022a7a12ccb170249094612c8251072d019e2f6874500ce135425d41ff902a08940ef81e303fe2d3451f43cd818a0f321e9c35b0dc108e63cc823887a31e6438c43cf8502077a1e0c03508ca2edc1e0819a879b0c7c16a43cb8942119459c846087930ca43cc910f03c21c6429b865506aa1cea035c31d00d50f1e3cc819a878b031416a43c3806a068c2d08465176e0f062fc84ba8757212c03243a787121b821d2c7230dc50e8e2e385cf08c50e760f4839c873f15b439a439d8612075453d8842873700d424c846d08c10dbe2bc90ec86cb31dc1b1ccdb06c3107c1afc48314d211921aec38914910d5e01a830d08c215e424184e6868708ac598433f8b42247c4c28464867b171c1cc433b8e46250a19bc033221e083c5ab8942861f10fc214414985be0522174c38710b50b8e28d861d0a310b461c68762854f0a9c16442c1a186201437286e30eca1c8c3ad871906b60c041614189a2220e24142818905a50aa61318b20854f075c152c35b05a10a863cc81a2853f11cc3708ab91512034c125917b07ae05641c986b107661a620cdc0d3033509be3708ab91512092c3588b92847300d4107863d033615e42c984eb0466220c1ad838310520b241cb83010e661c620cdc0350336118a11bc35b157508d635987208467026c37088ee841f091c540420d8a4607ce1b58587107507c6238839883df105437141c186d6161c85f41ad891211920d1c0350b42247c069819b88e2294a0cbcab90c79064601a81870452026c1698285048e06220c2c79907121d6c04d86e1030906261898396830f08f413a8224830b1d8c2e58886830707e4591417384862be20b8c039176505be37a8a5082db1b1440a416b83f22dc20b4c041165d019e0198066829b05340f14167868e2e020a2c0010289055613888a482a7083c205820c82732aa442e41278072285a08cc0bd024d045e0db8152822b137432840f585021af2016c0bd0059)) (q (ReplayFast.packedGroup 6 0x1574112851304c60d7c40f86910d4219947e681d703a60c0c0f2869f205d1a867ea81d703a60c0c0f290370d3f0b3c0e64691814e0e240634185853e3fe4337907082b305640ff86590832061412e84730d21065e0078f8c830b06140cb86370d2319fc00785c4830b003c7c48f8d0c6612345f985ce82b307fc27184190002061400d857304ba031c254846502b2169c07184730d223fe43399076830b07fc0c28659801e3c0a0c2c1ff030a19640cb86370d2219fa32cc6590d2319a40c8c00f1ec506160ff8185032e18dc0c8867f801e3e2a0c8c1ff030a065c1af881f00da000433f869119aa3dcc15485130cca3e4c0c891110d3e3e42348c00f03fd19fe40f84e3057e003c06382a90cca0c0c7c981d704c629ba0c2c1850cb3003c0b8418586be232440f852300da000433f86650d2219643508505001e236c7b98f93090606145218f908d4342048199111030a098c4af907e8cb3073c00086d90c661964816906f03224444836869f84c6257a348c00f06063e2443b86331f1d19fe00782a88cb335443198d5a855333542898f58853f198c14f41ff83fe18e477181ff09c619a433282a88c9b18fc5a186010f1a1c1c7ff42a980023b247758243014e0edc06341ff855207fc74d81970c6e178214fc6691ff509be137829e86df0d9440f41978c7e17f41b781968b63443c1e885670b61179e18089c48b7307a432c45138a260a04222c1e3068e077a154c1ff0c7e138c00085e71d363aac63786371dc60d7c40f86690cca3b247758445018e44442dc82a8888b31bc31f844514de0aa61548eba86bf148c0008c7719b60d7c2ff4445873600040c3916f174a144c140864d094a0fec5378785113107fe33f81ff0832111436c80611d561a3e0048dcc888b07fc20c825d08da11cc2b980010d1e18cc30c85dd0cd212a47fe844508c91a3e83590670cc641a433484a904e63fda344c2b90b8507fe0ff867f8c6a3b820ffc67f03fe1a221b1ca8710720d8c41f42378db21e641e385790b2613b41198237110507fe31886d900023a6c7718eab18de198c77281ff1daa030475181810cd219947648eeb222216e40c282631d763ba44af8a59135507fe3188ee30cc63b943478ebb18de18c477180010cd23b2414081fe8d1f148c0a48303107242a47d590a30bfe03b403a81d68d1719a476446898cfe1b640cb85fd09060c342bc89e91d3d0d863f38fab10c621ec1b0467f9dce19ee3198ee08cc30e245b54413863e104a32fc4830b9d196e3cc86b686df120c1b7830c8cb30c0c0ea46518f3213140cd464d8a260a04321c31703c5190619383368c23219c44183608c1f29bc1c686b30ec5175609385cd84fe2a2c40c44cf9e0219a478344558a464662222c0e3050e238c04a425d8ae6000423084830952065422286330c6e133c22a825d123e00246ff86651c0d09766fe905b20be097482e44cf8002118425484ce8b87077c0f18347042511160ca8573003601842e180091f1e00042e18f7308c212a42e6805f05f602147c380c3123e18f433c8a8902e211147558f311f260bf421782e106d62b822e6c63f1f1a198c0b845c380021184254805f010a38042e180010c7a2a242e645c3800218c42e18e008b9b19ac3378df3123e37ba2e1c6630cd6384448f8e14832b15cc00084610952065431b84550c0e133a2c0c0091bfd133e7c684a78cc63e2a22ac0ab00bd06562b980610329097621781ed0c9a106a0cac30d0af2000423084830952181c0ca841b10c621fc5f984ea832b17146ef842f02e33e243188f8a828f0c1c5c340ef8652078202fc00101de019403183bb00bd018600d800100c2030c05d8573015603bc23985fd032a06ec0a384650906129c25481f10ad205c444b8f970cc63e620b8c2e302e209740078ef50cc63bda12ecfa70cc63ea20b8c5e317e60bec12e81711f1d09762e78e9882e33dcc78182e10a462ba20a3c00108aa054404740ef80020c340a3806280c3006c2b980010156018407785fd018e06540dd817108ca129c5dd81f082e311541ab40ef800202ac03085fd032a06ec077811f011e129c0f840618156000418685cd10f9006e2b980610036275c4ec401b82e2030405e8251003618cc31b825c80c302f4060857302e2018412884bd8c0e2762259c00f00123742147c569024509462e186130c2e185443e8251088218c423b425181560942030c171018202f40628061096618cc31b825d051e11d600484748967018400d828f0012031423ac00f1ba50ede1c48226851f031488980071bc5006e5f78171018202f400d828e80c3120c0b880c1017a018423a863717de006c1db447580c2120c0b880c1017a11d4319825d076f00246ea800f076d11d6030848302e2030405e8bef051e002423a8dd90cce375a23ac475076f371c1db8dd088eb11d41db86671bb90ede29183b688eb383428285ce80c305c406080bd00c218cc31b825d13b10ede2c290ec84bb000405583b708ea02342fd81a707f20ff412e85b288eb02ac30784cf08ee18742598441051a09ec1188a0300510ede00085810bf6069c1ec808b045101865f7806117de05c406080bd051e0edc0038eb30cce3aba1dbcde10cce3792147c5810baa18f2128c2310127024c014406193b2006e3188171018202f400080ab011a094434a84750b66) (ReplayFast.packedGroup 6 0x1a4211cc06901863a8c05f8e9b0302014c2878eab07663b8c0a2841b0606052433288391dd63eac15082388a1f3b9c0078f8e8837247415443c983020c0c03b911b03ad02160008243044a09bc0618b6b09ce440415786bb0c6a031406d80ab010a11942d08393080615441e3c211039908de29480ec828b031405f80c30a260a0411b83ff081a078c150832e80d300540a2905d00d2198c82f4069802a35342898001028a0eac1218225050e3f2431a8187073645bc1318b6b06b609bc35d905d00a60f1c27380690af60f248158373059e0f041cb43c988324354332830520ca418c3288ba8878f00040ac866520c9051631884731572034c12586e1151205142f689e504de2e4c2d64173a2020abc1218001053215ec0b98b650aa20be21e0c20503990ece000863108e62ae412586e1151227941d940538c76014c06283ab802a0d5e19a8f868263169c232405380a604c431d8f8d0c6e129a098c0530c6e178a029c63b0002014c2b984a908ca04c41d58357002a18ec7c343ab802a18ec09880c31f0d0d5e05f835713b108ce0048df4826318ec0298573000208cc09840538756014c31b863b0b823e2a1d5c0530261095e0078ed4826318dc007913280a718ec09880531ee618dc31d801500023e1c79882a919aa3e2c05f8f0303020c0c33282571f25014e007805286df147c27b4053826201b431b863b002a00040298ea918ca3acc7588513017e3a9474c8b830606199475c8257923e16842328483094a27140f8851f0a1e13da029c131073618dc3198001030e005476f867b1dc63b547518c6f017e144c74d8ebb03020c0c2dc881f0d221fa4029823981da14a477442378002144c14083e707fe095a098c015018604c431d8195801e3e1a0acc5a708ca04ce2d3860e8263030c76f401582b202ec05e80150c7218ec0ca81311dc63d2c81790731ff214141708367217e0704163857920ee20fc66d8c05030a0f1c83a4131832a0a7c0ca8159017a04c43348fe2826306540ac84e3002a18ec17186350c7202ec34582370a0a0b8411c8665026242fc16386690af220fc80083c719b630147ff413180020d6c1b38ff7200204c42bc84eb0f8221e43b287f50eb623743cc8ffe82630d6c23284630a36066c3b084a915d62d9c3d183bf026604c44bb42398cd23cf211bc6691ff9065600a863b0c72056405e80bb083200041218b6b044a0d6c13783ab09ce440403481950c323b8c7a5902f0a0a0b8411c90bf0af211940cd80850bf21acc25d419582b202f40ca823704e7198c8184237832a000400a824302b202ec5b5826f09ce4404112835b0c7618e42f082370832141417090bf03fe15e42328085078108de31d85d6832b000400a8243044a056405d8b6b04de139c88082af07561aec2ae8635017a1064143857b032a199481b820f072e047410281cd00560d1422086150aca08da0cac1590176000400a8b6b048609bc273822522020abc143857b017a017c2ae851300d218e431a83ab167e098c1ad86bb09c618ec1718665032a141417090bf058e15e441c883708ca42a43fa8483094a106c20f86e303e210b428f8723023e15da137c00108e214ec18641958002090c2ae8fd1210243541078305072e41fc08e820517520cdc2528b7c80bf18e40008243044a18d41cd8b3f050e1574289818704c62dac1ad86bb0c763b5475d90d50cca0c041828eeb1dd2083c1e88ba9078e0cdc2d98397019612942c980b7040a2df200ac41900be065413980151f15065602f82730b89036e00085d480bf017c0ac80bd0176036c0ca82731f162fcc7988f731f1e034c170857904de42fc1b38f62847311cc30c90770a0a07020cac2730b8209cc0ac80bd01b62fcc3328f931f1e3dcc66a867900be00040c382a9032a08e443b83051f210d8e25480e3050e11943ab86bc81b7017c31b867f04e617040ac80bd04e63dcc66a839b00be00040c382a90cca3e4c0ca836f01b60f241b18f9087930e6c31b86330002061c8b781590c021e6424184a50d6e43b41428579066e118c29b81f086df18dc31988db09d2120c43d8b430c06230c3c689611f21065666a851f0a4206547c84273801e017a119c39b095209ca0cac641221d017e20c823306de3b8c00ac4731572034c0ca805f09aa17b400a436f8466177a11bcb13021108ce0ac836f1dce3aac05e8ed501763a8c20c82331dc611cc55c80d3032a017c2418579012e09bc8778ec91dd20d9c86288390ce61f4477580790792099475d423382b202f476a8ee705be31bc00086690cca3b2477581870a263aec1198ee90a420d8a119c3c70f3208dc2c982330a3e0e0c19b436f9d5618dc2f08159017a3b5431b8ee30cd23b2433d863318de00041cd81870a263aec0f4869100a63ba4290830506de0752029d16f0c021e6424186b704c60a14590833700a6207a348c6651dd5074e8008f5106ce40da0acc1590c72074c0c2815903a6138c000824316d61a4432fc6390c9b07fc838866b20ed07fe331866520f9074e0ac863903a63c740ff86691e1d07fe31c8f1d09c600041218b6b0d22199479241d38736056431d86350c7207fc29181d306be23243268ff920ce41cc339850520ee173c2418b430c021e3438390748c9b148c33486651fee3ff480085050cbe19320e9c1590c72138c000824316d6))) (q (q (ReplayFast.packedGroup 6 0x180e0008227044a0d6c13190c5219a2c822ffcf1b01763d1a2fec0150bbf199c76e45d79e1e02fc7fa45d59d3602fc76f45d3a0ba030c7a54145828a3fe22e2cee30c6e3b9a2e0cee30c623b822ddc12b018d114e29183030292219c44185ff08a613b22dcc6670a37003c28d45b18cc640322bbc66320a5146e00a8edc8a1f21a444444c7898e18e431b8f6e898f3dac31d901a86df199477942a19c5e18e472a41739e6218e47a540798c763cc200ac079018a00541aa8173002a0a8407883658c72143a150c079002a00041b286390c7611b428d82a105c219941e4891f0b4211945db848309020e8c2e984f70ec2147c1ad841f0e8e0b1a150c01500f20d9405f84c70c7211b40008ec90aee0c0c150866518ee0f2448f85a108ca2edc2418481083e0e8c1b745779d76068c2ef451b9cb2002c7734149a1fa20a40a444b79f1618dc7c74079802a01e420dc41b1ca508de0c082368837002c76f43b3801e38921b1d05d0c6e41821b0c5fb034d0216781863b1e4101e600a8079010a02f4263435f8f321d8a042c01509c602141aace4700163b5203cc01500f218e40c4c0f102b3003428d407980f2106c1aa8079802a05cc03c863901e314ec717407982e605641d9801500020d7c40f8361001601e4078846d18de17841b186651dd644441db826304ea072c120895f03123ba203cc0011d4e3acc33186651d6a3ae403c911107120edc752826317ee075c1da8a7486c73aec0d185e086c30d7c464881f0a4600540008e5906c239547108e3d182e198c33285051cae0f242e781a322220edc2418e3b04ea072c1208a430312396a1b0c0151c5d056627180850aee056431c8f7282b303742718085000205647f1902f0cca40dc25b80c682b3148c06e84e3010a005420c80011ec23de433186651ef63e0403c836302b23d5c73e8f2f03020d8407689ab060216c47bf4577801a138c04280151c8d15460068e46876718ec1d9853b801a0aca1d9c63b076514de717851b801e3882042c08506ca18e41aa8639083719a420d450f8cd211b21aac0150cd23952160c5bb21d62dca042c0850c6a0d92159c00b1d55021604280f181e203ce0058ec881e3005471e408586ca18ec31c80850566005423684c7058200140058dcd0cca0f242f08ee71dc2005400083630a1e0d5477480f30f3203fc07883190e2e1cec31285710c02009c01582b901110d5629083551085143e180830501e63ba2160c2b3002a131c71080070cca370c1e48537002a3964170850500020d8c28788770a3e14841608e5a8a1f0c0418280f31cb502161b280150a1e14ec002800b1b9a021475d81f900da055428d453b8c7211b471d81a30a6f198c72b451b830603c40f0450f8a1e0d920d1c0010345143e31c82bf002a0004063846d096e19941e444c79c52002c74d44b78c7618e42d380a7071a118c120860a88db395420dc00b1dc50f2672e800b1dd50f0e716800b1d4d0d961d9800b02e63aaa1aac365119103ce88783d101e614dc39d840b06aa00941a0802a80f3000403c43b3802a05cc71742c18f32250c88782c10e460c0440e86e3114205221d2c7f507490eae39080cb16ce0422159c35f054f0c0c150c81f107e052206dcf5901b639fa137c2b722dd08d60b8863920cd068e140912d044905ce006800f002a38820a4c001054d051631b8ffc810b39d406d8eba80f30a041f3822503be0acc130405f829243342dc4053a19a0b1200ac01500be014c0348079018a3f8c31c80c50cd240ba03cc01500a601a402f81451fe901a61ab80c50471014e02f8053010a05cc06180bf034601e431c8635046a09bc1b3913105c20b1c41c88c30cd219cc0c28f1d20ee0a84034907484df18e43348f4a846b19a48334079834605cc05f80c3010a0afc02f8053000214b41188367046a18fc31e85fd00f2034c48f806d08660bf412e800f05c23c0c0c089f484bb19cc7754235846a003c3348170846b3b84318913084633cc40078ea283470214029850f0c7219a48394173810a00541d581458c7219a482e409782761ffc41f408580be014c00a841900023ff46898ff5017e3c3c764800f000e3d8c6f686390c6a3fe47fb86652002068c48f85a108e211b42328483231e02147ff84b7054213dc1e1856b0ade08c2042c7250a520c1c5634079883217f412e407785c2131a034c52910c9018629483071389017e029800100d2030c05f80c500c2090c5b580850aba089435d826f06b6139c131910102e6025c0a2805f1e863c5c7448fc3030201dc3ea87d30ffa206c09d81d712be15e4180903508ca12dc11a405f80d2018404280530002090c11286bb018a09bc0618b6b09ce05cc0a29101012e098c1ad83b3017e017c03c8e7b1d263a04170841a80f302fc061800107920b8416388390fa2146c03b80790302120c78e84650cca1684792451b9dfe3ce420dc30321a10f267a78f2107923f4202fc06100a601a404280010486089435d80c504de030c5b584e702e60ecc02f8ee280c301a406280610473095c7b9406180a6106411c8061097908e6029806901860ecc20c806d0472003c7c5841b078619947c9441b80d2030c11c800f1e6202fc781818107663e2c029850f05c20aa41818665058a3e4c41c82a11f5608dc7c8423980da014c03480c30766106477182390786) (ReplayFast.packedGroup 6 0x150e3cc85430ec61a943ad4767829e22343b3877985761b5a3bac7bb1131190e13f81270c861dd223fc041050e12a411286b908fe0adc26c45cd824e17323bbc6330c620ac22e6c0390b991dd65e9827f0512298a04bc1810606025a06dc03b01b51dce7cc866d1f291c2e5c2870a85130c9414481e28ee306bc0d980e68edf1484274406780ce034a3b6c76d210a19d4802476d8ce619c480142d185a229ba1bcc24906f2089a3b5c2b9016d1da62fa873e8ecf12bc1b8828d0cc2109c2b283f508951d7633a866d1e251d5633a86711e29186630c82268e932bb434e8aee8cff19fc364814e8da71d843698758887b10f421246b18d62402a351c1810d451d1e08780ea8e8716ac00943f781ba004408783f68e831d04803867120291d063398675210d1ce60c0813a8e6f19cc33790948e67404c335900c8e631cbc19c901e8e5f19cc33a908c8e5b02ec011472b9d8a19c475f41c185c20702394c7290ce219ac79447299e5619b479647278cde19d4794471f8f121d6238dc5f50f0d1c4e194831f018d1c3e09580dd0e1d1c4640f85791101146e28d87168e1f0afc06347058502053237fc4af17151bd61b48f3a8db70f6c3c4414f895e0a3435c40fd81fa053a022c3510fc5008e01180450db61ed42fd8b128ddf0e8c27b46eb8a8a14f406346e7906e1fd446e46dd85ca237236dc7b50046022c02246d387061e22363c5450e391b165a5875a80470ca42a28023023503f6257828706e203f4448402383c2008c08446c388da090c30c8b6a8c1b2a2430686e08d6319bc84445b9968618042fa854a829f053c2dc45b18cce16c2357c53d221d1ab629e842a895b12b424e83988d4f10ac5de849f180117de2fb808e8d4b172c2d54097812e0b22350c66d0cea40622a1c543095610aa34fc5a708c51a463cc84350eb212ac24d87810731123e138848e85a32d2c2d382d0891f09f424746898dea1d6a0afc00101b5037e06f815e85630ac4187467f86e212bc146885d111a198434487ca8cc30dc4257828d10ba22343e58021084d053e0718287095e053c4484651890601ea30cc2250c1b0d6c4b1460b99b623222d8c6690b6115f6232857d08c514ce299843d085117f633486631d9d03863fd84ea81b7038406d45cf860642ea2e3c26521a916e600084af01c60dc4143809507b22f420d6c0010359146e38e83e1159d0ace21d8533085106b61d18bfa81b729c42518427035a10aa00dc0e502bd005606d801b0c72005415982519e3a02f481742359daa02f474d4015803618e400a8251046a031482685138cce4172195c667205d0b0676a80c51dbd094606e801b0c7618e40df8015083208d406082b320e6171477181710a0a173c1608483090e10bc7478dff04a211b2159c667046a17f400a801b0002002c3328e510cd241643308ff2846b006c31c80db002a40bc33390288037006c11a82b3017a3c0a00dc2350036171c159c2350a25006e11a85b901b6005420c8f73018217140b9858513d2121c00d82b3054108d6195851b0c1a08d228dc00f0a36106430580c11d4616144f4848700360034710460b81b63b52301c50509d516e633385b9002a3e12014c2bd057600a2289c0db1ee50d2e1a5873a834f0f640d3432b846a02f4154c00f1d3508d606d82568347003c76e4149a05203047a340db802a144c11a85c5055218e430582a9046a18e406d905d017e3c7431d90730a2605c400a85c5057e19b4338907120ee068c1958fcd20ea0c0c39285290292232c38542a981b6144c2658513046a00542e28485002a144c11a85c5096e3e2c75582e10cda3e34301835b058e20e485180f115120aa41318b9a8c071b840784235846a005430180bf0c1f199c78d460381b60054333904c89973e1c05f8f02846b005426586670469132e33384cb002a15da265c6670c0618d40d1860f01ba19e406d82bf002a41348278fc7060619940a4905911960cac2659056865718ec00a84190002068c3cc86190c8213d44a1910f06960cac1428383045119063b1875906f61e2a30cc6350c26187c5a18b5f115e12d2307c6030c76005433390548c07005428986671f09114e31c8ff881b7005428984530b8a036c30186390c1719d47fc4603802a144c22985c501b6121633a8f6288a7199c06d8015046b19a47f9411d8a0a3b7206dc513002a047406d81710002171411a86390c763c7483980bb1dc605cc28282e10b0a13ac0e087c1217e19b443c90770eca0d6c83887f50eb62dac00588dd0f32396a11acf8b096e083c31b858517e63aac17090bf06b6002c3708e2e81b7144c08e80150b8a114c301858513d2121c242860b01b505c60b886350469180e289811d02e600542e284530cda19c4301860b8c723f340d190708c073d647c68a951f25171682885158c723e1208ec6670239083e78180bb1e6104762898015023a18d47c2411d802a144c2e285ff0cf210640008f1b1f0a3b7433290590cc6414c08e8e8d050e089412182058016394208ecd4902560004036800b000e39446fd820f0486061c28a86bb0b66187430f8397088204741028bc68b8b199c28980151f0a3b7431d905517463f1c33181a320a5144e0078513002a3b2433a8edc8a2716e428986311dc5144e2dc85c5002a3b8c76e8ee118de0034710866d04963b9430185131d75)) (q (ReplayFast.packedGroup 6 0x46400f85171819011e2068411008d005e00b8804808f18d41e3401780e202f408c8049008e004c314861b036e101c31183ff0376012c082810306020b2c096803f006a0e540f3845d05ca084400b86330c62147452984fb0f1212842a3401787fe117428f8411052201cc0f6801707e101ce314862d0842112200bc411080e096c2068209037a005c6768d0117ce334467e8c0d045e1fec04c8910802f120c00b84a104be01cc0ea881f18ee107c68b86691ad1005e208840d041206f40dd81eb0fee01cc5238913002e2502108c40d080e104431a821116fd0b9602381e708ba01c40db81bb017a041431481bd0c5a0bdc01284210cae1102105c80d18e5079e0968071037600d408c840d037a10445cf81e7004a082c31686230c72120212fcbd9001a2f920f5c2e5101d079e0968457008e01c405e803500962e7c0db81bb020a079c31b862d0c4612020f3c6290c3618b4311851d089613ec2138546825b42b4038407383ce07ac66f4071808e004c0db81b9080e0ffc1c7832d101101260238013037a06dc0dc840708220ffc01d808d011e12a4149811910122e32023c1bd036e10441ff804d02322014023803b011a1fcc0474047809a201402485530b4202f42d183ff080e0e5416c830100e6011c12f812d07de01c2096c049009a02f4023825f100a154c2d085a307fe101c1ca82d9060201cc0968003006a208c496881f18ee107433486731b5a2ffc318842f1b4104b6023825f009a012440285530b4202f42d183ff080e0e5416c8301003e01ca023c04d0092046440285a10b460ffc2038395149210441488c37025a2f9c85681bd037600d422c845b004a3034675804684bf01340db80bd03760802039c0731a2d01260dd81b7009a02f4100804880e719cc6b84049809a06ec0db80bd009201be18081028093013405e804b009a201405e917b04be013405e841107fe04641488805009230dc60689fd017a011c22c800280931c4402680bd08220ffc08c8291100a15e4001845908b601246238c3b09da21ec85188c30e1a1e340eb82670d7a3142024c04718421d0c6084047837a06dc0dc80490f8e01bc5418047132d01be037807314351c4602681191b2634ac6848c590e2224b23a1c7c31259145e0058c688403147c0824071803e2f72026cd310c5a18a4026855300e2110417b87aa80eb001c637407180ea18d40384075809a02fc15f840d037a06dc1ff81bb02060094082820100e9100610f828114a90cb620383ff007e01041c7412f903a2f7a096c00718d101d62a0832c80e31d0c5f5404d904a31bc0268d4d1ab602ec0db81bb02061004082404d857e101c20682f90c4618a428b8d4d037206ec0268cc905c214144cf80c912a101366a6804d05c2356a026c2bf080e103417c86230c52145c02685051ab501360db81b9133e27dc097812d217d007e0de81bb004a009c0f2842d003d012e0db81bb102101260de81b7100e0124025804d121201d448a404b837a06dc0dc88ff00ea23f2024c1b70372012c038804912cd201e4138049100d209e0de81b912320134481482390462fa2412c63b1005208e0028c10903b002c5ec48118642040a407c2651a4520360058c1a901302ec0ae4807836e06e44cc806f12e920164028d490cce19d468f425f9006101c208825e900b18e440147ab98de001c5f5474d8c761cea172c40d080e10441ff826904da33ba0e2c1bd036e1eac0e241ed98de2fac66a8629081a06e42038623082206ec31b86311ab6147417f82131aa20b940f6874c900733540078c6e8e87002466a421d8c36188c10e803d0e851ff60028c0288ef18b43118b1d08ed1fee0f681eb19a11fde5f4866f17e91fce25482928fe3063c01547ed83ee07823f1c56902491f862f781988fbf066435085630be6153a3eec31f0fb11bee37d878b0b1e174435047db8ada13e23ecc1e1055a078a13bc1fb04ee077a3e7c27903be0aec35c47cd8f1213942fa8198869f0d3c1e245698ad215bc27c455f8ace157a3e5c5630ba20e623e4c3df020e06923e2c2cb15e51f0600a80028f7b05040bc47b9889e35f2103c639040d0a0e1ee8282856b0ad412d45078a0e05fe30f817e8c8f06a4270c61309cd0af627082bc8a23144427d4527868a0edc2939110876b230c85190a90a420c143238a72838314140e0423d80660ed411e47b785162dd23d9c03901fa000a3d4c30311451a9614286a48b131ea42c485850b0e41622c4d0650b1241323d4cf511e92160c7a347a78f4e3cdc79a85831e651e9e46285890b0e3e6a3d2c04106fe45323d1c04116c51a8606284fa87470e8c3504797818a1e5a3d0c3210e411e5e2a083210215125605e84948f2b42c46038a488e6f149489780ec8a9715342a58565084d1cd600091108e5f09041134361811a0d8404841db863a076a15ec2bd01691ac61bf83890f091a9e2b887348d43158c24c458b9ff609b47da43e385560f8a168c2d1026100c6018858a8b2b1a9c552457d806a15f2205c5950d6101e603c8f4e82d7102c0b5469f8cd21cba321c6690e6d165633386a0830f00cc0c34379807e1a7a098c03f026104e601e8378824f049c09c43e382c60f8c14c458b8b16167c2be458b8afa16542c5401d90322f4c00e864307aa22ea3c9c6bd0f232d7c35b477b86b60382352c275072d) (q (ReplayFast.packedGroup 6 0xf561ea87c48c5f0dcc397462d895e109a172c0c305c9133605f845a856f172c266405d817a017208bc127022d045615b81148c571c742fa87188043137c010876a8c53107438f46279f8e186c7f94623860e3f4a30dc001049d18168c28ee08be303dc15786bb053117b62f985f50d79179600780f08bb7134c35e426784ce3a422e4c56509be0362133c2671d050e562ed83948b6f1e0c3ad4395872a16dc49345bf801a395a2dec5f50db50f363b085ef0eb508261e6831f0411153e2f5854f0c3a16ba192c01704b60d7218bc325062e0262176c2ed05e2026228dc5a5161e217c1c58a8e87df010429e82110a360fbc2c686ee87df14f424f83ef085116c61c6835e8b5b0e0c04c404b850e00e4112804b01210d8601780ab06c116a61c4911100020b5a047c08f0b7e02422cac109020e02ec0d4459386fa1d6a2bec6e9073d0e661cc8ffc895702fc18e820905a902a64a186370152443a1ebc3c5041306ac85840a98c6202a43ed8a9283571f640f18b8f07ad019601d820880c7018c4238064811717ec04581aa87db12ac1f6456f8a422b1c20f88db0dbe2bda2aec3070aa706042a3c84301da1fac46545178cea199c6f844e59bc219b46f3428b851622641f081e286530ca4887437583ee0c5c0ee42f383c6006456f42ad855a447c6e642ad8016001c6e141f5866607d404c42939bfa001c76f40198a4e0f94179801904f202641eb83af052607640e6429380320bcc1f2852704f2026431c83d706ee0dd43598281078a18d416a800101460ce200cc3e50a4e00643c3871b0e96185430286350e99006617983e5052600643a982ad0fba078416581cc85e70f9429384e50032151c17782f30132154c16c831f0a2e1d2a2a9c2cd0fb1151e16982d703b22c1a272c3e50a4e09e404c82ef0a8e29fc16981d9160e079c272454787ca149c13c809905de1acc16982d703b21eec583842b03ce151a079c0f31c79151e16b8015037913963598a490f3229fc437879b002a152c21581bd9c9e002c76d401987ca149c1558099077a06f40f382a300320b4c18f84e50ec21d2a149c37707120264149852786221fb228bc6390b7913ee312915689df0c1c39b44d98be22c4a185c03b0615132629e807287b714f41f9429787ca0a5a11dc23b01320f6c1f28228898b00d410444c185c21b9c54344ad8fc615bc204834e8147118423284d90b921ad4051879f0eae16b224cc389091f0b5c24782d8892713140324175894205d2247c345102a026c5a6801885970b2c52a44898082082223cc671204511de1ad8b6c85cb168c17284fc88b714fc039445985021dd44f142e58b4600fc17284fa80e701cc27e44578b4213ea224c2cb0d1111060cc82e50d41055e05e815702021e5a174c03d2302096c17442bb85760d1c04c442f8dda1a9a14bc7870f120a5c14c83eb049910761c0876307c20b62208c2af016910362f684b888170f943c244078bca130444e43ff8be206a2025c4db00950f5e1d683d701310fc636486b4828f051c55643ef8ae2134406c43ed893603621e5c00f1da10f1e3e481a887472fcc7c343999fea14147644397a0ba41cc2828ee2872b12fc227849280a30144012410b92be060488e4049820a042c2b7804882af1e5c2a0805d02ae06621c2c1d714b203b20fec1fb03fa02621a4c3491b8a00cc6df4349805e00e46e0433f89f216a427e43398d3e0ce4398866720250cf626884dd17510cde1cd859301b10a0e16c82d509de0eb404c401380260a0a196c0130d490bde00987ca85cb004c1d142918026126212fc0130f45096e00985268063004c018424f80261c12126c013091d08be00984ac835b004c0d6421d80261a42108c0130b29082e009857c8413004c19f41f1802607c2100c013066d07b600983ec83d7004c1e5409d802602720f3c013049907160098b62837b004c12741bb802612220dcc013176106de0098a6282d3004c0b4418d802628fa0bac01316750536009814c8033004c00c412f802618ba096c0130c5504a600983848233004c31340d980260e6204cc013072d01d655382d680e7004c21585ed177a13e426b833c80e32324453872500e21a74325864903ca10b40f084290602147c42140718e4a232445387070e12147c180842903c210b40c6406fa3020e2c18084c880bb0c8416c4057807605d2025c05d178501261a48128808f16c42054013808e18b4311804908f201bc2ae8013005e012c6204049837a06e40388057009101c60248d13008e11cc3348d54809731bc03681bd036e06e420883ff0376001c0078beb19aa440450f8d13052233cc1328969019224e2009c013037a06e48b3855d197600bc025406f88ee201202bd1011005011e0de81b900de011c02b8c1680df01240de81b900c600cc402404d80762dda025c1811881012660b8047801631ba009c0131925007e1c482d8802f0e248584013802e004c3fe80070027007c00980170092011c12f40499836003466c4017809a02f40b08016808f013408c840d037a10440dd82f717320092009c04d017a046400b80d90c3606f40db81b90c4606ec880820b0aa604140818193000616ac01c821d00260e24165821f008e0bdc62085890842071200fc04d017a06dc0dd806f00ea013405e81b70376080402680bd002e000c019812f009a) (ReplayFast.packedGroup 6 0x33608781391d760c140848ee50002033476f86190bc219b433586951dba247c77540cd82123b94066816d8cc61702066c109021e178431c8637019904e60848ee50dfa04e4764816d1d4619ac77582d102f505b609c8ec902123b94087816d0baa178433186390c6e1704066ceab1dce0b7c066416d8256005476d81391d92173473a8001029a098c13e81091dca043c15f86fd01ba0c1c35180c710722ab41ad836b1dd605b40bdc66d1db904e6084866f1dc9042600a8edb000207ac76e810f0cea199c7648ee30b82186c31c86371d763aac0848ee6821f005476d8001058208d4292810f1dca07ac76e86750cce3b2477185c10c3618e431b8ebb1d560e74773410f9daa1bf400a8edb00021a6c337866d0cd63b2476e8eeb0712444409f86c51dca19bc2f08ec90d260eda066c0cd1d76042618281e9021d033636c81bf0c7e18f415f82fb002a3b6c000814d0c3617340418b191dca39d47748725019a1a9c578810916961a7457a4109802a3b6c09f8ae709163b72066c6d9037e18fc31e861b1dca000400a8edb029a09f413884290cd63bac54880990c0e110c0fe87f08107068400a8edb057e000431c86371d563b9c041842902361bac74d813900be3aec0a6824d0c0d020e31b86391d56138c0d080151db60afc00080831d76192c0a680c70272093434740839dce005476d805f03d23a6c3da854509a2043c18086c70e4215c439d80cd019617e422583fb021216540418024821f432c48340eb834205ec075810f002a225a087c1a102f603ac087843f0c0d06ee1808303060e078452f8fd28373003c774410f834205ec075860702f610a427884f50a7a068407586350c6614b427180dd057e18c41588331021a06e4008801505be2b6456d8ad3001e155c2da85090a1e10c2086c3030c4503ae31a8633002a3e0c7c78eab03763d6418188b910723eac85189db0852147c29e810f01d63e446ef810d10e242ba0ddc6330c6a00547c18631036b0ac44ec41ab9cfe057c7c2410f821e147c29e8f91060e1f9445c417b834218cc31a817b1f1e06ac1708604835705ec0d0863503560c0c7ac80151f060c1c7c882b30c6218cc1588ddf036a0afc7c786050a0a0bec17183f682f706ac1818301034218d40dd817b124106ee0d086310b0206ac1838303060206840dd80091bd238140f081e30fb2186c341865504fa1c64315809907d20fac0068dc2837706d40d583030602068431981bb0012380a0ddc01513ae24340f081e50cae10a428f81bb09fe070e0048dec8377205c66d84e90a0a1a2a0dac1ab0606068431986310c6a005481f8f871f920ac423a41ab834206ac0da84750c6641844838837102620e48518fab0c62417400a903f00020ac41878fc90a3e03ac086857503ca13fc0e181d106863fd20dac1ab034218c400a81bb037206d4007801500023b6c3318ee503d6177a0ddc607035506e6319800f1dcd06d68218ee307220c3a0d8cdff0cd237b20d7c00101560d841ec808c8357068431a8f8713b218cc31a8f8f002a3e0c187851f10ee3aaa0d4cf8d03d63e120d3c1bf045a0bec54641a19dc2069c834800f03423e220d3c015208200040f5904f0cce224c0b841a1837e198c0b8409d86f60c5c04e417f813607140e3864e8287050c0724179a0be05de331905c828718e40c240e59ec6000400a8f8303d6050a02cc3790b4e0e34053876301ca0162018c00103d6057c09f848302863d8c73f849f00623dcc03480c11e62276407890f9047a15e42c384630416034c7c984710a6606e45d687890c8100c600081eb02863d8c7c682bf13b203c40bb80310a660b443358f9282ef03740af8e7f027e125c24f81ad09063cc406390f90af2082c29784f6828719bc7c6413f827e109a0a0c63b0c72177209fc001085611940dd8460827b003c77540fb801e3b2206fc001085617dc04740b5816a099c74040b58b1609941348fce8143163406c40898c6e0e62040c1ab05b101f67fb8ff303d2036c5518e8280b70f7c07d40598176037a027c1af036a06c449d88fb126601f402c813f009e05e41fc84050352185c05a405980fa06c449981b511f606bc49d805907f210141dd83bf128a255c02d82bd011202d44aa894f0c2e136c34081a9129a1a640a1895308be1ee202dc13d036224cc02c83bf0102252c03e81b511f606bc49d805b02ee25345b38b1309b225643af85fb12a602843a78d85089e253a09ec1b1126601641dd89450102252c10b894680b306d447d81b1126601f402c813d128e02044a582210a0e251209ec17f082101660d88933036a23ec0d7893b00b2050409e800282832514040894b00fa06c449981af1276460c3098b130442251a040c07d036224cc0d7893b02820f64323407d836224cc0da88fb035e24ec0d089450776016403e87bd129501f60da88fb035e24ec040807d06b608a40da88fb036224cc0d0894500b20eec10382b4834306d447d81af127602044a3807d0456068410b894a834306840d7893b036224cc0a084e1034d068611581b511f606bc49d8081128e01f40d88933033a0684110894b07620894856838e844308ac1ad8217842e088468841f5868e07d211dc2410475130628284c0880f1eb4203401d80720072100c18704010fbe25083ee8c971cb400143378b3a0cda217c653085d))))) (q (q (q (ReplayFast.packedGroup 6 0x1a9c3368f1b1e8e171482b81810d821c9451e4177821e00c47c3863902ed039608780310256030c7c38639013b198c2e9407d801e083a018c083006203343368663021e1714337866b046a016416940719ffa18ec0c84031806201f409c8001057a198c0b98f4b0c7e1a6c3378f3d029a2c64336866b1e8e3d440388219172600347154071801a1b84715403180fa04e40878143057a089c09f848301ca00c431f808303a201f400086d90c7a198c78e8181030a0534138826300f61f5c335807120ee41d404e817e830b1a6c0c24227806219b40cd40ab81563e12072c0310cda03940cdc66320a103960878143057a04fc03e810f017a06d433780cd0002192c01886d905c214140e0866320ee41d411a88dd029a22f45a58cdb0016180c1508579033500c6087863f00fa0af4271869b000219e431c863704a619b42e2813f092e127c0d680e5029a155431080311e06094432580cd07462d2c17087488063000403e82bd0c72043c33c82530cda1714072814d04c604fc241808303a2060403d80310fae0d6c03882270dc23e4412482a1049a0b8e0028dde8287198c129407d80fa06d406082e30cc6050c136c10f02e5050e06686630106074413682bd0d3619b400785c504a200640a14251836a02f412886391e050d0e0058e3a85c70b8c17cc6631f990b8e31c892080fb01f406642998106074413680eb0b9e017c40f85c502e61f5c09f81810ca101f603e8663001e094a03ec08303a201f445c8839214642ec3318fcd0c72003c7ac407d8602141417082bd0d3619bc336866b00fa220c45f860309d21b9437185790a3e1d94391870308561c7482b8fff2106127c369407d8cc619b433784e30db20b8c28282e1057a1a6c041800121fa20a4163835b05e604fc24b8299046a3ed40c2863100f90a6633182bf0d36003c114822702e20aac31f86d505320fe41fd83e505f21d22179c00f0b890b4e83b800f0c723e4a168c1e1038e089a167c66304410b060878f82857b00540668663001e088215ac66704410ace33a8ffa8563149c062863b0e260bca153cf8d0c7241c214bcf8d0c7641e2139c6671f99099e0df806884ab199c129c4b70c7618e4839423588a63d8a115cf87044b18e428941ab86b6150a07ed05d017e3c72041c10f010600540d58221044a19b433a8f8d01fa3d8a112c0830c7219b433a907101fa3fe2110cf830c72410a0d5c6670105057e00a8f1901763d120a4c5770b89020e110815f0106414c76e800f01bf198c2e240838442057c03683710a3e020c09580bb0186052476e8f1b209a03ac31f87671f8e0c0c0078877035602ae31d9054810708840af80fd1fe602ac33480830b8902ae110815f0c5a0dc42b284af00da06d405e80df019a02ac0d08635001e06aa055c4df0c7e112c05582048443005481e810f1f0618e431a90430cc6411423f86691fe1081e83c863720e1074600a8e8b0002043c73f86391d1e074474681eb0cc63a420e8c10f1cfe18e40a0c6671d1d020e0078082803306d4066800f03d2113400c80310bca06a41ad86e1094d00660c081b503d204fc241807b0faa21fc09580dd00da127c0d28497035a00040f5844d019a002c003800f0c6a2d7c0a0850509d227c45168525040e074434e8019145d081e0e28e01082641ea0f4c0cd0016060409584e30002081c31d863903d21614110866720e508860c080010a0a180c070887b06b61a8c113830103960b4a103c0cd001e06047c285e50b0a19b47c6861b040e3e2c25b86e10a0a1dea10bc0010c5e033400a8007001637e4727824316da089416783c10659081e03680cd0016199c0e2c0cd018a030400081a90c7618bc0f481eb1cae090c0e241e9a0aa3944282824316da0edc1ad858901c106a600081a883cb003c7c141d18d3601b40da8663019a002c00782a1047a44340e2c0c1000208942f885b2836b043c7b98639205e005481380010cce40a40f5827282130054084416d89ce187c05b4139834218cc3188635002a043c0da8f82821f003c0664109a04e031481f40cd802a000476d80cd1dd2020c76a82350182031475181091dba04fc0f5815f093e120c7728e750302043c75d87dd0e2604e40d0867b0c0a18c415886068273078c772863f0cc63b8c31c86371d5614ec3038e2108860a5c12a410f84da01ec3e9881b02da198c5908ee30c723aaa084c17b002a3b6c0668ee901063b5406080c5089a19d476483890a8619b47724083802a3b6c00081091dca07ac76e9129002a3b6c0668ee902123b9400081eb1dba043c09c85451d3603ac31f80828273005476d800102123b940f58edd027205ee3388eea8273005476d8429021e042477280cd1dd200040f58edd1286194c041c083022b199c771410f802a3b6c00081091dca07ac76e87b31cea186c75d80cd1dd2175476f8303018614f430c8ea3085610a41538671022a060424187d71dd6290432d4109821e3aec34d80cd1dd2005476d81091dbe1ab429e8bbd0cde3b242e683ef081a094c25c84f70c2a17e428e86ed0e2d020e06680831dd1043e34d80010cde3b240878ea301763a6c18186190bc219b433586951dba0de4775410f802a3b6c0668ee9057e04ac375842b0cde3b240848edf07de05ea084c0cd1dd219bc764869b0bc218c404140cd82123b94066866f1d91) (ReplayFast.packedGroup 6 0x14c0348059003206d40668031002a003c005807d0cd202748228ff1042e3e0a04ec0bd01ca0304018808303a2000407081eb1e9a02747fd40e1817a03940608031010607447a38ff3013b06040e2407d8062005400085c5044207ac15340198106074402c81b5019a030403480150002199c33a800f04a608840b98251046a14142c2818100320a94070405980a601644908059002a0b0402c803100fa043c7c6407d80b201a403e809d0199031e0c084ee813b02740078f910982095203ec05900d201f4066809d001e031c095820f0cce19d41818f8b046a053630680f0818f033400081eb0ce2199c1298f9311360b845d58542813b00c404e407d80b200c4066807d013b003c0d4407d819a15e402c80690b0a160c333867500fa033402c82bf01ba003c0638f930b6208d202cc0590c72014c018801500023f147e78fcd03d6199c7e3405980d20afc04e80dd0b7606fc0418015029a08847a286670cd2199481e8ff100b2412a0a6c001029a07ac1818639037e0004066815f0cea199c361823482bf0c0c31c81bf0156414428282e1098221dc33287a920ae147c19d9058829b06fc01880831e9a0a9c14f866703fe01642bb409d8062000404e815f029a11340f580e501763d320a6c639037e03fc05d813f9e8e0426333817281ff183c78e409d8c7606fc0348031002a027407280cd0212411411090470cca141417084c12096412409f830101fe22e44a183a5106d04fe282910f07a2147c39181ef138104260668083025618ec0df863f0062042414b84c120f6151409f830107561b1a09fc1bf00620a9c000829f001618641218e568213033431d81bf0c7e00040f580ab0382130482c905701fb151408d910f12860c6457f40e5806200540008f191e3e07ac78d409d80d200c400a80cd037e0ad42c2844d025618e40df86670ce20a9c12990770a0a0b8426090bf035641d2034c031002a000482f903f03d64134087822a80a7014c04e80fd01ca04240f08069052607240e388e0821306d40668311059a0c6c0348293001623840f38e5281cb06d405e803101ca29ac0bb84a10cea3c6a072c1b5019a03040e7803102fa04240a68ffb094204fc072414d81060744000814d04c600620bec0cd018218fc018817d0562065c2508a33028505f6066817f0106074410a80cd018200c47a6907b030214940be87e919b6269c074417d917a0a7c10382a70a0a1b7207ec0fd02fa00c4066800f0cd20a9a0bec053013a128407e80cd001e05f20bfc00f094205f633a81798cd2171207ec09d00a6073c07e861b09420394066813f801e04e6333823481fb0334018813f00623fec07e870f1e9a04e433390528273020c02c81fe81fb02740298031000203f40bb864b019a05e409c817d1ff641ec333800f006206a414b850505c2237445f882900160b1c23b8e5682fb073c250866701c905e682f861b0bad05de78f861b1e1d04e601880cd0272186c09fc00f054d04e6066800f0469042679e861b1e9903f607e8669021202ec13641098cd23c7431c865901990216007808481fb03343348367013a014c01881090cea03f2084d05d0c72065207ec0fd0af20bcc15f8031000207ac24b849f035a118c10382a720e211cc34a86d905be14140d38e5681fb042425090510b8a18dc16e80fd20a9042610382a705be03f628290be813b04e406f4053802a014c06f81090199014e029826303c600c4000842b027e053407f809d028a3fea04ec6bd0bda1c542a540779f0618ec82340538c7e00c400a8053013a03f403b9045027e051633a905280ef18fc029809d01fa037409c8427085604fc03b81438ce619d482c4139819a0054084c00f0cd2088203bc56500ee152c51986eb067a180406c8597043903f606f842b027e147c07e80cd0c36037c213842b0aca0374003800f1bda3d8c21c863903f216e45a187bb03c103f606f80311ff603f47a680c1019a06d401880071c02003c7c6829703f22b0c43b40fd8106074406e812b03d2031a04ec053039e00c4000809d01be109c215813f085a147c07280fd0c363c7c05d864b1e9a41ec42b887b02fa199c10340fd81be000478780bb0c963cf47ff885710f605f4333814481cb00c4313905281bf00c400a90450c363fc204ec053002a000433a809d01be3c6481e80bd08ca03340da857906ce19a4110904305ba18dc4e790be81bf04fc066866905e502760af813f0bfd01de30b85f50bd610d42dc405380620054000905f207e07ac30d904d0cea3fd2018c0cd001e050c018808303a2005403b809d021240fc7e280bf019a3c6417085cf0606014a04ec077021e00c404e86790c723e1c7ac84cb018a030c06f81b4813b00c434d809d036a03140bc409d8062027401880e50cc603f2072c12b00ee198c7e680df8cda0a6203bc10f00621a6c03b81b5018a3e1c31c817880ef043c018808303a2005400080e5019a0b8403b86790c7208840b984cb0cde060411a814d04c6037c03d80f10faa1b848618ba681bf120c245813f0b8901de0878015059e039408780770cc605ca03bc177010604e400081d1021e120c066866d01be00c433180fd030201dc41c87d100f6098c134814d046901de45c8077060e08d41f79074827305dc09c863f017e039408786d90d36020c0e88427085604fc35686d1138e)) (q (ReplayFast.packedGroup 6 0x13601f850c809712a4025804c85c719bc7d64291806a443c1e88567066e0c34238829085a707fc16942dd8c6e0e8a169c0f1059b056416680350f810b4600c8488859f003470b42cd856a0b3208fc535023e089a166c1ff112e079c163c175001a19bc72b42c380324362160c01909310af600c90c883832a940c685390a5e0702013c02705590ad600c8192831b115c55285a103190ac600683b283d3003472041e7801a38f20c6c18d222e07a42e8876103ce1d620afc00d02bd06de01c85e8819f2a74067401d97a6007440c827f00720c5419181b684e300cc073421d8a66087212dc389003e452416b825b062209c20e3c37b01a1053e316814f038e2232153c31f003d03ae22c83cf13c60a0421481c701d61ada058c0b109e509c613881df02330464111427184e210043c1809881b3036421b822e854b096c00f42a389f21bb44a1423d8066061c11e857f013105de33686751e8100b6016832102ee1e82150c35d0892041a14fc68709a604b43ac40e18032038208dc5450236194c4a1429d8cce003409f4285899a0cc41c484cd050a1e5452a83dd0d26088a142c3890032133426b8795050a10741fa812c84b70e2412d82d6845f08bc214429b871206543ca41078032007a081c103166e041a14cc31f01010a4e17682d685070924111426d94fe0262117c22f084d09ae062845a84d311a458a42658b1e144212ac0d907da10e421340af8f32250c2b68218812702bc0fd8024804f024c0134253801a3992117c52f045d09460078ed2846b17e439f422b86ce1bd2113c3c7020907960f28eda844310e406c42198e2e0d2c39042178d3218c44f2420f803201ca105c0c500e5081e2b585650149077614081dc83ff00648bd416982d2123a0c6c6130c2e18542f585f3041606b20b4c0d706e60dfc0c6816883df126c00c819503da42c452487950f9e0d1404c8a4b14fe18f20f6c49b0eae1ad426e842683d70d4448d41e994a616f44f741e782ea079a05cc08f01722c341fe8aaa832f0c240cb412588120d3c09241e78a7a16f20ecc519117106865de81a10851075e6ea80091e0507560038ee883a713b4874874683a339740068f92838f19743bc41c585b20eb416a40a18b3202820e0c46f08d603620ddc1d303760db41b48f428377453c79e41b5801604fa0d4ce1b001a3a620bac1a90c6e07b40ba863b08da19a40d341a9894207b40d48b8b055906b606c84810bd611720d4c1a90c7205d40f6846d035a19a471e41ad80161a2a0d5c8c30ff21afa0d4c1ed0c7a19e429d813e834f179429d8e1c82cb059400682e282cb059471741a59fc63a241328fc2834310ec06c4197830209941c24191832242c20cac381216229241f0819188922a9a0c2c52110a905fe3c0877f0c7905f600c8aae826b00645a386b105b1033e35b86b90bf21e1203fc0c9063601fc0ef80d1026a38f400c8373019d04d6334813e80ff037c064831103b2006403f8002824309c41b9809880ff00ac20481210c4a01fc208401381920c4406f801901ce2adc0fc813502fa0bbc009812082fb238415182d682ef157c38c417380320b5c16c8795068a0fe417f41658012370a0afc00f1c4504fe23681378c7214da09acab703f200aa089c66f1c85044600c84c8805700ac012807f055e0d02087c0c507f210141bb808481ff031437d83b911a503ae3dd80ea81db0c7c4f140eb969210aa074c4870535039e00c800281cb148c07640e181521e645d48531086a1b2c09640df863a0322040c08105a9025601b809481af0d1c1a683c481ab00cc1218a9a81a307f40ef40cf8446046416b40cd863e03263ec801905062e3c16a409d91a60b541888098810b0b643b082d707720d1404c407b80f63ab2041ce3900163ada03ec00b1c6901ee0058e3080f314942a94077801e3b5a038c00f1b9501664e381a50bf610aa029c35316dd00c63928525060e1c2c4d64021801e3bc200cc0cd0042006402c80708033033400c800f004200c414b861b1fa218ec7ac4019803203140da80530106074401080cd01860054000800f060601e40c0807d0fae1fa43ff8bb901da032428f813506b608a4131807b090610ac03b407d83020c0c000881f107e075c131822906b60b0c06780d51772454c09a40538042006406680bf0109008600c80cd09c60084029800f0995014e00c80bf00420394226863901fd008600c80cd018600c400a800100423d347a281eb001e04fa010c08303a2060400c80c5036a03ac06682e109c600540108303117220e441f88371f56428c3ff87f501ce03b43b881d503ae044c08880d101920a7413586e511ba04dc09a87af074217640294021821e020c0e88181003203140da80eb00b2033417080df00fa0b1c41c883f106e3eac3ff800b0fea04d40b280d70192237437180e917721c8c28f830103761c7421480211ffe3e448808e5a80fb016406f810f003203140da835b06d60384180807d0139038602c80df021e020c0e88019018a06d40668001117220e400386a304c608a47b18fb5156e37b206fc01501be3f1204ec03100023f3c7fd82d11f1901f6183830100fa186c80086af1ffd01f61808fd50d5e043202cc0cd001e0162034c6751e8d016633a866900f9014e322888b0a55006600c81a10c6a043c0b88667006200540d48f828033) (q (ReplayFast.packedGroup 6 0x1620cac639008d03ae02c804320a618e40cd40498092010c08890568093010c02481951f8e016431c86fd008603ac0cb41958086012402c81df0c7203140ca8fc703eb149c13641df8092010c7e3804300b2133431c86fd05160f1c0e6c1bf02f305e47f94049808601240e68fc70086016429383d7063609e40b941cd899a09a20b9c1730e6619bc847411f8c723c9a024c0430dfa084402482691f8e01640628a7f0a4e082c1eb91490c7202645bc81f503be0aac0e683d50321012629f80bf157a047c02442698422010c78d804300b20e5431c851f04d23d1c52d804684d3060412ad029209e41541838546842318ec02c420f801a39b2103c7690fc21cfa0e0c5a3007e11020d9c175021d0696006833c832f050c7f94177818a046c1c48190813f05d4266809e827b05d42668f1a80b3010c02c813d02ea3e1209ec059008605d40d14115801e3bca02cc11500b23e3400c81930cde3d8a02cca5700b219ac09e41738ce61cca08ac0431f0a010c0d1405980b20622087c5a10222006410884570a720ddc37982f70382125c22e40b19ca200347c2409f877e3c1202cc043061a0efc7c2405180a6027a021c051021e016413580b10c7201442268333055a004c87f829b0085043e33883c88217187c23385af0d4102c60c4805180a202c433882848163014402c832507ed01460288059018a058422680b10c720ce2082c19904d20292058c059018a0584049c67501f501461d48059018a13240b080030126042c31d8a7f020a02c431c8173032a06cc02882eb0392216404c405185aa07d402881cc81630ea402c80c509920584049810b020a18ec05886a1033215642338469077618a2085c059018a08c449083bf1cfe03ec08584cd0551042e26481b906a2065a058c059089a02c4312852f040e103421240b1824a02c2049c0c50416020406f91490a5e0c4420480930132043c058c0b102590166088805880c7135403140b5816a003c1708f5e816b3a9416f8ec280b301641fc8e891daa40d4007800b1ee6391c13880b507523f8c0d28fc31e86042c2668f168217065c44a810a80b301640c4810d8c72199c23640f786863aea02cc11507f20cec05a827100b2133400c80e7041e095428f85390c3e163c09782f70ec21d641ad878d01ee19d478740f7821a051c7e98fff0b8e3a5202cc3f9067609c41d48059099a1d7205ac4cd07b9016622680dd05960cc407b80b500b205dc261433b87f2045419d84cd0032039c10782550a3e14e430f858f025e0bdc3b0875906b61e340dc814705510cee138833a87ff295c7c640fb81f63d8a0bbc177021a06044f543fd938e10cc27e43fb9eb2003471d43f9855a09c41fbc67507e904f609e8f9287eb44646f64115899a04521f9c00b1c790fbe6f480051c7508ce1198f7285970f741654115822a19c431c866720ed0f760fc8ab701ce07841ee832f16ca014c02842cb83f205ac55b8ae503c107560ea8e04822b0454154c2a91e05045608a82cb049f003c0bd4115849e0fbc1f183ed0606003c0ac860d02290fbe3389036849f093c49041b983723e42127c3e3049e00cc1f483ed8ce23e4a1f4c00d05cf19c472e40af8c6a02ba082c101018a14fc1738105014a163c31d85690a390a8e333867120ed02be00c853d054602ba1f1c6750ce240021efc671202d0f6e33a866d0ce240821ecc6750ce23dc21c5c6670ce23ec21b9c6371d1d0b2e33686711f65068630e86150a5e0682142ce07000e3baa04ec3110636027404c83b9059509e60aa809905de0dcc524426d915209b20f7c09904f203420f6c29b018a0a1400f417384d60314350812f03da07bc31c817286670bfc31c838a82cf059c19943d18cea19c47e043c793c622c41e7439588562ef425c840d08d213da057c0af003213e21c5c8610b4a0e2c07f8760854f296c17f8fe2838305d40e0425b897e0e5212ac00104a9046e153825a81fb046c07e43c18c62103a042c41d01090eee30983ba847b006411e412184fa0482009c639002502768a4809c836703142564169818a05a2027c1b3009d0efe0df832081b314bc06c43bb8b960bdc35043b78186164428843b38c16215a1c8c00d001e0e421d8d0ab1c910eae3339070874b42ac73143a3871a08c21d0c66d1ff50e7633686671c25036629c80d8870b1bfc5c5843f07090e468558e24871f00347254385893a08bc29e812f0b1e17441bbc7590b7a1d821b6ce0b0cc63822056c5210a463c8a012c0ad0049080628f8200867b0cf47f94345807a0e3453783e3014d0bfe2d2851b10be46041c58761068a0bfc3c180fe86d300246fb432180320c82024c2e70a7e166c27c822700922f6c1fd83fe823f0b9c29f859b023e0fca192c03306490a6e088829a86bb14f488b83db09f21894206842286a71e642ed865a86a3147c039434f8a520c242a3425589ae01cc29c8254832306445244061830201821a6c4d309690d2e24389e886430c84007800d000600cc71043478eb6172c3c5409786b6025a191c675064500a601486d68683003419ec1611ca10cee169832d863e0ace33682b286430c8433a80fa8647199c7fc4321801e0b4c76e431f9fe619bc8294315865a088a13ac389047e09d4111418d82ea18cc31880190319019600c8064861b006426242f38606202a176c3050add) (ReplayFast.packedGroup 6 0x415c2bc821c812f006401d8341063d01ce0068e6080d3004c826803b807601a403987b3037e19d409c407380760b0c1594069807601a43d9809280d319b41ff403b807618e4195803b0c7201cc034803b014205042c28273004e04ac0098667054618ec07e8543012e3c72050c07300d200ec31a863b04e6199c833907520e6130477140738076004c11240698cea00ec31c8ab7037e009c1408138807700ec12783ec8087186c0b0403b80860efc0348585007614cc09580131eb23dcc3368f8d0a860d6c04f87990c6e0f0407e851f17423c0a021c03b077e04ac00980430cea3d8c2a1805187060a040e3403b80e601a4028823900760efc7c88f89013e18dc7c786751ec6023c7ac84c11d55027e3338f8a8077010c2c2803b0cda41e483d906905be2c9c2828ee4811f0a043db80d106f60a0a028c05100e718c433383211f150146028823900d20aa42c28073077e3e447c48e7f0a4a1572039ce93018e41fa034c01306ad014600c8637065618dc36c80510b0a199c1b98f1d018e41d2028c0131f0e0d8c3348ff5001a058472940438cda3e3201dc637004d004e2668012804f19b41d540138222004a012d0ab02c9004e03480510026073c013803b018a010c86c80252192013c7f9405180d2004c0e780270076031402190d907c6009601d8027018a42ac53f863b21b201cc09a86390a5e163c07f81250ec20e040b382d505d602641018024802700ec0098051004d01a6013803b00a3031485582ac8027009c01d80c5008642ac009803b004e031485580f6809f19bc339814302ea41f2021c03b018a041201dc03b0586009a01dc04300760efc31a8f728087009c01d80430dfe075401d804f0c620efc31a84ce809f013c013804306e214e401d84af021e0144034833880a3009c1b880d90a3e292c25781a1025a0064050812f06b62772027c0511fa601440278f0a80d31aac20583f0809f00ec013804306e2036428f86ff149618b4257810f03420144198806d060e01a402786751fba37ac8b188391f561d1c75f404f8d3618cc09680190c6a194c09186a9016a0bec56e804f12922b5c56d8ad50f62158412d4069804e1bfc1fa4043808601a401d810f063e18c431a83bf0cce0b8a034c09f0076043c0288331027a0c14061806905fa047c80690131e8e1e3c047411f87b6030e1fa8027061e00641c2409f80a23f4c0288f0b004e464c01d8051013e030c0348307066208ac17e8b011f9e1e3c7ea40c3831a18c4059c2731f8d027e0288fb4811f0dac58040698ed208d4215405f8cea027a01dc03b00be023c034409f8ce640e2047c17514c101a67f1805f8076017c047806902ea19d43398f2a80d3009c8c9808f00be00ec0ba8069012319d4339909080d3024402f802700d200ea048c08f00be00ec02881750cea02ca047c05f004e00ec028808f2326024406181750cea19a408f809e81870efc013817500d219d43348fa30c72422a034c3710a3e05d425780a106ce01a2048c0270186464c04840c382ea19d47864091804e3f4c1b8851f0c5a10b42578fcb02ea19d47ed8f4703560d9c41c8aac811f00ec00c802706e214e431684af00a20cc431d8265026a1724048808f005e0592048c0270c5a2c3c217809080bf009c8c9805e81430c0c0a3889f21a9024658785a50186009c01b83710a7218b4257863b076e1bcc37c81350b920a3c3b0815301220d6413d812880bf00ec0ba80510662017c05080b98eaa3c42050c051007605d4013833100be028405c862d0d4e06540d9d0250ce240420cac195033f0f7c804419586060bf40a2872503762bf20a2c479201d02e61e88fb6814305d431b833880bf009c1b8851f0c5a10b4257805f01423c3c7fb8fff06060efc013862d0d4e006425783710a3e10b40ba80b90c7242ac23d814510861c944608b1116121fbc22886490cfa402a0a2d00f0cce131a05cc3bf004e0dc428f8f6f03b23a9a050c1751f6e3ef47848fb91f7e06ac18386671072241c7dd86391ea9017e00c802706e214e431684af0c7609942e4808f005e069a01dc03b206219bc7f1803b8076017c78986731e5a06cc393405f807619bc787403b80a200ec05c8ffb014219cc0a290972126017c32186391f6505160d98144814302840d986731fc102e61df86d9052d028633a8fd88077009c8c9866f032a042c01384a300760bd4230830b157211ac2cc80a1017214bc21e419583660efc1d081951ecd066e33a8172832f0cbc0cf8162826b04d4039413da326009a09ac5390a5e009c110822e821f036c013410b8d3619b40b940518032009c08590ab00e601441568ab703f200ac001410b8032041601380eba156062202cc6731ff5009e013817500b2043c32f40439ffe19bc83d40278086009c74640b39f6e19cc7ee402780b218d401340afa24637ea013c04300b2009c0cd4049832e4162013c043004e016402480af20ad0126021802720ae016400c863b06b9009e02c86fd01d604f41358639009218ec19c8885020a14bc29c810b026a2d0c210812521fe00cc05980268093010c09e8049039e1bf4135805903da07320cdd0590c72065e3329050827b03ac021813d0092073c37e84cd0662010c02c863b003206fc184819714b63d1c1fe818100321bf482780ab04aa1c9428f8a01073e13e20cbc043039a)))) (q (q (ReplayFast.packedGroup 6 0x1ec15a803102c2059201dc03b00ae3fc401881c280af00ec0ff81e68077064c01d8029806200a4259403b82c2057a017ca5b04610096009850b154212440be834c80430064075401d8032436400e90ab053a19d41e1401d80320074010800d215604da010c01d057a145200ec025003a00840d14025803a3e14010c0650041007600e81270672015c864401d8c86007407d4021804200bc01d8073019a032400c8025013901ce06d802e80db008c119404f81fe3dea01bc39d06d900be010802f04fe00e4888801c805f00bc7fa802f0032432419a86751f35009613b8024805f0064027802f006e0034004806d2156000c03f8348809f00dc86480478cea068a01bc03700323d9486486751f2900de7b180f7004200bc00a90c910ba0c0451980370c6e0b7431881b90ede21ec33a88c3028100de00a812e805f00640178037008e3da201bc04f219200bc33a8036809f00bc7c34047a15607a201bd0ab00e500be8648021005e01f401b80890c6e013c0468046809f223442e828d05122efc32d8799009e1b2415d86bd0f0612c43ac85ab0c3a152410c408d8c6e2174180828d232208c40468fe71fda3fbc2c28521024613b43c6887b0316230c4218fea811b42ac33a838e811300bc7b94037805e095c01b407d805e432403e8f730cce42ac0068e4c80fb3ddc855838e808f00341d8403781ee3dd2017d0c9006e00bc02386751ec9013e1468445111a2174144865b0f320232017c02f1f29011e855815e806f013c0238037232208c433a858500fa21741808637011213ac4418829120e3ff203ec67500f9023636682bb025216da01bc021008e013c864808d051a22342228037012a0a245df865b0d921b34109836101610256010823110ba0c0434d86790e7a18dc04a900f1a22404416f89070a4220e43df86772152230c2818501083e29cc203870c812b2174180828d06ce0b2441c88c30012025400690ab074a39a409e8e6a812b062c54c878d026a383a01bc08d111a21741468021008e00dc144865b0f320aec3c18592806f023402790c9006d02368648ff32192013c855866f001a399a023c04f21920084023828d011a1e640958898811b2174180828d011a08c404a8675023e2a6444c878d0246199c80e41238a420ecc386411f8012145a04ad0ab027219a4129408d806e003c89540378246003c1468445006e2174446808d0572047c2bc8095090643bc7784047a192011a09cc00d1c7d013e864802101ee04e43188f6310ba2234146804f05122efc32d879905761b343c185c30eb60df41b086750161013e42e83010276013c1188367059220e446186370cea05067d18f9d1f4204f62908842809f09dc146844510ba00dc094804f0246052c0ad4123851a048a09dc85d06020a34222888d04261b3435c8637090619d47d1856f1f4104e60978f62826b1484386412fa19204b633a912482572a6425e41258bfa3b343378ef882470674467411581fe3e32043c0230979016e006800f1c4d008600c802080af0a3442e80570952021c0a88a4d00b5017e1ed81728043008402f80b58072234202fc01d0043008401d90c900be066c1ed8eca80bf003c010803b0169008686480210ed900be855800d1cbd00868648741232243240108231053200bc02f811510ba2efc1808f0f0a4609440f98fe2822b3fcc03ec00f0cda3b3a02fc0f71ee23d8442e8bbf06020834780402f80420a648c890c9046200bc02f885d177e0c0403e86750b0e003c76c84551d3901f633a8114805f19cc33a8fa4804300841c88eb1000600bc03e4021a19200840918ff30ce20942010d0c92322048c010805f051a217418e831b024a0d8433a8673041d049633a84b280bf43240cd40218336217411883010cea017c1b382c9107e336c0108521160a0452091d191219203dc3d3828d10ba0c04092831d06360f647578f050246378400583611c65049611883d91eee3e947d1852103e5048e29181d280b3016483e411f82c6105c0ae407b82c201ea08dc389019203343bb801914aa05fc16b811b02dd047633a8f8481ff0b4c07f40c1870e030443640db897a036c011411183b61254090410f96961d8a068c03307d60934114838301a104261808319064e186411f809881ef3e3400c80f6820b0fb47c240f781ee064c07fc66d1f0903de00a80f681fb1a8458d819881ef3e34336866f1ece03668bd81a6818f123458140ab81561b82061c6651f1502d605a8fb30cde3dc205ac6730cd63db2055cab908e62a24069824b056e085a050c35b0af204ea04bc181069d01a61698f84805300240068667005209c409f40298cea003c22682bf00523722027c03708fa065a01dc67f029d008e018802300523d1c00c8003007a0732018c0291f0a068c014c675005200641df8003007a04e2014c023046206fc0844023804600ec8144023807601a409580230062013c7c285c50156052431a863b0c72199482790590052415c2608edc8053006400180130a66150c3cc821f0d7a086435b84210051013e00c8340806300ec1df8178804700ec7e3803b004600c47c2817903f20f3a018c02300760522011c0190076069401d80970cc23a343bb904f025601a402783670cd2414431b905505be431441f88370ffe1fd40188f1b0046415c08e88dc806318dc82a80310e72) (ReplayFast.packedGroup 6 0xc4255803b05fe0b9403180b9004a00c401d806300860b9417f806f00f20ce429486370c6205140cf872507ae0c0456384871fe500ee0128043006212ac01d8045009a02e425580c500260a04027854f014a0cfc58a85ef01e9013e00981990bda03f2022c03b006201bc0128043018a013411880450a3e14a40528199067e2c542f780f5079501160278181008a3fca027c28100fe08f400682e70161013601d8031004a010c02980250086031406c403b804a010c01884ab00de00a41188f0f005200ec29483ca8077060401d8045890e271418083d6807701f40d14031804a010c01882ff038200ec060805e80770114021802500620bfc0e087288063009402182090062010c022866f00ae3c7a018c02500860114018803b009a414c338907c809b00940218045006200ec08580250086011408080c5009a0c7485881c502220dfc0fe8606809b03140078161035100ee02a84ab1e1d00c60128043008a01340228025008603140188f1f00763fea018c045004a00c4027866b1e49013606285a108ae1264552837700d63c3a022c02500860824022804d0cde003c33a8eee809b009402181c1008a00940218101009a085402c404d81ba031400985a108ae1314552808106ee1f7c22e86310c6e1a5c2be866f20f63d348348e5720f20604392822d13cd01160218025041206e4037804300260094294804d089a121c42a829510c61f9c022820700b622141ed405b8a5203740098025020208c40c082371452288418087010a9e0f1451386a10de207aa022c013052a14a406e8025018a0bfc8a483fd04621f340c08237145228841808701078a289c022863303d50136048805b009a024402d80251fe641441d380b080b7009402180930026016c04e866b1ff6019c2df409d8cd641c202dd0772002019c02d4093818a126406c40918122010c01280c5001a198c80681611ccd024633c80dd008600940408025008603148bd805b0cd616fa040c0c50026168422b84c5154a03f43ef85630c26185c0d6407f81ae156a029c16900a6077203ec4ab018a004c2d08457098a2a9407e87df0ac6184c30b879b086a06b2037c0430026225a035c5d100d61bdc2ac40578956009202ac0c522921f340bb4053850201041f387a50622033c04c404f817a00ee060831d03c6040c029803a80870cd41238043019a0092021c04f008601bc040807f0832009408b805700c61534056858904620154518818100fa3c8a040c06f0086093c026406f809e010c01280df015a068c24381b9030a43bc43185790b0a231c037823080fb3c940748f1a80c70a04410404da0a619ac82c4043804a0afc021826722f60ac2021c573004a03340278025001a00240dc8063009a0624021807c809b148400c804d0052037c04e80d903ae05946ed80350c2206043f5880101ca19a41808dff05b202840694063804a013c031800f03723b94775848d009a1d441184063809e0094026800f0832062403185e080b30164337803080f302440d9404f801e3b6c0128093018e020402780788103003c519825d01f501e60078e75066a0094006800f018e024c0ba860700f201fe1f181a280f3006406f9149010201fc8ba8301062208c40f788d305e23a6c7708ee900f23b9a063c093004a181c006832d013b006404ad17b00fd024e0128093001e05d4021802907d23b72049c6070236003c772866b1dd5023600c82a480af0c744f1403b82420b62014c01922920a041c483cf023216a2012c573007600947c980290ce23e12014c029007600947c980570ce63d8a012c08d012600a401d80f71f0a19d43338f631f161d140128164812700a40468015098a0622046c029007603dc169808d152a023e2428f84811b0b4c014803b046203dc7c38f85090e16141a590ed21de3c0c28f83291f21015e02b80f680c304b40308f6680e70e2c7d286651f3d018609686671ed500ee030803b001e01cc33a8e730cda010c73c407380760b3a030c03b001e0b3c0ff8e768077003c0308073011a09c401d408d80c21542039c061001e003470f81ff1db101860148607059a01cc0d18189075208c41278487001e018404940898a3e179c56f406189c603440b08061037101ce1668073049e068a039c089059a056403981a30cea1d1407d407382b201cc166860701a20cb2039c08900520b340ac8073066a00a4166832d090e2ad4118858521de06e2039d04d00e6218c861863720aa43141e9832c81130b340ac85e3008601c203ec07b01a62ae42bc848301f619cc83290ef210501ee03d86730cd241da03dcff90cca4002030c0610ba901de01a833708c6119425281f080c700d406984731572167403184ba80a3014473786691c8901463318112807719d47634025879e0a044f1808f00a207ec012803b044501ce82980c720ad01c619191271fe501b62bb905080cb40ec3348fe880af186c0c9404f8eee181a018c66b200100a601480311eea01b40ba804e806300c40148076806300c40148009089a008c0384031805200c40ba8056806300c4014866f2061015e01183688053015c0148f8280af225c014c019006200a402b811c805300c4014805780ae05d408a4057a2f60b1a018c019006100ee1248316806300c401d8fe502c239240058ed6807700c47f1819300d900c600c803b1ec6)) (q (ReplayFast.packedGroup 6 0xe0388001002202bc0048003004e199c00080d5000a04fa001c003016500260018001001a002400c4003808a007c1df8061025a000c00f83bf0029000600580010052007401886651fba007c01180130056003a018c01d005200ac0058fd7003e008c0098001001d0076000802b0052002c33886671fbe007c0118013001f003c00e402b806219c431c802a806300cc00580290c72008c01880128067007c01180130052068a018c001001e1caa005c00b001a18e40148001008900be00682810c6a1e4407a402d9d8219947624017808200b454d82810c6a005c5a9823b06ea1e12015c0230026003c0008eea803b013c77686711df5003600680b5003900960aa802504bd00060008029856a002a00bc0410f25000600080170c72007c05940018016005c0118001005207dc31c83cf006d00a600580170c6a008c0008155004a00a41118245048200dc14580988053002c1408639006d00961bd85ac800305540fc83cf01ce0004019803d004a00a455b81e104fa086c10f809911c20ee452a876101de0962011c2c30015005e00b800b077e004c0158039011a008c27240178016005c0058921005b049c006402b81ee1dca00bc017042a0efc0098039050e4444001cf850cce000c7bc40199eba199c7ad4017802e0efc0094017836e092c0c4400b80160efc00f82d300c219e400b86750b89002e021807b008606c4026803100aa0034005863b02ea010c0fc8635156e22a40f0828b0032039c180917b03ea35ec012802b0132032c0c78aa5128600d447083bd075e1d843ad85790f1a00bc028802d007606f2016c0651fea42d4016403b807613aa028c3970cd20e6201dc87b118604d401d403585b60eb401782c506a900be017883f19b620e4461841b0d0a00ea005c043009a039c01a80510016049202ac2bd009b01c4021c031004318e401040319f6a00c433a8fc680633ed43348fcd003218e48bd83fa802f013400f83bf002d000e00f83bf00063d8c336801f077e3e3400f83bf00261ecc02a4003803e0efc333844d0062010c0308fa7003e296c1df80f70026038c01c82871d66001c6f2800b000638dc05f81ae8087013400f83bf01ee004c0db824b008500c602c803100ae0efc00f86311f11015e02c8031077e007c07b8013089a01340db828701c6092c537835b0462015c2c28083050e29bc0db84e30f32196c31886bd0d1a120c258844721da16ac28f861d081d00c61df801f01ee004c333844d00c206dc143803901c62a7c537835b070608c42c290e51f5e1e6432d80310d7a1b3c2418261040243b202cc0590ce211340bd800f003e004c7b88073050e2a240e840598cda007c3388efd0ce219b40078fb280af0ed4564403f894a00fc2cf846480ab007c0f2401b86f2169c098838d14de029c045801a80a70be47e7404d803e03ea023c01f226d010e0c4801f809a18e40238ee3008e014c021824301f2098c04d835b003e435418083050cc619947748eeb05223b92029c639008e3b8c02385de809b0134023810d1db9013e333836e808f011c026c2b5008501260998130808f010c1388205008609c433381b4803f010c138801e80870064024917b008d007e1aa86390086007c160801f00320134764917b07e5013600f866903fe11b2016cf3f0cd23d4a00fc63b008601c40268389005a007c02780530f122da41e64053808601c41c4804d005a007c5b6805d0032041c16b83130392072c04c8223055e1824156404f809a0e2400c82d705d6072c18a401f87c20f9439a801e809b0bbc1208bec808718e4021801903260112024c63900e1011e1b280f2808b0a8c02440438c7201ea01dcfff0cd241d2018c65b06a609ba017cff10cd2410a016c3470ec5009e013806c8053060c006402582d60032010c0210019007600e800c8027004c2b9401780320584078401380263e0c1698f8500620b4c2428087002b023401980f08027004c0348637013d004e0098357005200542428068802b01a404f8679002a01a40178016802b01a4018802f002a3e2c7bf83a70105005607b8799004a00541a5802d0c623dcc1c48074805b03dc3cc8f73005a3c0a017c069090e00bc7c782ed1f2100be034848700620b4c07b8419002600941a590ed0a3e443c017803d0cce00ec31f817080771e6431e8219082a187427d85ab086900be33382a91f162a4408440258af216141d1835e802f00c4290818510c621fc42b823105d23df44e08ea88027004c7c182d3006203dc0128013001a00ec3cc80151eb23d8c7c28487002e3dcc3338f8b01c202a427d829f0a3e150432d80450551005e017879902ae005c1c482a105520c4c0c881810085011613182f2808700543cc8631011202a201dc025001a00ec7ac8f911ec63e141828667029a3e2a01dc03101ee00940068f591f223d8c7b98f85054e031400b8389090e199c11883011f1618c413a8f89010a00ec2cd858f1f1e1c9404b8ac71e06147c0528227162e147201dc77d0eb61e7414940318062030c7c94031804a18dc7c98f630ce23e1405580f08053003449040258cea01a2006c02505a600340824025804a00c4169800d0052023a018c00d1f1a03fc006c573004a010c018804700760314006917b026d00ee062800d001202543348dfe80630094018803b01da03ea01dc0250086) (q (ReplayFast.packedGroup 3 0x2c00d8a6f071a169c09880ef021d002e007800b000a0024006800700060094201815500820004008824316da15ec0b685b2801f4484000400b800a1734004c001000a000c00880090096004a004c0070012000c0028001001e002c009817514c9004e0048052801f006c2d3804901760d12005c009001e002c029400f800e001416880028017000c0028009000e106402080010022245c1f7863b16da090c31a80770736061c05180f90c3a02dc359849314a5001e0048005000600043268007001600fc00b400b801a01041408a9b07ce00bc40a8b530476149c1c94007800e00b2004c01f05a6000a002d1350001) (ReplayFast.packedGroup 1 0x2008400140018002004458580470001000e0018005000e0024006802503ee)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35837 : (runProg 6 (evenMask 217) (s35837,get4 s35837 0) p35837).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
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
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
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
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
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
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z743 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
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
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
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
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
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
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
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
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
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
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1479 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1631 := (m.upC 31 0 [30, 63] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1638 := (m.upC 31 0 [27, 63] (by decide))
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
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1991 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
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
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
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
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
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
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
  have Z2468 := (m.upC 47 0 [39, 63] (by decide))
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
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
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
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3107 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3114 := (m.upC 60 0 [61, 52, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3120 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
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
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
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
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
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
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [15, 63] 1 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5887 := (m.poolC false [9] [15, 63] 1 0 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5943 := (m.poolC false [57] [15, 63] 1 0 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [63] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [63] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 24] [63] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [63] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 24] [63] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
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
  have Z6172 := (m.poolC false [9, 10] [63] 0 1 (by decide))
  have Z6176 := (m.poolC false [9, 12] [63] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 24] [63] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [63] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [63] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 36] [63] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [15] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [15] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [63] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6236 := (m.poolC false [10, 12] [63] 0 1 (by decide))
  have Z6240 := (m.poolC false [10, 17] [63] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6248 := (m.poolC false [10, 20] [63] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [63] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 36] [63] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6296 := (m.poolC false [12, 17] [63] 0 1 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [15] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 24] [63] 0 1 (by decide))
  have Z6453 := (m.poolC false [20, 33] [15] 0 0 (by decide))
  have Z6454 := (m.poolC false [20, 33] [15] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 33] [63] 0 1 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6474 := (m.poolC false [20, 53] [15] 1 0 (by decide))
  have Z6476 := (m.poolC false [20, 53] [63] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 54] [15] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6482 := (m.poolC false [20, 57] [15] 1 0 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 58] [15] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 33] [63] 0 1 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [15] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [15] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [15] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6609 := (m.poolC false [36, 53] [15] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6625 := (m.poolC false [36, 60] [15] 0 0 (by decide))
  have Z6626 := (m.poolC false [36, 60] [15] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [15] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 60] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 60] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 60] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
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
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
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
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 51, 60] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 53, 60] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 54, 60] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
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
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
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
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 53, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 60] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 60] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 60] [] 0 0 (by decide))
  intro h2 h3 h9 h34 h50 h51 h53 h57 h67 h74 h98 h114
  have u2 := posOk (f:=f) (i:=2) ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mpr h2)
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := negOk (f:=f) (i:=34) (fun eq => h34 ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := posOk (f:=f) (i:=53) ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mpr h53)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u1 := Z1
  have u65 := Z2
  have u5 := (R u2 (R u1 Z4 1) 2)
  have u17 := (R u2 (R u1 Z6 1) 2)
  have u33 := (R u2 (R u1 Z7 1) 2)
  have u66 := (R u2 Z35 2)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u115 := (R u114 (R u113 Z2506 113) 114)
  have u117 := (R u114 (R u113 Z2507 113) 114)
  have u121 := (R u114 (R u113 Z2508 113) 114)
  have u97 := (R u114 (R u113 Z2509 113) 114)
  have u81 := (R u114 (R u113 Z2510 113) 114)
  have good : Claims4 f s35837 := ⟨⟨⟨⟨⟨⟨(R u65 Z28 65),Z3449,(R (R Z7651 u34 34) u98 98),(R u65 Z28 65)⟩,⟨Z1025,Z5255,Z1025,Z1025⟩,⟨(R u96 Z1647 96),Z6032,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u48 Z2457 48),(R (R Z6844 u34 34) u98 98),(R u48 Z2457 48),(R u48 Z2457 48)⟩⟩,⟨⟨Z334,Z3704,(R (R Z7767 u34 34) u98 98),Z334⟩,⟨Z1187,Z5417,Z1187,Z1187⟩,⟨(R Z1976 u98 98),(R Z6220 u74 74),(R Z1976 u98 98),(R Z1976 u98 98)⟩,⟨Z2749,(R (R Z7097 u34 34) u98 98),Z2749,Z2749⟩⟩,⟨⟨Z557,Z4757,Z557,Z557⟩,⟨Z1360,Z5662,Z1360,Z1360⟩,⟨Z2139,Z6430,Z2139,Z2139⟩,⟨Z3006,Z7308,Z3006,Z3006⟩⟩,⟨⟨Z735,Z5071,Z735,Z735⟩,⟨Z1505,Z5788,Z1505,Z1505⟩,⟨Z2311,Z6616,Z2311,Z2311⟩,⟨Z3192,Z7521,Z3192,Z3192⟩⟩⟩,⟨⟨⟨Z186,Z3506,Z7684,Z186⟩,⟨(R Z1089 u81 81),Z5286,(R Z1089 u81 81),(R Z1089 u81 81)⟩,⟨Z1796,Z6074,Z1796,Z1796⟩,⟨(R u112 Z2479 112),(R (R (R Z6907 u34 34) u74 74) u98 98),(R u112 Z2479 112),(R u112 Z2479 112)⟩⟩,⟨⟨Z366,Z3764,Z366,Z366⟩,⟨(R u32 Z1215 32),Z5480,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2015,Z6274,Z2015,Z2015⟩,⟨Z2795,(R Z7188 u74 74),Z2795,Z2795⟩⟩,⟨⟨(R Z612 u74 74),Z4848,(R Z612 u74 74),(R Z612 u74 74)⟩,⟨Z1402,Z5699,Z1402,Z1402⟩,⟨Z2203,Z6476,Z2203,Z2203⟩,⟨(R (R Z3051 u115 115) u121 121),(R (R Z7359 u34 34) u98 98),(R (R Z3051 u115 115) u121 121),(R (R Z3051 u115 115) u121 121)⟩⟩,⟨⟨Z767,Z5122,Z767,Z767⟩,⟨(R u32 Z1523 32),Z5836,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2338,Z6670,Z2338,Z2338⟩,⟨Z3258,Z7543,Z3258,Z3258⟩⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3561,(R (R Z7735 u34 34) u98 98),(R u65 Z239 65)⟩,⟨Z1126,Z5309,Z1126,Z1126⟩,⟨(R Z1865 u98 98),(R (R Z6130 u34 34) u98 98),(R Z1865 u98 98),(R Z1865 u98 98)⟩,⟨Z2645,Z6975,Z2645,Z2645⟩⟩,⟨⟨(R u65 Z449 65),Z3850,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1255,Z5562,Z1255,Z1255⟩,⟨(R u48 Z2035 48),Z6324,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z2841,(R Z7222 u74 74),Z2841,Z2841⟩⟩,⟨⟨Z647,Z4938,Z647,Z647⟩,⟨(R u32 Z1431 32),Z5724,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2231,Z6524,Z2231,Z2231⟩,⟨Z3108,Z7430,Z3108,Z3108⟩⟩,⟨⟨Z894,Z5147,Z894,Z894⟩,⟨(R u32 Z1573 32),Z5869,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u48 Z2362 48),Z6719,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3326,Z7577,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R Z294 u66 66),Z3645,(R (R Z7751 u34 34) u98 98),(R Z294 u66 66)⟩,⟨Z1147,Z5370,Z1147,Z1147⟩,⟨(R (R Z1920 u97 97) u117 117),(R Z6172 u74 74),(R (R Z1920 u97 97) u117 117),(R (R Z1920 u97 97) u117 117)⟩,⟨(R Z2679 u115 115),Z7009,(R Z2679 u115 115),(R Z2679 u115 115)⟩⟩,⟨⟨Z519,Z3874,Z519,Z519⟩,⟨Z1317,Z5598,Z1317,Z1317⟩,⟨(R u112 Z2076 112),Z6380,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z2965,(R (R (R Z7251 u34 34) u74 74) u98 98),Z2965,Z2965⟩⟩,⟨⟨Z668,Z5053,Z668,Z668⟩,⟨Z1480,Z5747,Z1480,Z1480⟩,⟨(R u48 Z2261 48),(R (R Z6568 u34 34) u98 98),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨(R (R Z3156 u117 117) u121 121),Z7501,(R (R Z3156 u117 117) u121 121),(R (R Z3156 u117 117) u121 121)⟩⟩,⟨⟨(R (R (R Z986 u67 67) u81 81) u115 115),Z5203,(R (R (R Z986 u67 67) u81 81) u115 115),(R (R (R Z986 u67 67) u81 81) u115 115)⟩,⟨(R u96 Z1605 96),(R Z5964 u74 74),(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u48 Z2407 48),Z6798,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3397,Z7629,Z3397,Z3397⟩⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z38 1) 2),Z3456,Z7661,(R u2 (R u1 Z38 1) 2)⟩,⟨Z1036,Z5260,Z1036,Z1036⟩,⟨(R u96 Z1651 96),Z6044,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u48 Z2465 48),Z6858,(R u48 Z2465 48),(R u48 Z2465 48)⟩⟩,⟨⟨Z342,Z3712,Z7808,Z342⟩,⟨Z1191,Z5430,Z1191,Z1191⟩,⟨Z1991,Z6240,Z1991,Z1991⟩,⟨(R u114 Z2773 114),(R (R Z7118 u34 34) u98 98),(R u114 Z2773 114),(R u114 Z2773 114)⟩⟩,⟨⟨(R Z563 u67 67),Z4769,(R Z563 u67 67),(R Z563 u67 67)⟩,⟨Z1380,Z5677,Z1380,Z1380⟩,⟨(R Z2158 u34 34),Z6442,(R Z2158 u34 34),(R Z2158 u34 34)⟩,⟨(R (R Z3021 u51 51) u57 57),Z7320,(R (R Z3021 u51 51) u57 57),(R (R Z3021 u51 51) u57 57)⟩⟩,⟨⟨Z739,Z5083,Z739,Z739⟩,⟨Z1510,Z5815,Z1510,Z1510⟩,⟨Z2315,Z6628,Z2315,Z2315⟩,⟨Z3208,(R (R Z7525 u34 34) u98 98),Z3208,Z3208⟩⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),Z3515,(R (R Z7689 u34 34) u98 98),(R (R Z190 u66 66) u67 67)⟩,⟨(R (R Z1094 u81 81) u117 117),Z5291,(R (R Z1094 u81 81) u117 117),(R (R Z1094 u81 81) u117 117)⟩,⟨(R (R (R Z1815 u67 67) u97 97) u115 115),Z6090,(R (R (R Z1815 u67 67) u97 97) u115 115),(R (R (R Z1815 u67 67) u97 97) u115 115)⟩,⟨(R u112 Z2483 112),(R (R Z6922 u34 34) u98 98),(R u112 Z2483 112),(R u112 Z2483 112)⟩⟩,⟨⟨Z379,Z3808,Z379,Z379⟩,⟨(R u32 Z1221 32),Z5508,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2019,Z6282,Z2019,Z2019⟩,⟨(R u53 Z2802 53),(R Z7204 u74 74),(R u53 Z2802 53),(R u53 Z2802 53)⟩⟩,⟨⟨(R Z617 u74 74),Z4875,(R Z617 u74 74),(R Z617 u74 74)⟩,⟨Z1406,Z5704,Z1406,Z1406⟩,⟨Z2209,Z6484,Z2209,Z2209⟩,⟨Z3056,Z7373,Z3056,Z3056⟩⟩,⟨⟨Z774,Z5133,Z774,Z774⟩,⟨(R u32 Z1534 32),Z5853,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2342,Z6680,Z2342,Z2342⟩,⟨Z3262,Z7548,Z3262,Z3262⟩⟩⟩,⟨⟨⟨Z262,Z3579,(R (R Z7739 u34 34) u98 98),Z262⟩,⟨Z1130,Z5334,Z1130,Z1130⟩,⟨Z1869,Z6144,Z1869,Z1869⟩,⟨(R (R Z2649 u50 50) u51 51),Z6983,(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩⟩,⟨⟨(R u2 Z470 2),Z3856,(R u2 Z470 2),(R u2 Z470 2)⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),Z5574,(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨(R u48 Z2047 48),Z6338,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z2867,(R (R (R Z7228 u34 34) u74 74) u98 98),Z2867,Z2867⟩⟩,⟨⟨Z652,Z4979,Z652,Z652⟩,⟨(R u96 Z1445 96),Z5729,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2237,(R (R Z6538 u34 34) u98 98),Z2237,Z2237⟩,⟨Z3115,(R (R Z7446 u34 34) u98 98),Z3115,Z3115⟩⟩,⟨⟨(R u114 Z924 114),Z5167,(R u114 Z924 114),(R u114 Z924 114)⟩,⟨(R u32 Z1577 32),Z5875,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u112 Z2376 112),(R Z6752 u74 74),(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3335,(R (R Z7590 u34 34) u98 98),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R Z298 u66 66),Z3656,(R (R Z7755 u34 34) u98 98),(R Z298 u66 66)⟩,⟨Z1164,Z5381,Z1164,Z1164⟩,⟨(R Z1950 u34 34),(R Z6182 u74 74),(R Z1950 u34 34),(R Z1950 u34 34)⟩,⟨(R u53 (R u49 Z2688 49) 53),Z7013,(R u53 (R u49 Z2688 49) 53),(R u53 (R u49 Z2688 49) 53)⟩⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z3878,(R (R Z534 u3 3) u9 9),(R (R Z534 u3 3) u9 9)⟩,⟨Z1333,Z5632,Z1333,Z1333⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),Z6398,(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨Z2984,(R (R (R Z7255 u34 34) u74 74) u98 98),Z2984,Z2984⟩⟩,⟨⟨Z677,Z5059,Z677,Z677⟩,⟨Z1484,Z5752,Z1484,Z1484⟩,⟨(R u112 Z2275 112),Z6582,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3164,Z7505,Z3164,Z3164⟩⟩,⟨⟨Z993,Z5221,Z993,Z993⟩,⟨(R u32 Z1627 32),Z5982,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u48 Z2411 48),(R (R Z6808 u34 34) u98 98),(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3428,Z7636,Z3428,Z3428⟩⟩⟩⟩,⟨⟨⟨⟨Z141,Z3467,Z7665,Z141⟩,⟨Z1040,Z5264,Z1040,Z1040⟩,⟨(R u96 Z1655 96),Z6054,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u48 Z2471 48),Z6864,(R u48 Z2471 48),(R u48 Z2471 48)⟩⟩,⟨⟨(R Z349 u67 67),Z3741,Z7817,(R Z349 u67 67)⟩,⟨Z1195,Z5455,Z1195,Z1195⟩,⟨Z1999,Z6252,Z1999,Z1999⟩,⟨(R u114 Z2777 114),(R (R Z7133 u34 34) u98 98),(R u114 Z2777 114),(R u114 Z2777 114)⟩⟩,⟨⟨Z568,Z4784,Z568,Z568⟩,⟨Z1388,Z5684,Z1388,Z1388⟩,⟨Z2168,(R (R Z6453 u34 34) u98 98),Z2168,Z2168⟩,⟨Z3032,Z7335,Z3032,Z3032⟩⟩,⟨⟨Z743,Z5101,Z743,Z743⟩,⟨Z1514,Z5825,Z1514,Z1514⟩,⟨Z2328,Z6644,Z2328,Z2328⟩,⟨Z3228,(R (R Z7529 u34 34) u98 98),Z3228,Z3228⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3533,(R (R Z7693 u34 34) u98 98),(R u65 Z225 65)⟩,⟨Z1105,Z5298,Z1105,Z1105⟩,⟨(R Z1842 u34 34),Z6108,(R Z1842 u34 34),(R Z1842 u34 34)⟩,⟨(R u114 (R u113 Z2549 113) 114),Z6950,(R u114 (R u113 Z2549 113) 114),(R u114 (R u113 Z2549 113) 114)⟩⟩,⟨⟨Z392,Z3829,Z392,Z392⟩,⟨(R u96 Z1236 96),Z5537,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2023,Z6292,Z2023,Z2023⟩,⟨Z2823,(R Z7208 u74 74),Z2823,Z2823⟩⟩,⟨⟨Z628,Z4904,Z628,Z628⟩,⟨Z1410,Z5709,Z1410,Z1410⟩,⟨Z2218,(R (R Z6494 u34 34) u98 98),Z2218,Z2218⟩,⟨Z3080,(R (R Z7401 u34 34) u98 98),Z3080,Z3080⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5139,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u96 Z1548 96),Z5857,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2346,Z6692,Z2346,Z2346⟩,⟨(R u48 (R u32 Z3283 32) 48),Z7560,(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩⟩,⟨⟨⟨Z276,Z3615,(R (R Z7743 u34 34) u98 98),Z276⟩,⟨Z1137,Z5357,Z1137,Z1137⟩,⟨(R u53 Z1874 53),Z6154,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u114 Z2666 114),(R (R Z6993 u34 34) u98 98),(R u114 Z2666 114),(R u114 Z2666 114)⟩⟩,⟨⟨(R u2 Z474 2),Z3860,(R u2 Z474 2),(R u2 Z474 2)⟩,⟨Z1292,Z5586,Z1292,Z1292⟩,⟨(R u112 Z2061 112),Z6350,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z2887,(R Z7236 u74 74),Z2887,Z2887⟩⟩,⟨⟨Z657,Z4984,Z657,Z657⟩,⟨(R u96 Z1452 96),Z5738,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2241,(R (R Z6546 u34 34) u98 98),Z2241,Z2241⟩,⟨(R u53 Z3125 53),(R (R Z7452 u34 34) u98 98),(R u53 Z3125 53),(R u53 Z3125 53)⟩⟩,⟨⟨(R (R Z958 u17 17) u51 51),Z5183,(R (R Z958 u17 17) u51 51),(R (R Z958 u17 17) u51 51)⟩,⟨(R u32 Z1581 32),Z5934,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u112 Z2386 112),(R Z6756 u74 74),(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3384,(R (R Z7594 u34 34) u98 98),Z3384,Z3384⟩⟩⟩,⟨⟨⟨Z309,Z3675,(R (R Z7759 u34 34) u98 98),Z309⟩,⟨Z1175,Z5394,Z1175,Z1175⟩,⟨Z1959,(R (R (R Z6196 u34 34) u74 74) u98 98),Z1959,Z1959⟩,⟨(R u53 (R u49 Z2698 49) 53),(R Z7039 u74 74),(R u53 (R u49 Z2698 49) 53),(R u53 (R u49 Z2698 49) 53)⟩⟩,⟨⟨Z541,Z3882,Z541,Z541⟩,⟨Z1340,Z5647,Z1340,Z1340⟩,⟨Z2113,Z6408,Z2113,Z2113⟩,⟨Z2988,(R Z7270 u74 74),Z2988,Z2988⟩⟩,⟨⟨Z694,Z5063,Z694,Z694⟩,⟨Z1491,Z5766,Z1491,Z1491⟩,⟨(R u112 Z2285 112),Z6598,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3175,Z7511,Z3175,Z3175⟩⟩,⟨⟨Z1014,Z5228,Z1014,Z1014⟩,⟨(R u32 Z1632 32),Z6008,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u112 Z2431 112),Z6824,(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3434,(R (R Z7643 u34 34) u98 98),Z3434,Z3434⟩⟩⟩⟩,⟨⟨⟨⟨Z160,Z3500,Z7678,Z160⟩,⟨Z1070,Z5272,Z1070,Z1070⟩,⟨Z1765,(R (R Z6064 u34 34) u98 98),Z1765,Z1765⟩,⟨(R u112 Z2475 112),Z6897,(R u112 Z2475 112),(R u112 Z2475 112)⟩⟩,⟨⟨Z354,Z3760,Z354,Z354⟩,⟨Z1199,Z5460,Z1199,Z1199⟩,⟨Z2006,Z6264,Z2006,Z2006⟩,⟨(R Z2784 u117 117),(R Z7174 u74 74),(R Z2784 u117 117),(R Z2784 u117 117)⟩⟩,⟨⟨Z590,Z4805,Z590,Z590⟩,⟨Z1396,Z5694,Z1396,Z1396⟩,⟨(R (R Z2186 u74 74) u98 98),Z6460,(R (R Z2186 u74 74) u98 98),(R (R Z2186 u74 74) u98 98)⟩,⟨(R (R Z3047 u115 115) u121 121),(R (R Z7353 u34 34) u98 98),(R (R Z3047 u115 115) u121 121),(R (R Z3047 u115 115) u121 121)⟩⟩,⟨⟨Z748,Z5107,Z748,Z748⟩,⟨Z1518,Z5830,Z1518,Z1518⟩,⟨Z2332,Z6656,Z2332,Z2332⟩,⟨Z3248,Z7535,Z3248,Z3248⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3555,Z7711,(R u65 Z232 65)⟩,⟨Z1121,Z5305,Z1121,Z1121⟩,⟨Z1851,Z6120,Z1851,Z1851⟩,⟨(R u114 (R u113 Z2555 113) 114),Z6957,(R u114 (R u113 Z2555 113) 114),(R u114 (R u113 Z2555 113) 114)⟩⟩,⟨⟨Z405,Z3842,Z405,Z405⟩,⟨(R u96 Z1244 96),Z5547,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2027,Z6308,Z2027,Z2027⟩,⟨(R (R Z2836 u115 115) u117 117),(R Z7214 u74 74),(R (R Z2836 u115 115) u117 117),(R (R Z2836 u115 115) u117 117)⟩⟩,⟨⟨(R (R Z643 u5 5) u9 9),Z4923,(R (R Z643 u5 5) u9 9),(R (R Z643 u5 5) u9 9)⟩,⟨(R u32 Z1420 32),Z5714,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2226,Z6508,Z2226,Z2226⟩,⟨Z3103,(R (R Z7413 u34 34) u98 98),Z3103,Z3103⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5143,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u96 Z1558 96),Z5862,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u48 Z2351 48),Z6704,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨(R u112 (R u96 Z3309 96) 112),Z7572,(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩⟩,⟨⟨⟨Z287,Z3619,(R (R Z7747 u34 34) u98 98),Z287⟩,⟨Z1141,Z5363,Z1141,Z1141⟩,⟨Z1906,Z6162,Z1906,Z1906⟩,⟨Z2671,(R (R Z6998 u34 34) u98 98),Z2671,Z2671⟩⟩,⟨⟨Z478,Z3864,Z478,Z478⟩,⟨(R (R Z1306 u81 81) u121 121),Z5591,(R (R Z1306 u81 81) u121 121),(R (R Z1306 u81 81) u121 121)⟩,⟨(R u112 Z2070 112),Z6366,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z2946,(R Z7240 u74 74),Z2946,Z2946⟩⟩,⟨⟨Z663,Z4990,Z663,Z663⟩,⟨Z1463,Z5743,Z1463,Z1463⟩,⟨(R u48 Z2254 48),(R (R Z6556 u34 34) u98 98),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨(R (R Z3152 u117 117) u121 121),(R (R Z7491 u34 34) u98 98),(R (R Z3152 u117 117) u121 121),(R (R Z3152 u117 117) u121 121)⟩⟩,⟨⟨Z967,Z5189,Z967,Z967⟩,⟨(R u96 Z1601 96),Z5954,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u48 Z2402 48),Z6774,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3392,Z7608,Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R (R Z323 u3 3) u5 5),Z3697,(R (R Z7763 u34 34) u98 98),(R (R Z323 u3 3) u5 5)⟩,⟨Z1181,Z5407,Z1181,Z1181⟩,⟨(R Z1972 u98 98),(R Z6212 u74 74),(R Z1972 u98 98),(R Z1972 u98 98)⟩,⟨Z2734,(R Z7049 u74 74),Z2734,Z2734⟩⟩,⟨⟨Z548,Z3886,Z548,Z548⟩,⟨(R Z1356 u74 74),Z5653,(R Z1356 u74 74),(R Z1356 u74 74)⟩,⟨(R (R Z2133 u97 97) u121 121),Z6420,(R (R Z2133 u97 97) u121 121),(R (R Z2133 u97 97) u121 121)⟩,⟨(R u114 Z2992 114),(R Z7283 u74 74),(R u114 Z2992 114),(R u114 Z2992 114)⟩⟩,⟨⟨(R Z718 u74 74),Z5067,(R Z718 u74 74),(R Z718 u74 74)⟩,⟨Z1500,Z5778,Z1500,Z1500⟩,⟨Z2295,Z6606,Z2295,Z2295⟩,⟨Z3182,Z7517,Z3182,Z3182⟩⟩,⟨⟨Z1018,Z5242,Z1018,Z1018⟩,⟨(R u96 Z1643 96),Z6018,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2435 112),(R (R Z6839 u34 34) u98 98),(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3443,(R (R Z7647 u34 34) u98 98),Z3443,Z3443⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u81 81) u97 97),Z3451,Z7652,(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u81 81) u97 97)⟩,⟨Z1027,Z5257,Z1027,Z1027⟩,⟨(R u96 Z1648 96),(R Z6034 u74 74),(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u48 Z2458 48),(R (R Z6845 u34 34) u98 98),(R u48 Z2458 48),(R u48 Z2458 48)⟩⟩,⟨⟨Z335,Z3706,(R (R Z7768 u34 34) u98 98),Z335⟩,⟨Z1188,Z5422,Z1188,Z1188⟩,⟨Z1977,(R Z6224 u74 74),Z1977,Z1977⟩,⟨Z2750,(R (R Z7108 u34 34) u98 98),Z2750,Z2750⟩⟩,⟨⟨(R Z559 u67 67),Z4760,(R Z559 u67 67),(R Z559 u67 67)⟩,⟨Z1374,Z5668,Z1374,Z1374⟩,⟨Z2142,Z6432,Z2142,Z2142⟩,⟨Z3009,(R (R Z7310 u34 34) u98 98),Z3009,Z3009⟩⟩,⟨⟨Z736,Z5072,Z736,Z736⟩,⟨Z1507,Z5801,Z1507,Z1507⟩,⟨Z2312,Z6624,Z2312,Z2312⟩,⟨Z3193,(R (R Z7522 u34 34) u98 98),Z3193,Z3193⟩⟩⟩,⟨⟨⟨Z187,Z3510,Z7686,Z187⟩,⟨(R (R Z1090 u81 81) u117 117),Z5287,(R (R Z1090 u81 81) u117 117),(R (R Z1090 u81 81) u117 117)⟩,⟨(R (R Z1812 u97 97) u115 115),Z6080,(R (R Z1812 u97 97) u115 115),(R (R Z1812 u97 97) u115 115)⟩,⟨(R u112 Z2480 112),(R Z6908 u74 74),(R u112 Z2480 112),(R u112 Z2480 112)⟩⟩,⟨⟨Z372,Z3793,Z372,Z372⟩,⟨(R u32 Z1216 32),Z5484,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z2016,Z6276,Z2016,Z2016⟩,⟨Z2796,(R (R (R Z7192 u34 34) u74 74) u98 98),Z2796,Z2796⟩⟩,⟨⟨(R Z613 u74 74),Z4854,(R Z613 u74 74),(R Z613 u74 74)⟩,⟨Z1403,Z5700,Z1403,Z1403⟩,⟨Z2204,Z6478,Z2204,Z2204⟩,⟨Z3052,(R (R Z7360 u34 34) u98 98),Z3052,Z3052⟩⟩,⟨⟨Z771,Z5126,Z771,Z771⟩,⟨(R u32 Z1531 32),Z5837,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2339,Z6672,Z2339,Z2339⟩,⟨Z3259,Z7544,Z3259,Z3259⟩⟩⟩,⟨⟨⟨Z244,Z3564,(R (R Z7736 u34 34) u98 98),Z244⟩,⟨Z1127,Z5311,Z1127,Z1127⟩,⟨(R Z1866 u98 98),Z6136,(R Z1866 u98 98),(R Z1866 u98 98)⟩,⟨Z2646,Z6977,Z2646,Z2646⟩⟩,⟨⟨(R u65 Z450 65),Z3852,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R (R Z1275 u9 9) u17 17),Z5563,(R (R Z1275 u9 9) u17 17),(R (R Z1275 u9 9) u17 17)⟩,⟨(R u48 Z2039 48),Z6328,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z2864,(R Z7224 u74 74),Z2864,Z2864⟩⟩,⟨⟨Z648,Z4939,Z648,Z648⟩,⟨(R u32 Z1432 32),Z5726,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2232,Z6528,Z2232,Z2232⟩,⟨Z3109,(R (R Z7434 u34 34) u98 98),Z3109,Z3109⟩⟩,⟨⟨(R (R Z905 u17 17) u50 50),Z5152,(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,⟨(R u32 Z1574 32),Z5870,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u48 Z2363 48),(R (R Z6721 u34 34) u98 98),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3328,(R (R Z7578 u34 34) u98 98),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R Z295 u66 66),Z3647,(R (R Z7752 u34 34) u98 98),(R Z295 u66 66)⟩,⟨Z1148,Z5374,Z1148,Z1148⟩,⟨(R (R Z1922 u97 97) u117 117),(R Z6176 u74 74),(R (R Z1922 u97 97) u117 117),(R (R Z1922 u97 97) u117 117)⟩,⟨(R u53 (R u49 Z2682 49) 53),Z7010,(R u53 (R u49 Z2682 49) 53),(R u53 (R u49 Z2682 49) 53)⟩⟩,⟨⟨Z522,Z3875,Z522,Z522⟩,⟨Z1324,Z5603,Z1324,Z1324⟩,⟨Z2083,Z6384,Z2083,Z2083⟩,⟨(R (R Z2970 u50 50) u57 57),(R (R (R Z7252 u34 34) u74 74) u98 98),(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩⟩,⟨⟨Z670,Z5056,Z670,Z670⟩,⟨Z1481,Z5748,Z1481,Z1481⟩,⟨(R u112 Z2269 112),Z6572,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨(R (R Z3157 u117 117) u121 121),(R (R Z7502 u34 34) u98 98),(R (R Z3157 u117 117) u121 121),(R (R Z3157 u117 117) u121 121)⟩⟩,⟨⟨(R (R (R Z988 u67 67) u81 81) u115 115),Z5211,(R (R (R Z988 u67 67) u81 81) u115 115),(R (R (R Z988 u67 67) u81 81) u115 115)⟩,⟨(R u96 Z1606 96),Z5966,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u48 Z2408 48),Z6799,(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3399,(R (R Z7633 u34 34) u98 98),Z3399,Z3399⟩⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z40 1) 2),Z3460,Z7662,(R u2 (R u1 Z40 1) 2)⟩,⟨Z1037,Z5261,Z1037,Z1037⟩,⟨(R u96 Z1652 96),Z6048,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u48 Z2466 48),Z6859,(R u48 Z2466 48),(R u48 Z2466 48)⟩⟩,⟨⟨Z346,Z3716,Z7810,Z346⟩,⟨Z1192,Z5432,Z1192,Z1192⟩,⟨Z1993,Z6244,Z1993,Z1993⟩,⟨Z2774,(R (R Z7128 u34 34) u98 98),Z2774,Z2774⟩⟩,⟨⟨(R Z564 u67 67),Z4773,(R Z564 u67 67),(R Z564 u67 67)⟩,⟨Z1381,Z5679,Z1381,Z1381⟩,⟨Z2159,Z6444,Z2159,Z2159⟩,⟨(R (R Z3023 u51 51) u57 57),(R (R Z7322 u34 34) u98 98),(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩⟩,⟨⟨Z740,Z5091,Z740,Z740⟩,⟨Z1511,Z5816,Z1511,Z1511⟩,⟨Z2318,Z6632,Z2318,Z2318⟩,⟨Z3210,(R (R Z7526 u34 34) u98 98),Z3210,Z3210⟩⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),Z3527,(R (R Z7690 u34 34) u98 98),(R (R Z191 u66 66) u67 67)⟩,⟨Z1095,Z5293,Z1095,Z1095⟩,⟨(R (R (R Z1817 u67 67) u97 97) u115 115),Z6092,(R (R (R Z1817 u67 67) u97 97) u115 115),(R (R (R Z1817 u67 67) u97 97) u115 115)⟩,⟨(R u112 Z2484 112),(R (R Z6936 u34 34) u98 98),(R u112 Z2484 112),(R u112 Z2484 112)⟩⟩,⟨⟨Z380,Z3823,Z380,Z380⟩,⟨(R u96 Z1229 96),Z5526,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2020,Z6284,Z2020,Z2020⟩,⟨Z2807,(R (R (R Z7205 u34 34) u74 74) u98 98),Z2807,Z2807⟩⟩,⟨⟨Z618,Z4878,Z618,Z618⟩,⟨Z1407,Z5705,Z1407,Z1407⟩,⟨Z2210,Z6486,Z2210,Z2210⟩,⟨Z3075,Z7376,Z3075,Z3075⟩⟩,⟨⟨Z775,Z5135,Z775,Z775⟩,⟨(R u32 Z1535 32),Z5854,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2343,Z6684,Z2343,Z2343⟩,⟨Z3264,Z7551,Z3264,Z3264⟩⟩⟩,⟨⟨⟨Z263,Z3589,(R (R Z7740 u34 34) u98 98),Z263⟩,⟨Z1131,Z5340,Z1131,Z1131⟩,⟨(R Z1870 u98 98),Z6148,(R Z1870 u98 98),(R Z1870 u98 98)⟩,⟨(R (R Z2650 u50 50) u51 51),Z6984,(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩⟩,⟨⟨Z471,Z3857,Z471,Z471⟩,⟨Z1281,Z5576,Z1281,Z1281⟩,⟨(R u48 Z2048 48),Z6340,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z2869,(R Z7230 u74 74),Z2869,Z2869⟩⟩,⟨⟨Z653,Z4980,Z653,Z653⟩,⟨(R u96 Z1446 96),Z5730,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2238,(R (R Z6540 u34 34) u98 98),Z2238,Z2238⟩,⟨(R u53 Z3119 53),(R (R Z7448 u34 34) u98 98),(R u53 Z3119 53),(R u53 Z3119 53)⟩⟩,⟨⟨(R u114 Z927 114),Z5173,(R u114 Z927 114),(R u114 Z927 114)⟩,⟨(R u32 Z1578 32),Z5879,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u112 Z2377 112),(R Z6753 u74 74),(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3337,(R (R Z7591 u34 34) u98 98),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R Z299 u66 66),Z3658,(R (R Z7756 u34 34) u98 98),(R Z299 u66 66)⟩,⟨Z1165,Z5389,Z1165,Z1165⟩,⟨Z1953,(R Z6190 u74 74),Z1953,Z1953⟩,⟨(R u53 (R u49 Z2692 49) 53),Z7014,(R u53 (R u49 Z2692 49) 53),(R u53 (R u49 Z2692 49) 53)⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z3879,(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨Z1335,Z5633,Z1335,Z1335⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),Z6400,(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨Z2985,(R (R (R Z7256 u34 34) u74 74) u98 98),Z2985,Z2985⟩⟩,⟨⟨Z678,Z5060,Z678,Z678⟩,⟨Z1485,Z5760,Z1485,Z1485⟩,⟨(R u112 Z2279 112),Z6584,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3165,Z7507,Z3165,Z3165⟩⟩,⟨⟨Z999,Z5223,Z999,Z999⟩,⟨(R u32 Z1628 32),(R (R Z5990 u34 34) u98 98),(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u112 Z2428 112),Z6810,(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3430,Z7637,Z3430,Z3430⟩⟩⟩⟩,⟨⟨⟨⟨(R u2 Z152 2),Z3488,Z7666,(R u2 Z152 2)⟩,⟨Z1041,Z5265,Z1041,Z1041⟩,⟨(R u96 Z1656 96),Z6056,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u112 Z2472 112),Z6874,(R u112 Z2472 112),(R u112 Z2472 112)⟩⟩,⟨⟨(R Z351 u67 67),Z3756,Z7839,(R Z351 u67 67)⟩,⟨Z1196,Z5456,Z1196,Z1196⟩,⟨Z2001,(R (R Z6254 u34 34) u98 98),Z2001,Z2001⟩,⟨(R u114 Z2778 114),(R (R Z7134 u34 34) u98 98),(R u114 Z2778 114),(R u114 Z2778 114)⟩⟩,⟨⟨Z569,Z4785,Z569,Z569⟩,⟨Z1390,Z5686,Z1390,Z1390⟩,⟨(R Z2183 u98 98),(R (R Z6454 u34 34) u98 98),(R Z2183 u98 98),(R Z2183 u98 98)⟩,⟨Z3035,Z7339,Z3035,Z3035⟩⟩,⟨⟨Z745,Z5103,Z745,Z745⟩,⟨Z1515,Z5826,Z1515,Z1515⟩,⟨Z2329,Z6646,Z2329,Z2329⟩,⟨Z3233,(R (R Z7530 u34 34) u98 98),Z3233,Z3233⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3534,(R (R Z7694 u34 34) u98 98),(R u65 Z226 65)⟩,⟨Z1114,Z5301,Z1114,Z1114⟩,⟨Z1843,Z6112,Z1843,Z1843⟩,⟨(R u114 (R u113 Z2550 113) 114),Z6951,(R u114 (R u113 Z2550 113) 114),(R u114 (R u113 Z2550 113) 114)⟩⟩,⟨⟨Z401,Z3830,Z401,Z401⟩,⟨(R u96 Z1238 96),Z5538,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2024,Z6296,Z2024,Z2024⟩,⟨Z2833,(R Z7210 u74 74),Z2833,Z2833⟩⟩,⟨⟨Z634,Z4908,Z634,Z634⟩,⟨Z1411,Z5711,Z1411,Z1411⟩,⟨Z2223,(R (R Z6496 u34 34) u98 98),Z2223,Z2223⟩,⟨Z3087,Z7403,Z3087,Z3087⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5140,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u96 Z1549 96),Z5859,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2347,Z6696,Z2347,Z2347⟩,⟨(R u48 (R u32 Z3284 32) 48),Z7563,(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩⟩,⟨⟨⟨Z277,Z3616,(R (R Z7744 u34 34) u98 98),Z277⟩,⟨Z1138,Z5359,Z1138,Z1138⟩,⟨(R u53 Z1885 53),Z6156,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u114 Z2668 114),(R (R Z6994 u34 34) u98 98),(R u114 Z2668 114),(R u114 Z2668 114)⟩⟩,⟨⟨Z475,Z3861,Z475,Z475⟩,⟨(R (R Z1302 u81 81) u121 121),Z5588,(R (R Z1302 u81 81) u121 121),(R (R Z1302 u81 81) u121 121)⟩,⟨(R u112 Z2064 112),Z6356,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z2890,(R Z7237 u74 74),Z2890,Z2890⟩⟩,⟨⟨Z658,Z4986,Z658,Z658⟩,⟨(R u96 Z1456 96),Z5740,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u48 Z2248 48),(R (R Z6548 u34 34) u98 98),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3135,Z7469,Z3135,Z3135⟩⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z5184,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨(R u32 Z1582 32),Z5942,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u112 Z2388 112),(R Z6757 u74 74),(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3385,(R (R Z7595 u34 34) u98 98),Z3385,Z3385⟩⟩⟩,⟨⟨⟨Z310,Z3679,(R (R Z7760 u34 34) u98 98),Z310⟩,⟨Z1177,Z5395,Z1177,Z1177⟩,⟨Z1960,(R Z6198 u74 74),Z1960,Z1960⟩,⟨(R u53 (R u49 Z2699 49) 53),(R Z7041 u74 74),(R u53 (R u49 Z2699 49) 53),(R u53 (R u49 Z2699 49) 53)⟩⟩,⟨⟨Z542,Z3883,Z542,Z542⟩,⟨Z1342,Z5649,Z1342,Z1342⟩,⟨Z2116,(R (R Z6410 u34 34) u98 98),Z2116,Z2116⟩,⟨(R u114 Z2989 114),(R Z7271 u74 74),(R u114 Z2989 114),(R u114 Z2989 114)⟩⟩,⟨⟨Z695,Z5064,Z695,Z695⟩,⟨Z1497,Z5767,Z1497,Z1497⟩,⟨(R u112 Z2286 112),Z6600,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3176,(R (R Z7512 u34 34) u98 98),Z3176,Z3176⟩⟩,⟨⟨Z1015,Z5230,Z1015,Z1015⟩,⟨(R u32 Z1633 32),Z6012,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u112 Z2432 112),Z6828,(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3436,(R (R Z7644 u34 34) u98 98),Z3436,Z3436⟩⟩⟩⟩,⟨⟨⟨⟨Z161,Z3501,Z7679,Z161⟩,⟨Z1071,Z5277,Z1071,Z1071⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),Z6066,(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2476 112),(R Z6901 u74 74),(R u112 Z2476 112),(R u112 Z2476 112)⟩⟩,⟨⟨Z356,Z3761,Z356,Z356⟩,⟨Z1200,Z5461,Z1200,Z1200⟩,⟨Z2009,Z6268,Z2009,Z2009⟩,⟨Z2787,(R (R (R Z7178 u34 34) u74 74) u98 98),Z2787,Z2787⟩⟩,⟨⟨Z591,Z4812,Z591,Z591⟩,⟨Z1397,Z5695,Z1397,Z1397⟩,⟨(R (R Z2187 u74 74) u98 98),Z6468,(R (R Z2187 u74 74) u98 98),(R (R Z2187 u74 74) u98 98)⟩,⟨(R Z3048 u121 121),(R (R Z7354 u34 34) u98 98),(R Z3048 u121 121),(R Z3048 u121 121)⟩⟩,⟨⟨Z749,Z5110,Z749,Z749⟩,⟨(R u32 Z1520 32),Z5831,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2333,Z6660,Z2333,Z2333⟩,⟨Z3251,Z7539,Z3251,Z3251⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3557,Z7713,(R u65 Z233 65)⟩,⟨Z1122,Z5306,Z1122,Z1122⟩,⟨Z1852,Z6122,Z1852,Z1852⟩,⟨(R u114 (R u113 Z2557 113) 114),(R (R Z6961 u34 34) u98 98),(R u114 (R u113 Z2557 113) 114),(R u114 (R u113 Z2557 113) 114)⟩⟩,⟨⟨(R u65 Z443 65),Z3847,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u96 Z1245 96),Z5550,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2028,(R (R Z6310 u34 34) u98 98),Z2028,Z2028⟩,⟨(R Z2838 u115 115),(R (R (R Z7217 u34 34) u74 74) u98 98),(R Z2838 u115 115),(R Z2838 u115 115)⟩⟩,⟨⟨(R (R Z644 u5 5) u9 9),Z4924,(R (R Z644 u5 5) u9 9),(R (R Z644 u5 5) u9 9)⟩,⟨(R u32 Z1425 32),Z5716,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2228,Z6512,Z2228,Z2228⟩,⟨Z3104,Z7422,Z3104,Z3104⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5144,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u96 Z1559 96),Z5864,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u48 Z2352 48),Z6710,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨(R u112 (R u96 Z3310 96) 112),Z7573,(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩⟩,⟨⟨⟨Z288,Z3620,(R (R Z7748 u34 34) u98 98),Z288⟩,⟨Z1142,Z5365,Z1142,Z1142⟩,⟨Z1912,Z6164,Z1912,Z1912⟩,⟨Z2672,(R (R Z6999 u34 34) u98 98),Z2672,Z2672⟩⟩,⟨⟨(R u2 Z479 2),Z3866,(R u2 Z479 2),(R u2 Z479 2)⟩,⟨Z1307,Z5593,Z1307,Z1307⟩,⟨(R u112 Z2071 112),Z6372,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z2958,(R (R (R Z7248 u34 34) u74 74) u98 98),Z2958,Z2958⟩⟩,⟨⟨Z665,Z5001,Z665,Z665⟩,⟨Z1466,Z5744,Z1466,Z1466⟩,⟨(R u48 Z2255 48),(R (R Z6558 u34 34) u98 98),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨(R (R Z3153 u117 117) u121 121),Z7493,(R (R Z3153 u117 117) u121 121),(R (R Z3153 u117 117) u121 121)⟩⟩,⟨⟨(R (R Z983 u67 67) u81 81),Z5191,(R (R Z983 u67 67) u81 81),(R (R Z983 u67 67) u81 81)⟩,⟨(R u96 Z1602 96),Z5956,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u48 Z2403 48),(R (R Z6783 u34 34) u98 98),(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3393,Z7609,Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R (R Z326 u3 3) u5 5),Z3699,(R (R Z7764 u34 34) u98 98),(R (R Z326 u3 3) u5 5)⟩,⟨Z1184,Z5413,Z1184,Z1184⟩,⟨(R Z1973 u98 98),(R Z6214 u74 74),(R Z1973 u98 98),(R Z1973 u98 98)⟩,⟨(R u53 Z2736 53),(R (R Z7058 u34 34) u98 98),(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨Z550,Z4738,Z550,Z550⟩,⟨(R Z1357 u74 74),Z5658,(R Z1357 u74 74),(R Z1357 u74 74)⟩,⟨(R (R Z2134 u97 97) u121 121),Z6424,(R (R Z2134 u97 97) u121 121),(R (R Z2134 u97 97) u121 121)⟩,⟨(R Z2995 u121 121),(R Z7286 u74 74),(R Z2995 u121 121),(R Z2995 u121 121)⟩⟩,⟨⟨(R Z720 u74 74),Z5068,(R Z720 u74 74),(R Z720 u74 74)⟩,⟨Z1501,Z5784,Z1501,Z1501⟩,⟨Z2305,Z6608,Z2305,Z2305⟩,⟨Z3184,Z7518,Z3184,Z3184⟩⟩,⟨⟨Z1021,Z5247,Z1021,Z1021⟩,⟨(R u96 Z1644 96),Z6020,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2436 112),(R (R Z6840 u34 34) u98 98),(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3445,(R (R Z7648 u34 34) u98 98),Z3445,Z3445⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u2 (R u1 Z36 1) 2),Z3452,Z7659,(R u2 (R u1 Z36 1) 2)⟩,⟨Z1029,Z5258,Z1029,Z1029⟩,⟨(R u96 Z1649 96),(R Z6036 u74 74),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u48 Z2461 48),(R (R Z6846 u34 34) u98 98),(R u48 Z2461 48),(R u48 Z2461 48)⟩⟩,⟨⟨Z336,Z3708,Z7775,Z336⟩,⟨Z1189,Z5423,Z1189,Z1189⟩,⟨Z1989,(R Z6228 u74 74),Z1989,Z1989⟩,⟨Z2754,Z7110,Z2754,Z2754⟩⟩,⟨⟨(R Z560 u67 67),Z4763,(R Z560 u67 67),(R Z560 u67 67)⟩,⟨Z1375,Z5669,Z1375,Z1375⟩,⟨Z2146,Z6436,Z2146,Z2146⟩,⟨Z3018,Z7312,Z3018,Z3018⟩⟩,⟨⟨Z737,Z5075,Z737,Z737⟩,⟨Z1508,Z5810,Z1508,Z1508⟩,⟨Z2313,Z6625,Z2313,Z2313⟩,⟨Z3206,(R (R Z7523 u34 34) u98 98),Z3206,Z3206⟩⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u67 67),Z3512,Z7687,(R (R Z188 u66 66) u67 67)⟩,⟨(R (R Z1091 u81 81) u117 117),Z5288,(R (R Z1091 u81 81) u117 117),(R (R Z1091 u81 81) u117 117)⟩,⟨(R (R Z1813 u67 67) u97 97),Z6084,(R (R Z1813 u67 67) u97 97),(R (R Z1813 u67 67) u97 97)⟩,⟨(R u112 Z2481 112),(R Z6910 u74 74),(R u112 Z2481 112),(R u112 Z2481 112)⟩⟩,⟨⟨Z377,Z3794,Z377,Z377⟩,⟨(R u32 Z1218 32),Z5487,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2017,Z6278,Z2017,Z2017⟩,⟨Z2797,(R Z7202 u74 74),Z2797,Z2797⟩⟩,⟨⟨(R Z614 u74 74),Z4863,(R Z614 u74 74),(R Z614 u74 74)⟩,⟨Z1404,Z5701,Z1404,Z1404⟩,⟨Z2205,Z6480,Z2205,Z2205⟩,⟨Z3054,(R (R Z7361 u34 34) u98 98),Z3054,Z3054⟩⟩,⟨⟨Z772,Z5127,Z772,Z772⟩,⟨(R u32 Z1532 32),Z5849,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2340,Z6676,Z2340,Z2340⟩,⟨Z3260,Z7545,Z3260,Z3260⟩⟩⟩,⟨⟨⟨Z247,Z3566,(R (R Z7737 u34 34) u98 98),Z247⟩,⟨Z1128,Z5312,Z1128,Z1128⟩,⟨(R Z1867 u98 98),Z6140,(R Z1867 u98 98),(R Z1867 u98 98)⟩,⟨Z2647,Z6978,Z2647,Z2647⟩⟩,⟨⟨(R u65 Z452 65),Z3854,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z5572,(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨(R u48 Z2044 48),Z6332,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z2865,(R Z7226 u74 74),Z2865,Z2865⟩⟩,⟨⟨Z650,Z4953,Z650,Z650⟩,⟨(R u96 Z1440 96),Z5727,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2235,Z6532,Z2235,Z2235⟩,⟨(R u53 Z3113 53),(R (R Z7444 u34 34) u98 98),(R u53 Z3113 53),(R u53 Z3113 53)⟩⟩,⟨⟨Z920,Z5160,Z920,Z920⟩,⟨(R u32 Z1575 32),Z5871,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u48 Z2364 48),Z6736,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3331,(R (R Z7588 u34 34) u98 98),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R Z296 u66 66),Z3649,(R (R Z7753 u34 34) u98 98),(R Z296 u66 66)⟩,⟨Z1160,Z5376,Z1160,Z1160⟩,⟨(R (R Z1923 u97 97) u117 117),(R Z6178 u74 74),(R (R Z1923 u97 97) u117 117),(R (R Z1923 u97 97) u117 117)⟩,⟨(R u53 (R u49 Z2686 49) 53),Z7011,(R u53 (R u49 Z2686 49) 53),(R u53 (R u49 Z2686 49) 53)⟩⟩,⟨⟨Z531,Z3876,Z531,Z531⟩,⟨Z1327,Z5624,Z1327,Z1327⟩,⟨Z2084,Z6388,Z2084,Z2084⟩,⟨(R (R Z2971 u50 50) u57 57),(R (R (R Z7253 u34 34) u74 74) u98 98),(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩⟩,⟨⟨Z671,Z5057,Z671,Z671⟩,⟨Z1482,Z5749,Z1482,Z1482⟩,⟨(R u112 Z2273 112),Z6576,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3158,Z7503,Z3158,Z3158⟩⟩,⟨⟨Z989,Z5217,Z989,Z989⟩,⟨(R u96 Z1607 96),Z5974,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u48 Z2409 48),Z6801,(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3424,Z7634,Z3424,Z3424⟩⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z41 1) 2),Z3462,Z7663,(R u2 (R u1 Z41 1) 2)⟩,⟨Z1038,Z5262,Z1038,Z1038⟩,⟨(R u96 Z1653 96),Z6050,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u48 Z2467 48),Z6860,(R u48 Z2467 48),(R u48 Z2467 48)⟩⟩,⟨⟨(R Z347 u67 67),Z3719,Z7811,(R Z347 u67 67)⟩,⟨Z1193,Z5436,Z1193,Z1193⟩,⟨Z1996,Z6248,Z1996,Z1996⟩,⟨Z2775,(R (R Z7129 u34 34) u98 98),Z2775,Z2775⟩⟩,⟨⟨Z565,Z4775,Z565,Z565⟩,⟨Z1383,Z5681,Z1383,Z1383⟩,⟨(R Z2162 u34 34),Z6448,(R Z2162 u34 34),(R Z2162 u34 34)⟩,⟨(R (R Z3025 u51 51) u57 57),Z7324,(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩⟩,⟨⟨Z741,Z5097,Z741,Z741⟩,⟨Z1512,Z5823,Z1512,Z1512⟩,⟨Z2326,Z6636,Z2326,Z2326⟩,⟨Z3211,(R (R Z7527 u34 34) u98 98),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R Z193 u66 66),Z3528,(R (R Z7691 u34 34) u98 98),(R Z193 u66 66)⟩,⟨Z1101,Z5294,Z1101,Z1101⟩,⟨Z1818,(R Z6102 u74 74),Z1818,Z1818⟩,⟨(R u112 Z2485 112),Z6947,(R u112 Z2485 112),(R u112 Z2485 112)⟩⟩,⟨⟨Z385,Z3827,Z385,Z385⟩,⟨(R u96 Z1232 96),Z5529,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2021,Z6288,Z2021,Z2021⟩,⟨Z2821,(R Z7206 u74 74),Z2821,Z2821⟩⟩,⟨⟨Z621,Z4900,Z621,Z621⟩,⟨Z1408,Z5706,Z1408,Z1408⟩,⟨Z2212,Z6488,Z2212,Z2212⟩,⟨Z3077,Z7394,Z3077,Z3077⟩⟩,⟨⟨Z777,Z5137,Z777,Z777⟩,⟨(R u96 Z1546 96),Z5855,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2344,Z6686,Z2344,Z2344⟩,⟨(R u48 (R u32 Z3274 32) 48),Z7557,(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩⟩,⟨⟨⟨Z267,Z3613,(R (R Z7741 u34 34) u98 98),Z267⟩,⟨Z1133,Z5345,Z1133,Z1133⟩,⟨Z1871,Z6150,Z1871,Z1871⟩,⟨(R (R Z2651 u50 50) u51 51),Z6987,(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩⟩,⟨⟨Z472,Z3858,Z472,Z472⟩,⟨Z1283,Z5583,Z1283,Z1283⟩,⟨(R u48 Z2050 48),Z6344,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z2870,(R Z7233 u74 74),Z2870,Z2870⟩⟩,⟨⟨Z654,Z4982,Z654,Z654⟩,⟨(R u96 Z1450 96),Z5731,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2239,(R (R Z6542 u34 34) u98 98),Z2239,Z2239⟩,⟨(R u53 Z3120 53),(R (R Z7449 u34 34) u98 98),(R u53 Z3120 53),(R u53 Z3120 53)⟩⟩,⟨⟨(R (R Z930 u66 66) u81 81),Z5178,(R (R Z930 u66 66) u81 81),(R (R Z930 u66 66) u81 81)⟩,⟨(R u32 Z1579 32),Z5883,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u112 Z2378 112),(R (R (R Z6754 u34 34) u74 74) u98 98),(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3339,(R (R Z7592 u34 34) u98 98),Z3339,Z3339⟩⟩⟩,⟨⟨⟨Z300,Z3660,(R (R Z7757 u34 34) u98 98),Z300⟩,⟨Z1167,Z5391,Z1167,Z1167⟩,⟨Z1954,(R Z6192 u74 74),Z1954,Z1954⟩,⟨(R u53 (R u49 Z2693 49) 53),Z7015,(R u53 (R u49 Z2693 49) 53),(R u53 (R u49 Z2693 49) 53)⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z3880,(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨Z1337,Z5634,Z1337,Z1337⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),Z6402,(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨(R u114 Z2986 114),(R Z7267 u74 74),(R u114 Z2986 114),(R u114 Z2986 114)⟩⟩,⟨⟨Z679,Z5061,Z679,Z679⟩,⟨Z1486,Z5764,Z1486,Z1486⟩,⟨(R u112 Z2280 112),Z6588,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3166,Z7508,Z3166,Z3166⟩⟩,⟨⟨Z1005,Z5224,Z1005,Z1005⟩,⟨(R u32 Z1629 32),(R (R Z5992 u34 34) u98 98),(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u112 Z2429 112),(R (R Z6819 u34 34) u98 98),(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3432,Z7640,Z3432,Z3432⟩⟩⟩⟩,⟨⟨⟨⟨Z158,Z3493,Z7672,Z158⟩,⟨Z1042,Z5266,Z1042,Z1042⟩,⟨(R u96 Z1657 96),Z6060,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u112 Z2473 112),Z6877,(R u112 Z2473 112),(R u112 Z2473 112)⟩⟩,⟨⟨(R Z352 u67 67),Z3758,Z7845,(R Z352 u67 67)⟩,⟨Z1197,Z5458,Z1197,Z1197⟩,⟨Z2002,(R (R Z6256 u34 34) u98 98),Z2002,Z2002⟩,⟨(R u114 Z2779 114),(R (R Z7135 u34 34) u98 98),(R u114 Z2779 114),(R u114 Z2779 114)⟩⟩,⟨⟨Z586,Z4799,Z586,Z586⟩,⟨Z1394,Z5692,Z1394,Z1394⟩,⟨(R (R Z2184 u74 74) u98 98),(R (R Z6456 u34 34) u98 98),(R (R Z2184 u74 74) u98 98),(R (R Z2184 u74 74) u98 98)⟩,⟨Z3044,Z7342,Z3044,Z3044⟩⟩,⟨⟨Z746,Z5104,Z746,Z746⟩,⟨Z1516,Z5827,Z1516,Z1516⟩,⟨Z2330,Z6648,Z2330,Z2330⟩,⟨Z3234,Z7531,Z3234,Z3234⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3536,(R (R Z7695 u34 34) u98 98),(R u65 Z227 65)⟩,⟨Z1116,Z5303,Z1116,Z1116⟩,⟨(R Z1844 u34 34),Z6116,(R Z1844 u34 34),(R Z1844 u34 34)⟩,⟨(R u114 (R u113 Z2552 113) 114),Z6952,(R u114 (R u113 Z2552 113) 114),(R u114 (R u113 Z2552 113) 114)⟩⟩,⟨⟨Z403,Z3831,Z403,Z403⟩,⟨(R u96 Z1241 96),Z5541,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2025,Z6300,Z2025,Z2025⟩,⟨(R (R Z2834 u115 115) u117 117),(R Z7211 u74 74),(R (R Z2834 u115 115) u117 117),(R (R Z2834 u115 115) u117 117)⟩⟩,⟨⟨(R (R Z639 u5 5) u9 9),Z4910,(R (R Z639 u5 5) u9 9),(R (R Z639 u5 5) u9 9)⟩,⟨Z1412,Z5712,Z1412,Z1412⟩,⟨Z2224,Z6500,Z2224,Z2224⟩,⟨Z3099,Z7404,Z3099,Z3099⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5141,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u96 Z1556 96),Z5860,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u48 Z2349 48),Z6698,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨(R u112 (R u96 Z3300 96) 112),(R (R Z7568 u34 34) u98 98),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩⟩,⟨⟨⟨Z281,Z3617,(R (R Z7745 u34 34) u98 98),Z281⟩,⟨Z1139,Z5360,Z1139,Z1139⟩,⟨Z1899,Z6158,Z1899,Z1899⟩,⟨(R u114 Z2669 114),(R (R Z6996 u34 34) u98 98),(R u114 Z2669 114),(R u114 Z2669 114)⟩⟩,⟨⟨(R u2 Z476 2),Z3862,(R u2 Z476 2),(R u2 Z476 2)⟩,⟨(R (R Z1304 u81 81) u121 121),Z5589,(R (R Z1304 u81 81) u121 121),(R (R Z1304 u81 81) u121 121)⟩,⟨(R u112 Z2065 112),(R (R Z6362 u34 34) u98 98),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z2891,(R (R (R Z7238 u34 34) u74 74) u98 98),Z2891,Z2891⟩⟩,⟨⟨Z659,Z4987,Z659,Z659⟩,⟨(R u96 Z1457 96),Z5741,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u48 Z2249 48),(R (R Z6550 u34 34) u98 98),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3141,Z7489,Z3141,Z3141⟩⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z5185,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨(R u96 Z1599 96),Z5943,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u112 Z2389 112),(R (R Z6769 u34 34) u98 98),(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3386,(R (R Z7596 u34 34) u98 98),Z3386,Z3386⟩⟩⟩,⟨⟨⟨Z320,Z3680,(R (R Z7761 u34 34) u98 98),Z320⟩,⟨Z1178,Z5404,Z1178,Z1178⟩,⟨Z1970,(R Z6200 u74 74),Z1970,Z1970⟩,⟨(R u53 (R u49 Z2700 49) 53),(R (R (R Z7043 u34 34) u74 74) u98 98),(R u53 (R u49 Z2700 49) 53),(R u53 (R u49 Z2700 49) 53)⟩⟩,⟨⟨Z544,Z3884,Z544,Z544⟩,⟨(R Z1354 u74 74),Z5651,(R Z1354 u74 74),(R Z1354 u74 74)⟩,⟨Z2122,(R (R Z6412 u34 34) u98 98),Z2122,Z2122⟩,⟨(R u114 Z2990 114),(R Z7273 u74 74),(R u114 Z2990 114),(R u114 Z2990 114)⟩⟩,⟨⟨Z697,Z5065,Z697,Z697⟩,⟨Z1498,Z5775,Z1498,Z1498⟩,⟨(R u112 Z2287 112),Z6602,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3180,Z7513,Z3180,Z3180⟩⟩,⟨⟨Z1016,Z5236,Z1016,Z1016⟩,⟨(R u32 Z1638 32),Z6014,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u112 Z2433 112),(R (R Z6829 u34 34) u98 98),(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3437,(R (R Z7645 u34 34) u98 98),Z3437,Z3437⟩⟩⟩⟩,⟨⟨⟨⟨Z184,Z3503,Z7680,Z184⟩,⟨Z1076,Z5280,Z1076,Z1076⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),Z6070,(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2477 112),(R Z6905 u74 74),(R u112 Z2477 112),(R u112 Z2477 112)⟩⟩,⟨⟨Z357,Z3762,Z357,Z357⟩,⟨(R u32 Z1206 32),Z5462,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨Z2010,Z6270,Z2010,Z2010⟩,⟨(R u53 Z2789 53),(R Z7180 u74 74),(R u53 Z2789 53),(R u53 Z2789 53)⟩⟩,⟨⟨Z599,Z4817,Z599,Z599⟩,⟨Z1400,Z5696,Z1400,Z1400⟩,⟨(R (R Z2188 u74 74) u98 98),Z6472,(R (R Z2188 u74 74) u98 98),(R (R Z2188 u74 74) u98 98)⟩,⟨(R (R Z3049 u115 115) u121 121),(R (R Z7357 u34 34) u98 98),(R (R Z3049 u115 115) u121 121),(R (R Z3049 u115 115) u121 121)⟩⟩,⟨⟨Z761,Z5116,Z761,Z761⟩,⟨(R u32 Z1521 32),Z5832,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2335,Z6664,Z2335,Z2335⟩,⟨Z3252,Z7540,Z3252,Z3252⟩⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3559,(R (R Z7733 u34 34) u98 98),(R u65 Z237 65)⟩,⟨Z1124,Z5307,Z1124,Z1124⟩,⟨Z1853,Z6124,Z1853,Z1853⟩,⟨(R u114 (R Z2574 u98 98) 114),(R (R Z6972 u34 34) u98 98),(R u114 (R Z2574 u98 98) 114),(R u114 (R Z2574 u98 98) 114)⟩⟩,⟨⟨(R u65 Z446 65),Z3848,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u96 Z1247 96),Z5560,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2029,Z6316,Z2029,Z2029⟩,⟨(R (R Z2839 u115 115) u117 117),(R Z7218 u74 74),(R (R Z2839 u115 115) u117 117),(R (R Z2839 u115 115) u117 117)⟩⟩,⟨⟨Z645,Z4926,Z645,Z645⟩,⟨(R u32 Z1426 32),Z5720,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2229,Z6516,Z2229,Z2229⟩,⟨Z3105,(R (R Z7424 u34 34) u98 98),Z3105,Z3105⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5145,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u96 Z1560 96),Z5865,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u48 Z2360 48),Z6712,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3320,Z7575,Z3320,Z3320⟩⟩⟩,⟨⟨⟨Z289,Z3642,(R (R Z7749 u34 34) u98 98),Z289⟩,⟨Z1143,Z5368,Z1143,Z1143⟩,⟨(R (R Z1918 u97 97) u117 117),Z6166,(R (R Z1918 u97 97) u117 117),(R (R Z1918 u97 97) u117 117)⟩,⟨Z2673,(R (R Z7000 u34 34) u98 98),Z2673,Z2673⟩⟩,⟨⟨Z512,Z3868,Z512,Z512⟩,⟨Z1315,Z5595,Z1315,Z1315⟩,⟨(R u112 Z2073 112),Z6376,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z2959,(R (R (R Z7249 u34 34) u74 74) u98 98),Z2959,Z2959⟩⟩,⟨⟨Z666,Z5007,Z666,Z666⟩,⟨Z1476,Z5745,Z1476,Z1476⟩,⟨(R u48 Z2259 48),(R (R Z6560 u34 34) u98 98),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨(R Z3154 u121 121),Z7496,(R Z3154 u121 121),(R Z3154 u121 121)⟩⟩,⟨⟨(R (R Z984 u81 81) u115 115),Z5192,(R (R Z984 u81 81) u115 115),(R (R Z984 u81 81) u115 115)⟩,⟨(R u96 Z1603 96),Z5958,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u48 Z2404 48),Z6788,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3394,Z7611,Z3394,Z3394⟩⟩⟩,⟨⟨⟨Z328,Z3701,(R (R Z7765 u34 34) u98 98),Z328⟩,⟨Z1185,Z5414,Z1185,Z1185⟩,⟨Z1974,(R Z6216 u74 74),Z1974,Z1974⟩,⟨(R u53 Z2737 53),Z7084,(R u53 Z2737 53),(R u53 Z2737 53)⟩⟩,⟨⟨Z551,Z4751,Z551,Z551⟩,⟨(R Z1358 u74 74),Z5660,(R Z1358 u74 74),(R Z1358 u74 74)⟩,⟨(R (R Z2135 u97 97) u121 121),Z6426,(R (R Z2135 u97 97) u121 121),(R (R Z2135 u97 97) u121 121)⟩,⟨Z2999,(R Z7289 u74 74),Z2999,Z2999⟩⟩,⟨⟨Z721,Z5069,Z721,Z721⟩,⟨Z1502,Z5785,Z1502,Z1502⟩,⟨Z2308,Z6609,Z2308,Z2308⟩,⟨Z3189,Z7519,Z3189,Z3189⟩⟩,⟨⟨Z1023,Z5252,Z1023,Z1023⟩,⟨(R u96 Z1645 96),Z6022,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2437 112),(R (R Z6841 u34 34) u98 98),(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3446,(R (R Z7649 u34 34) u98 98),Z3446,Z3446⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u2 (R u1 Z37 1) 2),Z3454,Z7660,(R u2 (R u1 Z37 1) 2)⟩,⟨Z1031,Z5259,Z1031,Z1031⟩,⟨(R u96 Z1650 96),Z6040,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u48 Z2462 48),(R (R Z6847 u34 34) u98 98),(R u48 Z2462 48),(R u48 Z2462 48)⟩⟩,⟨⟨Z340,Z3710,Z7802,Z340⟩,⟨Z1190,Z5427,Z1190,Z1190⟩,⟨Z1990,Z6236,Z1990,Z1990⟩,⟨(R u114 Z2771 114),Z7114,(R u114 Z2771 114),(R u114 Z2771 114)⟩⟩,⟨⟨(R Z562 u67 67),Z4767,(R Z562 u67 67),(R Z562 u67 67)⟩,⟨Z1376,Z5671,Z1376,Z1376⟩,⟨Z2155,Z6440,Z2155,Z2155⟩,⟨(R (R Z3020 u51 51) u57 57),Z7315,(R (R Z3020 u51 51) u57 57),(R (R Z3020 u51 51) u57 57)⟩⟩,⟨⟨Z738,Z5077,Z738,Z738⟩,⟨Z1509,Z5813,Z1509,Z1509⟩,⟨Z2314,Z6626,Z2314,Z2314⟩,⟨Z3207,(R (R Z7524 u34 34) u98 98),Z3207,Z3207⟩⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),Z3514,(R (R Z7688 u34 34) u98 98),(R (R Z189 u66 66) u67 67)⟩,⟨(R (R Z1093 u81 81) u117 117),Z5289,(R (R Z1093 u81 81) u117 117),(R (R Z1093 u81 81) u117 117)⟩,⟨(R (R (R Z1814 u67 67) u97 97) u115 115),Z6088,(R (R (R Z1814 u67 67) u97 97) u115 115),(R (R (R Z1814 u67 67) u97 97) u115 115)⟩,⟨(R u112 Z2482 112),(R Z6916 u74 74),(R u112 Z2482 112),(R u112 Z2482 112)⟩⟩,⟨⟨Z378,Z3799,Z378,Z378⟩,⟨(R u32 Z1219 32),Z5505,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2018,Z6280,Z2018,Z2018⟩,⟨(R u53 Z2801 53),(R Z7203 u74 74),(R u53 Z2801 53),(R u53 Z2801 53)⟩⟩,⟨⟨Z616,Z4868,Z616,Z616⟩,⟨Z1405,Z5702,Z1405,Z1405⟩,⟨Z2208,Z6482,Z2208,Z2208⟩,⟨Z3055,Z7372,Z3055,Z3055⟩⟩,⟨⟨Z773,Z5132,Z773,Z773⟩,⟨(R u32 Z1533 32),Z5852,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2341,Z6678,Z2341,Z2341⟩,⟨Z3261,Z7547,Z3261,Z3261⟩⟩⟩,⟨⟨⟨Z261,Z3572,(R (R Z7738 u34 34) u98 98),Z261⟩,⟨Z1129,Z5330,Z1129,Z1129⟩,⟨(R Z1868 u98 98),Z6142,(R Z1868 u98 98),(R Z1868 u98 98)⟩,⟨Z2648,(R (R Z6982 u34 34) u98 98),Z2648,Z2648⟩⟩,⟨⟨(R Z455 u74 74),Z3855,(R Z455 u74 74),(R Z455 u74 74)⟩,⟨(R (R (R Z1279 u9 9) u17 17) u57 57),Z5573,(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨(R u48 Z2045 48),Z6336,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z2866,(R Z7227 u74 74),Z2866,Z2866⟩⟩,⟨⟨Z651,Z4966,Z651,Z651⟩,⟨(R u96 Z1444 96),Z5728,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2236,(R (R Z6536 u34 34) u98 98),Z2236,Z2236⟩,⟨(R u53 Z3114 53),(R (R Z7445 u34 34) u98 98),(R u53 Z3114 53),(R u53 Z3114 53)⟩⟩,⟨⟨(R u114 Z922 114),Z5164,(R u114 Z922 114),(R u114 Z922 114)⟩,⟨(R u32 Z1576 32),Z5872,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u112 Z2375 112),(R Z6749 u74 74),(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3333,(R (R Z7589 u34 34) u98 98),Z3333,Z3333⟩⟩⟩,⟨⟨⟨Z297,Z3651,(R (R Z7754 u34 34) u98 98),Z297⟩,⟨Z1161,Z5378,Z1161,Z1161⟩,⟨Z1948,(R Z6180 u74 74),Z1948,Z1948⟩,⟨(R u53 (R u49 Z2687 49) 53),Z7012,(R u53 (R u49 Z2687 49) 53),(R u53 (R u49 Z2687 49) 53)⟩⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z3877,(R (R Z533 u3 3) u9 9),(R (R Z533 u3 3) u9 9)⟩,⟨Z1329,Z5629,Z1329,Z1329⟩,⟨(R (R Z2105 u9 9) u33 33),Z6392,(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,⟨(R u114 Z2983 114),(R (R (R Z7254 u34 34) u74 74) u98 98),(R u114 Z2983 114),(R u114 Z2983 114)⟩⟩,⟨⟨Z676,Z5058,Z676,Z676⟩,⟨Z1483,Z5751,Z1483,Z1483⟩,⟨(R u112 Z2274 112),Z6580,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3163,Z7504,Z3163,Z3163⟩⟩,⟨⟨Z992,Z5219,Z992,Z992⟩,⟨(R u96 Z1608 96),Z5978,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u48 Z2410 48),Z6802,(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3427,Z7635,Z3427,Z3427⟩⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z43 1) 2),Z3465,Z7664,(R u2 (R u1 Z43 1) 2)⟩,⟨Z1039,Z5263,Z1039,Z1039⟩,⟨(R u96 Z1654 96),Z6052,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u48 Z2468 48),Z6861,(R u48 Z2468 48),(R u48 Z2468 48)⟩⟩,⟨⟨(R Z348 u67 67),Z3724,Z7814,(R Z348 u67 67)⟩,⟨Z1194,Z5453,Z1194,Z1194⟩,⟨Z1997,Z6250,Z1997,Z1997⟩,⟨Z2776,(R (R Z7132 u34 34) u98 98),Z2776,Z2776⟩⟩,⟨⟨Z567,Z4779,Z567,Z567⟩,⟨Z1385,Z5683,Z1385,Z1385⟩,⟨Z2165,Z6452,Z2165,Z2165⟩,⟨Z3031,(R (R Z7333 u34 34) u98 98),Z3031,Z3031⟩⟩,⟨⟨Z742,Z5100,Z742,Z742⟩,⟨Z1513,Z5824,Z1513,Z1513⟩,⟨Z2327,Z6640,Z2327,Z2327⟩,⟨Z3222,(R (R Z7528 u34 34) u98 98),Z3222,Z3222⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3531,(R (R Z7692 u34 34) u98 98),(R u65 Z221 65)⟩,⟨Z1102,Z5297,Z1102,Z1102⟩,⟨Z1828,(R Z6104 u74 74),Z1828,Z1828⟩,⟨(R u112 Z2487 112),(R (R Z6949 u34 34) u98 98),(R u112 Z2487 112),(R u112 Z2487 112)⟩⟩,⟨⟨Z391,Z3828,Z391,Z391⟩,⟨(R u96 Z1235 96),Z5534,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2022,Z6290,Z2022,Z2022⟩,⟨Z2822,(R Z7207 u74 74),Z2822,Z2822⟩⟩,⟨⟨Z622,Z4903,Z622,Z622⟩,⟨Z1409,Z5707,Z1409,Z1409⟩,⟨Z2217,Z6492,Z2217,Z2217⟩,⟨Z3078,Z7400,Z3078,Z3078⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5138,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u96 Z1547 96),Z5856,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2345,Z6688,Z2345,Z2345⟩,⟨(R u48 (R u32 Z3280 32) 48),Z7559,(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩⟩,⟨⟨⟨Z275,Z3614,(R (R Z7742 u34 34) u98 98),Z275⟩,⟨Z1134,Z5353,Z1134,Z1134⟩,⟨Z1873,Z6152,Z1873,Z1873⟩,⟨(R (R Z2652 u50 50) u51 51),(R (R Z6992 u34 34) u98 98),(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩⟩,⟨⟨(R u2 Z473 2),Z3859,(R u2 Z473 2),(R u2 Z473 2)⟩,⟨Z1286,Z5585,Z1286,Z1286⟩,⟨(R u112 Z2058 112),Z6348,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z2873,(R Z7234 u74 74),Z2873,Z2873⟩⟩,⟨⟨Z656,Z4983,Z656,Z656⟩,⟨(R u96 Z1451 96),Z5733,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2240,(R (R Z6544 u34 34) u98 98),Z2240,Z2240⟩,⟨Z3121,(R (R Z7450 u34 34) u98 98),Z3121,Z3121⟩⟩,⟨⟨Z936,Z5180,Z936,Z936⟩,⟨(R u32 Z1580 32),(R Z5887 u74 74),(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u112 Z2385 112),(R Z6755 u74 74),(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3341,(R (R Z7593 u34 34) u98 98),Z3341,Z3341⟩⟩⟩,⟨⟨⟨Z308,Z3672,(R (R Z7758 u34 34) u98 98),Z308⟩,⟨Z1172,Z5393,Z1172,Z1172⟩,⟨Z1958,(R (R (R Z6194 u34 34) u74 74) u98 98),Z1958,Z1958⟩,⟨(R u53 (R u49 Z2694 49) 53),Z7027,(R u53 (R u49 Z2694 49) 53),(R u53 (R u49 Z2694 49) 53)⟩⟩,⟨⟨Z539,Z3881,Z539,Z539⟩,⟨Z1338,Z5637,Z1338,Z1338⟩,⟨Z2110,Z6404,Z2110,Z2110⟩,⟨(R u114 Z2987 114),(R Z7268 u74 74),(R u114 Z2987 114),(R u114 Z2987 114)⟩⟩,⟨⟨Z680,Z5062,Z680,Z680⟩,⟨Z1488,Z5765,Z1488,Z1488⟩,⟨(R u112 Z2281 112),Z6596,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3167,Z7509,Z3167,Z3167⟩⟩,⟨⟨Z1008,Z5227,Z1008,Z1008⟩,⟨(R u32 Z1631 32),Z6004,(R u32 Z1631 32),(R u32 Z1631 32)⟩,⟨(R u112 Z2430 112),Z6822,(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3433,Z7641,Z3433,Z3433⟩⟩⟩⟩,⟨⟨⟨⟨Z159,Z3495,Z7677,Z159⟩,⟨Z1044,Z5267,Z1044,Z1044⟩,⟨(R u96 Z1658 96),(R (R Z6062 u34 34) u98 98),(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u112 Z2474 112),(R (R Z6891 u34 34) u98 98),(R u112 Z2474 112),(R u112 Z2474 112)⟩⟩,⟨⟨Z353,Z3759,Z7850,Z353⟩,⟨Z1198,Z5459,Z1198,Z1198⟩,⟨Z2004,Z6260,Z2004,Z2004⟩,⟨Z2780,Z7148,Z2780,Z2780⟩⟩,⟨⟨Z588,Z4802,Z588,Z588⟩,⟨Z1395,Z5693,Z1395,Z1395⟩,⟨(R Z2185 u74 74),Z6458,(R Z2185 u74 74),(R Z2185 u74 74)⟩,⟨(R (R Z3046 u115 115) u121 121),(R (R Z7343 u34 34) u98 98),(R (R Z3046 u115 115) u121 121),(R (R Z3046 u115 115) u121 121)⟩⟩,⟨⟨Z747,Z5106,Z747,Z747⟩,⟨Z1517,Z5828,Z1517,Z1517⟩,⟨Z2331,Z6652,Z2331,Z2331⟩,⟨Z3235,Z7534,Z3235,Z3235⟩⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3553,(R (R Z7696 u34 34) u98 98),(R u65 Z231 65)⟩,⟨Z1119,Z5304,Z1119,Z1119⟩,⟨Z1850,Z6118,Z1850,Z1850⟩,⟨(R u114 (R u113 Z2553 113) 114),Z6954,(R u114 (R u113 Z2553 113) 114),(R u114 (R u113 Z2553 113) 114)⟩⟩,⟨⟨Z404,Z3832,Z404,Z404⟩,⟨(R u96 Z1242 96),Z5543,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2026,Z6304,Z2026,Z2026⟩,⟨(R (R Z2835 u115 115) u117 117),(R Z7213 u74 74),(R (R Z2835 u115 115) u117 117),(R (R Z2835 u115 115) u117 117)⟩⟩,⟨⟨(R (R Z640 u5 5) u9 9),Z4916,(R (R Z640 u5 5) u9 9),(R (R Z640 u5 5) u9 9)⟩,⟨(R u32 Z1419 32),Z5713,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2225,Z6504,Z2225,Z2225⟩,⟨Z3101,Z7410,Z3101,Z3101⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5142,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u96 Z1557 96),Z5861,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u48 Z2350 48),Z6700,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨(R u112 (R u96 Z3306 96) 112),Z7570,(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩⟩,⟨⟨⟨Z282,Z3618,(R (R Z7746 u34 34) u98 98),Z282⟩,⟨Z1140,Z5362,Z1140,Z1140⟩,⟨Z1901,Z6160,Z1901,Z1901⟩,⟨(R u114 Z2670 114),(R (R Z6997 u34 34) u98 98),(R u114 Z2670 114),(R u114 Z2670 114)⟩⟩,⟨⟨(R u2 Z477 2),Z3863,(R u2 Z477 2),(R u2 Z477 2)⟩,⟨(R (R Z1305 u81 81) u121 121),Z5590,(R (R Z1305 u81 81) u121 121),(R (R Z1305 u81 81) u121 121)⟩,⟨(R u112 Z2067 112),(R (R Z6364 u34 34) u98 98),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z2892,(R Z7239 u74 74),Z2892,Z2892⟩⟩,⟨⟨Z660,Z4989,Z660,Z660⟩,⟨(R u96 Z1458 96),Z5742,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u48 Z2253 48),(R (R Z6552 u34 34) u98 98),(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3147,Z7490,Z3147,Z3147⟩⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z5186,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨(R u96 Z1600 96),Z5951,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u112 Z2390 112),Z6771,(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3388,Z7607,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R (R Z321 u3 3) u5 5),Z3684,(R (R Z7762 u34 34) u98 98),(R (R Z321 u3 3) u5 5)⟩,⟨Z1180,Z5405,Z1180,Z1180⟩,⟨(R Z1971 u98 98),(R Z6204 u74 74),(R Z1971 u98 98),(R Z1971 u98 98)⟩,⟨(R u53 Z2705 53),(R Z7045 u74 74),(R u53 Z2705 53),(R u53 Z2705 53)⟩⟩,⟨⟨Z545,Z3885,Z545,Z545⟩,⟨Z1355,Z5652,Z1355,Z1355⟩,⟨(R (R Z2130 u97 97) u121 121),Z6416,(R (R Z2130 u97 97) u121 121),(R (R Z2130 u97 97) u121 121)⟩,⟨Z2991,(R Z7274 u74 74),Z2991,Z2991⟩⟩,⟨⟨Z705,Z5066,Z705,Z705⟩,⟨Z1499,Z5776,Z1499,Z1499⟩,⟨Z2292,Z6604,Z2292,Z2292⟩,⟨Z3181,Z7514,Z3181,Z3181⟩⟩,⟨⟨Z1017,Z5240,Z1017,Z1017⟩,⟨(R u32 Z1642 32),Z6016,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2434 112),Z6831,(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3439,(R (R Z7646 u34 34) u98 98),Z3439,Z3439⟩⟩⟩⟩,⟨⟨⟨⟨Z185,Z3505,Z7681,Z185⟩,⟨Z1082,Z5284,Z1082,Z1082⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),Z6072,(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2478 112),(R Z6906 u74 74),(R u112 Z2478 112),(R u112 Z2478 112)⟩⟩,⟨⟨Z359,Z3763,Z359,Z359⟩,⟨(R u32 Z1209 32),Z5463,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z2014,Z6272,Z2014,Z2014⟩,⟨(R u53 Z2790 53),(R Z7182 u74 74),(R u53 Z2790 53),(R u53 Z2790 53)⟩⟩,⟨⟨Z600,Z4821,Z600,Z600⟩,⟨Z1401,Z5697,Z1401,Z1401⟩,⟨Z2189,Z6474,Z2189,Z2189⟩,⟨(R Z3050 u115 115),(R (R Z7358 u34 34) u98 98),(R Z3050 u115 115),(R Z3050 u115 115)⟩⟩,⟨⟨Z764,Z5120,Z764,Z764⟩,⟨(R u32 Z1522 32),Z5834,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2336,Z6668,Z2336,Z2336⟩,⟨Z3254,Z7541,Z3254,Z3254⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3560,(R (R Z7734 u34 34) u98 98),(R u65 Z238 65)⟩,⟨Z1125,Z5308,Z1125,Z1125⟩,⟨Z1854,Z6128,Z1854,Z1854⟩,⟨Z2628,Z6974,Z2628,Z2628⟩⟩,⟨⟨(R u65 Z447 65),Z3849,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1254,Z5561,Z1254,Z1254⟩,⟨(R u48 Z2032 48),Z6320,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z2840,(R Z7219 u74 74),Z2840,Z2840⟩⟩,⟨⟨Z646,Z4932,Z646,Z646⟩,⟨(R u32 Z1430 32),Z5723,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2230,Z6520,Z2230,Z2230⟩,⟨(R u53 Z3107 53),Z7427,(R u53 Z3107 53),(R u53 Z3107 53)⟩⟩,⟨⟨Z883,Z5146,Z883,Z883⟩,⟨(R u96 Z1561 96),Z5868,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u48 Z2361 48),Z6713,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3322,Z7576,Z3322,Z3322⟩⟩⟩,⟨⟨⟨Z293,Z3644,(R (R Z7750 u34 34) u98 98),Z293⟩,⟨Z1145,Z5369,Z1145,Z1145⟩,⟨(R Z1919 u97 97),Z6168,(R Z1919 u97 97),(R Z1919 u97 97)⟩,⟨Z2674,Z7001,Z2674,Z2674⟩⟩,⟨⟨Z518,Z3873,Z518,Z518⟩,⟨Z1316,Z5597,Z1316,Z1316⟩,⟨(R u112 Z2074 112),Z6378,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z2962,(R (R (R Z7250 u34 34) u74 74) u98 98),Z2962,Z2962⟩⟩,⟨⟨Z667,Z5028,Z667,Z667⟩,⟨Z1479,Z5746,Z1479,Z1479⟩,⟨(R u48 Z2260 48),(R (R Z6564 u34 34) u98 98),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨(R Z3155 u117 117),Z7498,(R Z3155 u117 117),(R Z3155 u117 117)⟩⟩,⟨⟨(R (R (R Z985 u67 67) u81 81) u115 115),Z5197,(R (R (R Z985 u67 67) u81 81) u115 115),(R (R (R Z985 u67 67) u81 81) u115 115)⟩,⟨(R u96 Z1604 96),(R Z5962 u74 74),(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u48 Z2405 48),(R (R Z6796 u34 34) u98 98),(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3395,Z7626,Z3395,Z3395⟩⟩⟩,⟨⟨⟨Z329,Z3703,(R (R Z7766 u34 34) u98 98),Z329⟩,⟨Z1186,Z5416,Z1186,Z1186⟩,⟨(R Z1975 u98 98),(R Z6218 u74 74),(R Z1975 u98 98),(R Z1975 u98 98)⟩,⟨Z2748,(R (R Z7085 u34 34) u98 98),Z2748,Z2748⟩⟩,⟨⟨Z554,Z4754,Z554,Z554⟩,⟨(R Z1359 u74 74),Z5661,(R Z1359 u74 74),(R Z1359 u74 74)⟩,⟨Z2136,Z6428,Z2136,Z2136⟩,⟨Z3005,(R (R Z7297 u34 34) u98 98),Z3005,Z3005⟩⟩,⟨⟨(R Z723 u74 74),Z5070,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨Z1503,Z5787,Z1503,Z1503⟩,⟨Z2310,Z6612,Z2310,Z2310⟩,⟨Z3190,Z7520,Z3190,Z3190⟩⟩,⟨⟨Z1024,Z5253,Z1024,Z1024⟩,⟨(R u96 Z1646 96),Z6026,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u48 Z2456 48),(R (R Z6843 u34 34) u98 98),(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3447,(R (R Z7650 u34 34) u98 98),Z3447,Z3447⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35837 ok35837)
