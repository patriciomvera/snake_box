import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H4_R1_H4_R1_H1_R1_H1_R1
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
private def s18695 : Store4 := (node (node (node (node (node (node (lf 1155209) (lf 9371927868729675431980) (lf 1155209) (lf 1155209)) (node (lf 12416622761) (lf 1157552660871446598) (lf 12416622761) (lf 12416622761)) (lf 14967070927) (lf 3342687)) (node (node (lf 113261375897743) (lf 9298276015816687157320) (lf 113261375897743) (lf 113261375897743)) (node (lf 178125984563269) (lf 945837291111596052) (lf 178125984563269) (lf 178125984563269)) (lf 132507057873101) (lf 7600833256674315042832)) (node (node (lf 8117414157133615890572) (lf 88519813840904) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 130306960629963) (lf 945863679390810162) (lf 130306960629963) (lf 130306960629963)) (lf 17047683286) (lf 7822194192156302082076)) (node (node (lf 1417261) (lf 17247977494) (lf 1417261) (lf 1417261)) (lf 119311441748167) (lf 3440925) (lf 9371783745845017919518))) (node (node (node (lf 319503) (lf 9150512897748741242926) (lf 319503) (lf 319503)) (node (lf 12752216218) (lf 1157555961688080488) (lf 12752216218) (lf 12752216218)) (lf 1810649) (lf 3309935)) (node (node (lf 14295441557) (lf 9298140911126400680014) (lf 14295441557) (lf 14295441557)) (node (lf 14362984647) (lf 8187625494) (lf 14362984647) (lf 14362984647)) (lf 69826572574767) (lf 9298077826646756917264)) (node (node (lf 270367) (lf 891801246301208588) (lf 270367) (lf 270367)) (node (lf 100949364644900102929432590) (lf 115456908869682) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 69827243499579) (lf 7527109337371195686940)) (node (node (lf 25841409253391) (lf 141297579933722) (lf 25841409253391) (lf 25841409253391)) (lf 14564368585) (lf 3162411) (lf 7379481348182792060968))) (node (node (node (lf 13490135177) (lf 8043699252721969889338) (lf 13490135177) (lf 13490135177)) (node (lf 4228341807) (lf 945830694041829384) (lf 4228341807) (lf 4228341807)) (lf 1941733) (lf 3219847)) (node (node (lf 84628054252200188107210760) (lf 9298276025712291807322) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 128106595131529) (lf 891797393312661530) (lf 128106595131529) (lf 128106595131529)) (lf 1144046262788145326) (lf 7822194189957278826520)) (node (node (lf 12148088997) (lf 891801246435426318) (lf 12148088997) (lf 12148088997)) (lf 5436448785) (lf 1056895) (lf 8043744272225569259548)) (node (node (lf 7583703057) (lf 1157552658723962918) (lf 7583703057) (lf 7583703057)) (lf 120410684874907) (lf 3440961) (lf 8855419032465845207080))) (node (node (node (lf 13758734477) (lf 9298276008120105762874) (lf 13758734477) (lf 13758734477)) (node (lf 96718788214909369626001440) (lf 76974001635340) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (lf 1117024664621449416) (lf 5829873768000938803216)) (node (node (lf 119859250954395) (lf 88519813021704) (lf 119859250954395) (lf 119859250954395)) (node (lf 119860593524939) (lf 891803990382428198) (lf 119860593524939) (lf 119860593524939)) (lf 679987) (lf 6862900449926877265948)) (node (node (lf 128104447402149) (lf 141298250317846) (lf 128104447402149) (lf 128104447402149)) (lf 14631469267) (lf 3547567) (lf 9297942726354516951070)) (node (node (lf 846777897163456660) (lf 17247977514) (lf 846777897163456660) (lf 846777897163456660)) (lf 14832853205) (lf 3457357) (lf 7527172396562072010796)))) (node (node (node (node (lf 1220749) (lf 9372080991117006307372) (lf 1220749) (lf 1220749)) (node (lf 34638576050203) (lf 108862456676422) (lf 34638576050203) (lf 34638576050203)) (lf 14966972575) (lf 3473761)) (node (node (lf 82209907429036952849072140) (lf 9298086866831360507980) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 125907840344261) (lf 84665750994966) (lf 125907840344261) (lf 125907840344261)) (lf 132507057823917) (lf 7527055287578597376016)) (node (node (lf 52228882915351) (lf 1157506477490077708) (lf 52228882915351) (lf 52228882915351)) (node (lf 8707854109071898132676) (lf 107760327360562) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 1693423836756377656) (lf 6715398554930970476572)) (node (node (lf 59926403915789) (lf 88521021210650) (lf 59926403915789) (lf 59926403915789)) (lf 14430134471) (lf 3408159) (lf 8043708244528061857822))) (node (node (node (lf 581671) (lf 9298239972726016966702) (lf 581671) (lf 581671)) (node (lf 8389107771) (lf 129753177604204) (lf 8389107771) (lf 8389107771)) (lf 1777873) (lf 3482023)) (node (node (lf 117110136348821) (lf 9298276019115222040654) (lf 117110136348821) (lf 117110136348821)) (node (lf 57729259987013) (lf 115454224252950) (lf 57729259987013) (lf 57729259987013)) (lf 1648379043718479918) (lf 5829873772398985314328)) (node (node (lf 1319071) (lf 1157554856002420748) (lf 1319071) (lf 1319071)) (node (lf 113813078204559) (lf 945864781586907206) (lf 113813078204559) (lf 113813078204559)) (lf 14020102025499227553884) (lf 8043618171436002656284)) (node (node (lf 91277957943850287122137102) (lf 1157533966891794468) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (lf 67626206978075) (lf 3326251) (lf 9297996775047603634216))) (node (node (node (lf 110512261243017) (lf 8855364999165921312826) (lf 110512261243017) (lf 110512261243017)) (node (lf 8523341879) (lf 891787501197901832) (lf 8523341879) (lf 8523341879)) (lf 1876133) (lf 3441021)) (node (node (lf 972878685320454292) (lf 9372081028500401651824) (lf 972878685320454292) (lf 972878685320454292)) (node (lf 8560226109437932765320) (lf 891797396802551834) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 62129722695729) (lf 7379535382582227583000)) (node (node (lf 100617059377319) (lf 1062938032275816462) (lf 100617059377319) (lf 100617059377319)) (lf 14027448525) (lf 2105599) (lf 9371927859933582409756)) (node (node (lf 11879686313) (lf 141298385240102) (lf 11879686313) (lf 11879686313)) (lf 999920078253801626) (lf 3547567) (lf 9372026945722454507560))) (node (node (node (lf 2080514063) (lf 9150503904843137646664) (lf 2080514063) (lf 2080514063)) (node (lf 2105535) (lf 945832895749701644) (lf 2105535) (lf 2105535)) (lf 1117024664621220008) (lf 7600761199080276983824)) (node (node (lf 33537051025429) (lf 88519813185544) (lf 33537051025429) (lf 33537051025429)) (node (lf 1679437) (lf 91267652796454) (lf 1679437) (lf 1679437)) (lf 16980418773) (lf 7822131141761518780444)) (node (node (lf 128104984289445) (lf 17247387670) (lf 128104984289445) (lf 128104984289445)) (lf 48933972254741) (lf 3375377) (lf 6863008537417445982238)) (node (node (lf 12416639143) (lf 141303082745906) (lf 12416639143) (lf 12416639143)) (lf 14832738461) (lf 3391829) (lf 9298059827641410191404)))) (node (node (node (node (lf 1613973) (lf 9371783754641110941742) (lf 1613973) (lf 1613973)) (node (lf 67623924949019) (lf 1157554860163170378) (lf 67623924949019) (lf 67623924949019)) (lf 761937) (lf 3211625)) (node (node (lf 7674638256168252850316) (lf 9371927886321861476428) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 14295867589) (lf 91262283989014) (lf 14295867589) (lf 14295867589)) (lf 130307497500845) (lf 9371783738148436525072)) (node (node (lf 86440483642843358226989070) (lf 1157509776025010188) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (node (lf 1695823) (lf 1062958370958917682) (lf 1695823) (lf 1695823)) (lf 8523849851) (lf 7600842270470639566876)) (node (node (lf 846773498580074636) (lf 909815645750247450) (lf 846773498580074636) (lf 846773498580074636)) (lf 8120901717) (lf 3227941) (lf 8855419026968287068190))) (node (node (node (lf 4899086345) (lf 9371864822732938641460) (lf 4899086345) (lf 4899086345)) (node (lf 4094009373) (lf 747672307484508168) (lf 4094009373) (lf 4094009373)) (lf 1712289) (lf 3375481)) (node (node (lf 30238650343447) (lf 9372026969911710318676) (lf 30238650343447) (lf 30238650343447)) (node (lf 99135754527527676485877828) (lf 8187691030) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (lf 140203907735759) (lf 8043483061248158040088)) (node (node (lf 1351717) (lf 88520215674894) (lf 1351717) (lf 1351717)) (node (lf 131405532684431) (lf 1062964968968519762) (lf 131405532684431) (lf 131405532684431)) (lf 14020102025498287898684) (lf 9371783744745506291740)) (node (node (lf 855780697969049742) (lf 1157555957124677668) (lf 855780697969049742) (lf 855780697969049742)) (lf 67626072629275) (lf 3359023) (lf 8855337967672552390696))) (node (node (node (lf 42333143965709) (lf 8043744288718243676218) (lf 42333143965709) (lf 42333143965709)) (node (lf 12819325103) (lf 1062926485121318924) (lf 12819325103) (lf 12819325103)) (lf 62129453998121) (lf 3359103)) (node (node (lf 32437673631771) (lf 141300800765985) (lf 32437673631771) (lf 32437673631771)) (node (lf 1663051) (lf 945846087204618276) (lf 1663051) (lf 1663051)) (lf 132507192107241) (lf 8855355973274968883224)) (node (node (lf 1384489) (lf 88520618328084) (lf 1384489) (lf 1384489)) (lf 16174948557) (lf 3187075) (lf 7379454321087469649950)) (node (node (lf 3959857203) (lf 141300532297770) (lf 3959857203) (lf 3959857203)) (lf 6241869901) (lf 3342661) (lf 7527055302971760164908))) (node (node (node (lf 43433863553039) (lf 9150512912042392404040) (lf 43433863553039) (lf 43433863553039)) (node (lf 1515681) (lf 891790796242960398) (lf 1515681) (lf 1515681)) (lf 1941613) (lf 6862900443329807499280)) (node (node (lf 85837127663781805736280084) (lf 1157532865501102088) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 59928820162629) (lf 945847189400862758) (lf 59928820162629) (lf 59928820162629)) (lf 138555109966004) (lf 9150296715071022415900)) (node (node (lf 8560118009301034123428) (lf 141300532297750) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 14832804051) (lf 3522833) (lf 7527109338470707314718)) (node (node (lf 3825639449) (lf 1157536168062566468) (lf 3825639449) (lf 3825639449)) (lf 6376087583) (lf 3424599) (lf 8855355984270085161004)))) (node (node (node (node (lf 188425) (lf 9371846805035894243374) (lf 188425) (lf 188425)) (node (lf 12752224443) (lf 1157554860700041298) (lf 12752224443) (lf 12752224443)) (lf 1827037) (lf 3309933)) (node (node (lf 29139004497941) (lf 9298276018015710412876) (lf 29139004497941) (lf 29139004497941)) (node (lf 5839069255) (lf 1062940778772611094) (lf 5839069255) (lf 5839069255)) (lf 9298240007368015970476) (lf 9150485859658302554128)) (node (node (lf 999903581619609754) (lf 141296639754252) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 61028197556239) (lf 111058862293042) (lf 61028197556239) (lf 61028197556239)) (lf 8389615675) (lf 6863008536317934354460)) (node (node (lf 1062952877763625100) (lf 1157552657918656538) (lf 1062952877763625100) (lf 1062952877763625100)) (lf 8120901657) (lf 3162407) (lf 9298239963929923944478))) (node (node (node (lf 40134926082057) (lf 9372080995515052818484) (lf 40134926082057) (lf 40134926082057)) (node (lf 12685058221) (lf 74770146476040) (lf 12685058221) (lf 12685058221)) (lf 15906709733) (lf 3473785)) (node (node (lf 3691241495) (lf 9372081014206750490710) (lf 3691241495) (lf 3691241495)) (node (lf 110514274869385) (lf 115456908869654) (lf 110514274869385) (lf 110514274869385)) (lf 140203773485231) (lf 7379454317788934766616)) (node (node (lf 160532187676709) (lf 88520215904270) (lf 160532187676709) (lf 160532187676709)) (lf 8781650092566125265038) (lf 14093889002893577273406) (lf 9371864809538799108124)) (node (node (lf 7583703087) (lf 141298384584742) (lf 7583703087) (lf 7583703087)) (lf 121510733439179) (lf 3227961) (lf 9298077839840896450600))) (node (node (node (lf 1207006484530167821) (lf 9298140900131284402234) (lf 1207006484530167821) (lf 1207006484530167821)) (node (lf 516145) (lf 882782497342373900) (lf 516145) (lf 516145)) (lf 136905372803273) (lf 3506559)) (node (node (lf 120407194837147) (lf 1157502079175065608) (lf 120407194837147) (lf 120407194837147)) (node (lf 181425459019851) (lf 891802894360690724) (lf 181425459019851) (lf 181425459019851)) (lf 9445818464106941382832) (lf 9372080980121890029592)) (node (node (lf 89464347790445215167578120) (lf 88520619147284) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (lf 1728595) (lf 3416479) (lf 9371720695450234617886)) (node (node (lf 29140480991253) (lf 129753177489450) (lf 29140480991253) (lf 29140480991253)) (lf 6241820701) (lf 3244363) (lf 7600896322462261133356))) (node (node (node (lf 95668115996815) (lf 8855419050058031251528) (lf 95668115996815) (lf 95668115996815)) (node (lf 2105505) (lf 945833995261329422) (lf 2105505) (lf 2105505)) (lf 68726792233005) (lf 9297870661063897497616)) (node (node (lf 121506572230805) (lf 1157536164036034568) (lf 121506572230805) (lf 121506572230805)) (node (lf 100344827939109294114947084) (lf 891820483057057834) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 17114800343) (lf 7379454319987958022172)) (node (node (lf 1342104577880981547) (lf 129753177489430) (lf 1342104577880981547) (lf 1342104577880981547)) (lf 8117540287063797563540) (lf 3473689) (lf 8043618172535514284062)) (node (node (lf 8120639513) (lf 107762945048644) (lf 8120639513) (lf 8120639513)) (lf 6375989279) (lf 3490139) (lf 8855364991469339918380))))) (node (node (node (node (node (lf 1220745) (lf 9298239971626505338924) (lf 1220745) (lf 1220745)) (node (lf 12416524441) (lf 1062958374515998790) (lf 12416524441) (lf 12416524441)) (lf 14967038159) (lf 3375457)) (node (node (lf 44531361882121) (lf 9372062992111659581512) (lf 44531361882121) (lf 44531361882121)) (node (lf 178126521434181) (lf 81372048146452) (lf 178126521434181) (lf 178126521434181)) (lf 132507057873069) (lf 8043555114444149587984)) (node (node (lf 1302559) (lf 141296371974152) (lf 1302559) (lf 1302559)) (node (lf 121509793849485) (lf 1044942872669356082) (lf 121509793849485) (lf 121509793849485)) (lf 17047683254) (lf 8043555121041219354652)) (node (node (lf 24741897609229) (lf 738678859909857306) (lf 24741897609229) (lf 24741897609229)) (lf 14564384979) (lf 3490077) (lf 8043681222930297585694))) (node (node (node (lf 581647) (lf 9298086850338686091310) (lf 581647) (lf 581647)) (node (lf 4094124085) (lf 127554154348648) (lf 4094124085) (lf 4094124085)) (lf 1810641) (lf 3408241)) (node (node (lf 117110136316053) (lf 9371927887421373104206) (lf 117110136316053) (lf 117110136316053)) (node (lf 1646665) (lf 107756703334422) (lf 1646665) (lf 1646665)) (lf 62129856700463) (lf 9371864802941729341456)) (node (node (lf 270365) (lf 1157533965281181708) (lf 270365) (lf 270365)) (node (lf 114912858300615) (lf 891820486546735172) (lf 114912858300615) (lf 114912858300615)) (lf 8255135803) (lf 7600896313666168111132)) (node (node (lf 61026049810471) (lf 1157516374705487908) (lf 61026049810471) (lf 61026049810471)) (lf 16711885013) (lf 3195179) (lf 8855220874082240544808))) (node (node (node (lf 13490266249) (lf 8855355991966666555450) (lf 13490266249) (lf 13490266249)) (node (lf 4228341791) (lf 1062924286098292744) (lf 4228341791) (lf 4228341791)) (lf 15906676933) (lf 3375485)) (node (node (lf 84628054252200188107194376) (lf 9372063002007264231514) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 128107132035209) (lf 891797393312727066) (lf 128107132035209) (lf 128107132035209)) (lf 62129856946281) (lf 8043555118842196099096)) (node (node (lf 12148121765) (lf 1157533965415399438) (lf 12148121765) (lf 12148121765)) (lf 7583965257) (lf 1056893) (lf 8855419025868775440412)) (node (node (lf 11879702697) (lf 1157554857747251238) (lf 11879702697) (lf 11879702697)) (lf 999920078253867210) (lf 3473729) (lf 9298140890235679752232))) (node (node (node (lf 112711552966797) (lf 9372062984415078187066) (lf 112711552966797) (lf 112711552966797)) (node (lf 1564861) (lf 8707754992490189996044) (lf 1564861) (lf 1564861)) (lf 1117024664621449384) (lf 6420169578360718196752)) (node (node (lf 119859250970779) (lf 725164211529007112) (lf 119859250970779) (lf 119859250970779)) (node (lf 128656686547147) (lf 891803990382493734) (lf 128656686547147) (lf 128656686547147)) (lf 16980582613) (lf 7379409283991684235292)) (node (node (lf 128104984289447) (lf 10804871190) (lf 128104984289447) (lf 128104984289447)) (lf 14631485651) (lf 3178765) (lf 6862999530218191224862)) (node (node (lf 1499191) (lf 108862456250418) (lf 1499191) (lf 1499191)) (lf 14832853197) (lf 3490125) (lf 8043681230626878980140)))) (node (node (node (node (lf 1351821) (lf 7600896323561772761134) (lf 1351821) (lf 1351821)) (node (lf 67624193450011) (lf 141300532723782) (lf 67624193450011) (lf 67624193450011)) (lf 778333) (lf 3490145)) (node (node (lf 82209907429036952849072136) (lf 8855392030659290234956) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 13758963909) (lf 84670582833174) (lf 13758963909) (lf 13758963909)) (lf 139104396091597) (lf 7379508356586416799760)) (node (node (lf 34636696870927) (lf 88520081457164) (lf 34636696870927) (lf 34636696870927)) (node (lf 8117504253868195217548) (lf 909835981346619442) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 13872528070709319761976) (lf 6862972507520915324956)) (node (node (lf 90673421238059478307651596) (lf 141297579343898) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (lf 14967038151) (lf 3490079) (lf 9298086841542593069086))) (node (node (node (lf 1122313) (lf 9372062977818008420398) (lf 1122313) (lf 1122313)) (node (lf 4094074925) (lf 141303082860652) (lf 4094074925) (lf 4094074925)) (lf 2105561) (lf 3506545)) (node (node (lf 14295670933) (lf 9372062995410194464846) (lf 14295670933) (lf 14295670933)) (node (lf 40136939708425) (lf 127550328553494) (lf 40136939708425) (lf 40136939708425)) (lf 1648386740299874350) (lf 6346382606463792283672)) (node (node (lf 1319069) (lf 1157555955514064908) (lf 1319069) (lf 1319069)) (node (lf 122609439694991) (lf 1062958371898753094) (lf 122609439694991) (lf 122609439694991)) (lf 14020102025499227553852) (lf 8855274910680699322396)) (node (node (lf 97318524477583) (lf 1157536165915082788) (lf 97318524477583) (lf 97318524477583)) (lf 67626341195803) (lf 3391789) (lf 9371783751342576058408))) (node (node (node (lf 900812294652559497) (lf 9298086856935755857978) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 4228243487) (lf 945830696726446088) (lf 4228243487) (lf 4228243487)) (lf 1908841) (lf 3473789)) (node (node (lf 972878685320454280) (lf 9372081032898448162936) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 8560262138234951729288) (lf 945840592331096090) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 111225898279995991998988336) (lf 8043618169236979400728)) (node (node (lf 11678318759) (lf 1157555955648282638) (lf 11678318759) (lf 11678318759)) (lf 14027448521) (lf 2105597) (lf 9372026939125384740892)) (node (node (lf 16174686381) (lf 10804936746) (lf 16174686381) (lf 16174686381)) (lf 990912328639266970) (lf 3178821) (lf 9298275998224501112872))) (node (node (node (lf 3154255887) (lf 9298077857433082495048) (lf 3154255887) (lf 3154255887)) (node (lf 1548465) (lf 78068681195534) (lf 1548465) (lf 1548465)) (lf 16040960235) (lf 8043483056850111528976)) (node (node (lf 51129237069845) (lf 141296371318792) (lf 51129237069845) (lf 51129237069845)) (node (lf 59928551710789) (lf 7453376409769309945894) (lf 59928551710789) (lf 59928551710789)) (lf 16980287669) (lf 7895918118056491204636)) (node (node (lf 128105521160357) (lf 107762944606230) (lf 128105521160357) (lf 128105521160357)) (lf 12544200349672429731860) (lf 3440913) (lf 7379517371482252951582)) (node (node (lf 12819292327) (lf 141303216980018) (lf 12819292327) (lf 12819292327)) (lf 6376087639) (lf 3424597) (lf 9371846803936382615596)))) (node (node (node (node (lf 1613989) (lf 7600959373956556062766) (lf 1613989) (lf 1613989)) (node (lf 67623924883483) (lf 1157555959674814538) (lf 67623924883483) (lf 67623924883483)) (lf 1056857) (lf 3178861)) (node (node (lf 7674638256168252850312) (lf 9150666036628746534988) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 15369609413) (lf 91262820859926) (lf 15369609413) (lf 15369609413)) (lf 139104127393965) (lf 7822320286348798918672)) (node (node (lf 86441664369572614550798350) (lf 738678858970333196) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 61028197556295) (lf 1071965570347876402) (lf 61028197556295) (lf 61028197556295)) (lf 69827377979483) (lf 8043564128240474112028)) (node (node (lf 1062952877965025444) (lf 1157536165243994138) (lf 1062952877965025444) (lf 1062952877965025444)) (lf 5973385241) (lf 3260709) (lf 9150566932148176764958))) (node (node (node (lf 22541666230281) (lf 9371873829932193398836) (lf 22541666230281) (lf 22541666230281)) (node (lf 8389107757) (lf 74770146312200) (lf 8389107757) (lf 8389107757)) (lf 9445732885817342951584) (lf 3408249)) (node (node (lf 47830836387863) (lf 9298276022413756923988) (lf 47830836387863) (lf 47830836387863)) (node (lf 99135754527527676485877768) (lf 107760327360534) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (lf 140203907735727) (lf 6862900447727854010392)) (node (node (lf 29140078370853) (lf 141296773808142) (lf 29140078370853) (lf 29140078370853)) (node (lf 8781650092566125297862) (lf 1071972168223277138) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 16980484285) (lf 8043681221830785957916)) (node (node (lf 1071961176731410598) (lf 90170759004196) (lf 1071961176731410598) (lf 1071961176731410598)) (lf 104576584825608357357961290) (lf 3277107) (lf 9298059825442386935848))) (node (node (node (lf 42334217707533) (lf 9371909862027747311674) (lf 42334217707533) (lf 42334217707533)) (node (lf 12819292319) (lf 76974001405964) (lf 12819292319) (lf 12819292319)) (lf 66527500509225) (lf 3383707)) (node (node (lf 50029859676187) (lf 141302814277665) (lf 50029859676187) (lf 50029859676187)) (node (lf 1486237360290627659) (lf 90168141168676) (lf 1486237360290627659) (lf 1486237360290627659)) (lf 132507057856689) (lf 9298077831044803428376)) (node (node (lf 22542605918217) (lf 909815645347594260) (lf 22542605918217) (lf 22542605918217)) (lf 14027432081) (lf 3252619) (lf 8043537107742221467678)) (node (node (lf 3959873587) (lf 141300800765994) (lf 3959873587) (lf 3959873587)) (lf 8389369947) (lf 3457353) (lf 7822230229749414133804))) (node (node (node (lf 43433863667727) (lf 9298086864632337252424) (lf 43433863667727) (lf 43433863667727)) (node (lf 2105529) (lf 945833992576712718) (lf 2105529) (lf 2105529)) (lf 68727060930637) (lf 7379409277394614468624)) (node (node (lf 85837127663781805736280076) (lf 891801246032773128) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 59929625468997) (lf 108856349179946) (lf 59929625468997) (lf 59929625468997)) (lf 138555109834932) (lf 9297870667660967264284)) (node (node (lf 8560118009301034123400) (lf 141300800765974) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 14295916741) (lf 3375385) (lf 7600896314765679738910)) (node (node (lf 8120639541) (lf 1157552660737228868) (lf 8120639541) (lf 8120639541)) (lf 8523604055) (lf 3539287) (lf 9150503889449974857772)))) (node (node (node (node (lf 319497) (lf 8855355985369596788782) (lf 319497) (lf 319497)) (node (lf 104466222637210) (lf 1157555960211685458) (lf 104466222637210) (lf 104466222637210)) (lf 1827025) (lf 3342701)) (node (node (lf 46731190542357) (lf 9372062994310682837068) (lf 46731190542357) (lf 46731190542357)) (node (lf 118211393167559) (lf 91267652698134) (lf 118211393167559) (lf 118211393167559)) (lf 9298240007367613317292) (lf 9298059812248247402512)) (node (node (lf 8191210140627843104910) (lf 88520081686540) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 61028197523471) (lf 1044950569250865202) (lf 61028197523471) (lf 61028197523471)) (lf 68727731871803) (lf 7379517370382741323804)) (node (node (lf 8707709976289488437388) (lf 1062938033081122842) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 14564384981) (lf 3309863) (lf 9372026940224896368670))) (node (node (node (lf 11342585993) (lf 8043618185729653817398) (lf 11342585993) (lf 11342585993)) (node (lf 16980091061) (lf 74774978314248) (lf 16980091061) (lf 16980091061)) (lf 1908965) (lf 3506553)) (node (node (lf 47832447049751) (lf 9150666044325327929434) (lf 47832447049751) (lf 47832447049751)) (node (lf 128107132035271) (lf 127551536955414) (lf 128107132035271) (lf 128107132035271)) (lf 140203773255855) (lf 6641602569237720039448)) (node (node (lf 99517413531813) (lf 141296774037518) (lf 99517413531813) (lf 99517413531813)) (lf 5436465169) (lf 115457138711704186097745982) (lf 8043708243428550230044)) (node (node (lf 3288702993) (lf 1157532867514368038) (lf 3288702993) (lf 3288702993)) (lf 121510733439131) (lf 3359035) (lf 9371864816135868874792))) (node (node (node (lf 13758505101) (lf 9371927876426256826426) (lf 13758505101) (lf 13758505101)) (node (lf 499769) (lf 891789696731332620) (lf 499769) (lf 499769)) (lf 136905372803241) (lf 3539327)) (node (node (lf 102265185861787) (lf 725157614459142152) (lf 102265185861787) (lf 102265185861787)) (node (lf 120410416455883) (lf 7748542328248197529636) (lf 120410416455883) (lf 120410416455883)) (lf 9445818463007429755056) (lf 6346391615862070296604)) (node (node (lf 89464347826477860678565896) (lf 88521021014038) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 120410953392339) (lf 3449251) (lf 6862972508620426952734)) (node (node (lf 11363464596172608667668) (lf 141303082745898) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 8389369933) (lf 3293515) (lf 8043618180232095678508))) (node (node (node (lf 113260302041231) (lf 9150666034429723279432) (lf 113260302041231) (lf 113260302041231)) (node (lf 9445588753034933305504) (lf 747678904554274836) (lf 9445588753034933305504) (lf 9445588753034933305504)) (lf 1639378441600868396) (lf 6420241635954756255760)) (node (node (lf 121506572230797) (lf 1157540562082611208) (lf 121506572230797) (lf 121506572230797)) (node (lf 100344827939109294114897932) (lf 108859839004714) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 17114800311) (lf 8043537106642709839900)) (node (node (lf 163830319906859) (lf 141303082745878) (lf 163830319906859) (lf 163830319906859)) (lf 48934106587159) (lf 3490073) (lf 8855274911780210950174)) (node (node (lf 94300641405253634983526424) (lf 141300398506052) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (lf 8523603999) (lf 3162463) (lf 9298086849239174463532))))) (node (node (node (node (node (lf 1351817) (lf 9372026947921477763116) (lf 1351817) (lf 1351817)) (node (lf 1531963) (lf 1157554859894734918) (lf 1531963) (lf 1531963)) (lf 14967038111) (lf 3408225)) (node (node (lf 44533509398537) (lf 9372081006510169096264) (lf 44533509398537) (lf 44533509398537)) (node (lf 178126521466949) (lf 891794098267668500) (lf 178126521466949) (lf 178126521466949)) (lf 139104127639725) (lf 9297933711458680799248)) (node (node (lf 17044242358287) (lf 725157614727577612) (lf 17044242358287) (lf 17044242358287)) (node (lf 130305886871693) (lf 1062957271447273522) (lf 130305886871693) (lf 130305886871693)) (lf 1693423836756508760) (lf 9297933718055750565916)) (node (node (lf 59926403964965) (lf 88521021145114) (lf 59926403964965) (lf 59926403964965)) (lf 14564384967) (lf 3522845) (lf 7600977379558972555294))) (node (node (node (lf 319511) (lf 9371873826633658515502) (lf 319511) (lf 319511)) (node (lf 4094124077) (lf 141302814425192) (lf 4094124077) (lf 4094124077)) (lf 2105565) (lf 3441009)) (node (node (lf 12147990677) (lf 9150666037728258162766) (lf 12147990677) (lf 12147990677)) (node (lf 44535120453701) (lf 108856349179926) (lf 44535120453701) (lf 44535120453701)) (lf 69826438094895) (lf 9372026932528314974224)) (node (node (lf 270361) (lf 1157536164304470028) (lf 270361) (lf 270361)) (node (lf 114912858300559) (lf 945863682075279428) (lf 114912858300559) (lf 114912858300559)) (lf 68727732019293) (lf 7822257242551085383708)) (node (node (lf 61027123585067) (lf 141298250367012) (lf 61027123585067) (lf 61027123585067)) (lf 14564368537) (lf 3244331) (lf 9150368779262130241576))) (node (node (node (lf 110511187435657) (lf 9371864826031473524794) (lf 110511187435657) (lf 110511187435657)) (node (lf 8523341883) (lf 74774978379784) (lf 8523341883) (lf 8523341883)) (lf 15906676901) (lf 3391869)) (node (node (lf 828750302635262088) (lf 9298276037806919712880) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 8560262142083443769540) (lf 945840589646479386) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 62129856946257) (lf 7379481339386699038744)) (node (node (lf 1368103) (lf 1157536164438687758) (lf 1368103) (lf 1368103)) (lf 5436416017) (lf 1056889) (lf 9150566931048665137180)) (node (node (lf 11879702673) (lf 1157555957258895398) (lf 11879702673) (lf 11879702673)) (lf 8191345281055680184474) (lf 3506497) (lf 9371927866530652176424))) (node (node (node (lf 918828892453732493) (lf 9372080998813587701818) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 1564849) (lf 891789700221157388) (lf 1564849) (lf 1564849)) (lf 1080992018976014504) (lf 6862891436130552741904)) (node (node (lf 1286173) (lf 738678858701897736) (lf 1286173) (lf 1286173)) (node (lf 128657491853515) (lf 909818389160411174) (lf 128657491853515) (lf 128657491853515)) (lf 16980582581) (lf 7526983236581629083676)) (node (node (lf 128105521160359) (lf 17247322134) (lf 128105521160359) (lf 128105521160359)) (lf 1744981) (lf 3244301) (lf 7379508364282998194206)) (node (node (lf 30239992635415) (lf 141301337702450) (lf 30239992635415) (lf 30239992635415)) (lf 16980353243) (lf 3359055) (lf 8855337969871575646252)))) (node (node (node (node (lf 1613965) (lf 8043618181331607306286) (lf 1613965) (lf 1613965)) (node (lf 32439015923739) (lf 1157540566511796298) (lf 32439015923739) (lf 32439015923739)) (lf 778321) (lf 3514795)) (node (node (lf 82209907429036952849055752) (lf 8855419052257054507084) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 14295834821) (lf 90163309215766) (lf 14295834821) (lf 14295834821)) (lf 139104396091565) (lf 8043618164838932889616)) (node (node (lf 52228882915343) (lf 141296639590412) (lf 52228882915343) (lf 52228882915343)) (node (lf 8707854109071898132620) (lf 945864778902454322) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 13872528070709319761976) (lf 7379481341585722294300)) (node (node (lf 90673421238059478307602444) (lf 882794047985975322) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (lf 999917878962176198) (lf 3178789) (lf 8043735266125826129950))) (node (node (node (lf 1677860873) (lf 8043618184630142189620) (lf 1677860873) (lf 1677860873)) (node (lf 4094074909) (lf 130852689231982) (lf 4094074909) (lf 4094074909)) (lf 1777825) (lf 3539313)) (node (node (lf 954862087519273109) (lf 9372081009808703979598) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 57729259986953) (lf 129749620244502) (lf 57729259986953) (lf 57729259986953)) (lf 140203907735787) (lf 6862891440528599253016)) (node (node (lf 1319065) (lf 88520082276364) (lf 1319065) (lf 1319065)) (node (lf 131405532717199) (lf 945866980610162762) (lf 131405532717199) (lf 131405532717199)) (lf 14020102025499227422780) (lf 9150422815860589019164)) (node (node (lf 105015105872015) (lf 1157552658589745188) (lf 105015105872015) (lf 105015105872015)) (lf 67626072694859) (lf 3457325) (lf 7527172394363048755240))) (node (node (node (lf 1155085) (lf 9371873833230728282170) (lf 1155085) (lf 1155085)) (node (lf 8523341871) (lf 747674506507763724) (lf 8523341871) (lf 8523341871)) (lf 66528037642313) (lf 3506557)) (node (node (lf 7969822190145161560200) (lf 88520082333708) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 8560262142083443769480) (lf 945846087204552740) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 111225898279995991730552880) (lf 9371783742546483036184)) (node (node (lf 12215189671) (lf 88520216494094) (lf 12215189671) (lf 12215189671)) (lf 16174948559) (lf 2105593) (lf 9372080982320913285148)) (node (node (lf 11879653521) (lf 17247387690) (lf 11879653521) (lf 11879653521)) (lf 999919527894007962) (lf 3227973) (lf 9372062974519473537064))) (node (node (node (lf 25840603766799) (lf 9371864833728054919240) (lf 25840603766799) (lf 25840603766799)) (node (lf 1548449) (lf 78073513033742) (lf 1548449) (lf 1548449)) (lf 15906726091) (lf 9371648630159615164432)) (node (node (lf 33537051025421) (lf 88519813251080) (lf 33537051025421) (lf 33537051025421)) (node (lf 42336231399437) (lf 891803993872318502) (lf 42336231399437) (lf 42336231399437)) (lf 15369674933) (lf 8043492070646436053020)) (node (node (lf 128104447385737) (lf 141300398063638) (lf 128104447385737) (lf 128104447385737)) (lf 12544200349672429617172) (lf 3457297) (lf 8043600158137004769310)) (node (node (lf 104465954168998) (lf 17247977522) (lf 104465954168998) (lf 104465954168998)) (lf 6376087631) (lf 3539285) (lf 7600977387255553949740)))) (node (node (node (node (lf 882795696851353736) (lf 8855337970971087274030) (lf 882795696851353736) (lf 882795696851353736)) (node (lf 94905178124558541550665754) (lf 141300801159242) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 729121) (lf 3195245)) (node (node (lf 7674638256168252833928) (lf 9298239989218691383372) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 1630279) (lf 882796790993436694) (lf 1630279) (lf 1630279)) (lf 9298240007368016167116) (lf 7896107262643771342864)) (node (node (lf 86441664369572614550765582) (lf 1157515273583230988) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 43435743043599) (lf 108859839004722) (lf 43435743043599) (lf 43435743043599)) (lf 69827377979451) (lf 6862999529118679597084)) (node (node (lf 1062946280693858444) (lf 945844442769276954) (lf 1062946280693858444) (lf 1062946280693858444)) (lf 8120901705) (lf 3309861) (lf 9298140884738121613342))) (node (node (node (lf 40133852274697) (lf 9298239976024551850036) (lf 40133852274697) (lf 40133852274697)) (node (lf 8389107741) (lf 891787497707847688) (lf 8389107741) (lf 8389107741)) (lf 1925349) (lf 3424633)) (node (node (lf 3691192343) (lf 9372081013107238862932) (lf 3691192343) (lf 3691192343)) (node (lf 99135754527527676485861384) (lf 108859839004694) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (lf 132507191861423) (lf 7379409281792660979736)) (node (node (lf 160531650773029) (lf 725164211931660302) (lf 160531650773029) (lf 160531650773029)) (lf 8191291231262545068174) (lf 1153060608667254972) (lf 9150485866255372320796)) (node (node (lf 1071961176731410574) (lf 141298251022372) (lf 1071961176731410574) (lf 1071961176731410574)) (lf 104576584825608357357895706) (lf 3424565) (lf 9371846801737359360040))) (node (node (node (lf 42334217805837) (lf 8855419042361449857082) (lf 42334217805837) (lf 42334217805837)) (node (lf 12819226783) (lf 7748371178268217606156) (lf 12819226783) (lf 12819226783)) (lf 1621357445551554600) (lf 3408255)) (node (node (lf 50031738724379) (lf 10805583994) (lf 50031738724379) (lf 50031738724379)) (node (lf 181424653697099) (lf 7748515306650433257508) (lf 181424653697099) (lf 181424653697099)) (lf 9445818464107210014896) (lf 9371873814539030609944)) (node (node (lf 57727112241189) (lf 1157552657516003348) (lf 57727112241189) (lf 57727112241189)) (lf 16174948553) (lf 3318163) (lf 6862963501421172195358)) (node (node (lf 1378133375436881971) (lf 141301337702442) (lf 1378133375436881971) (lf 1378133375436881971)) (lf 6241869853) (lf 3490121) (lf 7379535393577343860780))) (node (node (node (lf 113811198713999) (lf 9371873840927309676616) (lf 113811198713999) (lf 113811198713999)) (node (lf 1450145) (lf 78073513263118) (lf 1450145) (lf 1450145)) (lf 68727060930605) (lf 7526983229984559317008)) (node (node (lf 85837127663781805736230924) (lf 1157533965012746248) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 59928551661581) (lf 115454224252970) (lf 59928551661581) (lf 59928551661581)) (lf 136354744402100) (lf 9371657643955939688476)) (node (node (lf 8560118009301034107016) (lf 127554154201110) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 14295916693) (lf 3408153) (lf 7822257243650597011486)) (node (node (lf 3825541145) (lf 1157554859760517188) (lf 3825541145) (lf 3825541145)) (lf 6376054815) (lf 3359067) (lf 9298077842039919706156)))) (node (node (node (node (lf 581641) (lf 9298077843139431333934) (lf 581641) (lf 581641)) (node (lf 104466222637210) (lf 141301338030162) (lf 104466222637210) (lf 104466222637210)) (lf 2105567) (lf 3211631)) (node (node (lf 46732801155093) (lf 9372081008709192351820) (lf 46732801155093) (lf 46732801155093)) (node (lf 13826064583) (lf 3355787286) (lf 13826064583) (lf 13826064583)) (lf 1957999) (lf 7600977371862391160848)) (node (node (lf 999903581619609742) (lf 882794047046451212) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 61029271330831) (lf 1062964968028782642) (lf 61029271330831) (lf 61029271330831)) (lf 8523833435) (lf 8043600157037493141532)) (node (node (lf 1433647) (lf 1157555956453589018) (lf 1433647) (lf 1433647)) (lf 14564384969) (lf 3424553) (lf 9372080983420424912926))) (node (node (node (lf 13490069641) (lf 8043681238323460374586) (lf 13490069641) (lf 13490069641)) (node (lf 16980091053) (lf 882780298319118344) (lf 16980091053) (lf 16980091053)) (lf 15638241477) (lf 3539321)) (node (node (lf 13745439023113) (lf 9298239996915272777818) (lf 13745439023113) (lf 13745439023113)) (node (lf 114912455614601) (lf 129750560243734) (lf 114912455614601) (lf 114912455614601)) (lf 1144046262788374734) (lf 6862963498122637312024)) (node (node (lf 11611218085) (lf 882794047180668942) (lf 11611218085) (lf 11611218085)) (lf 5436448841) (lf 1153061708313116862) (lf 8043735265026314502172)) (node (node (lf 3288670225) (lf 1157533967026012198) (lf 3288670225) (lf 3288670225)) (lf 121510733373595) (lf 3375425) (lf 8855364989270316662824))) (node (node (node (lf 112711552868493) (lf 9298239979323086733370) (lf 112711552868493) (lf 112711552868493)) (node (lf 499761) (lf 945832893065084940) (lf 499761) (lf 499761)) (lf 132506789159081) (lf 7379382255796850196496)) (node (node (lf 119857371906203) (lf 725160912994074632) (lf 119857371906203) (lf 119857371906203)) (node (lf 129207314784459) (lf 8707809048879858073636) (lf 129207314784459) (lf 129207314784459)) (lf 1007699) (lf 6420178592157042720796)) (node (node (lf 97318121824421) (lf 141297579147286) (lf 97318121824421) (lf 97318121824421)) (lf 119861130461395) (lf 3482023) (lf 7379481342685233922078)) (node (node (lf 12685058213) (lf 141303216980010) (lf 12685058213) (lf 12685058213)) (lf 6241755165) (lf 3342667) (lf 8855274919476792344620))) (node (node (node (lf 113261375783055) (lf 9298239987019668127816) (lf 113261375783055) (lf 113261375783055)) (node (lf 1613893) (lf 81372047917076) (lf 1613893) (lf 1613893)) (lf 1639371844329504812) (lf 6862963493724590800912)) (node (node (lf 8117414157133615939732) (lf 1157552656710696968) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 130306155323595) (lf 115456908869674) (lf 130306155323595) (lf 130306155323595)) (lf 16711868599) (lf 6641602571436743295004)) (node (node (lf 163831125213227) (lf 141303216979990) (lf 163831125213227) (lf 163831125213227)) (lf 52232641470487) (lf 3522841) (lf 9150422816960100646942)) (node (node (lf 12416639145) (lf 1157536168196784198) (lf 12416639145) (lf 12416639145)) (lf 105785658223678075989245982) (lf 3293535) (lf 9371873825534146887724))))) (node (node (node (node (node (lf 1613961) (lf 9298276000423524368428) (lf 1613961) (lf 1613961)) (node (lf 67624059232283) (lf 1157555959406379078) (lf 67624059232283) (lf 67624059232283)) (lf 17114587343) (lf 3440993)) (node (node (lf 82208726765350394861289480) (lf 8855365009061525962828) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 117111747322053) (lf 945837293796212756) (lf 117111747322053) (lf 117111747322053)) (lf 130307900154029) (lf 9371720687753653223440)) (node (node (lf 34636696870935) (lf 725160913262510092) (lf 34636696870935) (lf 34636696870935)) (node (lf 130305886822541) (lf 1071964470836232242) (lf 130305886822541) (lf 130305886822541)) (lf 1693423836756508728) (lf 9371720694350722990108)) (node (node (lf 59926403964941) (lf 141297579278362) (lf 59926403964941) (lf 59926403964941)) (lf 14967038163) (lf 3359007) (lf 8043699237328807100446))) (node (node (node (lf 581655) (lf 9150666020136072118318) (lf 581655) (lf 581655)) (node (lf 4094124061) (lf 1157555961956515948) (lf 4094124061) (lf 4094124061)) (lf 1810593) (lf 3457393)) (node (node (lf 14295474325) (lf 9298239990318203011150) (lf 14295474325) (lf 14295474325)) (node (lf 48933166964805) (lf 111055640870934) (lf 48933166964805) (lf 48933166964805)) (lf 1648386740367253582) (lf 9372080975723843518480)) (node (node (lf 270353) (lf 1157552656979132428) (lf 270353) (lf 270353)) (node (lf 131405532717255) (lf 909835984567877702) (lf 131405532717255) (lf 131405532717255)) (lf 68727732019261) (lf 7896044218846057807900)) (node (node (lf 61026049810447) (lf 1157532867380150308) (lf 61026049810447) (lf 61026049810447)) (lf 1794139) (lf 3309867) (lf 8043618178033072422952))) (node (node (node (lf 110512261177481) (lf 8043708259921224646714) (lf 110512261177481) (lf 110512261177481)) (node (lf 4228309023) (lf 7453376393276635529224) (lf 4228309023) (lf 4228309023)) (lf 1876165) (lf 3416479)) (node (node (lf 972865490711117960) (lf 9372063014101892137072) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 7969930299079227113608) (lf 84670583029786) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 62129722695761) (lf 7379517368183718068248)) (node (node (lf 1324087980348211239) (lf 1157552657113350158) (lf 1324087980348211239) (lf 1324087980348211239)) (lf 7583965201) (lf 1056881) (lf 9298140883638609985564)) (node (node (lf 16174686383) (lf 91270270631974) (lf 16174686383) (lf 16174686383)) (lf 999920078253867162) (lf 3522881) (lf 9298239969427482083368))) (node (node (node (lf 1171471) (lf 8855355999663247949896) (lf 1171471) (lf 1171471)) (node (lf 1564833) (lf 8707809035685718540300) (lf 1564833) (lf 1564833)) (lf 1117020815994978472) (lf 7379400270195359711248)) (node (node (lf 15944730714125) (lf 1157516372826439688) (lf 15944730714125) (lf 15944730714125)) (node (lf 128657491869899) (lf 945847186716246054) (lf 128657491869899) (lf 128657491869899)) (lf 16711852213) (lf 7600770212876601507868)) (node (node (lf 128104447402121) (lf 10804936726) (lf 128104447402121) (lf 128104447402121)) (lf 46734814781461) (lf 3293453) (lf 8043591150937750011934)) (node (node (lf 11437260579666835947542) (lf 141302814277682) (lf 11437260579666835947542) (lf 11437260579666835947542)) (lf 14832804045) (lf 3457359) (lf 9150485875051465343020)))) (node (node (node (node (lf 1351829) (lf 8855274920576303972398) (lf 1351829) (lf 1351829)) (node (lf 67623924949035) (lf 1157552661139882058) (lf 67623924949035) (lf 67623924949035)) (lf 761945) (lf 3539297)) (node (node (lf 79724190736521) (lf 9150566957436944203852) (lf 79724190736521) (lf 79724190736521)) (node (lf 125908377247941) (lf 90168141053974) (lf 125908377247941) (lf 125908377247941)) (lf 132507057627309) (lf 9297996761853464100880)) (node (node (lf 52231030431771) (lf 725164211797442572) (lf 52231030431771) (lf 52231030431771)) (node (lf 8707854109071898083468) (lf 1044943972181000242) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 2040041) (lf 7527055294175667142684)) (node (node (lf 130303739076749) (lf 891801247240732698) (lf 130303739076749) (lf 130303739076749)) (lf 5973401625) (lf 3195173) (lf 8043744273325080887326))) (node (node (node (lf 2751602697) (lf 8855355988668131672116) (lf 2751602697) (lf 2751602697)) (node (lf 8389107765) (lf 141303217078382) (lf 8389107765) (lf 8389107765)) (lf 2105553) (lf 3252619)) (node (node (lf 2080579607) (lf 9298239993616737894484) (lf 2080579607) (lf 2080579607)) (node (lf 57729259970569) (lf 130849266090006) (lf 57729259970569) (lf 57729259970569)) (lf 132507192090799) (lf 7379400274593406222360)) (node (node (lf 1319057) (lf 141296640409612) (lf 1319057) (lf 1319057)) (node (lf 122609439662223) (lf 1044950570459005010) (lf 122609439662223) (lf 122609439662223)) (lf 114852675792889672121417788) (lf 9297996768450533867548)) (node (node (lf 131403384938639) (lf 1157554857613033508) (lf 131403384938639) (lf 131403384938639)) (lf 67626072694811) (lf 3506477) (lf 7600959370658021179432))) (node (node (node (lf 24740957921293) (lf 8043735281518988918842) (lf 24740957921293) (lf 24740957921293)) (node (lf 8523341855) (lf 76969169567756) (lf 8523341855) (lf 8523341855)) (lf 66528037642281) (lf 3539325)) (node (node (lf 1269787) (lf 88520216551438) (lf 1269787) (lf 1269787)) (node (lf 8560262142083443753096) (lf 891802890870865956) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 111225898279994892218925104) (lf 8855337958876459368472)) (node (node (lf 12215238823) (lf 141296774627342) (lf 12215238823) (lf 12215238823)) (lf 14027432137) (lf 2105585) (lf 6862945487022662680606)) (node (node (lf 16174686377) (lf 141300398063658) (lf 16174686377) (lf 16174686377)) (lf 6241869909) (lf 3293509) (lf 9372080988917983051816))) (node (node (node (lf 43432789811215) (lf 8855365006862502707272) (lf 43432789811215) (lf 43432789811215)) (node (lf 2105533) (lf 882783596854001678) (lf 2105533) (lf 2105533)) (lf 16040943819) (lf 6346391609265000529936)) (node (node (lf 51129237069837) (lf 882794046778015752) (lf 51129237069837) (lf 51129237069837)) (node (lf 59928551710733) (lf 7748542329347709157414) (lf 59928551710733) (lf 59928551710733)) (lf 138555109966036) (lf 8855148809891132719132)) (node (node (lf 6789194545579406164104) (lf 108862456250390) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 14564368595) (lf 3490065) (lf 7379535385880762466334)) (node (node (lf 3825655833) (lf 1157533969039278148) (lf 3825655833) (lf 3825655833)) (lf 8523604059) (lf 3359063) (lf 8043699245025388494892)))) (node (node (node (node (lf 122889) (lf 9150485876150976970798) (lf 122889) (lf 122889)) (node (lf 104466222637210) (lf 1157552661676752978) (lf 104466222637210) (lf 104466222637210)) (lf 106390194915959185433296928) (lf 3244397)) (node (node (lf 1220629) (lf 9372026965513663807564) (lf 1220629) (lf 1220629)) (node (lf 5302198343) (lf 909818389160312854) (lf 5302198343) (lf 5302198343)) (lf 9298240007368016167084) (lf 8043681215233716191248)) (node (node (lf 105014032031887) (lf 747686058225090572) (lf 105014032031887) (lf 105014032031887)) (node (lf 52232104534031) (lf 945866977925742642) (lf 52232104534031) (lf 52232104534031)) (lf 8389615707) (lf 8043591149838238384156)) (node (node (lf 1062952877965025420) (lf 1157540563290570778) (lf 1062952877965025420) (lf 1062952877965025420)) (lf 5973286937) (lf 3326245) (lf 9371927861033094037534))) (node (node (node (lf 40134926016521) (lf 9372026952319524274228) (lf 40134926016521) (lf 40134926016521)) (node (lf 12685107381) (lf 74774978150408) (lf 12685107381) (lf 12685107381)) (lf 1917156) (lf 3449251)) (node (node (lf 47832447000599) (lf 9372026971011221946454) (lf 47832447000599) (lf 47832447000599)) (node (lf 114912455614661) (lf 111058862293014) (lf 114912455614661) (lf 114912455614661)) (lf 140203773485263) (lf 8043492068447412797464)) (node (node (lf 160532187643941) (lf 1157516373229092878) (lf 160532187643941) (lf 160532187643941)) (lf 8781650092566125297806) (lf 14093889002893577404478) (lf 8043699236229295472668)) (node (node (lf 3288719377) (lf 91270269976614) (lf 3288719377) (lf 3288719377)) (lf 104576584816600607743361050) (lf 3359031) (lf 8855355982071061905448))) (node (node (node (lf 1207006484530069517) (lf 9150566947541339553850) (lf 1207006484530069517) (lf 1207006484530069517)) (node (lf 516153) (lf 945832893065019404) (lf 516153) (lf 516153)) (lf 128108474212521) (lf 3441023)) (node (node (lf 50031738740763) (lf 725156514947497992) (lf 50031738740763) (lf 50031738740763)) (node (lf 181425459003467) (lf 7748524313849688014884) (lf 181425459003467) (lf 181425459003467)) (lf 9445818464107209818288) (lf 9372026936926361485336)) (node (node (lf 57727112224777) (lf 1157554856539291668) (lf 57727112224777) (lf 57727112224777)) (lf 14027399313) (lf 3350935) (lf 8043555122140730982430)) (node (node (lf 1482805) (lf 141302814277674) (lf 1482805) (lf 1482805)) (lf 8389369941) (lf 3162443) (lf 7527109346167288709164))) (node (node (node (lf 113811198828687) (lf 9371900862525073948744) (lf 113811198828687) (lf 113811198828687)) (node (lf 2105521) (lf 891790799732785166) (lf 2105521) (lf 2105521)) (lf 62129722466349) (lf 8043492064049366286352)) (node (node (lf 103914386186389) (lf 909815644542287880) (lf 103914386186389) (lf 103914386186389)) (node (lf 100344237589254090412032012) (lf 8187691050) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 138553767657652) (lf 6862945485923151052828)) (node (node (lf 32438747504683) (lf 141302814277654) (lf 32438747504683) (lf 32438747504683)) (lf 14295802005) (lf 3424537) (lf 7896044219945569435678)) (node (node (lf 8120639529) (lf 1157555959272161348) (lf 8120639529) (lf 8120639529)) (lf 8523604047) (lf 3391835) (lf 9371864818334892130348)))) (node (node (node (node (lf 188431) (lf 8855364992568851546158) (lf 188431) (lf 188431)) (node (lf 12617998490) (lf 1157554862176436328) (lf 12617998490) (lf 12617998490)) (lf 1826977) (lf 3285391)) (node (node (lf 46732801187861) (lf 8855419053356566134862) (lf 46732801187861) (lf 46732801187861)) (node (lf 14362935495) (lf 108856349114390) (lf 14362935495) (lf 14362935495)) (lf 69826572574799) (lf 8855355968876922372112)) (node (node (lf 1318945) (lf 1157532865769537548) (lf 1318945) (lf 1318945)) (node (lf 100948774286038799349235726) (lf 1071972167417741362) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 8523833403) (lf 7379535384781250838556)) (node (node (lf 61026184060971) (lf 88521021800474) (lf 61026184060971) (lf 61026184060971)) (lf 14564384921) (lf 3457321) (lf 6420241649148895789096))) (node (node (node (lf 11342651529) (lf 8855337977568157040698) (lf 11342651529) (lf 11342651529)) (node (lf 4228341815) (lf 891787497708077064) (lf 4228341815) (lf 4228341815)) (lf 15638241445) (lf 3187075)) (node (node (lf 84628054252200188107210772) (lf 9372026973210245202010) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 128106595147913) (lf 130850071887894) (lf 128106595147913) (lf 128106595147913)) (lf 1144046262788374702) (lf 7527046284777389129752)) (node (node (lf 125905692598437) (lf 1157532865903755278) (lf 125905692598437) (lf 125905692598437)) (lf 7583965261) (lf 2105473) (lf 9371900838335818137628)) (node (node (lf 7583703081) (lf 1157536166049300518) (lf 7583703081) (lf 7583703081)) (lf 122610245066955) (lf 3408193) (lf 9150512894450206359592))) (node (node (node (lf 13758603405) (lf 9372026955618059157562) (lf 13758603405) (lf 13758603405)) (node (lf 1056825) (lf 1062926485121548300) (lf 1056825) (lf 1056825)) (lf 136904835670185) (lf 9371630615761105649680)) (node (node (lf 981886983952629915) (lf 1157506477221642248) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 129207314800843) (lf 945846089889234980) (lf 129207314800843) (lf 129207314800843)) (lf 1007667) (lf 6641539521041959993372)) (node (node (lf 92919941079177) (lf 90170758299670) (lf 92919941079177) (lf 92919941079177)) (lf 14363033811) (lf 3514795) (lf 8043564129339985739806)) (node (node (lf 12148056213) (lf 10805526570) (lf 12148056213) (lf 12148056213)) (lf 8389369885) (lf 3391821) (lf 9371783753541599313964))) (node (node (node (lf 927837191354318991) (lf 9372026963314640552008) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 46734412161093) (lf 882786895388885012) (lf 46734412161093) (lf 46734412161093)) (lf 1639378441399271468) (lf 7527046280379342618640)) (node (node (lf 8117414157133615939724) (lf 1157554855733985288) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 114912724082829) (lf 891820483057057842) (lf 114912724082829) (lf 114912724082829)) (lf 17114521783) (lf 6862963500321660567580)) (node (node (lf 163831125229611) (lf 10805526550) (lf 163831125229611) (lf 163831125229611)) (lf 12617996333166656897046) (lf 3391773) (lf 9297996769550045495326)) (node (node (lf 12416639129) (lf 945864784204152902) (lf 12416639129) (lf 12416639129)) (lf 14967070935) (lf 3318163) (lf 9371900847131911159852))))))
set_option maxRecDepth 524288 in
private def p18695 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2f5e225850a97ab0494061808d17a715dc31b856a8c3f10bc21280a90c3e11045e8c44706112f3e1d888be8b6f194c2db4bcd84ee09cc1378269000226e25e5c4710a612f261e488be978f18342bd4bc38372133a59bcbc3178a0aa459b89c0978b26f44e881a3140d2f0e4e789f7034626ea478c54f0a9206bc25f48979402283c1898a2090ef07cc5d1840f0a1920c611a80f486eb15342a58441171615342a4842f08560b1c5cb858d06ea220a2c6c83111e227bc15689f286eb2e5c2c6827704e6225c2a4842b085e0b1c43b8375172e1ed45e0c9e709c2285a2c3c54d0b0d1ed62a785490f6a11345e047b58a9e15243da887e96db09dc1398b6c976b153c2a58441092d2e9e0ef86028adb105c2bb86370c0d15762ae856c8b1b15341b285878a96110427741df8ca6161a054c0a90006077a2a8c5510b1a04d259cc54d0a9210ac20e8b38906323c41578830972f10ec0a041df974e077a4b6c01912d91eee2a7854b0a921eec5cb88c8974f10ec2e7c54d0a9613c405584ee8aab2e9c1b282830b9e15542ca8b9b026d077e021827704e609bc13481df13722ed25e0c4530f91225e2a6854b112d2ed62a6854b04ee09cc5da8897912e05d25dac42f08560b3c2a6854b0a921fdc5da84731196221436c80398f9e113401c41df8a9e152c13b826f0932189c0ef800903212ed6217842b059e15342a48a1f13ea23fc15788830f6b113c3da4ba9882e14345b38606972f11dc404489783be112427847bb8a9e15243dd4831855628023fbc54f0a9a11a42a488c70dae1f2443f8453007300e447e47bb88e611e440241418a9e1534217842b058e1182054c3771759010e0a080a90a92153c44b854b113a010c23a8bb50fed010e3dd8043175202a40a089af008615342a58365106227d45cb81d7175710ec2784831815227a40a089af0a922eac41881d906ee255a5d5c27304de0ddc0f04b97850a2e365cb8136913715342a784628ae3153c2a6816708c515862b0857090db09dc0a085490152152c44e854f112e09bc0cd87f708ea2e1a3ddc54d02a2010c2a78baa8087050402180a917691a8e351856a8087050405485490a9a226c2a5889d0a9e225c13b82730fee11d450f844d089e21b43dd804302e9050600581408e7309842e086a38ab618d42844141815209dc13781970a92153444d854f112e0504226886d089e1eec42286a30152152c44e842504f209bc3fb84751252013c39c800f02012116217827904ee011c04a4141908a10fc2a6854f08c615245c6814110612efe21f854f0a9a05842314b8d8a9a152c0eb8845087e13c2422c26f015209dc2a4854f112e152c44e8a1f08ea065c3fb40a98a9a152444d854f112e152c1378269093202a4313844116ba118c3dd8219089e2e344224bbd85022eee5cb8134815302a4313c54d0a96110427840a9809a152c2a78499031e11c42a4854d04e609bc220849508da13bc313873901520782448c57f0c8e15d2313c5490a96227429f8425083a09bc134812307be08d4298864d0abe160c07980cf043a0f2442280d51121126e2ae86268933126c21a8498977309dc1378143176f00040cd4bb584ee2ece137819291e323d447882a911f9174e31485d29763004c0038174975f09dc1398171000a05ca5d6c54d0a96111c2774bab8876118a5d4c43b174f15342a584ee974b07041a384ce974708bc2984ba1846a0f7c2868531173f18cc5cec6470c892e6e0eb84f0973317442cb8138972f16545cac5ff0b9d2e4e22084368afb15842be4b918a9a2e3e2a48502971b279c4eb820f14492e2e1bb84ee9713146c4d04b8793b624a40c189ae970b153c2a5842f084a11140098497093611b41854b8394160c4c517488f8a9e1534447847311752e062a7854b08d612525bfc42f0856003400082ce96fb137c4f441c9839204ec0b74b7b96f608a4112870496f71bfc119872e96ef0d3c5bb4b6b883a15245b5411b84d2107408d4b79882e14e4328860296ef0a1c16344db8a9e0d5426d491f923a247c13d4b75850e0f9c1854b7388ae10da5b8c54f09b516fe2df826096df14e45b0cb6104c12db609d817496d70cd419c846f097d2da62b0860e96cf156c31a45ab8c8e16aa5b2c6470bd1182e2af860b082d2d8e1ed8479031a0bec2d785e38c1a178a5b0c5bd0ca3194c3284b5f8ab218cc284442188420b3a489c915122609ea5aec1c9047204ec0c849cb936626d413d49b9825a032c215827a818b04b406249b7939a272c13d437d936e26e413d40cb825a032a1bdc37d06f6105a5adc37506c116ee32985ba96b3150c1ef826101ea16fc5abc6470afd2d562a384cd16a7098431386290b8517be32985ee8bcb194c2f2463f8b42184e31f8612968f05ec2d085510c2611fa456c54f0a96152445684a1114d16a6000830e8aaf155c2d445d985b22d1c0bf45a58c5e17622a9c5a5026a154c2c845978aae165a5a8c139169616820f6c54d0a9209cc13481ed0a052d3e010802912852d361b984ee969718fc2c645638c7e158a30fc54d0a960dd427745b38c3e16ca047c08f00f92d2601489fc968f169c5a2c5ff0bb52d0e2eb85cb8c7e172a5a0c54d0a920e242804b3f85d60a1259ec54d0a9613c259dc62f0b492ce61c6850092e300940148970966f275c0d18a20966b09dc139814902e1) (ReplayFast.packedGroup 6 0x2684107898a86db152c2a488090eb220045c487de814f153c2a5804309321eec05342f796a6133a0f9c0970a9a1524431844f0f55076e06a80d10f2d03962a785490979029e2a4827704de24a40cb80a5814619b402a8686814701440298706814310bc21280a9061a0c2c1bb8586812f2f6c2a4854f012e1d2c137842504f204042a6854b014a029c279409797b615242a7842f04f209dc139826f04d2028404b809513721a9436b80a30086014446c80bd01522422055c4990f7624a2051c42f17b602ac212830d08e215242a6854f118e09dc134826f04e6025c4dc86d703f20e642a588c9046a0f7c29f81da812f02ac2a585490a9e232411a83df17b61534463853f085e109401580e51162025c36b839903f2028c43681f30619028e091854b0a92153c46483df046a00ac07288b105ee028c0798bdb04ee09bc02a8805032e15242a7854b11920f7c11a802b01ca22c404b86d70a9a231c1cc81f90a7e07ce23881db8c8a14c2051c57f0ab218cc2a4854f0056039445880970dae1534463839903f22f9204bc2f70156152c2a4854f119208d41ef812317b61534463853f085e10ac212827904ee09cc13780c90146025c41b80f10b02160c2ad855f0b6a19340ed8531026211c40cd81f285ef02ac2a785490856109420e827904e609a406781190f36034c45f83c50fee1b5c30f80c881cb02ac2a4854f084a107413c826901ca033c08c879b01a62f22072c5490a9a153c46383910a962324055823507be048c5ed842f0856109413c82730bbe1b5c064809701e216042ad85eb06da09f418580a88157152c2a4854f119208d41ef854d118e10ac13c827305ee033c055802b01ca22c42ef86d70aea03222efc391024607e404d80c3112203c22bac0030155039605582f70a9e152407288bf0782033c2a588c9046a0f7c0918bdb0a7e10bc2158425000e0de404b80a901e20c3c2c184710abe193429840ab8a9e152417b80cf0aea02ac45845758a9215342a788c704ee09a4137827313721b5c0fc8399085e09e45ed80950d4a152c464823507be048c29f842b0136177c07885590b0215d4319855b018614342f5803508960db443f827d059d02ae2a4854f04ee09a4137827313721b5c217827917b6025435282f701ca22fc1e080ab10fe00d448184dd11f502ae2a6854b085e10ac212828d059e0de40558baa81cb09a417b83a701ca0384137821890bf09bc134821885ef153c2a4841d04f209a408c879b05ee22fc06989a10a9615242a788c904de09a428d885e85ef152c2a4854f119208d41ef812317b614fc217842b084a09e413988df12c21b5c064809701e2160c054855f0c9a0bdc29849618a92153c2a688c70732237c2a588c9046a0f7c09187f71162026c07885811316156c27085eb06d5237e2a4854f04d2107413c81190f3609bc068885f843a217a3fbc5490a9e09a420e80a104f204643cd84250fed22de11a83df0a5a19165af86448fef02cc45b835b078d1f261ad83788bd309bc13b81910a9e152c02184990f762e1a17bc471061e109420e8447169a0f1a050c54b0a92153c464823507be14fc05085590c8a2f2c2f487c90a92153c5ed826f04ee0bdc0cd8805031225823e4c5490a9e02842ac86450a96232411a83df0a7e14c22f4cbdb12190bde00282f683e70c343dd804283b707cc0ed42f78a9e152405085590bbe22c4217827704f22f6c04a86a50c8a15fc2a588c9046a0f7c29f842b04e614c423885e9012e033436b8099106e1fdc17b82cf050e010c02887bb11b204ec01987c88fef15242a7827904e610ac04b80cd0dae026441b842f04ee2f6c04a86a510fe1fdc5b1813b009e20122f4c5490a9e10bc13b827917b60254352854b11920f7c091842510620144436830f050e21fc1bb85490a9e10bc13b827917b60254352842b04e6033446f80350dad177e2a4854f085e09dc13c8bdb012a1a9432285e90afe152c464823507be048c2a688c70a7e10941c8853108e2177c418836d00a209f4187886c8bbf153c2a4842b04f209cc04b809b0bbd2d8e2a4854f085e09dc13c8bdb012a1a942a588c9046a0f7c091842b04e603d446c8097006a177e06686d685ef15242a7842f04ee09e45ed80950d4a02842ac85df0afe152c464823507be048c212841d16c609f4143804300a20d0407982f7019e0b4449783c9179d2d8e21f85490a9e10bc13b827917b6025435280a10ab219142a588c907be153429f842508c624340278051100a21b409d830f106e11c45d140a18a9615242a788c9046a048c5ed854d118e14fc217842b04f209dc2ba8633014220dc5f186d7073207e406080bf0056026c04a88b10d4a00cc01a87c910fe2f9c098813b100a013c5b18bd7059d2d8e0dd827d050e010c1a08b6297cf14fc13b827317ae05d25f1c42b04f209dc139826f04d2032400189b8814315d42a4854f0a9a231c5f186d717ce0e44458842b04f209cc05080c897cf15242a7854d118e07cc3198be58a7e14225f1c1f302460e6404c80be9713034c5c44be18c52167a5a6c54d0a962d322e0c261018217042bbc6370aed2f7e217827904ee01d40494bdd83c22cf25edc5490a9e10bc215827304de0024006800b000207845ed8b41058e21fc5cb858c97b715342a5842b084a0de42794bd98b820982351c6a30119)) (q (ReplayFast.packedGroup 6 0xc6418d89fc862b0c5450946898a9a152404b88c3089e1f122fcc54f0a96025c45e851510a90ece1d985390bf2183432c42cb8a9e152416543c5885e10941e2468788e6010a33ac54f0a9a21e445d84530f8119b626f84dd13c9197e4f6864589c2287230ec54f0a9a187231ac94f09be24ea310c02906f915ee2a7854d0a9615ea2dac54d0a92025c3da85b508a2220a30fc44f08a2205a30ec8270f46114c40a45eb8946153c2a48849094221322f4c54b0a92209441185df8a2a144c2ec45db805227122e7c7bd0f7e11343d745b58a9a15243da87cc8b3f153c2a68821103e113440945838bb617fc2d3856f02fd15fe320861c8af723143e3845310f915d6290851b007115be28f85190071157e28688a30a2a2282286c54b0a92211c42685131095141e288885889d31f5c37f80510cf913362ac8a0c89530aa414044a5925e0bbc51544a3894a128c04b43e38d121a74039867486f701bc038875e86db13744ea433f8086153c2a58887093e1fb423a88888597204c43a84a110dd0b26091809b03ea030a146c4e9086d06fe25482d5168a18820adc2c908520b2a0a1c34f07c610ca080c547099903d611a852e8193105c5d381148153048c118804f01e9029e1cf80c8814728840d189c0814306441858498809307dc0ad40458c560106306856e807f07041a38088807301240158045089600e4054854b0a92153446580970a9e14fc13c842504de000459e81010e9a048c020888508d20d0c1ca803f00761b6435381f90382143431a86370ad618940468ba5009e11c45dc88088083152c2a4826f0152109413c800102021d34091800500560114225854d1196025c29f8277008200f436c86a703f20e640e083470a1a18d431b856b0c4a02345d2804f08e2066c4044049809210bc21580a1058e0a345d640a184e602a401c826f0142002c5ee40498a9a011401c854f08c10116054854b0a921534465809704f210ac1398049019a1b640518279015209bc212804516fe0402024c26f0152109413c804500020402022c5490a9602a42a688cb012e09e4217842b04e6011402480cd059e1b64051c885089a029a024c0450a92152c3a681230a9a232c04b853f085e10ac015804903f20e64051844d089e22143e782c5008e0284353804d03820d1c35140a38286152c2a480a9014620e4139826f175e057c0f041438a9615242a688cb009207e41cc853f0a1a18e4314859f015200ac0518839012e09cc13787cf037e056c09881e08093152c2a480a904f210ac13980c90db101162a4854b0152153446580970a7e09f40228885068611341ca804900560ad42ea860d0c761412024c0970a9615242a688cb089a255413c842b04e6033447e80490db101162a4854b0e9a10bc2158045059a003405040a792aa23f4024c0bd12ed01162a585490a9a232c02281f703f21f3c02486d8808b00ac2a585490a9a232c04b853f008a1b641cc80a7089e1f3c02386a70a12025c1a381c10a9615242a688cb0732048c31a863b0c6e18342b5857b011a030c028809b113a0a1c45a40a78a9615242a688cb008a1b641cc82b90056156409180a9012e14fc215841d12aa285c286809b0c6a18ec45a86370c1a0a1c303857b113a030419f83dd06f60e3445c40458056048c01c854b0a92153446580970a7e011402486a70f9e07041a3844f0a0e18d42778637050e15ac44e80510119028e01c854d0a962e6a01cc449087600e422380a90a96152413c842504de029c2ba81011012227405180550e9900e62a585490a9a232c04b827704e62dfc5e68001110a1b640ba8038815302a42af8143086a00241b641438006050c2a58549085e10ac2bf82cd110a00442c6457f8286152c2a68b8b172d157e00480a70b9d0a4621d84368287002405040ab87be20c42488530814315342a58143014202a42ba84471715028e2a7854b0156010a050c425028609bc13c81010142028c2ba854d088e152c14884ee814709e4139842b019209bc21281010a9e152c2a4842f04ee010c24c87bb12ae25ec49480a30abe001c04a88ff017a197a2afc7bb1432255c2a4842b084a0de44fa83670e7e01543ff40a1828602842a7854b083a09e413485590aea010c24c87bb125227d41768a11078203742af811c8aeb10bc212830b061e11b45da4559888e2d320a1c26f04ee064405381428923193430685828287050c59e40a184de09a410e80a0878b0a44187436d885e10945da8437088e0c3a0edc1db0e921cc406b86f483b7076c3c080d310b5046e4ce84c31331029e13b826f089211040cd40a1884a09bc13c80ff0a9a152c217841d04ee02841e483c706ee046c22484f1000a050c1b68095014d0db6217842505ba2ed418782931699046e13782770322025c2a5854910ca1f7c23a85e9170e0b745da40a1884a09bc13c80ff0a9210bc13b855906ee216c050809102361a443c080d31222013c028836d10da065c2438491086d02862a4837710b61094137827901fe1564215841d04e609a41e289a10abe02844c983ad132e032408c895d0d9a1e04059838910a5157e2a6854b085e109419482e105ce10d4236829d09de156e143830e878b152442d841d04f209a406981190f010dde1bb83c50422084c4e645598a9615243a687490e62146c1bb83c593c208344f64377930e) (ReplayFast.packedGroup 6 0x28c4fe8439005226fc2b8801d11f1028e18c8443086e028c3f687cf1426274c217841d066609bc134815f090e0b2c4008177043217aa165c7ed014628543e78a13141e10bc20e83330a9e152c1a182cb0b3e155422680970a2220a21a1c31902be067e143858682bf1fb4051815f13fa067c0a582b5805226fa0cfc54f0a9612645ae862682bf003418c40cd85d21262051c0a30f9e27ac26f8a2e81470c643f6842f0f9e1074199842b01460b2c00382cc81471fb421787cf083a0ccc15184a30626028c2cf89d70bd22892051c4a306260c6413e842f0f9e10743f6833302be275c051814b0c3a275c0cf81a511a61b64238854d0a9214fc21582730686128429c88ab0c5618b43118625072a17545ce8b67056a14ec015883306ea2db406687fd0daa08cc0fc86d68c3b289413782690d39057e21787cf083a1fb419986d909460c4c151861d055a1a9425085110a9e09dc13789e11206069c0d1894f1392023c0af892f032226d40c187f889470a8c21787cf083a1fb41998a010946167c35284a104de09a4505869d84321a72251c54f0a96128c2aa844d012e20a42888a0a8aab128c2a7854d0a92209c24f882a863310bc3e7841d0fda0ccc21582c50aaa0b2c18c87bf941e27f415489f086331554404831906261efc4f987f714491efe215842f058a1f3c20e87ed06661554165858d0c3a167c59b88130f7d0c66215842f058a1f3c20e87ed06661554165858d140227bc40a859f05da0c64402808f12852026215842f058a1f3c20e87ed066615541658809102d1efe215842f058a1f3c20e87ed066615541658279084a069c40a87bf0552251a222c4450929205e50589fb05522892404c42b085e0b143e7841d0fda0ccc2aa82cb04f216342a7842510121fdc40a85e90632250c047830b0086127c40d4815885610bc16287cf083a1fb419985551402187416582790b1a069c59b89431027057c40947f7885610bc16287cf083a1fb41998555059609e42c68313055217a405187f7034e057c4a38813811e0282404c42b085e0b144f789f30626167c35285110db115563f687cf13ee284c5038a21055215544d88809050217342d282d7145e147628b851d007120262a7854b05d20bb424c818f125515563e789f7140e0aa42a6854b088220242aa40a18a9e152c217842504ee09bc050480982aa05440a589c4900b09dc139826f04d2249c49182a9123d2006251854f0a921fe425087fc8fff0aa45de47f782962cda30ec61d0946173a165c54f0a920b2c2518815093e20623f6c44108da10da3efc445086d054e0a587df0002054a3efc9a3135a26c44d281a30c39054e0a988fd02aa239a0a9c15302ae27023e7c54f0a9211ac25f47cd88d612f23e2c43911351f060e384d68f7f24f449f8432838b071404a41e3833a078a3dec31305a9045e4bb897504f5020608b81ad01011eee2968b9d0b7d1ed6175828505ae0d941d383608f5f046404047ab932e265413d41cb8396135a1a6c34d05391e965b0852a80af061c02b474d8e9a17723d1c2850f430d941b0460d854618323cdc4c308a9058e0b1814a81f7037409580fb08651d362ab817a8e9707e42e342b7856e0a723a4c58b04c11cfe5a182d4834306840bd46338c66194e5ce852c82bb05740a54647830a1902306c60d053919060ab813483c7078c0a746378ace169a317c1af029518a60a7814d033a05442a9817a8c2f16542d38611826a05ec0a8819d0295183e30586588c1b0c4416a460985de0b52303c543116d02ae09180aa8bff150c5d045c982462d6229dc54510ed0b261c982c881eb150c07a45398a8e2f0a285c5450a1514162a2850481e7048c07940f1824603c229bc5410a7114ae2a0853a824f150429b4087824e021a284c5450a11133e2a1852a811b049c0464089824e0222092c547099d030e09280c2817f049405f40c1824a0302296c5430a5914c62a185308a53150c294452f8a8614ba265c547099516162e485848bab18342ea458b8c1a162a2dcc5ff0b71159e2ff85668bcf18a42f345e18c5217822d6c6290b5917c631b85f08bef191c2fb45f58ca617d2302c62f0c2d159631785648c07190430844178c1e105a300c609082d17f630384168bf7181420b45c58c06105a1fec60107f9170e2fd83fc8b7317f41fe42618b8a09821d9c5c304c107ee2dc81fa8243150c1f7851307a60eca089c1210225044609081108117049c045411582420452053c12d014d00fe093803e8e63151c5d2470780162e12100c3a116ed072610081c88deb0d3c5ba46d9894622b204ac12f012903f609580fc812304bc04840ff825603fa08ec12902390466094811889b3153c26c44d78a9e135a26ac54f09a9033609680cc818f04b4063453d8a9214f229ac54b0a69167631b859c8b8f098420b8b690b8d16f62de82608daf09842e485c68d9b0d9414141418ae205022d8c6530b611a962a68549012e22ac22688748abf10ac20e838c8a1b14342ba855e8d471374506469d812e153c2a5869c8abf152c2a4855e8d3b212428a88a684f327444eb82a9139d024e13c842f04ee024c00080908b9f153c2e7869d08a6113c437469d8a9e1534452845110e1187e1e082e68c3b153430e45cf8a9e15342e7431b89ba28ba18ac31b062a281a30ec61d0c3e1e9422687a08637))) (q (q (ReplayFast.packedGroup 6 0xcd62ac855e80bb023c2a7854d0a9609dc137887b0fce220426384c9032e1444239804d10d2018c02e87350d320f7c11a852d0c9615740118088860f023c2a4827704de16d409e87ea85b327f40138972834f15342a485010a9610ac20e838d0ab213bc36689f0819b069c066837484ff28540478a2b031e00342524279811e09dc139826f04d228ac4e5818513c1072632985fa837f2e1c0df89a5030e24520dfc185031224620d8c5591671069e22580cd0a9a1524215841d0a02205c2ac838c833f194429b418f942a0bac4fd40cd819a025c28880cd0a96153c42f856f10b905de2888096819b0334226854d0a9209bc134856f0a22086443140cd889a112c047854d0a9610bc2128279031e033423b889902ee0c22066c279089a0334225808f033e2d0450282a902ee27d20cfc08f0a9a152c212841d14320f0c1d688c0831f152c2a68807011e09dc13784f1027b04ec0c940cd889a0a8c225808f0a9a152c2178425019a1efc4f88309055e23e414f813d113209fc45985870a3a230209ec08f142215342a5847508e61fcc0218513111e161c5dc84f2819b1374266408f8fda067c047859f141d02862358b92811f06c40df8311011e067405081a705d20c1c066813d0aaa0b542ee855702fe15bc4da8183125d04f61a189e0819b004c050c7ed033e09dc139813d014200040ba818f05b2033448182af12d9063e47e801912ed04f60d881bf0622067c0028707027a072416c89d7031e27ca16cc1b1037e0c4406682a3011e06742da82790bbe273c15788ea84f30a8c2a6854b0af6114422687ca83930dd40d841bf819a0a8c14e41b1833e03340d88435088616340008444836306c40e48575033e1fb40df859f112d06fe047819d0a9e152c0df8495037e06c404781c9033e03340ce82790302121c0bd81a70b4e205c5a282d9074e217c2864279837e06c40e487ed011e06742a7854b085e109424c82e90aaa0b542ee855702fe10e418583350306004c13c4439833e033418380010b190cd60cf80cd0546249c497851f0d4909e60cf80cd0546023c2a68549135a176c2e741bf836207242ba819f019a0a8c047819d0a9a152c13c89d7034e0ba435289dd037e1134454851113c107263f6842f083a0ccc19a846b11e106c6047819d0a9e152c13b827304de09a40d9846b0aea2e0424b831105d206042aa862113a1067e06682a30a9e153421c8460819b03340d884430a9e153423082c108c6023c0cf8627039205245c841b1819a167c2ac8bc082bf280413b827304de09a40138116819b06c430e80cd0622057c14e40cd8fda167c0d88a0f13ae03342e689f30a9a152c22086cd09dd0336047819d0a9e152c59d85a502f6033416a461d8b3e06c431284410c3918963f683110aea225a30ec59f0362275c3f68a0f011e06742a7854b0c3a125624b849503020ba42aa461d885610bc0d882c50b3e275c3f68a0f011e06742a58549083a11ac1998a2510ea177c439418f8fda283c047819d0302063c0bd89270b4e0bb45a282d48363023c2a7854d0a9610bc215827704d210e4231846102a206c40a082c7036605b42358b81092e0ba40c0861d177a268c01489a88c3b05044f78029137506c62a6854f0872118c04781b102922e3a2e5c2810b9616822f4cbbd1349176e0a485028b3f112c3f6808f0a9a152c2a4842f0856107413b826f04d211045c8850109de2e4c23581b3029208642c381f3142a27b42708a1d1682156416283331706173a2c3c425083a0d6c1e145758a9e15243e6457188d610da2aac74d05a9067e2a7854b033e12620f9c55503e506c6047854f0a9209dc13481b3036211ac19884bc82bf1fb45bf815e83e707cc2ba86888aab153c2a6854b0aaa15d4289885d10c2113c3d445558a9617e42aa844f0f8614543d345558a9a152c460851510ad11163f6854f0a9610bc212830b088a02820d3c54f0a9609dc13784990026069a2a9ca210552281a2a8c54f0a9209dc13481b303620cb425e453b97320a02193c54f0a920c9c25e453985361402251c55302f903360c080cc82bf153c2a5842f0856109418580a102be12621b6cb9d0bf50d0e5a0836c811f023c1a1837593da2d043224343811e0c665a0866c862b1a8c50a417784ee09cc5d840a39016153c2a480a31021057e09e80050f8a0b3a051c49f101d023e04787cf140e176c3e787ed011e15342a780a30872118c230842f083a0ccc0af8315129605dc422807c82bf1f3c04780a3177e26c421c81410fda284c2a6854f08c6054413b826f02be069e006819082bf27742a7854b09320ba418382d51256175c0c18550811f028c21c854f0a9a11843f6854b04ee09bc04781a70582057c5df8191093208042c3415f814610e42a7854d08c21fb404781a70582057c01482cb803a239a0afc7cf014610e42a7854d08c2057c04787ed034e0b0418c842f083a0ccc1654319862626f400d88f4859727445e285e91415069e2a6854f0872118c230842f08560b1c0b680a0811f15342a780a30872118c23087ed085e1f3c20e833302ee0b2c0478b4f014610e42a7854d08c2118c0bb82cb085e1f3c20e87ed0666023c0af827704e609bc13489bd06fa0c4c49b81a70bd22722165c54f0a9610bc215827704e60b1c0b78307031e12620bbc0a3087200340a0415f8fda) (ReplayFast.packedGroup 6 0xe5401b85d50c76111c02f808f0a9610bc21283090f7207dc2854037811e152c2178425083a0ac4159827d0612222440e87b9066e01d401b86a081fb025c0718091052a033402f808f0a9e15342a58549085e109446288a70f8e07dc280829b08d221f42bd8395141e142c31c85d301fa2f4444a40fd867a0bac15840978126033404b84c3087611cc217805f084a023c223830901fe010a04bc121088e038c04880cd0892025c21d842f00be109404783090a9e10745a083c301fa27cc51282eb0a26223207ec42500be10745a083c30a9215342808097085e023c184854f01fa144c4fd818f136a224c3db811b08a60a0207ec54f01fa227a090c09100be04765a0831481fb0a6c33a40e3888e024c02f808f0a9e152c21784250612038c02180fd093e2252071c43b01c60c4404880cd04ee09cc137826905d60bbc48f8b7f053903f604980cd085e017c212808f061203f404b8449062202442a787b7053a0a8c08e851113690476217805f084a023c184854f0a9a224c04b827704de046c1408193139e06143f8411b83ee1734302847d0a2208cc099882f09da222c1eb83910a5a2e7c28440ff8a222892071c09306220244066844900be153c2a588d11356038c01c849f07ee1f1c14e82a301fe27c42a7854b085e017c212808f0612225417882f30a9a23140fb811b06ca13b414188350b9a04cc302847a8237152c2a6854f118a14fc45783910207182c31d850881ff017c21e82b9141e055c47c40e3888e0334049805f011e10bc212830901c603f624f868681c7025c02f851114290246224826f04ee023c0c9805f085e107419980cd0a96152413480911356274c50a818501c61fec3fe851504321f62071c0cd00be02444e98449135606141378277011e064c049854f085e10ac223843b058a225c3df84c30fc90246224826f04ee023c0c980cd0126153c2a580e306262e0c4e889a9030a024401c849f1005024602f80cd012610ec048889681c711241378277011e064c02f842f083a0ccc0668093084a038c40086d908f22f4419f40e3889209bc13b808f0326017c217841d066603342a7854b01c609e44f087fb0ff211cc2aa40e384ee09cc13782690a3a137c2b785d9136d03360478b7d1455024e21d8063811e289c02f8a13085e1094223844913ee0c241758063063609fa031c9f7011e289c217842b04ee09bc1628553032604f43f0405f8126018c02f84df13c9028e302847c812713740314077812e11cc01c40638cbe017e5a0808f019a017c0318b41098610ec0af406380c6040c051826f04d203fc10e807705b6024c2b78b410885024e047854f0a9609dc137885d108611e418387dc80ef040c07f8097049e09a4137821d06b20b441bb80970a9e152c42e812110a9018e02f849d014610d4047854f085e10ac20e827704e609a4049806301fa038c08e811900ee0ca41e081f306c20a4c1e2800100160b1c21d81750b1a054c3d840e384de09a4071854f0a961e641378269043a268428a877a81fb024c02f849d01fa10ec08d40fd80c6017c25084c301fa03fe137826901c70f0410c80e281fb017c24e80a3086a023c217842b083a09dc1398269023a046403b8329078207cc1b08293078a0184000800b058e10ec4eb89ad02ea06140a9879e80c7024c02f849d0146023c2a4842f085610741348097007211cc23a804305b6018c08e832906c20a4c1e2806100020b1c21d858d0fd5018e04b803908e6010c23a808f0a9209dc13787590326065c031843f01ba046a049c549083a09bc13480cf0232087404983770f01024e134826f019e087420e811900be153c5a0809306ee1dea049c26904de033c10e841d0232152c2618443012610ec4eb4093842614443bf4091898605da02fc28f012210d402f81f300ce023c212827704de0024005809301fa064c0324091886a017c0f9826f04d20a3c10e837704ee09bc21780670122109407f801f04ee09bc047819712f62594486818709d10a3e5a080a3071a0b64196863483e70f04172405f814607cc02f806706520cb416c838c80bf10bc212808f01460b6c1b0828f061e1074134811d00be03720f9c32703e610e4221ca0b004e260221cc01f09be25a20f9c0a3071a0c9c16d82d90a9a1524281843504d209bc10e80a3065a10ec2a7842f16d6253c4a38551029207ca1c6c97d065a24ca1a1c7770ed202dc3594327814610d4193832912fa007c4a543358a261e02183c4490325028e21a826f04d2187c10e8447014610d430f837681cb016c04a40a3883a09a421a861f02320394047842f084a09dc18380a3036a01ec171805b061d0c1e21a80e506b225f413f82d9804e281a051c5eb014509fe5a08a1a80bb023c02e80cd940a009c4bd405d819a112c047854f0a9610bc215842500ba2ce42ac8309058a04f423b847910f904f62a7854b10ce11d4435405d889610bc215805d03620b1202ec0cd0a9e15342a5805d04fe220409e887c84ff15242a680cd0a020b6413f813d08e60d0c434427f811e153c2178425066a0c244f782eb10cd0176066854d0a9613c4183854f00ba04f443e85110a9e0d0c13f8866827b03342a6854b09e2023c13b826f089e0e343f4813d0f650e362a6854b09e2023c13b826f08e60d0c3f0813d0f590d0e2a6808f0a9210bc21283090a02)) (q (ReplayFast.packedGroup 6 0x2d6017800104f202d447780bd12d502d6017800b000202d405c8033005e000447040b9805e002c00480b9013209c4094826d015e07843b240b9805e002c00080b5006604a409580b90dc504de2858b670ad502e605788e0816b02d41388129025609d404886e30df205bc05c81490e3602c401688e0817304ac09486e3025e01e4386806d11b602f449840b591ca02f44af402f825e04a413b867302561b8c09b80b50ed600bc05c875102921d7403c806b120909de01780af1215051e21d8276817304bc09681510066012c46b402f825e04a4095812d0cba1abc35a8137016a051c36386c50292012c35c802f11ad02d64858129025a02e405a86b48123026c04c8090826f04bc0968917026e012c00d88d6828f04bc094814684ef143c23341e5885a109c3e44137922e09ec48381371216079448d413782a204bc094812d04ee197435a8137028f06740368079120904de13c891d04e209b413a82670036235c0028913028e166c2cc8b9516960a0c04f813684ef054413c891d04e209b413a8267013602640488913000a09dc46b427b84e209d4007800302dd09e6003800d11ae00644854277817a242a0ccc2bf053906560ca826b033109ce0e08347020109be0fc839901822f4c045426980da092c08a417383fa070c0a4817284c707e4284423387420e6c14f422186520b8a10fc2a109fe130210ec4db069a2dc20ffc29d05420e7416741f788de0cb417141f386a21f020f6c1ff029906fe1f2853483630d3c210830e834f0a7415080e387fe038a0c7c4c308f905de176828082e306bc0a7415f82c205320a9c4070a79050e15582808283059c0a540e3873a038a09ec21901b504ce2168427000e000c1bc41218806033208ec40f0826105428a82450f75046e1ef8b9d16ae16ac29780f30426062a07fc18700ae18dc0bd40fd847614d207dc16503d2053201bc03701f5038e01b8142819b00dc2194097806e09ea049c21f04c60882047c597026901de02187948073034c3974037812600e401b808f0a9a152c2a4826f04d2147426f850113d219b45a081ed00ee1564277814108de0d6c10c89e713d6130c2fc409393da26042708a1d1682009c5054091971a0a0a03bc037086d01d639b878701a22102031c6db0eae03543aa405f80de01b42aa403980be0dd401c405f863200e64b8803880bb02f43654039806e01740af806300be26f42a6854f006e118c134827304de09dc1be803902da0b2a01cc08f138600dc2a7854d08c20a8c231815104ee09cc4d1816f030a0b0401c89ba80c700dc0d8814080bf00dc02f811d00ba283c2a7854d08c2023c5df89ab0546118c0a88a1113a6061409a8595172a069a02fc9bf023a2d22021c85901a21d1a01bc05f008610d42a78549006e12f40318945066223c415a89fc80c7017c021801f12e5010e03184350a92153c01b84bd062212fc0ce84490086155416a858304f1010e02f8043088e01d2021c26f04ee023c224819300c6010c21a854f0a9200dc25f819d097a0c442a6854b088e10ec04882eb00ee27cc4d385df030a2dfc4018807089a1fa2048c43b088e152421a854f006e12f418884bf033a018c021808f0a9609dc13989f5143e26bc0008b7f012223fc0ba85df02ae0abc3d9409184ee09cc0008b7f02ea16d203ac08f031e28aa031c4490086111c4e7842f00be1094047830900c6276c21a854f0a9200dc25f84bd085600045e68bdf11d601d404984750da21a7c01a8033027a02443db40938a9210d42a78037097a12fc5ef842f00be109404783090a9610ac36986a1006a00cc09e87b90123115c167407591d609bc13b808f032619fc35f8035006617a2031c08f13b60bac22389ce8087010c22380628087023c224805f085e10941868091008601d2048c08f04de09dc0cd854b037e1fd2021c05f011e10bc212830d0a22010a03ac4350a9e152401b84bf033a12f4188808f1456278449781870aa9018e13b827304de09a403182ef123e0bac031c08f13ea0bb4494403985d62ef201bc037007204fc04840398892017c047842f084a2f44047805f00722844509803704ee09cc21d8a0f02ea130c0008075124a023c02f8a1105ea111c4f840398876017c01b808f0a9e10bc212827704e6111c224830902ea05c4048803913b6289c4d789f5000206fc494862905da2cd402187d109421fc201cc449088e018c4d8803913ed018e04984c300c5024e2248447135a00e44f94063806e09dc1398449085e017c212808f088e0c24048817504de09a403a82eb05de000448f4039889210bc02f8425011e111c18482eb0a9a152c01c84f303ae018c021803702a204dc2ca8591168a181404984c3093e0b4c28e8a24812701d40c0847c807300dc224815106ca00e44d889dd030a2eec59f4039888e1124048836505d610bc02f8425011e0c2401c8074812309dc0478bb280eb00dc13b827302ea023c2a787f1000206fa01cc42f00be1094047844706120bac021849f0e7e2cfa01bc0cd01fa00dc04984c302420bac21d844713e500de04b80e3012215342a58549006e00e429c88888073017c047842f084a0a241844037812e017c047854d0a9610bc212803717a2226201bc09700be023c2a5842f084a00dc5e8886a806f024c06680fd0986025c01c84a1098a038c048829500be) (ReplayFast.packedGroup 6 0x151c1a38127047e1db427d8793089e012409b808c809307d40de8033025204ac1368275009a013c07380630186066c2bc813117c20122093c1f5037a00cc130812700820bca186c12f025219dc08f843104ea135c258837d0f1201fc3af833b06f60904467830c84fb0ccc0fa812f0252034433b81bd0066089c08f843104ea150412281270dae0984073865b0082023420683470a561e4424e84d6839704a405d80d1025e19dc1998085023e04ac13e81cb04ae07bc0fc81f10eda1e4c3b383150f220d1c27d81db09fa1e3c1f985370cb2182c272833c839702ec0688129010a04ac0e5823f048a1db40ed838d0f2a04a427d86070f250e4620f82670a790e3613684270a690df621882750966135a0e5c0bb01a209f409781290cee021408f812b04da10c42138275039606dc0e0875f0f22135c1a6849d096a12cc3c1878903b60d141fb85350a560cf430741cb8176034409481cb0ece0ccc0978677023e09f41138bd90aee1b5c327837d09d60dfc3c641cb823e02ec068827d044e2f642bb83330132072c061437f813600b4061437d8176089c068808502520cf41bbc52d0f290d36218827508ba2dc21a1c035068a0cfe06182f381ce023213ec1290a8e15143c883150f25072e05d812901a20ccc097802d0ced049e01981bd04fa030a05dc42704da04ac05d85350e8d02ee094812b0dda090c199822901761d140fc8399024d05b61cc8262824f150c095812f0cd60214094811f086205b4225850b0c6218f432886d7037606dc0e087030e261d0c0e584b3093a049c0ed416d8a8604ac097866b023e10c413a8b71067e1d0a05dc2290a8604a409586ed048604bc3358333010a047c21882750176076c514816d16e2288c3a184c30382049c32a865b173a1b5c29681f107ae1c5c160c4e70e7905b60428a29025604bc335812905e61d0c239847500ea1c0c0258901006a00cc399845f0df5012e218842700960b042d4404b825e09b413a812d009605b45db42f3825604bc335812d062a116437d81e7809600cc48040bb825204ac3768333010a13ec38e80b7816225fa042c12b05e6079c27d84f9010a0d0c1098333016e03443a0871d0176258a05bc1290eda1e3c05b8962868704a4096842704da14d4097811f025610c413a87790d1a216439486cb10a220ec2a183df046a0e3c1fa81ef048e143c5b8885503820d1c2e34085883e099c29e842704da14d4094811f025a0ea41d783ab06ee081c01c8543010a034c1a683430eee0e3c2fe85f106fd02162a18129025e047c09586e10cca1c6439380b103de091c1c7837f12f217cc2f785270afa16f42e2808501810dde094812b06f9079e179842704da14d4094812b03ce0ddc1bec0d701aa146c3794377883e099c29e812f02560d441bb834d01a619941a3833b0e5612c43914377840e0e640fc842704da14d401c854307560ea408f810286eb04bc094867103821dea1a8c12902561df4069872c807304a40958038869b04bc0948671068e0cec3bd84b10ee5081e094812b025a1ab406986b283cf109c1368535025e04a408f843104ea04b40f38b71069a081c3bc868d10b21b2c42b88550a860c6611a81f90732070418c85610afa1b5c0858107069300fc07380be840f04bc094811f040e082c19980d10f261e5433b83490f210d36097811f025604b439487470e8a19ac3588743040e082c1a4c54303f20e6419fc1c10e710c6631e850883cf107c13382f30a7a109c1368535025204ac22583190422081c105833f03ce0c9e3a280d10f25079e199812f023e04ac2a281f90732142c31886390c7a16dc24d86d706920c9c1a680d107f20fd4084866b0e761d040f381b7097613fc384434d893a04bc094867704e606dc3c884b30ebd0d2624e812f02520d24068867704e60cec3c884b10f110d2624e812f025619ac139833b0e8612c439d433f8426109c1368535025204ac19e87470a4a276219ec0d107be1e52199c129025604b435b80d10d610c9e2a2831b83f20e645d44319893a04bc094811f025604b43bc868d10b21ca436588570a860f7c0fc83990a1618e431d849b04e62154258884707f20cec3054315886209d422d8b7085e704a409582f303b50c36045855d07650bce213826d0a6a0b64169850685e302c40f7874902290b66094812b0a42145403b42d3825204ac289803980721dfa165c991121e0bbc4cd42c5830604d215fc0250052006c51a42b9880a046214fc29f06960a8215acb5102f90ace172834905cd0abe15781570c821154158c6030b1d0a4e032800b03250a3e26e8a08851304bc094807a84ff04bc094827b865201ea13cc3890541079628c847e822f263c15588e281e70aac01740b58a1e13c2017c12f025204ac0968279005e002c0048001016a199c32e867304f6026c04c86930d16139c27584ed0d321a6c0fc8399046a0f7c08b81e501ba1a5c06980f3131a238c4c1858101222d9c0ab850a822f04bc0948673025a1974095866704e209b413a82670d2a02cc4af88e112d602440a8815708ce045a13dc02f001209ec4a8427d8aee2f6213dc0b5025e04a4339812d015e197205ac02f001202d400088dd0032254213bc2350a5902d601780b5025a04a435a812b0d5e000405c80db0d920344471801912b505be46d8019126102e613682670431)))) (q (q (q (ReplayFast.packedGroup 6 0x1de428980b70f0102ee094851b0a2a1e5c05bc4ad052102163bd87910a361e6203fc12909620e343c5404980fe0122025c19d00f101260388934808702dc09580430092035c097812901aa198402586ef068e07042a3812d0d52021408f838d0de60f4c114852d0c9a182c1c9838f07321ba437586f109ce13e436f81db03e2047205bc043025604a420f826707de076c29e812b0086012406a80d70252109c05b822904461bcc07e86de816f012402180d701aa04a409583ef03b60fb437384bb0dba090424e812d0d520fac37584f90de207e4097866100961bbc1a381c1010a047c5aa844d0dc60a6c27f8a09029e00a44e3404b8086012406a80d7025204ac218827509ae012c1f783ed03b612c4373404b8086012406b80d5016e012c094812b071a1bcc11483d30a86021408f81c8816f04a4096812b0d520e5c1cc86e3016e1bc2025c0490252010c06b80d5025610c413a84d7071a1bcc1148543093a04bc330812d0d52021408f840d06760d1437386e3017612d405b81db0dba1bc412281b703f21e92024c043010a04bc094811f025609b4218842704ea081c02486e10ce206f4025835103f202fc206834706761dec3b984d7017612d429a849d03b61d6c01c824d036e08d43d240bf82520124021820702561b840258351073206f41ea811f017e076c1f781038c1618ec13140bf8086081c0258351073207e40de81290256012437083d5023e02fc08140c98afa158419f40bf8086012c1a8812902560124042826d084e09d41f6877301761dec05f8391096e14d45148a23007211d42278063086e1d3c09f8192817f112c02481290086081c0258351073207e409586e107aa02141c68039046a043a05dc43104ea12c426b404b837a04a40248043025602ec05f804b07d60fbc3bb84f903b502fe094804902561b84021820707260e3c1cb87750eee1dbc27c81db016e0dd405f84e709fa138c3b18769007208bc04c81f10492172205fc129025e19c409586e10862109c02680510ab61dc205bc43104ea02da05dc129025e19c42188275068e0d143bd876f016f11645b8404b808604a409580490dc20f5408f860b082e19342be8043025204ac02486e107aa081c0428129025e19c409586e104ee1dfc27184e50eea1d8c0f8837e809309b42138535009204bc095804301a6199405d872b068e04a405b81db0a820fc41038085023e00e41e98a29145a11d423984c30dfe1c84511804b06360d42025c12f025619940258901006a00cc38f845f0ded0126097812b0086034c33280bb0e560d1c09480b703b6150402483f1040e021408f826d084e127429586590a6a00e41e9860b07320d4432a8b9d0cb2047c09583d30a5a182c11783930e2a139c39240bb825204ac05b81db009204bc02180d30cca0fc41038085086209d409684d716e21274225852b0cae2d9c05d8351062a11640f386f6817707e41cc850a816f04bc095804301a619940428129086209d405b872b09ae0df4258870b00fe01b44a640b78256010c0698207010a02ec05f835109f602dc38c40bf825e04ac06986650e160d1c2a383f1040e047c1cc80bf0b8a077c0578268817f04ac136842707a614d439740bb8092010c20f82670a7a04bc09580d30cca0d1c2a383f1040e047c24e84b909761c8c03780bf01760d4427d84f90e321c9c058838f019102ee1cc80ba817f04ac1e983cf0e5e0a3439240bb825e04ac33283470382151c216811f0862182c2e284170c5617942b081010642022c225844d052a00ac166871e809304bc095804301a61994103812904b2093c08581070496091c0ed870b0e320df427d872b06a20d1c016826e808704a409580490ef202fc42a8043049e092c0ed837d1019010e09580490e5204a43bc843104ea02fc42a84d7071a010c11a83df093a04b436580bb10ae0e640fc81bd025e1a34042811f03ea076c1fd852b0cb2196c30586d7067606dc42384b5101907d6218827509ae04bc34681290ef2047c1be84b1101a211c0db83f90676171a087c6330a1502fe09680490d9602ec42b81bd02561ca4097868d02521de408f826d084e0c6429a8042807f043c1a381c10b8e098407580ef00822f1c01f8105017d043e0e0810f021a04241308041178e0d2205dc1bd009204b4365812b025e1a340948779010a0bcc05d81f503de07c43d3883b105a0c5427d885503b60d1c1fd812d0d9604ac39481290ef2047c27384e5109e010c1ec8393039106f604288d48177012418682f3017604b4365812b0e5204bc34681290ef2021408f82610b7e2f1c5ce827d0f4e00cc16481bd109d09f6024830d05e602ec097868d010a0c5413e834710a90c3609487790256093c12381db09f620ea179c12b00921ca40948779045a08d441684e5008509f609686cb02561ca40948779023e09842df8bc7173a06f442783d90726026c2e38109017d072e5e38041072e0d0a0dec4e300860f7c29640bb825e1a340de81c10f4e0c5442a4049810a04bc094811f066602ec06882270cee0124209840f07260e5c1cc878d0f061e4c098813703361b5c0de81c10ea60d343c8419b825207c42738766826f04a432784e306ed04c6094812b047e09143b684fb03b5012609480bb01a204bc33b82270666021408f812b03961d4c01981bd03ea09f40ed830d0f22) (ReplayFast.packedGroup 6 0x4a4021803f01a20ccc0178471025601fc0f781f903e21db4042876709f6076c2728077067a0b6407a86430ca214dc1f984fd0f1d01fe0978129008600fc0688677044e0ccc0178471085a047c095843107661b5c2df82610b5a178424d864f16ae2f1c0e587830156049c06f807f0b8e0cf41ee80eb07b201d4061878d091600ac14380fd059e112c08b407f808600fc06881290ea61e0c0978677044e00bc238843104ea102c07484cb01fa117426c809100ee14bc03f84b109660dec3c44091825e04a4021803f01a219dc1138333005e11c4095848d0916018c3c3804f031a02a404882fa81d3019c0948043007e034420f812b0862099c24e831d0f120ce414d878f07e614f40ed40df823e00fc11385bf01561b5c32783b30936157409781290086034433b802f08e2107c095826701de0224205804f00a2018c03a8493091e01dc07e852f00c201fc05fc49d0a7902ae0978129008600fc0688677044e00bc238812b06820d1c03a80fd0916123c03b8063009e046a01fc043005e04bc094811f025610c413a812d0ef21b2c34680e90156037c04285450732110408781db049e00fc42a80ed089602fa077c3b30b8e1574077808881db151423885ff0a16216431e848d0dae06ec3ed40df80860c3405580e9025e1a3409686cb02521de40178471023e04ac220810f03b6150406f8855038200fc36b840f0726193c427853109c6216206fc02f0882037a055c0e9025e1a3409686cb02521de4021802f08e2047c095825f03de07e40f88069010a20b427d81db07f613942738077109e0f7c1c9809b0a6202ac326804f00a2182c3ed8075068e123c42a40e9808600bc12d825d046203b411680e9046a1f6c4168859091a215409f812f0d1a0d1c09686cb17aa0e4c1cc884f09ce021209fc7db005e1214416812f0d1a04b4365827104ea00ac01980350f4e20f409dc13b16e605d208ec53106820db208bc1c1068e0bda087c41f04ce15c429e410b89160b4a024c1290256010c017810b0106034c05b81db07de1504097867107aa081c08f812d09c6139405687750ec60e4c04d81f10091020e021810b040e00bc238812f0252047c095812d0cca1b8405b83f103b6150408784e309ca02b43928715079e0e4c0f8809d009325641d883af12a60dac23680490bda2d94483857d0bf6020c061410f825204ac370824f07e200e416983d3021e14a2085c02f008611c4094812b01aa035c05b81db0a420fbc122810b0de608a4089c4cf021f067c321410b825204b409586a909c6139405686e90dbe041e04e895881fb04a4095874301a21e4206fc43104ea143c05fc57109b102de20f8267014b028429e40858086021442b4077808604a40958076810b04a4095832680d3010c094812b10761da4069871880c30704265405f87321d2a024c30505c9010e094812b01be02dc4cf402f825204ac06f812f04da109c021899b130a00bc02f80490302061403280611305012613682750092064c005805e80c314d44cf806100d2021428d85130d21021634785210d4d01a60308043025204ac06f899f084e09b429a841f04ce14f402181290256037c138826d0862109c13a8267089210dc237899106120eb43d5837309de13e41ae4061808604a409580df133e00bc4c2812f0d1a083c4c44049805e010c094812b01be012202fc1290256037c021802f04ea09b40cb899b130a243c0c38049825e19f4341812f04da109c29a899f0a361a12017c043025204ac06f802f00922644174812f025609b4213827504ce0b94170846f0a6a267c0a98293130a266c097812b04da09d4487819700a2061c05287030a261c12024c99b05a20bac165800d131900be094812b01be010c4cd8985005e06140c389830016243a017c043025204ac06f8985009204bc017899100be021449a402f84ea09b4017819700c202fa017c0bf025204ac06f8043009210c4213802f061e01a407e812d0d7a001c14588e3006a1f52034c12d0d86001c14588e3006a1f8a017c12f025201340068001005e09ec0348934805f26342168431022e0b1c01740fd80920fc412182d1025204ac06f80431336261407e8935022616242fb8107168e04bc094804a820f0f4c28d83b481fb010c094812b01be2614024899b00da05ec2d0861308fe146c094812b01be267a05fc043025204ac06f826d04ea02fc0cb87ef0fae09b42138535133e146c3fa40bf825e04ac1368275052502ee21d850f08c502de26f8988810b0a24188804b0aa9012602181290256037c20f8267133e0214024853d00ff01fc28d85150f2d01fe19a8778809304a409580df0086267c4cd808500fe11d41368275009202ec3bc87550eb6144c05b8780817704a413682750a3614543ab875f0f2e02de25c80b6809304a409580df0086267c4cd808500fe11d4097826d04ea02fc28d85150cee1d5c3cb804901761e2205fc1290256037c021899f1336021403f8475025e09b413a87790ce21d5428980490f021dcc05dc4b7016f0c1c21b4085825204ac06f8043133e109c13685350f2a148c3bf4049833a04bc0948311009101fe02181290256037c097826d0862109c13a8535133e021426b80b70f2a1dfc33c85210f3a0df4258807f00921d8205bc275086204a4213826d0a6a010c09580df133e02145b884d70176)) (q (ReplayFast.packedGroup 6 0x6ec37286ef091e018a01ac02d048a00ac1f785210066010c06a8129025a04ac06b86a903f204bc3308545005e047c01a83d10dca122c24986ef00c607041128b6e806b00bc021802b005a035406b8035048a0fbc2908033025204b409586a90732151408f8b78806b04ac09781290cc20d041a386e509161bba016c02b025204ac021802f088200d4069810f03b60fbc097867107aa00cc10383990a8a047c0168341020500b60158043006a034c094812b005e110408781db07de0f54019820703f20e642a28771005a00e42408436807304a40978671023e1dec1ba8347007d00b6094812f005a19c201ac0430056081c097812b0cca00b4094812b008600bc220810f03b600ac37083f1025e1994019820703f20e642a28471023e017c030872b006a09740dd86ff091e1234390811d007100d6095811f040e04bc33281290dc20fc4030872b049e00d41a0804902161c82030c1c1068e00d202fc12902561b84021802f0882043c0ed824f005604bc33282070066151408f83d307a20f3c02f80390e421c94395849309d6070437f8715045602bc03b405f82560f4c1e8803909161c8201ac035082e15840454049825e04ac3328471023e10441a08721091e122c5bd80390dae193c297403f8192105a019c0330056010c01f80d3025203543be83d5005e11c4095843104ea1104087804903b600e41f782d3046a14c4321865100be09641ba852b08b6127426c405f807e010c01580d501a604a43be8049007208d41ea802f08e214c432186510256110408781db05a60fbc02f82570a6d017e01f80430056035406981290efa012401c823507aa00bc23885310c9e04ac220810f03b61504019811f0dae017c124806880bf15042208129023e09d413386d7049a1d6c0a48571036500ce0158043007e034c09480d50efa04b4359812f0ce20f54017847102561d3c0198441021e01240ed803905a608d429889010c9215dc164877509ce1d8c04c895916b604ca01fc02b0086020c094812b06a2035c378402b805e00fc015804302561ca4097866b038203f40dd80910e0500d6082810d0ada0302015c129025600fc376812d0d6204bc3358729008600bc138827500be0184082806704b6089411187030e2e12142728085073201d4060802b006600d437d813b0e6501d6095803f00c204a4376812f0cd601b4389806f0e76021c394804303b601d40868243033e15ca03bc39903f21702033c06700eb04ac01f812900861ca403a802e80c304ac01f8729008604a4017806100eb1104087851f03b50186095803f025a1ac4097866b005a0182033c12d025600fc358805f00ce02140fc85450e5204a43768243023e2f645b3812d025600fc358806702da0212033c12d025600fc35884e509c61c5c39e80ad020d0186095812f007e19ac030808b0ad21944020872902521bb4121812d0d62010c033808504de02c405981090e3a1d0429b84ff03b5019e02f812b007e1ca409486ed0486047c03a88d504c2088c0334075825a04ac01f86b103e2019e272871680bf04ac01f81290dda010c03a81db00be019c205872900ee08a4121802f08e2044a03ac12b025200fc376812f0cd601fc39d807500da1c4c043c4bb072101d601f812b00fe1cec03b805f07ae1cf4094804307b601d420587290452150c03086ed048604b4358812f0cd6047c178871d09f602140fc83b304c215742c5808b022a00ac01a80b30e661d0414d820080ff04ac01f807700be0f5c39e812900860f6c03a840b0e5208a42a180610dda090c09686b1025e19ac08f806f05e21c7427d808503f20ecc2ae85e7011602240158035009a1ccc37a820105a20a5418f406780ee04a4095803f0e52010c017841f04ce145405281da80bf04ac01f872900ee08a42a1806102521bb4121812d0d6204bc3358043023e019c28a81db00fe1cec03783f905e2017c38e84fb010901fe20f8267025204ac0218077007e1ca428a81db0a7a00bc25b8b9280cf04ac01f87290452150c03081290dda090c09686b1008600bc238811f0a5e193432786d703de07e40f8871d010a1c5c27d81db07f6182c1c982c080c304ac01f8729025204bc3358043005e0d041a3807501fa12045c9403f808600bc238812f025200fc19980d10cee02a406f807f04ae082c09880850732018403b833d01ea192432585770aba019c06180c101ce007c0434067808600fc0688129025e19dc19980a901be01fc12b802f08e2082c030833d00ee03d432681cb0f06192c24d82410ebe08fc3b6802b00661d4c0b9844b08ba1cc407e4061808600fc19980d10152037c03f8131010a0e64094812b048a076c120875f047e1db4104812f0cee089c0178471083e047c21880ab01fa0d1c046806309261e1c02883dd00c218ac02085e30c16022417c831700ce0b443c484bb066d018609781290cee0d1c20f8267017e0182046c347009e062c2d785ab0082188c0468125005600cc22581730ea502ae20f82670155037e0978129008600fc0688677005e04ac2a3854301fa1e54245848d0f0e019402888cc815712cc29e40a9825e04a4021803f01a219dc0e080fd005e04ac0dd806301231224241843680ff04a4021803f01a2089c199811f025601fc207838f07260e643c7878d010a13e40cd81db0dae04dc27182d880ff) (ReplayFast.packedGroup 6 0x4861768121058905ae2e887b4821b0f9c37a8287021a0b9a03cc26500f105a6195804a82af0dbc1c1835c818b0534062414f803e2a9203cc1cd00f1053610181ec8287137458440e5816a05ac0b4804881b706ac07280da80e7143c21d80bb08ce0d54163405580e60152035c34f00d500c61a28030827b10ec0cf413b86620a72097c50f087613bc11d819e816b077429980b4808b0aac154804481ff0bd407f412b873a0d5c0254129870a012a030c23500720f7c03040e583d607a4024408789ba298203dc07b010e01f2035c03d01c900c601881b700d6022a086c46d061d03ce19182b681bb0d2c1ab807a81b707f40a68048806f0e2401b40cd85ea061c23f40b986c20d7c1dc83830095027617a814280ff0bd40c4807e81330e9c3d14037806e0d8a04bc39d00950116139804500a501d6591820f15f101ce03986bb01361f4a039c09f01321b02029c34700a501be11b8251009101b60ab813b0c8d018e1c582a080c31244078405f89c2297a029c1c10115005e00b806280a3005c086404f802e017a025c0170199012600b8096806f005c1508401053e0d7c03a80608057005c1f0837907120a7c10082a0802f01bc013802b019e086c00b828f00d9005e10d8037000e005a015c037088e00dc024843700de09b413a8267042e00ac05c800d08da0b7423782df032e0a2413c804e802f09fc00b4037806e1fb401b804b04fe014c2188427061e000400b404b80a601bc218842700960c3c000805080971fb401bc07300de087c05c8037074e014c17482d7017204a409580db040a01cc2ee855700de04bc094801911d2012c00b4073884e10c40298001061500de029842d083e04a42188427006e0c2a036c9ff00da263a028c02700a223ca029c13d017201cc06e809d00de137c49680011202014c504801f04fe253206ec06f123600040b74073817209b4133821900de01cc00f893904fe009c4f14073829e027405c8073009a09b413a80dd08da0644039812f0256137c079818309d103ce3ef89b281bb01341368275032e0374037801f129209fc0138a0281bb0bd40c387d6813b137c4fc404f836a027402780271281027603780271241012e025817e80e70834107899e80df01bc4bf40718b4e18640f2817c80df137c4b3406d825204ac1e080dc80a300644b7404f825e04a4095805107c601b43e8804f0e1d01b603680710f09014e2168431052a014a02ac6fd0d5602743804053858e03ca024c41f009101460978129043a014402980550cde01cc33d4053825e04a4095866300e61982028c1290256014c03780510db50876110805104390886097812b0d020154334421f803223da10ec12902561c4403686e6843702e409ec129025609b4133813c8173107c21383c9017105be00c88ec802f05bc00b801f11c106463ef8190817302e4015414f89be277a0a6c14d0386053a0dfc1bf02ba14d2105c39f074a0d7a0aec37106c103d60d5815c80d30e1c1b1406380c601a203cc07901ea01f2034c39b00d10826548802715c1081e17682d68403100406641cb8696072a05ac43b0169073e0e7821c83ff0ca415041fd83d606b40a741f98032291a0fac4dd09c22bda0f8c0191489011e02384d102e1079e26f8a4a8093099c213826d04360122010c02114f20ca40f382a083df137457b41e7804a079a064c0250191079e1c48ab883b7138426e8a4500322ac20e8c29d03fe072e211841b069e0f1c17041bd89ba29120ddc4e10373137457441b389c22b920d3c4e115d1067e28784f48337138426e8ad2831b137c596418b95fa137c57a418188ce02ec15d84d682f70ef417041758a1e14020b9c331033105c619881af043e05c20b6c4df1569054e2208a668293297409fc18305da047c30b413b85621e6a09bc5850bd904ce26f8b2a8263137c57d412d87160cbc150412795ce049626f8af08243165408fcb95168a183414040bd817a1b3a08ecac309be2b2208dcb0d09be2ca208bc0a30509045626e8b148227138426e8ac68183137458c4047866206bc3178047018201f2023c331035e18bc03e80470539010e13f8042821f084457d410d85b6069a021c22106520a7402182a08217177416a41098bba1ef2083c027152d04160138a8c8207061c0be410183a205f207ec4df157103d6204811881df0bd425440ed804e2a4a075c0271531022626f808881d3009c54e40e7804e2a82071cad109be2b7a06fcb0101af137c59240d5830a185a060c1cd0181034e01380d189c2032626e8ab0818700740148027146103060a5814f03fa05d205fc01d148502de00e8027146502ce26f8a768163137c0138a6c815f009c53540ab89be29e2054c3670505028e05185cc814b2ad4048c019149102362618185055d02260138a8e810f095408c408587360de2041c239032501fe09c807788fe18142c8405f85fe017a03ac38104660d7a034c2e705660482033c5d10509018e1f083e705c901861f080cc80bf0c0c0664049878e00aa021c0e305cd00fe30285cc80730f7c13b4035830e05ea019c253057100be1e68419079500b60dc8100805704a409580430056076c05b802e805700cc021802b005a0354094812d0256035c35481f9073204bc3308545005e11c408f852107de091401a86f307a608a4297864d0c9e182c36b8341068e))) (q (q (ReplayFast.packedGroup 6 0x15401381fd002e2ab45448aa307820d841b2805b0ba2013c024405b850a078417a8a330002293a02ac03b000e02da01ec629094607a40a8803c8077137c073803b035e05540a080010c5e05440a18089000e009c55b8a53157605340c182ed0ffd014602f85708077137c044804b0002001c028815f004e294c55f8ab3062600ec55040518112012c0038009000207f400b8003004e294c5508abd156629f417a818703b214ec08e82a91575013e1e0815d02ae01a402d804f05c1005e236801707720efc080853d08520e0c09080b88097137c0aa404781422c12021c4df164d00ee0c882ed021500be0c880668057064417681088023006451f400d947e006455240098076012c00480c1001a059c06b802a801b2cb406b8b208013012c0068009005e0ca40ff801100060a740e881cb026a025413d807d080a06b408c402f80760034008804b001200bc021804715ea2c5c0a48b00808f035c0c64043827e2b42017c00d0022012c0018047001200ec02181a3065207fc21a829d00c60e1415180cb005e0ef404b812b057601f40ce805100ba2bd402a8b1e80bb062c26f8b33022a2cba028cacd15aa29540cf8adc80970034001803b009600340088051161a2c5c5208b0115a20aac0048b0114ba04dc2e8817680a300ec028404b8076003400880090006012c02e8b0d14822c0452e81370ba202743f68b1c80bb00ec006800300a3137c0aa8b288097047c56b403b801a000c0ed402f81020044170810d036200ec0f9813501f600bc056806f01c1012654e8191149d00f606d814a805f03e407b830f00920d3c0b28464802b07f409a80fb025e0122006c07b009601ec0c580150126034c03d800d018202ec01780c502e6035c5908a4102d22aa4109805c801b07f40968119008e14f4194827b00f20a7401e835700d60034170808503a1005603d8015009705d4543401580f6062c069807b028a005416880d7010e00ae52080191551005603d817301c6034c03d804303460ca40ff8435053a0e1407980a7025a037c025802b00a20ef4094812b057a037403e801501b206ac0328083032608f427b4055963a01b458d404b85460b84174804f069e04340cb81c5032a012c0eb83e900a901ee069807b0182076a03dc0d3065207fc14e839d0152072c096807900f60034035803d05c20744015813c8153034c07181f509ba02a42708a82815313740ff8329053a03cc15184e116122ac405485d10322298400081f082eb137c5404173965a059e26f8b1682c7009c553415f804e2ada0aac01d004e28da0a1c32d035e00ec0fb411b89be2c8a036c06d14810456525806d1661021609e808502e9034e069811b09c2045209bca5d03222bd2069c0d3004e03f208ec167023a051a07ec0fd155100ee03e803b029500361948007001a04da079c0f3051605ec09440e3823e038c01b8124827f035c56d412595b2137c567412187461402071c19b01c5047e0448104820311b402d81b505c5035e26f80d70202006401b8ab8820300dc5254047808e0402060c11f006e04940608b16823f001c0028125010e0324000803716022b4452e82ed15ea060c0908b1b0332047c18885a702be06840b98a72810f001c00281630002055409281b9024a050c04384dd027e2b4a0a1c1250285058e0aa812503dd0556092803715ce2c040028037024a058c01b812515a204fc57a412589c2071c06bc00701ad04860aa812081af138406b803709be009455c40d781ae138401b812481af1384002803709be2b7c06b84df000205fc09f81c2838f00dc0c641c3806e29a20bfc0370315035e01b80d6815702ac0e184dd02fe29d20e1c037038502ae27080370156137c01b801f1571070e539801f155101e60d580790295068e2368042829b2a8c26f8ab2819705340654189956e137c55340a7829a029a0bfc01f156102d611a817e80e702d4039410d869e043203cc1c300f102161f0808482bb0eec0ae418194b6000451f4171805200945524163800229720afcb1f14ba068c17681830aa904ee014813a80cf0bb4033413b804a2a7a089c183027102ee08980ba826b06ac0b14101827605c40e7862e8177040405d411d858607b2080c101006e0472080c10109be009c5454101804e2a2203bc18900ee04d2072c1850b2e155c080813881772b2c26f8ac4811f0614047816a816b05840af80fb017607ac05a40bb829602ec287843b0522071c2578180816b02d4072804909a602ea09ec0fb02790786155828280e700140b0801300e504f609781e1027907b60a587c1017507960c182b4810b0d6c042409787fe025a0eecae3039b137c57641c989be2a820b4c3ad07622b1200bc361002e0d8a063c20b018d02e605c83bf06c1016e1928168807707341a9805b00760252087c1c915e6043c56041c983ba07241098b1483bb2b0c1078ac8839308441068afa838b0714533818315b907160c381c914a904a61c58128826f01ec04a81c504ca1eba078c13701e105ae2ee816a839f11740e7419f85ea067a051c2f5014507260c4818514ad028e0518280836b0c0417e804a833f172c01a41978a7606140c18a668323060c2cb85570c2105fe09183df0391054e0c284a280bf110402f8a630882009c528405f80be00dc0a9405f8882017a0bec29705a905be1b083a7040d) (ReplayFast.packedGroup 6 0x3c00b802700022932007c00b0186000a005c003002a002c006803e8007002c017800d006e0d640018079023a0042005c007001e003401b8003003a00840268b1115fe2c4c587800b159e02340c04021803a000c007800d006e2c4457f8a5b16262c3c0c382f500d6063c1b286190c360d8402a85571616040c1e0810e803b00dc007800315e5003e007801d000e000c0118a6e801f001c00e800f00062c22007c01d001a003c26f8b04801f009400a8005003a0084001800f160500860018a3c801f00842618025002a0ab4001800f006e056c0128015003a003453f80f51546031c26a80bc804b0074044800700c9008600e800700062c1a00ec021003a009c0018a4e8043004c0058014803b007400a8003002e003400280be803b00cc00bc04705ea005c0c38025003a01642b38619019a0f5c2d380350206090411480490a5a190c2dd800304290076012836505ea005c1ac812307b2007401d802b019a185430c861b0c0a15fc2b38b950aae015c0778281020606dc15382a5044e0904025809f0136009c03f80230052022c14b82990ad215ac020855d03be16c42dd8b670b3a04440d4815906c20e9c01084a70a82147c130821503a614140fd40218a8e12842dc8600803b0f640c382f50042018401c83690c9600742ae802d0502028c2e680230aca014c02b402d8072192c24d855d0c8617d40ef82f5003a061c15282a9009e00c407f80570ace158c2d386190bae008c01382970532040c23e8609048200b41db81110942170a018c18700621684011861300a611f2018c031006900860c382f5008a015c021847d0c36155c01040458ace169c01040438a860f6409182f503820d1c021809d05020a9c28c81030b46155c2bf802700460a5c14c808b008a15a42ae85170a22077c30084ab07fa0694088404b87b2017a021c5cd16760082012c18705ea0a1408b85cd0aca2cec302805700b2040c06681c1068e146401c864b0aba008c00e808a802f000c00b8043004900ce00180510065011e01380031539010e00180e9000600341098027155a01ec08180150b4e2e5404e8005146500ce00680ea805f000c04a400d805e00dc001835900f200340268082801b00bc01b800d00062bcc567800715fe01bc3f68b0a805f000c0478017802a001405b4013808e004a001c017004e000a00fc069003d000e26f8003002e00dc56c8037000a0242001c02f03b2005c01b801900b6000c019402f8096005c01781e509be00dc02e402f808e010c3f680070096005c01b820f00ea2c9c017805d94ca00040484043800e012c01b804303ca137c0898075021e2cac2ca805505ea2e54593828507821e82021c04b006e01741078a650002010a02ec047009600dc02e81850265017609c85910b262cec2d9817903c60752023c047010e0202025c0370261011e0138017802e012c00b84df000a00540148046803f007c006c067006e0014006800509be010e01b80a4803f010c031803700e204940388037003e01cc02e807680e700dc0ee401f80e601c400f80a10c5e00bc0a8807d006e2a94041c019030101f601b8093041e2cac072816a80e7001c038803702362bfa038c007002a047c0618027003a00a40008a9300e22a5452681d901061654089406f806e02540178a5a80c701f40318037002a04c4579406380c600dc0028a39003a2bca031c1c909be001400c8a3a807f05842248073007e0e840a34043806e018c037805100860214031c097006e005403140978312001401b802703f1025601b8076812700dc0a9813280fb01f401b813a811f009c03d408980a2021e01b805c810b00a4037406380862c2a023c063008d020e1768b95168a05f40bb404795da00dc0d38af0807b00f40234081806e073203ec037041101ee0288a9280f32aa401b8aa480cf001402580b6802700dc03d8066800f01e401b8013000e01f400a84df001901f60038079006e137c15f80b715c501ee01b817080f300940038013006e00540524025804a00dc0318aec804b00a401b802480ef014457140719462000c53d406f83662bbc01b810715d501b606880fc80d7130c0c382f5022d01a60a1801e80cf03b45714065804e2a52031c027153501460648171006e014202fc0f106d5008628c81028037006c02e80c1006e137c270802080bb00a426f8025804a2ad200dc029003601740238037147d017601e805b89be00dc5244055972a2d141768099040d014601280fc809f150c05a4015802a007a004c009003d01260c38070805700d431f80cc803f00ac024802b0162007a024c0af003d011e0de8a40807f143c277812f037d00f627081e68077027401f80cc8057008c00fc0ab005602ac00f80b28067137c542401f8156137c00f8ab48057053c5384017806e05b200ac03b01d2002401d801500aa00cc015862f02a200f400b8a59011e014452f4017805e2c2400b8046805700cc02a802b002900be017819106ca17740b7402b807600ac01ec001016d00ae0138aaf154600ac52740338076041200bc0d502a60bbc5a280770a360b5a00ac03b002a050c0b14015807601240b1803b023e002402a802703fa005c067809315622ab45578aa30426061406a803d0c522e54135805b06ca02e41af801500662aac26a80dd09860aa441f40498076058c01d811f0012)) (q (ReplayFast.packedGroup 1 0x40044005800a0004036400580320004002803c800700040dd81268003004c00f80010052000a000c00d0006002c07580070006002c032800b0006) (ReplayFast.packedGroup 0 0x100360144000c003000a)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok18695 : (runProg 6 (evenMask 217) (s18695,get4 s18695 0) p18695).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H4_R1_H4_R1_H1_R1_H1_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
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
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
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
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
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
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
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
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1638 := (m.upC 31 0 [27, 63] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1646 := (m.upC 31 1 [30, 15] (by decide))
  have Z1647 := (m.upC 31 1 [30, 63] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1650 := (m.upC 31 1 [29, 15] (by decide))
  have Z1651 := (m.upC 31 1 [29, 63] (by decide))
  have Z1653 := (m.upC 31 1 [27, 15] (by decide))
  have Z1654 := (m.upC 31 1 [27, 63] (by decide))
  have Z1655 := (m.upC 31 1 [23, 15] (by decide))
  have Z1656 := (m.upC 31 1 [23, 63] (by decide))
  have Z1657 := (m.upC 31 1 [15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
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
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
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
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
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
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2910 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2911 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2913 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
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
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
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
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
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
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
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
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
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
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5922 := (m.poolC false [36] [15, 63] 0 1 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [63] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [63] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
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
  have Z6056 := (m.poolC false [5, 20] [63] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [63] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [63] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 24] [63] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 12] [63] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [63] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 20] [63] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [63] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 36] [63] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 24] [15] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 24] [63] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 33] [63] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6474 := (m.poolC false [20, 53] [15] 1 0 (by decide))
  have Z6476 := (m.poolC false [20, 53] [63] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6490 := (m.poolC false [20, 60] [15] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 60] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 20, 24] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 60] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 60] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  intro h3 h9 h50 h57 h66 h75 h85 h89 h115 h122 h123 h125
  have u3 := posOk (f:=f) (i:=3) ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mpr h3)
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u66 := posOk (f:=f) (i:=66) ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mpr h66)
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u3 (R u1 Z3 1) 3)
  have u5 := (R u3 (R u1 Z8 1) 3)
  have u17 := (R u3 (R u1 Z10 1) 3)
  have u33 := (R u3 (R u1 Z11 1) 3)
  have u67 := (R u66 (R u65 Z19 65) 66)
  have u69 := (R u66 (R u65 Z20 65) 66)
  have u73 := (R u66 (R u65 Z21 65) 66)
  have u81 := (R u66 (R u65 Z22 65) 66)
  have u97 := (R u66 (R u65 Z23 65) 66)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u51 := (R u57 (R u49 Z2496 49) 57)
  have u53 := (R u57 (R u49 Z2499 49) 57)
  have u121 := (R u57 Z2893 57)
  have u58 := (R u122 Z2946 122)
  have u59 := (R u123 Z2999 123)
  have good : Claims4 f s18695 := ⟨⟨⟨⟨⟨⟨(R u66 (R u65 Z62 65) 66),Z5502,(R u66 (R u65 Z62 65) 66),(R u66 (R u65 Z62 65) 66)⟩,⟨(R u96 Z1450 96),Z6580,(R u96 Z1450 96),(R u96 Z1450 96)⟩,(R u112 Z2429 112),Z3757⟩,⟨⟨(R (R Z352 u67 67) u69 69),Z5786,(R (R Z352 u67 67) u69 69),(R (R Z352 u67 67) u69 69)⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),(R Z7241 u89 89),(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,Z2763,Z4805⟩,⟨⟨Z723,(R Z6026 u125 125),Z723,Z723⟩,⟨Z1958,(R Z7690 u89 89),Z1958,Z1958⟩,(R u123 (R (R Z3046 u115 115) u121 121) 123),Z5095⟩,⟨⟨Z1095,(R (R Z6292 u75 75) u125 125),Z1095,Z1095⟩,Z2217,Z3454,Z5267⟩⟩,⟨⟨⟨(R u3 (R u1 Z100 1) 3),Z5563,(R u3 (R u1 Z100 1) 3),(R u3 (R u1 Z100 1) 3)⟩,⟨(R (R (R Z1518 u85 85) u89 89) u125 125),Z6660,(R (R (R Z1518 u85 85) u89 89) u125 125),(R (R (R Z1518 u85 85) u89 89) u125 125)⟩,(R u112 Z2477 112),Z3824⟩,⟨⟨(R u66 Z500 66),Z5830,(R u66 Z500 66),(R u66 Z500 66)⟩,⟨(R (R (R Z1817 u67 67) u97 97) u115 115),(R (R (R Z7342 u75 75) u85 85) u125 125),(R (R (R Z1817 u67 67) u97 97) u115 115),(R (R (R Z1817 u67 67) u97 97) u115 115)⟩,Z2796,Z4874⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z6066,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z2002,(R (R Z7717 u89 89) u125 125),Z2002,Z2002⟩,Z3121,Z5139⟩,⟨⟨Z1160,(R Z6348 u125 125),Z1160,Z1160⟩,(R u112 Z2279 112),Z3517,Z5330⟩⟩,⟨⟨⟨(R u66 Z182 66),Z5720,(R u66 Z182 66),(R u66 Z182 66)⟩,⟨(R u32 Z1574 32),(R Z6832 u89 89),(R u32 Z1574 32),(R u32 Z1574 32)⟩,(R u122 (R u113 Z2553 113) 122),Z3868⟩,⟨⟨Z590,Z5866,Z590,Z590⟩,⟨Z1860,(R Z7425 u85 85),Z1860,Z1860⟩,(R Z2838 u115 115),Z4959⟩,⟨⟨(R u66 Z923 66),Z6134,(R u66 Z923 66),(R u66 Z923 66)⟩,(R u48 Z2045 48),(R u48 (R u32 Z3274 32) 48),Z5178⟩,⟨⟨(R u32 Z1221 32),Z6428,(R u32 Z1221 32),(R u32 Z1221 32)⟩,Z2339,Z3616,Z5408⟩⟩,⟨⟨⟨(R u66 Z292 66),Z5750,(R u66 Z292 66),(R u66 Z292 66)⟩,⟨(R u32 Z1642 32),(R (R Z6991 u89 89) u125 125),(R u32 Z1642 32),(R u32 Z1642 32)⟩,(R Z2675 u115 115),Z4751⟩,⟨⟨(R (R Z669 u69 69) u73 73),(R Z5966 u75 75),(R (R Z669 u69 69) u73 73),(R (R Z669 u69 69) u73 73)⟩,⟨(R (R Z1919 u69 69) u97 97),(R Z7569 u85 85),(R (R Z1919 u69 69) u97 97),(R (R Z1919 u69 69) u97 97)⟩,(R u57 (R u49 Z2913 49) 57),Z5062⟩,⟨⟨Z1019,(R Z6240 u75 75),Z1019,Z1019⟩,(R (R (R Z2134 u73 73) u97 97) u121 121),Z3339,Z5233⟩,⟨⟨(R Z1354 u89 89),(R (R Z6492 u85 85) u125 125),(R Z1354 u89 89),(R Z1354 u89 89)⟩,(R u112 Z2375 112),Z3675,Z5464⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z66 65) 66),Z5508,(R u66 (R u65 Z66 65) 66),(R u66 (R u65 Z66 65) 66)⟩,⟨Z1480,(R Z6598 u125 125),Z1480,Z1480⟩,(R u112 Z2436 112),Z3761⟩,⟨⟨Z377,Z5794,Z377,Z377⟩,⟨Z1750,(R (R Z7296 u75 75) u89 89),Z1750,Z1750⟩,Z2773,Z4817⟩,⟨⟨Z737,Z6036,Z737,Z737⟩,⟨Z1971,(R (R Z7696 u89 89) u125 125),Z1971,Z1971⟩,(R (R Z3075 u58 58) u59 59),Z5103⟩,⟨⟨Z1114,(R Z6306 u89 89),Z1114,Z1114⟩,(R u123 Z2229 123),Z3462,Z5287⟩⟩,⟨⟨⟨(R u3 (R u1 Z104 1) 3),Z5582,(R u3 (R u1 Z104 1) 3),(R u3 (R u1 Z104 1) 3)⟩,⟨(R u32 Z1523 32),(R Z6686 u125 125),(R u32 Z1523 32),(R u32 Z1523 32)⟩,(R u112 Z2481 112),Z3830⟩,⟨⟨Z504,Z5835,Z504,Z504⟩,⟨Z1821,(R (R Z7346 u75 75) u89 89),Z1821,Z1821⟩,(R (R Z2810 u51 51) u53 53),Z4904⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z6084,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z2016,(R Z7781 u125 125),Z2016,Z2016⟩,(R Z3179 u58 58),Z5143⟩,⟨⟨Z1173,Z6368,Z1173,Z1173⟩,Z2305,Z3525,Z5371⟩⟩,⟨⟨⟨Z187,Z5728,Z187,Z187⟩,⟨(R u32 Z1579 32),(R Z6855 u125 125),(R u32 Z1579 32),(R u32 Z1579 32)⟩,(R u122 (R u113 Z2557 113) 122),Z3876⟩,⟨⟨(R Z614 u75 75),Z5871,(R Z614 u75 75),(R Z614 u75 75)⟩,⟨Z1867,(R Z7460 u125 125),Z1867,Z1867⟩,Z2853,Z5002⟩,⟨⟨Z967,Z6150,Z967,Z967⟩,(R u112 Z2058 112),(R u112 (R u96 Z3300 96) 112),Z5186⟩,⟨⟨(R u96 Z1238 96),(R Z6448 u125 125),(R u96 Z1238 96),(R u96 Z1238 96)⟩,(R Z2345 u125 125),Z3620,Z5414⟩⟩,⟨⟨⟨(R u3 Z305 3),Z5758,(R u3 Z305 3),(R u3 Z305 3)⟩,⟨(R u96 Z1647 96),(R Z7021 u125 125),(R u96 Z1647 96),(R u96 Z1647 96)⟩,(R Z2679 u115 115),Z4760⟩,⟨⟨Z677,(R Z5982 u85 85),Z677,Z677⟩,⟨Z1924,(R (R Z7587 u89 89) u125 125),Z1924,Z1924⟩,(R u122 Z2989 122),Z5066⟩,⟨⟨Z1028,(R (R Z6252 u75 75) u89 89),Z1028,Z1028⟩,Z2151,Z3392,Z5247⟩,⟨⟨(R u123 Z1395 123),(R Z6516 u89 89),(R u123 Z1395 123),(R u123 Z1395 123)⟩,(R u112 Z2389 112),Z3708,Z5471⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z70 65) 66),Z5541,(R u66 (R u65 Z70 65) 66),(R u66 (R u65 Z70 65) 66)⟩,⟨Z1485,Z6612,Z1485,Z1485⟩,(R u48 Z2462 48),Z3794⟩,⟨⟨Z403,Z5810,Z403,Z403⟩,⟨(R u66 Z1756 66),(R (R Z7320 u75 75) u85 85),(R u66 Z1756 66),(R u66 Z1756 66)⟩,Z2779,Z4858⟩,⟨⟨Z745,Z6044,Z745,Z745⟩,⟨Z1977,(R Z7700 u89 89),Z1977,Z1977⟩,(R u57 Z3106 57),Z5107⟩,⟨⟨(R Z1142 u85 85),Z6318,(R Z1142 u85 85),(R Z1142 u85 85)⟩,(R u48 Z2254 48),Z3491,Z5303⟩⟩,⟨⟨⟨(R u3 Z148 3),Z5624,(R u3 Z148 3),(R u3 Z148 3)⟩,⟨(R u32 Z1533 32),(R Z6766 u75 75),(R u32 Z1533 32),(R u32 Z1533 32)⟩,(R u112 Z2485 112),Z3858⟩,⟨⟨Z518,Z5849,Z518,Z518⟩,⟨Z1839,(R (R (R Z7352 u75 75) u89 89) u125 125),Z1839,Z1839⟩,Z2821,Z4916⟩,⟨⟨Z883,(R Z6106 u75 75),Z883,Z883⟩,⟨Z2022,(R Z7826 u125 125),Z2022,Z2022⟩,(R Z3184 u58 58),Z5147⟩,⟨⟨(R Z1195 u85 85),Z6388,(R Z1195 u85 85),(R Z1195 u85 85)⟩,Z2315,Z3536,Z5378⟩⟩,⟨⟨⟨Z262,Z5738,Z262,Z262⟩,⟨(R u96 Z1600 96),(R Z6927 u75 75),(R u96 Z1600 96),(R u96 Z1600 96)⟩,Z2647,Z3880⟩,⟨⟨Z621,Z5922,Z621,Z621⟩,⟨Z1871,(R Z7515 u89 89),Z1871,Z1871⟩,Z2867,Z5025⟩,⟨⟨Z989,(R Z6170 u75 75),Z989,Z989⟩,(R u112 Z2070 112),Z3318,Z5198⟩,⟨⟨(R u57 Z1261 57),(R Z6460 u85 85),(R u57 Z1261 57),(R u57 Z1261 57)⟩,(R u48 Z2350 48),Z3641,Z5422⟩⟩,⟨⟨⟨Z310,Z5765,Z310,Z310⟩,⟨(R u96 Z1653 96),(R Z7119 u89 89),(R u96 Z1653 96),(R u96 Z1653 96)⟩,Z2734,Z4773⟩,⟨⟨Z694,Z5992,Z694,Z694⟩,⟨Z1936,(R Z7617 u125 125),Z1936,Z1936⟩,(R u122 (R Z2994 u121 121) 122),Z5070⟩,⟨⟨Z1037,(R Z6260 u75 75),Z1037,Z1037⟩,(R u122 Z2168 122),Z3399,Z5259⟩,⟨⟨(R u32 Z1425 32),Z6540,(R u32 Z1425 32),(R u32 Z1425 32)⟩,(R u48 Z2405 48),Z3719,Z5477⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z90 1) 3),Z5550,(R u3 (R u1 Z90 1) 3),(R u3 (R u1 Z90 1) 3)⟩,⟨(R (R (R Z1514 u85 85) u89 89) u125 125),Z6636,(R (R (R Z1514 u85 85) u89 89) u125 125),(R (R (R Z1514 u85 85) u89 89) u125 125)⟩,(R u112 Z2472 112),Z3816⟩,⟨⟨Z471,Z5814,Z471,Z471⟩,⟨(R u3 Z1774 3),(R Z7327 u75 75),(R u3 Z1774 3),(R u3 Z1774 3)⟩,Z2784,Z4865⟩,⟨⟨(R Z773 u75 75),(R Z6056 u85 85),(R Z773 u75 75),(R Z773 u75 75)⟩,⟨Z1993,(R (R Z7711 u89 89) u125 125),Z1993,Z1993⟩,(R u57 Z3112 57),Z5127⟩,⟨⟨(R Z1146 u85 85),Z6328,(R Z1146 u85 85),(R Z1146 u85 85)⟩,(R u48 Z2261 48),Z3498,Z5308⟩⟩,⟨⟨⟨Z161,Z5652,Z161,Z161⟩,⟨(R u96 Z1556 96),(R (R Z6818 u85 85) u89 89),(R u96 Z1556 96),(R u96 Z1556 96)⟩,(R u113 Z2549 113),Z3862⟩,⟨⟨(R u3 Z529 3),Z5862,(R u3 Z529 3),(R u3 Z529 3)⟩,⟨Z1848,(R (R Z7382 u75 75) u125 125),Z1848,Z1848⟩,Z2828,Z4942⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),(R Z6126 u89 89),(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,Z2028,(R Z3234 u59 59),Z5164⟩,⟨⟨(R u32 Z1210 32),(R Z6404 u85 85),(R u32 Z1210 32),(R u32 Z1210 32)⟩,Z2326,Z3583,Z5388⟩⟩,⟨⟨⟨(R (R Z272 u2 2) u5 5),Z5745,(R (R Z272 u2 2) u5 5),(R (R Z272 u2 2) u5 5)⟩,⟨(R u32 Z1629 32),(R Z6982 u89 89),(R u32 Z1629 32),(R u32 Z1629 32)⟩,Z2671,Z3885⟩,⟨⟨Z648,Z5956,Z648,Z648⟩,⟨(R (R (R Z1897 u5 5) u33 33) u53 53),(R Z7538 u125 125),(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R (R Z1897 u5 5) u33 33) u53 53)⟩,Z2891,Z5056⟩,⟨⟨Z1012,(R Z6230 u125 125),Z1012,Z1012⟩,Z2083,Z3331,Z5221⟩,⟨⟨Z1315,(R Z6474 u85 85),Z1315,Z1315⟩,(R u48 Z2361 48),Z3665,Z5456⟩⟩,⟨⟨⟨(R (R Z347 u67 67) u69 69),Z5779,(R (R Z347 u67 67) u69 69),(R (R Z347 u67 67) u69 69)⟩,⟨(R u96 Z1657 96),(R Z7157 u125 125),(R u96 Z1657 96),(R u96 Z1657 96)⟩,Z2754,Z4782⟩,⟨⟨Z704,Z6000,Z704,Z704⟩,⟨Z1948,(R Z7643 u85 85),Z1948,Z1948⟩,(R u123 Z3031 123),Z5078⟩,⟨⟨(R (R Z1064 u17 17) u53 53),(R Z6274 u75 75),(R (R Z1064 u17 17) u53 53),(R (R Z1064 u17 17) u53 53)⟩,Z2184,Z3436,Z5263⟩,⟨⟨(R u32 Z1432 32),(R Z6566 u125 125),(R u32 Z1432 32),(R u32 Z1432 32)⟩,(R u48 Z2410 48),Z3739,Z5484⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u66 (R u65 Z63 65) 66),Z5504,(R u66 (R u65 Z63 65) 66),(R u66 (R u65 Z63 65) 66)⟩,⟨(R u96 Z1456 96),Z6582,(R u96 Z1456 96),(R u96 Z1456 96)⟩,(R u112 Z2432 112),Z3758⟩,⟨⟨Z366,Z5787,Z366,Z366⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R Z7247 u89 89) u125 125),(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,Z2764,Z4808⟩,⟨⟨Z724,(R Z6028 u125 125),Z724,Z724⟩,⟨Z1959,(R Z7691 u89 89),Z1959,Z1959⟩,(R u123 (R (R Z3047 u115 115) u121 121) 123),Z5097⟩,⟨⟨Z1101,Z6294,Z1101,Z1101⟩,(R u123 Z2218 123),Z3456,Z5272⟩⟩,⟨⟨⟨(R u3 (R u1 Z101 1) 3),Z5564,(R u3 (R u1 Z101 1) 3),(R u3 (R u1 Z101 1) 3)⟩,⟨(R u32 Z1520 32),(R Z6670 u125 125),(R u32 Z1520 32),(R u32 Z1520 32)⟩,(R u112 Z2478 112),Z3827⟩,⟨⟨Z501,Z5831,Z501,Z501⟩,⟨Z1818,(R (R Z7343 u75 75) u89 89),Z1818,Z1818⟩,Z2797,Z4875⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z6068,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z2004,(R Z7740 u125 125),Z2004,Z2004⟩,(R u57 Z3124 57),Z5140⟩,⟨⟨Z1161,Z6352,Z1161,Z1161⟩,(R u112 Z2280 112),Z3519,Z5336⟩⟩,⟨⟨⟨(R u66 Z183 66),Z5721,(R u66 Z183 66),(R u66 Z183 66)⟩,⟨(R u32 Z1575 32),(R Z6834 u89 89),(R u32 Z1575 32),(R u32 Z1575 32)⟩,(R u113 Z2554 113),Z3873⟩,⟨⟨Z591,Z5867,Z591,Z591⟩,⟨Z1863,(R Z7435 u89 89),Z1863,Z1863⟩,Z2841,Z4961⟩,⟨⟨(R u66 Z926 66),Z6136,(R u66 Z926 66),(R u66 Z926 66)⟩,(R u48 Z2047 48),(R u48 (R u32 Z3280 32) 48),Z5183⟩,⟨⟨(R u96 Z1232 96),Z6432,(R u96 Z1232 96),(R u96 Z1232 96)⟩,(R Z2342 u125 125),Z3617,Z5410⟩⟩,⟨⟨⟨Z293,Z5751,Z293,Z293⟩,⟨(R u96 Z1643 96),Z7004,(R u96 Z1643 96),(R u96 Z1643 96)⟩,(R Z2676 u115 115),Z4754⟩,⟨⟨(R (R Z670 u69 69) u73 73),Z5970,(R (R Z670 u69 69) u73 73),(R (R Z670 u69 69) u73 73)⟩,⟨(R (R Z1920 u69 69) u97 97),(R Z7579 u89 89),(R (R Z1920 u69 69) u97 97),(R (R Z1920 u69 69) u97 97)⟩,(R u122 Z2984 122),Z5063⟩,⟨⟨Z1022,(R (R Z6246 u75 75) u85 85),Z1022,Z1022⟩,(R (R (R Z2135 u73 73) u97 97) u121 121),Z3372,Z5236⟩,⟨⟨Z1360,(R Z6498 u89 89),Z1360,Z1360⟩,(R u112 Z2376 112),Z3677,Z5468⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z67 65) 66),Z5534,(R u66 (R u65 Z67 65) 66),(R u66 (R u65 Z67 65) 66)⟩,⟨Z1482,(R Z6600 u125 125),Z1482,Z1482⟩,(R u48 Z2456 48),Z3762⟩,⟨⟨Z378,Z5798,Z378,Z378⟩,⟨(R u66 Z1751 66),(R (R Z7306 u75 75) u125 125),(R u66 Z1751 66),(R u66 Z1751 66)⟩,Z2774,Z4828⟩,⟨⟨Z738,(R Z6038 u75 75),Z738,Z738⟩,⟨Z1972,(R Z7697 u89 89),Z1972,Z1972⟩,(R Z3077 u59 59),Z5104⟩,⟨⟨Z1119,(R Z6308 u89 89),Z1119,Z1119⟩,(R u123 Z2232 123),Z3465,Z5290⟩⟩,⟨⟨⟨Z141,Z5585,Z141,Z141⟩,⟨(R u32 Z1530 32),(R Z6688 u125 125),(R u32 Z1530 32),(R u32 Z1530 32)⟩,(R u112 Z2482 112),Z3831⟩,⟨⟨(R u66 Z505 66),Z5836,(R u66 Z505 66),(R u66 Z505 66)⟩,⟨Z1822,(R (R Z7347 u75 75) u89 89),Z1822,Z1822⟩,(R (R Z2813 u51 51) u53 53),Z4906⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z6088,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z2018,(R Z7790 u125 125),Z2018,Z2018⟩,(R Z3180 u58 58),Z5144⟩,⟨⟨Z1180,Z6372,Z1180,Z1180⟩,Z2311,Z3528,Z5372⟩⟩,⟨⟨⟨(R Z192 u67 67),Z5730,(R Z192 u67 67),(R Z192 u67 67)⟩,⟨(R u32 Z1580 32),(R Z6868 u125 125),(R u32 Z1580 32),(R u32 Z1580 32)⟩,Z2628,Z3877⟩,⟨⟨(R Z616 u75 75),Z5872,(R Z616 u75 75),(R Z616 u75 75)⟩,⟨Z1868,(R Z7473 u125 125),Z1868,Z1868⟩,Z2864,Z5007⟩,⟨⟨(R (R (R Z985 u67 67) u81 81) u115 115),Z6156,(R (R (R Z985 u67 67) u81 81) u115 115),(R (R (R Z985 u67 67) u81 81) u115 115)⟩,(R u112 Z2061 112),(R u112 (R u96 Z3306 96) 112),Z5189⟩,⟨⟨(R u96 Z1242 96),(R (R Z6450 u85 85) u89 89),(R u96 Z1242 96),(R u96 Z1242 96)⟩,(R Z2346 u125 125),Z3632,Z5415⟩⟩,⟨⟨⟨(R u3 Z306 3),Z5759,(R u3 Z306 3),(R u3 Z306 3)⟩,⟨(R u96 Z1649 96),(R (R Z7057 u75 75) u89 89),(R u96 Z1649 96),(R u96 Z1649 96)⟩,(R u113 Z2708 113),Z4763⟩,⟨⟨Z678,(R Z5984 u85 85),Z678,Z678⟩,⟨Z1930,Z7597,Z1930,Z1930⟩,(R u122 Z2991 122),Z5067⟩,⟨⟨Z1030,(R Z6254 u75 75),Z1030,Z1030⟩,(R Z2159 u58 58),Z3394,Z5248⟩,⟨⟨(R u123 Z1404 123),(R Z6520 u89 89),(R u123 Z1404 123),(R u123 Z1404 123)⟩,(R u48 Z2402 48),Z3710,Z5472⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z71 65) 66),Z5543,(R u66 (R u65 Z71 65) 66),(R u66 (R u65 Z71 65) 66)⟩,⟨Z1486,Z6616,Z1486,Z1486⟩,(R u48 Z2466 48),Z3810⟩,⟨⟨Z404,Z5811,Z404,Z404⟩,⟨(R u66 Z1757 66),(R (R Z7321 u75 75) u89 89),(R u66 Z1757 66),(R u66 Z1757 66)⟩,Z2780,Z4861⟩,⟨⟨Z748,Z6046,Z748,Z748⟩,⟨Z1989,(R Z7701 u89 89),Z1989,Z1989⟩,Z3108,Z5110⟩,⟨⟨(R Z1143 u85 85),Z6320,(R Z1143 u85 85),(R Z1143 u85 85)⟩,(R u48 Z2255 48),Z3493,Z5304⟩⟩,⟨⟨⟨Z158,Z5631,Z158,Z158⟩,⟨(R u32 Z1534 32),(R (R Z6768 u75 75) u89 89),(R u32 Z1534 32),(R u32 Z1534 32)⟩,(R u112 Z2487 112),Z3859⟩,⟨⟨Z519,Z5850,Z519,Z519⟩,⟨Z1843,(R (R Z7361 u75 75) u125 125),Z1843,Z1843⟩,Z2822,Z4926⟩,⟨⟨Z894,(R Z6108 u75 75),Z894,Z894⟩,⟨Z2024,(R Z7829 u125 125),Z2024,Z2024⟩,(R u122 Z3202 122),Z5152⟩,⟨⟨(R Z1196 u85 85),(R Z6398 u125 125),(R Z1196 u85 85),(R Z1196 u85 85)⟩,Z2316,Z3559,Z5380⟩⟩,⟨⟨⟨Z263,Z5742,Z263,Z263⟩,⟨(R u96 Z1604 96),(R (R Z6931 u75 75) u125 125),(R u96 Z1604 96),(R u96 Z1604 96)⟩,Z2648,Z3881⟩,⟨⟨Z622,Z5930,Z622,Z622⟩,⟨(R (R Z1892 u33 33) u53 53),(R (R Z7521 u89 89) u125 125),(R (R Z1892 u33 33) u53 53),(R (R Z1892 u33 33) u53 53)⟩,Z2879,Z5027⟩,⟨⟨Z992,Z6202,Z992,Z992⟩,(R u112 Z2071 112),Z3322,Z5203⟩,⟨⟨(R u57 Z1267 57),(R Z6464 u85 85),(R u57 Z1267 57),(R u57 Z1267 57)⟩,(R u48 Z2351 48),Z3656,Z5436⟩⟩,⟨⟨⟨Z320,Z5766,Z320,Z320⟩,⟨(R u96 Z1654 96),(R Z7121 u89 89),(R u96 Z1654 96),(R u96 Z1654 96)⟩,Z2748,Z4774⟩,⟨⟨Z695,Z5994,Z695,Z695⟩,⟨Z1941,(R (R Z7634 u85 85) u89 89),Z1941,Z1941⟩,(R u122 (R Z2995 u121 121) 122),Z5071⟩,⟨⟨Z1040,(R Z6264 u75 75),Z1040,Z1040⟩,(R u122 Z2170 122),Z3432,Z5260⟩,⟨⟨(R u32 Z1426 32),Z6548,(R u32 Z1426 32),(R u32 Z1426 32)⟩,(R u48 Z2407 48),Z3724,Z5478⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z91 1) 3),Z5555,(R u3 (R u1 Z91 1) 3),(R u3 (R u1 Z91 1) 3)⟩,⟨(R (R Z1515 u89 89) u125 125),Z6640,(R (R Z1515 u89 89) u125 125),(R (R Z1515 u89 89) u125 125)⟩,(R u112 Z2474 112),Z3817⟩,⟨⟨Z472,Z5815,Z472,Z472⟩,⟨Z1796,(R (R Z7331 u75 75) u125 125),Z1796,Z1796⟩,Z2786,Z4866⟩,⟨⟨Z774,(R Z6058 u89 89),Z774,Z774⟩,⟨Z1996,(R Z7712 u89 89),Z1996,Z1996⟩,Z3115,Z5128⟩,⟨⟨Z1147,Z6330,Z1147,Z1147⟩,(R u112 Z2269 112),Z3505,Z5309⟩⟩,⟨⟨⟨(R u66 Z179 66),Z5658,(R u66 Z179 66),(R u66 Z179 66)⟩,⟨(R u96 Z1558 96),(R (R Z6828 u85 85) u125 125),(R u96 Z1558 96),(R u96 Z1558 96)⟩,(R u122 (R u113 Z2550 113) 122),Z3863⟩,⟨⟨Z531,Z5863,Z531,Z531⟩,⟨Z1850,(R (R Z7387 u75 75) u125 125),Z1850,Z1850⟩,Z2833,Z4953⟩,⟨⟨Z920,(R Z6128 u89 89),Z920,Z920⟩,(R u48 Z2039 48),Z3235,Z5167⟩,⟨⟨(R u32 Z1215 32),Z6412,(R u32 Z1215 32),(R u32 Z1215 32)⟩,Z2328,Z3589,Z5389⟩⟩,⟨⟨⟨(R u66 Z286 66),Z5746,(R u66 Z286 66),(R u66 Z286 66)⟩,⟨(R u32 Z1632 32),(R Z6983 u89 89),(R u32 Z1632 32),(R u32 Z1632 32)⟩,Z2672,Z3886⟩,⟨⟨(R (R Z665 u69 69) u73 73),Z5958,(R (R Z665 u69 69) u73 73),(R (R Z665 u69 69) u73 73)⟩,⟨Z1899,Z7539,Z1899,Z1899⟩,Z2892,Z5058⟩,⟨⟨Z1015,(R Z6234 u75 75),Z1015,Z1015⟩,Z2110,Z3333,Z5224⟩,⟨⟨(R Z1333 u58 58),(R Z6476 u85 85),(R Z1333 u58 58),(R Z1333 u58 58)⟩,(R u48 Z2362 48),Z3668,Z5459⟩⟩,⟨⟨⟨(R (R Z348 u67 67) u69 69),Z5783,(R (R Z348 u67 67) u69 69),(R (R Z348 u67 67) u69 69)⟩,⟨(R u96 Z1658 96),(R Z7175 u75 75),(R u96 Z1658 96),(R u96 Z1658 96)⟩,(R (R Z2756 u50 50) u53 53),Z4799⟩,⟨⟨Z706,Z6004,Z706,Z706⟩,⟨Z1950,(R (R Z7659 u85 85) u125 125),Z1950,Z1950⟩,(R u123 Z3032 123),Z5083⟩,⟨⟨(R (R (R Z1065 u5 5) u17 17) u53 53),(R Z6276 u75 75),(R (R (R Z1065 u5 5) u17 17) u53 53),(R (R (R Z1065 u5 5) u17 17) u53 53)⟩,Z2193,Z3437,Z5264⟩,⟨⟨Z1437,(R Z6568 u125 125),Z1437,Z1437⟩,(R u48 Z2411 48),Z3750,Z5486⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u66 (R u65 Z64 65) 66),Z5505,(R u66 (R u65 Z64 65) 66),(R u66 (R u65 Z64 65) 66)⟩,⟨Z1466,Z6584,Z1466,Z1466⟩,(R u112 Z2434 112),Z3759⟩,⟨⟨Z372,Z5788,Z372,Z372⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),(R Z7264 u125 125),(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,Z2769,Z4811⟩,⟨⟨Z735,Z6030,Z735,Z735⟩,⟨Z1960,(R Z7692 u89 89),Z1960,Z1960⟩,(R (R Z3073 u58 58) u59 59),Z5100⟩,⟨⟨Z1102,(R Z6302 u85 85),Z1102,Z1102⟩,(R u123 Z2223 123),Z3458,Z5277⟩⟩,⟨⟨⟨(R u3 (R u1 Z102 1) 3),Z5565,(R u3 (R u1 Z102 1) 3),(R u3 (R u1 Z102 1) 3)⟩,⟨(R u32 Z1521 32),(R Z6672 u125 125),(R u32 Z1521 32),(R u32 Z1521 32)⟩,(R u112 Z2479 112),Z3828⟩,⟨⟨(R u66 Z502 66),Z5832,(R u66 Z502 66),(R u66 Z502 66)⟩,⟨Z1819,(R (R Z7344 u75 75) u89 89),Z1819,Z1819⟩,Z2807,Z4900⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z6072,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z2007,(R Z7753 u125 125),Z2007,Z2007⟩,Z3166,Z5141⟩,⟨⟨Z1163,(R Z6356 u85 85),Z1163,Z1163⟩,(R u112 Z2281 112),Z3521,Z5337⟩⟩,⟨⟨⟨Z185,Z5724,Z185,Z185⟩,⟨(R u32 Z1576 32),(R (R Z6838 u89 89) u125 125),(R u32 Z1576 32),(R u32 Z1576 32)⟩,(R u113 Z2555 113),Z3874⟩,⟨⟨(R Z612 u75 75),Z5869,(R Z612 u75 75),(R Z612 u75 75)⟩,⟨Z1865,(R Z7437 u89 89),Z1865,Z1865⟩,Z2843,Z4969⟩,⟨⟨Z936,Z6140,Z936,Z936⟩,(R u48 Z2048 48),(R u48 (R u32 Z3283 32) 48),Z5184⟩,⟨⟨(R u96 Z1235 96),Z6436,(R u96 Z1235 96),(R u96 Z1235 96)⟩,Z2343,Z3618,Z5411⟩⟩,⟨⟨⟨(R Z297 u69 69),Z5752,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R u96 Z1645 96),(R Z7008 u125 125),(R u96 Z1645 96),(R u96 Z1645 96)⟩,(R Z2677 u115 115),Z4757⟩,⟨⟨Z671,Z5974,Z671,Z671⟩,⟨(R (R Z1922 u69 69) u97 97),(R Z7580 u89 89),(R (R Z1922 u69 69) u97 97),(R (R Z1922 u69 69) u97 97)⟩,(R u122 Z2985 122),Z5064⟩,⟨⟨Z1024,(R (R Z6248 u75 75) u85 85),Z1024,Z1024⟩,Z2136,Z3375,Z5237⟩,⟨⟨Z1374,(R Z6508 u89 89),Z1374,Z1374⟩,(R u112 Z2377 112),Z3680,Z5469⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z68 65) 66),Z5537,(R u66 (R u65 Z68 65) 66),(R u66 (R u65 Z68 65) 66)⟩,⟨Z1483,Z6604,Z1483,Z1483⟩,(R u48 Z2458 48),Z3763⟩,⟨⟨Z379,Z5807,Z379,Z379⟩,⟨(R u66 Z1753 66),(R (R Z7309 u75 75) u89 89),(R u66 Z1753 66),(R u66 Z1753 66)⟩,Z2775,Z4854⟩,⟨⟨Z739,(R Z6040 u75 75),Z739,Z739⟩,⟨Z1974,(R Z7698 u89 89),Z1974,Z1974⟩,(R Z3078 u58 58),Z5105⟩,⟨⟨Z1121,Z6310,Z1121,Z1121⟩,(R Z2237 u75 75),Z3488,Z5293⟩⟩,⟨⟨⟨(R u3 Z146 3),Z5603,(R u3 Z146 3),(R u3 Z146 3)⟩,⟨(R u32 Z1531 32),(R Z6698 u125 125),(R u32 Z1531 32),(R u32 Z1531 32)⟩,(R u112 Z2483 112),Z3832⟩,⟨⟨(R Z508 u73 73),Z5837,(R Z508 u73 73),(R Z508 u73 73)⟩,⟨Z1828,(R (R Z7348 u75 75) u89 89),Z1828,Z1828⟩,Z2815,Z4910⟩,⟨⟨(R u112 (R u96 Z822 96) 112),(R Z6098 u125 125),(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z2019,(R Z7802 u125 125),Z2019,Z2019⟩,(R Z3181 u58 58),Z5145⟩,⟨⟨Z1191,Z6380,Z1191,Z1191⟩,Z2312,Z3531,Z5373⟩⟩,⟨⟨⟨Z247,Z5731,Z247,Z247⟩,⟨(R u32 Z1581 32),(R Z6919 u75 75),(R u32 Z1581 32),(R u32 Z1581 32)⟩,Z2645,Z3878⟩,⟨⟨Z617,Z5879,Z617,Z617⟩,⟨Z1869,(R Z7505 u85 85),Z1869,Z1869⟩,Z2865,Z5011⟩,⟨⟨(R (R (R Z986 u67 67) u81 81) u115 115),(R Z6166 u125 125),(R (R (R Z986 u67 67) u81 81) u115 115),(R (R (R Z986 u67 67) u81 81) u115 115)⟩,(R u112 Z2064 112),(R u112 (R u96 Z3309 96) 112),Z5192⟩,⟨⟨(R u96 Z1244 96),(R (R Z6452 u85 85) u89 89),(R u96 Z1244 96),(R u96 Z1244 96)⟩,(R Z2347 u125 125),Z3635,Z5416⟩⟩,⟨⟨⟨Z308,Z5760,Z308,Z308⟩,⟨(R u96 Z1650 96),(R (R Z7067 u75 75) u125 125),(R u96 Z1650 96),(R u96 Z1650 96)⟩,(R u113 Z2713 113),Z4767⟩,⟨⟨Z679,(R Z5986 u89 89),Z679,Z679⟩,⟨Z1931,(R Z7604 u125 125),Z1931,Z1931⟩,(R u122 Z2992 122),Z5068⟩,⟨⟨Z1031,(R Z6256 u75 75),Z1031,Z1031⟩,(R Z2162 u58 58),Z3395,Z5253⟩,⟨⟨(R (R Z1407 u75 75) u89 89),(R (R Z6532 u89 89) u125 125),(R (R Z1407 u75 75) u89 89),(R (R Z1407 u75 75) u89 89)⟩,(R u48 Z2403 48),Z3715,Z5473⟩⟩⟩,⟨⟨⟨⟨(R u66 Z87 66),Z5547,(R u66 Z87 66),(R u66 Z87 66)⟩,⟨Z1489,(R Z6628 u125 125),Z1489,Z1489⟩,(R u48 Z2467 48),Z3811⟩,⟨⟨Z405,Z5812,Z405,Z405⟩,⟨Z1765,(R Z7322 u75 75),Z1765,Z1765⟩,Z2781,Z4862⟩,⟨⟨Z749,Z6048,Z749,Z749⟩,⟨Z1990,(R (R Z7704 u89 89) u125 125),Z1990,Z1990⟩,Z3109,Z5116⟩,⟨⟨(R Z1144 u85 85),Z6322,(R Z1144 u85 85),(R Z1144 u85 85)⟩,(R u48 Z2259 48),Z3495,Z5305⟩⟩,⟨⟨⟨Z159,Z5648,Z159,Z159⟩,⟨(R u32 Z1535 32),(R Z6770 u75 75),(R u32 Z1535 32),(R u32 Z1535 32)⟩,(R u113 Z2507 113),Z3860⟩,⟨⟨(R u3 Z520 3),Z5852,(R u3 Z520 3),(R u3 Z520 3)⟩,⟨Z1844,(R (R Z7369 u75 75) u125 125),Z1844,Z1844⟩,Z2823,Z4927⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z6110,(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,Z2025,(R Z3208 u125 125),Z5154⟩,⟨⟨(R Z1198 u85 85),(R Z6400 u125 125),(R Z1198 u85 85),(R Z1198 u85 85)⟩,Z2319,Z3566,Z5381⟩⟩,⟨⟨⟨Z267,Z5743,Z267,Z267⟩,⟨(R u96 Z1606 96),Z6952,(R u96 Z1606 96),(R u96 Z1606 96)⟩,(R (R Z2651 u50 50) u51 51),Z3882⟩,⟨⟨Z628,(R Z5951 u125 125),Z628,Z628⟩,⟨(R (R (R Z1894 u5 5) u33 33) u53 53),Z7524,(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R (R Z1894 u5 5) u33 33) u53 53)⟩,Z2888,Z5035⟩,⟨⟨Z993,Z6212,Z993,Z993⟩,(R u112 Z2073 112),Z3326,Z5211⟩,⟨⟨(R (R Z1275 u9 9) u17 17),(R Z6468 u85 85),(R (R Z1275 u9 9) u17 17),(R (R Z1275 u9 9) u17 17)⟩,(R u48 Z2352 48),Z3658,Z5454⟩⟩,⟨⟨⟨Z336,Z5767,Z336,Z336⟩,⟨(R u96 Z1655 96),(R (R Z7127 u89 89) u125 125),(R u96 Z1655 96),(R u96 Z1655 96)⟩,Z2749,Z4775⟩,⟨⟨Z697,Z5996,Z697,Z697⟩,⟨Z1943,(R (R Z7636 u85 85) u89 89),Z1943,Z1943⟩,(R u122 (R Z2996 u121 121) 122),Z5072⟩,⟨⟨Z1041,(R Z6270 u75 75),Z1041,Z1041⟩,(R u122 Z2172 122),Z3433,Z5261⟩,⟨⟨(R u32 Z1430 32),Z6552,(R u32 Z1430 32),(R u32 Z1430 32)⟩,(R u48 Z2408 48),Z3733,Z5479⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z92 1) 3),Z5557,(R u3 (R u1 Z92 1) 3),(R u3 (R u1 Z92 1) 3)⟩,⟨(R (R Z1516 u85 85) u125 125),(R Z6652 u125 125),(R (R Z1516 u85 85) u125 125),(R (R Z1516 u85 85) u125 125)⟩,(R u112 Z2475 112),Z3820⟩,⟨⟨Z475,Z5816,Z475,Z475⟩,⟨(R (R (R Z1814 u67 67) u97 97) u115 115),(R (R (R Z7332 u75 75) u85 85) u89 89),(R (R (R Z1814 u67 67) u97 97) u115 115),(R (R (R Z1814 u67 67) u97 97) u115 115)⟩,Z2787,Z4868⟩,⟨⟨(R Z775 u75 75),Z6062,(R Z775 u75 75),(R Z775 u75 75)⟩,⟨Z1997,(R Z7713 u89 89),Z1997,Z1997⟩,(R u57 Z3117 57),Z5133⟩,⟨⟨Z1148,Z6336,Z1148,Z1148⟩,(R u112 Z2273 112),Z3510,Z5312⟩⟩,⟨⟨⟨(R u66 Z180 66),Z5712,(R u66 Z180 66),(R u66 Z180 66)⟩,⟨(R u96 Z1560 96),(R Z6829 u89 89),(R u96 Z1560 96),(R u96 Z1560 96)⟩,(R u113 Z2551 113),Z3864⟩,⟨⟨Z567,Z5864,Z567,Z567⟩,⟨Z1851,(R (R Z7391 u75 75) u125 125),Z1851,Z1851⟩,(R Z2834 u115 115),Z4955⟩,⟨⟨(R u66 Z921 66),Z6130,(R u66 Z921 66),(R u66 Z921 66)⟩,(R u48 Z2041 48),(R Z3261 u125 125),Z5173⟩,⟨⟨(R u32 Z1218 32),Z6416,(R u32 Z1218 32),(R u32 Z1218 32)⟩,Z2330,Z3614,Z5393⟩⟩,⟨⟨⟨Z289,Z5748,Z289,Z289⟩,⟨(R u32 Z1633 32),(R Z6985 u89 89),(R u32 Z1633 32),(R u32 Z1633 32)⟩,Z2673,Z4741⟩,⟨⟨(R (R Z666 u69 69) u73 73),Z5962,(R (R Z666 u69 69) u73 73),(R (R Z666 u69 69) u73 73)⟩,⟨Z1905,Z7547,Z1905,Z1905⟩,(R u57 (R u49 Z2910 49) 57),Z5059⟩,⟨⟨Z1016,(R Z6236 u75 75),Z1016,Z1016⟩,(R (R Z2130 u97 97) u121 121),Z3335,Z5225⟩,⟨⟨(R u122 Z1351 122),(R Z6480 u85 85),(R u122 Z1351 122),(R u122 Z1351 122)⟩,(R u48 Z2363 48),Z3670,Z5460⟩⟩,⟨⟨⟨(R (R Z349 u67 67) u69 69),Z5784,(R (R Z349 u67 67) u69 69),(R (R Z349 u67 67) u69 69)⟩,⟨Z1712,(R (R Z7187 u75 75) u125 125),Z1712,Z1712⟩,(R (R Z2757 u50 50) u53 53),Z4802⟩,⟨⟨Z720,Z6008,Z720,Z720⟩,⟨Z1953,(R (R Z7672 u85 85) u125 125),Z1953,Z1953⟩,(R u123 Z3035 123),Z5089⟩,⟨⟨(R (R (R Z1067 u5 5) u17 17) u53 53),(R Z6280 u75 75),(R (R (R Z1067 u5 5) u17 17) u53 53),(R (R (R Z1067 u5 5) u17 17) u53 53)⟩,Z2202,Z3439,Z5265⟩,⟨⟨(R u96 Z1444 96),Z6572,(R u96 Z1444 96),(R u96 Z1444 96)⟩,Z2427,Z3755,Z5487⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u66 (R u65 Z65 65) 66),Z5506,(R u66 (R u65 Z65 65) 66),(R u66 (R u65 Z65 65) 66)⟩,⟨Z1476,Z6588,Z1476,Z1476⟩,(R u112 Z2435 112),Z3760⟩,⟨⟨Z374,Z5792,Z374,Z374⟩,⟨Z1749,(R Z7277 u125 125),Z1749,Z1749⟩,Z2770,Z4812⟩,⟨⟨Z736,Z6034,Z736,Z736⟩,⟨Z1969,(R Z7693 u89 89),Z1969,Z1969⟩,(R (R Z3074 u58 58) u59 59),Z5101⟩,⟨⟨Z1105,(R Z6304 u85 85),Z1105,Z1105⟩,(R u123 Z2227 123),Z3460,Z5280⟩⟩,⟨⟨⟨(R u3 (R u1 Z103 1) 3),Z5581,(R u3 (R u1 Z103 1) 3),(R u3 (R u1 Z103 1) 3)⟩,⟨(R u32 Z1522 32),Z6676,(R u32 Z1522 32),(R u32 Z1522 32)⟩,(R u112 Z2480 112),Z3829⟩,⟨⟨(R u66 Z503 66),Z5833,(R u66 Z503 66),(R u66 Z503 66)⟩,⟨Z1820,(R (R Z7345 u75 75) u89 89),Z1820,Z1820⟩,(R (R Z2808 u51 51) u53 53),Z4903⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z6080,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z2015,(R Z7775 u125 125),Z2015,Z2015⟩,Z3167,Z5142⟩,⟨⟨Z1164,Z6364,Z1164,Z1164⟩,Z2295,Z3524,Z5368⟩⟩,⟨⟨⟨Z186,Z5727,Z186,Z186⟩,⟨(R u32 Z1578 32),Z6848,(R u32 Z1578 32),(R u32 Z1578 32)⟩,(R u122 (R u113 Z2556 113) 122),Z3875⟩,⟨⟨(R Z613 u75 75),Z5870,(R Z613 u75 75),(R Z613 u75 75)⟩,⟨Z1866,(R (R Z7443 u89 89) u125 125),Z1866,Z1866⟩,Z2852,Z4992⟩,⟨⟨(R (R Z958 u17 17) u51 51),Z6148,(R (R Z958 u17 17) u51 51),(R (R Z958 u17 17) u51 51)⟩,(R u48 Z2050 48),(R u48 (R u32 Z3284 32) 48),Z5185⟩,⟨⟨(R u96 Z1236 96),(R Z6446 u125 125),(R u96 Z1236 96),(R u96 Z1236 96)⟩,(R Z2344 u125 125),Z3619,Z5413⟩⟩,⟨⟨⟨Z300,Z5757,Z300,Z300⟩,⟨(R u96 Z1646 96),Z7017,(R u96 Z1646 96),(R u96 Z1646 96)⟩,(R Z2678 u115 115),Z4758⟩,⟨⟨Z676,Z5980,Z676,Z676⟩,⟨(R (R Z1923 u69 69) u97 97),(R Z7581 u89 89),(R (R Z1923 u69 69) u97 97),(R (R Z1923 u69 69) u97 97)⟩,(R u122 Z2988 122),Z5065⟩,⟨⟨Z1025,(R (R Z6250 u75 75) u89 89),Z1025,Z1025⟩,Z2145,Z3378,Z5242⟩,⟨⟨(R Z1383 u59 59),(R Z6512 u89 89),(R Z1383 u59 59),(R Z1383 u59 59)⟩,(R u112 Z2385 112),Z3684,Z5470⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z69 65) 66),Z5538,(R u66 (R u65 Z69 65) 66),(R u66 (R u65 Z69 65) 66)⟩,⟨Z1484,Z6608,Z1484,Z1484⟩,(R u48 Z2461 48),Z3764⟩,⟨⟨Z380,Z5808,Z380,Z380⟩,⟨Z1755,(R (R Z7319 u75 75) u125 125),Z1755,Z1755⟩,Z2776,Z4857⟩,⟨⟨Z740,Z6042,Z740,Z740⟩,⟨Z1976,(R Z7699 u89 89),Z1976,Z1976⟩,(R u123 (R u122 Z3080 122) 123),Z5106⟩,⟨⟨Z1140,Z6314,Z1140,Z1140⟩,(R u48 Z2249 48),Z3489,Z5298⟩⟩,⟨⟨⟨(R u3 Z147 3),Z5621,(R u3 Z147 3),(R u3 Z147 3)⟩,⟨(R u32 Z1532 32),(R Z6700 u125 125),(R u32 Z1532 32),(R u32 Z1532 32)⟩,(R u112 Z2484 112),Z3854⟩,⟨⟨(R u3 Z517 3),Z5848,(R u3 Z517 3),(R u3 Z517 3)⟩,⟨Z1834,(R (R Z7349 u75 75) u89 89),Z1834,Z1834⟩,Z2817,Z4911⟩,⟨⟨(R u112 (R u96 Z823 96) 112),(R Z6100 u125 125),(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z2021,(R Z7822 u125 125),Z2021,Z2021⟩,Z3182,Z5146⟩,⟨⟨Z1193,Z6384,Z1193,Z1193⟩,Z2314,Z3533,Z5374⟩⟩,⟨⟨⟨Z261,Z5733,Z261,Z261⟩,⟨(R u32 Z1582 32),(R (R Z6921 u75 75) u89 89),(R u32 Z1582 32),(R u32 Z1582 32)⟩,Z2646,Z3879⟩,⟨⟨Z618,Z5883,Z618,Z618⟩,⟨Z1870,(R Z7513 u89 89),Z1870,Z1870⟩,Z2866,Z5017⟩,⟨⟨(R (R (R Z988 u67 67) u81 81) u115 115),(R Z6168 u125 125),(R (R (R Z988 u67 67) u81 81) u115 115),(R (R (R Z988 u67 67) u81 81) u115 115)⟩,(R u112 Z2067 112),(R u112 (R u96 Z3310 96) 112),Z5197⟩,⟨⟨(R u96 Z1245 96),(R Z6456 u85 85),(R u96 Z1245 96),(R u96 Z1245 96)⟩,(R u48 Z2349 48),Z3639,Z5417⟩⟩,⟨⟨⟨Z309,Z5764,Z309,Z309⟩,⟨(R u96 Z1651 96),(R Z7118 u89 89),(R u96 Z1651 96),(R u96 Z1651 96)⟩,(R u113 Z2719 113),Z4769⟩,⟨⟨Z680,Z5990,Z680,Z680⟩,⟨Z1934,Z7605,Z1934,Z1934⟩,(R u122 (R Z2993 u121 121) 122),Z5069⟩,⟨⟨Z1036,(R Z6258 u75 75),Z1036,Z1036⟩,(R u122 Z2165 122),Z3397,Z5258⟩,⟨⟨(R u32 Z1419 32),Z6536,(R u32 Z1419 32),(R u32 Z1419 32)⟩,(R u48 Z2404 48),Z3716,Z5476⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z89 1) 3),Z5548,(R u3 (R u1 Z89 1) 3),(R u3 (R u1 Z89 1) 3)⟩,⟨(R (R Z1513 u85 85) u89 89),Z6632,(R (R Z1513 u85 85) u89 89),(R (R Z1513 u85 85) u89 89)⟩,(R u48 Z2471 48),Z3813⟩,⟨⟨Z459,Z5813,Z459,Z459⟩,⟨(R u3 Z1772 3),(R Z7324 u75 75),(R u3 Z1772 3),(R u3 Z1772 3)⟩,Z2782,Z4863⟩,⟨⟨Z764,Z6050,Z764,Z764⟩,⟨Z1992,(R Z7705 u89 89),Z1992,Z1992⟩,(R u57 Z3111 57),Z5122⟩,⟨⟨(R Z1145 u85 85),Z6324,(R Z1145 u85 85),(R Z1145 u85 85)⟩,(R u48 Z2260 48),Z3496,Z5306⟩⟩,⟨⟨⟨Z160,Z5649,Z160,Z160⟩,⟨(R u96 Z1546 96),(R (R Z6778 u75 75) u125 125),(R u96 Z1546 96),(R u96 Z1546 96)⟩,(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115) u121 121),Z3861⟩,⟨⟨Z522,Z5859,Z522,Z522⟩,⟨Z1845,(R (R Z7376 u75 75) u125 125),Z1845,Z1845⟩,Z2827,Z4932⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z6120,(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,Z2027,(R Z3233 u59 59),Z5160⟩,⟨⟨(R u32 Z1209 32),(R Z6402 u85 85),(R u32 Z1209 32),(R u32 Z1209 32)⟩,Z2320,Z3572,Z5386⟩⟩,⟨⟨⟨(R (R Z270 u2 2) u5 5),Z5744,(R (R Z270 u2 2) u5 5),(R (R Z270 u2 2) u5 5)⟩,⟨(R u32 Z1628 32),(R Z6975 u85 85),(R u32 Z1628 32),(R u32 Z1628 32)⟩,Z2670,Z3883⟩,⟨⟨Z634,Z5954,Z634,Z634⟩,⟨(R (R (R Z1896 u5 5) u33 33) u53 53),Z7532,(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R (R Z1896 u5 5) u33 33) u53 53)⟩,Z2890,Z5053⟩,⟨⟨Z1005,Z6216,Z1005,Z1005⟩,(R u112 Z2074 112),Z3328,Z5217⟩,⟨⟨Z1307,(R Z6472 u85 85),Z1307,Z1307⟩,(R u48 Z2360 48),Z3661,Z5455⟩⟩,⟨⟨⟨Z346,Z5773,Z346,Z346⟩,⟨(R u96 Z1656 96),(R Z7144 u125 125),(R u96 Z1656 96),(R u96 Z1656 96)⟩,Z2750,Z4779⟩,⟨⟨Z703,Z5998,Z703,Z703⟩,⟨Z1946,(R (R (R Z7642 u85 85) u89 89) u125 125),Z1946,Z1946⟩,(R u122 (R Z2997 u121 121) 122),Z5077⟩,⟨⟨Z1044,(R Z6272 u75 75),Z1044,Z1044⟩,(R u122 Z2182 122),Z3434,Z5262⟩,⟨⟨(R u32 Z1431 32),Z6556,(R u32 Z1431 32),(R u32 Z1431 32)⟩,(R u48 Z2409 48),Z3735,Z5480⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z99 1) 3),Z5562,(R u3 (R u1 Z99 1) 3),(R u3 (R u1 Z99 1) 3)⟩,⟨(R (R (R Z1517 u85 85) u89 89) u125 125),Z6656,(R (R (R Z1517 u85 85) u89 89) u125 125),(R (R (R Z1517 u85 85) u89 89) u125 125)⟩,(R u112 Z2476 112),Z3823⟩,⟨⟨Z478,Z5828,Z478,Z478⟩,⟨(R (R (R Z1815 u67 67) u97 97) u115 115),(R (R Z7334 u75 75) u85 85),(R (R (R Z1815 u67 67) u97 97) u115 115),(R (R (R Z1815 u67 67) u97 97) u115 115)⟩,Z2795,Z4872⟩,⟨⟨Z777,Z6064,Z777,Z777⟩,⟨Z1999,(R Z7714 u89 89),Z1999,Z1999⟩,(R u57 Z3118 57),Z5138⟩,⟨⟨Z1152,(R Z6346 u125 125),Z1152,Z1152⟩,(R u112 Z2275 112),Z3512,Z5313⟩⟩,⟨⟨⟨(R u66 Z181 66),Z5713,(R u66 Z181 66),(R u66 Z181 66)⟩,⟨(R u32 Z1573 32),(R Z6830 u89 89),(R u32 Z1573 32),(R u32 Z1573 32)⟩,(R u113 Z2552 113),Z3866⟩,⟨⟨Z588,Z5865,Z588,Z588⟩,⟨Z1854,(R (R Z7394 u75 75) u125 125),Z1854,Z1854⟩,(R Z2835 u115 115),Z4957⟩,⟨⟨Z922,Z6132,Z922,Z922⟩,(R u48 Z2044 48),Z3264,Z5177⟩,⟨⟨(R u32 Z1219 32),Z6420,(R u32 Z1219 32),(R u32 Z1219 32)⟩,Z2332,Z3615,Z5394⟩⟩,⟨⟨⟨(R u66 Z291 66),Z5749,(R u66 Z291 66),(R u66 Z291 66)⟩,⟨(R u32 Z1638 32),(R Z6987 u89 89),(R u32 Z1638 32),(R u32 Z1638 32)⟩,Z2674,Z4750⟩,⟨⟨(R Z668 u69 69),Z5964,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨Z1911,(R Z7551 u125 125),Z1911,Z1911⟩,(R u57 (R u49 Z2911 49) 57),Z5060⟩,⟨⟨Z1018,(R Z6238 u75 75),Z1018,Z1018⟩,(R (R (R Z2133 u73 73) u97 97) u121 121),Z3337,Z5230⟩,⟨⟨(R u122 Z1353 122),(R (R Z6490 u85 85) u125 125),(R u122 Z1353 122),(R u122 Z1353 122)⟩,(R u48 Z2364 48),Z3672,Z5463⟩⟩,⟨⟨⟨(R Z351 u67 67),Z5785,(R Z351 u67 67),(R Z351 u67 67)⟩,⟨Z1723,(R Z7238 u89 89),Z1723,Z1723⟩,(R (R Z2759 u50 50) u53 53),Z4804⟩,⟨⟨Z721,Z6012,Z721,Z721⟩,⟨Z1954,(R Z7688 u89 89),Z1954,Z1954⟩,(R u123 Z3044 123),Z5091⟩,⟨⟨(R (R (R Z1068 u5 5) u17 17) u53 53),(R (R Z6290 u75 75) u125 125),(R (R (R Z1068 u5 5) u17 17) u53 53),(R (R (R Z1068 u5 5) u17 17) u53 53)⟩,(R Z2212 u59 59),Z3452,Z5266⟩,⟨⟨(R u96 Z1445 96),Z6574,(R u96 Z1445 96),(R u96 Z1445 96)⟩,(R u112 Z2428 112),Z3756,Z5493⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p18695 ok18695)
