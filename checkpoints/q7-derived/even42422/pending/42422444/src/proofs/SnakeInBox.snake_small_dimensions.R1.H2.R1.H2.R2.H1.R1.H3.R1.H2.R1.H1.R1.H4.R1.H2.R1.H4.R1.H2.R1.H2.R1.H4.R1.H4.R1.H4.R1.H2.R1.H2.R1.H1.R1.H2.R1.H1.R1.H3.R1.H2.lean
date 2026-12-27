import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1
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
private def s35033 : Store4 := (node (node (node (node (node (node (lf 1138823) (lf 3162439) (lf 8707755005684329529380) (lf 1138823)) (node (lf 11879686289) (lf 7527172394363048755240) (lf 11879686289) (lf 11879686289)) (node (lf 999913480378728590) (lf 141296639754252) (lf 999913480378728590) (lf 999913480378728590)) (node (lf 132507057873069) (lf 738667307521572876) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 43433863667727) (lf 3408249) (lf 9003074068540780544074) (lf 43433863667727)) (node (lf 4094124061) (lf 7600896323561772761134) (lf 4094124061) (lf 4094124061)) (node (lf 9076798002144061571270) (lf 15570575464) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 69827109511255) (lf 891790796242894862) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 981871590655615114) (lf 9371630615761105649680) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 1459212463857270853) (lf 8855364999165921312826) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 14832853205) (lf 1157552660737228868) (lf 14832853205) (lf 14832853205)) (node (lf 1144052860663316666) (lf 891820488291565636) (lf 1144052860663316666) (lf 1144052860663316666))) (node (node (lf 89464347826477860678565896) (lf 9372062965723380514840) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 113813212455051) (lf 9372026966613175435342) (lf 113813212455051) (lf 113813212455051)) (node (lf 1892455) (lf 135249057988616) (lf 1892455) (lf 1892455)) (node (lf 3178765) (lf 134153975529546) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1188989886728962057) (lf 3391821) (lf 1126007667169984554) (lf 1188989886728962057)) (node (lf 1482805) (lf 6641611587432091074604) (lf 1482805) (lf 1482805)) (node (lf 16174948559) (lf 17248141326) (lf 16174948559) (lf 16174948559)) (node (lf 8523751471) (lf 9076689873965052117004) (lf 8523751471) (lf 8523751471))) (node (node (lf 6420178585566483398790) (lf 3383707) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 4228341815) (lf 9371873826633658515502) (lf 4228341815) (lf 4228341815)) (node (lf 8120901657) (lf 14094180506) (lf 8120901657) (lf 8120901657)) (node (lf 1144050661371723990) (lf 9002920913168100835342) (lf 1144050661371723990) (lf 1144050661371723990))) (node (node (lf 8117414157133615939732) (lf 9297933711458680799248) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 118211393167559) (lf 8855355999663247949896) (lf 118211393167559) (lf 118211393167559)) (node (lf 8523604055) (lf 1157562556476244038) (lf 8523604055) (lf 8523604055)) (node (lf 139105067245789) (lf 137453047545978) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 32438747504683) (lf 7896107269240841109532) (lf 32438747504683) (lf 32438747504683)) (node (lf 59929625469003) (lf 9372062999808240975958) (lf 59929625469003) (lf 59929625469003)) (node (lf 66527500755017) (lf 7453376393276635529224) (lf 66527500755017) (lf 66527500755017)) (node (lf 3473689) (lf 137455463252086) (lf 3473689) (lf 3473689)))) (node (node (node (lf 9597722763) (lf 3490145) (lf 1108019656671526954) (lf 9597722763)) (node (lf 16577405111) (lf 9371765739143089799212) (lf 16577405111) (lf 16577405111)) (node (lf 1531274456747122756) (lf 1157554856136638478) (lf 1531274456747122756) (lf 1531274456747122756)) (node (lf 132507057856689) (lf 1107966881724022798) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 7674638256168252850316) (lf 900827139401121836) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 17114325167) (lf 9371909858729212428340) (lf 17114325167) (lf 17114325167)) (node (lf 12765696389844770185290) (lf 1157533966891794468) (lf 12765696389844770185290) (lf 12765696389844770185290)) (node (lf 113643749955257345633878072) (lf 1212458) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 1319071) (lf 9371873810140984098832) (lf 1319071) (lf 1319071)) (node (lf 57729259986953) (lf 9371927884122838220872) (lf 57729259986953) (lf 57729259986953)) (node (lf 778329) (lf 1157559260491448428) (lf 778329) (lf 778329)) (node (lf 8523800671) (lf 108862657576996) (lf 8523800671) (lf 8523800671))) (node (node (lf 130304007577741) (lf 9372080982320913285148) (lf 130304007577741) (lf 130304007577741)) (node (lf 130306155323533) (lf 141302814277665) (lf 130306155323533) (lf 130306155323533)) (node (lf 136904835670185) (lf 7453124193896525578252) (lf 136904835670185) (lf 136904835670185)) (node (lf 3309861) (lf 1044942876025094212) (lf 3309861) (lf 3309861)))) (node (node (node (lf 95118293049483) (lf 3285391) (lf 9002920943954426413126) (lf 95118293049483)) (node (lf 12416622745) (lf 8855364991469339918380) (lf 12416622745) (lf 12416622745)) (node (lf 121510330671253) (lf 141303619944564) (lf 121510330671253) (lf 121510330671253)) (node (lf 68727329169461) (lf 891797398144729102) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 101715094446217) (lf 1135020368882270286) (lf 101715094446217) (lf 101715094446217)) (node (lf 1548465) (lf 9371900852629469298742) (lf 1548465) (lf 1548465)) (node (lf 138003407790235) (lf 111061479538730) (lf 138003407790235) (lf 138003407790235)) (node (lf 68727731871803) (lf 134150754566260) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 11745435783) (lf 7896107267041817853976) (lf 11745435783) (lf 11745435783)) (node (lf 128107668906181) (lf 9371927886321861476428) (lf 128107668906181) (lf 128107668906181)) (node (lf 2105565) (lf 8707502788712033533960) (lf 2105565) (lf 2105565)) (node (lf 2105593) (lf 111063828348996) (lf 2105593) (lf 2105593))) (node (node (lf 11879702671) (lf 9372026940224896368670) (lf 11879702671) (lf 11879702671)) (node (lf 5302214727) (lf 909815644542287880) (lf 5302214727) (lf 5302214727)) (node (lf 7181262891) (lf 9395585036) (lf 7181262891) (lf 7181262891)) (node (lf 3326259) (lf 1126027460527210600) (lf 3326259) (lf 3326259))))) (node (node (node (node (lf 9597689991) (lf 3342663) (lf 1062964971787092004) (lf 9597689991)) (node (lf 16174686353) (lf 7600977385056530694184) (lf 16174686353) (lf 16174686353)) (node (lf 5436465229) (lf 1157533965281181708) (lf 5436465229) (lf 5436465229)) (node (lf 132507057627309) (lf 945846091096817676) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 96216999387275) (lf 3506553) (lf 1062977069502005352) (lf 96216999387275)) (node (lf 8389107741) (lf 7600959373956556062766) (lf 8389107741) (lf 8389107741)) (node (lf 1108007568621101254) (lf 16375881844) (lf 1108007568621101254) (lf 1108007568621101254)) (node (lf 69826975162455) (lf 1107963581577904142) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 1286173) (lf 9371648630159615164432) (lf 1286173) (lf 1286173)) (node (lf 117111747322053) (lf 8855401027962940342330) (lf 117111747322053) (lf 117111747322053)) (node (lf 14832804045) (lf 1157562556342026308) (lf 14832804045) (lf 14832804045)) (node (lf 2072701) (lf 1107993270405742660) (lf 2072701) (lf 2072701))) (node (node (lf 15637749925) (lf 9371702679952213475356) (lf 15637749925) (lf 15637749925)) (node (lf 129207314800843) (lf 8855401042256591503444) (lf 129207314800843) (lf 129207314800843)) (node (lf 974951) (lf 909811796251590664) (lf 974951) (lf 974951)) (node (lf 3244303) (lf 15839412332) (lf 3244303) (lf 3244303)))) (node (node (node (lf 92919001325703) (lf 3424597) (lf 115462277513258) (lf 92919001325703)) (node (lf 101716973625493) (lf 6715425585324827770924) (lf 101716973625493) (lf 101716973625493)) (node (lf 14027432081) (lf 141296773971982) (lf 14027432081) (lf 14027432081)) (node (lf 8523472943) (lf 9224281840953506480140) (lf 8523472943) (lf 8523472943))) (node (node (lf 7600842271574581174406) (lf 1135014318145765392) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 4228309023) (lf 9371927869829187059758) (lf 4228309023) (lf 4228309023)) (node (lf 14564384921) (lf 141303083122796) (lf 14564384921) (lf 14564384921)) (node (lf 1144050110474928310) (lf 1062964970310696974) (lf 1144050110474928310) (lf 1144050110474928310))) (node (node (lf 10551960982613844549646) (lf 8855220860888101011472) (lf 10551960982613844549646) (lf 10551960982613844549646)) (node (lf 118210990497927) (lf 7822347338732888768584) (lf 118210990497927) (lf 118210990497927)) (node (lf 8523603999) (lf 1157554860163170378) (lf 8523603999) (lf 8523603999)) (node (lf 139105067049149) (lf 1261610) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 1342130966965370923) (lf 9371864809538799108124) (lf 1342130966965370923) (lf 1342130966965370923)) (node (lf 100344827939109294114897932) (lf 9372026973210245202010) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 66527500509225) (lf 9076689871766028861448) (lf 66527500509225) (lf 66527500509225)) (node (lf 3391773) (lf 1062939682348564516) (lf 3391773) (lf 3391773)))) (node (node (node (lf 13624270987) (lf 3195235) (lf 8560199085085080240196) (lf 13624270987)) (node (lf 8120639543) (lf 7527172396562072010796) (lf 8120639543) (lf 8120639543)) (node (lf 134704738771155) (lf 1319060) (lf 134704738771155) (lf 134704738771155)) (node (lf 9445818463007429755056) (lf 107761669537806) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 117108525703317) (lf 1144021519950659638) (lf 117108525703317) (lf 117108525703317)) (node (lf 499745) (lf 9372062981116543303732) (lf 499745) (lf 499745)) (node (lf 138003542139083) (lf 141301338374180) (lf 138003542139083) (lf 138003542139083)) (node (lf 136905775456441) (lf 1720468) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 1351717) (lf 9372026932528314974224) (lf 1351717) (lf 1351717)) (node (lf 99135754527527676485877768) (lf 9298276015816687157320) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 1056861) (lf 1157562559563251828) (lf 1056861) (lf 1056861)) (node (lf 140204578889919) (lf 135250937036836) (lf 140204578889919) (lf 140204578889919))) (node (node (lf 130304812884109) (lf 7379481342685233922078) (lf 130304812884109) (lf 130304812884109)) (node (lf 130306960629901) (lf 725157614459142152) (lf 130306960629901) (lf 130306960629901)) (node (lf 1117020816129196200) (lf 9076437672385918910476) (lf 1117020816129196200) (lf 1117020816129196200)) (node (lf 3522857) (lf 1126007669317910596) (lf 3522857) (lf 3522857)))) (node (node (node (lf 112710479126669) (lf 3441009) (lf 1062964974068793414) (lf 112710479126669)) (node (lf 16711622809) (lf 8855419034664868462636) (lf 16711622809) (lf 16711622809)) (node (lf 9003002018649834406036) (lf 2105498) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 13724936101522781667380) (lf 1098962981004148750) (lf 13724936101522781667380) (lf 13724936101522781667380))) (node (node (lf 972878685320454280) (lf 1144031966183538774) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 1515681) (lf 9372026953419035902006) (lf 1515681) (lf 1515681)) (node (lf 9224371956933029609626) (lf 127554154201130) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 69827243499579) (lf 891802896105521188) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 15503532167) (lf 9371864807339775852568) (lf 15503532167) (lf 15503532167)) (node (lf 8560262142083443769540) (lf 9298276018015710412876) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1777825) (lf 84672328564744) (lf 1777825) (lf 1777825)) (node (lf 3318163) (lf 134153572876356) (lf 3318163) (lf 3318163))) (node (node (lf 3288719377) (lf 8855211866882985787432) (lf 3288719377) (lf 3288719377)) (node (lf 5302214671) (lf 1062938031873163272) (lf 5302214671) (lf 5302214671)) (node (lf 137454793089226) (lf 14094008332) (lf 137454793089226) (lf 137454793089226)) (node (lf 3408193) (lf 1126034057596977268) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 13355835527) (lf 3490121) (lf 9224416962136467374116) (lf 13355835527)) (node (lf 483381) (lf 9371873823335123632168) (lf 483381) (lf 483381)) (node (lf 5436448841) (lf 141301338177548) (lf 5436448841) (lf 5436448841)) (node (lf 1080994218401956012) (lf 115458116501516) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 113809185431687) (lf 3277179) (lf 1108015264799047788) (lf 113809185431687)) (node (lf 16980091067) (lf 9371846805035894243374) (lf 16980091067) (lf 16980091067)) (node (lf 5973401673) (lf 17249026170) (lf 5973401673) (lf 5973401673)) (node (lf 113038991888536552793096246) (lf 8560172033800502018062) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 10478164998020239958028) (lf 6862963493724590800912) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 116561924366530) (lf 9371927876426256826426) (lf 116561924366530) (lf 116561924366530)) (node (lf 14832738461) (lf 1044943976006484038) (lf 14832738461) (lf 14832738461)) (node (lf 68727732019293) (lf 1044943975134068806) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 15637881001) (lf 9371720694350722990108) (lf 15637881001) (lf 15637881001)) (node (lf 8634004080183119200394) (lf 9372026969911710318676) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 15638257863) (lf 945846090828382216) (lf 15638257863) (lf 15638257863)) (node (lf 3408145) (lf 129757942218856) (lf 3408145) (lf 3408145)))) (node (node (node (lf 110511187435657) (lf 3359067) (lf 1107996566926999594) (lf 110511187435657)) (node (lf 134702322458773) (lf 7600869300864496861228) (lf 134702322458773) (lf 134702322458773)) (node (lf 120410953392339) (lf 1157533965415399438) (lf 120410953392339) (lf 120410953392339)) (node (lf 13503584173789402480686) (lf 1108000966450266124) (lf 13503584173789402480686) (lf 13503584173789402480686))) (node (node (lf 82209907356971112272592904) (lf 927848736091652124) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 12819325111) (lf 9372062977818008420398) (lf 12819325111) (lf 12819325111)) (node (lf 16711885001) (lf 141303754211446) (lf 16711885001) (lf 16711885001)) (node (lf 66528440393785) (lf 9003074035555431710734) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 999903581619609754) (lf 7527172381168909221904) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 7896134315035445444742) (lf 9371873840927309676616) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 14967070879) (lf 141302815146088) (lf 14967070879) (lf 14967070879)) (node (lf 9445872513900345131228) (lf 1720474) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 59926403964965) (lf 8855401011470265925660) (lf 59926403964965) (lf 59926403964965)) (node (lf 121509793849541) (lf 9298276037806919712880) (lf 121509793849541) (lf 121509793849541)) (node (lf 13282196222757367775272) (lf 1098993766927073288) (lf 13282196222757367775272) (lf 13282196222757367775272)) (node (lf 3522845) (lf 108861986488362) (lf 3522845) (lf 3522845)))) (node (node (node (lf 24740957921293) (lf 3342691) (lf 1044950575425060932) (lf 24740957921293)) (node (lf 3825541145) (lf 9150485875051465343020) (lf 3825541145) (lf 3825541145)) (node (lf 121510330785941) (lf 107762945261636) (lf 121510330785941) (lf 121510330785941)) (node (lf 8255365235) (lf 127552879132686) (lf 8255365235) (lf 8255365235))) (node (node (lf 116558702772373) (lf 963880284506996808) (lf 116558702772373) (lf 116558702772373)) (node (lf 1056817) (lf 7600959378354602573878) (lf 1056817) (lf 1056817)) (node (lf 138003676356819) (lf 1098968477689872420) (lf 138003676356819) (lf 138003676356819)) (node (lf 9445854497302006923448) (lf 16509993078) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 160531650773029) (lf 9371648634557661675544) (lf 160531650773029) (lf 160531650773029)) (node (lf 128106595147973) (lf 9150512914241415659596) (lf 128106595147973) (lf 128106595147973)) (node (lf 106390194915959185433296928) (lf 7305541231908302716936) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 1153061708849987774) (lf 13556596778) (lf 1153061708849987774) (lf 1153061708849987774))) (node (node (lf 1062952877965025420) (lf 9371783745845017919518) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 8707854109071898132620) (lf 17248092168) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 8255283307) (lf 738671712144752652) (lf 8255283307) (lf 8255283307)) (node (lf 3309867) (lf 1098987171065266246) (lf 3309867) (lf 3309867)))) (node (node (node (lf 918820095555379338) (lf 3539313) (lf 9076843028238220197958) (lf 918820095555379338)) (node (lf 8254873643) (lf 9298239971626505338924) (lf 8254873643) (lf 8254873643)) (node (lf 12618104422856315822150) (lf 13154656324) (lf 12618104422856315822150) (lf 12618104422856315822150)) (node (lf 138555110105268) (lf 7231862345302922264590) (lf 138555110105268) (lf 138555110105268))) (node (node (lf 102814874558603) (lf 1144050657881211000) (lf 102814874558603) (lf 102814874558603)) (node (lf 2105505) (lf 8855337977568157040698) (lf 2105505) (lf 2105505)) (node (lf 8389369947) (lf 141303753916458) (lf 8389369947) (lf 8389369947)) (node (lf 140204713140459) (lf 1125990076729212964) (lf 140204713140459) (lf 140204713140459))) (node (node (lf 126456052433064) (lf 7896161310237346398232) (lf 126456052433064) (lf 126456052433064)) (node (lf 1663051) (lf 8855401038958056620110) (lf 1663051) (lf 1663051)) (node (lf 876647) (lf 115458654142472) (lf 876647) (lf 876647)) (node (lf 3482023) (lf 14094483526) (lf 3482023) (lf 3482023))) (node (node (lf 7583703085) (lf 9150368779262130241576) (lf 7583703085) (lf 7583703085)) (node (lf 114912858267791) (lf 1157562552315494408) (lf 114912858267791) (lf 114912858267791)) (node (lf 62129722466349) (lf 135249326424076) (lf 62129722466349) (lf 62129722466349)) (node (lf 3522881) (lf 1107975676205809700) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 40133852274697) (lf 3244363) (lf 891820483057057834) (lf 40133852274697)) (node (lf 7718002743) (lf 9371927866530652176424) (lf 7718002743) (lf 7718002743)) (node (lf 5436416017) (lf 1157560353560641548) (lf 5436416017) (lf 5436416017)) (node (lf 8523751527) (lf 945864782794768396) (lf 8523751527) (lf 8523751527))) (node (node (lf 113810124955787) (lf 3473789) (lf 1126035160866701430) (lf 113810124955787)) (node (lf 12684992669) (lf 8043708253324154880046) (lf 12684992669) (lf 12684992669)) (node (lf 8120901717) (lf 108861986971718) (lf 8120901717) (lf 8120901717)) (node (lf 140204444672183) (lf 945864782928986126) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 121506572230805) (lf 7895981161854204739600) (lf 121506572230805) (lf 121506572230805)) (node (lf 12027736550504854519879) (lf 9298276008120105762874) (lf 12027736550504854519879) (lf 12027736550504854519879)) (node (lf 6376087631) (lf 1098987171535028294) (lf 6376087631) (lf 6376087631)) (node (lf 114852675792889672658288700) (lf 1098989369685868618) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 101716168319113) (lf 9297996768450533867548) (lf 101716168319113) (lf 101716168319113)) (node (lf 59928820162635) (lf 8855419057754612645974) (lf 59928820162635) (lf 59928820162635)) (node (lf 1892551) (lf 1062924286098227208) (lf 1892551) (lf 1892551)) (node (lf 3522833) (lf 134156257230956) (lf 3522833) (lf 3522833)))) (node (node (node (lf 900803498022609030) (lf 3375457) (lf 134154512400426) (lf 900803498022609030)) (node (lf 1098979476296204436) (lf 8855247897879028072492) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 119861130453186) (lf 141301338193934) (lf 119861130453186) (lf 119861130453186)) (node (lf 7584161841) (lf 738671712278970382) (lf 7584161841) (lf 7584161841))) (node (node (lf 79724190736521) (lf 1135014318951071772) (lf 79724190736521) (lf 79724190736521)) (node (lf 12819292335) (lf 9371846808334429126708) (lf 12819292335) (lf 12819292335)) (node (lf 67626206978123) (lf 90170758348836) (lf 67626206978123) (lf 67626206978123)) (node (lf 66528306077753) (lf 9224470993237368012814) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 270367) (lf 8855337954478412857360) (lf 270367) (lf 270367)) (node (lf 1646665) (lf 9150548940839411433544) (lf 1646665) (lf 1646665)) (node (lf 17114587343) (lf 1157554862176436328) (lf 17114587343) (lf 17114587343)) (node (lf 9445872510601273245884) (lf 16510042230) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 90673421238059478307651620) (lf 9150666010240467468316) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 121509793849485) (lf 141296773898254) (lf 121509793849485) (lf 121509793849485)) (node (lf 128108608430249) (lf 693632417335984140) (lf 128108608430249) (lf 128108608430249)) (node (lf 3522847) (lf 134150754304042) (lf 3522847) (lf 3522847)))) (node (node (node (lf 1207006484530069517) (lf 3178861) (lf 1126015368717877316) (lf 1207006484530069517)) (node (lf 12416639145) (lf 9150503889449974857772) (lf 12416639145) (lf 12416639145)) (node (lf 134704738771141) (lf 14094180500) (lf 134704738771141) (lf 134704738771141)) (node (lf 68727597867123) (lf 137448483930126) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 1253401) (lf 963882483530252364) (lf 1253401) (lf 1253401)) (node (lf 1564849) (lf 9371864823832450269238) (lf 1564849) (lf 1564849)) (node (lf 138003676356763) (lf 1157562554194542628) (lf 138003676356763) (lf 138003676356763)) (node (lf 69827377979483) (lf 107762475499588) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 11544101029) (lf 9371765728147973521432) (lf 11544101029) (lf 11544101029)) (node (lf 128107668906183) (lf 8855401037858544992332) (lf 128107668906183) (lf 128107668906183)) (node (lf 2105567) (lf 693632417067548680) (lf 2105567) (lf 2105567)) (node (lf 1056889) (lf 16375513130) (lf 1056889) (lf 1056889))) (node (node (lf 3288719403) (lf 9371846796239801221150) (lf 3288719403) (lf 3288719403)) (node (lf 44535523139655) (lf 882794046778015752) (lf 44535523139655) (lf 44535523139655)) (node (lf 876619) (lf 115458654175244) (lf 876619) (lf 876619)) (node (lf 3506477) (lf 129756466200684) (lf 3506477) (lf 3506477)))) (node (node (node (lf 1171471) (lf 3211639) (lf 1126015369120530506) (lf 1171471)) (node (lf 137451705696443) (lf 9372080991117006307372) (lf 137451705696443) (lf 137451705696443)) (node (lf 122609976631495) (lf 13557309514) (lf 122609976631495) (lf 122609976631495)) (node (lf 1135043461982617780) (lf 8707601871202370748430) (lf 1135043461982617780) (lf 1135043461982617780))) (node (node (lf 120407194820747) (lf 7526956208386795044880) (lf 120407194820747) (lf 120407194820747)) (node (lf 1663171) (lf 8043699252721969889338) (lf 1663171) (lf 1663171)) (node (lf 6241820701) (lf 1157536168062566468) (lf 6241820701) (lf 6241820701)) (node (lf 140204578660539) (lf 14094073898) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 1384489) (lf 8855401009271242670104) (lf 1384489) (lf 1384489)) (node (lf 1486246157188956235) (lf 9298140911126400680014) (lf 1486246157188956235) (lf 1486246157188956235)) (node (lf 1925351) (lf 111059801817096) (lf 1925351) (lf 1925351)) (node (lf 3178761) (lf 137452242026566) (lf 3178761) (lf 3178761))) (node (node (lf 11879702701) (lf 9371765736944066543656) (lf 11879702701) (lf 11879702701)) (node (lf 122609439662223) (lf 10805673996) (lf 122609439662223) (lf 122609439662223)) (node (lf 13429734148749316948012) (lf 115459056828428) (lf 13429734148749316948012) (lf 13429734148749316948012)) (node (lf 3227973) (lf 8707745998485074772004) (lf 3227973) (lf 3227973)))))) (node (node (node (node (node (lf 1597575) (lf 3211591) (lf 9002902910864219226148) (lf 1597575)) (node (lf 16174686381) (lf 7600959370658021179432) (lf 16174686381) (lf 16174686381)) (node (lf 999913480378695822) (lf 882794047046451212) (lf 999913480378695822) (lf 999913480378695822)) (node (lf 139104127639757) (lf 7231862344203410636812) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 1216014782356914191) (lf 3424633) (lf 9224434997425697816650) (lf 1216014782356914191)) (node (lf 8389107771) (lf 8855274920576303972398) (lf 8389107771) (lf 8389107771)) (node (lf 999917878962176198) (lf 17248878696) (lf 999917878962176198) (lf 999917878962176198)) (node (lf 69827109511223) (lf 909805195020812302) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 981886983952629915) (lf 7379400270195359711248) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 178125984563269) (lf 9298086856935755857978) (lf 178125984563269) (lf 178125984563269)) (node (lf 14832853197) (lf 1157554859760517188) (lf 14832853197) (lf 14832853197)) (node (lf 9372081034554964132026) (lf 909834886801080388) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 11879653541) (lf 9372080980121890029592) (lf 11879653541) (lf 11879653541)) (node (lf 129207314784459) (lf 9298276019115222040654) (lf 129207314784459) (lf 129207314784459)) (node (lf 860263) (lf 137448081276936) (lf 860263) (lf 860263)) (node (lf 3293453) (lf 135253487173706) (lf 3293453) (lf 3293453)))) (node (node (node (lf 84122371432583) (lf 3457357) (lf 909835981346619434) (lf 84122371432583)) (node (lf 4094074917) (lf 7600842279266732589100) (lf 4094074917) (lf 4094074917)) (node (lf 14027448465) (lf 141297580097550) (lf 14027448465) (lf 14027448465)) (node (lf 7583948847) (lf 8560199054298754662412) (lf 7583948847) (lf 7583948847))) (node (node (lf 7600770206283894702214) (lf 3408255) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 4228341807) (lf 9150548926545760272430) (lf 4228341807) (lf 4228341807)) (node (lf 14564384981) (lf 17248698522) (lf 14564384981) (lf 14564384981)) (node (lf 1144050661371723958) (lf 9076707889463073259534) (lf 1144050661371723958) (lf 1144050661371723958))) (node (node (lf 8117414157133615939724) (lf 9371720687753653223440) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 127007486189767) (lf 9150503904843137646664) (lf 127007486189767) (lf 127007486189767)) (node (lf 6376054815) (lf 141301338685514) (lf 6376054815) (lf 6376054815)) (node (lf 139105067245757) (lf 1126027460124557416) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 10994736881380318609451) (lf 8855337961075482624028) (lf 10994736881380318609451) (lf 10994736881380318609451)) (node (lf 59928551710733) (lf 9372081014206750490710) (lf 59928551710733) (lf 59928551710733)) (node (lf 66528037642313) (lf 945864782526332936) (lf 66528037642313) (lf 66528037642313)) (node (lf 3490073) (lf 90170288586788) (lf 3490073) (lf 3490073)))) (node (node (node (lf 10403029131) (lf 3514795) (lf 945864786552864836) (lf 10403029131)) (node (lf 16577454263) (lf 7379535393577343860780) (lf 16577454263) (lf 16577454263)) (node (lf 1531287651155116117) (lf 1157559254183215118) (lf 1531287651155116117) (lf 1531287651155116117)) (node (lf 1153054011597586608) (lf 10335928334) (lf 1153054011597586608) (lf 1153054011597586608))) (node (node (lf 7674638256168252850312) (lf 927848737165393964) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 17114325151) (lf 8855419039062914973748) (lf 17114325151) (lf 17114325151)) (node (lf 121510733439179) (lf 1157536165915082788) (lf 121510733439179) (lf 121510733439179)) (node (lf 136905775554793) (lf 13154549828) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 1319069) (lf 8855391997673941401616) (lf 1319069) (lf 1319069)) (node (lf 57729259970569) (lf 9150666034429723279432) (lf 57729259970569) (lf 57729259970569)) (node (lf 1056863) (lf 1157560360003092588) (lf 1056863) (lf 1056863)) (node (lf 8523800639) (lf 111061680865316) (lf 8523800639) (lf 8523800639))) (node (node (lf 103915460010125) (lf 6641602572536254922782) (lf 103915460010125) (lf 103915460010125)) (node (lf 130306960629957) (lf 141303082745889) (lf 130306960629957) (lf 130306960629957)) (node (lf 1117024664621465800) (lf 945833996468731916) (lf 1117024664621465800) (lf 1117024664621465800)) (node (lf 3326245) (lf 1062957274534608964) (lf 3326245) (lf 3326245)))) (node (node (node (lf 112710479093899) (lf 3309935) (lf 9076707920249398837318) (lf 112710479093899)) (node (lf 16711622837) (lf 9298086849239174463532) (lf 16711622837) (lf 16711622837)) (node (lf 134704470204565) (lf 141303754162294) (lf 134704470204565) (lf 134704470204565)) (node (lf 13724936103172250681428) (lf 115459056844814) (lf 13724936103172250681428) (lf 13724936103172250681428))) (node (node (lf 119307280490633) (lf 963886881576763476) (lf 119307280490633) (lf 119307280490633)) (node (lf 1548449) (lf 9371909859828724056118) (lf 1548449) (lf 1548449)) (node (lf 9224371956933029675210) (lf 141300800765994) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 69827243696219) (lf 135250266194038) (lf 69827243696219) (lf 69827243696219))) (node (node (lf 15503581353) (lf 8855337958876459368472) (lf 15503581353) (lf 15503581353)) (node (lf 119310502109321) (lf 9150666036628746534988) (lf 119310502109321) (lf 119310502109321)) (node (lf 1810593) (lf 9002650693891923230728) (lf 1810593) (lf 1810593)) (node (lf 2105585) (lf 14094467140) (lf 2105585) (lf 2105585))) (node (node (lf 12819226767) (lf 9372062969021915398174) (lf 12819226767) (lf 12819226767)) (node (lf 43435743043599) (lf 1157536164036034568) (lf 43435743043599) (lf 43435743043599)) (node (lf 16846266603) (lf 107761535320076) (lf 16846266603) (lf 16846266603)) (node (lf 3391797) (lf 1108015261040951404) (lf 3391797) (lf 3391797))))) (node (node (node (node (lf 1122439) (lf 3408201) (lf 1098993768806121508) (lf 1122439)) (node (lf 3959873589) (lf 9371864816135868874792) (lf 3959873589) (lf 3959873589)) (node (lf 5436465225) (lf 1157536164304470028) (lf 5436465225) (lf 5436465225)) (node (lf 139104127393965) (lf 8560027917512914272268) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 113809185431691) (lf 3187075) (lf 1108013065775792232) (lf 113809185431691)) (node (lf 12685107381) (lf 7822320302841473335342) (lf 12685107381) (lf 12685107381)) (node (lf 1108007568553951430) (lf 17248977012) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 69826975031351) (lf 1125977980355821582) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 1279055281669775372) (lf 7379409277394614468624) (lf 1279055281669775372) (lf 1279055281669775372)) (node (lf 954875284611965122) (lf 8855419042361449857082) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 16980353237) (lf 909835987185123398) (lf 16980353237) (lf 16980353237)) (node (lf 68727732084845) (lf 1126007668915257412) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 11879653513) (lf 6641602571436743295004) (lf 11879653513) (lf 11879653513)) (node (lf 129207314768011) (lf 9371909876321398472788) (lf 129207314768011) (lf 129207314768011)) (node (lf 843847) (lf 1044919785072951304) (lf 843847) (lf 843847)) (node (lf 3293455) (lf 16376283252) (lf 3293455) (lf 3293455)))) (node (node (node (lf 110511187370119) (lf 3539285) (lf 1044946171204288554) (lf 110511187370119)) (node (lf 134702591025317) (lf 6862999537914772619308) (lf 134702591025317) (lf 134702591025317)) (node (lf 16174948553) (lf 882794047180668942) (lf 16174948553) (lf 16174948553)) (node (lf 13503584177088205996110) (lf 1044950571666964492) (lf 13503584177088205996110) (lf 13503584177088205996110))) (node (node (lf 7600842271574514024582) (lf 878288799225069596) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 4228243487) (lf 9150666020136072118318) (lf 4228243487) (lf 4228243487)) (node (lf 14564368585) (lf 141303619993716) (lf 14564368585) (lf 14564368585)) (node (lf 2039929) (lf 1098993767329726478) (lf 2039929) (lf 2039929))) (node (node (lf 10551960982613844549646) (lf 9371729694952907980816) (lf 10551960982613844549646) (lf 10551960982613844549646)) (node (lf 127007083520135) (lf 8855365006862502707272) (lf 127007083520135) (lf 127007083520135)) (node (lf 14967070935) (lf 1157559258209747018) (lf 14967070935) (lf 14967070935)) (node (lf 139104664527069) (lf 13154598980) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 1417261) (lf 8855364982673246896156) (lf 1417261) (lf 1417261)) (node (lf 114912724082885) (lf 9298276025712291807322) (lf 114912724082885) (lf 114912724082885)) (node (lf 13282196226605860044872) (lf 8560199052099731406856) (lf 13282196226605860044872) (lf 13282196226605860044872)) (node (lf 3440925) (lf 1107975678622351396) (lf 3440925) (lf 3440925)))) (node (node (node (lf 13624369291) (lf 3228003) (lf 8707773037675025088580) (lf 13624369291)) (node (lf 3825639465) (lf 7896107278036934131756) (lf 3825639465) (lf 3825639465)) (node (lf 119311307530389) (lf 2105492) (lf 119311307530389) (lf 119311307530389)) (node (lf 7986913395) (lf 108861181181966) (lf 7986913395) (lf 7986913395))) (node (node (lf 117110136316053) (lf 1135014320964337722) (lf 117110136316053) (lf 117110136316053)) (node (lf 466993) (lf 9372080995515052818484) (lf 466993) (lf 466993)) (node (lf 121510733373595) (lf 1157552658589745188) (lf 121510733373595) (lf 121510733373595)) (node (lf 136905641238745) (lf 15570468968) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 29140078370853) (lf 9372062961325334003728) (lf 29140078370853) (lf 29140078370853)) (node (lf 99135754527527676485861384) (lf 9372062992111659581512) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 729169) (lf 1157562559697469558) (lf 729169) (lf 729169)) (node (lf 140204578693311) (lf 137449960325156) (lf 140204578693311) (lf 140204578693311))) (node (node (lf 846773498580074636) (lf 8855220868584682405918) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 8707854109071898132676) (lf 1157503178686709768) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1117024664621220008) (lf 9224011624975863758860) (lf 1117024664621220008) (lf 1117024664621220008)) (node (lf 3162411) (lf 115462009733190) (lf 3162411) (lf 3162411)))) (node (node (node (lf 112711552868493) (lf 3457393) (lf 1098993771087822918) (lf 112711552868493)) (node (lf 1531963) (lf 9298140892434703007788) (lf 1531963) (lf 1531963)) (node (lf 9003002018649834291348) (lf 11007172644) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 139104933028053) (lf 1107970180258906126) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 7969822190145161560200) (lf 1135039060579942512) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 2105529) (lf 9372062982216054931510) (lf 2105529) (lf 2105529)) (node (lf 1810525) (lf 141302814277674) (lf 1810525) (lf 1810525)) (node (lf 114248139091603013227069498) (lf 1044925283436396580) (lf 114248139091603013227069498) (lf 114248139091603013227069498))) (node (node (lf 12282355847) (lf 7822347312344609701912) (lf 12282355847) (lf 12282355847)) (node (lf 7969930299079227113608) (lf 9372062994310682837068) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 2105553) (lf 81372987605000) (lf 2105553) (lf 2105553)) (node (lf 3350935) (lf 135253084520516) (lf 3350935) (lf 3350935))) (node (node (lf 7583703087) (lf 7379481348182792060968) (lf 7583703087) (lf 7583703087)) (node (lf 5302181903) (lf 1157554855733985288) (lf 5302181903) (lf 5302181903)) (node (lf 1941613) (lf 127552744914956) (lf 1941613) (lf 1941613)) (node (lf 3440961) (lf 1126035157108605046) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 1630343) (lf 3539273) (lf 9003074047650059616292) (lf 1630343)) (node (lf 7718002741) (lf 8855419032465845207080) (lf 7718002741) (lf 7718002741)) (node (lf 7583965261) (lf 1157552656979132428) (lf 7583965261) (lf 7583965261)) (node (lf 1135037413930401964) (lf 1125976880844193804) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 96217938927759) (lf 3391869) (lf 1126029663308562540) (lf 96217938927759)) (node (lf 12685058221) (lf 7600977388355065577518) (lf 12685058221) (lf 12685058221)) (node (lf 8120901719) (lf 17248239658) (lf 8120901719) (lf 8120901719)) (node (lf 113039213249465437307715638) (lf 8707745986390446866446) (lf 113039213249465437307715638) (lf 113039213249465437307715638))) (node (node (lf 10478164998020239958028) (lf 7379472327789397770256) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 1630279) (lf 9150666026733141884986) (lf 1630279) (lf 1630279)) (node (lf 16980353181) (lf 1157552660871446598) (lf 16980353181) (lf 16980353181)) (node (lf 68727732019261) (lf 1098987170662613062) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 15637749897) (lf 7600842270470639566876) (lf 15637749897) (lf 15637749897)) (node (lf 8634058123378647646346) (lf 9298276022413756923988) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 1908967) (lf 9224110701968642834440) (lf 1908967) (lf 1908967)) (node (lf 3440913) (lf 134155988795496) (lf 3440913) (lf 3440913)))) (node (node (node (lf 110512261177481) (lf 3391835) (lf 1126010965704917034) (lf 110512261177481)) (node (lf 846777897163456660) (lf 7822230229749414133804) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 981902380739748034) (lf 909815644944941070) (lf 981902380739748034) (lf 981902380739748034)) (node (lf 1974385) (lf 9224434963340837355532) (lf 1974385) (lf 1974385))) (node (node (lf 82209907429036952849072140) (lf 954870333855924252) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 12819325103) (lf 9372080992216517935150) (lf 12819325103) (lf 12819325103)) (node (lf 14564270233) (lf 137449289236513) (lf 14564270233) (lf 14564270233)) (node (lf 66528440295513) (lf 9076861011850404134926) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 8191210140627843104910) (lf 7600959357463881646096) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 8486430125394151096454) (lf 8855392028460266979400) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 14967038159) (lf 141303083581548) (lf 14967038159) (lf 14967038159)) (node (lf 9445872513900345131196) (lf 15570518120) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 59927477723179) (lf 9371909845535072895004) (lf 59927477723179) (lf 59927477723179)) (node (lf 130305886871749) (lf 9372063014101892137072) (lf 130305886871749) (lf 130305886871749)) (node (lf 136905372803303) (lf 1126015364691345416) (lf 136905372803303) (lf 136905372803303)) (node (lf 3359007) (lf 14094123050) (lf 3359007) (lf 3359007)))) (node (node (node (lf 42333143965709) (lf 3178857) (lf 1062964973934575684) (lf 42333143965709)) (node (lf 8120639529) (lf 9371846803936382615596) (lf 8120639529) (lf 8120639529)) (node (lf 134704470319301) (lf 141300398719044) (lf 134704470319301) (lf 134704470319301)) (node (lf 974963) (lf 129751902421006) (lf 974963) (lf 974963))) (node (node (lf 954862087519273109) (lf 1080973874818842696) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 96718788214909369626001440) (lf 8855337975369133785142) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 122610245066907) (lf 1157559255659610148) (lf 122610245066907) (lf 122610245066907)) (node (lf 9445854496202495295672) (lf 16778428538) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 160532187643941) (lf 6420223625954293252120) (lf 160532187643941) (lf 160532187643941)) (node (lf 110514274869385) (lf 9298086866831360507980) (lf 110514274869385) (lf 110514274869385)) (node (lf 1827037) (lf 945832896688652296) (lf 1827037) (lf 1827037)) (node (lf 2105473) (lf 1720362) (lf 2105473) (lf 2105473))) (node (node (lf 1062952877763625100) (lf 7600959365160463040542) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 8707854107422429315212) (lf 141297580048392) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7315742795) (lf 81373256040460) (lf 7315742795) (lf 7315742795)) (node (lf 3326251) (lf 1107994370320023622) (lf 3326251) (lf 3326251)))) (node (node (node (lf 918828891648401546) (lf 3178869) (lf 9003074066341757288518) (lf 918828891648401546)) (node (lf 138001394393243) (lf 9372026947921477763116) (lf 138001394393243) (lf 138001394393243)) (node (lf 119311441748167) (lf 17248583748) (lf 119311441748167) (lf 119311441748167)) (node (lf 1135043461982617780) (lf 7305649321597894688782) (lf 1135043461982617780) (lf 1135043461982617780))) (node (node (lf 120407060603019) (lf 1144052856904466556) (lf 120407060603019) (lf 120407060603019)) (node (lf 9445588753034933305504) (lf 9150485882748046737466) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 6241869853) (lf 141304022384682) (lf 6241869853) (lf 6241869853)) (node (lf 140204713140443) (lf 107762072191018) (lf 140204713140443) (lf 140204713140443))) (node (node (lf 126455515512966) (lf 8855392002071987912728) (lf 126455515512966) (lf 126455515512966)) (node (lf 50033081294923) (lf 9150548944137946316878) (lf 50033081294923) (lf 50033081294923)) (node (lf 942183) (lf 10335879176) (lf 942183) (lf 942183)) (node (lf 3514795) (lf 127556637229126) (lf 3514795) (lf 3514795))) (node (node (lf 3288670225) (lf 7379517376979811090472) (lf 3288670225) (lf 3288670225)) (node (lf 122609439695047) (lf 725157614727577612) (lf 122609439695047) (lf 122609439695047)) (node (lf 68726792233005) (lf 137448349712396) (lf 68726792233005) (lf 68726792233005)) (node (lf 3547567) (lf 1125990074983727140) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 40134926016521) (lf 3260747) (lf 909834881834975274) (lf 40134926016521)) (node (lf 942135) (lf 9372026945722454507560) (lf 942135) (lf 942135)) (node (lf 7583965201) (lf 1157562552583929868) (lf 7583965201) (lf 7583965201)) (node (lf 7584145487) (lf 8560181039900245147660) (lf 7584145487) (lf 7584145487))) (node (node (lf 113811198697611) (lf 3506557) (lf 9224480049914646020200) (lf 113811198697611)) (node (lf 16980091053) (lf 8855364992568851546158) (lf 16980091053) (lf 16980091053)) (node (lf 5973385241) (lf 141300532985926) (lf 5973385241) (lf 5973385241)) (node (lf 136905775440087) (lf 8560181040999756775438) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 121506572230797) (lf 8043555114444149587984) (lf 121506572230797) (lf 121506572230797)) (node (lf 1468229558850879559) (lf 9372062984415078187066) (lf 1468229558850879559) (lf 1468229558850879559)) (node (lf 8523604059) (lf 1157559257941311558) (lf 8523604059) (lf 8523604059)) (node (lf 114852675792889672121417788) (lf 1126010967450140746) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 128105521160357) (lf 9371783744745506291740) (lf 128105521160357) (lf 128105521160357)) (node (lf 51132458688581) (lf 9150666042126304673878) (lf 51132458688581) (lf 51132458688581)) (node (lf 1908841) (lf 1125974681820938248) (lf 1908841) (lf 1908841)) (node (lf 3375385) (lf 135255768875116) (lf 3375385) (lf 3375385)))) (node (node (node (lf 900812294115631238) (lf 3408225) (lf 135254024044586) (lf 900812294115631238)) (node (lf 1098981675319459988) (lf 9150395803058917769260) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 1744981) (lf 1044923633766301710) (lf 1744981) (lf 1744981)) (node (lf 62129722695729) (lf 882786900355088398) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 97316511015053) (lf 963877533244899358) (lf 97316511015053) (lf 97316511015053)) (node (lf 12819292319) (lf 9371864822732938641460) (lf 12819292319) (lf 12819292319)) (node (lf 67626341195851) (lf 141298250367012) (lf 67626341195851) (lf 67626341195851)) (node (lf 113643749955258445950943320) (lf 9224480000436622770190) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 270365) (lf 9371846788543219826704) (lf 270365) (lf 270365)) (node (lf 57729259987013) (lf 8855419050058031251528) (lf 57729259987013) (lf 57729259987013)) (node (lf 14966972575) (lf 1157559260223012968) (lf 14966972575) (lf 14966972575)) (node (lf 2089087) (lf 16778477690) (lf 2089087) (lf 2089087))) (node (node (lf 90673421238059478307602444) (lf 9298239962830412316700) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 130305886871693) (lf 141300398063649) (lf 130305886871693) (lf 130305886871693)) (node (lf 136905372803273) (lf 6051171644292049518604) (lf 136905372803273) (lf 136905372803273)) (node (lf 3178789) (lf 135250265948202) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1207006484530167821) (lf 3244397) (lf 9224471022924181962820) (lf 1207006484530167821)) (node (lf 12416639129) (lf 9298077842039919706156) (lf 12416639129) (lf 12416639129)) (node (lf 119311307415701) (lf 17248698516) (lf 119311307415701) (lf 119311307415701)) (node (lf 68727597867093) (lf 738675010813853710) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 1261056277933719577) (lf 1144026468625399884) (lf 1261056277933719577) (lf 1261056277933719577)) (node (lf 1564833) (lf 7896134305132256542774) (lf 1564833) (lf 1564833)) (node (lf 138003407855819) (lf 141300398063658) (lf 138003407855819) (lf 138003407855819)) (node (lf 69827377979451) (lf 108861987127366) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 12080971941) (lf 7527172385566955733016) (lf 12080971941) (lf 12080971941)) (node (lf 128106595147913) (lf 8855419052257054507084) (lf 128106595147913) (lf 128106595147913)) (node (lf 1826977) (lf 7231763262812585050120) (lf 1826977) (lf 1826977)) (node (lf 1056881) (lf 16509747242) (lf 1056881) (lf 1056881))) (node (node (lf 34637770743823) (lf 8855364983772758523934) (lf 34637770743823) (lf 34637770743823)) (node (lf 5436465227) (lf 1157532865501102088) (lf 5436465227) (lf 5436465227)) (node (lf 876587) (lf 1062930885316018188) (lf 876587) (lf 876587)) (node (lf 3162419) (lf 134154512711796) (lf 3162419) (lf 3162419)))) (node (node (node (lf 25840603766799) (lf 3252619) (lf 8707908148962381332554) (lf 25840603766799)) (node (lf 1126004373065261210) (lf 7896026214343152943150) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 135804653068499) (lf 17248632906) (lf 135804653068499) (lf 135804653068499)) (node (lf 2023543) (lf 9002749776382260445198) (lf 2023543) (lf 2023543))) (node (node (lf 120409073901723) (lf 7600743184681767469072) (lf 120409073901723) (lf 120409073901723)) (node (lf 1728707) (lf 9298077849736501100602) (lf 1728707) (lf 1728707)) (node (lf 8389369933) (lf 115461875572804) (lf 8389369933) (lf 8389369933)) (node (lf 138004481663163) (lf 129752305074218) (lf 138004481663163) (lf 138004481663163))) (node (node (lf 57727112224777) (lf 8855419023669752184856) (lf 57727112224777) (lf 57727112224777)) (node (lf 1486246157188972619) (lf 9371927887421373104206) (lf 1486246157188972619) (lf 1486246157188972619)) (node (lf 1892547) (lf 14093975560) (lf 1892547) (lf 1892547)) (node (lf 3211529) (lf 14094516298) (lf 3211529) (lf 3211529))) (node (node (lf 11879702673) (lf 8043618178033072422952) (lf 11879702673) (lf 11879702673)) (node (lf 999913480378728646) (lf 17248124940) (lf 999913480378728646) (lf 999913480378728646)) (node (lf 13429788191944845393964) (lf 1044919785341386764) (lf 13429788191944845393964) (lf 13429788191944845393964)) (node (lf 3260741) (lf 7453376408669798318116) (lf 3260741) (lf 3260741)))))) (node (node (node (node (node (lf 1597579) (lf 3227975) (lf 945866983428669476) (lf 1597579)) (node (lf 11879653521) (lf 8043681228427855724584) (lf 11879653521) (lf 11879653521)) (node (lf 999912930287337614) (lf 882782501436162060) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 130307900154029) (lf 7305649320498383061004) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 1216014783430656015) (lf 3449251) (lf 9076897073632771997770) (lf 1216014783430656015)) (node (lf 8389107765) (lf 9297996778346138517550) (lf 8389107765) (lf 8389107765)) (node (lf 1108007568621101266) (lf 15839010924) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 66528440148023) (lf 115458250719246) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 981886983818403978) (lf 7526974222785304559632) (lf 981886983818403978) (lf 981886983818403978)) (node (lf 178126521434181) (lf 9371873833230728282170) (lf 178126521434181) (lf 178126521434181)) (node (lf 16980353243) (lf 1157559257807093828) (lf 16980353243) (lf 16980353243)) (node (lf 1135045110511911098) (lf 115461875466308) (lf 1135045110511911098) (lf 1135045110511911098))) (node (node (lf 12416524453) (lf 7526983236581629083676) (lf 12416524453) (lf 12416524453)) (node (lf 120410282221707) (lf 9372062995410194464846) (lf 120410282221707) (lf 120410282221707)) (node (lf 7986815079) (lf 84671522488328) (lf 7986815079) (lf 7986815079)) (node (lf 3326221) (lf 137452510462026) (lf 3326221) (lf 3326221)))) (node (node (node (lf 92918464454791) (lf 3490125) (lf 115462009045034) (lf 92918464454791)) (node (lf 7852171301) (lf 8855220876281263800364) (lf 7852171301) (lf 7852171301)) (node (lf 14027432137) (lf 738678859104550926) (lf 14027432137) (lf 14027432137)) (node (lf 8523669583) (lf 8707773006888699510796) (lf 8523669583) (lf 8523669583))) (node (node (lf 7600842263877932630150) (lf 3506559) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 4228341791) (lf 9371909855430677545006) (lf 4228341791) (lf 4228341791)) (node (lf 14564384969) (lf 127554154610792) (lf 14564384969) (lf 14564384969)) (node (lf 1144050661371592886) (lf 9224281842053018107918) (lf 1144050661371592886) (lf 1144050661371592886))) (node (node (lf 8117414157133615890572) (lf 7379481334988652527632) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 113812943986823) (lf 9298077857433082495048) (lf 113812943986823) (lf 113812943986823)) (node (lf 8523604047) (lf 1044946175029739594) (lf 8523604047) (lf 8523604047)) (node (lf 139105067180253) (lf 1126029659147812972) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 1342130966160048171) (lf 9298059818845317169180) (lf 1342130966160048171) (lf 1342130966160048171)) (node (lf 59928551661581) (lf 9150666044325327929434) (lf 59928551661581) (lf 59928551661581)) (node (lf 66528037642281) (lf 8707754990291166740488) (lf 66528037642281) (lf 66528037642281)) (node (lf 3522841) (lf 882795697253416996) (lf 3522841) (lf 3522841)))) (node (node (node (lf 13624254603) (lf 3539297) (lf 8560181070686570725444) (lf 13624254603)) (node (lf 135252682408119) (lf 8043618180232095678508) (lf 135252682408119) (lf 135252682408119)) (node (lf 12544308438262711230532) (lf 1157560353694859278) (lf 12544308438262711230532) (lf 12544308438262711230532)) (node (lf 1153054011597390000) (lf 90169483231246) (lf 1153054011597390000) (lf 1153054011597390000))) (node (node (lf 7674638256168252833928) (lf 963877534184423468) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 516157) (lf 9371927873127721943092) (lf 516157) (lf 516157)) (node (lf 138003542139091) (lf 115459727065121) (lf 138003542139091) (lf 138003542139091)) (node (lf 136905775554777) (lf 13288767558) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 1319065) (lf 9371900831738748370960) (lf 1319065) (lf 1319065)) (node (lf 99135754527527676485877828) (lf 9298239987019668127816) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 761945) (lf 1157562559026380908) (lf 761945) (lf 761945)) (node (lf 115457138711704186634616894) (lf 14094204964) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 130304812884133) (lf 7527046288075924013086) (lf 130304812884133) (lf 130304812884133)) (node (lf 121509793800333) (lf 141303619682337) (lf 121509793800333) (lf 121509793800333)) (node (lf 1117024664621465768) (lf 8559928838321111941132) (lf 1117024664621465768) (lf 1117024664621465768)) (node (lf 3424553) (lf 1098986071553638468) (lf 3424553) (lf 3424553)))) (node (node (node (lf 112711552835723) (lf 3342703) (lf 9224281872839343685702) (lf 112711552835723)) (node (lf 12416524441) (lf 9371873825534146887724) (lf 12416524441) (lf 12416524441)) (node (lf 9003002018649834406084) (lf 141304022597754) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 13724936103172250681396) (lf 1044919785475604494) (lf 13724936103172250681396) (lf 13724936103172250681396))) (node (node (lf 828750302635262088) (lf 1135023667417153620) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 2105533) (lf 9371927874227233570870) (lf 2105533) (lf 2105533)) (node (lf 8191345281055680184474) (lf 14094180394) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 69827243696187) (lf 137449289449594) (lf 69827243696187) (lf 69827243696187))) (node (node (lf 12282306695) (lf 9298059816646293913624) (lf 12282306695) (lf 12282306695)) (node (lf 128106595131529) (lf 9298239989218691383372) (lf 128106595131529) (lf 128106595131529)) (node (lf 1777873) (lf 9224011622776840503304) (lf 1777873) (lf 1777873)) (node (lf 3187075) (lf 127556503011396) (lf 3187075) (lf 3187075))) (node (node (lf 104465417232526) (lf 9372080983420424912926) (lf 104465417232526) (lf 104465417232526)) (node (lf 6375989323) (lf 1044923633363648520) (lf 6375989323) (lf 6375989323)) (node (lf 15906726091) (lf 108861046964236) (lf 15906726091) (lf 15906726091)) (node (lf 3424565) (lf 1126029659550466156) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 13355786375) (lf 3424585) (lf 1126015366570393636) (lf 13355786375)) (node (lf 450613) (lf 8855364989270316662824) (lf 450613) (lf 450613)) (node (lf 7583965263) (lf 115458116427788) (lf 7583965263) (lf 7583965263)) (node (lf 1135039063399416012) (lf 891789696731267084) (lf 1135039063399416012) (lf 1135039063399416012))) (node (node (lf 87420906365063) (lf 3219847) (lf 1126027464285306984) (lf 87420906365063)) (node (lf 12685107373) (lf 8855337970971087274030) (lf 12685107373) (lf 12685107373)) (node (lf 1777753) (lf 17248993398) (lf 1777753) (lf 1777753)) (node (lf 113039213253971786519593046) (lf 7305793436785970806798) (lf 113039213253971786519593046) (lf 113039213253971786519593046))) (node (node (lf 1279072873855819788) (lf 6420223621556246741008) (lf 1279072873855819788) (lf 1279072873855819788)) (node (lf 112163609419970) (lf 9150566947541339553850) (lf 112163609419970) (lf 112163609419970)) (node (lf 14832803997) (lf 1157536168196784198) (lf 14832803997) (lf 14832803997)) (node (lf 68727732084829) (lf 909835986312708166) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 15637815465) (lf 6862963500321660567580) (lf 15637815465) (lf 15637815465)) (node (lf 8634058124478226456770) (lf 9371927890719907987540) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 7986798663) (lf 1062934183582466056) (lf 7986798663) (lf 7986798663)) (node (lf 3326223) (lf 16510500982) (lf 3326223) (lf 3326223)))) (node (node (node (lf 110512261111943) (lf 3359063) (lf 1062960569982205994) (lf 110512261111943)) (node (lf 103915996881045) (lf 7379508371979579588652) (lf 103915996881045) (lf 103915996881045)) (node (lf 14027399313) (lf 1157532865903755278) (lf 14027399313) (lf 14027399313)) (node (lf 13503584177088205996078) (lf 1062964970176479244) (lf 13503584177088205996078) (lf 13503584177088205996078))) (node (node (lf 1187857) (lf 878297595318222876) (lf 1187857) (lf 1187857)) (node (lf 8523341871) (lf 9298239972726016966702) (lf 8523341871) (lf 8523341871)) (node (lf 16711885013) (lf 135250265948193) (lf 16711885013) (lf 16711885013)) (node (lf 66528440393833) (lf 9003056021156922195982) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 105014032031887) (lf 9371765723749927010320) (lf 105014032031887) (lf 105014032031887)) (node (lf 127008023109831) (lf 9150512912042392404040) (lf 127008023109831) (lf 127008023109831)) (node (lf 14967070927) (lf 1157560357721391178) (lf 14967070927) (lf 14967070927)) (node (lf 139104664527037) (lf 13288816710) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 59926672416811) (lf 8855392004271011168284) (lf 59926672416811) (lf 59926672416811)) (node (lf 130306155323595) (lf 9372063002007264231514) (lf 130306155323595) (lf 130306155323595)) (node (lf 13282196226605860044840) (lf 1044950571398529032) (lf 13282196226605860044840) (lf 13282196226605860044840)) (node (lf 3473693) (lf 1125990077131866148) (lf 3473693) (lf 3473693)))) (node (node (node (lf 909811796654784651) (lf 3260771) (lf 9002920942854914785348) (lf 909811796654784651)) (node (lf 3825639449) (lf 8043681230626878980140) (lf 3825639449) (lf 3825639449)) (node (lf 121510330785989) (lf 10805788820) (lf 121510330785989) (lf 121510330785989)) (node (lf 8255348851) (lf 111060204470286) (lf 8255348851) (lf 8255348851))) (node (node (lf 117110136348821) (lf 927851487487967304) (lf 117110136348821) (lf 117110136348821)) (node (lf 1056825) (lf 8855274924974350483510) (lf 1056825) (lf 1056825)) (node (lf 138003542139035) (lf 1157554857613033508) (lf 138003542139035) (lf 138003542139035)) (node (lf 9445854497302812360920) (lf 15838904428) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 1315079681447624741) (lf 9372080975723843518480) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 114912455614661) (lf 9372081006510169096264) (lf 114912455614661) (lf 114912455614661)) (node (lf 1056857) (lf 5239505895649074839560) (lf 1056857) (lf 1056857)) (node (lf 9445881521099733975230) (lf 13153894442) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 1062952877965025444) (lf 9371729702649489375262) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 8117504253868195217548) (lf 141297177395208) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1925227) (lf 9933258764) (lf 1925227) (lf 1925227)) (node (lf 3195179) (lf 1044943975536721990) (lf 3195179) (lf 3195179)))) (node (node (node (lf 112711552966797) (lf 3482023) (lf 1108000970342580294) (lf 112711552966797)) (node (lf 4228341803) (lf 9371927868729675431980) (lf 4228341803) (lf 4228341803)) (node (lf 1761367) (lf 1318954) (lf 1761367) (lf 1761367)) (node (lf 139104664330421) (lf 1125984578768420878) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 102815008792731) (lf 1144046259834699888) (lf 102815008792731) (lf 102815008792731)) (node (lf 1450145) (lf 9372080996614564446262) (lf 1450145) (lf 1450145)) (node (lf 6241869909) (lf 141303082745898) (lf 6241869909) (lf 6241869909)) (node (lf 114248065300118170422165562) (lf 1062939681945911332) (lf 114248065300118170422165562) (lf 114248065300118170422165562))) (node (node (lf 15503581319) (lf 8855364980474223640600) (lf 15503581319) (lf 15503581319)) (node (lf 8560262142083443769480) (lf 9372081008709192351820) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 1712289) (lf 891794099207192584) (lf 1712289) (lf 1712289)) (node (lf 3416479) (lf 137452107808836) (lf 3416479) (lf 3416479))) (node (node (lf 3288703017) (lf 7600842277067709333544) (lf 3288703017) (lf 3288703017)) (node (lf 114912858300615) (lf 1157559253780561928) (lf 114912858300615) (lf 114912858300615)) (node (lf 68727060930637) (lf 129751768203276) (lf 68727060930637) (lf 68727060930637)) (node (lf 3473729) (lf 882795691481841700) (lf 3473729) (lf 3473729))))) (node (node (node (node (lf 1122313) (lf 3162443) (lf 9224434976534976888868) (lf 1122313)) (node (lf 942133) (lf 9150566937645734903848) (lf 942133) (lf 942133)) (node (lf 5436448785) (lf 1157554856002420748) (lf 5436448785) (lf 5436448785)) (node (lf 1135039063399170220) (lf 7305793435686459179020) (lf 1135039063399170220) (lf 1135039063399170220))) (node (node (lf 113810124972175) (lf 3416479) (lf 1108019662845558900) (lf 113810124972175)) (node (lf 12685058205) (lf 8855355985369596788782) (lf 12685058205) (lf 12685058205)) (node (lf 5973401625) (lf 107762945310788) (lf 5973401625) (lf 5973401625)) (node (lf 140204444672231) (lf 9002893891570336563214) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 86322065875085) (lf 7527046280379342618640) (lf 86322065875085) (lf 86322065875085)) (node (lf 47834058006599) (lf 9298239979323086733370) (lf 47834058006599) (lf 47834058006599)) (node (lf 1826911) (lf 1062958374515998790) (lf 1826911) (lf 1826911)) (node (lf 114852675792889672658419804) (lf 1107994369917370438) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 97318121808009) (lf 9371729701549977747484) (lf 97318121808009) (lf 97318121808009)) (node (lf 8634058124478159274122) (lf 9372062998708729348180) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16577781959) (lf 909801896485928968) (lf 16577781959) (lf 16577781959)) (node (lf 3457297) (lf 135255500439656) (lf 3457297) (lf 3457297)))) (node (node (node (lf 110512261243017) (lf 3539291) (lf 127557442535466) (lf 110512261243017)) (node (lf 1098981675520925860) (lf 7896017206044386557996) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 117661972979906) (lf 1157536164438687758) (lf 117661972979906) (lf 117661972979906)) (node (lf 7584194665) (lf 9933275150) (lf 7584194665) (lf 7584194665))) (node (node (lf 82209907429036952849072136) (lf 963877533110681628) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 12819325087) (lf 9371765743541136310324) (lf 12819325087) (lf 12819325087)) (node (lf 16711884953) (lf 137449289293946) (lf 16711884953) (lf 16711884953)) (node (lf 66528440295481) (lf 9224434964440348983310) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 999903581619609742) (lf 7822320286348798918672) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 8486466154191170060422) (lf 9298113886230101524552) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 17114587351) (lf 141303754670198) (lf 17114587351) (lf 17114587351)) (node (lf 9445872513900345000124) (lf 15838953580) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 59926403964941) (lf 8855419025868775440412) (lf 59926403964941) (lf 59926403964941)) (node (lf 112713566560397) (lf 9372081028500401651824) (lf 112713566560397) (lf 112713566560397)) (node (lf 132506789404873) (lf 9224470989938833129480) (lf 132506789404873) (lf 132506789404873)) (node (lf 3408159) (lf 127553684439082) (lf 3408159) (lf 3408159)))) (node (node (node (lf 42334217707533) (lf 3211625) (lf 1098993770953605188) (lf 42334217707533)) (node (lf 8120639513) (lf 7600977387255553949740) (lf 8120639513) (lf 8120639513)) (node (lf 117112149942421) (lf 141300532936774) (lf 117112149942421) (lf 117112149942421)) (node (lf 1007731) (lf 134149948997646) (lf 1007731) (lf 1007731))) (node (node (lf 116560313385109) (lf 1135017070347386952) (lf 116560313385109) (lf 116560313385109)) (node (lf 1564861) (lf 9150485880549023481910) (lf 1564861) (lf 1564861)) (node (lf 138003676356811) (lf 1157560355171254308) (lf 138003676356811) (lf 138003676356811)) (node (lf 2056315) (lf 90170289455140) (lf 2056315) (lf 2056315))) (node (node (lf 160532187676709) (lf 6641602569237720039448) (lf 160532187676709) (lf 160532187676709)) (node (lf 128107132035271) (lf 9371873843126332932172) (lf 128107132035271) (lf 128107132035271)) (node (lf 1827033) (lf 666610819303325704) (lf 1827033) (lf 1827033)) (node (lf 1056895) (lf 15570108458) (lf 1056895) (lf 1056895))) (node (node (lf 8707709976289488437388) (lf 7822320294045380313118) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 8707854109071898083468) (lf 88519813185544) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 7315742763) (lf 882786900220870668) (lf 7315742763) (lf 7315742763)) (node (lf 3391789) (lf 1126008768829538374) (lf 3391789) (lf 3391789)))) (node (node (node (lf 918828892453707914) (lf 3277173) (lf 9076897071433748742214) (lf 918828892453707914)) (node (lf 138001528610971) (lf 9298276000423524368428) (lf 138001528610971) (lf 138001528610971)) (node (lf 135804250415315) (lf 13288874054) (lf 135804250415315) (lf 135804250415315)) (node (lf 136355885252788) (lf 945846091231035406) (lf 136355885252788) (lf 136355885252788))) (node (node (lf 120409073885339) (lf 5756068777307456864272) (lf 120409073885339) (lf 120409073885339)) (node (lf 1614019) (lf 9298059835337991585850) (lf 1614019) (lf 1614019)) (node (lf 6241820749) (lf 891820489163980868) (lf 6241820749) (lf 6241820749)) (node (lf 139105067163867) (lf 108861583835178) (lf 139105067163867) (lf 139105067163867))) (node (node (lf 126456052383878) (lf 9298113859841822457880) (lf 126456052383878) (lf 126456052383878)) (node (lf 12175328519692063703115) (lf 9371909873022863589454) (lf 12175328519692063703115) (lf 12175328519692063703115)) (node (lf 942187) (lf 90169080578056) (lf 942187) (lf 942187)) (node (lf 3547567) (lf 129755660517446) (lf 3547567) (lf 3547567))) (node (node (lf 7583703081) (lf 8855256902879259574312) (lf 7583703081) (lf 7583703081)) (node (lf 113813078204559) (lf 1157503178955145228) (lf 113813078204559) (lf 113813078204559)) (node (lf 13429788193594314408012) (lf 84671790923788) (lf 13429788193594314408012) (lf 13429788193594314408012)) (node (lf 3178821) (lf 7305793448880598712356) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 40134926082057) (lf 3293515) (lf 115461874810922) (lf 40134926082057)) (node (lf 942139) (lf 9372062974519473537064) (lf 942139) (lf 942139)) (node (lf 14027448525) (lf 141297177444366) (lf 14027448525) (lf 14027448525)) (node (lf 7584145455) (lf 8707754992490189996044) (lf 7584145455) (lf 7584145455))) (node (node (lf 113810124955783) (lf 3539325) (lf 9224480056511715786868) (lf 113810124955783)) (node (lf 16980091037) (lf 9150512897748741242926) (lf 16980091037) (lf 16980091037)) (node (lf 8120901705) (lf 111061010227274) (lf 8120901705) (lf 8120901705)) (node (lf 136905775308983) (lf 9076689875064563744782) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 103914386137229) (lf 8855211853688846254096) (lf 103914386137229) (lf 103914386137229)) (node (lf 1468229559387750471) (lf 9372080998813587701818) (lf 1468229559387750471) (lf 1468229559387750471)) (node (lf 6376087583) (lf 1107994370789785670) (lf 6376087583) (lf 6376087583)) (node (lf 114852675792886373586534460) (lf 129756466151532) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 128104447385737) (lf 7600959364060951412764) (lf 128104447385737) (lf 128104447385737)) (node (lf 59928551710789) (lf 9298239994716249522262) (lf 59928551710789) (lf 59928551710789)) (node (lf 66528037642343) (lf 7305793433487435923464) (lf 66528037642343) (lf 66528037642343)) (node (lf 3408153) (lf 135256305746036) (lf 3408153) (lf 3408153)))) (node (node (node (lf 900812294652502150) (lf 3440993) (lf 137453047332906) (lf 900812294652502150)) (node (lf 9002857885867424645268) (lf 9297969755648862617644) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 64327403610181) (lf 1157552657113350158) (lf 64327403610181) (lf 64327403610181)) (node (lf 111225898279994892218925104) (lf 909808498119360526) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 114908697059469) (lf 1135014319085289502) (lf 114908697059469) (lf 114908697059469)) (node (lf 17114325175) (lf 8855364995867386429492) (lf 17114325175) (lf 17114325175)) (node (lf 1558297154291458122) (lf 882795697723179044) (lf 1558297154291458122) (lf 1558297154291458122)) (node (lf 113643749955258445950812216) (lf 1261716) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 270361) (lf 9371864802941729341456) (lf 270361) (lf 270361)) (node (lf 40136939708425) (lf 9150566955237920948296) (lf 40136939708425) (lf 40136939708425)) (node (lf 17114587295) (lf 1157560359734657128) (lf 17114587295) (lf 17114587295)) (node (lf 8523833463) (lf 11006197796) (lf 8523833463) (lf 8523833463))) (node (node (lf 97318390243469) (lf 9372026939125384740892) (lf 97318390243469) (lf 97318390243469)) (node (lf 130306155323589) (lf 141300532297761) (lf 130306155323589) (lf 130306155323589)) (node (lf 136905372803241) (lf 639588115719241740) (lf 136905372803241) (lf 136905372803241)) (node (lf 3195173) (lf 137449289236522) (lf 3195173) (lf 3195173)))) (node (node (node (lf 95117487743115) (lf 3211631) (lf 945866985710370886) (lf 95117487743115)) (node (lf 16711622839) (lf 9371864818334892130348) (lf 16711622839) (lf 16711622839)) (node (lf 134704738771093) (lf 141302814638184) (lf 134704738771093) (lf 134704738771093)) (node (lf 68727597867061) (lf 84671925141518) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 10330573028833030774792) (lf 954876383787122766) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 2105535) (lf 9150512902146787754038) (lf 2105535) (lf 2105535)) (node (lf 120410684874907) (lf 108862456250410) (lf 120410684874907) (lf 120410684874907)) (node (lf 68727732068443) (lf 14094123156) (lf 68727732068443) (lf 68727732068443))) (node (node (lf 12081004709) (lf 7600959361861928157208) (lf 12081004709) (lf 12081004709)) (node (lf 128107132035269) (lf 9150566957436944203852) (lf 128107132035269) (lf 128107132035269)) (node (lf 1810649) (lf 7453124191697502322696) (lf 1810649) (lf 1810649)) (node (lf 2105599) (lf 16778215466) (lf 2105599) (lf 2105599))) (node (node (lf 4228243499) (lf 9371873817837565493278) (lf 4228243499) (lf 4228243499)) (node (lf 44535523139599) (lf 891801246032773128) (lf 44535523139599) (lf 44535523139599)) (node (lf 8255266891) (lf 1125981280099319820) (lf 8255266891) (lf 8255266891)) (node (lf 3227955) (lf 135254024339574) (lf 3227955) (lf 3227955)))) (node (node (node (lf 43432789811215) (lf 3277175) (lf 9003056054142271029322) (lf 43432789811215)) (node (lf 1548349) (lf 9150404811357684154414) (lf 1548349) (lf 1548349)) (node (lf 135804116164807) (lf 1720481) (lf 135804116164807) (lf 135804116164807)) (node (lf 69827109511283) (lf 9224110705267177717774) (lf 69827109511283) (lf 69827109511283))) (node (node (lf 120409073868939) (lf 7895891089861657165840) (lf 120409073868939) (lf 120409073868939)) (node (lf 1613893) (lf 9371864826031473524794) (lf 1613893) (lf 1613893)) (node (lf 6241755165) (lf 141301338636356) (lf 6241755165) (lf 6241755165)) (node (lf 1144052860663447770) (lf 135249863295018) (lf 1144052860663447770) (lf 1144052860663447770))) (node (node (lf 57728185999369) (lf 9298239960631389061144) (lf 57728185999369) (lf 57728185999369)) (node (lf 120410416455883) (lf 9150666037728258162766) (lf 120410416455883) (lf 120410416455883)) (node (lf 1925315) (lf 129751499767816) (lf 1925315) (lf 1925315)) (node (lf 3293449) (lf 127556905664586) (lf 3293449) (lf 3293449))) (node (node (lf 16174686383) (lf 9297996775047603634216) (lf 16174686383) (lf 16174686383)) (node (lf 8191291231262545068174) (lf 141297580081164) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 139104396091627) (lf 1062934183850901516) (lf 139104396091627) (lf 139104396091627)) (node (lf 3293509) (lf 945864784405381156) (lf 3293509) (lf 3293509)))))) (node (node (node (node (node (lf 13020250246) (lf 3293511) (lf 1044950573277577252) (lf 13020250246)) (node (lf 16174686377) (lf 9371846801737359360040) (lf 16174686377) (lf 16174686377)) (node (lf 1712209) (lf 1157532865769537548) (lf 1712209) (lf 1712209)) (node (lf 139104396091597) (lf 7453223273088327909388) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 1216014783430770703) (lf 3473785) (lf 9224471026222716846154) (lf 1216014783430770703)) (node (lf 8389107757) (lf 9371783754641110941742) (lf 8389107757) (lf 8389107757)) (node (lf 1108004270019068102) (lf 17248911468) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 69826975260759) (lf 1062927584633110542) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 981886983952621706) (lf 7600761199080276983824) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 178126521466949) (lf 8855392020763685584954) (lf 178126521466949) (lf 178126521466949)) (node (lf 14832853149) (lf 1157560357318737988) (lf 14832853149) (lf 14832853149)) (node (lf 1144052309766652090) (lf 1062957274131955780) (lf 1144052309766652090) (lf 1144052309766652090))) (node (node (lf 11342749833) (lf 9371657643955939688476) (lf 11342749833) (lf 11342749833)) (node (lf 129206375243915) (lf 9372081009808703979598) (lf 129206375243915) (lf 129206375243915)) (node (lf 7047274567) (lf 891797397742075912) (lf 7047274567) (lf 7047274567)) (node (lf 3211535) (lf 15570976872) (lf 3211535) (lf 3211535)))) (node (node (node (lf 110510650499207) (lf 3391829) (lf 1126008766681628714) (lf 110510650499207)) (node (lf 11363716799950966136868) (lf 9371729710346070769708) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 16174948557) (lf 1157515273717448718) (lf 16174948557) (lf 16174948557)) (node (lf 8523669551) (lf 9002920912068589207564) (lf 8523669551) (lf 8523669551))) (node (node (lf 7600842271574581174410) (lf 3539327) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 8523341883) (lf 8855419035764380090414) (lf 8523341883) (lf 8523341883)) (node (lf 16711885015) (lf 141302814687336) (lf 16711885015) (lf 16711885015)) (node (lf 1117028512710705334) (lf 1044950571801182222) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 1288081174635479071) (lf 7600842263873569800208) (lf 1288081174635479071) (lf 1288081174635479071)) (node (lf 127008023060679) (lf 9371864833728054919240) (lf 127008023060679) (lf 127008023060679)) (node (lf 6375989279) (lf 1157552661139882058) (lf 6375989279) (lf 6375989279)) (node (lf 139105067180221) (lf 11007115300) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 1342130966965354539) (lf 9371846795140289593372) (lf 1342130966965354539) (lf 1342130966965354539)) (node (lf 100344827939109294114947140) (lf 9298239996915272777818) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 62129453998121) (lf 9002902895471056437256) (lf 62129453998121) (lf 62129453998121)) (node (lf 3375389) (lf 891802896508174372) (lf 3375389) (lf 3375389)))) (node (node (node (lf 10403045515) (lf 3162467) (lf 945866985576153156) (lf 10403045515)) (node (lf 3825655849) (lf 9371783753541599313964) (lf 3825655849) (lf 3825655849)) (node (lf 119311307530437) (lf 1157562552718147598) (lf 119311307530437) (lf 119311307530437)) (node (lf 1153054011328954544) (lf 9529802766) (lf 1153054011328954544) (lf 1153054011328954544))) (node (node (lf 99516339658901) (lf 900827139535339566) (lf 99516339658901) (lf 99516339658901)) (node (lf 1056831) (lf 9372026952319524274228) (lf 1056831) (lf 1056831)) (node (lf 121510733439131) (lf 115459727826980) (lf 121510733439131) (lf 121510733439131)) (node (lf 136905775456473) (lf 13557203018) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 1319057) (lf 9298239956233342550032) (lf 1319057) (lf 1319057)) (node (lf 99135164195684672269221896) (lf 9372026963314640552008) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 761937) (lf 1157560360539963508) (lf 761937) (lf 761937)) (node (lf 140204578889951) (lf 134151425392676) (lf 140204578889951) (lf 140204578889951))) (node (node (lf 130303739076749) (lf 8043555122140730982430) (lf 130303739076749) (lf 130303739076749)) (node (lf 130305886822541) (lf 141303753916449) (lf 130305886822541) (lf 130305886822541)) (node (lf 1080992019110232232) (lf 8707502790911056789516) (lf 1080992019110232232) (lf 1080992019110232232)) (node (lf 3457321) (lf 1107993270808395844) (lf 3457321) (lf 3457321)))) (node (node (node (lf 95118293082253) (lf 3408241) (lf 1044950575559278662) (lf 95118293082253)) (node (lf 16711622825) (lf 9371900847131911159852) (lf 16711622825) (lf 16711622825)) (node (lf 8117540287063797563540) (lf 1319066) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 13724918087124272185396) (lf 1062934183985119246) (lf 13724918087124272185396) (lf 13724918087124272185396))) (node (node (lf 972878685320454292) (lf 1135024766928781398) (lf 972878685320454292) (lf 972878685320454292)) (node (lf 1515697) (lf 9150666024534118629430) (lf 1515697) (lf 1515697)) (node (lf 9224371956933029675162) (lf 17248698410) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 69827243630651) (lf 90169885933604) (lf 69827243630651) (lf 69827243630651))) (node (node (lf 15503646889) (lf 9371846792941266337816) (lf 15503646889) (lf 15503646889)) (node (lf 128107132035209) (lf 9372026965513663807564) (lf 128107132035209) (lf 128107132035209)) (node (lf 2105561) (lf 9933225992) (lf 2105561) (lf 2105561)) (node (lf 3252619) (lf 129755526299716) (lf 3252619) (lf 3252619))) (node (node (lf 3288719405) (lf 6641602578033813061672) (lf 3288719405) (lf 3288719405)) (node (lf 52232104534031) (lf 1157552656710696968) (lf 52232104534031) (lf 52232104534031)) (node (lf 16846250187) (lf 111060070252556) (lf 16846250187) (lf 16846250187)) (node (lf 3350935) (lf 1108019659087462516) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1171591) (lf 3457353) (lf 9003056033251550101540) (lf 1171591)) (node (lf 7717969973) (lf 9150512894450206359592) (lf 7717969973) (lf 7717969973)) (node (lf 5436465169) (lf 115459526590476) (lf 5436465169) (lf 5436465169)) (node (lf 1135039063399415980) (lf 909804095509184524) (lf 1135039063399415980) (lf 1135039063399415980))) (node (node (lf 96216999387271) (lf 3244411) (lf 1099008065544290412) (lf 96216999387271)) (node (lf 12685107357) (lf 9150485876150976970798) (lf 12685107357) (lf 12685107357)) (node (lf 5973401685) (lf 16778535034) (lf 5973401685) (lf 5973401685)) (node (lf 113039213253971786519593014) (lf 7453367389375915655182) (lf 113039213253971786519593014) (lf 113039213253971786519593014))) (node (node (lf 1279072875734892573) (lf 6641602564839673528336) (lf 1279072875734892573) (lf 1279072875734892573)) (node (lf 116561655931074) (lf 9298140900131284402234) (lf 116561655931074) (lf 116561655931074)) (node (lf 16980353229) (lf 141301338652742) (lf 16980353229) (lf 16980353229)) (node (lf 68727732084797) (lf 115462009684038) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 12416524425) (lf 9297933718055750565916) (lf 12416524425) (lf 12416524425)) (node (lf 8043708269824413548682) (lf 9298239993616737894484) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 16577798375) (lf 1125984578365767688) (lf 16577798375) (lf 16577798375)) (node (lf 3375377) (lf 16778936442) (lf 3375377) (lf 3375377)))) (node (node (node (lf 92919001391241) (lf 3424599) (lf 1098989367538040874) (lf 92919001391241)) (node (lf 134702859460773) (lf 7527082324569524437036) (lf 134702859460773) (lf 134702859460773)) (node (lf 16174948497) (lf 891801246435426318) (lf 16174948497) (lf 16174948497)) (node (lf 13503521123394619293742) (lf 1098993767195508748) (lf 13503521123394619293742) (lf 13503521123394619293742))) (node (node (lf 9346855575561) (lf 900827138327379996) (lf 9346855575561) (lf 9346855575561)) (node (lf 8523341855) (lf 9372026949020989390894) (lf 8523341855) (lf 8523341855)) (node (lf 14564368537) (lf 135250266038390) (lf 14564368537) (lf 14564368537)) (node (lf 66528440393817) (lf 9076842997451894620174) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 122606218076303) (lf 9297996761853464100880) (lf 122606218076303) (lf 122606218076303)) (node (lf 8486466157489772093634) (lf 9298086864632337252424) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 17114587355) (lf 1157562556744679498) (lf 17114587355) (lf 17114587355)) (node (lf 139104127525053) (lf 13557252170) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 24741897609229) (lf 9371900838335818137628) (lf 24741897609229) (lf 24741897609229)) (node (lf 114912724082829) (lf 9372081016405773746266) (lf 114912724082829) (lf 114912724082829)) (node (lf 13282160193960348811304) (lf 1062964969908043784) (lf 13282160193960348811304) (lf 13282160193960348811304)) (node (lf 3490077) (lf 107762474844202) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1155085) (lf 3309923) (lf 9224281871739832057924) (lf 1155085)) (node (lf 8120639541) (lf 8855337969871575646252) (lf 8120639541) (lf 8120639541)) (node (lf 134705007206611) (lf 10335977601) (lf 134705007206611) (lf 134705007206611)) (node (lf 958579) (lf 14094024718) (lf 958579) (lf 958579))) (node (node (lf 98966516727957) (lf 954873085252239432) (lf 98966516727957) (lf 98966516727957)) (node (lf 401441) (lf 9371783759039157452854) (lf 401441) (lf 401441)) (node (lf 122610245066955) (lf 1098968476816801825) (lf 122610245066955) (lf 122610245066955)) (node (lf 9445854497302812229816) (lf 16375775348) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 1315079681447624741) (lf 7822122132363240767512) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 119310502125765) (lf 8855365009061525962828) (lf 119310502125765) (lf 119310502125765)) (node (lf 663585) (lf 76974940848136) (lf 663585) (lf 663585)) (node (lf 1153061709118423230) (lf 13288128554) (lf 1153061709118423230) (lf 1153061709118423230))) (node (node (lf 1062946280693858444) (lf 9371765731446508404766) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 8707800064226900869260) (lf 10805641224) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 893035) (lf 84672328597516) (lf 893035) (lf 893035)) (node (lf 3244331) (lf 1062958374046236742) (lf 3244331) (lf 3244331)))) (node (node (node (lf 774704907479523466) (lf 3506545) (lf 9003056051943247773766) (lf 774704907479523466)) (node (lf 67624193450027) (lf 9150666019036560490540) (lf 67624193450027) (lf 67624193450027)) (node (lf 65427317907527) (lf 2105386) (lf 65427317907527) (lf 65427317907527)) (node (lf 138555110105300) (lf 738668407033200654) (lf 138555110105300) (lf 138555110105300))) (node (node (lf 120407194837147) (lf 1135043458626453624) (lf 120407194837147) (lf 120407194837147)) (node (lf 2105521) (lf 8043681238323460374586) (lf 2105521) (lf 2105521)) (node (lf 6241869901) (lf 141303619682346) (lf 6241869901) (lf 6241869901)) (node (lf 114248139087094465260372026) (lf 1098968478964940836) (lf 114248139087094465260372026) (lf 114248139087094465260372026))) (node (node (lf 100067236446342) (lf 9371873814539030609944) (lf 100067236446342) (lf 100067236446342)) (node (lf 8560262142083443753096) (lf 8855392031758801862734) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 9445732885817342951584) (lf 909808497716707336) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 3449251) (lf 111063962566726) (lf 3449251) (lf 3449251))) (node (node (lf 3288702993) (lf 8855220874082240544808) (lf 3288702993) (lf 3288702993)) (node (lf 114912858300559) (lf 1157560353292206088) (lf 114912858300559) (lf 114912858300559)) (node (lf 68727060930605) (lf 134149814779916) (lf 68727060930605) (lf 68727060930605)) (node (lf 3506497) (lf 115459727114276) (lf 3506497) (lf 3506497))))) (node (node (node (node (lf 22541666230281) (lf 3195211) (lf 9224471005331995918372) (lf 22541666230281)) (node (lf 483383) (lf 9298140890235679752232) (lf 483383) (lf 483383)) (node (lf 7583965257) (lf 1157559254048997388) (lf 7583965257) (lf 7583965257)) (node (lf 8523751531) (lf 945863683283124236) (lf 8523751531) (lf 8523751531))) (node (node (lf 96217938911371) (lf 3441021) (lf 1126034061355073652) (lf 96217938911371)) (node (lf 16980091061) (lf 9371864819434403758126) (lf 16980091061) (lf 16980091061)) (node (lf 5973385289) (lf 141300398768196) (lf 5973385289) (lf 5973385289)) (node (lf 140204444672215) (lf 9224254820455253835790) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 103914386186389) (lf 7600833256674315042832) (lf 103914386186389) (lf 103914386186389)) (node (lf 56630687899719) (lf 9372026955618059157562) (lf 56630687899719) (lf 56630687899719)) (node (lf 6376087639) (lf 1157554859894734918) (lf 6376087639) (lf 6376087639)) (node (lf 114852675792889672658419772) (lf 115462278119498) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 128104984289445) (lf 9371765730346996776988) (lf 128104984289445) (lf 128104984289445)) (node (lf 1679437) (lf 9372081013107238862932) (lf 1679437) (lf 1679437)) (node (lf 2023655) (lf 115457848066056) (lf 2023655) (lf 2023655)) (node (lf 3490065) (lf 137454523727976) (lf 3490065) (lf 3490065)))) (node (node (node (lf 756688309946753158) (lf 3318163) (lf 129756465823786) (lf 756688309946753158)) (node (lf 1098981675520925844) (lf 8043591158634331406380) (lf 1098981675520925844) (lf 1098981675520925844)) (node (lf 119860996235458) (lf 115459526606862) (lf 119860996235458) (lf 119860996235458)) (node (lf 7584161873) (lf 84672328613902) (lf 7584161873) (lf 7584161873))) (node (node (lf 82209907429036952849055752) (lf 1080971123422527516) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 17114325179) (lf 7527172400960118521908) (lf 17114325179) (lf 17114325179)) (node (lf 1794139) (lf 141304022646906) (lf 1794139) (lf 1794139)) (node (lf 66528306077785) (lf 9076897040647423164430) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 1318945) (lf 7896107262643771342864) (lf 1318945) (lf 1318945)) (node (lf 8486466157489704943750) (lf 9371900862525073948744) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 14967038111) (lf 141304023105658) (lf 14967038111) (lf 14967038111)) (node (lf 9445872513899808129212) (lf 16375824500) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 59926403915789) (lf 9371927859933582409756) (lf 59926403915789) (lf 59926403915789)) (node (lf 130306960629963) (lf 9372081032898448162936) (lf 130306960629963) (lf 130306960629963)) (node (lf 136904835915945) (lf 78074720927756) (lf 136904835915945) (lf 136904835915945)) (node (lf 3440927) (lf 129752707727402) (lf 3440927) (lf 3440927)))) (node (node (node (lf 42334217805837) (lf 3309929) (lf 1108000970208362564) (lf 42334217805837)) (node (lf 12416639157) (lf 8043699245025388494892) (lf 12416639157) (lf 12416639157)) (node (lf 134704470319253) (lf 141300801372234) (lf 134704470319253) (lf 134704470319253)) (node (lf 2007157) (lf 135249460641806) (lf 2007157) (lf 2007157))) (node (node (lf 116560313417877) (lf 1144024269602144328) (lf 116560313417877) (lf 116560313417877)) (node (lf 1564857) (lf 9371846809433940754486) (lf 1564857) (lf 1564857)) (node (lf 122610245001371) (lf 1125990077601628196) (lf 122610245001371) (lf 122610245001371)) (node (lf 69827377979507) (lf 10335977514) (lf 69827377979507) (lf 69827377979507))) (node (node (lf 99517413531813) (lf 7600842268271616311320) (lf 99517413531813) (lf 99517413531813)) (node (lf 114912455614601) (lf 9371900864724097204300) (lf 114912455614601) (lf 114912455614601)) (node (lf 1827025) (lf 78074452492296) (lf 1827025) (lf 1827025)) (node (lf 1056893) (lf 15838576682) (lf 1056893) (lf 1056893))) (node (node (lf 1433647) (lf 8855337962174994251806) (lf 1433647) (lf 1433647)) (node (lf 1695823) (lf 141296371318792) (lf 1695823) (lf 1695823)) (node (lf 1007723) (lf 891794099475628044) (lf 1007723) (lf 1007723)) (node (lf 3457325) (lf 1126010967852793930) (lf 3457325) (lf 3457325)))) (node (node (node (lf 918828892453732493) (lf 3309941) (lf 1062964974337228874) (lf 918828892453732493)) (node (lf 104466222637210) (lf 9372062976718496792620) (lf 104466222637210) (lf 104466222637210)) (node (lf 135804250415303) (lf 17248600134) (lf 135804250415303) (lf 135804250415303)) (node (lf 138554908508340) (lf 8560027918612425900046) (lf 138554908508340) (lf 138554908508340))) (node (node (lf 102815008776331) (lf 7379382255796850196496) (lf 102815008776331) (lf 102815008776331)) (node (lf 1630403) (lf 9371846811632964010042) (lf 1630403) (lf 1630403)) (node (lf 8389369941) (lf 1157533969039278148) (lf 8389369941) (lf 8389369941)) (node (lf 140204578791643) (lf 111060607123498) (lf 140204578791643) (lf 140204578791643))) (node (node (lf 126456052433030) (lf 9371900836136794882072) (lf 126456052433030) (lf 126456052433030)) (node (lf 1486246156383649867) (lf 8855419053356566134862) (lf 1486246156383649867) (lf 1486246156383649867)) (node (lf 194621209395302) (lf 9127149576) (lf 194621209395302) (lf 194621209395302)) (node (lf 3383707) (lf 134153707094086) (lf 3383707) (lf 3383707))) (node (node (lf 7583703057) (lf 9150404808059149271080) (lf 7583703057) (lf 7583703057)) (node (lf 122609439694991) (lf 141297177427980) (lf 122609439694991) (lf 122609439694991)) (node (lf 13429788193594314407980) (lf 891797398010511372) (lf 13429788193594314407980) (lf 13429788193594314407980)) (node (lf 3195205) (lf 945863684893736996) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 1188989886728896521) (lf 3342667) (lf 1098986069003108394) (lf 1188989886728896521)) (node (lf 1378164162030911540) (lf 9372080988917983051816) (lf 1378164162030911540) (lf 1378164162030911540)) (node (lf 14027448521) (lf 10805690382) (lf 14027448521) (lf 14027448521)) (node (lf 8523751503) (lf 9002902897670079692812) (lf 8523751503) (lf 8523751503))) (node (node (lf 113811198828687) (lf 3359103) (lf 113811198828687) (lf 113811198828687)) (node (lf 1564735) (lf 9298086850338686091310) (lf 1564735) (lf 1564735)) (node (lf 5973286937) (lf 141300801421386) (lf 5973286937) (lf 5973286937)) (node (lf 140204310192311) (lf 8560199055398266290190) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 8117288054694580748428) (lf 9150359758868735950864) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1468229559387799623) (lf 7896125307828606435400) (lf 1468229559387799623) (lf 1468229559387799623)) (node (lf 6376054863) (lf 1157560357452955718) (lf 6376054863) (lf 6376054863)) (node (lf 139105067245805) (lf 135254024290422) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 8560118009301034107016) (lf 7822320292945868685340) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 42336231399437) (lf 9298276023513268551766) (lf 42336231399437) (lf 42336231399437)) (node (lf 62129454243913) (lf 945863683014688776) (lf 62129454243913) (lf 62129454243913)) (node (lf 3424537) (lf 137455329034356) (lf 3424537) (lf 3424537)))) (node (node (node (lf 900812294652559497) (lf 3473761) (lf 1126029657402867754) (lf 900812294652559497)) (node (lf 1499191) (lf 9371756731943835041836) (lf 1499191) (lf 1499191)) (node (lf 64327672045637) (lf 1062938032275816462) (lf 64327672045637) (lf 64327672045637)) (node (lf 132507057856721) (lf 1098959682469265422) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 6493974569610265067656) (lf 878300894926897196) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 12819226783) (lf 9371873829932193398836) (lf 12819226783) (lf 12819226783)) (node (lf 1558312547588472923) (lf 1157532867380150308) (lf 1558312547588472923) (lf 1558312547588472923)) (node (lf 113643749955258445145505848) (lf 11007066148) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 270353) (lf 8855364976076177129488) (lf 270353) (lf 270353)) (node (lf 57729796874311) (lf 9298140907827865796680) (lf 57729796874311) (lf 57729796874311)) (node (lf 778333) (lf 1157562558757945448) (lf 778333) (lf 778333)) (node (lf 8523833439) (lf 107763145932836) (lf 8523833439) (lf 8523833439))) (node (node (lf 130304007577765) (lf 9372062967922403770396) (lf 130304007577765) (lf 130304007577765)) (node (lf 114912724033677) (lf 141300800765985) (lf 114912724033677) (lf 114912724033677)) (node (lf 132506789159081) (lf 7231763265011608305676) (lf 132506789159081) (lf 132506789159081)) (node (lf 3227941) (lf 115461875515460) (lf 3227941) (lf 3227941)))) (node (node (node (lf 112709673787531) (lf 3244399) (lf 8560199086184591867974) (lf 112709673787531)) (node (lf 12416622761) (lf 8043708252224643252268) (lf 12416622761) (lf 12416622761)) (node (lf 134705007206597) (lf 141303083073644) (lf 134705007206597) (lf 134705007206597)) (node (lf 66528305913909) (lf 882790198889971726) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 10330573028833030774792) (lf 963883583041880142) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 1548473) (lf 9371873831031705026614) (lf 1548473) (lf 1548473)) (node (lf 138003407855771) (lf 141300532297770) (lf 138003407855771) (lf 138003407855771)) (node (lf 68727732068411) (lf 127553684799592) (lf 68727732068411) (lf 68727732068411))) (node (node (lf 12282355881) (lf 7822320290746845429784) (lf 12282355881) (lf 12282355881)) (node (lf 114912455598217) (lf 9298140910026889052236) (lf 114912455598217) (lf 114912455598217)) (node (lf 1810641) (lf 8559928836122088685576) (lf 1810641) (lf 1810641)) (node (lf 2105597) (lf 108864805060676) (lf 2105597) (lf 2105597))) (node (node (lf 3154468879) (lf 9150666011339979096094) (lf 3154468879) (lf 3154468879)) (node (lf 52232104534087) (lf 1157533965012746248) (lf 52232104534087) (lf 52232104534087)) (node (lf 8255266859) (lf 10335911948) (lf 8255266859) (lf 8255266859)) (node (lf 3277107) (lf 1062977065743908968) (lf 3277107) (lf 3277107)))) (node (node (node (lf 43433863553039) (lf 3375481) (lf 9224416983027188301898) (lf 43433863553039)) (node (lf 4094124077) (lf 9371765740242601426990) (lf 4094124077) (lf 4094124077)) (node (lf 135804653068487) (lf 2105554) (lf 135804653068487) (lf 135804653068487)) (node (lf 69827109511271) (lf 882783596853936142) (lf 69827109511271) (lf 69827109511271))) (node (node (lf 837756402579759242) (lf 9297843639466133225488) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 46734412161093) (lf 8043708259921224646714) (lf 46734412161093) (lf 46734412161093)) (node (lf 8389369885) (lf 1044942876494856260) (lf 8389369885) (lf 8389369885)) (node (lf 1144052860663447738) (lf 137448886583338) (lf 1144052860663447738) (lf 1144052860663447738))) (node (node (lf 10920940896786848227336) (lf 9372026936926361485336) (lf 10920940896786848227336) (lf 10920940896786848227336)) (node (lf 129206509478091) (lf 9298239990318203011150) (lf 129206509478091) (lf 129206509478091)) (node (lf 15705358530) (lf 134149546344456) (lf 15705358530) (lf 15705358530)) (node (lf 3326217) (lf 129755928952906) (lf 3326217) (lf 3326217))) (node (node (lf 11879686313) (lf 9371783751342576058408) (lf 11879686313) (lf 11879686313)) (node (lf 936862535504150670) (lf 1157515273583230988) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 132507057873101) (lf 1125984578634203148) (lf 132507057873101) (lf 132507057873101)) (node (lf 3342661) (lf 8560181053094384680996) (lf 3342661) (lf 3342661)))))))
set_option maxRecDepth 524288 in
private def p35033 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1f9427d876f112e1c72567c9cf15ca46dc2f185e50af21d743b08aeb0ec62ba43af8aed0ad60b9416e8279159e46e432d8ae1237e462430a815713f217142d291bca37f1d7416e82e504f22b3c3b08aeb0ec62ba456b85c30b4646f667582711a7d2b963b0875f046219c24e7c5e30eba1d84575875f15da0b9416e8ae5139e2ad4338865d1a9233bc1388279159d2b962f287630ec21d7c2b5856105de0b940e58615079a2b948d4c4630cdd2b968d48cd2939f1d843af82eb05ca273c3378234939f178c2f2875f0eba2bb42b0855905ca0b7406580cd12b2273c13d84e9159e2b948d5c6e1196d46a63ae876115d61d7c57682eb05ca46aa4e7c75d0ec22bac2508255027a1d7c576899709fe0a2408787a90eda1e7406f801510761d8c57488c90ea615ac17882ef0086001c8d4860515b201c420980c30aa202440468adf0a4e273a8d4c0150ec61d7c3ae856b0ace0bbc175861523520f1c1b7819f15ae00744fc51b7a36e178c02785eb0eba1d84575876315d21d7c57682e505ba05240e38a4102ba07c414381bb0fae09e43b88acf0f5a46e432d8ae1019603344ac8997027a46ee27f8112a37335241388ceea36f013c2f5875d0ec22bac3b18ae90ebe2bb43a985670ac246d40a481c7148218540f8828703760f1c3eb846b0ee22b8444c865b09ee1c728dac75d0ec22bac3af8aed05d60b9411e8ab5235b197463051a9a352013c2cd875d0ec22bac3af8aed0ec61d4c520860f0c2a0a1c2bc85cd0bc60e5c1e385c30d460ce48d691b10cde19c406580cd12b2265c09e8255094213fc8d9c6c1022644e444051b19a8e34146a486510b120c0c3fac5770fea46be4458846a35b1d743b08aeb0ebe2bb417582e50cae46ae32e8235156946a63ae876115d61d7c57687630ad6158417782e50396183c30a85790bca170c1e683090cde2b8432d8cd2a34f33b460a81af199929fe3ae876315d215ac2ac82ef05ba07942008a7f0c462b7a8d2c56705e20bac0734cd399de305c3ae82ef05ca334c0e581af1481468e1f08d20a3431d8c3b08b5d0bda2e928cfc043000d1de64458778a33b1d7c3ae86fd09be31a28cdc047000d26663ae85390add04ce28380f3024503de15a80f70265263e2de86d2931b13cc28b916e84ff2634141827f131d26364c68287133146663ac84930a2e15428cbc2d30d7e45c43f5519585ee0cda8c5c425231545be8b78112a3271564201519185ba1564099518f81e2001a8b2c55122ca11128c6c7e3044d462e184836a980f12ac23449d385ea107c296918713a615bc1be84ab0621300e6018c0705e546261848509079919263b18648a30f14042818310a14b15dc85281a4a2f718d42c1862e93a7107c8bd856e9393274c03f807d1391274e4e9807b151146160cf91838b2605da8c0c2f5061d45fe0ab819ea2fb165c351517b869e0ff28bcc5970d4145de2f4857ea2eb010c03751738eea21128b8c76f110545be2a887a9112a20ea8b6c7ef021545ae0a1851100da048a8b4c55122cf11048b2c83b1083225441348258ee621042a847d9850e13ec2f981bb07521f644218824913f228444f4cbf80260db265eccbf197a0bca8b1c499088945862f18612a27b44f43eb515f8bc618428aec1ff0526055c0e54cd799ae3364179515b828a44fc2b382f2a2b3044c11387ab110a1f928abc157052608d28aac5930afd454e14981ff05e503960a280e4a2a3178c2bf47ef8f5e0b4c3b987eea29f0ac413b514d8026001a8a5c229229306140ad5145819e451406b513785ea44da8a3c265228b12bc89f514386ee437e86f81a6a283051425980e8a27f0514074513b851244ea3c4c87b0f110cbe17b832ea27b21b43d6513b8eae13fc16981130fd244e644a87a88fdb0b4c435886d0fd944de22a8436a26b2254433513390f6223a898c5511062228441c512f8f9621664458858a25b437c1bc512b84620572894c7630ebe1d745c3862116fd449e3b1875f0eba2acc55785ed152d44963268576900f20dc40350b790961d9e3b390b68fa7075c0d4476b8ed61f4a891c76b0ffd44862f0911f86f6447686f81a8a237435c18d4787911a1e1a88ac3e32229446619c833b061a341a88bc2fb068243145f74ae78ec61d842d385a915cd44562e990e7a1ce15da889c87b103144462e78576a21f1dac3e151078ec61d7c883510d85f20ed4188510b82aa442687f87caa20f0ecc306510587c2347a881c7630ec215ac2b3859106d6172a880c4530cdd43fe44587baa1fb1d843af82eb05ca19c48798232a1f7222c3c050f98ba643de3b48378a1eb428c40c50f38ec21d7c22b866e8fbf21843ef50f181720024877c041014943b62ec85db19c543ae3458ab0a1d31a145c250e7909e43741bd50e585ca0b7413b50e3873a0de4870d0d10605437e3e890dd906e20723b4c81d0aee1da442750db8022001a86cc31f21af42e440b50d586f2434e18390d1902a433e44587f4a19b1d843ae847d0d41432e02080b9014943262be90c7808243160048006a187010400350c1873a0c1a85fc64b0aed42f62bb831f2177212485cc88d100542de3e781a6a16b15dc85281a8a16721ec3e750b18ece42be4258576a15b346c1f08d2aa157120c35050a98be217cc5d350a78aee42963e790a390f6212a850c3e106f5427e2e785db19d9) (ReplayFast.packedGroup 6 0x196c2a7876315d20bbc1728c15182e17bc33c8a4102ae07528efc75d0ec62ba420d876115d6128409e91dd809e476e05b8cd38f261dbc3cf80dc8f8f018c00347c58a9e1d743b18ae90ebe2bb42b585610f8a17bc2f68a4115b22f0c3e38cd307aa013c035806d125a265c09f81f709fe0a244e787910eda1ea40884bc38eba1d84575856705d609548e98adfa27e25623e3c75d0ec22bac570875f15da196c3e3866f17d91f1e3ae876115d62b8424c875f15da196c3a986c1110e1dc43e388830ede1e4c3b18ae90f8a17b456c85ef1482153c2b5856105de0b948e789cf07aa07541b281491a76060433c815713f1273e027806b125a04fc4e747c58a9e1d743b08aeb0ec62ba43af8aed0ea62fac69c835b06ca473c56f88690ede220c8e987c515c2196c24c86c08f8b1d743b08aeb0a9e2fac8e98d3906b60d943b18ae9239e2b7c434876f0f8a2f0c2508959006a05fc4fc51d9863a475e18291d5a19e20028e9c25304aa27e401a89589787153c5f58d3906b60d943ae876315d2473c56f88690ede220c3cf8bc30ec22bac3af8aed0ea6159c2b086c10cae19742358ab501ba032c4ac4adf8a9e1d743b18ae90ea615ac2b085590c7a104c206841b15b22b7c49683d50172100a8e7c1f503ee27e4019892ca38f159c175913e99a7153c3ae876315d21d7c576830915b217b45f583651a71273e20d80b68a9f273c3ae876115d61d8c3af85670ac218342a78cd3093212742508ae115ae2564184846508ce032c3384cd38ebe1d743b08aeb15da471c669865b0cba2b8455a80cb019a25644cb813d09fe0a248e7876d0f52043a8e7c75d0ec22bac12a813d23971e7406d4cd399a617ac3ae876115d61d8c574875f15da1d4c2b582f105de472c4cb813b09fe0a24629871d0596094c12a8893113627e44ac876d0ee6219c3d7863d0226105c20d804f15ae24b401a80c4a397471c3b1875f139e18343078cd30bd61d743b08aeb15d21d4c8e586c11102220c444876d0ede1dcc44988690f46473c4ac813d01be0054881892d23a307dc20d863ca39f1d7c3ae8aed0ea603240638ae1156a13dc8e6c2850e39472e12a824f12b2031c55a51c78a9e1d8c3af89cf0c1a183c3ae856105e20b948e391cb132e01b409251cb99a617ac3ae876115d61d8c574875f15da1d4c2b382f105d613fc144871d18a6224c165825304aa1db44fc895910ce03ac31e8035082e2b5a8e3c75d0ec22bac3af8aed0ace158432b865b08d22b82629c28909fe1b0438e8ae391021e8644a88928b73429c0d3454f8eba1d8457585b913f2094c3b1875f139e18343078cd315da1d4c2b382f105d6471c5708c53239a2b8c360865d156a153c3d09103125a005c4ac80cb01d5440e2b582f105de472a3d0c7630ec22f345f38455220617122a7c75d0ec62ba40fa876115d6094c66985eb0ea600540c087c50f8e1dbc3b888690f4218f42a784170836037c56b892d00622562571c7530ebe1d74576876115d6334c2dc89f904a6471c6298ae10ec62ba40fa89cf0c1a17ac464856b0ace152c249849d0c7a2b8c56b886906121dbc2bf87c5064e060400a836aa39b1d743b18ae903ea1d8457582530ebe273c306860f19a617ac3a9856b05e20bbc44188870ede1dc443487c70c7a060420d8015125a472e03580c4a38f196c24c84f70d82110c420888098a716e43b1875f139e18341cb860f0356334c3ae876115d62bb45708c5318ba115c22a8d3b1a0219748d8d1c7060d314e3ae8ae10ec22bac1cb875f15da1d8c2e2858f0b96160419c830918a6088432e8671233a35242eb91b098a7472462990f3233a341468485d7224a211c3b287bb02a9472618091c78ffe470e88781548b731d8c3af89cf0c1e1d8417582e50b7219c4879912382ae08ca3fec7c10f8720dc3fe45b98eba16e43b1875f139e183c17591c72385053e6658d01029e1f0c8918306a38f1d743b08aeb0ec61d7c6698aed0cba471669d91ad8b26170a2dcc9cf0eba23248d685b90afd46b63ae88c9139e1d8c3af860f0c1a46b4669876115d62bb41758d3b0cba470e8ab8ab4a35b1d843af856b0ace19bc2bf83090b7246b2669c9cf0eba1d84575876315d223243af856b0ace166c2d18ad719a618343378acf23830c241b44cd38eba1d8c574876115d6168c56b859b139e23242b5856719a62b3c1b64cd38eba1d84575875f0ec62ba42d289f905d6273c30791570b462b5c0168035030e1d743b08aeb0ebe2bb455a865d11923184067800700c2334a8dfc885112d46de3af875d15da1d845758ae10cb61d8c57485a315ae16944fc803522ba035463051b58eea1e928d6c369159f16642bf4a7f861219ba4e7c2e514fe0bac4e787610ebe46d4119867094ff273c17582e5159e29fc32b823694ff46b40a485e30bca15e42f5875d0ec62ba43af8aed0ea615ac2b3804f038e290430a91bf03e20a1c0dd83c70faa1f5c3b6877110ce226438e85470c7a29fc2cd90c906dd46b656789cf0bc617942bc85eb0eba1d84575876315d21d7c57687530ad6158417882e5024a265c27f82890e3a224c3b6886718c219bc8df91890c2a2b640ab841313f207d42d2863c959f273c3ae876115d61d7c5768ab50ce246b24e7c5eb0eba1d84575875f15da1d4c4e78149159e2ad40ae865d050a093c302822715b2)) (q (ReplayFast.packedGroup 6 0x273e11e875f0ec61d7446d876116d62db42b582f105de2aec56c865d182e2ba4306815b0bc617946a489cf030e03145f6893d015e310c575c04703012ba63af87630c2a0bbc17281ca95c30c0c3fe815095b31d843af8670847b1d7c3b1823d0eba2d9c2b5855905de0b7430685e5219207942008a970c462d522a5c7a9112a1e7211ec7610eba2dac3af8b6d0a96197411e8aba8a971d7c3b18615038e1d843ae8b6b16ce0bbc1758ad9033e282c2d28d3b0c1a178c2f286711a7e152c02189ce95b31d7c3b18615009e17ac3ae8b670ea615ac2ac82ef05ba166c30685e515b226a4033893d027e07dc20d863d10de1dcc3cb80b300f207942008a9700fe2d5256cc75d0ebe2db43a98ab5827613fc14481118e3a226c3b987af0221152e3af87630c2a17ac3b0875d16d62db45b3875304a607d42d28ab500ce26a427f828918a61c742a588990c7a2b5e3b8886a956b1d843ae8b6b0ec62d9c2d281f504a617ac3a9856705e20bac49e8071083618f4434876f11061b0424c84a116ae25a406680ea94830244003423d8eba1d7c5b6876116d6196c5ab82eb0ec618540e382e50cae08f406689a9051217ac27f87530276013c08987af0ee6226c38d88db0ad60bc4177860d0bca273c021800700e227e600780c2939f1b543ae875f16da15842ac82e505ba09ec2748afd0dc22d824cbc4a118a5256617782e5000e24b40ab803b00ba0742496c2ef05ca0732084c109035617bc0288077182923263b187610b8a00d42e1488797be2f6c19d8be6901f1b041a588870cf321b4407454f804a001a0c0c00f000d053e3ae876315d219e456b84170ec22bac2d1875f15da053c52085ef0ea607c431e88690ede1e7c464895904aa04f424e80da829f1d743b18ae90ec22bac33c8ad70b46153c3af8aed05de0b940a7865d156a060456c85ed1a7207343b1876102ae172a0c0c75d0ec22bac464895904aa04f433c8ad7093a1d8c5748997030201ac49681f719a6273a0c0c9970eba1d84575875f15da053c32e8ab51192256412a876315d219e456b85a3093a105c2a7856b0ac20bbc17283d503aa0bf40a48157069627e440981f503021f263ba87c8829f1d743b08aeb1192256412a814f0ec62ba433c8ad70b46127420b854f0ebe2bb43a9856b0ac2350436085ed110e2b643b8880f132e0d2c5e182fd07a9265e3ae88c912b219e456b80150032440c49648c991921d743b18ae90ec22bac33c8ad70b4612742a7875f15da1d4c17782e5239e46cc8d280cb01922ad44cb8285049e1b04570888103aa1db40a4918ca36723243ae876115d61d7c576865d23662ad28e7c14f11921d743b18ae90ec22bac33c8ad70b46153c3af8aed0ace0bc417582e5148217bc69c8d410cba2ad4065823d01d606740ac414f829e1d843b18679235946ce06591a49787013c3ae876315d21d84575867915ae168c24e84170ea6095436088830ede2b8409e8793132e019c49681f7016d2b86027875d0ec62ba43b08aeb0cf22b5c2d1849d0ebe2bb43a98c53236617b4496806b15b1053e32b88c908761d743b18ae90ec22bac33c8ad70b4612742a7875f15da15ac2b08d390bde17b45208ad915c20f54027806b00da24b44cb91b304a6093c4fc8ab502ae053a570c8c908c61d743b18ae90ec22bac33c8ad715bf168c62e48c98eba19e4464830f0ebe1d74576876115d62b8432d876315d219e456b85a30a9e23242b585670ac20bac56f8ad907960f54022804f23a635042f78a4100d601b449689971786094c12a89f912b2001c014913e95bf17b417f8d028f8b430c06146798eba1d8c574875f15da19e456c85ed0a9e321a33cc7c5002a153c3ae88c90ad6159c2b082f105de0bac17282dd0cf227e456f830923160f2c1ea8045000e0044061915b125a005c4ac4adf8eba1d8c574867913f21f1400a875f15da159c17591cf0bde2904881892d002e2b7a8e7c75f0eba2bb43b08aeb15c2196c2a791d31a8146de1188c5e8cf319e42a791b71a8215ac2b091d30612473c1ea51d38ec21d7c33751cf8a9e1f1400a856b0ace1584184918b07960114009875d1192001a8dbc7c5002a153c3ae876115d61d7c57688c90ad6159c2b0865b15c20c248c583cb236e0f5233cc7c5002a153c3ae88c90ad6159c2b0867907960f541b591b7808a45328d9c75f0eba2bb414484ff027e1d84575875323652f0e3af875d15da0a2427f813f0ec22bac3a9865b093246ca33cc75d0ebe2bb45e1876115d61d4c17e830915c2196c24c84f70cf2166c36088810eda209c22246798ebe1d74576830915c21d84575865b0ec62ba43e280150bde290417782eb033e055c33c86351a751f162a7875d0ec22bac3b18ae90ebe2bb42b5856705de0bac3e2859b0b4a27e48db8beb06de067c2f785ed14822b640ab8309156a19e432e8beca36f1d743b18ae90ec22bac3e285a513f2473c8e9803500662564496813d0942106c8db8ad923ba1d743b18ae90ebe2bb42f6854f05de0b9460a805503a229028dbc75d0ec62ba43b08aeb0f8a16944fc8033125a00d44ac802d23a6473c2a788c90ad6158417882e523be0f541e8830923c246dc5208051132e479609191e38096001a8dbc75d0ec62ba43b08aeb0b4a27e42a7875f05de0b940ea91b702ae19e28f0c75f0eba2bb43b08aeb15c2) (ReplayFast.packedGroup 6 0x314e0219190952f2aec2b58567152e0da455d88db044d2a5e03389971576089c54b8ad908ae256452e8d32952f1d8c3af861515b208c40658ae90072017400342278ec61d843ae856b0ace0bbc175822706d62bf454b8b6b168e2d2c56c8231033e43cc5038bdb8b4a34c25b5c88706862daa54bc22715fa159c2b5836b0ec61d843ae82ef05d62f6c67b8d0106822d1c5a585a5237a281a113c7610ebe19c40338a970b221d8c3b085c50b860ce48e382271a062974118892c94bb1d8c3af875d14ba44d45da422785de05e403387610ebe1d742b582f10ce219bc5938221046210ec4968227018a314c6668c15029a015c02a890898a70bbc17281d514ba314a8eec153044219c28e7c045000d471e0bc87630ec21d7c30a8ad90356088411890f30cde10ec8e2ccfd199205360a687fd8ffa0c1254bc99700ce15ac2b3836f2396471c54b4b558b52286a54bc2f705de0bac1728a97033e08c40ae8007019e01840e84a978ad6159c1b787610ebe1d745aa91c50bda2edc5a68983143e168c54b51cb85ee1d8c3af856b0ab20bbc172861515b218342f282310af2072c19990c3080147162b5856706de1d843ae8d391a062fac1a191b7169546f6572819ea377341c1ce8d2ca36f16945034bc38ec21d7c06480c70ce5259e2b5856706de1d8c3b0875d12fe26045e18966a367006c5f3518d8ebe1d743b08bb70ec62ed42b5856706de2d342d1801917cd45e6646848922b1265e5938996a2b31d843af875d176e1a145d151358be229e24cbc00b132d43d611880cf0052056a4cbc99705d643d41189144a1eb000403390f500e22ba462950f58ebe1d743b18bb50ad60bc417780c3216f023c0488ab30c462e1a629c75f0eba1d8c5da856b05e20bbc17280c503aa253453c80550be230524cbc2ef05d60b9416e899701a2035c118915b0002019c17782e5004601c45748c52932f265c56c4c5383aa321c52ec7630eba29725b3c2ef05d60b9416e800b22b5265e22b8abb0cae019c3b0875d0ace156417782eb05ba08c4065800b0026120c8bc8245029e265c57e819e932f159c2b5836b0ec61d843ae87530b962d542f68b6704922f0c50389a7132e259a5e1c5a3110e34045b5c33d1a252d9e3b187610ace15ac1b585cb0eba2d2c4c08a1d003a221a4cbc5a5132d2d5e12a8c5296ab1d8c3b085cb0eba2ecc4bf8a1b168e16a454bc01d17cd29762f685f314e5019e3b1875f0eba2d9c5b6823d00ce2a5c2f7892d14b92c9e3b0875f23a603343384afd8ec61d842b5856706d646b255dc46323a527e62b582f105de00944fc4a9780ce08f43b0875d16d61d7c5b682eb05ca2a5c11a8b551a812a5e033823d21fa34ca49ec93d0605282e22b8d3293530d94186493d8ffa054a46dc7630ec2164c0c985c48f331dd43cc47e5802e2f9a142c00b000d019e033815916c20a123ead0bb0aed0a1614287d504621d843ae8b6b0ec62d9c0338a0b0b4a31723eacafd03561d843ae8b6b0ec62d9c0338a0b0b4a08f446d875f16da1f5432c8b6119d634e42ea870b1a7e1f9449e8a9705de0b740f28969801e430a49ec7610eba2dac3b18b6700ce282c2d281d703be30f400781728fcb1d7c3ae85790b021f8e37f857704d642da3eac7610eba2dac3b18b6700ce282c2d28b611a750a160ad806795fa013c0a4875d0ec22dac3af8b6d0ec62d9c3a98067164e105c2d1828514ba055c55d865d15b24712142c1f10bde0a1c0dd863d226a1f52033cafd009e05243ae875f16da1d8c5b38067002a00cc49e813f03ee106c05b87910eda1f541428abb02ae29742f7828703750a163ae8067006a25a4019893d0ec22dac3af8b6d0cba1f8a033cafd047a1d743b08b6b0ebe2db43b18b6700ce197432d8abb16ae055c52e85ef044e033462f42278ad60bc4177807700ea0104061406795fa013c0a487610eba2dac3af8b6d0ad60bc41778227127a030c0208067135201d427f828902ae2aec127813b22b1019e57e823d0eba1d7c5b6876316ce019c52e85ef1a8246dc0ae422795fa08f43ae875f16da1d8c5b3856105e20b94056822702ae297403b80730bde010c6a082310241089e3ae813f15fa013c0a4876116d61d7c5b6856705e20bac55d8285049e1f8c4b480eb044e1f943b787ab178646ec4d44bc38ec21d7c08a80c90ce632aa3f1c7610eba2dac250824f0ebe2db4142813f0292089c3f1876d23952bf60a4823d0ec21d745b5876316ce2bf42d185a5164e282c5e1893d21ea04fc8c68157157646cc31a8c5ea3671d843ae8b6b049e1d7c5b682850ec62d9c2d28a0b0b462c9c11e88db044e1f8c3b6879d2366005401a89690942037a8d9c59b0ad6159c1b7831108c618d46a04cbf8ad6159c0168cbea31b43d43ae876116d61d8c5b38afd0b462c9c2d28a0b178624f411e875f16da158417882e514ba17bc60a8d4100a226a48958124a1eb1d743b08b6b0ec62d9c57e85a3164e16945058bc3127a08f43af8b6d0ac20bc4172865d0cb62aec5ab815714ba04244d480cd02492f0e2b582f105de00cc0624afd95fa2d863b087630b2606242e24b558cba2aea57ec2e5047a0bbc3ae876316ce1d7c5b68d390bde074452e49cf8aee43d41bb423d8ec21d745b5876316ce1d7c17282dd0c2a08f44e7860d0af2178c8ae85c5141609e42d291bd15f9))) (q (q (ReplayFast.packedGroup 6 0x2e2c4a2841b03ee18f4434876f110623244788255104123c63a985670ab22a5a464c75d0ace0bac2508821a27e25da188c65d049e221c2a286c0859f166c17e82f50ec61d843af856b0ac2156417782e5072e1854188860d08aa15e42f185e507f6171427188f110421db443382cf119226065b081ca919313ec3ae87530ace156402783a910461dc43d68899110e21ac2418ac1019a26ca435c28902250b3e2b5855907f61d8c3ae8753059e2ef45df863d07c22e0241ac09d0b360bf417a87630ec21d7c2b585670ac2156417882ef10d6462c22a80670c2a183427d85790bc617941fd85c509c623c4410876d1076219c41a80c500ba27e4003483589261d8c3ae8753106a147c2a8813f059e18f44a4483596f6250409f8834904323c427d875d0ea62084449888711920ea41d3804f06e6457455f48f18ec61d742098409170123263b1875d17522b14209915d009e0ea2435c46d05ea1d8c3af875d0ea615ac2b0855905e20bbc5c8831107660f1c0628945027e106c0fb863d10ce21ac3b687710f5220fc41a8b8d086a138c27285e30dfe03d44d784ff0512043a443c65d239920d627891988eef1d843af91a90ec21d742b5856706d62bf43f2877716951f965b5888719ee0d04680477795fa027417782eb237a1d742b3856b06d62cdc22b8afd07b234c204ec09d0cb610ec8e98c8a87bf320c1ecc7630eba0f642d18b5487b31d8c3ae91b7168d0b2617782eb22fd03e62d287e481df1d8c3af860e813b027446484f708761d8c3b0875d176603e4164898109360f7c06883d901de013c1dd806d00d2045453b894b03e2003c3b0875d0ea615ac2ac82f123220ff44f18b850a4e01f42a880b3104e20fa077c3d900021d843ae88f10ea615ac2b082f105de0b941e681230bca003c3bb80c1072a2e144a580ef01ea278c58d852700fa0a943e3c551025203b441c47778ad6464a1ecc75d0ec21d8c5d9856b05e20bbc206841b07b22e144a583bb012203021efc8c907be1d743b088f1087615ac2b083cd0ac20bc417291e501a115063cf888510790f7e3b0875d11e223243e3843b01a10b2607c87610eba23c404e88c909ee15ac2b082f1059226fc14483df000e1ddc4f188350a820f34032805f22ea01048c848358ad615842ac82f105ba005441a813100960f323bbc7610eba15ac2b082f105de1ddc00a8835079a012c1c0804918462e14060807d129520d63ae87610ec62ecc027806500be044c53b894b0f5a07c420d80b7104f1dc43ca47778eba1d843b18bb30ea615ac2b385610ab20dac5a58497082e15041e6804f008245bc1fe8527170915063b0875d0ace15ac1b58b4b0096325c64d833d17a50f7e17782eb05ca0b748ad875d0ec219844f18001137e15ac2ac80090a822e141fe837d077604041ef46618ace156417882eb05ba44fc004813487bf15ac2b083cd06e21d843ae83df13c619845c2837d175a147408784bd8f6212f43b2c7751069198617782eb05ca0b748ad85418eba1d843b18bb300460024015802912962d2c50e85cb00fa169c61e43df8ab20bc416e813085931d843ae88f10ad6158417882e51786031c56486610592001c03183cd0096048a164cd1b1a0a15ac2b382c900560daa164c7630ec21d745a5833d06762fb469d80290b9503e63b0875d027604f44df89811786031c5e2866115910276464843b0ec21d742b582f105de0bd41e3830f0592027409e813f1302252c01880c4813b1d843ae82c905ea10ec18788c9078e0ecc27b856b0ace156417882eb05ca02742a0848f09362e844c08c69090644fc0158031086e001c4a580f9026603f402389e3137e2c6c1fe82a50512043c5c287a700fa1ddc3d9812881db22843d9409d8ec21d741648763176623241d982fd05ea13dc3a9856b0ab20f7c04e87650aa1027646482f505fa0ecc16480ed08760c3c41387610eba15ac2ac809d175a03e44f18527226b0fec5c240f98ace0bac07c80ef000e034444bc02b227d02763b0875d0ad6156428c851d170a278c1fe809d0132001a413c4f70ec21d743a985610ab2209c5d684e90daa110438d91bf1051209e3b0875d0ab20bc416e851d0262278a3b2c40d08360f645c2894b07fa022c00343df89ee459a076c7610eba13dc3a982e505120a0c14389bf163629dc8b580f501da463c5d689e30a3a45a41ecc75d0ec21d8c5d9856b0ab2103420d8b85129602441fe42c9887623241e383b305fa0e5c27b87610ebe1d4c32d8499088a209c414876d0ede20ec44b871d0e2a0b2414482870cde1d4c68d8d2b182e17741ec8377102a1d943c0805a87b30f641ef8550919310ec4648a0b85ea0c42464c2270ebe1d8c30a806708761d843ae856b0ab218342bc857d0bca0fec89a865b0cc22e1456488c9141633dc1f08cf891931d8c3b0856b0ace17142e1915d06d6232401680d100c2001a89ac56b0ab20fec3ae85671a36341469582ff07c22cc41b488db06d52a5e35f867b0911282e3b0875d0ad6159c17e82ff06d22d2a4cbc8970ede20a42214879911a21e2113d1d300ce1d8c3af875d08ae089c2be88ed11e618342f68d32844f115c21d8abb044e265c3b1875f05de0b9454b8a0b0c2a2b648e581ab044208c406581cb0672001c02e803702f24712505c06714162974572892c999b1d843ae85950d45) (ReplayFast.packedGroup 6 0x94e2d282530fda18f24d7c02b0ec21d7458d85a513fd248e17b87630ec216442e2833306a207562b58561079a07540ab8ad883ab0bbc1728ae903a923b656c82ef05ba07948ae88218b3205ca32dc75f0eba2acc55491ab150d02763b1875f0ad6158417882ef05ca0b74435804b008e03040178125013a019c0648ad90c2a4574306857903ca05ca064c75d05de0b9460a81d10192242402b89228193014c02a8990813b1584025856b008e1d8c3af83d123a64624064809d0c1d032617b856b0ab215e42008332813b0bdc3028ace805f15ac2b0822715760f32015c7630eba15ac2b082f105de0b94476802b005e26f409281230cb603245e18227013a00340038047104203041a98038813b0b94015856105e21d743b1802f137a0494064822702461d7c5da88ed0ad626bc003886b009620841e88463013a2e424d7c00b0cb525fe2f187028cb7032432d802b0eba1d8c01789bd05ca158417881250ebe2ed447687610ad625fc339846307aa20848a6808c92ff1d743b1802f137a0b94015856105e2049406691d281930324645465b92fe0326172802b0ac20bc43ae8763005e26f4092875f176a1d845d9865b0cba03224bfc56100560b94178875d0ec600bc4de8125044e322a4bbc61514ba30524b3cc9f07462ff22a5c13b0a95251624c813b04aa152e06f854b021d235e0e5860e811b17ac046489b85d60b742cb824490d717ac2b5856105de0b9402581d107a22974033480b8092001a017c02f0eda1ea43ae87630ebe2ed414484ff0fd704ec087402f8eba1d8c09d876117661e74017897f0942095406d402f8eba1d8c3f58ac70ec21d7c2b382f105d6039c01780cb0cde322a3f5c75d0ec21d8c5d9879d0fd625fc8d2875f0eba1d8c5da876117661974110802b11da322c339822708c620845b380068fd7093c09d84a101b51ebe65386ad19611e8e3b0875d0d451e7e3b0875f22011dce16980dd0fd6151e442879e87bf119c33941ef85e20104629402b80561d8c3ae88ed000e07b60218c68816301f4610402b98961d743b08763176600ac4bf82550942013c3af8bb50ea602c42a384ff09ee13ec4de8b9100ce03340368069158e29cc4a4865d03de07b4360859b07be006400b8b47197e286a1efc13d23b50aa63cf88850f2507b609e88890ee61e8c06d40c99722033456340b18eba1d843b18bb3005625fc12a84a1027a013c3af8bb501b61e743b687a910d626f408a8c68805f1d7c3ae8763176a1d845d9865b0cba2e440658ac680570bbc17582e505ba456c3b1875d11da1d845d9802f000e00a401585cb07bd00be17882eb0ace039c3af875d0ec62ed43b08bb30ab20b74020813513c200bc4de80c91786018c0308b9100ce1854539865b0be63502017c1390086013c3af875d0ec62ed43b08bb30ea60b9427f828910d61ea43b687e9016229cc0178a1b04a607b416982a9054a053c8a78b16805f1d743b18035005e2d1c4a481ef11ad02c63af875d0ec62ed427f8139009e21ac3d7877311361ea43b6880b0f220a240228043008200543b08bb30ea615ac2ac82ef05ca0174032894900ce105405b80b103d207cc03e8aaf14362e0401a83fd030e057c5a38313039a12741a485eb0e3a1ab46668cb091af1d8c3ae841902761e442b382eb016e005400c913f12fd20863b1875d0ad6158417882ef079a01240258381018246445c0894913c201f4611477781be222411ec8430f45023e0f5863c811b1d8c3b0856b0ace08f41b591ad0ace15ac11e836b0eee02743b187610eba0bc417787e511ae2d1c5a58b3710422f0469d865d1572033406589a712ce09544a28a0703ea03e449d80c50186013c020913b000e023404789d905562a424a2c23d0fca159c2b5836b0eba1d845a58777104234ec32e8ab90ec61d7c17782eb033e0b244a2860e9043158411e87770ace1d742b5836b0fca1d845a588d70ec61d7c17782eb07b2067c41089450c1a183c88182c9038e24ec55c83cd0cba305c0578c43030301240c049458eba02742b3856b047a0dac59b876116961ddc2ac85e507f62cc44a28ab90cba42b24a2c1490eba1d8c5a3875f0ad615840668157134e1854529813b09fe0a241e681f1009e06ec89e886a90431d843ae8b4b07b21d8c3af82e505ba2fb432e86ad15722fbc0ab859714a6183c35185e302be2f5c13c8a9103422bda11ec7610eba15ac2b382f5047a0db4186830f076611544108b4b1a6225145ef87610eba15ac2ac88f1226925161a08d0e906b169c8d9482185ea15ac2b3823d06da0c341d9855907f61ddc11e856b0ace0db417a830f05de0bc418683c7018a20d41d987630ec21d7441088c9128a2d1c3118a9102c6057c4bb83e11a361ab43518d1e92ef1d843ae8d2b0d5a1a8c69649458ec61d742d1894911e21d8c3ae8d1b17be197400c8ac7019625fa478c34107c22f8a464cd1307c2349a41ac7630eba2cc45c089410b462f9c69d80190cba25bc0658abe904315ac2b3836d0eba0f646898be71a4e0f845988a110036250211ec7630ec208f48d642cf8ec61d843ae8bb3170a188c558423d813a1d8c3b0875f0eba15ac2b385610ab208f45ca918b08aa019c30685e30bca0fec2718b85175a0dcc691423d8b3602743b1875d0ea615ac2b382f105de0bac41a82cf047a0f1c8c580c51722)) (q (ReplayFast.packedGroup 6 0x15ac2ac8337000e01140208400825306ec2b3856b06d61e7c09444bd8ec21d742c786a08253159c2ac84830ec21d7438186a1025106ee3b0802d0ec646b2016c02d05ca042c2b082f103760494090804301f31d7c3ae88f3000d00b63af875d0ec22edc015876d01f200343af875d0ec22edc015856b0ace0da4016879f097903e63ae875f021646944c18761176e00ac178856b0ace0bbc3ca8b4d197e0db450f801101f2030c4a641bb82161d7c3ae8761176e00ac178856b05de1ddc8d2898303761e543c78b4d018a32fc4a680f9143d06ee3af875d0ec22edc0858777005600340dd856b0ace1dbc1b4478f8eba1d7c0858777234a260c00082f10ad6159c177878f0f2a2d341b687710022030c03847958eba1d7c0858761176e2b7c015478f8ebe1d74178856b0ace0bbc1b7918d169a25343f2801101851dde3ae875f021623cc178856b0ace0bbc175876f0eee03ac1b78983169a46343f2894d0f8a00ba3bbc76f0eba1d7c4e0813b0ec22edc015856b0ace00543c7825509421ddc2d185a5169a287c1b48033005e253402781f70836476a3c8c62315651dde3af875d0ec22edc3c784a104aa00544e0813b0cae1d4c3bb86c08f1f1d7c3ae810b05e2159c17580e713051dc63b0875f14fd1dbe3cf810b18b512f65ed8a1e844f105c2d1849d101d06ee56f8b4c8217042c89590fd0ebe1d7447984bd0216089c55d88ed233e013c2b08559000e2c9c022805f138213940dd894c897b004c25e476d969a1c5e2d18c82897b1d743b085670ab243cc3f684830d4a226c35041298ebe1d7417582dd0251042e3b0875f021619ba094c2450979042e094810b044e1d7c3ae88f30ad6158422b846307aa18142bf80130e071d843af875d0ace1564241889b0cc32bb435281d4897b075457641298216089c3af875d11e615ac2b091d308c60f541e68605000e1d7c3ae82e505ba0e140258277163a1c0c045410b844e1d7c3ae88f300ca042c003410d8b1e15fa085c22702520eec3ae875f00d6253403689c1009e0bbc172871706e204fc3af875d0cc227940858b8706fa2ebc279851d097a0432085c02b083607dc0854717819e08c40e6412980561d743af822700d6253420d81f700da2704032804f11e60bc42ac82dd0e2e001c3b68129058a2e1c085813513c90b162b58559080104a6178856705d6002400880e915fa118c068410b827e01f429380b30f1e1e54450886d0f661eb409482c502151db6009800b02211c5e3b0875f0ad615840e382310796118c33941bb975e00ac20d81f7027e1d7c3ae856b0ab213cc0868c9f0f5222543c880b307d201e42008b86822300ac3af875d0ad6159c17782eb033e0db450f883516990276113802f009e0bdc8cf8253008a018c02f8111013a44ac0dd41f18362332a04ec2270ec61d843af875d0ad6158417282dd0b22170c1a8827707962c7438e809d011506ee653875f0eba1d845db802b05de0bac2d285a3143e2d340cf803501a2115c65141118cae00ac3b0875d0ea60bbc1758111137e264448481f1050e17bc09f841b0e2e224c44c876d0ee21e4443387d7016e47440dd80150b3616940a4819f13110446113865700561d843ae87530ad6158409d84ff0512044c08887ab0bd617bc3b783cb14ee20a417e846322c6299a3f6c75f0eba1d845db85670ab20bac16e8485048a2e8c3f6814e822313fc08849238ec61d7c4bb806692030bdc1a9830c91db15ac2b083cd07aa179407747ed8d0a3232017c02f04a51fa621d866e866f0bdc2b58567066e0cc413fc59106dd094e17b800683ab4564646409d8ebe1d74380409986120f52017c6570ac20bc417782e5013a048c13f8049005e074404c892305ca0bbc0e882dd04ee1c743ba808b19461e7c65381d5135d026617282dd04ee012438e877500f21d7c3ae80990136196c12989c1136e46ac4cd47758ebe1d744bf471d8ebe1d742b0855909d2178c37f425385ca0b7413b85eb0ebe1d74129897f0115094e09d875f0eba1d4c58e8b1113a213fc144871d0a3a0aac44e812903731dd43dc408b992609c465b402f84fe0124017856105ca0bc404e81230cae0bdc3b187610ebe15ac2ac82dd04a615e4337863d0bd618542f1918909d209ec199808b0132026c32d81b90fda2ff401587610ebe1d743a9856705e20bac3f480eb00a2252c4a6893b1202168c24e8b568fdb1d7c3ae8a7914da46ac52347e98ace0bc417580e7007106e63ae8991037206844cd463d80920bdc2b5856105e20bbc1e8806701922974062808b1a523054199839f06a6340a129c0490ac215ac077825284ff158417282f1013a048c3b1875f0ad60bbc16e80c111da01340648381070e079431e860f04fd18f62b082e505e2048c015875f0eba18f44e085ef132118f6178856b05de0304015875f0eba18f42f7894d15662e1c028807f17e918f6015875d14ca188c513427f85de0b740f2856b05e203043ae8ced182a31040ef892b132a014451340c98ec61d7c033861514ba0322129c3d100ce297465441b980561d843af875d0ea60bbc17589bf138224244c8899b130e09fc09f841b03ee17bc152825313121c5c44988990eda1dc43f488670fae0b4c31e81b904aa166c2d1814912a2067c01a89a68e2f1d7c3ae89c10ea615842ac871d0e2e13c436a84e9136d) (q (ReplayFast.packedGroup 6 0x94406f434981be0d2438187a48f2f080406047958bb218bc1bb90dd10c51e3e29787508eeb14d4240476d94fa43ac55140e98c5a16943474029805203a23b2c42f0412030a38dc4250a0615ba31ec1450269150621680c0892b19b42858734824b050c092428985121c6a013c25b004d0ea62528533083e15ba19bc2ff08220ea2087c13b0502043a0f4c127097e1d943dc41d5892a036a0b5c16b125607ac4a4416b83ee07a45574129827e014c27e811282230bec22b843681f3095425085510a82036a013c4a901cd0096013800f004a009c02080f8804b15842b5802502520f3401380490222002407c4129804e0444004875f0eba23cc178856105de0b945b6812903a229e449180571382466c09141298eba1d7c5b681110ec60bbc1728615039618342bc85e5030e00943af875d0ec22edc0158763143e17142d281d4822300943af875d0ec22edc015876305e215ac2b382ef05ca03144a6811116da05ac0e8812906de18345a685e50b4607566938d01073e304a0b5c75d0ebe2db453c8055124504a63af811105de1d8c17289810c2904462b582ef004a009c3af875d11e61d8c2b3856105ca0f341ea85e5022200441fa859906660dbc5b088d682231d743af856b05de0bc4062894d004a159c1b58111169a2d843f24025804e1d7c3ae88f30ec61d842b5856105de0b9409481d5008201240b580250eba1d7c2b0802703aa011c17282f10082048c4e0856b05de1d843b188f3025201240b580c5129a00ac09d80790ea6166c33085eb23a221bc42187970166014453c805316da042c2b383370c7a17148c5915d01ad19862b5856105de0b940e883d1019118f62c98128866f04a40cec7630ec246b20b5c3650b960c342e1819d07a215e446b4025804e07540208bf7004a31843af875d0ac2011c17282f102462704094810b0ec22edc2b5856705de0bac06280eb179a25344c180170032014c0288a1f169a2db453c918b22ba05aa094c12903ab1d7c3ae88f3000e003c01341bb800e00241b6412983aa009c03c875f0eba1d845db802b05e215ac2b3856105ca01040238123138204ec09485a30b4a2d3450f836d006600540dd8035129a260c20d82550942334c05a41d5804e00443af875d11e60bc42b082ef05ca0b742cc90c3000e011c024812304ee2c7404581d503a218f20eac71d0ee904a601380b1808e329a013c75f0eba1d845db802b05de0bac09480b103aa009c0858c3d0b4616945a68a1f06a6067a085c7630ec21644016c3510b85009e0ea8129004a1d7c3ae8761176e0bc42b582ef066e1ddc3c88027129a030c1ad878e804f07540588bb900561d4c2cd8027005a013c2f580b30216474219bc1d51871009e3af875d03aa009c4798bf5066e310400381d50162308c3b1875f0ad6158417782e5009612f60e583cd0c29075609482f10ace0bac3b6866106b603a43af875d13061d743af856b05de0bc4094876d0cc20d6c061894d0ab20b7409a89e500f601f45598b87064212f40ea8bd115da005c0af8a1e8cc31db405881290ebe1d743b08bb700560bc42ac82ef05d60b7464185a5143e067c019894d026a279403d807d15662e1c0af83210cc11e3e3b087630f1e04a23c8cc43187a1ab462240b18f2a1d743af856b05de0bc43c880c3129a04fc09483130ace156417582dd01d204d44c189e500322d343cd832101622e1a3cdc75f0eba1d845db84a104aa00945d185231916036c3cd88a1105a11c43568b6119051e56177879105ba07945e5875d0ebe2acc0ef8bd68f231d7c3ae8761176e00ac3c885a5030e287a19bc04f0ebe1d74479856b0ac217ac19b83d51382014c5b6479182521db41ad8c828edb04a43c8802b0ebe1d743b0876d176d1e463b187610f1f16442e147778b2a4332094c2ef05ba15ac2ac840303ca04a2088cafd02211dbe1da804500e11c0e3f98812866f0bc42b082e5024621ac00341bb80561d7c3ae81f503ee287c019894c82d72b2c32f8b96805b309c3af875d125a29e462081b11851009e005801300561d7c3ae8761176e009c5a685a30ad615640b58c3d1a2600b469383fd07c62e1a0b5c56b004e1d8c3b085590b96100c0b081298ebe1d745c38791005500b63ae875f0ad60bbc17880c3129a00ac3b08bb7004e2d342d188f3187a2f9c3f280af061a0ed46094027804e1d7c3ae802d170d042e43788430f2d00b63af875d00561d842b385590c462acc0b5801315da45f48bc40258ebe1d743b08bb700561d4c32b810b005a166c09491a5130604f412a84a10d82220c44287930376013c19b8025129a07dc20d80b70032005c5a68a1f004e2e1c0b08790804f15ac2ac8325080500963b1876105e215ac17780c3004e00942e543378376013c3af875d0ec22edc32b810b025246944c18255005a166c3a984a10d82220c4428793027a00ac03c80b3216e2532059c1f7083602ca0ddc129001e1d743af812903762534085833717ee02bc60e4337866e042c5e64337801604a20ddc2f10ad60bbc0628009018104a601688db03761d7c3ae8761176e195c17882eb0216159c075898304aa00b42cd875309421b044418885107a04f4479802b0ac20b94094802f06a20cdc1908b87081a19bc2338431175e001c28c80430aa2048427989c0866f00b409481bb06a200bc3ae875f11e6) (ReplayFast.packedGroup 6 0x242641687630eba2c043108b0491e7164c65348ed950e187c541484d909a15da44cc7630ec222645738ad30b4a2b5244cc7630ec227d44fb85a313e50b166378c7b0b2e0b12431ca830db62ab241ac5e10ebe1d745508a9f0f671b6c36c911e8e2f283450785a314050b3e3b0875d07b22872162c2c50b2620d438b87b3059e058c43148838e7a18c2431c2e505ba09e46488c8310bb1cf413889ae859f20d42cc85930eba159c2ac84890eda059c0dd885d0e7a2a8416788c890bb34fc8d187c48edb1d843ae876c8f8b1d8c3b08a9d1536168c54447178b32164c3b0875d19221ecc0dd882d0e7a2e14015871716610b3e1ec82ce8f67166464891050b020b9416e82790caa09c43e287b31a851db63b6885d0d061a0453d485d8eba1d843b6814f0d0a2a923c8c88d10b90b162bc87630ec21d7c3ae856b0ace0bbc16e8c47058a31140f2873d0056218c4168b850b26166461e87910c6a168c3378c411662470430648638af615e43ae8aa107c22b3c61848518af6159c2ac8489087120766a38d350f3e341a40cc8510aed1f3e4248576837701342bd856b0ace06ea3e2c5790ec61d7c306860f072e06ac07b47b38bc21d8c3af8577109e212c41b887b103a1f3c1bb81a70be617c458a46e18dd21b8401246df8dca1b7c012466183da2dec36d8b788cb70e5c87b432387c2345a178c39706f107b63af875d15fe2c1436c8b0282671d7c0338afb0db22be2084c39d192d03de2f09142809b01343e28c68809b0bbc026807905ba079409981ed0af21d8c3af856b0ac20424021804b18160b140ef80f70c1e0f446949127036a0e0207bc1ed0266042402585db009a077c6978079058a0bbc178856b0086030416e81e50b0215e43b1875f0eba15842ac82e5035607440d2860d0f9a1f3c1e6888d10f6200c42583230cc234b439e8aa11256196c03e80f71399198602681ed0266077c03c82c505de0b740f285810ec61d842c785951a4e34341f5831b1536168c54e465b8eba009455486e1150d0c8e0258d2f0ac21564271879f224a34aa084c04d00f207b42bc87630ebe15ac2ac83230c1e218c0848599080504262b082e505e20114091807905de15ac06082dd04f607943b1875f02120e140ef88190cb60e044938993150224b40288c1a8213158417282f1024601e4177856b01820b748c881e50ec61d7c06481df0702198454d8a9f124e04244c946618c3e24a403e89ca8703289430f8a228647013403c85790ec61d7c17782e50cc20b1402283810645198633082e505ba09ec026807905de07943af88830cb6206454f87b31501206632d87631032187c5534883809a077c0f648638266327a330c5790ec61d7c2b0855905de0b942748385008a0c8e30681d08267013403c81ed0ebe1d7417782dd06e2218c0f2889900861f1409986611212077c1918aa1153e1b6454c46619132010c02681ed0bc215e43b1875f05de0b940d581d10c1a0e5c48488ed06ed04ce026807905de0bc42b58899008603043e282dd06e2079443181ed0af21d8c3af82e5026603f4479860f0cc224244918323110624b60d086db153d248e3b18a610c42288a484c3e9009923ce44c84b7008601340f685e10af21d8c3af82ef05ca06ac0e8860d072e0de4476c81d106e1f4446bc1df03492266026886303da17842bc875f0eba21ac37f86fd04d612dc1f4837b103a20dc3e8889383be06a2435c2ef00f20b740f282e504f621ac1f4888383be2a02435c75f0eba077c1f48aa1153e1ece36d8cb6809b1ecc02648358ad615642cc83fa809b013441a886386e21ecc162404d8f66013441acc350096308a3ebc33b060501363d9804c8f5318845a74781948a1b6c535404d809a1e041b887a8809b013402087818086308a026c1ab03da17842bc87630ebe1d7417782e503a218341cb804d0f021bfc37e826b096e44b40d34781808e0dc42b585610ec61d7c2bc82ef05ca074430683cd035607b42f085810f02075c0d285970f9e21ec42587d68f03011c2ac82e505ba09ec17887630ebe15e417781d10c1a0e5c0d581ed000220d440a888b0f0204c405480ad00b22ff241ac3710ac2156427485e106f20ddc40cc819105b18a4311802a90331d8c32d861f15061ba465b404d83da17841b8804d0f8a311c40c837707c21664618481983da178440e88370fa2204e13881a68faf32c485f8ca30f3e32aa3d4c56b0ac215e43b1875f0c1e0f442ac8bf5186a31042cc83a3080230c41f081ee8647306c2bc87630ebe15ac2b0860f07a235141d181ee83db15e43b1875f0f5207b41918ced0c1a0ecc1cb8ce30bb21ecc614804d07d20ddc40c887b10961f1467987d7101f33bc3f6c79f19cd1f5e2c091248f8b15e43af875d0dfe03f437e47a596be2d6c2f78a568e0715dc85d831a864707b43d4870305de0b942f581d1180215ec2b585610ab2338c1e883a3061a1e940f7832307f507be03387630ebe2d3c30f8a550bde2d4a02ec1ef0ec61d7c54d89db16fe01ec49f805f00ba2d3c2f98a608f5307b43d447b995122cc43108b2a8f53164c66d85790ec61d7c2b5856105de0b94600870319c60f341cf860d19da07442cc87a88f67011c63447a999d6336c3b1875f0ad6159c66f836906762c9452485ef16411e961f0859919bd1e6e4e489328e07012c63440df8276))))) (q (q (q (ReplayFast.packedGroup 6 0x221a047c75b011d0236046802490231d844c747f384be454a360c7590d811afe3ac86be8d771d6435d41138276044a3a2c7550e891af63ac86bc816f04fc05b40db827a036a06ec13d01b91c663ab87188e2b1d5c38a47b18fe61ec23f3c84310211f863f387e08f0b1f9c3c2477f8fce1dfa3c1c8370f051df641b877c904721b4411482f910a20ba414c88510512036442880c906722544194831914220c242dc86110e9215643d885a90a7223442a477b911a1dea427c88b10e5211644588528aef213c2bb4551908a154241fc83f0aa120f641e8550907720ec2a8483990721542512c73d0bae16243184a2385ea430a093c139024d02d609f80b4825704e40954a058bae28124dec5e7137918f629b863c8f1f1d743c744958ebe12523cbc1470f2d15060a38540816704fc059410f89e6043a50fc75b23a1287617a9186943712ac8c54a1984be455a50ac82d225103160a380c4817f051c05f40c3828e030a090c14302410c3617a830c8183051c060411f8286047a091c14302450e4617c8390826b050409a4131828204c2323c7630c8d19163b186448c871d8c321443585f610d2219c2fb0865284e2f0837886170bd4185433585ee0cd2198c2f706610cce17b8332886f0bec21b438d85f20e321cac2f9072903ae0a280ea81cf0514073438f85f20e3a1c9c2f907251ce63af87388da71d8436947518eba1d42368c7610da11b3e3b086ce8d9b1d84366474f8eba1d3a3a6c75d0e991cde3af87368e6b1d7c39a47338ebe1cca398c75f0e611d960a3876493530bd44d44027828a009a3d1c04d0f451fc614c916a85a70b4c2a891730fe1284616987f30fe1283e0089194940f010405c8072940b176c2e7903e90bf194c32a9098880b15dc851885e87ff10142ab83fe93ff0e7418149f988760c124fbc8db15f924a649484388edb053c416876c93df057c2e24847908e15da3b4c76906f612dc4f7843985f610e24fac5d921cd24a625b90e6829f053c3b0875d125127ce3b0875d00562e142d18b309257162c49549f1932a0f8461a49ef88da42f24f6d0d706f527962b38559090527868eb831a93bb475418146618ebe1d7437f41ed83da1b8433049d180561d8c3af89d08cc31d7c3ae866093a32c0436d8b7e937f1cf401549bd8ebe1d744de48f3809a1d843ae85670ab242aa3c6c7e70f191e2e41b878a913333c40ef89e0809b01340b488f28d17337c675833b19b5059e4ee807b1281053e3b0875d02ce43a40a741678d021a2c56e404d8b3215642b5816700f2100c2c985790ebe1d7402689bf0dfe1bf44e8826b096e265438b8ceb03be22624dfc04d05de0b740b3807903ca16642ac856b0806165c2c9875d13ca1a144df8d3d1a7e1cf455049e58b26059c4f281df19d5279602685990ab215ac0b380790806278e416871693c334b46a5883519e123b63b1875d11d9276e3b0875f16921b6459e49c18c6a345a026c5990b2601342bd856b0ace270238bc7630e2e276c2d485a51655276e3b1876116fa169c59649d989ba0e524e8cc7f0af21d7c3ae84db0df921f6430887c9123218444849cd8ec61d844f68a9d0b4a2a6a4e5c00d000d2706142836c937f0fac689492992522dd2342c7610d091c5e3b187610e2d26f627086fc90931d844de46858d0a21244f885a313d526f644d8a150b4628124dbc7630ebe2a6c2f78a9e93670c7c4d3d0b90f99266e0d881a6932b0fa41f58d0c93230e7487c498982aa1eee2bb91af0f75261e3b0875d00562eb42d28a1893071d8c3af802b174e1b6c585497f8ec61d7c01586d916fd25de18f862f12a32524402484b8c9a175c38591110dda44cc425494d8c6a18ba4a5c7630eba1ee2162c2c51009252643d885e927f222c3dd81509277175c328873d111d24b63fa8306911f1bbc858888e9257175c85e489b8ec61d8459d8ba50b52284a342c7630ec21a12162c87b10be18c20ddcb85153a18845be416785ba06ec2ca875d0af21d7c0b386ff0dfa1d842b3855905ca09dc26f889b058924a656d868316e5248e2ed90b49133349c4649120837716642c9875d0af21d7c0b386fd0dfe01343b187610ad6159c2ac82e505ba09dc27080fb09be0fec2408c39001e06ec055889b02c634d46988899059e1a2c3418b9b0c3e2dca42ed1051a59059e0b38c6e87b3201c18f42cf8ec21d7401583d9059e169c5a548518ace156424448498b4a169c5474685955627bc2d48a8c858b120c35241678b320b741758597048a0b140b382e505ba09e442485970b2621443428c831246058c42e8d349247159c2ac84810eda34d2428c2c502ce0b9416e82791092214400788f3809a15ec00348518ad615642018271121121262cb86851a6d200e1be860c8d0b13744284167996e177c045865502ce160485a41678b2e32dc32a808b0bbe166447982e505ba09ec162856b0ab2242420188030d0a24a40b389af0e7a32c2401c59b0af21d8c3b0875f0eba15ac2b38d1f0e7a00ac58d86350b46248c68b4685921220b42cd804d0af21d8c3af856b0ace15842ac86850e7a188458a86d91616139c88b837d15e218341b48d4305fa1c2c40e46858b3616042bc87610eba15ac2b3802b163618d42d18af70aee0da44249107111a350c40186850631248e57b89230c1924a63b1814f0c422b32491c3b306d1) (ReplayFast.packedGroup 6 0x16ac56086b3170205f43cf8453026e309a315c5890f9e21e485791130b32075c0bb823f0c562bf61bb874187ae18a48ca846d0d2518ae33d89450b321624857911303ae05cc0bb817903be1f3c429894905fa0c4c11385eb07462bf42cd863516ea16b419c849d0d5a0ccc1eb837b0c5612dc3a0843708a62e0257ec97706a20a8c59d8bfd0862166421b8439088e114c1908c4b12ee06345c549779cee288c7054945844e25144bb8ffc95e30694432c76b10c925de2c483e116163fdc85785772226201c4bb4945844e16642c485770f8625147fb8abb95e22c2a4a2c5890f9e214c85789492226089c2cc8313198a331c17e8abb128a401c31a8b570c5e0f5c1f2833302fa0ce435985aa95770bf42c487cf10f2214c8579113044e16641898cc5198e075c0b9817702f208fc55d846d0d221a4c314874106ee251480386b302f92aee1518335200e0ce45ba47398b220cca113c589036242bc2bb90b32226201c0d281df044e1ce40098ccd001e392a39cc00f1c9d089e65b8afd16f20bec2c490af222606c442a90b3034a2c9c1ce83a303be075c0d3826b108e43fc3e788790aee201c4a485eb0cf632342bc8593157600545c383e106f612dc21b84390e0e1c14236873b0a6a1d442858b2d0c561a3434982d504921ce432b8226970f3a348618e1495772aec1f0837b096e10e438385350ea20b5c16c82bd230a05ba55dcd9d1576411257eccb7172e162485791130362215485981a5164e0e8c1cb81df03ae069c13587cf10a617ac33d8c8d0af2164c5da84b706f60f843118afd0bee1c241868c6106722e1c0b74ccd87c20dec25b843908da2cda5cbccb716f316248579113036216645bc846d172e465265bc589215e444c0d8885521660694593839d1ec6162485791130362215485981a5164e0e8c0ef81a704d632dc66683e106f612dc64685790b261c1438485f70c6a38ac5118ea6991b16246464ccd9d32288c70c4cb78b1206c42cc8ab2954b0e745524c97886e10d423984d099270ae40f24c8d83622aca634c5350ea1318638286ff057a1e3a62dc7070dfa0a4439c4c5382be2a5a625c25d0d9d30e61bd84b7086d30a62278436984f134421b494586a225141994c23867205e45704c1d87c625da3b3c7670f7d305e11f868e92ef25dc18d4bd3873a2f4a5fec437061612dc1cb8a1297ef0e745fad0af0aee444c3e18be786f22f7e25b8bd297b711b418e4bd3886e2f4621d8306979b114c8c04bcb86aa0d642688439086e11e4227856e83d314740f44aa5961615dc1eb87c315492f1626f84369787114421b498f8672263a5dec7d121661f0c86e90af06060ddc2c08aa29773099c3674bb786720c325dac7070e0a10dc22684530e720b543a8853508712ece21584ab06d1134626284d10add25161eb8944975f0d441864ba98e0a1ce416a8750974713145d0c44d086d2e6e2298434972f0f5c1bd84b708712e5605d806e972327fc79f4b8d87c2273a5c5c5c308421912560c0130b321ab45604b798b1242bc3e790b32226215443c81a5034e075c1358177047e1a4c39d86290c422de41bd4b8782f22dd25c0c589201e333c668817c96f7129c2424b79896e1c0438485f696eb18d42d74b73831a05ca5b6c1010286046c2b745cb8d9e172a3c5c78b0fa12ace8578ab3108d2dae1b2918096cf004c1514b578c6a1f3c2bb90af0f22437485988550c5a0de40d485f50e7612dc13587090e0105f63e790af10a61e44859885502f92d563b581a4969b09541694b3d869a0cca59dc59106a20cca58ec7d5166d19e60ef90a489f7107418642a38b222c720bec5890c6a0a8c1a381ad03660e840be43478b1207743a1862c854718d42c481a7034a17dc2fc82a303b213ec141817d87320b4c41f86b50cf216ac2d6817d068d2cde1f0831e965b0f8418c4b2786ee188c2fc4b1d86a20cd258bc7d506392c2e1ce89ce960b460418684a30a1215ba4a2c94506ed2c0e1128154960343441bb4aff8876460257ece1b14463a6a57cc34106392bc61eb8333067227fa573c1ab15ce2bb60bc815895d308fc0bc817495cf0e5c2f8830d067216ba56fc3431b0d2b76356866695b70f8c86c837695af05dc0b9812d04b20912566c273159908ae115914895ab0e8c4e74ad38852030a566c27505e52b2e25a80d4959308b40ae45138a260a740924ac7878a282a562c0af00b12aee0d88aba95831a4411f817502f216c42d683390be2263e4c78332957705ec0a84ab9847e05da559d0b321fe29ea557c17902e52aa625b8704954b0ccc19c8302952f05dc0ba81d702f22a5a551c33907ae0cca54bc1a522120542390c7210e092a3e3e087d114f52a26870837694ff1fe442a85fa94fb1dac53dc151034a29e60bc81d702e529de0218a7385ea001a533c2f50afd29763568a478f9e21e43484a45851a074231dc63b035a17e24ecc1b5074617ea4c7c3d706ed26361f1831d21ae0dda4bbc377067225161cb830c9143010c08a8104912b0e8c1bb488d87c60c7a445c11501ad221e56b883e910b118c5054349893e0d220f4c13903d121ee09d916e90eb04ec8b6487382762632436c58b12ed03e609e80f8844f1d64113486189f22512188c7590621210e02589d881bf126c06f402984ca00a20eac13d03a90cde27a833685131d5c14448378eb2)) (q (ReplayFast.packedGroup 6 0x14c1bb47e78ebe2a7c3ae8aa105ca0b7436d86d915022a641a5c27b01fb03f400343118bc6299a164c56b0ab2370c1fd85d90591023e2ec8dc30ad615641fd83391fee0f8404787c5059333ac41a8ab11a7d023e7fb83e1152a0bf42b585591b860fec02690ad19d6077c61e800f02e6023c8519044811f33ac0ec81dd178228542f587610eba1d4c2b382eb082e18840478b8510de21c44338869093a1f9c3d0917106960c4400a8abf011a0b240758a6512de0a1c12a8a10a08b34fc17282dd208942b62b585591b860fec50a8ff707c20ce42ec900f152a1a141a089f30c42428c85290ab8dae1b6487350a58ec60bbc1728cf317e2077c62390f1030e306c0e58cd9035e2982851c2f5009a45427fbc339201e2a5417a856b0ab2370c1fd804d1a263fdc3e289f30c42454417282dd1a42411613c89d09fef337c2ec87630ebe20b455585a300562ab45588d211d4f1b5c36d90b495631d8c3af85e30c1a183c1cb81ab21460692555c82d0ec61d843ae8aab0c3e2ac254ac56b0ab2370c1fd856706d2252c54a8df99a4e343419d8cf8952b403c3b1875f152a0e5c7fb83e11d4e34046fc8d3f0bc61832753c5670ad60da42ac8dc307f6252c3f286850f8a3a9c8224ff78ace15ac1b485591b860fec4a587e51a2633dc7fb87c5073e0fa471590f11861403e2c585831a252a562b3856b06d215646e183fb12961a2c2ed87e50ebe1d7454a8e710bc6403c8789045214606a413586fea1471d7c3ae87d121ba284c25b86fca08b159c2b583690ab2370c1fd894b0d1615840ef8ff7068e0cec61e500f8ad6370c3b1875f0ac20f343064e719a42342419d8d3e952b159c2b583690ab2370c1fd894b0d161f943b185611ce237e47fb883507d230c487883cd00ce187c54a4ff78ace15ac1b485591b860fec689868512961a2c3f281df18623a9e0c38ea69bf3159c2b583690ab2370c1fd894b0d161f941f0833b106a37e40ef8187187a3a9e87884bc9ce3159c2b5836912961a2c2ed8cf71a020f843e289f306ee285488986e38dae42ba36ec6dd0dc600923f4c7e90609289e3b0875f23b912f63b1875f0ad6158417782e509790e0670a8381144d32f617782eb05ca0b746658cbd06763302715c2ef05d60b9416e8c1318120cec6014e15905a1d8c3ae8a610c4229926fdc5e5008a0eec1c84df9809a278c3f24dc38bca0be4548c04d0afd278e00581728d0b278c342494b8ec61d744a5882d151a187c54849dd86762772616d1d5063527764ee831a8e07161c3814c0d801200ea5cbc5e507210b2e09f883f107a209c2a380b50596037208fc11f02460a5406a4b558a0213a2593c29903a12aee0fe86449573004c0bb47418c6a17e442a90ae8c5b0fa40ef862c868f30ac616856e836704dc1a381b28c5b42bc8599113129218b20d9c1b30b122ae41ce8b0b07c21d045ab8aba8e83162458583e107ae0e743e788790aee1f0c8578e0310aa444c0eb8b27036a2aec5aa87411d322e5c70c4abba0ce166455d4ab983663d8a3a0c5990e82075c55c47418b121d02573c3e106ed1ace09681e3015506ce0d98137068f0d1c0d583db831205621a3c589215e42cc0d281d716f106ce17a80071b86385409b8589215e380c3e788531292215488981ab035a06d40d9815902f237e431a8ae70b5a0d1c1bb83790bea1d6435a86b307ca0f6c2788c0d05a537e66e280471bf5370e70a8589215e42cc42a9113034a2c9c1d18df90b1242bc42a9113216606945938e030746011c6e14e158b1242bc70180430082398a701c949222642cc1f481df0c5b18b40d24d9d836a2ef40d34d8b88da334e21d843499a3154c3a84ccf89be10e2576c1ab15d92f9e1ce8be6999b0bec8cf4cc785f6466a608c29303f20bca55dc5770f862aec8284c0f9822303c1794ca1994632841794cc58d5a16c2332c6ad0cc932de2138648991b080c3224c27a15e15dc889880718392de62c98b7897fb397c19e8d5897a744c425f4bb58356069a5cbd0cb1b452e461f1837697170cf46c54b8788420cca5c0ca2308012de60c4817296ab0d0c4ff4afd84120292560c815219e43024bbc4290f2d251651183d08c5706d402c4227836a2b1209bc137044e162485785772166444c4a488071e8a33344a281a50c5a0fa4315494583be18ae009800f1ce505f65aa881e826f05f42c485770f8642bc8898137128a089c315837714260f8425b8bd31fe918ae0be85890aee201c8579113026e2514113839d199a3fd20bec589215e252488990b3026e089c0be81a5036a18ac316c3770be218ba315c3e107d218aa0bec589215e21548898137044e077c0be8377164e0f840da862a82fb0e8c0ef85890aee201c8579113026e2514113817c8c5739cc5118e0482fb05f45118ccd1c0905f66668e72826f18ac09b8599128a089c2c490af0aee444c3e1817d06ee0f5c1998339172105f62c490af216606940da894905f60e742f88e030c5e0fa40be462b8b32075c0bb823f0b1242bc3e7911310f22bf40ef8137128a0bec11383a3073a380c0bed0c31ce104de1138589215e42cc889862b034a06d409b837716ae0f5c1f48b3b12ed04de2c490af216618ac0d281b50f9e21e4429894922260bf42cc8313128a089c2f8862f0c5a0f5c1f283e90eaa2cec199919506720d3c1a6846d12ee) (ReplayFast.packedGroup 6 0x1b7e2ef8dc3011e075c42385771032433c86e876b05e233e469582c90ec61d7c30a91d3072e10ec18042f18bbe023c0eb87630ebe06940d481ab0dc20bc430a44bb9b86023c0eb8d2d1a3e33c42ee858710ba12ec36f86dd223d21766e1885c9533370c3268a991a5a347c67885dd0b0e441425d4a998ec21d7454ac6ad0e7a2d2a543c04d0ec21d745ed86a0937b0b9416e89bc9507192c4798d34937b19844de82769503161c63b4a6599be161c6754a2799aa289466c4a118bae15da4e8c5db034927362c185891a7907661228174811f07642f2808f12af0bdc548494199aa1ddc6644627801a0cd2209c777048907663ae875f0826178c37f81d9128212f404782f7009a0b940098ab9233e453a209c1d9128243b4209808f1a1234bc6798cd90c4e16244ab864b1a9234dc8798c6493274324623496fa19210024abc04d011e004c0b981790ec61d7c2bb884715661f0c87f81ab02a6289c30a8d49072e273c183865f15552506876841303b2023c17b804d0ec61d7c2bf85e31a1234bc4a089570aee1f0c5b08d3f002605cc0c38bf106860c0c1cb839f0c2a071c60d49578b062d8469f49418ca6189a493d0b3222606a4476c82d06f5226614181a490df1ddc27148638ec61d7c431428383560a0a387c2f70ad60bbc06080c30e1b010c4e546b98f4220ea35bc43b0d631fd41824413811e013417582dd0d62104c04786af8eee339a209c6d505ca0b7413c86af08261ae42eb8d2d0caa09c435b876311da2a0c30c84ba8d73175c3ae84131a5a19541388a870d6f20b430e84ba8d5f19ec17582dd0d5d1ac61228ab883b30b7417581d90cf61abe122808f009a2ae231ccd490f3e34da313cd4b0eee34da0ecc08f009a076411f8ab883b3104c17e81d91039104e047877718fd0f9669e826f8eee34c20ddcaab0ec61d843ae81ba83b3023c17b804d0afe178c2e6810b03b209bc69684131a5d09be2c1808f05ee01342bf85e30b9a1d8c3af826f19e6352c32586ad103221344238aab0ed621f442289cf0d1e0e5c30a81ab034a18845db85aa84df160c3b1875f0c9a104c5e38cf110321dac25d882d15560f940d486b90d6e09bc31386db0c6f187c55646278ea600ac01286390c6e1c3438782d2897715dc86e88190ed61d8c3af89cf06f60e5c3708bb50c29104e32685830d5a1cf434781dd90fa21320ecc04d0ea62f046938ceb1a7a34fc2c486510e7a2134015802510fa1c34387868f0d261ac4357846d03b20f5c1f49195002230f20ecc5890ca242bc4a4857721ba273c1bd8a25082612ec0ee81d905a51876313861d005521ae69a873d1a6d21a667781df1885219e679873d19e120d6632873d18c5202669f873d1a79185e30b86190aed1f9e5b08cea8f8b161466247938bc2273a3b9c7cf10a616c21c0c0470261023e0478763009a1d842e183391b8615ac2ac83fb0ebe0bbc17283810ee62d840e5861506960e5c3e283e10f251f1666f8cc1035e30223c9c5d90b161dfe88d83768ee70e043b08763009a023c2e2856b0ab2370c1fd875f13ee0f1c3068a0b0bc61a143b98cdf186234844ca81df10691dce2b5855907f601343b0875d0ace0f843b98a7702ca1a8c244814f113230823b9c55905ca0b745aa827b03da33cc4358c4687031d843b1804d011e17140bc85c3067215ac2ac8dc307f60bbc1728d0d19c6162c5b0838103961dcc41681df186a43c400790ef17c602b400f831b0efe20223b9c2e51b86023c5b082ef0702072c0d58ce30bb634342c587610ec601342e1833913ee1a144f8831b134e0692342c00f14450e066e1808f16c2330c67187630ad615641fd875f0c2a0d2c0d78c0b078e27da1a5c7630eba0e02164c1ab0349023e0268a9505ea15fc0478dc319c615ac2ac83fb05ca0b742f1834b0c0a0b2470a81a104f22422164cdc3011e178c6978ce30bb6349c2c1856b0ab20fec3b1875f0592252c3e28aab0b4600ac7538aac8593370c2b5855907f62a5404786850bc60bd42b3836d197e00cc16480a5008e327a342cd27009a15ac2b3868513c60db21a5ca95069615ac0268567061a0db44f182e505de1d8c3af8615030e072a164cd2f19c634341648d268697370c54a808f19c6343469382f50ad615641fd87630ebe159c1e3860d061a178c1b68d2f21e20b2661a89f103be273465f87e685070e5c30a4167896e09ac380408f952a0bd46e1856b0ab20fec2b3808f12960db40b383e907c230c40048007008e326a0b3ca9505ea01348a8816682d7061c4f1416785062a542b585670ab2370c1fd808f12960db417a804d0592278c679894b0eba156416e8cbf006600d41a5816b00f204d40b3416b8ec61d740b580150ee50d2e50a876305ca0b7431086d913a20d2c5bb42c9850615ac2ac8dc307f6159c047894b06da403c02689e303be07642b585591b860fec50a80150bb200cc01a82c921561dce3b0875d00562e144a0896f083602d412a84a10f26151c06e42c983be00543ae82ef05ca4294623862121e2061c60d81cb19b206bc5324283952a15ac2b385591b860fec047894b06da00542ec82f50ec61d843af875d0ea62a8454d8a9f153a0b244e68639197e00cc01a892712ae04fc12a84a121461f9c4338a8105060a9c3b9486799e60bd417282dd04d609ec0d4918f0fa2264c8cf90dd1836))) (q (q (ReplayFast.packedGroup 6 0x18340d5839702f903f60ce85e1011e0bbc16e814f03ca003c046802f0672075c172857d0bc603f40d58605034a0c343e88e7121ba0dec25b81ed233609ea07ec5e3033a17840a7808d005e023c0eb804d0ec61d843af875d0c2a0e5c0be8377102e207c3c8876b03520b2407e81af050605640c3815f0d460f9425d8d3e87cb0ce41a089f317e21cf45f742c9811e0bbc16e81e5011a00bc1e390c90fc903f6046802f0672304c60d858713e61b9407e42838bc602340178339011e075c02687610eba332c51389870e2d06760a7808d005e0ce404781d70ec61d843af82ef05ca1a2c6758a65061a0f1c1a0839717ae1c5c4f981870bb21e540e585a30c1e2e0c4e785e30dae33ca0a7cdc30ad615641fd408d805e0ce40ce402f8ec61d7c17782e5059200bc046860f0c1a0f1c4c0408d805e0b243b1804d0ec2170c1b285c51b86042c047875d0bc6057c351814f1a5a34bc39e808d18ad053e3b0804d0eba1d8c164802f0b8a023c085815f0d460bf41f287af029e21742c482f107c2337a0a7c761009a1d743b182c9005e1714047810b02be1a8c17e83e50f5e370c2b5855907f6173425e814f19e2347c141858b215d12f63b0804d0eba1a8c42843e58ec201343ae8763059200bc2e2808f0216057c35185e307ca33cc6a48d211a96468c2c68a9087cb0b240178763009a1d842e185c5011e0bbc16e877115b245740b080b194460792017c02f07ca023c17782dd016207921f2cdc3005e349c1f28a1719d60a0c4028d13201e0c6a25dca251a790f960098a73059300bc047804d0ad6159c17782dd0cc233ac3d982f700261fa41eb9195066607941b784bb1a760f94164804104a50b266e18d270bc2340404781d70ec61d7c2b5856118260f341cf8615177a0b2225dc007011e0bbc16e81e51b86010404484bd030e2b9425d8027006d1fa63f48dc3005e19846938ceb0f6634ec1f280fd04de27323f4cdc3005e19846938ceb05061fe468087610ebe1fa2141c5e1011e075c3b1875f2166444c0d2828306ed0f9632583e49523192c07e47b3805e19843d98a179b8623223d9c02f0cc233ac6e18d270bc2023c0eb87630ebe1ecc3078a170c191ece2b3856b0cc20da40178ceb1b86349c2f0808f03ae1d7c3ae85590bc60fec69f8b310f662cba330c66113ed27ee2c485768cc3198404782ef05ba07943d1c0410e3b004c12946619b862d8425e402f805e1c744fd8661011e2a443d18c9102be025a548c71d13f619846e1804d0ac2156427189fd85f615fa4fdc75f0eba0b9416e827904ee1bf426f8c7e930f057c351471d805e370c047804d0ec21d742b0855905de0b9416e85e30d460794007815f04f2324404b84e3198e1c72077c59b1b86023c02687610ebe1d742b585670ab20b9416e87a30d4219bc07785e302be09e435b80971a5e34dc3bb879f06d20fec8d187168d6f15842ac843109c503be3d18dc3011e15842ac86b702be261c2718dc301de348a4c3c75f0eba0b9416e86fd04f2025c69b48998fea0c020bec5e113f903f604781d70ec61d7c2f08819139e1dac44c402f805e1d843af817d1a9634dc2c280fd1a921e7c684866f0d6e10ec2e683050f86194c2bb40fd805e05f46a5858501fa023c0eb87630ebe192c3568cf30bc242bc3e790b310a621e40d285b10b5606ac0bc8615072e273c25d861f182d05f607e898701df178c04781d70ec61d7c3ae80ef0c1a1bf40d58397096e339c50985e102f9261e2f1919c8fa7176487b46b785f62a4207ecdc3005e34bc2f1919d1a4500be07e86b7005e261c13585df0b060bf43d790a70fa6023a4c3c58305fa1ebc6e189fb05e234b4356873d130d285e1cb81ab13fb05f41bb49fb8b36273417e87af0bbe370c04781d710320bc43b58d2b05921dc24d7c6ad1a551dc63b1875f0ee218524c3c7610eba09c458d402f805e03f204bc9fb130d00be2b3856b0b360da4047801305ee0dbc36a8dc30ac2156417782e505ba001c0f28041008e025c25e827b09d2048c0c389fb005d261e4d786e1130d27ee3b187610ebe27ec37086d9162a2c642d289fc93f71d7c4c18a950b4a285c36d89fa952b1d843af8bab0db62c323d7c64d153100be0178aab02061ebc65546b78b0603f436a859b011e0bbc16e8cf10d6e33bc0f2800f10ce2a5417b90c3005d2aae3b0875d175a1b8458d4a958ad6159c4edc7ed06d11ade3288dc319c6177439e86ad011e21343e7887d10a61a3c2d8823f02f212ee02682ef05ba0794007817481fb1b542cd87610eba1adc32689cd01fa0bc467888670d5a2d2a07ec4bb00261adc17b86d51b861d843af875d0ac2156469686ad16922d2c36d89db15e603f427446df8b0a42ba35bcdc30d6e34ac6a386510b0a0bc467746b78daa0b9416e86df04f21ada36fc59b09762a5402689cd00260cd43b0875f0cde10c43cf86d50eba2d0459f86d70dbe219a54ac04d0976004c19a85670ab2121235bc6e10ebe1d7435b480f8ebe1d745778b410db62cfa35bcaf70db22bd225dc6b709761d843ae880f15562a546784aab89761adc407864d1b861d843ae82f1152a34b2407c2fd1b86203c54c82f1154334ac3cf8d229533194440e46b78b0a161c68f42f18bbe15dc40c90dd0ed60bc225dcdc3153212ec32885850dbe338c66d8cef0bba1d843af86b70cdd) (ReplayFast.packedGroup 6 0x1684015867d035a0ce43b1875f0ac20bbc17582e505ba1af4013915b21e61abc00387b30862137c8c080d70d16048c030814f0f311ece2b5855907f61d8c3af875d05ca0b743808ba716ee09dc32c8995198e310a35ec56b0b3e15642cd85a30b5203bc026865b07f61d743b086a10d461684015867d035a127406383390ec61d7c3d98849174e25ec5bb815f0cb209542928aa70d7a0ab443f889f0e891ece19c802f0ec61d843af82ef05ca10c426f91810cde1a2c3f28771039a1e6665e81b114e219646554771830e00f2357c02f05d60b9411a8959029d196e026875d0ec21a842cf89e4855f01343ae87610d420ce46fc918111e61d8c3af879f08620abc695865d174d167e2d1802b01de19f42cf8d2d0eee348a2cfc0ef0b4600ac33e859f0d5e33c22cfc0ef0b461684015867d035a031c19c859f1a96196c2ba80fd07ae0dec40f876b0ad615642008011009a1d7c3ae82eb05ba1dc4380826b0352075c12281768ee301342b585670ab2100400883350e2710c4242465b805619f401787630ec21d7c2b58561230219bc1e591bb1a8e19645b2459f8eee031c19c8d37074301343ae87610eee1a8c17b875f0ad615842ac82e50026001c1998401008e13948a78700835b15d4017804d0ec21d746a186a30d421dc40cec46d005e34a419c856b0ace15842ac8d1706760d043f48d0317d60e5c1e8918115b6310400480b90072009c22a848281df00bc0ce8d290b420ce4017804d19da17840d6857721ba03bc1bd41ad8b4200bc68b8ced0fd2178432d419d8b4600ac2d0849d0672166c3b1875f0ea615ac2b385610ab20bbc17582e505ba0f940ce88470aee216486e85f50bee0e5c208830d0f66167c0d681b50e260e741d08c0306f60f5c29285510f3203f43f28cf7002a445405b83470172251a389c59b06720e5c18687630ebe2e9c0268df919f20d0c17f8be3171e003419a84311a45067606383e50b420ce42cd804d0ad615640ce83970be60c34388859f0e261f8c4288cf906860e945f18c0b001a0ccc4b7857e90a320642bb876b21ba23b40d247e39bf215dc1ce90dd214233da389c75f0eba15f43f147119a5e0e74684459f99c60e7466d43e58ba61754671419d8b4243dc2d18339005e15ac2b0819d07964604550804d0ec21d7432b86ad0cba34b43508d23055f1d8c17582e50862115411b8ac2833b168c19c859b009a1d8c3b0875f16b60c346fc8cf906862f8c00683351a461ddc218866f135e34b2063c7610ebe1b540ce802b0b3e17441f286db0db21b5c38887130e16031c15785a110a2217487b866f1a5521763b1856b0ac200bc1e58847219e2d6c015804d0ec21d7421d86b70d422d6434083071a0d2146428879f21ee348a428d0f71a550abe015802f0ec61d842b585610ab22e945898b6309d203d407d83d11372277c02782af0a52044c386c7a701da049a063c3e5033a00ac36d86d50ec61d840638b1301e30b9416e8278818f0ce40ce839707ca167c18685a10ba200ac063852501e200ac8558cf881e3167c2cd8339072e0c340848343073a0e946fc8c0b17c60bdc38640c78b3e0ce41cb83e5061a04243d9849d08221c443a9883b018e44e407847b397760e745df41098212327a078c6d5067206742cf802b07ca1b64388871301e21c2c2cd804d0ec21d7c3d98343073a37e46958be30cde003435b83348f6700ac02687630ec21d7c3ae8cf91a0a0e8c33781130d6e1a844d88681237503c61cb8763136a0c3408983a5074633e2063c59f07ca1c4424e8753082220942d485f3072e1c2c0ce802b0db21b5419c87630ace15842ac80c701e2138c18691bb0d0212145cc40f187ca167c1cb819d00561b6419c87630ace156417d87b301e203d418691bb0d022e648a684888f670e5c2cf83e50e16067401586d90db61b5419c87630ec21d7c4c1830d23761a0458486b70cde2c1c17f8d04818f222436a802f009a15842ac867b0d7a095412780c709c60bec8bb40c78ec60bac172884914d225ec56180c722450f963af8763033a23ac1f2459f833a1b54017804d0ec61d7c2cf88eb22ed167e0178d29033a00ac36a86d90b3e12ec67646618e7a19822cfc02f0ec61d842b085590b0e16142d08d171a8621bc5d244bb8dae1b6436d85dd124e42ba0cec19d0672167c25d86350f651fa619c802f06760c3468147b3805e177436a856b0ab217a44ab832307f642ac4f947718eee34ca346c73d0d1919ce01786510cc334cc3bb8d42897b0134077c3d701dd12ee2d187610ebe23bc1f2c6d5005e01348bb42f1805e34ca164c84f108d0a0e0ab81cc833b168c36a83390b3600bc02687610ebe15ac2b082e505ba06746fc8cf907960bdc1a18be3001a0cd41418b6905fe2e4c35b8bab0dc209e458c4283805e34a436a87610ebe17bc38585ed14b234ac03386d923421adc4ac8672833b00bc694819d050600bc69485d10b46167c19c884d10b6460421d866315410a0e3268aa0833b1c2c550402f9b8600bc63d408f84e206a2046d11d06ed00be047808d002600bc2b58dc30ab2100404d8252805f00bc19c80fd809a03be0098332811b023c0eb80fd19be17840468ab11a41023604680fd1a26160c66f82f1011a344c32686511a3603bc68f40fd87c203f20a7c18702b103f604781d70ec61d7c0ce80fd0c1e)) (q (ReplayFast.packedGroup 6 0xe742418b1e897b12f42c38d0e897b2a0c2e987cf21720c7468742f181de031c04d802f1a820bc40178ced0bc2345c2c3831d082742e432787ce85e3159c2b5859b05e20da401780ef1a82031c67685e11a2e161c04d804d0ec21d742ac846d0d42350c356864b0f9e214c2d8832302f20fec38b42f1805e03bc6a080c71a2e161c04d864f05e211b462f8d330743115421a42f1805e33b42f08b171a2d03be01780ef05e243cc62f40ef818e026c2cd802f0ec61d843af856b0ace158417782e501de0e843f683cb19b60da41ce8b21164629242d281cd1402055c33843a181de166c2b5856713b603bc063809b0fda00bc2b585610796336c0cec39d055d03be04d859b005e1d8c3af856b0ace1584077819d0f3e0f2c1b482af059f17c42f98b44855f1d8c3af8b210bde2c920cec09b018e03bc3b0875f0cde166c3b1875f0ad6159c2ac83fb0c6a06745bf8b2b0be60da41848b4e833b0f8468740ef81de031c2e9809b0ad615641fd859b0ad6159c2c190af216606940eb816706da252a077c761018e174c04d859b009a1d742b585670ab215cc077836906da0fec31a802b02ce06943e688530f2216ac4a6867d220a06743504167805e013417782e503ae38540b581cc81df0abc026875d0ec2026c3af867101de059c68f86a1018e18d401787630ad615840ce83cb19ee0e7459042af8136031c141c7630ad6156431a83e107f62caa0ddc283140106763cf89e482cf00bc3b187610ebe15ac2b385610ab219ec343867d16722d0c5a484810bda1e7c1e58b2281df00bc3ae82ef05ca0b3c1418a52818f031c696865319c600bc69485d51a1a161c0638d2d0f9e42e44298587005e34a404d8635005616ac340831c818f34342c3809b150e338c0178d290baa200485c90cf0f9e1d84026875d0d421d7c2b385590906193c695879f0cde27e467c409b813603bc19c802f009a1d8c3b0875d0ad6159c2b0855907f6427c2c181bb018e1a84351819d02be18d438b848302ce0f8415783cb19ee0e745b142afa302115462a416781361564063804d0eba1d84350856705de0b74077856b07f606ec35184830672057c38b81e5001e166c6fc8d0d2302115447880270079031e04d82ef05ba03bc2b5855907f606ec0f2800f005e031c2cd856102ce37e44a282ae82cf06ec0eb8583005e427c3b187610ebe059c191910507c218d466f8bb10ca642bc5ab90b30be606920b3c1bb03ae160c01787630ec22df431a8ced1a86194c0b340c78136031c19c859b1a5e39c469083a10b0e00bc6a285d30826468c4e744138c9e18e204dc0c7013632421d0c02f1a8a0e5c186871081fb004c19a409b89e2026c077833901fa194c1d08d3481fb01342b5855901fa10040088635097a160c2e790af0f9e2524429894d14f216b204dc0130672013404d841302ed026e02682f70026026c19944f1805e321a0b3c5e10ebe1d7440c85770ed643740d4816706f5104e17582dd08250ab601782ef05d60b9416e8d4519ae06c4679409b8136001a0d6d1a7035a32ec0da8bfe835b06c40db8c0081df0ce40d68013009a0ccc077875f05ee01342bf8013096e00bc3ae856b0ab20b9416e80070802011c2f482770e01026e2b58559013610020d6c59b067201343b0875d0ace15640d686a30d420ab4241879f21e643f43f28027067f002c3b842ad8b421d84026875d035a0ab435186a10ebe03bc25b86fd0b9a067419f856b0ab20ab43ae875f01de12dc0d686fd07f601343b086a108da17342d18339005e15846958d1b06760d041f08d0517da21b418683e583ae21a487883d0867f31dc2b58559055a1d743af80ef096e1bf41fd85cd0b4216a42d1859b005e1d8c2b082ef05ba0d0419f8ce317c60abc1e890c9186a07944f8834783be2a6a19fc02f0ec61d7c17782e5067e0d1c1b98b7f141a19742f98abd050629821a3c76307c22d3a19fc39707c20b4e3b1875f16fe19644e742ad835a166c2d080c7067200bc02687610eba15ac2b08d451a5e39c469083e505ea0d045f8830d072e0f442bf86a108da2b6c4c941ad818e166c0d68e711a961ab431c41ad8ebe03bc25b875d0e0209ac2d1802b0b421d8437e85cd0afa06b435686830cfa0ab468d8671044220643f0821e855b168c015857d035a1a04356856b0ab20fec2e6859b0ec6159c156868b19c633bc1f0879f09022dc2156c33f0676168c015867d0d021ad42b5855907f61d7c07784b70eba1c0413585a1093a0ce42cd85670ac220643e788470aee1dac85c885921ba0ab43f482af111a069c0d4830d036a075c3f2834721e238aa157c339061a37e2156c02b0a3600bc3a9839715ce34a45df85f50c7617e43a184f1050e0b4a0d6c56b0ab20fec2d1802b01de146c2d0849d018e1d8c3af8753178e34b468f9105067e44645bf839709e21e5441282ad114a1d12077c5a300561684017856b0ac21564077867d0b3e06b46968cf11a3e0cec1a08d0717de0bd488c839707a20fec882879503ae077c8788c44835b167c07785750b36168c2d080c7067200bc02687610eba15ac2b086a108da0abc0d68e711a420d045f8830d072e0f4456d8c470cb7002451141ad809a1d743b086a10d46167c2d183390b36196c0d6800b02ca1f9444d8431230106b62cd85a301de013432d82fb0eba1d8435086a30b3e) (q (ReplayFast.packedGroup 6 0x9be13787ae818f079c0b080b1009a031c1eb8333067200bc69c8c7b0bba438c68041e782c202c4063802f1a7231ec2ee83730dc21b746988ca70eee079c6808d9d03e3333460941e7805e34e436a879f1a761c2c4048024818f00bc69c8c7b0bba05840638377194e0e8c609819d999a34c2063c0c71a6105960178d390daa0b9416e86ed034e17bc13c8982818f207c3b58815109e444c0178d3918f6177405887610ebe1ddc69e8651215e05943cf80c71a761c2c012867f170505960178d3918f617743b187610ebe15ac2b083cb1a020e74033867f16d22d8c36d85ef034d031e05887771a7a19440178d390ec21d7c3cf8d3b0e16009433f8689173e198c1908afe816315ac2ac83fb03ce06740b280b1005e031c69c8ceb18f61d8c2b58561079634041ce80670f5205f2058c165033a00bc0638d3919d631ec3b1875f05de0b9405881cd14c629842f68e1502f9059606388c8816306740b0802f009a0bbc17282dd02ca053c0b580b103a105960638d1319d6058463d802f0ad6159c2b0836d061a0e5c1e88a23187a05941f181d702f9067601780c71a7233ac0b082ef05ba06ac0f881b51826053c0ce8a2303ca05920cec56b0ace0db401780c71a7231ec2b083cb1a021f940ce41e785ca0bbc0178b61039a27dc3b1804d0ec2170c19c85c502c231ec87682f103ce0c8c31c81b118a60d2a0f3cc7b0ec601343b085c306722d844fb82f121da0bd417282ef005e07340b081e71a2e162c18d88052166104c0d682ada33e32a20f3c9f705fa2d843b08763009a17140bc81e7100a1efc1568cc103620542156c763009a1d842e183390b160c6a0f3c2e505de00bc0e6875f0eba42cc889837706f60e8c1cc84b703ce09ac3708701055a104e70a81a483cf06a40d381e7142a06c43ec42f198f643b466f83e10b161fb418d841319dd058663782e505de00bc0b081cd035631ec2b585670026002c0078b61018e344c1b68c3d1a720f8c0b281d702fa0e5c1ce830d1a0105960638d1318f630f41f1802f1a7215ac2b3836d0ab20ff44a58167061a1f920b0c02f0ad61564178800f0026031c1fe816502b22d840b08c3d1a7226540ef89b682cb004c063800f05e201343b187610eba159c2ac81f10b8a05940b0876d0d4612223b6c56b0ab20ff43b0875d0d4a1db42fac02f0be91dc60178d43036a3062178c00f05e11d4e13890b48e8719442bb47178ec61d7c0158aad0db22a9a388cca9199a34ca32dc65b16c51c0e13586e10d7b1d7c0338b5f0db604ca2f8c5f10f011ad63b1875f0f491abe17782eb05ca0b7435783a318060e74357c02f1a060e7c60a42f18ad6156417782dd08020bc2346d19f04f51a2e42390ff02a51a1e30f89ce8cb71d843af8b690bde296232cc39f139d18ee8b8883c8c73330c1f08cc0880b289432884048c6f004c0ba41dd8ca20774346462d8086045403a41f1805e07c469c45f59a8606c466a45ad8b0e0c6a2d5c33b0e0516a601287630ebe18dc54f45a1805617b4012459f8012331a25ec04b09ba0e4a1f2c1a90f16021a1a3c1b115c10bc60f2834a85a701141da839083df17c42f78afa82cf0e5c2e98377102a21640b385830c6a07bc2fc41678ad6158401783cb072e174c17782dd03ca1564200804d0ec61d8416989b70c3a077c675810b0b86337c19c816685a715ac017839705de0b740f2855908020b941a581cd05a605f43f342d383be1f9a0f7c2ef05ba079406385d301360134009817302f207bc1cb8377102e0b3e4298b7483df0bbc16e81e50ad6156420089b7035607bc2f98a1485070fa44e741bb8ba618b20b3c3e30efd03be1cb877e818f03bc17880c7013600bc2b585610ab20fec0dd83d102ce0b4c1d18c0882cf0bbc172802f03a22a042cd87630ad6159c1f081ef055e059c1b641bb8ad615641fd80ef0376031c178809b0b361d8c2b3828306da0c341cb82af1502174c01787630ec21d7c66f89c1168a2d0c1678b2a85072a04017876305de0b74141816719be270432d8c3103ca0fa41a341678ba61d8c3b0875f0c6a0f845be8b7f0be61964857894902ce2532141ca8105050b4e54085d3005e1d8c3b0875f19be27045b18b65169e0b3e3858659105a2d5c8d142838ba600bc16789c105060fa432d8c3085071d8c3b08282859f174c3b187610c6a0f84141c2d316f903be06382f101de166c01787630ad6159c2b085591a36161c141836d059e0fec31a83e1169e0f943ca42cf8b3615ac2b3828306da031c0778cef1a36161c17885d30ec61d7c2ac83fb0c6a0f845bf85f302ce2bc44a6428381de031c178809b0506346a157c63507c22caa0ddc0c705e203bc04d859b005e1d8c2b585670ac20f2c1b482af08da06ec682839d0c6a2c820ddc56b0ac200bc1e585670b360da402687610eba06ec1ce82cf19ee336c2c384bd0c961a848dd44bd8ba61d7c3ae90af10a242cc25b81a704d61b843808710855f026c178856b0ac200bc1e585670b360da407780c7097a167c0dd839d19ee336c167864f0b0e0aba167c7630ebe0b3a157c5d30f9e214485c8373063106ee01787630ec21d7c17782e516422c9459182af0cba169452481bb156d167e17d85670ad6166c1b485d3005e0bbc1728d1b1a0a161c1ce82af131a2924621896903a112f62b3856b0b360da42ac84bd1a0a) (ReplayFast.packedGroup 6 0xca404e4109821632442e882710211042e02687630ec2162c2c489cd1a3e17142e1810b16c205e419c8d0719aa17d40a6410980f6324485791330dde21ac8798834819332446a391b9012f162449d402799161d843af866f009a1d7435182e505ba09e4648805505f215fc01387770026025c1c580068163429c0d140978ec21d7c33882eb05ca260c31a809704662d84698409780aa0be4026857f005e0bbc1728ae5000e07341c38096804f15ac2b38559090643cc3cf90fd0862009c4fb8369101e0cfc3f2407b8caa324202ec6350b5e2bb42fc405580aa32442788c7b0192017403d810902ce308202ec4f1016231ec17782dd07460e745fd8c730082042c0b08c2103ca320c1f4863500b901ee0648c6f18f615ac2ac82ef05ba01ec0208c21080207941f481df152501ee27880c7019201ec01787630ec20bbc17281d10296196a03dcc6f09e202c463d802f0ad615842ac82ef05ca0b74021804707a22fec0e881350e1e30841d1807a82cf0fa40b3416182c215ac2ac8b80835b1bec07f419d8b060b3c3e7416589be04020a5c5610ebe1d742ac90e50e0212dc27280b10eee13c463d8cb112ce19fc33e90f880f706d44e2891500fa01ec0be4133817200e2084c161005e15ac2b083d114460f2a064c0b105ee058400340b38226026e05988270f59019e2c2885310f216c4574869080ab02c4017856b0ac2015408583cb013603243308066819331ec058805502161abc017809b05ee0584156409b8ad6158401780b100aa042c1e580c70e7a2d8404d8940818f1684033409b80aa2d842b58561005e02c408583cb0ec601343b085c3067217140bc86d50ab20bbc172809b039a025c27187772376341c1a38cf0812f1d8c3af809714ae29ac2f68a68813715ac2b0802f0162015408583cb0ec601343b085c3067231ec3af86dd018e1ddc0ce8cfd13fe026c03340c78dba15ac2b0802f0162015408583cb0ec601343b085c306721d7c8dd8d0700ce0c0c04dc6d90f86185c5b2409783561d8c3af90a90d690156017809700aa33b204bc0b1012e1ddc0638583005e026c63d85dd0ec61d843af856b0ac20324084881d1a8e0bf41ce866f0796019c21d83010f8618d45b286d70aed042606380f18c6a26fa064c0550162025c3bb80c70b06026c63d85dd0c9a1c2c67886ad0f9e2134429885b0b6219940bc822102b600bc3b0875f05de0b940e68cbb029629d2063c0b1012e1ddc0178d391a7a031c69d870b0e7a0092063c0b1012e1ddc69e802f1a7231ec2b585610f3e0f2c680839d0e7a019a04bcce700ab1b5401782e505ba03c425b86e100aa09e406380971a65031e02a8ca301620bdc0b0919e812f31ec017856b0ac20bbc17582e505ba0f4460783a30265015606380550b0a03c4058802f0ebe15ac2b082ef05ca1ddc65881f1012e0f440e8877100ce1b6452d4097818e01542c280b10eee32c40b08ccc80ab031c63d80f1096e1b74370809b0bba1b540b08109215e1f3c8598853034e01540b2809702f22dd4017871080ab03c4017856b0ac20f44058890103ce0bbc06282e503a206b40ae8a0b00aa0324066812480ab0b94017856b0ac20f4437086d505ba1b6413c802f0ec61d7c4978b1500aa07bc60a41e785ca1b8425b86d505ba09e4099410981e21b7463d85dd005e1d8c3af856b0ac20f2c08486af00ce1b643438b64821315ac2b0802f079603c425b86e118f61b540b0816502660674666810919510676017819c82cb02c417b816105ca0b7434640f1818e31ec36a81610ac2156407884e909c605940f38ccd0d5d079e07886d5016205840268c7b0bba031c2b0855909c613a43bb816503ce07c432890af22260dec1eb91950d6e0e5c50541f198f602c417b8161005e350c1d1919f1831079e0b08c7b005e16146a183a3237629dc60c4165805e02c43bb809b18f617740b08379102a433c42c865521ee16146a18303103a341c3858a7713b23062078c0c718f6177401787630ec21d7c2b5856102ca0f2c078837900ce2d745ad8b5f2226167437140f182ca31ec01780f1033b34cc1ce8cfc81e3031c0b086d518f6059435780f11306333431a802f1951059606380b118f600bc2b5856105de0b9417e819d072e07c448087770f5e09bc0e880c505e209ac21b845502ca04940f380c882cb17741d181650b0a3062178c2ef0ad602c40ce8397120209bc06282e5005e07440f8875f0ac2260c5058455024a03242f881e684df06740f886d502c21d7c3ae80f1130633340458b11161e17b40f3419d8daa058401782ef05ca0b7413781e7033a1ad435e82f103a10676017856b0ac20f4413780c718f6177436a816105ca0b7432a90f7033a0bc653b827a84df031c63d85dd0ec21d740158bad0b3a195487b41f1805e07c42d08d3283e307c40f3c0c7016231ec339827103ce177485784bb22661bb20f8cc7b02c20bbc17582e505ba0e8c0f88c0e82cb059485741f185de0bac17282dd14ee32820f3c6d505ca0b7413c819d9306167454a4165a26642cc0d385f30dd9031e0638165072e282c698845518b9059606381e7005e34e463d85dd0daa05842b0855906f2205442c8ca702ca138c3cf8d3b0e1627640f8416598f617740f38379194e207c3b5881b112202c406382fd04de0584017856b0ac20594381819d07a1)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xa9c3a2484f908e213c3344899808a0e4a033c6ad00cd21fe0d7898890df0e5c18387c30f0121b623e843890c7051c0a0886290d71ed4434d1390fd5219e17682db03c9218e0028003014521762508b4c8d27162439e869290af179402283bb072521462298436909315b42b182f905ea0f2a41ac1410286040c633482d8ca61b7a40ec0191485206e36185c2901f1b0c2e240a183ae02820bec3e903be05f2404c2550942465a34cc6990ea118ee3ac8255094218ec35f47218a061c82400c1af02a1120e29584828fe70cec58b47ed84c2032c25780ea8c5f077c2ed862e8fd3141c09147e78922147c2a847e58402031222fc4af08c9116622c845f018d1f8e1d983928fb317544cd47b3866a107c8ca47af8aea009a3d4c29304651e961c9841d07291e7e2f1871f0e091e6622a8a0a8c4f0d4c31347818bb615da3bbc4dd08710cc61da838e84ff15542ab919504fe0cc23b8c5e718b50d2e20e823b08720d2c21b476d888e46023b3c5cf108d1d8e16e852d07251d862c190af129225323afc59106a2171a3aec1890b8d1d062b6856307961c5a38dc1b702a11c5e0a3814300e11c4e0a38141001e028a388c147028200441fa80a28e1f1b0c338470d99ba0cf45ea47039426178486f47018e1a1faa37dc5690ab6165c2cc84888ddf1b0c2e446ed87ae028a371c34306762f7212dc25b02e9097e12f825702e91ade1a186ad060a1adc2d840a9838e0572053c0a7000202a2370c35b001a0cca0e9c037007a10b43cb41cf839e0b840e9448b8bb22b9a154c2f705f210841fd40b581ba0aa405a44878916155424346dd8a7a04d236dc4ab09460cd236cc5530abe100236bc1c5037e02c235ec1bd038602c224ac29709291ade3e188568cc701241fa8390861f0bdc1908663061a142418746b58b32004c1d49195094a0dba357c5930b8d1a7e2cb857e8d1b108c29684028d130eec0e380728d0f061c005859316f2056c0a7867f82ea0ae412b80248a83201418d433f80160cfc130815a867f00dc2a0833e8cfb141439b46738a5e1be43a64665896212b41874663821214cc18784a3018d19865058393061a12ac2968501083e031a085c52b0215196e31a85f88c730e7c58083068c4b1444092461d8a1a049230dc15d04be05620ccc19902b518661a183028753004c1d44617815e007a2fac42b0c8d17ce0c385f182b20a4c0ad45ef802646521e9c41d08010f3e1e9855f079d17b635186a9094e1b4a2dac5390e9d16be19e83028b531cec38345a18b322ae22cec4db087115be0c989e282171294085456b8a060f322b3c2bb0a6e04d22b0c2b5026915660c485930b9113c66358bcf09a3051c0a2800b030e00da25dc4652256119a209c27901fd10162c6831c87a30f44210864707f60ffc104853b01410f4621081fd0c8d0ea62cc8332873315e4309860f0717109c323438788aa282c8c08435086e0d8c295810a8697128c1a3c533018d0ca626d839286470e741bb4319856a14c407d813086030a6409042f38092179c1c942f18d3a312a177c4a70da10bae251871285cb14d415e869f0e990b761d98b96859f0b3c2bf85b50c8d0b3e3008644855b136c21b426f878e0c3211dc5030a1210da11cc07500e2080406141f188a207be06b80d104c244fa0f6c191048205d2012c0251821079e0128bca834700945824167804a2db20b0c025192d053601284d082970094566410b804a1c6a084c025075103c601289d2819300943f940c7804a15ba058c02505e5015611d82df0471009602a80250bce26f204ec6fd0dfe138413b408b934e0c6a03dc39707ae0e42026c4b7109500be2c18740805716242024025804a13c2013c76702a9009602a82f9009a15fc64880270dc212dc2e8807b00aa0b9416e80250e161b6401585a1018e18d42f7837f005e09e448481ed0346186c853402f809a1d8c3b0875f19de33ac33786710b8610ec11083390612336c8e487e71975009664880270dc21d8c3af82e505ba0094017802501160324433408b81163244012873d004e1b8425b85d100f6015402687630ebe159c2ac82ef05ba027406480b10e2e2e740f28489090a012400783f5066610dc4bf838f0c4a0422064cc91004e1b8402687630ec21d7c3ae82e505ba1a8c13c8a85162a057c31a85c51905027601384b7013902c664880250e7a174403d86350c3220245b085f501610276236843918fd022e6488025004e1b843b1875f05ca0b74017c62104f22c52013cc91009a1d8c3b0875d05ca0b7413c80270e16009404e88670d421a8c017808b0192160c30e861919d627bc43140c99922174403d80550aee201c064898309ba339a064c46d004a01343b187610c6a188430f8ceb0b8a170c19c831919be057c19085a8813b324401382e505ba09e4138802f8e1600943b1875f162a1864425402785ca0b7413c8c91009a1d843ae80270d420324017809d04e203c443590f318c5042619c843b072e0c2444c8d0681e3015417c804d0eba031c58883830afd027639e80c700aa0be4026875d0afe0e0c1388b10805f324402a82f9005e01343ae82ef05ca219c678802b004a031c07885ef0fce15fc0e6838314d9009e1728c91005e01343b187610ebe0bbc1758027019219bc338843b044204244338cf1018e03c467587e70b86236c0e682331436) (ReplayFast.packedGroup 6 0x179c4c6433f85ce0cfa55ac75715692d962cb8b6486b316441ac47638bca1d8a099c00902652b4e0258ad29563012c55849838b22260a5ccc0b918192e5e08a80fe9727178c4794b8d83fe0a6c0e84b858aaa13925c1c28d04ed2e0638f86fc942b160c50a4b7d86b617225bdc5930dc2260c1ad81930a662dec2e44b7785f2164c57f49e58b26064c4f249cb85ee272a5bac0030cfd17be02483f5002217ba0c0c2f90301283e1fa8a0e96e31c7c8b04951a2f6254418d487f8bb621fa585c5e716152db638f860e95a7179c5694ab18bce2ac25b4c58920c52d9612181e302ed2d8e2e482070c8919fe2c9867e96c31b0c3374b5f8bca19125aecb5d20ca17848134b5d8bbe17748114b5b9e9e177c7bc4b598b163a72401cb090e3e200a5abc71f0c192d560e3912a969b108c5a5c20501852c5e2f28b1687331c7c3cf86ff07321e3e16c878e969310b41b74b438bc217747ae4b0b8e3e2c2a5a0c58914292cfe1618750961719dc33889a716151a4e2c485d70d252ce60d5861096131c7c584879e966f1c7c33b4b318bb640c2597c5db20592cb62728834964b16247ca4b238bae366a590c5db0bae40f258fcb1f2052177481e4b1f8bbe178483c4b1d8bae40ca58dc393106a0edc0634b198bb2175c7eb4b1787da0fcc06383b709960e4a58ac39f035e1c0a2d8c2210b6219d22dac5950b692c4e1cf8dec9623175c2ec8f84961712b423345ef866617bc8ca4967844a259a2fdc2210bf517de42c85f680bb173c02e4693909a21f4349494d89a22c2a331c6c30ce917be2f783f5129a198a08dc11b04712c3e1aa8644961b203c1224b0b8be605ac0c3814f02ea056c0fc82b904be02c233fcb790312056c33f81588d4f097c01245b58d4e1a842da919496131bf4583c2b70ea12c1633b866f1603098c1774aff8bce15fa57dc6531df92be60d5912a94f7175453d4af7851608da57ad12f0bf12bce2e7917a87930f041e44af18bc22bb65768a8e95832b041914aef873a174c4c74aed873a263a415c7b110552ba655e815487f30fe41f880c695cf1f044c7c7c321ba263c1814ae589c2215a56ec5d907d2160c8734ad98bb2160c2bb4ad389c20e4a015c5d7005529ee0d88a7a959f160c7e64acd817201c23f7c7ef025116d615e85b486b30d6423b8334958712dc2194abf903e122a438c58710e12af63c187c0956f06d455c489d836e470a438cab7108d1f268da889c82ff05fc3e48870957317540d34ab7a19e1f5a559c64f0caa425a558c4e107292a7e19e8a9e8bf71c242fd4a8f83622a3a557c789010d16c635585b09557173c7834aa782ee09640b94aa1815a021254fcc2d0b5d2a6e0b9817704b2067a32fc17b0cbd2a6619e831a952b00e4549cc23006d2a462c38af8950f154c2af83fa95032a0401b4a858b9e176c81b4a83867a2782540c0e501ce12cc01d43c98792031a53ac52d16a929c6236853894db0ce41eb83a894d70ce423680fc94cb04540684a6380de2b4c03a4a618526073252dc2630da529662ec8b1c94af0984254913e94a71fd4480497b92f6292675285df1d05290e0a1814700dd26f619d89bc93ff0a5414989ff05c20a5414980c300dd289e251846a942f162c423485582f2054a2fdc1550bf621543df4a158bb620620ecc2d905ce06340ec4a0d879608e2351c2c10d4527fe03a842900dd0ee615880b086030ebc1dc4073860201ca4fcc78f0dfd27de88781d7155e054a4f9c5cf073a2e321a3c3950f4a0d1a4f8c2b302ed27be021810493cb002c0ba49df801633324edc5cf0aed27660a28143019d274e21a84390a0211aa4e6c47306b203f24e2c7ff060d27062828730937f07240e080b0937b0cf46af49b9867203f24dbce4d0bc2391a494c46d125126d619e8304935f119425780ce934f14042848392933717841bd4995899e12221a5c34b0725264e21b852b0911263626d832906970d2c1ca4987895a10d24c1c00d06b60cd232fc1530cbe16c24c0c5d317cd25fe18a90e692f717742f08e8a92df174c1ce892c92d3161c19d86b092cf09c44ab495997b610d24abc1b122161f621dcc3b9018d253608583949297252c2ef85d51d69252e74585d11d0d251689f914109520cba033c64b00cd217609e885c8ec3173c3b041dd8bae0772443c75b110d202609e88088fe7161c3f9402f8b9e00ba167c1fd059d06762e7819c8367174c0d949418ba62c2a0b3c04302cd0d2609e83488c7704f431d47e788161f9a19fc187067d198633083909277192c56e492f8ba6380a09bc5d3026d249e2e989d881f31d6407c476387661d8a191c5d3064524562c58b2c9023162c59b426784ce2042420c4a11081206e2c7881a901f163c40747e38bca1f8a484c46323011db61b0876c866301141984689808a1a22175c52b05d507b62c781ec8653179c19448438bc20dda388c2fb108500a60a28028851313fc14445ef80921c4229cc5990bdd0aa629c82a88dc3164437046dd85861b7207ec59901f91a1e26886868ccb0bd433242f1894e0bc2339c2b70ce524061a1830491e70bdc56748f1883e0c32349c6510d251afe24e85a30d7d23be2828734902312b440840cb84c2032c11b48ed838e056246dce9b07c23a7a464c55b05b6163c3a8484184aa1afa3cec8410f39226e374889a910f106c4438a1e9137)) (q (ReplayFast.packedGroup 6 0x33d22e5c2e905da0b6c12285cb03ca16822e5c2db05da079416d82e9048a0274268860518ea172c60f469b87fa3492302c1890b2605c22e5cbcf07fa32022dbc5e103490ff62b4855b0ada0c4c1a083fd06da05a2273c047008206b40e644138dc633fc1a08bd880cb0b8c17680650c0a074213dc1cd04f60caa0e6c55b05c6158c16d81cc87bf0b8c17681d100861d02195c55b05c6158c16d827909c620d217ec55b05c6158c16d82fc84f705040a182e305b6059420941cd84f613a441a41ada2a207420cfc57f0002156c0a0814305c6158c17685e303a2059c0d684e4813b06ac0a3814305c60bb40e681cb013a00e417a826f00e2010c19585e30afe067c0b6438587d231e20b6c5690ada23cc0b6419f828e050c038804105ea010c19585e30afe09bc19c856905d215b4176835306ca165c368864718121c7c652855b0ada0ff44338c1f033e0fac2358d0a833f165c2c0819f0636337468c8d1d03be1ab454e419f900a42cc0cf8ce106f7176c46b419f900a444c2ec837b096e059a01cc385013a0bb417181cb039a15a40a381430ada05140388001000a010c020832b0bc615fc1ef819f007216641b4419f90ce15a42ad82e90ada0bb40cf836f0b321b8c1fe8169184a2f246198c3b185e05ec1f08a0287bf0bb417181cb013a051c0a18071000a073402183df065511ae1f083e9185d0f7e2c9915080cf019c3e74385813a0bb417181cb0e2e010c64a432b8ab6158c274879a813b027417682e3039607341e382e902860b8c0a28cfb18a22764068845704690bf613b8b2c82db164c1b6409d813a0e0c2b1856d05fa0f3417c82e305b6001c60683851869027642482ed05c60e0c0e886050ac615b417e83cd013a003c009832b0dc60bf42b4856d06de0be42bf800f02da05a460f432b8ab615b42014169828e0504570409d8706158c2b682fd079a0b8c17681d10c0a182c304884902d20be40e5832b02ae0bf42b1856d079a0be42bf89d90ac615b417e83cd119211ac17182db013a0f7a235c5690ac60bf4235432b8ad20ba42b6857f0b22163c1b585ca82d30be417682e30396074417e85690ada05a42db84e706d60cac2bf45b78002055c4ec85b716160f7a2dbc9fd0b6e19c2273c81b05b6156c3a880010282050c171815b04621bec2ad82e305b6200c37f8ab104ed05a600082f905da0b8c0e581d105fa15a40a081430ac60b6c0b4815b0462139c233869b09b6059461a469b800205040a182e305b61bea273c23105d20b8c27383df13fa303c21a869b05dd139e17c856905d20b8c16d91510cde1b4434a809c87bf00042b4855b0282050c171856d0ac60b6c13c8b1b01fe139a0b4c56905d2158c0ab81690d3e27644fe86d107bd21261c188488df709e407f8c4c88d711ac37d843690170be4405484985da0b8c26881ca8f3720d42b4855b02820b8c2b682db18811bee26e8c4c8707019417e86fb038e1d040c088670df601940e38849229a1bec03282fd038e1d041c1879a8c531b8c176856d0c920bf42b4836b152a18a43dc8c3b07d63442371c6e317ca0cf468843838ad2156c0a082e30ada0b6c1c185e718851e6e2b686fb038e2fac2b682fd0ad213441b588490ab60b6c201857f0b26165c3a88a950c5230ec5f28d1107d60cf43cd46298ada0bf42b4836b0dc618d43dc8a8d0c522d1a570c9c90f362494040890a8f37051c0a0879a952b15b42ad840305fa15a41b58c3f17d2345419e83eb0f711bee37d82e305da07341dd8c788df70bf40d583970ada158c1b883cb079a071c30280650e3a1bec61e870d8ab6051c0a0856d001e0fec05146fb8e3a1bec2bd8003152a0dc42ad856d05da0b6c1fd871303ca05cc0bc815115c21f043df870d21ba42cc2f08a13034e12dc13588348df71c741b8855b0ada15fc1fd87130df6311461b4c4798da05f460f4c45887210d425b843b0bb2435261bcce502fa30da0b3c5690ab60504171856d05b620d40b38276988720d4620c16704f530f665c817d18492a560a38145152930d613b88349863116c23080c6901700244054c2d8a1211a2611c33b23b1261e25b811085df1b4417789869843178c6304c1b831607844f14c1994160da260bc205018930560ab86769827128c28580c698230a5c39a4c0f8cde08da606c2f923c5302e1b984ef107620cc2604c098af21832601c2f90afa0bd430786130a22109c1e64ae38402072a079c0f3000d1b0657186c0980309142cb8172841310bc1044195832a0562593c1ff164d2ffe286846897f716644a64bf1852a04921dcc25707712fbe38f85e30f3e1bfc297850109c91d9e2c48766978f16442bf49a7934e2f1a5f6c42115752fae3048c8c97cf1e445124be38a7a04c2104c2090181042e085843497bb0ae40fe80b097b719dc33784b104c61b425ebc6110c1a2f2e14d850b0e690d2e2bc834a978f128c1a34bc18a02128c29580c6977f45742e3410b82164602565cacb0ce92eee1cf8378976b10ac306425d84ae09743384bb184f20ad4080410b9416042c21b4b8786aa2e1c2e14bad81fe14c40824bab876a0c325d3c53b08052e96118815a973f045453146b78b0a1ada0eec58903b92c5e0258b1683b3164c0ec49dd8b0e2772443c13f110d0b3e21582ce965f17645974b1986e22c6257fc2f915fd2536005894c931b) (ReplayFast.packedGroup 6 0x11bc0db81af1f6d11be6fe81b11be90d2628c8409181508f670480f98362384206cc48d0aca03e411e801501b229a436b875b01860314027887b0a46147c4e3809514bd036600a848d0aca04f428b80d910e6154402787b1018a043c40e891081b300542b280d90eb629bc52784ad003a006406989e9123a313c4f78c16847b123409e823d0a2e0d242a882cd0a950d263d891b5021e03741268a2a847b123451b824d0a9503e6246813d0eb2095407c80dd047a151c444883d0a2e293453485a30d7e11bc1a440f98eb21aac236848d0aca005407c804f10f621cc291851f138e1b5c52f8095018503e600a80c50d4e1af436b84f30a2e03e45288019123d1b5e526801912351af635e8a4f0836244a35ec019082e2472353ca4b0032246234dc2e105ce08da072c26101c919fe22a810a89f714b4280844707f2031c07884fa831f161c611418b8316063c05841a38a660c3420e81a28ccf10d453a84388cc30bec8a846398bce17ba314c58b13b5172e14580b0807300e4353456d807230c22b1c0391825156e01c8bdc89e300e44d3434780720d1a085c03902150d2e01c834a89cf00e45e043b980720ee2268c03916e90f2601c83c888d700e433f445980722c5a1fcc03907f1104e01c898c860300e418043fd807226fa1f3c03908b10f7e01c86bc87bb00e436b430f80720c3a1c3c039070d0e1601c8660804b00e401241e78072079a0d1c0390345058601c8160829b00e40a6414b8072052a084c039021103c601c80f0870700e44cc40c980720322063c039018d02c601c80b086570d341d5830c85d30ecc50542e3840617d216dc06b0fc90abe4a490b307d6077c2ed862f034a18cc59c41cd80921d8a0d6c5750c71051e0aa8abd1589051617a869e8287178c34f41418b9e2cba07bc3b30bca1832050c47d0a7102360d58b7080cb17840464057873e284a028c155221e2d0201cc03900a232242098453028900e60328c7900ae0e5c0a3814318e20e7c1ce8bf9190a01dc0e3803880af015c63c806589ce319a02bc05706e201940a3814322ea319a02bc057035a311a02bc1ad06e2156c2b680a10002015a050cc6d028e050407b8835096e284c40f876b18ce16dc02380a081ef051c0a082e305b609ac13b80f7008e1bb20d6cbf918da0dc40328051191206bc635912b189105162318c5880a301445fc81450086319a0a2c14702860734521832b18e1015e00883fb0e2501460288c1f18ce0abc25b804707be195c174814102860b8c0a2823718fa03441fe81ad02ca10ec63c8c7108d6323a028c4d1070a015c028804f07be08840a381430ada158c0a280d10c9e31f46338455070631c463c83cd07ce0f741cf890511f20c1c3fd885b0cd2199c27f80f889a310ec2788385989a316402b83830709015e1ef865705d20b8c11b805718cd11ae1cf85dd21a9015e27384130876014403c806508d620548678057060e134463840578ab615b402b446b98f201942ad856d08d6015e20080568827050c0a284128ad3207c42144f182860514068441381a23122028c143028a104c0688c6700a2139e1c18c7c80a3104c02884d188aa31f2028cc790876013c2b6856318e20f341cf83070ff242cc8898141028611ac03e807f130a01442db8c6c88d7210c636441387be195c17482e3046d0e0e0a0814307050ff626e82ae87bf2764624438389ba012c080432b8ede019217ec5cf12a10bb62e98894855f05040a1871684f727ac486801912a5094e0d787ae839b051c0a18a43070601c20d6c143028a1154068419f87660c320b4c59314cd059e1a8918082c7161452e409d8c961b7a02bc1470286245c02b890680cb06b40b18597013a13442ad814702860b8c2b682ed05b60fec0e681e500ca000400181670312181413d819f22a2074432280710b8a1d7434e8a1b0869059e17682db0ab615b40d683fb039a079404e84d1035615a41b6816702d20abc209830d072e05f45f0869b1a15059e2b4809d09a215b40d6836d0ab60fec0e68147028630cc5e48c3b136e30bc129858708d60d040e3877f126626740298bf280cb0bb416d855b0ada06b41fd81cd03ca058c2cb809d09a215a45bc836d0c8e0bf42bf816704f61d3c032830d082605a4619846b0f710bf62b682ed0c8e15a41b682f508262334463862311a5059e04e84d102c6165c0d6855b0ada0fec0e682ed05b607945bc8167000d0abe17682db0ab615b40d683fb039a079404e84d117aa33741fe8ce884a715b417686470ad20db42ad83fb18662f2461d8c3f185e0d0415741678ad215b41b682ed05b6079417180050afe454403281d1061a059c20986f702d218a461541cd82c6165c0a3814105c60bb400780a310c6139a0d6c55b0ada058c17e847d0a72100412981ad03990bf60b1801305ee165c17182ed06560bf48a881d114ee0f7a129c0130ab615b4663840082c7172c0b181cd04a605b60078cc682c7094c17d85cb013a13440a4855b028e0504171856d05da0b6c3868047008206b413b81d122a2178c1fd87510b2605b437f80a70c16058c186841309e22fe46388741073e31e2386c5cb035a1c32129c5cb001e0bf402382530e191d060a381451402256c00b8930835b003c17182ed05ee166486181ac8e2f011c08046fb83be00aa371c3e903be220a209c4130dc6))) (q (q (ReplayFast.packedGroup 6 0x2202062c255027620f442e887b0a8e07dc02780dd121e005406243158a421a0441288a511121d1435d86d50cae1cc2152c29b052e00c4516812b1472105c01a850b0ac6031c51a84af0a421a0431d895481b30a6c14b8031145a04ac51c8417006a0a744c5829104fa0b842b18a35095e03644aa41b98a0a1bcc3a6881b0e6104ae01a829b052e04ac51f82e105aa1d3c393864482570a6c14b82e102561024517412b806a0a94063812b05360a5c18a8a3b006228b414e898b04fa0e5c0dc85290a4a14844e18a31146a158c2548a3312aa034c17f809514521a0c1858f08812b159c04a890f003221820dcc1b905360a5c01a831514760a9406382e10c8a191c2f5859b05360a4414b8a2b0dca1b9c36a829d131604ec01a80ed006228b424e8411107e208c41e880d05c209f401983970e7a18ec1b98955146a12bc51982ff068a0e9c18b897e83730a7414d8297131604ec01a80ed006228b418a8a3b093a104441c889f072e0a94063829114560a9c17087450d0228d4322856309521c9c51980d306160bfc7854033882204ec37483490a362124518855100f21ec40dc80330226270c0298095121d0a96170872f0c8904ae095858f05360a5c45f82e105490dce14d8297006228b45178411006a0a742b184a914660c2c4aa80d305fe18ec39f8f0a862b0b8432382e105360a5c45f85b3054b15fc2fe864483ab1b2c06340ed852e0a6c45f82d50eb61d543ac8a39147e28ec076812b0b661b1c3a686f10afd04ae170864681db0b5403ec0c70e521d3a01ac29b052e00c4516829d13160a44515827d05c2154c2aa8035145e03b403e875b0eaa28e451f853d070614bc5188a3702060dcc64e8b5f071903b62aa855305360a5c16f8497093a124424f8a33147628d44aa866b10e61b4c23d913f1352119203ec4110a2a04ec424855100f206e401989c30a6214f429d8a37147e28c43748c0a806b0a5c14d829114560a744c58515006228b409d827d05c200d4487807d13860a9407688a7025607542a88417081d075614b829b05220a742aa8553145a0b843ad87550eb228e451f8a3b0c0e0e0c29785350c9228c40818a350b660c541978c988257155428a829b05220a5c51582df092e12742488a33147628d4439852b0a6a19ec51b8a3f0dd21d12076c27d05c21ec40dc81130066013c03c80c080fb04ec29e853b0a6e28fc5188a350eaa1f9c3d887ea806b0a5c14d8291053a262c0188a2d04fa1fac20c8a2b1316155428a855302761e9c3d8812b106207544e1807d14620e0c2998a3f146a1d54248855080630a7414d829713160a4413e8031006a1fac51580c70a2a1e9c07688310256075442d89c283ab1454298853d0a7628dc51f84c1146104ae3d3883101da28ac28a8033138614c429e8a37147e1ba425f4035852e0a6c2598955096228ec12a84a5146a0a744c5827d006a1faa075c5bf0be900d63d5854703a900ce152812a80630a7414d829713160a4416f827d05c20b542a9855d0a1e1ca428585050fd61eac3d68547104e00d4019803101ae03aa019c98b1466255401980c50186010403a4033802a00cc06f89e6806b262c5178a2b146e01dc4878053082a00d40698ddd0dd2049e3a78a3e806b450400a8035016e07cc4f3409985360a5c431809914620a4451582a5053a262c45f82e109d6151427c84fd09e628cc5178a370a5a031c25784ab12aa28b412a81270f6e151c06e80150032243c06280c300be2902431c29b052e0a744c582d50aae218c27e84f3145e28dc213841d147228c430f8a3f10cf1bcc3a7486385360a4414b829d131609f44358862905f1d6409d827d146612643dac8691075026614d8291052e28ac152829d13161d6409d827d05c2026451a882f0f6a1e9c89c80ed106204ac03c807d121e030c00a886714661264430883b12aa102c0188a2c90cf0a6c14882971456139c2b18a370a6a28fc260c6e907d21302417c2970536026451a829d131613e444184a314651ed614b829b053a262c13e87ea88e3187c207ca390813181c322409985360a4414b8a2b054a0a744c58759027609f41708493024e1ed407681b9227211c408987e71072013c516840f081a10244878a39145e031443386070a1e0262238c29705360a744c5829114560a9409387b7105e124c16a84f909e628cc51b88830aaa12ac516831508e219ec3408a3f0de61d32441c29b052e0a744c584f3146e13ac063829b052e14ac2978a35147e124c14d8291052e0a744c5875902760b8430f8a390c8a181c51784fd081220e4076886290e719ac36748678a1e181c65b8b6b07a9218e515885b854a049a424c411107644e4089804f00a6030448748378272103c03e85270f8d20d613484b5227d20762848425018d1c0621482da85330104503829900e1148e291870090071a5c63447fd836206bc70e47fb88f610e23f2c28b056602c201cc0130b3205cc31b815b02b20ae401c47b994ae03423cdc2dd0fc603c40cf477f888e031a192c3250ebb107c1b6410b88a6042a3a0c41f018d1c6617386468e2f3d241128f9c8e270c547e5470d8ada460237bc11120811bb610881a68dbf11e406346d78ffa0552360c2711de11af677681b51ba1132626483928cbb0894770424f849e20dc32e86c08d4f069c3e590ff1605152e4cb871888df) (ReplayFast.packedGroup 6 0x149c51f8a35146e270c37988030ace1d3451d8a290cf6092435f409584fa0a7414d82971316006451984f900620b543f587ad10461eac4148077006610842138a31145e149428c805305fe28fc51b8337088a1bcc2f58657138101f616a827d053a0a5c14d8031003201dc2ab898b00f201f401a8a3080fb10742108a2f1472014c04d812880ef262c0198a3309f2101c09d807714721d6c3da4077815a262c51984f9080e10ac2138a2d145e01dc17f805310f60c2c60240339466125c24c848f145a28ec51a841f0856200c518809914710066018829d05360a5c4c5813b052228ac13e8019147210ac2178427145a243c51780330a9a12742488a3b146a19ac17882671452279c15081f3048e1fba019c29d05360a5c4c58031003228e42138a2f09fa1084518842f121e155c203813b04fa0b5409487ad0f62209c0198551006b149428c8095147d00ce14e829b052e262c01880191472109c517842f121e014c2158a2d080e1d641688a3b016e19ac133801b13cd0066018829d05360a5c4c5813b052228ac3ad8033146e13cc00c8425083a28b45188035146a1f9c3d8810e806b0a6c14b8033146e0a44515829d1316043c14d8297006628dc0188019083a28c428c8425145a0a744c584f30eb61594203813b052228ac16f82d50f4e44e444f883b093a28ec43988030cf6226c51f401985360a5c14e898b006628dc2798031080e09f416a8a2f006a145c28c851d146a28c44e18423083e243c516805303ee044c05987ad00f2209c31e80b70032255201ac29b052e0a44515829d131600cc51b875b006215942ab840705be0b5401a8a3b10c6270c279813b117e043c89c883b093a124c2508a2d146a255444b863d0702001a01ac29b052e28bc01a8a3f052228ac14e898b006628dc279875b00621594203855f02760b7c16a866b10061b4c51a810f227220ec2488a2d06ba10e4232403585360a4414b8a2b053a262c0198a370062159416f82a70dd2146c01a8a3b10e619ec3a288a32272043a01ac29b05220a5c515829d13161d6c01882df04fa0b5428d86e9054e03143a2867b0d06091451440338eb600c42b2855f053a0a6c14b898b006628ec01a86d50e4e1c8c3798a3f013e28bc27e807d146a10c423280d30a4a23c451840d385360a4414b8a2b054e00c414e898b04fa03143a2867b05d5031627e84070276228c4529139104a04a424e890f085a28b204fc41d018900d614d8297006200d420e8a310aae0b543a780998c3e28fa01ac29b052e00cc01885570abe0a744c582d5145e13f401a80990862138c3a78a3f08620a6c14b80310aca155c04f848107da031204fc29b052e027c1c480c58c3e28c204fc29b052e22fc34f40998e5a0a6c14b8a3b0062155c16a8a35024e01f6249875b0062101c2af829d05360a5c4c5813b052228ac15383150b46187c516841f146100d614d8297006618cc01885570abe0b8416a8731006a1d3451f86110bca138c2188a350a42218c4e1861f0c4228c4510809f03c900d63198bd70aae157c2bc85e50e9e138c21886a0806718cc01885650aae157c14b829b117e0b7c16a866b10e61b4c2c780330e6200d430885e50e9e138c51f84310d52187c3108a311442107c0af85c6806b180c2bf403385be00c42b288730cd61b4c14d8297117e1bd40864031852e0a6c14e898b05c200c427584f909fa13cc5198a2f146e00cc51f8035147612b4063852d08e228c201ac29b05220a5c0198a3f053a262c01884f3146e13e451984e709fa28bc2a4853f09d609f417082d50132270c29880c7095612bc4aa840f145a28d43408a2b054e168c40481f703d6243c510809303c900ce14d8297053a262c01884f3146e0b54297886680630a6c14b82d5006a00cc51f807d05360a5c2468033147e00c4516812b1472105c01a80ed053a262c09d82d5018a20e4418874f05360a5c36a86f3097e28da062c29b052e00cc51f8035053a0a4416a874f0ea21bcc51b85170a32147451a8a31138611dc1fd840302620124082409590ce28da019c29b052e04ac51c8035006228b401980c7012a12b451d85a30549025601a8033018e031414d8297006228b40958a39082e03b414e898b04fa036451d85a3012a1c9c4178521146a12a4069873f1e45031614d8297006228b40958a39082e00d4076829d131609f416a80c50e4e1cbc3a780c7147e46b406cc48d02760372062c29b052e00c4516812b1472105c01a80ed053a262c09d827d018a28ec06c8a3f0066031c24680dd894e28d429087b4806700d4076829b052e00c4516829d13160a44515827d05c2143c2858505145e28cc51b84970065036616a874f0ea21ca436380c6818b166c14d8297006228b40958a39082e00d4076829d131604ec13e82d5093a025451f81b90e9e1d4451b87290de219ec2c780c714ce036406283d5009e044c3d5913922e220ec420851712aa12a451a40c5946e0b543a786d50ea2127409d8a2f069228c44178a370a2e147451a89c308ee04d417983fa812b0a6c14b8031145a127401a80ed053a262c1488a2b04fa0b8404a80c70a1e14145178033146d025614d8297054a28cc1488a2b054e00c4516849d025628e420b803501da0a744c5813b04fa0b842ae8315146a12a44aa80c50a4a14a451889c3012a28a4341884110d2)) (q (ReplayFast.packedGroup 6 0x13c64578ab511a91346001857b056227c2264c005175910463a387190da1081e103864684d312d413486d08063104427a8030898338940d88e068433143c3018736841f083c10c87ae89671bd433744a98bce0e32098c131102d12961d580c68113179c1698bab221a107c04444a18e5a19ba24fc5e317010f5602584cf0aae154c388838f0bca0f5224ec58d0e8507360e6804907ce0fbc16e40cf822a033a24cc3a5036e29fc1834405860a475420244818092104a23dc439086e11de23c844d018d0b2632582c91275097e12f80b088e315cc8ec4249978a0924569445b883e10b405144458c52162c1f583d888830f844f68810886314dc2b0442f89a61fea211cd89073a3632030d12b0462115c03080d6882f003c5b244158a5613a215dc2b1057603fa15fc7e5057e03fa207c597030a09040b8440980822e5202fc19300bd101e2ca847d077310e421a83a7a32a1ecc29685010db6031a1c9c5890ca228421c4c28b07710e0e296841d018d0e0625886ce86ef16442e48b0f0b890dce1a8859108fa0cbc0b384fb08710d96268915486130bdc5e34099808a104a044c5e707ce0c2426a839280bf164c4f1800b05ea0d944d4803b08520a14044805f01310c961f1831a85470a8c59d8351061f14cc187424989ba0ed41d583b10096115422380c704920a3e29b87768493041c080828f0c49022e2c5837b07d6022a10dc3a50b5d085e2c2864b0d5a1dca0f9c1af0b6d05fe1f485d9073e0dda094c5990c6d0176329864f212901362c18f310b363b2410b8f7104363d140bf8d7b068207cc7b1812904923dec026839707663e2402e8f8f15620f5c18d88070c5101762e88847108a216402e404d9e623b241248f7b181a012c0f98f6302fe160c2cd830d14160e14569846308b63d4c2f28f8f1f160c941388f89009a0e3a124c59b1e623b2410b821b1e8a05fc0f98f6302523dc46bd824786820922094c1290462118c4848a0b159610941b641f3842e3dc412389dd03e60f847bd41f3848e085c7b88f3103e63e3c32a88710bbe3d4a123cec904363d1410b8f711e620e5c123912b02ba18b46f4839f074a3dec7c481f30bca184c608850500960e4a123c21b1e8a085c7b885831e6206ac1238f7b03e63e3c32a8f5304e2177c2dc4247873e0e746f481c71f1105fe764821b1e8a3cc41238e4f008e002440580071ef60bd47b1817f072e0e7c1ce8de91f12071c316417f84363d1476482471c9e202c7bd82171ee23cc40238009000e0bd47b18f530bc205fc43887f9043a193c8598f8b15f2069a1a4c3e113b9091e10b8f7107d63b2410b8f710b063cc412385ad06720cec7b1830d12120e5c0948f530f263dec025834585ea0a12123c21b1e8a091c0d5814e848f2014859837b1ea5086e7a982171ee23cc412383450bbe086c7c742478caa091c7c74345842e3dc476485831e6220643b583450dda26221a2c1ab036206bc7c48de90c5a0e5c1e388711ec5091e10b8f711d923cc410e82150ca6193c4ab87af1f1a3e2c7c481ab035e165c2f18b711bd2299c57f8397008604540378f631ef6277412383e31af602e4727421b8baa17847c48f7b15a607cc1d98f62842f160c1a485a103ae3d4c1a282170436248a1a4c23f1ea60d162ed80131e620bdc8cf8de90b32160c1a483450caa23cc7c785e30bce3e247bd83a3036a18d457a81a686933cc48cf8de90b06087410887cf10fe1e1c7a2894d181a466c6bd8f7b1c9e02bc1f481df01090d1640c85b90fc206ac0d7821f1e8a08840ae4337873e2a22187c30d230210742b64123875203f420e830e80c71fc428882f5000e0574031829502450c5e32a8752862b179c47942ff8ca6193c7f342f385e60cec5c542f395be3f32175c03d006e10b41b442e589b644da168c5db1e510b36329864f1f390b2e1ce8b12854b04042b081048543045444589df0f710a7621d8bc484b309642bb4291835e204a13ec3e30ed1099e32a864f213903b63e180ec84b3201c3e1831d08da334c182423585c20b9c11a42558ba60e74438424987c22b6440385ac848f0d0c0bd893c83e72ac456983d7072e277203dc8070f860c6c03d830283d73ff4112906a8373077c85a417f8fae0c0c7b88343139635ea0afc0bd00e104ee2638bc2826342e4408412b87c2439a094c6550c9e3da47cf8f8b024f11545e2411f9f0611f47b7411388ae2f12087c577219e03b686e898081d7047c06840dd86620ed41eb8bb70635036621c84f1086d034e1618be2818b081c12c80b0816f081c2de86468167179c26440ad894a0c843ae409f82fe287a04dc565094e03f4201409983f6030204ac2fb05ea26bc06b407d8aea15cc56d407785960b3416880b480a7115c21a4035827613fc35c82888067081c0754031892e0bfc8b2401985360a5c0188053121e0064519842f14721d6c16a827d053a262c01984f9080e04ec3da829b052e00c4029890f084628c42ab82d50069014e00c8031052e0a6c14e898b052228ac13e82d500ee150c03e8a2d084a107c2158a2f146228e402985250a3e14640fb8a3f146a28dc379880305ca28ec5148249054221d203ec2d504fa0a7414b829b0062006403b898b006628cc27c807d0fd61eac8b88829012a28e404c8a31083a28bc17f8440813300c42ab829705360b54292851f0a32) (q (ReplayFast.packedGroup 6 0x19bc131803d000a0bec17c82930bc600c415a80b1040618345f180b680631c7c59b866f04c600f400282930bc6013c051860d040602c415b871f0cde195c10380308147098c051915d05f6000c17a82f90af604e424f802502e504e628184e50aae0f32051c293038e08ca027c03b0e3e2cdc337803d000a0bec17b857b0526195c1188277229e0b6415b81cb093e013c3f883c101a2028c3548268809f0bec17b8031094e120a01dc71f166e19bc131803d052600ec10180b109a2013a062c83b0f421c52018c8bb11b2239c47188d111d204e42948030809f2cdc01e82930076080c38f866f04c603240e5804f01620a7c2dd863f0c121b2c5b082fb05ee178c2f586570daa1c1437f852f05521dd459f80fb09d6141c27880c51176236447388e311be04e429380318eae00c2062c4f10922075445581390189075655a88cb117a0a0429140f5827e124427940c98bc60d9201dc71f166e19bc131803d05ea0be42bd85e30c1a00ec60a83dd11da171c21283cd0a061c8415b849e80771c7c2f1860d0cde1b2c5b082f505f215ec01e8b3704c600ec06485c706ce03d41fe83cd0aa6140c58440f58e3e19bc2f1860d05f60bdc59b8263007a1b2c01d857b0192171c1b380a3000a1fc42cd82930bd6195c16c81cb009e01ac1e485150b461d2c29686ff056603d455a88e511d6239c454848f03a90326002803d0e3e178c30687f10cde1b2c2cd8b3704c617ac32b85c1019207fc8ae804f00d60f2428a85a30e9614b437f82b309e203d455a88e511d622a424b81d589f2221a07ac8b7115a188c458403b8bc618342bd803b0b8e03248ae83c909a21d2c37f403b85ea0bdc212836a800b0bd417c8b37007a0a4c38f866f04c6178c0ea860d01ea07ec158800500760a1c5b083fd19a20f32158c2930192055c14340258582009201dc71f0cde2cdc131803d0526178c0ea860d01ea07ec00282f705ea082400182f9050e0ff41e6851115c600ea002c005174a0f744768625056e0b0c07f4287800a0b6415b82c3039601b407f41fb85ea0be42f1871f0dfe127c13a850307fa0f3207ac71f0bc619bc59b8263007a0a4c0ea860d000610a41e0842503f61bfc24f827501ea45741ee803b8f52034401d883483f7178c3068425078215942bd826303f6032401280030af605ca0fdc2630e922efc36841d58bc61c7c101814b01621c1437f874b0e92133407d85650c7e1b4207dc1d50c8d031645988b9116a22bc458875709ee1c5428f840b0d7102de2f1871f0dfe127c281853101f6139201ec03d0bc61c7c05b86ff0632127a05bc03d016e000c00285e30e3e183c3378b3704c60aa406986dd018a052c0fe8afc818b1c7c5b885e30e42159c382403d8e3e19bc2f1860f016e000c59b8263007a031438286ff0a5e0af434c40c585160ac42ad80c51801028e2538069093e1a5c3ba40698a0614ac063403d966e1c7c337826316e2178c30780b700d2081c01e406985ee0be421385e30e3e0a1c03486ff014614b41fd40a38006001405580a303f61f92034c42705f20bd428183cd05f6000c00282a90a5e1be405184e500d203fa143c003000a127c3cf82a905160adc05580a303f602c2103c2fb05ee121c25384830d2e127a01ecb710bc61c7c30784270cde0a1c01e8b610d962c2428180c6807b081c38f866f16e2178c3078427016e0bdc17a82090006056401e8410840f2dc42f1871f0c1e109c103420989620da201ec03b007a082425a83c8882302dc17d82f5000a0be45b885e30e3e183c213866f166e098c41a87650822140c1e684e513fe13f41194411816e2dc42f1871f0c1e109c3378b3704c61e7c145823301a2300c08a854a850f02dc2bd8b710bc61c7c30784270cde2cdc13184110c82168c26c82868823155420886a90da10a1e05b82fb05ee0be42f1871f0c1e19bc32b86d50b760ffc14345a3893e1e7c3a585ca816f178c05b857e8823155420845678bc62dc438f860f084e19bc29780c70d961b141ccc78f0c8d02de2f1871f0c1e19bc2d980b70e0a1bfc34a8398816f1c7c33785e30c1e16cc5b88427166e0a2c05b84b504d21a54323849f05b2140c06384d904ed02de05b871f0cde178c30785b316e2109c2b382d90c8d159e59b828b0e3e19bc2f1860f0b66098c2b385a3093d159e2b38276816f2cdc38f866f0516098c05b82328b5b147c2058757006902de5b8871f0cde178c3078427016e05622d1c6950da21554584456781ea03421ccc5e30ce60e622a5c64705b209da143c56711a2231447388e3050e13dc24b854a8acf168c248871311c223742b388c28b47233c46a88c1091e159e14384f70a95158e1f5892a8ac311ec2a8c4d3018d153e2e7865a8a9b14ac244855d09d109061218241016115263dc84348a8f179c26d838c8a8b36ec0da8e788a870ecc0cf84ab1415107e1d982dd0ec6107a2a0c42717d514fe2eb889303be2f9c3e6441f94160c3420f856c8a4b1dac1bd4521808a23b42a786888a3708c406b451785da0e8c057881521f618aa287c013104113f608a9174895b1374025838f07e60fb421b8439054a128c28680c682cf16441a885c3095a059a157c3eb0b1617940cf83b306720abc2a042e38e3e0c345b882e30c1913ee3748630849b077c1bd886515e5036e12684430f3a036a279c4191075) (ReplayFast.packedGroup 6 0x13a20ccc22903310b1640883e10589147e0b98abb101d13162628c2886c712dc56e435f86c60d7a28ac8db07d60fa482f451187c21962283c47307f113fe1388f3a89f33edc1388fe486af0d5c06344b58b4a12d2215c5e50c250fbe215819e8213114c5cd810906150c862f280f70fc60c8430843278bca2f5a14fc3ef053d0c8614d88ee809f11541d0830b06a60d3c22a847906160d34190832708f6031c283804e89ef067c32144ad80961374256838e898701143cd447789862e82197c44d04d2031c2468438802f113423b80170ac2199c197434f888e0d3c18544f3888e09a2278cfb104e23f520e8c69b05260742212c15d0c362bda1b4c42506d113ae23c8473075a13ac1a6830c89d711e423983ad08ee282a273c23d1c5a06bc804423d836a08f20ffc1ff148913960848baa8477012413480c704760e3a256c3f50959133e582850510a112d683f907b0e1641f2255c0c7094f113456344a5869a460224dcc5b003a2ea2036c59106a201b21afc35f018d11661d6844d0a8e1d0418643b786a22f321d6c3b1094901a60258069068f17940258459072101a62f283b7075a01a41a344958b221982248c0c7089e1cac337448f88fa00721c6c5e505d20ecc19584e7071a0c840cf448d8a5614cc1c643bd877a0d7c18641318262122a167c81f059d120e2cc8435074e10e21a5c59710da11f41d3843481af012c26e834a809f035c02780d081f306dc07c4475a07a1c2c81c44698882424c2ef9036888317442ea903c84d3133c134441b876e0eb4063404f84c2251201ec04f1b7a00f47374419830606140584411835e443c53e429981720a620e6c0490766150c3f18a0b143a073423441f3835e0e7c02c81f282c7085c5358162881f198c2fd8b6080b31f443e587830f8643fc02c830300360542206d181185a0c321d3c013074d0ff642290ff0b0a0d0c0bd865f0d6d0fee32885dd10310f3626784c30efe10d21e0c0cd0c390eee32685df108d0e262c189228707174c860839d14fd0df62ea87ce86d70fac4d9814c8633012c20943178ca61634423430f89b621b217ec1d703e50b6e1cf8ae710010b3e3ff898080d701ac4bb40ab808e02aa161c65116810b062bc81910d9217142be83db081e0b3c2ac42bf80862e5a15ec2f9239d0ac61a186168557004c2cc8333061e0cd2154c7270c1d0a7e1fb80c6852f112423a843285130d3c2398334850305d40bb817903ae0a0200cc0190e650a1e3c5808484b7099412d42818ec22a8c0ce424582ee2a9c54d82d9048909ee327865320e909de13585a881cb1fb4072822922824602137c54901ad09a626180c6833708941194197816a066c0cb80b084cf062431b42638d86163c40785c908560daa128c455230108ce0bd8152845f0b6415f420997de0012103c45d1595058e32581628113011404441fb8bb2110206dc49b01b5026e258809a83eb177c18b407f80fe05720e5c2f90a4105362ed8892827f194c133413d8a060e0a09cc4ab103904862c9856e81bf14f459f40d38baa2a3a062c58b05f903063288692816f1b0c33782970cc502d6117872d0e1d00ce13783c7038e23b4054803322be01fa040c525142901fe0ac8a0b061a1254019861480ef06c43e08b0280db2d8c2e1404f8a8a06bc0d88dc6807b06bc0db8e8680770b8409040358ca604da018c6bd035e06c46ed4017829a10e2002c03d002e2cdc38f866f04c6080c00285e30afe16cc32385650d3e1b42012c33d0115007629a8b06802f178c00b800522a9005e38f85e30c1a2cdc01e82930cde098c2f586570daa013c368826916022f6c2b28555091a02dc01280c500da0eec2ce8ab10102005c8ae803f167e1d4405382d9039608c46b9827b1c86077c76040178fe205e401f8017007604f400e80b5006a034c03f851f081600c403b894680ff26ac0608b7e80ef04f428f803113762ab427c807f00ed034e4d88b9d0183037c3e48288806b250c4d68b8f17122dbc20c8757006902d600e80b4807705e401f8139083200ec4a7897312ea25c44b5875b006b147c01a403b883204fc060897d12f200ec4b640c1803602d62d38dac802f1fc400b813912be25944b0896312ba04fc0fd408184020b6c06080b10012012416180aa802f04f43f8820701a6005c599893516522cd454589d50eb613fc040401789f2005c49c8b4516562a344eb875701030aac41b40178eb6005c4928933121610341558081126e04f428f87c6802f07d412880171392106c05a42079206268c4ce89a1134a267c0fdc41b0077147c01d413991fa23d447d88f70b5a23fa062c71f009e2f6c59b866f04d2098c36885e30c1a0314382837d00db2cdc01e82930e3e19bc131918103aa071c03680d10465031605b871f0cde2cdc131804f0da2155458340b7966e1c7c33782630bc618340278b010da215742aa849f17b6031405b918103aa167479840c5893e1c7c2f186ff166e00f4337826309c2052c8c081c103a902de1dd843509c9013e2f180050d3d00ee24780318eae13dc0624005966e00f4149871f0cde178c2bd82f905ee0bd417d80050076013c05b803108da04e416c8b8283ab15742b283cc8273098c0588389056e127c35486d10aba2e1205bc5e30e0a1bfc29784e50abe140c30680a38406191a027c209084a2ed2018c71f166e))))) (q (q (q (ReplayFast.packedGroup 6 0x867958097011e008406d80771e5e16a42a6843b1e663cec328896f12d23f3a06dcf2f0042025c04785a90ca6036c0a985850aee004c2e08f2e82a73f7c1c9801315dd036e2d48fe11fca16142a3408f9e56008404b80db0ca601dc7978b1910321dac2bb880705f63ccc796833b10e20c941cf8f291e76377c721808f218e003c0eb8244826f152c2bb880705f63f5419d8969064a10ec1c1843508da2a4206dcf2f012e00847938f330b0a036c3298b190f9e1e441e18f2881b7120c7978b191e661614329842308f213a421d844f0d620ce429040979e7219840108f2f01b611fc04b82670a79025e2a280970b0a194c2ad40db9f4600d47d440979f6a12447ef40778b1a2b3a010cf311e56063409b8f271e723cbc58c809700ee19440a9824f0b1a12741fd8807221e1dac3f080210016003c0d040218f861df458c8a7b09f2023c0eb8121230605cc6c6823f02f20cf44da821f0606008427a822501b5093e7e78edb09e2259c1ce81b11fa2261c38141538ca23ec42c6849d0f9e201c3c8852680ef32cc65a8fbd1fca3f5432980770b1a26447f484b702223b9204bcf2f1e762c6404b800f02a63ca20d0cd731c860f8c54c41538ca216243e787910785025e79d85eb16323ca4328859b0b121cf416187cf109a443c43c88910a52075c8c18173047e05e4060868f02a6054424981a1012e1bac25c824e8a530b0c3b5808e8a4f16341f08a251532075c0908d84831b0634798449180262bc20c6c18d1e710fe62ee801304e20fe411f821f0fb61f7487f90b302a629e404743f98bba004c0ba85a102f2075c0a99109011d082e0c98b7c831b3cac09b818d1e5e194c2d485890aee004c2e0418d8bd63c9c09b859b1e5e06342b78b19002616243e78577109a206443c87df1122443c1fc898f0736082c79d873d04e20304347821f0dd6124c12744238846082e58c856f0b122064009910f07f208fc0ba85a102f2075c0a9820b21690fe67de8fb90056089442a418d9e5e004c0ec8653163216243e787911e5206341e1c5891e761b8c721418d802615dc4c78397139a0f0c11f818d0a720f5c1fc90e7089e2b0a0c6c46d08f2291c355818c88473cec060846d09050f0e00982f702ea16842938a970322078c11081ab01621cb433885bd0c2906365c38490826f3cc409b86d51e4e3cbc330818d195a32bc7e38fe31fce01dc7dd418d8cc204dc79783c31f8a192c0c643c38ca63cbc33085bb0bb23ee432585b6826f0f0c7938f2f026e3f747df8fcb08463f641f0858d0b61108e797820904d616342ec8653011a3eca09bcf2f0cc204dc7e38fe31fa63eec1ce848b0b160f843c98213103d04de3308f2f08fe194c2c48f2f0cc217643e78577217243742db81371f9e0f842458a991336108c25b819313ca048421c823f08da14a22dbc58917ee3eda1e1cf271e5e004c2db85bf1fba3efc7ed864b07863f642e98aef13f516fe33085c31fc6174c2df45c39e56198400986530b1217642bb85c195de3cd22dbc01305ee3c9c7978b930afe17342df85b71f7e3f645768fb28b7f004c7e38fe315da3eea2dbcb931e5e162423f8f2f0b6e194c7978b930b7704dc79a45b797263edc0f383a907ae16c632989408a33031c1aa8520899f162c1f08768896711542d89136887f201421d9113187110f61e38a0a882b1eec0cd4297852e1b14259421985ea04344428463016e08645b0440f9e62102e33f8ebc870739b46c790c71bfd0d4e32a864f1fd1084e0d8910f0ed605541098ab8811b001421d808c869f06c41a74077873a01dc3e190dd21820c0c1918a13087a10fc205851917a503b67e880ed1f610d3e1ce85d3081e10ec1c191b10e120884387416794ce0d442ff863f069e005c185402d8ebe00b40b38bb88667114c5cd8851099e10520d1c67f1da90036006862706a6068c19945b38cfe3b8a2d8c4350b5f12dc23681fa894b12940b045238a462e6a2a3c8470aee0e7486786190a8d16b61cf898e8a9b10dc2a684348a8f3f942a38d8e8b5317742e98fe48b4f089479b45478a8e272a2d2c0db0041168e13887d88ab3390c2ac8d728adf192c3288fe88acf06c42dc455b8aee437442390cf13023cd22acc5cd0a9643246ef454b873e2fd22a4ce611b0e431c6fb454780022bba290c0110a420cd22a2c5d30bc23eda046c92d0b720e5c046453d9f6e3ed47d8865304a911fe329818c87cf11b409840ed81da01da087c10f0ecd0f0e17b915084cf00d479a418d9f8604dc7d7412382460c3205ac0130b2e062413381ed0a7a090c05a40fb8d86165c0098b6701f62e1c0f6847f031a15141f380b681f7004c59d8b670a660d442cc850f0ebe17240fe8bed084203ec1f383c3061515162cb824101621a8c2d0453d8a1e203c36181fd06ed065e40c88470d62443c422843b0b62054a015c50f0252075c11f802b01820f5c53840e98b1205e4287812903ae08fc07440b5816a065c0588641101d0b7e16f91448583165c17d857f0cfe0624160815b0be2042c11b42638b2e25340c4810b04c514a6329858d05f615fc2e687cf10f21a4435585c50b920ce41b386b1157610ec2fe866e89d32c1421b800509d1149e0ba857f02f21734345436b8b160daa291c47d08f211cc22984cf094a031a290c507066514162eb8589005627dc40c44e98a0a) (ReplayFast.packedGroup 6 0xdc400b8591004209147608ebf1d86098c7664245892a091400989cd022616841d38372810f09b40f48086858b162c162432f888e1162140c447065d07de0098280813f07dc04f41198aba04621c9c58b0725098e2cc8490816b02d4131432787660c9a190c3b306410f060218b9e845f0b5c11743a78b1e1b3214bc449052d0dce2c88b86866b17d427b409b8aaa026a122c59304890c261d9842a85c716641d342c38bc62db214ac295078108362f182e283e311cc28c416783e23d54084c1f106e2059c1b9810882cf0dc40b3843e8417164410541678696004c17d81671fda3fcc7378ff10caa175c1f48589139e0e7c8cf8e0082cf0d2c009837105f6059c7448e7f136e194c2c4919f0a9636f20b3c5911eba120c236834b00260fa47ad865301820834282402d8b220b0c533802d02ce17a213fc561098e11ea0f8c371087e07c41a58f4b1e92100472241f18bc20dc4009834b03e229dc2bc81098026166408441f18696004c0f882fb233e3d947ca8b251bd6194c02d41f38ca62d020f8c34b00260f4c17d81f11eda39646c181df03e6467c6f941f1939a0d2c009859906e20bec13881f10612156c2f4848308da11e40638355170e18fc39c86ab0d5e0f5c0bc853f05b607748cf8df083e3166400982710caa27341a585e105f607c48cf858f170e168423c84d304fe0cd421983d7067210ec2d4853f9ed614fc72445a9866e1ac42c48df08b430464063458f8d9e312c0c881288af3148c7cb8deb1f2615be13881af0d4d07c632a85991d9e08941fc4119823207c22adc4c7185110862088b4088030fa437d43d383b22794649812082132d9c59d84790db20f4c2008421021200b22acc411103115362ab8a0c8a930cec06243f187e22cf22a3c46d00a515162cf813689f7011c27d453d931e15da29cc65320d914662c884790a310b6e2f082da8a6b0bdc86d4529808e0454566412f808e13640978100826714242334009801202e45498132898b075c85a41e78b2213140f38520803b1bf400e87048a4f193c84244fb85ea431227ccd6d0cfe368a026c04d1f0d13b633f8ec6892f19fc7624443a0da19fc78a4431835e087410a87ae80b7178440c85770f0a443c3e190dd00b5059608a804302c9088e1f189411f11059626f8ccf02ca10c4450405b835e0e7c02b815500b60c1c18184ed044a088c3f584971056110a1f3c3e7199d13d62f18b7116da0e5c319879489e3434c42144e98f3e007424f44a58c6618ba229c33d02a70f842ec8152835317840d440178b220dcc1a884a508a6111c0168017084e2eba26ac46d102a10d48678bd089730e7c4e2449da1660dea24dc58f0ddd007e19c801e891f174c552417f860e43440bf448d86c22eaa1fbc40b1e550e56319880e87230cf403d40b3808a179c0598391072a135418040b3808a0fdc14f8301016511fe3278eaa807708e401d80c2889f136c42844238a6a1dc220dc43b086d0b4e2e7881881e30ed4169889901e20c320e6c049083e07321dbc59d076e11e4239841a881f136c21c84370946179c1d9848d08b10ede156859d09b6179c43684790936142c382848f0df90e4e1f089f48707165c2cc8fd28667118c0024277844a21fa09bcf31025700842cb843f025600847978b190926166409b8fd3084611fa09bcf2f00420e4c095843f081e04dc2cc84931e560ccc13b844f076d04de2cc8b19092616044238423026e0e0c1a1817b07fa12721c1c581070601dc7d844938ca619547f5440f887e04ac0108f2f1f5a3eac2ee86510b323e9c20783e10b5510fe1c98f32833719fc795418d88ae0012095c39300423cbc793843f0b2e06340cd8493076e1784795812b089f19fc2c085e10aee43744038247089e06bc32e89888257160442884b70255124e329847f8b663f1a21fcf2d0b32008213bc67f1db5066e21f8fc0831b3ccc0cd82770bc20cec2c0818c84ef3ccc2cb8fbb0bb2194c211419b83361654796419b9e6611fc0cd85990925066e2f08581215e2524859854b0af615e42cc819b04ee15220cdc581108e43fc0cd834302f612760cb8fd084ef0fa40ef827715b9124e3298fd288ff16647d8444f8cfe16042bd844f183a38dc8638dce889f19fc6b443b7876e3eba21fc67f1dbd108e19d85810aee25a4403843b086a11b448a4277829a18c425b8276881f068c7d243fb973616bc42843c3822216bc02943838b0215ec1c143b78cfe3b5a1c9c59300410e0e2a5854886b7161c20a434f80260a8a010c40f004103be231890914160ce40774325896e44da164c2250876099a161c3b70a45099e2c282c8849f162c3c04209801e07845b9408d841209ac0464245832604841ad86e117da171a010cf3100423caa0c6c3e102a7278421f831a826f04dc7f0408f8b1627ca010c08f0042054c32a8f3a82a73cbc0c68152843f0f8c2c589290ac5063658c8f291e7609c417d857f031a390c0d0c58b0371063603c858b07c21f3c2ac80eda1722a62047c0211e56023c0a980ed1e663cbc79a839d13ba0f84797415386963cb2076c2fb0285036e2c58ace811f3c9c0478f2f05f6454479a8f29012f084c167408f9e4e3cbc1a582fb22a2023c7948097069e162c076409785f6454479a408f8a8a156a010cf3100423ce203bc5dd10321dac3e7879103be053456e83e909f5)) (q (ReplayFast.packedGroup 6 0x3f20dcc1b109ce288c75440a186e204da027c0a1009d01a61cf85990bc201a20cec39f02f9065e1cf81af02f9059e0068f7a82c70034026413d801a3d1208fc00d1ea503a62f18ff8818317642c18282814b06bc04040a19306279434e820a813b00347b1406985b6263c0bc87d105fa143a027c00d16f5007e32990908023194c82b400d801a0044203801e805b333c26f8bc50bc6289c392801c805712dc5dd401f809e007c0dc802d009e166400f8523027e06e4588800d01820044144827f1e663ce47948f3b1e6e09c40b1401f803e00ac4e68599001a0fd4507819708f208ea015c01f001a004417b919b001a0044235812a803f013c2cc800d00ee00ac507806902ce11b479a8f3301d2007a015c04f00ee00ac04e85db001a00440508f831e723e54666858306c637c2050c077001a004466385890bb63ccc79d873d04e2223c0b184b71e6e044475e409d801a004417b919b1e5500ae0278599001a00447948f5b1eba3d347aa804702ce01dc2c485d71ea2047c56c802b0f9e21f43e1817910a602747ac855b0772141c290846d08e6028435a83391692077422d819d060a0294355812d1eae10ec0f084a104be19d207ec2f7233d01a62f285ee809f1664006801100d20a2402780c104fe3af2074c23f03ed01a603480e9001a004466340e9862a166417b8f2f1e663ce4795915101d1030600883f080d30c540068011092a27340ec8069018204aa034c9cd092a01a400640c1808e333c26f8bc503ce07c41d3850d020a052c0c88376814311e4239800d06ae1482034c18906ee079c1d3401f9e76030479c400d801a01a4721400d801a06e400f80a100d23ce479d84931e5216240bd40a188fa165409e801308d6028407e85b50f662fec04d836e80d300343bb800d009612b426e813d08e611e40348301054a10dc10bc295021106ee12d913e803f0034187801f15fe136c2ce83b7065a12a200fc00d09b602642f3813d0b3a0ab4274801d0cda056c5c6815c801b007c0068e4c823f16144264021999e137c274401f803e0034276401f803e008409e401f803e0034189811f0905019e2ed8b1c803f007c00685891f0a19440bd8f50803f007c00686530b1204f417b85990026120c5fd915108da3d847be8f811af23dfc1a185cf00cd007e006813d0cf6007c76341b9865613ac1e68438834b06dc017419787da0d541d440d989ba012c06c41638b0a13140b1417b8bae09c40dc4167895a137424188f3086e11e41bf8139075105860ef81f4829b0e042e2413d802604f40a68161181a396a0b0c14d027a058400985990696303415e806302ce175c7358e5d084236e20b3cebb1d16059c6e5414d829a004c09e8c0d1e4d053609e816100260d2c60682bd02f63ce42eb86550b1220643b58f2904e205320bdcfeb002616643298fbd1bfe059e2ed8420827b003409e81611e860d2c006848300261664189811f1bce2c447a88077084104f6009813c82c30c5424185990026058400683131bce047c7a18f510b12194c2ed855882c3004c04c813d999a04aa091c20514c5013e2cc80130512115402781608233194c759410982b62c9c0ae40d18caa3962031c6530caa3aea030c6550c9e3e7a00bc6550c9e3ae2006c01700c20032027c04f226e04f459e4061869623cc2f180630b06018433f80d11e723cac074c0e91e6901867608ed11c6a018476640d18b0623cc2f185d900260bdc8cf867f02260b340688e491e9a06ec7b340d185960912031ce511f2a2c947aa8f9100c3194c0dd401f88ae08ac00f403982f60d0c0cb401f84620bbc33a400d8696004c2cc801706e201dc08c80610a460034144801f02563af48a58455009e44fc03180d0803f1664006834b00ee004c53b8b4302123b4471a8d671b9a3b3c2c280af082a3afc423803902461de400f410980261664144800d02120aaa08cc0130b32005c0b38f331d96085c4a682ab0512042622a834d02320dca03bc6530caa3e82030c34b002616641b880771e7604ac75e8f391e5617744a6871d0b0a35cc247824506863cd41cf8ddf00c223b40848f3680ef06941588e491eda3d341a58f6b0b0a01da1b1c39f04890ac62cc894d16860d2c00982f7233e0d8c72b8fa11be23d6c6c0839f04e22ef430c81a70fee06ac3bd815902f20ac21b1c585048a0e7c6db8de100ee37ca122c847219e273c5368302834b2d0c1a5801305ee06947b58f6d1e7e16148cf8de31e9a08ce13881af0b7106961a580130b3206947688ebf0b0a211c2bb877921fe433c4c7839b073e37344ef8d6707fa05ec1a182330b4a24020d2c34b0026166417b919f034a395c6db8585073e14f20d2c1a506c604420d2c2f70026467c1a581a5048a3e820d2c5850aee206441690b30b0a004c2cc83d307f2058c0eb81f5034a3d2c0d78df282c7004c2cc817702e608fc0bc816287f316b46f043d39e8e3d642088dee842f0d2c00980171f2e3ccc10b8f650bba33346f58f55073e2ef4138814d1ca10dce36f843484cf089413340e98ca603a2136c6530c9e3ada074c0130b32123c2c2826c813b02744a486ad0ca21cf40ee80e908da26e43e2426d802616647cd8583091d09162cc8f491eb61c5c1fc401f82f2007a10bc6530caa426a084c179042d005e00b8021802611aa00bc59b0212120c23c834b092a) (ReplayFast.packedGroup 6 0x7241208a96811b176404681170322162c3c090dd100e05dc09b4117801241542c583e1072608943c984b7026e21fc7828397022e385c2949051082a367a046c5d9012600247b181910b16078c04641b3882212e20c8c0ab1bd1034e0c08f7a81273dec7c4800f0b2e0f840698f6280bb1044049401f83223cc2008cf711ea6162c7a281811ef617640d9801100ba2064887801f026e162c6f48f6303c715dc40390af222605de1f0848b15320e5c76485291af5007e0d78155044a02ac82a4011836606047a2801f1ef6176400485e3000a10ec0f1865300220f840d684f11c620e5c0208b7116ae06ac101820f026e001400781770492422c5d983d106762b420f1c009026e001421d81771ec625a47c341b38302078a00fcf4503020024007801f204a417483690690ca606ca00fc1410b16078c00f9037205240ec80e83e10ca60c5c1ce80ab219e095454f83031c2240d46cb83390165007e7bd81ed003e0044109839d157d07b600481ed2122023c82b41ed801e06cc7c441e385ea003c8cd813681a70c8c86e80d2822f105c023800f041207b4058814b022d0646023800f14e505de38f85e3001e164c104824902ee05d40f18191029627e43cf42498e3e09740a58c20822f045c08240a38612028c07b42459c3609dc83741fb8b9e36620ddc58b0b123f4a0b9c5db0b9e3eda070c069205100260048181026d026e2ed85b8812b177c2ac4009808e14d40044093873e2afa004c093008e3b24862857b1836003c53981bb0172045429484fd072e06ac7a28f630012038c070809b111610ec2848307012a1ffc887815102f205cc0ba8b990a82078c5868368837707ec7a240939e8a0924764800f03f6467c08a8245012615ec20b81ba84933d1400782f9233e07ee5908f531ee23e3c0fd8de90b1608ca04dc29314c202c41e484d10991024e007919f05f2091404d80928157162c2884093801e467c17c857b022a011c11f8093015509168cf8115114213440c541bb83161324271855d0a0206ec532409b950e026a049c18b057e132404984e30a0601c20c5c27905160b7a01bc18b006d08f62c5823c816f105c007820903da02dc05841b9837203e481b42098b2608220a6c14d0b8d00c60188efb036e374a11fc00f0d6508f62c4858320e108ee2eb85db1eb9087e0c9849b06ce147a055c00f15ae02aa0fdc6551f1d076600582bc821f17640874037806e096c05840fb80d2401204dc52d09c501b602581d900260cac1a88b67167601b41f9809b090a031c1d680fb09960c2c5ff82a483b30e343f182e305d101ee19e807a834715742aa84e282630b743b1832107de100a016c021005903a62c58048805f00bc79e4049867a0962017c1d9034601247a2802f1c8a03a40988f2681d3077c2ed858b036a10e4236836b111a0b1413588050e761c1c49780e883b3068c0248f451c8a176c7a58655043d04c60ef86d507c2176c667846d06d607ec0988811058a0a9c1cd880503d22aba0dac37109be04aa0d3c5930cc1068e0248f45005e068c1b8854483473cfc6ba811b8b16114a078c5e3087210dc274801d0a16289a024cf431e8a0124793804b082613747a58e4504e2037421c40499e4e01247a282fb218a03c2086c4dd086e10e425184890a660f52078cf45090203c40868f4509ba0124078858b0caa10e421b8ebf094610ec228829f10de0e3a086c4dd1b260cf42ed858b087210dc236843b023503c60178f3e81bb11b41b540c580960a12059c193173102b65588ad300e70f5c1cb8a9e807b077c2c5833d1532022c40281ab0f122a8427e403b8faa2a62017c02f1e8a12cc75f402f9e8600bc2f283b31e8a12f42078fa30bca07642f283b3097a08fc08583b305ba1f8c19083ef04d213cc1858361015a10d2017c02f1e8a082c0d1402f8076402401d823b05ea00bc01e85e7021a0174039848d016603c2039c5db0b1620643b5823d06f6060473a403d956606042c5900d02f639d2017c03b04760bd4017804503020a140629006805f01cc2c5900b0c9e0df43c881810bb6162c40c876b005e39dc70581b506f500be2c5863503ce00f4017839715a6396a039cab3034e01cc0c0858b06fa1e4485c825f04e2212c25b80dc834f2acc2c5837d0f2206042ed858b10321dac12f827102f600f40d340738b160604124403b8476162c01d82e5030209140399013202a39e4327817a848b09443b6835d04d244da039c2e50b160924327837d0f22097c1388325109500ee776823b0bb6162c122859300be2bfc13f8045076a12340c084a7175644341ae84f3095608e419885330eee00ec039427f9dde1b0432788190ed600c40d342458476162c1228045076a0ca40c082490c9e0df43c8825f02f638e212fc58b202239f431a81e68493405c0b08e7a848b08ec2ed858b1dd63bbc0188635048a3b541248ef0848b0eec38585f6847f01241578e5a84773b9c33f8fee8417137442841f780960ed408a876f047207c6216830c83cf0fac31740c59fde402473a8d9107d6077c1a080c483c30004209413d867604f43f9407b80f615da0eec5e503b30ecc1de8281141504f66c586b0823711c435840fd80860f1408d40a1801a3e32034c069027902761df856c80d301a40068163069e3b22034c11f0026028400680fd013a01a46f440fd8026))) (q (q (ReplayFast.packedGroup 6 0xa1c1bd40518b9a012201cc4550879004601380991cba04dc6ac8e6300a2162c0508e6d0caa177c0088e670216179472f817f00723992008ce5d04e2177c00840a19cc6136c0888e3680a3356409b8e69044a193c0508e6d0bbe259c0838e671b721794261804500a2397a050ce69044a136c0508e67081e069c42b8e5f17fa39946dc8587035e03ea050ce690c9e08942ea81b102aa43fc50b4099826e009c7988f29014204ac04c8f3b0caa047204cc2f90626179c26d8b770132167434f811105e613a4018808a825704ac0b3827106d611b40298b9b1db1059e7e4867f1dc904ae26d840b02223b62050cf291e62009c1fb8f37044a193c0508f3b023b177c08bc2710341028617c83130bce136c2ce82ad15fe1a7c236801d087606ec2c9870905e619a418e880710ed01b62c583eb153101a62ef829080b3193c6d840518b160e44508404fa0b62a646da4027809e009c7a0404f801a3d14013c04f1c9601b4013804f00d204ac4ef80511ede3de42ee80a11e9e016408b40a18bba3bd46eb8291035e1f2c87f8b031e26042c0cb8f00804f013c034805100da04ac7628f6f1ef23d3c013845700a60a8402cc111096e19fc1388f5f162a3792013c051009e01b40348b5d02563b147bc8f4f04e23ddc02c82251bca045405080270781045e7bb8225020e3792013c1ab004d041e14881af221501b60278f7080d3013c0368069009e01447bc8f711e5a137442b8f771eea259c7a740fd82020a3c15240a589ba1ddc5d084e5066102861738235228902260fb848d081a44341ae80fd180d01a6027806900db3dc4762811109ba3cb2034c04f1bca013c0288f7900b33d3c7bb85df0add013e027800d1c9d013e034811f00a2004c0068163009e01b404480a106b235ec15e8f311bd201641cb83a5068e3e22050c65502f616240504089801a3e3a036c163001a3d8c009800d054601b476e4051837202240288ffb014a3ff477481b5022103062f183e903be13d40d5837b02fa1f341cb8791094a2d5a052c1b900a2400c32781171ce602247fd8ffd0182069c7ff8ee9036a44dc7fa80a51f4d030602881b91ffa39cc0448ffb20023ba41f481b5086e44dc21d8ac11fe902960ef8add01820e2425b839f04d6228470240518372392c0288089037204dc7b881651d8900860a1802080a306e46f281b900a2045c04481371ede06bc0528bc5087604747af40a5833a410a028c1b900a2386433f8dd680a302240dc8117020e04dc0528179034e3c3c19981a705ea050c83681af02ce07ac028417980be13e424b906902f2145a083c117011206e40838137014a10c40c8810b1e1d064633f819120cd041e08b81af05ea02240dc81370bb6059c0838143088606940938bc51e260b2478841a5a0ce07ac2c1898882cf193c835867f1e25041e0d781a5044a055424e87be814b41740938f0c811306e40448e9906323982044c117037202240528ffd09b6044477440a5a006193c2f38aff0b263ffc0ef838904d63e9c2708ab10096072408340898372045c0b38b770112029404c9067208607646d18aff0b02165c29c85db007102965bb8aff0b02165c05284db0632167427481ed0ca60e0a044cb770bce02240a2844f014b419c70c85390149059e0dc811716ee059c00582bd15fe16042cb827b048a0824156843b04f6176c0e080a504ce3882104c1eb10fe38620b3c20915fe16042cb859302ce02646d1820d20cd059e1228167041a0c640528df6841b41ac2ed8414841309ec101c59715fd07b62ed87fd0cf1078e44584af019d07263d28ba6838341bc0528e1e82cf369c6a88da9044a059a0dcc31500d101660d7805906f5059e2c4887e80d301a40b341a5a0e6069470f83a320c1069670f81a520dd045e08b8ef5001a3be20c8c0c1072e0e8c106906882ff164c4fe417987d23a620bbc89d059d045e7a98117001a408c18c8fb0822f00341b88117026e19fc5e2901908763a0408ec39f02fd043e329810e822f0dc409b800d02ca3832015c5e10b2e06cc208843b103e00ac21b40fb82aa1b5c3de843b2172256202ecf6700ba37b2070cde11e9a17641f081ad0155034e2cb8df31eda0f8408b8f5c81733b0c08d8d66816f3c0c0248d6e80f310e403c8436816717642674093801206040b68136811b0cf46678bc500f311b421d847080df162c5b440118caa159a004c01100122e4c00480110b3218e403c80110012166431c806f011a03ec07082631ef50236034904680f301a483b406f802201a402680090022166431c800f05463c5a01bc5d92035007e2f08b3080233dc40088597082e00247a28181001e007c814858b07c201e480e80370c9e40e40378e11011a001421d89e106720cf419d8d97016640d2046c3e10b16165c81b839d153e0d246cb821f206901be1f0839f035a0d2421d80b7206900de1f0858b0bb2003c05590af0aee384477c9113100e01048618a990afa365c05c8c1b006e0a6408e839700de0dd4146829b155101e62ec85970012003c03c8685062206e4708903707460bb44e788150c9e43fc42c90390e36153c2fc8179072a40d200fc0111e8a060400f80d3011a193c0498f8a822f10441cf8568812706047a28011003e034c2ec80930b2e0024007800508763d8c0d98de9022e2dc41cb83e109e1045e2cb81ab0382) (ReplayFast.packedGroup 6 0x2b5202fc027002202140ec800b181a3edc6fe817300bd021600881d9004e002c606846f1e5201ee292812a80bf162c43f8211034101260248215043a01ec7a94049807a006c013858b1ec6088c7bd403d80220be40628f308063113426d859d08460cba00dc031003600f4327810b1ca900f601e80270166006a01ec0310036004400580490c9e00f4606810b1d41012601380310022162c00d800b007a277c606810b1b823a0c13b8ea0807b390c018c027007a006c018864f021602fa018c5d9006100f6013801b0022017c189803d077a0214024864f070e042c78c4049804e004402f8313003600f41de80850b16022402480670f9e42e41f5831f08da0e8477b817b1e35022601383130022017c00d803d077a04dc042c40f0216067c2a183b3014630642858735064e0b8419a403d804e006c008805f001600f4327808513be30340858e27205e41f484083eb036e0932042c0270022006c01e810b0c9e3cda01ec00b007a30342c581410f9e42e402483eb063e11b41d08ef702c23c6a024cccf024e11b40508ef6807b04dc02f831301b6002c0b9884721fe042c15e846f0b4e055200dc01100be013200cc00b18190046024801b00320044013803d1c9e02146ab811b1d2e021e32a80b2810b044c6aa8e3b011a0212010c2fb004100f60248019004e0fec01e4049803200f4008801b004e01246ae806d1d1e0cf404381131c79021e75286551492162c12c406d8cfe38f2024c2fb0096104c06b820b09ba15fc0888437087210ec2368d550092162c0288e3a8093195474b833d08e100f6727801b8032009c00d80490079013e0898ef280930fec1e180b8807b006400d8011004e00f4027806d0092162c0b08f848093044c6b78f030b1602342ed804880db012c20984dd022210e42368ed30caa158a01ec01900360044013803d0b16013c0368f850caa175c2b18547016d01b617d80d709ba15fc0888eff1de635ac2e6865501d1013e10584ec807b0c640898ef68037009c7a9801b007a3e3c32a806c807b009c00c8f53009e006c2f083e3020e3c84077858d0b0e426484682191e41006e013801100323d4c027801b0b16030200dc01b0daa00f203dc9571f1100f61f18055042a087412989571c5a36bc78e803d20a501560ef858b0bc20f8c4e78819072606843c684ef010d006e17a801b22a21604060401b8bc20f8c2c580ef1e3a006c6b8404f9ea60044013804f01f23dec17c804b00aa179434f885f1f1e35ec04485df00f63d8a036c58b0f0205ec403905900da36ca07cc05501f241e458f81078caa045a07cc04b0986107c2f28f8f1bb2051432a85df046602262c68f8c80ab35ec2c581df003607d4849404f9ef62ddc0264039840a13f200cc03900aa00640138e550c9e02cc7264039804e00e402a808901f2009c0088055020e013c32a8f9e809f009c0088055007203e408383e3017e162c127817b100e013a083cccf08da03b410e836a81f3009c01c80551eb2022632780b2810b333c236858b14b100e6013801100aa00647c082250c9e02146bc80f90b1602240bd801b10fe413c78d9083007238a207cc64f01db333c23680a18b160fac1ec824e810b00647a840559c9e00440138055010a3e2c32782251ec60f8c2c585d90156273c4238577072e43fc403815500da06ac6a9862d1ae1021600c8f7a80ab009c00c8f531f163dec32780548107021404181db03d101562f080318b16309a00cc011004e0064018831909ba03e400b81070262089402a885702ce028407687ff221e05540d88e5282cf3a5c4b38e9280ab089418c816700aa03b43ff910f02aa06bc6db40559aca01546a641679d2e01546df41319ac63a5407687c3049d041e72380f981f2041c09881670c9e137442b83190112360c4b38d7c82cf137442b8319028f3db44b38f668263137442b83191ed235fc07687f921663e7c2d18f98820f03e418c81070262193c11283190112360c02a8d4e826308946f180551ed9041e07c83191ed235fc07687f9216603ee7cf80691bdd03e67a68d7701da1fdc85c806c81db137420d89b48063393c00c802700622acc7a98f631af602260368807049d01562ef810680630064008802709c23e2c112805500622b941018f890baa06c44ab815504d643fc45083171e3d00c61128ad3072e2ac41eb85e705f21a7c6bd80891c2e00c47184089835e051a02acad3072e2ac41eb85e705f240746cb869f067a40ec181858d01da1fda018c58d153d006600880890cfe0154013831300960c6409880a5017e089400c80311e4a177c0838dda8063259c76940198cfe3bec11280a5039e19fc18c80311dfe00643858a3c817f19fc76740899c9e02fc01380111af6012c18980f9156604c42348f8b044a0d6c07d90932112041c0448e2c81f7259c7c740f980960be42f384e115a61f8c1cb83b509ce03e411281550f8243fc3c1869f158a38c471685d5062d03e68478e2f0baa089c34f90fb062e425205fce85004e0c4c008804b1af603ec0988f89004e00446bd80fb0626012c0988f8b044a2acc220847506b640d404481cf1c2203e40578019124228f411a80be8257162c16940fb9d0a012c27087e315a60ed41cb90371c2240e407c8ac5044a2ba2050cd6112ce359200dc1b106f6022c04c87cb003624fa04cc3eb03be)) (q (ReplayFast.packedGroup 6 0x365c57f80d71b09006e042800b030e1a1c2f9814f02b600d40ee83b3039a006c50581d30cda032a01ac035030e2e94115814f010a002c4058a8103a603543cb40358d0e061c0ad894d0b2e17cc042823b0116039c18c84db01e2002c01a82eb019610d44ca843681d7176c59140e18bb20382074c41907ba2b22073c00d0b3203964a6800881c3176c7a840df8bb6408a039c571097a01cc388405780ae15da022c045022a137407e4047808e431206ec49f056e1e7a01ec70b007902160e5808481b71d242f640d58aca039a042c0850d1223b46fd87a3169901fe1d9801b14162f2c03f40d38cca296a068ca1d09c503368179033205a0316326870b0ba2213a060c33b009d02fe05883df032902e62ec90308063042c2078031055901a623b804b09ba01a40e88bf1084a041205bc70701be040a055c5e507660e12051c1d50265027e055857680cb1fd410d402980ca00a201ac0e30aba00d2032c0910462044403280a90cf900a617d845704622e94088809f040e028c06a802901e5019622b82310ced00f601e8064814744ac088809f014607143f440ab80a20e42051c2310212027a050c11500862ec44504091845a070c0ae40578f86437402b408d811a3cba042c085057a37ec0488688813f115c28d4057873e2f7c02b4097801a3cb204ac0b10296024e09682be8117176c7a9408987be0562042cdfb0d121a3442b4075887a0f1c0e380a9019a01d2041c115025e010427d807b8ada01ba020c041077e057a03bc5db205501be53280e5111501a60ae815b021207fc082406584e22ada031c063061a282c230835e80c70ec41d5835f0e19017e2ed81a080bb178c5ab405b808e08fa02ac33f0021014e049801080130024008404f8b16054a024c5530a9900f68978926806b112c075402f805e3d140068f408057176c2eb9020804f14c409a401b81ee0fbc0514011804e00bc01a8053007a006c008800b004e0124724804f026e277c2c580550caa3a2c752802b1b9501562cb897b001601542a58db6809f009c008801b007a014c01a80491c9225ec031813713be016c2c08593009d016e013803d0626016c2c68b5880b7014c0088027007a00d4024801b1c9204dc4ef800b00c601544bd805d00b636da02ec0ab1b7901567528e83012a3702027c13d00b9012601a803d01a2014c17d80490b2e013c0138011007a00d402481d90b16252c2cb8054809f17942bf4049806a00f403180530022009c2c5804900be035c2c58063009220643b581d9009d017e0ec80558016303440c8e5d082236e201ac05305f600f400d8011004e01544ef8319178a10ec72480350b2e050c4db800b1c9a017c0d98dc7012e023a02fce871b7a0f840d6808e806b009c008801b007a014c02a8e49178a10ec18c89b713be00d40d3802100ba09b44b44035804e00f42c580110036014c02a8e49178a10ec18c89b713be002c01a859300ba0cec4b483050ca604643ff82131d1100d64db805f00ca06cc6e380351b910196744810f1d0d017e4db8e831d46370420881f280ab015409b405d9d3e37147578653015501560138011003600f40298e5f00aa2bfc2cb85930bce136c156859d03b210ec00e870900ba194c1368dc90e3e126408c405d92d2399202ac5db1cb9014e01e8e4e809f39746dc80691cd901262ed85d71d1500f60298027007a04dc024801b0022015402786550aea277c005805d01a601da02ec2fb0042050c166404f8caa193c32982fb009e00847c24055804e014c0598027007a04dc00880530092006c1898f6100aa164c0c989e50242069c15c8b1103ca07f42e286af06720d9c02e880f00de096202ec4b105e210e44e9813b0aa101564ef85eb002a162c02a902b00ba388a02ac3eb067616ac4f0829d1621014e013803d00223dec1f180530aea15cc32a821d009a04847a981d70352448403283e50f9a13bc28e81e921721e1c04184bf058e0c7c18d883301e9014e0138011007a04dc7bd83e300aa17642d580530326279409082b903ca07f40fc86af06722a2419b83971bd218b476440538b16014c81a405580363d8a029c17b00a9013e2938143210d00de2ed8036807b0124013801100a600f402785e505f2194c2bf859701ae124c17f818d1dc5013e2c581d90bd6002c00a8c0d1e520284027817b08da06bc2ce8dfe80bb06bc0274053803600440058c0d1e55013e2c5837b0132022c3e687cb06761e4487f81e702aa0544125809e8093012400d8011004e014c32a804f00ba085410e813713be01ec02f80dd199d017602780530caa194c0248011042a08740ec805d00f740fc1298e3280bb0bec2f383190d3e3f8a027c04f00a61954024801b0022009c02e8215043a04dc4ab89df00be40cc0bb8e1280bf277c5e2843b01c23d4202ec0530caa193c3298049042a08744ab8f5d05f6136c2f3869f0dee2bea027c01b1ece014c32a864f0092006c02e8215043a04dc4ab9021009e407a02ec0530caa012400d8215043a255c81083191f5d014e02480270036004402f8053026e277c0a08f7f1eae01742c0827c80bb002c02e405380a604dc4ef83cf011e073c0428e0f098201ea042c31307fe06dc1d283eb14a9014e7b38085026e277c222812b08da1dac0298ccf1e9a051c07d4085810a277c76c40859e062aac6ea83e30b16) (q (ReplayFast.packedGroup 6 0xe2c1614017800e014c5b885e30152184c30d8727046d005632780148003014c00b8bc5088e333c26f867f0216003417a85e30286069c0b68033003a1c9c28980b7084a09d40df860b003602c420c81e5061a095c02a816f06da00042ab82a48033452c0a540178bc605a402640118c26183c213856a800f004400481150086001c00b8101025a00dc00b88a1022a001c0218101025a00d40c58273010600443168409225600fc05882290171005e003801709b214c429682bf0122016c13c4017800e00d408a80170aba14040f74017804e18b400380230176005c00c801109c6031c0f182290296024c1ef4027800e008c05d8019006a0044281870109c6024430d80948047005c00c8007006a0454021917500e2071c28180510795005e003803500220454021855f0aca010405e8071083a07bc00b8465019e451c5d240198302001a00bc11522ea001c021822907be04b411780a6800f004408a8043004600e4003917500e2071c0e180a10a0600641e58017057a135c87a83010172038c0ab803b14c900662818557075e138a00bc043022a001c8ba80390386004401382d70576451411786050099001e00c80170072013c281806b0852008c00881a3079612ec4768a65000e2d2a00cc01700d644ac21480390046004408a8043011608b400c802705b2030a00bc0ad002e030c2ab8565008900e601c8017802e010c1424039804604540218039009215742b28239054a13841e581c711da048c27e4049807201160118011022a010c0f782a50a0211941188ba5019e09948a240398046004408a80430aa6155426c81010a7607bc558846516aa0122011c09100460114028855509b2228413a8057019e08a41ef80b100720222028c043022a01ec1df81f100e101160488199017e09d445084cd09b20d7c8c0809d0619008e04880a1004607dc26b80628047010c1a2806f0122004453b802304f20b641e081ab022a010c05080d10aae08e41cb82b305760b5c297852b04d612dc03a843b08c62acc38e8605228a034c11086a5047a026c3e980cc807f157428481ee807701ac09c803e8023045402180110632137402288a10202167c15a818a802333340078010806f0f7c11480d5019d004617d804300220a1401b808d038e0b641e0403785f6010c142801102ca032c22b844b08a2115421d800d022a012439882a5018e12dc07081ab037a070c01380df05ae0aec32191450da6088450c822f02e216042cb813f010200ec01b89f500a236ac82f8a83209100de006851500a200dc03f83e900ed00de01b83e91ab500de006839d006e3692028c00d01ca01fc01b8da0807702d43e1806d22260ffc02880e716a62d4401d8b4f096a2822040c06d22260e5c062805180a236ac28a803a80a301446ca80811ab9031605a87c300da444c06280e78a2a186402880e5819a020474740c580760c1c825904f018a4132070c4fd085218b206fc5e906c9032e4ef811504dd009e13c80268173222c22f80ce815b04540218071040218b2011c1150086228415f853109c61574280850314ca01c401181ee800f010c27e8023000d015e06a913e802b005402b4065802a019204fc015013d029600a827c80ff00545294073802a2e42036c015215d014600a8378807700541ba4035802e431a003c017000d009e082802701fd005e17d857b01c9002e727800b1caa01b4008400b8022195c05283131c9e005c0058187129a00d40a785f311da165c0e98055019608dc21a80e31325005e6ab8015014a00ec0568e4f0062195c00b801100fe01cc2bb880706360f5c02885e50e22390a03fc0310cae005c03f80519c9a091c728403b9c9e0294008803b08d600043cd8e4d096638d201dc0ad1aae02947278e49002a00c432b80170076014472183d707c21c4472640b5802a15da056c58b014b392c0b180110312029409440ab830a178c20c83dd05510296008850f057207940df8158811b452c1ee80e902b1022e08a888b019e12bc232855309960a9203bc0b31d1901ce19e83411d2101b601880291c6901a626e804b021619fc3f180a500d1013e04880a08063003472580311c9a02cc018804f00da09b432983c31c8101b63298ea2809f15cc3278073009e01b41fd8e4880db00c40368e8e809f00442cb894d0062013c0468d5c809f00442b9864f00e60bec2cb857f052e02d44a689bd009d01ce00882fb0286165c0188ea11d620f840398e95073a2a7c6b1868702d63ab40eb854880e719fc71f40678b0e00da018c00d1c9600c42f38085055a10ec2ce846d1c92063c7284037802a04f201ac18702b500562ec80148057002400fc013003d005600a85db023d007e235804c8037056c0ae81c508310056168802b00ce00ac7bd8035002a00ac00d82fb034e333c5e2814300ee11b406f8037003e10ec1a08404802b00ac01a801b002a173417a808b1622069c667814309be2f140108ba3024e128c00e848900a61c9c2ab8537006604941b68103061a182c212402b806a012c055802b1ee20c645ad402b803617342b8802b00e602b4590402b80560c647b1401f803e02e206ac26104ca056a01ac035028217345028a85010b12041b28010806b28140268141063205ca00dc01b01c20be401a800b000e012c0b940358bb607ea00dc05301c2006c07580e10bb6) (ReplayFast.packedGroup 5 0x530292000400282f500062bac7984003800a002400f8021000a00440048023003a006c1ed8e4f1af63cc40d580071bd202bc04c4001805e005c01180050042003c046914b002a0064000801d03122e94559800d0486000c005400f803a0084002801b031211ac1ed8ba50026003c0d58011004e0164012847e804f001423580130022006c00a8f891af6019479880071bd1008e0028ec8804300147a9401d800a013200dc0050d0e002200bc0051ec5005600b8014803300147984017800a00aa00ac58b002300147b8400d8b2606241b283db0c020532005c60507b6075c0d589d0800b003402980110032005c7628f4f1ede001c00d8de51eee00747af8015001606ac1ed80048017003400b80111d8a001c6f2801d1ebe3d3c00c8f6f00a6006c17d8aeb033a002a00ec017001a125a00bc019002e014c0088ec700363e0432782fb15d639347a8801d023a3e1200ec0ed1ea1005e008805305f60074003801b15d619fc00580b30c9e01847b480010596005a005ce47001639540188db71ca600f472c401d8022014c17d801d1d86042c5758ecf1c6a193c05285870b1a3b2c1608ed0803b004400e8ecd073a023c32a83e71da500760088001010e3b4a00dc1130051006600c80110632014c03480d7009600347628ec31da6253432a8d670b16027a00cc0110632014c03484dd0096003417d8007003217940868437085e085c08282a50202011c096818a80330364008c0191d7a004433f80971e560cec00d84db00f2019a00dc011012e014c75e867f1e5600a41a980668023006c00c86551e66004479d401b8032025c00d81e11e5213fc0c0805f1c85006e029846b1e6500667978ebd012e014c79480191e660f6c23586870356003c6b98e4300360094795401b8f3211543b687f103dd00660cd80c1012d005e03984d500f900462f38084800b160c7b94003a16601b2000c0530192000418c804c8003000402980170006008400e8027037e006400240039726013400180530036008c667400380a6006c00b80010bc6050c00182f9038a1c9c13980108047178c24384df00462f148a5808d0896052c244874b0e0d006e0df818302b1005e00381c711da02a400b83db0c36060c00d823705aa0e2c055401b91da060c0e383db003500168a5808d0bc6001438f823108ba0d9433886ff0e921b42013c0530bc60d9438f8005004206fc0e380010146017411583dd0296037437f84cd0e920e642b284668007050c2cb8241000605d40c284190b2e090c06d401180221c12011c00105f6050c016401d800a2dc489580a28037)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35033 : (runProg 6 (evenMask 217) (s35033,get4 s35033 0) p35033).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1.H2 := by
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
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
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
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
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
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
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
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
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
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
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
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1264 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1273 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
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
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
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
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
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
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1631 := (m.upC 31 0 [30, 63] (by decide))
  have Z1634 := (m.upC 31 0 [29, 15] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1638 := (m.upC 31 0 [27, 63] (by decide))
  have Z1639 := (m.upC 31 0 [23, 15] (by decide))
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
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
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
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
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
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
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
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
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
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1991 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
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
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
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
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2309 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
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
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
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
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2459 := (m.upC 47 0 [46, 63] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2463 := (m.upC 47 0 [45, 63] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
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
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2634 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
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
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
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
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2904 := (m.upC 56 0 [58, 60, 48] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2911 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3120 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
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
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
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
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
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
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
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
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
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
  have Z5882 := (m.poolC false [6] [15, 63] 0 1 (by decide))
  have Z5914 := (m.poolC false [33] [15, 63] 0 1 (by decide))
  have Z5918 := (m.poolC false [34] [15, 63] 0 1 (by decide))
  have Z5922 := (m.poolC false [36] [15, 63] 0 1 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5946 := (m.poolC false [58] [15, 63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [63] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 12] [63] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [63] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [63] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [15] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 60] [63] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [63] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [63] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [63] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [63] 0 1 (by decide))
  have Z6073 := (m.poolC false [5, 40] [15] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [63] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6175 := (m.poolC false [9, 12] [63] 0 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [63] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [63] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 36] [63] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 60] [63] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 12] [63] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 20] [63] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [63] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 36] [63] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6315 := (m.poolC false [12, 34] [63] 0 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6319 := (m.poolC false [12, 36] [63] 0 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6341 := (m.poolC false [12, 58] [15] 0 0 (by decide))
  have Z6343 := (m.poolC false [12, 58] [63] 0 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6345 := (m.poolC false [12, 60] [15] 0 0 (by decide))
  have Z6347 := (m.poolC false [12, 60] [63] 0 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [15] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6373 := (m.poolC false [17, 40] [15] 0 0 (by decide))
  have Z6375 := (m.poolC false [17, 40] [63] 0 0 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6389 := (m.poolC false [17, 57] [15] 0 0 (by decide))
  have Z6391 := (m.poolC false [17, 57] [63] 0 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 33] [63] 0 1 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6470 := (m.poolC false [20, 51] [15] 1 0 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 53] [63] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [15] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [15] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 60] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 20, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 60] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [12, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 53, 60] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 60] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 60] [] 0 0 (by decide))
  intro h9 h25 h50 h55 h66 h75 h83 h85 h89 h114 h119 h121
  have u9 := posOk (f:=f) (i:=9) ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mpr h9)
  have u25 := posOk (f:=f) (i:=25) ((cell (p:=z) (x:=24) (s:=0) (by decide) (by decide)).mpr h25)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u83 := posOk (f:=f) (i:=83) ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mpr h83)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u121 := negOk (f:=f) (i:=121) (fun eq => h121 ((cell (p:=z) (x:=56) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u9 (R u1 Z5 1) 9)
  have u3 := (R u9 (R u1 Z9 1) 9)
  have u5 := (R u9 (R u1 Z12 1) 9)
  have u17 := (R u9 (R u1 Z15 1) 9)
  have u33 := (R u9 (R u1 Z16 1) 9)
  have u73 := (R u9 Z406 9)
  have u10 := (R u25 (R u9 (R u1 Z414 1) 9) 25)
  have u11 := (R u25 (R u9 (R u1 Z420 1) 9) 25)
  have u13 := (R u25 (R u9 (R u1 Z423 1) 9) 25)
  have u41 := (R u25 (R u9 (R u1 Z426 1) 9) 25)
  have u19 := (R u83 Z936 83)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u81 := (R u113 (R u83 (R u65 Z872 65) 83) 113)
  have good : Claims4 f s35033 := ⟨⟨⟨⟨⟨⟨(R u65 Z24 65),Z3642,Z7534,(R u65 Z24 65)⟩,⟨(R u96 Z1241 96),Z5373,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R Z2027 u119 119),(R Z6056 u85 85),(R Z2027 u119 119),(R Z2027 u119 119)⟩,⟨Z2764,(R Z6947 u85 85),Z2764,Z2764⟩⟩,⟨⟨Z320,Z3859,Z7809,Z320⟩,⟨(R u32 Z1522 32),Z5534,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2236,(R (R Z6270 u11 11) u75 75),Z2236,Z2236⟩,⟨Z3005,(R Z7109 u85 85),Z3005,Z3005⟩⟩,⟨⟨(R Z666 u73 73),Z4750,(R Z666 u73 73),(R Z666 u73 73)⟩,⟨(R (R Z1733 u33 33) u50 50),Z5728,(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨(R u112 Z2375 112),Z6548,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨(R Z3154 u121 121),(R Z7248 u10 10),(R Z3154 u121 121),(R Z3154 u121 121)⟩⟩,⟨⟨Z1015,Z5055,Z1015,Z1015⟩,⟨Z1901,Z5834,Z1901,Z1901⟩,⟨Z2575,(R (R Z6777 u11 11) u75 75),Z2575,Z2575⟩,⟨Z3372,(R (R Z7374 u11 11) u75 75),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u3 3),Z3672,(R Z7651 u85 85),(R (R Z165 u2 2) u3 3)⟩,⟨Z1307,Z5418,Z1307,Z1307⟩,⟨(R u112 Z2064 112),(R (R Z6108 u11 11) u75 75),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R u55 Z2796 55),Z7007,(R u55 Z2796 55),(R u55 Z2796 55)⟩⟩,⟨⟨Z347,Z3881,Z347,Z347⟩,⟨(R u32 Z1573 32),Z5565,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u48 Z2261 48),(R (R Z6322 u13 13) u41 41),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨(R Z3046 u121 121),Z7149,(R Z3046 u121 121),(R Z3046 u121 121)⟩⟩,⟨⟨Z720,Z4811,Z720,Z720⟩,⟨Z1796,Z5757,Z1796,Z1796⟩,⟨(R u48 Z2407 48),Z6600,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3190,(R (R Z7277 u10 10) u41 41),Z3190,Z3190⟩⟩,⟨⟨Z1044,Z5151,Z1044,Z1044⟩,⟨Z1932,Z5861,Z1932,Z1932⟩,⟨Z2636,Z6848,Z2636,Z2636⟩,⟨Z3436,(R (R Z7397 u11 11) u75 75),Z3436,Z3436⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3762,(R Z7685 u85 85),(R u65 Z221 65)⟩,⟨(R u83 Z1395 83),Z5453,(R u83 Z1395 83),(R u83 Z1395 83)⟩,⟨(R (R Z2158 u10 10) u41 41),Z6152,(R (R Z2158 u10 10) u41 41),(R (R Z2158 u10 10) u41 41)⟩,⟨Z2879,(R Z7051 u10 10),Z2879,Z2879⟩⟩,⟨⟨Z403,Z4332,Z403,Z403⟩,⟨(R u96 Z1607 96),Z5642,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R Z2319 u13 13),Z6368,(R Z2319 u13 13),(R Z2319 u13 13)⟩,⟨Z3078,(R (R (R (R Z7176 u10 10) u11 11) u75 75) u85 85),Z3078,Z3078⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4882,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1828,Z5782,Z1828,Z1828⟩,⟨(R u48 Z2457 48),Z6680,(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨(R u55 Z3228 55),(R (R Z7311 u11 11) u75 75),(R u55 Z3228 55),(R u55 Z3228 55)⟩⟩,⟨⟨Z1137,Z5192,Z1137,Z1137⟩,⟨Z1966,Z5930,Z1966,Z1966⟩,⟨Z2674,Z6893,Z2674,Z2674⟩,⟨Z3495,(R Z7447 u13 13),Z3495,Z3495⟩⟩⟩,⟨⟨⟨Z281,Z3823,Z7773,Z281⟩,⟨(R u96 Z1451 96),Z5484,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2180,(R Z6224 u10 10),Z2180,Z2180⟩,⟨Z2965,(R Z7073 u13 13),Z2965,Z2965⟩⟩,⟨⟨Z605,Z4644,Z605,Z605⟩,⟨(R u96 Z1649 96),Z5692,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2341,(R Z6462 u85 85),Z2341,Z2341⟩,⟨Z3115,(R (R Z7199 u10 10) u13 13),Z3115,Z3115⟩⟩,⟨⟨(R u83 Z968 83),Z5015,(R u83 Z968 83),(R u83 Z968 83)⟩,⟨Z1858,Z5810,Z1858,Z1858⟩,⟨(R u112 Z2479 112),Z6743,(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨(R u112 (R u96 Z3309 96) 112),(R (R Z7354 u11 11) u75 75),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨(R u83 Z1180 83),Z5309,(R u83 Z1180 83),(R u83 Z1180 83)⟩,⟨(R u55 Z1989 55),Z5998,(R u55 Z1989 55),(R u55 Z1989 55)⟩,⟨(R u49 Z2700 49),(R (R (R Z6920 u11 11) u75 75) u85 85),(R u49 Z2700 49),(R u49 Z2700 49)⟩,⟨Z3561,(R Z7478 u13 13),Z3561,Z3561⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z3651,(R Z7547 u41 41),(R u65 Z115 65)⟩,⟨(R u96 Z1247 96),Z5382,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u48 Z2032 48),Z6068,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z2776,(R Z6952 u41 41),Z2776,Z2776⟩⟩,⟨⟨Z329,Z3863,(R Z7818 u41 41),Z329⟩,⟨(R u32 Z1535 32),Z5543,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R Z2240 u75 75),(R (R Z6282 u11 11) u75 75),(R Z2240 u75 75),(R Z2240 u75 75)⟩,⟨Z3016,(R Z7116 u85 85),Z3016,Z3016⟩⟩,⟨⟨Z671,Z4767,Z671,Z671⟩,⟨Z1749,Z5739,Z1749,Z1749⟩,⟨(R u112 Z2385 112),Z6568,(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3158,(R Z7255 u10 10),Z3158,Z3158⟩⟩,⟨⟨(R u83 Z1019 83),Z5087,(R u83 Z1019 83),(R u83 Z1019 83)⟩,⟨Z1911,Z5839,Z1911,Z1911⟩,⟨(R u55 (R u49 Z2586 49) 55),(R Z6785 u13 13),(R u55 (R u49 Z2586 49) 55),(R u55 (R u49 Z2586 49) 55)⟩,⟨Z3385,(R (R (R Z7378 u11 11) u41 41) u75 75),Z3385,Z3385⟩⟩⟩,⟨⟨⟨Z175,Z3710,(R (R Z7660 u41 41) u85 85),Z175⟩,⟨Z1347,Z5431,Z1347,Z1347⟩,⟨(R u112 Z2071 112),(R Z6124 u85 85),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R u55 Z2807 55),Z7015,(R u55 Z2807 55),(R u55 Z2807 55)⟩⟩,⟨⟨Z351,Z4044,Z351,Z351⟩,⟨(R u32 Z1578 32),Z5580,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u112 Z2275 112),(R Z6332 u13 13),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨(R Z3051 u121 121),(R Z7153 u41 41),(R Z3051 u121 121),(R Z3051 u121 121)⟩⟩,⟨⟨(R Z748 u13 13),Z4822,(R Z748 u13 13),(R Z748 u13 13)⟩,⟨Z1800,Z5761,Z1800,Z1800⟩,⟨(R u48 Z2411 48),Z6612,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3194,(R (R (R (R Z7295 u11 11) u13 13) u75 75) u85 85),Z3194,Z3194⟩⟩,⟨⟨(R (R Z1068 u5 5) u17 17),Z5164,(R (R Z1068 u5 5) u17 17),(R (R Z1068 u5 5) u17 17)⟩,⟨Z1950,Z5865,Z1950,Z1950⟩,⟨Z2648,Z6854,Z2648,Z2648⟩,⟨Z3452,(R Z7406 u13 13),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3767,Z7742,(R u65 Z233 65)⟩,⟨(R u32 Z1420 32),Z5464,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2165,(R (R (R Z6170 u10 10) u11 11) u75 75),Z2165,Z2165⟩,⟨Z2892,(R (R Z7058 u11 11) u75 75),Z2892,Z2892⟩⟩,⟨⟨Z498,Z4512,Z498,Z498⟩,⟨(R u32 Z1634 32),Z5651,(R u32 Z1634 32),(R u32 Z1634 32)⟩,⟨Z2329,(R Z6376 u41 41),Z2329,Z2329⟩,⟨Z3087,(R (R (R (R Z7181 u10 10) u11 11) u41 41) u75 75),Z3087,Z3087⟩⟩,⟨⟨Z883,Z4900,Z883,Z883⟩,⟨Z1843,Z5786,Z1843,Z1843⟩,⟨(R u48 Z2463 48),Z6708,(R u48 Z2463 48),(R u48 Z2463 48)⟩,⟨Z3250,(R (R Z7318 u11 11) u75 75),Z3250,Z3250⟩⟩,⟨⟨Z1141,Z5225,Z1141,Z1141⟩,⟨Z1970,Z5958,Z1970,Z1970⟩,⟨(R Z2678 u114 114),Z6899,(R Z2678 u114 114),(R Z2678 u114 114)⟩,⟨Z3515,(R Z7452 u13 13),Z3515,Z3515⟩⟩⟩,⟨⟨⟨Z288,Z3828,(R Z7777 u41 41),Z288⟩,⟨(R u96 Z1458 96),Z5499,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2185,(R (R (R Z6236 u11 11) u13 13) u75 75),Z2185,Z2185⟩,⟨(R Z2971 u50 50),(R Z7079 u13 13),(R Z2971 u50 50),(R Z2971 u50 50)⟩⟩,⟨⟨(R Z616 u75 75),Z4692,(R Z616 u75 75),(R Z616 u75 75)⟩,⟨(R u96 Z1653 96),Z5704,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨Z2345,(R Z6470 u85 85),Z2345,Z2345⟩,⟨Z3121,(R Z7206 u10 10),Z3121,Z3121⟩⟩,⟨⟨(R u83 Z972 83),Z5028,(R u83 Z972 83),(R u83 Z972 83)⟩,⟨Z1865,Z5814,Z1865,Z1865⟩,⟨(R u112 Z2483 112),(R (R Z6749 u10 10) u13 13),(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3326,(R (R Z7359 u11 11) u75 75),Z3326,Z3326⟩⟩,⟨⟨(R u32 Z1209 32),Z5323,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u55 Z1993 55),Z6010,(R u55 Z1993 55),(R u55 Z1993 55)⟩,⟨(R (R Z2731 u85 85) u119 119),(R (R (R Z6925 u11 11) u41 41) u75 75),(R (R Z2731 u85 85) u119 119),(R (R Z2731 u85 85) u119 119)⟩,⟨Z3615,(R Z7487 u13 13),Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z127 65),Z3658,Z7556,(R u65 Z127 65)⟩,⟨(R u25 (R u9 Z1260 9) 25),Z5396,(R u25 (R u9 Z1260 9) 25),(R u25 (R u9 Z1260 9) 25)⟩,⟨(R u48 Z2041 48),(R Z6076 u41 41),(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R Z2783 u114 114),(R (R Z6975 u41 41) u85 85),(R Z2783 u114 114),(R Z2783 u114 114)⟩⟩,⟨⟨Z333,Z3870,(R Z7825 u41 41),Z333⟩,⟨(R u96 Z1549 96),Z5550,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u48 Z2247 48),(R (R Z6292 u11 11) u75 75),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3023,Z7131,Z3023,Z3023⟩⟩,⟨⟨(R Z695 u13 13),Z4802,(R Z695 u13 13),(R Z695 u13 13)⟩,⟨(R (R Z1763 u66 66) u114 114),Z5746,(R (R Z1763 u66 66) u114 114),(R (R Z1763 u66 66) u114 114)⟩,⟨(R u112 Z2389 112),Z6578,(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3166,(R Z7259 u10 10),Z3166,Z3166⟩⟩,⟨⟨(R u83 Z1024 83),Z5101,(R u83 Z1024 83),(R u83 Z1024 83)⟩,⟨Z1920,Z5849,Z1920,Z1920⟩,⟨(R u113 Z2604 113),(R Z6799 u41 41),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3393,(R (R Z7383 u11 11) u75 75),Z3393,Z3393⟩⟩⟩,⟨⟨⟨Z185,Z3733,(R Z7665 u85 85),Z185⟩,⟨Z1353,Z5435,Z1353,Z1353⟩,⟨Z2110,Z6136,Z2110,Z2110⟩,⟨(R u55 Z2813 55),(R Z7020 u41 41),(R u55 Z2813 55),(R u55 Z2813 55)⟩⟩,⟨⟨Z375,Z4160,Z375,Z375⟩,⟨(R u96 Z1599 96),Z5585,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u112 Z2285 112),(R Z6344 u13 13),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3056,Z7164,Z3056,Z3056⟩⟩,⟨⟨(R Z773 u75 75),Z4859,(R Z773 u75 75),(R Z773 u75 75)⟩,⟨Z1813,Z5767,Z1813,Z1813⟩,⟨(R u112 Z2431 112),(R Z6632 u41 41),(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3205,(R (R (R (R Z7300 u11 11) u13 13) u41 41) u75 75),Z3205,Z3205⟩⟩,⟨⟨Z1102,Z5179,Z1102,Z1102⟩,⟨Z1955,Z5869,Z1955,Z1955⟩,⟨(R Z2652 u50 50),(R Z6866 u41 41),(R Z2652 u50 50),(R Z2652 u50 50)⟩,⟨Z3458,(R (R Z7425 u13 13) u85 85),Z3458,Z3458⟩⟩⟩,⟨⟨⟨Z261,Z3774,(R Z7748 u41 41),Z261⟩,⟨(R u32 Z1430 32),Z5470,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2169,(R Z6194 u10 10),Z2169,Z2169⟩,⟨(R u49 Z2904 49),(R (R Z7062 u11 11) u75 75),(R u49 Z2904 49),(R u49 Z2904 49)⟩⟩,⟨⟨(R (R Z507 u66 66) u73 73),Z4568,(R (R Z507 u66 66) u73 73),(R (R Z507 u66 66) u73 73)⟩,⟨(R u32 Z1640 32),Z5664,(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨Z2333,Z6391,Z2333,Z2333⟩,⟨Z3103,(R (R (R Z7186 u10 10) u11 11) u75 75),Z3103,Z3103⟩⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z4920,(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨Z1847,Z5793,Z1847,Z1847⟩,⟨(R u48 Z2471 48),Z6722,(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨(R Z3262 u119 119),(R (R (R Z7335 u11 11) u75 75) u85 85),(R Z3262 u119 119),(R Z3262 u119 119)⟩⟩,⟨⟨(R Z1145 u85 85),Z5267,(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨Z1974,(R (R Z5968 u11 11) u75 75),Z1974,Z1974⟩,⟨(R u49 Z2686 49),(R Z6903 u10 10),(R u49 Z2686 49),(R u49 Z2686 49)⟩,⟨Z3524,(R Z7458 u13 13),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R Z295 u66 66),Z3832,Z7785,(R Z295 u66 66)⟩,⟨(R u25 Z1484 25),Z5504,(R u25 Z1484 25),(R u25 Z1484 25)⟩,⟨(R Z2214 u11 11),(R (R Z6254 u11 11) u75 75),(R Z2214 u11 11),(R Z2214 u11 11)⟩,⟨(R (R Z2994 u114 114) u121 121),Z7085,(R (R Z2994 u114 114) u121 121),(R (R Z2994 u114 114) u121 121)⟩⟩,⟨⟨Z652,Z4728,Z652,Z652⟩,⟨(R u96 Z1657 96),Z5713,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u48 Z2351 48),(R Z6488 u85 85),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3133,(R Z7214 u10 10),Z3133,Z3133⟩⟩,⟨⟨(R u83 (R Z984 u81 81) 83),Z5036,(R u83 (R Z984 u81 81) 83),(R u83 (R Z984 u81 81) 83)⟩,⟨Z1871,Z5824,Z1871,Z1871⟩,⟨(R u49 Z2495 49),(R (R Z6757 u10 10) u41 41),(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3335,(R (R (R Z7363 u11 11) u41 41) u75 75),Z3335,Z3335⟩⟩,⟨⟨(R u32 Z1216 32),Z5337,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z2010,Z6028,Z2010,Z2010⟩,⟨Z2750,(R (R Z6930 u11 11) u75 75),Z2750,Z2750⟩,⟨Z3619,(R Z7510 u85 85),Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨Z159,Z3665,(R Z7643 u85 85),Z159⟩,⟨(R u25 Z1267 25),Z5411,(R u25 Z1267 25),(R u25 Z1267 25)⟩,⟨(R u48 Z2048 48),Z6096,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R u55 Z2792 55),(R Z7002 u41 41),(R u55 Z2792 55),(R u55 Z2792 55)⟩⟩,⟨⟨Z341,Z3877,(R Z7832 u41 41),Z341⟩,⟨(R u96 Z1559 96),Z5561,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u48 Z2254 48),(R Z6315 u13 13),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3032,(R Z7138 u41 41),Z3032,Z3032⟩⟩,⟨⟨Z704,Z4807,Z704,Z704⟩,⟨(R Z1786 u33 33),Z5750,(R Z1786 u33 33),(R Z1786 u33 33)⟩,⟨(R u48 Z2403 48),Z6590,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3181,(R Z7269 u10 10),Z3181,Z3181⟩⟩,⟨⟨Z1029,Z5146,Z1029,Z1029⟩,⟨Z1927,Z5853,Z1927,Z1927⟩,⟨(R u113 (R u83 Z2617 83) 113),(R Z6824 u85 85),(R u113 (R u83 Z2617 83) 113),(R u113 (R u83 Z2617 83) 113)⟩,⟨Z3399,(R (R Z7389 u11 11) u75 75),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R Z189 u66 66),Z3758,(R (R Z7670 u41 41) u85 85),(R Z189 u66 66)⟩,⟨(R Z1357 u89 89),Z5439,(R Z1357 u89 89),(R Z1357 u89 89)⟩,⟨(R (R Z2135 u73 73) u121 121),(R Z6144 u41 41),(R (R Z2135 u73 73) u121 121),(R (R Z2135 u73 73) u121 121)⟩,⟨(R u55 Z2847 55),(R Z7039 u10 10),(R u55 Z2847 55),(R u55 Z2847 55)⟩⟩,⟨⟨Z380,Z4184,Z380,Z380⟩,⟨(R u96 Z1603 96),Z5616,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨Z2303,(R Z6354 u85 85),Z2303,Z2303⟩,⟨Z3067,Z7171,Z3067,Z3067⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4864,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1818,Z5776,Z1818,Z1818⟩,⟨(R u112 Z2435 112),Z6656,(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3210,(R (R (R Z7305 u11 11) u13 13) u75 75),Z3210,Z3210⟩⟩,⟨⟨Z1117,Z5187,Z1117,Z1117⟩,⟨Z1959,Z5882,Z1959,Z1959⟩,⟨Z2664,(R Z6886 u13 13),Z2664,Z2664⟩,⟨Z3467,(R (R Z7431 u13 13) u85 85),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R (R Z270 u2 2) u5 5),Z3810,(R Z7753 u41 41),(R (R Z270 u2 2) u5 5)⟩,⟨(R u96 Z1444 96),Z5478,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2176,(R (R Z6206 u10 10) u41 41),Z2176,Z2176⟩,⟨Z2947,(R (R Z7067 u11 11) u75 75),Z2947,Z2947⟩⟩,⟨⟨Z565,Z4600,Z565,Z565⟩,⟨(R u96 Z1645 96),Z5679,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨Z2337,Z6400,Z2337,Z2337⟩,⟨Z3108,(R (R Z7192 u10 10) u13 13),Z3108,Z3108⟩⟩,⟨⟨(R (R (R Z932 u66 66) u81 81) u114 114),Z5001,(R (R (R Z932 u66 66) u81 81) u114 114),(R (R (R Z932 u66 66) u81 81) u114 114)⟩,⟨Z1852,Z5803,Z1852,Z1852⟩,⟨(R u112 Z2475 112),(R Z6733 u13 13),(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨(R u48 (R u32 Z3283 32) 48),(R (R (R Z7340 u11 11) u75 75) u85 85),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨(R u55 Z1152 55),Z5276,(R u55 Z1152 55),(R u55 Z1152 55)⟩,⟨Z1978,Z5990,Z1978,Z1978⟩,⟨(R u55 (R u49 Z2693 49) 55),(R (R Z6910 u10 10) u41 41),(R u55 (R u49 Z2693 49) 55),(R u55 (R u49 Z2693 49) 55)⟩,⟨Z3533,(R (R Z7469 u13 13) u41 41),Z3533,Z3533⟩⟩⟩,⟨⟨⟨Z300,Z3852,(R Z7802 u41 41),Z300⟩,⟨(R (R Z1514 u85 85) u89 89),Z5508,(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,⟨Z2226,(R (R Z6262 u11 11) u75 75),Z2226,Z2226⟩,⟨(R Z2998 u114 114),Z7090,(R Z2998 u114 114),(R Z2998 u114 114)⟩⟩,⟨⟨Z659,Z4742,Z659,Z659⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5720,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u48 Z2361 48),Z6540,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3147,(R (R (R Z7231 u10 10) u41 41) u85 85),Z3147,Z3147⟩⟩,⟨⟨Z989,Z5043,Z989,Z989⟩,⟨(R (R Z1896 u5 5) u33 33),Z5830,(R (R Z1896 u5 5) u33 33),(R (R Z1896 u5 5) u33 33)⟩,⟨(R u113 Z2511 113),(R (R Z6771 u11 11) u75 75),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3351,(R (R Z7369 u11 11) u75 75),Z3351,Z3351⟩⟩,⟨⟨(R u96 Z1229 96),Z5362,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2021,(R (R Z6038 u11 11) u75 75),Z2021,Z2021⟩,⟨(R Z2757 u50 50),(R (R Z6939 u13 13) u41 41),(R Z2757 u50 50),(R Z2757 u50 50)⟩,⟨Z3635,Z7526,Z3635,Z3635⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z27 65),Z3644,Z7536,(R u65 Z27 65)⟩,⟨(R u96 Z1242 96),Z5374,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R Z2028 u119 119),Z6062,(R Z2028 u119 119),(R Z2028 u119 119)⟩,⟨Z2768,Z6949,Z2768,Z2768⟩⟩,⟨⟨(R (R Z322 u3 3) u5 5),Z3860,Z7811,(R (R Z322 u3 3) u5 5)⟩,⟨(R u32 Z1523 32),Z5538,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R Z2237 u75 75),(R (R Z6272 u11 11) u75 75),(R Z2237 u75 75),(R Z2237 u75 75)⟩,⟨Z3006,(R Z7110 u85 85),Z3006,Z3006⟩⟩,⟨⟨(R Z667 u73 73),Z4758,(R Z667 u73 73),(R Z667 u73 73)⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),Z5730,(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2376 112),Z6552,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3155,(R Z7249 u10 10),Z3155,Z3155⟩⟩,⟨⟨(R u83 Z1016 83),Z5056,(R u83 Z1016 83),(R u83 Z1016 83)⟩,⟨Z1905,Z5835,Z1905,Z1905⟩,⟨(R u55 (R u49 Z2576 49) 55),(R (R Z6778 u11 11) u75 75),(R u55 (R u49 Z2576 49) 55),(R u55 (R u49 Z2576 49) 55)⟩,⟨Z3378,(R (R Z7375 u11 11) u75 75),Z3378,Z3378⟩⟩⟩,⟨⟨⟨Z172,Z3675,(R Z7652 u85 85),Z172⟩,⟨(R u25 Z1312 25),Z5423,(R u25 Z1312 25),(R u25 Z1312 25)⟩,⟨(R u112 Z2065 112),(R Z6112 u13 13),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R u55 Z2797 55),Z7010,(R u55 Z2797 55),(R u55 Z2797 55)⟩⟩,⟨⟨Z348,Z3882,Z348,Z348⟩,⟨(R u32 Z1574 32),Z5574,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u112 Z2269 112),(R (R Z6324 u13 13) u41 41),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨(R Z3047 u121 121),Z7150,(R Z3047 u121 121),(R Z3047 u121 121)⟩⟩,⟨⟨Z721,Z4812,Z721,Z721⟩,⟨Z1797,Z5758,Z1797,Z1797⟩,⟨(R u48 Z2408 48),(R Z6604 u41 41),(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3191,(R Z7282 u10 10),Z3191,Z3191⟩⟩,⟨⟨(R Z1064 u17 17),Z5153,(R Z1064 u17 17),(R Z1064 u17 17)⟩,⟨Z1934,Z5862,Z1934,Z1934⟩,⟨Z2645,(R Z6849 u41 41),Z2645,Z2645⟩,⟨Z3437,(R (R Z7399 u13 13) u85 85),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3763,(R Z7734 u41 41),(R u65 Z225 65)⟩,⟨(R u83 Z1404 83),Z5454,(R u83 Z1404 83),(R u83 Z1404 83)⟩,⟨(R (R Z2159 u10 10) u41 41),Z6160,(R (R Z2159 u10 10) u41 41),(R (R Z2159 u10 10) u41 41)⟩,⟨(R Z2888 u119 119),(R (R (R Z7053 u11 11) u13 13) u75 75),(R Z2888 u119 119),(R Z2888 u119 119)⟩⟩,⟨⟨Z404,Z4340,Z404,Z404⟩,⟨(R u96 Z1608 96),Z5643,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨Z2326,Z6372,Z2326,Z2326⟩,⟨Z3080,(R (R (R Z7178 u10 10) u11 11) u75 75),Z3080,Z3080⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4885,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1834,Z5783,Z1834,Z1834⟩,⟨(R u48 Z2459 48),Z6684,(R u48 Z2459 48),(R u48 Z2459 48)⟩,⟨(R u55 Z3229 55),(R (R Z7312 u11 11) u75 75),(R u55 Z3229 55),(R u55 Z3229 55)⟩⟩,⟨⟨Z1138,Z5209,Z1138,Z1138⟩,⟨Z1967,Z5934,Z1967,Z1967⟩,⟨(R Z2675 u114 114),(R Z6894 u41 41),(R Z2675 u114 114),(R Z2675 u114 114)⟩,⟨Z3496,(R Z7448 u13 13),Z3496,Z3496⟩⟩⟩,⟨⟨⟨Z282,Z3824,Z7774,Z282⟩,⟨(R u96 Z1452 96),Z5486,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2182,(R Z6228 u10 10),Z2182,Z2182⟩,⟨(R Z2967 u50 50),(R (R Z7075 u13 13) u41 41),(R Z2967 u50 50),(R Z2967 u50 50)⟩⟩,⟨⟨Z606,Z4652,Z606,Z606⟩,⟨(R u96 Z1650 96),Z5697,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨Z2342,(R Z6464 u85 85),Z2342,Z2342⟩,⟨Z3117,(R (R Z7200 u10 10) u13 13),Z3117,Z3117⟩⟩,⟨⟨(R u83 Z969 83),Z5017,(R u83 Z969 83),(R u83 Z969 83)⟩,⟨Z1859,Z5811,Z1859,Z1859⟩,⟨(R u112 Z2480 112),Z6745,(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨(R u112 (R u96 Z3310 96) 112),(R (R (R Z7355 u11 11) u41 41) u75 75),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨(R u83 Z1191 83),Z5311,(R u83 Z1191 83),(R u83 Z1191 83)⟩,⟨Z1990,Z6000,Z1990,Z1990⟩,⟨(R u113 Z2712 113),(R (R Z6922 u11 11) u75 75),(R u113 Z2712 113),(R u113 Z2712 113)⟩,⟨Z3564,(R Z7481 u13 13),Z3564,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨(R u83 (R u65 Z117 65) 83),Z3653,(R Z7549 u41 41),(R u83 (R u65 Z117 65) 83)⟩,⟨(R u25 Z1255 25),Z5389,(R u25 Z1255 25),(R u25 Z1255 25)⟩,⟨(R u48 Z2035 48),Z6072,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z2780,Z6953,Z2780,Z2780⟩⟩,⟨⟨Z330,Z3866,(R Z7821 u41 41),Z330⟩,⟨(R u96 Z1546 96),Z5544,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R Z2241 u75 75),(R (R Z6284 u11 11) u75 75),(R Z2241 u75 75),(R Z2241 u75 75)⟩,⟨Z3018,(R Z7117 u85 85),Z3018,Z3018⟩⟩,⟨⟨(R (R Z692 u10 10) u13 13),Z4774,(R (R Z692 u10 10) u13 13),(R (R Z692 u10 10) u13 13)⟩,⟨(R Z1759 u114 114),Z5743,(R Z1759 u114 114),(R Z1759 u114 114)⟩,⟨(R u112 Z2386 112),Z6570,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3163,(R Z7256 u10 10),Z3163,Z3163⟩⟩,⟨⟨(R u83 Z1021 83),Z5089,(R u83 Z1021 83),(R u83 Z1021 83)⟩,⟨Z1917,Z5842,Z1917,Z1917⟩,⟨(R u55 (R u49 Z2587 49) 55),(R Z6787 u13 13),(R u55 (R u49 Z2587 49) 55),(R u55 (R u49 Z2587 49) 55)⟩,⟨Z3388,(R (R (R Z7380 u11 11) u41 41) u75 75),Z3388,Z3388⟩⟩⟩,⟨⟨⟨Z176,Z3715,(R Z7661 u85 85),Z176⟩,⟨Z1348,Z5432,Z1348,Z1348⟩,⟨(R u112 Z2073 112),Z6130,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R u55 Z2808 55),(R Z7016 u41 41),(R u55 Z2808 55),(R u55 Z2808 55)⟩⟩,⟨⟨Z352,Z4124,Z352,Z352⟩,⟨(R u32 Z1580 32),Z5581,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u112 Z2279 112),(R Z6340 u13 13),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3052,(R Z7155 u41 41),Z3052,Z3052⟩⟩,⟨⟨(R Z749 u11 11),Z4825,(R Z749 u11 11),(R Z749 u11 11)⟩,⟨Z1801,Z5764,Z1801,Z1801⟩,⟨(R u112 Z2428 112),Z6620,(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3201,(R (R (R Z7297 u11 11) u13 13) u75 75),Z3201,Z3201⟩⟩,⟨⟨Z1095,Z5168,Z1095,Z1095⟩,⟨Z1951,Z5866,Z1951,Z1951⟩,⟨(R Z2649 u50 50),Z6857,(R Z2649 u50 50),(R Z2649 u50 50)⟩,⟨Z3454,(R Z7409 u13 13),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3769,Z7743,(R u65 Z238 65)⟩,⟨(R u32 Z1424 32),Z5467,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z2166,(R (R (R Z6172 u10 10) u11 11) u75 75),Z2166,Z2166⟩,⟨(R u49 Z2895 49),(R (R Z7059 u11 11) u75 75),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z501,Z4548,Z501,Z501⟩,⟨(R u32 Z1636 32),Z5652,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨Z2330,Z6380,Z2330,Z2330⟩,⟨Z3092,(R (R (R Z7182 u10 10) u11 11) u75 75),Z3092,Z3092⟩⟩,⟨⟨Z894,Z4902,Z894,Z894⟩,⟨Z1844,Z5787,Z1844,Z1844⟩,⟨(R u48 Z2465 48),Z6712,(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨Z3253,(R (R Z7319 u11 11) u75 75),Z3253,Z3253⟩⟩,⟨⟨(R Z1142 u85 85),Z5231,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨Z1971,Z5960,Z1971,Z1971⟩,⟨(R Z2680 u114 114),Z6900,(R Z2680 u114 114),(R Z2680 u114 114)⟩,⟨Z3517,(R (R Z7454 u13 13) u41 41),Z3517,Z3517⟩⟩⟩,⟨⟨⟨Z289,Z3829,(R Z7779 u41 41),Z289⟩,⟨Z1466,Z5501,Z1466,Z1466⟩,⟨Z2188,(R (R Z6238 u11 11) u75 75),Z2188,Z2188⟩,⟨Z2984,(R Z7080 u13 13),Z2984,Z2984⟩⟩,⟨⟨Z617,Z4716,Z617,Z617⟩,⟨(R u96 Z1654 96),Z5706,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨Z2348,(R Z6472 u85 85),Z2348,Z2348⟩,⟨Z3127,(R Z7209 u10 10),Z3127,Z3127⟩⟩,⟨⟨(R u83 Z979 83),Z5029,(R u83 Z979 83),(R u83 Z979 83)⟩,⟨Z1866,Z5815,Z1866,Z1866⟩,⟨(R u112 Z2484 112),(R (R Z6752 u10 10) u85 85),(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3328,(R (R Z7360 u11 11) u75 75),Z3328,Z3328⟩⟩,⟨⟨(R u32 Z1210 32),Z5330,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R u55 Z1996 55),Z6012,(R u55 Z1996 55),(R u55 Z1996 55)⟩,⟨Z2734,(R (R Z6926 u11 11) u75 75),Z2734,Z2734⟩,⟨Z3616,(R Z7488 u13 13),Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R u83 (R u65 Z130 65) 83),Z3660,Z7558,(R u83 (R u65 Z130 65) 83)⟩,⟨(R u25 Z1261 25),Z5408,(R u25 Z1261 25),(R u25 Z1261 25)⟩,⟨(R u48 Z2044 48),Z6080,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R Z2785 u114 114),(R Z6981 u85 85),(R Z2785 u114 114),(R Z2785 u114 114)⟩⟩,⟨⟨Z334,Z3874,(R Z7826 u41 41),Z334⟩,⟨(R u96 Z1556 96),Z5551,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u48 Z2248 48),(R (R Z6304 u13 13) u85 85),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3025,Z7132,Z3025,Z3025⟩⟩,⟨⟨(R Z697 u10 10),Z4803,(R Z697 u10 10),(R Z697 u10 10)⟩,⟨Z1765,Z5747,Z1765,Z1765⟩,⟨(R u112 Z2390 112),Z6580,(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3167,(R Z7262 u10 10),Z3167,Z3167⟩⟩,⟨⟨(R u83 Z1025 83),Z5107,(R u83 Z1025 83),(R u83 Z1025 83)⟩,⟨Z1922,Z5850,Z1922,Z1922⟩,⟨(R u113 (R u83 Z2605 83) 113),Z6805,(R u113 (R u83 Z2605 83) 113),(R u113 (R u83 Z2605 83) 113)⟩,⟨Z3394,(R (R Z7385 u11 11) u75 75),Z3394,Z3394⟩⟩⟩,⟨⟨⟨Z186,Z3735,(R Z7666 u85 85),Z186⟩,⟨(R Z1354 u89 89),Z5436,(R Z1354 u89 89),(R Z1354 u89 89)⟩,⟨(R Z2130 u121 121),Z6138,(R Z2130 u121 121),(R Z2130 u121 121)⟩,⟨Z2840,Z7030,Z2840,Z2840⟩⟩,⟨⟨Z377,Z4164,Z377,Z377⟩,⟨(R u96 Z1600 96),Z5586,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u112 Z2286 112),(R Z6345 u13 13),(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3060,Z7165,Z3060,Z3060⟩⟩,⟨⟨Z774,Z4860,Z774,Z774⟩,⟨Z1814,Z5770,Z1814,Z1814⟩,⟨(R u112 Z2432 112),(R Z6636 u41 41),(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3206,(R (R (R Z7301 u11 11) u13 13) u75 75),Z3206,Z3206⟩⟩,⟨⟨Z1104,Z5182,Z1104,Z1104⟩,⟨Z1956,Z5870,Z1956,Z1956⟩,⟨Z2659,(R Z6868 u41 41),Z2659,Z2659⟩,⟨Z3460,(R (R (R Z7427 u13 13) u41 41) u85 85),Z3460,Z3460⟩⟩⟩,⟨⟨⟨Z262,Z3793,(R Z7749 u41 41),Z262⟩,⟨(R u32 Z1431 32),Z5472,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2170,(R Z6196 u10 10),Z2170,Z2170⟩,⟨(R u49 (R u25 Z2908 25) 49),(R (R Z7063 u11 11) u75 75),(R u49 (R u25 Z2908 25) 49),(R u49 (R u25 Z2908 25) 49)⟩⟩,⟨⟨(R Z508 u73 73),Z4576,(R Z508 u73 73),(R Z508 u73 73)⟩,⟨(R u32 Z1642 32),Z5668,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨Z2334,Z6392,Z2334,Z2334⟩,⟨Z3104,(R (R (R Z7187 u10 10) u11 11) u75 75),Z3104,Z3104⟩⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z4938,(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨Z1848,Z5794,Z1848,Z1848⟩,⟨(R u112 Z2472 112),(R Z6724 u41 41),(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3264,(R (R (R (R Z7336 u11 11) u41 41) u75 75) u85 85),Z3264,Z3264⟩⟩,⟨⟨(R Z1146 u85 85),Z5269,(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨Z1975,(R Z5972 u13 13),Z1975,Z1975⟩,⟨(R u49 Z2687 49),(R (R Z6905 u10 10) u85 85),(R u49 Z2687 49),(R u49 Z2687 49)⟩,⟨Z3525,(R Z7459 u13 13),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R Z296 u66 66),Z3842,Z7788,(R Z296 u66 66)⟩,⟨Z1502,Z5505,Z1502,Z1502⟩,⟨Z2217,(R (R Z6256 u11 11) u75 75),Z2217,Z2217⟩,⟨(R Z2995 u121 121),Z7086,(R Z2995 u121 121),(R Z2995 u121 121)⟩⟩,⟨⟨Z653,Z4732,Z653,Z653⟩,⟨(R u96 Z1658 96),Z5714,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u48 Z2352 48),(R Z6492 u85 85),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3134,(R (R Z7228 u10 10) u85 85),Z3134,Z3134⟩⟩,⟨⟨(R u83 (R Z985 u81 81) 83),Z5038,(R u83 (R Z985 u81 81) 83),(R u83 (R Z985 u81 81) 83)⟩,⟨Z1873,Z5825,Z1873,Z1873⟩,⟨(R u49 Z2496 49),(R (R (R Z6764 u11 11) u13 13) u75 75),(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3337,(R (R Z7364 u11 11) u75 75),Z3337,Z3337⟩⟩,⟨⟨(R u32 Z1218 32),Z5353,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2014,Z6030,Z2014,Z2014⟩,⟨Z2754,(R (R Z6931 u11 11) u75 75),Z2754,Z2754⟩,⟨Z3620,(R Z7511 u85 85),Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨Z160,Z3666,(R Z7644 u85 85),Z160⟩,⟨(R u25 (R u9 Z1270 9) 25),Z5414,(R u25 (R u9 Z1270 9) 25),(R u25 (R u9 Z1270 9) 25)⟩,⟨(R u48 Z2050 48),Z6100,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R u55 Z2793 55),Z7003,(R u55 Z2793 55),(R u55 Z2793 55)⟩⟩,⟨⟨Z342,Z3878,Z7842,Z342⟩,⟨(R u96 Z1560 96),Z5562,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u48 Z2255 48),(R Z6316 u13 13),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3033,Z7139,Z3033,Z3033⟩⟩,⟨⟨Z706,Z4808,Z706,Z706⟩,⟨(R (R Z1788 u3 3) u33 33),Z5751,(R (R Z1788 u3 3) u33 33),(R (R Z1788 u3 3) u33 33)⟩,⟨(R u48 Z2404 48),Z6592,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3182,(R Z7271 u10 10),Z3182,Z3182⟩⟩,⟨⟨Z1030,Z5147,Z1030,Z1030⟩,⟨Z1929,Z5857,Z1929,Z1929⟩,⟨Z2628,(R Z6828 u85 85),Z2628,Z2628⟩,⟨Z3432,(R (R Z7390 u11 11) u75 75),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3759,(R (R Z7671 u41 41) u85 85),(R Z190 u66 66)⟩,⟨(R Z1358 u89 89),Z5440,(R Z1358 u89 89),(R Z1358 u89 89)⟩,⟨Z2136,Z6146,Z2136,Z2136⟩,⟨Z2853,(R Z7043 u10 10),Z2853,Z2853⟩⟩,⟨⟨Z382,Z4232,Z382,Z382⟩,⟨(R u96 Z1604 96),Z5624,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨Z2309,(R Z6356 u85 85),Z2309,Z2309⟩,⟨Z3073,Z7172,Z3073,Z3073⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4867,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1821,Z5779,Z1821,Z1821⟩,⟨(R u112 Z2436 112),Z6664,(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3211,(R (R (R Z7306 u11 11) u13 13) u75 75),Z3211,Z3211⟩⟩,⟨⟨Z1121,Z5188,Z1121,Z1121⟩,⟨Z1960,Z5914,Z1960,Z1960⟩,⟨Z2671,Z6887,Z2671,Z2671⟩,⟨Z3488,(R (R Z7432 u13 13) u85 85),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R (R Z272 u2 2) u5 5),Z3813,Z7767,(R (R Z272 u2 2) u5 5)⟩,⟨(R u96 Z1445 96),Z5479,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2177,(R (R Z6208 u10 10) u41 41),Z2177,Z2177⟩,⟨Z2958,(R Z7068 u13 13),Z2958,Z2958⟩⟩,⟨⟨(R (R Z588 u10 10) u11 11),Z4620,(R (R Z588 u10 10) u11 11),(R (R Z588 u10 10) u11 11)⟩,⟨(R u96 Z1646 96),Z5681,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨Z2338,(R Z6456 u85 85),Z2338,Z2338⟩,⟨Z3109,(R (R Z7193 u10 10) u13 13),Z3109,Z3109⟩⟩,⟨⟨(R (R (R Z933 u66 66) u81 81) u114 114),Z5012,(R (R (R Z933 u66 66) u81 81) u114 114),(R (R (R Z933 u66 66) u81 81) u114 114)⟩,⟨Z1854,Z5807,Z1854,Z1854⟩,⟨(R u112 Z2476 112),Z6738,(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨(R u48 (R u32 Z3284 32) 48),(R (R (R Z7341 u11 11) u75 75) u85 85),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨Z1162,Z5288,Z1162,Z1162⟩,⟨(R u55 Z1980 55),Z5992,(R u55 Z1980 55),(R u55 Z1980 55)⟩,⟨(R u55 (R u49 Z2694 49) 55),(R Z6912 u10 10),(R u55 (R u49 Z2694 49) 55),(R u55 (R u49 Z2694 49) 55)⟩,⟨Z3553,(R (R Z7471 u13 13) u41 41),Z3553,Z3553⟩⟩⟩,⟨⟨⟨Z308,Z3854,Z7803,Z308⟩,⟨(R Z1516 u85 85),Z5526,(R Z1516 u85 85),(R Z1516 u85 85)⟩,⟨Z2227,(R (R Z6264 u11 11) u75 75),Z2227,Z2227⟩,⟨Z2999,Z7092,Z2999,Z2999⟩⟩,⟨⟨Z660,Z4743,Z660,Z660⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5723,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u48 Z2362 48),(R Z6542 u41 41),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3151,(R (R Z7233 u10 10) u85 85),Z3151,Z3151⟩⟩,⟨⟨Z1005,Z5047,Z1005,Z1005⟩,⟨(R (R Z1897 u5 5) u33 33),Z5831,(R (R Z1897 u5 5) u33 33),(R (R Z1897 u5 5) u33 33)⟩,⟨(R u113 Z2513 113),(R (R (R Z6772 u11 11) u41 41) u75 75),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3352,(R (R (R Z7370 u11 11) u41 41) u75 75),Z3352,Z3352⟩⟩,⟨⟨(R u96 Z1235 96),Z5368,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R Z2024 u119 119),(R (R Z6040 u11 11) u75 75),(R Z2024 u119 119),(R Z2024 u119 119)⟩,⟨(R Z2759 u50 50),(R Z6940 u13 13),(R Z2759 u50 50),(R Z2759 u50 50)⟩,⟨Z3637,Z7531,Z3637,Z3637⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z30 65),Z3645,(R Z7539 u41 41),(R u65 Z30 65)⟩,⟨(R u96 Z1244 96),Z5377,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R Z2029 u119 119),Z6063,(R Z2029 u119 119),(R Z2029 u119 119)⟩,⟨Z2770,Z6950,Z2770,Z2770⟩⟩,⟨⟨(R (R Z323 u3 3) u5 5),Z3861,Z7815,(R (R Z323 u3 3) u5 5)⟩,⟨(R u32 Z1532 32),Z5540,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R Z2238 u75 75),(R (R Z6274 u11 11) u75 75),(R Z2238 u75 75),(R Z2238 u75 75)⟩,⟨Z3009,(R (R Z7111 u41 41) u85 85),Z3009,Z3009⟩⟩,⟨⟨(R Z669 u73 73),Z4759,(R Z669 u73 73),(R Z669 u73 73)⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),Z5731,(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2377 112),Z6560,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨(R Z3156 u121 121),(R (R Z7250 u10 10) u41 41),(R Z3156 u121 121),(R Z3156 u121 121)⟩⟩,⟨⟨(R u83 Z1017 83),Z5064,(R u83 Z1017 83),(R u83 Z1017 83)⟩,⟨Z1906,Z5836,Z1906,Z1906⟩,⟨(R u49 Z2577 49),(R (R Z6781 u13 13) u85 85),(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3380,(R (R Z7376 u11 11) u75 75),Z3380,Z3380⟩⟩⟩,⟨⟨⟨Z173,Z3677,(R (R Z7653 u41 41) u85 85),Z173⟩,⟨(R u25 Z1316 25),Z5427,(R u25 Z1316 25),(R u25 Z1316 25)⟩,⟨(R u112 Z2067 112),Z6114,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R u55 Z2804 55),Z7011,(R u55 Z2804 55),(R u55 Z2804 55)⟩⟩,⟨⟨Z349,Z3885,Z349,Z349⟩,⟨(R u32 Z1575 32),Z5576,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u112 Z2273 112),(R Z6326 u13 13),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨(R Z3048 u121 121),Z7151,(R Z3048 u121 121),(R Z3048 u121 121)⟩⟩,⟨⟨Z723,Z4816,Z723,Z723⟩,⟨Z1798,Z5759,Z1798,Z1798⟩,⟨(R u48 Z2409 48),Z6606,(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3192,(R Z7286 u10 10),Z3192,Z3192⟩⟩,⟨⟨(R (R Z1065 u5 5) u17 17),Z5155,(R (R Z1065 u5 5) u17 17),(R (R Z1065 u5 5) u17 17)⟩,⟨Z1943,Z5863,Z1943,Z1943⟩,⟨Z2646,Z6851,Z2646,Z2646⟩,⟨Z3439,(R Z7401 u13 13),Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3764,Z7735,(R u65 Z227 65)⟩,⟨(R (R Z1409 u75 75) u89 89),Z5459,(R (R Z1409 u75 75) u89 89),(R (R Z1409 u75 75) u89 89)⟩,⟨(R Z2162 u10 10),Z6164,(R Z2162 u10 10),(R Z2162 u10 10)⟩,⟨(R Z2890 u119 119),(R (R Z7054 u11 11) u75 75),(R Z2890 u119 119),(R Z2890 u119 119)⟩⟩,⟨⟨Z405,Z4348,Z405,Z405⟩,⟨(R u32 Z1627 32),Z5646,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨Z2327,(R Z6373 u41 41),Z2327,Z2327⟩,⟨Z3081,(R (R (R Z7179 u10 10) u11 11) u75 75),Z3081,Z3081⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4888,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1839,Z5784,Z1839,Z1839⟩,⟨(R u48 Z2461 48),Z6688,(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3234,(R (R (R Z7313 u11 11) u41 41) u75 75),Z3234,Z3234⟩⟩,⟨⟨Z1139,Z5213,Z1139,Z1139⟩,⟨Z1968,Z5942,Z1968,Z1968⟩,⟨(R Z2676 u114 114),Z6895,(R Z2676 u114 114),(R Z2676 u114 114)⟩,⟨Z3510,(R Z7450 u13 13),Z3510,Z3510⟩⟩⟩,⟨⟨⟨Z283,Z3825,Z7775,Z283⟩,⟨(R u96 Z1456 96),Z5487,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2183,(R Z6232 u10 10),Z2183,Z2183⟩,⟨(R Z2968 u50 50),(R Z7076 u13 13),(R Z2968 u50 50),(R Z2968 u50 50)⟩⟩,⟨⟨(R Z612 u75 75),Z4668,(R Z612 u75 75),(R Z612 u75 75)⟩,⟨(R u96 Z1651 96),Z5701,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨Z2343,(R (R Z6466 u41 41) u85 85),Z2343,Z2343⟩,⟨Z3118,(R (R Z7201 u10 10) u13 13),Z3118,Z3118⟩⟩,⟨⟨(R u83 Z970 83),Z5019,(R u83 Z970 83),(R u83 Z970 83)⟩,⟨Z1860,Z5812,Z1860,Z1860⟩,⟨(R u112 Z2481 112),Z6747,(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3318,(R (R Z7356 u11 11) u75 75),Z3318,Z3318⟩⟩,⟨⟨(R (R Z1198 u85 85) u119 119),Z5312,(R (R Z1198 u85 85) u119 119),(R (R Z1198 u85 85) u119 119)⟩,⟨(R u55 Z1991 55),Z6006,(R u55 Z1991 55),(R u55 Z1991 55)⟩,⟨(R u113 Z2713 113),(R (R Z6923 u11 11) u75 75),(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3566,(R Z7482 u13 13),Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z118 65),Z3654,(R Z7551 u41 41),(R u65 Z118 65)⟩,⟨(R u25 (R u9 Z1257 9) 25),Z5393,(R u25 (R u9 Z1257 9) 25),(R u25 (R u9 Z1257 9) 25)⟩,⟨(R u48 Z2038 48),(R Z6073 u41 41),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R Z2781 u114 114),(R Z6973 u85 85),(R Z2781 u114 114),(R Z2781 u114 114)⟩⟩,⟨⟨Z331,Z3868,(R Z7822 u41 41),Z331⟩,⟨(R u96 Z1547 96),Z5547,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2242,(R (R Z6288 u11 11) u75 75),Z2242,Z2242⟩,⟨Z3020,Z7128,Z3020,Z3020⟩⟩,⟨⟨(R (R Z693 u10 10) u13 13),Z4785,(R (R Z693 u10 10) u13 13),(R (R Z693 u10 10) u13 13)⟩,⟨(R (R Z1761 u66 66) u114 114),Z5744,(R (R Z1761 u66 66) u114 114),(R (R Z1761 u66 66) u114 114)⟩,⟨(R u112 Z2387 112),Z6572,(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3164,(R Z7257 u10 10),Z3164,Z3164⟩⟩,⟨⟨(R u83 Z1022 83),Z5091,(R u83 Z1022 83),(R u83 Z1022 83)⟩,⟨Z1918,Z5846,Z1918,Z1918⟩,⟨(R u49 Z2589 49),(R Z6788 u13 13),(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3390,(R (R (R Z7381 u11 11) u41 41) u75 75),Z3390,Z3390⟩⟩⟩,⟨⟨⟨Z177,Z3716,(R Z7662 u85 85),Z177⟩,⟨Z1350,Z5433,Z1350,Z1350⟩,⟨(R u112 Z2074 112),Z6132,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R u55 Z2809 55),(R Z7017 u41 41),(R u55 Z2809 55),(R u55 Z2809 55)⟩⟩,⟨⟨Z353,Z4136,Z353,Z353⟩,⟨(R u32 Z1581 32),Z5582,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u112 Z2280 112),(R Z6341 u13 13),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3054,Z7160,Z3054,Z3054⟩⟩,⟨⟨Z764,Z4848,Z764,Z764⟩,⟨Z1808,Z5765,Z1808,Z1808⟩,⟨(R u112 Z2429 112),Z6624,(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3202,(R (R (R Z7298 u11 11) u13 13) u75 75),Z3202,Z3202⟩⟩,⟨⟨Z1099,Z5174,Z1099,Z1099⟩,⟨Z1953,Z5867,Z1953,Z1953⟩,⟨(R Z2650 u50 50),(R Z6863 u41 41),(R Z2650 u50 50),(R Z2650 u50 50)⟩,⟨Z3455,(R Z7410 u13 13),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R Z244 u85 85),Z3771,Z7745,(R Z244 u85 85)⟩,⟨(R u32 Z1425 32),Z5468,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2167,(R (R Z6174 u10 10) u13 13),Z2167,Z2167⟩,⟨(R u49 Z2898 49),(R (R Z7060 u11 11) u75 75),(R u49 Z2898 49),(R u49 Z2898 49)⟩⟩,⟨⟨Z504,Z4560,Z504,Z504⟩,⟨(R u32 Z1638 32),Z5659,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨Z2331,Z6384,Z2331,Z2331⟩,⟨Z3099,(R (R (R Z7183 u10 10) u11 11) u75 75),Z3099,Z3099⟩⟩,⟨⟨(R (R Z904 u2 2) u17 17),Z4903,(R (R Z904 u2 2) u17 17),(R (R Z904 u2 2) u17 17)⟩,⟨Z1845,Z5788,Z1845,Z1845⟩,⟨(R u48 Z2466 48),Z6713,(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3260,(R (R (R Z7333 u11 11) u75 75) u85 85),Z3260,Z3260⟩⟩,⟨⟨(R Z1143 u85 85),Z5234,(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨Z1972,(R Z5964 u10 10),Z1972,Z1972⟩,⟨Z2681,(R (R (R Z6901 u10 10) u11 11) u75 75),Z2681,Z2681⟩,⟨Z3519,(R Z7455 u13 13),Z3519,Z3519⟩⟩⟩,⟨⟨⟨Z293,Z3830,(R Z7780 u41 41),Z293⟩,⟨(R u25 Z1477 25),Z5502,(R u25 Z1477 25),(R u25 Z1477 25)⟩,⟨Z2189,(R (R (R Z6246 u11 11) u75 75) u85 85),Z2189,Z2189⟩,⟨Z2991,(R Z7081 u13 13),Z2991,Z2991⟩⟩,⟨⟨Z647,Z4720,Z647,Z647⟩,⟨(R u96 Z1655 96),Z5707,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u48 Z2349 48),(R Z6476 u85 85),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3130,(R Z7210 u10 10),Z3130,Z3130⟩⟩,⟨⟨(R u83 Z981 83),Z5032,(R u83 Z981 83),(R u83 Z981 83)⟩,⟨Z1869,Z5816,Z1869,Z1869⟩,⟨(R u112 Z2485 112),(R Z6755 u10 10),(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3331,(R (R Z7361 u11 11) u75 75),Z3331,Z3331⟩⟩,⟨⟨(R u32 Z1212 32),Z5332,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z2004,Z6020,Z2004,Z2004⟩,⟨Z2748,(R (R Z6927 u11 11) u75 75),Z2748,Z2748⟩,⟨Z3617,(R Z7502 u85 85),Z3617,Z3617⟩⟩⟩⟩,⟨⟨⟨⟨Z141,Z3661,Z7560,Z141⟩,⟨(R u25 (R u9 Z1264 9) 25),Z5409,(R u25 (R u9 Z1264 9) 25),(R u25 (R u9 Z1264 9) 25)⟩,⟨(R u48 Z2045 48),Z6084,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R Z2786 u114 114),Z6992,(R Z2786 u114 114),(R Z2786 u114 114)⟩⟩,⟨⟨Z335,Z3875,(R Z7830 u41 41),Z335⟩,⟨(R u96 Z1557 96),Z5555,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u48 Z2249 48),(R Z6310 u13 13),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3030,Z7134,Z3030,Z3030⟩⟩,⟨⟨Z702,Z4804,Z702,Z702⟩,⟨Z1770,Z5748,Z1770,Z1770⟩,⟨Z2401,Z6582,Z2401,Z2401⟩,⟨Z3179,(R Z7263 u10 10),Z3179,Z3179⟩⟩,⟨⟨Z1027,Z5114,Z1027,Z1027⟩,⟨Z1923,Z5851,Z1923,Z1923⟩,⟨(R u113 Z2615 113),(R Z6821 u85 85),(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3395,(R (R Z7386 u11 11) u75 75),Z3395,Z3395⟩⟩⟩,⟨⟨⟨Z187,Z3741,(R (R Z7667 u41 41) u85 85),Z187⟩,⟨(R Z1355 u89 89),Z5437,(R Z1355 u89 89),(R Z1355 u89 89)⟩,⟨(R (R Z2133 u73 73) u121 121),Z6140,(R (R Z2133 u73 73) u121 121),(R (R Z2133 u73 73) u121 121)⟩,⟨(R u55 Z2841 55),(R (R (R Z7037 u10 10) u11 11) u75 75),(R u55 Z2841 55),(R u55 Z2841 55)⟩⟩,⟨⟨Z378,Z4168,Z378,Z378⟩,⟨(R u96 Z1601 96),Z5597,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u112 Z2287 112),(R Z6347 u13 13),(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3061,Z7166,Z3061,Z3061⟩⟩,⟨⟨(R Z775 u75 75),Z4861,(R Z775 u75 75),(R Z775 u75 75)⟩,⟨Z1815,Z5772,Z1815,Z1815⟩,⟨(R u112 Z2433 112),(R Z6648 u41 41),(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3207,(R (R (R Z7302 u11 11) u13 13) u75 75),Z3207,Z3207⟩⟩,⟨⟨Z1105,Z5183,Z1105,Z1105⟩,⟨Z1957,Z5871,Z1957,Z1957⟩,⟨Z2660,Z6882,Z2660,Z2660⟩,⟨Z3462,(R (R Z7428 u13 13) u85 85),Z3462,Z3462⟩⟩⟩,⟨⟨⟨Z263,Z3794,(R Z7751 u41 41),Z263⟩,⟨(R u32 Z1432 32),Z5473,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2171,(R Z6200 u10 10),Z2171,Z2171⟩,⟨(R u49 (R u25 Z2911 25) 49),(R (R Z7065 u11 11) u75 75),(R u49 (R u25 Z2911 25) 49),(R u49 (R u25 Z2911 25) 49)⟩⟩,⟨⟨(R (R Z509 u66 66) u73 73),Z4584,(R (R Z509 u66 66) u73 73),(R (R Z509 u66 66) u73 73)⟩,⟨(R u96 Z1643 96),Z5669,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2335,Z6396,Z2335,Z2335⟩,⟨Z3105,(R (R Z7188 u10 10) u13 13),Z3105,Z3105⟩⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z4953,(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨Z1850,Z5795,Z1850,Z1850⟩,⟨(R u112 Z2473 112),(R Z6731 u10 10),(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨(R u48 (R u32 Z3274 32) 48),(R (R (R Z7337 u11 11) u75 75) u85 85),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨Z1147,Z5270,Z1147,Z1147⟩,⟨Z1976,(R Z5982 u85 85),Z1976,Z1976⟩,⟨(R u49 Z2688 49),(R Z6907 u10 10),(R u49 Z2688 49),(R u49 Z2688 49)⟩,⟨Z3528,(R Z7460 u13 13),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R Z298 u66 66),Z3847,Z7794,(R Z298 u66 66)⟩,⟨Z1508,Z5506,Z1508,Z1508⟩,⟨Z2218,(R (R Z6258 u11 11) u75 75),Z2218,Z2218⟩,⟨(R (R Z2996 u114 114) u121 121),(R Z7088 u41 41),(R (R Z2996 u114 114) u121 121),(R (R Z2996 u114 114) u121 121)⟩⟩,⟨⟨Z654,Z4733,Z654,Z654⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5715,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u48 Z2359 48),Z6534,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3139,(R (R Z7229 u10 10) u85 85),Z3139,Z3139⟩⟩,⟨⟨(R u83 (R Z986 u81 81) 83),Z5040,(R u83 (R Z986 u81 81) 83),(R u83 (R Z986 u81 81) 83)⟩,⟨(R Z1892 u33 33),Z5827,(R Z1892 u33 33),(R Z1892 u33 33)⟩,⟨(R u49 Z2499 49),(R (R Z6765 u11 11) u75 75),(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3339,(R (R Z7365 u11 11) u75 75),Z3339,Z3339⟩⟩,⟨⟨(R u32 Z1219 32),Z5359,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2016,Z6032,Z2016,Z2016⟩,⟨(R Z2755 u50 50),(R (R Z6934 u13 13) u85 85),(R Z2755 u50 50),(R Z2755 u50 50)⟩,⟨Z3632,Z7522,Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨Z161,Z3668,(R (R Z7645 u41 41) u85 85),Z161⟩,⟨(R u25 (R u9 Z1273 9) 25),Z5416,(R u25 (R u9 Z1273 9) 25),(R u25 (R u9 Z1273 9) 25)⟩,⟨(R u112 Z2058 112),(R Z6104 u10 10),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R u55 Z2794 55),Z7004,(R u55 Z2794 55),(R u55 Z2794 55)⟩⟩,⟨⟨Z344,Z3879,Z7852,Z344⟩,⟨(R u96 Z1561 96),Z5563,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u48 Z2259 48),(R Z6319 u13 13),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3035,Z7143,Z3035,Z3035⟩⟩,⟨⟨Z714,Z4809,Z714,Z714⟩,⟨(R (R Z1789 u3 3) u33 33),Z5752,(R (R Z1789 u3 3) u33 33),(R (R Z1789 u3 3) u33 33)⟩,⟨(R u48 Z2405 48),Z6594,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3184,(R (R Z7273 u10 10) u41 41),Z3184,Z3184⟩⟩,⟨⟨Z1031,Z5149,Z1031,Z1031⟩,⟨Z1930,Z5858,Z1930,Z1930⟩,⟨Z2633,Z6839,Z2633,Z2633⟩,⟨Z3433,(R (R Z7395 u11 11) u75 75),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3760,(R (R Z7672 u41 41) u85 85),(R Z191 u66 66)⟩,⟨Z1359,Z5441,Z1359,Z1359⟩,⟨Z2150,Z6148,Z2150,Z2150⟩,⟨Z2866,(R Z7045 u10 10),Z2866,Z2866⟩⟩,⟨⟨Z383,Z4248,Z383,Z383⟩,⟨(R u96 Z1605 96),Z5628,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R (R Z2317 u13 13) u41 41),Z6362,(R (R Z2317 u13 13) u41 41),(R (R Z2317 u13 13) u41 41)⟩,⟨Z3075,(R (R (R (R Z7173 u10 10) u11 11) u13 13) u75 75),Z3075,Z3075⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4875,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1822,Z5780,Z1822,Z1822⟩,⟨(R u112 Z2437 112),Z6668,(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨(R u55 Z3222 55),(R (R (R Z7308 u11 11) u75 75) u85 85),(R u55 Z3222 55),(R u55 Z3222 55)⟩⟩,⟨⟨Z1133,Z5189,Z1133,Z1133⟩,⟨Z1962,Z5918,Z1962,Z1962⟩,⟨Z2672,(R Z6889 u85 85),Z2672,Z2672⟩,⟨Z3489,(R (R Z7433 u13 13) u85 85),Z3489,Z3489⟩⟩⟩,⟨⟨⟨Z276,Z3820,(R Z7769 u41 41),Z276⟩,⟨(R u96 Z1446 96),Z5480,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2178,(R Z6212 u10 10),Z2178,Z2178⟩,⟨Z2959,(R (R Z7070 u13 13) u85 85),Z2959,Z2959⟩⟩,⟨⟨(R Z590 u11 11),Z4624,(R Z590 u11 11),(R Z590 u11 11)⟩,⟨(R u96 Z1647 96),Z5684,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨Z2339,(R Z6458 u85 85),Z2339,Z2339⟩,⟨Z3111,(R (R (R Z7195 u10 10) u13 13) u41 41),Z3111,Z3111⟩⟩,⟨⟨(R (R (R Z934 u66 66) u81 81) u114 114),Z5013,(R (R (R Z934 u66 66) u81 81) u114 114),(R (R (R Z934 u66 66) u81 81) u114 114)⟩,⟨Z1856,Z5808,Z1856,Z1856⟩,⟨(R u112 Z2477 112),Z6740,(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨(R u112 (R u96 Z3300 96) 112),(R (R (R Z7342 u11 11) u75 75) u85 85),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨(R u55 Z1163 55),Z5291,(R u55 Z1163 55),(R u55 Z1163 55)⟩,⟨Z1981,Z5994,Z1981,Z1981⟩,⟨(R u49 Z2698 49),(R Z6916 u10 10),(R u49 Z2698 49),(R u49 Z2698 49)⟩,⟨Z3557,(R (R Z7472 u13 13) u41 41),Z3557,Z3557⟩⟩⟩,⟨⟨⟨Z309,Z3855,Z7805,Z309⟩,⟨Z1519,Z5529,Z1519,Z1519⟩,⟨Z2229,(R (R (R Z6266 u11 11) u41 41) u75 75),Z2229,Z2229⟩,⟨Z3000,Z7094,Z3000,Z3000⟩⟩,⟨⟨Z664,Z4745,Z664,Z664⟩,⟨Z1712,Z5724,Z1712,Z1712⟩,⟨(R u48 Z2363 48),(R Z6544 u41 41),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨(R Z3152 u121 121),(R (R Z7236 u10 10) u85 85),(R Z3152 u121 121),(R Z3152 u121 121)⟩⟩,⟨⟨Z1009,Z5052,Z1009,Z1009⟩,⟨Z1899,Z5832,Z1899,Z1899⟩,⟨(R u113 Z2516 113),(R (R Z6774 u11 11) u75 75),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3357,(R (R Z7371 u11 11) u75 75),Z3357,Z3357⟩⟩,⟨⟨(R u96 Z1236 96),Z5371,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2025,(R Z6044 u13 13),Z2025,Z2025⟩,⟨Z2762,(R Z6941 u13 13),Z2762,Z2762⟩,⟨Z3639,(R Z7532 u41 41),Z3639,Z3639⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u73 73) u81 81),Z3649,(R Z7546 u41 41),(R (R (R (R u65 Z34 65) u66 66) u73 73) u81 81)⟩,⟨(R u96 Z1245 96),Z5381,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2030,Z6064,Z2030,Z2030⟩,⟨Z2774,Z6951,Z2774,Z2774⟩⟩,⟨⟨(R (R Z326 u3 3) u5 5),Z3862,Z7816,(R (R Z326 u3 3) u5 5)⟩,⟨(R u32 Z1534 32),Z5541,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R Z2239 u75 75),(R (R Z6276 u11 11) u75 75),(R Z2239 u75 75),(R Z2239 u75 75)⟩,⟨Z3011,(R Z7113 u85 85),Z3011,Z3011⟩⟩,⟨⟨(R Z670 u73 73),Z4760,(R Z670 u73 73),(R Z670 u73 73)⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),Z5734,(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,⟨(R u112 Z2378 112),Z6564,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨(R Z3157 u121 121),(R Z7252 u10 10),(R Z3157 u121 121),(R Z3157 u121 121)⟩⟩,⟨⟨(R u83 Z1018 83),Z5072,(R u83 Z1018 83),(R u83 Z1018 83)⟩,⟨Z1907,Z5837,Z1907,Z1907⟩,⟨(R u49 Z2578 49),(R Z6784 u13 13),(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3384,(R (R (R Z7377 u11 11) u41 41) u75 75),Z3384,Z3384⟩⟩⟩,⟨⟨⟨Z174,Z3708,(R Z7659 u85 85),Z174⟩,⟨(R Z1333 u10 10),Z5430,(R Z1333 u10 10),(R Z1333 u10 10)⟩,⟨(R u112 Z2070 112),Z6116,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R u55 Z2805 55),Z7013,(R u55 Z2805 55),(R u55 Z2805 55)⟩⟩,⟨⟨Z350,Z3886,Z350,Z350⟩,⟨(R u32 Z1576 32),Z5577,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u112 Z2274 112),(R Z6328 u13 13),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨(R Z3049 u121 121),(R Z7152 u41 41),(R Z3049 u121 121),(R Z3049 u121 121)⟩⟩,⟨⟨(R (R Z747 u11 11) u13 13),Z4818,(R (R Z747 u11 11) u13 13),(R (R Z747 u11 11) u13 13)⟩,⟨Z1799,Z5760,Z1799,Z1799⟩,⟨(R u48 Z2410 48),Z6608,(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3193,(R (R (R Z7293 u11 11) u13 13) u75 75),Z3193,Z3193⟩⟩,⟨⟨(R (R Z1067 u5 5) u17 17),Z5156,(R (R Z1067 u5 5) u17 17),(R (R Z1067 u5 5) u17 17)⟩,⟨Z1945,Z5864,Z1945,Z1945⟩,⟨Z2647,Z6853,Z2647,Z2647⟩,⟨Z3451,(R Z7402 u13 13),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3765,(R Z7741 u41 41),(R u65 Z231 65)⟩,⟨(R u32 Z1418 32),Z5463,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨Z2164,Z6168,Z2164,Z2164⟩,⟨(R Z2891 u119 119),(R (R (R Z7056 u11 11) u75 75) u85 85),(R Z2891 u119 119),(R Z2891 u119 119)⟩⟩,⟨⟨Z497,Z4384,Z497,Z497⟩,⟨(R u32 Z1631 32),Z5649,(R u32 Z1631 32),(R u32 Z1631 32)⟩,⟨Z2328,(R Z6375 u41 41),Z2328,Z2328⟩,⟨Z3086,(R (R (R Z7180 u10 10) u11 11) u75 75),Z3086,Z3086⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4899,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1840,Z5785,Z1840,Z1840⟩,⟨(R u48 Z2462 48),Z6704,(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3249,(R (R Z7317 u11 11) u75 75),Z3249,Z3249⟩⟩,⟨⟨Z1140,Z5217,Z1140,Z1140⟩,⟨Z1969,Z5946,Z1969,Z1969⟩,⟨(R Z2677 u114 114),Z6896,(R Z2677 u114 114),(R Z2677 u114 114)⟩,⟨Z3512,(R Z7451 u13 13),Z3512,Z3512⟩⟩⟩,⟨⟨⟨Z287,Z3827,(R Z7776 u41 41),Z287⟩,⟨(R u96 Z1457 96),Z5493,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2184,(R (R (R Z6234 u11 11) u13 13) u75 75),Z2184,Z2184⟩,⟨(R Z2970 u50 50),(R Z7077 u13 13),(R Z2970 u50 50),(R Z2970 u50 50)⟩⟩,⟨⟨(R Z614 u75 75),Z4688,(R Z614 u75 75),(R Z614 u75 75)⟩,⟨(R u96 Z1652 96),Z5702,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨Z2344,(R (R Z6468 u41 41) u85 85),Z2344,Z2344⟩,⟨Z3120,(R (R Z7203 u10 10) u85 85),Z3120,Z3120⟩⟩,⟨⟨(R u83 Z971 83),Z5020,(R u83 Z971 83),(R u83 Z971 83)⟩,⟨Z1863,Z5813,Z1863,Z1863⟩,⟨(R u112 Z2482 112),(R (R (R Z6748 u10 10) u11 11) u75 75),(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3322,(R (R Z7357 u11 11) u75 75),Z3322,Z3322⟩⟩,⟨⟨(R u32 Z1203 32),Z5314,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z1992,Z6008,Z1992,Z1992⟩,⟨(R u113 Z2724 113),(R (R Z6924 u11 11) u75 75),(R u113 Z2724 113),(R u113 Z2724 113)⟩,⟨Z3613,(R Z7486 u13 13),Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u83 (R u65 Z126 65) 83),Z3656,Z7554,(R u83 (R u65 Z126 65) 83)⟩,⟨(R u25 Z1258 25),Z5394,(R u25 Z1258 25),(R u25 Z1258 25)⟩,⟨(R u48 Z2039 48),(R Z6074 u41 41),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R Z2782 u114 114),(R Z6974 u85 85),(R Z2782 u114 114),(R Z2782 u114 114)⟩⟩,⟨⟨Z332,Z3869,(R Z7824 u41 41),Z332⟩,⟨(R u96 Z1548 96),Z5548,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u48 Z2243 48),(R (R Z6290 u11 11) u75 75),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3021,Z7129,Z3021,Z3021⟩⟩,⟨⟨(R (R Z694 u10 10) u13 13),Z4800,(R (R Z694 u10 10) u13 13),(R (R Z694 u10 10) u13 13)⟩,⟨(R (R Z1762 u66 66) u114 114),Z5745,(R (R Z1762 u66 66) u114 114),(R (R Z1762 u66 66) u114 114)⟩,⟨(R u112 Z2388 112),(R Z6576 u41 41),(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3165,(R (R Z7258 u10 10) u41 41),Z3165,Z3165⟩⟩,⟨⟨(R u83 Z1023 83),Z5100,(R u83 Z1023 83),(R u83 Z1023 83)⟩,⟨Z1919,Z5848,Z1919,Z1919⟩,⟨(R u113 Z2603 113),(R Z6792 u13 13),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3392,(R (R (R Z7382 u11 11) u41 41) u75 75),Z3392,Z3392⟩⟩⟩,⟨⟨⟨Z184,Z3719,(R Z7664 u85 85),Z184⟩,⟨Z1351,Z5434,Z1351,Z1351⟩,⟨(R u112 Z2076 112),Z6134,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R u55 Z2810 55),(R Z7019 u41 41),(R u55 Z2810 55),(R u55 Z2810 55)⟩⟩,⟨⟨Z354,Z4152,Z354,Z354⟩,⟨(R u32 Z1582 32),Z5583,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u112 Z2281 112),(R Z6343 u13 13),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3055,Z7161,Z3055,Z3055⟩⟩,⟨⟨Z765,Z4857,Z765,Z765⟩,⟨Z1812,Z5766,Z1812,Z1812⟩,⟨(R u112 Z2430 112),Z6628,(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3204,(R (R (R Z7299 u11 11) u13 13) u75 75),Z3204,Z3204⟩⟩,⟨⟨Z1101,Z5177,Z1101,Z1101⟩,⟨Z1954,Z5868,Z1954,Z1954⟩,⟨(R Z2651 u50 50),(R Z6864 u41 41),(R Z2651 u50 50),(R Z2651 u50 50)⟩,⟨Z3456,(R (R Z7424 u13 13) u85 85),Z3456,Z3456⟩⟩⟩,⟨⟨⟨Z247,Z3773,Z7747,Z247⟩,⟨(R u32 Z1426 32),Z5469,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2168,(R (R Z6175 u10 10) u13 13),Z2168,Z2168⟩,⟨(R u49 (R u25 Z2902 25) 49),(R (R (R Z7061 u11 11) u41 41) u75 75),(R u49 (R u25 Z2902 25) 49),(R u49 (R u25 Z2902 25) 49)⟩⟩,⟨⟨(R (R Z506 u66 66) u73 73),Z4564,(R (R Z506 u66 66) u73 73),(R (R Z506 u66 66) u73 73)⟩,⟨(R u32 Z1639 32),Z5662,(R u32 Z1639 32),(R u32 Z1639 32)⟩,⟨Z2332,Z6389,Z2332,Z2332⟩,⟨Z3101,(R (R (R Z7185 u10 10) u11 11) u75 75),Z3101,Z3101⟩⟩,⟨⟨(R (R Z905 u17 17) u50 50),Z4914,(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,⟨Z1846,Z5792,Z1846,Z1846⟩,⟨(R u48 Z2469 48),(R (R Z6715 u11 11) u75 75),(R u48 Z2469 48),(R u48 Z2469 48)⟩,⟨(R Z3261 u119 119),(R (R (R Z7334 u11 11) u75 75) u85 85),(R Z3261 u119 119),(R Z3261 u119 119)⟩⟩,⟨⟨(R Z1144 u85 85),Z5257,(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨Z1973,(R (R Z5966 u11 11) u75 75),Z1973,Z1973⟩,⟨(R u55 (R u49 Z2682 49) 55),(R (R Z6902 u10 10) u13 13),(R u55 (R u49 Z2682 49) 55),(R u55 (R u49 Z2682 49) 55)⟩,⟨Z3521,(R Z7456 u13 13),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R Z294 u66 66),Z3831,Z7784,(R Z294 u66 66)⟩,⟨Z1481,Z5503,Z1481,Z1481⟩,⟨Z2206,(R (R (R Z6248 u11 11) u75 75) u85 85),Z2206,Z2206⟩,⟨(R (R Z2993 u114 114) u121 121),(R Z7083 u85 85),(R (R Z2993 u114 114) u121 121),(R (R Z2993 u114 114) u121 121)⟩⟩,⟨⟨Z648,Z4724,Z648,Z648⟩,⟨(R u96 Z1656 96),Z5712,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u48 Z2350 48),(R Z6484 u85 85),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3131,(R Z7212 u10 10),Z3131,Z3131⟩⟩,⟨⟨(R u83 (R Z983 u81 81) 83),Z5035,(R u83 (R Z983 u81 81) 83),(R u83 (R Z983 u81 81) 83)⟩,⟨Z1870,Z5819,Z1870,Z1870⟩,⟨(R u112 Z2487 112),(R Z6756 u10 10),(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3333,(R (R Z7362 u11 11) u75 75),Z3333,Z3333⟩⟩,⟨⟨(R u32 Z1215 32),Z5336,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2007,Z6024,Z2007,Z2007⟩,⟨Z2749,(R (R Z6929 u11 11) u75 75),Z2749,Z2749⟩,⟨Z3618,(R (R Z7505 u41 41) u85 85),Z3618,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨Z158,Z3663,Z7565,Z158⟩,⟨(R u25 (R u9 Z1266 9) 25),Z5410,(R u25 (R u9 Z1266 9) 25),(R u25 (R u9 Z1266 9) 25)⟩,⟨(R u48 Z2047 48),Z6092,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R u55 Z2789 55),(R Z6994 u41 41),(R u55 Z2789 55),(R u55 Z2789 55)⟩⟩,⟨⟨Z340,Z3876,(R Z7831 u41 41),Z340⟩,⟨(R u96 Z1558 96),Z5558,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u48 Z2253 48),(R Z6312 u13 13),(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3031,Z7136,Z3031,Z3031⟩⟩,⟨⟨Z703,Z4805,Z703,Z703⟩,⟨Z1773,Z5749,Z1773,Z1773⟩,⟨(R u48 Z2402 48),Z6584,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3180,(R (R Z7265 u10 10) u41 41),Z3180,Z3180⟩⟩,⟨⟨Z1028,Z5137,Z1028,Z1028⟩,⟨Z1924,Z5852,Z1924,Z1924⟩,⟨(R u113 (R u83 Z2616 83) 113),(R (R Z6822 u41 41) u85 85),(R u113 (R u83 Z2616 83) 113),(R u113 (R u83 Z2616 83) 113)⟩,⟨Z3397,(R (R Z7387 u11 11) u75 75),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R Z188 u66 66),Z3756,(R (R Z7668 u41 41) u85 85),(R Z188 u66 66)⟩,⟨(R Z1356 u89 89),Z5438,(R Z1356 u89 89),(R Z1356 u89 89)⟩,⟨(R (R Z2134 u73 73) u121 121),(R Z6142 u41 41),(R (R Z2134 u73 73) u121 121),(R (R Z2134 u73 73) u121 121)⟩,⟨(R u55 Z2846 55),(R (R Z7038 u10 10) u13 13),(R u55 Z2846 55),(R u55 Z2846 55)⟩⟩,⟨⟨Z379,Z4176,Z379,Z379⟩,⟨(R u96 Z1602 96),Z5608,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨Z2295,(R Z6348 u13 13),Z2295,Z2295⟩,⟨Z3066,Z7170,Z3066,Z3066⟩⟩,⟨⟨Z777,Z4862,Z777,Z777⟩,⟨Z1817,Z5773,Z1817,Z1817⟩,⟨(R u112 Z2434 112),(R Z6652 u41 41),(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3208,(R (R (R Z7304 u11 11) u13 13) u75 75),Z3208,Z3208⟩⟩,⟨⟨Z1114,Z5186,Z1114,Z1114⟩,⟨Z1958,Z5872,Z1958,Z1958⟩,⟨Z2663,(R (R Z6885 u11 11) u75 75),Z2663,Z2663⟩,⟨Z3463,(R (R Z7429 u13 13) u85 85),Z3463,Z3463⟩⟩⟩,⟨⟨⟨Z267,Z3799,(R Z7752 u41 41),Z267⟩,⟨(R u96 Z1440 96),Z5476,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2172,(R Z6204 u10 10),Z2172,Z2172⟩,⟨Z2946,(R (R Z7066 u11 11) u75 75),Z2946,Z2946⟩⟩,⟨⟨(R (R Z510 u66 66) u73 73),Z4588,(R (R Z510 u66 66) u73 73),(R (R Z510 u66 66) u73 73)⟩,⟨(R u96 Z1644 96),Z5671,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2336,Z6398,Z2336,Z2336⟩,⟨Z3106,(R (R (R Z7190 u10 10) u13 13) u85 85),Z3106,Z3106⟩⟩,⟨⟨Z920,Z4971,Z920,Z920⟩,⟨Z1851,Z5801,Z1851,Z1851⟩,⟨(R u112 Z2474 112),(R (R Z6732 u11 11) u75 75),(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨(R u48 (R u32 Z3280 32) 48),(R (R (R Z7338 u11 11) u75 75) u85 85),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨Z1148,Z5273,Z1148,Z1148⟩,⟨Z1977,(R Z5984 u85 85),Z1977,Z1977⟩,⟨(R u55 (R u49 Z2692 49) 55),(R Z6908 u10 10),(R u55 (R u49 Z2692 49) 55),(R u55 (R u49 Z2692 49) 55)⟩,⟨Z3531,(R Z7467 u13 13),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R Z299 u66 66),Z3848,(R Z7798 u41 41),(R Z299 u66 66)⟩,⟨(R (R Z1513 u85 85) u89 89),Z5507,(R (R Z1513 u85 85) u89 89),(R (R Z1513 u85 85) u89 89)⟩,⟨Z2223,(R (R Z6260 u11 11) u75 75),Z2223,Z2223⟩,⟨(R (R Z2997 u114 114) u121 121),Z7089,(R (R Z2997 u114 114) u121 121),(R (R Z2997 u114 114) u121 121)⟩⟩,⟨⟨Z658,Z4741,Z658,Z658⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5716,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u48 Z2360 48),Z6536,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3145,(R (R Z7230 u10 10) u85 85),Z3145,Z3145⟩⟩,⟨⟨(R u83 (R Z988 u81 81) 83),Z5041,(R u83 (R Z988 u81 81) 83),(R u83 (R Z988 u81 81) 83)⟩,⟨(R (R Z1894 u5 5) u33 33),Z5828,(R (R Z1894 u5 5) u33 33),(R (R Z1894 u5 5) u33 33)⟩,⟨(R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50),(R (R (R Z6767 u11 11) u75 75) u85 85),(R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50),(R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50)⟩,⟨Z3341,(R (R Z7367 u11 11) u75 75),Z3341,Z3341⟩⟩,⟨⟨(R u32 Z1221 32),Z5360,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2018,(R Z6036 u10 10),Z2018,Z2018⟩,⟨(R Z2756 u50 50),(R Z6937 u13 13),(R Z2756 u50 50),(R Z2756 u50 50)⟩,⟨Z3633,(R Z7524 u41 41),Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z164 u2 2) u3 3),Z3670,(R Z7649 u85 85),(R (R Z164 u2 2) u3 3)⟩,⟨(R u25 (R Z1276 u17 17) 25),Z5417,(R u25 (R Z1276 u17 17) 25),(R u25 (R Z1276 u17 17) 25)⟩,⟨(R u112 Z2061 112),(R (R Z6106 u11 11) u75 75),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R u55 Z2795 55),Z7006,(R u55 Z2795 55),(R u55 Z2795 55)⟩⟩,⟨⟨Z346,Z3880,Z346,Z346⟩,⟨Z1572,Z5564,Z1572,Z1572⟩,⟨(R u48 Z2260 48),(R Z6320 u13 13),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3044,Z7146,Z3044,Z3044⟩⟩,⟨⟨Z719,Z4810,Z719,Z719⟩,⟨(R (R Z1791 u3 3) u33 33),Z5755,(R (R Z1791 u3 3) u33 33),(R (R Z1791 u3 3) u33 33)⟩,⟨(R u48 Z2406 48),Z6596,(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3189,(R (R Z7276 u10 10) u41 41),Z3189,Z3189⟩⟩,⟨⟨Z1041,Z5150,Z1041,Z1041⟩,⟨Z1931,Z5860,Z1931,Z1931⟩,⟨Z2634,(R Z6841 u41 41),Z2634,Z2634⟩,⟨Z3434,(R (R Z7396 u11 11) u75 75),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R Z193 u66 66),Z3761,(R Z7681 u85 85),(R Z193 u66 66)⟩,⟨Z1360,Z5442,Z1360,Z1360⟩,⟨Z2153,Z6150,Z2153,Z2153⟩,⟨Z2878,(R Z7050 u10 10),Z2878,Z2878⟩⟩,⟨⟨Z400,Z4320,Z400,Z400⟩,⟨(R u96 Z1606 96),Z5631,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R (R Z2318 u13 13) u41 41),Z6364,(R (R Z2318 u13 13) u41 41),(R (R Z2318 u13 13) u41 41)⟩,⟨Z3077,(R (R (R Z7174 u10 10) u11 11) u75 75),Z3077,Z3077⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4879,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1824,Z5781,Z1824,Z1824⟩,⟨(R u48 Z2456 48),Z6672,(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨(R u55 Z3225 55),(R (R Z7310 u11 11) u75 75),(R u55 Z3225 55),(R u55 Z3225 55)⟩⟩,⟨⟨Z1134,Z5191,Z1134,Z1134⟩,⟨Z1963,Z5922,Z1963,Z1963⟩,⟨Z2673,Z6891,Z2673,Z2673⟩,⟨Z3491,(R (R Z7446 u13 13) u41 41),Z3491,Z3491⟩⟩⟩,⟨⟨⟨Z277,Z3821,Z7770,Z277⟩,⟨(R u96 Z1450 96),Z5483,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2179,(R Z6216 u10 10),Z2179,Z2179⟩,⟨Z2962,(R Z7072 u13 13),Z2962,Z2962⟩⟩,⟨⟨(R Z591 u10 10),Z4628,(R Z591 u10 10),(R Z591 u10 10)⟩,⟨(R u96 Z1648 96),Z5686,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨Z2340,(R Z6460 u85 85),Z2340,Z2340⟩,⟨Z3112,(R (R Z7196 u10 10) u13 13),Z3112,Z3112⟩⟩,⟨⟨(R u83 Z967 83),Z5014,(R u83 Z967 83),(R u83 Z967 83)⟩,⟨Z1857,Z5809,Z1857,Z1857⟩,⟨(R u112 Z2478 112),Z6742,(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨(R u112 (R u96 Z3306 96) 112),(R (R Z7353 u11 11) u75 75),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨(R u55 Z1164 55),Z5307,(R u55 Z1164 55),(R u55 Z1164 55)⟩,⟨Z1988,Z5996,Z1988,Z1988⟩,⟨(R u49 Z2699 49),(R (R (R Z6917 u11 11) u13 13) u75 75),(R u49 Z2699 49),(R u49 Z2699 49)⟩,⟨Z3559,(R Z7474 u13 13),Z3559,Z3559⟩⟩⟩,⟨⟨⟨Z310,Z3858,Z7807,Z310⟩,⟨(R u32 Z1521 32),Z5531,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2232,(R (R (R Z6268 u11 11) u41 41) u75 75),Z2232,Z2232⟩,⟨Z3004,(R Z7108 u85 85),Z3004,Z3004⟩⟩,⟨⟨(R Z665 u73 73),Z4749,(R Z665 u73 73),(R Z665 u73 73)⟩,⟨Z1723,Z5727,Z1723,Z1723⟩,⟨(R u48 Z2364 48),Z6546,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨(R Z3153 u121 121),(R (R Z7237 u10 10) u85 85),(R Z3153 u121 121),(R Z3153 u121 121)⟩⟩,⟨⟨(R Z1014 u19 19),Z5053,(R Z1014 u19 19),(R Z1014 u19 19)⟩,⟨Z1900,Z5833,Z1900,Z1900⟩,⟨(R (R (R u113 (R Z2521 u81 81) 113) u114 114) u121 121),(R (R Z6776 u11 11) u75 75),(R (R (R u113 (R Z2521 u81 81) 113) u114 114) u121 121),(R (R (R u113 (R Z2521 u81 81) 113) u114 114) u121 121)⟩,⟨Z3359,(R (R Z7372 u11 11) u75 75),Z3359,Z3359⟩⟩,⟨⟨(R u96 Z1238 96),Z5372,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R Z2026 u119 119),Z6048,(R Z2026 u119 119),(R Z2026 u119 119)⟩,⟨Z2763,(R Z6945 u13 13),Z2763,Z2763⟩,⟨Z3641,Z7533,Z3641,Z3641⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35033 ok35033)
