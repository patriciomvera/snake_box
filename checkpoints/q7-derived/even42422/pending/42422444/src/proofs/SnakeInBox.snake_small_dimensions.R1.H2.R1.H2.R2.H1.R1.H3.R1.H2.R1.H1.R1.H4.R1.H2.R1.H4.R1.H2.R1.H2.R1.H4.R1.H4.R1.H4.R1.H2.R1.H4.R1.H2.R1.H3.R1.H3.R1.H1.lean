import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H2_R1_H3_R1_H3_R1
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
private def s37870 : Store4 := (node (node (node (node (node (node (lf 1106053) (lf 3547567) (lf 9076897040647423164430) (lf 1106053)) (node (lf 1384489) (lf 8855401009271242670104) (lf 1126007667170328644) (lf 1384489)) (node (lf 127007486173319) (lf 9372080992216517935150) (lf 127007486173319) (lf 127007486173319)) (node (lf 1827037) (lf 1157562554194542628) (lf 1827037) (lf 1827037))) (node (node (lf 1207006484530069517) (lf 3539321) (lf 945866977925742612) (lf 1207006484530069517)) (node (lf 97318524477583) (lf 8043618171436002656284) (lf 97318524477583) (lf 97318524477583)) (node (lf 14832738445) (lf 9298122896727891165262) (lf 14832738445) (lf 14832738445)) (node (lf 69826572574799) (lf 141303753916526) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 7674638256168252850316) (lf 6715326490739862650896) (lf 9076897045045469675542) (lf 7674638256168252850316)) (node (lf 16577388711) (lf 7527109338470707314718) (lf 16577388711) (lf 16577388711)) (node (lf 134704738771141) (lf 1157515273583230988) (lf 134704738771141) (lf 134704738771141)) (node (lf 69827243499579) (lf 9002956938666584981512) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 51129237020685) (lf 9150512881256066826256) (lf 9224119724561060380708) (lf 51129237020685)) (node (lf 8523341871) (lf 9298239969427482083368) (lf 8523341871) (lf 8523341871)) (node (lf 67626072629275) (lf 10805428244) (lf 67626072629275) (lf 67626072629275)) (node (lf 3178761) (lf 738668406630416398) (lf 3178761) (lf 3178761)))) (node (node (node (lf 11208302727) (lf 3260747) (lf 107756703137812) (lf 11208302727)) (node (lf 12416524453) (lf 7600770212876601507868) (lf 9224317903835385970762) (lf 12416524453)) (node (lf 14027399367) (lf 9371873831031705026614) (lf 14027399367) (lf 14027399367)) (node (lf 1892547) (lf 1157562554328760358) (lf 1892547) (lf 1892547))) (node (node (lf 6346382602072256233604) (lf 3383707) (lf 891795194289274902) (lf 6346382602072256233604)) (node (lf 3288702993) (lf 8043708243428550230044) (lf 3288702993) (lf 3288702993)) (node (lf 122609439694991) (lf 9372026971011221946454) (lf 122609439694991) (lf 122609439694991)) (node (lf 68727597867093) (lf 7231763262812585050120) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 3691192343) (lf 7895963147455695224848) (lf 945847186716147738) (lf 3691192343)) (node (lf 12416639129) (lf 9150512888952648220702) (lf 12416639129) (lf 12416639129)) (node (lf 119311441649815) (lf 1157559254048997388) (lf 119311441649815) (lf 119311441649815)) (node (lf 2072701) (lf 765688905285664780) (lf 2072701) (lf 2072701))) (node (node (lf 86441664369572614550798358) (lf 6198808653873847435288) (lf 9224281854147646013476) (lf 86441664369572614550798358)) (node (lf 1056825) (lf 8855364991469339918380) (lf 1056825) (lf 1056825)) (node (lf 6241869901) (lf 891801246972297238) (lf 6241869901) (lf 6241869901)) (node (lf 3522833) (lf 7305586271203111387150) (lf 3522833) (lf 3522833)))) (node (node (node (lf 92918464454791) (lf 3375457) (lf 1107975676205760532) (lf 92918464454791)) (node (lf 1053937981860438154) (lf 8043537106642709839900) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 113813212455051) (lf 8043708259921224646714) (lf 113813212455051) (lf 113813212455051)) (node (lf 16711999657) (lf 1157533969039278148) (lf 16711999657) (lf 16711999657))) (node (node (lf 113809185431691) (lf 1144052856904466556) (lf 7305658333195195957270) (lf 113809185431691)) (node (lf 12483739828) (lf 6420223629252828135454) (lf 12483739828) (lf 12483739828)) (node (lf 5436416017) (lf 88519813005320) (lf 5436416017) (lf 5436416017)) (node (lf 69827109511223) (lf 675614712641273864) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 963870386017198214) (lf 8043564121643404345360) (lf 107759522054170) (lf 963870386017198214)) (node (lf 138001528610987) (lf 7379481348182792060968) (lf 138001528610987) (lf 138001528610987)) (node (lf 5973401685) (lf 882794047180668942) (lf 5973401685) (lf 5973401685)) (node (lf 69827243663455) (lf 747674506507796492) (lf 69827243663455) (lf 69827243663455))) (node (node (lf 1319071) (lf 9297870665461944008728) (lf 7305793452179133595690) (lf 1319071)) (node (lf 1450145) (lf 7600896323561772761134) (lf 1450145) (lf 1450145)) (node (lf 16980353229) (lf 141300398063642) (lf 16980353229) (lf 16980353229)) (node (lf 3309861) (lf 7231862345302922264590) (lf 3309861) (lf 3309861)))) (node (node (node (lf 7379454317793767399558) (lf 3457393) (lf 1098971775351734292) (lf 7379454317793767399558)) (node (lf 11879686285) (lf 8855220867485170778140) (lf 11879686285) (lf 11879686285)) (node (lf 12249052440094493458444) (lf 9298113886230101524552) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 15772246187) (lf 1098987171535028294) (lf 15772246187) (lf 15772246187))) (node (node (lf 7600842271574581174406) (lf 6198808649475800924176) (lf 882787997719232534) (lf 7600842271574581174406)) (node (lf 1499191) (lf 7600842271570151194654) (lf 1499191) (lf 1499191)) (node (lf 981902380739748034) (lf 1157540562082611208) (lf 981902380739748034) (lf 981902380739748034)) (node (lf 13872528070710259515448) (lf 7305658325498614562824) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 32437673631771) (lf 9297996761853464100880) (lf 1098993765584617498) (lf 32437673631771)) (node (lf 16980091067) (lf 7896107275837910876200) (lf 16980091067) (lf 16980091067)) (node (lf 14564368537) (lf 141297310679060) (lf 14564368537) (lf 14564368537)) (node (lf 2105599) (lf 882782500161093644) (lf 2105599) (lf 2105599))) (node (node (lf 1368103) (lf 7379517368183718068248) (lf 7748524331441874059332) (lf 1368103)) (node (lf 954875284611965122) (lf 9371873826633658515502) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 14967070879) (lf 1157516374705487908) (lf 14967070879) (lf 14967070879)) (node (lf 3309867) (lf 9002893891570336563214) (lf 3309867) (lf 3309867))))) (node (node (node (node (lf 1597575) (lf 3227975) (lf 747680004065902612) (lf 1597575)) (node (lf 31338833174537) (lf 9371927857734559154200) (lf 7748542346939895201862) (lf 31338833174537)) (node (lf 8486466154191170060422) (lf 9371873829932193398836) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1826977) (lf 1157532867514368038) (lf 1826977) (lf 1826977))) (node (node (lf 95118293049483) (lf 3244411) (lf 115456103563284) (lf 95118293049483)) (node (lf 105015105872015) (lf 9371783744745506291740) (lf 105015105872015) (lf 105015105872015)) (node (lf 61028197556295) (lf 9298140911126400680014) (lf 61028197556295) (lf 61028197556295)) (node (lf 1648386740367253582) (lf 1157560360539963508) (lf 1648386740367253582) (lf 1648386740367253582))) (node (node (lf 221205) (lf 7600770206279531741200) (lf 882795691481792538) (lf 221205)) (node (lf 135801968320663) (lf 8855274911780210950174) (lf 135801968320663) (lf 135801968320663)) (node (lf 1098999269854716114) (lf 1157518572118163468) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 139105067163867) (lf 639588114242846732) (lf 139105067163867) (lf 139105067163867))) (node (node (lf 120957017759884) (lf 8043735258429244735504) (lf 7748398213060121411620) (lf 120957017759884)) (node (lf 12819325087) (lf 7527055302971760164908) (lf 12819325087) (lf 12819325087)) (node (lf 138003542139083) (lf 135250735710228) (lf 138003542139083) (lf 138003542139083)) (node (lf 3178765) (lf 891790796242714638) (lf 3178765) (lf 3178765)))) (node (node (node (lf 13355835527) (lf 3457357) (lf 7382188052) (lf 13355835527)) (node (lf 32438747504683) (lf 8855148809891132719132) (lf 1098993765584846930) (lf 32438747504683)) (node (lf 114912455598217) (lf 9371900852629469298742) (lf 114912455598217) (lf 114912455598217)) (node (lf 958501) (lf 1157533967294447658) (lf 958501) (lf 958501))) (node (node (lf 7527046286980775231620) (lf 3506559) (lf 1098960780235325462) (lf 7527046286980775231620)) (node (lf 7583703057) (lf 8043735265026314502172) (lf 7583703057) (lf 7583703057)) (node (lf 936862535504150670) (lf 9372063002007264231514) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 68727329169461) (lf 675614712372822024) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 3691241495) (lf 6420241635954756255760) (lf 1125991174495322138) (lf 3691241495)) (node (lf 16711622837) (lf 9371900839435329765406) (lf 16711622837) (lf 16711622837)) (node (lf 135804116164807) (lf 88520215658510) (lf 135804116164807) (lf 135804116164807)) (node (lf 114852675792889672658288700) (lf 945832893064839180) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 122606218043535) (lf 7379400274593406222360) (lf 9224471005331995918372) (lf 122606218043535)) (node (lf 1564861) (lf 9371927868729675431980) (lf 1564861) (lf 1564861)) (node (lf 8389369941) (lf 945844442500841494) (lf 8389369941) (lf 8389369941)) (node (lf 3490073) (lf 9002686725987477143566) (lf 3490073) (lf 3490073)))) (node (node (node (lf 110510650499205) (lf 3490145) (lf 891803990382395412) (lf 110510650499205)) (node (lf 24741897609229) (lf 6862963500321660567580) (lf 24741897609229) (lf 24741897609229)) (node (lf 129207314800843) (lf 8855419042361449857082) (lf 129207314800843) (lf 129207314800843)) (node (lf 16174882985) (lf 107762944950340) (lf 16174882985) (lf 16174882985))) (node (node (lf 113810124972175) (lf 6346364587667236257808) (lf 9002758787979561713686) (lf 113810124972175)) (node (lf 1482805) (lf 7822176178857304195102) (lf 1482805) (lf 1482805)) (node (lf 16174948559) (lf 88519813054472) (lf 16174948559) (lf 16174948559)) (node (lf 1684415537855774774) (lf 9002686722688942260232) (lf 1684415537855774774) (lf 1684415537855774774))) (node (node (lf 31337759285257) (lf 9371729694952907980816) (lf 909835981346619418) (lf 31337759285257)) (node (lf 4094124077) (lf 9371729708147047514152) (lf 4094124077) (lf 4094124077)) (node (lf 5973385289) (lf 909815644944941070) (lf 5973385289) (lf 5973385289)) (node (lf 115457138711701987074490430) (lf 909804095509053452) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 1351717) (lf 7379454317788934766616) (lf 9224254835848416624682) (lf 1351717)) (node (lf 1614019) (lf 9371783754641110941742) (lf 1614019) (lf 1614019)) (node (lf 6376087631) (lf 141300800765978) (lf 6376087631) (lf 6376087631)) (node (lf 3227943) (lf 7231871352502177021966) (lf 3227943) (lf 3227943)))) (node (node (node (lf 13624254603) (lf 3211639) (lf 909834881834975252) (lf 13624254603)) (node (lf 12684992653) (lf 7379508363183486566428) (lf 12684992653) (lf 12684992653)) (node (lf 114912724082829) (lf 8043708269816829296716) (lf 114912724082829) (lf 114912724082829)) (node (lf 16980467917) (lf 1157562556476244038) (lf 16980467917) (lf 16980467917))) (node (node (lf 26939175854093) (lf 7379400270195359711248) (lf 7453376400973216923670) (lf 26939175854093)) (node (lf 11437260579666835849238) (lf 8855220868584682405918) (lf 11437260579666835849238) (lf 11437260579666835849238)) (node (lf 1744981) (lf 1107974028146950152) (lf 1744981) (lf 1744981)) (node (lf 16712130805) (lf 7748398197666958622728) (lf 16712130805) (lf 16712130805))) (node (node (lf 50031738724379) (lf 7822320286348798918672) (lf 135247849963546) (lf 50031738724379)) (node (lf 12684992669) (lf 7896134297435675148328) (lf 12684992669) (lf 12684992669)) (node (lf 9150562459341049888920) (lf 141298250317844) (lf 9150562459341049888920) (lf 9150562459341049888920)) (node (lf 3187075) (lf 7748524300655548481548) (lf 3187075) (lf 3187075))) (node (node (lf 161631833489447) (lf 7379535382582227583000) (lf 9224263857341322543172) (lf 161631833489447)) (node (lf 1630279) (lf 8855401021365870575662) (lf 1630279) (lf 1630279)) (node (lf 17114587343) (lf 1157532867380150308) (lf 17114587343) (lf 17114587343)) (node (lf 3506477) (lf 9002902898769591320590) (lf 3506477) (lf 3506477))))) (node (node (node (node (lf 11074084997) (lf 3408201) (lf 909809593067159572) (lf 11074084997)) (node (lf 92919941079177) (lf 6198817663272125448220) (lf 9002956972751445442630) (lf 92919941079177)) (node (lf 44535120453641) (lf 8043618185729653817398) (lf 44535120453641) (lf 44535120453641)) (node (lf 1810593) (lf 1157536166049300518) (lf 1810593) (lf 1810593))) (node (node (lf 112709673787525) (lf 3375485) (lf 134148204118036) (lf 112709673787525)) (node (lf 855780697969082510) (lf 7896107269240841109532) (lf 855780697969082510) (lf 855780697969082510)) (node (lf 61028197523471) (lf 9372062995410194464846) (lf 61028197523471) (lf 61028197523471)) (node (lf 1974385) (lf 630578715964833800) (lf 1974385) (lf 1974385))) (node (node (lf 679963) (lf 8855148803294062952464) (lf 90167335747610) (lf 679963)) (node (lf 8120639543) (lf 7600959365160463040542) (lf 8120639543) (lf 8120639543)) (node (lf 65426781003847) (lf 1157533965281181708) (lf 65426781003847) (lf 65426781003847)) (node (lf 140204578660539) (lf 7305550241306580729868) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 1302559) (lf 9298122862643030704144) (lf 7305793448880598712356) (lf 1302559)) (node (lf 17114325175) (lf 8855220876281263800364) (lf 17114325175) (lf 17114325175)) (node (lf 138003407855819) (lf 88520752578582) (lf 138003407855819) (lf 138003407855819)) (node (lf 3244303) (lf 1098956382188765198) (lf 3244303) (lf 3244303)))) (node (node (node (lf 7305658333200028598407) (lf 3391829) (lf 747687700647411732) (lf 7305658333200028598407)) (node (lf 102816082665643) (lf 6346436651858344083484) (lf 102816082665643) (lf 102816082665643)) (node (lf 7969930299079227113608) (lf 9298140897932261146678) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 1892519) (lf 1157540564364312618) (lf 1892519) (lf 1892519))) (node (node (lf 43432789811215) (lf 981891932828155950) (lf 7231862349700968775702) (lf 43432789811215)) (node (lf 16174686383) (lf 8855419025868775440412) (lf 16174686383) (lf 16174686383)) (node (lf 1712209) (lf 9372081032898448162936) (lf 1712209) (lf 1712209)) (node (lf 139104664330421) (lf 882780298318872584) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 118208171548823) (lf 8043555114444149587984) (lf 945849385739436058) (lf 118208171548823)) (node (lf 67624059232299) (lf 9371927861033094037534) (lf 67624059232299) (lf 67624059232299)) (node (lf 135804653068439) (lf 88520215707662) (lf 135804653068439) (lf 135804653068439)) (node (lf 139105067245789) (lf 1125976880844013580) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 999903581619609750) (lf 9297861658262689251352) (lf 7305793449980110340134) (lf 999903581619609750)) (node (lf 2105535) (lf 7379508373079091216430) (lf 2105535) (lf 2105535)) (node (lf 8389369885) (lf 1157560354231730198) (lf 8389369885) (lf 8389369885)) (node (lf 3473693) (lf 747675606019424270) (lf 3473693) (lf 3473693)))) (node (node (node (lf 92919001391241) (lf 3244399) (lf 1098969576328445972) (lf 92919001391241)) (node (lf 97318390292621) (lf 9371720694350722990108) (lf 97318390292621) (lf 97318390292621)) (node (lf 8634004080183119200394) (lf 9298239979323086733370) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 131956832010408) (lf 1126007669787672644) (lf 131956832010408) (lf 131956832010408))) (node (node (lf 113811198697611) (lf 7600743184681767469072) (lf 7305676347593705472022) (lf 113811198697611)) (node (lf 12416622757) (lf 9297915704756752678942) (lf 12416622757) (lf 12416622757)) (node (lf 14027432081) (lf 765700456466169864) (lf 14027432081) (lf 14027432081)) (node (lf 140204310323383) (lf 882780298318921736) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 101715094462601) (lf 7379517363785671557136) (lf 1107994367903711258) (lf 101715094462601)) (node (lf 8389107765) (lf 7896026211044618059816) (lf 8389107765) (lf 8389107765)) (node (lf 5973286937) (lf 88520216395790) (lf 5973286937) (lf 5973286937)) (node (lf 9445881521099733975230) (lf 6125057699778824273932) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 99517413531813) (lf 9297915701458217795608) (lf 9076707904856236048426) (lf 99517413531813)) (node (lf 1613893) (lf 9371846805035894243374) (lf 1613893) (lf 1613893)) (node (lf 8523604055) (lf 17247879194) (lf 8523604055) (lf 8523604055)) (node (lf 3424553) (lf 7231889366900686536718) (lf 3424553) (lf 3424553)))) (node (node (node (lf 909820592747806859) (lf 3309943) (lf 1107993268392067092) (lf 909820592747806859)) (node (lf 34637770743847) (lf 7896026204447548293148) (lf 34637770743847) (lf 34637770743847)) (node (lf 14832738507) (lf 9372026965513663807564) (lf 14832738507) (lf 14832738507)) (node (lf 16980517037) (lf 1098989370558283850) (lf 16980517037) (lf 16980517037))) (node (node (lf 82208726765350394861289480) (lf 8043483056850111528976) (lf 9076689879462610255894) (lf 82208726765350394861289480)) (node (lf 12416639143) (lf 6862999530218191224862) (lf 12416639143) (lf 12416639143)) (node (lf 64327135043605) (lf 1157503178955145228) (lf 64327135043605) (lf 64327135043605)) (node (lf 16712114361) (lf 9224254817156718952456) (lf 16712114361) (lf 16712114361))) (node (node (lf 6107389979) (lf 9298059812248247402512) (lf 1126035154961088538) (lf 6107389979)) (node (lf 4228341815) (lf 7896161319033439420456) (lf 4228341815) (lf 4228341815)) (node (lf 67626206978075) (lf 141298653020180) (lf 67626206978075) (lf 67626206978075)) (node (lf 3318163) (lf 9224281840953506480140) (lf 3318163) (lf 3318163))) (node (node (lf 127005875314855) (lf 8043681219631762702360) (lf 9076707919149887209540) (lf 127005875314855)) (node (lf 179226167328839) (lf 8855419035764380090414) (lf 179226167328839) (lf 179226167328839)) (node (lf 778329) (lf 1157536165915082788) (lf 778329) (lf 778329)) (node (lf 3522871) (lf 9076707889463073259534) (lf 3522871) (lf 3522871))))) (node (node (node (node (lf 13221798021) (lf 3539273) (lf 1107967979624251412) (lf 13221798021)) (node (lf 12416524455) (lf 6715326497336932417564) (lf 9224471024023693590598) (lf 12416524455)) (node (lf 114912455614661) (lf 7896134305132256542774) (lf 114912455614661) (lf 114912455614661)) (node (lf 2105553) (lf 141298385141798) (lf 2105553) (lf 2105553))) (node (node (lf 95118293049477) (lf 3473789) (lf 738672804676976662) (lf 95118293049477)) (node (lf 3288719405) (lf 8043699236229295472668) (lf 3288719405) (lf 3288719405)) (node (lf 114912858300559) (lf 9372026969911710318676) (lf 114912858300559) (lf 114912858300559)) (node (lf 1974449) (lf 7748263089678137262088) (lf 1974449) (lf 1974449))) (node (node (lf 46731190542357) (lf 6346436645261274316816) (lf 765703198936973338) (lf 46731190542357)) (node (lf 8120639529) (lf 7822347315643144585246) (lf 8120639529) (lf 8120639529)) (node (lf 65426780905495) (lf 1157540562351046668) (lf 65426780905495) (lf 65426780905495)) (node (lf 1144052860663316666) (lf 9002650696090946486284) (lf 1144052860663316666) (lf 1144052860663316666))) (node (node (lf 34636696870927) (lf 9372026932528314974224) (lf 9076680879959936892964) (lf 34636696870927)) (node (lf 516145) (lf 9371783753541599313964) (lf 516145) (lf 516145)) (node (lf 1126021967399051466) (lf 765700457405693974) (lf 1126021967399051466) (lf 1126021967399051466)) (node (lf 3408145) (lf 6051207674188580175886) (lf 3408145) (lf 3408145)))) (node (node (node (lf 40134926016521) (lf 3539285) (lf 909817289648668692) (lf 40134926016521)) (node (lf 102816082649227) (lf 7379454319987958022172) (lf 102816082649227) (lf 102816082649227)) (node (lf 181424653697099) (lf 9372080996614564446262) (lf 181424653697099) (lf 181424653697099)) (node (lf 16712081639) (lf 1157559256062263338) (lf 16712081639) (lf 16712081639))) (node (node (lf 1216014783430656015) (lf 981897981551394894) (lf 9076536757075279380502) (lf 1216014783430656015)) (node (lf 11879653521) (lf 9298239962830412316700) (lf 11879653521) (lf 11879653521)) (node (lf 5436465169) (lf 725156514947497992) (lf 5436465169) (lf 5436465169)) (node (lf 138554908508340) (lf 74774172827656) (lf 138554908508340) (lf 138554908508340))) (node (node (lf 118209782145159) (lf 7527055287578597376016) (lf 1125993373518610458) (lf 118209782145159)) (node (lf 12685107371) (lf 9372080983420424912926) (lf 12685107371) (lf 12685107371)) (node (lf 9076798002144061571222) (lf 747686058359308302) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 139104664395965) (lf 7453160222693544607756) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 270367) (lf 7379409281792660979736) (lf 891803993067012134) (lf 270367)) (node (lf 2105533) (lf 7896026214343152943150) (lf 2105533) (lf 2105533)) (node (lf 14832853149) (lf 141298384551962) (lf 14832853149) (lf 14832853149)) (node (lf 3440927) (lf 945833992576516110) (lf 3440927) (lf 3440927)))) (node (node (node (lf 6198790635083801870468) (lf 3342703) (lf 891806189405683732) (lf 6198790635083801870468)) (node (lf 12684992683) (lf 7600842270470639566876) (lf 12684992683) (lf 12684992683)) (node (lf 42336231399437) (lf 8855365006862502707272) (lf 42336231399437) (lf 42336231399437)) (node (lf 1925323) (lf 945864784204152902) (lf 1925323) (lf 1925323))) (node (node (lf 6420178585566483398790) (lf 8855121781696298680336) (lf 9002776802378071228438) (lf 6420178585566483398790)) (node (lf 16443154597) (lf 8043555122140730982430) (lf 16443154597) (lf 16443154597)) (node (lf 1728595) (lf 1157533965012746248) (lf 1728595) (lf 1728595)) (node (lf 1144050661371592886) (lf 74774172876808) (lf 1144050661371592886) (lf 1144050661371592886))) (node (node (lf 972878685320454294) (lf 9371765723749927010320) (lf 1098989367538040858) (lf 972878685320454294)) (node (lf 95509714816837451367415836) (lf 7379535391378320605224) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 16711885015) (lf 1157559254183215118) (lf 16711885015) (lf 16711885015)) (node (lf 1056895) (lf 7231889365801174908940) (lf 1056895) (lf 1056895))) (node (node (lf 98967590600869) (lf 7600842268271616311320) (lf 9076743933653255077930) (lf 98967590600869)) (node (lf 117111747322053) (lf 8043708253324154880046) (lf 117111747322053) (lf 117111747322053)) (node (lf 8523603999) (lf 141303753916442) (lf 8523603999) (lf 8523603999)) (node (lf 3162411) (lf 7305793436785970806798) (lf 3162411) (lf 3162411)))) (node (node (node (lf 42334217707533) (lf 3424633) (lf 108859033698324) (lf 42334217707533)) (node (lf 34637770711055) (lf 7527109337371195686940) (lf 34637770711055) (lf 34637770711055)) (node (lf 14027432077) (lf 8855392031758801862734) (lf 14027432077) (lf 14027432077)) (node (lf 138554573144236) (lf 1157560358258262098) (lf 138554573144236) (lf 138554573144236))) (node (node (lf 79724190736521) (lf 6198817656675055681552) (lf 9002920917566147346454) (lf 79724190736521)) (node (lf 12819292327) (lf 9371756724247253647390) (lf 12819292327) (lf 12819292327)) (node (lf 134704738771155) (lf 1157507577001721868) (lf 134704738771155) (lf 134704738771155)) (node (lf 2056315) (lf 909801898902110216) (lf 2056315) (lf 2056315))) (node (node (lf 33537051025421) (lf 9371864802941729341456) (lf 7453232293481722200100) (lf 33537051025421)) (node (lf 4228309039) (lf 8855401018067335692328) (lf 4228309039) (lf 4228309039)) (node (lf 67626341195803) (lf 141300532297748) (lf 67626341195803) (lf 67626341195803)) (node (lf 3482023) (lf 9224317869750525509644) (lf 3482023) (lf 3482023))) (node (node (lf 1035927981531660455) (lf 9371864807339775852568) (lf 9076743947946906239044) (lf 1035927981531660455)) (node (lf 127008023060679) (lf 9298239972726016966702) (lf 127008023060679) (lf 127008023060679)) (node (lf 729169) (lf 141298250924068) (lf 729169) (lf 729169)) (node (lf 3440961) (lf 9076743918260092289038) (lf 3440961) (lf 3440961)))))) (node (node (node (node (node (lf 1138821) (lf 3293509) (lf 9224470993237368012814) (lf 1138821)) (node (lf 31338833174565) (lf 9150548914451132366872) (lf 9076897070334237114436) (lf 31338833174565)) (node (lf 8486466157489772093634) (lf 8043618184630142189620) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 1827033) (lf 765703206922960934) (lf 1827033) (lf 1827033))) (node (node (lf 1207006484530167821) (lf 3187075) (lf 111058056986644) (lf 1207006484530167821)) (node (lf 105015105904807) (lf 8855274910680699322396) (lf 105015105904807) (lf 105015105904807)) (node (lf 8117504253868195217548) (lf 9371909873022863589454) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 69826572574767) (lf 137449758998638) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 7674638256168252850312) (lf 6862900443329807499280) (lf 9224470997635414523926) (lf 7674638256168252850312)) (node (lf 16577388695) (lf 7600896314765679738910) (lf 16577388695) (lf 16577388695)) (node (lf 134705007206597) (lf 747686058225090572) (lf 134705007206597) (lf 134705007206597)) (node (lf 1702429936701104186) (lf 9076743914961557405704) (lf 1702429936701104186) (lf 1702429936701104186))) (node (node (lf 85837127663781805736280084) (lf 9298086833846011674640) (lf 7231889378995314442276) (lf 85837127663781805736280084)) (node (lf 8523341855) (lf 9372026945722454507560) (lf 8523341855) (lf 8523341855)) (node (lf 104576584825608357357961242) (lf 17247879188) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3211529) (lf 747675606019375118) (lf 3211529) (lf 3211529)))) (node (node (node (lf 13355786375) (lf 3293515) (lf 108856348983316) (lf 13355786375)) (node (lf 11342749833) (lf 7822131141761518780444) (lf 1098989367538335818) (lf 11342749833)) (node (lf 14564270279) (lf 7896161326730020814902) (lf 14564270279) (lf 14564270279)) (node (lf 1925315) (lf 882798996258062378) (lf 1925315) (lf 1925315))) (node (node (lf 7526974222789667537028) (lf 3408255) (lf 909809593067192342) (lf 7526974222789667537028)) (node (lf 7583703085) (lf 8855364982673246896156) (lf 7583703085) (lf 7583703085)) (node (lf 122609439662223) (lf 9372081014206750490710) (lf 122609439662223) (lf 122609439662223)) (node (lf 68727597867061) (lf 7453124191697502322696) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 30238650343447) (lf 8043537100045640073232) (lf 91266847391770) (lf 30238650343447)) (node (lf 16711622839) (lf 9371873817837565493278) (lf 16711622839) (lf 16711622839)) (node (lf 122609976631495) (lf 1107974028415385612) (lf 122609976631495) (lf 122609976631495)) (node (lf 68727732084797) (lf 882782497342128140) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 86441664369572614550798350) (lf 6346382606463792283672) (lf 9224317882944665042980) (lf 86441664369572614550798350)) (node (lf 401441) (lf 9371873825534146887724) (lf 401441) (lf 401441)) (node (lf 8389369947) (lf 1157533965952270358) (lf 8389369947) (lf 8389369947)) (node (lf 3391763) (lf 7453160223793056235534) (lf 3391763) (lf 3391763)))) (node (node (node (lf 110510650499207) (lf 3408225) (lf 1125990074983677972) (lf 110510650499207)) (node (lf 1053944578930204810) (lf 9297915703657241051164) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 129207314784459) (lf 9298086856935755857978) (lf 129207314784459) (lf 129207314784459)) (node (lf 15503794345) (lf 909834887673495620) (lf 15503794345) (lf 15503794345))) (node (node (lf 87420906365063) (lf 5756068777307456864272) (lf 7453232285785140805654) (lf 87420906365063)) (node (lf 1491124) (lf 6715371534432717832222) (lf 1491124) (lf 1491124)) (node (lf 7583965201) (lf 141296371138568) (lf 7583965201) (lf 7583965201)) (node (lf 66528440148023) (lf 6051207670890045292552) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 963870386419851398) (lf 8855220860888101011472) (lf 1098986069003108378) (lf 963870386419851398)) (node (lf 16845856939) (lf 7600842277067709333544) (lf 16845856939) (lf 16845856939)) (node (lf 5973401673) (lf 1157532865903755278) (lf 5973401673) (lf 5973401673)) (node (lf 69827243663423) (lf 765688905285713932) (lf 69827243663423) (lf 69827243663423))) (node (node (lf 1319069) (lf 6346436649659320827928) (lf 7748515309948968140842) (lf 1319069)) (node (lf 2105521) (lf 8043618181331607306286) (lf 2105521) (lf 2105521)) (node (lf 14832738461) (lf 108862456250394) (lf 14832738461) (lf 14832738461)) (node (lf 3326245) (lf 7453223274187839537166) (lf 3326245) (lf 3326245)))) (node (node (node (lf 7379454317793767399556) (lf 3482023) (lf 1107978974740693012) (lf 7379454317793767399556)) (node (lf 103915460010125) (lf 9297942725255005323292) (lf 103915460010125) (lf 103915460010125)) (node (lf 12249052440094493409292) (lf 9298239987019668127816) (lf 12249052440094493409292) (lf 12249052440094493409292)) (node (lf 16980517099) (lf 1157559257941311558) (lf 16980517099) (lf 16980517099))) (node (node (lf 7600842271574514024582) (lf 6346382602065745772560) (lf 9002893895968383074326) (lf 7600842271574514024582)) (node (lf 65424767508519) (lf 7822203200455068467230) (lf 65424767508519) (lf 65424767508519)) (node (lf 117661972979906) (lf 88519813742600) (lf 117661972979906) (lf 117661972979906)) (node (lf 113643749955258445950812216) (lf 747672312316477448) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 50029859676187) (lf 9371783738148436525072) (lf 1108000964973576218) (lf 50029859676187)) (node (lf 12685058221) (lf 8855337967672552390696) (lf 12685058221) (lf 12685058221)) (node (lf 16711885001) (lf 10804740116) (lf 16711885001) (lf 16711885001)) (node (lf 2105597) (lf 9076680866765797359628) (lf 2105597) (lf 2105597))) (node (node (lf 30239724216359) (lf 7600878297068635340824) (lf 891820485741428804) (lf 30239724216359)) (node (lf 918844288368394372) (lf 8855392014166615818286) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 14967038159) (lf 765702107411333156) (lf 14967038159) (lf 14967038159)) (node (lf 3326251) (lf 9076680867865308987406) (lf 3326251) (lf 3326251))))) (node (node (node (node (lf 1597579) (lf 3260743) (lf 765694402843820052) (lf 1597579)) (node (lf 10920724719606218145800) (lf 9298239960631389061144) (lf 9002920943954426413126) (lf 10920724719606218145800)) (node (lf 8486466157489704943750) (lf 9371927873127721943092) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1810649) (lf 891803996489564198) (lf 1810649) (lf 1810649))) (node (node (lf 112710479093899) (lf 3277179) (lf 1098993765584617492) (lf 112710479093899)) (node (lf 7010555477762724118670) (lf 7527172387765978988572) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 43435743043599) (lf 9371927887421373104206) (lf 43435743043599) (lf 43435743043599)) (node (lf 1648386740367253550) (lf 1126034058066739316) (lf 1648386740367253550) (lf 1648386740367253550))) (node (node (lf 679957) (lf 7822131135164449013776) (lf 891802890870751258) (lf 679957)) (node (lf 9076653869361651826838) (lf 9150422816960100646942) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1098999269854716100) (lf 882794047046451212) (lf 1098999269854716100) (lf 1098999269854716100)) (node (lf 139105067163835) (lf 5534662810227242549260) (lf 139105067163835) (lf 139105067163835))) (node (node (lf 120958896832669) (lf 8855391997673941401616) (lf 765702103988781092) (lf 120958896832669)) (node (lf 17114325179) (lf 7600842279266732589100) (lf 17114325179) (lf 17114325179)) (node (lf 122610245066955) (lf 141303753916436) (lf 122610245066955) (lf 122610245066955)) (node (lf 3293453) (lf 909805195020632078) (lf 3293453) (lf 3293453)))) (node (node (node (lf 11208417415) (lf 3490125) (lf 134148203429908) (lf 11208417415)) (node (lf 163830319906859) (lf 9150296715071022415900) (lf 1108000964973805650) (lf 163830319906859)) (node (lf 14564270277) (lf 8855401025763917086774) (lf 14564270277) (lf 14564270277)) (node (lf 565285) (lf 909820594022334506) (lf 565285) (lf 565285))) (node (node (lf 7527046286980976582788) (lf 3539327) (lf 1125982378402201622) (lf 7527046286980976582788)) (node (lf 11879702701) (lf 8855392004271011168284) (lf 11879702701) (lf 11879702701)) (node (lf 999913480378728590) (lf 9372081016405773746266) (lf 999913480378728590) (lf 999913480378728590)) (node (lf 139104933028053) (lf 74768535683080) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 5838725143) (lf 7379472327789397770256) (lf 882798990016725018) (lf 5838725143)) (node (lf 16711622825) (lf 8855419026968287068190) (lf 16711622825) (lf 16711622825)) (node (lf 118211661586583) (lf 141296773791758) (lf 118211661586583) (lf 118211661586583)) (node (lf 14020102025499227422780) (lf 76973196083212) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 122608365592719) (lf 7895909108658213191704) (lf 9224480012531250675748) (lf 122608365592719)) (node (lf 1564857) (lf 9372026947921477763116) (lf 1564857) (lf 1564857)) (node (lf 6241820701) (lf 1157540563022135318) (lf 6241820701) (lf 6241820701)) (node (lf 3522841) (lf 9076473702282449567758) (lf 3522841) (lf 3522841)))) (node (node (node (lf 92919001325701) (lf 3514795) (lf 909818389160312852) (lf 92919001325701)) (node (lf 11068316686594672508940) (lf 7379472334386467536924) (lf 11068316686594672508940) (lf 11068316686594672508940)) (node (lf 120410416439435) (lf 9150566947541339553850) (lf 120410416439435) (lf 120410416439435)) (node (lf 16711753897) (lf 141300398407748) (lf 16711753897) (lf 16711753897))) (node (node (lf 113811198713999) (lf 6420151563962208682000) (lf 9076545764274534137878) (lf 113811198713999)) (node (lf 64324987297813) (lf 7895963155152276619294) (lf 64324987297813) (lf 64324987297813)) (node (lf 14027448465) (lf 738678858701897736) (lf 14027448465) (lf 14027448465)) (node (lf 140204444672215) (lf 738665108095582216) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 84628054252200188107210772) (lf 7379508356586416799760) (lf 945864778902454298) (lf 84628054252200188107210772)) (node (lf 4094124061) (lf 7379508369780556333096) (lf 4094124061) (lf 4094124061)) (node (lf 8120901717) (lf 1157536164438687758) (lf 8120901717) (lf 8120901717)) (node (lf 140204578693311) (lf 945832893064888332) (lf 140204578693311) (lf 140204578693311))) (node (node (lf 3020234789) (lf 7600815246673852039192) (lf 7748524317148222898218) (lf 3020234789)) (node (lf 1630403) (lf 7600959373956556062766) (lf 1630403) (lf 1630403)) (node (lf 8523604059) (lf 115459526115354) (lf 8523604059) (lf 8523604059)) (node (lf 3260711) (lf 7305658328797149446158) (lf 3260711) (lf 3260711)))) (node (node (node (lf 11476787339) (lf 3228023) (lf 945863679390810132) (lf 11476787339)) (node (lf 6936768500368374268044) (lf 8043591149838238384156) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 121509793849541) (lf 9298086866831360507980) (lf 121509793849541) (lf 121509793849541)) (node (lf 16980467885) (lf 1157540566511796298) (lf 16980467885) (lf 16980467885))) (node (node (lf 26939175854089) (lf 7600761199080276983824) (lf 7748524306153106620438) (lf 26939175854089)) (node (lf 11437512784544570728486) (lf 9150368773764572102686) (lf 11437512784544570728486) (lf 11437512784544570728486)) (node (lf 64327135158341) (lf 1157560353292206088) (lf 64327135158341) (lf 64327135158341)) (node (lf 16712130777) (lf 7748515291257270468616) (lf 16712130777) (lf 16712130777))) (node (node (lf 3959676955) (lf 7896107262643771342864) (lf 137447141654554) (lf 3959676955)) (node (lf 16980091053) (lf 8855364989270316662824) (lf 16980091053) (lf 16980091053)) (node (lf 1794139) (lf 91270269943828) (lf 1794139) (lf 1794139)) (node (lf 3219847) (lf 909804097925365772) (lf 3219847) (lf 3219847))) (node (node (lf 161631833538599) (lf 8043618169236979400728) (lf 7748542345840383574084) (lf 161631833538599)) (node (lf 47834058006599) (lf 9150548926545760272430) (lf 47834058006599) (lf 47834058006599)) (node (lf 14966972575) (lf 891802896977936420) (lf 14966972575) (lf 14966972575)) (node (lf 3391797) (lf 7748542316153569624078) (lf 3391797) (lf 3391797))))) (node (node (node (node (lf 13221568645) (lf 3424585) (lf 945838390622994452) (lf 13221568645)) (node (lf 11342766245) (lf 6346391615862070296604) (lf 9224317901636362715206) (lf 11342766245)) (node (lf 48933166964745) (lf 9298059833138968330294) (lf 48933166964745) (lf 48933166964745)) (node (lf 1777873) (lf 945847192018108454) (lf 1777873) (lf 1777873))) (node (node (lf 95118293082253) (lf 3391869) (lf 137447141654548) (lf 95118293082253)) (node (lf 855780697969049742) (lf 8855337961075482624028) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 100949364644900102929465358) (lf 9372081009808703979598) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 13577380161132323012656) (lf 5534653800828964536328) (lf 13577380161132323012656) (lf 13577380161132323012656))) (node (node (lf 1234031379621265428) (lf 9150296708473952649232) (lf 1098968476816801818) (lf 1234031379621265428)) (node (lf 3825639449) (lf 8855337962174994251806) (lf 3825639449) (lf 3825639449)) (node (lf 47834326425623) (lf 909815644810723340) (lf 47834326425623) (lf 47834326425623)) (node (lf 138004481663163) (lf 7453124193896525578252) (lf 138004481663163) (lf 138004481663163))) (node (node (lf 17044242358287) (lf 9298140877041540218896) (lf 7453367401470543560740) (lf 17044242358287)) (node (lf 12819226783) (lf 9371729710346070769708) (lf 12819226783) (lf 12819226783)) (node (lf 9224371956933029675210) (lf 738678859641421846) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3293455) (lf 1107963581577723918) (lf 3293455) (lf 3293455)))) (node (node (node (lf 1122313) (lf 3424597) (lf 765702099425329172) (lf 1122313)) (node (lf 96218878664843) (lf 6420223628153316507676) (lf 96218878664843) (lf 96218878664843)) (node (lf 1663051) (lf 9298239977124063477814) (lf 1663051) (lf 1663051)) (node (lf 16577781959) (lf 93469293789226) (lf 16577781959) (lf 16577781959))) (node (node (lf 43433863553039) (lf 1144021519950659638) (lf 7453223278585886048278) (lf 43433863553039)) (node (lf 11879686313) (lf 9150566931048665137180) (lf 11879686313) (lf 11879686313)) (node (lf 5436465229) (lf 10805583898) (lf 5436465229) (lf 5436465229)) (node (lf 138555110105300) (lf 891787497707831304) (lf 138555110105300) (lf 138555110105300))) (node (node (lf 118207768879239) (lf 9371720687753653223440) (lf 93465870680090) (lf 118207768879239)) (node (lf 67624059232283) (lf 9298239963929923944478) (lf 67624059232283) (lf 67624059232283)) (node (lf 135804116066455) (lf 141296773840910) (lf 135804116066455) (lf 135804116066455)) (node (lf 16980599005) (lf 6051207673089068548108) (lf 16980599005) (lf 16980599005))) (node (node (lf 999903581619609742) (lf 6198817661073102192664) (lf 7748515307749944885286) (lf 999903581619609742)) (node (lf 1548473) (lf 7600869301964008489006) (lf 1548473) (lf 1548473)) (node (lf 14832853205) (lf 90170758299674) (lf 14832853205) (lf 14832853205)) (node (lf 3490077) (lf 882783596853805070) (lf 3490077) (lf 3490077)))) (node (node (node (lf 110511187435657) (lf 3260783) (lf 1107976775717404692) (lf 110511187435657)) (node (lf 11879686315) (lf 6862972507520915324956) (lf 11879686315) (lf 11879686315)) (node (lf 8634058123378647646346) (lf 9372026955618059157562) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 136354878521512) (lf 1157562556342026308) (lf 136354878521512) (lf 136354878521512))) (node (node (lf 96217938911367) (lf 7822104113566684741648) (lf 7453250300183650320406) (lf 96217938911367)) (node (lf 16443187381) (lf 9371702681051725103134) (lf 16443187381) (lf 16443187381)) (node (lf 16174948553) (lf 882794046778015752) (lf 16174948553) (lf 16174948553)) (node (lf 140204310192311) (lf 891787497707880456) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 119307280507017) (lf 7822239221555506102288) (lf 1126008766681628698) (lf 119307280507017)) (node (lf 4094009373) (lf 8855256902879259574312) (lf 4094009373) (lf 4094009373)) (node (lf 8120901657) (lf 141296774529038) (lf 8120901657) (lf 8120901657)) (node (lf 1153061709118423230) (lf 6272631652368769122316) (lf 1153061709118423230) (lf 1153061709118423230))) (node (node (lf 95119098552453) (lf 6420241640352802766872) (lf 9224281857446180896810) (lf 95119098552453)) (node (lf 5167980613) (lf 9371864819434403758126) (lf 5167980613) (lf 5167980613)) (node (lf 6376054815) (lf 134151224066074) (lf 6376054815) (lf 6376054815)) (node (lf 3457321) (lf 7305676343195658960910) (lf 3457321) (lf 3457321)))) (node (node (node (lf 1155085) (lf 3342711) (lf 1126007667169984532) (lf 1155085)) (node (lf 25841409253391) (lf 8855256896282189807644) (lf 25841409253391) (lf 25841409253391)) (node (lf 13758980237) (lf 9372062994310682837068) (lf 13758980237) (lf 13758980237)) (node (lf 16174915757) (lf 1157560357721391178) (lf 16174915757) (lf 16174915757))) (node (node (lf 82209907429036952849072140) (lf 8855139796094808195088) (lf 9224263832052555104278) (lf 82209907429036952849072140)) (node (lf 12416639127) (lf 7379508364282998194206) (lf 12416639127) (lf 12416639127)) (node (lf 102762974726248130400632852) (lf 88520081440780) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 136905641107641) (lf 7453376393276635529224) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 15944730714125) (lf 9371846788543219826704) (lf 6272640672762163413028) (lf 15944730714125)) (node (lf 4228341807) (lf 8855392010868080934952) (lf 4228341807) (lf 4228341807)) (node (lf 52232909905995) (lf 107762944606228) (lf 52232909905995) (lf 52232909905995)) (node (lf 3350935) (lf 945832894944395276) (lf 3350935) (lf 3350935))) (node (node (lf 100617059360903) (lf 8855337958876459368472) (lf 9224281871739832057924) (lf 100617059360903)) (node (lf 118211393167559) (lf 9298140893534214635566) (lf 118211393167559) (lf 118211393167559)) (node (lf 778321) (lf 945846092506480676) (lf 778321) (lf 778321)) (node (lf 3277117) (lf 9224281842053018107918) (lf 3277117) (lf 3277117))))) (node (node (node (node (lf 882795696314450053) (lf 3162443) (lf 90162369609748) (lf 882795696314450053)) (node (lf 11342766217) (lf 6862900449926877265948) (lf 945866979804856394) (lf 11342766217)) (node (lf 119310502125765) (lf 8855364996966898057270) (lf 119310502125765) (lf 119310502125765)) (node (lf 1712289) (lf 1157559255793827878) (lf 1712289) (lf 1712289))) (node (node (lf 112710479093893) (lf 3506557) (lf 747680004065935382) (lf 112710479093893)) (node (lf 3288719401) (lf 9371864809538799108124) (lf 3288719401) (lf 3288719401)) (node (lf 114912858267791) (lf 9372081013107238862932) (lf 114912858267791) (lf 114912858267791)) (node (lf 16174948529) (lf 639585915219591176) (lf 16174948529) (lf 16174948529))) (node (node (lf 46732801155093) (lf 6420223621556246741008) (lf 882796790993436698) (lf 46732801155093)) (node (lf 8120639513) (lf 7896134291938117009438) (lf 8120639513) (lf 8120639513)) (node (lf 103367511432038939215052822) (lf 88520082178060) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 9372081034554964132026) (lf 76967558938636) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 52228882915343) (lf 9372062961325334003728) (lf 9224254832549881741348) (lf 52228882915343)) (node (lf 516129) (lf 7527172396562072010796) (lf 516129) (lf 516129)) (node (lf 1126020867820241098) (lf 1157518572789252118) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 3440913) (lf 6124994650483552600078) (lf 3440913) (lf 3440913)))) (node (node (node (lf 40134926082057) (lf 3359063) (lf 945846087204503572) (lf 40134926082057)) (node (lf 129205167055019) (lf 7600815248872875294748) (lf 129205167055019) (lf 129205167055019)) (node (lf 181425459003467) (lf 8043681238323460374586) (lf 181425459003467) (lf 181425459003467)) (node (lf 16175128777) (lf 1157560355573907498) (lf 16175128777) (lf 16175128777))) (node (node (lf 1216014783430770703) (lf 1080983770423492698) (lf 9224110709665224228886) (lf 1216014783430770703)) (node (lf 16174686377) (lf 9372026939125384740892) (lf 16174686377) (lf 16174686377)) (node (lf 7583965261) (lf 1157502079175065608) (lf 7583965261) (lf 7583965261)) (node (lf 1135043461982617780) (lf 1098953083653881864) (lf 1135043461982617780) (lf 1135043461982617780))) (node (node (lf 819742003801809030) (lf 7600842263873569800208) (lf 891820483057057818) (lf 819742003801809030)) (node (lf 16845873339) (lf 6420241649148895789096) (lf 16845873339) (lf 16845873339)) (node (lf 9076770979996205891734) (lf 1157516373229092878) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 9445872513900345000124) (lf 7748308127873434304524) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 270365) (lf 7600770210677578252312) (lf 9224263840848648126502) (lf 270365)) (node (lf 1515697) (lf 8855256906177794457646) (lf 1515697) (lf 1515697)) (node (lf 14832804045) (lf 93469293232154) (lf 14832804045) (lf 14832804045)) (node (lf 3490079) (lf 78072707760142) (lf 3490079) (lf 3490079)))) (node (node (node (lf 7379382255801213173892) (lf 3375473) (lf 909820588183601172) (lf 7379382255801213173892)) (node (lf 11611234445) (lf 7822203199355556839452) (lf 11611234445) (lf 11611234445)) (node (lf 44535388872717) (lf 9298086864632337252424) (lf 44535388872717) (lf 44535388872717)) (node (lf 1925291) (lf 1157540566243360838) (lf 1925291) (lf 1925291))) (node (node (lf 7600770206283894702214) (lf 9297843639466133225488) (lf 7305793441184017317910) (lf 7600770206283894702214)) (node (lf 134702591025317) (lf 9371720695450234617886) (lf 134702591025317) (lf 134702591025317)) (node (lf 50033618231379) (lf 909815644542287880) (lf 50033618231379) (lf 50033618231379)) (node (lf 1117028512710705334) (lf 1098953083653931016) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 7969822190145161576584) (lf 7600896307069098344464) (lf 1107996566926999578) (lf 7969822190145161576584)) (node (lf 12685107381) (lf 8043618178033072422952) (lf 12685107381) (lf 12685107381)) (node (lf 14564384921) (lf 1157560353694859278) (lf 14564384921) (lf 14564384921)) (node (lf 1056893) (lf 7748398199865981878284) (lf 1056893) (lf 1056893))) (node (node (lf 94569275629700) (lf 8855220865286147522584) (lf 9224317886243199926314) (lf 94569275629700)) (node (lf 112713432342661) (lf 8855364992568851546158) (lf 112713432342661) (lf 112713432342661)) (node (lf 14967070935) (lf 137449758998554) (lf 14967070935) (lf 14967070935)) (node (lf 3195179) (lf 7453367389375915655182) (lf 3195179) (lf 3195179)))) (node (node (node (lf 42334217805837) (lf 3449251) (lf 1098987168514752532) (lf 42334217805837)) (node (lf 61026049777679) (lf 7600896313666168111132) (lf 61026049777679) (lf 61026049777679)) (node (lf 14832738501) (lf 8043744299713359953998) (lf 14832738501) (lf 14832738501)) (node (lf 131957100478636) (lf 1157562557281550418) (lf 131957100478636) (lf 131957100478636))) (node (node (lf 114908697059465) (lf 6346391609265000529936) (lf 945838392502534166) (lf 114908697059465)) (node (lf 12819292311) (lf 7822239229252087496734) (lf 12819292311) (lf 12819292311)) (node (lf 121510330785989) (lf 88520081489932) (lf 121510330785989) (lf 121510330785989)) (node (lf 69827377979483) (lf 9002920909869565952008) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 51129237069837) (lf 7822347307946563190800) (lf 7748380198661611896868) (lf 51129237069837)) (node (lf 4228309023) (lf 9298122875837170237480) (lf 4228309023) (lf 4228309023)) (node (lf 67626072694859) (lf 111061479538708) (lf 67626072694859) (lf 67626072694859)) (node (lf 3514795) (lf 1098955282677874700) (lf 3514795) (lf 3514795))) (node (node (lf 1035923583082487942) (lf 7896134288639582126104) (lf 9224317900536851087428) (lf 1035923583082487942)) (node (lf 118210990497927) (lf 9372026949020989390894) (lf 118210990497927) (lf 118210990497927)) (node (lf 1056849) (lf 1157559255659610148) (lf 1056849) (lf 1056849)) (node (lf 3473729) (lf 9224317870850037137422) (lf 3473729) (lf 3473729)))))) (node (node (node (node (node (lf 1597573) (lf 3162439) (lf 82465117093908) (lf 1597573)) (node (lf 22542605918217) (lf 9298122867041077215256) (lf 9224471022924181962820) (lf 22542605918217)) (node (lf 7896134315035445444742) (lf 7822320306140008218676) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1827025) (lf 1157518573862993958) (lf 1827025) (lf 1827025))) (node (node (lf 95117487743115) (lf 3195259) (lf 1098989367538040852) (lf 95117487743115)) (node (lf 96218744414351) (lf 9150422815860589019164) (lf 96218744414351) (lf 96218744414351)) (node (lf 1695823) (lf 8855419053356566134862) (lf 1695823) (lf 1695823)) (node (lf 62129856700463) (lf 141304022384750) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 7674638256168252833928) (lf 7379409277394614468624) (lf 747687700647411738) (lf 7674638256168252833928)) (node (lf 105015642742935) (lf 7822257243650597011486) (lf 105015642742935) (lf 105015642742935)) (node (lf 9003002018649834406084) (lf 1157516373094875148) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 1702429936633724986) (lf 9224317867551502254088) (lf 1702429936633724986) (lf 1702429936633724986))) (node (node (lf 85837127663781805736280076) (lf 9371873810140984098832) (lf 7305676355290286866468) (lf 85837127663781805736280076)) (node (lf 12819325111) (lf 9372080988917983051816) (lf 12819325111) (lf 12819325111)) (node (lf 121510733439179) (lf 134151224066068) (lf 121510733439179) (lf 121510733439179)) (node (lf 3293449) (lf 765690004797292558) (lf 3293449) (lf 3293449)))) (node (node (node (lf 10134610055) (lf 3342667) (lf 111055640674324) (lf 10134610055)) (node (lf 6789194545579406164104) (lf 7895918118056491204636) (lf 9076897073632771997770) (lf 6789194545579406164104)) (node (lf 13490512009) (lf 8855392018564662329398) (lf 13490512009) (lf 13490512009)) (node (lf 15705358530) (lf 1157532867782803498) (lf 15705358530) (lf 15705358530))) (node (node (lf 7527046280383705464964) (lf 3441023) (lf 945838390623027222) (lf 7527046280383705464964)) (node (lf 3288670225) (lf 9371873816738053865500) (lf 3288670225) (lf 3288670225)) (node (lf 999913480378728646) (lf 9298239996915272777818) (lf 999913480378728646) (lf 999913480378728646)) (node (lf 66528305913909) (lf 7748272096877392019464) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 47830836387863) (lf 8855193839290336739344) (lf 1098969576328445978) (lf 47830836387863)) (node (lf 12416622761) (lf 7896161313535881281566) (lf 12416622761) (lf 12416622761)) (node (lf 135804653068499) (lf 1125988426924900364) (lf 135804653068499) (lf 135804653068499)) (node (lf 14020102025499227619420) (lf 891789696731086860) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 86441664369572614550765582) (lf 6715317487938654404632) (lf 1098968476817408036) (lf 86441664369572614550765582)) (node (lf 1056817) (lf 8855419034664868462636) (lf 1056817) (lf 1056817)) (node (lf 6241869853) (lf 909815645481811990) (lf 6241869853) (lf 6241869853)) (node (lf 3408153) (lf 7748308128972945932302) (lf 3408153) (lf 3408153)))) (node (node (node (lf 110512261111943) (lf 3440993) (lf 765703198936973332) (lf 110512261111943)) (node (lf 1053944579064422538) (lf 9371702679952213475356) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 120410282221707) (lf 9371873833230728282170) (lf 120410282221707) (lf 120410282221707)) (node (lf 16712081609) (lf 945863684692525124) (lf 16712081609) (lf 16712081609))) (node (node (lf 96216999387271) (lf 5829855753602429288464) (lf 7748380190965030502422) (lf 96216999387271)) (node (lf 1523892) (lf 7379454321087469649950) (lf 1523892) (lf 1523892)) (node (lf 14027448525) (lf 725162012505718792) (lf 14027448525) (lf 14027448525)) (node (lf 69826975031351) (lf 7231799291609604079624) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 1253401) (lf 9150368766067990708240) (lf 1107993268392067098) (lf 1253401)) (node (lf 1126004373065261226) (lf 7822203205952626606120) (lf 1126004373065261226) (lf 1126004373065261226)) (node (lf 8120901719) (lf 891801246435426318) (lf 8120901719) (lf 8120901719)) (node (lf 115457138711704186634616894) (lf 882782497342177292) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 1319065) (lf 6420223625954293252120) (lf 882798992835510314) (lf 1319065)) (node (lf 2105505) (lf 8855274920576303972398) (lf 2105505) (lf 2105505)) (node (lf 16980353181) (lf 141300532297754) (lf 16980353181) (lf 16980353181)) (node (lf 3162407) (lf 7748371179367729233934) (lf 3162407) (lf 3162407)))) (node (node (node (lf 9597722763) (lf 3506545) (lf 1125993373518610452) (lf 9597722763)) (node (lf 12684992677) (lf 9371729701549977747484) (lf 12684992677) (lf 12684992677)) (node (lf 114912724082885) (lf 9372026963314640552008) (lf 114912724082885) (lf 114912724082885)) (node (lf 16175161549) (lf 1157560357452955718) (lf 16175161549) (lf 16175161549))) (node (node (lf 1187857) (lf 6420169578360718196752) (lf 9076680872263355498518) (lf 1187857)) (node (lf 65425170161703) (lf 7895990176750040891422) (lf 65425170161703) (lf 65425170161703)) (node (lf 119860996235458) (lf 141296371875848) (lf 119860996235458) (lf 119860996235458)) (node (lf 13872528070710259286072) (lf 7231889363602151653384) (lf 13872528070710259286072) (lf 13872528070710259286072))) (node (node (lf 3959660571) (lf 7527172381168909221904) (lf 1126015363751493658) (lf 3959660571)) (node (lf 12685058205) (lf 9298059825442386935848) (lf 12685058205) (lf 12685058205)) (node (lf 14564270233) (lf 17247191060) (lf 14564270233) (lf 14564270233)) (node (lf 2105593) (lf 9224254819355742208012) (lf 2105593) (lf 2105593))) (node (node (lf 1324087980348211239) (lf 8855256894083166552088) (lf 9002902928456405270596) (lf 1324087980348211239)) (node (lf 954873085387358340) (lf 9298113871936450363438) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 17114587351) (lf 1157518573728776228) (lf 17114587351) (lf 17114587351)) (node (lf 3391789) (lf 9224254820455253835790) (lf 3391789) (lf 3391789))))) (node (node (node (node (lf 106661890015364) (lf 3293511) (lf 882787994900283412) (lf 106661890015364)) (node (lf 10920724719606218129416) (lf 9372026936926361485336) (lf 9224281872839343685702) (lf 10920724719606218129416)) (node (lf 1646665) (lf 9372026952319524274228) (lf 1646665) (lf 1646665)) (node (lf 1810641) (lf 1157533967026012198) (lf 1810641) (lf 1810641))) (node (node (lf 112711552835723) (lf 3309947) (lf 1108000964973576212) (lf 112711552835723)) (node (lf 855780697969082534) (lf 7600959364060951412764) (lf 855780697969082534) (lf 855780697969082534)) (node (lf 61028197556239) (lf 9298239990318203011150) (lf 61028197556239) (lf 61028197556239)) (node (lf 1648379043718479918) (lf 1157562559563251828) (lf 1648379043718479918) (lf 1648379043718479918))) (node (node (lf 221207) (lf 7895918111459421437968) (lf 909817289648668698) (lf 221207)) (node (lf 3825655849) (lf 9297996769550045495326) (lf 3825655849) (lf 3825655849)) (node (lf 1761367) (lf 1157532865769537548) (lf 1761367) (lf 1761367)) (node (lf 139105067032763) (lf 6272532573176966791180) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 990895282853224588) (lf 9298113855443775946768) (lf 9002776810074652622884) (lf 990895282853224588)) (node (lf 12819292335) (lf 7822203208151649861676) (lf 12819292335) (lf 12819292335)) (node (lf 138003676356819) (lf 137449758998548) (lf 138003676356819) (lf 138003676356819)) (node (lf 3326221) (lf 945833992576466958) (lf 3326221) (lf 3326221)))) (node (node (node (lf 13355901063) (lf 3359055) (lf 135247849275412) (lf 13355901063)) (node (lf 163831125213227) (lf 9297870667660967264284) (lf 9224471030620763357266) (lf 163831125213227)) (node (lf 13490495625) (lf 9150548930943806783542) (lf 13490495625) (lf 13490495625)) (node (lf 2023655) (lf 1157536166317735978) (lf 2023655) (lf 2023655))) (node (node (lf 1171471) (lf 927848736091652124) (lf 6125057705276382412822) (lf 1171471)) (node (lf 11879702697) (lf 9371900838335818137628) (lf 11879702697) (lf 11879702697)) (node (lf 999913480378695822) (lf 9372063014101892137072) (lf 999913480378695822) (lf 999913480378695822)) (node (lf 139104933028021) (lf 747672307484491784) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 47832447049751) (lf 7600833256674315042832) (lf 891806189405683738) (lf 47832447049751)) (node (lf 16711622809) (lf 9150566932148176764958) (lf 16711622809) (lf 16711622809)) (node (lf 135804116164759) (lf 725162012908371982) (lf 135804116164759) (lf 135804116164759)) (node (lf 14020102025498824769596) (lf 1098955282677137420) (lf 14020102025498824769596) (lf 14020102025498824769596))) (node (node (lf 855771900802154638) (lf 8043483061248158040088) (lf 7231889380094826070054) (lf 855771900802154638)) (node (lf 1564849) (lf 9372062976718496792620) (lf 1564849) (lf 1564849)) (node (lf 8389369933) (lf 141297311399958) (lf 8389369933) (lf 8389369933)) (node (lf 3375389) (lf 9224047654872394416142) (lf 3375389) (lf 3375389)))) (node (node (node (lf 110511187370117) (lf 3539297) (lf 945847186716147732) (lf 110511187370117)) (node (lf 11068316686594672459788) (lf 8043555121041219354652) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 8634058124478226456770) (lf 9298140900131284402234) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 136355549855944) (lf 1157559257807093828) (lf 136355549855944) (lf 136355549855944))) (node (node (lf 96217938911371) (lf 6862873421732043227152) (lf 9224119716864478986262) (lf 96217938911371)) (node (lf 11363716799950966136852) (lf 8043537107742221467678) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 14027432137) (lf 747686057956655112) (lf 14027432137) (lf 14027432137)) (node (lf 140204444672183) (lf 747672307484540936) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 84628054252200188107210760) (lf 7600869285471334072336) (lf 108859033698330) (lf 84628054252200188107210760)) (node (lf 8389107771) (lf 7379517376979811090472) (lf 8389107771) (lf 8389107771)) (node (lf 5973385241) (lf 945844441963970574) (lf 5973385241) (lf 5973385241)) (node (lf 1153061709118619870) (lf 76973196132364) (lf 1153061709118619870) (lf 1153061709118619870))) (node (node (lf 3557105701) (lf 7895963151853741735960) (lf 9002902914162754109482) (lf 3557105701)) (node (lf 1663171) (lf 8855337970971087274030) (lf 1663171) (lf 1663171)) (node (lf 6376087583) (lf 141301337702426) (lf 6376087583) (lf 6376087583)) (node (lf 3309863) (lf 7453232281387094294542) (lf 3309863) (lf 3309863)))) (node (node (node (lf 13624270987) (lf 3252619) (lf 107759522054164) (lf 13624270987)) (node (lf 1433647) (lf 7379517370382741323804) (lf 1433647) (lf 1433647)) (node (lf 13758980293) (lf 9371873843126332932172) (lf 13758980293) (lf 13758980293)) (node (lf 15772262573) (lf 111061479833674) (lf 15772262573) (lf 15772262573))) (node (node (lf 26939175837705) (lf 7822122127965194256400) (lf 891795196973989910) (lf 26939175837705)) (node (lf 11437512784544570728470) (lf 9297942726354516951070) (lf 11437512784544570728470) (lf 11437512784544570728470)) (node (lf 46734814781461) (lf 1125988426656464904) (lf 46734814781461) (lf 46734814781461)) (node (lf 16712130745) (lf 882780301137838088) (lf 16712130745) (lf 16712130745))) (node (node (lf 6107160603) (lf 8043681215233716191248) (lf 1108019656671526938) (lf 6107160603)) (node (lf 16980091037) (lf 9298086847040151207976) (lf 16980091037) (lf 16980091037)) (node (lf 67626206978131) (lf 141298384551956) (lf 67626206978131) (lf 67626206978131)) (node (lf 3252619) (lf 9002920912068589207564) (lf 3252619) (lf 3252619))) (node (node (lf 100617059377319) (lf 7822320290746845429784) (lf 909834884250943556) (lf 100617059377319)) (node (lf 179225630408775) (lf 9298122879135705120814) (lf 179225630408775) (lf 179225630408775)) (node (lf 17114587295) (lf 1157533966891794468) (lf 17114587295) (lf 17114587295)) (node (lf 3359031) (lf 909805197436993550) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 11074117765) (lf 3457353) (lf 82470754238484) (lf 11074117765)) (node (lf 97318121824393) (lf 6420178592157042720796) (lf 1098987168515080262) (lf 97318121824393)) (node (lf 12101460473106039095304) (lf 9371846809433940754486) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 2105561) (lf 1157540564095877158) (lf 2105561) (lf 2105561))) (node (node (lf 112710479126669) (lf 3416479) (lf 1108019656671526932) (lf 112710479126669)) (node (lf 855780147877691534) (lf 9298059818845317169180) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 100949364644900102929432590) (lf 9371927890719907987540) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1657395039200477232) (lf 630578716367486984) (lf 1657395039200477232) (lf 1657395039200477232))) (node (node (lf 1946361877) (lf 9297870661063897497616) (lf 1107975676205760538) (lf 1946361877)) (node (lf 8120639541) (lf 7600977379558972555294) (lf 8120639541) (lf 8120639541)) (node (lf 65426781003799) (lf 1157536164304470028) (lf 65426781003799) (lf 65426781003799)) (node (lf 1144052860663447770) (lf 7748272099076415275020) (lf 1144052860663447770) (lf 1144052860663447770))) (node (node (lf 34636696870935) (lf 9371927853336512643088) (lf 7748515306650433257508) (lf 34636696870935)) (node (lf 17114325167) (lf 9371765739143089799212) (lf 17114325167) (lf 17114325167)) (node (lf 999920078253867210) (lf 1157515274254319638) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3326223) (lf 1125977980355641358) (lf 3326223) (lf 3326223)))) (node (node (node (lf 22541666230281) (lf 3473749) (lf 882795691481792532) (lf 22541666230281)) (node (lf 102815948431499) (lf 6715371533333206204444) (lf 102815948431499) (lf 102815948431499)) (node (lf 50033081294923) (lf 9372026953419035902006) (lf 50033081294923) (lf 50033081294923)) (node (lf 16577781927) (lf 141298653577258) (lf 16577781927) (lf 16577781927))) (node (node (lf 43433863667727) (lf 981891933633462330) (lf 738672809643114518) (lf 43433863667727)) (node (lf 11879686289) (lf 9298140883638609985564) (lf 11879686289) (lf 11879686289)) (node (lf 5436465225) (lf 93469293944874) (lf 5436465225) (lf 5436465225)) (node (lf 138555110105268) (lf 909801896485748744) (lf 138555110105268) (lf 138555110105268))) (node (node (lf 118209782161559) (lf 6862972500923845558288) (lf 1098971775351734298) (lf 118209782161559)) (node (lf 67624193450027) (lf 9372026940224896368670) (lf 67624193450027) (lf 67624193450027)) (node (lf 9076798002144061571270) (lf 738678859104550926) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16980549853) (lf 7231799293808627335180) (lf 16980549853) (lf 16980549853))) (node (node (lf 8191210140627843072142) (lf 6420178589958019465240) (lf 882796793812254758) (lf 8191210140627843072142)) (node (lf 1548465) (lf 7600878309163263246382) (lf 1548465) (lf 1548465)) (node (lf 14832853197) (lf 141298250317850) (lf 14832853197) (lf 14832853197)) (node (lf 3359007) (lf 891790796242763790) (lf 3359007) (lf 3359007)))) (node (node (node (lf 110512261177481) (lf 3285391) (lf 1125991174495322132) (lf 110512261177481)) (node (lf 95119232770189) (lf 7379481341585722294300) (lf 95119232770189) (lf 95119232770189)) (node (lf 8634058124478159274122) (lf 9372062984415078187066) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 136355549610152) (lf 909835987185123398) (lf 136355549610152) (lf 136355549610152))) (node (node (lf 113810124955783) (lf 7895891089861657165840) (lf 7748398205363540017174) (lf 113810124955783)) (node (lf 12685058213) (lf 6420241643651337650206) (lf 12685058213) (lf 12685058213)) (node (lf 16174948497) (lf 1157532865501102088) (lf 16174948497) (lf 16174948497)) (node (lf 1144050661371723990) (lf 909801896485797896) (lf 1144050661371723990) (lf 1144050661371723990))) (node (node (lf 828750302635278472) (lf 7896026197850478526480) (lf 945866977925742618) (lf 828750302635278472)) (node (lf 8389107757) (lf 9297978760649094119464) (lf 8389107757) (lf 8389107757)) (node (lf 14564384981) (lf 1098966829294845966) (lf 14564384981) (lf 14564384981)) (node (lf 1153061708849987774) (lf 7231871351402665394188) (lf 1153061708849987774) (lf 1153061708849987774))) (node (node (lf 99517145063557) (lf 7895981166252251250712) (lf 945849387618811946) (lf 99517145063557)) (node (lf 5704884293) (lf 7822347324439237607470) (lf 5704884293) (lf 5704884293)) (node (lf 8523604047) (lf 141303619682330) (lf 8523604047) (lf 8523604047)) (node (lf 3506473) (lf 7453250295785603809294) (lf 3506473) (lf 3506473)))) (node (node (node (lf 24740957921293) (lf 3375481) (lf 909835981346619412) (lf 24740957921293)) (node (lf 61026049810471) (lf 9297978754052024352796) (lf 61026049810471) (lf 61026049810471)) (node (lf 14027432133) (lf 9372081008709192351820) (lf 14027432133) (lf 14027432133)) (node (lf 16980222125) (lf 1157562556744679498) (lf 16980222125) (lf 16980222125))) (node (node (lf 82209907429036952849072136) (lf 9297861653864642740240) (lf 7748542320551616135190) (lf 82209907429036952849072136)) (node (lf 16577405111) (lf 7600869293167915466782) (lf 16577405111) (lf 16577405111)) (node (lf 102762974726248130400518164) (lf 141296639574028) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 16711884985) (lf 7748524298456525225992) (lf 16711884985) (lf 16711884985))) (node (node (lf 33537051025429) (lf 7600977371862391160848) (lf 7231871364596804927524) (lf 33537051025429)) (node (lf 4228341791) (lf 9298113868637915480104) (lf 4228341791) (lf 4228341791)) (node (lf 67626341195851) (lf 141300398063636) (lf 67626341195851) (lf 67626341195851)) (node (lf 3416479) (lf 9002956940865608237068) (lf 3416479) (lf 3416479))) (node (node (lf 127005875364007) (lf 9298059816646293913624) (lf 945863681269973060) (lf 127005875364007)) (node (lf 127007486189767) (lf 9371927869829187059758) (lf 127007486189767) (lf 127007486189767)) (node (lf 778273) (lf 1157540563961659428) (lf 778273) (lf 778273)) (node (lf 3350935) (lf 945833994456023054) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 9597689991) (lf 3195211) (lf 91262015455252) (lf 9597689991)) (node (lf 97318121808009) (lf 7379409283991684235292) (lf 9002956974950468698186) (lf 97318121808009)) (node (lf 13490512069) (lf 9150512902146787754038) (lf 13490512069) (lf 13490512069)) (node (lf 9445732885817342951584) (lf 1107976778603741222) (lf 9445732885817342951584) (lf 9445732885817342951584))) (node (node (lf 112711552835717) (lf 3539325) (lf 765694402843852822) (lf 112711552835717)) (node (lf 3288719377) (lf 7822347314543632957468) (lf 3288719377) (lf 3288719377)) (node (lf 122609439695047) (lf 9371927891819419615318) (lf 122609439695047) (lf 122609439695047)) (node (lf 2007157) (lf 6051171642093026263048) (lf 2007157) (lf 2007157))) (node (node (lf 46732801187861) (lf 7379454313390888255504) (lf 891803990382395418) (lf 46732801187861)) (node (lf 12416639157) (lf 8043708244528061857822) (lf 12416639157) (lf 12416639157)) (node (lf 119311441748167) (lf 141296640311308) (lf 119311441748167) (lf 119311441748167)) (node (lf 1135045110511911098) (lf 738667307118788620) (lf 1135045110511911098) (lf 1135045110511911098))) (node (node (lf 52231030431771) (lf 9372080975723843518480) (lf 7748542328248197529636) (lf 52231030431771)) (node (lf 499761) (lf 9371846803936382615596) (lf 499761) (lf 499761)) (node (lf 1126021967331868874) (lf 882794047717539862) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 3457297) (lf 6272568603073497448462) (lf 3457297) (lf 3457297)))) (node (node (node (lf 1188989886728896521) (lf 3473755) (lf 90167335747604) (lf 1188989886728896521)) (node (lf 837765199746654346) (lf 7822176177757792567324) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 181425459019851) (lf 8043699252721969889338) (lf 181425459019851) (lf 181425459019851)) (node (lf 16175128745) (lf 1157562554597195818) (lf 16175128745) (lf 16175128745))) (node (node (lf 87420906365067) (lf 1144034165206794330) (lf 6272640665065582018582) (lf 87420906365067)) (node (lf 16174686353) (lf 9372080982320913285148) (lf 16174686353) (lf 16174686353)) (node (lf 5436448785) (lf 725157614459142152) (lf 5436448785) (lf 5436448785)) (node (lf 2023543) (lf 1107960283042840584) (lf 2023543) (lf 2023543))) (node (node (lf 963857191877664902) (lf 7822203192758487072784) (lf 909834881834975258) (lf 963857191877664902)) (node (lf 12819325099) (lf 8043555127638289121320) (lf 12819325099) (lf 12819325099)) (node (lf 9076798002144061472918) (lf 765700456868823054) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 2089087) (lf 9002686724887965515788) (lf 2089087) (lf 2089087))) (node (node (lf 270361) (lf 7895918115857467949080) (lf 945847188595556390) (lf 270361)) (node (lf 1515681) (lf 9150404811357684154414) (lf 1515681) (lf 1515681)) (node (lf 16980353237) (lf 141298653020186) (lf 16980353237) (lf 16980353237)) (node (lf 3522847) (lf 1098956382188814350) (lf 3522847) (lf 3522847)))) (node (node (node (lf 7379454313395251101828) (lf 3408241) (lf 945849385739436052) (lf 7379454313395251101828)) (node (lf 97318390243469) (lf 7895990175650529263644) (lf 97318390243469) (lf 97318390243469)) (node (lf 12249052440094493458500) (lf 9371873840927309676616) (lf 12249052440094493458500) (lf 12249052440094493458500)) (node (lf 16846250187) (lf 108862456578118) (lf 16846250187) (lf 16846250187))) (node (node (lf 7600842263877932630150) (lf 9371630615761105649680) (lf 7453367393773962166294) (lf 7600842263877932630150)) (node (lf 134702859460773) (lf 6862972508620426952734) (lf 134702859460773) (lf 134702859460773)) (node (lf 1522266157846528083) (lf 1157536164036034568) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 1144050110474928310) (lf 6125057697579801018376) (lf 1144050110474928310) (lf 1144050110474928310))) (node (node (lf 972878685320454280) (lf 7896044212248988041232) (lf 1126010965704917018) (lf 972878685320454280)) (node (lf 12685107373) (lf 7600959370658021179432) (lf 12685107373) (lf 12685107373)) (node (lf 14564368585) (lf 1157562552718147598) (lf 14564368585) (lf 14564368585)) (node (lf 1056889) (lf 7453367388276404027404) (lf 1056889) (lf 1056889))) (node (node (lf 98967322140804) (lf 9371729699350954491928) (lf 1125993373519167530) (lf 98967322140804)) (node (lf 117111478853765) (lf 9150512897748741242926) (lf 117111478853765) (lf 117111478853765)) (node (lf 14967070927) (lf 141304022384666) (lf 14967070927) (lf 14967070927)) (node (lf 3244331) (lf 7748515294555805351950) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1206988891270283277) (lf 3473785) (lf 1107994367903711252) (lf 1206988891270283277)) (node (lf 97318524510375) (lf 7822257242551085383708) (lf 97318524510375) (lf 97318524510375)) (node (lf 121509793800333) (lf 8855401038958056620110) (lf 121509793800333) (lf 121509793800333)) (node (lf 138554170245292) (lf 134151224066158) (lf 138554170245292) (lf 138554170245292))) (node (node (lf 97316510998665) (lf 6420178585559972954128) (lf 9224317875248083648534) (lf 97316510998665)) (node (lf 16577454263) (lf 7896026205547059920926) (lf 16577454263) (lf 16577454263)) (node (lf 134705007206611) (lf 141296639623180) (lf 134705007206611) (lf 134705007206611)) (node (lf 69827377979451) (lf 9224281838754483224584) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 51131384569883) (lf 7896134284241535614992) (lf 747687705479266340) (lf 51131384569883)) (node (lf 8523341879) (lf 9371909852132142661672) (lf 8523341879) (lf 8523341879)) (node (lf 50033349713947) (lf 115459526115348) (lf 50033349713947) (lf 50033349713947)) (node (lf 3547567) (lf 675618010907705358) (lf 3547567) (lf 3547567))) (node (node (lf 1035927981128999046) (lf 8855364980474223640600) (lf 1098986069003452484) (lf 1035927981128999046)) (node (lf 127007083520135) (lf 9298276001523035996206) (lf 127007083520135) (lf 127007083520135)) (node (lf 663585) (lf 1157560355171254308) (lf 663585) (lf 663585)) (node (lf 3506497) (lf 1098956382189502478) (lf 3506497) (lf 3506497)))))) (node (node (node (node (node (lf 1138823) (lf 3211591) (lf 738672804676943892) (lf 1138823)) (node (lf 26940786663433) (lf 9298140881439586730008) (lf 9224480030123436720196) (lf 26940786663433)) (node (lf 8486430125394151096454) (lf 9371864822732938641460) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 2105567) (lf 882796797234806822) (lf 2105567) (lf 2105567))) (node (node (lf 112709673787531) (lf 3219847) (lf 1107996566926999572) (lf 112709673787531)) (node (lf 105015105904783) (lf 9297996768450533867548) (lf 105015105904783) (lf 105015105904783)) (node (lf 44535523106831) (lf 9150566958536455831630) (lf 44535523106831) (lf 44535523106831)) (node (lf 69826438094895) (lf 1108019659557224564) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 188437) (lf 7526983229984559317008) (lf 765702099425329178) (lf 188437)) (node (lf 135802505322663) (lf 8043618172535514284062) (lf 135802505322663) (lf 135802505322663)) (node (lf 990910679573217476) (lf 765700456734605324) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 140204713140459) (lf 1125974681821495304) (lf 140204713140459) (lf 140204713140459))) (node (node (lf 85837127663781805736230924) (lf 7896161305839299887120) (lf 7453250307880231714852) (lf 85837127663781805736230924)) (node (lf 12819325103) (lf 6862972516317008347180) (lf 12819325103) (lf 12819325103)) (node (lf 138003542139091) (lf 141303619682324) (lf 138003542139091) (lf 138003542139091)) (node (lf 3326217) (lf 882783596853755918) (lf 3326217) (lf 3326217)))) (node (node (node (lf 11208351879) (lf 3391821) (lf 115454224056340) (lf 11208351879)) (node (lf 1400875) (lf 8043492070646436053020) (lf 9224471026222716846154) (lf 1400875)) (node (lf 14027399365) (lf 9298113876334496874550) (lf 14027399365) (lf 14027399365)) (node (lf 958533) (lf 891806195512819754) (lf 958533) (lf 958533))) (node (node (lf 7527046286980976582794) (lf 3473791) (lf 82470754271254) (lf 7527046286980976582794)) (node (lf 7583703081) (lf 7896161312436369653788) (lf 7583703081) (lf 7583703081)) (node (lf 8191291231262545068174) (lf 9372026973210245202010) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 8389566517) (lf 9002650693891923230728) (lf 8389566517) (lf 8389566517))) (node (node (lf 47832447000599) (lf 9297915697060171284496) (lf 1107976775717404698) (lf 47832447000599)) (node (lf 12416622745) (lf 8855392005370522796062) (lf 12416622745) (lf 12416622745)) (node (lf 122609976631447) (lf 1157562552583929868) (lf 122609976631447) (lf 122609976631447)) (node (lf 14020102025499227619388) (lf 909804095509004300) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 105014031999119) (lf 6862891440528599253016) (lf 9076897052742051069988) (lf 105014031999119)) (node (lf 96718788214909369626001440) (lf 9298140892434703007788) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 6241820749) (lf 1157536164975558678) (lf 6241820749) (lf 6241820749)) (node (lf 3424537) (lf 675618016813301774) (lf 3424537) (lf 3424537)))) (node (node (node (lf 92918464454789) (lf 3473761) (lf 882796790993436692) (lf 92918464454789)) (node (lf 1417261) (lf 6420241642551826022428) (lf 1417261) (lf 1417261)) (node (lf 129206375243915) (lf 8043735281518988918842) (lf 129206375243915) (lf 129206375243915)) (node (lf 16712081577) (lf 1157540566109143108) (lf 16712081577) (lf 16712081577))) (node (node (lf 113809185431687) (lf 6198790635077291409424) (lf 747680008897871894) (lf 113809185431687)) (node (lf 1523894) (lf 7600815249972386922526) (lf 1523894) (lf 1523894)) (node (lf 14027448521) (lf 1157507576733286408) (lf 14027448521) (lf 14027448521)) (node (lf 1684415537923154006) (lf 7748308125674411048968) (lf 1684415537923154006) (lf 1684415537923154006))) (node (node (lf 13745439023113) (lf 9297942718657935556624) (lf 1126007667169984538) (lf 13745439023113)) (node (lf 4094124085) (lf 9297942731852075089960) (lf 4094124085) (lf 4094124085)) (node (lf 5973401625) (lf 1157533965415399438) (lf 5973401625) (lf 5973401625)) (node (lf 115457138711704186097745982) (lf 891789696731136012) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 1319057) (lf 6715371531134182948888) (lf 9002893906963499352106) (lf 1319057)) (node (lf 9445588753034933305504) (lf 9297996778346138517550) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 1826911) (lf 111061479538714) (lf 1826911) (lf 1826911)) (node (lf 3211559) (lf 9002749776382260445198) (lf 3211559) (lf 3211559)))) (node (node (node (lf 11476770955) (lf 3539313) (lf 891820483057057812) (lf 11476770955)) (node (lf 11611185293) (lf 6862999529118679597084) (lf 11611185293) (lf 11611185293)) (node (lf 14027432139) (lf 9372081006510169096264) (lf 14027432139) (lf 14027432139)) (node (lf 16175161517) (lf 1126008769299300422) (lf 16175161517) (lf 16175161517))) (node (node (lf 9346855575561) (lf 6862891436130552741904) (lf 9224254824853300346902) (lf 9346855575561)) (node (lf 65424633159703) (lf 8043564129339985739806) (lf 65424633159703) (lf 65424633159703)) (node (lf 119861130453186) (lf 1157559253780561928) (lf 119861130453186) (lf 119861130453186)) (node (lf 13872528070710125068344) (lf 7453250292487068925960) (lf 13872528070710125068344) (lf 13872528070710125068344))) (node (node (lf 6107144219) (lf 7600959357463881646096) (lf 134148204118042) (lf 6107144219)) (node (lf 16980091061) (lf 7822347321140702724136) (lf 16980091061) (lf 16980091061)) (node (lf 16711884953) (lf 90170758299668) (lf 16711884953) (lf 16711884953)) (node (lf 2105585) (lf 7453376395475658784780) (lf 2105585) (lf 2105585))) (node (node (lf 161631296618535) (lf 9371765728147973521432) (lf 9076689904751377694788) (lf 161631296618535)) (node (lf 954875284410613892) (lf 9371900848231422787630) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 14967038111) (lf 882795697723179044) (lf 14967038111) (lf 14967038111)) (node (lf 3457325) (lf 7748524301755060109326) (lf 3457325) (lf 3457325))))) (node (node (node (node (lf 9463472261) (lf 3342663) (lf 891795194289242132) (lf 9463472261)) (node (lf 97318121824421) (lf 9372080980121890029592) (lf 945864780781600838) (lf 97318121824421)) (node (lf 40136939708425) (lf 9372080995515052818484) (lf 40136939708425) (lf 40136939708425)) (node (lf 2105565) (lf 909818394999078950) (lf 2105565) (lf 2105565))) (node (node (lf 95117487743109) (lf 3342715) (lf 1126015363751493652) (lf 95117487743109)) (node (lf 792729753094504590) (lf 7822320292945868685340) (lf 792729753094504590) (lf 792729753094504590)) (node (lf 61029271330887) (lf 9372026966613175435342) (lf 61029271330887) (lf 61029271330887)) (node (lf 1648386740299874350) (lf 1157562559697469558) (lf 1648386740299874350) (lf 1648386740299874350))) (node (node (lf 679959) (lf 8043492064049366286352) (lf 945846087204503578) (lf 679959)) (node (lf 3825655833) (lf 9371783745845017919518) (lf 3825655833) (lf 3825655833)) (node (lf 65426915254343) (lf 891801246301208588) (lf 65426915254343) (lf 65426915254343)) (node (lf 140204578791611) (lf 7231763265011608305676) (lf 140204578791611) (lf 140204578791611))) (node (node (lf 990895282853224588) (lf 9371900831738748370960) (lf 9224137738959569895460) (lf 990895282853224588)) (node (lf 12819292319) (lf 7895990184446622285868) (lf 12819292319) (lf 12819292319)) (node (lf 138003676356811) (lf 141304022384660) (lf 138003676356811) (lf 138003676356811)) (node (lf 3211535) (lf 78072707710990) (lf 3211535) (lf 3211535)))) (node (node (node (lf 13356032135) (lf 3293523) (lf 137447140966420) (lf 13356032135)) (node (lf 163831125229611) (lf 9371657643955939688476) (lf 9224480037820018114642) (lf 163831125229611)) (node (lf 14027399305) (lf 9298122883533751631926) (lf 14027399305) (lf 14027399305)) (node (lf 1892551) (lf 945849391041364010) (lf 1892551) (lf 1892551))) (node (node (lf 25840603766799) (lf 927848736225869854) (lf 6272631657866327261206) (lf 25840603766799)) (node (lf 11879702673) (lf 8855401011470265925660) (lf 11879702673) (lf 11879702673)) (node (lf 999912930287337614) (lf 9372081028500401651824) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 136905641074869) (lf 765686706262409224) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 100615985504407) (lf 7895981161854204739600) (lf 909820588183601178) (lf 100615985504407)) (node (lf 1531963) (lf 9298140884738121613342) (lf 1531963) (lf 1531963)) (node (lf 135804653068487) (lf 1157507577135939598) (lf 135804653068487) (lf 135804653068487)) (node (lf 16980599029) (lf 1107962482066096140) (lf 16980599029) (lf 16980599029))) (node (node (lf 999887088878010510) (lf 8855139800492854706200) (lf 7453250308979743342630) (lf 999887088878010510)) (node (lf 1564833) (lf 9372080991117006307372) (lf 1564833) (lf 1564833)) (node (lf 6241755165) (lf 1098966829831716886) (lf 6241755165) (lf 6241755165)) (node (lf 3391773) (lf 738668406630465550) (lf 3391773) (lf 3391773)))) (node (node (node (lf 110512261111941) (lf 3211631) (lf 91266847391764) (lf 110512261111941)) (node (lf 97318390292645) (lf 9297933718055750565916) (lf 97318390292645) (lf 97318390292645)) (node (lf 8043708269824413548682) (lf 9371927876426256826426) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 136355549855912) (lf 1157560357318737988) (lf 136355549855912) (lf 136355549855912))) (node (node (lf 113810124955787) (lf 7379382255796850196496) (lf 7231889371298733047830) (lf 113810124955787)) (node (lf 93091568025198314593222676) (lf 8855193846986918133790) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 16174948557) (lf 1157516372826439688) (lf 16174948557) (lf 16174948557)) (node (lf 136905775440055) (lf 765686706262458376) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 84628054252200188107194376) (lf 8043591143241168617488) (lf 1098987168514752538) (lf 84628054252200188107194376)) (node (lf 4094074909) (lf 7822239234749645635624) (lf 4094074909) (lf 4094074909)) (node (lf 8120901705) (lf 1157540562485264398) (lf 8120901705) (lf 8120901705)) (node (lf 1153061709118619838) (lf 1098955282677186572) (lf 1153061709118619838) (lf 1153061709118619838))) (node (node (lf 1315079681447624741) (lf 8855193843688383250456) (lf 909820590599782442) (lf 1315079681447624741)) (node (lf 1728707) (lf 9298059828740921819182) (lf 1728707) (lf 1728707)) (node (lf 6376054863) (lf 10805428250) (lf 6376054863) (lf 6376054863)) (node (lf 3326247) (lf 747675610851360782) (lf 3326247) (lf 3326247)))) (node (node (node (lf 13624500363) (lf 3277175) (lf 1098986069003108372) (lf 13624500363)) (node (lf 26941189316623) (lf 7822239228152575868956) (lf 26941189316623) (lf 26941189316623)) (node (lf 112713566560397) (lf 9371927886321861476428) (lf 112713566560397) (lf 112713566560397)) (node (lf 16980517069) (lf 141300801060938) (lf 16980517069) (lf 16980517069))) (node (node (lf 44531361882121) (lf 7895909104260166680592) (lf 9002902903167637831702) (lf 44531361882121)) (node (lf 93696104730989123407757334) (lf 9371729702649489375262) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 64327672045589) (lf 725157614727577612) (lf 64327672045589) (lf 64327672045589)) (node (lf 16712114393) (lf 9076680864566774104072) (lf 16712114393) (lf 16712114393))) (node (node (lf 50031738740763) (lf 8855337954478412857360) (lf 1126034055449444378) (lf 50031738740763)) (node (lf 1564735) (lf 9371873823335123632168) (lf 1564735) (lf 1564735)) (node (lf 67626206978123) (lf 93469293232148) (lf 67626206978123) (lf 67626206978123)) (node (lf 3285391) (lf 9076707888363561631756) (lf 3285391) (lf 3285391))) (node (node (lf 96218610196615) (lf 7896107267041817853976) (lf 9002920942854914785348) (lf 96218610196615)) (node (lf 179226167279687) (lf 9371909855430677545006) (lf 179226167279687) (lf 179226167279687)) (node (lf 778333) (lf 909817295487451172) (lf 778333) (lf 778333)) (node (lf 3424567) (lf 9002920913168100835342) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 13221601413) (lf 3490121) (lf 1098960780235292692) (lf 13221601413)) (node (lf 11879653543) (lf 6641539521041959993372) (lf 9076897071433748742214) (lf 11879653543)) (node (lf 12101460473106039078920) (lf 7822347328837284118582) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 1777825) (lf 91270270533670) (lf 1777825) (lf 1777825))) (node (node (lf 112711552868493) (lf 3441021) (lf 1126034055449444372) (lf 112711552868493)) (node (lf 1450033) (lf 9371846795140289593372) (lf 1450033) (lf 1450033)) (node (lf 114912858300615) (lf 9298239993616737894484) (lf 114912858300615) (lf 114912858300615)) (node (lf 1974481) (lf 7453115184498247565320) (lf 1974481) (lf 1974481))) (node (node (lf 29139004497941) (lf 9371657637358869921808) (lf 1125990074983677978) (lf 29139004497941)) (node (lf 3825541145) (lf 8043699237328807100446) (lf 3825541145) (lf 3825541145)) (node (lf 65427317907479) (lf 945844441829752844) (lf 65427317907479) (lf 65427317907479)) (node (lf 1144052860663447738) (lf 639588120282644492) (lf 1144052860663447738) (lf 1144052860663447738))) (node (node (lf 52228882915351) (lf 9298239956233342550032) (lf 882795694300626980) (lf 52228882915351)) (node (lf 17114325151) (lf 8043618180232095678508) (lf 17114325151) (lf 17114325151)) (node (lf 1126021967399051474) (lf 1157516373765963798) (lf 1126021967399051474) (lf 1126021967399051474)) (node (lf 3375377) (lf 675618011176157198) (lf 3375377) (lf 3375377)))) (node (node (node (lf 40133852274697) (lf 3490133) (lf 891802890870751252) (lf 40133852274697)) (node (lf 129205167038635) (lf 6862945485923151052828) (lf 129205167038635) (lf 129205167038635)) (node (lf 1486237360290627659) (lf 9372062982216054931510) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 15503777959) (lf 1098971778372239402) (lf 15503777959) (lf 15503777959))) (node (node (lf 1215997190170869775) (lf 954875284275494988) (lf 9002749780780306956310) (lf 1215997190170869775)) (node (lf 16174686381) (lf 9371927859933582409756) (lf 16174686381) (lf 16174686381)) (node (lf 7583965263) (lf 17247879201) (lf 7583965263) (lf 7583965263)) (node (lf 136355885252788) (lf 945830694041583624) (lf 136355885252788) (lf 136355885252788))) (node (node (lf 118209782210711) (lf 7379481334988652527632) (lf 1107978974740693018) (lf 118209782210711)) (node (lf 67623924883483) (lf 9372062969021915398174) (lf 67623924883483) (lf 67623924883483)) (node (lf 8191327264458147414166) (lf 1157515273717448718) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16980549821) (lf 7305586270103599759372) (lf 16980549821) (lf 16980549821))) (node (node (lf 1318945) (lf 6862900447727854010392) (lf 9076680881059448520742) (lf 1318945)) (node (lf 1548449) (lf 7822239238048180518958) (lf 1548449) (lf 1548449)) (node (lf 16980353243) (lf 91270269943834) (lf 16980353243) (lf 16980353243)) (node (lf 3408159) (lf 909805195020681230) (lf 3408159) (lf 3408159)))) (node (node (node (lf 110512261243017) (lf 3309935) (lf 882798990016725012) (lf 110512261243017)) (node (lf 11611234469) (lf 7527055294175667142684) (lf 11611234469) (lf 11611234469)) (node (lf 1679437) (lf 9372080998813587701818) (lf 1679437) (lf 1679437)) (node (lf 2056427) (lf 1157536168196784198) (lf 2056427) (lf 2056427))) (node (node (lf 113811198697607) (lf 8043465042451602014224) (lf 765694407407386646) (lf 113811198697607)) (node (lf 16443220149) (lf 6862963501421172195358) (lf 16443220149) (lf 16443220149)) (node (lf 8855378520966094717072) (lf 891801246032773128) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 1144050661371723958) (lf 945830694041632776) (lf 1144050661371723958) (lf 1144050661371723958))) (node (node (lf 972865490711134344) (lf 9297978747454954586128) (lf 111058056986650) (lf 972865490711134344)) (node (lf 8389107741) (lf 9371765736944066543656) (lf 8389107741) (lf 8389107741)) (node (lf 14564384969) (lf 1098956383061966862) (lf 14564384969) (lf 14564384969)) (node (lf 2105473) (lf 747674511339733004) (lf 2105473) (lf 2105473))) (node (node (lf 99517413499013) (lf 7379481339386699038744) (lf 9002956957358282653738) (lf 99517413499013)) (node (lf 1459212463857270853) (lf 7896134300734210031662) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 6375989279) (lf 135250735710234) (lf 6375989279) (lf 6375989279)) (node (lf 3522857) (lf 765690009360875534) (lf 3522857) (lf 3522857)))) (node (node (node (lf 42333143965709) (lf 3408249) (lf 945864778902454292) (lf 42333143965709)) (node (lf 61026049810447) (lf 9371765730346996776988) (lf 61026049810447) (lf 61026049810447)) (node (lf 114912724033677) (lf 7896161339924160348238) (lf 114912724033677) (lf 114912724033677)) (node (lf 138554573144268) (lf 141301337931858) (lf 138554573144268) (lf 138554573144268))) (node (node (lf 82209907429036952849055752) (lf 9371648630159615164432) (lf 909809595483504662) (lf 82209907429036952849055752)) (node (lf 135802102669479) (lf 8043591150937750011934) (lf 135802102669479) (lf 135802102669479)) (node (lf 119311307530437) (lf 725162012774154252) (lf 119311307530437) (lf 119311307530437)) (node (lf 9445854497302812229816) (lf 7748542312855034740744) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 51129237069845) (lf 7896125277042280857616) (lf 7305658340891777351716) (lf 51129237069845)) (node (lf 8523341883) (lf 9371900844932887904296) (lf 8523341883) (lf 8523341883)) (node (lf 52232909840411) (lf 108862456250388) (lf 52232909840411) (lf 52232909840411)) (node (lf 3449251) (lf 9076743917160580661260) (lf 3449251) (lf 3449251))) (node (node (lf 819750800968704134) (lf 9371846792941266337816) (lf 9002956971651933814852) (lf 819750800968704134)) (node (lf 113812943986823) (lf 9150666020136072118318) (lf 113812943986823) (lf 113812943986823)) (node (lf 761937) (lf 90170758905892) (lf 761937) (lf 761937)) (node (lf 3408193) (lf 9002956941965119864846) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 10134560903) (lf 3244363) (lf 93461307146260) (lf 10134560903)) (node (lf 11879653541) (lf 7526983236581629083676) (lf 9076743951245441122378) (lf 11879653541)) (node (lf 110514274869385) (lf 9298086854736732602422) (lf 110514274869385) (lf 110514274869385)) (node (lf 1925351) (lf 1157560355305472038) (lf 1925351) (lf 1925351))) (node (node (lf 112711552966797) (lf 3359103) (lf 882787994900316182) (lf 112711552966797)) (node (lf 7583703087) (lf 7896134290838605381660) (lf 7583703087) (lf 7583703087)) (node (lf 113813078204559) (lf 9298239994716249522262) (lf 113813078204559) (lf 113813078204559)) (node (lf 8389599349) (lf 6124958618387998687240) (lf 8389599349) (lf 8389599349))) (node (node (lf 1237015) (lf 7600815242275805528080) (lf 909818389160312858) (lf 1237015)) (node (lf 12416639145) (lf 8855364983772758523934) (lf 12416639145) (lf 12416639145)) (node (lf 119311441748119) (lf 1098966829160628236) (lf 119311441748119) (lf 119311441748119)) (node (lf 1144052309766652090) (lf 747674506507747340) (lf 1144052309766652090) (lf 1144052309766652090))) (node (node (lf 52228882882575) (lf 5829873772398985314328) (lf 9002920925262728740900) (lf 52228882882575)) (node (lf 466993) (lf 8043708252224643252268) (lf 466993) (lf 466993)) (node (lf 6241869909) (lf 1157532866440626198) (lf 6241869909) (lf 6241869909)) (node (lf 3490065) (lf 7231799294908138962958) (lf 3490065) (lf 3490065)))) (node (node (node (lf 1188989886728962057) (lf 3318163) (lf 1098968476816801812) (lf 1188989886728962057)) (node (lf 1053944579064430763) (lf 7895963154052764991516) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 120410416455883) (lf 9371864826031473524794) (lf 120410416455883) (lf 120410416455883)) (node (lf 16711999689) (lf 891820489163980868) (lf 16711999689) (lf 16711999689))) (node (node (lf 96216999387275) (lf 1144046259834699888) (lf 7231871356900223533078) (lf 96216999387275)) (node (lf 12550856885) (lf 6346436652957855711262) (lf 12550856885) (lf 12550856885)) (node (lf 7583965257) (lf 1157503178686709768) (lf 7583965257) (lf 7583965257)) (node (lf 69827109511255) (lf 1125974681820758024) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 963870386419859607) (lf 7895990169053459496976) (lf 945863679390810138) (lf 963870386419859607)) (node (lf 16845889723) (lf 6715398561528040243240) (lf 16845889723) (lf 16845889723)) (node (lf 9076798001593970114710) (lf 1157518572252381198) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 69827243729007) (lf 738667307118837772) (lf 69827243729007) (lf 69827243729007))) (node (node (lf 270353) (lf 8043492068447412797464) (lf 1125991174495911974) (lf 270353)) (node (lf 2105529) (lf 9371765740242601426990) (lf 2105529) (lf 2105529)) (node (lf 14832803997) (lf 107762944606234) (lf 14832803997) (lf 14832803997)) (node (lf 3178789) (lf 6125057700878335901710) (lf 3178789) (lf 3178789)))) (node (node (node (lf 7379454317793297612932) (lf 3441009) (lf 93465870680084) (lf 7379454317793297612932)) (node (lf 11879686309) (lf 8043564128240474112028) (lf 11879686309) (lf 11879686309)) (node (lf 100344237589254090412032012) (lf 8855392028460266979400) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16846250155) (lf 141300532625478) (lf 16846250155) (lf 16846250155))) (node (node (lf 7600842271574581174410) (lf 5829873768000938803216) (lf 7748515298953851863062) (lf 7600842271574581174410)) (node (lf 1098981675520925860) (lf 7379481342685233922078) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 120410953392339) (lf 945844441561317384) (lf 120410953392339) (lf 120410953392339)) (node (lf 2039929) (lf 9076536749378697986056) (lf 2039929) (lf 2039929))) (node (node (lf 2080612379) (lf 8043618164838932889616) (lf 115456103563290) (lf 2080612379)) (node (lf 12685107357) (lf 7822320299542938452008) (lf 12685107357) (lf 12685107357)) (node (lf 16711885013) (lf 88520752545812) (lf 16711885013) (lf 16711885013)) (node (lf 1056881) (lf 7748515293456293724172) (lf 1056881) (lf 1056881))) (node (node (lf 98967590576260) (lf 7379508360984463310872) (lf 7453376426261984362564) (lf 98967590576260)) (node (lf 117111747289221) (lf 9298086850338686091310) (lf 117111747289221) (lf 117111747289221)) (node (lf 17114587355) (lf 747687708901818404) (lf 17114587355) (lf 17114587355)) (node (lf 3260715) (lf 882783599672721422) (lf 3260715) (lf 3260715)))) (node (node (node (lf 1207006483456327693) (lf 3506553) (lf 1126008766681628692) (lf 1207006483456327693)) (node (lf 97318524510351) (lf 7896044218846057807900) (lf 97318524510351) (lf 97318524510351)) (node (lf 13758931085) (lf 9150548944137946316878) (lf 13758931085) (lf 13758931085)) (node (lf 138554572898476) (lf 141303619682414) (lf 138554572898476) (lf 138554572898476))) (node (node (lf 7674566190327676371080) (lf 6641539514444890226704) (lf 1098960780236013590) (lf 7674566190327676371080)) (node (lf 12282290327) (lf 8855256897381701435422) (lf 12282290327) (lf 12282290327)) (node (lf 134704470319301) (lf 738678858970333196) (lf 134704470319301) (lf 134704470319301)) (node (lf 68727731871803) (lf 945830695921139720) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 33537050976269) (lf 8043708236831480463376) (lf 9002758795676143108132) (lf 33537050976269)) (node (lf 4228243487) (lf 9371927866530652176424) (lf 4228243487) (lf 4228243487)) (node (lf 67626072694811) (lf 141301337702420) (lf 67626072694811) (lf 67626072694811)) (node (lf 3383707) (lf 78067070566414) (lf 3383707) (lf 3383707))) (node (node (lf 1035927981531652230) (lf 9371873814539030609944) (lf 1107993268392411204) (lf 1035927981531652230)) (node (lf 118211393151111) (lf 9372062977818008420398) (lf 118211393151111) (lf 118211393151111)) (node (lf 106390194915959185433296928) (lf 1125990077601628196) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3522881) (lf 1125977980356378638) (lf 3522881) (lf 3522881)))))))
set_option maxRecDepth 524288 in
private def p37870 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x21e443e87770ef2217c3e98695041a130c01989590ed7025c08247698ece1d8c9ae8679048e1d84459876504021dbc35986b50c4a13fc16481d1058e0cbc318862d0ed20f0c1df83b9076237846fe87710ed637fa3b4c1cf0f7e1da43e2862b03d238229b1c83f10051dbe3b08765186e08043b1935d187222cc31282c7065e1a7c318862d1c363a243b88e8d0ed707a43e387cb0ed61dbc442886f0e0a1b242b5850d09cd4d863218624a6bf1df43d5535d8cb6195c9a9404f809e00329adc6590c3e1d9c3b287630c32193c32681d1264e19fa9acc2a70d294d5e0b493558dfe37729a9c3b907620d141634b958ec21d9461b876318721d9c30c860f07860ee413586790cfe187c32c864d09060f643598c290d422e529a8c7670ec6186430780190cf219fc32c8482a69f18541e283bf02b2007c0ae534d831e29da5cace391a421d841e183b91bf609ac1248b94a69739a42448e84a69300f49a3c7c50f03220c3c047718ec61d843b88714a5731f3c95c83eea68b360c0848dd0a68714ac99b53419b06042c73b533f8ece1d8c99ec65b0ced4cee3b085e90c394ce61c481b2949f0acc0e88224949329241a68349149d29265248355150d4cde1e5840aa657133499553358c0e12b2999c3b10c0e06ca998c1c303154cbe43c86e4a65b138c2ca49b5816602c44da532b87b210c2994c55d0a114c661e484c70bba4c9498c861d087e15741f34d0d9a1634341e3532787b216ec24153258b6616d41f34d699ad2359c1e35323937602bc4ec53218fee0e9a4f1c12d13c54c6626393190c392c4658880b301622b7a588cb11015e2f2a98fc2250c6207fa98ec3c907c94bce97986d6a6370f241f353198836129a98bc3cb07ee003298ac217061521363be884ca3471ddc43c4b3f96ae0e0459f48498386170c04fc09f031920c644a883090571dec42485fe8fd316b412684630fd2212c415489f9142227a8d0d1a30afa4682989c8950fd54c4632b867ca61f0cfc17c82c6a61b195c33d4d0185660d8c0e88cff9a0233fc1e3530b85660d8c0e8826a9bff37fc70083c6a613071497b8615078d4c1e32f8624a60b0d8c15983c682ab07140aa53038cae1892980c77b0ff94bfe6b58d6d078d4bf67018e05078d4bee31886249ae335bc6b883c6a5f310e4938822ca5ef07140ad41ad83820e240d6478f8f1e221c40e52f587921892979c6210c6a18cc018800ca5e320fc44652ef81764bb63c88808a5d748e440e479190da1e42974c3cd0cc211523a4c7590ba21d22973c65f068609123b6c7910eda1f240f344038796100a972c7590e914b8e44a87aea5c31d7c34992df874e218443187faa5bb225442e488990da222296dc3c9083a100a96cc06704aa028278ecf1d05b23cb241dc8a110754b5e42d882d914220b296ad27108754b4e3ed822aa5a3496411552cf8ece1d8c3b08c930d063232966c27504f634fa965c619078a0f0c04b8100a5634ac41f652c9907e2032963c273045d4b1600e80daa52b019494a52c3845e1dce3b987e2a58310f4938822ea57f49941f652bd8ee61f3a95dc7cf07e24ae63b9880ea56f221c3c752b58a5600b40a152b38ece1d94326864f081a08041f681e72563203441f87cca55f201c3b5881d0879207e436881ea54f1d8c3b08657254e1c526f4cde91c9a18ac6fd4de98c52189c6f452a98a1230a23e1c7730f854a9e3b892a725514a6e3b3876325354ab61e6801708de0f9a954cdcd021235fa953c6570ec61d8438b83430c1e181c3b885950ece1d9430a83c307724a9c35992770a0e4aa4955c26b0cf14aa63b3876308de19da953d2a702223752953c7630ece19dc236862702223702951c7670ec64a8a952c6870d06306a951c2570cf14a8620e864ca53f09d4115529d8ece1d8c3138e4f253711b433b529984f607aa94bce810912399294ac01700191dc632b87630ec21c5c2c883430ee14a4e08d8d86a5231d9c3b286190c2a18bc947c4310ca94a3630a860f0032142a945c00d046a077a944c62f09494a1e44187bea50b220c3c447dd8086040a3b8c32f0ad61d9c3b187dd1c6a1dc433b528381f20074940c06501b91dc673787670ec6115c21d88230ee21f84116927f848e19e293dc62d1d011f7693987670ec619dc22b856b065e0ec40f083c3051a1f743b687c9101249ec2b58457246a1f843b88823087618b43178e7304ea1d9c3b287611cae49040f382010caa10341f786c324fb1b145ff527b865e1f743b688090f9218643038e2d0c5e1294714848907e20fb4206862d0ece1d943b08e3b0caa08040f486c524f31b0c64847dd8fba207c91a843b1c5949b6032926ca4ef1d943b182d90d6949d6937843ca4e70f3c31252718fc249be41f8822a4db00a4006526b891249a621e926787e24996927881ca4c71d943b085290da94986123822aa4bf186430a8607078a0efc016852b0812102c0a081430956033c006925d809a057292dc275246a49663ed876b0f8e079a92bc025001949560b98082a4a70194928c01d0019493e4438806a49b21b43ee524b83d61db43e452498eca1d8c5d98bdd0d462f7a923cc8b0d063212922c6d5060614da921c52b09cd490613a923fa46a48f60f5923b8fb648e644387c6a46f12241f84d9b9b5a09d46cd523584ea08ba919c489087948c673b82751c29) (ReplayFast.packedGroup 6 0x2cd49d793b1276a027c09a8ca10ba64ee40b08c53057e1ad29ddc2771c314ee63b187610ece32bc1ab85b103761d5c1dc83b1030a1eb43d9877f0ef61ed444d81a10e520dd437c834518a54ed63b187610ece32bc1ab85b103761d5c307860706f64ed40c287ad0f661dfc3bd87b51136068439485cd0df24ede2cc8ca6a76b0dec3b087650ece32b41888763195e0d5c2d887570c1e181c0b18ca70b321be4953872905d222449d9c8a10fd94ec63b187610ece32bc1ab85b1078a4ccc59a811f0eca32b43ab860f0c0e37546ac81630332329c2cc86f9254e1ca470d889105fe1dfc04f87ed06220ba29d7c7610ece0f149998b350ec632bc45f8765195a185430786070d3a1a843518c99181a14249d7814309ce0bfc15f859918a64a9c0b08db8a75f1d843b383c526662cd430c860709be14ac65384a702c6323c6998dc9091637129d6c615078a0efc007815ca757183c1e283b903154ea61e283bf0c2a05629d3c7670ec2186430783c507860ee4241844500da11046538101031a4ccc647899915762cd405881631a654e9643f93a390961ea29d0c29f0d294e7e7068e2904ea397a9cece251c9609d47044e4d99ce103c726539b8b6217fa0c3c357030d12ce3b38761097612cc64743518d460d429ccc7670ec619e29b8c7670eca4dc29cbc61f0c9921069c78840a72b1e9c43d8844a7271de43ce539190b64e3e45087b4a71b053c54d8186a717221c43453898eca1d8429986d4a70f02140065385820a26629c1c7650ec61d8465886c319454e062ff86e7234621129bfcc010d0a324a9bec3c3077e0ee41d8802100564c22947d3750ece1d9430a8619251d4dee18d88b2a6f31d9c3b28654a6eb1d9c3b286190c2a0f0c1df8225086218c432652938d464a4a3f5c6e70fd6225443b536d885a0f8a96ec7670eca18c410d864e98e701ac92847e5808e012432a42a38efa1e82126c2a306aa093434a92dd0fc931c61d387f90eee21e43734c6d8eae21dc3734c078c320f141e18055020927e63b387650c62084c327497993f225e43b187670cfe1d9461f81d10cee187c32749f992f227e43b187670cfe1d843b28c7318ea301c57c86a3187e095c0ee82131cfe38e43b083c307620a3470d827517a530fe3b1876726da19fa54dc7af112a1e924bcc7650ec231cc3b18c7512f21a8c9ba8c0692f31d8c3b3867f04b601cc3b08c710eae186430383c3076219dc32b8659187e2a6c0498979037e0aa4261869510ca1dec3cf80f3015a0a442558bd3016631b261fc7610ec631d43ab860f0c0e0ee41d881bb0b620d5c396889b0ef61ecc0c283450b3230fc0b48c6ea6ef1de443053758ec61d9c33f8267077e0ee49b9c69d05bd27e63b187670cfe1d943b08c7318ea1d5c30a83c5077e0ee49b980991536003c0ae937513f2301c2a9831b11661a7400a82dea6eb1d943b08c73062a1d8c63a86a30eae18541e283bf26e6026454d815d1166154c4fc53738eca1d84639876318ea1d5c30a860f078a0efc1dc936d0022075c603815d031e1a8c18a89f91536154c459536d87860ee499f826a966f1d9c3b28dfb04461952409c11f013e048c569830f0ece1d943b187610eae183c1e283b910261a749b68b39166a2cdc45986e7145e21e40c7877710be1a5415182a915b6024c48b53718c9a4dbe3b387630c3e19e2594c6e7082e21f4431881495f31d943b186b49027047c04f812315a6204c9b6840d0ece1d943b18761077e0ee459c8b3716521a8408d8ce715f2195411182dea6db0ec4303811f26d94dae31686d695a71d9c3b08607078a0ec425f84c1096a2cd44cc8c8f019206d2409c6150c1e142c1e487670ec2186430383c507860ec4409936b036a2cd415182a705522b6c569891702060404042800f008200329b5c6150c1e142c1e487670ec218641e283c326d62cd414f82a915de245c06280bf001a4a540098104a6db0f140d8481387a24dac3b387610eae2cd420b8695102621ec42f536b8c0e0f141d881b0a6d31d9c3b281d10ca94d9e3be87d6a6cb088c0ed535da69e00329a6c1d105bd4aa62958140986f1d943b186b2982b0f642854b958dce1a742854b578c2a0f141df815c8ed30aa426180f6813f4d743b08765186e1d9c3b186150c1e19dc3b4809f0a96153c6148c1507b2141a4f3c5811cd5256615484c30d290d461a8872c813f1da43b3876326ba19dc33c87610c1e0f141dc895913ce027c53b49e78ec21d9461b8767186a1d8c61c87570c2a0f141df85b106ae1cb44598893073e0c6418d877516ae279c42e815d0d2a015c25f8c1492b31d843b28c370ec630e430a860f0d3a1a8495448b386ae16c4373872d10ee1dbe44a88928ed31d9c3b1935d0cee19e43b08765186e30d461c87570c1e0f141dc876916ae0c6415393650ede1b9c43b88790eea1ddc449885f0d2a17dc261872d12b20d5c04b934c8edf1dbc0e487670ec64d7433b86790ec21d9461b88b30c2a0f141df854f0aa630544f3815d269e0134006808d058e08d45ca476fa6ca1d843b38c350ed22d5c1538765186e0c643ab8615078a0efc3b786e70bf2154c34a89e710be05743bb80330fa208329b2c7630ec21d9461b869f18711dae30c83c507861daa3e2d2910c9d1dbe3b08767186a0a9c3b28c3706321d8c9ae86770cf21d5c30c83c50786)) (q (ReplayFast.packedGroup 6 0x1cc9d68a0d037a154c18d8085181a01149d582ce808b1d9c3b093ad141a1e7459a8085181a0fec02288bf0c1e0f141dc800d00ca4efc08b8d65032634aa3f6c16326a91fae3b287610c6a0c0436b4085810a0efc1dc89f905be1a743b087650ece32b49d68a0d0636154c3b18caf0eae183c1e283b9031622cc55d47d390c61f4a3e2c1bd27191dfe3b2876309fe1aca247c87b0f4d0fee3b087650ece32b49d68a0d002a005c069869d0636154c3ab83fb0dce21e43bb87f910ea1dfc3f68af90f3a2cd404281e1091e027c091837b05d1034e3b187610ece32bc3b28cad0c2a183c1df83b901a51e7606180450ec21d9c45f800d002e00549d68a0d0ec632bc3b28cad0c2a183c1df83b901a62be493b869d008a1d843b28767195a4eb4506831b0aa61d8c3ab86150c1e181c1e283b1001e005c1fd86e70d664dd443c85070eee1fe424792a90361123e04287610eca1d9c65693ad141a0c6c0de8763195e1d5c15f81ed18a62fec1a68373074e0a7414c8999011e2eaa1fdc017001e1d9c3b287c486ab393473142cf957616c408b81871536052a06bc7f9074d030e1e280652665021602287670ec222fc06b800d0ece1d8c3b083c507860ec4033806501860a2c9998bfb166a02bc4cc8087010a19fa078c3bf07720b7a06bc7670eca186430a83c3077e00540078017044a4de421880d58c5e193a069c50b05be32649498c0c81871d8c3b08767195e183c30383b90762019c03280691a764a9c1a285991aba314c37f8ca6808b1d843b388bf000e01140208029004a009c06280c717f6323c0618da31b2e36b46cd84891b4e1984120809708a1030e3b08767008a4eb4506804101862cd40638c8f0bae03145fd837f0052009c01280ad0eca32b418d8553037a01cc3b18caf0eae183c1e283b9276a048c35e809f0dca21d443b877f0eea1ed43d781a303162aec2d88161030e314c08b82bf181901063b287670c320f141e181030086010432a40458ec21d9c1e183b113321fac0698033003a007c0118021008a319426080d505262fea06ac7610ece181c1d883c5036a2cd43b28cad275a283418d8553037a01cc3ab829d015e03dc697879b276a1ddc35e932e81a71d843b38999275a28341fd80d318ca00dc06a8cbf19b21d9c3b086190c0e12b46728491191d03563b38765004a009c66393b50c5a1932069c7eb059e1d843b38999275a283430783c5077e0ee424780ad004a009c06a8c8f097203c45fd80d3166a035c1508bab149e303408b93be81af1d843b28767195a4eb4506831b0aa606f40398757077e0ec4079879b06aa1ddc1bd80d681e31d843b28767195a4eb4506831b0aa606f40398757077e0ec414e80f30f360d543bb837901af21e404f86e50d7a0c2a06ac48f004e02b43f587610ece4eb4506899907f60b3c3b28cad0636154c0de80730ec632bc3ab861501aa035c59a8bfb06fe0a741aa80f301e217cc25e814712f2069499587b519321dfc35088750dcd0d563b087650ece32b418d8553037a1d8c6578757077e1e6c3ce87770ef221e43fd86e7074e1a8c1aa8c0d149e2eaa247c7610ece4eb4506899907f6185430c843127624cd43f587610ece26643b28cad275a28342a981bd00e61d8c6578757191e4ef45fd80b3053a354c6a380f3091e12243ce8d4b0ef211bc42389790b5a17fa9dec3c3076207be0f7829287f7001c00087670ec21d9430383c5076200b401481b5166a18bc1fd864d19424c5c0928c8f016234ba3f5c7610ece26640038001275a28340de8073170600d415287eb26f24ef43bb879b01ee03c425c80ad191e4c5c9d853bd854a00d43b087650ece32b418d8553037a1d5c3d387d110f2053408f93bd04161b940f086bd27694ef600380010ece1d8430383c507624c5c0148c8f197e06d40588b348fd71d843b3899917060a949d68a0d006a1d94656831b0aa606f40398757003a007c01180210fd603dc3cd87770f4e21e49de814c8fd71d843b386190c0e12e42568c8e859f1d843b38999000e00043b28cad275a283418d8553037a1d5c16787eb097a12e42608979191e319498b93c3170600d40a78cc30f52007c01093c0a78700043b38761000e4c5c3b18caf0eca32b430a80452656326435086b31b0d0b3e3b087650ece32b49d68a0d0636154c0de8757053a0a941508bfb17062eac0f782cf029e330c3d4801f00464f063bd8d6110fe4ef69da86bd0dc91fae3b087671332001c0008765195a4eb4506831b0aa601cc3b18caf0c2a183c1e183bf277a00cc01b803518ca2e0c9e18225059e02943f5869d0d42305464c47eba4ee361a167c033077e0f0c3b08767006a2e0c9e1822503921d94656831b0aa61d8c65787572782293c60686a30fd60b3a9e1c7670ec2181c1e283b1004e00ac0f78d2b036a2fec0578b34a7831d8c3b08767195e183c1e283b906ae4efe0c58abaa77b06f40a780f727731e9c43d879aa76b1d9c3b086150c0e0efc1d8853d06163284093809e906f160465343ff8ef620da1fdc7670ec218641e283c307fe008c1fd8c8f020631944cc8037016232fa9d8c7610ece18641e183c50206266430a86070972130425e8c8f18ca25e4253846f08614eb69a793aca75f1df43f853ada75a4ea408f80730ece1d8445f87650ec60f14006806700ca01a49d593331576) (q (ReplayFast.packedGroup 6 0x3a408f80450ece1d8c3b08607078a0ec40d88b3501a6329c0b185cd19fa1fa45068123013e03b408b8c0d032a377432e82bf0e3506563b187610ece32bc37f82bf18a503b63b087650ece32b418d85530ec632bc1ab85b1037601143ab8619078a0f0c0c187af0eea1e94421814f0bfe00cc077938481a703a408f87610ece18541e283bf06e2034c3b087670762181c074811f078a06c459a87630c1e0494650819501da326426f85970cba1c5a0cac7610ece034c1cc8195193203b608c8d6481a71d843b383b10c0e03a408f83c503622cd445f83b9032e058462983990f3a32643f48a0d023203b437c834500de034c1a847e981d2047c9d4479d8ec21d9c1d8860701d2047c1e281b1166a058462983990c2a0efc22dc19506e30564506435186a200320cac7610ece0ec430380e9023e0f140d88b35117e18540928ca109be03ac29c40ed8ec61d843b38caf06ae16c40dd80450eca32b43ab8619078a0f0c350854b0e52224c44b889b0eea1ddc3bd87a5108620cc3d985ff09ea061c22d8979087e323c25c84b5133231940828c0700a600cc5c18a0d0632053a069c7610ece0ec430380e9023e0f140d88b3502c2314c0ca87630eca18541df83710f3a32640ac80ed141a004c09180d3013e0afc35d479d8ec21d9c1d88607023e0f140d88b350c2a183c1df8159141a049465084df0f330d0c2cb437181d2047c3b387610c2a183c1e283bf002200640ac8a0d024a32840768c99025f137c28340ed8ec21d943b38cad078a0efc074811f0c2a0564506831b0c320f0c022810513321d8c657835703761d5c1b8812f0eea33d466187f701da0e9a2a2c3b9078609ac22ec7670ec619fa1ccc3b90762198432e834486a31d843b383b10c0e03a408f83c503622cd40748193008a0d4467881731a550d4608f87670ec222fc1e183bf07720ec400e8029004e4c2450693b501d718b431240e98ec61d843b38caf06ae16c43b28cad0eae0efc1dc80e90eea224c07583510e5a4dcc60640eb81d21dd444988270ec61d843b38caf06ae16c43b28cad0eae186430a860f0c0e03ac1cc872d0e561a7435086f9193215144bc86770cb2142c1e8841f094a323c259845d086a4eda2a2c7670ec21d8c6578765195a0d5c0748775112616c43ab872d0d42326434e83990c2a183c60a43fb80de00321ccc0eb04464de2099c7670ec2039403a8bab0022074402e934f00c503ae07487750f5e1d8c3b08767195e16c40dd80450eca32b430c83c5078604144cc83990d3a1a8c6068133030e01d45d581d126f21d843b380e90eea0dc40758c9882671d9c3b08371193218641e183c5008a04144cc88270ec632bc2d886150c1e04cc28583d107b225e403b84bd08c50e663b3876101d21dd44498763195e0d5c2d887570e5904ce3b08767078a0efc30a815d141a045c606861907860114082899918ca4de409981d100ea2eaa1b8c7610ece224c3b18caf06ae16c43b28cad0eae1a84396412f8ece1d8430a83c5077e046409741338ec21d9c30c83c3078a011408289990c2a0efc65d8037025f057450640eb93f21d843b3861907860f140228105133203a43ba88270f5e1d8c65783570b6206ec307860701d60f441ec897900ee12f40c28d0508be4a9c2198d270b3220da075c6150c1e49dc28540e98ec61d843b38caf06ae06ec0228765195a1d5c30c86150c1e0f141e187a510ee03a460680eb141a154c18d814d029600cc08c81051932266401a80371706319409781c903a22eac03a8b9505420f441ec8979097a1fa2097c757077e0ee41b840eb8c2a0f141df8159008a1d843b287670c320f141e180eb1332041402880530ca903ae3b087650ece32b40758ca101d23034099812f06320e645c1412f8ec21d9c0748c0d01d632843fb81bb0ec61d843b38caf06ae1d5c43b8765195a151409983a7108618541e283bf077205741cc812f00220dc616f869d0dcd04be9a783c5077e18540ae80e50ec21d9c45f805d001a1d843b28767195a15143b18caf0b6206ec02287570c32181c0978b350ba60dfc2ff8bfb097a12e44bc8c8f274e0344220841f094d04be3b387610c0e0f14097809f06e20de46298bfb019a4ce21ccc3c5077e18540ae80330ec21d943b38cad0a8a210c3cc8763195e16c40dd875700ae319426085ff01ea174c0569333166904ce02287670ec222fc30a83c5077e0a94150829d17062eac5fd930b04660574025935c81d71d843b387f70ec632bc1ab81bb0eca32b43ab8131026a04cc59a809f06220dec1d387610ece03a460687650c2a0f141df815d01d60e644cc80510ca90e6602287670ec222fc15282a1053a2e0c5d58bfb00964c2c119800c81d71d9c3b0805300ae26641528b8281d31fdc3db87a50ec61d843b38caf06ae06ec0228765195a1d5c30c83c507860c540428a0d07f617c42a2854f194231949d48131026a2cd404f837b074e06940568101133203ac3b387610c2a0efc1cc82a501d22e0c0d28057166a04c497b40eb8ec21d9c3b28cad07f6153c6328545194217c43d28085141a0c543fb87b70ec632bc1ab81bb008a1d5c67c8131026a2cd404f837b074e069415280eb1706015c65d43fb8ec21d9c3b28cad062a1d8c65786a318d90b3e3ab86e6810b0c540dd8553022e052a022c7630ec21d9c6578765195a) (ReplayFast.packedGroup 6 0xc6c3ab85530dce21e443d8845037a010c30783b911ee107420583f3192612dc359850709be32ac2e485ff0316169455e440b91ee03443b0876311821864303840b001a01a403284aa91ef224c3b187610eca32c434e83c5077e18540ae8a0f06361d5c2a986e710f221ec42f80430ece186430383b108621dfc29b86b307b231d425d88bf0f5e30e418586310c9e07b49d08c00917f1d943b0862d0da9224e3b283bf0ece0f0c32a864d0c6249dc11248758a7a1eba41bc31906362e1402b8a0e905312fc2a78b2890271b643d747bd8f5e30e20c3c5b1030e1ef439648118a5604f23bdc7650ec61dec35947f78796004c20f83e28f5f1d8c3b093830f5e328a3f6c1bd0636154c0a593a50dcd1fa62d883570e5a060c3dec89b0f67212c3d947b19bea18ac723440b879618bc20540d58ece1d9406a47af824e36c23bdc3df001903461e583b9076203443ce83450c5e1dea3cec3cb0efb18bc981477b8dc608dc31247798ef22adc544816f145d1de62598b0f02c6313a068c0d10eef196c39447758cc21ca61e5862f0c491c666da862b1b810c463158cfe81a303443b1876106221c6238dc04902091c661dc83c324ee09ac30787670ec6181c2cc867f08864e62068c60f07720f140c680d107961d8430a860707621c6493b87290e36313c54481630a8a2c3c0d88c37088e00341ef85068e370ee493b860f078a063406883cb0ec218643ba8ab709661514999871b001a30dc1ef84828eeb0ee41e1826b0ec61d841df83b102d22af452886ff1c7a349c1248dfe8e530ee41e1826b0ec61d8467e8dbd1bba36d41248baf17521bfc5cc47198ec61d8438c471b8796127c32c8454888f0f2c92140d187860ee4223806b073203422a5c16f1bb9116e3b187610c1e181c2cc83118cae1c5a076c77d0f790346223806d00d602b430783b9078a0634001869d07961d9c3b287630ec2186430383b12732187c359867f0cae120c9938599068a1dfc20384090182033c06882cf0a960c440768d151a1233f468c82290afa313a076c7650ec61d843ab8615078a0efc076815d00ea266c4ce897311ba153c9bd43118ec61d845d78adb17521fb45cc40ed8376010c14f87650ec61d843ab8615078a0efc019805b02b204d404f8311098601d407a8baf175a1e7c1ab930101d90c463b287630ec21d5c4cd899d12e60c442a788b2888f1d9c3b1845b0e36117422386788e3701c4371c7670ec6196c33c454b80861d8c3b0875711ee292426182a90a96224c3ba885d0d29152e3b18761157a1d5c30786070e5a1c9c2d186f90b322ada28bc31908c74b7c34a445b8c32181c22d806f0956118a259c16902c22cc2231c3cb0ece1d94317864f080e107430c860f090630fc0e88af888b70ee41e18399a4ee09aa167c761059e29921b8ce211b7238141a8c33704590b3e3b1876118022fd49ab8bc8826705a46ee40e9866e2f2205ec0bd11ee01ec49940bd80ee01e45284045879610741f240438ece1d8430783c507720114021818f1575010e02287610ece18641e283c3077e0ee41d880e9023e010c08293091332283405e897900ee32ec0a38cf481a74cfc98540bd8ec21d943b38cad07860ec41dc83bf01d2047c0219309141a18641e28045020a26640698763195e02f409986a10d463264606932718ca4de401b8cbb00ea4d345d541338ec21d943b38cad07860ec41dc83bf01d2047c0219309141a0c6c2a98763195e1d5c45940bd8c320114069860f09061d843b28767195a0f0c1d883b9077e03a408f80432612283418d8553078a04144cc8763195e0d5c2d881bb0eae1854303869d0efe1cb44498775108621dc37186bd0a72328428a85171a32338407785fe80871d8c3b08767195e1d9465687570fd228342a9831b00861a7445940438ec21d9c019837119320e6406988bf0c32185430786070a16004c02183e3083e12946478dc91b8a12246e840438ec61d843b38caf0b620d5c019837119320e643f48a0d0eca32b42a9831b06a218543078117181a0efc1dc850b00260b7c0dd8043030a03a402288bf0c320f141e183d918ca04cc4098999057e0404629801d001a017c03580bf03a236f45fd82291755010e3b0876700660dc464c87e9141a1d8c65785b106ae0e643b28cad0aa60c6c1a88117181a03a408f87570c2a183c3d787b30eea1dec408889b059e1a74284850b07a2010c4bc83d918ca204c39582bf18a61bfc65384df19420494569841680871d8c3b08767195e16c4019837119321fa45068765195a154c30a860f059e1a74285801307a21ec43bc88290f5e1dd442180d30376011445f87570c32181c1e283c308ae0f8c20f845b00ee26640808043094a003464784b3017a17fc2eb8b3488b718643038463094a12ca167c7af0eea21dc3b087670fd228343b28cad0aa60c6c167435183760d421ccc0d301d2047c3b387610c2a183c30383c5077e0ec40d88b3502c2058c6298ca70b321c4c22d437181a603a408f87630ec21d9c65783570b621d9465687570c2a183c30383c5077e0ec4350854b073206c459a8163194e16642ca86f909b21ca444b8777106613cc08c837087331d843b28767195a1d8c65780e9023e0d5c2d88615078a0efc1b8854b03760c6c08c8351829e2a6c0c141958c2a183c1ee850681db0c441bc83a681a7)))) (q (q (ReplayFast.packedGroup 6 0xb2c6b08d2b01a3067c0dc87630ec21d94658854f008612fc02687570c2a183c303831b024a328c29e86bd0dca21e443e887f10f6218c4258845102a1ea42ff8417029e13bc1e880998a16326a020c7630ec2181c1d880990042008c30c83c300822674062c4ad0526031204cc7630ec2026463383c50c32185430383c3077e0ec4081899d01a200bc016815b036a283c59c8037197e02bc1498c0081a31d843b1861907860f14081899d01321d9c3b286070762195425681ef018b1d8c3b08c93008630043428398813303443b08763018a26741e183b1192602641b9802b05260e663b18761192630040598d5286e71d8c3b08c93013203144ce83c50c0e0ec40da8b390162354a0cac8650303212c3cf40c5878a18641e187dc8133000400387630ec2010c3b286150c0e0f0c1d8868518020a4c9be81f3005600840178a0f18724bcc43a404d8ec61d843b28cb100861d5c34e804d269e283c0de831b0aa61b9c43c887b0f36217c04c8073018a01044ce82a909861a4c07b8037006a319c5c280d119264ef40c040d18c32181c1fb84ac818b026403987630ec21d94658869d009a4d3c507831b0eae154c373887910f6217c3cd81bd008602b4061899d018a031c6008c93053e12dc342869281870aa426180f281331d8c3b0876519621a74026934f141e0c6c3ab85530dce21e443d879b037a010c1e286150c1e0efc1dc818f157a02144ce82a90986026406180ad0052009c07980f500ea01dc01b8035175e31d46338b85149e4cac35d40c380861d843b1804d010a267415487570eca32c434e934f141e0c6c2a986e710f221ec42f84c30d26186430383c30762030c068802d005612b4149937e83031a1460040d181a2039c69581471a5d034667a814719f1030e3b08763009a02144ce80990086130c1dc860f078a063c55e876519621a749a78a0f06361d5c2a986e710fe212c3d4887910f621140de8607076232fc65d8cc3029a060408f85ff036a067c59c409980860aa43ab87630ec21d94658869d009a4d3c507831b0aa61b9c43c887b09861e6c0de83c50c32181c1e183b10066008c010801f003a03d40da84ad05262ce464980b5180102161e286190786041400e8100809b1a743b187610eca32c43b38757078a18543078607077e0ee41d8808500664b7404c84250186063c55e81bb009a283c18d85530dce21e443f887b1096217c3d4814d023e0344603864f0c5a14f418587bc81a3010c3b187610eae25644ce404d8ec61d841dc860f078a030c0c78abd0376021404c804d00661d9446086190786014c4ce86b3001a034403a8077175e31d4993806f0731034602184c305521d5c07b879f109621944ac40c3810a026402692dd00661d8c3b0876519622304021875707860ec403980c3141e014c02b899d170a06fc15484c3063203dc3cf800d1096019c03287d510ca0a2c1058693259a3002061c073010a00cc34e87630ec21d9465880430eae06f418d85530dce21e443d879b01861da44ce40c38ec61d843b28cb10aa60c6c0428033037a1a743ab86e710fe212c3d4814d023e02642128767078a185430383b101f201540da864f167218b4092853d19450266026808525ba1a743b187610eca32c402187670eae186430383c30762319c32a864d097e153c31780990186283c02d831b01f21b9c256829310f2324c600887b0d0a0a7c42f869281871d8c3b088c10086186430383c307624d74028806900ce030c032899d094a0a2c59c8c93180202bc3428d5281330ee404287670eca195411187630c9a18bc02687611182010c1e286190c1e181c1e183b1031e2af404c8a0f26ba4dc4135806f00d608d411984a50366315c22d8c01192612cc3428dd0813302143b387650caa088c3b1876118ce0134019869d196223040218757078a186430783c3028a0c6c02d882902020f44006806b00da120c2a2404d810a1a743b187610eca32c402187670eae013463386550a9e012c0238a0f133a0c6c04c404d8ec61d8434e87651962010c3ab804d0092283c4ce831b0aa60266373887910f6022e42f8958810b1a743b187610eca32c43ab83c50c32185430783c3077e057450788930132047c3f680850862034406a808b002a089417f86b3028214ac283408b8ec21d8c50788c1078a185430783b903162af408c8c9b0a0e14ac00680c3027902163b187610eca32c41e283bf0c2a0574507855306361a743ab86e710fe212c3d481bd0132047c0a6889310f221ec4228877112a209c30c860f07860ee41e8877f01160f6463a8195031e041455e899d010a00d46078b8501a611720cac04309761d8c3b08757078a183c30383b900e6062c55e85af0bfe117c2198595195615cc2bb8dcc81171d8c3b088c1112606543ab869d078a0efc30a815d141e1d946588099023e1fb430783b919360f9c08c8abd031e022c3bd40999126186430a840b013210c40cac3dd186d026620588930ec61d843b28cb10d3a0f141df861502ba283c18d87570aa61b9c43c887b0ff221140de80430786034406a801515f208943f586b3032a17243d78c39057e07b462b8c01053e0dcc1d3834b06922af404c8bae8b93010c3b187610eae0fcc26f8c93195612dc2e485ff0b4a168455e809b18e9102e44987630ec21d94658869d078a0efc30a815d141e) (ReplayFast.packedGroup 6 0x1d84026861506e6183c2858c9b082e010403288c1078a18641df815d141e015c55e8119001a35d46618029086235e42078c6680af01343b087630c2a0dcc307850b19361d94658845d0d4a303c06a84170082019403988c10c320034014843118ce4da402b8baf133a0254205445d8ec21d8c1e283bf0c2a0574507804d06e6183c2858c9b0772361c08c818b1579105e1b9800f002a03521f3c373009a1d8c3b083c307720f9c20b801104d607bc5d78dfb1a42092471c44178c1e18641b984170906010403683e7003a1d8c3b088c10019105e3b183e70ece0f0c1dc867f04d619dc30f822307ef1d943b3864e87cf1d843b183e718ea18641e183c5020a26740df8373008202b402187670eae0ee41d8867f12b209ac33b886513f21964425828d0f3e3004061939d08b238b470882751cdd0f9e30c83c3078a04141b980410ec61d9c30783b90762120c036865907ce00a424f80dd051a27e495543e780861d843b1861907860f14082899d09860aa40df8373008202b43ab8615076210c49478c6712b227e4432828d109630043cf939d273e103c07a4373808202b43b1876100861d9c3b28757078a186430a860f07860efc1dc805507ce0dcc032806b031a2af40dd8417020a267415484c312b22194425879f01ea030c03b8c7507ee057450780370232319c9958c9a882f10b432a864d0446187c95543f780820f9c1b9806519ea01346c387630ec2183c1dc83c5031a2af403580550eca32c430c861507860efc082815d198626745078035006e01dc03a8b8518ce31d45d7932b2616067a1f3c04d0ec61d843b28cb1078a186430a860f07860efc1dc8013002e00640c7810505be057455e899d181e283c08b8d8719861a9401b8c9b07ba319a1b9c7630ec2230400687610ec60f141df8041004a185400e815b141e009c02a87670eca0ec41b982e1061618b4327864d117e0804206850d07ce0fdc1cc8d97028e333a1fbcda3028e33621f3cd6d1af20e6695c81e886e71d843b183c5077e01040128615003a056c50780550eca30e440987650ec21854303936b0a790b2e142824481e3326c08c8abc818b18cc931405184d6120c33f4041808201440628425083a035602687630ec20f1430a860f077e0ee416f815d03de142c6078a0f1b0e046c64d4055883a0152062c05100ab1d9c3b28054808301443b187610eca1d9c1e28619078601044ce8103084a0156317864c8083014402a842500aa004407280410446017202ac051008201343b1876111821854307860700aa01cc00a805718ce03146c389f9083a35b42858d75193613ac6bf800d09ca01a49538598818b1d8c3b0807300ae319c1e283bf0c2a05745078051009a183c9d58abd0232326c20e850a80af1d843b183c5077e18540ae8a0f009a1d946588043006e0dcc67380d1198501563b08763078a0efc30a815d141e0724028804d0c1e0ee40c780f1157a046408b8c9b181e142c02a8075175e074406a405587a21d8c3b087651962010c1df83b119760dcc01a8c67170a0f64680845c80a31d8c3b083c50c3218541e183bf00a2040c4ce805702ba283c07880550ec21d8c30c83c3078a0144081899d13f20312078ccf51986039c695409988de01a405140578ec61d849d58abd00e618641e183c500a2040c4ce87651962010c30a83bf02ba283c04c80f107a20dcc6338399006a2e1402b8d2b1af20b2c6c1439980a232fc66c82cb19c90dce2a984c3055206fc01b80f7082e0d563d08801103103c63b08763078a0efc30a815d141e013430c860f0862142c6338c9b006e04646614099809a1d8c3b086190c2a005c00a843103de0d546334057809a1d8c3b083bf07722af408c81171936303c1ec82df03a202aa02ac04d0ec61d841e2860f077e0ee40c782df157a045c60740518ec61d843b28cb100a220dc0288373085a0e643b0876300aa267401980f110ce20043eb886110c621f43b28cb10eae02645c280570446283c2a981ef0dcd03c602187570d29026610581e101890156028842d06e600cc02687630ec21d9465883c50c320f0c080805500a601cc5c28a0f063206f42a9809907ee326c2058baf01262af408c83e7029e0d3c3d48c0f109603c43ea81c90419102e3b18767048e19fa1fbc04d0c2a183c28540998ec61d843b28cb10aa601cc02686150c1e025c04a8baf157a0d4c04c83e7823216ac3e24399806601343b187610eca32c402183c50c32185430783c30bf217dc26184bb133a31d4080805500a6025c04a8073170a283c5d78abd06320d4c3e2811901310dce02187630ec20a9c1548b8500aa2672165c7630ec218643038491095a324a068c04d0ec61d8430a860f07a213c404c40518ec21d8c0688a0f0eca1d9c32a821b00a22674062c6190c0e0f0c1d880c481a3034408f87630ec21d946588c670a9e010c25f80330ece1d5c0de831b029a1ea43d5884b100221fc40c86e7082e0f4432a822303df01343b187610eca32c430a860f077e0ee416f850b033f303c3528c9a81a31d843b193a9141e319c01987670eca195411180d10ec61d843b28cb10636013402187570c2a183c1df83b905be303c0cf88291b0e0f4408d809881a31d843b193a9141e181c1d883c5036a2ce46338033009a2cdc6ca80d11a6d067e3b187610c0e0ec41e281b51672)) (q (ReplayFast.packedGroup 6 0x2052099c2cf0ece04cc3408bf08f4f08cc06687a70ed102261dc823307620d141e180cd015a0a4440c87691cde01c4044881290bf187c3b387630c1e181c2cc8841888a19da40cc61f0ece1d8c33c8233019a1da430f87670ec6091c33b84571082206421c4841819a1234245862f1cbd2066411883f0fc208ac3d3c27704e618c470c454b878602b41d882910866183c30383b9068a16642a587a71782310413b87c48f4f10cc30786070b320f140569333091a1f1458380b51785152e219860f0c0e16641e280ad26661d8c3b087b504ee12343bd8be117be2f64067c6fd0a95033606687a7103201b441b8e11254e033a41bc6190c0e206e31b84a4819f206403680650c32183c11983b9019a1e9c6e483c5031a033c3b0860707620d142cc8e750ef239bc252873f0c6639ca40cc0cd0f4e187c3b387631a961ebe22086768f4f1864303843325111a8e30c86070955033635187af00da033495387a8819b01b47378dc90c1e0ee41e28065031a08cc3b487610c0e0f0c1d883450b3239d4409828d019a1e9a409cdc91cea0cdc30786070b321d8c409873f1ce618d47088275102b2f0c37d8bc690271d8402182cf0d0a31123f5c337045e1f6c44382c70f8e0b840f547af8d46354c6a58d33078a4ccc30783b900d20634119861f0ece1d8c3b083b10cee111438a8d5d068a1de439f862d1ab51a8e30f87670ec61a8c33c47ab8422076a3c4cb970dfa2e9a351c78900ca1a8c95387aa8d471e240328d33086608cc3b4860f0c0e0ee41d883450b32357435183370b0231023c4c24704661da430f87670ec61d8433b84570f5e1e2438b8715065e15ac3eed2d504591e261e1823307621e243dec63105191e263078607077208cc1d88345078a06343b387630c3e19dc22b82470ed2001c3eb8823103620fc44187e10f1208b43de81b101c203940408cfd066e349a3ebc4330c1e181c2cc843b08721f14099c1330fab1a1c342804282671d9c1678681178a298438081328f8b37442c08e848f7b0ee411983b1068a1da4115822d058e0bfc1b882750f6b374419b8e848f5f354c3d78439091218bc6a347af84661da4411883f0fc208ac96687ab8c6234ea3d4c6311c211e5e49c8975016a241a119c7610c3e1d8c119823986861c5a119c06f0c1e181c2cc83c500d64ccc1dc8067031a0f0c30c81010ec20ec425582331b9239d46a58e6f0f2e08e414987a78ef218d439f8e728f2f1d9c3b087970f4e384413d894312761a044a447a78ec218dc31a8e571ce6124439f89848f2f1d9c3b08797016202cc574868115dd08ce037860f0c0e16641e2806b2666019c1e1861902020ec411986a3091a122c6e88e851cbe160431b82930f431e7c48780b512811e7e05880b315cd1a8e3b083c30762354c6998d5d091216046a386370c660a4c6ad873f00861a145fa423380de181c03586190956183c2cc83c526660ee4033818d078604043b187610466374468e8d531d0a16046448aa1191625fc58e86fd00ea02bc6208b9f04622f62119c06f0c1e181c2cc83c500d64ccc1dc8067031a0f0c30c81010d4635746ee936f046608d43bd879712b6058447547978ef602bc52c816317b11dee3b3876116462c7c3418ae08d47019c037861f0eca1d841df83b90ef616042bd8dcd0f2e1dfc6ea879f008232443518c0925460b7a3cfc7630e021bec9678c4304722f7a3cbc58119fa1d8c30c860f0906370422c89790df631aa3bdc7670ec61d846428c8919161a0c37e8bd9047231023b4c3c307720efc1d88dbd0dcb04246b846bb9b7a38b43b0860f0c0e38f42cc85810e7e322a352cbcb18ba1a0c62c45f78c6e0a32031cb1112cd0186031800100c117260dd8119062e053a2d7c75f26b115de15a81008ae71a3421c8545a4de215a277c5df0ea913ae2f2853489772ef493e8bea89670bec16383890275117e26a82bd02050e760d187b511421e5c3d680f3073a061222ec4cd0b6a187220bc75f0d25102e35885bd0e75063e0e1818e87cf050c09f801f064e05721b9c3570e5507be2f683970eaa1d4c0cfc62d2605056e009936c80af04d4190805681e3155c2f184c70c39035601280d881a317fc42081a4812b06ec3ad939a811717fc9ca814a80af156c0ac404d803e0032020c3b9077e183c30a83c50ec21d8c460804d00820dcc04a806b01160344507850b00ae035464d818f157a047460782df00224d72068c0d101ab0104045801d012a01ac1b9804d0ec61d844608d87001a00440f740d186e601343b18761078a185430783b90a16015c06a408b86e601343b187610eca32c41e286190c2a183c1e183b900ae04144ce81bf01a2047c5ab8a0f0636154c045887b0f4e052c28580d5831e03c2068c7610ec618641e183c500ae04144ce81bf06e61d9465887570c2a0efc0ad8a0f0636154c045887b10f21e9c37380d518ce00dc66a80d1029d035630a861906e61d943b384310c5e193c3b087630c320f1402b8373077e18540ad8a0f08620104014876519621d5c2a9831b011621ec43c86e7012a01ac460819f01aa00320cfc0290c320f0c1e2810500d6183c1df8225050a037424f8483267d035602687630ec21d9465881d5251a067a045c7610ec618641e183c500ae04144ce80430eae022a04ac3e700af105c02080650ec61d8446092510ec6) (q (ReplayFast.packedGroup 6 0x394a3b5c621008e139c1df83b10ed60094450830b1b46397c7348e651c1a0b9c39f809e8ed70224310800d0ed64cfa450c621008e139c30786070112187c1228599065e09042b584e30ece1d9430a83bf0762009400e830b0586293c32a840d2656114424283ed100e221c44288a1268a250c4adc73f0e09250e6ec81091b15011e30f87670ec61854303853d004a011c72f8e691cca383439f894304da220c28682c705c21b2443788550f9607aa4a1c6210112003430f87670ec619dc951876b1bda13941ef87bf8c563902023c6070c2a14f4012850d0c3e1d9c3b188a1008e1efc44186210112003430f87670ec619dc951876b1bc213941ef89418c5638223dfc0251272187c3b387630f7e220e11886788f7f1884044800d0c3e1d9c3b186190c1e090433b92a30ed613941ef848325d212141f888051012202c441886d10aa1efc428886f0fca091c1dc84d907860efc1d889410e7e1b2434782e103c60b0c16481cf1b6a04246b449418c3e4a743d4862b1bf91f966fc862b1c951dae30786070b3210fc3f24047804a1884044800d0a1a187c3b387630486091416382c504da0b8409b81d70cee011c6f086290c56386c3bf8e08808f02243b3876503d61f3441f880d07e20fbc242840d01b61954023876a92731884044800d07860efc94a800f002a089494847e58112187c12080890c42187c3b3876508a203743f2876a9267160421e48698c5a21a2483d24717b121a66a38d5d0ec2186430383c30762356c43489071a9e14441498d53095a1cfc16787d517dd241e6ae886901d2188430f860f0c0e139c2cc92a3253634dc3158d4290d3356c6a380e90112188430f87610c32185430383c3076214d41498d53095a091439f832f10d211546a58489191616046994869808214343b287630ad6137c38286b3110a356444388690d3e1b1a47bce151b721cfc288857f19392306460804b02b923063b38765078a18541df925d0ca9224e40488618e7e20de43688510d1d145e04f87670eca1d8c3ab8c2f18322ee46168c2b15fa29c45a884b707020a7c0dc83570a2d204e3d388131cc91e9e3d38860859f1d9c3b0883717ad03a607482cf0c620f0c1d883bf07724a9c97e42cf8c620b3a43ac6c118fd204e72d85151b451e9e28885191b551c6e17f8142859f03a4317861f0ec21d8c38b8715059e0cbc9538db91c1a1c6c70885910222385238dc4890f4d0b3e9538e1881d30f0c1d882cf01d234fc4098637051a1c6a409c62d0c6238d471e8e3b0e7e38a43b083c307620a34460935305c221d44498e310a22204a449c62107720ec4273843f068a224a460c0890c2a181c286853d004a4d4c17081370d92038c43884850fd5218673c85131b61204e0218bef0d921a1443887eba5920fc23f1c6b305bd1f5e29a851117dd1c6e04486210c3e0f1430c860f0c0e0f0c1d8849f0052115422880dd01c6165c0d8852b001a1014048871a81d318c4074418b8fc61c143fa888e81d318b41e183b1051a21841dc8345059e1d84450862f1126062c3eb8e191b7203a470f47d7890a187c3b387630ec21f5c16382e10fd62f2439f8813087e19da3f5c7b50e7e1a3c92588508faf1fac6ec418b87720ec41a286210ec20f1430a860f0c0e1f5c4608e191b721cfc19b8875087e313c2bf8e1509ce0b1c29e813703161de2460c275268903a639f80e8914337740848d8e91270224310861f0ece1d941e2861907860efc1d88451058e0c2c01280dd001a024443cc7e5020921d630f87670ec619da430c3b907620d143b083c31aba354c1488d330c6218b419b8d3b1ab64b3439f8bc890bf37f40088cea909f1d8c3b08be117be1bf437d92c090831cfc34744bb8eca1d8425d483799061a0c63e44bb897620dc36086bf177120de3b087650976027c3618bee903320743478815910e213a3ebce8104ea387a3d7d2bb03d51ea67448e790efe393a3d3c61f0ece1d8c33b867908ae091c97c46a38e021bfc02042cf8c1e181c1e183b907620d142cc82cf0bee38f47168dbd0b0238d43d386370c660a343518e3a8f4f38d471687630ec218643038e29094a12243b4c18d19161bf464445f78c1e181c2cc83b907620d142fb8e751cde0f0c1d886310c5a0a343518e728bef18bc2fb860f0c0e16641dc83b1068a1d8430c83c3094a1da40c686310c5a0a3494b8bc317921cfc3e2476987720ec41a283c30f6a0cdc318862d051a3764351c73f026517de1dc83b1068a187c3b38763078619dc33c84571092091c11587e1107e208c21c87d70bee4d2a167c60f0c0e16641dc83b1068a0b3c71e8e2d1b7a160471a87d50d460dc462046a38c32181c94443718faa1d8496786fd19150b3e13683b907620d1430f87670ec60b3c33b867908ae212412387d7104620fc3f0822d0f6a09d43188370859f183c30385991cea3724737833704ea1f547088837031908ce310801707c506363b187611882311437d8c428113187c3b387630ec2022438a884101124a9c40c87a882671d840208bf50dfe2f22044c61f0ece1d8c0448678819f1a044a180b115d103365c886811715022606680ad0c3e1d9c3b180890f5e1a8a044c85f077208cc1d88345078a0334056933307860a443b487630c1e0224034818d0f4e0b3c40981330ef62f7c5ec80cf1781204e3b18e850f6a) (ReplayFast.packedGroup 6 0xec414587630ec20ee41768999068a18b416382e10bee2f845ef8bc109761bf474745f7808e241c4a081eb0f8e221c3ed85f71cd2124474245f78d420ee41d883450bee1ed419b84911b891a8671484911c6917de48383c3076202b414587670ec22f145e48681045e38d225dc7630ec22f845ef8bc112e61bf471087af1cd10bb60238041120e137430f87630ec21ea417687170e2a1dc418cc32f0ad638149608e1085db011c3d48041120e181c30c80ad095a17dc3168e350d7638ea020c631008e02b41e183b1052618bc02086a1008e12ec02080ad0ece1d943b187610eae0f1430c8607266612b4316865524f639946ec840d09222f845ee8bdf16862b843d3837d0632064c17687f110021a7c44086e08977010425d86a18c5a387a25dc041008e09ec93d40418c5e0102171c6b50a1501064ba8047015a1d8430c8607008212b470c894117c21cfc3f28e208083137430f8771008e25d40448245015a18843b387650ec6186430786070caa12b4206804105c20afc0f586b50f9a228441f8599101a1144171850d25460fbc6f686291cc50b8e26e86210c2a183c60a84e28083181c30c8047015a12b426e861f0ee2022431087650ec61d8425d82e305ca1ea424884551cd2137c39f86b300822ffc5f386a11cc50b965068bb485c712ec28686070c32011c05684ad09ba187c3b880890c421d943b18761196e397c74283ef100e2034443883f103a1f344cd81eb03ce115417282e309be1acc73f8a0d090e279c36080410d422f9a4f3c7670eca1d8c5fb8bfd054e279a506c7650ec22f843608bdc92eb18bc3038619008e02b425680890c3e09043108761078a0f0c3f29333141a38644a08e211b721dec39f80af032626146cb810312ea0132506c04704f64d124f3c72325c1266e3d48e6f0f8a10f24ccc4dd0c3e1d8c3b085910e2925e6405886f90aa21ba445c855111525d61e286190786023c08044dd8c5e13724b9c7650ec22f8435f8bdc89bb18c426e4955963602bc4be485f90be3a024a1c0b3016a243228bc6070c1e165c30a85350ece1d943b0826d0a2e21440748c87190a322c35f86831d01145e16785171d09214673488511d1d23064608e1e89bb18b426e49419c1a124470c48a18c0e186402380ad095a0224310861f0ec61d8422a87a917c22f7c5ec92490df63a32401c3b907624a9c1a247a990e6200c72f44dd808e02b430c860707860ec426e8e651c3e1ea414584ad1d0212449538763008e38ec1398bdf0ec22f841dc83b11d1e20be37e834517811ea626e8e65008e02b404486190c1e181c1e183b10fca3a3c25682930b2e4ba43d445178c1e181c2cb87b089bb18543038535008e02b430f87670ec60f0c1d885170516241c25d82e109ba217c45088c125321f1c44387db24fe08aa26ec4bb05c2181c30c8047015a12b404486210c3e1d9c3b287630ec22f5c5f48bef17da2fac3408e191cbe39dc0f5848b0f9a39bc41f8455105e15ac26e84e90d4224e63598e7e920f241c139827b1c69241e9dd8e0491ef09cc93048c19c1a144470a48a19c621444714489387e2220e92787da90f3187c3b3876307860ee413584730ced145e30f92a30a2d21ce24684911cad21b670682e71b4521a64aa80af15f9145e02380ad07860ec4149851690a3144473d45178c2a181c29a8047015a0224310861f0ece1d941e286190c1e0f0c1df83b1048a4b9c2cb933310a20b8418582bf095a4ba43b58517081a1954112801f009a012c09e476b8c0e186405684ad1d0a397c737885f09161ec228bc6070c1e165c0448619008e02b425692e90ec61d9435a85171c1a395c731827b091a492228bc6070c1e165c30a8535008e12443b5851704f61e9a42fce5f0a2239da428c6070c1e022497385970c2a14d402384bb268209ec70685171c41200e2458e6e808f18c4317804681d303a44f38dcc81d315fc2bd8dc880871d9c3b18043194a1bf4624404781d2011c3f2c7610c3e1d8c11c404781d221a431680468fc70fc4346809310111ec63b187611902320c37d8c7a8f4f4ac40f5471991260fc2361c8371011024e4368850810b15f463d4047808e024c042861f0ece1d8c44180890c42187c3b387650ec6186430783bf07720ec412182c7058a0c2c012800d1272075c33b848307be1f8a042c6150c0e011c29a80890c3e1d943b187610c1e09142cb80851cbe39a47328e5b1b8a1cfc2bf8041193a32a4361809f057e1ad434f8e62810b011c044861f0c0e183c2cb82410ed60214049c61f25464a6c04945178ec223dc70c40938e3204443d840858c2a181c29a8089078a18641df83b1094a1ea43f28025003a0c2c0d887a7058612ec06f8a4f010a024c28b88031c321f54167480383c60b9c5b487d51b591f9604486210ece1d941e286190786003449c887901b91ea63b387611d0239cc73c84890af6241a3b5ce7b02223772023c61f0ece1d8c3b58883008d1dfe1e28615077e2302023c76b04da188402384e309d21364044861f0ece1d8c1df83b90762090c16382c505c20c2c012800d1272075c16f86770d3a1dfc22b87a90f7f1efc6f647a991421ea40f587cf928237823d4c01b00661f343e7883f0fea200c42c88730fca1ea439f868f0d920fac1eb8d75021237023d4c7a90c56217a450c3c3077e0ee41d88dff0c56))))) (q (q (q (ReplayFast.packedGroup 6 0x139a226c3cd089911561e6845482bb07140ae4157838a055a0acc1c502b1113e1e6844e88a70f34229471b8cb24a6a37bc7610ea91b063b286f6835f07040d741b3838206ca35fc7610ea51aee3b087508d271d843a745f78ec21d3228bc7630e751376033869288bf071c22f415b8792056a02bc1c500ad12be1b48848895301bc97443c5808e38a218cc20b074e1fe4167c87b0fa10a561d385ff109a1ffa147c3a710021ffa074c029266d027e03280f901490256288857b24d1021625786050951013e14783ad0529012e4fc80410ece1d9432792dd26e9011e32d86bb008e025430c8607009e012c1e6806f0cc202142568768810b01041e2861907861b02027c6190c1e181c02583cd00de198402784ad0a2d013e0278e691cbe399439f80850096198403783cd0c0e01043b387650c1e009400685970bee114a042ce65077e0ec4185886d013d012e0278e691cbe399439f86150c0e14d472d80410ece1d943b187610c32183c2528e570b261c6c2bd8c9d1a8e22f4409806b004a0034025864d06324cf2027c095009e0b3c33084dd0109013e30c8607059e198425280410eca1d9c327864d0c461d8430a806b01d21b5436b8537026e04e402780db001a10c400b8c0681d301ac30c8607059e198425280410eca1d9c327864d0c4602144fc92dd050a009c35f9374810b18543038535059e198430c84a5268203a404246bf81ba4a5460342cf812a0b3a2fbc6bf00950b3e16786070c3217dc25684dd079a01bc3b4c45100821d9c3b286190c2a11b432692dd086113763b484dd01091da630786070b26185429a8e810ed6354a167c5f70c0e1864256860f059e0f3403785178b2e1152167c5f707620f0c14986070c3212b430a85350a2e3a144288643059d145e28b93408d830a14013854f048207ec360821b001a036404781048bef0b942fb46bf8c9a0c6630c8615009e0c622fbc0410c32181c25285f70a9e1afc360c3c50c0e0ec436045f7a682021428bc6070c32129430a853501d317dc07487570912145a3abce730a2239aa28bc6190c0e1294020851725651c6e7348e5b0ec2183c3038e570b261ea42bd8c8a8d830bfc0d846bf80d60a1401380e2859701ac165409580821d943b086150c0e0252042c6190c0e129473a934b0c0e183c2ca86150a6a39d473d8851010a3772023c65f008d1aee1e7826e8d5300ac38d46a18e0a4bc441146938cb6096c12146438f5212246a545f78c1e181c37c85930c2a14d44608e1109121ec22a7c285004e07fa26ec6150c0e14d402083c50c321294074881300560bfc0ff8143050a4cca074c60f0c0e1be42c987610f62122473980e90e7e32720c6c18d0d461d8c3b0876886e31a8c1b843f780d6038a027c01f009d0c661ed8430862b010495942ed85c214343d742e5879a09be020862484731fd43ca4135907e1e4a067c51907e1025692286d681130f34312404b80820fda023c7630ec208e2020c6310c5e011c02580410f5225044cc8803058e0b842fb40418ec6187c3b386790772012c1d88047120e02241a282c500820bb40e888788113137430f87630ec21c5c38a877113320c62025c6070c32011c05684ad07620f0c14980890c42187c1e283b904824ccc02581350f5211449658849012a18b493d84911cc902563b28047015a0ec41e1829304de010430f86210c0e186425680890f52115426e87670ec61d843218095016225244a380cf0d7e24fc26f869f127102563b2826f0ece1d8c3b0875711fa2bbc5748aed15be285426182a90baa033c2a780950d264ddc423426f95d602c44a2413580960f1402380ad0112187c1d883c305264ccc12087e50c0e186425686210c1e0ee457081350c5a1aec6ec859908a221240af8a58826b012c3f28047015a0ec41e1829305c9012e1e28047015a022430f83b107860a4c12293330482181c30c84ad0c421d9c3b287630ec20ee402587a9128202cc05a87d508a209e41378cb71cbe4b2c4248487122a237c488891712260d5c93d86c112020afc970831511fd012e023804b0c5a387c13d8e8080970f1402380ad0112187c1d883c30526091499982410fca181c30c84ad09ba010431087650ec61d843ab860f077e0ee435e86430d76166422892cb1092012c18582bf0d421b8435f895509be04d43bd80af12ce23444c188eb129a25ec2a783130d5222ca3bdc77b13762bd458c811b1b051b8659180af13091a8659080af1301012e0448047015a0ec41e182930c3e090431086070c3212b43f2860f0d7a1aec2cc845125960f1499980410c2a0efc1618a4f0d4214f400f804d009604ea350c6a10eca1d84434887519051aee044861f008e02b41d883c30526091412084dd008218843b287630c2a183c30383bf09ce139429e86bb057e04e435a800d03a60894009850a8d770f1402380ad0112187c1d883c305264ccc12080410c420efc1618a4f003e01343bf813a8d431d943b086a124f2027a350c6bf0d8a3072020c631008112ee39f8be0808318bc02042ed8c0e186402380ad095a0f0c1d8828b120e1ea431682e51ce63a3c4278e3a85cb181c30c8047015a12b43b28bdd09ba1d8c3ab83bf07621af41728a0d12e60c2c25d8bd7023e0afc09a86b5114249245d989d909be1fb408d8bd48083011c02089070c0e186405684ad0786) (ReplayFast.packedGroup 6 0x10b43c280470c32181c25283c3077e0ee41d8831525fa213c3f88e208f7f1d9c02087650c9a103432782010c861d5c38d8051085a1e1430c8607094a1fc43df47858ece1d8c3ea8489078a383466c8d1103ce1f343e4878524de493401e822b045e091c03c86790876195c351934a8fe3195c97a47cf920e0c523dfc3c50fe2213c73440518eca1d9c020864f0c9a011c30c86150862088c02847578eca1d9c020864f0c9a1c6c30c8607094a011c3ab878704464a0c21687cf259a30fc3df47cf8ece01043b2864d0c9e1d5c3c3842d04461f3a3c3c7670ec6186430a83c3077e10c4112847f04ce19fa3abc6430ece1864303871b094a1d8c025847f002e19dc98d865718861d5c1e28d471cd221cc13b884e8eaf186430384a5008e12242a5c60707720ec460c8345031a38f42a58d5c8c871d943b380410c9e0804326840d0c32181c38d84a5008e0f0c1dc8e571c5a1d5c417826b0c861f5413b82751a963844941802725023374072803d07da1e1c40746438772011c38d8757078620bc13582471c5a395c3b287670082193420686190c0e129461f8e110096310c32183ed188b220c1154c43804e1dfa61fc7650ece010432783c3077e078418a82252506190a417c71b0eae37c40238e2d1cae1d943b380410c9a186430384a50ec6185433f86790cae39d406682491a2a11fc02584311c224a0c13a8643105d03363b3876101991d5e0238e2d1cae1d943b380410c9e0804326840d0ec6186430a89f904463844218827503ce1f343e492c9249a0fbc28692610cfe0f6445f84e30ead2e8e15f81de97434ddc4534b93842230b2417c76317be1d845f083b9076220ba028c7670ec6186430783c307720142066cba1019a2e4a5d0c7d50ece1d845d08683174530be32c806908e61142616c02103f51c6e38d8659008e01043b387650ec6186430a83c30772193433c86770c9e10c4239822304d530ae32c8450873f06fc2ff87a32726123c07a839f029d307630586030ac2156c9964c198b66166260ac06d0019303e00c83e2981b00bc0ff4393872606ca604c55d0aaa100a603c40d0ca12ffe13a82d917fb0b14161832f05c248fa5fbc10b20412fc60858eb097df42fc083904697d7122421c4be984ea4b425eed0eb020e41da5ebc5e909491e36041878d10492f2e08390e0977b02cc07a4843848e210a5dcc36305560f1a5dacd191a2e0f1a5d9cdcd1b960f1a5d7c2d510652eb687d8bab820e42225d3c86f0f952e6608790ec972b0b640ee4b1f8c622c7a5c8c11122352d5e08590669673468c3734b3785c207a2598c51107dd2ca6085906c964313242034b1f842607ea587c2d905852bf611184250ca12406480882495f3143491b4af5a162041c81a4aeb8ee62162574c43910e349bc4384ae78c5e101a56fc48915b725d491b4ad38912033a44ac42d11292a6e17082c294a314ac3b48409098e102427384230b1902ae0558003014d293e27284e30a3a1632506c71d0e2e0e4427749e786461b024dac48b100d266e8888999821240f2403c80707d92606197871e92eb256421e4973883a0f8a4b3c107206125662b589558a1a139a4a6c32b0d8116362c3858d0c39251600b83e2928313fc2714939891210e440e924f246d245e10b81fa922b1b0432a4913826a1f82488c02f10a924063b9822a91ff106420348c1883a0f82459c62f083a101a450c27704552256009931c910f13141f148558c5e2152440c2e703d521ee085903490f31eec1d348758ad610f2436c48524d121a613981ea90c748f41154855883a1022428c6510c9a0cac426c5590d81212e926822a90930cbc423c2e1058d2116139822a908708040ed483f8916499c21c483386760b12414c4d10205209e10781fa88fb11f498d408181ce0202411c29f01ad1cc6398871c902f0bfc1634813865e08ba406c01903bd201e21c840d08ae0f8a401c41f0046016a400c48b07e11ffe20b87fda6ee17fa1cec1bb07391fee1e7925e8a97089c2a541878376061a3fcc75b11651fd63ae882883df1d840f747e983761fa2126c75b04991fce4da93228b9315342e443738eb60dca3f8c047273d1fbe3af93a08fdb0c9498246e78eba1b9a0c2c1bb0309060e0dd81828e8b1d643a247478eb21d1a393c75b0e4d03de0df80f681e706fc07946958ebe1a520a7c1bd029d052e0de814a829b06f40a6472d8eb61cb2392c75b0e491cae3ad872a8fcf212c40b47bb90961eea3c6c7f50f191e1e3fa87868f1720fc3c54785907e1e123f2c8630fcd1f4643d88328f8f21ec3f74113912a044a3d8c895104d0d6642a83588f07221c3c145ff908e17fa3d1c8450bfd1e5642185fe874f1ff41d347938ff60e9a1acc7f306b1044e3d181128eff0f2494a41a1837206820d1c1b9034503d60df80f4834b06e40d2477b897e16ba277c76109dd102e3b1840a8aef071c2bb4099802e02621f2c01907c9030e0df80c28ee31d7c4ac476b802a4d423b4c02d26851d5602093888ea70f2499247518aba4caa3a7c325149d1d3626693268e77005496c4105838e041207fc1c701fd040e0e3810287c70f241f14101838e04020c4c1c3031111461e68450836b07040da41b1838206c2271c3cf09c513861e784e087c30f241f0440987961022202c3cb0809101e1e5840689cb0f3c27244e7879e)) (q (ReplayFast.packedGroup 6 0x179c1c94055802a095402a8cb7198e077a667c0070002090c12081db03be32ec1ad8cce998f0d6c6634cd58cc20f0c1208ccf870e331e15683c69987170c0c74cbf8b7e063a65dc1df064a076a65bc255002a015419281de995b139c27285550a79328e2f381b2966f00bc59b4ca1802208446494c9d8b761872649c1db06c60772299c53302813246109863103b600040fe4c8f805e4cda643c06f08a1321626284aa990317a437b4c0d8c6e303263fc59109cd31f6122835d048131ee10d8c2c88bb155c22e4c75891a10f2636c86f10a531ae2da8482814f096c26e80a718cf0d7c9984c5d863e310a629c245188609020dac38f026e179c0da4c51891a1e3e21e878f01750f0e33083c298870acc1ae83c6987f16043824c37842618c43294bb9838e07140108bb89793340c30c8cf6978736dc0b98d6a977300445dc46198382071430c4bb9842201624dec1c7038207144fd88d5016226f25d0c6790cf60d9c2e0c5c10a2d2cde31b840695b315543c1c5e30c390516000924f0f0648e41f7803f03d214340a282e102812b5e2c8845294a30b64160436986d24cc226fc55509be14e2527c36306ba0b12525c52d09c528662f283910da61aea4fcc46d185526ae2b3832d02b924ae4d5807700f624aa4d5ca4b00f223a24d2c2bd02091b662b3855b0db125162b381589227188432749078b221392480c47f128922fe0338241070e090a439c5b50b76139242fc21905ee07f2020c0411771213e0208a50908f0104527458d8082163222ec04108b903c602080f0905f010498c47ed80821fb230ec0410c390f1e02083c68ff7094c12047d5808209040fd81ff04a60c7c1e347cf8d8a1a3a3e2c27517911b8e3718b2e8f83058c54347bf978e2f2437d8bc28f6b2e8420b4443888618923d5ca25024626aa3d4ca19024a26923c3ca99162e058461e478594262b640b48ad68ed7137c2ca4767816202bc17247658032076a3b1c337045d1d862c092ae8eaf146417383988eab2b2c5b480b112411d4620683ec8dc731340b08ab48d47160419b92c08c330bfc09d409f801e027a30ad26f0f81183e01781fc8c0f0084006454b922602ea1e1c06f04850efe0488104877301bc12243b180d211bc228426f89160c52047c02f0811015612a801503b5012e00887aa808f004c1f140438e7e1b1a020c0430ece1d8c1e183b90762012c02a8047008219e433b847f04d627e414640418eca01043b3804b0c9e010c1e18055008e0ec414681ed0cae011c9a9404b8a96010c1e183b1011e012c146408f8a9609bc4fc8de90a96010c1e183b10ec61d9c3b280410c9e09bc0f689f9011e185430783bf07721acc28387fb0c0e18ac6ca81071ad1181e6cf81071ae9152e32d808f0ece1d8c30c860f0dc619dc12d848288b712143d742e5920210e2137c04307860ec4146418b831608ba047c65905c9010e0218659011d014613d81e6808701441e580410086063632d862481a7196c12d80670481010e0218657011f01441e5826e8087010c2a58e53011e18ac700408f808601441e580410c4a195c2a58e530c4e49dc7464043a68a023c37c87670ec60ee41d8834508b6010c35186fb18a21a0c5e340438ec6010c34180d3178504ce0eb82c4811f1be41dc83b1068a023a062c76f0f29023e16380c505fe0104028802f03f6152c1e587670ec6186430383b1058a1d4422d81b102661f540c684ab00ca0364006808f012219fa3a8c7670ec618643078483261619fa3a7c771032a030a062c0c50e9e1be43078607077e0ec4185875104ea1664099475180a21d3c37c860f0c0e1d44295859909cd1d4670886f90ec2183c30385931c2a15ec62783371b7103163a786f900a2183c30380c50eaa0c042c9813304ea48c40878d968e9f152c712874f1c7249dc3158de48e9f152c3138e2481a71a0c069471ba4ea1f82321c457181d152e02a805086e32f0c069c6fd17e5033606c84aa80a3010438d864300a24bd406983c30eca1d9c020864f077e193438d864300a210b411280cd1cbe38641b88d53008e080420686190c0e129432b854b0ed6077c9ad874f108e397c1cc850d117e138c42f474f87720ec41a2454b9c32011c71a8201048e152c162832f045a1f6c1619239166d190e066871b1cbe034c70c83711aa61d943b380410c9e193430c8607094a4a0c3c3454ba6164a0c3a74371808e1ea43e740d38e36033473780471c6a1d9c30387630c1e0f0c1dc83b113f237e40698d1d04d6092433c86570f8a1ed42cc8345172d034e066871b01a61ea46a98c430095034e06689f91bf2012c96e871b1cde1d943b380410c9a186430384a5008e1d8c1e183b901a609ac23f80170cee4c6c62186570a95034e3b387630cfe1d4461b86291cfd03363b380410eca1934206871b0c32181c25280470ec60f0c1dc86430eae034c4fc826b0cfe033422b8371078b122418a4371878a37b41248d10862b4afc21c40d38ece01043b2864d0e361d5c028842d0c86193c100840d0c32181c25280470ec61e143df831506e20fb4404880f103e4af421c81e908ae0b8433f80d305850dc63b3876307860efc1dc83b125fa341466783ed100a20243c0924d103e00f421c843d08ae01e42b58677045a195c1b88e20862b1efc3b380410eca1934206864f0402190c3ab871b00a2) (q (ReplayFast.packedGroup 6 0x1c5c1ca84ee943b00a406d49f78c5e107432849f1842607f24f7c1c703820f041d780df01b6009c14649e98a1a04f24f0c13b027e00b429a49df804a036a4ebc1c703824b124e4c029093e036a4dcc40d00b526a66e1840f199125ae207803e902318ac6f747ad8c56381a26fc1c1038a20420f2c6e90d6904be713840f19a104760c181a1271e1eb201fc1c70382070c0e2800113ee00fc00a811d11d2233c48281e5023225a426f812f12da058c4a8c9511b7d137e0e381c1120a0714467813d12d604946c9862b1b39035e24780d683cb00fc00a89f71ae60edc1de83c1075e079208ec03f002a27dc1de83b707820ebc08e8d7303cb18ac6b4411d807e27dc0f281c5038226e40e189a9002a000426f811d13d205844a8411d8002005426f81c5038226e40e189a9023a27c40b189518c5636ca08ec4df023a041c3158d92929718ac665490d8c2e182431a86370a79137e26f890d023a041c6ce411d838a070c4d481c1027a04ec09789ed023a0afc4ef490d838a07044dc81c3135227a40b08dbe89bf07140e089b9038626a44f881631b7d079601f800f002a27dc00081c1038a07946698147006a367409e813b05c218642868cd3028e367430b83bd038618441e08e07044a0e6451c8e3f023214ac2838b5e83cb000c000803f002a003c31581e486231ba432941e5877a071c0e081c3078207146658147006a364c09d81e5143a28e411281ed01b20c4452a41e5838a070466581471b2604ec01a83bd038e0f0408b81e516962bcc11281ed01b22ec4188c0af1a6907960e281c102760ef41e08619057e08945ac8ac502c236ca01fc03f13ee342c1de83b707820ebc679862b19fe004465c811514d107560e381c5040200d40308cb8807f070c0e289a9007e07940e289e1038e233c0e089b903aa275c0fa8d4b03c20004304861917920c04691890d09be0c42486c1c513de102428c8d0e8623071c0e2803f03ca278446781c1137207544eb81ed00c227dc68589ed19e613c408e8d4f0035079601f80010c2e18240e381c1038a0b8409d8cf703ca080403081fd197218d431b8d230a7a343c28c890d006a27ba0f2c001038a0704170813b19ee079401f821313ee342c1de83b707820ebc18841e5838207145628123139100fe01f8cf283ab000400181c70382079201fc1c7038a00fc0308cb913ee342c30b83bd0c220ebc00d8c0512a2252c6a9830b0c5a194c37481d49aa7252c6a5803f038e071403089f70036342c00081c1027a04bc4f684f1023a353e68f82d913bd04be30b8611025d352e0e281c1137227c40b18cfa929700fc0e381c500c232e468189f70036301400086170382184408c8117028e33dc09e850d129600d45af83990a0e14ac687494b8c2e071c308896912960b642854951838e07145a689e1006a2542602c9f71a16000430b81c10c220714170813b19ee051c16182d903ab142c68f84f113d900fe6818005000218241de81c1076e0ebc0e28cf3007e0b8409d8cf705ce348c16182c703aa0b7c31680eb0dd21b5c38786be807f08040008003038e07040e28c05119e26e401f81e584da02bc06c8cee807f27dc68583bd076e0f041d7803f19720044188403f807e4d1c0f24c05840227dc68580010c2e0ef40e083b70c220f041d781c50232045c3158cff0022075465c8c05028e141c67b813d0a1a14ac1cc8d0e94d300cc4fb80010c2e0ef40e381c1038618441e081c511d226a401a8a391a9609b46a782e103da089468181d503ca33cc53487cd028e046c9648cf7151e04f4283850d0a560fbc6874d4f838a070c4d481c1143a000409d8a6d024633da6a5c1c3038228740e388e90002000c06c8d4a93ef000400183bd038e07040e183c1038a0064009801719e632e44fb88e9143a26a40a3803519ee28e409d822503da03546a5cd4f14a927de009801719720ebc1e083bd076e006467f8d4b040208144fb8d029a97005c67981151a95353e0578cee9a97004c00b8cf3003200041de83c1038a27241128619020e33da4fbc017075e078400280010c12071431881fd1a960c0469186251a361bdc32b89f70e7e34926a5ccf30002051c5e44d47864a0c740fe476b802a099c0ef40e18b66176c3b540df81be001c0704d43884a008c2034d3f9f02064c80d490d921a048c46a4d3b858634de1ad82c6915f0aa426184168a7f4ee407a453b8a7e180c29d47a3815e0dfc0d245a7897a169c3d148ad915e22e40b188ac9a67007c0a141b5836a0b1c0d6c1ad071206cc2938d32836b0e3c0da81b31a671784273423388de08ca697c6b10d5e4e5c33b4d2b8c3e349e0ff81fd05860b1c1c382ad064a0b5c1e34d218aba15542044d1d8c6e00bc2cd85990bba148c99b42658c021834255426384ca097c1e3425d84ba098c1e346d38722179436986f69a330d9c2054d158c621942688c6350c4934263c0803c860b00ac18281fe9a0b132c680c5dd095933f631881fc99f300542398267014933d61088011004218c458f81dd009633c60fe838d063a0102675c3970bda06ca673c00103aa07ea672c2410006076a670c5df0e221aea66ec661071a0e141dc4cd9803201bc3308cbb03be076c121835b19a9331e2f483910d7532de07885e307ca155430e445d80324c6c2298c0f0aba17742d984c70c390e4e2ed845c84ab) (ReplayFast.packedGroup 6 0x15ec1708065176633ec27382c50a1a4c2c36480bd15d10a766e98dcf0c2e0ef414e8dd70d821cfc654869f19550a766e98dcf053a0c645fa429d9b9e0a7413b8370853b07046e787410e8632cc0db81c5074e1efc58389eb189a0a7413a87231b2e36dc1808c10874f373c37e8bf3063309d46c78db68307089c6ed83b70c220f041d781a3033a0e7428b83a706321c046e782910e7e02b40c18dd686330cc419a8dd3044e185c1de856d0d820c6437f869f19510c660e28a0f19620c6c1e083af051a07145078cb3036e078416381ed170a00d415283188d070f041d7828c874f068c1ce83b70c22145c11383c1075e1a0c62b87c51ba6185c1de86c1074d1a0e6ed86831bae1cfc6e74683844e15b61e083af0f890e9e34f8c5485d7493411741a38c120ebc35f4185838e07046e441838d7a089c0e08ddb076e18441e083af038a1cf40ce839d0a2e060c19a86fd140e2cbc2ec81a30f721f1c14681e1060230c418782ea830707040e18dd30c2e18441e083af038a2c1c54089eb189a0e0c2ec85b10e46068c3db92e30306061408c807500ee311c5cb8c3d051a1424336890c873b0e740ce8ddb074e15b40e086090c361a0c056879f1b9e09dc5fa8bd90e7e12b43198dd68d07071c0e08d3101be1bec3418bf48df7373c304861b04ea36e440d8db68d07373c39f8dac8adb089c2b683a68cc70f041d782908adb0f041d787bc88170aa420b43a7873a06741d388b50ada1894332866708162e5a1d3c39d033a376c11383310d061bf41e083af1b9e1cfc1d38dd70dd21b5c1808db7051a09d44588bf30cc61892341c69d038632cc1db83c1038a282445e8ab70c4a1a0c65585b10fd21cb408b889b18161ecc16c818500e601d41358ba88d07070c0e386690cd631bc05580bd19f50e9e6e7856d0c12186c37e873f1bae0e9c31283cd079622ec252868111710e9e6e783a70df608a43418ba50cd632921d3c1c30cb2371c0e3843b087a115c3408ca5156219ac03b83a68df7089c1e083af104a1dcc11586fb0f8b363c14646fb848e070c0e38bf314be19a403a83a68adb313c62488b50c4a19646e38dcf0d061a04960439d833a089c6ed83bd076e0f041d789891b6e1f5c3e285cb0df62cb42b68a53073a189432c8dc71b9e0a342bd8275133a2f1a529cdb7044e0f041d78dcf051a09d46e2439d8c3e07040e18db7033a089c6ed86090c360f041d78dcf051a09d43a1873f178a2b745e38a531bae130c34086331782129425680ad00da0e7422980750cea2e1a2b6c1c31bb60ef41db83c1075e16942b68a87133b26745d94b2d877a0edc1e083af079a0f3c5964dc98016002406d4dc5978e19c4337840b170d1ffe15484c30ffd1f166db822707820ebc6e7828d0f891f5e4c48db71bb6089c30b8609077a0edc1e083af0e0237145d9857b1b8e0f3432c86251b9e0a3413a80eb0c5e375c3eb8dc29b8b376c37f870113120edc4ce8db7044e0f041d78dcf051a09d460049899bb626241de83b707820ebc5d9857b1b8e37061e689938cb24bea4c4c2c509ca0b646d984ff1b5524361e782c70c4a139c17f890c92c31cfc364494f8cb21ed6034847308a5102e12381c7038602ac67d807900ea29e20cec3b71bb6071c0ce8961044e0ef41e083af133a2ecc2bd8dc7079a196431280eb0c62373c6eb8db7051a09d439f8948833b070c6ed81c7076e071447888d712be265437e8993033a102c3da8988833b07140e388d7038623c40ce894e933b0b1420584e492c713fc272496192c21bfc37d896292c32584380899c9b47368c35a4dbd844601626dcc06d038e070413680d9004e373c13a8db69b6b1ba43264db18dd2193a6d6c62d1bad36ae3158dbe9b4f123413b82e4965b2ecc2bd8dc6832f09b40e381c1090a065a3dac1191ac50e9e0558cfa832f037c0cb419d822e358a0cbc0b31a61064e32e862482971ed43a340c3832e130c1548295074e05dc0bd81812746030c0c9814a832f0aa40ce819b032e0e9c0c093a316592c2e0e08b0703860e0c1bd87791b46304206bc317054a00d41d380d703022c2a6d1c609075e1b3437b4d9f8d3a1b9a585c17301ed035e01a82a501ae053a542c1c1038605bc0b486ff145926de0e081c31616058c54247c18382070c3e049a78382070c0e289a702c626da596c0c302e6052a559cab302c22cb26cdc1610b622cba4dfc1c1038607144df81611359365e091830f10f206926cac1c103861c0437e86e2961b07040e186fb0f831f045864d938c12186c035806f0955363e18082c69b170c741854c818cbe16442548c810e3d361e2b584549b070424088903a8e6316d43984d7f8b724cc269fcd3f200d0da62dc83689af30c9c6bac56102b935b614281fa9ad309dc3464137826e179c0d84c878cc2321a6b2c2b50209140e28085030c39358623684528f1f123413d878e9abb102426393369ab7195c38f454b8a9608ba6acc453098a11526a9c6570e5e1c726a7c51706c2352e16a82c49a470ed41d683449a170b6435c4cf7850e09fc1e3447d802e11f2667c6b306521ae262ec2c5180b0c741634bc98cb6333a5d8c38503be31740ee476189121d8491b4ad9898a21cc2738ad909c92d7e27b931c87cb0f241f24b59867e0bf41634b4b801e494a579c9f90bba114a534c62d25e9295632f872f0e3a)))) (q (q (ReplayFast.packedGroup 6 0x71c4af81c513d62a040db82a909861dc44328867030205e45ad864b187600dc2a880f702f620aa0bcc035062e03dc0bc828e853b071c4af81c513d6191c3228b5b049b018401a819d99da33a439f8ce283071ba406bc3bd076e18441e083af0306145c0ce86290a0a17cc34f86a7041a035c6ff824d05be300a126c3bd0c2e1b0405e81c1038636543bc86cd058d083605e829d1895035e0ce83b70c22060c28b85050be61a9c3ad8629017a071c0e081b7038607140d1877901ae2a044f5895f1616300c1ab820d16b6192c111824d187600dc676420d854a00d418b87930fa60832126c1c712be070c54085f30c96191c0e88c3b18921e2426080750499035e0e081c3017a060c1db86110a2e068c3bc8d95077a185c36086bd076e18440c185170a0a17cc3ad819d0c4e02f430481c103860ebc72880190d7e035c3bc45f3817a07040e186e281af0ddc05e89bf038e07040db834d0dc205846cd8373121e224444c889f26ee1d143b885f10be62cac06b864715991b8605e81c70382070c4788a270bb21d1445188a70ede4ddc39587710b5a2ac43c386470ce6076a282c19d076e18440c18517017a185c30483bd0382070c1d78505150a05a40b78a2d069a168c34f872b14562244360889f0d7a1afc3bc85cb06ee1d12282c3b70c22060c28b80bd0a0a04246c64505817a18240e081c3075e2c34278c6bf0ef106760c18e8b076e184428b80bd0c12071c0e081c3075e067432c865b1ce238dc35f8581066e1de4540895f189a0d5c2d8872d11324ddc3b88c490cce19943c480ab00ea347a0cec1831d160edc3088517017a18240e081c3075e1afc73e87791b2a1cfc5868e87116a03aa0c1c183033908fe12b823e853b07040e18ab28307356c05e81c10386186c14e8e7d0c5a4c0c1e683cb17ae39c40c18e60853b189c14e4435895a113214ecd5b0cae02f40e081c30c3629a431693031c920f341e58e4317ae38fc0c1c489115902f605e8d5303860a7467d8dd3038e10d40c180aa886b02f46a9829d19f6374c23f84f08307099c0c1439d83820714000813c86e301a4229429d817a01cc14e839d06e2186c3088483079210d21b8c39d1b8e02f46a986e11ba6185c30883c9079e36fc282845906e222da370c0bd0cae1c7c30483af0dee02f432b8d1105390e7614e80bd0cae0f341ce44f18c4e36fa21ac657073b1c7c30483af260618d437b437189e2358a14ec29d1b6e02f46a98dd30cae18a43138db31b7e11b41b8844d1b7612143a18722853b36dc05e8d531ba6371c14e8dbb073a10d421c881d2472189c6df87410dc20b923a0c247049236cc00c81db04021b840f344359b8e0a741e083af051a12140e381c101be34c42468dce873b371c14e8dbb00e602f432b83b70782115c22c8dbf0e861d0421a839d04d6303c20e8dc30912373a3a1c247049219ec6d9801903b61924607474188ae056c6648dbb1b6e01cc1de81c703860edc1e087231b6609ac1128205146201dc48c4723981e103420e8dc307da2024926822b0dc309d46e7439d838e070c498807714990dc63148db304ae00640ed8c0f0c9219ea14ec0bd1aa6374c14e862d0c4e4c1c1e48dbe853b02f40cec6570c120ebc37b871e817b02f414e8db6817b07046ed819d1bae18241d786bb017a36ec32d81c70c360b2c698839d04da0ee46e784ab0e7e0dc4370439d817a36ec32d82cb038634c430483af033a1aec6eb80bd1b76137467d8ddb038e186c6e7873f06e2210442b926f073a371c2558439130a01dc5524371890a12342548dc6853b18241d7819d0d76070405e8dbb1bb6185c1de81c7076e0f043918d3100d6373c1b8848509520a7406d8dc70af600940148bb30a7a139a1b8c0bd1b76196c035824304ae36cc6ed819d1bae373c122826d0e820dc46e347419082215c93783bd076e0f041d7843d0af618a43158bb31ba6258c6df472383c218241d7819d0d76376c1ce872304f6373a391cdd71b8e02b4304861b07820ebc6e7829309561cfc2468be0873b02f46dd865b00de0e7237fc3cb03191bee1e6818c833b02f46dd819d1b8e15b61e683a78c5a06320cec0bd1b76196c6e78609075e1afc0ce829d0c3610cc25283cb0c66189214ec1c1017a36ec26e8cfb1bb6071c2548dc7053a12342448d311b8601ac50e429d838e070c4bf8c8b18822a8437e807500ee32245cf867518d106761d781c11b9e067413680bd1b76196c6ed83bd038e0edc1e081c5053a34c403582cb048636dc12b8db3074e371c2bd8bb30ada036c4eb80250052332411284e71b22370c102850d0912272c56381230f5d15b6304861b063212921d3c0bd1b76196c035839d8486095c6d983719ac236aa14ecddb165a0ebc0ce80bd1b76196c1e080ad1a220a4a0cec0bd1b76196c6ed83bd076e0f041d783b9048a371c0358d311b9e364c24681970af62ecc273852d1b22041c6b14197838e070458e897f015e2f620c1c6291b6502f60c18ddb0c120edc30883af0d7e06741ce8517053a02f41b887bf0e02065a1b8cdcf0c120ef40e381c1076e186c1e083af04ee34c406f8db91b8e12942bd8bb3063314a427340bd9b9e375c39f80bd032f1efc37f8c00817b07040e18dcf1bae1cfc11383bd038e0edc1e083af032e09dc13a8d311b6e037c6dc80270df6371c0ff80d903f6) (ReplayFast.packedGroup 6 0x3352053c067014d01561c3805488bb0f2465b431b88ba11420c3c357030d0a7e262831a832b0aa40ca417d853e05f22d3c46d15e5168e3ad87e8847f196c11f45a18c5a36d22cec62d1b61166e0138d6c8af319646b0457188562d7a2a9c2571791141603689c889eb01a467c44f18c5a217a26fc65d15ad118e3178afc86e716c41b9434b8cc20d2a125c02b049505e61c58178826f0e3c09b4461805a137a20bc637191d102e3178d42811f18dc04743d5977233d21dcc4d513490cb6196894486ef0e2c67043758cc20ee21a6c1db0006090a1a5c06f08a50d2616e81d8868f0b1c199c35b05bd0c6e26383e28627124413d87ae859b0ce467b42a18c3e0e34156828d05260f1c0358339058a1fb41214195898603cc0ca840a853b1674300859a849b1a3c04987c8849718d418481fe841b0c0c16141a38b6e145a0cec01504ce076a0bec685082d05e6388816f8bbe1afa08dd3030a2d045e30483af0c5a1bda077c119029e13d441887a481af07840e081c307820ebc056827b05262852061c5b10e5902f605e81c7038206dc0e181c501ae1a746a980ef022e08343ae811b02de2c1c4f5895f0346154c3bc85d901860d4c1a7817d02ea0d5c5cb8c03189a1ac433a8c47187a0f542d387d109e9030e08b81c102de2c1c0e180bd01ae354c0d18779070603bc10681c513d60c6c2a981c712be1d7434e81b701862e5c1508c708187045c0b781b7017a070458381c712be046c0e289eb01de08343ae831b0386035c6a981a30ef20e0c2a980c31892176434e86710ce617cc61e85b10e5a12f4062416f823603bc08b820d01ae1a7405e89bf0aa60c6c0b787f90be505be05e8117036e03bc106811b069626fc18d81c70382058448781c301ae354c0d1877906ee05bc0ce875d0cde19c458b8785015601dc1508d250f260cdc3f2824a82df1d740b4c2a90986118a08dc0ef022e08343ae80d71aa61a7405e81c7038206dc0e181c5150223c44d68a270aa60c6c0d187790bb2046c1a4834d068e293455a8a6b0cea1ac454c8aa91672169a08dc1690382070c08b8a27017a035c6a981a30ef21764540837501de08340e289ad0636154c0e388f10eba1a740db816f05420aa408d8a4d033a17cc339872715321dbc25e85ad0f2905be3ae81b718e105a60e081c3017a035c6a9811703461de45408a2706ea03bc10681c5135a0c6c2a9875d0d3a06dc1998d9518e2046e0e181c711e22a0405e82a105522934338819c822f035c6a980bd0c1207040e183af022e046c38084f0823702f408b8169038207140e1816f133e03bc515831b0aa61d740e388df01ae354c34e8609036e0ebc08d8a1f097a1684373887f1056172c278411b838207140e1899f14560c6c2a9869d0dce070c0e381c111be21dc43e876f26ee060c516866f0ee228a208bc0ef01ae1a7405e81c70386269c4db85530636045c473811b02f229e4373887710fa1dbc9bb8771150619bc3e081838b461c920bcc1c10386286c2e681c711ce269c18d85530eba06dc25e85a12701046e0e081c3022e286c2e681c711ce02f44d380ef136e0c6c2a9875d01ae1a740db8571023629e425e9380823702f42b881c10386045c50d85cd038e239c4d380ef136e154c3ae80d70d3a06dc08d887710fe1dbc41584c3150619bc33987c114921cb208dc0bd134e03bc4db831b0aa6367c06b4117817a269c07789b70636154c3ae81c7038206dc0b185a51206045c3e0811b0b0215e40bc8b010cde2c240bdc4c30ffa1dc20bcc4bd00ee1e543d88460823707040e3890301ae354c34e80bd03861b9c43e93770ee22c24337867101562c043c280791a49045e05e89a701de26dc18d855301ae1a743fc40ef81ae354c05e81c1038605e40bd89a70236058c0d1877901de2c3408b8b050232363208bc1c10d5e2bc408b8d8c81df07040e180bd1aa605ec08d816303461de42e58759038e240c2d289a70d3a06dc35586ad160a2bc42a68119062603ba08dc0bd02f6269c6a9869d038e07040db81c311ce286c0d185cd0ef21d640c186ab0d5a29f4533859f0a9a0c4c08d80ef9b1a16042bf8d7b09e619643da8839106233cc9af879501de053a0c1c1c10386286c1c185cd038e239c4d381c50f822c342d187251122226444f93770e8a1af43b88a830c8e19141268a3682f7354c34e80bd038e07040e181c502d205bc46f899f03461de438085cb06ee05ec516834d0e4e224444c889f26ee1d1435e87711452191c322824d142105ee0e081c50386267c35586ad1446285c08d8d8c82f3035c6a980bd0c12071c0e081c3075e05e44df817b033a1d7c0c186bb0ef20ddc35388f105521dc414e886710ba1dbc282834d068e0b3455a46a78ebe02f44df869d038e07040db81610696243c154877110ce2174147876f06262bdc35685f31b361cb2282c69d036e070c393828f156a0c4c166c6ad14d50a760e081c3017a354c0d18779144e0dd44df869d036e0ccc6ca86ab0d5a2aa4535831302364c8498982cc82f705e406b8d530dd205ea0cec1c103862ac40b08b2a82f707040e180bd0c120ebc35d8779137e071c0e286470c8a01840bd819d006a00ec4b6417b8382070c5208161159905e606b8d53017a07040e181a30ef205e462486e9053905e60e08b07038602f406b8d5303461de42ec87591616)) (q (ReplayFast.packedGroup 6 0x122c6d382e504e6385a299c02d0a65305600e8c149b3f0e2c1a24d9b8b7614226cbc2d1058536562f1853883e307c41614d938b7e319a6c5c2d90d6d2ba61c48ae89adb156c0ac4d618032313462181de9a6f0c0469b87929a87177c27347f98c6a1fe2693c06d01c507f60fe82ad03fd347e32b8a0c9a2322244354cfd8dee13bc2f284e699f30c9c161455b8ab615842714cf585720412678cfcd1f9e12247e54ce983a21ae2670c5550b7a187266ac38d070e0b1a1c7c38f028206ba542c025028117d600f813a882b0e8c8a48a8524110e8e1d192130b02452a1d1c57d0af6454a1cdc3eb0829052e2fe83a3073617d4340814a998701a40064cbf8c3e19da65bc2b304d521de1c68876996713442414cb1856a09aa655c385061513561578240857b135415e421d849e08740ed4ba585b22e92654c365031d32961b28cbe994313f427247d5863a1f5264ec6210012349a647c27503cd209e14088268fcb0c7443f87e525cd322639786571aa61c5c2ef85b30b291c1639f870486130c2401581fc98e30b0c16281dd03be0bcc17d8c4298df31bc638857d0afe47ca638d1fb0b0247aa637d147227e15ec89e4c6998d2445c887857b221931a68d085810afe467262bc66100de0cf4141824498ab00ac09d4c4f8ffe1392626c01903b91e0e3c38782989716d421f8598989301bc3308240988f16d42cc4c4185b2076261eca4b0a5a0c0c1068c3b9a66214e6bc813e8e0b1c14445885297fb2ff414e4c0185e200ac60082c2841f09f41074c31860218d436e4c11858e362c1624c0b903a301e40a8840980b445439f91108dc716cc3718508980712144fc4c0185e60c9c09d4bfd8b2e16d46434ae9871e0b1a107c20f15d117ae06c85eb01b92fce32d824497b317140c748aba75e22aa5e3c5bf26612ba61278bc70c3e2ba25ebc02b05fe07da15ec2bd02012f2619e83430d752f1e127827d19c92f1600082d905862e965d882c4973f138c0008392972f0e3415883c69727084c33381d896bf199c6484b5b805a14840ae813a967319ec33b836b0b7a145a396c61f0e5a114a3c1c5550f052cbe2d985550bb618721c9c39326392cb622c843a9657356499d845496430c7419186b487274c6c1c984e4963b177430e4b178bc612aa586d31d07c6155464e4b0b88422c843264b0988de0f8a583d1c504f646b2582c27304ee46f204dc09b19850a86037910681df16ac07741f583ea0a820bdc1bf02f51a9e3af86a682d31d7c0b445f3805a17ca025c021009525fe317897e89bf197426f41878eb6061a558c635156121fe32f887e82fb12dc0be45a78cb2169a401c01310051e2631787888e4f18bc393461980561862580c00f01f2007402e4afd879a00a460a4af784ea3ff21fdc3cd07f52bce1e5926c83270f340c94af18e5e1c52574c1d919ce076a56ec4d30aae10c2165c65b05952b66111801103b92b5e035824294bf0014004893081d3127c0744a37946e297a566c72f2621299e32e8a66956f095c55ac72f0cf1297e927923907da297c0f34ab3842633f2558c307051207fa552c2010ca12a8632c80ea94a7198412d8a52926318c44984a998dd21aca543c22303392a162bf920c95071cbc33b4a818c4e444a53ec5e50bed29e639f818a94d70b643b54a678e5e267252fc201180d294e239867c949b09cc7fa4397872e1bda4cec6b90d6a1e1c4ce4a498c4e469a520c2770ec528de348868c945b189c81f49038e5e240c6a94a2b8e5e1ae2513c6490cfd287e10981da943b095c0ed4a178c4e3f1a508c62722c12826313908a93d709dc11749cb8c4e42124e4c627226926fe3139158936f216434749ad8c4e41424d3c627219126965d081de933b157c283484b84ea212a4c4c5e50d7d2616170813e92ff108c377864c92db21bc4b0404b9772012a076d2e5034a03b4455495f8dd21ada421c2750456210c0f346d58dd21b524a2c65f048908462c0843a809732845c98211009607f40ee82ab071a351c1e34931963e084c0ee8cf103b5243617381e892071c54473c38b0ded213e23c884e813f091c04f44a38946126c30e48bd891a483a45dc48d0ae508e611c8858916f122c934409f88ae027a0aac32102a917ae2f581b0916b4d7c44e48b184164d9c43348ada5de0fb2453c73d0d1d226e20783ec90ff0d0c121487d8c0218342524877855e0f1a42fc51107e1028605080a50b864cc2427c4810c3920c62ee8c189053028441480a888bf19fc22f80a49037070c0e380a08fff155428547fd88a217742cb47f9860207e23f4c2df068630123f2c38d00811f5e1ca86d68fab0e141e347d3881e0fba386c70d06c2145a3c1c4551ab21e0a3e2c38703fd1f0630086030a151efe30686130a151ef67db8fbb09123ed23dcc32102b11ed627187b509cd040e15781028f6b16cc285408f8a3a108c04747b3872a1afa3d8c29103f51e9625385dd0bc6139a134c26904c20f1a3cfc2ff05851e4e18082c28f1300b4211852108111e1e2d985bb08a51e1628f84e28ebb09b4069474386860b123a0c00f0099137e2c884df0e5b2b6422a472b8ad6139a393c023084a1022391c2051d451b9e2428c2e8dc7180c2cb46e18cb61f52366c27517f90a8618f82a081df1534077417b8ebe05ea0b4c1bf02d11a9e0df87fe8be718bc42745cb80de) (q (ReplayFast.packedGroup 6 0x389a671c84513df48ec4344593838e0704304861b094a0f041d7828d01be35146a88d3d1a9234e44b5827513de164a5dcc71301392c466a88d3d0d9a34e2528cda1020e35da331c6631b31116e136845a93df4b4c4c2c1c1038a493c91c83f103d614344c249b99a62252e0848d28907f07040e18a59015e2882137c01f00b5075630a8063048e18241de81c703860edc30d83c1075e0714252828d13de099c0ea8e2b1c664bf47138d3d1a0e25ac13d8a591276039c03b8cd1107e09bc00889b883ab018c13386090c36185425289ef07820ebc1468247038e070c528894b03aa397470b8d511a36122c1398b1083ab252c1e083af051a071c0e1896b03aa34e467782751623296403b893a83ab0f041d7828d038e070c0e2812f045629644ec893b0fb601dc92792391a06343c0f3875103a92946304861b094a070c0e28e551c1e39b46a4849104f629644ec81151af5252e6da8d451b4e397241fc3c1075e0a34304861b094a0ef40e383b7038a38ac71992fd1c4e34f44b5883f04f609bc00f89d9127600dc66849159b9e1e860848d808cc7041c6b7461587962ee22c9cd2d020e34a21fec3cb26050fe63338624862b15ac63a412f877a0edc1e083af0b2502360e081c507f20ff409e4063838e070c1db83c104d6023403180171202028c032809d032e10741e083bd0cae0f243128631044a198c304861b094e18ec65f872f0f4204bc7368e3319c6397470b848b04e60c52097c7a10c12186c253812f0c291e865288d348c2b0f041de8225076e0ebc16f8dc5062a164e13b827b25f90c560e381c513b224ec01a8b42832f10b4480412f892225ac72a4117838e07043d0819680c70f041db826b011a071c0e1812f01460194005809d0cae18943318315048e0ef44a589150c62045c2b582250c2a1c5c33b832f0d2218bc30b86090c36129c21885931622018c4b5843d103a209440a87730d1a09ec6d7496b891212346a246158e5e18524a5c1c70386028c04e86570016001c0e2805b26c201622c9ce551a92182430d84a70c2e0f041d7843119b6103c1488904825f0c541e083b704d601cc30b861b000a003c4a58915025e35ec2c9843112d639522c9c6090c2218bc981859308c2041c6d2412f800a0f041db826b001e24542b58247062a252c039812f177318bc4ebd303013904be00080030c2e18240e381c10c3610c4252803f01b6103c0978d451cba09dc246871b8e3608aa48ac3c10c120ef46dc8657260603ac31881171206089438a86158ce2245218acd73021236fa04ec6090c2216646dc408d87820edc135824708ae074c04e808d08fe379c7218e23062a334c4eb8e07040a18545798d411b4e392230ace4317720cbc05e82c50ad60b2421d8615039d2ee671f8e231c864be42448e4893af074c1e083b704d611fc30c8d9d021a36fa18ac1c7038a0c54010821b00b10c567218e23062a00740118d411b5a38fa18ac1c7038a016c20684251c7e09bc18a8d41090a275a528c6291aa9074e31581d293bf36446af810d1ac5267624883f083a7074c12b86d19ace04246d9466d8c620632220c1c70382277a200c6090c36100425641d78c12186c31784ac83a70f4430483b70c3618441e083af102209ac241866d0cea0f345dc81d3087e110405e800d068a075c16181930e2a1b4437b41d397720edc1e088110cea19b4308861b07a2120c13581d314a2000c22a81d707a20edc1d7899d0b220d140994a51879a0edc1d7800d088a02f41a2871505b2368c16141d39022184430d83d109060f3433686251b0a0edc1e0881107a209ac0e98a510ce6245630b83bd0c3624526e4c03b11a537166688ccd0d9a338a6d7c22d1a7936165dc86110c360f444088483079a0edc33a866d075e003422280bd068a064c08b8714920b071c0e0890497732044308861b07a2120c1db83c10cda19d43398a5117720f3413582471b0a07449b083d10c22186c24183cd1b0a084c1008625000e186c30483bd038e07041e083af0c5e18b414682c505860cbc170830b01aa12b4588806303d21f249268627045a38da031ce0b199a018c69c4d858c2e0ef430d8625122b18bc316843112292ee61e083b704d60f445dc86170c2207446c285071a15361693986410d692ee60008b9494a3184430d83d11022120c1db83c104d636146d78bb90cda007c0118da924e618b46d486170c120ef41db83af0a7a0c2c63f834514a1361640883c1076e36141354daf8022071c0e28dbc982b0f3460a4d858022071c0e286271b0a088c02c801f020e36ba6c8c10702123642408c267102136e605e83b7075e0d126d4cda91b72357a6d4cdb9021636a26dcc10f020e35f2031c491081e018a588c61b0c1212b41e886170862071c0e08e5d19c6354420789059622018c49b80b51209018e0e381c100c520466dc8473102136e61e8824708ae186c30884330906099c12d809d011a37146e4862b1b72373630481c70382186c01384a501b537261e5802f00193716308861b07a210cc241808d04b6099c22b84330c12071c0e0861b07820ebc1468dc501b2037c01484a49b8b091c3158db99bc637dc6d38d34907f20fc72e8d451b4e389a41fc3bd03820edc1e083af038a36d471992fd1a7a3664246827b107e27640928ae09b6b36b46a88d391b6309d424482e49b5b) (ReplayFast.packedGroup 6 0x9cc43487c9249a0234963807b013233b46ed80e702ca239204cc1c7066e332407389470dfa252203dc59119f61d8c692404d8c3207040e2804d0a1a04fc09e8303005a01ec7098e1d0a22382a03dc1c503820134286813d003e001c09f82e1073a1864341807b038a0704286813d005a04fc1818d5f0a2204446e1408da4c2206a03dc3c1075e0a2c0e381c31c5e353466f827310d21f24926822f022602644088e44809b0f041d786190516185c30483bd038e070c1db8611038a0134000839d03aa14d404688030022003c283826b00f6250c7178d4d176a35f46f9827304922e344e98119148d08a669a862b1a81023602686170d0618641de81c703860edc30883c1075e023404c80150a0e08a41e083bd044a0ebc14584430802250c6be8df3040a11241398d4c8893070c0e28b45138a0464519408d8c323554200808d0887337c0888cc888030ef41db83c1075e38bc0858d70811b01341e083af0c320a2c046894302250dde07382491251044e1de81c70382070c1db83c1075e35345da8bb304e6039c472816111f902360e081c5000204ec0ea811f077a071c0e183b707820ebc0468d4d176a09cc07388cb11ca23f449a8377129204540af81130bb20e0c3db81a0811b0b8404641d399fe18ac686408d821627bc694407b8f5a377a026c683038a185c30481c1009a0b844f0807b0275022610281ce809b1a0c02681d500f7001c1e6807b08021124312407b8c5a30ac1e68442809b0f041d7861905161a0c1e686170c12071c0e081c30c3607144f0807b00d20264051800d009a204421f802d0272388c7038d4119a610c44de8273120a00dc49f407b87820ebc30c828b00f6275434183b70782196430c86170c120ef40e381c103860ebc0e2892f03a604f429a8089011a09bc4a18e2f176a337c6e58b051afa039c0b988e49287042c0888d6283a71964003845113f2074c722810b1ae524be0e286170c1207044f08683079a1864242844b001a013401681391aaa250c3d78273125e38ba4a1c1c71516389a497c7af04e6042c6b742299c26042c97f407b838a185c30481c113c20f041d7861905161a0c1e681c7038608a469c8d03128610fc225800d009a04e466680e711de24bc03d897692870f3430c81c7038201e4222800d009a04e46668b8f01ce250c4be4229838a185c30481c113c20f041d7861905161a0c1e68229001a1114225895d13ab35340888d3092bb01e43cbcd17022233ea03cc1c70382070c03c879712ba2e2403a8a5692bb02bc0598b1484530f041d7861905161a0c0e381c1038600b400f8139045234f46838cd1171e039c4a188ef125e25f403d843f12ed08a60e38ae51a8a33bc65e8b8f13aa24bc114824912ba2e8c69a49d5838a29fc4ea8037006a0e6253fc1c30452092403a8d35174629fa5c7c1c70386297449f8075171d2b960e381c1038609cc52e8ae5127e2e3c05880750f5e343a6afc1111bad1a0e30486110d0616526aace13021635aa341c6831aa3371c0848d7a8d071a0c696cdbb021235ba5cdc28d01a91a0e230868310db370c3d2c1091aed1a0e0e081c50f4a009409e850d0c3215ac0e3868310da037a22dc025038e070406a845b01b524266b581091b6d1e9623081c100c618642b581c70386186c1e083af038a1e9414589b91736382c6db848b116e14341ce813d000e007c40d8ccd1a06039c475815f12112e6e230856b038e070c1398b9b1a3610ec22b80790156343a68dc81d104a48e4662c773188b21a442492c697730cbc1634b9b8ad6122c21e898510392e5670589ef93de4b1a545cd0f19ae09cc073893e9023071c0e1881b1022028a137c1c7038a09ba01fc03f12cb071c0e1892b1516259403a8b9a95370f041d78293128910de245880124ca10da528c46d07c5284e1ef84e493e318c497a476d8eda02e24ebc1c7038a25ae00f80111b79035e7058e5d0c12071c0e1861b07820ebc6a284ad052609ec06b88e501622962496c41d07c91c4e3898624907f071c0e2805900b60804206839887f3071c0e28013085a016a0eac1c1038a075203cc1c703820fe403c883f00f623ec05a8928907f071c0e081c311ca02d446f40798382070c03c80b100ee284a1fcc18500ee20fa0c2c1c7038624b403d88ea825f0ef41db83c1075e32e4687840f1a19018e4b5812f07f2018c304861b07820ebc25281850522084c3fc4185825e0fe431a818513ad25ae097802f07f218d4031830113e10fe6097809d12d60fe404e812f1b9a002c30a496b879618dc98143f9825e0fe431b802f07820ebc3d8812f0426018a331c48d04ee21021fcc12f0c3236a40318617025e1864304853d09ce198c4b583cf077a185c360812f00c6084c31883f90c9d25ae1e7812f00c62e5416c82c503e22ee4312466387820ebc0008291163d185631893028b2700bc2c941f9842618c40fc45938c6e27c20eac3030275074610081d1153607a2097c1d50c2a091c003859303820714331813d1a3614347078e031c2e382c400812f1889198e0e381c10c12186c25283c1075e0a3406f859312d6198c5288cc504e609dc70b4cc5800e000c0e381c1038a08ac4ec893b15c21f6c92783ed07e2103401b812500b633124b5cd2d1caa25ac72e4d2d891612447364d1b8382071409d813d05c214346718e330626)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x12443d0408da57a042494c8d8080f301e403b894b06261e8403b4089804a27a403c4081998201ee084807780ee332400f89d71b660fe46d54077928600fc6e581c1038a01dc286813f027a138c1708007004a13a4698807b0f9a4b249b183ed090a122c6e38c8708ae0f5c35d407b8c3236dc94c8dce80ef07040e2807b05c201dc003813a80f718646db80791a620c4c6e740778c3236dc03c8d3107de20243c88805250e1e040e081c505c20b0c09d82c9000201dc67d80e7007a078c05c84911b9d01e601f81c1038a0094035845b05c204ea03bc03f038e070c39d881b1b66091c0444063a57207aa026c03f0c12186c03584a5088100fe03d8d510c320ef41db83c1075e00fc6db810925fd00fe031803f00ca01340e080bd038a001c09d82e10c320cbc03b8461022e34b404689b880ef34b44f789d480c701dc6798077021233ea01fc61900ee01ec031804d017a0cbc0e2803f060607542998001004a206c6778d0f1a06344c0468d06807f186403b807b00c6013405e832f0c2e18240e081c5007e01e440d8d0f1a06344c683808d19de009409e800d079e14d203cc03f00f60704026861900ee02f419786170c120714000839d0276143429a82e109ca01e404e86170c12184400b850b0cae240a01fc077007e0f2c230802d001a1e5c00b83bd076e0f041d78081176604246be40818222254203ccd0f1a06344c683808d08b633ba03bc1c703820f041d780790c322e6c02680bd00f601e430c807703820714012813b057e075404e813d0c2e18240e386110006002c1378059084a10b49b0864b0a6a1c2c17184e480ef0f041d7828d00f601e401f8063009a34b40e381c101be12141e083bd044a1b441248077010203566648109198102060e381c3038a08145e188e3006a268a03bc0bd065e071c0e081c3167a2afc518891900ee058c97c8dc680f301ec01f8063009a02f4197811f077a07040e183c1075e071406a8079197a34d469e861904920a2c1128d39045a08143ec8b3d157e28c44e18b3b250e17340b685a504e204540e7834f023901e606a803f00f6018c026811f077a071c0e081b703860edc1e083af038a1864145822500f232d497e8cd11bc60814073892311c2231c47c891b123216941a981630b9a0a6413c811d0342052443c4079878200fc1de80d50c3208941d7828b01ae01e403d8063009a02f419781c7038a02046ef8ccb011a09cc0738deb1236232c01d841d126d02060e381c10386092411687e10f160204666827312522b5452380770ecd02061248609038e070430d81c501ce0ddc04088fb1192246405a8457030a00ec253841d12c9035606a807881af01e401f807b00c6071c1e083af1c5635246f786190516383c139837719b60356009842d04dd01e601f822900f60f041d786190516184430d80730906018c30484ab00f100fe30c81c7038a25ac03d80d500c6185c304861b0c220f041d7813901ae0fa4218803f0002009440d828b094e120c0e9812f00f226e20e9c965120a33ba01fc0d50c36185c0e0807b009a04e406b83e9086202f41d780630c12071c30883c1038a04f409d81d5057e14d41e7800d002a120c01f812f051a129406c8079162104e603d8063009a02f40e081c50006001c5d1813a81af035c02680bd075e01ec04e82c305c2018c19781c703820f040ef80030002001414680d90efa045e7138b951a89035e02680bd075e01ec06a86170c120ef40e0861b0c220f040e282bf05b204fc09d8b5b0a1600942538e551a8a370c272828b022e15f472c40d580f6018c02680bd077a07040e2801903b6077c1099365057e04fc09d8b5b000e009440d80d501ae370c089cd7702e6343a06ac01900f6018c0ed821326ca07040e281df009a02f415f813b004a26e419780d519b633340468cd081ab34b403d80630032076c10981c1038a077c02680bd26ca0afc09d8025000e206c304861b027e0ef45ad84a7065e35440e381c3091602346818bc301ce23aa046c48b04e64b1c4c287da80f7013405e83b7075e0f3403d808d000e0d1432e80d508a9023603d83cd009a02f41db83af068a1974046844d01ab075c312408d809a02f41d783b7068a07040e2813d03aa023204ccb4716da02d4568408d8cba0f3430b86090c221894317853509ca0234236850a811b1824481407b838e07041e083af00da035430c828c809b071c0e083c1075e1864341804d00da2e6a026c6830c3207041db83af009a30f42c88345058e100403d80070002007c09c808c80f726e402684010226186434184610b220ebc1db8345058e0b8404c83c105160f340e98449001a01a4222844b1a5a09cc43487c9249a01ec47b807888930ebc1db8591068a0b1c17083bd0782000c224831304e621a43d787cd0f921214964924d07de3a0c3b189a90d7727e46df44498dca36ea0e9c4010226013430c868308c216441d783b7068a0b1c170809907820a2c1de89d7107e0fe4007826b03a60ebc1db8345089236ec6d9824919c511261de83b707820ebc0848d711b1a359c139833704922e1a200c6191211044e30c8683009a070461e81c50a1a0e7409e8007003e023448440999c4e370c6a28e67066e2e52046c3af076e16441a282c509c6346430486bb07820a2c69683af076e16441a282c705c226e42c881c70386) (ReplayFast.packedGroup 6 0x107e2ab81b6874b0e1411443a186c206821cfc41f161d053e1cf83a1074a14fc0a745ff8f364e4c24785ff07420532061c35701851b862ea84b5105503160dd85b1018a0dca341c6ef036d0ee62eb80d08123184c3058091196605241dc86828dbb13440a446d18da21b744e6812d138d1b76091812516a11b4656589b3024e2b0a35dc75f10451a0e32c86788c871494273461d86b60e1c0d044118c6200ac17f826f0822189230dc48904ea4b021dec4ff077918662658cf48c2f124413d876c8c23131c0db4609a72206922faca49233117ce1028ea88bcf4304865851121890e3e1c781b28b9b044480f45cb875a09aa2e2c62b208d105e31b84171aba17740db45a58bba16cc27b82e3036e07144434113827a050c2b081128b2f0afc61d458d8c5e1da429581d509a915de2f085e709cd154e32f86be8a671234605843c8a171cfc19b82750315140e2e2836d2661138621383e289bf178c1f184c507f11356271883109cd129e3158bf6894713fc1c94461a13e041c810445d879e4c0a22dc0230796003c03f8223270e112e212802300b911268c4862b23851116139854a888715ac27043938726138a220d2bb03cd10de1ad81a0807f00fc638441f807e2e92209c03f1789104601f8c9c872700fc1c94401807e21da1fcc03f16190fd601f8ce087cf00fc5cb43c7807e1e0a1e0c03f16550ef601f8b9e876f00fc39643af807e1f921cec03f165d0dde01f87d486a700fc6b0434f807e297a190c03f109d0c6e01f893085c700fc25142cd807e137a134c03f04d107d601f81f4853300fc2814295807e0b3212ec03f04b9098e01f8262851700fc2a94279807e33da138c03f176109be01f8d2a847700fc629422d807e172a114c03f1885015601f8054841300fc22e4207807e33620efc03f0635075e01f86e0808300fc02041d5807e17ca0e9c03f108d074601f858c81e300fc07841c7807e0f9a0e2c03f105d070e01f933a838300fc3f641b7807e18720d0c03f078d06162328185000611420c2c41908ca0f8a0bbc46d000e00044fc931707c505d623688c082c30c0c1634149812e359209cc01903b63134607931d0ce6194432a862d0abe1abc19486c0825f01b42d3411d9a32289a08bc1010aee135208ac13d02270c840ae40d7807e004c20f852b080a102406b931d088e21cc26284f71639038631792da81af0fd41f140d580522152066c7ab14e102f623689f900060f8a05bc013182902762458438811b18bc97a4089891224ca040c46d0cb219da03fc01126c901f631686dc80f7196433e4077849208aa01fc03f13bd01361a182c6807f01ec0e081c5007e0c0c61e85f5088500fe01f807d068602f403f804d011202042b5807b00ee103401f8609038218440e2800700de019c035813d19b616540708cb9197a1434230931d19ae334c22c84368113182430883cd079e1652040c619007e4b9c1e083af001a0094149404d80f601f403f803f19920d0c30c83af0006044466f84611902013454d407f807e0d0c1628077081a0ef41db826f000600449738a5505bd01f603d8077081a01f41ce826f198201ec03b840d04de01fa03ec07b00fa007c06a407d8a1a01f46eb81091b1101f603e891480ff0424664407d8382071409d82e100fe1f2c437896100fa363203fc1c1038a04ec170840100f601dc206803f038e07a494c81eb040209b40308cbd00d6036203ec7cb10de25840848dda80f71864484807f00f601dc30c8609038e186c1e083af038a11846e1807d1a62373c2568293092209ec4ec8037127501ee03d807f806601dc03f8461011202040e081c5005a04ec23083cb00ee103430c803f0c120ef40e3861b0c220f04112862f080e4c1c2cb80bd057e4a2c37d8625000608ec066408980ee00fc30481c70382070c30881c5007200ec46188c502c6058446b8799119901fe03b803f0c12071c0e081c30c220714044807f0072082401d8207118623140b1816111ae23341a18597187a2f2446e85d9070602346f5873b022502363ac8077036e104c208808d038230f46c68d810e7e3622046c17702ea0a5203fc07f078218641de8033011a089401f81c703861cec3d2807d021233cc0738d2880ff1e9405b83c10c320ef4019808d044a01dc20780d7007e071c0e1873b00ee103404e87cd02121e2c6798d730c8601fa06bc1c70382070c05b88df02da23c205bc3c10c320ef4019808d044a00fc0e381c30e76070408980b702be059c48740b780fa02743e681350212057c69480b704f6360204ec03f0c12070430881c503a207a40f382e104da04ec1638007068609043308598811b020403b408980ee08141e08619077a00cc0e48225010307040e181c5010200dc4d0815f136502060e381c1038623840af88f880fb07040e2808880f34d240f4407780ee118403c807b9286372a03cc07708c204244a18d7c80ef21b403b81c1038a01e417085f5010101de03b807b0c3207040e2807905c204ec09f850d07de203c95e88090f2220149428781000200fc1de83b707820ebc08492ff013a02346b380e7007a08040f180b702be076c123807c813b08140288d80811b071c0e18cf30e76359a03dc0770382071403c82e1027600944a540798c3201e403d8d6a80f301dc0e081c500f2143409e8025129601dc046880f07da)) (q (ReplayFast.packedGroup 6 0x326c64c83570c121f1c0dd86ba9147228c452876f0f8e182452d837317c91eee6148afb176e03b460b4381823e0cb2091c38116e22d3c564812d02450e0618b8745114622a43b787bb0b6a2dec5aa8ad101322db4096814c862f2df45c28b6f170629142a0875b024b12dc062412396ee2b245a280ed16cd03be18b80ef024a2c940918c22815f037c47581270f520e04057811911be2392475c0df019a23ac4be89a98f7a33c40b98f171e263c4430d8f0c93470334475c8eb13f6278c4dd48eb9346046463b40af8f520e0408c8a2111d602bc52c48e5942a02c4472497d8f5204641c048df8f520e0405a80b30232237a4a2ce9f1dc6124477049318a8212023cac549018916d62d4872489031d6c2d484808acf182c309848289d716d42ca8605090511e619f8268800b1cbc51586b306521fcc1b18005056e068419f847889031e543b7872488f31cbc54c86570683283416342b3837e150c49840058e5e28ac35983290fe6002c0e083c9079a188432b8677000a33a4131819d0ca2133424185b50e620e2c48241c186c6195c12981a106821c5c49e8944800b1cbc32b86770d661bbc54c83c9079a18843f98a2b065207041598651085e00141348483001318042da8902800b1cbc35986570cee0f3c1e58a2b06521fcc37781c10c420acc328842f09d600240028363075a09ac24080970642016421b874b0e2e0ddc2b342b38fe61cbc32b86770d661bbc1e780090796001451583290c960acc985848108f2025c19084eb00b610dc4be85668f8b04b40be41c18cae19dc31089a90ca20704159930b044a0c843e2874b0e2d26a61e483cb099a10c24cfc30d03c60de4174493d872a01022ecc30d03c61762365c9050b6a17842ca44eb8ab2231448286cb09d523162da85db036d1fce56686570e5e19e426786b30fe62a6437789030b6a06da3f9c6570e5e19e43598a2b06521a6421b85df0e2e0cfc4ae4437920a354c3a5843687030e043f98b19015e2f523f9c0b101662b8a1c0c97b070224f23d4c7f311a2231405a88ca824f3e8c7d38f9b1f42186c7ce40cd819a1ea40968127133d268e08c81248acf26ac2b3832d1a6617840db49a1896a03124c7c5cf096a1d6c0624989a09a417484490770c3642024c2c699034118e631c862492fb195c397897d0bbe0afc38b497d857e354a4bbc30302c214b403ec17900f923ee3c983010c6a23ea4b5c5db0a7a25963058598875f0134183c3af0e850bde18382f70341257616982d70341254e0078af292a319742c8844c929711b4528855d26351c1e38392f4928727ac13b8c070fb524fe123807e80ab137402a80d2927718ac856493784e6496442241ed855a0e340f6828c926b00bc31b81fa8273088c21681388a7f18bc20e864d12fe1bac2af853e92531244028827b0f92024c34644df883a137a455c00309450efe807892920310bbe362837d061e049c1df88ab05dd0efe36283be926313043ca4125824a049c57d492f94de2a9c3628aac9253144480947c5801218841c287c481db0dfc0764035853600d45de45d18b9e17445b7490b967e0df41bc8b4891a7234c6e4896891a700e401a89ec8703263c48588d312a60e0409180ec92473f041028ea0923709d413d8f9c8e9318ac87043bf86fa1d22024c049077d026e1b2809a923300ac17f88fc922b1814309853688cb11940db40bf8cba0ec458492ad098e02fa487c001000617742f080e292131ba430f85a10ca60aee15d8224920b195c57848fd858623ee0fe82c691ef162c478c659078d061624b818491c704bc0368299093227e246ec6db0dae0e2c4c441fd83fa07fc6a3861c91af01b416648cd8a5600b4464c11309c50da629180a589f606da051c0a306d20292463c63d0cf1230624c845089bf102426f8406916f10246ca8406916313fc1f08a132639221e28f8153028121e6012877e8207132c081487785860b1419782e113dd21b62b588b690d3009c558425d83420974427c21f03b5211e313912a907f0424086901290630bc46cb482f903231d2043c21b010d20ae0c8850d0285208e000881b8c6614a4408c4e71007138c99b8d5d0bba16cc69081b68ff714a43da45658aca1584309860b263a120a3f6c65b0ff50dde1ad83768e5b177426281b68ac7158c36046d580261c9c44a87f7081615542dd85e3053e06da022c41d0c5e14a42048403000201142d284e6869f0d3c97d460780d20b321ecc62d0da902fe32e829907b2163c22940878c6230b401083c9085a004c0ad805d09a2181c05f80870e591f9614081f68fb335b42b087b919f11f5624583ec8f6f0d0c3d0c2c50f420b1a3d6c8a10922220c1f641038196040a3d5c94f185e1774239801714a20a7c98d855d0ea606da3d2c45908711e8618e837507863374020479b857e2832307c6370c1d1e6609a80b88ecf19ec33e87370ecd1e5e29381b68f0701bc166477d805a101a1e3c4e7078e13923b6c1b518791da617f8c0c8ecf0aec39dc31f0341182618681e305dd022e0de85ab0232022a2ecc77b007222c2076c5d9016a1a1c076417d82fa02d41bf8608892b12dc342817d25ae12522a8c33f0e3e0e44163414d86f6175c0d24037806e0c3c2a8814c8e5b0abc080470b8bba12aa37ec4fb09c91b962278003263514fe02292a113ee0004195884d10a9) (q (ReplayFast.packedGroup 6 0x1bbc0028a990012022c2be8097016618943cd863f013200dc34e86f9036e171c076809b0bbe163c257812d112a0184241807304d209841b781490702049405a4149830e1d6c49785b50b5202d444c876f034a4ddc3bd82b311e504b63f9872f0cae19dc04d84af000a2a6400486b30dde06dc2c781d10ad6022c515832906c615f404b80ed01660cbc31286310f3618fc3948099006e1a7423c89ab09d604fc1f2812d068603344c481110b45026e39786570cee1acc3778005153200240458a2b06521fcc1b1857d012e06dc07680b30c4a18c43cd863f013200dc34e843704c2097c0a58483263a2254000809b0291052e482872f0cae19dc35986ef000a2a64004808b14560ca43f983630afa025c05986250c621e6c31f8099006e1a741e084af0006001c02e8149828626ac09680cd021a168a096d0090be6401a080c1830b6a030c55440c583761d6c06289310a86317a076c1ef0bc2241204bc4d1056a052404b8101036e068444a84830356007469340b394561cbc35983290fe615f432b8a99000a18943cd863f0cee1bbc004808b013200dc06d80ed036e171c05940ed8e5e195c33b86b30dde001454c8009011628ac3f98099006e189431f83290c621e6c2be80db0e5212c43028467120608d438880df0296327c5fc8c33166632bc09686c501d9052e15381c10d2a21943f3819481b7316c60f8bdf130603cc64640b38e5e1acc00286570c4a18fc33b86ef153200240458099006e036c6318997193e325c5fc8549096a00e415280b307360d5407a40db8e5e28ac32b86b31532001431286310f3618fc39486770dde00240458099006e0a9c25b812310ca1f9c0e0814b01024c7411a80030002036c0cac19503871a140598f8e838325c44c88957128e0fac0f186852371052e153812310ca1f9c42d882d096e052c0cacbe517da2f3c2a080390735052e25b86850166124c0ca84330a8d048e25b869481331904981408b898a1cb40e18904806f1cbc35986ef1532195c33b800514561fcc1b183290d3a1be404c86250e5218fc3cd800902961c5c482857d095e23142ed84b109a214f408f812302620e240d08297006e07045ba8b8516ca2d5452189d10eb215241878b6d0baa022a0e0c5b5018628f201bc8971132123c9bb869516c6273c492803716a5052e37c81ef127a17940db853d0962134408f84af0247048c2f7814b10ba1dbc3928b6d0bae2b420a5c14b0bae247c3b88b6a82972b3c3f78ac08247048c51d8b5d123e2dac5b38b6d0b6215240bd41238296048c5c08b4702fa2b420a5cac9168a05f45b94123829616d424088910a924e3c5628b410f46247204cc0050e5e1acc32b80990c7e189204cc72f0d661bbc54c86570cee0014515879b001202642338487036e163c482845503de001c0a1832c81331cbc51586570d660ca454c879b0cee1fcc34e86f9046a070425884d1024624f40a5809916d22b2c5b08b7116f6175c1df40998132173c2e98ac681330c5c4988b6d17022d945a3809907d6125218bcb4f15922d145b387c516e5052e0dc81bf11f1048e0e084b1046a1cbc51586570d660ca454c879b0cee1fcc34e86f90e2e15f4257890b0296174409184ef0eb60c5c3628a35169a1e545a74317862e2dda0a5cb6916fa2d845b88b7b16f2052c2ea83bf8a9212020e0c23503820efc39786570cee2a640048a2b0d660ca437787f3036e177c38b8479090513be5c286c516a907063978a2b0cae1acc54c879b0cee1fcc44a86dd03810efe11a872f0cae19dc54c800914561acc194879b0fe624146a989030716181421b8269056a120c44a81c193561b440e040098cae002211ac72f0cae19dc00281ef09c61b2a0e0c4870ca218bc68a872f1532195c33b87f30d6628ac19486f9027e13bc38b8905065e15ac25784e30afa0efc06f8127046a07021dfc0ad077e179a2bec38700810efe34e83be8a8f01cc24144ef89c628ac39786b306521fcc24386570cee0d8c27781a107161d2c38e87310b2913be3978a991a2a19443178a2b0d660ca43f9893d01be04fc2f384870cae19dc34e86f9075a098412986f709de18043028d5309060cbc98e809b077e3e8c0938f970afa3e92243c6510c5e345439786b30dde2a6432b8677000a28ac3f983290d3a1be4040846708e231fc0db84af0b1e241421b845503de24f412f82b5000e01b409e879b0da2179c1df8f990c563e7a1dfc7a90eaa151c1df86bb090e046413d8b448bcf3e6c2f387548f773b0474981731d5117265518c8d0b9222d41b9474591d22a4c5468a91152a2a3c26185cf12611a9e4fa811918c1121e35d86a7123a2d945b08b6316ba16c424346a78e8a1a9c260875b0186031444c9377115e2de42e78b6a8e8b248448f898f124d1aee51d8a3911c228f451f8a430b9e12d40df84808d4f2dd45bd8b6d170216ac24346098232261c4bd898d12d2173c4d045d991e604644c5451b86e6046464b44878b9e1a9a154c8d511862344467898f11b5069653686c5152d04962a085b51122227c9c793b310761d141548125037204b40d284810a3618242438be0824b1d6c5178b35024a2c8a154c75b184229dc0928c3481e70aa42ec40b58b6a061c44c8a9f14ba23bc5128a91272602d414d84c101e50e061b1832903420dbc1c087bb061a228c3a28aad17ce) (ReplayFast.packedGroup 6 0x1bc1e3414d842a0532187ca19198e4cda186c491112627aa177c94112c6143443642e9801e0a920c4c1890b7232820fec02703f90b3e1c383a085730c9430e42b3864e0572157c31f05530c9416142a78aae14da0f7c3ad03dd0a961e68cc28547123413b92c0853720cc16182f103410a5e163871d058a0d9c18e81a0851f35642298471036d09c63c3855d046b12840db421d8cb21892105c337128507be15c85ea83c7041c86d41c384ea205434640af838602bc7e441c3960e09cc13b91b4838316140db416f8dd20f6436d839102dd06fe13d88ba837b03cc110821f034106ee78a82491f8906ce15582af014106062d98d21030106ae162827105850696374862d0b3a194c2698430832b322400240db81b60b0a05fc069017d061e246882e8307195c55b40ed81da20320c0c02f082d05fe1c3826280931334024417d803e221a0a7c111107d053601387e481af008c06b414b804e209a0a4c5dd189504c6008821c824f0ce46a5404b8022012a092c31f074904762db870c823318c463d41018bda0e5a07bc6e90d660d9c4af40f58db6179436b40f385ba1cdc0f240ef920211fc133819d0ed6192498680ed8eca006498d811d181d036e00f802509c606d442940cda692079a062c62f09bd030e2ac81b6816b013c15788bf052502ce78f81091e8102be0578fde816341b413a9056815f09d47e8409b8c52473204cc6ef0ad1025e1da828c8117081402ec24917d100ee158828c807318ac8f0403783a2139a01ac62923f900261ca83870e2d0016004872f0d66001432b8638801328ac397865715321e6c163872f1456195c35983291532001431286310f3618fc39486770dde002404587f3013200dc1b1869d0df215f404b809b095e03cc02e81ef07161c4437b81a10b8e0a5c0e3832d00c202bc01a87a900764ddc01c85af11b100ee44c883d0202281c0be89b1138228142cf84db02c6160a01cd39326ee03d42d7803913e500d605780df037a00ec059803501b6040444c93770b5e172463c4035928a00d42d780f703c6031201ac86510ba06043b780f5006a04040588aec816717642d7885d0ede04040e080da815f17f42fd85f9015e0aa4304803b016a23b2057c4c1098612e462c405d81e628ac39786b306521fcc04d84790cae19dc25783630dde001454c8009011615f404b832f0c4a18c43cd863f0e52026401b869d0df224142b5805d00c202cc25885f9036e03b42c780df027e120c1e88343015e030c3d482a9024e12e44d140c3827e17f401d80b5125e03bc3dd40b58bfa04643a284bf096a172201dc8d3007604643a240b3867e1be4194857d095e030c15380b5015a048c3d4856b08f20cbc1b181a104a60494302858f090602cc1e880cd028e03ba092c1b708ce4cb2061c0c3054a0a6c2ec88ca80bb0cb44d5801f00ba000c06e81c7024717841c481b2818703dc06180c582462982061c30d03c6030c5578aa3157626bc34382ee8187030c44b82cf0416234c08c8a01141627f42e780c481ef2794612811914e503ce515872f0d660ca43f9809b08f2195c33b84af06c61bbc0028a990012022c2be8097065e1894318879b0c7e1ca404c80370d3a1be409689050ad623142ed84b108ce14d429e811f067e068414b8253016604c40d680ad016a03cc06188912766048c07b89e50232309207bc30d01ee078c174412397c604644ed40f786f20df45fd40f395462ae455d8a9311e62aac53089af0b5217542a481bf007217fc01a40c38a36030c50540b58ebe05242d781bb10ca21743b780c301b605f43538183023216ac3708a0e8167037c05a81bb016604642d5812501b626a40a687a90ebe048c4d5885b10ca219c01993b30302052c079830d03760ba40f1828f128e05fc07b414b982630e42a486e0824b06ec3ad835706e6224444c889d113e4ddc2d78125051e0c3461a8c1b177617549528746824b03cc61a838315fd03ce1bc837b06fa2bba059c17d06e6224444c938f26ee16bc05940b5816a049454a88f51572298c0798a74825b1794473409b8e5e2a6432b809b025a24142f28902825b026c39786b314560ca43f983630cae19dc377800515320024045857d012e18943cd863f0e52026401b869d0df223142ed8711095e12c429a853d09b2047c096814b01b605f42d5814f0262060c2798839106a0a8c9bb85af132e2fe401a8a0a830715342a489f4829f037c0a7417d98c2325c613898d01e62f920a7c1bb0d3a16ac0a682a7024621941ff84f30a922f3c0e18970829b2ccc631899717f232bc1bf80b10a921d641dc414b823e16c41b98891112e22649c793b30fa24ddc0a585af016613cc2f8854912de2f343d18b12816731e45938c250166262a0a5c11f02620e240d082970d2a052c5f1899f1849052e279854d0a9227ca096c11f0d3a04b40988389035a0684056829702922a8c55c8abb152623cc55589af0baa152401c85a9029d052634a885b10ca217444f81810ede052c2da814901b5052e47688d301e9052655e8a7506fa17543408746825b1a7406f80b5024a036c47a8ab90386298a092c7250b6a17bc5558a9d14b605f451140b5912222649c793770b5e2a8c5398a2911e602ce058814c81371cbc32b8677000a2a64004809b08ce1814996890281371cbc3598a2b06521fcc1b186570cee)))) (q (q (ReplayFast.packedGroup 6 0x2e8211bc62d07921ba407589090ca60eac18f832501ea1b5c0f287070d7d088e0b0820d0606030669d8a690c5a07cc37480c083e703d41c541bd805a03120bfc019073d046e143824482270a5419e831681e7194c15d864c81831bb416f402387960044011800d0022088c205845b08c6112c06082bc80c700441cf405f81e606f40d086990b3900fe01f810b204900fe11b9155007e018c2f2822300220e7c09c84e70be2017a01fc03f22aa018c2f685e4807f17a48a4915b1daa455403184e309ce16cc11b83cf204a00fc3188831042624646ba90a30a32051c07f91590c4e44f400c857119261b0408d8a030d3e281207fc21310620b642098c41058a05fc58f403fa04a456c88f85e722aa018c27182371daa0e048ac91570c4e44f400c803f1af2139c2d980ef091e3d248ae8c190e7e18142ef85e10352044c09f8fb701fe0a2c0f9827b01ce25221c0c553204a455c2f3823722aa2c3c16c82c5070a104c03184e709c60bcc089857718322ebc3a181a1225e087c1c08247188101f6273807d058d17b64bb84e6846f443411b913d0bda018c4a091548be314243da405f803e0f3c02f8c1d0f69154e031915505c20b9c85180db09c60b0c6bc81408a3718c4109864f15ba30da031c0630c6224642f2447583f215f464842378c564432031d11f046e44f40319155204a154c00c839322aa041c85185270a36109c23a8c0e8aa74564314910c846f447c4df8063a2aa08dc316915722b6018c89e84ff112a154c88680190725154e76a820522aa22ac1de85e9229214341e7800d002e3d241bc8fb70aa607a43e5886f12c212548ae4553877a0b8417382c31a760b1c85182d30a3e05742598495068a09e418b40638c5644348ab850d0bd2452420982d9073e2c3c56c8003002a0b8409b8ed50626103c7db839900c608041368c4101b2038c2658d64846f154c886850d22aa0f3c31285e922920b641cf8b0f15b20b1400c82e11daa0e1489e840f07320804620823706ba11741a24553a2aa17c48ad852d0bc90e2e36b838b0e1e154c6cf45fb953213942db87090b3117c68aa862b227a13fc35e85e909ca17c424a896a8be318ac89e915509fe139444a8ed5040a14342f491490a3e17c41708399081a17e61f085f388ea23122f8c4ff09ca22541de83cf058634ec16382b30e2612cc0c6834485c70b8c20345ef8a5600b440184468bdb18a48ac45e98bd245522f5c7c1183117a62c685e58bca428a2f3c1072145179608390248bbb48dc24486c28bb30f3455045d780260f8c22b89388bab161c65045d380d63eba2e8d3150341030e2ed80c2883f176c20f45cf8c4e4402171c51d05c5173612483808b9317a42fb45c3a57607a22dac62b222916c634b8b38871f0e3c09e45af871e044a2d5c25715ad16a612489368b47462485784472309167e242884082af156c0ab4419840a3bca052c02d0a56101422384190bc20294271436d86da2f622cac4c9190d028e00b80a2812f0e1c04b834483e707cc027458380d2028a1b5c38b0d7d02f626484d3017903c627f894101e20f82054c0170151020632c80810af20dac33d45698cb22ce211ac4990469153633d867706d70dac0d145478a8e09ec13b91ae8a8f3f3413a8fd4889b125c22641a98a4e00940d481128a1315742ab84e289df18043018508896b161437e440389f607040db84b909cd00de1b4803709aa100a24bc4f708360f82226c497030a11340e0849d0969125e24b84e309de10642a384e689df187c2778408822b04540a145498e16111a0d8c0dd01be009457481b08a8f13dc0e045419fea3fec39f8ff88a6f170c633453580020fe228dc5550149125e28d85230a3a119424b83f306d20f8228dc5230a3a1194226861f0a36106427788fe8a37148c28e846506d20704372444d830a070422644f3884201b40e081b710e6113a152c015054908a63d082af06720cf4114822c885316dc359405b8026007421480fb00b513be00083e288fb06dc27d847c89d718343098509098b106498e83e10002131226fc3291099131626288fe89b7119427d89510c220f8a268c41d1161130e13a83a0817f005c05f446b8fc21e2c92a446588d61192260c62f08b905663dc8cf902b112fe317869710a10e7632c817508da06141ce8579089a000c1f98a508973176c2f1844c896f01b446044b58dfa06da023c4750852011a258c87d01e108e611c80b8895f00b4459878905c5128612b880c892b13fc002449389f6161c272448f8ae2120c243c47509c1120e0db81d10a4e139a240c7e9009a0d9e1b3879a88f318dc271818109cd0e0e3178d5d07061022238c635063214a40c084e2886f4af4662442389b2053a20bc627202d07062c581c087ff042483543eb88e2119c0db43e5a0d60f06084913e877f3b5c0848eb68773043489f43a185ce0e8444043a585ce24341d0cba70d910e6e0888bf6872f470c0859056872b042c2e6414f8216053c08790048723213c0d04383884606da1c0c275247a4a7a1bfc38d070a2fca137c2ff04dd0df6036846d129615e498d875311c614221bcc0e70c2d0dce16c8d8b161e0b144af86f119550dbe1b086b886af4c746cd83e286ab0cf40d0428784fe0a1c020861d15ad09f613e833903410cb62af84e2830300bc0c04317867201ac3f681a0842b) (ReplayFast.packedGroup 6 0x1364111814e8bf71b5420e8236874313fc2588a99084e250427285b7083d0a5e092824d0d5e1b2c2fd83a1007e17b431c86c3020e0a5a36dc629226917ee1e486250fe217ec81386e90db51b7646e82c68db71aec368c107214917ee27f89631282176c2fd46cb8daa1074022823707411abe887803f0d5e18e488346af808a442c357911081830b0c06082c68d87408c81486af203d0a5e85090a70d5e4272126c24d052e2fda35fc10f213d179e91c81cb191d0a5e1268297024a18ac313810f2226426437486ba87fb043c84c424d852e0494126913f221216748959141007e1abc89d83fd0a6909362f3824c8d77058418188dc849b0a5c092862b04991abe13a86af09121f6c40e843d045e15ac19784e705da0b1a1fec52902de0c62126d10f220e00fc888827507fa442c244824d0fb620741178beb065e0f4c16382e10f4d0ff629484e702de2a0214bc3fd007e0a5c353912a852f195c394913b052e45021fec62b07f91abe13a848904990ff601f83fd0d4e441a1fec3fd22160a5c88845ed8a5a17b22a9c7a710120b842a942978cae09d4244824d0fb62074117929f087210f4197824708ae15ac98685510d320a5a137c26f227d1a9e204804c849b205451b4125849a049434ad1210c23042c80e4125849a4414092845d0c224474153803f09fe13944a0856b0a1a49ac891461182920a9e3149124849b0a9c1269115024a184434a869fa2c6042c8164695807e12c44b18941083a15ac286915124d645a2268c629021640aa19dc45702b50936092803f054e0cec12684d10cef042c8179023012a40a2268c6d509a2042c75544d1883a042c10283c9031a2404814901f00ba3c6a126c33b054e093409244b189fe22c44a083e10bb6311a126c03f0cee1344258824d07411936348864c849b4bd41e4818d049a1a54009842d02b615c43328651129a193234ac6291db51a0e314914e849b08143149135229e09348b344b189a219dc01f83c90c4a12c48a586951dae10b40ad86830cca2a9234ac2050d070634898915f049b1cfc13a8c8f09120932258c03f09fe258c4a088950ad6176c286896b0b3221cc2db83e10d6619142588ed324d63b62258c3bd09fe22544a0851f12c6176c2cc85b7199e0574259820509fe258c4a085db0b3216dc35c895d05ae21cc1f0860d0a1a128c00b889511560f2401f818d096219fc19a8345048e0aac6b282c7126e06c41708fb50f7a170a268c4d1092f14fc1d08037a5ea10743328697092e00dc1f044d1883a1b541e481491dae0814480915f1e9601740c69130829310741de84ff09a222cc0a483e08cef459481786770d0618a48b74683a2a600fc4b189410ad61434935916a8cef17bc08390aa8677112c19d453f93ee4a8429f894c812b122404a46398792063219dd10f054e049488b803f20360f240c69111220e0cec17085e1221617bc08390988c2f00fc27f894112c614342b585db0b3221cc1f0841d221649ac88846118c5245b2200c205091209d42888440874318a48b0433589fe44b4899833189ca138c187c56b0a1a49aa153c7f1024b00fc09282a72212446c1d084d9053a451c8a2830f22760c7604a848922810c3e3149143228e15ec8a283cb031a4504895873f04ea062c0c3833506623ecc014832f17720b14187831d05ae2fd420083e703da26546538b7f040605a21d0c2a7228a446c092803f227e0e8489d911b227e0f3c8a291470c4a196c89591410b6b09d42f0848909db0b844208bb9258621621d0d1470bde427c1d0856b09ce1434394865b22564504261c73f09850e862f7909f228e00fc394865b2256450439f82750a660e847d9850d0052135499b42a78b6a18ac09282a709b20a7401f9105222e31a42768609a216181604a8489222113b61e586250cb62a0488391172222301413a853303163ebc1978029058e0b1480d830f063a0b5c2768bf507ce32540f686af0c9d0a9e15385b48bff13944b584e28bfb1d7442042a7854e179e31585e68bd3019c3a045e7a21e16761e7818c854f00fc092859d054e09bc31582e1222e441c2f3910b2222178613a85e08bcf17bc2f2d099020e406a2cec2a7007e18ac8879117220e0cee8888c0504ea0cec2ce90990bde442c2f0c1eb0912177e43087c88b3b09d444087c90aa70b1c9268812867709d41739099058e17bc197910b03160ae64ac85dc824b0ae419d9109024a14d219dc62b06751026183800b260d0cee54081258cae1174002872f032a0e14590833b03421a6455a8677024a09a43a6865085c700a417184088a5f4414315911a85730ae4225862b2606013416182c7067e14bc29ac629228514be32b800505a625743578699156a244c134930a8897042c80d42b98572117489f42b98c560ae2184c40d16010ae622e910e854f18ac882426f8c56443a12ac13b04aa0502125c02b04dd07fe31a8309049608340b08217057103d631a86d70db603d43d9824b03fe2454153853485ef1ba431a802f1222112c58584f10a5e085c17b829901ed118e4b6880a88b7107401786370792104431288b70a0214fc33283e0889700bc45989110bc6107431b89f70ca613243418299071711ec1f042f78c6a0bdc0d087d718190e0618088fc862f14443e942bd92ba0b1215dc15b085a18b43398650850f128450e82570c92)) (q (ReplayFast.packedGroup 6 0x4b24446418784f60ae40c3411b80d6044c08d82c4836718ac314862f229e10a489d403381820d8c8848335047a00fc30b86210c62441488b862d180a18bc885911103663b2c2448033066106ce009842d18e6175c7d7850d04f61cac0c34033a03618c48829111222e18b46028033020e42640d98f3f07be3ebc13d80e704721a3a1efc4f709f6188430f806b24ae06a41ef85b1036d06ce00b806710f2137412d80d30672364c0d9882886c70304317910b222218c4882862d222a0cd411e80c1203600fc24491170c42041c198909906c63b2c2f4801f1e7e11645f58939103a143440a84d509ce210460c826d04f615dc1fb8fae86c71224207889b078a202422c80930bfa3cfa19ac0c1047a18b430f83a306690c3e4a0830f12c50cd6060862d047a0d8c314862b066a450a1d1c3af0e8622ac24043638c5a187c1b184810e850d8e3168363221222ac1d743638c4e444c19ac72f054f0d0c68f804c847b0304317862d0c6200fc11e82a7066a0a7424b8363224e448c88e9121012a44a21b1c62f0c5a0d8c89b917122d245448b1857b091209d421e871b0bce20721b1c62f0746123c1b1867722bd0d8e244827506c614442689164891f44cc898809522710e8e317912d22a60e8c8a5914d0e7e09d42998fb50c5e44b48a9914d04ea062c197862d021e428443c82c7058a3d1c17982fb04921a4c5d4804117e90cd615380c10c621a54060862d054e1a7c01f80c10c3e18c4316862f054e0cd4247852f0a6a153e8af810b205114d613a803f091218a41b1851122c20654197861b045e15ac3ed8905102a229a1b1c27509120d8a297d13109db042c80f448f81820a9c22dc62f22960d060859022866b44148839115221e442c8888511091209d449c92370fc6115c40486910cf64934123929e854f08f4060862f0c5a18c401f834108b60a9c314842922d90a9e01f80c10c6218b4317823d0682116c19a8429054d0cd601f80c10c6218b4317823d0682116c01f862f091e0cd427684290c52459a214c4ff0962258c4a084270c7e10a420f44ed891209d419884ff0c5245bc268c4ed0bc1123e8a6912d0d0613fc2518895002e3b4c0458f4688b744148839117222a442c2da9110868318c4316862f0682116c31484952249116e318862d0c5e0d041ee845b091e18a424a9166891f0cc427f84fb0c5240ac08390a9091e004c00b8edb01163d3a22dc62f066b0cd436d43dd8c5212548a74341a20a441c8859111091209d488a833109fe13dc0a7834103d61ebc3e6850d24de21d4273434189ee13ec27f82e105ce0b0c69d909905be123c24182af07ba1a5c32a423d807e0304317862d0c6208f41a0845b092f445c88a8609221d0d06318862d0c5e0d04315911b228a450489d912b0b6a451a1a0d105220e445c88a8c05221644442f082750bba0b84173850d058e34ec84c80db02860e241a2423d807e0304317862d0c6208f41a0845b8c56446c8a29141227644ac89f848904ea14441b1d237088220240e5884a868308f4137c44b221d08f601f80c1047a0d04315862f0c62446c8a0913b225609bc7d943418c5e18c48829107221644447d7826f886e1b0c407856b12aa48da11ec0c10c5e18b43188621007e08f45a5826f068218ac88d9145228244ac84f8f4505ce17321a0d109222a442c8888f3f2132116428c893884df00fc0608621047a2d2c317863104de18a4315911b228244ec89591431e8a175400285cd049213e41708db109060b0c22b842f0d2e34ba137c0c10c4208f45a5862f0c62187c01f9109220a441c88591111e7e09d424484591b6224e42b982470a1a1a449868ab50ace1ed211ec03f018218bc318823d0c5a18c430f86290c56450c88d914122563b44397820524b60cbc1a0423da2124414883910b22223b2c13a8489081e154c44d4217802600320a7c6c113ce0ca416141258b36153c10c821700d60a1417c81a1067208f41b182c481eb1ba407a40c1829e09bc092830101810c1627f85fe829f14d422d8305029e125c01f84d10d0618a48b7809522cd134601f910b0c0a445a0a7c30509b209bc1e48125029e1892182c125060a14bc48c86292152041c815430588b614d413783c9024a189412583050da2409a182c4ff0609125e8b686292229053e125814e88b7125c22d84d10895116e137849709b2116c09244978a6a09bc29781250d42125a35fc0370a7d1a860a4845a8a6b1fc41374381805e0e02230c48d11710ff60138281122d09be1fe826f024a18ac35f84110a690ff61379109024a2a0420883fc84df09bc2ce845d0d4211848848125060234dc1638d9f0dae1ba429a46a18b3a1a82365c3011a6e0b1c36e833d0dda068413e82170ff11a8622e84610c5604941808d37058e367c36b86e915011846180804c860b24642ff41d78056196c142806b060a31f40eb44618a5e184423086a1024a00fc365913b079e06348a291472256246484f91410a3212245698719101609dc4378fb312c2009c17088fc88c314bc30886cb0b1a1182365c62b0a5d1a86297845d0c2318ac89f452f824a24642f243a18d4210f2111c1b708420b8a092c2230c2214bc11186cb220a049489083a1054d14be111852e8d97088c882862b0fe2446a361c48b0d5f346c21e429792b22002126c0290189088e092824d052e) (q (ReplayFast.packedGroup 6 0x42220afc16b02be29ea05dc48b062247649158273017610a2188c48b062247541a0c273076202ee09a926f017605b421e43118212122c13d83110fb6207421e816d01761e443e48c4520b90c4613d848b249e48e440a88010f9e4a62150c62d06210716084908083270b8494c41858f3a00e205fc6291fdd028e2b5817102da059c38f871d19d60db450d403982220dfa004c03911ae028c0048faf001202fc885800900720b34150859109ce143420d9110817f002401c82cd0542164432e81e1088e0c6484c911505ce27bc2a8832f1821028e01c80bf014600242c884e70a1a042481e841b1f0105a60848f80817f064c0048109206d028e01c80090f06023608490328073002405f842d221d002600488d7001200e405f865d0c5644fc3db9131011a028c7a5408da2be017410280b71dad00260048607017e00e4004862b0cba071489f40098c5600e405f80090cba02342c881691f66258c22a41698b2219740b48f4509ce1394166846d0aaa000c1a041698b221974124818509ce1394166850d0aaa000c0b4914108da0d064a8829f080506160c283dd033711b42264185832644ea046cf4b1f7244fc1248273011a29a48a5916322be17340b484910d8a10dc4db40098c5600e40f080bf030a066c1a08009020e407a0cdc59109ce1394166848f0a3e066a0c9c62f032506160049130817f116c22581850cba125c00b80bf25e9061622d81850895129e50b8fc0830b116c0c2846f82163c6a0c2c185092e02dc237845b02163aac102805d205111be3db845b09d906160c2810b08b63c6a20dc4910fd60ec20c2c10b08b60614113846e830b042c22d8f7f08b6061420d865d14d213b4124810b205a12e4814441b88b6106c2538249030a116c32e83cd01d618ac8a09145097314440b444a788b618ac247449d9a12201222ac6291f79106e3158fb2830b06142114341801242720c2c49708b60d040c280030379061632e818508aa114c24e878908c90616016865d030a16242c781b70a42106c202843f07c21fdc2b085ae892f116c253448f8f6e44aa237c7b7203d116e26c842c888b1244186882b0889031600380c4885b00e46c143b18f9a1f846224039807201a416680390762044432e81090c56028c83543ff85ce14642e143b180720444315865d038a181c1ff43718d2e12b2051c06908de0ec41b8877f018e028a1fbc94f08e6160a174c62b1fa100e63db803884e318ac1744039807209c408888d702123ca2138c03907ee044413888d70212422402e8205016e3ada138c8d70c5209c48eb44298fc21f3413a9235109207aa1fbc0390222235c1efc62b07fd00e60f0800900710ba631491f6846712142e140838c52475a01cc62b022200e4041823305d20cd478a83599d4a022c7fa42e99e1e248c02e8fde846718ac01c8233039b04247c3408382123e1201cc111010600e40e682e902120cd479442e9833204240868eb7059a31fc48384f703363aa20e6c62b02123c8c7588199840a16a20b4c49111264a7a01cc083022218ac01c8109021a05a40cc82cd18fe241c27b900b0337000c29384da83333ba410282e882d33b947ac820506f24712041c3df046600e431581091e46092408482730b5208ac6718203039a1f6c3f087df05c241b492792b7102a1e2c16384910f5a0fc405d80b90d1a0cbc2a1819b0332057c0bd8169010616b41ac43df8c560424119905686c718a48e342e99eb60de48ea42c18c5618a47f041c5802e11bc1d88371038a0f8a138c8e300090026037865d068621fc97382ab05260ea41d58cdd00120b0439782de846711b40ad4039822200e205fc0bf0466005c23783b1038a0dc205fc06904664ab41d8829f04e100e60c9862f06c602fc7b482e900710dfe08490768073483c3db91cb049200e477a820517d100e60ad803885d30d8c1bf40bf86c602fc174437f8c5611b48f040bf817e00e21b1c1930b2219742a8862f0c5a33f4482831d066b164427384e50aaa19741e3800308da12e426d431d8c5618a48f243138c5248a2174c629242108f600f82e884730bcc161418784f614ca028c013094500ce060803f0c6218b4317823d0066061c02891272246447401f9121012a44a41a18629032a4492028c0c10c5a00cc11e803f0c6218bc0c3823900a2030431680330d3d0ae6286831c80a3153c318862d0c5e061c22d862b057219dc30f818722ca01447dc873f0c524584189850d0a320c748524051891209ec420809310ae20243e4926f00a226d410280131dad0c76035831d06fe0bcc08982c515ae09160208244863b0094163814105860c9c08943138c3e48dc2ee880b04da09ec4378fb90d9201ac17087ed048a0cf4183c95d05850ae68a3831d227d08e6317862d04720d0c3148307057206548b64307832a459a15cc343009a0b84183806b032a45847de8511062508e61a18629032a453a0c3d105222a443c8859111092e144491b880f257a013417083072532174a019c0c1066a00cc0c386310c5218ac8928429223506ce13d8840830f00cc19a823d018200fc0d98239036618a401f862d0852459c8b6916f0e7e061c7de806b22ce40ac3108331020e42a492b801307bd08e63158629228e450c316914522821cfc30f81871f66046c16986f105860b1435a82f3065e1c8484f870315a6) (ReplayFast.packedGroup 6 0x10842d885898b1218ac2dad0e5020e41c22d8c4330b1a18bc1e5818d0b6218ac2da85b9217603cc85745b984f6220408387c92066410c04986628b6b40f408390b48b63165c2d8810721ce03cc86745b1a0e603cc82b428388660f2c3178037031a16c42fa82830c4e465c8cd80f3230516c63158629240a480c8e380f323f90a0e8d291a901e6463201bc037050516be08480328a3b147431584808a3b42dc31390b0894f0b0425343838c16180c28e838286cf0434019429b85e20be414d83670341169610781270341164e079906088871b4c38f431b84ee3142052c5a509ee029408a426584ca466a0fdc4e90885038621980e1098216ac070862f0bde023c1e581fa84330864804810921350866083810d203907ee0fd8107219a3e6c865818d218e03cc85e41fb9f06414c82a818d209e4114079c0f304ee14343958532811f18bc1e58213011e00bc2c981fb0636208c07f88310c4a08643278b9305aa0f9a2d5c0450b1f208c317839f07b114fe22c821081c31304070451b87aa146a01bc62f006d100e27b840282df18b40b743818c6e0e02262c6310d950c7e18f85d0897f11b42b4408188da02020f7c2ad03dd12ae30085b488f3196c08d42f785ee17ea141c62f0a7d09f6141827c86d313dc1b4428f8cb20a3a14dd30f053511c6316859c88b7196c2d5407b88da01ea006c3cf0019060631b8180842b198410a41b98b72319a023c1c9008d03460dc80d08447147411144218c5e0ef42624407821a24ea132c6292409052600d800c81c30384022843308f1038607081490c5e0f3c132818d22e5099607081490c5e0f3c315818d23590526219858d0c5e0f3c238845b029200cc086818d215d052621980330c5e0434219858d079e18ac0c690ce81c3099407084330b1a259c85640f3891a163c424894281c310cc2c68265006603cc26a80e1084103ce219858d0c5e1474294862b080e052436a841d029e03cc157865288f318bc0a486be884318ac203c10d217d0fce3158bee84cb101c23c83f30c6e00bc47e82f905e2148c2388919086612ac1328c850992347427285b1097d101e31b802f11fa0be4178847108f2148c28e8407084206dc43985b50a46147421081b7005e18dc11385bb13ce191432584fd0b5e1ae22ddc5bb0c921a643d845bb8cfe193c5278269196d16d62db83f509c916c658586510d561744527867e8b5f07ec020867e8b5b3e7c2cdc1071f0d165e5e5906c8b1f258463686628b1342e42c3c1072081160e13b853288b700bc31b845a84331b044f382190c1d15ce3318aeb1141131642a88b309fe148c26284aa88b72444459852304ca321425584c901e214fa051d2990146116a24dc49b11fd016e02d81b68ac318a483742238c5e148c111455384ea122422045218c52436224bc4850881074e205842503a511ae75b81071d8d113624482750f5d0f7e2dd8506830b042c83441718216043c80540bb821e436a03bc6291e59011e05d84db00ee0f7c0b88009006602ec02381850a9e042424a842d8c524242188c6291ef50616023810920be0cc427f8184808f0434084901120b6420c43c8f2700ba08140238eb480ef0f7c0b880090982148401980bb021a04248079079089a21e403b8f2501163aca03bc15b08ae004c25183c91696130413a810d062201dc0238f3680ef0924235807686231304314907a82e30f7c2908009006610b40849081062241748448109091210a4937843d02e2496c1028eb68623056c82e845721120c445f5442d8a42002401981090f3a41da1efc0bb09b618ac1ef842d001200cc084849720da415c2a7c48908524b249378ada8613080418443df801200cc29083de8a6b0434084900c885b1e74004842d006514be084906683a7126c31782e30a52074c2c385bd0cae04b638a812d0e39085e1e4801d042d00d6315803486c718ac1b145138a22144c8724521801213b6088803289b701ac1d744938c5641aa226d05920ba163480543a38d2224a2176cd53025a241205dc009017600ca0b2c62d05d902ee0b280bb0212124a05dc62b089a0e8c0b280bb02123e3c1878f86892718a47c840478026011c249839309ee120a226c165001204247c543a38176059426081091f110db6314862b23dd0a9e1b6815e82cb02ec1d181650212122c1a0862b08ba18b41539057092a0616314906082cb002405d83a30212043480885ed07d20614841849102c90e8e05d84c107450f6629483190ff6138c309870b18110e8e1d1810d0212403a1d1c00901760f642c6842d074604242f6907c874702ec35e8109089a197c1d1442d821210b2268c10d02124042240c62921c50dfe286894082cb0ebc03383430e8606d432f8085090206240afc15f144205945814185830a0dfa25cc10920ad125e0849068830b416c13981b507d20784042804f2106061424886cd0a1a2b84271816b0b2e2f02247d29908b74bac63a44558cbe29a41d1444da0b241e4246834087b304241ec42a78e86197c153872f090110b6315906687bb043486e43d9a0ea16341bfc10d20210c46937842885db1ba41ec82ed0dad061620d90828177044405d81091f1902ee05d8185001204440e2848b02120d0431686a720b902ee0c280090222071424583e90176197c1d78343009a019c0518109010a28341b6815f0f1e))))) (q (q (q (ReplayFast.packedGroup 6 0x203c41289b48323064428686a88b5b12046c1803287430cdc1d045ab8c6224622d2d2ed0171168e21583e08b2714444b0458f8e7a20da2c6c27503d51206240826e8b13360c887426f9b0609ba2b0c6e911b90cce31686bb041a058437686e90665152628c84c289e7144460187188903120426fc65913e1082e248820a8903266c2408335093613cc2a383dd0d7a1b3408490431f020cdc285806d0ad6139c4b183b709be0e922a3c4910416148e084904289e70cd4882911709823ebc036865908da03c404092f5096e18ec20183e0898310dc42c81b2893740cc0849106836712440d94481837217b40ab85e487bb0424818416982d23eba1c1d0430212445a1b9c49110bd0d962488d6881e311b445584b501e1038607082c685eb13e416986f30d6d0a0e084803e8447047433e41b9a082042488a413da3560cdc88a40f181e227e2064c65900da08d41f58450815701b432c83c70b0a30bc23982350a3e156c2598141027a0bcc064826901564cc40dc83650589055e0868109200d046617a8118818b000c062414b8c5646ca011c54900450116313862b233d008e01180291036055c1ee802300520114317881104460e0c394814b06e616d414185ce87bb1624022c3dd03a201140f08023005218bc408822306e6101e20386272152042480b44078c4e041c086902a87bb0744011802907960114317838310221894111814b06e6269c08389ac86e713f41b943a58e7e09d492d822f04021f6c327881506831a4434542e387ba43720e8c3410935066e0e88550829720c41098b1f029603fc360864f0512068416a8b9282ab20c417c85a4808b1ddc022411985a60b0a022c04502aa18ac17185af200d011608c84c1008a008c014862f102214341d2819b080e0814240849ba01a042484f43a5a30647248678ee5040a0e9439f91c489030b9c48685970f9621bc083896120e5101e76281071d61046608c848102aa101c019448197de046601180290c5e2044111860d095623f417c8119063e1204313862b0a3a041c81f448195ea0da624081070ac10c7e27e82d70d71074e08390ce823318bc01488fd05e20c7c0d082811269015e014828103de24d2022c02312a601140aa8727081614340e9848500ae04640cd82e321663ccc85d90b508b21cfc13a881908710b8e317810d0181066e8cb919b098642c208cd1831ea6461c857918b231e1164173843910e2258202bc7270046102c24281d30a1a10944a9862b02aa015c08c82490336437487090e704ea086e351803283370b9c43181070161046679a8f6509863d8202bc62f0c5647148e490cf0e7e0b9c1d28961040221ac32880930d221a22022c02312a60554393840b084a14340e98485008a066c5f780570c5645e202bc62f08b210e440e8815271618ac8c0917d00861cfc36f864d0d110116212840b0e4e18bc011802911fa086c08c80570089066e7a8862b1ea9036630c80d882af008c014862f011e107442a836907c211ec1714155804600a41c1862f093e03a4573852309e5051e53e85c9266d032e39f8c3e8147170433c408f8052126a022c0cb00c100de08490148047111c01b83cb004618bc0c640238146055402284c10046023c2c7858d1d463e8c7c5814702ae3fc47f98fed0a56013c39f854713b9055601b87770336011431780a302aa17bc86e90d310ee0b6431390f882ab0114047804f014613040cd802307ba163c295815510ee0b6408389ca82ab047c8e991cf1dce474482d827b05ce1cfc0a38bbf02aa27721eec10720d1066e022808f0c5e028c0cd85ef2185066e022808f0146041c825404587ba066c1ee8037808a00da210d0b3020e40e201bc421006d158e08691168a9318bc2f743dd888e0f72295ca7d1a8617da1eec58d014600cc1ee8529821a42ca1eec0a3006618ac1ee44478cb21ca21ecc5630c9d0c668598047218503861618d3b01af0b7c1d58344814b139c2f584e28147028c21985ab0982028c21980d7014a0c641cf82d90022111c16240d781ae038405183d9086614ac2948f9e8a573e9c7d58fad0e7e07843138fa9161e0b6453582c51e160e1422c869306160eec1578b210526310412b867512362f4a1ecc0a3086616ac06b80e1014610cc1ec85298032128c01b43d983c2047c2948b0f05b20b141c283d88a53041c7c886271f0d123e3e687e11085035e26080d6880b402c084909c81af028c21985ab0146038406b839f05b200441628405088f111c09188cc880b2c3c16c82c5070a07841ecc30b055e2c84620866b0e51035e219803701c210cc18c80d70682439487390e1030e160484f4341820e043481041d58cb6075218cc52b005a138c3da87bf0aba152420240d781ae173c1e5862721fe440c079862f031a436206bc0d70507189c083909481af0f2c3138107212e4244317818d0b250296016852b0032035c27380a50725075612b8ce481470384141804701460c640ea8f9881470384141831907b20c6414181b508660384019804709b20fa42468341014642bc2d192b50ad60b8424740a38cbe01341a183af05c2019c05143d9808e075485a431988660d9a141c283063218cc219804507b214a40b74283850610cc2c685ad0b733e642d8c1071f0116b6219858d050618ac2d884210b5916c601b84a685070a0c07084330b1a) (ReplayFast.packedGroup 6 0x1a94343868518c90a5e16e86b884f72f1c2724045808a09bc0f7c023030340dc084910a82ef07bc1ba40e982ee060202bc5150985012601788fb0c6e2bf4074849f00da2cdc47e855705fe04dc29c80570a0a176c024844e83df0aac0ebccd5052506e6197895a83274ca498d402d805a06061ce885482eb0e742bc818102e904864cd804584de00841f4804509b60ebc1a187b70e8606d4019808500ce0a5c09081ef0f6e075c0868318824309bc010804509b61edc14b83af00ce0fa4042804d006606d43a183430cbe17b4153879a808b011421981210371055e28c845c82430fa4022843302ae0214244812104de17b429581b50066148c044881d249e48e440a827b11360bc43b081090a1a0edc699814903263e021dbce9d1dba06cc76f42f18d520a16286876084f70224410888b0b0212248cc873f12b605ac5914157808a10cc0dc802100d60114244843304de0f3c2f6925702ae00cc044881d102a1d8419881090a1a41042738841183209b448741578866148c01940458b9200842b6826f004208542b587a1065e011413d8156808b09bc010804504f60e8409085ed070608542b587a1065e0bc431383b7094e469c142917e876f08543d0833d0b16198423181a104a61a6417ac67b068e0faa178d1991f8245d4142c70503650116090828523261084010804508f20b7e1d58462850b00842b6827b05090ae610a858b0b0a032417a8478850b09bc0108285042a15ac3d0832f02af055c84c9115220a445c28c82e712b634444b0428584de0084090828504de00840908109206a0edc5164285a212189c1db911284f709bc0108217879e19b20f7c331194a057a090c26f0042115409041d78f6e0d0c40b85288243075c13781ef086604840198149021a04247c09043200e09ec2c085ed0a664102090c3e903ae07bc2198085091209bc01081ad098a14ac19887d9042e410c80390410e7e14644ff812108b9085e21985ae83df075c137802107d2085c0f79038842f075c2d7802104de0fa40f7c06f093506b63cf82ff058e34ec0d686a91802315428f82df00a205720ebc02104de075c14284712081075e01081d7042e122414290432062033c80381ef0ec2196c15c4285821207ba10bc1ef04de00840848481207107be1378021090200ca0ebc02100d6085c0eb81ef05e211e20f7c027050a01ac0fb82af03de4c7a1e9c3d317d5138620784c188b20f12234c469096d12a61e7814c88ef11dc270449b81e20f721dbc06f079e06341db85850b160d1c064448180de15e42d3846d0b0a032427b85a288c70eec1798306816b198412d847301a602d4053416583d605942c787c888bb118c91b4443898e0182165cbfd0951033e28c82e708c6033a0f8c6310df5075e165828503ae044c5eb832503e10f764fc85a7074b020405e84ac8743198403783a9076a0a4c63e4297891212447e14153886e1abc40782968043266c010849a8133142427c81530a3e02621a3c4f90f090bb60b6816b054505f6318845c804300840be84330373055c019417d84de00842a785ab029105a632b84e709ca0bb409685bd0ffd021e39f8581074100860438021084104f628c8718804309bc1e781b90042002432e859118fe14341d286151f7d00860dc8087027a05a42dc817d021a008428c85d92229008613b849108361c648828021222905f613b849102d2426419b854b021234fa09ec08703721204137817d027a19742c88c7f0a1a0d1c2d883a5861a0cbc22182c6868f3b0c84c8f99081e124413b830d02d622b209ec00702d20d1c09e85b1092209dc0868ecb081e04ac456413d8b62124413b830d0836043438c813d11f644120bec2cd02d205f41a385b1092209dc0868ecb081e226c456880f025610dc1869105065e363a1a3cec321323e642488a411106226a0bec17d02d106e613780870bb206e211ac02711f506e646b816900da05f60be8587079e15240868993220905f684c90b911e215ac2858dc1215905a62b190ba829b01b492b40878b9209bc04385ed036a05341c185ab02d105362f6865d0b22241c63f8547025a0bfc3cf8c010d620d1a055c2ff0d520b1c28685d0810f021c137806d11ae17b405581b907061cfc0a48275029a0cbc1178a790fb615ac9c584e7076e14341d286df0d8d053613a873f058e0b14170858d0f921f2c926809310de4a7c34586c9048e1a4428686590cf23464271414987ba4412070c56b11e102ae03688d7003e246417f879f076e0b1c0be814d01c20b4c4ae8585046a18745748d26810f172413780870bda02ac0a484c10a8f002432e859118fe15447df850d19fa260418644c184de021c2f680ab02920e0c0b4c1b90a8e13040b44547a20a151c7df414980560bfc0da86a9180204ec28f815c815700940558025079e01b40a44481810e40d408491088043008447d444b8222112a175c57b0c3502363738718810f021c24089990065021e2408087011a00ca043c5ad090200cc2e9854f07ba021c17545d3890217222e8c32f0619173e29684e685d716b424080330b92153c1ee803306620c3c0ab879f00560bfc6bc82c71a76050419782df0a1a0abc91b8bd7101209b417545c98066042481c45c3891210f440e92390c3621242c645c191f61e4c69b863506020ef436e832986520b7a2ddc4370b6b)) (q (ReplayFast.packedGroup 6 0xd418082c711f61e4c31a8d37005607fc46e81290dd2129a01ac035005602ac31582c108223e7a055c02b006a18ac2cd4035817e07fc09580ab006a00ac2d580331f563e9c7d184c31f5902fe055802b005e008c06240ab806a00ac017812b03fe03d408f8033015602fc31490032002130c7fe412b825600ba01ac13d005600d42d58f9c827b00ac01a81071f0904ae19a80bc8157008c1824037989e139a015c13d025600bc015876d0f2634dc47d8635060205d4163850d065e00dc186817d0dba04a43a44037805e00ac0ba850d06021e4c31a88fb1a6e1db409e812b0bb200cc01b86dd025202ac26290d6815718ac86e876121cd00de3088404805700bc0da813d025600ac0d68033006e02ac2d590f70c5243fc31582ef21c102ae055862b004605e431483052206082c8804037825606b4019802b005e04f40b585ab006d05ae9878cfd032218ac31481f702d643741bf90f8835b00ac017813d025605f40d685ab0371086e8a08217821241b20dcc0bd0e9106b60da80ab0c5606b405e909e835b02f40bcd0e704164392015c02f027a00ac2d583cf0cda435a015c62b005e04ac09e802b02f216ac86990cf061e14820bcc217005d00ae315813d005e06d4015850d0d5205f40f880bd219d00ae017817d0c5604f40178179017a438401591c482f304f4095802f133a20244448179035a16ac86741ad805608543d090e521ce15ac0dc4179817a00ba0bac301058e139c0bc8c30827b0d9c278802e817b008c0788659093611b4001931b0ad202f4201412b8c5600bc0ff80f5025604f42e080230b5643c209ec02302e904ae07a802f004604ac2d590ec825703d40178023025604f4219802f006612340ff86bd0a5603d40118085035a43cc39f8581191625ac314894121dd07fe0be802e83ef0bb424682770636152c2b5832f1ab505d68f3876d21b504f607a802f004637042d590e8825716ac86d4129877a0ca207ac02f0046020e0868107204500be315802e8057198401582ff0f421e7c12a8083064a07da041c2ff005601bc62b8255047607da017c02f0106118c7ee8dc107d2021407a81ff0772437a07ad1eb23ea47e409491fb0e7e04ac07a90de825710441384129a3ea0ee486f82ff032201348e1410182163e1a041c175005e0fa401a84df010a16f40418feb020207fc7d281071f1904067fd8ff50a823fe413e80f589120fa408f85190a761174641812902022c6a041c5bd07d2020c180813d025603d4189412b860207fc2488277025643d410d90fc825709dc24882c7065e04aa09ec30107d218a407a91d6810716f4041813d1756099209ec49104ee04f4917821b243d04f609e82770c520a8c20890f521fa151c2b9885704924b249378f3b002e26d2151c277092248b410d921c827b09dc09e8107211904f6248813d0841020e1518082832309dc2488817065e152c0c8830c8547041c82e427d9f4a18a42088ff684cb43ec31484112451020e86a8411010504ae186812b0a95095617f802b04fa0c9c12a417589be13b201ac6310c7100be01a802f1fce043c062cfa10c5210447f4402f806a00bc7ee82c10822043c7cf402f8702031401740358b9200d46e0826502ea484c90792092396155c13b821a82eb00d42e482651b820db40ff830102ea2e64163832f05ba15ec08782a321a10db601a85c904ca370424f862906da48542088b9886db0db42bd810f18ea207440a8415082247343319216882b43c42c190d086db482c20882dd821e43a2132cdc1006a1724042863104ca18e48f142658cda0f248ef829d082a11820bac10f21e500d61c084470b9200bc0ba803523f647d48f591f9238631bc2c140358b92111c017817505ba043c1b682650af613ac8708411006913ae2c18533219e09b43b4426584ca1044873436da1ba10441b642dd821641c20bac6370dfd00be01788b3083a244427585e3190a0b742088538818b03140ba45c98c6224642de879d017647822dec6310fe116e67c780951f25161e2c390868b6303ac8ec45ad8922122c911416b84ee124418683f102d64bba1b8c3710cf5168e248889a8b1f18ac836458d891624ca2c3c373210515fe809810d204d158e00b84a289d700bc31b8023122222cc2758b16808b011481e4557917a3f9a2a7c629202d151e24488408a5315ac4ad452387c21acc33489f089e3196423ec3cf25f50c662b8847c8537421408390f8807300e432b802711f618c418c829b11f9026e04d9184828f04248b041258c523cf207bc869004e0c6427880f7034100e601c80878c620492024c10f203100e601380390c6e148c47d8049028e14a4847905d211242348408033053a021a294c039009216ba043c581066e1cfc0438a79090a1a141368b37194e192449a4523807201242764515821e40420e2c62b20e500e66e081c5007114160859058807300e401945018216043c807449f8c524864087841121e5071611a8dc108c600cc0e2810920b907166e084630066071424f850102124232280c4c302124222261c489010d127e084908e88c737042764455822200fa227c11101811086083908e80b303e4007805887fb121406e43eb821241821ecc52f22750ede01c914a873b15fc19b8a78863318c41fe42f187b2194216ec50107c10a9e1538bcd17a21a0435242a784da) (q (ReplayFast.packedGroup 6 0x5201bc3cf0b22197463f803701d604ac0964015807602fc5d7801115b20b44084810d201a00540fb40bf8c4e00ec0088ad905aa0b44032810920e6043480685ed03ee41c4295816720d900ee0038023007602fc0998f43225a44ac767840f0c4e44d41cf82dd007e13048994133817e008c0b680bf0076001c09984b9028a103c0c4810920c2417c1cf84c105ba416a0c4c1091e4104ce11d80bf804604cc05f8189229e2c3c16c82e1058a0cbc920914c8313008c313913a817f04cc01d817903122ebc0f2840f04be02fc1cf82d905ba0b1401f833f0982062c814810703420b7c85340bf881e459c13a84c1017e00fc46b8fbc84bf001c7a78bff1e99079676d8bff1db1062601d81330c4e05e68109141020e427c2f681690ad616442e1803e8267008c0998179021241ec16c86cd20f105e608a8133807605e409981890212097c08681e484bf103c00381c908521b345ff92c91e3a1f4c260850d18fe42120f2cbaf2122405400a82df0342062e10f825f188106260848ebb05b21b3475c41798c4e04ce01d810920da043480685ed02d215ac2c885c320d100ee0038023007604cc7a1912d22563b3c4e4840f000e2c3c16c818905c20b141c2834506ba0d841a482970d6a0804274864b03d201e43e680e526c624ac1eb41338076008c099816d82124162099c03b026612e40a2840f02da000c00381e102f20424790906109822c3c16c905b058a23dc1c28345012e0dac1ae836106920a5c35a820109fa13e4323864b06f206dc15384991f0905e601d810920bd05160848eae8267189c25c803b804600ec099913b0c4e453c58782d9058a0cbc1c2834506ba0d241008178826700ec08a81330046042436682d920f504ce011810920f1045631380e1804614ba01dc16d01c209ec313803b22de2ffc08a403b82da038413d8627022a2ffc815810702da038413d8627000e0004185811504ea103c00181e11e9e42a405f84c10bda3ef401f852b22da196447b873f078e15ac2c2818b01920cbc284855b058a04cc5e884b300762e8208ac1e1022a0c4c0f2902a822b0004185840f0006459c58782d905c20bec162832f068a0d741b08349052e080427c81e9028a0e6403c87cd0fb6143407292c9045e045444d826d07fa06d2189c1e103ca041c854430b9db62c3c16c82c5065e0e141a2835d0692080492d8ed884f7038413d9143161e0b64162832f070a0d141ae83490402496c10d427b81c2451c810816d0d3a041c84f85ed228a450413a873f04f6029401f850d0bb909ee0018659078e15ac0c5832f17720b1409982f305f60b544c28ba084bb029457c803e81c305b4001825d0c4e04240f0810d04f617b400380e1161e0b6417082fb058a1b341a2835d06c20d2468586b5040213a432381e90f9a4d8c75c840f07ae115c33f40e19e5a425c75d9095081e4244260850b01c2421213dd01703cb2c3c16c82c5070a0d141d9836103ca0c2a12ec16d000614d40849073066e086c2f680b120e229e4261856b11e241a20b6c39f02da0974133c847226909761f5823b8c4e12e20b6c39f004609740b6825500460e7c313819d821241ea0b6c25d033a0e7c003816d0c4e3b6c7a7916704ea08ec05f803f09523ef20b6c25d033a17b40d582d500ca0b441cf81090c4e425c84a81f7212214ac0b3cae90a161cfc0b3816d145d097601183d9033a09748a391410bda09d40ff914510b206cc2a38fb3027a00fa12ec1ab033a0424839833705aa0194168821b0bda14ac05881ff24b641c4447820112b61cfc0ed8167151215f4532419d873e101c0e8416b8c4e40aa063c03100e2003200ac2fb067e0b1a003c0070046031a003ca87000e2ebc0b5801503560b4412e416b800e0f3c0778015073e2d6419f82c705c20bec0a9856b033a099c98182010c7a07a498687cd08ae49bc21d84d1007d001e00a81ab05aa0b4412e801503560b541e780ef073e001c07582fd058e05ac05286eb0a4a067413383210c8e19fc0958d4e80cb35fc13d400795d20eb400a81ab05a203bc1cf8065014a0c3417d85270a3e057409d8007002a099c19088290a06117a032c015079e03bc1cf806524ae0c360a9802312d60292182d06d0c4e42420a9c4e50f82054a177c06524ad078e01191e720ce17b40f141df8cb211b40ef42ed8032128a16ec00305990a962b383de854714b40b741fb88b22cb40fd83d682df05bc273427d8cb20f3c07541f3881e07ca03fc25700fd099619b85810fb9031e13282a5185e031c27a427784e62bda137c48f259249bc56f40bf892202fa132cc2f09ea34144a7425b84ea122438d42558c4e453a11dc489091e4b2493783d307d9039e0738273091e12343cc420b84ea29320ffc773257a210a0fbc263072107ce073849d0fa907be1028378830306049758c8e83730b0c65582c4835b123c24492c924de201a0c8c2fb04c506062bd923282f3496c8a64175802e0c620b5c61f03e5054e0118cac829b1ce418f40598cae2a0a00ec01d00b104f61e6814c825718342554129a2f600e601c802a815300d413740678cb6005c033847f09ba096c98d80a90cfa16fc1af851681eb122c062c57b0d5d02fe44d80e70b4902ae2458152806b008c017402b806a02ac01581ee815700ac090403580561624015844a805f04840c0402b805e) (ReplayFast.packedGroup 6 0x1ca48e5407582d603bc0a380b100ea2c3c17085d90216419482f8eaf20c60c5c4bc859280eb05ac0a382d90ed602c400380ef0cb20f3482e91db1dd23d6c20785d90b62475439f810721aa2c3c16282df05f60b841318693188208043b3936100f214dc5ce8075152d05ae0588007028e05fc1cb4147828e03bc058800702d6042c830862720ad05ae07481788163062c0588189161e0b64162832f05c2490405f40b18312062c058811102d64082058c0ef01d2066c00c818b033a062c0cd8019031203bc2ec816d20e202c4836839d2041067684b862720e5066e0778189033617640c5819d027a0c140ff880f022205ac833907106e63e1a0cec10f082e40320cdc0ef000e05e20c9c19307c5062e085818981de051c16c83cd161e0b141c2834506ba0d841a486b50c8208720a3c189000e051c504418981de001c0c4818b01d241aa0c5c00701d20f020c4c0ef000e06240bc906a8313001c07783c102f3196400c846d090e0df498d84ef0dc610d20afcb0f05b20b141c2835d068903be0778a6b01de0b640528007161e0b141c2834506ba0d841a482970d6a0a94323867e81df03bc0af8171821605b63138167822240aa0afc0ef014a0e6a0a9c1112041051e3138007028d051600383e481df03bc0038147211503be3138007014a0f92073c2d104420772052c019073e029407780e7003206f40b840a581de039c052850481df039c00380a5020a472a073c019073e03bc07380a5003206f408581338222408a098c10b0a290416317810481df04c407741058032093408241318032001c126862f020b1074496897306ae13bc6428c0881df029428080e781de001c052801901ce482408281bd21e9041600381072101039e07380a5000e006408281bd20ed0416052800701ce00640de81092295039e0528139000e0064082813120ee3ca4073824d1f19039e003801901ce4222098c007022b041c08490a4820b001c23540e19d520bbc74d40a5800e02941ca80c7a0ba042489840a5814a115400380a505064202052c019035a029408580bf822240a2052c019035a001c8448019000e06b404bc10922bd01c607991e280773aec0838ec8806f424408390fe802b053c426832c800f0054003800d8cae00640d582d105aa0e4c27b8487033607da003c01500320e4c1cf800700320f3c32c84bf14a218ec3124007802a001c00c81ab073e0f3c12b865b031a287431e8ba0800f001c00a81e1027200640d582d105aa0e4c27b84fb0046121c0fb81b7075a2ba40828037001a0b1c1c682fb01be031a006c023057e025c06f8071001a00c42938c3a806f00641c984fb0412135200ac03b004600dc89d80150c4e453c16c8065858a049c19e806503420abc0984065849e087c620403b802a013400a8065006e005407080a5007e1e8410a82290cc215b4093832f026215ac8b79167034600ec8b640a581c200540528007006e045405f87cd25924d8c9378133081e226c3e984890a1a07ec7a641339db23a5424487a4822b459c76d84e11e9d038631380a5806e451c00a9141014a450c16c80bf058a1f343e4832f259249bc4448adf007e08542b6856b12b64512052d14722821a74052803f0f42085411486610ada049c197856b034600ec8a240a58d3a45042198331014a1efc3e087ff04ae196c1fa88730cf900de00a804d006e005408a80e1000e008c0848f2520f60b64162832f026641d411481308267008c83f90790b0214fc410888b021a256c80782a320f904b6158861c806f00540268015006e01960318064806f005401b8109026604b40a287a1042a08a4330856d026215ac1979091212e047401d9094828b051405f87cd259249bc08681531d6a420c80885a305be11e47c5415388b208445f59092828b424475d84e1210904b60038f2d1d223cc479580bf0f9a4b2493785a301123c2415c812c826741bc839906d05b202fc16287cd0f920cbc9378889011214d483482a3042a14a4838413184ae3102096c0071eda3dc474b8f6b05b202fc16287cd0f920cbc96488890fa61434273816f0ad6256c7b740bf961e0b840f481eb040209b40ea406580462b64026813105aa0b440d0833d058e1e8417d82fd014a25ac0a940378c4e0054026803700c901361d78343009a1024001823f03ea2872032c69d021241a483690730f42085411486610ada049c197856b034641c401dc95b0e7e221412b81d5102a19e41368340806f1a7400a802308660424182833109121efc3e084a5006e2ebc1a184db00ca06d40af4037886602941429072802b00ec031801504ce005401d806307d6189c25c80158076018c0118015006e095489d4037802a00ec0318011017e04b48b3803704de00fa096c03b00c6005405f902b002245bc096803f182a3ef421b8859020e42a42f69167036645b2096c03b00c6001c00a80bf1e9e450c2198459014a143449c9166817f00ec00a862702f200448a380bf007e30547d9843710b217648a281b3228102fe219914100c6004412e92c9091d005601d8063004602fc00a819c817f00ec0318015017e04240968037210904b6031801104de424205fc0630022042484b8337017e421460a8f9113de04341709017003e111484840bf80c6001c05f8109212e04b422c893f04c904b60848f2c817f042483740158c4e)))) (q (q (ReplayFast.packedGroup 6 0x47c59482750222451428880b7011a00fa02bc0470a26025c13a80d7016e3b1402b8ef081af3bbc05bcc2f040a125a04bd1ff21c23bb41738c2f040a08ca021c0470c52025c1248b2904ea4a7c02e87db040a080c085924f102a4e2c83990710a221cfc59880430fea1a2a04bcf631eca3d8413a839d1e89025603683cd008e47ec8fc91f504ea02547af8b4b1dd608140b881e6812b09d412485cd253e0b843ed8659102a0b1c420832f090a361c53c40938bb2001e04981850126025c04a80b7000e2ca205bc047016e481c9008f650a22092494f8883246d02de2bd80b71ec647fc124825a817f00140194095812e024c0238095240e48042008ef0812b025410281811651025677780951dd902de04a8b28815b042c83940978126061404980ad012e0b1c1708005021e438428e82750912059204bc047065e025a056c047000a0cca04bc10f21c20bac8734093808e47ec8f5809323f247d4261913e8127011c8fa8275091209c4374862d02ca0b8436e4053800a012401d9195000a21ea024c03b00a601f404b80930f560f245a58879015a140405b820502160124288810f2022154c80a40b7802e0f24085810f01c1024e1e48b4b10f21eac08a80931d6e423480982050eae10344804093808e11ac1028bad04ea323c3e687c924de493404980b7091208bc083843d0d1e1c0487e40b7a1ea487c2a49220812f035c05b8097017e03ee07d810b1d66022c83c40fb82163c9205fc0b700da011c07d810b017e09d402e82051d7a13cc75f40fb816e01b40858e911e5e081428889f9090a3cac13a844081bf3da477a820500ba483a04bc0b7012e3adc1028124812f02dc06f809700ba08141df40df80da011c7bb8f791d3208144fc84851ee609d42ef8c8e81af00142768047044e0784077908f2102409c2c08337131102c6077812480cb001427640538bb200ec06b807d008e04641138065041a0c0c0b0802505ae367c1a28cd509660e2436c81c702ba14c400980530162037a029c01301f6014c1fc4125a112017479440d78076089c0028125008e0194106816106b6035a032c42300c904960028033000a360a08ac50117b9026619286548077045401d83cf028a04940b580991696051c0bc804702da0cdc084906d1d62081492d4179879e2d2c02391471da245041028275191e05c63e480930b3e30ba0a3c1472289026604c816a82df41cc08491468133001403681d10952006c47b8099019301b40648585051d05b6084907282d700140b585af20cd05ae0028125008e00cc10b8429021249bc839808920d1051e0849070828b01f40788047044e25044b185db11560ef427f80510b3212c44b5860b029a21cc43e85b705be1acc0ae864509660d140d082c70cfe04dc15580e2822b0454092862920de04b60849142822b04540028009096a01b432c846d025e020406492f50c76049e27b83e0824b0014113805a822b00ec0028105000a00cc03e862902124244842909720f6130c84a4105808e00ba077c0050b5d00ee2ec803b008e01f6002802e807700ec03e80ef079e089c002805b1696041435e81e30c5a1ba40b786dd0a1a0b842e6844d1eb904162f6859681df01f401d85ed01de165c2f686bd05c6078c2e189590aa501f601d8005044e016c2f6836880b700848c8403b807601444b1894109fe00140f082371532109c39a841e8077016c00b8013020a0014017807d0c52045402e82050075045609281071e59016e02d8005006621e4017810d0212153a03ec005005e18a401b405b822a0014019802f0bda0e4c02d85250c8601f42b582e1024e1734002802f0c52043487f4127824e043479b85c31e71049e0028311005d0456082839309ee13ec002802f090e06dc292803300fa0b8408a8629021a173487f4115821a0492082ca4b0b9e06a460c40ef84020a8428481a481cf103426b405b8fb213ec27b805a813f095c10383c3189201bc0c18a6705620b6c30e406b84ae039c32d845b00d6090413f8279059e231c1a44007891209d400387db103a08ac04f843881db122c407882512ea2002073c2db01dd01560359256807f3bc411e90e6800f48e492783ed0612079a002c1e1000e00fc32b800500aa0d0c12b845b047e0b1c1a6838d00f70ab4149400585b200140bf8a6700060e7a002c2d90e5e1ad40028a6b032a0cfc03d82a5159a1bc4131407b989a0cac1a9405580f601540b8839a80ab01ec003805502890296168823880f700fc32b800700320294236819301ce1d4c399855104c601ea03fccdd0e7501d610f81db056e0bc2032c1150afd00fe01f82d900ca01d201fc07504ae196c01f8c490786049c03c81d9044208b203cc2d1025a2e8201fc07500fe001c01f817100ab28440848a08807f051c01f8111028e00fc03a82570cb60154145800717ee00642508cbb050e01e41ab931d0c0615541c78422807f001c03a803f07ca001c03a82570cb60a7402a828b003203b42508765020a29a465d828708ae11ec16a8ba100f208041ab931d195207dc34886030aaa0cf42fb838f035e2eb43bc8541037e24a4904403f8cb6095c01f8fb9227e03b4250845717421a440df915e828f01d412b845b02260b44077c22103b102c614f84a480f335e40ae8565263501d60a38063016203bc003865900ea01e4223850480f3) (q (ReplayFast.packedGroup 6 0x196c1a68c9106ee076204bc3d50055023e0be808e812b20c4180879308ea0b1a047c08f01273e0c0848fb0811f001402380a880f70e1c03d408d80de0dd43f6835481170444084904c810f1574283401f8756007c17981510282328c09d407983b2310403c408580de01861e38117038208a4284855b00c1020e236812680fb004c2b8846502b501c6038811304b209e41ba407198920a541e1405d810e00aa004c0050011012e025803880af114c680845080a71ff4229404989fe138c4b1851f0be60f84213863b083e1cd465f403b80de27e42d3833501e212041d2402d8c5646d2014c0d314a611cc4a78c2f0b6e029c05a80f90205001e01d862b000e00a40298023009d00a6003803b009200a436a8b29000e00ec02480290daa00b42058485084a18bc1248275253e1f6c40a868d0d221944100805c805300a45f88205005a0174594402d82223d12014c02d040a00a402b805d0b52042c7c74057822211ba014c02d040a18a4014807100ba18bc06a88b3011e178c02b810b212101c6014862f01aa22cc04785e300ae042c796402d808e01c4317841d021e042c7548e9b1d7e00b43be8eb5090a0312038c629005218bc06a88b3011e178c02b810b1d75015e20e862f0796189414c83e1071619944bf81b6809300ec02380070046012436a91fb23ea44fc13a840b090a111c35191ea8093001c01d8049008e008c02b91fb23ea3bac13a820503ce1f249268763227d015e02980068093011c01180570092092436a91fb23ea09c413a929f081610943ed8485102a1a3442086910b4247e202bc02300ae47d4775808b1ebd015e02b80e9004618a4023800500e208140e58f051dfe3c0477b8ea505ee15cc7814071804602c202bc0290c52008c02b8201040a072c4fb8eff253e22cc34887db090a070a02bc029008e015c02e8275004600147bc8f7511660bdc64784850bbe3dda02bc029004648a4317841d10aa22cc04785e305322eb41c584ae80a71074480404980461b547af403b80760014225403f800a0e0a01dc005000e008c2c44007800e18ac03e40178106403c08490a0800f00ec1ec8007002e00ec00280a9009200fa027c39b07c90126023843710b217640a3821b036605ba01fc049000a02a40238fe5044e07840da8fb30bb23f8c295804f015e3f7c39f850b0d9a2bbc2b5816305820b5c650894f031e299201dc017000a001c054803f0076014c3d5846d02b603ec06f4053800a02a432c87ab08da17640ad80530216015c1238249039619ec1d18f2a80af211449b87db040a493c75c83731d79014e02982470492072c33d83a31ee5014e0238845126e1f6c10288151dfe3c0c0d98f04807f00ec00280a908da056c01f805302163a6c0458f8e80a700141ac80a8807f1eac01f403b800a02a402380bc802f001c00b803b23be014c0c291ea80a73f6c00280a9086e216402991f10eda0b8a029c04723e606cc8f6403b800a02a401d805300ae47840298b5680af0014054803b008e014c8f4807103c5014e02380ab00a602b48fd40538156122c139843707621abc07a880f10b204d42ba856f0faa200405c854323ea05ec1b2403b807601260808fdc80773e1c7ec80050152011c7f2822703c2041c7cf85ed1fc6013c04280af1fbe14ac24484ba802f001c00b803b009204cc83b404982160eda01dc005015200ec0298563008e18a4905907b2432041c0244053807600140548d1b0c52014c077907b20f20c544b14053a4163d9c02884190b51012631490ef0bda485407992168087001431480a8807700142d78f88802f001c01d80050152010c0248017008e014c088810b205d014e139804724423de4245824903320b9419d8f048093001405480471ff6042c7ca4043800a02a40218049002f005c21b880f0b6a015c0858901081a014c84140579202486c206805389220fb2024c047000a10dc40780ef009203d409883330b0d01267949081033216ec0098eb680870014054804700863e347c5810f1efa0ccc2dc40438086042c03980050152089c0f08feb1202065c2068ea51fea013c042820b040a0334244874f168619245ed4043800a02a40218f8d1f163c242bd824904b63e3a021c04302163faa021c10b000a02a478a81bb1fea01746d8820508ae056c752403f9e2a042c784403b800a02a402380430ac600fc01d8048807f158c21b880f0c5224042d687508077158c00b80050152089c0f08901081a18a401d8fef1aae11dc0cb81751d4e013c0428ffd04ee171c2bb8205019a170c24483c5020e00fc5708553097a15bc3d3850f06f60342021c0050152011c021805301563dc43148199244e014477e4053800a02a40238ff31ffe0c3c024c6292005010e00280a9044e078402180ab086e2164314804f010a01244a080510a1a106c7b581991df101261398f6d0b5a488c12485a903322e2c42082011df60aec9124043800a02a4314804300a20124029830f0e460172029c0050b5e3e3a024cf13061e3c5a021c00501523c647f782771ffa092411587db007e20542a3403fa00200ec3b681071f5100ee84280ab1f21001e01d804900a6011c00391e923c200fc8f391e304ea0e7489d4025804a34ec1638143034e0d1201fc00723c2011c05d830302c20c743168560800f011c00383cd012602540218b4b00ae) (ReplayFast.packedGroup 6 0x41bc8348489019e403416f84791f0e408403bc581030d019e009801d000a011402381c480ab007400280450c5601bc33080790026008c1e7801d000a0114023906720da41cc83783c701d61e842b59071065e256c442881503660ae47c34013803a0014022803d085a00f400e8005008a019c03b801d000a0114023803d08e2008c02a8013044e01e475d909720f6425410283790e7e0314056908509120ffc80b865b003a0014295811b066200cc15781a90b0230645bf4079803a0014314804480ab00f400e8023079e0014022805518e6056c22b807d08e201e203ec07d0b16085203cc0470c52425c83d9085015a425404e854503650156033803d00460f3c00e8005008a089c31480c51d7641ec796908508e208142448379212a02b41ff8055202d019e01e801d000a0114023806680bb0004559401d80ba029c00e405d80ba0072035c1112039007600e808b02221a5400ec01d009b008c052401d809a025401e806b0096007403c80892236018c5358ecd09c23d02044c03d01a201ac025848905b2018c3a180cb01122074084924f11363ab203cd1230212413a00ec023003a01ac019804d012a00f408485c4809b008c05e862701a61a7400c83cf009a063450e863d011d01ae03581f101ba01e409486290c56025403d91b281bb037431581f10176034a06ec0790151035e330854d0695035623386970a9a356204fc34b00de1984111824280f3027c037866104ae090c120822900f1027e03781df00d607c416691b3013e0282035c06b09b2029c01c406b80d602a431480950c5613645c8807b80de0ebc33080e908da15e4029860d0b661cd402b8ccf023501ae037866101aa189c04a86fb05b20b1412b806b048201ec62040d581a601bc0ef40d3a2360346084904680eb084c03a403b804600ea049c235012503363c6843a819744a40849054818b008c01e803b20c1030601e906081730e9c83840b586b60dba058c629012a001c1b140a5a092042488e40518d9e1ad2024c03d016100ae013802a808319f433c84cf18d500fe0119049007a025410c83e90c5200bc00c8139014a06ac2438571072635d416a84fb03ee06dc17d8ae90a4e04fa01ec0f1007a0bb42d7403d807a13fc02880231d6603c475a83311d7100f602082e1058e0b0c176803d0c6202d201ec2e1058e0cbc16182d31a7613fc27284e30bb614341768051007e1be445583bd0046031402480c10a3e03c415980d1096604ec206842712ba048c691841f006609e443e802f03620fbc072880510121e04444803d040a414c02580cb209d012606280230792412483e800705ce416480780490319010627f84e30a1a0bb401f8023008240dc05c9049018a08140f4907d0f9621bc4b090788173104400b4041819a00fc27f84e509c6176c1de851f00a20b7c0ae84b30a1a0bb42b184a31156008c20880f101a210341ed80b90c8a109c31f841f0256053401986b90cfe167401784a5196201041f780dd1012010c40f858d00963c9c0f7908281a313fc27285f909c5033627f84e509c6176c01f86f9077a008c06088fb08fa14f428486590961030627f84e509c6176c01180c5018214f2062c2ed00a208dc37480b8818313fc27280f109c6176c01f86f912c900fe27f8023007e03044b184e305da176c062853d0a12156429140c581ee00aa060c411007f125401f8023237603c4025830f237d00fe0118005020a008c01f907f0212454a01fc4ff09c6143401f880f07de10341f0887301e213fc27184e50bb6166201fc051007e03040788f07061e3bf2060c007257a1f0c10281e703d209b417082c30592073c12380c101e2474c18791dc818322ac32d82408117022c89040bd8c52007205dc335010502d60fe802a816318a404a40a18c4e025204bc08924e20d4204ad12502124142041c0bd0cb211b425a84b7025e06dc215808280970a0c825400b96962a1c005401d824245da005c00b015218ac1e6862101820f3c1e4810d0222437a005c00b003e0bcc00e82c28017002c3118095058e0b1417d804b048a090a025c3cd0c420304088804b000e0f3c1e48448812b012c00383cf0792025c04a8448812f002c007833d0672068407e82510141007619383250039012e1e7809502520f3c02583c9029502561e68621089d012e310804a80eb18c403a82f10562339a047c2570cb6269202fc119161e0bf402f4043879e023c3168043015a06340584043811e010c049c0950055023e04780b5015a025c021c043012502161e786590c4a1e8410a8085023a1a5c2338cbe816f06845908306816b02c405a808f0cb602dc3d08229074200a4042842f0d2e119c32a867b0de208c404640b7811e018c02880a9006618ac0e6408f811e02dc0498005015218ac31480ad017603140e68fb2818b03c425840bb816e024c00280a90c5202b405883cf017602e431f818c8177142405b8093000a02a431480ad016218ac0118431098e133464381cd006502e627f894112c6109c359812b083d02de011802b106202d43188213069e0bc400a8c370a12134c2188b5f0eca0be413140b5805602c40aa8b0e816302d40498023000e3f4c7eb80b11282258c078850d0ad649ac7ea40b1816202d607f802a8163024c00280a9000e0ba2056cf9102123ef2055c4c900ad029e109820f04ae))) (q (ReplayFast.packedGroup 6 0xb400c80010bda00f400a80070096002c00f91b68017005400380030c560522001c00b002a001c000804b003200f400b801b00c60e7c58782d914d6104c6208003058a0804197800f0052003402180ed0ee608bc4f580af1eae07cc771400d870a006c00c81ed001a013c1a28137016a3064273400f80320b640058c41055e017c0dc400b8032003400d815f000200540038247001a032c00b804b0066042404b904e8003003400a80070196006401e80170036196493980210002004410c80b30016119c01180a9001e4b24012802b076a1a6c15a8345197e0b1468c84e30a1a0fc41f7848501cd00ae012826b06ba0af2012c3a90b95008e0c88b0e8023196400884670d2e19ea008c015000e002c10c400f8fc2001c124862b06a2446a005c019068e07042738ca10f2d000632c8015000e008c034894f08e630bc000867b0992015c0e08011043100064a785850032098400081c109f2138c06186b30ce2253c2c28019038213e427180c30a1211cc0348a6b0036003401086590046195402b800b0449000600d800d004209a4130827d185e11cc00c8a6b0cb249cc3098469098e13240178cbf0002003c112815d0caa12cc35681b8803300642f68015000e024c10c401f801a005400380cb002e130c88d4019803200c400f8015000e005c00680250b56032c02591b72236130c8da4025803200c4012402187560ecc1a28c5c803300640208631005623f400b801b004216ac0188629053600dc1708017001a16bc84a909702ae405a00cc031002a001c00680cb009600d400c8393007e13dc27d81092246449c09c848701e6041c0db80430352426a01ac015000e025431480348063196400f83cf0c4a18c405d8015000e034a00fc3d1003e00c42d580248063005400380a0803f005400383cf0cb2189431880a0802b007c00b8015024200c400d862b20ae00c400d85ab03a500560498031004620c407f80150a3617c461b4031807a007c0498031002e006c01080419062006401dc63104260d3c50f866705e1007e00f801b208a042488c4031839200f4006801b010618a42d79060803f001400b801b00420784314801f016200c40849134803f006c0028017004218ac00f402f804619640348473185e015c26583f6803f00f482b81092255005e00b80050046006c003918503c200bc01e801e805f005c00280230036001c04d4017809a16ac0118016804b003418640118cb201b400883c6803f18ac00f4011868e0042006c023001a00bc0be804700920092006c00d004b195c012834f0cae0f3c0128625000a00ec02a80950e5e0b640288b0e80770094029800500b201cc05080250cae1cbc16c803b161e0b140b48b21067e098c0204059804a001402a809514d602ca02ac62700a7009432b834f004a00140694025806a18ac0298025003605f402391ad0492446c1e78629033e02542ea8347208e05a424181730ad6164434b804b00b2115c066405382fa011c5f7402580aa011c0be805301a2009202ac0530036008c02d40538c5600d201dc59102d1009601986071e810046008803b0a3e235c00d8023004a020c17f80b1005d00462c2858b007604f400c80110a3e196446b806d0036353c02a80250b560bec131867d0cf210fc0488699051a06c2027c0d901c501161408289034100ee2c580c88063006c06040298aee149c464401f8036008c8e080072361006e004801d000a16bc0094009803a001405480130036007c00482b90c5618a40964009803e006c03883b307760eac00e806f0cc2002401482d3060e02dc01883230e6a1adc0298507010e19bc032403187660eec03f82a8805301f400fc013007601ec31481090216458200dc0450eea006c03d862b009d006e3d08067003a07841d0802900de1984002803d11ee007c00d83fb00620b7c046823105e9007e00e81e1005201bc3308061003a07841d0866108ce01e46438371003e01dc0464045803a07840148045010a1dd400e800900de0f7403ec6290c5609c4088914280f3184c2338c8704520564265844280cf019c233859480cf01bc330801d03c2015c339869918920f0c19e8292808b0074004806f0eea0f740f08029000a011400d803107f501163ba806f0cc2019c19e80891892011433980ab190d0116033833d011200740f083a1011a01e43ba807d00de0024002808101ae119c0228603066610c4161814f0131022600e81e10742198400482310526027c15880a280f3198400e800905e602340d083e7055601e203ec01d03c200a403786610012001411482150076006c1fd80d50382142428f84e301b6157c179865507ce023203cc0a3013d01de129801d03c2075a032c6f50ca901562ad82f30a3e2a12022c01d001212b41654013803a00140228055002618ac0a94013803a0014022862900aa059c032801300f5019602a80650039019e00e81e102ee0f0a02ac0550026420400e8005008a18a4315908b00f641aa02ac013003a0014022805500ce42243bb801d211a011c84790770912033c80986292116196c00e82df0236409c03b8f8c80cf0074219806480ab0154033810f003a001402280470c560ccc8064067803a004c0028045092601561e483a68027007400280450c56015400983cf0171015602a8079002600740118005008a019c2c7862b20ce) (q (ReplayFast.packedGroup 3 0xbe4001883104c60022006c00d01520014007801b07760eac14881f8801f2c3c02e80930075003600280a9001a20c40138b1f05aa0112006c831004e084c58f81d90512098a004c0931062084c64881d905f20b5403a81a0800b02a4000800500124134002806a80130004002810b0115001e0038009001e0424009800c80130024006400f801a02fc00e400d872a0004063400b801a01ac005400d8216002e000808a8007000407f80388003005c00c800101fe04843158001003203fc0018033007a002c1258534801711f4000400389e2000600a8007003200f4001800107e60522000c019002a001c0018149007a) (ReplayFast.packedGroup 0 0x70016000c0008038800707240548005001a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37870 : (runProg 6 (evenMask 217) (s37870,get4 s37870 0) p37870).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H2_R1_H3_R1_H3_R1.H1 := by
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
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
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
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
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
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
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
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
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
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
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
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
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
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 15] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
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
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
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
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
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
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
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
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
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
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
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
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2309 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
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
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2468 := (m.upC 47 0 [39, 63] (by decide))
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
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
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
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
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
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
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
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3140 := (m.upC 60 1 [61, 52, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3146 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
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
  have Z3324 := (m.conC 3 (by decide))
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
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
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
  have Z3867 := (m.bitC 60 1 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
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
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 62] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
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
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5895 := (m.poolC false [12] [15, 63] 1 0 (by decide))
  have Z5907 := (m.poolC false [20] [15, 63] 1 0 (by decide))
  have Z5938 := (m.poolC false [54] [15, 63] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [63] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [63] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [63] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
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
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [63] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [63] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [63] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [15] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6159 := (m.poolC false [6, 57] [63] 0 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [63] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 12] [63] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 20] [63] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [63] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [63] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [15] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [63] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [15] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 60] [63] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [63] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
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
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6296 := (m.poolC false [12, 17] [63] 0 1 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [15] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [15] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 33] [15] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 33] [63] 0 1 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 54] [15] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6482 := (m.poolC false [20, 57] [15] 1 0 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [15] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [15] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 54] [15] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 57] [15] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [15] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6702 := (m.poolC false [57, 58] [15] 1 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 60] [15] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 60] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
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
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 60] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 54, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  intro h9 h50 h74 h77 h89 h116 h118 h119 h121
  have u9 := posOk (f:=f) (i:=9) ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mpr h9)
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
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
  have u25 := (R u89 Z1254 89)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u51 := (R u50 (R u49 Z2490 49) 50)
  have u53 := (R u50 (R u49 Z2491 49) 50)
  have u57 := (R u50 (R u49 Z2492 49) 50)
  have u114 := (R u50 Z2522 50)
  have u52 := (R u116 Z2628 116)
  have u54 := (R u118 Z2734 118)
  have u81 := (R u113 (R u89 (R u65 Z876 65) 89) 113)
  have good : Claims4 f s37870 := ⟨⟨⟨⟨⟨⟨(R u65 Z19 65),Z3620,Z7170,(R u65 Z19 65)⟩,⟨Z989,Z5043,(R Z7765 u119 119),Z989⟩,⟨Z1810,Z5586,Z1810,Z1810⟩,⟨(R u112 Z2472 112),Z6400,(R u112 Z2472 112),(R u112 Z2472 112)⟩⟩,⟨⟨(R (R Z270 u2 2) u5 5),Z3864,(R Z7265 u74 74),(R (R Z270 u2 2) u5 5)⟩,⟨Z1180,Z5143,Z1180,Z1180⟩,⟨(R u118 Z1970 118),Z5826,(R u118 Z1970 118),(R u118 Z1970 118)⟩,⟨Z2795,(R Z6696 u119 119),Z2795,Z2795⟩⟩,⟨⟨Z403,Z4772,Z7395,Z403⟩,⟨(R u89 Z1401 89),Z5259,(R u89 Z1401 89),(R u89 Z1401 89)⟩,⟨Z2176,Z6048,Z2176,Z2176⟩,⟨Z3121,Z6866,Z3121,Z3121⟩⟩,⟨⟨Z689,Z4880,Z7500,Z689⟩,⟨(R u32 Z1581 32),Z5413,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨Z2315,(R (R Z6218 u74 74) u119 119),Z2315,Z2315⟩,⟨Z3351,(R Z7039 u74 74),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3666,(R (R Z7192 u74 74) u77 77),(R u65 Z117 65)⟩,⟨(R u116 Z1030 116),Z5065,Z7802,(R u116 Z1030 116)⟩,⟨(R u116 Z1850 116),Z5686,(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨(R u113 Z2513 113),Z6448,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z294,Z3881,(R Z7298 u77 77),Z294⟩,⟨(R u32 Z1215 32),Z5167,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2018,Z5859,Z2018,Z2018⟩,⟨Z2958,Z6738,Z2958,Z2958⟩⟩,⟨⟨(R u9 Z515 9),Z4793,(R Z7416 u77 77),(R u9 Z515 9)⟩,⟨(R u96 Z1445 96),Z5289,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2224,Z6092,Z2224,Z2224⟩,⟨Z3158,(R Z6905 u74 74),Z3158,Z3158⟩⟩,⟨⟨Z747,Z4905,Z7545,Z747⟩,⟨(R u32 Z1638 32),Z5484,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u48 Z2350 48),Z6258,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3399,Z7059,Z3399,Z3399⟩⟩⟩,⟨⟨⟨Z173,Z3758,(R Z7213 u74 74),Z173⟩,⟨(R Z1091 u81 81),Z5083,(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨Z1901,Z5727,Z1901,Z1901⟩,⟨(R u116 Z2663 116),Z6536,(R u116 Z2663 116),(R u116 Z2663 116)⟩⟩,⟨⟨Z330,Z4732,Z7323,Z330⟩,⟨(R (R u89 (R Z1302 u81 81) 89) u121 121),Z5194,(R (R u89 (R Z1302 u81 81) 89) u121 121),(R (R u89 (R Z1302 u81 81) 89) u121 121)⟩,⟨(R u48 Z2048 48),(R Z5962 u74 74),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z3006,(R Z6764 u77 77),Z3006,Z3006⟩⟩,⟨⟨(R Z562 u73 73),Z4821,(R (R Z7449 u77 77) u119 119),(R Z562 u73 73)⟩,⟨Z1507,Z5330,Z1507,Z1507⟩,⟨(R u48 Z2243 48),Z6130,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3225,(R Z6933 u77 77),Z3225,Z3225⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4935,Z7643,(R u112 (R u96 Z813 96) 112)⟩,⟨(R u96 Z1655 96),Z5534,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2388 112),(R Z6312 u77 77),(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3495,Z7085,Z3495,Z3495⟩⟩⟩,⟨⟨⟨Z192,Z3829,(R Z7235 u74 74),Z192⟩,⟨(R u118 Z1137 118),Z5111,(R u118 Z1137 118),(R u118 Z1137 118)⟩,⟨(R Z1948 u54 54),Z5772,(R Z1948 u54 54),(R Z1948 u54 54)⟩,⟨(R u113 Z2726 113),Z6590,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z351,Z4752,(R Z7358 u119 119),Z351⟩,⟨Z1360,Z5227,Z1360,Z1360⟩,⟨(R Z2130 u121 121),Z6004,(R Z2130 u121 121),(R Z2130 u121 121)⟩,⟨(R Z3074 u52 52),Z6809,(R Z3074 u52 52),(R Z3074 u52 52)⟩⟩,⟨⟨Z621,Z4857,(R Z7471 u77 77),Z621⟩,⟨(R u96 Z1549 96),Z5376,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u112 Z2281 112),(R Z6172 u74 74),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨(R u112 (R u96 Z3300 96) 112),(R Z6997 u119 119),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨Z936,Z4992,Z7734,Z936⟩,⟨(R Z1759 u114 114),Z5565,(R Z1759 u114 114),(R Z1759 u114 114)⟩,⟨(R u112 Z2431 112),Z6352,(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3524,Z7134,Z3524,Z3524⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3645,(R Z7175 u74 74),(R u65 Z27 65)⟩,⟨Z997,Z5050,Z7769,Z997⟩,⟨Z1815,Z5631,Z1815,Z1815⟩,⟨(R u112 Z2476 112),Z6412,(R u112 Z2476 112),(R u112 Z2476 112)⟩⟩,⟨⟨Z281,Z3869,(R (R Z7274 u74 74) u119 119),Z281⟩,⟨Z1191,Z5147,Z1191,Z1191⟩,⟨Z1989,Z5830,Z1989,Z1989⟩,⟨(R (R Z2808 u51 51) u53 53),Z6704,(R (R Z2808 u51 51) u53 53),(R (R Z2808 u51 51) u53 53)⟩⟩,⟨⟨(R u9 (R u1 Z411 1) 9),Z4776,(R Z7401 u77 77),(R u9 (R u1 Z411 1) 9)⟩,⟨Z1406,Z5264,Z1406,Z1406⟩,⟨(R Z2185 u74 74),Z6056,(R Z2185 u74 74),(R Z2185 u74 74)⟩,⟨Z3139,(R Z6884 u74 74),Z3139,Z3139⟩⟩,⟨⟨(R (R Z719 u74 74) u77 77),Z4884,Z7505,(R (R Z719 u74 74) u77 77)⟩,⟨(R u96 Z1601 96),Z5422,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨Z2329,(R Z6226 u74 74),Z2329,Z2329⟩,⟨Z3372,(R Z7044 u74 74),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3675,(R (R (R Z7198 u74 74) u77 77) u119 119),(R u65 Z127 65)⟩,⟨Z1044,Z5069,(R Z7827 u119 119),Z1044⟩,⟨Z1857,Z5692,Z1857,Z1857⟩,⟨(R u50 (R u49 Z2531 49) 50),Z6460,(R u50 (R u49 Z2531 49) 50),(R u50 (R u49 Z2531 49) 50)⟩⟩,⟨⟨Z298,Z3885,(R Z7304 u77 77),Z298⟩,⟨(R u32 Z1221 32),Z5173,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R Z2026 u119 119),Z5867,(R Z2026 u119 119),(R Z2026 u119 119)⟩,⟨Z2965,(R Z6748 u74 74),Z2965,Z2965⟩⟩,⟨⟨(R u9 Z524 9),Z4799,(R Z7422 u77 77),(R u9 Z524 9)⟩,⟨(R u96 Z1452 96),Z5297,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2229,(R Z6102 u74 74),Z2229,Z2229⟩,⟨Z3181,(R Z6910 u74 74),Z3181,Z3181⟩⟩,⟨⟨Z768,Z4911,Z7565,Z768⟩,⟨(R u96 Z1643 96),Z5502,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u48 Z2360 48),Z6266,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3437,Z7065,Z3437,Z3437⟩⟩⟩,⟨⟨⟨Z180,Z3762,(R Z7218 u74 74),Z180⟩,⟨Z1101,Z5091,Z1101,Z1101⟩,⟨Z1911,Z5743,Z1911,Z1911⟩,⟨(R u116 Z2673 116),(R Z6554 u119 119),(R u116 Z2673 116),(R u116 Z2673 116)⟩⟩,⟨⟨Z335,Z4736,Z7329,Z335⟩,⟨Z1307,Z5201,Z1307,Z1307⟩,⟨(R u112 Z2064 112),(R Z5970 u77 77),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R (R Z3025 u51 51) u57 57),Z6776,(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩⟩,⟨⟨Z579,Z4825,(R Z7453 u77 77),Z579⟩,⟨(R u32 Z1521 32),Z5339,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u48 Z2253 48),Z6138,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3236,(R Z6938 u77 77),Z3236,Z3236⟩⟩,⟨⟨Z883,Z4942,Z7651,Z883⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5541,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u48 Z2403 48),(R Z6320 u77 77),(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3501,Z7097,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3852,(R Z7249 u74 74),(R u65 Z227 65)⟩,⟨(R u118 Z1141 118),Z5117,(R u118 Z1141 118),(R u118 Z1141 118)⟩,⟨Z1954,Z5791,Z1954,Z1954⟩,⟨(R u118 Z2768 118),Z6600,(R u118 Z2768 118),(R u118 Z2768 118)⟩⟩,⟨⟨Z356,Z4758,Z7362,Z356⟩,⟨(R Z1381 u25 25),Z5231,(R Z1381 u25 25),(R Z1381 u25 25)⟩,⟨Z2136,Z6022,Z2136,Z2136⟩,⟨(R u116 Z3080 116),Z6822,(R u116 Z3080 116),(R u116 Z3080 116)⟩⟩,⟨⟨Z628,Z4861,(R (R Z7484 u77 77) u119 119),Z628⟩,⟨(R u96 Z1559 96),Z5391,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2292,(R Z6180 u74 74),Z2292,Z2292⟩,⟨Z3318,Z7002,Z3318,Z3318⟩⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z5002,Z7740,(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨Z1765,Z5573,Z1765,Z1765⟩,⟨(R u112 Z2435 112),Z6364,(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3533,Z7142,Z3533,Z3533⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z3653,(R Z7180 u74 74),(R u65 Z64 65)⟩,⟨Z1018,Z5057,Z7779,Z1018⟩,⟨Z1825,Z5658,Z1825,Z1825⟩,⟨(R u112 Z2480 112),Z6420,(R u112 Z2480 112),(R u112 Z2480 112)⟩⟩,⟨⟨Z286,Z3873,(R (R Z7287 u74 74) u119 119),Z286⟩,⟨(R Z1198 u119 119),Z5151,(R Z1198 u119 119),(R Z1198 u119 119)⟩,⟨Z1996,Z5836,Z1996,Z1996⟩,⟨Z2840,(R Z6714 u74 74),Z2840,Z2840⟩⟩,⟨⟨(R u9 (R u1 Z424 1) 9),Z4780,(R (R Z7407 u77 77) u119 119),(R u9 (R u1 Z424 1) 9)⟩,⟨(R u32 Z1420 32),Z5269,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2203,Z6068,Z2203,Z2203⟩,⟨Z3147,Z6892,Z3147,Z3147⟩⟩,⟨⟨Z724,Z4892,Z7522,Z724⟩,⟨(R u96 Z1605 96),Z5427,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨Z2338,(R Z6234 u77 77),Z2338,Z2338⟩,⟨Z3385,(R Z7050 u74 74),Z3385,Z3385⟩⟩⟩,⟨⟨⟨Z139,Z3708,(R Z7202 u74 74),Z139⟩,⟨Z1070,Z5073,Z1070,Z1070⟩,⟨Z1866,Z5700,Z1866,Z1866⟩,⟨(R u116 (R u113 Z2605 113) 116),Z6468,(R u116 (R u113 Z2605 113) 116),(R u116 (R u113 Z2605 113) 116)⟩⟩,⟨⟨Z309,Z4404,Z7310,Z309⟩,⟨(R u96 Z1236 96),Z5183,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2030,Z5872,Z2030,Z2030⟩,⟨Z2991,(R Z6754 u74 74),Z2991,Z2991⟩⟩,⟨⟨Z545,Z4808,(R Z7427 u77 77),Z545⟩,⟨Z1475,Z5306,Z1475,Z1475⟩,⟨Z2234,(R Z6110 u77 77),Z2234,Z2234⟩,⟨Z3190,(R Z6916 u74 74),Z3190,Z3190⟩⟩,⟨⟨(R Z773 u77 77),Z4919,Z7588,(R Z773 u77 77)⟩,⟨(R u96 Z1647 96),Z5511,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u48 Z2364 48),Z6288,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3455,(R Z7069 u77 77),Z3455,Z3455⟩⟩⟩,⟨⟨⟨Z184,Z3821,(R Z7224 u74 74),Z184⟩,⟨Z1124,Z5101,Z1124,Z1124⟩,⟨Z1920,Z5748,Z1920,Z1920⟩,⟨(R u116 (R Z2677 u114 114) 116),Z6566,(R u116 (R Z2677 u114 114) 116),(R u116 (R Z2677 u114 114) 116)⟩⟩,⟨⟨Z342,Z4743,Z7334,Z342⟩,⟨(R u89 Z1335 89),Z5206,(R u89 Z1335 89),(R u89 Z1335 89)⟩,⟨(R u112 Z2071 112),Z5982,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z3043,(R Z6783 u77 77),Z3043,Z3043⟩⟩,⟨⟨Z599,Z4839,(R Z7459 u77 77),Z599⟩,⟨(R u32 Z1532 32),Z5357,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u48 Z2260 48),(R Z6154 u119 119),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3260,Z6946,Z3260,Z3260⟩⟩,⟨⟨Z920,Z4950,Z7665,Z920⟩,⟨Z1712,Z5550,Z1712,Z1712⟩,⟨(R u48 Z2407 48),(R (R Z6336 u77 77) u119 119),(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3510,Z7108,Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R Z244 u77 77),Z3856,(R Z7255 u74 74),(R Z244 u77 77)⟩,⟨Z1159,Z5132,Z1159,Z1159⟩,⟨(R u118 Z1958 118),Z5813,(R u118 Z1958 118),(R u118 Z1958 118)⟩,⟨(R u118 Z2775 118),Z6618,(R u118 Z2775 118),(R u118 Z2775 118)⟩⟩,⟨⟨Z374,Z4763,Z7368,Z374⟩,⟨(R u89 Z1388 89),Z5236,(R u89 Z1388 89),(R u89 Z1388 89)⟩,⟨Z2156,Z6032,Z2156,Z2156⟩,⟨(R u116 Z3093 116),Z6847,(R u116 Z3093 116),(R u116 Z3093 116)⟩⟩,⟨⟨(R u9 Z637 9),Z4866,(R Z7488 u77 77),(R u9 Z637 9)⟩,⟨(R u32 Z1573 32),Z5397,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨Z2305,(R Z6188 u74 74),Z2305,Z2305⟩,⟨Z3326,Z7015,Z3326,Z3326⟩⟩,⟨⟨Z971,Z5016,Z7746,Z971⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),Z5577,(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨(R u48 Z2457 48),Z6372,(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3579,Z7150,Z3579,Z3579⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z71 65),Z3660,(R Z7186 u74 74),(R u65 Z71 65)⟩,⟨(R u116 Z1024 116),Z5061,Z7795,(R u116 Z1024 116)⟩,⟨Z1845,Z5681,Z1845,Z1845⟩,⟨(R u112 Z2484 112),(R Z6436 u119 119),(R u112 Z2484 112),(R u112 Z2484 112)⟩⟩,⟨⟨Z290,Z3877,(R Z7293 u77 77),Z290⟩,⟨(R u32 Z1203 32),Z5160,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z2007,Z5849,Z2007,Z2007⟩,⟨(R u118 (R u116 Z2879 116) 118),Z6724,(R u118 (R u116 Z2879 116) 118),(R u118 (R u116 Z2879 116) 118)⟩⟩,⟨⟨Z472,Z4784,(R Z7411 u77 77),Z472⟩,⟨(R u32 Z1431 32),Z5285,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2209,Z6076,Z2209,Z2209⟩,⟨(R Z3154 u121 121),Z6898,(R Z3154 u121 121),(R Z3154 u121 121)⟩⟩,⟨⟨Z738,Z4900,Z7529,Z738⟩,⟨(R u32 Z1629 32),Z5463,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R Z2345 u77 77),Z6246,(R Z2345 u77 77),(R Z2345 u77 77)⟩,⟨Z3393,Z7054,Z3393,Z3393⟩⟩⟩,⟨⟨⟨Z160,Z3715,(R Z7207 u74 74),Z160⟩,⟨Z1082,Z5078,Z1082,Z1082⟩,⟨(R (R (R Z1894 u5 5) u33 33) u53 53),Z5707,(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R (R Z1894 u5 5) u33 33) u53 53)⟩,⟨(R u116 Z2659 116),Z6484,(R u116 Z2659 116),(R u116 Z2659 116)⟩⟩,⟨⟨(R (R Z323 u3 3) u5 5),Z4632,Z7318,(R (R Z323 u3 3) u5 5)⟩,⟨(R u96 Z1244 96),Z5188,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u48 Z2039 48),Z5954,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R (R Z2997 u114 114) u121 121),(R (R Z6760 u74 74) u119 119),(R (R Z2997 u114 114) u121 121),(R (R Z2997 u114 114) u121 121)⟩⟩,⟨⟨Z558,Z4817,(R Z7433 u77 77),Z558⟩,⟨(R u89 Z1497 89),Z5312,(R u89 Z1497 89),(R u89 Z1497 89)⟩,⟨Z2238,Z6118,Z2238,Z2238⟩,⟨Z3203,Z6924,Z3203,Z3203⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4927,(R Z7601 u119 119),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u96 Z1651 96),Z5526,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2378 112),(R Z6300 u77 77),(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3463,(R Z7075 u77 77),Z3463,Z3463⟩⟩⟩,⟨⟨⟨Z188,Z3825,(R Z7229 u74 74),Z188⟩,⟨(R u118 Z1130 118),Z5107,(R u118 Z1130 118),(R u118 Z1130 118)⟩,⟨Z1931,Z5764,Z1931,Z1931⟩,⟨(R u118 (R u113 Z2713 113) 118),Z6574,(R u118 (R u113 Z2713 113) 118),(R u118 (R u113 Z2713 113) 118)⟩⟩,⟨⟨Z347,Z4747,Z7340,Z347⟩,⟨(R u89 Z1342 89),Z5217,(R u89 Z1342 89),(R u89 Z1342 89)⟩,⟨Z2083,Z5996,Z2083,Z2083⟩,⟨(R Z3048 u121 121),(R (R Z6789 u77 77) u119 119),(R Z3048 u121 121),(R Z3048 u121 121)⟩⟩,⟨⟨(R Z614 u74 74),Z4848,(R Z7465 u77 77),(R Z614 u74 74)⟩,⟨Z1544,Z5363,Z1544,Z1544⟩,⟨(R u112 Z2274 112),Z6160,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨(R u48 (R u32 Z3274 32) 48),Z6972,(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨(R (R Z931 u81 81) u114 114),Z4971,Z7671,(R (R Z931 u81 81) u114 114)⟩,⟨Z1749,Z5561,Z1749,Z1749⟩,⟨(R u48 Z2411 48),(R Z6344 u77 77),(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3517,Z7128,Z3517,Z3517⟩⟩⟩,⟨⟨⟨Z263,Z3860,(R (R Z7261 u74 74) u119 119),Z263⟩,⟨Z1165,Z5139,Z1165,Z1165⟩,⟨(R u118 Z1966 118),Z5819,(R u118 Z1966 118),(R u118 Z1966 118)⟩,⟨(R u118 (R Z2782 u114 114) 118),Z6648,(R u118 (R Z2782 u114 114) 118),(R u118 (R Z2782 u114 114) 118)⟩⟩,⟨⟨Z380,Z4768,Z7374,Z380⟩,⟨(R u89 Z1397 89),Z5246,(R u89 Z1397 89),(R u89 Z1397 89)⟩,⟨Z2165,Z6040,Z2165,Z2165⟩,⟨Z3105,(R Z6859 u119 119),Z3105,Z3105⟩⟩,⟨⟨Z679,Z4875,Z7493,Z679⟩,⟨(R u32 Z1577 32),Z5404,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨Z2311,(R Z6200 u74 74),Z2311,Z2311⟩,⟨Z3335,Z7021,Z3335,Z3335⟩⟩,⟨⟨(R Z984 u81 81),Z5028,Z7752,(R Z984 u81 81)⟩,⟨Z1799,Z5582,Z1799,Z1799⟩,⟨(R u48 Z2465 48),(R Z6388 u119 119),(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨Z3616,Z7156,Z3616,Z3616⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3639,Z7171,(R u65 Z20 65)⟩,⟨Z991,Z5044,Z7766,Z991⟩,⟨Z1812,Z5603,Z1812,Z1812⟩,⟨(R u112 Z2473 112),Z6402,(R u112 Z2473 112),(R u112 Z2473 112)⟩⟩,⟨⟨(R (R Z272 u2 2) u5 5),Z3866,(R (R Z7268 u74 74) u119 119),(R (R Z272 u2 2) u5 5)⟩,⟨Z1185,Z5144,Z1185,Z1185⟩,⟨Z1972,Z5827,Z1972,Z1972⟩,⟨Z2796,(R Z6698 u119 119),Z2796,Z2796⟩⟩,⟨⟨Z404,Z4773,Z7396,Z404⟩,⟨(R u89 Z1402 89),Z5260,(R u89 Z1402 89),(R u89 Z1402 89)⟩,⟨Z2179,Z6050,Z2179,Z2179⟩,⟨(R (R Z3127 u53 53) u57 57),Z6867,(R (R Z3127 u53 53) u57 57),(R (R Z3127 u53 53) u57 57)⟩⟩,⟨⟨Z694,Z4881,Z7502,Z694⟩,⟨(R u32 Z1582 32),Z5414,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨Z2318,(R (R Z6220 u74 74) u119 119),Z2318,Z2318⟩,⟨Z3352,(R Z7040 u74 74),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3668,(R (R Z7193 u74 74) u77 77),(R u65 Z118 65)⟩,⟨(R u116 Z1031 116),Z5066,(R Z7812 u119 119),(R u116 Z1031 116)⟩,⟨(R u116 Z1852 116),Z5687,(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨(R u113 Z2516 113),Z6454,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z295,Z3882,(R Z7299 u77 77),Z295⟩,⟨(R u32 Z1216 32),Z5168,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z2021,Z5862,Z2021,Z2021⟩,⟨Z2959,Z6740,Z2959,Z2959⟩⟩,⟨⟨Z518,Z4794,(R (R Z7419 u77 77) u119 119),Z518⟩,⟨(R u96 Z1446 96),Z5291,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2226,Z6094,Z2226,Z2226⟩,⟨Z3165,(R Z6907 u74 74),Z3165,Z3165⟩⟩,⟨⟨Z748,Z4906,Z7551,Z748⟩,⟨(R u32 Z1639 32),Z5487,(R u32 Z1639 32),(R u32 Z1639 32)⟩,⟨(R u48 Z2351 48),Z6260,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3403,Z7060,Z3403,Z3403⟩⟩⟩,⟨⟨⟨Z174,Z3759,(R Z7214 u74 74),Z174⟩,⟨(R Z1093 u81 81),Z5086,(R Z1093 u81 81),(R Z1093 u81 81)⟩,⟨Z1905,Z5730,Z1905,Z1905⟩,⟨(R u116 Z2664 116),Z6538,(R u116 Z2664 116),(R u116 Z2664 116)⟩⟩,⟨⟨Z331,Z4733,Z7324,Z331⟩,⟨(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121),Z5196,(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1304 u73 73) u81 81) 89) u121 121)⟩,⟨(R u48 Z2050 48),(R Z5964 u74 74),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z3009,Z6765,Z3009,Z3009⟩⟩,⟨⟨(R Z564 u73 73),Z4822,(R Z7450 u77 77),(R Z564 u73 73)⟩,⟨(R u89 Z1510 89),Z5332,(R u89 Z1510 89),(R u89 Z1510 89)⟩,⟨(R u48 Z2247 48),Z6132,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3226,(R Z6934 u77 77),Z3226,Z3226⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4937,Z7645,(R u112 (R u96 Z819 96) 112)⟩,⟨(R u96 Z1656 96),Z5537,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u112 Z2389 112),(R Z6314 u77 77),(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3496,Z7087,Z3496,Z3496⟩⟩⟩,⟨⟨⟨Z193,Z3830,(R Z7236 u74 74),Z193⟩,⟨Z1138,Z5113,Z1138,Z1138⟩,⟨(R Z1950 u54 54),Z5784,(R Z1950 u54 54),(R Z1950 u54 54)⟩,⟨(R u118 Z2762 118),Z6592,(R u118 Z2762 118),(R u118 Z2762 118)⟩⟩,⟨⟨Z352,Z4753,Z7359,Z352⟩,⟨Z1369,Z5228,Z1369,Z1369⟩,⟨(R (R Z2133 u73 73) u121 121),(R Z6014 u119 119),(R (R Z2133 u73 73) u121 121),(R (R Z2133 u73 73) u121 121)⟩,⟨Z3075,(R Z6814 u119 119),Z3075,Z3075⟩⟩,⟨⟨Z622,Z4858,(R Z7472 u77 77),Z622⟩,⟨(R u96 Z1556 96),Z5378,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u112 Z2285 112),(R (R Z6174 u74 74) u77 77),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨(R u112 (R u96 Z3306 96) 112),Z6999,(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨Z941,Z4994,(R Z7737 u119 119),Z941⟩,⟨(R Z1761 u114 114),Z5568,(R Z1761 u114 114),(R Z1761 u114 114)⟩,⟨(R u112 Z2432 112),Z6354,(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3525,Z7135,Z3525,Z3525⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3647,(R Z7176 u74 74),(R u65 Z30 65)⟩,⟨(R Z1014 u52 52),Z5052,Z7773,(R Z1014 u52 52)⟩,⟨Z1817,Z5646,Z1817,Z1817⟩,⟨(R u112 Z2477 112),Z6414,(R u112 Z2477 112),(R u112 Z2477 112)⟩⟩,⟨⟨Z282,Z3870,(R Z7275 u74 74),Z282⟩,⟨Z1195,Z5148,Z1195,Z1195⟩,⟨Z1990,Z5831,Z1990,Z1990⟩,⟨(R (R Z2809 u51 51) u53 53),Z6706,(R (R Z2809 u51 51) u53 53),(R (R Z2809 u51 51) u53 53)⟩⟩,⟨⟨(R u9 (R u1 Z415 1) 9),Z4777,(R Z7402 u77 77),(R u9 (R u1 Z415 1) 9)⟩,⟨Z1411,Z5265,Z1411,Z1411⟩,⟨(R Z2188 u74 74),Z6062,(R Z2188 u74 74),(R Z2188 u74 74)⟩,⟨Z3140,Z6885,Z3140,Z3140⟩⟩,⟨⟨(R (R Z720 u74 74) u77 77),Z4885,(R Z7508 u119 119),(R (R Z720 u74 74) u77 77)⟩,⟨(R u96 Z1602 96),Z5423,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨Z2332,(R Z6228 u74 74),Z2332,Z2332⟩,⟨Z3378,(R Z7045 u74 74),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3677,(R (R Z7199 u74 74) u77 77),(R u65 Z128 65)⟩,⟨(R (R (R Z1065 u5 5) u17 17) u53 53),Z5070,(R Z7828 u119 119),(R (R (R Z1065 u5 5) u17 17) u53 53)⟩,⟨(R u116 Z1858 116),Z5694,(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨(R u50 (R u49 Z2532 49) 50),Z6462,(R u50 (R u49 Z2532 49) 50),(R u50 (R u49 Z2532 49) 50)⟩⟩,⟨⟨Z299,Z3886,(R Z7306 u77 77),Z299⟩,⟨(R u96 Z1229 96),Z5174,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R Z2027 u119 119),Z5868,(R Z2027 u119 119),(R Z2027 u119 119)⟩,⟨Z2984,(R (R Z6749 u74 74) u77 77),Z2984,Z2984⟩⟩,⟨⟨(R u9 Z525 9),Z4803,(R Z7424 u77 77),(R u9 Z525 9)⟩,⟨(R u96 Z1457 96),Z5303,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2230,(R Z6104 u74 74),Z2230,Z2230⟩,⟨(R Z3182 u54 54),(R (R Z6913 u74 74) u119 119),(R Z3182 u54 54),(R Z3182 u54 54)⟩⟩,⟨⟨Z770,Z4915,Z7566,Z770⟩,⟨(R u96 Z1644 96),Z5505,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u48 Z2361 48),Z6268,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3439,Z7066,Z3439,Z3439⟩⟩⟩,⟨⟨⟨Z181,Z3763,(R Z7219 u74 74),Z181⟩,⟨(R Z1119 u54 54),Z5092,(R Z1119 u54 54),(R Z1119 u54 54)⟩,⟨Z1912,Z5744,Z1912,Z1912⟩,⟨(R u116 Z2674 116),(R Z6556 u119 119),(R u116 Z2674 116),(R u116 Z2674 116)⟩⟩,⟨⟨Z336,Z4737,Z7330,Z336⟩,⟨Z1327,Z5202,Z1327,Z1327⟩,⟨(R u112 Z2065 112),Z5974,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z3031,(R Z6779 u77 77),Z3031,Z3031⟩⟩,⟨⟨Z588,Z4828,(R Z7454 u77 77),Z588⟩,⟨(R u32 Z1522 32),Z5342,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u48 Z2254 48),Z6140,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3253,(R Z6939 u77 77),Z3253,Z3253⟩⟩,⟨⟨(R u50 Z896 50),Z4944,Z7653,(R u50 Z896 50)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5543,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u48 Z2404 48),(R Z6322 u77 77),(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3503,Z7098,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3853,(R Z7250 u74 74),(R u65 Z232 65)⟩,⟨Z1142,Z5122,Z1142,Z1142⟩,⟨Z1955,Z5794,Z1955,Z1955⟩,⟨(R u118 Z2769 118),Z6604,(R u118 Z2769 118),(R u118 Z2769 118)⟩⟩,⟨⟨Z359,Z4760,Z7363,Z359⟩,⟨(R Z1382 u25 25),Z5232,(R Z1382 u25 25),(R Z1382 u25 25)⟩,⟨Z2144,Z6024,Z2144,Z2144⟩,⟨(R u116 Z3086 116),Z6841,(R u116 Z3086 116),(R u116 Z3086 116)⟩⟩,⟨⟨(R u9 Z630 9),Z4862,(R (R Z7485 u77 77) u119 119),(R u9 Z630 9)⟩,⟨(R u96 Z1560 96),Z5393,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨Z2295,(R Z6182 u74 74),Z2295,Z2295⟩,⟨Z3320,(R Z7012 u119 119),Z3320,Z3320⟩⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z5007,Z7741,(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨Z1770,Z5574,Z1770,Z1770⟩,⟨(R u112 Z2436 112),Z6366,(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3564,Z7145,Z3564,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z3654,(R Z7181 u74 74),(R u65 Z65 65)⟩,⟨(R u116 Z1019 116),Z5058,Z7781,(R u116 Z1019 116)⟩,⟨Z1827,Z5670,Z1827,Z1827⟩,⟨(R u112 Z2481 112),Z6422,(R u112 Z2481 112),(R u112 Z2481 112)⟩⟩,⟨⟨Z287,Z3874,(R (R Z7289 u74 74) u119 119),Z287⟩,⟨(R Z1199 u119 119),Z5153,(R Z1199 u119 119),(R Z1199 u119 119)⟩,⟨Z2001,Z5837,Z2001,Z2001⟩,⟨(R Z2865 u52 52),Z6715,(R Z2865 u52 52),(R Z2865 u52 52)⟩⟩,⟨⟨(R (R u9 Z429 9) u25 25),Z4781,(R Z7408 u77 77),(R (R u9 Z429 9) u25 25)⟩,⟨(R u32 Z1425 32),Z5273,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2204,Z6070,Z2204,Z2204⟩,⟨Z3151,Z6893,Z3151,Z3151⟩⟩,⟨⟨Z735,Z4896,Z7523,Z735⟩,⟨(R u96 Z1606 96),Z5430,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨Z2342,Z6238,Z2342,Z2342⟩,⟨Z3388,(R Z7051 u74 74),Z3388,Z3388⟩⟩⟩,⟨⟨⟨Z141,Z3710,(R Z7203 u74 74),Z141⟩,⟨Z1071,Z5074,Z1071,Z1071⟩,⟨Z1871,Z5703,Z1871,Z1871⟩,⟨(R u113 Z2615 113),(R Z6478 u119 119),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z310,Z4512,Z7312,Z310⟩,⟨(R u96 Z1238 96),Z5184,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u48 Z2032 48),(R Z5895 u77 77),(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R (R Z2993 u114 114) u121 121),(R Z6755 u74 74),(R (R Z2993 u114 114) u121 121),(R (R Z2993 u114 114) u121 121)⟩⟩,⟨⟨Z547,Z4812,(R (R Z7430 u77 77) u119 119),Z547⟩,⟨Z1476,Z5308,Z1476,Z1476⟩,⟨Z2235,(R Z6112 u77 77),Z2235,Z2235⟩,⟨(R u118 Z3192 118),Z6918,(R u118 Z3192 118),(R u118 Z3192 118)⟩⟩,⟨⟨(R Z774 u77 77),Z4921,Z7590,(R Z774 u77 77)⟩,⟨(R u96 Z1648 96),Z5513,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2375 112),(R Z6294 u77 77),(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3456,(R Z7072 u77 77),Z3456,Z3456⟩⟩⟩,⟨⟨⟨Z185,Z3822,(R Z7225 u74 74),Z185⟩,⟨(R u118 Z1125 118),Z5104,(R u118 Z1125 118),(R u118 Z1125 118)⟩,⟨Z1922,Z5749,Z1922,Z1922⟩,⟨(R u116 (R Z2678 u114 114) 116),Z6568,(R u116 (R Z2678 u114 114) 116),(R u116 (R Z2678 u114 114) 116)⟩⟩,⟨⟨Z343,Z4744,Z7335,Z343⟩,⟨(R u89 Z1337 89),Z5207,(R u89 Z1337 89),(R u89 Z1337 89)⟩,⟨(R u112 Z2073 112),Z5990,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z3044,(R Z6784 u77 77),Z3044,Z3044⟩⟩,⟨⟨Z600,Z4842,(R Z7460 u77 77),Z600⟩,⟨(R u32 Z1533 32),Z5359,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u48 Z2261 48),(R Z6156 u119 119),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨(R Z3261 u119 119),Z6947,(R Z3261 u119 119),(R Z3261 u119 119)⟩⟩,⟨⟨Z921,Z4952,Z7666,Z921⟩,⟨(R u50 Z1724 50),Z5558,(R u50 Z1724 50),(R u50 Z1724 50)⟩,⟨(R u48 Z2408 48),(R Z6338 u77 77),(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3512,Z7109,Z3512,Z3512⟩⟩⟩,⟨⟨⟨Z247,Z3857,(R Z7256 u74 74),Z247⟩,⟨Z1160,Z5134,Z1160,Z1160⟩,⟨(R u118 Z1960 118),Z5815,(R u118 Z1960 118),(R u118 Z1960 118)⟩,⟨(R u118 Z2776 118),Z6624,(R u118 Z2776 118),(R u118 Z2776 118)⟩⟩,⟨⟨Z377,Z4764,Z7369,Z377⟩,⟨(R u89 Z1389 89),Z5237,(R u89 Z1389 89),(R u89 Z1389 89)⟩,⟨Z2159,(R Z6034 u74 74),Z2159,Z2159⟩,⟨Z3094,Z6848,Z3094,Z3094⟩⟩,⟨⟨Z676,Z4867,Z7489,Z676⟩,⟨(R u32 Z1574 32),Z5399,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨Z2306,(R Z6194 u74 74),Z2306,Z2306⟩,⟨Z3328,(R Z7018 u119 119),Z3328,Z3328⟩⟩,⟨⟨Z979,Z5017,Z7747,Z979⟩,⟨Z1796,Z5579,Z1796,Z1796⟩,⟨(R u48 Z2458 48),Z6374,(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3602,Z7151,Z3602,Z3602⟩⟩⟩⟩,⟨⟨⟨⟨(R Z87 u74 74),Z3661,(R (R Z7188 u74 74) u77 77),(R Z87 u74 74)⟩,⟨(R u116 Z1025 116),Z5062,(R Z7799 u119 119),(R u116 Z1025 116)⟩,⟨Z1846,Z5683,Z1846,Z1846⟩,⟨(R u112 Z2485 112),Z6440,(R u112 Z2485 112),(R u112 Z2485 112)⟩⟩,⟨⟨Z291,Z3878,(R Z7294 u77 77),Z291⟩,⟨(R u32 Z1206 32),Z5164,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨Z2010,Z5852,Z2010,Z2010⟩,⟨(R u118 Z2882 118),(R Z6731 u74 74),(R u118 Z2882 118),(R u118 Z2882 118)⟩⟩,⟨⟨Z475,Z4785,(R Z7413 u77 77),Z475⟩,⟨(R u32 Z1432 32),Z5286,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2214,(R Z6086 u119 119),Z2214,Z2214⟩,⟨Z3155,(R (R Z6902 u74 74) u77 77),Z3155,Z3155⟩⟩,⟨⟨Z739,Z4902,Z7530,Z739⟩,⟨(R u32 Z1630 32),Z5464,(R u32 Z1630 32),(R u32 Z1630 32)⟩,⟨(R Z2346 u77 77),Z6248,(R Z2346 u77 77),(R Z2346 u77 77)⟩,⟨Z3394,Z7055,Z3394,Z3394⟩⟩⟩,⟨⟨⟨Z161,Z3716,(R Z7208 u74 74),Z161⟩,⟨Z1083,Z5080,Z1083,Z1083⟩,⟨(R (R (R Z1896 u5 5) u33 33) u53 53),Z5712,(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R (R Z1896 u5 5) u33 33) u53 53)⟩,⟨(R u116 Z2660 116),Z6488,(R u116 Z2660 116),(R u116 Z2660 116)⟩⟩,⟨⟨(R (R Z326 u3 3) u5 5),Z4696,Z7319,(R (R Z326 u3 3) u5 5)⟩,⟨(R u96 Z1245 96),Z5189,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u48 Z2044 48),Z5956,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R Z2998 u114 114),(R Z6761 u74 74),(R Z2998 u114 114),(R Z2998 u114 114)⟩⟩,⟨⟨(R Z559 u73 73),Z4818,(R Z7444 u77 77),(R Z559 u73 73)⟩,⟨(R u89 Z1499 89),Z5313,(R u89 Z1499 89),(R u89 Z1499 89)⟩,⟨Z2239,Z6120,Z2239,Z2239⟩,⟨Z3207,Z6925,Z3207,Z3207⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4929,Z7604,(R u48 (R u32 Z793 32) 48)⟩,⟨(R u96 Z1652 96),Z5528,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2385 112),(R Z6302 u77 77),(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3465,(R (R Z7078 u77 77) u119 119),Z3465,Z3465⟩⟩⟩,⟨⟨⟨Z189,Z3826,(R Z7230 u74 74),Z189⟩,⟨(R u118 Z1131 118),Z5108,(R u118 Z1131 118),(R u118 Z1131 118)⟩,⟨Z1937,Z5766,Z1937,Z1937⟩,⟨(R u118 (R u113 Z2714 113) 118),Z6576,(R u118 (R u113 Z2714 113) 118),(R u118 (R u113 Z2714 113) 118)⟩⟩,⟨⟨Z348,Z4749,Z7353,Z348⟩,⟨Z1348,Z5221,Z1348,Z1348⟩,⟨Z2084,Z5998,Z2084,Z2084⟩,⟨(R Z3049 u121 121),(R Z6790 u77 77),(R Z3049 u121 121),(R Z3049 u121 121)⟩⟩,⟨⟨Z616,Z4851,(R Z7466 u77 77),Z616⟩,⟨(R u96 Z1546 96),Z5368,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u112 Z2275 112),Z6164,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨(R u48 (R u32 Z3280 32) 48),Z6975,(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨(R (R Z932 u81 81) u114 114),Z4975,Z7672,(R (R Z932 u81 81) u114 114)⟩,⟨Z1751,Z5562,Z1751,Z1751⟩,⟨(R u112 Z2428 112),(R Z6346 u77 77),(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3519,Z7129,Z3519,Z3519⟩⟩⟩,⟨⟨⟨Z267,Z3861,(R Z7262 u74 74),Z267⟩,⟨Z1167,Z5140,Z1167,Z1167⟩,⟨(R u118 Z1967 118),Z5823,(R u118 Z1967 118),(R u118 Z1967 118)⟩,⟨(R u118 (R Z2783 u114 114) 118),Z6652,(R u118 (R Z2783 u114 114) 118),(R u118 (R Z2783 u114 114) 118)⟩⟩,⟨⟨Z386,Z4769,(R Z7379 u119 119),Z386⟩,⟨(R u89 Z1398 89),Z5251,(R u89 Z1398 89),(R u89 Z1398 89)⟩,⟨Z2167,(R Z6042 u77 77),Z2167,Z2167⟩,⟨Z3108,Z6860,Z3108,Z3108⟩⟩,⟨⟨Z680,Z4876,Z7494,Z680⟩,⟨(R u32 Z1578 32),Z5406,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨Z2312,(R Z6202 u74 74),Z2312,Z2312⟩,⟨Z3337,(R Z7031 u119 119),Z3337,Z3337⟩⟩,⟨⟨(R Z985 u81 81),Z5030,Z7753,(R Z985 u81 81)⟩,⟨Z1800,Z5583,Z1800,Z1800⟩,⟨(R u48 Z2468 48),Z6392,(R u48 Z2468 48),(R u48 Z2468 48)⟩,⟨Z3617,Z7157,Z3617,Z3617⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z3642,(R (R Z7173 u74 74) u77 77),(R u65 Z23 65)⟩,⟨Z992,Z5045,Z7767,Z992⟩,⟨Z1813,Z5610,Z1813,Z1813⟩,⟨(R u112 Z2474 112),Z6404,(R u112 Z2474 112),(R u112 Z2474 112)⟩⟩,⟨⟨Z276,Z3867,(R Z7269 u74 74),Z276⟩,⟨Z1186,Z5145,Z1186,Z1186⟩,⟨Z1977,Z5828,Z1977,Z1977⟩,⟨Z2797,(R Z6700 u119 119),Z2797,Z2797⟩⟩,⟨⟨Z405,Z4774,(R Z7398 u77 77),Z405⟩,⟨Z1403,Z5261,Z1403,Z1403⟩,⟨Z2183,Z6052,Z2183,Z2183⟩,⟨(R (R Z3131 u53 53) u57 57),Z6868,(R (R Z3131 u53 53) u57 57),(R (R Z3131 u53 53) u57 57)⟩⟩,⟨⟨Z695,Z4882,Z7503,Z695⟩,⟨(R u96 Z1599 96),Z5417,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨Z2326,(R Z6222 u74 74),Z2326,Z2326⟩,⟨Z3357,(R Z7041 u74 74),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3670,(R (R Z7194 u74 74) u77 77),(R u65 Z125 65)⟩,⟨Z1036,Z5067,Z7815,Z1036⟩,⟨(R u116 Z1854 116),Z5689,(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R (R (R u113 (R Z2521 u81 81) 113) u114 114) u121 121),Z6456,(R (R (R u113 (R Z2521 u81 81) 113) u114 114) u121 121),(R (R (R u113 (R Z2521 u81 81) 113) u114 114) u121 121)⟩⟩,⟨⟨Z296,Z3883,(R Z7300 u77 77),Z296⟩,⟨(R u32 Z1218 32),Z5171,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R Z2024 u119 119),Z5864,(R Z2024 u119 119),(R Z2024 u119 119)⟩,⟨Z2962,Z6741,Z2962,Z2962⟩⟩,⟨⟨Z519,Z4795,(R Z7420 u77 77),Z519⟩,⟨(R u96 Z1450 96),Z5292,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2227,Z6098,Z2227,Z2227⟩,⟨(R Z3179 u54 54),(R Z6908 u74 74),(R Z3179 u54 54),(R Z3179 u54 54)⟩⟩,⟨⟨Z749,Z4909,(R Z7561 u119 119),Z749⟩,⟨(R u32 Z1640 32),Z5499,(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨(R u48 Z2352 48),Z6262,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3433,Z7061,Z3433,Z3433⟩⟩⟩,⟨⟨⟨Z177,Z3760,(R Z7215 u74 74),Z177⟩,⟨(R Z1094 u81 81),Z5087,(R Z1094 u81 81),(R Z1094 u81 81)⟩,⟨Z1906,Z5731,Z1906,Z1906⟩,⟨(R u116 Z2671 116),Z6542,(R u116 Z2671 116),(R u116 Z2671 116)⟩⟩,⟨⟨Z332,Z4734,Z7325,Z332⟩,⟨(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121),Z5198,(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1305 u73 73) u81 81) 89) u121 121)⟩,⟨(R u112 Z2058 112),Z5966,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z3018,Z6769,Z3018,Z3018⟩⟩,⟨⟨Z565,Z4823,(R Z7451 u77 77),Z565⟩,⟨(R Z1516 u77 77),Z5333,(R Z1516 u77 77),(R Z1516 u77 77)⟩,⟨(R u48 Z2248 48),Z6134,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3234,(R Z6936 u77 77),Z3234,Z3234⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4938,(R Z7648 u119 119),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u96 Z1657 96),Z5538,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u112 Z2390 112),(R Z6316 u77 77),(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3498,Z7088,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3831,(R Z7237 u74 74),(R u65 Z221 65)⟩,⟨(R u118 Z1139 118),Z5114,(R u118 Z1139 118),(R u118 Z1139 118)⟩,⟨Z1951,Z5785,Z1951,Z1951⟩,⟨(R u118 Z2763 118),Z6596,(R u118 Z2763 118),(R u118 Z2763 118)⟩⟩,⟨⟨Z353,Z4754,Z7360,Z353⟩,⟨Z1378,Z5229,Z1378,Z1378⟩,⟨(R (R Z2134 u73 73) u121 121),(R Z6016 u119 119),(R (R Z2134 u73 73) u121 121),(R (R Z2134 u73 73) u121 121)⟩,⟨(R Z3077 u52 52),Z6819,(R Z3077 u52 52),(R Z3077 u52 52)⟩⟩,⟨⟨(R u9 Z624 9),Z4859,(R Z7473 u77 77),(R u9 Z624 9)⟩,⟨(R u96 Z1557 96),Z5380,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u112 Z2286 112),(R (R Z6176 u74 74) u77 77),(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨(R u112 (R u96 Z3309 96) 112),Z7000,(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨(R (R Z957 u3 3) u17 17),Z4998,Z7738,(R (R Z957 u3 3) u17 17)⟩,⟨(R Z1762 u114 114),Z5570,(R Z1762 u114 114),(R Z1762 u114 114)⟩,⟨(R u112 Z2433 112),Z6356,(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3528,Z7136,Z3528,Z3528⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u73 73) u81 81),Z3649,(R Z7178 u74 74),(R (R (R u65 Z34 65) u73 73) u81 81)⟩,⟨(R Z1015 u52 52),Z5053,Z7775,(R Z1015 u52 52)⟩,⟨Z1818,Z5649,Z1818,Z1818⟩,⟨(R u112 Z2478 112),Z6416,(R u112 Z2478 112),(R u112 Z2478 112)⟩⟩,⟨⟨Z283,Z3871,(R Z7276 u74 74),Z283⟩,⟨(R Z1196 u119 119),Z5149,(R Z1196 u119 119),(R Z1196 u119 119)⟩,⟨Z1993,Z5833,Z1993,Z1993⟩,⟨(R (R Z2810 u51 51) u53 53),Z6708,(R (R Z2810 u51 51) u53 53),(R (R Z2810 u51 51) u53 53)⟩⟩,⟨⟨(R u9 (R u1 Z417 1) 9),Z4778,(R Z7403 u77 77),(R u9 (R u1 Z417 1) 9)⟩,⟨(R u32 Z1418 32),Z5266,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨Z2189,Z6064,Z2189,Z2189⟩,⟨Z3141,Z6889,Z3141,Z3141⟩⟩,⟨⟨(R Z721 u77 77),Z4887,Z7509,(R Z721 u77 77)⟩,⟨(R u96 Z1603 96),Z5424,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨Z2333,(R Z6230 u74 74),Z2333,Z2333⟩,⟨Z3380,(R Z7046 u74 74),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3680,(R (R Z7200 u74 74) u77 77),(R u65 Z129 65)⟩,⟨(R (R (R Z1067 u5 5) u17 17) u53 53),Z5071,Z7831,(R (R (R Z1067 u5 5) u17 17) u53 53)⟩,⟨(R u116 Z1860 116),Z5695,(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R u116 (R u113 Z2603 113) 116),Z6464,(R u116 (R u113 Z2603 113) 116),(R u116 (R u113 Z2603 113) 116)⟩⟩,⟨⟨Z300,Z4160,Z7307,Z300⟩,⟨(R u96 Z1232 96),Z5177,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R Z2028 u119 119),Z5870,(R Z2028 u119 119),(R Z2028 u119 119)⟩,⟨Z2985,(R Z6751 u74 74),Z2985,Z2985⟩⟩,⟨⟨Z531,Z4805,(R Z7425 u77 77),Z531⟩,⟨(R u96 Z1458 96),Z5304,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2231,Z6106,Z2231,Z2231⟩,⟨(R Z3184 u54 54),(R Z6914 u74 74),(R Z3184 u54 54),(R Z3184 u54 54)⟩⟩,⟨⟨(R Z771 u77 77),Z4916,Z7568,(R Z771 u77 77)⟩,⟨(R u96 Z1645 96),Z5507,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u48 Z2362 48),(R Z6280 u119 119),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3451,Z7067,Z3451,Z3451⟩⟩⟩,⟨⟨⟨Z182,Z3764,(R Z7220 u74 74),Z182⟩,⟨(R Z1121 u54 54),Z5097,(R Z1121 u54 54),(R Z1121 u54 54)⟩,⟨Z1918,Z5745,Z1918,Z1918⟩,⟨(R u116 (R Z2675 u114 114) 116),Z6560,(R u116 (R Z2675 u114 114) 116),(R u116 (R Z2675 u114 114) 116)⟩⟩,⟨⟨Z340,Z4740,Z7331,Z340⟩,⟨(R Z1330 u25 25),Z5203,(R Z1330 u25 25),(R Z1330 u25 25)⟩,⟨(R u112 Z2067 112),Z5978,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z3032,(R Z6780 u77 77),Z3032,Z3032⟩⟩,⟨⟨Z590,Z4830,(R (R Z7457 u77 77) u119 119),Z590⟩,⟨(R u32 Z1523 32),Z5353,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u48 Z2255 48),Z6142,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨(R Z3258 u119 119),(R (R Z6942 u77 77) u119 119),(R Z3258 u119 119),(R Z3258 u119 119)⟩⟩,⟨⟨(R u50 Z898 50),Z4946,Z7657,(R u50 Z898 50)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5547,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u48 Z2405 48),(R Z6324 u77 77),(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3505,Z7099,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3854,(R (R Z7253 u74 74) u119 119),(R u65 Z233 65)⟩,⟨Z1148,Z5128,Z1148,Z1148⟩,⟨(R u118 Z1956 118),Z5795,(R u118 Z1956 118),(R u118 Z1956 118)⟩,⟨(R u118 Z2770 118),(R Z6614 u119 119),(R u118 Z2770 118),(R u118 Z2770 118)⟩⟩,⟨⟨Z365,Z4761,(R Z7366 u119 119),Z365⟩,⟨(R Z1383 u25 25),Z5233,(R Z1383 u25 25),(R Z1383 u25 25)⟩,⟨Z2145,Z6026,Z2145,Z2145⟩,⟨(R u116 Z3087 116),(R Z6844 u119 119),(R u116 Z3087 116),(R u116 Z3087 116)⟩⟩,⟨⟨(R u9 Z631 9),Z4863,(R Z7486 u77 77),(R u9 Z631 9)⟩,⟨(R u96 Z1561 96),Z5395,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨Z2301,(R Z6184 u74 74),Z2301,Z2301⟩,⟨Z3322,Z7013,Z3322,Z3322⟩⟩,⟨⟨Z967,Z5014,(R Z7744 u119 119),Z967⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),Z5575,(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2437 112),Z6368,(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3572,(R Z7148 u119 119),Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z3656,(R (R Z7184 u74 74) u119 119),(R u65 Z67 65)⟩,⟨Z1021,Z5059,(R Z7791 u119 119),Z1021⟩,⟨(R Z1843 u52 52),Z5671,(R Z1843 u52 52),(R Z1843 u52 52)⟩,⟨(R u112 Z2482 112),Z6424,(R u112 Z2482 112),(R u112 Z2482 112)⟩⟩,⟨⟨Z288,Z3875,(R Z7290 u74 74),Z288⟩,⟨(R Z1200 u119 119),Z5155,(R Z1200 u119 119),(R Z1200 u119 119)⟩,⟨Z2002,Z5846,Z2002,Z2002⟩,⟨(R (R Z2866 u52 52) u54 54),(R Z6716 u77 77),(R (R Z2866 u52 52) u54 54),(R (R Z2866 u52 52) u54 54)⟩⟩,⟨⟨(R u9 Z460 9),Z4782,(R Z7409 u77 77),(R u9 Z460 9)⟩,⟨(R u32 Z1426 32),Z5277,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2205,Z6072,Z2205,Z2205⟩,⟨(R Z3152 u121 121),Z6894,(R Z3152 u121 121),(R Z3152 u121 121)⟩⟩,⟨⟨Z736,Z4897,Z7524,Z736⟩,⟨(R u96 Z1607 96),Z5453,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R Z2343 u77 77),Z6240,(R Z2343 u77 77),(R Z2343 u77 77)⟩,⟨Z3390,(R Z7052 u74 74),Z3390,Z3390⟩⟩⟩,⟨⟨⟨Z158,Z3712,(R Z7205 u74 74),Z158⟩,⟨Z1076,Z5076,Z1076,Z1076⟩,⟨Z1873,Z5704,Z1873,Z1873⟩,⟨(R u113 Z2616 113),(R Z6480 u119 119),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z320,Z4536,(R Z7316 u119 119),Z320⟩,⟨(R u96 Z1241 96),Z5185,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u48 Z2035 48),Z5907,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R (R Z2994 u114 114) u121 121),(R Z6756 u74 74),(R (R Z2994 u114 114) u121 121),(R (R Z2994 u114 114) u121 121)⟩⟩,⟨⟨Z548,Z4815,(R Z7431 u77 77),Z548⟩,⟨Z1481,Z5309,Z1481,Z1481⟩,⟨Z2236,Z6114,Z2236,Z2236⟩,⟨(R u118 Z3201 118),Z6922,(R u118 Z3201 118),(R u118 Z3201 118)⟩⟩,⟨⟨Z775,Z4923,(R Z7593 u119 119),Z775⟩,⟨(R u96 Z1649 96),Z5524,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2376 112),(R Z6296 u77 77),(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3460,(R Z7073 u77 77),Z3460,Z3460⟩⟩⟩,⟨⟨⟨Z186,Z3823,(R Z7226 u74 74),Z186⟩,⟨Z1127,Z5105,Z1127,Z1127⟩,⟨Z1923,Z5751,Z1923,Z1923⟩,⟨(R u116 (R Z2680 u114 114) 116),Z6570,(R u116 (R Z2680 u114 114) 116),(R u116 (R Z2680 u114 114) 116)⟩⟩,⟨⟨Z344,Z4745,Z7336,Z344⟩,⟨(R u89 Z1338 89),Z5208,(R u89 Z1338 89),(R u89 Z1338 89)⟩,⟨(R u112 Z2076 112),Z5992,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R Z3046 u121 121),(R Z6785 u77 77),(R Z3046 u121 121),(R Z3046 u121 121)⟩⟩,⟨⟨(R Z612 u74 74),Z4843,(R Z7461 u77 77),(R Z612 u74 74)⟩,⟨(R u32 Z1534 32),Z5361,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u112 Z2269 112),Z6158,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨(R Z3262 u119 119),Z6961,(R Z3262 u119 119),(R Z3262 u119 119)⟩⟩,⟨⟨Z923,Z4960,(R Z7669 u119 119),Z923⟩,⟨(R u50 Z1729 50),Z5559,(R u50 Z1729 50),(R u50 Z1729 50)⟩,⟨(R u48 Z2409 48),(R Z6340 u77 77),(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3514,Z7110,Z3514,Z3514⟩⟩⟩,⟨⟨⟨Z261,Z3858,(R Z7257 u74 74),Z261⟩,⟨Z1161,Z5136,Z1161,Z1161⟩,⟨(R u118 Z1962 118),Z5816,(R u118 Z1962 118),(R u118 Z1962 118)⟩,⟨(R u118 Z2780 118),Z6628,(R u118 Z2780 118),(R u118 Z2780 118)⟩⟩,⟨⟨Z378,Z4766,Z7370,Z378⟩,⟨(R u89 Z1390 89),Z5239,(R u89 Z1390 89),(R u89 Z1390 89)⟩,⟨Z2162,(R Z6036 u74 74),Z2162,Z2162⟩,⟨(R u116 Z3098 116),Z6849,(R u116 Z3098 116),(R u116 Z3098 116)⟩⟩,⟨⟨Z677,Z4868,Z7491,Z677⟩,⟨(R u32 Z1575 32),Z5401,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨Z2309,(R Z6196 u74 74),Z2309,Z2309⟩,⟨Z3331,Z7019,Z3331,Z3331⟩⟩,⟨⟨Z980,Z5019,(R Z7750 u119 119),Z980⟩,⟨Z1797,Z5580,Z1797,Z1797⟩,⟨(R u48 Z2460 48),Z6376,(R u48 Z2460 48),(R u48 Z2460 48)⟩,⟨Z3613,(R Z7154 u119 119),Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z3663,(R (R Z7189 u74 74) u77 77),(R u65 Z115 65)⟩,⟨Z1027,Z5063,Z7800,Z1027⟩,⟨(R u116 Z1847 116),Z5684,(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R u112 Z2487 112),Z6442,(R u112 Z2487 112),(R u112 Z2487 112)⟩⟩,⟨⟨Z292,Z3879,(R Z7295 u77 77),Z292⟩,⟨(R u32 Z1209 32),Z5165,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z2014,Z5856,Z2014,Z2014⟩,⟨Z2946,Z6734,Z2946,Z2946⟩⟩,⟨⟨Z478,Z4789,(R Z7414 u77 77),Z478⟩,⟨(R u96 Z1440 96),Z5287,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2217,(R Z6088 u119 119),Z2217,Z2217⟩,⟨(R Z3156 u121 121),(R Z6903 u74 74),(R Z3156 u121 121),(R Z3156 u121 121)⟩⟩,⟨⟨Z740,Z4903,Z7539,Z740⟩,⟨(R u32 Z1633 32),Z5472,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R Z2347 u77 77),Z6254,(R Z2347 u77 77),(R Z2347 u77 77)⟩,⟨Z3395,Z7056,Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u3 3),Z3738,(R (R Z7211 u74 74) u119 119),(R (R Z164 u2 2) u3 3)⟩,⟨(R Z1089 u81 81),Z5081,(R Z1089 u81 81),(R Z1089 u81 81)⟩,⟨(R (R (R Z1897 u5 5) u33 33) u53 53),Z5720,(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R (R Z1897 u5 5) u33 33) u53 53)⟩,⟨(R u116 Z2661 116),Z6492,(R u116 Z2661 116),(R u116 Z2661 116)⟩⟩,⟨⟨Z328,Z4708,Z7320,Z328⟩,⟨(R u96 Z1247 96),Z5192,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u48 Z2045 48),Z5958,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z2999,(R Z6762 u74 74),Z2999,Z2999⟩⟩,⟨⟨(R Z560 u73 73),Z4819,(R Z7445 u77 77),(R Z560 u73 73)⟩,⟨(R u89 Z1503 89),Z5322,(R u89 Z1503 89),(R u89 Z1503 89)⟩,⟨Z2240,Z6122,Z2240,Z2240⟩,⟨Z3211,Z6929,Z3211,Z3211⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4931,(R Z7614 u119 119),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u96 Z1653 96),Z5529,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2386 112),(R Z6304 u77 77),(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3467,(R Z7079 u77 77),Z3467,Z3467⟩⟩⟩,⟨⟨⟨Z190,Z3827,(R Z7231 u74 74),Z190⟩,⟨Z1133,Z5109,Z1133,Z1133⟩,⟨(R Z1945 u54 54),Z5767,(R Z1945 u54 54),(R Z1945 u54 54)⟩,⟨(R u113 Z2724 113),(R Z6586 u119 119),(R u113 Z2724 113),(R u113 Z2724 113)⟩⟩,⟨⟨Z349,Z4750,Z7354,Z349⟩,⟨Z1351,Z5224,Z1351,Z1351⟩,⟨(R (R Z2104 u33 33) u57 57),Z6000,(R (R Z2104 u33 33) u57 57),(R (R Z2104 u33 33) u57 57)⟩,⟨(R Z3051 u121 121),Z6793,(R Z3051 u121 121),(R Z3051 u121 121)⟩⟩,⟨⟨(R Z617 u74 74),Z4853,(R Z7467 u77 77),(R Z617 u74 74)⟩,⟨(R u96 Z1547 96),Z5374,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u112 Z2279 112),Z6168,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨(R u48 (R u32 Z3283 32) 48),Z6993,(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨(R (R Z933 u81 81) u114 114),Z4978,(R Z7684 u119 119),(R (R Z933 u81 81) u114 114)⟩,⟨Z1753,Z5563,Z1753,Z1753⟩,⟨(R u112 Z2429 112),(R Z6348 u77 77),(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3521,Z7130,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R (R Z268 u2 2) u5 5),Z3862,(R Z7263 u74 74),(R (R Z268 u2 2) u5 5)⟩,⟨Z1175,Z5141,Z1175,Z1175⟩,⟨Z1968,Z5824,Z1968,Z1968⟩,⟨(R u118 (R Z2785 u114 114) 118),(R Z6690 u119 119),(R u118 (R Z2785 u114 114) 118),(R u118 (R Z2785 u114 114) 118)⟩⟩,⟨⟨Z391,Z4770,Z7382,Z391⟩,⟨(R u89 Z1399 89),Z5252,(R u89 Z1399 89),(R u89 Z1399 89)⟩,⟨Z2168,(R Z6044 u77 77),Z2168,Z2168⟩,⟨Z3109,Z6862,Z3109,Z3109⟩⟩,⟨⟨Z681,Z4877,(R Z7497 u119 119),Z681⟩,⟨(R u32 Z1579 32),Z5407,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨Z2313,(R Z6206 u74 74),Z2313,Z2313⟩,⟨Z3339,(R Z7037 u74 74),Z3339,Z3339⟩⟩,⟨⟨(R Z986 u81 81),Z5032,(R Z7763 u119 119),(R Z986 u81 81)⟩,⟨Z1801,Z5584,Z1801,Z1801⟩,⟨(R u48 Z2469 48),Z6396,(R u48 Z2469 48),(R u48 Z2469 48)⟩,⟨Z3618,(R Z7167 u119 119),Z3618,Z3618⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3644,(R Z7174 u74 74),(R u65 Z24 65)⟩,⟨Z995,Z5049,Z7768,Z995⟩,⟨Z1814,Z5624,Z1814,Z1814⟩,⟨(R u112 Z2475 112),Z6410,(R u112 Z2475 112),(R u112 Z2475 112)⟩⟩,⟨⟨Z277,Z3868,(R Z7270 u74 74),Z277⟩,⟨Z1188,Z5146,Z1188,Z1188⟩,⟨Z1984,Z5829,Z1984,Z1984⟩,⟨Z2807,Z6702,Z2807,Z2807⟩⟩,⟨⟨(R u9 (R u1 Z408 1) 9),Z4775,(R Z7399 u77 77),(R u9 (R u1 Z408 1) 9)⟩,⟨Z1404,Z5263,Z1404,Z1404⟩,⟨(R Z2184 u74 74),Z6054,(R Z2184 u74 74),(R Z2184 u74 74)⟩,⟨Z3133,(R Z6880 u119 119),Z3133,Z3133⟩⟩,⟨⟨Z697,Z4883,Z7504,Z697⟩,⟨(R u96 Z1600 96),Z5420,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨Z2327,(R Z6224 u74 74),Z2327,Z2327⟩,⟨Z3359,(R Z7043 u74 74),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3672,(R (R Z7195 u74 74) u77 77),(R u65 Z126 65)⟩,⟨Z1042,Z5068,Z7816,Z1042⟩,⟨(R u116 Z1856 116),Z5691,(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨(R u50 (R u49 Z2530 49) 50),Z6458,(R u50 (R u49 Z2530 49) 50),(R u50 (R u49 Z2530 49) 50)⟩⟩,⟨⟨Z297,Z3884,(R (R Z7303 u77 77) u119 119),Z297⟩,⟨(R u32 Z1219 32),Z5172,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2025,Z5865,Z2025,Z2025⟩,⟨(R u50 Z2964 50),Z6745,(R u50 Z2964 50),(R u50 Z2964 50)⟩⟩,⟨⟨Z522,Z4797,(R Z7421 u77 77),Z522⟩,⟨(R u96 Z1451 96),Z5294,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2228,Z6100,Z2228,Z2228⟩,⟨(R Z3180 u54 54),(R Z6909 u74 74),(R Z3180 u54 54),(R Z3180 u54 54)⟩⟩,⟨⟨Z767,Z4910,Z7564,Z767⟩,⟨(R u32 Z1642 32),Z5501,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2359 48),Z6264,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3434,(R Z7064 u119 119),Z3434,Z3434⟩⟩⟩,⟨⟨⟨Z179,Z3761,(R Z7217 u74 74),Z179⟩,⟨Z1095,Z5088,Z1095,Z1095⟩,⟨Z1907,Z5733,Z1907,Z1907⟩,⟨(R u116 Z2672 116),Z6544,(R u116 Z2672 116),(R u116 Z2672 116)⟩⟩,⟨⟨Z333,Z4735,(R Z7328 u119 119),Z333⟩,⟨(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121),Z5200,(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121),(R (R u89 (R (R Z1306 u73 73) u81 81) 89) u121 121)⟩,⟨(R u112 Z2061 112),Z5968,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R (R Z3020 u51 51) u57 57),Z6772,(R (R Z3020 u51 51) u57 57),(R (R Z3020 u51 51) u57 57)⟩⟩,⟨⟨Z567,Z4824,(R Z7452 u77 77),Z567⟩,⟨(R u32 Z1520 32),Z5338,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u48 Z2249 48),Z6136,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3235,(R Z6937 u77 77),Z3235,Z3235⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4940,Z7649,(R u112 (R u96 Z823 96) 112)⟩,⟨(R u96 Z1658 96),Z5540,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨Z2401,(R Z6318 u77 77),Z2401,Z2401⟩,⟨Z3500,Z7092,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3832,(R Z7248 u74 74),(R u65 Z226 65)⟩,⟨(R u118 Z1140 118),Z5116,(R u118 Z1140 118),(R u118 Z1140 118)⟩,⟨(R u118 Z1953 118),Z5788,(R u118 Z1953 118),(R u118 Z1953 118)⟩,⟨(R u118 Z2764 118),Z6598,(R u118 Z2764 118),(R u118 Z2764 118)⟩⟩,⟨⟨Z354,Z4757,Z7361,Z354⟩,⟨Z1380,Z5230,Z1380,Z1380⟩,⟨(R (R Z2135 u73 73) u121 121),Z6020,(R (R Z2135 u73 73) u121 121),(R (R Z2135 u73 73) u121 121)⟩,⟨(R Z3078 u52 52),Z6821,(R Z3078 u52 52),(R Z3078 u52 52)⟩⟩,⟨⟨(R u9 Z625 9),Z4860,(R (R Z7483 u77 77) u119 119),(R u9 Z625 9)⟩,⟨(R u96 Z1558 96),Z5390,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u112 Z2287 112),(R Z6178 u74 74),(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨(R u112 (R u96 Z3310 96) 112),Z7001,(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z5001,Z7739,(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨(R Z1763 u114 114),Z5571,(R Z1763 u114 114),(R Z1763 u114 114)⟩,⟨(R u112 Z2434 112),Z6362,(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3531,Z7138,Z3531,Z3531⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3651,(R Z7179 u74 74),(R u65 Z62 65)⟩,⟨Z1016,Z5056,(R Z7778 u119 119),Z1016⟩,⟨Z1822,Z5652,Z1822,Z1822⟩,⟨(R u112 Z2479 112),Z6418,(R u112 Z2479 112),(R u112 Z2479 112)⟩⟩,⟨⟨Z285,Z3872,(R Z7277 u74 74),Z285⟩,⟨(R Z1197 u119 119),Z5150,(R Z1197 u119 119),(R Z1197 u119 119)⟩,⟨Z1994,Z5834,Z1994,Z1994⟩,⟨(R (R Z2813 u51 51) u53 53),Z6712,(R (R Z2813 u51 51) u53 53),(R (R Z2813 u51 51) u53 53)⟩⟩,⟨⟨(R u9 (R u1 Z421 1) 9),Z4779,(R Z7404 u77 77),(R u9 (R u1 Z421 1) 9)⟩,⟨(R u32 Z1419 32),Z5267,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2197,Z6066,Z2197,Z2197⟩,⟨Z3146,Z6891,Z3146,Z3146⟩⟩,⟨⟨(R Z723 u74 74),Z4888,Z7511,(R Z723 u74 74)⟩,⟨(R u96 Z1604 96),Z5425,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨Z2335,(R Z6232 u74 74),Z2335,Z2335⟩,⟨Z3384,(R (R Z7049 u74 74) u119 119),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3704,(R (R Z7201 u74 74) u77 77),(R u65 Z130 65)⟩,⟨(R (R (R Z1068 u5 5) u17 17) u53 53),Z5072,Z7832,(R (R (R Z1068 u5 5) u17 17) u53 53)⟩,⟨(R u116 Z1863 116),Z5696,(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨(R u116 (R u113 Z2604 113) 116),Z6466,(R u116 (R u113 Z2604 113) 116),(R u116 (R u113 Z2604 113) 116)⟩⟩,⟨⟨Z308,Z4224,Z7308,Z308⟩,⟨(R u96 Z1235 96),Z5179,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R Z2029 u119 119),Z5871,(R Z2029 u119 119),(R Z2029 u119 119)⟩,⟨Z2988,(R Z6752 u74 74),Z2988,Z2988⟩⟩,⟨⟨Z544,Z4807,(R Z7426 u77 77),Z544⟩,⟨Z1466,Z5305,Z1466,Z1466⟩,⟨Z2232,Z6108,Z2232,Z2232⟩,⟨(R u118 Z3189 118),(R Z6915 u74 74),(R u118 Z3189 118),(R u118 Z3189 118)⟩⟩,⟨⟨(R Z772 u77 77),Z4917,Z7570,(R Z772 u77 77)⟩,⟨(R u96 Z1646 96),Z5508,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u48 Z2363 48),Z6282,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3452,(R Z7068 u77 77),Z3452,Z3452⟩⟩⟩,⟨⟨⟨Z183,Z3820,(R (R Z7223 u74 74) u119 119),Z183⟩,⟨Z1122,Z5100,Z1122,Z1122⟩,⟨Z1919,Z5746,Z1919,Z1919⟩,⟨(R u116 (R Z2676 u114 114) 116),Z6564,(R u116 (R Z2676 u114 114) 116),(R u116 (R Z2676 u114 114) 116)⟩⟩,⟨⟨Z341,Z4741,Z7333,Z341⟩,⟨Z1333,Z5204,Z1333,Z1333⟩,⟨(R u112 Z2070 112),Z5980,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z3034,(R Z6781 u77 77),Z3034,Z3034⟩⟩,⟨⟨Z591,Z4833,(R Z7458 u77 77),Z591⟩,⟨(R u32 Z1531 32),Z5356,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u48 Z2259 48),Z6144,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨(R Z3259 u119 119),(R Z6943 u77 77),(R Z3259 u119 119),(R Z3259 u119 119)⟩⟩,⟨⟨(R (R Z904 u2 2) u17 17),Z4948,(R Z7663 u119 119),(R (R Z904 u2 2) u17 17)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5549,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u48 Z2406 48),(R (R Z6334 u77 77) u119 119),(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3506,(R Z7103 u119 119),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3855,(R Z7254 u74 74),(R u65 Z239 65)⟩,⟨Z1154,Z5131,Z1154,Z1154⟩,⟨Z1957,Z5810,Z1957,Z1957⟩,⟨(R u118 Z2774 118),(R Z6616 u119 119),(R u118 Z2774 118),(R u118 Z2774 118)⟩⟩,⟨⟨Z366,Z4762,Z7367,Z366⟩,⟨Z1385,Z5234,Z1385,Z1385⟩,⟨Z2155,Z6030,Z2155,Z2155⟩,⟨(R u116 Z3092 116),Z6846,(R u116 Z3092 116),(R u116 Z3092 116)⟩⟩,⟨⟨Z634,Z4864,(R Z7487 u77 77),Z634⟩,⟨Z1572,Z5396,Z1572,Z1572⟩,⟨Z2303,(R Z6186 u74 74),Z2303,Z2303⟩,⟨Z3324,Z7014,Z3324,Z3324⟩⟩,⟨⟨Z968,Z5015,Z7745,Z968⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),Z5576,(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨(R u48 Z2456 48),Z6370,(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3575,Z7149,Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z3658,(R Z7185 u74 74),(R u65 Z68 65)⟩,⟨(R u116 Z1022 116),Z5060,Z7794,(R u116 Z1022 116)⟩,⟨(R Z1844 u52 52),Z5680,(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨(R u112 Z2483 112),(R Z6434 u119 119),(R u112 Z2483 112),(R u112 Z2483 112)⟩⟩,⟨⟨Z289,Z3876,(R Z7291 u74 74),Z289⟩,⟨Z1201,Z5156,Z1201,Z1201⟩,⟨Z2004,Z5848,Z2004,Z2004⟩,⟨(R u118 (R u116 Z2878 116) 118),Z6723,(R u118 (R u116 Z2878 116) 118),(R u118 (R u116 Z2878 116) 118)⟩⟩,⟨⟨Z471,Z4783,(R Z7410 u77 77),Z471⟩,⟨(R u32 Z1430 32),Z5280,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2208,Z6074,Z2208,Z2208⟩,⟨(R Z3153 u121 121),(R Z6897 u119 119),(R Z3153 u121 121),(R Z3153 u121 121)⟩⟩,⟨⟨Z737,Z4899,(R Z7527 u119 119),Z737⟩,⟨(R u96 Z1608 96),Z5459,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R Z2344 u77 77),Z6244,(R Z2344 u77 77),(R Z2344 u77 77)⟩,⟨Z3392,(R Z7053 u77 77),Z3392,Z3392⟩⟩⟩,⟨⟨⟨Z159,Z3713,(R Z7206 u74 74),Z159⟩,⟨Z1077,Z5077,Z1077,Z1077⟩,⟨(R (R Z1893 u5 5) u33 33),Z5706,(R (R Z1893 u5 5) u33 33),(R (R Z1893 u5 5) u33 33)⟩,⟨(R u113 Z2617 113),Z6482,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R (R Z321 u3 3) u5 5),Z4596,Z7317,(R (R Z321 u3 3) u5 5)⟩,⟨(R u96 Z1242 96),Z5186,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u48 Z2038 48),(R Z5938 u119 119),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R (R Z2996 u114 114) u121 121),(R Z6757 u74 74),(R (R Z2996 u114 114) u121 121),(R (R Z2996 u114 114) u121 121)⟩⟩,⟨⟨Z557,Z4816,(R Z7432 u77 77),Z557⟩,⟨Z1486,Z5311,Z1486,Z1486⟩,⟨Z2237,Z6116,Z2237,Z2237⟩,⟨(R u118 Z3202 118),Z6923,(R u118 Z3202 118),(R u118 Z3202 118)⟩⟩,⟨⟨Z777,Z4926,Z7595,Z777⟩,⟨(R u96 Z1650 96),Z5525,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2377 112),(R Z6298 u77 77),(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3462,(R Z7074 u77 77),Z3462,Z3462⟩⟩⟩,⟨⟨⟨Z187,Z3824,(R Z7228 u74 74),Z187⟩,⟨(R u118 Z1128 118),Z5106,(R u118 Z1128 118),(R u118 Z1128 118)⟩,⟨Z1924,Z5752,Z1924,Z1924⟩,⟨(R u118 (R u113 Z2712 113) 118),Z6572,(R u118 (R u113 Z2712 113) 118),(R u118 (R u113 Z2712 113) 118)⟩⟩,⟨⟨Z345,Z4746,(R Z7339 u119 119),Z345⟩,⟨(R u89 Z1340 89),Z5211,(R u89 Z1340 89),(R u89 Z1340 89)⟩,⟨Z2079,Z5994,Z2079,Z2079⟩,⟨(R Z3047 u121 121),(R Z6786 u77 77),(R Z3047 u121 121),(R Z3047 u121 121)⟩⟩,⟨⟨(R Z613 u74 74),Z4847,(R (R Z7464 u77 77) u119 119),(R Z613 u74 74)⟩,⟨(R u32 Z1535 32),Z5362,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u112 Z2273 112),Z6159,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3264,(R Z6967 u119 119),Z3264,Z3264⟩⟩,⟨⟨Z926,Z4969,Z7670,Z926⟩,⟨(R (R Z1734 u2 2) u33 33),Z5560,(R (R Z1734 u2 2) u33 33),(R (R Z1734 u2 2) u33 33)⟩,⟨(R u48 Z2410 48),(R Z6342 u77 77),(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3515,(R Z7114 u119 119),Z3515,Z3515⟩⟩⟩,⟨⟨⟨Z262,Z3859,(R Z7258 u74 74),Z262⟩,⟨Z1164,Z5137,Z1164,Z1164⟩,⟨Z1963,Z5817,Z1963,Z1963⟩,⟨(R u118 (R Z2781 u114 114) 118),(R Z6640 u119 119),(R u118 (R Z2781 u114 114) 118),(R u118 (R Z2781 u114 114) 118)⟩⟩,⟨⟨Z379,Z4767,(R Z7373 u119 119),Z379⟩,⟨Z1395,Z5242,Z1395,Z1395⟩,⟨Z2164,Z6038,Z2164,Z2164⟩,⟨Z3101,Z6856,Z3101,Z3101⟩⟩,⟨⟨Z678,Z4870,Z7492,Z678⟩,⟨(R u32 Z1576 32),Z5402,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨Z2310,(R Z6198 u74 74),Z2310,Z2310⟩,⟨Z3333,Z7020,Z3333,Z3333⟩⟩,⟨⟨(R Z983 u81 81),Z5020,Z7751,(R Z983 u81 81)⟩,⟨Z1798,Z5581,Z1798,Z1798⟩,⟨(R u48 Z2462 48),(R Z6386 u119 119),(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3615,Z7155,Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z116 65),Z3665,(R (R Z7190 u74 74) u77 77),(R u65 Z116 65)⟩,⟨(R u116 Z1028 116),Z5064,Z7801,(R u116 Z1028 116)⟩,⟨Z1848,Z5685,Z1848,Z1848⟩,⟨(R u113 Z2511 113),Z6444,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z293,Z3880,(R Z7297 u77 77),Z293⟩,⟨(R u32 Z1210 32),Z5166,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z2016,Z5858,Z2016,Z2016⟩,⟨(R u50 Z2957 50),Z6735,(R u50 Z2957 50),(R u50 Z2957 50)⟩⟩,⟨⟨Z512,Z4791,(R Z7415 u77 77),Z512⟩,⟨(R u96 Z1444 96),Z5288,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2219,Z6090,Z2219,Z2219⟩,⟨(R Z3157 u121 121),(R Z6904 u74 74),(R Z3157 u121 121),(R Z3157 u121 121)⟩⟩,⟨⟨Z742,Z4904,Z7543,Z742⟩,⟨(R u32 Z1636 32),Z5483,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u48 Z2349 48),Z6256,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3397,Z7058,Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u3 3),Z3756,(R Z7212 u74 74),(R (R Z165 u2 2) u3 3)⟩,⟨(R Z1090 u81 81),Z5082,(R Z1090 u81 81),(R Z1090 u81 81)⟩,⟨Z1899,Z5724,Z1899,Z1899⟩,⟨(R u116 Z2662 116),Z6534,(R u116 Z2662 116),(R u116 Z2662 116)⟩⟩,⟨⟨Z329,Z4720,Z7322,Z329⟩,⟨(R u89 Z1281 89),Z5193,(R u89 Z1281 89),(R u89 Z1281 89)⟩,⟨(R u48 Z2047 48),Z5960,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z3005,(R Z6763 u74 74),Z3005,Z3005⟩⟩,⟨⟨(R Z561 u73 73),Z4820,(R Z7446 u77 77),(R Z561 u73 73)⟩,⟨(R u89 Z1505 89),Z5328,(R u89 Z1505 89),(R u89 Z1505 89)⟩,⟨Z2241,Z6124,Z2241,Z2241⟩,⟨Z3222,(R Z6932 u77 77),Z3222,Z3222⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4932,(R Z7629 u119 119),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u96 Z1654 96),Z5531,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2387 112),(R Z6310 u77 77),(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3488,Z7082,Z3488,Z3488⟩⟩⟩,⟨⟨⟨Z191,Z3828,(R (R Z7234 u74 74) u119 119),Z191⟩,⟨(R u118 Z1134 118),Z5110,(R u118 Z1134 118),(R u118 Z1134 118)⟩,⟨Z1946,Z5770,Z1946,Z1946⟩,⟨(R u113 Z2725 113),(R Z6588 u119 119),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z350,Z4751,Z7355,Z350⟩,⟨(R Z1359 u74 74),Z5225,(R Z1359 u74 74),(R Z1359 u74 74)⟩,⟨Z2110,Z6002,Z2110,Z2110⟩,⟨Z3052,Z6804,Z3052,Z3052⟩⟩,⟨⟨(R u9 Z619 9),Z4854,(R (R Z7470 u77 77) u119 119),(R u9 Z619 9)⟩,⟨(R u96 Z1548 96),Z5375,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u112 Z2280 112),(R Z6170 u74 74),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨(R u48 (R u32 Z3284 32) 48),Z6994,(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨(R (R Z934 u81 81) u114 114),Z4981,Z7733,(R (R Z934 u81 81) u114 114)⟩,⟨Z1756,Z5564,Z1756,Z1756⟩,⟨(R u112 Z2430 112),Z6350,(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3522,(R Z7133 u119 119),Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R (R Z269 u2 2) u5 5),Z3863,(R Z7264 u74 74),(R (R Z269 u2 2) u5 5)⟩,⟨Z1177,Z5142,Z1177,Z1177⟩,⟨(R u118 Z1969 118),Z5825,(R u118 Z1969 118),(R u118 Z1969 118)⟩,⟨(R u118 (R Z2786 u114 114) 118),(R Z6692 u119 119),(R u118 (R Z2786 u114 114) 118),(R u118 (R Z2786 u114 114) 118)⟩⟩,⟨⟨Z401,Z4771,(R Z7392 u119 119),Z401⟩,⟨(R u89 Z1400 89),Z5254,(R u89 Z1400 89),(R u89 Z1400 89)⟩,⟨Z2170,Z6046,Z2170,Z2170⟩,⟨Z3115,(R Z6865 u119 119),Z3115,Z3115⟩⟩,⟨⟨Z688,Z4878,Z7498,Z688⟩,⟨(R u32 Z1580 32),Z5411,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨Z2314,(R Z6208 u74 74),Z2314,Z2314⟩,⟨Z3341,(R (R Z7038 u74 74) u77 77),Z3341,Z3341⟩⟩,⟨⟨(R Z988 u81 81),Z5035,(R Z7764 u119 119),(R Z988 u81 81)⟩,⟨Z1809,Z5585,Z1809,Z1809⟩,⟨(R u48 Z2471 48),Z6398,(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3619,(R Z7169 u119 119),Z3619,Z3619⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37870 ok37870)
