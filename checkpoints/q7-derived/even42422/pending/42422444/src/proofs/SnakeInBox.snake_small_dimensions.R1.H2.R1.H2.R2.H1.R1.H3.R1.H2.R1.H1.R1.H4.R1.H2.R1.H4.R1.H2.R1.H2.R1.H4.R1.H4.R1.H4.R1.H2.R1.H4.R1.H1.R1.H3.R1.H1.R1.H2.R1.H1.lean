import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1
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
private def s37371 : Store4 := (node (node (node (node (node (node (lf 1138821) (lf 3440961) (lf 84669643440154) (lf 1138821)) (node (lf 1433647) (lf 7822230220953321111580) (lf 1433647) (lf 1433647)) (node (lf 122609439695047) (lf 17247387668) (lf 122609439695047) (lf 122609439695047)) (node (lf 16107765928) (lf 693631311247785996) (lf 16107765928) (lf 16107765928))) (node (node (lf 43433863667727) (lf 3424633) (lf 9002893903664964468772) (lf 43433863667727)) (node (lf 8120639543) (lf 8043618172535514284062) (lf 8120639543) (lf 8120639543)) (node (lf 102762974726248130400518164) (lf 1157559255659610148) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 136905641320629) (lf 9002749776382260445198) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 13745439023113) (lf 9297861653864642740240) (lf 135247849947178) (lf 13745439023113)) (node (lf 8523341855) (lf 9298140892434703007788) (lf 8523341855) (lf 8523341855)) (node (lf 16711885013) (lf 909804095508938760) (lf 16711885013) (lf 16711885013)) (node (lf 138005018534075) (lf 3355787284) (lf 138005018534075) (lf 138005018534075))) (node (node (lf 87421577519247) (lf 8043492068447412797464) (lf 9224471022924181962820) (lf 87421577519247)) (node (lf 12101460473106039095304) (lf 8657207304) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 14832738461) (lf 108856349114376) (lf 14832738461) (lf 14832738461)) (node (lf 3375377) (lf 9076536757075279380502) (lf 3375377) (lf 3375377)))) (node (node (node (lf 581655) (lf 3244363) (lf 9002893898167406329882) (lf 581655)) (node (lf 7583703085) (lf 7600959364060951412764) (lf 7583703085) (lf 7583703085)) (node (lf 5436465229) (lf 738678859641421846) (lf 5436465229) (lf 5436465229)) (node (lf 13429788193594314162220) (lf 891789696731332620) (lf 13429788193594314162220) (lf 13429788193594314162220))) (node (node (lf 26939175837705) (lf 3473789) (lf 945846088949710884) (lf 26939175837705)) (node (lf 1531963) (lf 9298140884738121613342) (lf 1531963) (lf 1531963)) (node (lf 65426915254295) (lf 17247862834) (lf 65426915254295) (lf 65426915254295)) (node (lf 69826975031351) (lf 1071934784022134798) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 1270046982769180699) (lf 7527046280379342618640) (lf 1071965570347876402) (lf 1270046982769180699)) (node (lf 1056817) (lf 7896044232040197341236) (lf 1056817) (lf 1056817)) (node (lf 50033349713947) (lf 84664140333064) (lf 50033349713947) (lf 50033349713947)) (node (lf 114852675792886373586534460) (lf 135247849472020) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 1319065) (lf 7379517368183718068248) (lf 9002956974950468698186) (lf 1319065)) (node (lf 120410416455883) (lf 135250735710216) (lf 120410416455883) (lf 120410416455883)) (node (lf 14967070879) (lf 137447141163016) (lf 14967070879) (lf 14967070879)) (node (lf 3490073) (lf 82470620250134) (lf 3490073) (lf 3490073)))) (node (node (node (lf 24740957921293) (lf 3391829) (lf 1071941381092376602) (lf 24740957921293)) (node (lf 168228903354419) (lf 6862963501421172195358) (lf 168228903354419) (lf 168228903354419)) (node (lf 14027432081) (lf 88521021210650) (lf 14027432081) (lf 14027432081)) (node (lf 140203773485263) (lf 9224281840953506480140) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 115459056910483) (lf 878296495940796446) (lf 7248166954) (lf 115459056910483)) (node (lf 137451571470490) (lf 7527055302971760164908) (lf 137451571470490) (lf 137451571470490)) (node (lf 135804250415255) (lf 1107993271278157892) (lf 135804250415255) (lf 135804250415255)) (node (lf 1117028513516011702) (lf 9002920913168100835342) (lf 1117028513516011702) (lf 1117028513516011702))) (node (node (lf 8043618172539944263826) (lf 7600896307069098344464) (lf 135247849947186) (lf 8043618172539944263826)) (node (lf 2105505) (lf 8043681238323460374586) (lf 2105505) (lf 2105505)) (node (lf 138003676356811) (lf 909809593067159560) (lf 138003676356811) (lf 138003676356811)) (node (lf 115457138711704186634616894) (lf 945866977925742612) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 1491118) (lf 6346391615862070296604) (lf 1126030756914511980) (lf 1491118)) (node (lf 44535388872717) (lf 945844441829752844) (lf 44535388872717) (lf 44535388872717)) (node (lf 106390194915959185433296928) (lf 1071967769371164680) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3473695) (lf 8781541974282720559126) (lf 3473695) (lf 3473695)))) (node (node (node (lf 112710479093893) (lf 3539297) (lf 1107975676205809700) (lf 112710479093893)) (node (lf 134153036562613) (lf 6862999530218191224862) (lf 134153036562613) (lf 134153036562613)) (node (lf 133605361377491) (lf 90170758414372) (lf 133605361377491) (lf 133605361377491)) (node (lf 16174948529) (lf 675618012786769934) (lf 16174948529) (lf 16174948529))) (node (node (lf 5838725143) (lf 7600743184681767469072) (lf 1071965570347876394) (lf 5838725143)) (node (lf 12685058221) (lf 7527109346167288709164) (lf 12685058221) (lf 12685058221)) (node (lf 1777753) (lf 1071972170840522834) (lf 1777753) (lf 1777753)) (node (lf 69827377979483) (lf 84665214124052) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 121508719730843) (lf 8043744265628499492880) (lf 9002920942854914785348) (lf 121508719730843)) (node (lf 954873085387358340) (lf 9372081008709192351820) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 8389369947) (lf 1098962979258581000) (lf 8389369947) (lf 8389369947)) (node (lf 2105593) (lf 7305604289999667413014) (lf 2105593) (lf 2105593))) (node (node (lf 26941055131685) (lf 7379454319987958022172) (lf 26941055131685) (lf 26941055131685)) (node (lf 990906280989720716) (lf 909815644944941070) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 1990891) (lf 7748272099076415275020) (lf 1990891) (lf 1990891)) (node (lf 3506477) (lf 738675004102967322) (lf 3506477) (lf 3506477))))) (node (node (node (node (lf 1597579) (lf 3547567) (lf 882790193923768346) (lf 1597579)) (node (lf 11879702671) (lf 8043600157037493141532) (lf 11879702671) (lf 11879702671)) (node (lf 131405532717199) (lf 108860308766740) (lf 131405532717199) (lf 131405532717199)) (node (lf 16040943819) (lf 738667308058443788) (lf 16040943819) (lf 16040943819))) (node (node (lf 113810124972175) (lf 3539321) (lf 7748524313849688014884) (lf 113810124972175)) (node (lf 8120639529) (lf 9371783745845017919518) (lf 8120639529) (lf 8120639529)) (node (lf 134705007206611) (lf 10804936746) (lf 134705007206611) (lf 134705007206611)) (node (lf 139104933028021) (lf 882783596853936142) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 84628054252200188107210760) (lf 6862900443329807499280) (lf 1126035154961088554) (lf 84628054252200188107210760)) (node (lf 12819292335) (lf 7379508373079091216430) (lf 12819292335) (lf 12819292335)) (node (lf 16711884953) (lf 675618010907656200) (lf 16711884953) (lf 16711884953)) (node (lf 9372081034555501002938) (lf 115454224187412) (lf 9372081034555501002938) (lf 9372081034555501002938))) (node (node (lf 122606218043535) (lf 6641602569237720039448) (lf 9002920943954426413126) (lf 122606218043535)) (node (lf 13490512069) (lf 90170758299656) (lf 13490512069) (lf 13490512069)) (node (lf 6376087631) (lf 130849266024456) (lf 6376087631) (lf 6376087631)) (node (lf 3490065) (lf 891795194289405974) (lf 3490065) (lf 3490065)))) (node (node (node (lf 4899151881) (lf 3391821) (lf 7748524308352129875994) (lf 4899151881)) (node (lf 11879702701) (lf 8043735265026314502172) (lf 11879702701) (lf 11879702701)) (node (lf 5436448841) (lf 891801246972297238) (lf 5436448841) (lf 5436448841)) (node (lf 62129856700463) (lf 7305793435686459179020) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 82209907429036952849072140) (lf 3383707) (lf 9224317882944665042980) (lf 82209907429036952849072140)) (node (lf 67624193450011) (lf 9372026940224896368670) (lf 67624193450011) (lf 67624193450011)) (node (lf 65426781003847) (lf 141303619682354) (lf 65426781003847) (lf 65426781003847)) (node (lf 1684415537855774774) (lf 7453367389375915655182) (lf 1684415537855774774) (lf 1684415537855774774))) (node (node (lf 87421711769747) (lf 8043555114444149587984) (lf 945866977925742642) (lf 87421711769747)) (node (lf 1564849) (lf 9371864822732938641460) (lf 1564849) (lf 1564849)) (node (lf 104576584825608357357961242) (lf 107756703088648) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 139104664395965) (lf 945863679390810132) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 1315079681447624741) (lf 7822257240352062128152) (lf 1107996566927278154) (lf 1315079681447624741)) (node (lf 8634058124478226456770) (lf 76974471151628) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 17114587343) (lf 107759387836424) (lf 17114587343) (lf 17114587343)) (node (lf 3277083) (lf 1125982378402398230) (lf 3277083) (lf 3277083)))) (node (node (node (lf 1206988891270283277) (lf 3539287) (lf 9003083049351756234778) (lf 1206988891270283277)) (node (lf 31339638579237) (lf 8855211861385427648542) (lf 31339638579237) (lf 31339638579237)) (node (lf 8855378520966094717072) (lf 909815645750247450) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 1144046262788374734) (lf 1098955282677858316) (lf 1144046262788374734) (lf 1144046262788374734))) (node (node (lf 46732801187861) (lf 981891931754414110) (lf 137447141163050) (lf 46732801187861)) (node (lf 4094124077) (lf 7379508371979579588652) (lf 4094124077) (lf 4094124077)) (node (lf 118211661586583) (lf 108862456561734) (lf 118211661586583) (lf 118211661586583)) (node (lf 66528440393817) (lf 1125977980356362254) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 1286173) (lf 9371783738148436525072) (lf 1126034055449444402) (lf 1286173)) (node (lf 1663171) (lf 8043735281518988918842) (lf 1663171) (lf 1663171)) (node (lf 120410684874907) (lf 1098960780235292680) (lf 120410684874907) (lf 120410684874907)) (node (lf 9445881521099734106334) (lf 1126010965704917012) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 11879653541) (lf 6862900449926877265948) (lf 11879653541) (lf 11879653541)) (node (lf 114912724082885) (lf 1098966829160628236) (lf 114912724082885) (lf 114912724082885)) (node (lf 2105567) (lf 115455969345544) (lf 2105567) (lf 2105567)) (node (lf 3227941) (lf 909809595349286934) (lf 3227941) (lf 3227941)))) (node (node (node (lf 7526974222789667537028) (lf 3309935) (lf 909817289648783396) (lf 7526974222789667537028)) (node (lf 1499191) (lf 7896017198347805163550) (lf 1499191) (lf 1499191)) (node (lf 8929188018558074372242) (lf 1157532867380150308) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16443662547) (lf 6051225688587089690638) (lf 16443662547) (lf 16443662547))) (node (node (lf 100615985504407) (lf 6346382602065745772560) (lf 945866977925742634) (lf 100615985504407)) (node (lf 16980091053) (lf 9371783753541599313964) (lf 16980091053) (lf 16980091053)) (node (lf 5973401625) (lf 1108000967859552338) (lf 5973401625) (lf 5973401625)) (node (lf 1702429936701104218) (lf 909811792090447892) (lf 1702429936701104218) (lf 1702429936701104218))) (node (node (lf 1302559) (lf 9372080975723843518480) (lf 8781596042767016542276) (lf 1302559)) (node (lf 5302198343) (lf 9372026973210245202010) (lf 5302198343) (lf 5302198343)) (node (lf 6241820701) (lf 90163309215752) (lf 6241820701) (lf 6241820701)) (node (lf 3416479) (lf 9002704744784033169430) (lf 3416479) (lf 3416479))) (node (node (lf 59927477723179) (lf 8043555121041219354652) (lf 59927477723179) (lf 59927477723179)) (node (lf 52232104534087) (lf 1098966829294845966) (lf 52232104534087) (lf 52232104534087)) (node (lf 958573) (lf 891789696731086860) (lf 958573) (lf 958573)) (node (lf 3195187) (lf 7453223280784909303834) (lf 3195187) (lf 3195187))))) (node (node (node (node (lf 13221601413) (lf 3342661) (lf 84669643505690) (lf 13221601413)) (node (lf 16040583343) (lf 7600896313666168111132) (lf 16040583343) (lf 16040583343)) (node (lf 131406606491791) (lf 10805411860) (lf 131406606491791) (lf 131406606491791)) (node (lf 7584194637) (lf 7748371178268217606156) (lf 7584194637) (lf 7584194637))) (node (node (lf 783713206245908618) (lf 3244411) (lf 9076689887159191650340) (lf 783713206245908618)) (node (lf 12416639129) (lf 8043708244528061857822) (lf 12416639129) (lf 12416639129)) (node (lf 9003002018649834406084) (lf 10805411882) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 1135043461982863540) (lf 78072573673486) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 972878685320454294) (lf 8043492064049366286352) (lf 107759387836466) (lf 972878685320454294)) (node (lf 17114325167) (lf 8855364992568851546158) (lf 17114325167) (lf 17114325167)) (node (lf 67626206978075) (lf 78068681129992) (lf 67626206978075) (lf 67626206978075)) (node (lf 2072701) (lf 135247849406484) (lf 2072701) (lf 2072701))) (node (node (lf 8191210140627843072142) (lf 8043555118842196099096) (lf 1071965570348187718) (lf 8191210140627843072142)) (node (lf 14564270277) (lf 107762944606216) (lf 14564270277) (lf 14564270277)) (node (lf 8523604055) (lf 107756703334408) (lf 8523604055) (lf 8523604055)) (node (lf 3227925) (lf 1071939182068580374) (lf 3227925) (lf 3227925)))) (node (node (node (lf 9597722763) (lf 3359055) (lf 9076689881661633511450) (lf 9597722763)) (node (lf 11879686313) (lf 9298140883638609985564) (lf 11879686313) (lf 11879686313)) (node (lf 5436416017) (lf 141297311383574) (lf 5436416017) (lf 5436416017)) (node (lf 13503584177088541343790) (lf 9076680866765797359628) (lf 13503584177088541343790) (lf 13503584177088541343790))) (node (node (lf 114908697059469) (lf 3506559) (lf 1125990074984267812) (lf 114908697059469)) (node (lf 67623924883483) (lf 7527046293573482151976) (lf 67623924883483) (lf 67623924883483)) (node (lf 65426780905495) (lf 891820487016497220) (lf 65426780905495) (lf 65426780905495)) (node (lf 140204444672215) (lf 9002893891570336563214) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 120407060603027) (lf 9371720687753653223440) (lf 1107996566926999602) (lf 120407060603027)) (node (lf 1548465) (lf 8043618185729653817398) (lf 1548465) (lf 1548465)) (node (lf 138003542139091) (lf 7247921160) (lf 138003542139091) (lf 138003542139091)) (node (lf 1153060609204125884) (lf 1126007667169984532) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 98967590600869) (lf 7822320290746845429784) (lf 1071972167417954386) (lf 98967590600869)) (node (lf 8634058124478159274122) (lf 725164211797442572) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 778329) (lf 1126007667169984520) (lf 778329) (lf 778329)) (node (lf 3391773) (lf 882787997585014806) (lf 3391773) (lf 3391773)))) (node (node (node (lf 112709673787531) (lf 3539291) (lf 90163309264932) (lf 112709673787531)) (node (lf 29140480991253) (lf 6862972508620426952734) (lf 29140480991253) (lf 29140480991253)) (node (lf 185823237144659) (lf 88521021685786) (lf 185823237144659) (lf 185823237144659)) (node (lf 1144045712696787118) (lf 738668406630416398) (lf 1144045712696787118) (lf 1144045712696787118))) (node (node (lf 1243039680132513813) (lf 1144021519950659638) (lf 107759387836458) (lf 1243039680132513813)) (node (lf 8389107765) (lf 7896017206044386557996) (lf 8389107765) (lf 8389107765)) (node (lf 135804653068439) (lf 1157555959406379078) (lf 135804653068439) (lf 135804653068439)) (node (lf 13872528070710259286072) (lf 882787994900283412) (lf 13872528070710259286072) (lf 13872528070710259286072))) (node (node (lf 33537051025421) (lf 8043681215233716191248) (lf 891820485607211076) (lf 33537051025421)) (node (lf 5704884293) (lf 9298140900131284402234) (lf 5704884293) (lf 5704884293)) (node (lf 8191345281055680184474) (lf 84665214124040) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 9445881518900173848766) (lf 134148204101652) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 1515689) (lf 7822131141761518780444) (lf 1515689) (lf 1515689)) (node (lf 121509793849485) (lf 141296773791758) (lf 121509793849485) (lf 121509793849485)) (node (lf 2105565) (lf 135247849947144) (lf 2105565) (lf 2105565)) (node (lf 3506473) (lf 9224317875248083648534) (lf 3506473) (lf 3506473)))) (node (node (node (lf 7527046286980976582788) (lf 3482023) (lf 1098968476816916516) (lf 7527046286980976582788)) (node (lf 11437512784544570728470) (lf 8043600158137004769310) (lf 11437512784544570728470) (lf 11437512784544570728470)) (node (lf 48933972369429) (lf 945846092506480676) (lf 48933972369429) (lf 48933972369429)) (node (lf 1126035163149394130) (lf 738668407033200654) (lf 1126035163149394130) (lf 1126035163149394130))) (node (node (lf 118208171532435) (lf 6862891436130552741904) (lf 1107996566926999594) (lf 118208171532435)) (node (lf 4228341815) (lf 9150485875051465343020) (lf 4228341815) (lf 4228341815)) (node (lf 8120901705) (lf 137449758998636) (lf 8120901705) (lf 8120901705)) (node (lf 140204713140467) (lf 882795691481792532) (lf 140204713140467) (lf 140204713140467))) (node (node (lf 34636696870927) (lf 6862891440528599253016) (lf 1071964470836559940) (lf 34636696870927)) (node (lf 118211393167559) (lf 10805583892) (lf 118211393167559) (lf 118211393167559)) (node (lf 14832853205) (lf 945846087204503560) (lf 14832853205) (lf 14832853205)) (node (lf 3547567) (lf 738672805616582678) (lf 3547567) (lf 3547567))) (node (node (lf 97318390243469) (lf 6862972507520915324956) (lf 97318390243469) (lf 97318390243469)) (node (lf 61028197556239) (lf 88521021014036) (lf 61028197556239) (lf 61028197556239)) (node (lf 958501) (lf 6051207673089068548108) (lf 958501) (lf 958501)) (node (lf 3326259) (lf 9002749782979330211866) (lf 3326259) (lf 3326259))))) (node (node (node (node (lf 188425) (lf 3424585) (lf 7453367395972985421850) (lf 188425)) (node (lf 3288719401) (lf 8855274910680699322396) (lf 3288719401) (lf 3288719401)) (node (lf 8781650092566125297806) (lf 135250735710228) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 62129722466349) (lf 891789696731267084) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 927837191354310794) (lf 3375485) (lf 8781559996377811468324) (lf 927837191354310794)) (node (lf 16711622837) (lf 8043735266125826129950) (lf 16711622837) (lf 16711622837)) (node (lf 1098999269653364932) (lf 108862456250418) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 2023543) (lf 891790796242960398) (lf 2023543) (lf 2023543))) (node (node (lf 32437673631771) (lf 6420241635954756255760) (lf 1126007667169984562) (lf 32437673631771)) (node (lf 516145) (lf 7822239241346715402292) (lf 516145) (lf 516145)) (node (lf 67626341195851) (lf 1071934784021839880) (lf 67626341195851) (lf 67626341195851)) (node (lf 68727329366109) (lf 111055640870932) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 270361) (lf 7379508360984463310872) (lf 9003083073541012045894) (lf 270361)) (node (lf 1486237360290627659) (lf 115459526115336) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 8523603999) (lf 7248166920) (lf 8523603999) (lf 8523603999)) (node (lf 3375385) (lf 882787994900512790) (lf 3375385) (lf 3375385)))) (node (node (node (lf 13624270987) (lf 3227987) (lf 8781596019677272358938) (lf 13624270987)) (node (lf 16174686377) (lf 7379454321087469649950) (lf 16174686377) (lf 16174686377)) (node (lf 16174948559) (lf 1157560354231730198) (lf 16174948559) (lf 16174948559)) (node (lf 132507192090799) (lf 891789699281633292) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 936845490254913676) (lf 981891930814890000) (lf 107756703334442) (lf 936845490254913676)) (node (lf 104466222637210) (lf 8043618178033072422952) (lf 104466222637210) (lf 104466222637210)) (node (lf 135804250415315) (lf 141300398391364) (lf 135804250415315) (lf 135804250415315)) (node (lf 135805995245751) (lf 9076689875064563744782) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 102815008776331) (lf 7822230214356251344912) (lf 1098993765584617522) (lf 102815008776331)) (node (lf 1515681) (lf 9372026953419035902006) (lf 1515681) (lf 1515681)) (node (lf 138003542139035) (lf 82466190835720) (lf 138003542139035) (lf 138003542139035)) (node (lf 69827243728959) (lf 1071965570347876372) (lf 69827243728959) (lf 69827243728959))) (node (node (lf 12282355881) (lf 8043735262827291246616) (lf 9003083080138081812562) (lf 12282355881)) (node (lf 59928551710789) (lf 141296639754252) (lf 59928551710789) (lf 59928551710789)) (node (lf 761937) (lf 1098987168514752520) (lf 761937) (lf 761937)) (node (lf 3522845) (lf 9224254824853300346902) (lf 3522845) (lf 3522845)))) (node (node (node (lf 112709673787525) (lf 3440993) (lf 945846087204552740) (lf 112709673787525)) (node (lf 134702591025317) (lf 9150368773764572102686) (lf 134702591025317) (lf 134702591025317)) (node (lf 133605092925651) (lf 1125988427864424474) (lf 133605092925651) (lf 133605092925651)) (node (lf 13577380161132323012656) (lf 1098956382188765198) (lf 13577380161132323012656) (lf 13577380161132323012656))) (node (node (lf 47830836387863) (lf 6346364587667236257808) (lf 1126007667169984554) (lf 47830836387863)) (node (lf 12685107381) (lf 9371756731943835041836) (lf 12685107381) (lf 12685107381)) (node (lf 9076798002144061571222) (lf 945866983227408458) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16712130777) (lf 82470620020756) (lf 16712130777) (lf 16712130777))) (node (node (lf 85837127663781805736280076) (lf 7896134284241535614992) (lf 9224263857341322543172) (lf 85837127663781805736280076)) (node (lf 117111478853765) (lf 9371909869724328706120) (lf 117111478853765) (lf 117111478853765)) (node (lf 9224371956382669815962) (lf 909811792090447880) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 1056889) (lf 1126034055449444372) (lf 1056889) (lf 1056889))) (node (node (lf 163830319906859) (lf 9150296715071022415900) (lf 163830319906859) (lf 163830319906859)) (node (lf 8117504253868195217548) (lf 88520215838734) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1777825) (lf 1126030756914511880) (lf 1777825) (lf 1777825)) (node (lf 3260715) (lf 1125982378402873366) (lf 3260715) (lf 3260715)))) (node (node (node (lf 25840603766799) (lf 3252619) (lf 7453367401470543560740) (lf 25840603766799)) (node (lf 16577454263) (lf 7527109338470707314718) (lf 16577454263) (lf 16577454263)) (node (lf 64327135158293) (lf 1071946882073083940) (lf 64327135158293) (lf 64327135158293)) (node (lf 68727597867061) (lf 7453223274187839537166) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 963857191877664914) (lf 7822122127965194256400) (lf 1098993765584617514) (lf 963857191877664914)) (node (lf 4228309023) (lf 8855392013067104190508) (lf 4228309023) (lf 4228309023)) (node (lf 14564384969) (lf 76967156219912) (lf 14564384969) (lf 14564384969)) (node (lf 139105067163867) (lf 90167201529876) (lf 139105067163867) (lf 139105067163867))) (node (node (lf 86441664234464075638292494) (lf 6641539518842936737816) (lf 9003083072441500418116) (lf 86441664234464075638292494)) (node (lf 117661570228418) (lf 76974471086088) (lf 117661570228418) (lf 117661570228418)) (node (lf 14832804045) (lf 1107975676205760520) (lf 14832804045) (lf 14832804045)) (node (lf 3244301) (lf 7748371183765775745046) (lf 3244301) (lf 3244301))) (node (node (lf 96768634421388) (lf 8043564128240474112028) (lf 96768634421388) (lf 96768634421388)) (node (lf 114912858300559) (lf 141298250317844) (lf 114912858300559) (lf 114912858300559)) (node (lf 16174882985) (lf 675616917167456268) (lf 16174882985) (lf 16174882985)) (node (lf 3522875) (lf 882790193923702810) (lf 3522875) (lf 3522875)))))) (node (node (node (node (node (lf 1204357) (lf 3473729) (lf 1071941381091835930) (lf 1204357)) (node (lf 26941189349391) (lf 8043591149838238384156) (lf 26941189349391) (lf 26941189349391)) (node (lf 131405532717255) (lf 107762944606228) (lf 131405532717255) (lf 131405532717255)) (node (lf 16644636840) (lf 7231817308207136849932) (lf 16644636840) (lf 16644636840))) (node (node (lf 9961593105864873607183) (lf 3449251) (lf 9076680879959936892964) (lf 9961593105864873607183)) (node (lf 3825639449) (lf 8855274911780210950174) (lf 3825639449) (lf 3825639449)) (node (lf 119311307530437) (lf 1157560355171254308) (lf 119311307530437) (lf 119311307530437)) (node (lf 139104664576213) (lf 9076536752677232869390) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 48929945346057) (lf 9371648630159615164432) (lf 137447141638186) (lf 48929945346057)) (node (lf 12819325111) (lf 9150666019036560490540) (lf 12819325111) (lf 12819325111)) (node (lf 14564368537) (lf 945832893064773640) (lf 14564368537) (lf 14564368537)) (node (lf 138004481663163) (lf 107756703268884) (lf 138004481663163) (lf 138004481663163))) (node (node (lf 122606218076311) (lf 8855148807692109463576) (lf 9224480030123436720196) (lf 122606218076311)) (node (lf 12101460473106039078920) (lf 17247141896) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 16980353181) (lf 111055640805384) (lf 16980353181) (lf 16980353181)) (node (lf 3408145) (lf 9224110709665224228886) (lf 3408145) (lf 3408145)))) (node (node (node (lf 1179981586754551816) (lf 3260747) (lf 9076680874462378754074) (lf 1179981586754551816)) (node (lf 3288670225) (lf 8043681221830785957916) (lf 3288670225) (lf 3288670225)) (node (lf 5436465225) (lf 88520752709654) (lf 5436465225) (lf 5436465225)) (node (lf 1957999) (lf 909804095509250060) (lf 1957999) (lf 1957999))) (node (node (lf 44531361882121) (lf 3506557) (lf 8781596025174830497828) (lf 44531361882121)) (node (lf 33539064487979) (lf 9371927861033094037534) (lf 33539064487979) (lf 33539064487979)) (node (lf 52232641470535) (lf 130852689133618) (lf 52232641470535) (lf 52232641470535)) (node (lf 1684415537923154006) (lf 1098956382189010958) (lf 1684415537923154006) (lf 1684415537923154006))) (node (node (lf 1270064574955225115) (lf 7600833256674315042832) (lf 1098987168514752562) (lf 1270064574955225115)) (node (lf 96718788214909369626001440) (lf 8043618184630142189620) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 67626072694811) (lf 90162369560584) (lf 67626072694811) (lf 67626072694811)) (node (lf 139105067245789) (lf 137447141163028) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 1319057) (lf 7896026202248525037592) (lf 9224317903835385970762) (lf 1319057)) (node (lf 129206509478091) (lf 137449758998536) (lf 129206509478091) (lf 129206509478091)) (node (lf 14967038159) (lf 891820483057057800) (lf 14967038159) (lf 14967038159)) (node (lf 3522841) (lf 1071939182068645910) (lf 3522841) (lf 3522841)))) (node (node (node (lf 42333143965709) (lf 3424597) (lf 1098962979259252762) (lf 42333143965709)) (node (lf 168229171789875) (lf 7527046288075924013086) (lf 168229171789875) (lf 168229171789875)) (node (lf 16174948553) (lf 882794047985975322) (lf 16174948553) (lf 16174948553)) (node (lf 140203773485231) (lf 945832894810177548) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 29139004497941) (lf 878297595452440606) (lf 130849266090026) (lf 29139004497941)) (node (lf 137451705688218) (lf 7600842279266732589100) (lf 137451705688218) (lf 137451705688218)) (node (lf 122609976631495) (lf 1126007669787672644) (lf 122609976631495) (lf 122609976631495)) (node (lf 1144050661371592886) (lf 9224281842053018107918) (lf 1144050661371592886) (lf 1144050661371592886))) (node (node (lf 8043618172539944263818) (lf 7822257235954015617040) (lf 137447141638194) (lf 8043618172539944263818)) (node (lf 9445588753034933305504) (lf 9371846811632964010042) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 122610245001371) (lf 945838390622994440) (lf 122610245001371) (lf 122610245001371)) (node (lf 115457138711704186097745982) (lf 1071967769371164692) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 1384489) (lf 6420178592157042720796) (lf 1126034055449444460) (lf 1384489)) (node (lf 59928551661581) (lf 1157540562351046668) (lf 59928551661581) (lf 59928551661581)) (node (lf 1827037) (lf 1098989367538040840) (lf 1827037) (lf 1827037)) (node (lf 3490079) (lf 9002902903167637831702) (lf 3490079) (lf 3490079)))) (node (node (node (lf 112711552835717) (lf 3178861) (lf 1125990074983727140) (lf 112711552835717)) (node (lf 134152768102564) (lf 7379508364282998194206) (lf 134152768102564) (lf 134152768102564)) (node (lf 120410953375891) (lf 882795691481792545) (lf 120410953375891) (lf 120410953375891)) (node (lf 1153054011731607728) (lf 7231799294908138962958) (lf 1153054011731607728) (lf 1153054011731607728))) (node (node (lf 47832447049751) (lf 7822104113566684741648) (lf 1098987168514752554) (lf 47832447049751)) (node (lf 12685058205) (lf 7896044227642150830124) (lf 12685058205) (lf 12685058205)) (node (lf 5973401685) (lf 1157555960211685458) (lf 5973401685) (lf 5973401685)) (node (lf 69827377979451) (lf 84665750994964) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 990879889489084556) (lf 8855419019271705673744) (lf 9076707919149887209540) (lf 990879889489084556)) (node (lf 954875284410613892) (lf 9372026966613175435342) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 6241869853) (lf 1107970178647539720) (lf 6241869853) (lf 6241869853)) (node (lf 2105585) (lf 7748326147769501958166) (lf 2105585) (lf 2105585))) (node (node (lf 33538124898341) (lf 8043537106642709839900) (lf 33538124898341) (lf 33538124898341)) (node (lf 1695823) (lf 945844441963970574) (lf 1695823) (lf 1695823)) (node (lf 1925315) (lf 639588120148426764) (lf 1925315) (lf 1925315)) (node (lf 3457327) (lf 738675004639838234) (lf 3457327) (lf 3457327))))) (node (node (node (node (lf 1597587) (lf 3227973) (lf 891797393312727066) (lf 1597587)) (node (lf 16040468655) (lf 9371765730346996776988) (lf 16040468655) (lf 16040468655)) (node (lf 131406606491847) (lf 111061479538708) (lf 131406606491847) (lf 131406606491847)) (node (lf 16846250187) (lf 7231862344203410636812) (lf 16846250187) (lf 16846250187))) (node (node (lf 113811198713999) (lf 3187075) (lf 891802893421166628) (lf 113811198713999)) (node (lf 8120639513) (lf 8043681222930297585694) (lf 8120639513) (lf 8120639513)) (node (lf 134704470319301) (lf 107762944606250) (lf 134704470319301) (lf 134704470319301)) (node (lf 136905641074869) (lf 891790796242894862) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 84628054252200188107194376) (lf 7379409277394614468624) (lf 891820483057057842) (lf 84628054252200188107194376)) (node (lf 12819292319) (lf 8043618181331607306286) (lf 12819292319) (lf 12819292319)) (node (lf 9150562459341049888920) (lf 693632409685573640) (lf 9150562459341049888920) (lf 9150562459341049888920)) (node (lf 9372081034554964132026) (lf 7248101396) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 8191075032088930599054) (lf 6862963498122637312024) (lf 9224281872839343685702) (lf 8191075032088930599054)) (node (lf 14027399367) (lf 141298250317832) (lf 14027399367) (lf 14027399367)) (node (lf 8523604059) (lf 134148203560968) (lf 8523604059) (lf 8523604059)) (node (lf 3522833) (lf 909809593067323414) (lf 3522833) (lf 3522833)))) (node (node (node (lf 22541666230281) (lf 3457357) (lf 891797395863027738) (lf 22541666230281)) (node (lf 11879702697) (lf 8043744272225569259548) (lf 11879702697) (lf 11879702697)) (node (lf 7583965261) (lf 909815645481811990) (lf 7583965261) (lf 7583965261)) (node (lf 69826438094895) (lf 7748515293456293724172) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 82209907429036952849072136) (lf 3408255) (lf 1071946878650515492) (lf 82209907429036952849072136)) (node (lf 32439015923739) (lf 9298275992726942973982) (lf 32439015923739) (lf 32439015923739)) (node (lf 47834326425623) (lf 141303753916466) (lf 47834326425623) (lf 47834326425623)) (node (lf 140204444672243) (lf 7748515294555805351950) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 102815008792731) (lf 8855211853688846254096) (lf 111057922768946) (lf 102815008792731)) (node (lf 1564833) (lf 7896134304032744914996) (lf 1564833) (lf 1564833)) (node (lf 104576584825608357357895706) (lf 108856348934152) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 1153060609606975708) (lf 107759387836436) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 99517413531813) (lf 8043618169236979400728) (lf 1126010965705195594) (lf 99517413531813)) (node (lf 8043708269824413548682) (lf 141296639574028) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 14966972575) (lf 1071964470836232200) (lf 14966972575) (lf 14966972575)) (node (lf 3293467) (lf 7305793441184017317910) (lf 3293467) (lf 3293467)))) (node (node (node (lf 1207006483456327693) (lf 3359067) (lf 9224443978236673507354) (lf 1207006483456327693)) (node (lf 31339638579221) (lf 9297933719155262193694) (lf 31339638579221) (lf 31339638579221)) (node (lf 1728595) (lf 909811795781828634) (lf 1728595) (lf 1728595)) (node (lf 1144046262788374702) (lf 1107962482066817036) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 1243022086335823893) (lf 1080971123556745246) (lf 891820483057057834) (lf 1243022086335823893)) (node (lf 4094124061) (lf 7527082324569524437036) (lf 4094124061) (lf 4094124061)) (node (lf 135804116164759) (lf 108860309078086) (lf 135804116164759) (lf 135804116164759)) (node (lf 66528440393785) (lf 9003083042754686468110) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 15944730714125) (lf 7600959357463881646096) (lf 1126035154961088562) (lf 15944730714125)) (node (lf 1728707) (lf 8043744288718243676218) (lf 1728707) (lf 1728707)) (node (lf 138003407855771) (lf 1107967979624251400) (lf 138003407855771) (lf 138003407855771)) (node (lf 9445881521099734106302) (lf 115455969345556) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 12416524453) (lf 7379409283991684235292) (lf 12416524453) (lf 12416524453)) (node (lf 114912724082829) (lf 1107974028415385612) (lf 114912724082829) (lf 114912724082829)) (node (lf 1826977) (lf 1126015363751493640) (lf 1826977) (lf 1826977)) (node (lf 3309861) (lf 9224281846451064619030) (lf 3309861) (lf 3309861)))) (node (node (node (lf 7527046280383705464964) (lf 3342703) (lf 945846087204618276) (lf 7527046280383705464964)) (node (lf 65425170161715) (lf 8043591150937750011934) (lf 65425170161715) (lf 65425170161715)) (node (lf 8929206032956583854226) (lf 891802896977936420) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 16846348531) (lf 7305604285601620901902) (lf 16846348531) (lf 16846348531))) (node (node (lf 118208171548823) (lf 6420169578360718196752) (lf 111057922768938) (lf 118208171548823)) (node (lf 16980091037) (lf 7896107278036934131756) (lf 16980091037) (lf 16980091037)) (node (lf 5973385289) (lf 1126015366369067090) (lf 5973385289) (lf 5973385289)) (node (lf 1702429936701104186) (lf 84669643309076) (lf 1702429936701104186) (lf 1702429936701104186))) (node (node (lf 17044242358287) (lf 5829873772398985314328) (lf 9002956971651933814852) (lf 17044242358287)) (node (lf 5839069255) (lf 9372063014101892137072) (lf 5839069255) (lf 5839069255)) (node (lf 8389369933) (lf 882795691481792520) (lf 8389369933) (lf 8389369933)) (node (lf 3449251) (lf 9076491721079005593622) (lf 3449251) (lf 3449251))) (node (node (lf 59926403964941) (lf 9297933718055750565916) (lf 59926403964941) (lf 59926403964941)) (node (lf 61028197556295) (lf 1107974028549603342) (lf 61028197556295) (lf 61028197556295)) (node (lf 892997) (lf 909804095509004300) (lf 892997) (lf 892997)) (node (lf 3227955) (lf 7748371185964799000602) (lf 3227955) (lf 3227955))))) (node (node (node (node (lf 13221798021) (lf 3211591) (lf 1071941381091901466) (lf 13221798021)) (node (lf 16040452239) (lf 7822257242551085383708) (lf 16040452239) (lf 16040452239)) (node (lf 8781650092566125297862) (lf 17247862804) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 7584194605) (lf 8781388846397831544844) (lf 7584194605) (lf 7584194605))) (node (node (lf 927828394321764490) (lf 3277179) (lf 9224263839749136498724) (lf 927828394321764490)) (node (lf 16711622839) (lf 8855364983772758523934) (lf 16711622839) (lf 16711622839)) (node (lf 990910679573217476) (lf 134151224066090) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 1117027414004367540) (lf 1098956382188945422) (lf 1117027414004367540) (lf 1117027414004367540))) (node (node (lf 972878685320454294) (lf 9150296708473952649232) (lf 1071964470836232242) (lf 972878685320454294)) (node (lf 17114325151) (lf 9298086850338686091310) (lf 17114325151) (lf 17114325151)) (node (lf 52232909905995) (lf 882783596853706760) (lf 52232909905995) (lf 52232909905995)) (node (lf 68727732084845) (lf 137447141097492) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 1318945) (lf 7379481339386699038744) (lf 1098987168515063878) (lf 1318945)) (node (lf 972891882211819716) (lf 141300398063624) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 6376054815) (lf 108856349179912) (lf 6376054815) (lf 6376054815)) (node (lf 3277077) (lf 1098960780235456534) (lf 3277077) (lf 3277077)))) (node (node (node (lf 10403029131) (lf 3457359) (lf 9224263834251578359834) (lf 10403029131)) (node (lf 11879686289) (lf 9371927859933582409756) (lf 11879686289) (lf 11879686289)) (node (lf 7583965201) (lf 1071945232067444758) (lf 7583965201) (lf 7583965201)) (node (lf 1648386740299874350) (lf 9224254819355742208012) (lf 1648386740299874350) (lf 1648386740299874350))) (node (node (lf 936836693155233932) (lf 3539327) (lf 9003083054849314373668) (lf 936836693155233932)) (node (lf 94905178124558541550665754) (lf 8855211866882985787432) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 103367511432038939215151126) (lf 909834887673495620) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 140204444672183) (lf 9076680867865308987406) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 102814874558603) (lf 7527055287578597376016) (lf 1126010965704917042) (lf 102814874558603)) (node (lf 1548449) (lf 9371864823832450269238) (lf 1548449) (lf 1548449)) (node (lf 121510733439131) (lf 130849265844232) (lf 121510733439131) (lf 121510733439131)) (node (lf 2089087) (lf 909835981346619412) (lf 2089087) (lf 2089087))) (node (node (lf 94569275629700) (lf 7896107267041817853976) (lf 1098993765584830546) (lf 94569275629700)) (node (lf 1679437) (lf 738678858970333196) (lf 1679437) (lf 1679437)) (node (lf 778321) (lf 945864778902454280) (lf 778321) (lf 778321)) (node (lf 3440925) (lf 8781532967083465801750) (lf 3440925) (lf 3440925)))) (node (node (node (lf 112711552835723) (lf 3318163) (lf 882795691481841700) (lf 112711552835723)) (node (lf 64324987412517) (lf 7600842271570151194654) (lf 64324987412517) (lf 64324987412517)) (node (lf 185823505580115) (lf 1071945232335880218) (lf 185823505580115) (lf 185823505580115)) (node (lf 1974385) (lf 78068681179150) (lf 1974385) (lf 1974385))) (node (node (lf 1237015) (lf 981891933633462330) (lf 1071964470836232234) (lf 1237015)) (node (lf 4094009373) (lf 8043591158634331406380) (lf 4094009373) (lf 4094009373)) (node (lf 135804116066455) (lf 1098987171535028294) (lf 135804116066455) (lf 135804116066455)) (node (lf 13872528070710125068344) (lf 891795194289242132) (lf 13872528070710125068344) (lf 13872528070710125068344))) (node (node (lf 51129237069837) (lf 7600977371862391160848) (lf 8781541999571487998020) (lf 51129237069837)) (node (lf 1459212463857270853) (lf 9371927876426256826426) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 9224371956933029675162) (lf 84665750994952) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 2105473) (lf 135247849947156) (lf 2105473) (lf 2105473))) (node (node (lf 11879653541) (lf 7895918118056491204636) (lf 11879653541) (lf 11879653541)) (node (lf 114912724033677) (lf 725162012908371982) (lf 114912724033677) (lf 114912724033677)) (node (lf 1810593) (lf 137447141638152) (lf 1810593) (lf 1810593)) (node (lf 3162411) (lf 1071939182069121046) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1171471) (lf 3506545) (lf 1107975676205875236) (lf 1171471)) (node (lf 12416639127) (lf 9297978755151535980574) (lf 12416639127) (lf 12416639127)) (node (lf 51132995624981) (lf 1157540563961659428) (lf 51132995624981) (lf 51132995624981)) (node (lf 2007157) (lf 738668407570071566) (lf 2007157) (lf 2007157))) (node (node (lf 118209782145171) (lf 7379400270195359711248) (lf 1126010965704917034) (lf 118209782145171)) (node (lf 4228341807) (lf 7896125292435443646508) (lf 4228341807) (lf 4228341807)) (node (lf 5973286937) (lf 1126030759531855982) (lf 5973286937) (lf 5973286937)) (node (lf 140204713140459) (lf 891802890870751252) (lf 140204713140459) (lf 140204713140459))) (node (node (lf 52228882915343) (lf 7379400274593406222360) (lf 1098986069003436100) (lf 52228882915343)) (node (lf 963883583378350274) (lf 88521021857818) (lf 963883583378350274) (lf 963883583378350274)) (node (lf 14832853197) (lf 90167201529864) (lf 14832853197) (lf 14832853197)) (node (lf 3383707) (lf 7231862349700968775702) (lf 3383707) (lf 3383707))) (node (node (lf 103915460010125) (lf 7379481341585722294300) (lf 103915460010125) (lf 103915460010125)) (node (lf 100949364644900102929465414) (lf 84671052595220) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 565285) (lf 675616913275142156) (lf 565285) (lf 565285)) (node (lf 3359031) (lf 9076536759274302636058) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 581641) (lf 3539273) (lf 7748515301152875118618) (lf 581641)) (node (lf 3288719377) (lf 9150422815860589019164) (lf 3288719377) (lf 3288719377)) (node (lf 8781650092566125265038) (lf 141303753916436) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 8389501005) (lf 945832893065019404) (lf 8389501005) (lf 8389501005))) (node (node (lf 9346855575561) (lf 3391869) (lf 9002920925262728740900) (lf 9346855575561)) (node (lf 12416524441) (lf 8043744273325080887326) (lf 12416524441) (lf 12416524441)) (node (lf 1098999269854716100) (lf 111061479538738) (lf 1098999269854716100) (lf 1098999269854716100)) (node (lf 69827109511255) (lf 909805195020877838) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 50029859676187) (lf 6641602564839673528336) (lf 909835981346619442) (lf 50029859676187)) (node (lf 499761) (lf 7896026217641687826484) (lf 499761) (lf 499761)) (node (lf 52232909840411) (lf 1098956382188716040) (lf 52232909840411) (lf 52232909840411)) (node (lf 68727329366077) (lf 115454224252948) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 270353) (lf 7822230218754297856024) (lf 9224444002425929318470) (lf 270353)) (node (lf 181424653697099) (lf 17247862792) (lf 181424653697099) (lf 181424653697099)) (node (lf 14967070935) (lf 130849266089992) (lf 14967070935) (lf 14967070935)) (node (lf 3408153) (lf 891795194289471510) (lf 3408153) (lf 3408153)))) (node (node (node (lf 13624369291) (lf 3277139) (lf 9002956948562189631514) (lf 13624369291)) (node (lf 16174686353) (lf 8043537107742221467678) (lf 16174686353) (lf 16174686353)) (node (lf 14027448465) (lf 1125988427595989014) (lf 14027448465) (lf 14027448465)) (node (lf 140203907735759) (lf 9224263826554996965388) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 10403111059) (lf 878288799225069596) (lf 108856349179946) (lf 10403111059)) (node (lf 137451705696443) (lf 7896107275837910876200) (lf 137451705696443) (lf 137451705696443)) (node (lf 119311441748119) (lf 1071964474259128388) (lf 119311441748119) (lf 119311441748119)) (node (lf 140204310192311) (lf 9224263827654508593166) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 120409073868947) (lf 7896026197850478526480) (lf 1126015363751493682) (lf 120409073868947)) (node (lf 2105529) (lf 9372062982216054931510) (lf 2105529) (lf 2105529)) (node (lf 122610245066955) (lf 82466727706632) (lf 122610245066955) (lf 122610245066955)) (node (lf 69826975227999) (lf 1098987168514752532) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 12215238824) (lf 8043744270026546003992) (lf 9224471030620763357266) (lf 12215238824)) (node (lf 42336231399437) (lf 88520081686540) (lf 42336231399437) (lf 42336231399437)) (node (lf 1056861) (lf 1126008766681628680) (lf 1056861) (lf 1056861)) (node (lf 3359007) (lf 7453376400973216923670) (lf 3359007) (lf 3359007)))) (node (node (node (lf 112710479126669) (lf 3473761) (lf 90167201579044) (lf 112710479126669)) (node (lf 134702859460773) (lf 9297942726354516951070) (lf 134702859460773) (lf 134702859460773)) (node (lf 118211795902611) (lf 1157562553523453978) (lf 118211795902611) (lf 118211795902611)) (node (lf 13577380161132188794928) (lf 1125977980355641358) (lf 13577380161132188794928) (lf 13577380161132188794928))) (node (node (lf 5838675991) (lf 6862873421732043227152) (lf 909835981346619434) (lf 5838675991)) (node (lf 12685107373) (lf 7896026213243641315372) (lf 12685107373) (lf 12685107373)) (node (lf 9076770979996205891734) (lf 1098989370558283850) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 16712114393) (lf 1071939182068416532) (lf 16712114393) (lf 16712114393))) (node (node (lf 85837127663781805736230924) (lf 8043708236831480463376) (lf 7748542345840383574084) (lf 85837127663781805736230924)) (node (lf 117111747289221) (lf 9372026963314640552008) (lf 117111747289221) (lf 117111747289221)) (node (lf 1810525) (lf 945840589646282760) (lf 1810525) (lf 1810525)) (node (lf 1056881) (lf 6051225692985136201750) (lf 1056881) (lf 1056881))) (node (node (lf 163831125213227) (lf 9297870667660967264284) (lf 163831125213227) (lf 163831125213227)) (node (lf 936861435992506508) (lf 88520215904270) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 2105553) (lf 6051171644292049518604) (lf 2105553) (lf 2105553)) (node (lf 3309867) (lf 9003083047152732979222) (lf 3309867) (lf 3309867)))) (node (node (node (lf 43432789811215) (lf 3309943) (lf 7748515306650433257508) (lf 43432789811215)) (node (lf 16577388695) (lf 7600896314765679738910) (lf 16577388695) (lf 16577388695)) (node (lf 64327135043605) (lf 1157555957124677668) (lf 64327135043605) (lf 64327135043605)) (node (lf 8121131093) (lf 7748371179367729233934) (lf 8121131093) (lf 8121131093))) (node (node (lf 963870386017198226) (lf 7895909104260166680592) (lf 1126015363751493674) (lf 963870386017198226)) (node (lf 8523341879) (lf 8855401020266358947884) (lf 8523341879) (lf 8523341879)) (node (lf 16711885015) (lf 738667307118723080) (lf 16711885015) (lf 16711885015)) (node (lf 139105067163835) (lf 1098968476816801812) (lf 139105067163835) (lf 139105067163835))) (node (node (lf 86441664369572614550798358) (lf 6862900447727854010392) (lf 9076870048736472842308) (lf 86441664369572614550798358)) (node (lf 1646665) (lf 141296639508488) (lf 1646665) (lf 1646665)) (node (lf 16980353237) (lf 1125990074983677960) (lf 16980353237) (lf 16980353237)) (node (lf 3293453) (lf 738672809508896790) (lf 3293453) (lf 3293453))) (node (node (lf 103365905588364) (lf 6715425576528734748700) (lf 103365905588364) (lf 103365905588364)) (node (lf 131405666967751) (lf 10804871188) (lf 131405666967751) (lf 131405666967751)) (node (lf 16711753897) (lf 9002686724887965515788) (lf 16711753897) (lf 16711753897)) (node (lf 3350935) (lf 891797393312661530) (lf 3350935) (lf 3350935)))))) (node (node (node (node (node (lf 1597573) (lf 3506497) (lf 1098962979258712090) (lf 1597573)) (node (lf 61026049810447) (lf 9371756723147742019612) (lf 61026049810447) (lf 61026049810447)) (node (lf 113813078204559) (lf 108856349040660) (lf 113813078204559) (lf 113813078204559)) (node (lf 136355549610152) (lf 7748326142271943819276) (lf 136355549610152) (lf 136355549610152))) (node (node (lf 87420906365067) (lf 3473785) (lf 9224254832549881741348) (lf 87420906365067)) (node (lf 8120639541) (lf 9150422816960100646942) (lf 8120639541) (lf 8120639541)) (node (lf 134704738771155) (lf 1125990077601628196) (lf 134704738771155) (lf 134704738771155)) (node (lf 139104664576181) (lf 9224110705267177717774) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 48932092846101) (lf 6346391609265000529936) (lf 1099009158747635754) (lf 48932092846101)) (node (lf 12819325103) (lf 9372026947921477763116) (lf 12819325103) (lf 12819325103)) (node (lf 16711885001) (lf 76973061799944) (lf 16711885001) (lf 16711885001)) (node (lf 9372081034555501134042) (lf 108856349114388) (lf 9372081034555501134042) (lf 9372081034555501134042))) (node (node (lf 105014032031887) (lf 9297870665461944008728) (lf 7748542346939895201862) (lf 105014032031887)) (node (lf 114912455614661) (lf 88520752545800) (lf 114912455614661) (lf 114912455614661)) (node (lf 1826911) (lf 115454224187400) (lf 1826911) (lf 1826911)) (node (lf 3440913) (lf 82466727870486) (lf 3440913) (lf 3440913)))) (node (node (node (lf 1677860873) (lf 3293515) (lf 9224254827052323602458) (lf 1677860873)) (node (lf 7583703081) (lf 7896134290838605381660) (lf 7583703081) (lf 7583703081)) (node (lf 7583965263) (lf 88520752775190) (lf 7583965263) (lf 7583965263)) (node (lf 69826572574799) (lf 945832893065084940) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 44533509398537) (lf 3539325) (lf 9002956954059747770404) (lf 44533509398537)) (node (lf 67624059232283) (lf 9150666011339979096094) (lf 67624059232283) (lf 67624059232283)) (node (lf 65427317907539) (lf 141303216980018) (lf 65427317907539) (lf 65427317907539)) (node (lf 1684415537923153974) (lf 1125977980355887118) (lf 1684415537923153974) (lf 1684415537923153974))) (node (node (lf 1270064576834273307) (lf 7822194185559232315408) (lf 1107994367903711282) (lf 1270064576834273307)) (node (lf 1564861) (lf 9371783757939645825076) (lf 1564861) (lf 1564861)) (node (lf 67626072629275) (lf 2818736136) (lf 67626072629275) (lf 67626072629275)) (node (lf 139105067245757) (lf 891820483057057812) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 1351717) (lf 9371765728147973521432) (lf 1071967769371443274) (lf 1351717)) (node (lf 129207314784459) (lf 725157614727577612) (lf 129207314784459) (lf 129207314784459)) (node (lf 17114587351) (lf 909834881834975240) (lf 17114587351) (lf 17114587351)) (node (lf 3162395) (lf 1098960780235522070) (lf 3162395) (lf 3162395)))) (node (node (node (lf 42334217707533) (lf 3359063) (lf 1107970178648211482) (lf 42334217707533)) (node (lf 168229171806259) (lf 7600833264370896437278) (lf 168229171806259) (lf 168229171806259)) (node (lf 14027399313) (lf 891801247240732698) (lf 14027399313) (lf 14027399313)) (node (lf 131407411798191) (lf 9002956940865608237068) (lf 131407411798191) (lf 131407411798191))) (node (node (lf 46731190542357) (lf 878304192522305566) (lf 134148203626538) (lf 46731190542357)) (node (lf 1548349) (lf 6715425585324827770924) (lf 1548349) (lf 1548349)) (node (lf 122609976631447) (lf 909835987185123398) (lf 122609976631447) (lf 122609976631447)) (node (lf 1144050111280234678) (lf 945833994321805326) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 8043618171440365453450) (lf 8043618164838932889616) (lf 1099009158747635762) (lf 8043618171440365453450)) (node (lf 1614019) (lf 7822338323837052616762) (lf 1614019) (lf 1614019)) (node (lf 138003676356763) (lf 82470620020744) (lf 138003676356763) (lf 138003676356763)) (node (lf 115457138711701987074490430) (lf 1098989367538040852) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 1333096279248805896) (lf 6641539521041959993372) (lf 1126035154961088620) (lf 1333096279248805896)) (node (lf 100344237589254090412032012) (lf 88520082161676) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1827033) (lf 1107996566926999560) (lf 1827033) (lf 1827033)) (node (lf 3522847) (lf 9076689879462610255894) (lf 3522847) (lf 3522847)))) (node (node (node (lf 112711552966797) (lf 3211631) (lf 882795691481907236) (lf 112711552966797)) (node (lf 134153036538020) (lf 7600869293167915466782) (lf 134153036538020) (lf 134153036538020)) (node (lf 8929206034056162730178) (lf 882795697723179044) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 16577896691) (lf 7305586271203111387150) (lf 16577896691) (lf 16577896691))) (node (node (lf 5838921751) (lf 8043465042451602014224) (lf 1107994367903711274) (lf 5838921751)) (node (lf 16980091061) (lf 8043618180232095678508) (lf 16980091061) (lf 16980091061)) (node (lf 5973401673) (lf 1098993768604794962) (lf 5973401673) (lf 5973401673)) (node (lf 68727731871803) (lf 882790193923571732) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 990895282853224602) (lf 9371927853336512643088) (lf 9224281871739832057924) (lf 990895282853224602)) (node (lf 1630279) (lf 9372026969911710318676) (lf 1630279) (lf 1630279)) (node (lf 6241820749) (lf 1125984577425457160) (lf 6241820749) (lf 6241820749)) (node (lf 3219847) (lf 693636813235109910) (lf 3219847) (lf 3219847))) (node (node (lf 24741897609229) (lf 6641602571436743295004) (lf 24741897609229) (lf 24741897609229)) (node (lf 44535523139655) (lf 88520216379406) (lf 44535523139655) (lf 44535523139655)) (node (lf 1990851) (lf 693631310173995020) (lf 1990851) (lf 1990851)) (node (lf 3522863) (lf 7231862351899992031258) (lf 3522863) (lf 3522863))))) (node (node (node (node (lf 106662426919044) (lf 3260741) (lf 909811792090644506) (lf 106662426919044)) (node (lf 131403519221903) (lf 7379535384781250838556) (lf 131403519221903) (lf 131403519221903)) (node (lf 122609439662223) (lf 115459526115348) (lf 122609439662223) (lf 122609439662223)) (node (lf 137454927306954) (lf 7305649320498383061004) (lf 137454927306954) (lf 137454927306954))) (node (node (lf 113811198697611) (lf 3195259) (lf 8781541981979301953572) (lf 113811198697611)) (node (lf 12416639157) (lf 7600977379558972555294) (lf 12416639157) (lf 12416639157)) (node (lf 134704738771141) (lf 108862456250410) (lf 134704738771141) (lf 134704738771141)) (node (lf 139104664330421) (lf 909805195020812302) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 101165808427158) (lf 7526983229984559317008) (lf 909834881834975282) (lf 101165808427158)) (node (lf 17114325175) (lf 9297996778346138517550) (lf 17114325175) (lf 17114325175)) (node (lf 1794139) (lf 738668406630367240) (lf 1794139) (lf 1794139)) (node (lf 9298289549712696230074) (lf 130849266024468) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 8191210140627843104918) (lf 7527046284777389129752) (lf 945864780647383110) (lf 8191210140627843104918)) (node (lf 14564270279) (lf 10804871176) (lf 14564270279) (lf 14564270279)) (node (lf 6376087583) (lf 135247849406472) (lf 6376087583) (lf 6376087583)) (node (lf 3178773) (lf 945838390623158294) (lf 3178773) (lf 3178773)))) (node (node (node (lf 40133852274697) (lf 3490125) (lf 8781541976481743814682) (lf 40133852274697)) (node (lf 11879702673) (lf 8855419025868775440412) (lf 11879702673) (lf 11879702673)) (node (lf 5436448785) (lf 945844442500841494) (lf 5436448785) (lf 5436448785)) (node (lf 1648386740367253550) (lf 8781532961585907662860) (lf 1648386740367253550) (lf 1648386740367253550))) (node (node (lf 82209907429036952849055752) (lf 3441023) (lf 1098968476817391652) (lf 82209907429036952849055752)) (node (lf 67623924949035) (lf 9372080983420424912926) (lf 67623924949035) (lf 67623924949035)) (node (lf 65426781003799) (lf 137449758998578) (lf 65426781003799) (lf 65426781003799)) (node (lf 136905775538391) (lf 882783599538503694) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 120407194837147) (lf 9150359758868735950864) (lf 1071967769371164722) (lf 120407194837147)) (node (lf 2105535) (lf 9150539922645040398388) (lf 2105535) (lf 2105535)) (node (lf 104576584816600607743361050) (lf 111055640625160) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 1153060609606975676) (lf 1071964470836232212) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 95119098552453) (lf 9371783742546483036184) (lf 9224444004624952574026) (lf 95119098552453)) (node (lf 8634004080183119200394) (lf 725162012774154252) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 17114587295) (lf 1098986069003108360) (lf 17114587295) (lf 17114587295)) (node (lf 3326235) (lf 7453367393773962166294) (lf 3326235) (lf 3326235)))) (node (node (node (lf 1207006484530069517) (lf 3391835) (lf 9076897047244492931098) (lf 1207006484530069517)) (node (lf 33538661834789) (lf 9371720695450234617886) (lf 33538661834789) (lf 33538661834789)) (node (lf 50033618231379) (lf 945844442769276954) (lf 50033618231379) (lf 50033618231379)) (node (lf 1080995317913600174) (lf 1125976880844734476) (lf 1080995317913600174) (lf 1080995317913600174))) (node (node (lf 1243039678521868309) (lf 1135014319085289502) (lf 909834881834975274) (lf 1243039678521868309)) (node (lf 8389107771) (lf 7600869300864496861228) (lf 8389107771) (lf 8389107771)) (node (lf 135804653068487) (lf 141300532609094) (lf 135804653068487) (lf 135804653068487)) (node (lf 13872528070710259515480) (lf 82466190835732) (lf 13872528070710259515480) (lf 13872528070710259515480))) (node (node (lf 33537051025429) (lf 7822320286348798918672) (lf 7453376426261984362564) (lf 33537051025429)) (node (lf 1613893) (lf 8855419042361449857082) (lf 1613893) (lf 1613893)) (node (lf 138003407790235) (lf 1125982378402168840) (lf 138003407790235) (lf 138003407790235)) (node (lf 9445881521099733975230) (lf 1071972167417741332) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 1384613) (lf 7526983236581629083676) (lf 1384613) (lf 1384613)) (node (lf 121509793849541) (lf 1125988426924900364) (lf 121509793849541) (lf 121509793849541)) (node (lf 1810649) (lf 130849266565128) (lf 1810649) (lf 1810649)) (node (lf 3424553) (lf 945838392368316438) (lf 3424553) (lf 3424553)))) (node (node (node (lf 7527046286980976582794) (lf 3408241) (lf 90167201644580) (lf 7527046286980976582794)) (node (lf 65424633258007) (lf 8855247890182446678046) (lf 65424633258007) (lf 65424633258007)) (node (lf 8929206034056095482002) (lf 891802894830452772) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16577880275) (lf 7748326143371455447054) (lf 16577880275) (lf 16577880275))) (node (node (lf 118209782161559) (lf 6641530507245635469328) (lf 1071967769371164714) (lf 118209782161559)) (node (lf 9298010295745849426076) (lf 8043681230626878980140) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 8120901717) (lf 141303619682412) (lf 8120901717) (lf 8120901717)) (node (lf 1702428837122097210) (lf 90162772344852) (lf 1702428837122097210) (lf 1702428837122097210))) (node (node (lf 34636696870935) (lf 6346382606463792283672) (lf 9076743947946906239044) (lf 34636696870935)) (node (lf 5839118407) (lf 9372081028500401651824) (lf 5839118407) (lf 5839118407)) (node (lf 6241755165) (lf 891802890870751240) (lf 6241755165) (lf 6241755165)) (node (lf 3482023) (lf 9224065673668950442006) (lf 3482023) (lf 3482023))) (node (node (lf 59926403915789) (lf 9371720694350722990108) (lf 59926403915789) (lf 59926403915789)) (node (lf 43435743043599) (lf 1125988427059118094) (lf 43435743043599) (lf 43435743043599)) (node (lf 892965) (lf 945832893064839180) (lf 892965) (lf 892965)) (node (lf 3277107) (lf 738675008532152346) (lf 3277107) (lf 3277107))))) (node (node (node (node (lf 107763146522757) (lf 3260743) (lf 1107970178647736346) (lf 107763146522757)) (node (lf 1071961176731410574) (lf 7896044218846057807900) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 8191291231262545068174) (lf 134151224066068) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 68727060930637) (lf 9002749775282748817420) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 927837190414786698) (lf 3309947) (lf 7748542328248197529636) (lf 927837190414786698)) (node (lf 12416622761) (lf 9150512888952648220702) (lf 12416622761) (lf 12416622761)) (node (lf 1098999269854716114) (lf 137449758998570) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 1135041812513849524) (lf 1125977980355821582) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 118759605141657) (lf 9297870661063897497616) (lf 1098986069003108402) (lf 118759605141657)) (node (lf 516157) (lf 8043744282121173909550) (lf 516157) (lf 516157)) (node (lf 67626341195859) (lf 891790796242665480) (lf 67626341195859) (lf 67626341195859)) (node (lf 68727732019293) (lf 107756703334420) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 270367) (lf 6715425574329711493144) (lf 1107994367904022598) (lf 270367)) (node (lf 1663051) (lf 108862456250376) (lf 1663051) (lf 1663051)) (node (lf 8523604047) (lf 111055640870920) (lf 8523604047) (lf 8523604047)) (node (lf 3293461) (lf 1107967979624415254) (lf 3293461) (lf 3293461)))) (node (node (node (lf 13624254603) (lf 3162451) (lf 909811794372542490) (lf 13624254603)) (node (lf 16174686381) (lf 9372026939125384740892) (lf 16174686381) (lf 16174686381)) (node (lf 14027448525) (lf 1098966829831716886) (lf 14027448525) (lf 14027448525)) (node (lf 140203907735787) (lf 7453376395475658784780) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 7674638256168252850316) (lf 878288798419763216) (lf 9224443983734231646244) (lf 7674638256168252850316)) (node (lf 138001394393243) (lf 7379508369780556333096) (lf 138001394393243) (lf 138001394393243)) (node (lf 103367511432038939215052822) (lf 945863684692525124) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 136905775308983) (lf 9224254820455253835790) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 102815008776339) (lf 9371729694952907980816) (lf 115455969345586) (lf 102815008776339)) (node (lf 2105533) (lf 9371900852629469298742) (lf 2105533) (lf 2105533)) (node (lf 138003542139083) (lf 134148203380744) (lf 138003542139083) (lf 138003542139083)) (node (lf 69827243729007) (lf 945864778902454292) (lf 69827243729007) (lf 69827243729007))) (node (node (lf 98967322140804) (lf 8043681219631762702360) (lf 1108000964973789266) (lf 98967322140804)) (node (lf 44535388921925) (lf 1157515273583230988) (lf 44535388921925) (lf 44535388921925)) (node (lf 1056863) (lf 108858899480584) (lf 1056863) (lf 1056863)) (node (lf 3473693) (lf 9002893895968383074326) (lf 3473693) (lf 3473693)))) (node (node (node (lf 86321394720901) (lf 3375457) (lf 891802890870800420) (lf 86321394720901)) (node (lf 64324987412501) (lf 8043564129339985739806) (lf 64324987412501) (lf 64324987412501)) (node (lf 185823505596499) (lf 1098966830100152346) (lf 185823505596499) (lf 185823505596499)) (node (lf 62129856946257) (lf 909805195020632078) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 2080579607) (lf 1144046259834699888) (lf 1098986069003108394) (lf 2080579607)) (node (lf 8389107757) (lf 8855247897879028072492) (lf 8389107757) (lf 8389107757)) (node (lf 9076798002144061571270) (lf 1126008769299300422) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16712130805) (lf 909809593067159572) (lf 16712130805) (lf 16712130805))) (node (node (lf 85835946946058649289785356) (lf 8043699229632225706000) (lf 9002902928456405270596) (lf 85835946946058649289785356)) (node (lf 117111747322053) (lf 9372026955618059157562) (lf 117111747322053) (lf 117111747322053)) (node (lf 9224371956933029609626) (lf 882790193923571720) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 1056895) (lf 137447141638164) (lf 1056895) (lf 1056895))) (node (node (lf 12416524453) (lf 8043492070646436053020) (lf 12416524453) (lf 12416524453)) (node (lf 121509793800333) (lf 725164211931660302) (lf 121509793800333) (lf 121509793800333)) (node (lf 1777873) (lf 1099009158747635720) (lf 1777873) (lf 1777873)) (node (lf 3195179) (lf 1098960780235997206) (lf 3195179) (lf 3195179)))) (node (node (node (lf 2080514063) (lf 3539313) (lf 1125990074983792676) (lf 2080514063)) (node (lf 16577405111) (lf 9371765731446508404766) (lf 16577405111) (lf 16577405111)) (node (lf 64327135158341) (lf 90170758889508) (lf 64327135158341) (lf 64327135158341)) (node (lf 8389599349) (lf 7231862345302922264590) (lf 8389599349) (lf 8389599349))) (node (node (lf 118209782210711) (lf 7526974222785304559632) (lf 115455969345578) (lf 118209782210711)) (node (lf 4228341791) (lf 9371864818334892130348) (lf 4228341791) (lf 4228341791)) (node (lf 8120901657) (lf 1108019659557224564) (lf 8120901657) (lf 8120901657)) (node (lf 140204713140443) (lf 909817289648668692) (lf 140204713140443) (lf 140204713140443))) (node (node (lf 52231030431771) (lf 7526974227183351070744) (lf 1107993268392394820) (lf 52231030431771)) (node (lf 113263121064130) (lf 137449759055994) (lf 113263121064130) (lf 113263121064130)) (node (lf 16980353243) (lf 1071946878649925640) (lf 16980353243) (lf 16980353243)) (node (lf 3424519) (lf 7305649325995941199894) (lf 3424519) (lf 3424519))) (node (node (lf 846773498580074636) (lf 7527055294175667142684) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 100949364644900102929432590) (lf 141297579147284) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16712081609) (lf 7305586270103599759372) (lf 16712081609) (lf 16712081609)) (node (lf 3408183) (lf 9224110711864247484442) (lf 3408183) (lf 3408183))))) (node (node (node (node (lf 188431) (lf 3162443) (lf 882790196608270362) (lf 188431)) (node (lf 7583703087) (lf 9297996768450533867548) (lf 7583703087) (lf 7583703087)) (node (lf 8781650092016033906830) (lf 137449758998548) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7315497005) (lf 76973062045708) (lf 7315497005) (lf 7315497005))) (node (node (lf 26939175854093) (lf 3416479) (lf 9076707901557701165092) (lf 26939175854093)) (node (lf 16711622825) (lf 8855419026968287068190) (lf 16711622825) (lf 16711622825)) (node (lf 1761367) (lf 115459526115378) (lf 1761367) (lf 1761367)) (node (lf 69827109511223) (lf 945833992576712718) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 50031738724379) (lf 6862963493724590800912) (lf 945864778902454322) (lf 50031738724379)) (node (lf 466993) (lf 9371765743541136310324) (lf 466993) (lf 466993)) (node (lf 67626341195803) (lf 1107963581577674760) (lf 67626341195803) (lf 67626341195803)) (node (lf 114852675792889672658288700) (lf 7248166932) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 1319071) (lf 7896017195049270280216) (lf 9224471024023693590598) (lf 1319071)) (node (lf 181425459003467) (lf 134151224066056) (lf 181425459003467) (lf 181425459003467)) (node (lf 14967070927) (lf 134148203626504) (lf 14967070927) (lf 14967070927)) (node (lf 3424537) (lf 909809593067388950) (lf 3424537) (lf 3424537)))) (node (node (node (lf 909811796654784651) (lf 3293523) (lf 9076743924857162055706) (lf 909811796654784651)) (node (lf 32439284441139) (lf 6420241643651337650206) (lf 32439284441139) (lf 32439284441139)) (node (lf 14027432137) (lf 738678859909857306) (lf 14027432137) (lf 14027432137)) (node (lf 140203907735727) (lf 7748542315054057996300) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 14161207443) (lf 878304192388087836) (lf 111055640870954) (lf 14161207443)) (node (lf 1126004373065261210) (lf 9372026945722454507560) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 135804250415303) (lf 1157555959272161348) (lf 135804250415303) (lf 135804250415303)) (node (lf 1144050661371822294) (lf 7748542316153569624078) (lf 1144050661371822294) (lf 1144050661371822294))) (node (node (lf 6862900449933387776138) (lf 9371765723749927010320) (lf 130849266565170) (lf 6862900449933387776138)) (node (lf 1450145) (lf 9372080996614564446262) (lf 1450145) (lf 1450145)) (node (lf 138003676356819) (lf 882787994900283400) (lf 138003676356819) (lf 138003676356819)) (node (lf 115457138711704186634747998) (lf 1107994367903711252) (lf 115457138711704186634747998) (lf 115457138711704186634747998))) (node (node (lf 1425576) (lf 9372026936926361485336) (lf 1099009158747635820) (lf 1425576)) (node (lf 59929625469003) (lf 882794047046451212) (lf 59929625469003) (lf 59929625469003)) (node (lf 1056857) (lf 945866977925742600) (lf 1056857) (lf 1056857)) (node (lf 3408159) (lf 7748524306153106620438) (lf 3408159) (lf 3408159)))) (node (node (node (lf 112711552868493) (lf 3490145) (lf 1071946878649974820) (lf 112711552868493)) (node (lf 103366442524836) (lf 9371729702649489375262) (lf 103366442524836) (lf 103366442524836)) (node (lf 133605361361107) (lf 90170758348836) (lf 133605361361107) (lf 133605361361107)) (node (lf 16175194321) (lf 6051207674188580175886) (lf 16175194321) (lf 16175194321))) (node (node (lf 47832447000599) (lf 7379382255796850196496) (lf 945864778902454314) (lf 47832447000599)) (node (lf 12685107357) (lf 9371765739143089799212) (lf 12685107357) (lf 12685107357)) (node (lf 9076798002144061472918) (lf 115459526328402) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 9445854497302812229816) (lf 1098960780235292692) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 103914386186381) (lf 9298086833846011674640) (lf 909834884116725828) (lf 103914386186381)) (node (lf 954875284611965122) (lf 7896134317226884448332) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 6241869909) (lf 84669643309064) (lf 6241869909) (lf 6241869909)) (node (lf 2105599) (lf 693636808805924886) (lf 2105599) (lf 2105599))) (node (node (lf 163831125229611) (lf 9371657643955939688476) (lf 163831125229611) (lf 163831125229611)) (node (lf 990906280989769868) (lf 882794047180668942) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 1712289) (lf 7231763265011608305676) (lf 1712289) (lf 1712289)) (node (lf 3326251) (lf 9224443976037650251798) (lf 3326251) (lf 3326251)))) (node (node (node (lf 43433863553039) (lf 3375481) (lf 882795694166409252) (lf 43433863553039)) (node (lf 1107989974287310998) (lf 7822257243650597011486) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 102762089264516544363790356) (lf 1098968476816801825) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 68727329169461) (lf 738668411462385678) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 963870386419859607) (lf 8043483056850111528976) (lf 130849266565162) (lf 963870386419859607)) (node (lf 4228243487) (lf 9371909854331165917228) (lf 4228243487) (lf 4228243487)) (node (lf 14564384921) (lf 882782497342062600) (lf 14564384921) (lf 14564384921)) (node (lf 139105067032763) (lf 1107975676205760532) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 86441664369572614550798350) (lf 7379409281792660979736) (lf 9224444001326417690692) (lf 86441664369572614550798350)) (node (lf 40136939708425) (lf 88520215609352) (lf 40136939708425) (lf 40136939708425)) (node (lf 14832803997) (lf 3355787272) (lf 14832803997) (lf 14832803997)) (node (lf 3326221) (lf 8781388851895389683734) (lf 3326221) (lf 3326221))) (node (node (lf 103365704188044) (lf 6862999529118679597084) (lf 103365704188044) (lf 103365704188044)) (node (lf 114912858267791) (lf 17247322132) (lf 114912858267791) (lf 114912858267791)) (node (lf 16644964552) (lf 9224047653772882788364) (lf 16644964552) (lf 16644964552)) (node (lf 3375425) (lf 909811792090578970) (lf 3375425) (lf 3375425)))))) (node (node (node (node (node (lf 1204363) (lf 3522881) (lf 1125984577425588250) (lf 1204363)) (node (lf 11142328850567662002190) (lf 6863008536317934354460) (lf 11142328850567662002190) (lf 11142328850567662002190)) (node (lf 122609439694991) (lf 108862456250388) (lf 122609439694991) (lf 122609439694991)) (node (lf 16846282987) (lf 693631315676971020) (lf 16846282987) (lf 16846282987))) (node (node (lf 96217938927759) (lf 3506553) (lf 7453376408669798318116) (lf 96217938927759)) (node (lf 3825541145) (lf 9297996769550045495326) (lf 3825541145) (lf 3825541145)) (node (lf 121510330785989) (lf 1157562554194542628) (lf 121510330785989) (lf 121510330785989)) (node (lf 139104933028053) (lf 78068681359374) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 84628054252200188107210772) (lf 6641539514444890226704) (lf 1126034055449444394) (lf 84628054252200188107210772)) (node (lf 12819325087) (lf 9372080991117006307372) (lf 12819325087) (lf 12819325087)) (node (lf 14564270233) (lf 1125976880843948040) (lf 14564270233) (lf 14564270233)) (node (lf 9372081034555501134010) (lf 111055640805396) (lf 9372081034555501134010) (lf 9372081034555501134010))) (node (node (lf 122606218076303) (lf 7379454317788934766616) (lf 909835983628353606) (lf 122606218076303)) (node (lf 119310502125765) (lf 88521021014024) (lf 119310502125765) (lf 119310502125765)) (node (lf 6376087639) (lf 7248101384) (lf 6376087639) (lf 6376087639)) (node (lf 3457297) (lf 882787994900447254) (lf 3457297) (lf 3457297)))) (node (node (node (lf 2751602697) (lf 3342667) (lf 7453376403172240179226) (lf 2751602697)) (node (lf 7583703057) (lf 8043708243428550230044) (lf 7583703057) (lf 7583703057)) (node (lf 5436465169) (lf 882794047717539862) (lf 5436465169) (lf 5436465169)) (node (lf 69826572574767) (lf 76973062111244) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 82209907356971112272592904) (lf 3359103) (lf 9076743930354720194596) (lf 82209907356971112272592904)) (node (lf 67624193450035) (lf 9298239963929923944478) (lf 67624193450035) (lf 67624193450035)) (node (lf 52232641470487) (lf 134151224066098) (lf 52232641470487) (lf 52232641470487)) (node (lf 1684412239320891446) (lf 7305793436785970806798) (lf 1684412239320891446) (lf 1684412239320891446))) (node (node (lf 1270064576834289691) (lf 7895981161854204739600) (lf 1126008766681628722) (lf 1270064576834289691)) (node (lf 1564857) (lf 7600959377255090946100) (lf 1564857) (lf 1564857)) (node (lf 104575551798932480008470554) (lf 3355607048) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 139105067049149) (lf 909834881834975252) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 3557138469) (lf 7379535382582227583000) (lf 1098989367538319434) (lf 3557138469)) (node (lf 129207314800843) (lf 88520081440780) (lf 129207314800843) (lf 129207314800843)) (node (lf 14967038111) (lf 945863679390810120) (lf 14967038111) (lf 14967038111)) (node (lf 3244315) (lf 1107967979624480790) (lf 3244315) (lf 3244315)))) (node (node (node (lf 42334217805837) (lf 3424599) (lf 1125984577426128922) (lf 42334217805837)) (node (lf 1482805) (lf 8043555122140730982430) (lf 1482805) (lf 1482805)) (node (lf 16174948497) (lf 891797397272313882) (lf 16174948497) (lf 16174948497)) (node (lf 140203773255855) (lf 1071933684510982156) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 46732801155093) (lf 927848736225869854) (lf 135247849472042) (lf 46732801155093)) (node (lf 4094124085) (lf 6862999537914772619308) (lf 4094124085) (lf 4094124085)) (node (lf 135804116164807) (lf 945864784204152902) (lf 135804116164807) (lf 135804116164807)) (node (lf 2039929) (lf 1098956382189486094) (lf 2039929) (lf 2039929))) (node (node (lf 8043618172539877081226) (lf 9297996761853464100880) (lf 1126030756914511922) (lf 8043618172539877081226)) (node (lf 1630403) (lf 8043708259921224646714) (lf 1630403) (lf 1630403)) (node (lf 138003407855819) (lf 1071939182068416520) (lf 138003407855819) (lf 138003407855819)) (node (lf 140204578889967) (lf 1107996566926999572) (lf 140204578889967) (lf 140204578889967))) (node (node (lf 10920724719606218129416) (lf 6715326497336932417564) (lf 9224471046013926146158) (lf 10920724719606218129416)) (node (lf 100344827939109294114897932) (lf 141296640294924) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1827025) (lf 1126010965704917000) (lf 1827025) (lf 1827025)) (node (lf 3178789) (lf 9224263832052555104278) (lf 3178789) (lf 3178789)))) (node (node (node (lf 6346382602072256233604) (lf 3285391) (lf 891802890870865956) (lf 6346382602072256233604)) (node (lf 1098981675520925860) (lf 7822230222052832739358) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 8043744303020015894674) (lf 882795695575695396) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16846332147) (lf 9224047654872394416142) (lf 16846332147) (lf 16846332147))) (node (node (lf 100615582834835) (lf 5829873768000938803216) (lf 1126008766681628714) (lf 100615582834835)) (node (lf 12684992669) (lf 8855274919476792344620) (lf 12684992669) (lf 12684992669)) (node (lf 8120901719) (lf 1157559258746617938) (lf 8120901719) (lf 8120901719)) (node (lf 69827243499579) (lf 891797393312530452) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 990895282853224588) (lf 9372026932528314974224) (lf 945863681135755332) (lf 990895282853224588)) (node (lf 47834058006599) (lf 9372026971011221946454) (lf 47834058006599) (lf 47834058006599)) (node (lf 8389369941) (lf 90162772344840) (lf 8389369941) (lf 8389369941)) (node (lf 3350935) (lf 8781343815899115896854) (lf 3350935) (lf 3350935))) (node (node (lf 59926403964965) (lf 6862963500321660567580) (lf 59926403964965) (lf 59926403964965)) (node (lf 61028331806795) (lf 141296774512654) (lf 61028331806795) (lf 61028331806795)) (node (lf 16242262210) (lf 738667307118788620) (lf 16242262210) (lf 16242262210)) (node (lf 3162419) (lf 7305649328194964455450) (lf 3162419) (lf 3162419))))) (node (node (node (node (lf 11074117765) (lf 3293509) (lf 945840589646479386) (lf 11074117765)) (node (lf 12819226767) (lf 7527109337371195686940) (lf 12819226767) (lf 12819226767)) (node (lf 131405532684431) (lf 115457378631700) (lf 131405532684431) (lf 131405532684431)) (node (lf 8389533805) (lf 7453223273088327909388) (lf 8389533805) (lf 8389533805))) (node (node (lf 113811198828687) (lf 3219847) (lf 9002902910864219226148) (lf 113811198828687)) (node (lf 12416639145) (lf 8855355976573503766558) (lf 12416639145) (lf 12416639145)) (node (lf 134705007206597) (lf 115459526115370) (lf 134705007206597) (lf 134705007206597)) (node (lf 1135043461982863572) (lf 945833992576647182) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 118757994471574) (lf 7600770206279531741200) (lf 945863679390810162) (lf 118757994471574)) (node (lf 12819226783) (lf 9371783754641110941742) (lf 12819226783) (lf 12819226783)) (node (lf 51133398278219) (lf 78068144259080) (lf 51133398278219) (lf 51133398278219)) (node (lf 9372076526007534436538) (lf 134148203560980) (lf 9372076526007534436538) (lf 9372076526007534436538))) (node (node (lf 8191210140627843104910) (lf 7822194189957278826520) (lf 9224317901636362715206) (lf 8191210140627843104910)) (node (lf 14027399365) (lf 10804936712) (lf 14027399365) (lf 14027399365)) (node (lf 6376054863) (lf 137447141097480) (lf 6376054863) (lf 6376054863)) (node (lf 3195157) (lf 82470620184598) (lf 3195157) (lf 3195157)))) (node (node (node (lf 40134926082057) (lf 3539277) (lf 9002902905366661087258) (lf 40134926082057)) (node (lf 16174686383) (lf 9150566931048665137180) (lf 16174686383) (lf 16174686383)) (node (lf 7583965257) (lf 88520753250326) (lf 7583965257) (lf 7583965257)) (node (lf 1648379043718479918) (lf 9002893890470824935436) (lf 1648379043718479918) (lf 1648379043718479918))) (node (node (lf 97316511015053) (lf 3473791) (lf 1107975676206350372) (lf 97316511015053)) (node (lf 67623924949019) (lf 6641602578033813061672) (lf 67623924949019) (lf 67623924949019)) (node (lf 65427317907527) (lf 891820489163980868) (lf 65427317907527) (lf 65427317907527)) (node (lf 136905775538359) (lf 8781532962685419290638) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 102814874558611) (lf 9297933711458680799248) (lf 1098989367538040882) (lf 102814874558611)) (node (lf 1548473) (lf 9372026952319524274228) (lf 1548473) (lf 1548473)) (node (lf 121510733439179) (lf 115454224007176) (lf 121510733439179) (lf 121510733439179)) (node (lf 1153060609606779068) (lf 1107993268392067092) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 99517145063557) (lf 7600959361861928157208) (lf 9224471026222716846154) (lf 99517145063557)) (node (lf 8634058123378647646346) (lf 1157507577001721868) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 778333) (lf 1107993268392067080) (lf 778333) (lf 778333)) (node (lf 3375389) (lf 7748515298953851863062) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1207006484530167821) (lf 3490139) (lf 9224480007033692536858) (lf 1207006484530167821)) (node (lf 33538661834773) (lf 6641611579735509680158) (lf 33538661834773) (lf 33538661834773)) (node (lf 1522266157846528083) (lf 1157540563290570778) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 1144046262788145326) (lf 9003083041655174840332) (lf 1144046262788145326) (lf 1144046262788145326))) (node (node (lf 1243039680132481045) (lf 878300894926897196) (lf 945863679390810154) (lf 1243039680132481045)) (node (lf 4094074909) (lf 7822230229749414133804) (lf 4094074909) (lf 4094074909)) (node (lf 122609976533143) (lf 1071965573770756166) (lf 122609976533143) (lf 122609976533143)) (node (lf 113643749955258445950812216) (lf 82466727706644) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 51129237069845) (lf 7896107262643771342864) (lf 7748524331441874059332) (lf 51129237069845)) (node (lf 46734412161093) (lf 9150566947541339553850) (lf 46734412161093) (lf 46734412161093)) (node (lf 9224371956933029675210) (lf 738675003700232200) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 9445881521099197104318) (lf 130849266565140) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 1450153) (lf 7600770212876601507868) (lf 1450153) (lf 1450153)) (node (lf 112713566560397) (lf 88520215658510) (lf 112713566560397) (lf 112713566560397)) (node (lf 1810641) (lf 134148204101640) (lf 1810641) (lf 1810641)) (node (lf 3457321) (lf 9002956946363166375958) (lf 3457321) (lf 3457321)))) (node (node (node (lf 7527046286980775231620) (lf 3457393) (lf 1071946878650040356) (lf 7527046286980775231620)) (node (lf 93696104730989123407855638) (lf 6863008537417445982238) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1744981) (lf 1157533966891794468) (lf 1744981) (lf 1744981)) (node (lf 16846315731) (lf 9002704740385986658318) (lf 16846315731) (lf 16846315731))) (node (node (lf 100615985488019) (lf 6715317483540607893520) (lf 1098989367538040874) (lf 100615985488019)) (node (lf 1564735) (lf 8855337969871575646252) (lf 1564735) (lf 1564735)) (node (lf 5973385241) (lf 141303753916524) (lf 5973385241) (lf 5973385241)) (node (lf 1702429936633724986) (lf 90163309215764) (lf 1702429936633724986) (lf 1702429936633724986))) (node (node (lf 52228882915351) (lf 6641530511643681980440) (lf 9224317900536851087428) (lf 52228882915351)) (node (lf 1468220762757857351) (lf 88520216551438) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 8389369885) (lf 909817289648668680) (lf 8389369885) (lf 8389369885)) (node (lf 3514795) (lf 738672805079711766) (lf 3514795) (lf 3514795))) (node (node (lf 90673421238059478307602444) (lf 6715398554930970476572) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 61029271330891) (lf 88520752545812) (lf 61029271330891) (lf 61029271330891)) (node (lf 958533) (lf 1125976880844013580) (lf 958533) (lf 958533)) (node (lf 3309875) (lf 8781388854094412939290) (lf 3309875) (lf 3309875))))) (node (node (node (node (lf 122889) (lf 3293511) (lf 7305793443383040573466) (lf 122889)) (node (lf 3288719405) (lf 8043618171436002656284) (lf 3288719405) (lf 3288719405)) (node (lf 8781587041621250719886) (lf 141303619682324) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 68727060930605) (lf 882782497342308364) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 927837191354318991) (lf 3342715) (lf 909817291930681380) (lf 927837191354318991)) (node (lf 12416622745) (lf 9298086841542593069086) (lf 12416622745) (lf 12416622745)) (node (lf 1098997070630109380) (lf 107762944606258) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 1135043461982617780) (lf 882783596854001678) (lf 1135043461982617780) (lf 1135043461982617780))) (node (node (lf 1269787) (lf 9371657637358869921808) (lf 1107993268392067122) (lf 1269787)) (node (lf 516153) (lf 9372026949020989390894) (lf 516153) (lf 516153)) (node (lf 52232909905947) (lf 78072573444104) (lf 52232909905947) (lf 52232909905947)) (node (lf 68727732019261) (lf 108856349179924) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 270365) (lf 6862999526919656341528) (lf 1126008766681940038) (lf 270365)) (node (lf 50033081294923) (lf 111061479538696) (lf 50033081294923) (lf 50033081294923)) (node (lf 6375989279) (lf 115454224252936) (lf 6375989279) (lf 6375989279)) (node (lf 3326229) (lf 1125982378402332694) (lf 3326229) (lf 3326229)))) (node (node (node (lf 10403045515) (lf 3195219) (lf 945840591391571994) (lf 10403045515)) (node (lf 11879653521) (lf 6862945487022662680606) (lf 11879653521) (lf 11879653521)) (node (lf 14027448521) (lf 1157559254720086038) (lf 14027448521) (lf 14027448521)) (node (lf 132507192090831) (lf 7748524300655548481548) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 936845490254913678) (lf 878304191582781456) (lf 9224471005331995918372) (lf 936845490254913678)) (node (lf 138001528610971) (lf 9371765736944066543656) (lf 138001528610971) (lf 138001528610971)) (node (lf 119311441748167) (lf 107762944933956) (lf 119311441748167) (lf 119311441748167)) (node (lf 140204310421719) (lf 891790798793261070) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 120407194820755) (lf 7379508356586416799760) (lf 1071972167417741362) (lf 120407194820755)) (node (lf 1515697) (lf 9371909859828724056118) (lf 1515697) (lf 1515697)) (node (lf 121510733373595) (lf 738672804676943880) (lf 121510733373595) (lf 121510733373595)) (node (lf 69827243728991) (lf 108858899480596) (lf 69827243728991) (lf 69827243728991))) (node (node (lf 98967590576260) (lf 7896134288639582126104) (lf 1126015363751706706) (lf 98967590576260)) (node (lf 59928820162635) (lf 88520081621004) (lf 59928820162635) (lf 59928820162635)) (node (lf 761945) (lf 1071965570347876360) (lf 761945) (lf 761945)) (node (lf 3490077) (lf 9076680872263355498518) (lf 3490077) (lf 3490077)))) (node (node (node (lf 95117487743109) (lf 3408225) (lf 909817289648717860) (lf 95117487743109)) (node (lf 64324987297813) (lf 8855220868584682405918) (lf 64324987297813) (lf 64324987297813)) (node (lf 120410953392339) (lf 1107974029354909722) (lf 120410953392339) (lf 120410953392339)) (node (lf 62129856946225) (lf 78072573493262) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 30238650343447) (lf 5756068777307456864272) (lf 1107993268392067114) (lf 30238650343447)) (node (lf 8389107741) (lf 9150395803058917769260) (lf 8389107741) (lf 8389107741)) (node (lf 8191327264458147414166) (lf 1126008767151816774) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 136905775554777) (lf 945838390622994452) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 85837127663781805736280084) (lf 9298077826646756917264) (lf 9076689904751377694788) (lf 85837127663781805736280084)) (node (lf 112713432342661) (lf 7600977402648716738632) (lf 112713432342661) (lf 112713432342661)) (node (lf 9224362949183415074970) (lf 891797393312530440) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 1056893) (lf 1099009158747635732) (lf 1056893) (lf 1056893))) (node (node (lf 32438747504683) (lf 8855148809891132719132) (lf 32438747504683) (lf 32438747504683)) (node (lf 990906280989769924) (lf 738678859104550926) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 2105561) (lf 1108016358136594440) (lf 2105561) (lf 2105561)) (node (lf 3244331) (lf 1107967979624955926) (lf 3244331) (lf 3244331)))) (node (node (node (lf 5301739535) (lf 3211639) (lf 7305793448880598712356) (lf 5301739535)) (node (lf 12819292311) (lf 7379535385880762466334) (lf 12819292311) (lf 12819292311)) (node (lf 46734814781461) (lf 141298250907684) (lf 46734814781461) (lf 46734814781461)) (node (lf 68727597867093) (lf 7305649321597894688782) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 819742003801809042) (lf 7600761199080276983824) (lf 1071972167417741354) (lf 819742003801809042)) (node (lf 8523341883) (lf 8043708252224643252268) (lf 8523341883) (lf 8523341883)) (node (lf 14564384981) (lf 1126035157578367094) (lf 14564384981) (lf 14564384981)) (node (lf 139105067229403) (lf 945846087204503572) (lf 139105067229403) (lf 139105067229403))) (node (node (lf 86440483642843358226989070) (lf 8043483061248158040088) (lf 1126007667170312260) (lf 86440483642843358226989070)) (node (lf 117661167575234) (lf 88520081375240) (lf 117661167575234) (lf 117661167575234)) (node (lf 14832853149) (lf 1098968476816801800) (lf 14832853149) (lf 14832853149)) (node (lf 3178765) (lf 7453223278585886048278) (lf 3178765) (lf 3178765))) (node (node (lf 103365905588388) (lf 7600842270470639566876) (lf 103365905588388) (lf 103365905588388)) (node (lf 114912858300615) (lf 90170758299668) (lf 114912858300615) (lf 114912858300615)) (node (lf 16712081577) (lf 7453160222693544607756) (lf 16712081577) (lf 16712081577)) (node (lf 3359035) (lf 84665751126042) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 581647) (lf 3195211) (lf 8781532969282489057306) (lf 581647)) (node (lf 3288702993) (lf 9371783744745506291740) (lf 3288702993) (lf 3288702993)) (node (lf 1712209) (lf 725164212468531222) (lf 1712209) (lf 1712209)) (node (lf 68726792233005) (lf 882782497342373900) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 26939175854089) (lf 3441021) (lf 9224281854147646013476) (lf 26939175854089)) (node (lf 16711622809) (lf 9150566932148176764958) (lf 16711622809) (lf 16711622809)) (node (lf 65426915254355) (lf 10805411890) (lf 65426915254355) (lf 65426915254355)) (node (lf 66528440148023) (lf 78072573739022) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 50031738740763) (lf 7379472327789397770256) (lf 108858899480626) (lf 50031738740763)) (node (lf 1056825) (lf 7822257255745224917044) (lf 1056825) (lf 1056825)) (node (lf 67626072694859) (lf 1125977980355592200) (lf 67626072694859) (lf 67626072694859)) (node (lf 114852675792889672121417788) (lf 130849266090004) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 1319069) (lf 8043591147639215128600) (lf 945866979670638666) (lf 1319069)) (node (lf 181425459019851) (lf 141303619682312) (lf 181425459019851) (lf 181425459019851)) (node (lf 17114587355) (lf 135247849472008) (lf 17114587355) (lf 17114587355)) (node (lf 3473689) (lf 945838390623223830) (lf 3473689) (lf 3473689)))) (node (node (node (lf 1155085) (lf 3342675) (lf 9224317877447106904090) (lf 1155085)) (node (lf 1378133375436881971) (lf 6641602572536254922782) (lf 1378133375436881971) (lf 1378133375436881971)) (node (lf 16174948557) (lf 88521021145114) (lf 16174948557) (lf 16174948557)) (node (lf 132507191861423) (lf 909804097791148044) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 14161240211) (lf 981891931620196380) (lf 115454224252970) (lf 14161240211)) (node (lf 1126004373065261210) (lf 6641611587432091074604) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 119311441649815) (lf 1098986072023400516) (lf 119311441649815) (lf 119311441649815)) (node (lf 1144050661371822262) (lf 909805197302775822) (lf 1144050661371822262) (lf 1144050661371822262))) (node (node (lf 8043492070650799079562) (lf 7527109330774125920272) (lf 134148204101682) (lf 8043492070650799079562)) (node (lf 2105521) (lf 7896107285733515526202) (lf 2105521) (lf 2105521)) (node (lf 122610245066907) (lf 891795194289242120) (lf 122610245066907) (lf 122610245066907)) (node (lf 115457138711704186634747966) (lf 1126008766681628692) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 1491112) (lf 6198817663272125448220) (lf 1108016358136594540) (lf 1491112)) (node (lf 59928551710733) (lf 891801246301208588) (lf 59928551710733) (lf 59928551710733)) (node (lf 729121) (lf 111057922768904) (lf 729121) (lf 729121)) (node (lf 3440927) (lf 891795196839772182) (lf 3440927) (lf 3440927)))) (node (node (node (lf 95118293049477) (lf 3514795) (lf 1098968476816850980) (lf 95118293049477)) (node (lf 1098981675520925860) (lf 6715425577628246376478) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 120410819158163) (lf 141298250367012) (lf 120410819158163) (lf 120410819158163)) (node (lf 16175194289) (lf 675618012249899022) (lf 16175194289) (lf 16175194289))) (node (node (lf 3691241495) (lf 7526956208386795044880) (lf 108858899480618) (lf 3691241495)) (node (lf 16980091067) (lf 7379535393577343860780) (lf 16980091067) (lf 16980091067)) (node (lf 9076798001593970114710) (lf 141301337915474) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2056315) (lf 1125982378402168852) (lf 2056315) (lf 2056315))) (node (node (lf 121506572230797) (lf 8043735258429244735504) (lf 8781560013969997512772) (lf 121506572230797)) (node (lf 918844288368394372) (lf 9372026965513663807564) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 6241869901) (lf 1071941381091704840) (lf 6241869901) (lf 6241869901)) (node (lf 2105597) (lf 7231817313704694988822) (lf 2105597) (lf 2105597))) (node (node (lf 1417261) (lf 6862945485923151052828) (lf 1417261) (lf 1417261)) (node (lf 990904631520952460) (lf 891801246435426318) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 9445732885817342951584) (lf 7453124193896525578252) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 3457325) (lf 9224470997635414523926) (lf 3457325) (lf 3457325)))) (node (node (node (lf 5301854223) (lf 3408249) (lf 8781532974780047196196) (lf 5301854223)) (node (lf 3825655833) (lf 7896044219945569435678) (lf 3825655833) (lf 3825655833)) (node (lf 102762974726248130400632852) (lf 1098968479837356068) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 139104933028083) (lf 8781388847497343172622) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 963870386419851410) (lf 8855139796094808195088) (lf 134148204101674) (lf 963870386419851410)) (node (lf 8523341871) (lf 8855419034664868462636) (lf 8523341871) (lf 8523341871)) (node (lf 14564368585) (lf 891789696731021320) (lf 14564368585) (lf 14564368585)) (node (lf 140204578791643) (lf 1125990074983677972) (lf 140204578791643) (lf 140204578791643))) (node (node (lf 86441664369572614550765582) (lf 7822131139562495524888) (lf 9076897070334237114436) (lf 86441664369572614550765582)) (node (lf 99135164195684672269221896) (lf 10804690952) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 16980353229) (lf 107756703268872) (lf 16980353229) (lf 16980353229)) (node (lf 3211535) (lf 9002749780780306956310) (lf 3211535) (lf 3211535))) (node (node (lf 846773498580074636) (lf 7379508363183486566428) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 131405666967695) (lf 10804936724) (lf 131405666967695) (lf 131405666967695)) (node (lf 16644964520) (lf 6051225687487578062860) (lf 16644964520) (lf 16644964520)) (node (lf 3408193) (lf 945840589646413850) (lf 3408193) (lf 3408193)))))))
set_option maxRecDepth 524288 in
private def p37371 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x7342ff45678f6222743cd442b8eda21ba1a8c33b066a19cc133431b818e03145024225801e0032110c1a504cd01968e9875d0ec22cec3b18b390ebe2cf44688065166618541108b350cee33b41128351197108963b0875f06760cd434b836300260972110c567069a1d743b18b3900ca2ccc215875f167a18542b5876116761d4c19d83350f0600fc1e3882910561da43b6886d1142196c18d8221044a1c8456e8ab70ce619e458e81ab04cd1e0e3ae80651666176c1a0833f01722f1c49e45678f06175c2ed83930eba1d8c59c875f167a019459986150ba20d0419d8c13022a124c4d28101186202f426480fa80cb01942b38ced11021d743b0875f0bae172459a868f0cca19a46778cdf141632e41c48ccd09aa12a459b4a0b88ee304a440c0650ace33b43c1875d11a2176c2eb85d106820cec1aa814307ae304c08a8493134a19a408085e718620e8c94745678eba1d8459d875f167a175c2e886730cee2cd41aa849a80cb1d743b18b390ebe2cf42ed85d70ba2185c9508add253e24f42b383e1007e01945058a75166a4a5c9598880a52f1d743b092b9167522063af875d167a0b5c2b78763167210cc113819b0ec22cec3a98341110129d63af875d167a0b5c2b78763167210cc113819b0ec22cec3a983410cee13b4440c6d310fe22043b4876b0f621e1442c81590152170408b817300e604cc53a45678eba1d8c59c875f167a185c56e92a10ec22cec3a985d70ba20d0419d8335069a0d5459a867709da159c369887f0ed221042408115134a03149534bc78eba1d8c59c875f167a18545e38043252e282a952c03b00191e0e3ae876116761d8c59c875f167a176c2e88b9b0c2e185456e8b3325424adc95783e1007e0174032893d1416066c113856f05ae4ab43c187690f6205640ad92a5257313d495889a4a5431d743b08b3b0bae0d0419d828b25414ade3ae876116762cd4276875f167a19dc3b18b3917361854599861715ba1d4c19f83350da622043b58785253e2e7c49e82270d2e4ab465481fea55b00fc02e893d03364ab295ac6d3256719cc24d52b18bae0d0419d8114a55f1d743b18b390ebe2cf41aa8b330c2a2e6a952c1170eba1d8459d876316721d7c59e87530bb6175c2e88341066a126c0b2867314161b4c952814b1102185c30a876b15ba2ccc3c283e100ba24f411392ad886602b2955c2270866196a954c2d10e414a9e505806502cd4a9616b856f0da61c8443f92a3913a226a950c11513494a7e2ed8341067e017405c480f90a6203a94ec6690bcd4a6e3b887a2995306ac2ff4c81990232a460b5299a42221fa94bc5d106820cd40b34ca984a232a294ac2ad23d94a4e01b8146a523060409f528f89924a0a946c0bf251700dc00652898a3e114a943c75d0b52177a942c5630b0e48b2941c34706f1050e21e8142a45b48b40ad4133865a17240c7412f826604bc0065281833e0592926c5c1249a2162924c5c12492120293fc7550aba1b9c93cc5c124f21d0293ec62524f717049099279914e215293bc34b09ad49d6191924d100149ce0cf82dd06060d0a938c6670bcd49be11481fa82870d541c941418286001c0a0526d868a10dc2ce926924ba177c1d084ff06c549ae335827ca4d315c42b9836297f32fe45fb8342a4cf1ffc191525d886e49742ef526588ce11a43378554a4c70e841ee5261868a0d82922d2450645497e1a28362934712b413689a2a4bb0e1c20a525b868e003292cc03300cd495e1708342a4ab19ac35e5253855a0912928c4e72459493e3b88860a49b1b44925c76b110148b62e087b1113a215a0aad22d02a9492642b885d913a2102416c76f10ba170216ac2d50fc315ac30f81ef078e1f8442f882c8fbf1f7c43888a0a48f0c8c90992458ffa229e45488a6a4870e842a85241a152148484f523f88a648f6093923b90721e9e43c87a6a4730abc85c5237865248d619281fa990f2ed45d98342990b32146438342a467068490f85d7068548c62fd868ea45f19ac2f3425f83560b8412f410d83420432916c7b706461dbc4025227824e489c0ed522b86060ae2914d0b70bd242c2913c7a9244b219c3ec52238bd2425a910c3b307352ff65fd8bfd068547761cd91dd03b5044e0d085070225487e0d08112a43b0d142f3521b873a48664108838a42f1eac409c85311291d964098765103e0e6a3fbc8a90fed485630385e686e70d1c1b947458eaa16543a252138eaa1d12908c89d0f61483e3ad8659241b0c8c43788711005482e41c889190f22242445c00906f121164548844906322a441848639116218a904d1dd0739481e2e885c906820cb409b8553017a063240bc853102d481601891e8a40705a409347678ece1f72900c39f23ff47740ee477f911e1dfa8fec4c901fd208643c8820a3f70d2400883cf06c547e63e387d28f4b052c09280d10f4a1e36445878ca3ef052c09251f5848647ac22951f390a620f28f8c867107547be1c485fca3db115412291eb907a214c3f751e9802200328f3c0c7182d47960a580d08f8f222c3e351e384a6090a3bbc88b0eed478643387eca3bf476c1cf51dd8fb6476e4298824a3b30ee41ce51d78ec21d7426386bca3ab0aac12251d38ec61d842fe51d186aa0f5a8e7c14b009d4736018800c8faf21e43eb45e38bc617848e5c4c908d9472621782250cb1) (ReplayFast.packedGroup 6 0x19422b813109b104a63af875d0ec62db416b856f032e03c43b08b6b0ea6176c1a0833f0cee13b438e889b113e228c3b4876b0ede215c42187b70b82120459b83c111020e845b18427025104be22b849282571d8c3ae835706b62d6c5b2812b025d059619a832d0c160afa098c6b90bcd02762b580f10ec61d7419f833b066a0cb40ff8b05013a04c464381e7177104c604e875d0ec603c419a833f0ad607fc58281eb03da317a04ec75d0ec615ac04e876911361d7c5b682d70ade1d845b58753166a1c841a88b2e825f1d743b185db067e0d0407880b912ce175c19d8115170600b44de409f8eba1d8c2ed833f068203c405c896710821ec43af8b6d0ade065c3b08b6b0ba219dc276812b166e1204021834d013d04ae3b1875d0bae0d0419d80c5022a26f204fc3e1110102763af875d0ec62db416b819701e21d845b587530bb6175c2e88341067e1e6c43f809d165e4ac44de84f50516042408380c501722d944b3802b005a2af45ad809f034a06ac5828041256a087c1a6835511a210b43f0409f8ea60cec19a809e825302e44b3409f84ce19cc369409d8ffe1ef43cd875f0eba1d8c5b682d7032e03c43b08b6b0ea6176c1a0833f050a04a44de812b0b62139c5b38b3b01d603b4554806505f20c8c0bf8073016a259c04f87630eba175c19d8319013a05fc55480eb243d027e3ae87630ec22dac09584e716ce16c43cd8129137a0a143ff87bd0ebe2db416b819701e21d4c5d780eb01da2aa403282f9064605fc04f8b7a82571d743b1876116d60a143af8b6d0cf220a2094c285032e13d4061810681e31d7c3ae876316da1d845b5803f256226f40cc84f505161fcc597812b047a04ac094875d0ec603c455492b1137a066446a85d106820cd40b28117006604bc168800d16aa226409882f50ee62da43dd858d02f50b463af875d0ec62db43b08b6b0fe62cbc33c82d1025223543a98033025e00345aa813116d21584372871c82571d7c3ae876316da1d845b587f3165e19e409480f115524ac44de828b09ea00fc46a875306760cb406980d901ae2d9c032827d0d321ae4367887f0ed21ec44d28a35127a00cc00680bf0d2204aa4d2c1990ade030c59b493d8ba20d0419a81648f9f21c43e7486f81e64a0a400c199160d1fce19d83350ad609723cec7610ebe122c334868e8d3f02ec18dc033001904ce441879c82531d743b192b1137a0cec19a800f002204a412e886e82531d7c3ae876316da1d845b585d70ba20cec19a8ca081e304cc3b1875d0ebe2db446a876116d60cec19a832d01e204a413e80ef001a003c008825d165e19e44378c80825303c4099875d0ec64ac44de88d50b920d0419d8335065a09ec0c88129001a4814007825d063619b48eb89a486371d843af85d70ba204ac249869682531d743b1832d0b920d04078827b031a045c34c876116d64ac44de828b09ea066401f875f16da1d4c09480bf146a04ac2b782d70ce6056494c86ce81e31d743b192b1137a1d8407886bf0cca19b4095c75f0eba1d8c5b6876116d6175c2e8833b066a098424a893c81e30194099875d0ec21d8c5b592b1137a0a2c27a8199007e1d7c5b688d50ba20d0419d833501e20034007801104ba2cbc33c831b01a604ac0b2823d946a15bc0618b370ace041a095c0d30ebe1d743b18b6d066a04cc46a80f1001a0cec007825d165e0b443f9876116d64ac44de828b09ea06643a985db06820cfc0c080b712ce04ac0838c0117a22e0c3ce826b013e1dac096c801064504ae3b1875d0ec22dac09988d501e200343f9869f16ce0cd419d800f04ba2cbc00892b1137a1d7c5b685d70ba2030c0638a3516ca017c030812b025a124c22c88d116aa2da438486190dca08f48a1431b90de30dc5cf8101182d03c63ae87610ec62dac2eb85c906820cb418d869f16ce03c426c80bf031904ce1a0803102650c6e3ae8763256226f42eb85c9063602ec05f8c3909b2337a18dc5c906820cb418d818c825317441a08335025205923f9ccab0ec61d7419d8335001e09746418c1b04a22cba18dc0d30eba1d843b18b6b256226f414584f50ebe2db43a985d106820cd4196831b02ca19cc51a86cf0ade0b5c43e887f0ee61da43f9889b04e21c741788bc68f071da43c1431b8ebe1d743b18b6d0ec22dac2eb85d106820cec19a80bd0176098424a8165165e2d9418d8679182d337e06e8b669943126c133893d96ca24f45974c318332042c0568c138f3a220c3c24bc78dbe2d8615f8b5496bf22a43f94b3d8ce619e41308b2e96770d0419d85d702211e8642f87a0967300e40064b3785ae056a59ac67925512cce58e88548f0f1e7444188588edb1db43c34b298ee2214258ec8a90f752c1e085856702b52bd635487e915bb223c43b4a0588a247ac1204133806604ca30cc7630ebe1d74502861916d92ade28f929494eb17843474a0b8b821b4c92588588c3318645834a058ec61d7450246058ec61d843024a058c2a187c58249a58ec61d842ed85d7072617f249ec67923cd23463b1875d16be1d7c5b0860f194215ac63b875d11a22ca41288c1291a30cec19a825c91031d743b18b5f0ebe2d8419a833f0ad607fc57a861718ee0cec609888119411e2e3b8878a910309741288b2890df1d843af85d70ba21a4434b8669092520a63a9878390fe1b4a2b5c7610ec6)) (q (ReplayFast.packedGroup 6 0x1ea23c9c8670f251de643c87788b8321842e0485790b6170242ac8590b81201642b85c0900721542e04323900a0c8a3bac8030645008e3ba80228f630d149024179832a05e20bdc19502f505f60ca817c82ef06540bb40ab833602aa0bfc19502fd1e662d387988ebf1d7c3d845c980221722088c1a102210d8600983608bb70d242ed488f85b649ba1a8c19b06a11dae2b1876a8ec71d6c9554761868a49a20a1c4ff0285097e14a825e8173068c05c40b3834602ca05bc1a3016d0d7e1a2835e816b068c05a4163833e058a1d6c349075906460ce8190831b06740c646638ec6198a234c34b08d1119e1a5846688cb0d2c232475d8eb647221aec34506b90dde1a3837686eb0d1c1ba446b869611aa236c34b08d90ea61a483a887630d241d8411583420452087c1a1021d0eae1a483aa875f0d241d747318ebe1cc23a8c75d0ea11b763b086dc8bc702f42f1418b833a062a0c7c19d031d1d3e3ae874e8e9b1d743a6474b8eba1d2a3a4c75d0e911cbe3af872e8e5b1d7c396472b8ebe1caa3dbc1a30f6d03b60d080ec8f9b220c3e64877848a1fb40ed4807864617049278806907b17b48cf47fd8ffa0c8a41dc455106e20ec41e888f10ce214c43b88230fde1aa4353839f048216543a1828524892d8e1918809100d2d8612281dd0fdb48943f64b5b8302024a1bcc34706f12cf67ba8fe7167702ec0c0929286f3103c1bc4363868a0e7422983b308de0d8a599c40f11a300dc4684b2f89522ca628f8b17873e107690c8454882f10742e3841696270d149384b1184d20912412c66f0bcd204e377881310492c1e15091ec960b148c2294b018a46115255ec5490761224e4338892946b2c4430b8b1294670abc50fc7350a462d4a4dec7350ddd259e292839e92a707940ed493d8dde482c22a49338176060407f48d5895611523eec7dd0dde1fec44b48d183020262432c88f10c9226e1f1839e91032b844f38043123921061df81eb0ffd20a657286e316011ffe90481da80cb18ac31480648fe724cc4a9808112191f8603d807d14a91e8e0cb80c5050e042a2b3c10b0702159c3d147c58d06179a3ddc62f0736476c43447b7888e08ec05b47b185d61cba3cdc43d0ae6177a32cc75b0cb11e660d080eb03211e263af82990d121b720b3c19f02cd1e1e16b871e8f072c743cc40ed81da0a4408847818b86171c1ee477389f2168c21b85de878f0d3c21483c68ee3065421080810edf1704599817e8ed7065c165811d02ad1da60bd852916521f123a9c4e901b2041a32dc19b008615b40ad461984a6095c78b4605851613d42e08787020d176e01a83aa822313f408845d78712474a2e8c289038d17261e7803500d1159e404881a863702fc18d452d818a15a440043c190be1e221a8c227086602a21a0c4c901f10cfe451833b90be1eda19ac6650bcd04c60988a33143e047c4ee413182622a2408d8b52865b0d1c2f342d18be6321a15fc35507c108f61a380bd0cd2472a0d6c7710f890596906865a8263047408c8aa282570ac40ed40f181e2240c023893081e3010c02289ec813b0d1c1c4836080cb1d8c3ae85d106820cd4078806502ce28d2032c0f10eba1d8c2ed8341067e0cec19a832d013a034c05c923312ce26f403288d100862dec0808baa80cb176c07880650ba20f7204fc197013d04a627681970516031404fc10b0ace055a032c1290ec61d740988b690a9a00ec04e80d301e223542ed8341067e0cec19a832d017248cc4b389bd013e481c55480d701b201945b3827d0d72179c1d383a503f62d8c04988d10c3201ec5f3409f8ec61d7404f812b16c9027e3ae87610ec62dac19f832d066a0cec04e80d3246626f414584f50ebe2db43a986770f06027a095c75d0ec604a401d88d5001a1d743b1833f065a0cd419d809d01a648cc4de85db068203c405c8967025204c45b4854902ca2d6c302802d16f601040218b05110206b40958b8b0be62e4a0b2c5d70ba20d6424941318ec61d74098858716ce027406985d70b9216245b1832d068216345548191080a135c225875f16da15bc0948117072a16cc039808912ce023c58b821b02ca1dcc425852d0dbe143405f803b0292051419a82ba82cb0274069875f0eba1d8c5b682d70ade065c19f833b066a0cb43c087af0156055c0809233137904c63af875d0ec62db40988b550dca0592098c131066a0cb415d41658252045c1ca875f0eba1d8c5b682d70ade1d845b5875306760cd4295884b0ee6226459e871c8263143404e80d30ebe1d743b185d70b920d0419d832d0c161c14335866f04fa13640328b6701ba08f2094c09d01a61d8c3af875d0b920d0419d832d031a2aa40948b6902360d444de80d700ca04c462d860b24d61c12098c75f0eba1d8c5b68335065a1b7c3728b6082530274069875d0ec6175c1a0833b047a04a43ae8763065a172404e80d306820634554875f0bae174406c80d716ce019409882bf16ca115c2a984d90c161ae438341318eba1d8c094816502622d9415fc0c517e904a63ae8763065a172404e80d306820634554833502de04645aa82d116ca0d444de80c502521b7c15f4351813a034c59d42d18eba1d8c19685c9013a034c1a0818d155204645aa81650bae0cec098823d822226f2098c75d0ec60cb42e4809d01a60d040c68aa911aa175c06c80d716ce) (ReplayFast.packedGroup 6 0x7e43ed91f308a211bc579878109be1d4457e862515f64b8e21f866295e72bcc1ae839109b54af601b81bd012a02640e780b9030e07e422084df15e5482601b80bb16ca060409f87db02921dec0274c179fce305c05d8ca19eea2cf600c8d6c8ee312942f6820324ca127425484ad19561dc4290839d1046209c8f087671942077410081c104d20914833477198de31ac1ca8fe70176305c0f5877103b2184c3ed83e307e2476c73b839d1266234459e827304120ada3b8cc6f18d6188c1008205037a070473b828f039e0adc95e44a5894a0ecc1df85ed0406499431183950ee21f6c43d861d03b2076c10082050542070413486a90c5630e49044c17868a305a904d20900424b8c972c01b1a9d4b8e9718ddb257a37c2971c34500221a7c00d8d36a41335b47f38e77257a205e00c8f748ee3205c8f992090ee1305e7068c171fcd1dc692f835d00220dec9598e0c894b0efc2f6820324ca0d14254849f095a12946558c6d1c1a004434f8fe70ee2419a932c6230d320e2493f8c5b06ea12741f185a324ca0e6c40f8add0c2608040de81c1039e09a4970c6a70d8e4b6e2fe92bb8872198a932c49d08960ecc1df835f06ba004423784f71bfe33ec26c845110721f5c410839f002e18742868ddb24ca076a942c62b0402320c354520d903e2074411882715ba218c8f8876708a207642378201038209a435386a90d8e189c942868e98fb0e7c454d21908a506ee19483370416073c13e81ba84071a642f6820303d622a463e8de7a5ba423263ed2db0d3217b410181eb115231f42f492e098fb31f4706906717a248347f347718a420ecc1de925f08de114c41c883f0f4e1f5c41087f10ee20e7a454c44b0712175c93f8c5b06ea0f8c2d192bb0736208c8f88de718f23fbc7098011115249ac2ea84d89bcf0e241ba85a3093a175c30383fb16264b8c228846f08f249840088de6a5c731fc9358e14a5c3181c9704203840617b42f48c7d25c2181c96e52e196264b7e00d8d76a5bb006c6ba520d868a004434f8f75241a3bca942c7110c4131f6846908f1077181c5894203a5b617b436f838906ea0f8c95d839b23ba207c40e882705422b74431876703b2080417981c104d206f42f481cf0d4e1aa436387590e6617f432984390cc61884303840f0e220b3458992850e1231f483882030a1a20ea95dc38907660efc95d835f081e00446ed801719f54b6e2f6849d095249fc846860716264b662f4908ea5af082c96ac1cf03794b4e00b8e62a5a304fc0cf815f0bbd4b3e23c8450a59b06fc07d92cb83a204528e5c7d7239530e62908c38a59348641cf52c78bd641fa309c39b0f76209c30992c58ece0762961c38917714b061458806a57f0e141ba470b87120dd2384c70b0bc21c2295ec03711a22cec0c08545012210ec20952bb87660efc1af80111c254ae68f89208a56f0f741ae45138a260fbc1cf52b58022497a959c3eb06dd4ac62f585e90bce199c84052af83ae091220ec41d07392cf6286852116794ab63e18322a5570f8c954c16901314a9e286839ea543143459d529f8bd641da94cc5eb1ce94a5e92588aca50b17a45898e80906720cc42b527f87120dda935c01124c20d7c27b85790bbd49a627d86dca4cb0a8459d524f96ce1d0a919c01323e6476c1b1c52106c548b624e84ad25060f8c1cf839b0a420efc1dc901f1c5a21c47d95225838606fa3b8c2ab048a049c0ee826b0ee1486e1848342a41b09b45f3520988de1142903c181012148160e081bd030a47a6147827c856f0ad415b51e784b2072c0da42b7856e0d0a8ebc6f10bcd474e2c182eb02cd472e15081daa39321fc951871c99df082c676c1c903790f561ea925e99bf026c0264cab895212b47ba4ca18556419a641c269038132061cf8c5f893a0f8c9414c5b8a420dd41bb83e3093a30e61cf921910cd30de290921b10cd306e3bd87da982f00cc8f44c01842606f25fac2e90e612f9e23c825514092f462908867055620e48f687d704d207745e3c20103812ee61f18374975f084c4684bab855621da5cfc03300220d140064b938556090c0ed82471707077c0db4b7b8c0e2db61a3927096d70b6c0fd4b67905a22c25b2c8d11676080415081dc966f004c92f4871868e21c259ac013036d2af601b80bb001922a61a3869e913b14841558883873e091443cc7f1104d21c6007869e90cf148422a48618d521154399850d0e1d159e27985668ed306543b4485f832e48b20aac19702a9216e0cb928490b30bdc93f460583321812429c34b24c914b6277852c825315a409447a380762af23a9c4ef0f4515960cc8752878f15941e347878eae1e1a427c759166920260cb8b368da71d6436946d18eb21b42366c7590d9905660cb815882af065c0ab415b832e056a3a0c7550e811d0e3aa87428e7b1d5439e473f8eaa1cfa053c19b014d1b3e3ac86ce815b066c05640a9833602a2085c1990215041e0cc810682130664084471d8eae1c72390c7570e411c7e3ab871e8ff320243fc47e590121f923dcc8090f711fee42f884e8f87217c3e147f18ff61fc23d6c7fb0f591e5e3fd87968efb1fec3be47ab90a61eaa3cac8530f291dee429877a906721c4419482b90e220aa3f1c8710fc5008e4418022908f220c42348439106210a40cc8831031213644e884c909722a442547a990ce))) (q (q (ReplayFast.packedGroup 6 0x982962c2350cc54b0e1008ca0a57b00647b352b981ee13f426a52b5a4961b4a942c71b0ac2201a932c1df0365491610092339942017a8b5c5eb0bd245aa910c663239b10e41ba4e1580323eca650c1cd037921861a3801324fe21841c4849d10464ae41b04c79a48a1d0a639d23318cf1f6c3f78b92976b003c8e64bb383d60132038c8270ece208c8f08013172501961d9925e80bf17b42f5807118ce17a4038805f0bda31e4032861307d60fc4847848b176602fc05e8fe71eea4a148334bb398de31ac639922125792c46962882680cb01c402f85ed18f208041028bb300ca02fc05e8ca107d60e6c41191e100423d6c7b882ab103f2c440e0406598f217b402f8071040208145d985e9103e0fac0328c6b211e2ed4245887b23b64af240fc66f06960e6c40f8add176a07042f382691c2a122c96f4e158cde11ac23486f9093a1a9c00d86c70d1e35da5dac66f0696423c24581c10bce11ac23482690df2127435386c70d1d2ece2f483b3077e49945d980110f62497c05e848b256a00646bb4bb38cde2ecc5da8e1509160d7497d8af2a4cb376c9328e80a55f122c5794c739cee1ec4706407180be17b463c8c7300e217ac2f4861318ca31a484083e3251e0dd47b9929f017e3f948329285855609b45b0407198e6017c33785ed18f2080410281bd038209a42f585e918ca31a473a90811ad64b0c0388375250613e494f838b0bf6130c22d92da80e30f8c20683fd073601c4411928523c24abc83252c38bd631a4632861d250a4c1c00c8f72a50b02fc7f28bab20c901c66348c6525fe01c427b928498e731e4639805f18f2188c34c8201037a070413492c3071249fc38581cf093a0f8c1cd881f15ba4b8296dc5df0e461a3a961c3b3071249fc1af835d0006115c385866f08d6080c241848b06e24bcc0e792daa5630aac5b05221904e07ac9624c73a586184a02fc5ed00be31cc844862f803635c2309c6130c22187431781d918f71d9c4354c738bda31e402f85eb20f60e241ba83e318e631ec0ec861d0c2531ce93f838906ea168c1f1849d18e231cc3118201040a06f40e08e7b039e09a41fe866324d617f470886c7077e1a9c1cd91db10f531ee3ed91db0bd641ec1c4886106ea00441f18e11077e184a63cc5ed260a379c98285ed244217ac83f8c79000617a49584c7998f631e434c92f8a60f13249478377086e01c297cd27f071212dc1ba9307090e122c97c84390c0217f40e886dca60f4bf421a835ca60b4884981c66f0696485260bc01b182d4c0610081dc80e30ddc101838d0a7901b6038800100d94bfe6328c6925fb19bc2358469096e14f2966c3fb257d4af633792cd25794bee1c783910a794be629e85df0986080a97bc70f0e0a0b7c39852f585ca1cc2979c2930db94bc61fd92ef87160dd2910c05f0bda428c91085eb20f54bb60de85f90c994886303805f244121861c4886106e94bae3eb81daa5d3076c973c7ed04854b36235846909f20e3c29e52bd88d60d7428683b307394ad62f48f7ea56342cc1c4848b24c14a7e337838b071a14f4101846b09864a1624485dea4cb122c95a5221962648362f490a496cb122c92f4af3894a11aa29ec5310a7a177a430c3e324420d7a3b8c48b0a2711a4252c00324bd080e337846c80bf17ac02f418383a206f202fc05f0306080c2f68513241a30dc7f28c6918ca41943b887eb10721154252850d1cea2cec150824504d207040df820903a20ada3b8c7d710420e6c1ce83e307e214345b28e748a27080c2f685131ee62bcc01090768a2717b4101907f25ae181c0c1805f186e3f946348c6515e641dc00f85131cea0e6c109881f104606f40e08add23e21dc414782690bca0adc4304af3840617b4579405f8bda080c1dc805f18cf41dc00d8d6a95f7074413981be8a270f8c1f68baf1ce9017e0c18afb00be1484433883710722b743eb8821073e187494281d880bf080c1dc85ed241a080c1dc85ed077e382c1a38fe51de200cc0c18afb18d231941db83bd0d3e02ec6b5861d0c364ac4932851300be1f5c0ed81d90542080410281bd038239d414781cf04ee06041a18c6382ba04f202fcd6b1fca02ec069803318c6319c41c845108aa005c238850d1cea200c59d8181163a1bec09f817900be292a932c823104e47c43b3845503b6005c28682a1167639d257dc5ed04060ee40c1907f15f63f945e8906495f72bec906cf73166700646b54afb9ad6005c73a82131665060e10185ed093a12a40c18afb253e0d1c941837707c610dc1cd85eb1046319463491e10bd24ac4252861321020e342f08e75040210340de81c10bbe17ec134872320ca1a44123824095f712a410185ed15f64a7a60bc0171ced2bee10185ed068e1dc62f58770830712b4254849d040617b41ca83b920ee3dcc941837707c610dc57d8623071a060c7f28521073e209c3b3861d03b60aac832418381764b34139811501f206040c1841895f717b410184a9077241dc579c3470ee341fc30392b0894b0fc41028612840712943b88c37040617b457983eb003e0e6c41191f10042184c00d820108aa06f40e0850d051e073c5c58b891a6e353c68682b716752bce25287710bda080c93285e9211e199c9328c37182e07ac01f8fe70c46112c1ca8699241a0e6c1ce83e307e2143473b9209257a0804107820903b2) (ReplayFast.packedGroup 6 0x13622dfc60724e1074e2db85bd0b7e1b8c17b81d2a69f02f4265866d08d14d36074921e8d9f0a1433c86cea697169418686bb0e99012e012804aa693142414f8114847708ec05c53478c72198a9a2c66326871cbc3039341a4e21cc260dc4d325052ece0f58bb318360762342c68505ca179c303872ea67f0e44301533d8ae615e4235530780de01a411980b69787074413a81be8ad715ac5e1529f8ad64a7a97ec56b260d49ae2b5926aa5a315ac96852738ad64bf229ec56b0a790ade2b582b68f3715ac3cd47738ad61dca936c56b24d949762b592728bbf15ac92e43438ad6177a161c56b06850b0615682b11dc5099616083250585098e132832f04c54cee1718260a6734cac550533782362872587c6090bcd2c365868b0f0dc22c2a654cca903ed22be4578658a66b07ac0ec52798b320c0493c53338c4a189c588533184d212745f3532f817e152c09f532d9382291c08e8a40999b290c49089ed80f601e4588405d93da01744814c7782b231a61a8876d0f692e2e1508b60903f080440f45d784022d822b5cb8b0ad631dc2eb8ccd0bda31a2666c5eb18ed32e614584f50da21964215888498ef2e2c2eb8cb90be615ac63b461f91221f5c0ed861f0dd931be15881dc973704044d54b8b97162e6c00d8ccc971715ac5c585ed18dd2e2e2b5801b0bda2e2a5adc03716b54cae5a8811914614ca61568b60a64f132423653258a4a0ac4900532383d62c42990d1db0f954c7e0b4820101314c7639a893ca63700ec2a483ae94df29fc53780dd12f54c663708a88a62f016405c5315806a0f3c1d6531383ee019a988c71b100d4c3e30f81d8a61b0d1c90a530b8cd61362984c87d114e1d02982c17b035a1702351c7350d4547fe8ff839a96232c441cd47dd8fba077297fc27d037d4bae077818ca57b4a8c402528d806e04f402a8090a4af477c3ed5245a5d620e2916c3a10a9d107628f841c915f10ac457521b855a21da904c6470ea10c760cd885710aa1db409980ab063a042a8dcc5710aa94666009835ea2d70b9c0fd4ecb871a0ddc27d85fc9c9f08bc3314e29842a08ac0df4ab1861e063a3cec66f0a9602fc23540ed80ee017c76585eb039a06fc1348ca1040203b472786130002000c00783eb1c5207ac1df81d90fb6442c3bd91db16c2013c1ce82a1055605242868145202d03b665081cd037e0c2410086230d321e7472786130002003c1f1837525060e2c1c680ed1562082405c80930b4e03d426c4ab1872a0f6c68982151bba02cc11481eb077e24844c6802b156145a604c91458126412611680b89fb71b1c3534f578402320a765c07700be004c7274ea187d6184a727c623039a15ac65081bf036606d41008229051a0c241708613042a0d0c0fd83e31c2b06740d18031012537560e68ca1037e06d41468cd1861209f2667c1b3036a077c12392e8997b16a42094cbb830a083c04c4ca584020f8c3094ca3a3b60e6a3bec04f0efa209a3cec3f1040a184a0e9c71d2546499a03bc05f00ee45a40388003002617ac6d5801b1b5632f465d9153260e3852038c05f22d201dc03885eb0bd20e54668916b199e007c6518ca51d4245140e68ca1037e479c0d981b50612082492b407180be45a403b85eb241233442f4916900ee19bc02f83950d3245ac3ce811700e237541cd839d07c614340e9919907da3b2c0108fdb017a1ec47278f5703d6052c0ed8c1b009d074e1a5839516ca122c1b0846b08ca0e3c1c891b9000e02f4123825b09ba090c2e187810b4e1fac94087d703b607740ef82010366019c04c81d3016d37562f483b316ca375400d91988f3b0e548b585e90f3a4122904c5e90bd63344155839522d64824824d1992092338c00f8ecaa4130aac3cec66f06961e742458361071e0e44904846b017e02f495e8d5ea413152c629853ca37306d42fd8692a2d70d2c385927f0712168c1b0835f08b6121c21a83dd0f6210628b4d30300ed3abe2a580bf040533f6136824499cf2e0c0ed431b86960c6a671c34b251933860c6809890c30a5c146818f01ed01de02f807710c2338c67081cd194206fc18485eb0bd245a48dc801323ce06d40d98bc385c208a41a148618c0e01dc02f839510c24b5c650821119fa45aa430c60700ee017c2f48b1319ca339c0e6886097832f0c5e08342989f313c626834290c333bc00981b3036a06f40df82e104220a341a14077a48a01dc02f85eb10c233440078e2d1b5607ac0ec87db23b647cc757801b22a53abe71681eb00be48b47574cd1839a32f40da8cd10365218602f81cd0026218466784a9036606d40ef82e103b21f5456e8ca1045215ac0df826906120a3435383430d8e177433185fe9d5f219c80f8e2d1b560efc00b845507363abc00c850d07c648247d94cd185c232ec65081bf0452486a667cccf19a2073465081b3036a06fc11482e124370a3490d5265a4ca076297dc6670d1a1c3296dc213194148ce2f48c5480ef181c922805f072a48cc97d92d7039a084c10881bf19fa4b6c007807699fb15ac0e69271001200140da81b323ce0b8493783430ba617740cf81a307ae01a203bccfd0bd64bfc0f581d90fb61dec8ed8bb3073617a403b8eb0a5ff17a471752fb80be181c0098b13039a4b6c0df52f989aa03e2970c3bf0772387a67ec3bf0772377400b8cfca5b706d40d9828d05c2)) (q (ReplayFast.packedGroup 6 0x10c427988068ceb174c19986df0e5e2d440d089ab09ea19d4369487583262d8c43a81a3275625129fac19d150216640d089ab034625143aa8193050e0a2c55c8b4f0bee2d3421985fb0cb22d0443984f310594fce2e983330dbe1cbc0ce819f02624ce49f78a1716a20b5c54085990602068c4a287550bba0cf43118663169a189c1138433161a06844d581a3128a06745408193067a0cac10a8073255a2cc40dc8ab900560a1c9f8c0ab0eda1dd2956c0d704fe4ab40bf5339833a067c37386e326714fbe0ce819f0dc24cde99b8a86a7db004403453eb98922ec41df8c50a7d30e2462d526d879e004498a83af273e49b41af52b3855e14944b3873510251d961f5926124be0dec1d9876525654f9e9d28342a6270cf4199819f03464c4a9f2d3e51df611dc84053e588ea11e477853e38b36135a091c7a7024501260cb819b00910a5e14b93e18a0604529efc74d0b7e1d429eec0f50b4e06329edc4e50b1e17029ecc48d091e0d0a9ebc27b27054f561bb843725054f4e170825ca7a308a40fa523d9602148c91e53cf875e10d41d853cd8f3213f40758327243d4f2e2b983dca523000c00092908097012c06653c98b5a1d329e3c5e108d90f5600883d48533178434782990d294f161e783aaa5ef182c97b535d886a19bc99e866f04064d7423553c3890649829e0c47708a54efe30483b086c30d141b053bd88a6482c37653bb871218029dcc1cd0c014ede0d1819f066617742e9833d07ae4ed6036932103ed4ece0018068a643068c0cf800f00d1489613492250351321e2f58c4297f317ac5f24bd7895a47b25c4cca70bde325a584c19d034202ec55ac27b01ed298e2f78c26936b12541ae49b18346067404949a7834606744ccc4050125264e2f985eb18e925460d1819d033e000c4a8806892e7310c2f58c5086fb31141be8b8692a30e84049494d86fa009a485c25104850d060ce81a1017a0d02479c6d50d210e66990839891bb32341be8b8c88bb17ac66e412f82ae05ec58e87ae804f068c0ce819f034200040018c87004e003c22e88f311ba242c4b980c5129a264c097813f12a2046c4cc8c429327068c0ce890b0342237407c894f01b230842f98c2692fb04cc0964973804e003c6438c0306660ce419e832b12e51176013800f190e0ce4199833d0656117460189738be62fe249bc2d70e3911760138c87126e06840ce897d033e25cc00780030002264c22e813d134e04644cc445d8002000c0078993034206744be819f12e6001422e813f136a046c4ccc5f3187911760d0819f12e617642e98999019226c4249845d0bce27ce38189e186660cac15d499986720ccc0d08998934317cc5c449939722264c4d08019184d26860d0819f12e60ce40ce833301f204bc4d880c9133309744cc4993834206744be819f12e604fc4da811b188524de6438937004a2e4249bc0010006009c00785f3126d261e36a8602926f068c0ce819f03422e24080802b184203dc49b89cb13c206e4048898713e524de0d0819d1712040461080f70056068c0618937156a298c0dc80911612261e03c8bd6926f0ce4199825c85a30bcc1914027974e009c0cf81a3130e23cc64385d906720ccc2e980c50186253449b849b0d160b424c3c027004a2dda168d36904b9009e0d1819d034223744be82d1276626844c981b9130e009c5bb4a3987c6024a168c269244a000c0d0819d04d203dc5d68a39039a321c5de833906660cf419582d0947306740d08a3901ae261a9d9c001034606749d9412f8bb2174c09753b3840201e40488ba4990f000c00081a3033a067c0d08011174e2ddc64388f3139625cc080802b175a278407b81b901224ed44f94c8780222ddc64381c32765321e0088b77174e004c00180010672068c0ce83330342321c08080c3175a03dc12e893714c62ad40dc809116124ed603c8ba4990f00440098c86a767004400993b3276a321e5d3832b067a0ce41998c87034209745dd825113314ed65d3833903460ccc061802b04ba24da9d9cba706720ccc0d089870186097455a53b1852206fa14ac295051a06fa9d7c03703022cec05d93ad827a15dc0b346818bfe0a640fec68104c107e60fc833103f94eae11384330cb1304e2f2868f0d260b9414a82c289bf0a2c27a8109182602aa26dc4df0b8a136a9d4c4f909a94e9e1a283490afe0f5a9d2c4ff09ee0dda9d1c4c325054e862e185cf083107c60f881f305854e7e01c840507594e76941864d0c9e181c9a5539b8c1210241d6539984ee07029cbc43f1c9d15ae0df8309051a15aa9cac5750e5d4e4e21d80b8835f06bc0de5391839a0a4c0df538f8e121c3c3338730a71b16a4186874ca7170dd494193718b364dc263ec51f18f94af695e871ca71316040b35387836e0a540d953858f5a209a9c1c21303814e062bc8342a6ff06cc17081b4a6fb07340df537b8a3e11521efc43508310f6e1ef85cf07b54de62d4874ea41316a49045377853603da9bac4a918714dce2a38202a6e313e43cd536f879a0e1c1a1536d861603d42d38190882f0c2c2d584170832064421b80f506ed4dae2d585ad0ca14da60e68602a6cf114c9b2c797107d4d8e15d813ca6c317cc630535f8b4e062a9aec4f70b460d0a9adc7470d794d662a383aea6af0b9c94053558072182c1d753538d6a4bca9a8c4f708ae) (q (ReplayFast.packedGroup 6 0xce40ce88b3114a1d0434c86dd0ce61a1c414473b8bb2172c19c832b0d621c669ef86dc8a3b0674464819f05e20bdc53886b302610b260ce821f0232068c48888c9059625dc05283390326067c19982c9147600ac11182870e3204c439d8a9d0eb610cc28e82f114e21acc54f87e1186202b4061878514d6492c3e686d30ba219cc11047e1850e088c015819d033e0ccc19e803f0082052c996810b03fe1e7c0d287cf0ba11476143822300560c8c25983c10a391cee0d1819d1222064c2ee833d0cc618ec4248a91012e295421387e105e62dbc9f8471992ee0a1c0d1819d02322444111802b0596064c2ee833d0eaa0bdc2598b630646052c45983c1015a16cc2198743153a0c5e31186628593067410f8119034624444648977014a064c0cf83330ba60b2438c831704fe0a2c1418a71153e29ac2fb8a9d08661acc098873b0d321ad454d85910e8222c441689810f131a24398473b833a067c08c88c90d6604c40d1891108660b2c2ec81930f124bcc4c08aa10e1219cc67b871d1142228c215882d0e764eaa359c5d90b960cac35993df25e51c6610f8119033a1c6417982f114aa06e4538497b8c1e33c245fc26f0e6121262ee833d0c7a198a38cc21f02320b240d1819d122202940c9819f066617742e9833d0e32086c1138a55153a4d1c33185f90c4618fc31e8a8b152204c49c784310b2a1cbc3a1898116cd1c6610f81190592068c0ce8911059625dc0c9812d064604cc1e0871715161c642fd8a9e90531c745504719843e04640ce8977034624440c982c9059604b4099832307821c5c54585f9153a2d8c45288890666174c38c87310ce61b4a38cc21f05960464052819d033e260455087870e3a19e430b867314d6097c9964717805a10c433ac10b0a3b052c05642c9833a1d6c3ac8a9d0bee2a7a10fc977034606740c9819f0666174c4ea88fd05ea087c518873105921a243438a0314520b1c14180c709de2dc425989e30bee28b4113812d0266042c01685fb144512ce015822312fa042a164c19f043e28c44bb8a2f051613d40cf8a2f0eb2174c199872f0e6219cc0ce89d505ea068c47e88bf0326177419e85bf0da6198c4448a2d044e2d8c16482c713d232a4501426f8b960cac379833527bd087e0ce819f13aa0bd40d188fd12ee177438882cd04de28bc14584f509661c2428e821f0436089c4f489f9145a18f4962451d89ea0a2c3ab819f0672064c1998b6311121b4c339867904c2280a259c19f033a02942e5832b19e212cc3a68131033a067c4ea85990eae068c47e81930a3a28b4113843316c6201c44487190da514760ce819f13aa16643ab81a311fa064c2ee833d0cc6188c3a188ad116222cc9258b630da6086c38c89f9105a18fc2138a2689671d5c0cf81a311fa02940ce81930bba1a64368887d1112229c5b1821f0436089c4f489f9145a4b1431e86230e7e04c2137c71112ee09bc38480a5033e068c47e8ba3005a00ac51185fb13c50a960158ba284df1c442ec85cb06720cac13787510e9a1b7430386670e1909be1668757033a067c4ea82f5034623f44bb80a50326177419e81a10d321acc3588a0901fa035c13f8c3b0e8e198c5168c23044e0aac3fe8b5f04dd02962e5819d033e0cac0d086df0cea1d3415286b30d6203f405284b3056225dc28e8119145628240718c228a3b06740d080fd14e22a6c06e8c22896706740d080fd0ba60ccc36f872f15022d445a58b3101c630bc38986d51869029636f85cb06561d3434c874f0ba60ccc397819d0326068428885230a3a20a444289ef0eae029408d897b14de29fc2748855108e12ca052c757033a068407e81a30326067c4e488f1140e285406b827f05f213a42598c2f1092211438b929b0ffa200c0528108905306740cf924c854b19d42e983330dbe1cbc0ce819f054a20a4926c11f023a1b944ed48298dbe172c195874d0d321d3c0d1819f143620a44bd811b11e210cc2138a190c762842414c82911092c360d1819d1212089c5414a1b833a067c542811b143527be0ce819f266d25ee0d1819d121210cc2138a830c7629ea442c19d033e06844b8811b12f520a628e85110e2b064c43a42a986a2052c08342a58dbe172c19586750e9a1a643a785d306661cbc0ce819f10520abc15282a90e2a22145178119153d22164bb86990346064c0cf8759051613d4368887d110a22245af842b16c62c3443a924d0232165c2c9816f11fa289c515826f0436191c35d89eea49b188c0d1819d12224eac10d8a9d0c7a2952586c62303460674586811912224eac2138a9d0c762a42586c6230346067c47e93ab084e28b431d8a268e2b0ac42e983330dbe1cbc0ce819f130228c438a8c90930304642b78aa092ef06740cf81a1130204644bb48758eb20a2c27a924c9053188c0d1819d0326067c0d08a81128a2d4450b89ab169e1d5c2b7828b09ea1b44442888708564eac5a6863b168e165c213882c8ceb174c19986df0e5e068c0ce8193033e17740d081310eaa4ce49f78a81128a2d4450b89ab0b3215bc9f98675043e089c111821b10522d3455c8b0d258a17dc2fc863f169e2d045a384f5005a10c403d8857063a1db40a580a68ceb067c50b85d306661b7c3978b510ade0b5c0ce8a810b320c040d089ab034625143aa819327ea2d8c4448875169a19d45a785f51682) (ReplayFast.packedGroup 6 0x13d414581a31212067c4e488c50b960ccc2ee85d3065605bc3a8874f0d321adc36888870b7a29dc1b88cbd0c16071619a87310e1905be0a88b0d033a2a0c096888502da286c27a828b033e27242b181a312122314052862302a64eac4f7887310da0b5c1e092a302de1e1c33986770cf2185430b8a7d14c229e40ff932c82e7177419e863b0cc505b6152819d02a22314096819f02e607140b685870b1629fc39d8130854b06740a888c5014a067c19985d30eaa1d5c5ba8131117e2a1a0e2c19d02a204b444284ef09e629f453b82670bea2c340ce8173034624242fd8a3700560a1c05687850f9a0712133c19d034624240cf89c90bba174c01f8043057e29e20b9c19d034624242198431150617d453b416d825a06740cf81511392158c0d18909110a064c41688050b82228c3e8921110ba1e2c94d816d150617dc2fa8a3714ee088c143871682db04b40ce819f02a227242b181a31212221405283330bba174c329822702da19cc39889ef0f0e185430b8a79265a05cc53e81ff14c20a0c4d28717007e0afc53b41ff833a068c4848339066607fc01f80ad0056099c0d58a3683ff0ccc2ee85d3067a07fc1f081ab06aa18020b9c19d034624240cf89c906660cf4062867d1012298401f81ff034a06ac51b802b050e071a0b6c19d033e272419985d3126e2a1c398868714fa031424085eb182105460968885034606740c9819f0666174c08d858d11e205b4098875502e6286421981510e5e1cc49c786730c160a9450d86870d12284c4fe855d09de031c4028c0b10ba148423f42a5833e04b408d81730b1a06740b681310eaa174c19981510e6219cc397938f0c16221414584f50d8e068c0cf88f1143210cc0c985dd0ba617f43698887105a157c2ae8a0f23a2284a0a8c1a3033e04b408d88f102e628642198227033a05b4098875502a2163444280a5032627bc384856119e20a9450d828b09ea201c416871b110e1b4a152c1a3033e23c45d1802d005628342fd89de843f22bc3a141758666174c303938e82e706740cf816d02621d540a881a3025a046c47888bd0b1a221405285dd067a198c31181530e8627bc38488ad116222cc2b08cf1249605cc50d85f7054a277a0b9c1a3033e23c40c9828b09ea1b4c416871b084e2d8c508821b0c7e27c20b6c1510346067c096811b11e222f42c680a50bb20ce40ce81930bba0cf40b68a190cc6212431d863502a627c4508809702e627bc10d8079084e2f945f687570e8e16fc5f586dd17d2286c36486cb262105b60cf812d023622f444280a50bb2172c19c819d065606840ba816d14361acc39d8a0701fa035c61d87470e3105b631181a3033e046c4788433044e1d6c2c68885032613d40b6819f117a15840a98a1c82eb04b408d819f02a2172c19587510e9e1a640ba8a1b043e158450e86f302e5087e09688850346067c08d88f10866163438a41758b960cac3a881a3033e046c4788433044e1d6c45e858d110a06740c983330ba60684359873b140e03f450a80d704fe30bc27486d50e6230d494289ee82e7067c45e83330ba615842ae8a1d142605c63e2873082db20b4439865882a3068c0cf812d023623c445e8885033a0c64180817102da0bf417c813113e2281c42486b31432286c219802509bd04b60ce819f043e2a040a88b4d025a0c0417e813110922c2a096c19f043e285c0ce8a8111a6177419e8151169a198c0a9932b05ae15bc31181a1135604b45a784f505160b240d18945014a064c0b981310b321d0c45888b3105a2d8c213821b168e18fc58541738bba0cf433181a3128a06745408193109218ec5858b470436165c213880682df472436941538666174c9a141518342087c4d5812d169e13d414582c9033e285c0d18945033a2a040c983330ba60cf4113843302e64cac397873102de054c16782d3029a05445918ae5186200ac55c81ab03ed05be469819d1502067c180826f0261054e0b78433044e201c191814f02a60f043d0835102d6041a0b7c22702dd05ce11384f505160b5c28e816f82ea05cc0b7832307821e84154451d85ae15bc219822709ea0a2c40385c102e205b43c5835102961812096c2c9043e234c0d089ab033e285c0d18945033a2a0405285d90672064c19985d30f1204b4143827f05062ae45988b230bee1acc5a681310866166428e87310dba17ec9958699168215bc27992788a3b06844d5819f142e067454081930ce61a2c3448b49265615a427792bc8593087c469819d150202940cf83330ba61d543ab8b7502624cac3799340825b087c4148789059206844d5819f142e068c4a2819d150202940c983330ba60cf41919267025a0f043d085bd25461f345a087e1157200ac3a98b490a3a1cc499585f50ade1e1c0e38b4d034a10cc30b80ad15ca00fc0ff47e1843e20a43c482c90fc120a6469819d1502067c18082f902621acc5984789833e087c50b819d15020ccc2e982cf05ae2c8c3c4932a8fc306844d5819f142e068c4a28193064616f42fd8b408b7b1e841e084f30e2d14763398687265615bc38e42c9834625141118227157217dc5a6421f814a068c0ce8193033e25dc10f81190596232448882c90b6216f42db84ef09d213cc27a8a9915362a2c54f851d0e7604c43f0882916c6088c1138a3b0bf22a72414c19d050e17ec51d47e18bb2))))) (q (q (q (ReplayFast.packedGroup 6 0xce40d187470c0e1c3433386dd02622f541098096826306740cf8141014a315419c819d066604c40b7884914b219e41308a4e82df0ce40ce8333154a19e41308a6c82630ce40d1819d066601f4489867904c2241a096c0a5033a067c0a081a30bba0cf44e489d51176239c09689d70cc6054c4ed86e518b21c24424863b02dd04b60ce819f13aa27240a080a518a2172c2ee85d3065604b4629813113b61b9430a861718b227344e087090ea219ac386860b18920f7461f805304420f8c1f889b117a908862e581a3033a067c2ee89cf162210640e9c201012104c60ce819f02820294628812d18a622ec19985d30e5e1cc413789dd271e189c312860b1892184c61f412d833e06740528141025a04c44ed416f9386025c4e7815180fa2f52098c5d306661cbc3038731033e067445d81a112d61a143e289c513a2031c5f8412d8ca606740cf89d5139205040528c510bb20ce438886e50c2e31644e087090e8e181c38686670dba31544ec8679138a02a612f85fe814b068c0ce819f014a04b4054811f023a239c0a889d7044e10cc0b781d30c46088409882f7043d08860e9862302de067c09680a9023e068c0ce811d11ce05444eb84330eb622ec0c983330ba6099c9d58873105a15842ae89db13a21cbc39886f30f89074e0b7819f025a02a408f81a3033a0474473815113ae10cc113875b117606844b580a50bb20ce419985dd0ba6074c39889db0ac20b3411081310e120bdc6788cf30c2a18944e689cf054a13bc27484f309ea27444e989cb13b20d5436e86ad07ae0e8c2f342a5833a06840cf896b0bb2064c4018807114e09fc1458741138e276434c92f28443067c09680a9023e067408e8221138a174c199873113b60b342b0816f0346239c0a889d70866089c3ad81a112d602942e581930bba0cf419587510e9e099c335870d100a215c30592a30eda1c7c30a8617139a4cb41ee81f7007e06ac056802b137d0886054819d025a047c08e819f0ba60ccc39889db059a15840b781a311ce05444eb8433044e1d6c45d81a112d6172c0c9832b050608843a8869904ce2154403924b05e21b3c4e386b313b1099e0cf819d117606844b584e909ea274c39d89d8844304b4054811f033a067c08e85d306661cc44ed815113ae0294384897a83a705bc0cf812d0152047c0d1819d023a239c0a889d70866089c3ad88bb034225ac05281930ce608844ed8561059a1c74451882d09de13a427a89d113a62764345873b138a04c414181d2844319cc0b7819f025a02a408f81a3033a0474473815113ae10cc3ad81a112d6064c11086890d1a27644e8828b09ea157450542218ba60ccc397816f033e04b4054811f0346067408e88e702a2275c113875b034225ac05281930bba0cf419589c5058e0a0c1108131271e0bdc305832316c60f0445987430c4e270c10a807306a200fc1ee81fb139a01149964221833e06742e983330e5e199c45d81ff8de6179a0b7c12d0152047c0cf819d023a22ec2e5832b0b0e162c28d85170b12274c09889cf03fe067c09680a9023a047c0ce88bb0666174c0b782cd058e276c4e286850e6105be054812d023e04740ce819f0b1604c42c489cf0c8e270c1798623034225ac45d858713a61cec4ec828b0346239c0a889d702db10cc1138193241d054609680a9023a047c0ce819f0bba0cf433181510b161624098863b139d054609680a9023e04740b68151033a067c45d85dd067a198c0a989db059a15843ab81a311ce06844b580a50bb20ce40c9882d10aa228c3e888190e3a19cc0b789cb005a0e0c1a6822113b21b745d187470e110886339819d033e17642e98677093627420b7c673033a067c45d85dd067a198c0a989db0346239c0d0896b06720ccc2fa85f913b226fc33c802b0446174411089c482db06740d0819f12d613cc27a89cb0bea27620a8c0a9033a04b408f811d033e22ec2ee833d0cc6054c4ed82cd0eae188c0d188e7034225ac05281930b66109c21889cf139605cc31f85f50262270c4ec82f704360a2c63c40a9825a02940d1819d0326067c19985dd0ba60cf44428151118a272448482a502da286c14580a90b6610cc2138a8314f6198c0b9863f268a188c0988a5113de0bfc10d82d718f102a6096888502da286c27a828b054a06740cf81511392158c0d18909014a064c2ee833d015204c42c5882d0b8222c43c5929b02de198c311874306321c5c1678a77005617e451b416f825a22140b68a1b09ea064c0ce819f02a227242b182a5015204c42c5882d10e6221c14581a312122a0c36985e90ec502a6096888502da286c0ce819f02a227242b185cb03260cac0b780a90ea21a6443a40a9854a04b4442816d143613d40ce819f02a227242b1819302de170494d878b105a221c14581a31212231423f8a7b05a621240a98a510da627bc10d807d0cee1c5c0548a7d04ce29da169c19d02a2188c152812d110a05b450d84f5033e27242b1819302de20b443982d288ff188c152812d110a05b450d84f5033a067c0a889c90ac6064c0b7882d10e605cc169ca83161a1962167d29b0f1619d2164c6b70bcd05c63a385d90b960ccc2e984d509ba19bc05e870d02e211aa0ffc7510e9e1adc0ff82a98c16179a0ffc5cb0bba104c2638cd882df05440ce812d0b1229ec0b98b0d0b0e29fc442816d1436) (ReplayFast.packedGroup 6 0x99c5ea416d833a067c0a080a518a2068c199833d02da075c0fd416d833a067c0a080a518a2097c152816d034209fc4c542a7805a2b7a152c1a1132209fe0128b8684df01d45ea425f8346067c0ebc5c9190d071662185d90bba0df4013c393004d05b6038858d05ea0e540ce819f028202946288c3f02da2f540be80390f7a1f044d3884d0eda31140e281d703b21f4c4318621044e10cc00d80aa83af00e40d1819d03a507162b086e50a5505b6052819d033e05045d8809b170d054e052819d033e050462885eb0bda310c61e801306be0e245c3801b188905460d183330ba61b7c372872f12ad04c614384b2825b1b542fe40a98daa17fa038c15102da02a403883490ba60ccc45f4071833a067c0a080a5026205440b680a9187e3124628812d0c461d1c62b815300e24fac12f407198a20ccc624812d0c461d1c62b833d038a01c40fb41c598a2174c1998731189204b4311874718ae054c0ce88c104dd054e0f381eb187a2ec4038c00f00e104b637886f30ba60ccc398865318a2172c0d1819f0bba0cac3a886d50bfa054c09681df03d62ec493893a700d9054e6248c5107724874621412d98a631242ee822104be2f5401889b1276e0e2465e40a9825a02a4165816d02a204c40ce819f0282029462885cb03460cac0a98c530ea219ac386860b189230fc0e281d70c2a08845ea825f04cf00c44d883e303a62c4212fc19d066617742e9833d07ba07ec521422187e2081458841d78b96068c0ce83330bba0cf455089151496158c0fd803f18ee01cc1f88419152d071616581a3033a0cf4195861703ae07ac550891514b6158c63b8073042905ce14584f524e9054e0a8819d033e05040528c510c0e1c343339232815305b40a881310ca606740cf8141014a31442ec833902e61d1c3038153150e1c3430b866714821b7462a8a850cf202a4530415382e60674462815282e704b40ce8a810ac6068c48488c502da0544098819f0282029462885cb0bba174c1958c530ea205bc30586f3189230fc54382d70c2a185c53c91dd07ba0fc401f8c7682df19ac19985d3038905b60a88131025a02940ce819f02820ccc2e98175271e1c24629860b02da2a24313817314a105b60ce819f02820294098815102ea0ccc2e9938f0c1604b40d1833d06560b2c0b7856302da245c110821500e631dc01f804103f62932110cc3f033a0ccc19e8a5d03ae293465081f682db30fc6248c5102da314a0b9cc530c4a30fc62481a3033a0cf419582150442243c4d8803117624fac0b94221867a0cac10a8c5118a630fc2e983330e62194c2e5819d0bba104c046822107124eec2fe81cd0d122fc461e81f7188209440f38a3e844330fc6248c51034606742ee85d318860f5c9db83b9121a2ec40b9c041266505be6288c53187e31240ce8aa302db189c312861282a302940ce819f0282172c1958c5902da05443a7816f0dca1b8c551416fa6322a020a8c19d033e05040528c5918a205b43898c550b960cac0a881731502231452886e102de2a220b9c5cb033a0cac37286e311922954551816f8e9a190c19a4151833a067c0a080a518b231440b6871318aa172c0d1832b02e61b9437188c912222a8c0a8874d02de2a420b9c19d033e05040528c5918a205b43898c550b96068c1958a81118a24243708151151229ec3a6816f8c820cd20b6c19d033e05040528c590ba60ccc3978131025a172c1958aa1150e1b9c1658aad0e9e188c0b7816d054e31020b6c19d034605b448a416f834206744c288cd04fe0a2c53986b31555054610081a3033a0f8c0a84131814a06740cf814103460ccc2ee85d3067a04c43978c5902de198c0b98aa1150e24543738aad109218ec163815114b505ce19e85dd033a174c19981310e5e02940cf814118b205bc3318c510b960cac3898c5504422a0446286e102e62a22110c5cb033a0cac37286e311922a8c0b9c74d0c6a0cd20b7ca83153a1b945534131833a067c0a080a518a20cac09882210e6605bc10088491526191c9048c5304ce19ac38886310e1a21a4435860b23b61d9c6248c3f261e0e6a0b7c221026206740b78a5302e6295a0b7c221026204b4052819d033e050419985d303420a940b782c71306232c553825f0e610b1e0ce863b118e054c54b416f8c0e1d1c0ce819f0282176419c83330e221c3433386dd18aa05bc31d8a950cf2098453242a5844204c4052819d033e05042e581a30666177419e832b0cc61d445418a930cd6099c388870d0c1610641528c3e84cf06742ee833d0cc6099a110c131014a06740cf81410b96068c19985dd0ba60cf40ba938f0cc6314c3058a83152630fc20c822114ae0a9604881d7006207ec5244221989231440d1819f040202343dd83b307724fac9f68c42826302940ce819f02820ccc2ee85d3067a0cac1f18131054a05d49c7866318a6182c54e8aa90c56312452b8397042a088454742a587c6068c0ce85dd067a0a943318849012e2f54163891500fa296a163c1a3033a0ccc2e98731058e01f445a8152858f230c2df42a5833a099e19985d3119622fc5534151812e054212fc68514da030c5f8413187c602940ce819f0282172c2ee85d3067a0cac38887090262198c6298751153a19ac386860b18920e5c1f88a8f17aa088670a83dc82631c4438483e3014a06740cf81410bb2)) (q (ReplayFast.packedGroup 6 0x4f221bec4fb26a508ee223823a8633141c96542d38b061d7a167c25b03610b3621b835e8597122c23482c780064982152c5590b86155a151c27b038109fe27886d084cf087432c425f8c5219620f4c7030575075e14586d082e31b9c0b841c78ade1c820b2c227086605920c9c22300560a1c3ba87cf038d05c617b874082df0464501416d833a068400180f882a719a4957415180423112097c409277d040e63d863281e313d496040a58e6a1aa2038c041141d01760ce819f0282068c19985d3014a03c40b6805d03be01b40b885dd033e05b40d1805d03be06740a080a518a230fc0f38c3d001e019c01a8c490062172c0818267033e01740b681a3033a05040528c51187e07a401f80f100e206844ad894111ee23842c682f50ac60542081c19d033e0504052816d00ba077c0d18c51187e079c61e800f00ce00c45ea803518920fc413f8c5280bb05b401f80f100e206740cf8141014a31445b981a303260ccc19e81a102a607dc02e83b3264200d462483b7077a04bc47e88e5128a05bc16582f5054605644ad87af2422165c58e880502f6040c5c3412f80ba0ecc199833d02a607dc052819d033e0504628816d264200d462483b918862cdc00480f1187e172c19c81a30ba60cac1cb825f0dbe147c3978c4f03ae122c3a7874d18aa04bc38985e70c82257212fc0a5033a067c0a0816d06660cf40a981f700ba0ecc990803518920e5c62883bd007e03c403881a30342316415188f711c2097c4a042a386660cf40a981f7014a06740cf814100ba31440b683b3264200d46248031187e172c2ee8267854a106212fc2f50b1a0b2c0a8c1590f5e2c7406a817a80bb0ccc19e815303ee05b407880a5033a067c0a081a30342017449f88df12aa054499088f518b200d412f8c4880bb0ccc07880a5033a067c0a081a30ba601740b8c72f18b205bc0b881d783ae1b94370894883af251c373896882e305d40b780a5033a067c0a08c590ba60ccc39780f1187e31442e5832b0e9e1d34097817082eb17742e98349068a0f5a097c1a30cca04ba0b8c0f1014a06740cf8141187e31440d18171025f3154389812f128d05c619c83330bba174c19e832b0bce182462483d70a3e313c245868f0e7611920b7c0a5033a067c0a08c5901e230fc0d18945025f0ab4620405d82a605b4029805d025e05d407881a31172172c195860b076205c40b7875082e3182c07881a3117202940ce819f02820ce419985d3067a0cac3a3840318ae31140b8927112c21cc4254870d0cde313a0bac05d025e054c0b68053033a067c0a080a518a230fc624839d104e1d9c0ec817504ce314a0bac20103460674110809117a904be07880a5033a067c0a08c3f03460ccc2ee85d3067a05d49c789650cc6314c30582a312c5017619980f1033a067c0a080a518a230fc03881a30ba6017447881db025e075c3e982d702ea4e3c4a488630c42314c30582a3a66631220ebc1a3033e23c445b83330ba604bc16b88bf128d04be0d1819f11e2158c0d088db0b1a31040ed87d923c2090c43b80c305f2035c097405d80e2163436f816d007e03c4052819d033e050461f85d90b960ce40d1832b03420bd402e88d70ac60b2c0ac87af163a1fdc425817d02f60acc29585290442034c2258c5302ea1d1c62b84d904fa268a02ec16d014a06740cf81410346017462485c912e50176199833d01e202940ce819f028230fc19c81a30bba174c195839507ae097c0eb805d0ac21574287890111f2313c245873083af0a8c620405d84be01c417a858d0dbe05b407880a5033a067c0a08c3f0672068c19581d70ed214a406980d901ae21443fd88fb11de06b4458827d02fa1a6435d82210e7a01720ebc07105ea03c4052819d033e050461f8c5116e6172c0d181930bba0cf4195844b03ae2c74163866318a623fc11093330caa195c9568903100623bc3a884e90d7623ea163c19d033e05040528c51187e0a96311827f82ea099e3a3807718ad075e07880a5033a067c0a08c3f00e217642e581a302fa05ec11080d301b2314c0eb88fa84bf01c417a858d0dbe05b401f80f1014a06740cf8141187e17642e5833903460cac2b182cb02b21ebc58e884b02fa05ec294822101a6036406b844b18a605d43a384d904fa24ea0a9c16d007e03c4052819d033e050461f80710bb2172c0d181a100da236448e892911d20ecc17a858d02a6158c16581590dbe1ebc58e884b02fa05ec29585290442034c06c844b18a6249c0ebc1750e8e13620b6c0f1014a06740cf8141187e31440d183330bba174c19e8bb103f607ac0b683dd27d624820b6c19d033e050405280f1067a0ccc0fd8c51187e2ec40f581a3123a24a40a986df11d20b2c2b180710b1a068446c8339072a182c29588510f72055c06180c51236249497d826082a7068c19985d30e5e3164372892e81e302940ce819f028201c40a9816d189203c401c826e81e30ecc0d1819f0666174c19e832b075e0eac30586090e5e31649bc93b5187e31440d1819f06660cf45d881fb008607ac07889e90dc227aa0b6c3b318a2068c0cf839507724fac621801100d20d7c0188bd50712007c6224153833a067c0a080a518a230fc03881a302a6077c0f381eb187a2ec40078067006209ba0a9c0a5033a067c0a08c3f00e2068c2ee85d302a605b462483dd13da) (q (ReplayFast.packedGroup 6 0x40412088c39186033a52cc1cd10e9295e0b5812694ab35c400b8e7a94a717cc85048a98a4222a43424a51a3e62c12527c0191b99207e3f787db0556207a526c3b70125292e15791029493091406f8126947726446c34a37840a077235bc6b70c9128be29b83ae945b28b42f98a2e94630eec0f287fe945f000c6918b7f0ad528b600c8616945701742b54a278c561bba511c34d0006001c4e14a1b8a3e0ab490046178be6185a422c845096928462f585ef1fa9185e5078a10857b0cac2e98333057a185a508c5eb1421286612a86149423000c7bd8c2f0ad5283e05d8984941b101460d4a0b84f603024efc6d513be1a442bd84929413079c5d54a07871a1b6c2fe4947928e1af2501c6d5025a180c11c92ba93f3405405d8fa692a318244a8486f8afa4c1a3d1c00b0006001c2b58ca1039a0cac19e839b037e0854201886f0f4527c62e785c7087a154c1d549ef9f1602ec7fe4775895a1dd467e49d38006274a4f6cf8301763fd24f5c66513bd27a6909817f035a22ca4f1c60b245d277e36a86928f47100c30486772506179c3d185cb0bb24c2a4dfc839137e20fa4eec6d50d79276e292839c8e471a4c3488723092527661c5866293af0f441a189d58a6e0eaa40fc81f03b9274e0e6856b037e06d40d9937f0656177419c8261258a02a413e456b994207340da856b0365272e65081cd040249924e1c1cd13850c3636086bd061a4a0a4e3c2ad10e927162078213273a4e0a4e1c1b503664dfc0df81bd052a08a40fd8309276e07c23c4c60b0f1126164c282a3133a306c2d58ab08cef182433b49bf8fae1fc45c949a58e2226924d3c2ab055e418a412c60b10492696123869493470954847499d9836261404782a293330c443239378922324447bf4991855614845e8849d25060f8c44e8f572401261613d84d3093206fc4c1c31901f9260616c826092fb0954120497b88f63c224bbc101019d25ce1a1853d091211924b5c4c7250525a620683fd068525962668963881a4a0a4b0c39d270a049a45dc8bb04892576290883f104e3204433495b8a420e7c90c93c092af15341d7487b803234323e6c44b01d91e263c485410a6a1f323f1c7e30f6920ce8f9887a8f130ec43c483ae83370e6c0cd43f390660fca4aac2af21cd25460018007080619dc1d685d30bba4c4c1f049478d820c361869378928b09b40524941871a24ee25e837683374e7c202837503364a0a49bc52123b124be7cc80bd221d249623c845292433e7405d900c922f3e6405d9008922b245405f80bd1eb524567f580bb1ef1244e83d80bd1ee5244605d8ff0921f3dcc05d8fe492133ddc05d8fe8920f02fc05d8fae92073b3405e8f0892033b4405e8f2891ff3b3405d8ee091fb02ec76848fba03602f47af48f584024aaa478c1e70fd91cc639887068fdb0aac44287ed23c523be15681dc91d30db443348d391a602fc05e8f6491cb428405e8f7a91c3492c0eb404f83d6013a46dc1eb03b5234e7e680bb206d23362d5818c8e1f1d1c38748cb8f2a4792464c58102c5231e12b913e918b404405d8fa091871e343f348bd88ee22f2460c47708ea3d4245fc25304a23c3a45ec4751e1d22ee09388b98f561fba45bc01b004234f238fc2550e3d22d600d80211a9122be2a683b091470a3412e485d80362172450d0d9204a0aac88c4897855e48f2442c2ab03b521d60df81bd0baf09a42eb486d8a1a47b2435ceeb01763b62434d01301763e8a431c4ab252921760108d3a90b309b457a485784aa033a428c7f1112d212627e810e905311ec8d948098b86173c2094807803600846a147fb861e06323fbc4f709251f862e185cd09ad01ae033806b0b024a023e8c59d23711f3e26483768f9b00d41e8834307ee0eb23ddcca30f951e8e1d883ad0b3615cc2a9478988020f423c3c19f0346019a3c2c7130dd91dd68f584508ed30ca419b81cf25fd1d8e2ea84dc8ebf0c4435f43d187960f423a9c40127451cf60e091e903791c6e38a860482df0c0c38d411f8e7a047c4e2811d14d5047e08f816e8e7b27f4591811b14c11cee15c922b0e351c7e15582428e3b09cc9bb81be8e370c140e047178b86171424d47158b9e175424d470d9636297c06c89948dcb2c8453080d9132d037606e8a6901ae2672371c291243d037607180dd12f11b3e23486cf08d91b86087899a845b08b405b468d8d1a39641288ea28d9f15c424d46cb896e0e341bb46c985b601b235dc3110e9d1ace2ba872a8d1b094c12b8e528d13148415591f48d0b14841ce467788060ec49c583ac8ceb1cd43524659871a12fc1bb46578ae215e41d746558a8e11fc9ae83b08933134c1bb44978932173424b4633848a1bbc13487330d8918c62558621855e148c8f643d187a20d0a30bc55300b91856157852323e9066e9b883b081e306640784165833605920c9c19b032505ce0cc81728263066c0984613860609f2302c03325a1159e0cc85668ba3162c42c45bd833221d22d9c03524d9160e21193da8ac30e149b7455d8eb21812166c43505990b2e33482ca84bf087412f41e985b607a22acc00712a1155e303922e83af13d40eb451d87224f0a28dc0391331145e05e93268a1f00d49e244e985224d3226fc59b26a112ce114934688ff182c9ac43c18cd64d6a1dec34b0f450ede18593dc873700e44d343838626) (ReplayFast.packedGroup 6 0x363a511c6d5194207349b480a90716393a488c0050ad5222e201845308a2143424e888b277d09c61a48b38849f1014941419b8072066a0a6c14d144609c46278a84829b0534488824f1397182c005800314fa2992488c14d0c1609c4627800b0be649c448842718bd6328c23b8ca316822aac63d8c8704e2272c29093c110721f5c52949cb829a000c59884a908a220e43eb89ca96631b7c0059131166248ba651c2711e392aae5558271223d31ee005814d0c162d0408b800318f532462f98f7c990f09c48604c7b889629f40604b4184e22d0263cc5f12189314e2f9905084e3314c511827098a7000c005814d0896045c06082710c1629f62b581cd15f60ccc0da927104c109c62f985eb20b62aac53e82712116425c4ad881f86da2f42138c5f314fa11dc0a6860b04e217ac62984a908a247cc40f4c538016314a62bc4a920c1314e91790ae94fb0534629860b144629f2629cc53154a000c5fd856a98a717cc0a6800b0bde49c477d4c4f8042313a4abc60b12ad22be30588ae989f09c455585f30bd6313a127c14d0c16093a138c5f3029a182c555800b000617bc1384c4f9446422a4dfc5eb21bd09c693889be849f002c917414d829a09c41278c4f000617cc2b589ec989f316405d8c3a950740cc05d8fc6849f0084138824e94f3402c05d8f9a84e309c40a685f30bd6000c53c8a8295533f9c05d8f7494d73efc05d902a94573fec05d8f8884e300841388aab0be6419c64c80030ad509c60108a2b04e217cc5358aa8972706d40db81cb03e12dbe13c820f038129ae555800316de313c5358b92989f034c30489d29727000c662856a96df2aac59e4aa98bd62aac86f4a2b804217cc51580d31556419c5328aab001617bc19a9122945700842f785eb0be6034c13884771556002c0018a2b055a1dd45548a6521212aa619a89be9457034c0059193066a299482a49bfa11e334c2b54721887e1c823abc7550eae1baa35dc1c10d7e1b042d286ba84e309c40a685eb004221aa138caab1a562aac0a6801904e11cde30187218472198a138cee701763b4a0a6c5f3029a000c1388cad0ad641d2138c5f304e2045c3908265029a000c39b87f5137e4f042868a2a8feb006c6bd4737800630742b58efe8e43053413882fb8036363a138c14d049f2aac125c5eb232d053e3048334829b17cc55485f3029e092c23b861504aa0532125c2af0bd621d40e68ef8829f2dbc1578b930a46112c1a687370ce629a423b93c10c2a4ef441c883f048e092c12787a711221fc400f86ef048a1ccc17d85eb029e09a4388867304e244043fa866525461b1434a87210ab61fda534c5eb1e15225e254931c8e6f225c2f584770c2a095412385f30e6d225e2f785eb1ea11cde0018a69215905362f5814c829f12a439b82af0a46225c092817f029e1ef4951872091e719944794c498bde17ac87f4b6f822e112c5b747e38fc6056a618c5eb223d2696237866523c2224c4d2824297272aac5c985eb1e6d26964d286ec97d717ac7df4bd79f8a007475c4a49a3c229225d8d091195609b43104bab84da2f5a5c9c477155617cc2f585ef029a437a3efc2af23ed07be3048662829b148c58282b110724ef43d387d723ee049463781db029e053410b87210fbe07ba452c721040e1f944524b758a4614848c54b738a46462a555c44b15552dc639a86e8969317ac5a44b6f81a603025afc5ef0be641c25a4c5ef227d2d1e12389de968317cc8364b37a3f206a2598d1430c1644aa590c521073d2c6e11b80b6961b00646b44af58b4a1d22186c6650daa0c3256fce73002e35a255cc52305621f7639a87dc955b08046374aab819e17cc554c5eb0006327c2b5906c94ff214437740cf8be617ac53f80cf21412a9e28691f6954b0734551c2ab10e92a862f590ae86270c4c3a84a9f8be62a762f590b09537005c6bd4a99802e353a488c5ef122129fe0678a5f14fd2a5e00585be952b17cc00c8d7895272b747ed4a91840a31ba547c5ef20bd2a2e2f58ef894ff29fc0678a85151617ac2f98a8f103f207c82d4a8f88ee17ac003880f23e64f0458284510a1a12741bb837b06a60ecc1d7860b21612a2e54285eb0be6416c2f985eb1322425a542c5eb0be62a0e7bd80bb1fd929fe0678a7d8bd617cc77c4a7ba47647da3d1c4012505033e3d180d3019e2992538c60b24e11e8e53887a30bd6000c53cc56b185e02ec62847a3822e1e8a53bcf8f01764002419c51f014a20cc22a4a73a08a02ec7eb4a71819e299405d80030ad61cee2e983330b96154439d805c94cb000c6ea4a618aa20172529c0031395271e0e681b2819f033c2f58a6514a5254600c8dce819f17cc0058a6113c617ac0038951138e31d433b80ce938f17ac0018c910ad525462f9800b14c2278c2f5834d138e2544067c0cf1ae5271e2f580030ad607344e38cf093bf19944ef4a2d8bd6294a370c5eb212d185e2f7909a819f250451684770c2e17ac1a68101019e125c13186e104a2095485646e181a604043704a6f8bde3a02536c5ef216d29ae23b851f055a4f048fa8839048e1f5c67340cf928228b423b834d0cca1b544ef830d048e1274067936508a1299630b800b14ca0cd4001856b194207342ee81b3096602a2534c1cd0369299600c80030bde2e742b54a618c2e288c52fc5eb0be6297600c8d7294b7)))) (q (q (ReplayFast.packedGroup 6 0x6ae06e92c10e760d1c99c934106660cf40fd8b9f03d206aa66dc1fb268206ac5cf4cc58cda19ac99c41e9833a068450784d301f106ae2ab89d281bb07a406e813ba62200dc9a240dd83d20ccc19e934d027619bc1a581e92582077c19c81a3033a067c199833d0656068499592bd0122024c15c8341255e08041f1805d0bce09f4001846308be07ec37c81bf00d249e40d583b3198a037466d8b111912324c12a8bfa827707a4960833906561cec01b813b26b5336e64d8c0b04aa336a957c333067a0d1c5da81fa979f00dc09f4a61803230a2110c221185507a69608333067a2f3c957930f027602f4006800f03f504ee9a2819d033e0cac530873b027a04fc0f4813aa55f4b0419c832b26b533166158b1118452f3e9608ca126b20cf49a88333179e33149578c2a979f2f3c5ec801717192f3e9ac833d065608549ab9351000e06740d0936317be2f4c1a080f701f22f8c134849d266e2f3a9b1c33d065608549a8800700024b049b181b9036a0ce41998261268e199c3349338a68f00249a35363833a068407b935d802e2e129adc27d26f94d6600f801b16f94d5e9a88c2517b64bfc199833d255f0d04957535186720cac069827d26a14d4e00c8b8ea6a34df496052a7a3b64a9a9a6c03103f54d1e2f385cb0666174c19e860703f649940ba5345a6224cac99c49f7817604fa4e7c19d033e27dc03c89cea68702f45304cc19916330465b87cd19694d06199833d03f600cc9db53398b960ccc2e9832b0576153c02e52afa55e07ea99bcab717ce2fb45bd8be8a66700dc048532b833a067c199832b017e4cbc9b152af800e172c2e98033255d4c9e199833d07124edc0fd4a618b960ccc2e9832b0176298298cc1a3033e001c9d952af8aa24aba92bd25703b14c4e22b805ca623172c2e9855502e9298615c8a60a61f17642e5819d03420d1c005834b261703dc07c930784f6135297fc01f19314b462ee85d307ad30ee19582b88ab30ccc19e805303f5117600b8b9882eb278402e40639746006461d405380a60d349db806302ea09c42ac814d00ba11740fec3330656338c15c4175a582014c03192fb069a4edc19e832b042a05d496885d90bba07342f381fd072628ec00681bf01e61ae453241fd839a06d42f38339066607f49b452fb99424b02968c33306560e9430592cb85760172960c333067a07da95ec5cb034606742ee80910126084c20952b58a1a0a8402e42219866308c1108bd2a55f17642e5819d06661774195805d0c0a0ae2380c2b900b904ee38085d90b9606740cf83330656068419682b902764cbc58492f8990347cc8ed8c8108a94ab6281810ea55715e424a52a58b461362951d28d243d4a5601c80988e5f06fc11581c08e5b1cb49ca84890e5d4a3627e850308d14a161829398a50308dc05c527983561a5293ac2b1055a3f8a936c4f70af60d0a933c6072575499601980350aa9493618580fb0315491e2ca8755044e189492352418d821d32813c57d26ad2dce920902716e64612920d23b231e1494814523b8a42147c819523386924a922afc3970abe2014426852a87eb0d9c1fa421f8c4a087a915c035001948261cb852aa3f319a434a489fa56a227a8f6c0e70019016e02d83e08247048c41c51e98afa12528f2c2e302cd12262448ea2910b0aac9738884918711e412a88c312f933b61048ceca3b311e49b391e4a3a30aac3ed87ef110a069c1214a1988f22862108c21127311c3613d81be81bb037438651cd8ae2167c1a150b1a16247268e485210a4645928e4d16f0a4a456a858d0252036147c80c5013a0263fd47f5851f1fd1404e92085250a464252558c4170b562ac40e04cab995612ac848500da7ce106a7fec01303693fc621c863f1c9d3f6e2b983a10aa93bfe2b985549df73fcc39a8fee9df31d842a94eb989b6136427c8374919b024446680948fcb1f944594ea38cd211aa740c309045e0b0a259c1cd036212cc6504e73897e045407b4e598cd2122c2344e158ae213dc2cd83428d271a4c70a868e9a9335249304e5387760e7270ac2e504b91ba628f86e89bab0b644514d8fa79e4a1c1d84d49a4be4dc42354d438b3a0d0a68ec5a3083133de930835f09ee4e02679c38b239a17f2678c3cf06bd25ee23a897a99cf17ac68b4ca98bd6361a651d3cf0b020f825c9c03b1fc1275e01989d692e719bc4b949f1801e2e4a483c43713e105963ad816491f7000c94648258692209232ac90711f51096305865484bf109412f47718cd21dc24abc03b12ad22be01d88ae990f17ac6b94c67806a19da5ebc5eb1d6d2d062f5908a96631eac63349e38692278a51dc4032505288e0108a230bd6321c598801914752cc600c8dbe955717bc53ec5eb2325288e0108a2301a60534225834d12a229f45988b41155529f64a88a85144617cc069814d14fa328c5eb801d1d752f5e0698523055e2eac5eb4ca3839a09c465081bf001e2976184827d065e0a5493781b0944700841a485eb0be6254419a8609190e288c52e4c878bd631ee00c8db492a317bc2f58950989f110c9624bb1888613e41c94ba19af22e842b54b418896034c256826d0c4200740a6834d150a2cc400c8d1e9663093c1388039080a0dd41c5838d09b2170c2cd85a70756146c02c83e09557007400c8d1c950b0d245384a7d81a62ec48494a538032) (ReplayFast.packedGroup 6 0xccc2e993af04e215520f4c5dd067a198a04bc06b0552151c3378075068202f41a585d9033a177419e81a107260d6c07b800d06de025c0dc82130cc6180204bc1a3033a172c2ee81e9012d0dbe03582a90a96151c01e435b8346067c2ee85d307ae023403642a986660cac02e82b9033a01ac05e819f027e00dc9ac426f86660cac01d82b883d348542094075a6b201ac05e8075033a0ccc2ee85d3034203e43d8826f0552118490e89f3275e07a4000803912450aa6199832b00ba11ac33782ba84df067403581a1017a03e4195834b06660d6422b8abd0e0101d603580bd033a068403a80f926b20004199832b006e0ae4989926080eb01d40f4c06b068202f41a5819d06660cac0d080f7001a09a4009801103d209bc3f782a90e010af61ad846a85531eac286854700362e1c5bf8b770fbe2e8a137c241048a0a8402e854704de094460e82af17e109be19c8333067a0cac64282af187907a695e935880eb4cac035c06b00ea02ec07ec2bd13c61cea03ac06b033a068455a406b83d201d41b285d90b9606742e981a109aa05b407e826904de02ec24a806b07c611740a6855919ea32fc254926106f60dbc40a91e123e2091495a82a88ab311742e985d9092a172c2ac824512fa0a84601805d2486497a2acc33306561fbc8f989d105511176199833904c2174c2ec849519ca23dc606406b80ea0d940ce826f000e068c049806b003e2f8a035c07506ca06840ce85d90b96135407e826f01760af4003826902da07a422e89cb0c160eb41d8850d055201ac41f87f1048221b41558c5512fa2fc222ec07506ca4d0c137406b8346067c199824508ba1fbc2e4806b23e615641548cb490db22fc62e445d86720ccc19e832b048a1fbc3d591f3055231345e091f718190aa622a8453095233d423c8c1883d301d41b281e9017609bc58481e9833a068415e81e9055223ac07b42a984f607a615e807506ca09bc542934280eb0aa40f480bb00ea0af4333891906590aa60f480bb08ba053403a8871195d09be2ec85cb033a068497c41e983d217642e5819d03424c2a0f4c07508ba06740d0834701ee03e40f48269093a23b44b789cf04de29c46608cb284df01d422e819d034203dc0f480f9093a09a4476896f0552273c1a3886d08ee17cc1378451048e20fc3f882450542017453880010b96174c2a893410bd606dc63a486d939e3064608886d181603b45fd486d80020ce4199833d065648cc01a8bf117fa2e9c15581eb10ed0aa61348347001a21b415e866712fe0aa4398499598060944632497f866630ea436c19d033e21b24b7c19d033e21c45cf896f10db04f409f82a110d925be43885dd0ba6000401d892387ba497a476c1a1033a03e424e80f704d201d422e85d90b96067c19985dd0ba611bc2498451107e1fc412282a110e22e7c09e93af139e00ec589860708321c2a438c923057909be0ce81a101ee03e4134849d140901d62ec85d3092a01d46038c1504de25bc2f78c0284df30542f88bf680eb11740ce8333034201d405d826f04a2095463f8cd310e20d1c5e480f701f209a424e8b9d12fe114441f87f1048a0a849d788ec92ff068c0cf81a108ee031c0648cbf11ae004c04d8abd17d109be05d845d033a067c0d0826f19a603dc07c8269093a09043f791f308aa143409f8995173a23b600b8be884df02ec0ce81a101ee4cc407c407586660ce413085d30bb2125422e81a3033a01d46228c5504aa11e449c8a670e760e6c13740758ba6176424a845d033a0ccc19581a111da09546698075018603244bf8119057226a203ac25504a231fc2e985d9092a0ccc195899f00ea2746286870080eb067c0ce89d1034623e42e585d3145215441cd807517d1267e2e985d9092a11dc65f896f87120d82476c333067209842e985d9092a068c0cf81a1138611dc23c8cbf19a62e744cf896f11da00b41c489fe933f172c0d1819d033e174c0d080c5029625e45e4811b0b9215444cf49c3833a067c5008a67023604648fa445d8bb20ce40ce83330ba6068466381e919d2117413480f70176033c15e8c0d196a270c672849504c223de12a8c4d033e0ccc19581a1191e0ae41558997163e03144fe445d91ee068c0ce89fb000211745f1839b01221cc46478201171527ee65a80cf068e00344ca845d17c526561cd80370e7523de60681e919d223dc4ca89c3139f0af40ce819f06660cac99c82bb007604f24e1cb130c16337464780ed19b126562ec833919ca1b741c493690be231c2491cb131233182c39d48f7817623dc15e8b130c164d0a15ec5cb057923de2ec83390666174c672849504c2095447b80f324fd23de0cf81a11632265406289fa89330e2424c48eb93c64d0a398c0030002172c0ce819f0ba6017409e855083572f845ec884117c903760d1819d01ba06ac3988047120a020448c4731834606740cf88eb0102239a0d5c19d033e011403d80431381037606e8043139d03760d1819f1246011c47b408d811a03749608cc5268e4d142ab8005068a270a046c33d0656172c2ee808d082606ac10a92fa8357068c0ce8333067a4d34049408d81ba4b04199833d06560d1c0f4808d0572336c15d408d811a06ac06e8cc525820ccc2e9833d03f6003c18d93110c0e2dec3a38730811b03740d584c725060ddc96085cb0bba1064650808d264d)) (q (ReplayFast.packedGroup 6 0x176419c85d3092203741308559197e322c6618cb518060ab423c83408ab305346728ceb191e30341ecc2ad08f60d0612a8b1e81af035c4e7933900120d041cd83d9089f008465743d980d605344038cc686c30084663434180120d0400e8bdc868300240a6801d17c5037606e8c9681af0ccc19582bb00ba00242e5819d033e174c1a080d7027a05e404b926502da01c400e8bda80e302340048071003a2f62038c00900e200745f640718346067c156836117ba2f841dd8ae100e224fa1b0c01d001105b6004801d1749035e199832b057600240d1819f2622035c1b083d919162edc01a8069171a05b4646801d07362f621ecc00904420f6400c8b8687b3068c0cf83d9177a00d4036932103be265444243d98012068c0cf83d9179a00d40348ba302da335400e839b17d90f66004805d0a1a068c0cf836f03be01b41ec81dd0402113c3f7889519fa090c3768bcb048e1c44479444f8a1a00240d1819d0f56295c5d2803901210f66004805d0a1a0f621b7c00900ba14342274361a6a6002206bd31106660cac15d800901ae00745ed839b0042326206bd3110012035c00e8bd90736008464640d78442035c621803f06660cf40fd836118a1035e110805d0a1a0dbc66180d703be04ac3ed8c0308bb1eac8fb436fa62208841b7444f82560f663ed87d90f5629221b7c009003a00fc199833d03f60d845f2839b004233221b0c3c303d62b8206bc009033a068465b81eb10ee290406b898a8683001c9a2833306560aec02e8463263219a41a58009067a179c30483a703f626c494182a9842a0aa403c802117bd0aa60048021177d088615582ad18b107f60d1819f1286010c509417780120ce40ce819f06660cf419581a1192a2ff461f82af029625c44e480d914290026035845d17a605dc0358c2b00120ecc0d1819f011a01b45d683bf185d002603580090ab1074e0f281d8801301ac0048c2b02ef0e6c0fe400980d605dc61a81a3033e17742e98395011a0d040e9806d001249c430383d700221e1c01882a90df61be402e4009801200143c341d383a60d841a08395011a01ac6118177186a068c0ce85dd0ba62f4c110860716260f6466641d386c201ac6128c23034606741b7805d0a1a0e743ff882705561d9c60f81d9006e074a1b7c1a3033a0ccc19582a10572477401b8a3886c301ac5d68c2303d630ba1a0c33306564b2c1ca931100d6172c2e9854f017e27841b78558855301ac6178c2b17a6308c2e585dd067a0cac61982210832198c10a83f1040a28d20fec06b1852006c5c24179833a067c01d844f027d05de0bb867306720ccc130417780d605dc5314053801e014a0bbc06b02ee2eb439882a9184105de035845d17a60d842378177185a2fbc0bc81fd00ba143422f836f183e0d043d2436f833a067c1b741fd80d611745e9817703fa30b2398c011033e068c2e4808d036d0d8603583610ab32f4c22ec06b26b90d861b0806b02ee30b45f7819d033e0684612825503fa1564062897908ba265a2acc19f13fa0d060358c251846025c1558c1e83fb01ac0fe801306810d860358bef03420d840bc899b004a2e1222ec119183e02fc1b7c037027905e60358bef04aa30920bbc06b17de19cc2ec85d3089611e424a817706c22e1423c806b0346067c04d8bad0b9200440bc8c1f011a49621b0c1a3033e068449c88f90186238a0bbc06b02ee30920bcc117089601ac2e581a30ba6068461585510a42257c01289b882ef01ac1a0806b17de11e42e986730bb2112c24a81a104aa266c4e181a3127206745338ffd06c217ec59684f50516095423c8179107e1fc44be8243004a0bc4084878302ed05e627a828b08a2114c2c381790f7e04cc012810886b719ac36043418be23082154c5ed185d09be0358bdd003a309a0f4c06b14c1009e01f85d90bba004401340dd829a3272035c0dd268607a402e8333065601ac15c819d033e2f3a035c06b17b601ac1ad40dd83d201740ce819f06660cac15c826f13ed01e60d1819d033e03743f98079158201044fa407980f201f454641e980d607a4154809706822f6a154c06b03d202ec22782a9192e0d1464d808d1912068c0cf836f00262af492c8bbb0e76327c0f5845c86df07a405d844f00d60aa464b8c9b011a3224286855900221cc41b78bba8ab301ac63081a3033e49645dd81e50ab21cee1df8c9e8ab3143403581a3033a0e74413876703b20804999845d8a1a0e7440e877717b6337c5c7444f8a9215344e742a980d607a405d82a9177614340ce81a119360eec1ce882323e2117401b80f917b61274227834180d60d0497f444f993a2ffc23b844e88bb0aa464d8bbb191214340ce819f027a0dbe1508841193d0aa60198053001e4d820b6c5d90bba0d940b640538346067c3c3805300d107a603581e900d60aa439d839b17b60d6e00b8b8e855301ac1a081e99932006c5c7416d8726253203ac3330656151c02e82b904de4caa035c07500d60d0405e819d034203dc134816d002e2e520b6c34b17be323404b8c4519920aac504887718d607ac5da8bbe812f00dc9954075855201d40358341012e00040b6846103d24af400f8bf917b907a60f4800f003626845c841e9869617642ee8393002a07342f386010c1207a204bc2a900d602f41a585cb0666174c1958097001a499415d93590b96) (q (ReplayFast.packedGroup 6 0x22405b47ed833202e43f687f30ffe158c2c388150eb22014908881d01862b24016891a903b157406980d902ae045c0c6932c902b2bc4016892c8fff2bb401689288fe71fcc5778433123d1fce016842f12551fb6575802d124d1f7e198833704c11f462ce9282804f03e407f8503004d1e960c080f88f3704fc16e82ba8f134a3c28b84c9038a19642ce86fb27aa14cc0a8478784f6134c361d28306ee07040df85fb06b62664361478380061c2c93f809d059a168c15e477380060e24385927f0b46177212bc2571ad235dc12a8d228e7735646df8d831ade370c4788d9484af1cec6ce82571a4d1cee12982511a691c3e33586070e1d1cc61c7835e8dcb0004372871124fe0e2429ec5a306be10d429e4103840a1cd408181dc8e2317cc380c5ed20391bee23487d108d9029613480a48dcb17cc2f6870b203919de15690088bbf19a424580088bbb0d7c1e981aa8bb340d42f68fe88ba717b47f245cb8bd642822d9c5f3219d15ae81f82ad201d1586305819a8ab31434233400988d200246a4453d801233da26fc00924d912460048e8088c700246c7444f80124732212c0091c290f66004900c87a30024488439b801227c21b7c0090ad50d8600489d6868700244b94341801225a219ec0090f110ce60048424866700241e8432b8012319a161c0090ced0af600493d8857300249c542b7801216ca0f8c00903e10aa60048c1284df00249b84221801215820f4c009253d071600492fc8357002493541a3801249ca0d0c0090a79067e00482b6833b00243cd417980121dca0bac009250d05b600485de82a300241a1413b80120b0a097c3c9025e00041d6412f870a0f241af4097807204ba046c037030e45a203ac0090ae2124c26393d51a864a0a033c1811266017607c802785220452004c027033e068c00485c900ba00cc008808d00cd002602e8009006e01d2038c3450669002604b83b300ba00240d1819d033e04ec28681410542006403a809301220f8c10081510a3601c20a8cb9723fe2e3204bc075001200645c780090032017401b81a3033a067c0a8809104020504150816d011a2ddc5c6809701be2d820b6c05d12ae05d40a8c50d027704ec24e802724fe01c209dc07102760e6c03a413b827601740ce819f00ea00dc997805d006e00240d1819d0032024c1f18b99162e2e5a09dc13b00e901ae21593aa80bb017403840638cde119202ec063004e01ac2ec85cb06660cac0a88011057201740b6838924fe136426f8547004e17742e992b682db009c988816d02ef100c385415186660cac380806302a105b61958063073601ac19c827d067a08540e04151804e01ac93f84df013903f61a2855681bb0fac4b340c78a3e0e7203cc0030579018e013834501fa19b42f380090346067c199833d06560ae402e80630b920e9430483a703f6031c4b582a880c7009c0468063002203743c34063804e0d14988855701fa018c00080410bba0ccc19582b900ba4f2c046850d0b960cf420992bd042a05b403c81ab17aa2f641558bda80c7009c199832b057201742ee93cb06be0e2403840538006117c92f4041898e49fa013c063004e01042ee85d307c200d402940dd806201d606e800880c74b440134041801200645c84027804e09bc0138063004e00240d1819f034202340368075177a035402081510086011c46c41518346067c0d0804112da011446b4075804e068c0cf806d012e2ef2013c009003a009c0bb8957001201d45ea839b02a101d601381770012071401c807502f22f8a0e2c009004e05dc23f81c517c60e6c1b041c582ee0024511807107362f6a0bcca2317b505de0bb81a3033e023403685eb178905de0bc83bb02ed05e6004808d0082035404bc179012d01060cf81a112ea068c0d0898d0082237a0bcc1a3033a067c0bc89cd008224320bcc1a3033a067c023804511cd05de0048019172d037600c801d16f9035e01c939a818f00e44d84097834606740cf8a431382010c4824071801200840f48b9480c700241cd844e80a7014c4c940278bb20ce40cf83330ba60cf419582bb01ae05dc130849b00e2009c03180c7192a30fc5fe8c93055e025a063c19f034208842f78c55182a052c5098971018e27f204bc14b08f6284a031c19f197e322c6218c0304aa08840a589fc804f01c4988817701ae068c0cf8027197e2ef46458c43006a01b499081df0fda3192013c0712622035c2ec85d309360ccc19c826102ee0cac15d80dd012e00e41cd802706822f22013c06b0346067c0368069004e077c0e288dd04420dbc03140dd8346067c5f88ba7183a2fec03682ad03be0dba04bc33300120cac15d806b0346067c0b6806d03be00640318b8d170e0ab41b7407181ae17642e9849b06660ce4130817701ba273c19582bb00ba172c0ce819f027a05e404b926500e22e9c5e48bbd06832f341ec8bb683fb07943f6417781ae2e2206ec0d706660cac15d805d0672000c98c80dd017e118c22f8261068205dc6538cad19122eec6208bff08f60ac40fe8b4482ef00240ce81a102ee088424886e5182a2fc460e825306de2e0c5fb417782ee2eda248c05d0a1a00240ce81a104421b9412a825118aa2f2463f8b3123ed0d06199833901ba098419582bb00ba118c05f8009033a068464b8cbf1916300c11082550dc90376199832b0576) (ReplayFast.packedGroup 6 0x3b941c98eeb07723ba420283aa885b279456584b5158e2b4c08e8acf032e01b448d8043085a04544c48de51bde2ea427786e7100a2b6428a85190e9e37b46f58609263516de0ab84b5822a24b2084c05105d20b9449484b5159a0b7c56382f505d6279408c82c50f7a1f0c90888b102b2055c4b7810915920e840a8857f0af62b2c5678043129a246a1d0c4ff0a0e24b2084c2c500a20ba416f82e5158e0bac4f281190f7a48440ac803f035a24a425a8acd0eb2065c19884f10b8210c4214842f12362b2c56a80b50afe198c20483dc80a30ba41728929096a2b3416f8ac705ea0bac4f28119119e0cc42ad85b70ad215b42b18acf15962b4c2ce83a1084a0544568850309fe262456480d9051605ec3df8133021200b448d80b900b20144006845f0a9e1be437b85e692530ba416f82e5158e0bd417589e502320c942e389290ada158c5658ad3088210fc21a891b15aa2b3403d817d0f8210ac9d586230c4a2b6437a874e9253107c17482df05ca2b1c17589e502321d640cb832f0dc624a458e880309e2139c27a8ac915a2262421e811112c22b2a494cac705ea04640be801d02f51b8e56381190eb2065c1628acf09da20142e09211035a055c4a1892c896b0ba416f82e5158e0bd417589e502320cc425a89290f5e2c744b9452b8dce1d0c1f8852a896b0b9417484b515a20bac4f285690dc613dc567492985ca0ba425a8ad105be2b1c17a82eb13ca04643ac832f058a055c49c8acf125a13b4088894301a62534494891a92730b9417484b515a20b7c56382f505d6279408c8759065e15ec21284f709be2b4c2d28ad9127213d44c4811101a613144b5493985d20b7c1728ac70dce0bd417589e502320b14198893912e21d0a25ac2e905be0b9456382f505d6279408c8759032e0b1419884e712e61ef458e9211096a0564401803f084e211e05c891a896b0cc417282e905d6279416f8ac702320bd44b987bf108e139c19285690ac62b3c56986e30b8a140c27f8989159203641b384b50d321a6c56c86f50e991b8e17482e505d627942b18ad30ab61b8c0a8497382fa01cc03d80b7123524e60cb88ab116248443e1882d02b205f4213803f00e624e2371c2e905be0b9456382f505d6279408c859b0b3e2b4456c869b12e61d1445887c302f6034c07180d9158a1b8c4c4497385d20b9419889718c4618943318ad492df16142d4859d0b462b645698ad10dce1a6c3a0496b82f62c743ac8197092625ac40184f512db04544c4496b884610845648355159525a634386dc92c3034c17482df05ca2b1c17a817b0f7a48440d68b1d0baa107c2e782eb13ca065c162856d02b2010c48d8447088a10ec56a8ac9159a1d6c2c1880315a213c42798ad713121a1c14f84cb0929257e08c811d147e2b4c2d0818e929b0b143de921102b200fc17482e508de24b41978331022a175405c4943958e0bd408c832f02f6034c086493f885220149088159007e010c49cc0b5123524b64968989018a2b3a496c0c90186263a495c79f1bfe3f840f58fec92530654213807b1245249e08a81510522168c07f49238b2e1dba48fc4cf25050c1e183819092334a4455e47198af210f40a846c98af2050c1aa843d02a2130c3fb46b185ba1b2214fc509053e1b72350c6a10e810fd62c783f48333066427a882c8acf1ac427d85a50e3110ce21985669223244448690df03da3862488d08b1c1a07ac82a490d83ce079471c490590320e0247cc43524c5042606c81088cfb47848f888930486114c33e86ec91ef4bc43658151098623ce205928291e347ec212850e91db10ec94043d9a79e132416184050802119c32b83d890b3216467e48eb8a3e0ab463e845310721f5c4488a2703b9239e282843702a1238e2669282913f227c83848df88ae1a5246ec0e31f5523662f69140918323047c048d78be641821fdc3fb02a1231e29082ab12c123062f98fb6917b49340c7489f8bde4192438d3e520f6429423d8ef690db17cc85c485b92f6433c23c8f02909f22f486a48298fb61eac09246798cf2216c46088288cf3459c8b984791e550a16142884f0cf2227a42dcf2b11823d2a40ec81d04a2231a40ecf1d04a63d423f9c7f320b520562f990d88fff44441dd912a8fe717ac82947ed8c461d0a3d0c7f112b91e7e3cf81ed03ca40023cfce0703ce3802257c5890842157a18fc5f322b90b4682f85ef20a50a9e87583bb21a10a0e05b82830112022c51e4283948a021c561410b843a0b4204fc4e10b8a17540cc849d013e030c0628ad3158e2b3c5648ad50b0e0474280875b0b82215456b87b92536492c40c828b02b209fc01f87ed021212c41c0409f89c21754257809f02162bfc3ff875b016e02e401f885f0b26163c523808915ed042e27085d50332161c085885b0b8200fc3dc80b90ed60a9c48e410b8baa1d6c5738b0315de0474280802f005a2be4559892b17e611349408033181e02fc0a2409f89c206643cf8587021617043ad831f15ce047404f410b8f724a6c3b5810b05062b1a3cfc4e10b8a06645728ad315da2bfc141875b013e042c08b81190f3e4a6c996876d0b06063c57b8073011224a42b3c227015512be27081990eb20a2c3f9810b0f4204cc44388550b0e2bb413f84af0acd1fce3ac86c7093a13842e285d50fda00fc42f885b0b26163c52387ff15ee)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x27940cb82c50b82200c3dc88a70216188c909869b0d3a2b4456284df09fa1b8c4968a3f02ae045c1db410b82f60bac17482e513ca065c03d80b500562b240178ad709e210a440188a7076603640a882df158e0bdc0d692130d36042a0d6c2e905ca0bac4f2819700f602d40158ac909e210a442a924b0e6a16f436689890a0619ec567417b85d60ba417289e5032e01ec05a802b159200bc56b84f10852200c45382df158e0bdc19883170e8505d62148197023a1b9c257858b127e2b342e080730f7206b437b8159147e010c044891a81b30ba416f82e5158e0bdc0158ac9005e2b5c278807b016a0bac4f28197066215fc2ba8acb0cc62b4c21486230dce162c92740ab85d20b940158ac9005e2b5c278807b05d627940cb82df158e1a6405581510afe15ec2ba80d881571ccc017807b05ca04c405589eb0cca137c35e41318662198a085cad109be13f4567835d125a0d3c79640ab8b9a1a6417482df05ca2b1c17b873315ae188c39586df24aa1cfc27e88ad11c22622017c33100f602d417482e500562b2446785f7155e02ac56c810b0bce198c31186370c0e2b34098802f0e5204ce36d81508263165417482df05ca2b1c17b807b05d6279434c86d90daa1d140a886b3115615fc569884d15960474373920882170ba417288cf00f602ac56c85f7155e02d40158ac905d627940cb82df158e19fc01786990db21ab40a88ad10afe15ec2ba84e501b32b2c5678ad308521742017c2e905be0b9456382f705d6279419782c50dba0a7c2708501131224b4567802f050e04c4296891b007e08ea055c325015502d617282e9119e0c943ad87550eb22b5456c8ad7015702ac36c874d0de207fa055c32502a21c9c3a7874d0c6a1aac2f3407b85d20b940158ac905d6279416f8ac7058a0cc42e185c5089a01ec56580b501561d6c3aa8ad515b216b40ba859f159a2b4c0a08397189607bc1d440b58b8a0ba4172832f09d613c427284f3159e2b5c568898912d2134490f40ab885211342c28197127e170403981ad0dee28fc2d085ad0b562b4c56c8acd0dce157a03dc2e505d20b7c56382eb13ca11342e285850b8600ac5648197058a0cc41d9807b123602ac51f82f5016a22cc06c810b0b82108c2178acd15aa05d42ce8ad915a6198c37387ec82170b9417482df158e0bac4f2844d0b8a170c564875515b205d42cf85a5159a0504568836706e6311a06cc5c50b0a0ba416f82e5158e0cbc27584f109ca2b3c56b8ad112d2166c2d2869915a62b643738740816b0b1419887b9035a056437b803f00e602d2055c44d0b0a065c2d085ad0b56169c5698ad9159a2b44373875505ee108c2c184e5105a1fe43dc88b1056605643508241009a1ddc3f3407b85ca0ba416f8ac705d62794226858500562b240cb832f0862042c099898909e601ec51f85ad0b56169c56c8acd15a21d541b3890510a901ee2e285850b860bd4055807b159a05d42d18ad915a21d5406c9304815705f43e08b1d0eda200c19080aa82670bac17482e513ca0b7c563802b15920cbc08584310b0a065c0bd8a3f128604cc3e081090eda2b5c21980ab15aa088c2fb8aae82f717142c285a10b5a169c2748ad315b22b4456286e70eaa0bdc2728b670d4104ce21885c50b0a170c0cb807b12862b3458e81750b462b64568875509ca200a085c5c5020f00b44b6402b85d60ba417289e505be2b1c19782c5085a042c48d802b02a21134083815702b200fc0218acb022a0afc4964107958e27940a8844d0b0a1ebc4538b1d1096041c0998a3f05ea01ec0bd8acd02f205d42ce8ad115b22b4c3738741095a14a2099c5850b4216b42d58ad315b22b3417b852a820f1ebc4258b1d114e1ee456389e5089a16140cb87c315a21bdc51f85a10b5a16ac5698ad9159a1d5417b86e70e82109c294849f0b8100ae17282e90216246c21682eb13ca0b7c56382c5064a1714270850509f2141c1d08ad715a2262414581070056200401f804315960e441f041078146055c3d98133020e15940698191147d028e08b895e80570b9417485071312141456b828b0eb213e456882eb13ca0e8427085c5032e0b7c56382c5064a01cc01580430142028c565821902ae1dac08b811915a628fc0c680d30aba163c2c88acd15b21bd47ed42198f660cec9088133064620142b282f30b1e050e51f8abf011e2b32015c507131200ac55783a102b61ed43b683510bf22b52085c2eb05d20b944f2819705be2b1c16283310a3226240a1850509f20e8456b8ad10eb20a2c05c80b7007e056c3d9833b0266159451f8087157e0bcc085832315aa08642fc8aae82870cc40a180b8889b046408e8a3f0b422b4a0a1c42d05ca0ba428c82eb05be0cbc1628331016e050c039815113ca1ec41c989390b4e166c26187c3023e124c3de92110b6d050e2168151006201cc01f858505ca0ba44c482eb13ca0b7c56382c5000601bc0a18acf125a13bc0ad87af0f662c7442187c315a224e41a6848108fa19cc226872b15a61bd42d08ad9147e0bdc08c817c9273258c1c947c38b0a2b1c2d3859b147e047c37bc2f502f9050e36489630285146619785158a0e0452216c2eb05d20b944f282df158e0cbc1628331064a170c2e6857f0e4e15ec2ba8ad3023a16dc90884b5085a2b1c4f28ad3023a2b2c05c80b7006201bc0018011028a) (ReplayFast.packedGroup 6 0xba4172802b00b210d4566843d00a22b5c3ad85d50b8e173c16f82eb065e0b1419883250d0602ac2a7855508be122c22b83db15a2027c932858f027a04544c4802f00fa2b62055c2e905ca016446783a50f89016617482e500a22b5c01585c70b9e0bac4f288cf065e0c94565856d00b21a0c04f84570a9e02ac56c80b50b6213c427a89291592262451f80eb022502d61ca845705d60ba417289e5159615b43ad802b0baa171c20f8197016a13541b283f7159a165431283f2816b0ba416f82e5158e0bdc17589e5159615b43ad802b083e065c34c80b5074e2b342ca927c816b0ba417288cf066902ae3a7814f0e99027e17482e515ae1d6c01585d50b8e107c16f8ac7119e0b141928ad100f62b643a792410e9a0cd43208643159a2afc2c782f3043a24a40788a3f09d2262203dc4e70eb600ac20f85cf05d60ba417289e5032e0b7c56382f70155016601585cf0e55014601585cf0d0e1cac197802b0baa25a417482e5119e0162015c2e505d20bac4f288cf065e00ac2b48563159e2b4c0288ad70a021a1c4b486b300b31be4917405185d20b7c1728ac700b22b6417b82eb13ca00ac2b18ad30ad22b3c2128ad10ada2b2c2dd85af0ab6233c1628331064a014434d8a3f0b42054427f8503131201f456a807b0dbe4c240eb407d85162b24568869b158e0bdc13f817310fa089c10e88a712362afc90980870c46085203dc6b30f8a0af40f783d680b30ba417282eb13ca00ac2b18ad30ad22b3c46783250b3e113c37a85010a061d3c56b8989005e2b5431a8108805f0c9417482e505d627942b18ad30b3e1bd43a7874d0d32188c2b48acf0b72233c65c821d157e190c3e286b28057016417482e500562b240178ad5085e01ec05a82eb13ca065c16f8ac7058a0c9403e8ad7013e2b6417b811102a2138436d84fb0a1214043958ad1125a1b7c2c8882d0b8222c43dc874302ae189431381190286028a088c07b016a0ba4172802b15920bac4f282df158e0b14198857f0af615d45658acf15a613ac0ba409f864a1d3c3a887270db2054203ec05905d20b940158ac9005e2b54217807b016a0bac4f2819705be2b1c162832509e2027c56c807d0e9e1d4456987270de21bcc34c811d02a2487408883e1007e05643d99211249620140eb8587131213f45684111958e2b4c08e83250e9e1b7c3a884f1032e0b141988acb095e2b34088893f26aa250465e411195a6161c2c68ad1147e130425e819126aa104a04fc2e905ca00ac56484f100f602d417589e505be2b1c1628331013e05442bf8575159605d4569409f85d20b9404f8acf05be2b1c17b802b159213c40178ad5085e01ec05a82eb13ca065c1628331064a17340558ad109fa262449681110b2a16645668a3f02f62b1434e817303ae089c10e887f12362afc908808b0146055a088c0f110be089c01f88468157164434d882d1162221c3a086cd0dbe19cc395409f85d20b940158ac9005e2b54217807b0af6137c0a88ad10a06164434d85bd1311016617282e9005601ec05a802f00b215d40a884e10c462b2456a842f05d627940cb82df158e0c9403e8ad905ee17f436d84fb0e562b4436f8591249d016602c82e905ca2b4c04f862305d20b940158ac9005e2b54217807b016a0bac4f282df158e0cbc162833102a215fc2bd8acb159e13ac0ba8ad90c8e2afc1338873067612d43b5409f85d20b7c17282eb00b20f8c311802b005e01ec05a8331013e02ac28485fc8157138456389e515a62b2456a842f032e24b43b587b5242210ac40293ab04ce1634141891a813f0ba4172802b159200bc56a842f00f60bac4f282df058a0cc419284df013d016631182e905ca00ac564802f15aa10bc03d80b505d6279416f8ac7058a0cc41928acd01562b4c02c857b09be054404fcad10a06027c4c440ab8aea05442ba807d0c92181c2fe86db0e5501f62ba86f50e9a04b43954059959e13ac2178197023a162441685c110e61ee43ae93ab02b22abc48d803f250100be03d80b505d20b940158ac905d627940cb82df158e233c1978325005e2b5c278805915b204c431186350c7a18ec55f8acd084602ac03e8ad102122b4c2c486e30b8228fc3dc876b125a042e0758110821315d437a874d066a1caa03ec4230b1e200c41883f500e601f40ff40d9a2b20ab486540ab85d20b9402c8ad9026215ec17482e5119e18d43e291d70e55016617482e5005e2b5c03d82df158e0cc417b80d902a2198c311805909be140c56889890b221a6c909929703ad016619882e905ca042c56586630c4601ec06c815101560b7c56382f700562b240178ad709e202d417589e5032e233c197832502122b4428585910d3649ec9098423086222b4566891b24961b441408289158a2abc47680b704fa00c402c91ec82130ba41728acf05be2b1c17b82eb13ca0cbc162832509fa2624496815b0d3a2b140d68a3f02321664084812902fa00b403981ff8f6e246a0d6c0f504f9056e17b81d710fa21fc45392110e8a1dac0ad8acd15a600fc47c410b80f603640a880ab05d20b940178ad700562b2417589e5058a0ecc08585990b2a164451f8acd15a2137c27e8acf131224b41a7817b158a1a741ae8f2e82f74db41db8089022e246c016812882170ba4172802b159210a403d80d902a20b7c56382f7005e2b5c27880b505d6)) (q (ReplayFast.packedGroup 6 0x4c641c882117720e7a096c147027e0b749c4408b811608b2094c09b077e2eca08ec09b1765046604888ed0131044e9cc8277061e03da088c13f060e0512085c64d01461922084c54708d5041e11c828f027504163a386070c9502062cc80810c5627a2078d2130fca081a075c56f05ae0562061c5d509f60ddc20d40b5864a0cc410a40ada4de08a4192821481570e24385927f0cb2168c1fb82bd02a20f341ae40a78b3a1062051c3110e9901ae243835d00d6173c2e685c306e20f5492f8af30002178433683af09ba202403e8414813f17b481540858bda410a03ed2d72706084c05c80f5012101ae252846680b30eac000925e80a347bc9dd829d24d249fa021c4f902a100be02180c319f100b616b81c680570ba417282eb065e279401585d5005e12d417482e5005600b448d8445159200bc567844115960d3c2238ad50eb610ec19282c5065e0b7c56382eb13ca01442b485c7083e173c0cb80590b8221543dc884302ae1dac23e81170232028c569844b147e02142a885530df20eb202cc2e905ca00ac016891b08762b342228ac9088e2b5417589e5005e2b3c2b485c7083e065c16f8ac7119e0cbc16283250b2a163c2c4859715b22b445698a3f0dea159c9a5874f0e9a2b5c56286230d320a04178827f241e21fc10e9211157e055c04380a2805b00bc01582e505d20bac4f282df158e233c19782c5064a016401685b500d62b2421e843708862b2c5668ad50086196c2ca858f0b12089c3da8ad915a22b4c3b686f50ace0d449a58ad700e62b1414080a305e20552035c325058a0cbc17582e505d20b7c563802b005e016401689e5159e15a403580a302ae1ecc3da924b105601f456a809f159a10d456580430c220f1a04fc02b0b8e0b9417488cf065e0c942ca858f0b12165c56c8ad115a628fc37a856726da1d3456b8ac50d320a0413f407d858a0bac17482e513ca00bc567856905be00ac02c8325158e01ac05181570f66210c197802d00a210e421f8acd159616542c4834f15b22b4c24086f50ce61aca035c325058a0cbc17582e505d20b7c563802b005e016401685b50b8e107c2e789e5032e233c039806b159a16542c7858915b22b4456986f50ace4d2c3a78ad7158a188c14082f100fa2b5421f863d1596035c55f80430aaa086c08b815480fb089c907406b886a10e45658ad5008631a432d402d93ca014456785690baa04544c4806b0eb62e0456a802d08862b22035c5d5083e065c42f85c100861ee45658157087a028c5648073020e0c7202cc32f13ca175425a4051959e15a42ea88cf09d613b427784e315922b5c4c48ad1086e11142218567159a246c56a8ad90c4a01442db8119021628fa028c06b0f6900be01582e905ca0cbc0178ad508862b2402884f327c22622028c2eb05d20b944f2802b005e2b5421f8acb0ada111c48d804308722b3403684431592175420f819705be2b1c19782c5064a041c028882f00b2206c1a6837f078a0fa45bc85c080b30c9416282e505d20b7c56382eb13ca00ac20f802f15aa111c48d843f1596010c2b6832f0baa110c564810700a210e456685cf032e1c54249868715ae1d642e085830b122b4422b8ad280a31ee43c58159014e01cc051402f8056175420f82eb05d20b944f28197065e1d6c0178ad30ac60144220843d086a246c5648acd0b12016456884e506ce215440c81070701016617482e5005e2b4c0158051086a2b342c4843d1592110448d82df158e0bac4f2811d0ac61d6c2ea85c7083e173c0cb832500fa2b5c278882d100621cc42593ab0c46189456c874f0dbe1c9402c407d85d20b7c1728ac705d627940178ad300fa1dac0158051086a2b342c484411236158c3ad85d5083e173c0cb88cf065e0b14192868712d2159c24a86990d5a2b6422d84cb05ee1894951924724f604144c4407d85d20b940178ad30056014421a8acd0b1210f456482eb13ca158c3ad85d5083e065c16f8ac7119e0cbc19287af2422229c40284f115ae25a42b3869902e22b62028c2e905be0b9456382eb13ca00bc569811d0ac600ac20f82c5064a2b2c02885870b1216345688acd147e10ec21b891b1592010c113815918ee1ed4039876d0f3202b4016898880a30ba41728acb05be2b1c17589e5005e2b4c08e85630eb600ac20f8197058a01f456b8929147e014448d8043013e05649288ad080a30c9417282e905be2b1c17589e50056107c2e385d50eb600bc569805115b204742b185cf032e233c222843b15922b342788397105a200c257887310961b7c12f85270e9e2afc22586430f8a125204fc75b032e010c0ac8c77242201cc40293cd09ea262203ec2e905ca014456c802f00561754467832f064a1a1c4b485670d5617542e78495093611b41c7807b80060d7a028c2e905be0b9456382eb13ca00bc569811d0ac600ac2ea85cf065e0bdc373858b00a22b5c34389690d321d04455884d00b314a4225849480a3162c17482df05ca2b1c37382f705d627942b1875b0056107c0cb832f125228fc02888b1105a0664273898902162b42028c7410e861a6c34e86250c4e2b445628acd157e023c9b6402f805617542e782eb05d20b944f282df158e014456b802f0dbe1c9437a8ad905ee0164565856d00f62b4422b849480b3107c220843512362b341138595043d00be01585cf0e56) (q (ReplayFast.packedGroup 6 0x18241d4804b075a28ec2cd803b0cf319fc77c453582ee459a025c609069249c420981770d82012c7568109802e36a2025c69d06560bcc08481770d8219e43048403115e28ec1ba84f925e21aac29a83a907660dec1a9880b102220343bc91f11116372481b8f4b0096390a360c67f02ee0dbc35646b39d12005c6bf46ad8bd617a42f690808d5705441f0859b07511a862f590f48417082c38e813a8d3b001c16146918be617ac82d46879b0a005c747468383b207ac0f38e0a85e7100c304817725e20bcc2bc83e08cff0004161411d8be6428473d811d1ae112d630484b5147508d693781fb046a193233dc1c9039604ea32dc1c903960e6c12d813a8caf0e24207464786fa0a4c0b983768c87199c392869086bf4984955835e8c8341a47f4909514463dda31ec4cf0fa118ee1f1820111a118d6096835c8c574d2c9c692828c4b058c2bb84888c330d1c93b4611806e02622eec4450171012e3cb814b0095168619485a08ba30d2491545c987e2081490042b79ef2007473d404f877e052c02741b78006001c1e791fb04ce06dc2ed93a5070a1014200886f02a106de15b83a7036d170600391fb04ce4c5432b84ff0b7b101c0a845bb80423dc22dcc5eb1ef512e624284b908c916de55090828b6b1664001800706ea238c11081510ec20eaa2d8c01d1ce90a6e1c384b706ed043614d810c8b5f147c64087db0fde16b64778f5724a5168611b88cc8b330e1c49d4595a6be062c2d5928285370a6c9d845918b1e44ec29291288b1f148429191328b1b0b6c0a0458ba03a02ec7d845838e3e0aac2c187ea8b1300647d54587a59224922c2cc8324a5160e3eb8a368acf180c39085fc8acb053446945638e6e17f22afc52f02a1157673980fe8ab70c2c97545518ae61e042aa45418412108c10d453d84f603fa296c6d50152180c221839281e30bfc07843d9817a0f621d0c0bf0741030e28280c280cf02ec033408d8b8e0232295c0d3195514a605e8788860313fc364414f8692053a0bfc30102fd0cf619e81748a4f10f498b45198cca2772084c66f0211142e05d87a48a07002c2f344fd8b3a3f6a0e2c0bd0389103e2078374863b0b7c18e41ad8cda06b20bac57302e913ce27f8718862716b418944f18cce1c8a277c6d50cca1a3c17289ea89db000c1404317862e1092275c5ed028513a609b850e89cf110482444e58bda3ab2270c0070426026226fc5e92135134e001836e89a30aac41481dc8837106c0f281e71bc513062d185a50ca112f6855909707d6422a25ac5a30b4a1922257c5f11a3505fe2cc817e894b10e420c449383da079487e448d89f211140a844818be2438a23ec4bd02a111ee12991230c32419a23ad2c72155117e75f8ead0776378a22dc5f31f31113e2f9914e889b110c2ff4253889a09441298f3a889b268c779443fa0a210ee2f690c0886717b48d444318342080a217c845100510b60f58cde88570acc214c53f02a1109e2cd84dd0b9a1552211c27904ea04ea20fca7f19f9106e6ed81eb1cf9105621f92c4882700e416143fb8cda11b21fac52314f62c121f9c12b056220a21e3c347019e00321e2c27d027608d405443af8a86143a1d0c54900764c6c1d585e108020fdc235846d022213dc2be8150872f0e242fe8a070db201421c0c43d06ff14141c9428187120a021b3c0930ff602521a8c0070002177a1a7c34f1dba3ed423b8fce869f0d3c76b847b1f5d0d3e23c84751da10cf62e285cd24590cee1d483ad0076154a040c2fd01010ce62f98fb286471f7c0d8432190b6213c87c431d8dfa4e520cec19d0a821e0218bc5c70baa135a183c6f914e90bd61e48150816f000c13d80fa811702dc045823703790bce1d4842525050bc62458ea285af34e400e8d0e825f0fdc09742bf80720ce2159c46d08d60a7e261828f890e05420ffc71303fd0a261578525073e208c3d48a48850f10dc222809285070fe41d6428186ee14f41ba427f86ee4a941ba4267802233c212fc0110bb901e6245866906ba01e4930422d92322cec0b3c2dd02cd08a6009836e81f703ec9a486c0832f102c1fd4123832e0654290812310cd089e202870a811710ec04542238952114210fc5eb0bde373a10ec4d31475086e5b7872f027508662f78d76841b083c9cc41ff82d62a1a0ebc0f7098204520e3cead1d663aa43e68eaa836f4a0c95f88f0815f00c40c080bb015e04ec0cf8c62815f00c410680af012106b60018199898e0646236817d88d24a0c9ea859d0ae24e940a8417b806a0cf20bac59d086a05420b9c5050db905c630189d90bfd055e36a8665128e0dc4501415587a2179a0a1c14321fe000c1b785f120b5050e0a190f50916434400185f302a9050e0a690d1028600840ab90df02b3006c6c341579f1e02f487a814d21a2430405d8f0b14ee000c003846f02ae0b0c87e815902b6440c5828615055e148c41c824704a21e9c448905b23ee1bbc0da81b71c3a1cd4118902719e217248808385141a02da0adc60b162505660ab8f8f017a43d48608f0b14ee001c87f8a192206182c32b86590929055e7c780bd21ea053486890c11e1629dc875852102ae43fc12a91d90ee638720abcf8f017a43d453b90eb029a4344001848d091e055c24e84cf02a20e141af83b3186d055e6c380171d220d04941415586de416a0a1c78321bd) (ReplayFast.packedGroup 6 0x3fe07f812f075210b4200817681ff174c2f085130906121c1bb83850f46054202ec05d01fd0d5605f8501087a0d541c3842908cd1a1e39a91628ae702f401341a18342018a280c5730af2119a220c15109f614044294237846e110498b46838e6a107a33fc67f217625547fd467f8cfe192415891268cff402c156903285c31f7c17081fa8cf3052c1f94677891619a4232465f88da119c33487168c9b2cd49c389808c930abc15590e68beb098c17642d58bc211aa147c4f7051d011e02382d48ba7174c26184b7046a0fdc1b8829f06b9174e95f84c3096e08d414f842d00b10ea6097842d075105ae0b58e4303ca42820b5c1eb02d63842118c23116d506de0db80110ba1157e11c85f924410cce01c842d02a20eac199933d017e08fa246c00f0ba10e8620283a088fb00e41b3848d06e910d62c0811088270ab442c440382a20cae24383d484bf0e2412f42f58b9e175424a82f3870a0d7421a92be8593133423e42c38712158a141c38900f108fe1b380b920920ca46704235879a0bd210ed1190e6a444a105c039050505de0358150823b00dc8a288d082171c2c32c8340814719bc0a881a1098a11b2025c2b1059100d61a484130c12100c33f869d009600d408e83750586087494184cf097e0cac01d80a3093a110c0a885f905e6197c2fa85e7046a05dc11f820b0216154e2f5853b9d22005c6c3410b82162a7a105c609080619fc08e832b06ea087405185f900964a0c2678443046a0b0c01d834908261a7401a84bf02a20bcc32f85f50bce05dc105823e856f17ac7f6420b9256112c10881bf037a063c1348201041619c43948697048e0adc0ec8fe10a6b17b480042b78fb247842f982411fc508fe11f86e51fc908fe1089283093a133c225818f0e3a06fc09d826903fe19c43948697048e14d411f8b01056d08fe41c883f0f4e1fc429d823f0a46446229dd1f71c66042c70b45359e063cc40858ee4896b17ac83643c38bd6430208ec11d08260f0c00e80191a1d0f0e08e84131cbe005c69c42b7a2ee17b4842414f8ba6407208ec32b006a1824201804b023a0adc9df803b147612740bb83a906ea10f4225841307c2170c75c814f0786042c81085e920390f0e75a833b802e36c2164c52312790ade51d82b7006a100c3048375093a143408e867f08260b2422a836f25da20e410087d70d060ae47d842c9809600d4225859b0cf1047608e82b780760b0a08ec609080600d42258a3b023a104c1a485ef05920ea42cd82b68593100c304803508960d3451d8375087a047420983490bde0f842e182b79d720cd46b080171cdd042e291810a823b00d4025834d023a148c2f781210806182401a844b14760dd428683a9087a13e41a4833509b2170c355411d8806012c304803514761274209810b023a399c5118ea4823b00d41a6844b0096100c3048349023a0ea41ba8a3b087a17bc1f085c31d720cd4090c5eb2385047601a844b009604742a9859b1475047601a844b0096100c30483490b8628ec75c85ef066a00747ef411b8be63e0a085c2b1160224f441c87330fae2ab43284035856e04842018609023a0ea49df8375087a28ec01a810b02360d3433f834907c2179c11a85c30bf21adc75c42b7880604749df83750c1200d4085811b0cfe087405185f9046a28b208ec11d0586100c1ba80350cfe182415b85f9046b06cc9bf8234856f28ec20186090692192416480a2823b18241a485e70096042c08d811d082619c410e85f3056d047602582c30076042c08d8a3b0b36154c2ba857108060dd401a860908260d2419a80a30bea17e434b8247037a080408e833b077b3b1400b8dc886770cec1e18e25078605ac70d88851c090cee85083c31c210476343811d0be638420b5c1ed03ce386a090c10b023628b2051c04b080618243268649096a028a08dc11b08064a0c1ba84b7067610b208dc69d02423a8c33f85f30bde17ac1b790ac8217042c0b5812102ee100c08d83750677171c02584030c12110c32686492506131c051411b8676046c1c6842c8237100c9478609077a3d7c0258fb90d3a104c23383a91d46130c25b935f04ca07fc7da81511f621c4c2c0857f150e287408d8b50885b14ec2af433b88060dd20b5c4030c1205ac1d4804b075a28ec2cd833b0ae2143401d8035085a459c8b78e2b219e406c0f582b103b61f6c3d591f71e5110b633f925e82d70ecc025841305860cac0bb803b219e459c755916f1c56406c0f582b103b61f6c3bd842d1b4d0486201860906ea28ec261845709e60ea2085c12102ee012c201860902d60eb41d480350a7614bc1ba8a3b09f2131c3558443021505ae51d840306ea130c25b8333098e034c209860908060ef49af83b300961a7421e826f09e60f84751857f02d607fe45081ff056219da0ffd2391ff105ae0ff8e3322ee05ac86c41ff83fe0ae600e8eac83ff07fc6ee816b1d1107fe13282b903fe05ae0f5816a83ff43540ff8ff88573380c0ff8e2e82d7076c3ed87d90ef647840b582b92012473c70f42b9848633f412a917e82d73cbc67e8f148243012c20184130a6a0ae49df8035007605dc80d8eab22de433c715816b056207ac0ed87db0f5604840a58f288573100c15c85350096100c3048413075a0ea401a803b0a1a1b0480d8eab22de433c715816b056207ac91346c18806)))) (q (q (ReplayFast.packedGroup 6 0x1e5e2f691b08f1717b478547738bda43d23b6c5ed1d3d1d862f68e4a8af317b471343dd802e35f2147c66f051d0f262f890f8851f0f242bc8547051e001c1ee475f8bda44023adc5ed21a116962f68f4a851f151c1789373051e169497b47598bda378a3a4c5f121a91cfe2f985f11d6117061e7820b0b811be62f885ed23251bc62f68e388d77094444246938bda464233ec5f30a6917ee2f6911e8ad717b475b45358bda454228bc5ed231913f64df90ca87db2f5c75343998be244e21afc5ed22690a6605e87b0814702f4051426f8bf60d7a0a7c6650daa1aea015c29904de00ac0a78761099a021214cc6f904df00ac0a785d905460fec100898504de0a641cc875b09fa006c15182011aca286c1f583ed1abe4f5c68544fda06619fc91d88ef0fb61f648f9867d2512269481743999aa626143b64299930a0a8c10080fd0532027c00d8d5d1d42357a14ccfe71fda3a847f7426f805635444c2801b1ff500ae137851704de00ac2ec829908960a941cc853509b61dcc1328693095213f4156851f169514d6015826f053217640a7869d09fb3db400c8d6487333f848038ff71eba12b4136937b107e1fc4378824085330e64015826f05321be427e856b0a6a1d62349c73f1ec115ae40390288a6b053c334848b00f214d415688750bf607443494535a06600847b644fd90ba402a1ccc02b04de1be40a78399050602121cccf630032356a14cc02b04de053c7ff8f5d0ebe3f8414184fc84df15ac1cc802b0ad609942ec829904de112c152853515f619cc2f687730e92147c156878b16460944773801b1a411e2e12e93d305c60b945728a1716a2079407547739aa61db600d900a8e931d24819426f853215ac2f6826f0eb740a400d8d5a84df2bec0a7802b04ca19a405e8e59091601e47518009071e010c13785750aee004434a923127a606f4824892b1c0e1adc44047498036359214cc2990ad71764015814f0ad63fcc3ad904f05061a7481e456b8bb2053c015856b0e9217b434e90468e93053c015856b08960a9413285d91fc23fd48098d4f24ea1db432b80171cd115ae015814f0ad61dcc3a087488ee7053c7f58741899249fa2b5c26505063ffc81f856b1ab6005c736865720721cd493f83890cb22bec57a8b43022a00a44d6473f8032355a37ccf5b0032353a28bcf6b0032358a015c02b053217b4815801b1ab90e6614c85f1205e006c6b04299a5ca3f9a015c73f0bb21d0414c8517029e021401586f90f3100ae41d839904a217b4800927f0cb22bec27682810e161cdc24e84cf022a00441f181c3039e044c4958b170ea204ec0d4850d00561f248e587088eb317c43b946f98a6a1f3400c8d5c8533053c2ec87970f160a6439f80210f310a6614c879b010a1d021cccee100be3baa14cc0bd0cde0d141a8848b10762c4c1f08e5905e2003426284bb0a1a1be4008815105321a54495838f048e09741ae833107664b8c30081c307321cfe3ac8ff287331d0439f81a907d60e623cdc0851fe51e667b2805f1eb91e5e3cb85d920623fec02f902a8f2f17643cc85d9029e1e5c337876909da487438581a324ce122c02847999ffe40f407690368f2f07143c5cfff207a017c81b45178a2e40523c4c5eb20551e0e1b6937a8ef3082496a440f881e27142fc8c008eef317c9bd47739ac200647b44771953239a23b6cff51df61b5c5a983e315ea4a0a1fdc4cb07f51dae334832c8daf204c1cf44b982a20e2c1a043078cda12e436b83068ec3027c2f680211ec91d7e0108ffa89fb17c480242cb84a2090215bc2b71fc901e6245807905960d742cd8efe85070e2424582830e1613f41ae475d87d62cba3adc5f120991d662f69044810b17c404247498be240ea0d1c2f303450e0e1c180988e8b1324231434186820dda3a0c7411fc1145e808805f1fed053e0a785f3056d05f62648517017a05f23a0c05f1fd91cfe820805f200517662ec82290e7e4062362c1cd0d891cfe2f59034899b1b54332927f0e6e33cc5e184cd039e108c15e84ee8e6f1c2c0de8ff12775108e211813b0ebe0702362c1bd0cca02a436a832d045e18e40b8459f84a211dc50243fb8cda0d2c05e934f04f60fec362859f23721bfc2f3452d839a08a42964531839a17fc5d8936888cf13bc12e89ea88c719a405e817d04790d061a08374833319b40cc43e18a6212221eec66f07c20f7424584830c16118c97b433f899202f423340eb81d60cfc016472b8bda43f2394c5f32229010e2cd80428e4f171408a47239a0a36a41dd8dbe8e431e6c0a3471f86520cc415d47199ef617cc7d847179fae17ac7db47138be6344a37ed3ad028d1bee9d69292868312dc1a046f783ca486a37ac5f322151bce2f586b68b5316a43a446f184a23b82373c2ad20951b960f381e51c4d1b8e2f9910c8da3147c292900e8d9b22f407c46c98be64462360c5ed22851ade35b86c114964002360c2ad0556411a35bd0c122860ac480846aba4324a2234ed27f0e1612741f18b288d2f132405e805c85230454087829107510e161c283f706e90b5616a931a8b7b02fc9e3931a8a5f122c3b8817906b9144e1578242887b0e3c1ae442987f216f2097c5c10f6103fe09780fe874300ec2a4931b0756178c1d043a9817a47f21b9c52f00d601620bbc487053e10c421586fb06e504be241838706b9) (ReplayFast.packedGroup 6 0x4e436682910f6a045214fc04108fd062e0c5927e813b014404e927f0cba0a7a23fc6ad0ab211fc83e45598bde17cc85641aba59a06aa296c5070d9914a62928967055e208c8f088930c6512e632f90848637003c18d44a588de1562035c06b072a105e0e686cb26fa06f41b781ad08ae2bec94787450d2e1b7420b863f0bfd115e1b7800f26fa073452e81bc85730f8c4b3406b80d60e540bb81c50572115c25283950572115c0bb85eb0b61115e0e28e7d003a3dea15cc4570bda0e540bb85f3057112962f58f7288af0e540bb81c50f6d062e2e9818a88731b14296422b845616821ecc3d9251d05de2768176886b206448a4307890a0c1a14fc483053d102e2b2858a80b7160402d40c38b8a030a1eec59b0fa10f362a485bc86e70f341b9439786964a7218bc457062d0cde493810e832b065449142b3832a1dba0d5c0bf0355065e33484350322063e25b84b88317010421c4175894a1c2a045c05105864aec19b86dc80d7022c035411f89da01041cb8051050619a497881aa80d70e54365818f008214bc93f83890e164bc40cb840b09920a7c035818b06ba00ac14182650a5216040ba8263023e1a3445f83dc831f0e54159818f00551d3600b8d6a8d071494341465f8be24602299c5ed22ed063e1598533031e192e73880171acd063e26492830f0e02f4365864b042223cc0c7805c8c970f8c40a85f32172435c2c2d2b321a514ce29985299ce200747b742d18be2441a159c2b311ee10d43a482d0856716148298e71056619a454742b3872a14a41594585817e0e5429980a78992029c941457ba1aa17a486845338be610ae7c382ed803235fa159c01d0b7106ae21585330565022e1ca82ed0356022c0158aa3017a13240c885e103320ddc2fc857b042223cc0c7874d23fa06e4325457b89921b2c9418ab10d2d118e4b39325104608048f08584814f4f5405343df953a42121aad2991cf905b683f8103210504e6264829b06aa1a5c2d5816c811702f4264846325064f541ca927f011604e4053c0a70cbe10620d5c2ed072a0f7c015898b0b2a0e540d5857b08371b2c1328283008214bc93f83890e160144978819704c63fc431b829f038248741ae826908c21604504881d023d06ae1ca801d0e260a0c020852f24fe0e2438592f1081606ac346841b11090f7e1ef898b90f6397400b8d3690f7007443d43df817e0e540cc83df0c4614bc2bd8713803a006438949818dba4bcc0e881be8d6317cc75a44af84da1bda1efc0bf03320e5436584af24fe1c2c4c083de895f12bc2bdc5f30a034b4c69e44af803a006468c88f7086a12ba244c5ed1fa510d605f848880d714cc05f828100d6000421a44898a661222176c98b09920bb493f8463113d0bb64c584c924fe118c394416d82da14cc035413995f6132493f86cb017a0d2c96b8197042214cc280813b067e098c34b81610af61ac400a81f9001a04e417646b180661ac40a242f3a4fe1c2c24584c305e610624c5c98b1a22263600e8d3a9317005c00c8e608a5f49fc21cc70b07bf130c9d083df083210e4297805093034b3405f838924fe1c2c14084c3053e065c000835d0a6610d21fec3fd257d25d64ba8da492ff456c3d88e3c92fb152c4b0879c91eb148415592b1113a23d445d48d5a3e623524bdd203013125e608e8eb892eb1ec468049738bda3e3a4b8c5ed14d525be88e80bd1f3523162f688c4882b0e244af805104fe10549d2835c92db261c62780a88973130c25c496b80323e6a4b4c7b112c1258e00c8f9892c324642be822c844747cc111495f973e0e241a280370302042c29c812d123215f41ae411d830204724aac2a125410f862f691be868317b48c341e987c207a41a047ff8ffe389a4a6c5ed2329251e2f685f322e11d262f98748863f17b418f49438bda44f249fc5f3222524ee008828092733ec43e68fb6925f12a42558fb6925b3c943d88de8925736a43e68dae925317cc69449258bda17c489f47298be21ca248dc5f11d25243e7c785eb1f0d24162f590ca91f317b42f891bc91e317b42f890fe91c717b479b48e18bda3d3a469c3eb1641233624e8c38917b17ac72b48b399ce344a458c5eb21f919860138468834717c478741778cde487402083890c0e068c245848300a205dc33092bb0e1522b61a58556915717cc7d648a18be63c9a445cc312215221e1e190b890ff17b46e448758be2370a439c5f31d5521be303921c90b717cc8ad48558bda44aa427c5f121dd21362f690ea908f17b4423484b8be24682423c5f1236521162f98da6908717b42f88ec6906317cc272482f8be63aa2416c5f3229920ae2f68ebe905317b46df45478be23b0223fc5f122e511962f6915c876317c48b0428f90520afa0bcc66f0a8e182c003800308fe0ec414783cd08ca05e493048298cde182c281482180423e6240dcabd00c224623adc5f30eb516e62dc8f7290330534487481394de39d2405c5ef216520162f68fbe900717b486f48018be63a5a3fdc0171b011fe60008280825f182c09747eda0ee288c7ba47e7968241da3f2c66b24391f160108f6e8f87155c6bc47c18be61ef62f691668f7302f46cb47b78be617b47d847b38be61eca3dac327031d1ece2f69110825f004498a82cd025d1ebe2f9910e8f4b17cc49747a38be617b48ba479b8be239123ccc5ed1c39)) (q (ReplayFast.packedGroup 6 0x2fc0cb8040814b029408181710c4618343b586cb0ed206aa081c0bf0082066c2f08102814b05c4052862300821b2c3b4810f031710140cd80a70ea61784199410f805618340e6937d072e043a0b8c0a50c4603e637080410d961da407c8171005503e636580f9008105c601b80bf1d5e152c3ce81e9031e26042be8145033e07440b8410f8c8e05c207cc1cd14ca05c40f48980814b188c08b818b0272043c0c5811704ca03e405281911f3a3e9c7cc8fa90a4a0ac43ee85f3040232847b841918556296446082ab14b2046c0c887b51eed06460c88aa28237046c7dc41918556188c39a84630a4a0f8c3ee928306ea18a457a85f916a902967c58f851f2a3e5c7c382af0e6a4acc29283e30dde4a0c2f9888d093a3dbc56e80a526f9062e0878177021e03e40c5862300821b2c3b4819103d206ae4c08171039a11fa0c8ca650d1a1c5c02f87188317043c07c890e821f045c02084050336093c2f084b7098611f42e7833281f3045c31180f9021e04e614d828313020e246798562821f05dc07cc10f027203e455282ec81f304e4087818b01f2064400c8d9483230ac429292c30fb903e607c810f0272062c00c8da0827304e400c8d8c8273043c07c8139032200646be419194ca294c1578735023e107c24e85ef0a4a064433490ee821f043c0d542ed8032367a0fec20107c625ea0d6c2012649043e02080f9021e06b408b826503fa2c3407c8041021e06b408b826503fa0a162f9829683fb001c13682ab16c221dc12282010fd21fbc3f581c103062b74448862b04fa0c9418588a301320f8c0fe85eb0be600646bd8735023e107c35286eb164a1284288828483fb476c0fe908512ce41e20fec1a700322c9439a8db0835b06b409c8c530be6269c831868320ad043e08781ab952a18fa087c1ab01f2045c13281fd052e188c2ac85f30cd21b2c83a8d691dde064408782b10e6a040457a89ac852f00646c841fd835603e408b826504da0aac5b08877040207040c1862b04fa0c9412e81fd0be600646b786831af507f600c8d6b1b62069c39a8b24835706ac0d6c8d721ad06ae0d5886d20a106ae07c813902fa19a40c8849d0be6269c08f906282fb17bc2f9905e8273045c0ff90d921721a0c86640f98272299409c817d035603e44a841ab8c7e03e42d0818b84da0aac9618b6082fb0bb407c8c488273297c00c8da90bda35aa07fc75b0fe503e60f4804080ff31242bd404181f201fc07f80bd0992010432c817d27aa1f3c3a9842d0d9a0cfc14b83190369047e39a885881f3010407c845681ff152401d85e307b103e60d6836f008101ae03585ef0bd6469a03fc417008101ae8ae85e922c1010603f811f008201fc0358e790a8e05dc179409d802e35ba020c07f008201462e9809d01fd0106020807f00d603e43e8404180fe047c028807f00d6010400b8dc480a301fc028811f806a062a04ec37725061004110405180a213b403f40518d3201fc09c8177071214bc0d587cf013a014493f811f000212dc261846108b2197408881510b020d7209cc07f00d604e436f8283002e1cea09cc02b00fe01ac0fe8339226646b487981390b2a106a19cc17700fd07f634c807f0c4614ba053c3f725dd01fe03f80350c2d01fe03f8355106201fe03f81fd003a029c0be85b8814f0074001806b014e3dda0fec07f03fa00743db817d80060004264817d27aa1f3c94785e108020f642a4852d085907f600e806b0f69040e1d0854903220cb423584c3074613cc1ba407f8c2e197c03f810302e712d48324103820624fa0b6c1730bfd040e0818801089600743d24103833248cc400801d0d9221b42f98f9903fe1cfc88b407f8e2601fc0b681031cb905b603f87130be6398c081c745052101fe38981fd00fe41fc7be8745101501fe0fe8713089601fc48985eb11c901fe0fe87130c2e197c1a3819924660034132833902da01fc5c98f5b0ede3fca03fc2af0ba208145b08269038238a4187831107523e0439a807f020517467b78745151d05b67b9905303fe4a3c1f1816c86733e0c842874514d907f638986170caa07f405e833883fb48cc2e885f31f66434c80f8e2d0e8a07f48bc46558e26185c32f8813103217cc05e844b1202195412882af04861fac3eb8a371f0d206605e8fb9102b17ac7ec4813833248cc2e888130be6205203fc07f151120560ff88151f6e408c86b8e310e8a07f48bf473f8e7e4a3a40ac5f1102a040c1f18017251e34f240acf870e8a4352409c5f31f72409486c8e330e8a07f48c04713803a1c4c1aa472984d2486a30bc06b0e52185c83c47d1803a3dda30bc06b1cf200747bb87450c2d1ca603587290f6b17cc1d8cfad0e8a0ec23b7d28f055a1cfe1f181028e5301ac00e882e8cbf209432f46e18c1619bc19646c58dc241e2356d15f0bd64692346cfad0bd63f2232fc06b0cbe20c473c465f8cde05f4035801d1f5a17cc7bb463f803236ba07cc13901f10bce0d582f28c6f087c6d486338bd236b22dbc2af0a4a22ea09cc4c911e604e219bca110b6d03e605e84c927aa4a3c09c829b274216ac19b80f88b7b2d242d045b79f6a17a47d845b18bde44122d0d1150bd244420d5c6690355162e3d185b68acb2a2c778405180a248741c4863706e906ae141829b03551566394889e85231cfc4094139a51e1f3c05e84c90536) (q (ReplayFast.packedGroup 6 0x11ae1a283350c5e1fd400d8d6f0eba35e203dc07b25b9106e00f846a80f701ec19543d99ef60a8c857407b80f6102c218841b090618bc0088a85068a00843fa801b1a6e115c34f8ba107b2353a241c431081601ec542847d0fea07ac156921b11b609a43ea87d9029e219400d88931af2070439a82010dd6183c316441b950a122c20d837323f609940b181f908fa07ac97282ab13ce052c00d8d2288fb006c67d446b8036343203dc07b0657006c6b9407b8bd24b7a029c011079e09c4029807b065647ec28784ff0851118e2ea839108b31b6c2b141158302045402e8459080e135222cc18100ce023498380f688af09ec0a74431803635a220dc0bf0a920bc220bc5070a15105600d8d78875f101c1d7440b8036359a1fac01b004234da1ecc4a903531cd40254131890610c2085cd13003a1402032c065073900a61ec830d026200a400b816b072a4fa42f885ed00561a74186828124fe1c2c2d183e3093a05ac76483fd04a200443fc84ed0712006458b850d07ea06a4948810b167605841fbc16f057506a66fe8fdf03ca06a21fad1071f2e0af40c0863487b30c340988029002e0a04008927f0e16168c1f1849d02d60e541fa93e90be20f6401543f58d3a05aa1ecc7f909da0e247ac8e5b07fa0af458b835d0a1a006409681811dbd0ec60f292e887531e842894029875217b42f8825102620c340b58395008200641d8899100560e24276927f0e162e7c24e83e3162e14340e7826307b2195c4af8dfb1092079420a898900522b221ecc0171d8d0ec62f685f1061a05ac1ca927f0e160a049f4849d07c600440158b170a1a073c87f43a98be20e541868281002249fc38583e3093a05ac9f4802b162e17b428681cf1ea104c618685ed026205ac34e8dd282630c340b58395071249fc14093e9093a004401583a9026211521d4c5f10bda14346e781cf8ff213b41a387370b7e07440e7819f028a051c1d1d1d306261c22186c5f306190de659d81810c7a0b4a19cc735055e4acc62f893c861b0c3419c85ed002e103c756433f802e3a2219cc5ed22e21e8c186816b068e0ce403b833f06f20e847988251002e3ad400c811b0cb22bec05d8abd030201742ae849d099e09a412087e90fde2b748f986a708aa1b1c2868cf30c0a00521d0c2ad05e50de686c80171d1210ac1a1c65915f602ec0c0805d0aba12741348832867f05ac1ca8041005607fc13290b1054a26445a9873521b10ce62f690d102d617b47958395132200ac1a38339002a005c4188abd003224e219cc251132217b400b88310672090400c87e90fde24e42058add23e619640c0805d093a133c22a86a70a1a1b1c679860486732644134826d037e24e420581d1030215720c7c0371676063a186c5ed1b510bce28f8735263a317c36b42eda41a4282169c54f0aee04f20edc2d30d2905ae176804102d641646b8830d03b613b41408001002e006473d8f7903022bec4af81190aba42a410082692651046608c81bc85db24ec0edc041053e05ae17982ed061a05ac19c41a98e160f8c93f85a307121cdc15e81c306ba06a41d987ba82d717b402082810e161cdc7a5801107c6070c128816b03521f2c3e491db0032005c3eb839f1f9a3b144aa81da867301043e0433380323e32192d1db23a10c360be830d008241641ca802b0556010485082810e1600441f18e1102d60efc8ee430d872a00ac0be82ed09da010417985ed002e3b143d8816b110a09447a542f3808221fa176c0410ee50a7e2e5907a853725045e180410cca0c3436a89df0d7e33cc12e82e31baa0b24277857102890a0e1df9322847b127458341e988ee3bf20e2c5390e1d061e01b804116b64a0c04981871d71066615783f482fb01040be8041145905f63de907a814b23342944051944626447b7404180a21324020824f033202943a08050814b07a4052817d0bde17cc84d417d814a014406983b120f1029605280510e8a06645af83950332010402884c90cb24a0c033802b07c61d140e285ef0be605f423190b6814b066405241e9838a014405e84c9008219a411e846907ba46e40c0802683330144264804125061964650808f0d2d0296020805109920de405e8199072a02943a286590ab20e54020805109924a3c033802b07c61d140e2837903d212e4231858483d3071402880bd0332435c2319182838b0714028c0510082131c336837903d20d1c127822b8c1a179a0f4c05100820664263837913a60144263804127aa1b2c4b28343053d06ae7d680191b49065e29282b11081064600c8f6e831700647e5417782c205120b8c0191f7104e6104822b0379040e42a906881f317ac83c40a582ee0644020407795ea16a49414051808201dc028829b07fa02940bb8138814b103c02040778082103c05280771f4600646cd4077814a01dc7c88fb302e2045c07c8fdd055a040a0b8cf670556040e52c8c9080ef02940818077022e03e40b885b1003237641568a590be635d203bc1710506065c0c581e900ee06aa141c0191b11040e0c580a502e2040c0cbc0191bad040e08188b1032e06aa0f4c0191b8106ae0d585f3003235d20d5c1cd14b22a8c373419780ee1ab20b8c0191b5501de03b8a4e814b01043118171014a064614d83fd02731c2c09c81030115062e365818b0081063e13e8185028d043e1568a588207) (ReplayFast.packedGroup 6 0x4f044c28839086a3a0a135c26b0193359c69180c91a190a7e00b8e5084d7005c43d808b1cb901460ca80cd04d60144835829f20d21a740b9429fa0d63f8c2918d69080a414493a9283093a4c74839801918363dc2028c195053e014415bc16b2129014613580cd053e11cc0ca802b20260a9413284a100a2190483c405193220144829429f88e60a7c0ca847304d6033415b82af0a46101401c824f093a2c0407f88390f4e1f5c093931f03b912fe8fb9217137911ce0ca847302d6089c84a4473819a09ac0ca8227202611ca250c02b055e261403b8b530e6a42744c8906088e700ac2398eed13223bd2239c02b055e286493f93e9093a426c98e84cd213911c682b8e0f03d6425a135d075215203347fa819520c6264484f84050e160f7a064c523152208143ed87d909a247cc8f084530192144a0cac4b51ada305c25a87e7096a419c7799089019a3f9c6b684a1096a4154849908711d611cc238846f1432423c039852318da18341ee8071002200c4848925f11ea4acc00c83b304d60f9c0ca88c6894312d47799093211203347f3852307ba12d48338ef3212642240668fe71432423c29182af0f6247ec060846f08ae2c148488839086b22444de43dda0aa38344888678878f00647b843a1803210d20f4c0191551076e00a83c7097d05f62ce854e82230ab40ed40cd894204440668adf02d605f41b2864b0a3e12fc15688eb0b9214ba0bec16b0d3a0d92066c4a1022215c4066906b1dde41d46b4906508ee31f400c83e31ee2306c1a19072819b15c401b84a102220e5408b817d03d23bb48318d6720a60b5428f83c708ee4f0400a85eb107220d401f88910f1a08f47b78101019a215c075905f0dd22dc4399829b20c107a60be839507ba0e84475846f10e2119c0f4908287bb42146bd80cf0ace08f601b8347030213cc57d86590a1a0f742a785770aba019c09e8269047915c625081110ae241ac34e90748ae31284088816b0ae21a748314571822212840b58395099e1a746bd856780323e0a267c3fd006e02ec3d881810232047438e8201081a1574134827b16c20a84169c2d3031d128608884b51de6419c82a84b52112424c4758479211e35b440b84b521260ab4844851f0b9239dc22b909103b7128431d87dc8223076c088809c81170e14045870a813b027473c41118222126625f85eb093112fe3a68e74822312d4110803b070a0e24276927f0e160b0c20080ab018613640a88235099a14dc1ae91e90221126673e80171ae502ae1c2808b8156126432c808a879700ec1a480bb001a0e149418375097e133c1ab89d502a10d9654d8e84844339dc00b8d6c83b7076c01b84b50442421c82b909520d23bd484f9079055a033c23b8d6f06ca3ddc3ba8101213a25945b7874f0796114424e86c304d2230c28c909a87973bd483484b5210e20d43c688570536426a1b2d09f20d2415c156834720f21e1c279909d0a1a26f490593c084430f7c110840525060dd40b9804306c90e1e2f5906486cb03fc2b282ad080a4a0c24e83750b7213e459985cb08ee11443ba883f0fe217bc2f58243215a2d1c8574043869200dc0c084f3050e14dc0214221896a1f9a0edc4b503b6421c82b9069213e13b46b782ad006e1ec400c8f7703021c7408c85d70ab9076e08b84b503b617840cd909306ca17840cd906720aa0ab41a287b11ada0f2c332909100323dd40c0871d022a17342e2822d096e143413489bd10a2494a0edc117096a076c05d8365080a06dc1104365967a2aa2110c385250602342da8eb883b700dc25a87b103b6159c1e5840506ea0d9411089d5070d0f2e833905508f60ab448892e883b712d42b387b103b614dc2a1838720ce41546b68911055a006443b8f7504d2115c25b41db8ace1ec41a280370796419c82a8d6d12220ab400c92e91eea091c48c896103b5159e3d890931af610141c28019023a3e0a1c3c405070a0dd41c38150879710141ba836504420eaa105c3cb041515661a580bd1671151e1e987308a5f11dc728452d8b8a168c2d5805c814b0fac05245298db2159a288c5cd0b8a153a283c523055e225a280c59b0a9e173426a44b1a43a118c33844679786119a16ad053029a416208fc4b1023d057e1a58b3902be0b52279cabd060a005226fc34b09bd0bb639a852505d9137e59d891905ba4a1415d44bd896212f2265c34b12f90b5601c834b0a920604096896105a90c160c080311676246416e805505760c14048415f869615240af9290816f19b426580b682bf206c0af83cd0bb612ec21444c980423e0a263c8af011e130e01d89570a9a04b225ec2ad023d12de0c092b9126512d603d801b0907321c6b5407b80f64b72205c31709ba169c09f4365973e023207dc66d04f6132c07d42ed85621b5a03dc43108160fd424182ed00f6106c1f5836500560fec00d8d79256635ec02f8d7286cb02f43d883eb06ca006c25a8257096e090c3f792a7065512de15082ad1676152c6bd44b5817a122c178879d269e14346bd8d7909430ab439a86d6890701ec1ec446b80423dda195c345045a173c404811c85db102c176807b06560f6402f8ea10402006c1fa82a31af10f6600d8d6e85db01ec306846b05da11ac914848306ca425c25e8a1b00421d7410083d88907120c26f83eb1436008410085e905463dfa241c6712439))))) (q (q (q (ReplayFast.packedGroup 6 0x84c04a80d6817302e40ca87b116de02c413884b504be051c21493790fc2146447c40b9816202e413582bf8d264232135c0b9096a02c413587b1128d09ae05880b9096a09ac42e80b907c217b47e990fd2382391c1368493243509ae13582be817310241098baf04a502c605880b90f6219f40eb41ef88de119a058c0b9016206540eb87b1056d02c605880b90f62075c0f785f3041716246d141ef8f62075c2f985ed01fe1ecc3d18fb1097a45da058c0b90f620d241388181060a076c2a184b706920c142a186230162082c0a881ef08b211fa0f7d3a9082d02c62a183a711a22d6c10481b9016207bc30085ff0a0a0d8205cc0b906710afe138801505ba0afa05cc0b904d60d6c2f681d686b736d400c8fbe817302e419cc271002a0afc31182dd84be12c215fc039057e101c2148235145d0afe01c808d046a0eb215bc5ed0be604560108fb0817309c400a80b903ae188c08a8b6f04be051c203937909ae14640c2c0210be217b47ea414784be00e4046874f028e0eac29b818484bf175436c83910ac506169f181510a320e3c4da414786ae14a411a41158172075c0a381150bda46dc87a8fcd226a12f48da414780720e9c0a38133830a023c39e41158172136c138801503f2075c1298201011a188c01c85f10bda045423182350756143429b8151071e0d742378453106e20d441f886515ba1e343f8885d0266021c22486530c5a0adc12f87351ea637447eb825112ed0ade120802104df094476c41338bda094c10780390126086c11d832f0bfa09f4363813304be09bc25486a284df374400c8fd684bf3f6413691c4826717b412081a704a22b6c2548f52822b373c00c8fd4817309ac01c8181028e14dc2a18271002a065425b827304ee097c08a821b07f20cc405c80910372487499f81330ce109ae01c8181028e0e9c38e825f832a04742ea811484a74814308423784b61a5204ac095046e06f20a3c147027e0b741fb423f828e497409f421b85761bea10cc0390132024c27383aa83d314042a785c500cd059e0c080371676059c09f41db8b86173426a805c83af188c02841cf9d06017c73e417b87fa05ea0c8c56309f609fa0bdd27f05861c2c27d92a482f3187c41c4175880a00e40db823e82e70e141ab89d505910326941808d1d71018629184be80a3018402084b500a2032207dc0bd01f5014625a8061008235b460b8061008212d4028908b20aa05cc843805f2122018402084b51ada05d405e881682eb018402084b504d635b20b9c2bf0c1617040bc406182e6018456f40c3843235aa030c06102e61262030c061018605cc028816b072a0e2493f870b27d212742d1825f07c600ac0ba8419162e17f417a850d0daa073a061c061032205cc02886c5150a030c0bd8d4f1a46359c68685831aed05ee00b8290818700ec45781db014e05ec061838d0ac506460b9806100a20e241ba809d070a022c4f182c3018609fa0b9c12f00c201440c8817320d6158401593e920d1064602880610ac204bc01582b70322415c9f480fe832301840288561056e04bc01589910d8a158415b8991055613b43d8870b07fa35bc1618471269221dc00c82691eee070404780f6825f04bc0b9806100a235a4276895f078d04be0308051025e120c07f8117074215942b086c5003206443c385b88323158415b819120fa3dec857847703021c7432c855d00ce09a424e85ef140a11448568247106e2a4c278419180be162a097c061025e359c27680510f6233ec2b08d6f07fa49fc38583e31ae60b0c02f81eb077e075c6bc412f80c2014409784ed12be0642097c06109da0144030812f00321ec41fe838924fe1c2c4af82c307c637c47bd84fb03d60efc13f81d796221ad45e3412f89da158400c895f1eed018625a804f9ada305c25a905520ce014403087e7096a41547f390672112014402780310f620044060812f210e23d4134908b00be42443868bd1093a0d6c36a86d904dd013e82a82ab1de63834845891111b622143ed82530ef6056c027908680c312d48448d6d03d241dc0a68061102e06560c0827b0a7a1c740eb4061896a42240f4909100c2065484340619de641dc23b814d006e0d242a6827112ae005440d80611eea0514150877483d3045c25a8d6d03d212d46b688170f6206041ee82b506721c3413d937704350ce625a87b10302130c19c43dd8302130c9d7832f07ba09ec0eb853c87bb12d419cd087053f42440cac05f2115054e2f4908a819b4b6484540c9819a41da028c051008212d4064907700a212d4066c0411681032625a80510082419c8498ef31ada415460b80c91fce033484381531c1a0a6440b41538a4a0ab40a591f709a21ea43d58823112a289c4b340cd84ca12d40209067212641541568d6d1de6033414c8011079e3dd45b2925f0202098c23d92ad132d03360208fe720aa0ab47798e0d122207e41ee814b110a14344f382531192054a064c0bf008241546b690672126032484380cd0a1a0654848826b81f6205a0cac111102d033602084df102d032605f804102be205a028c05115be01440ca80cd0192404c15b836500560a7c00b8d6f06720fc4144826a853f00ac73c833910f60a7c74140c980a2032452a429f930a3972135cd79130a34da064c051032a03341b287710a460abc064826b053e005c43d8e751cba) (ReplayFast.packedGroup 6 0x5f612882ad04861fac3eb930102f90bfe0588f3f010a0afc89382510be645643d88e3b1b76079400c88851f8e059c81942bfa1260a2e02890870a3e4e0c13481e9a0ce068e15692530fde1fac8ed839d0c3e422a058c08501620a2c01581a303d241648748f0921f642fc1e387ef23b6008406e8f8d27ae43da0f4c085034602c4145802b0d320a9431782bf27064f5c13482ff03d20c9476b80191a5d0c9629282b104ca11247cf810d1736365a0f4c1e909310bfe0108fd0857f1a6415f82ff1e823d3478d832501b90bfe17f84490036365a224c52505620f1c8e880210fd61eac8ed87d71122049c4b38c6f01021bba15fc5f12376008422b8fd0834702c4042828b00560afc1f484a1014b112424984d51e1a3c0405286650345135601084d10fde0f1c7c285f108ae4312268d1db23e623a44b344938a463c1c85e82af04a228648fa81ef21dd11262f88021220e115c7cb43e9896a418c828938327ae09a43188f6e857f0a2c058808500560fa415f938327ae09a422484d10906124c0108ece8927148c1f980211be61ec424944d18a46134478c88631da9134629183f3004222ac3d88df688931344241844889a300847e542bf810a02c414583e90056134426a8483057d06b60d682a2857f0afc99282010546217226ac4d51e3247442f891f31e8a07bc58244d58a460fcc26a8e230f621b8a26ac2510c2a11dc00d897489a3134424186c089a300842f88fcb08ae46ba1f4c02b096a4e0c9eb826907d211ac01084731ee10fa683a909f1f0612ac5e8428b85160fa4261c77320b10fa604280b1051600ac31783e9082a169426187b100362112261c52507e6006c68144bf87d60bb220ac01b1b950fa67a082ffa252216c128834d110a07944bf428b810a02c4145802b05fe0fa420a83f5270612f62548867107e1fc413484bd0c4210ea25ecf13059643221fac3f5082b006c6c643f5a6ea0fac00d8d8887d3006c6c142ff851602c425a8fe120c2418c9c184a904d21884828428b810a02c41fa841482471484134862309524dd40918867162a26ec1f183e9106e20e456e87d70d521a9c2f887330eaa0bfc27a828b0c9e1b4c083887d11120b144538b630e86085c095404b8a4212a49ba886707d620e43d387d7112217c42f684bd0562012c637812b0dda049439c81e303c215bc45244bd803637621fac02b07ea120c258c5ed00363662241d1d123b647cc4748b20857f0fac15f43f589060fd400d8dc487eb12a48e891f316020fd2241c01b1b2910560588085096a4e0c134802b082a0cca218c81f1139105620a84a917a210c2199d069213e4274254862081ef430c3ae90c6816303dc0588333090612869eb802112e5120e0ed83338666065407b8021003634e2199c0f7010a059c24183331b09120e01082d39f163e547cb875d1f2103de07b808505a64f5c24188068933468c89486f71c79124e203847308b5120e241938285a7076c07b42538bda3f220edc21303064e0c01b808502ce1cf4169825281ef076c07b880687ef38f40f4c7b110b5076e0ca8167830200dc04281db03d22cec0b3813f02ba0fda21ac02108b503de07b8085032a124c10084350931046e010811a886b217421a8406893306542384493832a0704241c269080e11c442e84738a3e494c55b87ef06da477a238c021082d11260108fa881ef02140be80f7089111660108fb88893080422444359436008421a444990ba101c0108417143610d61f5801b1a8d105e00d8d4082e305c46d844078042006c6a643f58036371a07bc77915f606041fa84b70e4e03da0bec7790382060c1fa82530c2620240be818e87eb00dc0c081db03d208fa058c62f096a0214058906320ae084c6b380191ede4f5c8308b2f07c6234412940b1896a021405842d38c26104418582d2816302c41f8d3d707e902c6218938304d202c42c584a907be2adc1ec40b18f621fd4156925310ee1fbc23891db0a3e2adc1b6839e810b09c404a808500a2145c1388095010a014405885ed07e2437c2f6833887e31ec433e4339921a0ce2042c271012a02141d084b4857f006c6cd4085810a09c404a84b502b317b40ac4085857e02c41388095096a17b42f9808522ee17cc2f687111e56444423f825108ce11bc30a408584e2025425a82bf01621ec41f884b50bda17c4042852300420fe41f98ed908ae3d421fcce4908ae37e21f9c1e50cf102162f6808520221e7c394814e87e317b400d8dd287c3006c6e843c784a2144a15fc271012a0f1c15f867d00a10f1e3d88271012a0afc02880b11222145c2f683399e6e437c71c902b232e052c19c42bf81620afc1388095096a1f041e38271012a251c25a43c784e2025425a83c70b150f768049119043a012a1e3c5f30bda40748bb85070f650afe05882710f62025425a82bf0bda0eb600d8dcc857f025425a82bf074317b400d8dc8857f025425a82bf0bda0e468228e4b22023d4c8e2835b8296079419cc52307e50afe04a84b50bda12a418282bf200243042839102860b381c71385071c990b762fc81bc857f12d40f2826503f21adc5718af515d2006c39a8dd284d73f0400c8db680a30144846425f8bda17cc0b6cda900323ec20a3c16d0c01035e2f680210173006c6a240b1816209c404a82bf04e2025425a80b10172251a04ac0390812)) (q (ReplayFast.packedGroup 6 0x287a0b3c2650056103c0b38175217a17cc9f490b882eb163c03b817518b625743b393e90d920ac46378b53040206f42fc8b4d0be6189c8894175a25a44c4899873505622d4a0b3c40f00ee099401585f3005204cc87690f1146643ca099c251110a079406591650f623902065c2ab0a4600b202cc059032a032c099813f9a4e00647674133819601640ca81330273349400c8ecc8267032c0428037081e01640ca8b6f12ca1d3c02b80c90266228414d8139003224a209ccedf1db60d3c47541338232133434e85f11eb1046669680191da9032e02c819501960464096cd7d00323e1208cc0cb010a015c01b840f00b206540868b6f12ca1d3c06485f304a203947c38d7f02020a6c13184970642266a072c0e5099a1a7416840e5899a213a065c08500b2065402b80c901960394142845a8223368400c8fa881cb038434e85f1099a4522070c5f1099a44ba065c085081e015c01b8059032a2dbc4b2874f019217cc12880cb01c20394156851f23ea11bc23c84671b5a00641a740e58be60a6c25c40e184a236947d69165055a090c3f7879512ee11e414d91608197103c065869d04a20ab412187ef23e617b41c48377093a4b3c3068071234d032e1fe89650b3205443d8825116de00dc065927f0e161de45e1849d07c604ec58b81610a1a051415092e903ca341c00c8dfc8197062c6e3405980ae0324042805901963c1c0148f00819701640428057006e032420780cb1e3e3c8478c8f231a4e1cd428f80191d9e0de415086d70be60f8c3858f148197021402b8059019200a47a388a11e921ec46f581e52436133c1368ed480b3021402b80c900b2032c85e90c90be61a7485c40cb806e17cc01490cd1b061ec400c8f8b0302046438e87370372157202cc08500ae0324207805900ea1b2437185f31b22445c889801906863e6203ac08507121ec401b808506ea103403a827f0b9a4e942a7835d026604b203ac37506ee0ff43d880370302083410d871d0662157411f833d084a0d7202cc08500ae03242f9802900b2369400c823d1f5901660648251010a00a4207805700b217b415682430fd22b741c48377093a46948d48945099e3f2202ccdc7099e062a02bc08504e200e4202824f06ea13e40658265120e01644c2896516de0b2409c8367031a05d429385dd252a0eac02a805700ea15d45e184670bea150202cc0850196032420780590f16093c24e80e11e3e3c8479181a91dc50386127849d080a1c2c2f98ee501623cc202cc405081e016438580fe80b3093c24e84050be6038402c83dd222d0166202837504e21ec41ac835700b217b4286901122860fcc71340e1893a17cc38585ed203a02c48bb40cb810a010c127840506ea00e4138817312ca10141ba824f09f200541c583608193021420781d720ba41bc06490991aea264401580191efa133c11e40c9881e41bc85a905d04e200e4202824f21560dd424e80b11fde010c0b992c681632c04310883904d21f5c55681c08087093c202837509f200e413881871976010c064873d09b201540438543027d010e2028375049e0f2c02140858162059c05880850516032c8738f0521b642ec28f85f321961ec470c80e1005619fc1e388b923ed038605880cb022206547c480db80323602065c085016204441458699019600ac1528b7304ca19fc06d80e11e7e3c5c6048c0523a22f443d591db23e60494093896713b64a242b685970842138c2178a2301c61bdc49640e181c2449c1288689110a11dc0f291590f6238ea06dd18b1e6600b488d40cb810a02c4088828b032a032c9c1826902fa036c9c182690c461a6403982ff100a0c9428f8251055a03ac1658ab725d21fac25381e1112203c437740cb8196036e76980191a55032e06581c1037e08040e180db09260394224844f0f621bd4075c251055a4b9c47740e587de074c07587db04a247cc7cd80e526f5124e0df81c303820804893825101d638ec3d885f322b103ae0f28b3703a5036e2f8814f2311032e08b826902fa0bfc1f78449089e1ec42f9851f2216454c12885ed055a0b2c55b88eb0fde1fac06d84790f2a224406580eb0dd9113e00c8cfe88933e6c7e08df511d61ec423b8faa87df1bdc19ccf9b064b00646c942ff9f8e0afe00c8dba82fb462c88d86f702f90a2e849828b20a90446058811102cf3cd4844918f21ba447412882ad25d2079471b87b1089d0446058811121ce021486d851f1e0a415485d825102ce00ac33f83c70c2a1fbc23b87ab219647dc3d88e1882cf04440588d8102ce00647c4425d85624dec61b8c39247a20e430f83e302d20264018833883b717b48cb4111816202140ed802b02224e0c13482bf0cfe097478b8f3311ea21dc01881e51bd1097605881db0cfe0994042802b16e60a940888213057e0bfc1f9802d1c42446c01887b12216256c23b83e3255248fa0edc1db022105f671a87b11059044604280b1057e0bfc0be8f391e7a3c5c6048c051e6623ac39a82ad0a3e107c36b893d0dde17c476983ef07ce17cc24f8895022249243d5802b0ad204920bec2ff010a02c415f817d00560a945b982650cfe03861f9802d1c421ec437a402d80e609442f691d114320f1c59187ab23e61fac14a825d05ca0494093845511222d4401680e10dde226458e817e82fb021405882bf05fe05f46c9816712d5) (q (ReplayFast.packedGroup 6 0xfd409f40cb809604cc034812d008600ac05d80cb00423e1447f82d30be23e4c042814f08de09a494491eb0595032e01089ee809704cc034812d0352045c13280cb022e010c060813900e613443ed812b18de079c10082a30096450209cc043022e0304158852300d204e42f88457225d032e02181e308de0b1c8e891f3160212a424e852300860ac43d5812702d2120c08b82a50182032c7a38a0b13061c320d4c13300d204b402181a900422484434875d00560fac2f889f9017631f40f78fa4835300840348043035202ec01541a9855a094c0be85ed10d505f628f825104861fbc8ed91f30f060e7a099c069025a010c00380730266466c89390e719ae462c09b8b750556474447a87ab23b647cc093812516421154229859305f215a41f3814381c6138c1594137857e2a0a099c2fb00d204b40218133022e05f409b913311a60fac41393750ece452c0108fa9054608042f686b703b904de2f68483235504ce01580bb080d04b6034804301024e0c1348137025a419c82a90870a3e068a096c04300d202049c18269026e050c096905107d2315c310412d822e49d40348523270609a40218a0b025a10c4099907282874e0c134802b01761f1401580bb0b7600842398908826f001c83a909f20c6424c47a802113d904560108f9080eb00847e9406980d201d407f4089829a02ec10d407580d201d409b804309d647ea034c1370086050c03480890f66053429a8097029a17b480e91710a0e078c8ba846f0be202148b9409f8042245a044c14d0a6a17b405d814d022901a60a18075026e010c04b91fb08de027c03480890cfe402c88f8b0503ce4912044c5ed20221adc89e8523112e00848a08fa10be209ec0a7913e80d3099c8fd84ff079e000c00383af03b647a424a806f00d2173c29b823306c207dc044858c813f010c03a91fb08de050c09b81e30352027c37c81db875e099c8fd84ff000e123c15e842909d20a1a0d4d1fb08de078c0d482ad0be200842f681da83c729448e841db84ce47ec27f846f208621ac2478251085247d4286850e83530ebc05d826723f617c401085ed1faa0e3c15e4143826e010c0a68533026e1b0409b81db008601d48fd846f012e04dc0a18021035217c42f68fd908ae470a0d4c5ed208e471411191d0828702ec069c0210bda3f6203ac13701a610ec09b80d3100604dc021809701a6081c03a81a9008604dc069814283531cac2f690010a0e4402069c1a900ea04dc06985790bda40441ad8f1c81a7010c0d48075026e025c0f182270de2034c2f68e071bf2148c46a91d081a7034c2f885ed07f1089e37b82270be209a42f6801b029e373a0f1c1e30de208f42f683050721078e15683b104a2238c15683b104a223842f68eeb0a0e0e420d4c075026e1b040d481e50bda3d5435d904680eb04dc03a81e30086050e2f885ed0286021487f42078bda440a03ac1e300ea010c09b8097040e1bc401080bb0bda37e2103c0bb022e081c2fd82278dee17c413485ed029e464a103c021118a07b615683b10bda09ba0f1c043026e025c003807503c6081c0f6421b80423e1a0f6c0bb09b61d7c3cc872b01761cd40f681f912223e242568afc83db1cd40fc811709522bf40f6802114ed081e0218007012e078c03a813703f2086c11e87610176136c1038735044d08f62f68e46844f2bf40f386e5082637e210dc21b129a008408b85ed14e5086e0f280bb09b6081c57e8735043600842579120843702ec2444207822e12a4256897083c716a465d874a838700847cb4075808604dc05d8074835317b472641378086020404bc2132706025c2048609252a04dc9b5855a831b42fc0b590e8831744dc06e912882fb451c24191ac82eb0ab44a9417388de02120b3c2b10a4601cc8e888bb10ee1bdc3d591f305fa078c0f08125160a081c2b487e2827f436c876850721e104e688d9131112e44b202bc13900ee2d4c09f899120e6015c837413fa13a1cd484c4139a0ea264484f41338952219c61b817917a241b2096c333210d046604a8270822312d4844410d852e3e62072d119222e1d7488640e18426035606a8181018903560e0873d06160312064c085062e1462062c0370c22024447681bc810b2dbc3bc8bc309de04ea040c4b500a101d62f68059a32e00847ec40578a4a0ac439a82ed0fba0f8c314820106ea0b745b44043810a103c02b805903ae1694042840f00ae01640eb877303ae010c042805700ea02043d8885b02d61eba040c02b010205ac89d8e250da20fca040d1a3225238f41588251076101d611387c08087015c02185a51ded010e02b84c300ae0214021816b00ea06547cf80191b2d01d60218395010a015c0b5906b00ea1eba021c057010a103c02180598f2e428a021c05703ae010c8d1912904a20ab41d883f68087075c042803724b6015c202824f00860dd40b987c080af0324042805700b200ac1528167130a020409f813913220462040cb6f12ca26140c6810d04ca00ac20780e5025a163c5b789650e9e1a640708111056225745a989ab15021eb43b380d5024a31bc04080c518f9038607086e281cb00ac2f982510266039486683a921b104ce2f9826500562644099416780b2099402b82a5010a00ac064840f00ee059c0ba8f011e3e3c8478c8f2305820bca0bac0291e0e3d1c7a18f490556) (ReplayFast.packedGroup 6 0x120c065c5ed0183006c6df40b18ef2010c032802d006e032c10780b104d206fc0e8819f0276033c3d8815d01820512067c779005a06fc0e8819f01b2151425b80cf01ce0c7a067c0e508e102c6016804300ca032c10080cf16c20a8407287a301da12a4058850d1676008476c859f1271039e3d180b10a1a2cec15b40e5805a1ec406c850d01ca17b41f040e581da12a458b83eb0759036601b814507464a4a067c04300ca0c7c016804300ca032c3d884330402033c286832b08e1033e25484550bda20e471f87d703a5032e3bc81c1030603540cf87b1031e0306286831f0f4602c62548b1707d6251a03dc21300f5019603284b5005a416c2f4905f014b20ec07f4065896a084c01686071802010c3bc80a500ca02c42f280c116de4f5c08287470bee1af4260861909ee0aa423f40c1805a010c25a8065012902be1098183042202ba058c557012901961098779270609a40028557016201941098183033e01ec47d40b181aa0196032802a814b084c9c18269068a1ec42ab80d50056019404ac01b1ade2e843e68d7280cb000447a83d8808700b4021806480f706049024065950a11fa021c271012a010c016815b00af17c42f69193009f006c6e7404380f6013c846402d808600b403280570f8241ac067907a80cb010c2768057805a010c02b8065223a030400d87b880cb010c016805700ca00ac05280cb270609a405890fb21d2027e157809f048902c6021802d00ae019401580a501964e0c13480b123a228248ed9383018203bc27083e312ce467a058c02d0161032e06590bf227644740c588270ece04ac0f391348197032c78490fb21ba43dc87483c710f20372065c007055602c48e887ab23b6032c8c28f3516e6259c0fe80ea819747448ed85ed233e03743cb40b1882a463a052c02d008642a4088906b20b242549c1826924a6027e2db87ef02d2476c15c84e080cb00b4021809700b704441d0851680af010c01680bb00ae3ef400c8db280af02ec403404b803234a2016c04b005a103c021805b00ca015a034c1d720fd015e0a690b100560a940ff826500ae283c215802b021a26440d54057829a01dc5a9805700d20224186868722bd022610e911680af015c16a40658086016c016824f093a012c0a6806501121ecc07f80b10e0102260a6853280cb053483282d5210a02c47f2405b809600b42078043029a045c02d8065013e053405d8117011205c4215814d055a16bc7938fad1b4a094412187ef0f2a25dc237847908ce4582044c14d0112027e14b891681130c340d54069a2ca0c3488c4065825e41fa02dc043005a016c4b2840506ea093c27c80071976029c3bc8bc305920d8409d853703f208640b083ab026a0c042bf84670be9016e021802d009610141ba824f09f2001c65d819b0bc202ec39e818709b2021c22285c30a861fdc1d5805b02820aec16c82df0d2a11fa025c02d09da010a016c069008605340038073009604b40169159219632c488580d9229a147c032802b23a223d40f187ab23b647cc0938125073a0e7c433859305f215a4210814280cb053405d820a805b010c0a6802d219a42e486c808903fe05f4781402d80860534032811723920a9413281ff013e188c109938318022c2c134802d221a045c0a680c11416084407380f30246445a016c48322ca00b40b3409f829a027c8869113223220841f581ad01c9027e0a6848322ca00b47934065808605340329383005602ec04f826908ca11cc22c40658086053404f8043029a019405282ad02fa3b9401088fc814b053481280bb023501960a685d922ca457c05d82ad1e4e3eb42f882510956047c8b0824322c61fbc8f9817308a1012e034804300964e0c13480a500ca436c85d90e70a3e04e432485b7048a05a43f784e123b6226a032c069014a012c9c18269025a010c0038065022e2dd415280cb11ea0ce49c18269000e23d489381170cfe0994109800327ae03bc78b825d224a13841f985f107c60b342088e2122461b5c15e83d50d360b1c4738b4e8197462c07b911a80cb0d04065938304d204dc156851f10ee069c03240a5809604b403480a501e2006c6be40f1808603c49c18269000604cc2918621055e12a425582450fde476c8f9845308de497c1d989db1f164f5c8784133a706010c8798117141612f488440f18056008405d8972814b012c9c1812d00d2010c0528117054a0994078859102660ac409f811718024e0c10980c11416084407980e70246236209fc0c1141603cc89884a9169504ce08b82a518024e0c10980432266045c0608a0b042203cc0738123229503c69c182690c4601cc15582450fd61f5c44881330a4618840958c6f0dde12a425181e101e104ce9c18269000e23d450491aa814b00ac05d885d270609a420384730bda00847e4404b825a01a402181330096029486d90bb0a3e04e4157806504a23c1209cc0db145502960258133025a029408b8265008601a45ba8117054a03dc890911b000e030409c85f108ae448a09cc2b1224a1cd43ee82ed16a608041f1838281ef000c0f191d108de476c92f83b313b60d02052c04b026601a40968043014a032e1928a78814b0ab41a0851f12e22eac032825108f63cf4306807080cb000c12191f50fde11bc8ed8064809704cc09680690096032c05290bd01ee135478040a5814a)))) (q (q (ReplayFast.packedGroup 6 0x23ec1f1850d0542220a065c4b5019903260218031072a002c01589a7069619a42f3860d270609a412287eb11221fbc8ed80c920c6416c29289db0c361bb2064d38304d20e54005802b048a1fbc02088770192424c29281e88193476c1ca802b01921ec41ef89db003618746b940c988fa006c0f58d728063010c1ca800b069619a42f3860d0426060c9c18779006e338c06a807b11f608fc18e83030c2604ec00580310cd2060426f815d0182198416c88de8183060409e404f86963abc3ce854b0302132c26284bb12d21c6a021c043009e17c4911404f812e002c02085f1096a054a021c043009e426c2f691a6809f002c020809701821be40058097008203042f6804e818312d484740438182010c542800b0082032c1a040c180862a140058041210e02e698184b4814b14742014043814a010c04b800b008217b48c38043014a025c06540a58086025c9c1826920d2425c84f905701f20ab40058041210e425c12287eb0fae236c707829908d5025e04b811880d30f1c1578cfd1205010e02185f3008601a40058669069608aa034c00b00b6019602085ed0cfa006c6d4405b869619a42f380390916118c8fd83730852016c1d582190cee169c11a405b874a10f42164043801600b602080808017016c2f98043001600b4032899d02d901962f6805b8016103c03285eb0016010c2078068805b002c02d8043005a0c343d9402d80b6010c016800b0ac20c7a02dc00b081e016c032c1d72155016e02180ff005a002c2b080430d8a017c2c580438016010c02d806502d60d7a032c043005a002c032805a812b04040fc898880cb158441e4043801613b400583fd005a016c02189650b3205445b785610ef21fe42668787178604ec032802b27d21cec037c5ed00323f22032c539033e05da021c00b081e1ec41fe877907121c2c161817b2576180414e80430372023c2ae405b801613b402d8201005a002c2b0840f0f621c2c0eb83e32156426482e82831c25016e00584ed0016103c0de855f0f62010e1fe81bd2502070493f91ef0ff21ad404880d5076d002e021806500b6002c0168a97108d002e016800b0aae025c82c80e12129016e02d8065808600b4032806f152e025463c9050812b002c2ab8a97012e249406c906880df010c0168065152e01bc04a848120a9025604b8a970016155c9c182690df2001c843908f11ea2aa4779852b17cd01be016938304d201bc54b800b0aae23c482f906109522f9c776406f805a01bc9c18269012e025401584830181025654b80c880df00b40058557012e000c04a406580ca029488f85ed00dd0296052806580ca02e40ac8802819f2a143a440b9896a4152032c0430102019405c867d0bda033c8e891db23e6461c0018362819f17b463d8a6a819302ec0c240b980ca010c04080cf0bda008401580bb01710196032802d01022a1437c4065805a020454285ed0be2013a021c06501ae010c835802d0f5e20ec1cc404381ae019402190590b664164016883b0791010e06480d7005a019402180fd0f81010e06480d700ca010c2f9802d01c6039c8b680ed22cd039e9c18269005a1ec441d807100560aac43b81e50f35038e016915b1076212a064c0d7005a019402180e301fa032423f40e3a12a00b4070d0a701da428206bc0650222145c03283a1022101c63d880e080cb0194021802d00e2035c21f80e3124a41b406c866b10de0e1a071c83b01921ecc06cd06d0f9a41ca064c6670c0e30049c1821316de4f5c0828747020e0324392870481af035c834407180ca01bc0388924816317ac885407180ca01bc021810300e200ac2fd815901621ec43d940b18dca250c29083eb00424dd492b85ed1f420804151914080e30194037802d0086040c05890bb223e1f3489280710de902c603280a5896201be25a906680cb0194021806f005a00ac05880a501b2200c06c8521055647445e887ab23b6127409381690a7a038c073915114463efa073ca09126e2372071c2ab0f622444442887704a2038c76940d98a42415484582ab17a2210424e8e0d0f621fb483b853d077205a446340b1814a02bc05884fd0a4201cc15591d101ce28c43d591db23e6288c09281270d0a24dc4338453278215a42c983b51996138c159831510bd02c605787b11222200c057888504a20362037c065008600b401b80b104264e0c6008607030603bc3358b6f27ae04143a38239020e067c43785570cba07143878707000a0f5c06482eb05d20b94037847b1222233a077c0ef015e19f441d86f881b3036478240ef81ae421a058c065005a02c407786f9019903be028867d00e300dc0ca807116de1de45e186d50276067c32182e3028a1bfc06440b18086019401680a5015e200c016804300ca029405780b10cf9039e8a8805f22ad02c605787b11222035410081d90fa61f643e391e10162036679b805f1e7902c61289225059502be14f9054814b0d0484340158ef200dc0c08afb041a067c09d813d02ba0052032c065008600b405882131802181c052866b27ae04143a38651243a155c2fb84110782186427b808508fd0296057802b01ae120c05288f08183282406040af81ae17cc01080e10f6202bc49c80fe81af17c42f6831f1076469a058c06502b2010c03280b101b2065406b40e58bda02e2058c04300ca02c406cc02b019f) (ReplayFast.packedGroup 6 0x371c0148787003a353203cc69d1a5901c602f804300e217cc03d82ad006a01e413481c1040207743ec801723c2242c699407b806a45f4385806f0be2055c8e34079855a21dc0f380171b9901c62f98071055a28dc3ec91e10faa21940538205006a090c122801723c609241268269038206fc3978e29016a074458d82ef02de0c4403c807b1b5a1b54332842280f7133412b407980de36bc39a85ed0c5a05944a4407180e217b48bb8075899a01ea038c33b00df029c01a80410712022c3b4827f0cc63b2a02fc04300be01bc2f980711d2a3a2434e8e8c80e301040b58ebc80df17cc272803500820e141c4927f0116158c27d827f099a246a034c69900dd017e034805e80df042c3c38dae80d30104021806924fe1c2c24e83e3031a01bc0148b29099a0b42037c0171b0501a60208035070a0e2493f870b0116158c20084fb09b21334478404380d2010c56f406980861db402185ed00ab005c6cc40438086088402180550ad5018e1dd915080ab010c2f68053802e36d2028c0171b49010e021805500a2018c1aa8e7900a613340e740539cf20d1c0298557039d018e4188843099a00a4415405180aa0144542829080ab015403180690cce075c986847480d3005c061406380aa017e2f685f30211016e305854d12ae00ec651814480b3005c6de40558086014402a8059002e35bc6b9834700be1f0a02cc0170c0e01643f2802880b320ec43a405580aa005c0eb8d7480ab005c02984cd005220a2029c04124fe1c2c17a8d1c8087010c6be80171d0d010e3258043100603fc020834724fe1c2c2d180531d1a00a4266855705ea1062029c5ed21d600a400b878705ad010e02180cf00a30e1401a80410c1648741c4927f0e1602ac3358190809f005c6d14047802e34fa021ca85090100c600e80191a29005600a80430016001c02380310869010e0058007008e00c42dd85ed0be2015489f40318062001c00588ad096a0084005804701c900c60058015008602fc05e804f2706025c134802b01a600c44268a0900de36fa027c00b008602fc028802b00a6013c00a80bd00420abc7668f8b121602643f740538016010c02780bd0385014602780ff009e014400a404f800e010c027800b0cda1834281404f8016010c05e8015056e02f4029804f004217b40f68df8808f02dc2ac80468087010c00a800b000e00841ca804701c9015624580848087008402140518016016c478404f80b601ea021c015000e002c0218417008f0fec05b8ce28087002c13880b701c900c69c18269013d005625a83f1000f002c0038015260600c405e800b0082014440285ed18f500c60058007002a4c0c25a8043017a00c412f84b48063002c98180bd000614741ca85f1006217b42f888b516ca122c1e981a1093a1d9403a4031916a01045b2848b0f02498426e819d00c50056021800b0082005401890bb224a001c02f911e8063002c00a8007096202e200ac015000e010c02380310016010440140318086002c0038015008e01044a68043000e0054023800b00be00c4020867c8063010c0038015008e0e540058031005647443d582ab0f62010437c804105e23cdc5538e388063011c00580411d5e1e746718031009e122c33e40478016010405740158016001c9818043072a002c0038015005612d400d85f30bda17c46d48dcf1b0e1ec417891d105563414698850d08b9005600580411d5e1e746718031009e122c00a403189ee00dc26e840b0b4e168c04980550119001e0058031000e01042258047064a25ba023c00b006202f4003885c8063001c00580410062419c02085fa8063011c02c803104ca1de40038043072a002c2f6807d0f66249435b87b105e201e431286e51c4e07e42a885dd110100c6018804680b3001c021839520da41d482885eb20ca1ec40388e09005649d42928840808f12d4258800780b2010c1ca800b018a02fc01580bd0082001c87290e70cfe3e24292828904da22ec20f83e302d21cd427090e0800f016402183950016031405f802b017a000c0038047089601a4109938318021cf418584e101220ffc20888ed014a03fa034c1c301321fbc03483c71e2102668ed80dd0229016602183950016031405f802b008e02f4003804123a2476c04c821327061cf4134830b141213841f1896700b102668e891db0f560aac02080c904d60bfc2928967024e0f8c0b4809904021f740758f3c8193008400d84071a8e12fc6a540c581920314023807d80860e54005804101fe01f447840c98192010c0628047072a002c020867d0df201f63d8807106a201e472c82f1071e01f421340c9808603149c18269008e0e54064802b0556282443b81e50be6006c6d487b11a090326062803180e200c423f40c580860e54005860d008e0e5c4788043072a002c30680470696179c334807b008e0ab42f6881d0be211fc3d883b11c9101ee2f885ed2385011e02183950016010402380bf017a075c0158de704264e0c39e8269061613841f189a7048a1fbc8ed89670992424a023c043072a002c02080c901964e0c134807b0056269c12287eb1122011c831905b20be14943c24047848a1fac44887ef23b61eac9588877042e48a423f852512ce1bb44ed834d03d204941f2804680f7002c02080430192032c9c182690426060c3bc803719c601ec04c80c5047e)) (q (ReplayFast.packedGroup 6 0x1b6c26e40c1837607340638041090a03049c8868b26fa06d40d8827d001e48d2037c1cd087201bc27f89868057053496d802a829f446488881971c3d053602080428207007c02f402b802200ac0638041270600540038269115a040c2f9910b22a2282486541038082419c84390550206424a0a2c5f10be63f0c0638faa8287010437c80c70cf905069b48c4f0bfd04fe13982770275035e06b8068827b110c3314139839a1c3203dc0d7039a051c627807b258904de2ea86dc81af035c9c88c4f26d100361a280130019000e001928a826b000c2964033800600ca099c0030df9028600180a080b7000c02d406f800601ba098c003047d04be0018720825b000c263412b80061b32092c00309190176001805c8247000c220412180061572013c003004d00260018008823f000c946411d80063a8a08dc003246504660018bb4822f000c138411580061c72089c0030d9d04460018202821b000c429410b800611a2084c00308d9041e001813c801b000c00640fd8006051206bc1cb01ad038e7f885fe81c32d6c08e844506e9037e01b80de80f300dc03c40dd81c6038205fc03d038d020600187b080e71df41ce40659b16031c6bf400380e603f402b80210082000c032836f20cd019605f804100ca134c04080111fce4c0c06e93832126421c13481038a4a068a032c04100060dbc82a40578be6040c03280c70082015a05ec01f00b101ce03980bd01f901ce03980fd0896134c2f68105802a008a039c0fd0082000c1b78104808701cc0214105802a3efa081c1a5001504062f9802281ff3e7c0208f9a81fb134c00540f988de215a039c073003e00c402340f783920c8a046c041030e02341ba9283088a25e2079c1cd27720e042ff40f1839a4ee41bf85fe81df004c06389c7039a3ff49bf82e10fbe09842a3866301af4e442ff40c78452122c2338006816708a400340a388ee22f203dc5d50dba4da2036c011039a03ec0de8afb26fa02d4248814680d3072c14a81b080bf010402f80691d31017e036804100be39aa036c03d008232849be820104d201b400e82af048a1fac3eb8c6f00b101b675d82af16c23a2a01ec011104a010402180fb007a03bc00d88b2807b02f4337834b002602cc004800d090e028c2e3803d06360f4c8cc844500da07cc03d80bd0cde004c004848701460f4c8cc8ffd07360c64089407b84c20c9c430406d80262cd49c3933b00d900f605e866f0026002424380a30b8e02cc981803d0a96031c59a807b270e47940a0826106260b9438440c7a46e035c1708751018e1c22077c04107d9016602c8e8a808700c40218e6481d70cd4183843881bb025c008403380660892051c0bd014612ec06e40e784520042072c401123d038e6778211027609cc108867b037d038600893d7000d037e4689393240d026600791e70cb6026206ec66f026211a206cc00f06dd035e5fa92f5166903560bc841c805300a474b40d38bd64532064c2590191033e3c4901680c70efc03140cd803632a204cc00f0131032e6df85eb1b4903260ea81b0813b08b42e680668137026c04e40c7966a08c47fe40c584964562061c5eb1ab903062ff86030cba0e4a05dc5e922a902e601b82b505ce01e2059c0130bbd02be2f5872281571aac06340a583be091c0d840a18776394c2528352813f20441a9409da30217a48bb409b8bde048204cc1f1036502460458a7d22a9022e2f785e922a102262ff8c4f0c05021681785e9205501f62f4912280f7004c326407981760302018c021006101de05d815e802b00540084007800e0042005c00b002101d63058b6c80473de40208f748023008c20d801080e3006c68b406f8daa19a434784ef0e5901a600d8d1080bf006c68540598036343a024c349161d010e00d8d088047004400f801b0bda345a00ec01f0036347a008c01d0022088200ec01115be004400e816b0046010c3ed87ef0b5a192a021c51f23b647cc3bb839e8047010c0088364803b004400e8035013900760eb8e7f002e35d2008c0110ad617b402980118086004400e8ea500463a6c0208e9d0be61a7474b402380be200200ec5f30022007402180410046005c6cb4023802e36840248d90803b007402180110be6008c01a80a70166016402f8e1f222604340f2809b040a1e1c03b8089126a24c405a93d080bf00d4385806f02ae249202cc0351b22022c4c6401d80223a1c00e801100820d7a00ec5f30039008e49d8028803b008c00e80110052004400b80498d3a3652014c0171b210076008886d006a022c00e8f848047004402180171b410046020805f00b201a4008816b1d7a008c0db8872804701040b58ebd006a029c6f080b30045004602f805900d20124008893b0be63aa4689802900321e1c73140118be60ab4008801900e20ec412880751d52398c3c3802880eb1a7472a40719bbe1a746ee404980be016403480490be606dc2724049814e00d4059875900470ab40f286f702ea0ec413487db0fb2092412681c10e5e38a43bd8893016a07d4177816f06220c3c024875714822ba448e80df02fe1efc58e802301421ff2034c059008601a47618d1f00521e1c00c8e6680d31ac403a806e80b30104038806902d60162034c01700be010c038807b0be6004600880290d3a01a2008c2ad1b4a0a0403c801104a20ec4680407b802e) (q (ReplayFast.packedGroup 6 0x2a40df8987066a110c13a82790966096c1e284910099004600382290015001e01080111802001c0e680148013030488640078082001c07d8009223e00840088097005601f2008c0e7000e03ec0048011003a16f2003c007003a008498180b30b7a01fc087809a803b0074010c021004a4df400a4021804a010400a8021008e19b4114802d26d214c401184ff021500b6336837d0db2044a013c1cd138e03dc0d88215035d008e9b48049072500860128015072e008421c830700dd008601280c7002a07340208021004e008c01689c7019206c41678001035e12449dc80f301e210dc1d58549020500b60128015015a3282011c0c7004a00540e680410132003c19489c7036a0504011866301e1009e0128021072e00c43064021808200940108669018e00540e682690ef2035c650820119a200fc01682cf004e077c0a081090d8e143401e8825005e006c6cd8d9507d6010a01ec025002a32841008021018e00bc0ec87d515ba006c6cd8d9f0cea3682017c0250042221a012c03d004a4df4003402581f60024020802f17860094885403d808200f407d827500120094885802f808230c2012c0fb0012112c07f866d0082031c1148025005e364c131847b1e2e244404a403d808e031c0238397000e010401e80f1258a393c259804d835e271a01ec041007a1de41f68041009a17ac027404d8082014a01ec00700920a4c0238023007901260e6844d26d100f62e78041000e07340238669007a06d40d88001001e077c8b58ca103f608041848cd1111e0854174802723f20424286805900f215cc9dc816906f607643ed87d90f56203c8ed88930092209402681270556446c88580a11c4101662e78007004e04242868ca10402010401e92bb088e2d6c049816903b21f6c3d5804d024e0aac445404d8082033a024c0410cfe049c8169031137a40ca011c6690082096c345813f0046042a023c007039a01ec07b81b1051a051c02381370cc5011e0a3813d0c0500f601e804101f6002485d403d8082437c0038229120900c600f803c805f047c90f40258102004200ec66900920072011c5c70ec500860048041002a08a4650937d040209a400f802119da008c0168027004a00bc00d92b11aa900be00a800906de02dc0e68afb003e00840208ced005a009c012802f023a051a017c01500120dbc007823b003e00840118041016e33b457d8ca1007e00b40138163058a00040e681a526fa3fc433193970126175422180e906264da436e82cf04b60b6c017402786de003c000937d1942131425d80f502a20a1c9dc823b1fe2024a012c0151942007c0108023004a0a3c9be82690402006c3798b611951009600a800906de007c0108023001e010405b8ced15f6328401f802d02c608040e6937d0452009407481890626021c0478027021a19bc088846f02aa1c0c01881470e2a198a018c2c5002a0694167825b03be00c41bd801b195207643ed880f015e0d4a021d257019500c61ed802f8062006c1b6836b1442252c5938b57005e26ba018c01b00620da45ac8abb167e253c4d9875505ee064a018ca2516ba2cac4db802f12b100b611485cd0b9e0e4c33193b8804f04342aa81090cd21c5424d812309fe4da2012c05d004e17342e2810c804700249be827706de003c0008afb00ee0604265812f0046142c02e85150a124da2011c4610c1a0552010c00926fa09dc1b7800f000232841148041042a02d4036803d045e0e5c02f860d0e3e03cc1e680f502650026004802100460024020844f00120d2c0128119008200c2012c1430012010459e4023828601040128b41004600940208aaa804707346508023005a06c412c804319a24df201fc209041e04ea016c023007e4c0c4b68ca1260602b4937820f065e4d6a012c0232606050c0048041005a009400c8da280870d2c0754025809a008e020802301b60022011c14300120104011810f1679008e02082bf0013008c00484170082010c0118015022e004c4878025051e2054011810f002900960118015022e004c45b4023808200247dd8047004601047c4810f1f8d008e02080231f86031c7d5844b0201008e2258023008200247dd80251f8e011e14780428013011c004801b0bd63512023c047116e0022023c229002a002602080471f56002434c800700823e240878fc7009b4c0c077404780822faa012c041021e3e22004c44b001204140208144801301040238e651f8a19b47c4834b023234fc6fa80590ef61e547df81eb077e17ac0268fab004a031c00980091f8603e476940598082011c732834b023237d47c487db1f7e4b0c99a40478082011a011c5f1004500760158669018e0d2c2df839701ba05340e68ca126fa300416782010c7209a40ef82e9277208dc1bd846f00ca02f40208059003a092a05ec3c303b21f6c40783530bd61ffa02cc0412652016400b8d81008202f2032d37d04d23284100834b0b7e031c032910d219a4ca48b24065869616fc01581cd029a30049be826919420804063806522224344994917680cb031c0a780651b623ad4719812921b1053e6c88e97217204a470f4065818e19cc994833f00c905361088098823b031c33980412196006c03240c1829e4022015c02b0182031c02080150fce17cc0638015008214d2060d3030cd2031c020806f01820474085853f0a62) (ReplayFast.packedGroup 6 0x44004800b0002004c00185eb00e10006006800b0082002400385eb077a00040078005024a00d46508309015a009c03a85eb1d3e043c764400f800209a40e6836f004a3284007837b0402028c00285eb1d3e117c00e809e80030364002801f006a09a40e6836f004a328405380d700020dec1c68201061202b410a80b5002a393c28a81b1004e0394123868100ea0cb438f801b08ee006424e9283025601741f183a702d203f40a480d10f1e1e443c9877f0fae203404181d90bd60d4c00b80451a09007e134802506f6006c23b85eb00aa00146508201039a007400b88110e460d4a00dc5eb002e34c200cca050bd6015200acca1061200941c581cd002a02b410a8e4f004e02a43b4401599420c240e6802f04fa005494180290c8a1abc0aa40158d6a1ae42ff8639065900369be804080170104004937d001a002c650803f04b6073460080190059003600281cd180206c40058ca1041e022401f82e703be0364447820106de00043bc8269003e09f403d80790db607643ec91e1001a006c00180250bba0e2c00a80230055003600685eb1b31003600680c2803f30044b680198e1a087c00c8a10802b2934941400da3aa0012005c1cb1802035a004c005000e01040049167221e002c0018da7039a043c551916f003200e47d7400b800e006c6d34009808200840048f2b1e2a002c0258ed08017001c00281391e5e03b40878f308013010400a800b003e0014005800900422644006803b0072002400580210f0e0e540198017006100ce0028347001200844c8901d00661e1c67680370302023406f811502420f8c0dc8131009214342c391728073001c0028787068e00841ca80ed204600cc00b80bf081e33b4046803922f500ee0028787068e00841ca902522ee00cc00b8031081e33b4046917d0073329406f400b801200840058003001a1e1c021400b8012011c00280211b5200f46d78db10952147c15680d526f500266c88007000a444401083950036005c0018e97068e1e1c08c9117007203b488c80090016107200ac03b12c600ec0208021002a00647db8fb1003e0014003800d01da3ee200ac01500320cda01dc03b008f36a400a863280770104010803b125e000c6c8800d008700f46d8403b8082008401d803d9256001201dcdb10082008420e80d9000a00840878039a5c24442014c1cd01c63282010c1cd007600a4010802d0e1a0cda010c0390042010c5428050804300e400a8029004200140e6836f15f606f4000803d00923aa45428046809300fc0c082cf05ce0b6c083403d800a07340df8269037a08045b082ab03fe2a142ec4039800e00140e68015005200ec8878d91221a3e6488b9113150a06f488c81250402006c00b8ab900063a5c01c900880530734600803d005200141e885bf039a30040218047821e3ad2021c005021e0cea01ec03d0006006c31b403d806a01aa01dc297000a07341b7800f037e32841348201021e2d8400c82a1055636946aa805b1b6100362d7800480171274006400580160dbc002800b8d22002a002c005008e000a002d37d1942010c00a8005007616fc06b8cd1001e2a14000800b004a19641c5904900564a0c07a80930aa500ee0058a69001e010c0238003007a002c1a684770bd6387488190c10332400401d90eb054e02aa01dc00f007600e429d4047819a002a021cc49001500f600386a1001500ee01a801500434df465080d719a1002e003800b00ae416411490ce8017001c00582290042434c0038d7f00160734600833e8043008400890b90856001c34c8623001607341b78afb037a003c7818e170d6600fc01d81df05b60b9c868802d00f23fe40a5803d219a2a1486c81ff00c100f629083bf00e500ee003800b039a06f457d803f06de003c70b8f0326fa09a40d882cf048e0b641718321048201e43f788cb1ff10086003800b0452001c00581cd21ae1c347c3801521aa42e49be82691e060c840104039880a038200fc01b0005004e00f8002801b001c03385110139000e02080070076447c8c680d91c7200348c380390026000c0314013800e00ec88f918d001a461c01c803d22a2000e1a2801318e640ac00180531d6d00f6003803b223e46340069187007217bc8c9803d115240ac0e6810f1b6a465c00c8fbf002e2bec0de8eb7007e02e4167403d800e463423b8f36807708a40588229007617ac05d403b807608a42f580070072043c00a915901da455a01dc229001a034a01cc9bf0085003600684fd001a00e401e8ffa801b011c01c900b00760124006910a809330c4023c229008e2a1408780c4808f00e40428091007b004c08d40398452222c003834900724374023803d0232432c70c8f050bde11dc0cc90e3150a439a023c0390ff63a2a021c229219500e601c80470086005c1f640478556004c0e68cce8073010401c800d024a4df40878ca104d208045b082ab008e022c817812d2339011e54280c48087368c2f78db9021e2a146dd4041800e002a01ec0070016004c08b4031800e3aac7448ea90b5e02fc75a402f800e002c1b7800f039a06f4197926f00d100b6003800b008e4df2015c13506e21064047805c804b001c00581cd037a0dd47f893b88047093c07a851a804309542f78a5b1afd00763b387f103b202941204015800e002c0e683d10e1a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37371 : (runProg 6 (evenMask 217) (s37371,get4 s37371 0) p37371).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1.H1 := by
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
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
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
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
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
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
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
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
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
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1373 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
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
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1479 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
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
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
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
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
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
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1638 := (m.upC 31 0 [27, 63] (by decide))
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
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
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
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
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
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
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
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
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
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2459 := (m.upC 47 0 [46, 63] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2463 := (m.upC 47 0 [45, 63] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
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
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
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
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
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
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3140 := (m.upC 60 1 [61, 52, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3224 := (m.upC 62 0 [60, 58, 30] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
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
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3343 := (m.bitC 2 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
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
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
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
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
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
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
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
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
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
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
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
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5887 := (m.poolC false [9] [15, 63] 1 0 (by decide))
  have Z5895 := (m.poolC false [12] [15, 63] 1 0 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [63] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 9] [63] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [63] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [63] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [63] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [15] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6175 := (m.poolC false [9, 12] [63] 0 0 (by decide))
  have Z6176 := (m.poolC false [9, 12] [63] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 20] [63] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 24] [63] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6197 := (m.poolC false [9, 34] [15] 0 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6199 := (m.poolC false [9, 34] [63] 0 0 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6207 := (m.poolC false [9, 40] [63] 0 0 (by decide))
  have Z6214 := (m.poolC false [9, 53] [15] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [15] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6315 := (m.poolC false [12, 34] [63] 0 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6319 := (m.poolC false [12, 36] [63] 0 0 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [15] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 33] [15] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 33] [63] 0 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6367 := (m.poolC false [17, 34] [63] 0 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [15] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [15] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6389 := (m.poolC false [17, 57] [15] 0 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 24] [15] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 33] [15] 1 0 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6474 := (m.poolC false [20, 53] [15] 1 0 (by decide))
  have Z6482 := (m.poolC false [20, 57] [15] 1 0 (by decide))
  have Z6490 := (m.poolC false [20, 60] [15] 1 0 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 53] [15] 1 0 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6518 := (m.poolC false [24, 54] [15] 1 0 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6522 := (m.poolC false [24, 57] [15] 1 0 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 60] [15] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [63] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [15] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [15] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [15] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 58] [15] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
  have Z6583 := (m.poolC false [34, 53] [63] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [15] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 60] [63] 0 0 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6618 := (m.poolC false [36, 57] [15] 1 0 (by decide))
  have Z6634 := (m.poolC false [40, 53] [15] 1 0 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6638 := (m.poolC false [40, 54] [15] 1 0 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6642 := (m.poolC false [40, 57] [15] 1 0 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6702 := (m.poolC false [57, 58] [15] 1 0 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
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
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 60] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 60] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 60] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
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
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 12, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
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
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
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
  have Z7268 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 60] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 54, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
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
  have Z7332 := (m.poolC false [10, 20, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 20, 53] [] 0 0 (by decide))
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
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 60] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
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
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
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
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [12, 36, 53] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [12, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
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
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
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
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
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
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 53, 60] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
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
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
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
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [40, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 60] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 60] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 60] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 60] [] 0 0 (by decide))
  intro h3 h9 h50 h68 h74 h83 h85 h89 h115 h116 h118
  have u3 := posOk (f:=f) (i:=3) ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mpr h3)
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u83 := posOk (f:=f) (i:=83) ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mpr h83)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u3 (R u1 Z3 1) 3)
  have u5 := (R u3 (R u1 Z8 1) 3)
  have u17 := (R u3 (R u1 Z10 1) 3)
  have u33 := (R u3 (R u1 Z11 1) 3)
  have u67 := (R u3 Z88 3)
  have u19 := (R u83 Z936 83)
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
  have u81 := (R u113 (R u83 (R u65 Z872 65) 83) 113)
  have good : Claims4 f s37371 := ⟨⟨⟨⟨⟨⟨(R u65 Z20 65),Z3616,(R (R Z7429 u85 85) u118 118),(R u65 Z20 65)⟩,⟨Z1148,Z5120,Z1148,Z1148⟩,⟨Z2014,(R (R Z6192 u74 74) u89 89),Z2014,Z2014⟩,⟨(R u116 (R (R Z2677 u114 114) u115 115) 116),(R Z6934 u85 85),(R u116 (R (R Z2677 u114 114) u115 115) 116),(R u116 (R (R Z2677 u114 114) u115 115) 116)⟩⟩,⟨⟨Z320,Z3860,Z7528,Z320⟩,⟨(R u32 Z1420 32),Z5263,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2162,Z6392,Z2162,Z2162⟩,⟨Z2976,Z7092,Z2976,Z2976⟩⟩,⟨⟨Z567,Z4766,(R (R Z7680 u85 85) u118 118),Z567⟩,⟨(R u32 Z1582 32),Z5501,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u112 Z2280 112),(R Z6723 u68 68),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3150,(R (R (R Z7227 u74 74) u85 85) u89 89),Z3150,Z3150⟩⟩,⟨⟨Z761,Z4932,Z7767,Z761⟩,⟨(R Z1843 u52 52),(R (R Z5963 u68 68) u74 74),(R Z1843 u52 52),(R Z1843 u52 52)⟩,⟨(R u112 Z2389 112),(R (R Z6820 u68 68) u85 85),(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3392,Z7318,Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u3 (R u1 Z103 1) 3),Z3665,Z7450,(R u3 (R u1 Z103 1) 3)⟩,⟨(R u32 Z1216 32),Z5149,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R u48 Z2032 48),Z6238,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R Z2758 u53 53),(R Z6983 u89 89),(R Z2758 u53 53),(R Z2758 u53 53)⟩⟩,⟨⟨Z365,Z3877,(R Z7547 u118 118),Z365⟩,⟨Z1466,Z5305,Z1466,Z1466⟩,⟨Z2199,(R (R Z6516 u89 89) u118 118),Z2199,Z2199⟩,⟨Z3018,(R Z7124 u89 89),Z3018,Z3018⟩⟩,⟨⟨(R (R Z639 u5 5) u9 9),Z4804,(R Z7701 u89 89),(R (R Z639 u5 5) u9 9)⟩,⟨(R u32 Z1640 32),Z5602,(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨Z2313,(R (R Z6749 u68 68) u74 74),Z2313,Z2313⟩,⟨Z3184,(R (R Z7246 u74 74) u89 89),Z3184,Z3184⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4992,Z7800,(R u112 (R u96 Z822 96) 112)⟩,⟨Z1899,(R Z6022 u68 68),Z1899,Z1899⟩,⟨(R u112 Z2431 112),(R (R Z6838 u68 68) u89 89),(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3437,(R (R Z7348 u89 89) u118 118),Z3437,Z3437⟩⟩⟩,⟨⟨⟨Z261,Z3708,(R Z7479 u118 118),Z261⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z5211,(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨(R u112 Z2071 112),(R Z6306 u89 89),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z2827,Z7015,Z2827,Z2827⟩⟩,⟨⟨(R (R Z455 u74 74) u89 89),Z4196,(R (R (R Z7638 u85 85) u89 89) u118 118),(R (R Z455 u74 74) u89 89)⟩,⟨(R (R Z1517 u85 85) u89 89),Z5422,(R (R Z1517 u85 85) u89 89),(R (R Z1517 u85 85) u89 89)⟩,⟨Z2225,Z6562,Z2225,Z2225⟩,⟨(R Z3049 u115 115),Z7149,(R Z3049 u115 115),(R Z3049 u115 115)⟩⟩,⟨⟨Z667,Z4851,(R (R Z7725 u89 89) u118 118),Z667⟩,⟨(R u96 Z1657 96),Z5712,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨Z2335,(R Z6771 u68 68),Z2335,Z2335⟩,⟨Z3234,(R Z7265 u74 74),Z3234,Z3234⟩⟩,⟨⟨(R (R u83 (R (R Z988 u67 67) u81 81) 83) u115 115),Z5058,(R Z7845 u118 118),(R (R u83 (R (R Z988 u67 67) u81 81) 83) u115 115)⟩,⟨Z1937,Z6074,Z1937,Z1937⟩,⟨(R u48 Z2471 48),(R Z6859 u68 68),(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3464,Z7366,Z3464,Z3464⟩⟩⟩,⟨⟨⟨Z291,Z3764,(R Z7510 u85 85),Z291⟩,⟨(R (R Z1356 u74 74) u89 89),Z5236,(R (R Z1356 u74 74) u89 89),(R (R Z1356 u74 74) u89 89)⟩,⟨Z2121,(R Z6358 u89 89),Z2121,Z2121⟩,⟨(R u116 Z2885 116),(R Z7057 u89 89),(R u116 Z2885 116),(R u116 Z2885 116)⟩⟩,⟨⟨(R u3 Z530 3),Z4743,(R Z7656 u85 85),(R u3 Z530 3)⟩,⟨(R u96 Z1556 96),Z5455,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2242,Z6638,Z2242,Z2242⟩,⟨Z3108,(R (R Z7190 u74 74) u85 85),Z3108,Z3108⟩⟩,⟨⟨Z707,Z4889,Z7745,Z707⟩,⟨(R Z1762 u114 114),Z5816,(R Z1762 u114 114),(R Z1762 u114 114)⟩,⟨(R u48 Z2351 48),(R Z6790 u68 68),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨(R u112 (R u96 Z3309 96) 112),Z7298,(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨Z1096,Z5078,Z1096,Z1096⟩,⟨(R Z1976 u118 118),Z6138,(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨(R u113 Z2515 113),Z6894,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3533,(R Z7399 u85 85),Z3533,Z3533⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3620,(R Z7434 u89 89),(R u65 Z30 65)⟩,⟨(R u83 Z1180 83),Z5133,(R u83 Z1180 83),(R u83 Z1180 83)⟩,⟨Z2019,(R Z6199 u74 74),Z2019,Z2019⟩,⟨(R u113 Z2719 113),(R Z6948 u89 89),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z335,Z3864,Z7532,Z335⟩,⟨(R u32 Z1431 32),Z5267,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2168,(R (R Z6450 u85 85) u89 89),Z2168,Z2168⟩,⟨Z2985,(R Z7108 u85 85),Z2985,Z2985⟩⟩,⟨⟨Z590,Z4773,(R Z7687 u85 85),Z590⟩,⟨(R u96 Z1603 96),Z5511,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u112 Z2287 112),(R Z6732 u68 68),(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3154,(R (R Z7231 u74 74) u85 85),Z3154,Z3154⟩⟩,⟨⟨Z768,Z4953,Z7773,Z768⟩,⟨(R u116 Z1847 116),(R Z5974 u68 68),(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R u48 Z2403 48),(R (R Z6825 u68 68) u85 85),(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3397,(R Z7334 u85 85),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u3 Z150 3),Z3672,Z7454,(R u3 Z150 3)⟩,⟨(R u96 Z1229 96),Z5173,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u48 Z2041 48),Z6258,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z2797,Z6992,Z2797,Z2797⟩⟩,⟨⟨Z377,Z3881,Z7551,Z377⟩,⟨Z1482,Z5309,Z1482,Z1482⟩,⟨Z2203,(R Z6524 u89 89),Z2203,Z2203⟩,⟨(R (R Z3025 u51 51) u57 57),Z7129,(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩⟩,⟨⟨Z645,Z4808,(R Z7705 u89 89),Z645⟩,⟨(R u96 Z1645 96),Z5624,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨Z2318,(R (R Z6754 u68 68) u74 74),Z2318,Z2318⟩,⟨Z3203,(R Z7250 u74 74),Z3203,Z3203⟩⟩,⟨⟨(R (R Z904 u2 2) u17 17),Z5005,(R Z7810 u118 118),(R (R Z904 u2 2) u17 17)⟩,⟨Z1918,(R Z6035 u74 74),Z1918,Z1918⟩,⟨(R u112 Z2435 112),(R (R Z6843 u68 68) u118 118),(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3446,(R Z7352 u89 89),Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R (R Z268 u2 2) u5 5),Z3724,Z7483,(R (R Z268 u2 2) u5 5)⟩,⟨Z1309,Z5218,Z1309,Z1309⟩,⟨Z2079,Z6318,Z2079,Z2079⟩,⟨(R Z2834 u115 115),(R Z7028 u118 118),(R Z2834 u115 115),(R Z2834 u115 115)⟩⟩,⟨⟨Z478,Z4236,(R (R Z7642 u85 85) u89 89),Z478⟩,⟨(R u32 Z1521 32),Z5433,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2230,(R Z6582 u118 118),Z2230,Z2230⟩,⟨Z3055,(R Z7166 u118 118),Z3055,Z3055⟩⟩,⟨⟨Z671,Z4858,(R Z7731 u89 89),Z671⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5733,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2339,(R Z6776 u68 68),Z2339,Z2339⟩,⟨Z3258,(R Z7271 u74 74),Z3258,Z3258⟩⟩,⟨⟨(R u83 Z1016 83),Z5062,(R u83 Z1016 83),(R u83 Z1016 83)⟩,⟨Z1951,Z6090,Z1951,Z1951⟩,⟨(R u112 Z2475 112),(R (R Z6864 u68 68) u118 118),(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3491,(R Z7372 u118 118),Z3491,Z3491⟩⟩⟩,⟨⟨⟨Z295,Z3824,(R Z7514 u89 89),Z295⟩,⟨Z1360,Z5241,Z1360,Z1360⟩,⟨Z2133,Z6364,Z2133,Z2133⟩,⟨(R u113 Z2927 113),Z7068,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z544,Z4753,(R Z7660 u85 85),Z544⟩,⟨(R u96 Z1560 96),Z5463,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u48 Z2249 48),Z6646,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨(R (R Z3126 u53 53) u57 57),(R Z7194 u74 74),(R (R Z3126 u53 53) u57 57),(R (R Z3126 u53 53) u57 57)⟩⟩,⟨⟨Z724,Z4903,Z7750,Z724⟩,⟨(R u3 Z1772 3),Z5865,(R u3 Z1772 3),(R u3 Z1772 3)⟩,⟨(R u48 Z2361 48),(R (R Z6795 u68 68) u89 89),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3331,Z7304,Z3331,Z3331⟩⟩,⟨⟨Z1104,Z5097,Z1104,Z1104⟩,⟨Z1988,Z6158,Z1988,Z1988⟩,⟨(R u50 (R u49 Z2527 49) 50),(R Z6908 u74 74),(R u50 (R u49 Z2527 49) 50),(R u50 (R u49 Z2527 49) 50)⟩,⟨Z3555,Z7403,Z3555,Z3555⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z3641,(R (R Z7439 u89 89) u118 118),(R u65 Z68 65)⟩,⟨(R u83 Z1192 83),Z5140,(R u83 Z1192 83),(R u83 Z1192 83)⟩,⟨Z2023,(R (R Z6214 u74 74) u118 118),Z2023,Z2023⟩,⟨(R u50 Z2746 50),Z6952,(R u50 Z2746 50),(R u50 Z2746 50)⟩⟩,⟨⟨(R Z347 u67 67),Z3869,Z7537,(R Z347 u67 67)⟩,⟨(R u96 Z1445 96),Z5287,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2183,(R (R Z6474 u85 85) u118 118),Z2183,Z2183⟩,⟨(R Z2994 u114 114),(R (R Z7113 u85 85) u118 118),(R Z2994 u114 114),(R Z2994 u114 114)⟩⟩,⟨⟨(R Z614 u74 74),Z4779,(R (R Z7692 u89 89) u118 118),(R Z614 u74 74)⟩,⟨(R u96 Z1607 96),Z5562,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨Z2305,(R (R Z6737 u68 68) u89 89),Z2305,Z2305⟩,⟨Z3158,(R (R Z7236 u74 74) u85 85),Z3158,Z3158⟩⟩,⟨⟨Z775,Z4961,(R Z7787 u118 118),Z775⟩,⟨(R u116 Z1858 116),(R Z5990 u68 68),(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨(R u48 Z2407 48),(R (R Z6829 u68 68) u89 89),(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3415,(R Z7339 u85 85),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3680,Z7459,(R u65 Z221 65)⟩,⟨(R u96 Z1238 96),Z5185,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u48 Z2048 48),(R Z6276 u118 118),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R Z2811 u53 53),Z6999,(R Z2811 u53 53),(R Z2811 u53 53)⟩⟩,⟨⟨Z383,Z3885,(R Z7560 u118 118),Z383⟩,⟨Z1486,Z5318,Z1486,Z1486⟩,⟨Z2209,Z6535,Z2209,Z2209⟩,⟨Z3031,Z7134,Z3031,Z3031⟩⟩,⟨⟨Z651,Z4812,(R Z7710 u89 89),Z651⟩,⟨(R u96 Z1649 96),Z5658,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2327,(R (R (R Z6759 u68 68) u74 74) u118 118),Z2327,Z2327⟩,⟨(R Z3210 u118 118),(R Z7256 u74 74),(R Z3210 u118 118),(R Z3210 u118 118)⟩⟩,⟨⟨(R (R Z931 u81 81) u114 114),Z5014,(R Z7823 u118 118),(R (R Z931 u81 81) u114 114)⟩,⟨Z1923,Z6042,Z1923,Z1923⟩,⟨(R u48 Z2457 48),(R Z6847 u68 68),(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3452,(R Z7357 u118 118),Z3452,Z3452⟩⟩⟩,⟨⟨⟨Z277,Z3741,(R (R Z7501 u85 85) u89 89),Z277⟩,⟨Z1315,Z5224,Z1315,Z1315⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),(R Z6330 u118 118),(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨(R Z2839 u115 115),(R Z7039 u74 74),(R Z2839 u115 115),(R Z2839 u115 115)⟩⟩,⟨⟨(R (R Z484 u2 2) u9 9),Z4512,(R (R Z7647 u85 85) u118 118),(R (R Z484 u2 2) u9 9)⟩,⟨(R u32 Z1532 32),Z5437,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2234,Z6588,Z2234,Z2234⟩,⟨(R Z3077 u52 52),(R Z7178 u74 74),(R Z3077 u52 52),(R Z3077 u52 52)⟩⟩,⟨⟨Z679,Z4863,(R Z7736 u118 118),Z679⟩,⟨(R u50 Z1729 50),Z5745,(R u50 Z1729 50),(R u50 Z1729 50)⟩,⟨Z2343,(R (R Z6781 u68 68) u85 85),Z2343,Z2343⟩,⟨Z3262,(R (R Z7284 u74 74) u118 118),Z3262,Z3262⟩⟩,⟨⟨(R u116 (R u83 Z1024 83) 116),Z5066,(R u116 (R u83 Z1024 83) 116),(R u116 (R u83 Z1024 83) 116)⟩,⟨Z1959,(R Z6104 u74 74),Z1959,Z1959⟩,⟨(R u112 Z2479 112),(R (R Z6876 u68 68) u118 118),(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3514,Z7382,Z3514,Z3514⟩⟩⟩,⟨⟨⟨Z299,Z3830,(R Z7519 u89 89),Z299⟩,⟨(R Z1385 u19 19),Z5253,(R Z1385 u19 19),(R Z1385 u19 19)⟩,⟨Z2140,Z6374,Z2140,Z2140⟩,⟨(R Z2942 u89 89),(R Z7083 u85 85),(R Z2942 u89 89),(R Z2942 u89 89)⟩⟩,⟨⟨Z551,Z4757,(R Z7665 u85 85),Z551⟩,⟨(R u32 Z1573 32),Z5470,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u48 Z2259 48),(R Z6686 u118 118),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3132,(R Z7205 u74 74),Z3132,Z3132⟩⟩,⟨⟨Z738,Z4910,(R Z7759 u118 118),Z738⟩,⟨Z1796,(R Z5887 u74 74),Z1796,Z1796⟩,⟨(R u112 Z2375 112),(R Z6799 u68 68),(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3339,(R Z7309 u89 89),Z3339,Z3339⟩⟩,⟨⟨Z1133,Z5104,Z1133,Z1133⟩,⟨Z1993,(R Z6174 u74 74),Z1993,Z1993⟩,⟨(R u50 (R u49 Z2531 49) 50),Z6918,(R u50 (R u49 Z2531 49) 50),(R u50 (R u49 Z2531 49) 50)⟩,⟨Z3561,Z7408,Z3561,Z3561⟩⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z90 1) 3),Z3654,Z7445,(R u3 (R u1 Z90 1) 3)⟩,⟨(R u32 Z1206 32),Z5144,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨Z2027,(R Z6226 u74 74),Z2027,Z2027⟩,⟨Z2750,(R Z6973 u85 85),Z2750,Z2750⟩⟩,⟨⟨(R Z352 u67 67),Z3873,Z7542,(R Z352 u67 67)⟩,⟨(R u96 Z1452 96),Z5293,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R Z2187 u74 74),(R Z6498 u89 89),(R Z2187 u74 74),(R Z2187 u74 74)⟩,⟨Z2999,(R Z7119 u89 89),Z2999,Z2999⟩⟩,⟨⟨Z621,Z4799,(R Z7696 u89 89),Z621⟩,⟨(R u32 Z1629 32),Z5591,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨Z2309,(R Z6744 u68 68),Z2309,Z2309⟩,⟨Z3175,(R (R Z7240 u74 74) u89 89),Z3175,Z3175⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4981,Z7791,(R u48 (R u32 Z796 32) 48)⟩,⟨(R (R Z1892 u33 33) u53 53),(R Z6002 u68 68),(R (R Z1892 u33 33) u53 53),(R (R Z1892 u33 33) u53 53)⟩,⟨(R u48 Z2411 48),(R (R (R Z6834 u68 68) u89 89) u118 118),(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3432,(R Z7343 u89 89),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3701,Z7470,(R u65 Z233 65)⟩,⟨(R u96 Z1245 96),Z5198,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u112 Z2064 112),Z6288,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z2817,(R Z7004 u118 118),Z2817,Z2817⟩⟩,⟨⟨(R Z405 u68 68),Z4032,(R (R Z7633 u85 85) u89 89),(R Z405 u68 68)⟩,⟨(R (R Z1513 u85 85) u89 89),Z5368,(R (R Z1513 u85 85) u89 89),(R (R Z1513 u85 85) u89 89)⟩,⟨Z2218,(R Z6552 u118 118),Z2218,Z2218⟩,⟨Z3041,Z7143,Z3041,Z3041⟩⟩,⟨⟨Z658,Z4831,(R Z7715 u89 89),Z658⟩,⟨(R u96 Z1653 96),Z5704,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨Z2331,(R (R Z6767 u68 68) u85 85),Z2331,Z2331⟩,⟨Z3224,(R Z7261 u74 74),Z3224,Z3224⟩⟩,⟨⟨(R u83 Z967 83),Z5037,Z7827,(R u83 Z967 83)⟩,⟨Z1930,(R Z6056 u85 85),Z1930,Z1930⟩,⟨(R u48 Z2462 48),(R Z6853 u68 68),(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3458,Z7361,Z3458,Z3458⟩⟩⟩,⟨⟨⟨Z286,Z3760,(R Z7505 u85 85),Z286⟩,⟨Z1348,Z5232,Z1348,Z1348⟩,⟨Z2112,Z6346,Z2112,Z2112⟩,⟨(R Z2865 u52 52),(R Z7050 u74 74),(R Z2865 u52 52),(R Z2865 u52 52)⟩⟩,⟨⟨Z519,Z4736,(R Z7651 u85 85),Z519⟩,⟨(R u96 Z1546 96),Z5442,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2238,Z6602,Z2238,Z2238⟩,⟨(R u116 Z3086 116),(R (R Z7183 u74 74) u118 118),(R u116 Z3086 116),(R u116 Z3086 116)⟩⟩,⟨⟨Z695,Z4877,Z7740,Z695⟩,⟨Z1753,Z5778,Z1753,Z1753⟩,⟨Z2347,(R Z6785 u68 68),Z2347,Z2347⟩,⟨(R u48 (R u32 Z3283 32) 48),(R Z7291 u74 74),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨(R (R (R Z1065 u5 5) u17 17) u53 53),Z5070,(R (R (R Z1065 u5 5) u17 17) u53 53),(R (R (R Z1065 u5 5) u17 17) u53 53)⟩,⟨Z1972,(R Z6122 u85 85),Z1972,Z1972⟩,⟨(R u112 Z2483 112),(R Z6880 u68 68),(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3522,(R Z7391 u118 118),Z3522,Z3522⟩⟩⟩,⟨⟨⟨Z308,Z3854,Z7523,Z308⟩,⟨(R u83 Z1404 83),Z5259,(R u83 Z1404 83),(R u83 Z1404 83)⟩,⟨Z2146,Z6386,Z2146,Z2146⟩,⟨Z2959,Z7087,Z2959,Z2959⟩⟩,⟨⟨(R Z560 u67 67),Z4761,(R Z7670 u85 85),(R Z560 u67 67)⟩,⟨(R u32 Z1578 32),Z5490,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u112 Z2273 112),(R (R Z6714 u68 68) u74 74),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3139,(R (R Z7210 u74 74) u118 118),Z3139,Z3139⟩⟩,⟨⟨Z746,Z4924,Z7763,Z746⟩,⟨(R (R Z1817 u67 67) u115 115),(R Z5955 u68 68),(R (R Z1817 u67 67) u115 115),(R (R Z1817 u67 67) u115 115)⟩,⟨(R u112 Z2385 112),(R Z6804 u68 68),(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3375,Z7313,Z3375,Z3375⟩⟩,⟨⟨(R (R Z1144 u85 85) u118 118),Z5110,(R (R Z1144 u85 85) u118 118),(R (R Z1144 u85 85) u118 118)⟩,⟨Z2007,(R Z6180 u74 74),Z2007,Z2007⟩,⟨(R u116 Z2673 116),(R Z6927 u118 118),(R u116 Z2673 116),(R u116 Z2673 116)⟩,⟨Z3596,(R Z7424 u85 85),Z3596,Z3596⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3617,(R Z7430 u85 85),(R u65 Z21 65)⟩,⟨Z1151,Z5122,Z1151,Z1151⟩,⟨Z2015,(R Z6194 u74 74),Z2015,Z2015⟩,⟨(R u116 (R (R Z2678 u114 114) u115 115) 116),Z6936,(R u116 (R (R Z2678 u114 114) u115 115) 116),(R u116 (R (R Z2678 u114 114) u115 115) 116)⟩⟩,⟨⟨(R Z324 u5 5),Z3861,Z7529,(R Z324 u5 5)⟩,⟨(R u32 Z1425 32),Z5264,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2164,Z6396,Z2164,Z2164⟩,⟨Z2978,Z7093,Z2978,Z2978⟩⟩,⟨⟨Z574,Z4767,(R (R Z7681 u85 85) u118 118),Z574⟩,⟨(R u96 Z1599 96),Z5503,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u112 Z2281 112),(R Z6724 u68 68),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3151,(R (R Z7228 u74 74) u85 85),Z3151,Z3151⟩⟩,⟨⟨Z763,Z4933,Z7768,Z763⟩,⟨(R Z1844 u52 52),(R (R Z5964 u68 68) u74 74),(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨(R u112 Z2390 112),(R (R Z6821 u68 68) u85 85),(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3393,Z7319,Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R (R u3 Z113 3) u19 19),Z3666,Z7451,(R (R u3 Z113 3) u19 19)⟩,⟨(R u32 Z1218 32),Z5152,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u48 Z2035 48),(R Z6246 u85 85),(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z2787,(R Z6984 u89 89),Z2787,Z2787⟩⟩,⟨⟨Z366,Z3878,Z7548,Z366⟩,⟨Z1471,Z5306,Z1471,Z1471⟩,⟨Z2200,(R Z6518 u89 89),Z2200,Z2200⟩,⟨(R (R Z3020 u51 51) u57 57),(R Z7125 u89 89),(R (R Z3020 u51 51) u57 57),(R (R Z3020 u51 51) u57 57)⟩⟩,⟨⟨(R (R Z640 u5 5) u9 9),Z4805,(R Z7702 u89 89),(R (R Z640 u5 5) u9 9)⟩,⟨(R u32 Z1642 32),Z5603,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨Z2314,(R (R Z6750 u68 68) u74 74),Z2314,Z2314⟩,⟨Z3190,(R (R Z7247 u74 74) u89 89),Z3190,Z3190⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4996,Z7802,(R u112 (R u96 Z823 96) 112)⟩,⟨Z1900,(R Z6026 u68 68),Z1900,Z1900⟩,⟨(R u112 Z2432 112),(R Z6839 u68 68),(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3439,(R Z7349 u89 89),Z3439,Z3439⟩⟩⟩,⟨⟨⟨Z262,Z3710,(R Z7480 u118 118),Z262⟩,⟨(R (R (R Z1279 u9 9) u17 17) u57 57),Z5213,(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨(R u112 Z2073 112),Z6310,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z2828,(R Z7017 u118 118),Z2828,Z2828⟩⟩,⟨⟨Z471,Z4200,(R (R Z7639 u85 85) u89 89),Z471⟩,⟨(R (R Z1518 u85 85) u89 89),Z5423,(R (R Z1518 u85 85) u89 89),(R (R Z1518 u85 85) u89 89)⟩,⟨Z2226,Z6566,Z2226,Z2226⟩,⟨(R Z3050 u115 115),Z7151,(R Z3050 u115 115),(R Z3050 u115 115)⟩⟩,⟨⟨Z668,Z4852,(R (R Z7726 u89 89) u118 118),Z668⟩,⟨(R u96 Z1658 96),Z5716,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨Z2336,(R Z6772 u68 68),Z2336,Z2336⟩,⟨Z3235,(R Z7268 u74 74),Z3235,Z3235⟩⟩,⟨⟨Z989,Z5059,(R Z7847 u118 118),Z989⟩,⟨Z1943,Z6076,Z1943,Z1943⟩,⟨(R u112 Z2472 112),(R Z6860 u68 68),(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3465,Z7367,Z3465,Z3465⟩⟩⟩,⟨⟨⟨Z292,Z3810,(R Z7511 u85 85),Z292⟩,⟨(R (R Z1357 u74 74) u89 89),Z5237,(R (R Z1357 u74 74) u89 89),(R (R Z1357 u74 74) u89 89)⟩,⟨Z2122,Z6361,Z2122,Z2122⟩,⟨(R Z2890 u118 118),Z7058,(R Z2890 u118 118),(R Z2890 u118 118)⟩⟩,⟨⟨Z531,Z4744,(R Z7657 u85 85),Z531⟩,⟨(R u96 Z1557 96),Z5458,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u48 Z2243 48),Z6640,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3109,(R (R Z7191 u74 74) u89 89),Z3109,Z3109⟩⟩,⟨⟨(R Z719 u74 74),Z4894,Z7746,(R Z719 u74 74)⟩,⟨(R Z1763 u114 114),Z5834,(R Z1763 u114 114),(R Z1763 u114 114)⟩,⟨(R u48 Z2352 48),(R Z6791 u68 68),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨(R u112 (R u96 Z3310 96) 112),Z7300,(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨Z1100,Z5083,Z1100,Z1100⟩,⟨Z1977,Z6142,Z1977,Z1977⟩,⟨(R u113 Z2516 113),(R Z6896 u118 118),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3540,(R Z7400 u89 89),Z3540,Z3540⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3635,(R Z7435 u89 89),(R u65 Z32 65)⟩,⟨(R u83 Z1181 83),Z5137,(R u83 Z1181 83),(R u83 Z1181 83)⟩,⟨Z2020,(R Z6202 u74 74),Z2020,Z2020⟩,⟨(R u113 Z2724 113),Z6949,(R u113 Z2724 113),(R u113 Z2724 113)⟩⟩,⟨⟨Z336,Z3866,(R Z7534 u118 118),Z336⟩,⟨(R u32 Z1432 32),Z5272,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2170,(R Z6454 u85 85),Z2170,Z2170⟩,⟨Z2988,(R Z7109 u85 85),Z2988,Z2988⟩⟩,⟨⟨Z591,Z4774,(R Z7688 u89 89),Z591⟩,⟨(R u96 Z1604 96),Z5537,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨Z2292,(R Z6733 u68 68),Z2292,Z2292⟩,⟨Z3155,(R (R (R Z7233 u74 74) u85 85) u118 118),Z3155,Z3155⟩⟩,⟨⟨Z772,Z4955,Z7775,Z772⟩,⟨(R u116 Z1850 116),(R Z5976 u68 68),(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨(R u48 Z2404 48),(R (R Z6826 u68 68) u85 85),(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3399,(R Z7335 u85 85),Z3399,Z3399⟩⟩⟩,⟨⟨⟨Z158,Z3675,(R Z7456 u118 118),Z158⟩,⟨(R u96 Z1232 96),Z5178,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u48 Z2044 48),Z6262,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z2807,Z6994,Z2807,Z2807⟩⟩,⟨⟨Z378,Z3882,(R Z7557 u118 118),Z378⟩,⟨Z1483,Z5310,Z1483,Z1483⟩,⟨Z2204,(R Z6528 u89 89),Z2204,Z2204⟩,⟨Z3026,Z7130,Z3026,Z3026⟩⟩,⟨⟨Z647,Z4809,(R (R Z7707 u89 89) u118 118),Z647⟩,⟨(R u96 Z1646 96),Z5626,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨Z2319,(R (R Z6755 u68 68) u74 74),Z2319,Z2319⟩,⟨(R Z3205 u118 118),(R (R Z7252 u74 74) u118 118),(R Z3205 u118 118),(R Z3205 u118 118)⟩⟩,⟨⟨Z920,Z5007,(R Z7811 u118 118),Z920⟩,⟨Z1919,(R Z6036 u74 74),Z1919,Z1919⟩,⟨(R u112 Z2436 112),(R Z6844 u68 68),(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3447,Z7353,Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R (R Z269 u2 2) u5 5),Z3733,Z7485,(R (R Z269 u2 2) u5 5)⟩,⟨Z1310,Z5220,Z1310,Z1310⟩,⟨Z2083,Z6319,Z2083,Z2083⟩,⟨(R Z2835 u115 115),(R Z7029 u118 118),(R Z2835 u115 115),(R Z2835 u115 115)⟩⟩,⟨⟨(R (R Z480 u2 2) u9 9),Z4240,(R Z7643 u85 85),(R (R Z480 u2 2) u9 9)⟩,⟨(R u32 Z1522 32),Z5434,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2231,(R Z6583 u118 118),Z2231,Z2231⟩,⟨Z3056,Z7167,Z3056,Z3056⟩⟩,⟨⟨Z676,Z4860,(R Z7732 u89 89),Z676⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5738,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2340,(R Z6777 u68 68),Z2340,Z2340⟩,⟨Z3259,(R (R Z7273 u74 74) u118 118),Z3259,Z3259⟩⟩,⟨⟨(R u83 Z1017 83),Z5063,(R u83 Z1017 83),(R u83 Z1017 83)⟩,⟨Z1954,Z6094,Z1954,Z1954⟩,⟨(R u112 Z2476 112),(R Z6868 u68 68),(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3495,Z7376,Z3495,Z3495⟩⟩⟩,⟨⟨⟨Z296,Z3825,(R Z7515 u89 89),Z296⟩,⟨Z1373,Z5242,Z1373,Z1373⟩,⟨Z2134,Z6366,Z2134,Z2134⟩,⟨(R u113 Z2930 113),Z7073,(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨Z545,Z4754,(R (R Z7662 u85 85) u118 118),Z545⟩,⟨(R u96 Z1561 96),Z5467,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u48 Z2253 48),Z6650,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨(R (R Z3127 u53 53) u57 57),(R (R Z7197 u74 74) u118 118),(R (R Z3127 u53 53) u57 57),(R (R Z3127 u53 53) u57 57)⟩⟩,⟨⟨Z735,Z4904,Z7751,Z735⟩,⟨(R u3 Z1774 3),Z5870,(R u3 Z1774 3),(R u3 Z1774 3)⟩,⟨(R u48 Z2362 48),(R Z6796 u68 68),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3333,Z7305,Z3333,Z3333⟩⟩,⟨⟨Z1105,Z5100,Z1105,Z1105⟩,⟨Z1989,Z6162,Z1989,Z1989⟩,⟨(R u50 (R u49 Z2528 49) 50),(R Z6909 u74 74),(R u50 (R u49 Z2528 49) 50),(R u50 (R u49 Z2528 49) 50)⟩,⟨Z3557,Z7404,Z3557,Z3557⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z71 65),Z3644,(R Z7440 u89 89),(R u65 Z71 65)⟩,⟨(R u83 Z1193 83),Z5141,(R u83 Z1193 83),(R u83 Z1193 83)⟩,⟨Z2024,(R (R Z6216 u74 74) u118 118),Z2024,Z2024⟩,⟨(R u50 Z2747 50),Z6955,(R u50 Z2747 50),(R u50 Z2747 50)⟩⟩,⟨⟨(R Z348 u67 67),Z3870,Z7538,(R Z348 u67 67)⟩,⟨(R u96 Z1446 96),Z5288,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R Z2184 u74 74),(R Z6482 u85 85),(R Z2184 u74 74),(R Z2184 u74 74)⟩,⟨(R Z2996 u114 114),(R Z7115 u85 85),(R Z2996 u114 114),(R Z2996 u114 114)⟩⟩,⟨⟨(R Z616 u68 68),Z4781,(R Z7693 u89 89),(R Z616 u68 68)⟩,⟨(R u96 Z1608 96),Z5564,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨Z2306,(R Z6738 u68 68),Z2306,Z2306⟩,⟨Z3163,(R (R Z7237 u74 74) u85 85),Z3163,Z3163⟩⟩,⟨⟨Z777,Z4969,(R Z7788 u118 118),Z777⟩,⟨(R Z1866 u68 68),(R Z5992 u68 68),(R Z1866 u68 68),(R Z1866 u68 68)⟩,⟨(R u48 Z2408 48),(R (R Z6830 u68 68) u89 89),(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3417,(R Z7340 u85 85),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3684,Z7460,(R u65 Z225 65)⟩,⟨(R u96 Z1241 96),Z5186,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u48 Z2050 48),Z6278,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R (R Z2813 u51 51) u53 53),Z7000,(R (R Z2813 u51 51) u53 53),(R (R Z2813 u51 51) u53 53)⟩⟩,⟨⟨(R Z401 u68 68),Z3886,Z7561,(R Z401 u68 68)⟩,⟨Z1489,Z5323,Z1489,Z1489⟩,⟨Z2212,Z6538,Z2212,Z2212⟩,⟨Z3032,Z7135,Z3032,Z3032⟩⟩,⟨⟨Z652,Z4817,(R Z7711 u89 89),Z652⟩,⟨(R u96 Z1650 96),Z5679,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨Z2328,(R (R Z6760 u68 68) u74 74),Z2328,Z2328⟩,⟨Z3211,(R Z7257 u74 74),Z3211,Z3211⟩⟩,⟨⟨(R (R Z932 u81 81) u114 114),Z5015,(R Z7824 u118 118),(R (R Z932 u81 81) u114 114)⟩,⟨Z1924,Z6046,Z1924,Z1924⟩,⟨(R u48 Z2458 48),(R Z6849 u68 68),(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3454,Z7358,Z3454,Z3454⟩⟩⟩,⟨⟨⟨Z283,Z3756,(R Z7502 u85 85),Z283⟩,⟨Z1316,Z5227,Z1316,Z1316⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),Z6334,(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨Z2840,(R (R Z7042 u74 74) u89 89),Z2840,Z2840⟩⟩,⟨⟨Z512,Z4536,(R Z7648 u85 85),Z512⟩,⟨(R u32 Z1533 32),Z5438,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2235,Z6590,Z2235,Z2235⟩,⟨(R Z3078 u52 52),(R Z7179 u74 74),(R Z3078 u52 52),(R Z3078 u52 52)⟩⟩,⟨⟨Z680,Z4868,Z7737,Z680⟩,⟨(R (R Z1734 u2 2) u33 33),Z5746,(R (R Z1734 u2 2) u33 33),(R (R Z1734 u2 2) u33 33)⟩,⟨Z2344,(R (R Z6782 u68 68) u89 89),Z2344,Z2344⟩,⟨Z3264,(R (R Z7285 u74 74) u118 118),Z3264,Z3264⟩⟩,⟨⟨(R u116 Z1028 116),Z5067,(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨Z1963,Z6106,Z1963,Z1963⟩,⟨(R u112 Z2480 112),(R (R Z6877 u68 68) u118 118),(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3517,(R Z7388 u118 118),Z3517,Z3517⟩⟩⟩,⟨⟨⟨Z300,Z3831,(R Z7520 u89 89),Z300⟩,⟨(R u83 Z1394 83),Z5256,(R u83 Z1394 83),(R u83 Z1394 83)⟩,⟨Z2143,Z6376,Z2143,Z2143⟩,⟨Z2946,(R Z7084 u89 89),Z2946,Z2946⟩⟩,⟨⟨Z554,Z4758,(R Z7666 u85 85),Z554⟩,⟨(R u32 Z1574 32),Z5475,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u48 Z2260 48),Z6698,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3133,(R Z7206 u74 74),Z3133,Z3133⟩⟩,⟨⟨Z739,Z4911,(R Z7760 u118 118),Z739⟩,⟨(R Z1812 u115 115),Z5895,(R Z1812 u115 115),(R Z1812 u115 115)⟩,⟨(R u112 Z2376 112),(R (R Z6801 u68 68) u118 118),(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3341,Z7310,Z3341,Z3341⟩⟩,⟨⟨Z1138,Z5105,Z1138,Z1138⟩,⟨Z1998,(R Z6175 u74 74),Z1998,Z1998⟩,⟨(R u50 (R u49 Z2532 49) 50),(R Z6921 u89 89),(R u50 (R u49 Z2532 49) 50),(R u50 (R u49 Z2532 49) 50)⟩,⟨Z3572,Z7409,Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z92 1) 3),Z3660,Z7446,(R u3 (R u1 Z92 1) 3)⟩,⟨(R u32 Z1209 32),Z5145,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z2028,(R Z6228 u74 74),Z2028,Z2028⟩,⟨(R u50 Z2751 50),(R Z6975 u85 85),(R u50 Z2751 50),(R u50 Z2751 50)⟩⟩,⟨⟨Z354,Z3874,Z7543,Z354⟩,⟨(R u96 Z1456 96),Z5298,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R Z2188 u74 74),(R Z6502 u89 89),(R Z2188 u74 74),(R Z2188 u74 74)⟩,⟨Z3005,(R Z7120 u89 89),Z3005,Z3005⟩⟩,⟨⟨Z622,Z4800,(R Z7697 u89 89),Z622⟩,⟨(R u32 Z1633 32),Z5592,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨Z2310,(R Z6745 u68 68),Z2310,Z2310⟩,⟨Z3176,(R (R Z7241 u74 74) u89 89),Z3176,Z3176⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4984,Z7793,(R u48 (R u32 Z797 32) 48)⟩,⟨(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R Z6012 u68 68) u118 118),(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R (R Z1894 u5 5) u33 33) u53 53)⟩,⟨(R u112 Z2428 112),(R (R Z6835 u68 68) u89 89),(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3433,(R Z7344 u89 89),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3703,Z7471,(R u65 Z238 65)⟩,⟨(R u96 Z1247 96),Z5203,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u112 Z2065 112),Z6290,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z2821,Z7008,Z2821,Z2821⟩⟩,⟨⟨(R u65 Z443 65),Z4124,(R (R Z7634 u85 85) u89 89),(R u65 Z443 65)⟩,⟨(R (R Z1514 u85 85) u89 89),Z5376,(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,⟨Z2219,Z6554,Z2219,Z2219⟩,⟨Z3044,Z7144,Z3044,Z3044⟩⟩,⟨⟨Z663,Z4843,(R Z7717 u89 89),Z663⟩,⟨(R u96 Z1654 96),Z5706,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨Z2332,(R (R Z6768 u68 68) u89 89),Z2332,Z2332⟩,⟨Z3228,(R Z7262 u74 74),Z3228,Z3228⟩⟩,⟨⟨(R (R u83 (R Z984 u81 81) 83) u115 115),Z5042,Z7831,(R (R u83 (R Z984 u81 81) 83) u115 115)⟩,⟨Z1931,(R Z6058 u89 89),Z1931,Z1931⟩,⟨(R u48 Z2463 48),(R Z6855 u68 68),(R u48 Z2463 48),(R u48 Z2463 48)⟩,⟨Z3460,Z7362,Z3460,Z3460⟩⟩⟩,⟨⟨⟨Z288,Z3761,(R (R Z7507 u85 85) u118 118),Z288⟩,⟨Z1351,Z5233,Z1351,Z1351⟩,⟨Z2113,Z6348,Z2113,Z2113⟩,⟨(R Z2866 u52 52),(R Z7052 u74 74),(R Z2866 u52 52),(R Z2866 u52 52)⟩⟩,⟨⟨(R u3 Z521 3),Z4740,(R Z7652 u85 85),(R u3 Z521 3)⟩,⟨(R u96 Z1547 96),Z5448,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2239,Z6618,Z2239,Z2239⟩,⟨(R u116 Z3092 116),(R Z7184 u74 74),(R u116 Z3092 116),(R u116 Z3092 116)⟩⟩,⟨⟨Z697,Z4878,Z7741,Z697⟩,⟨Z1756,Z5785,Z1756,Z1756⟩,⟨Z2348,(R Z6786 u68 68),Z2348,Z2348⟩,⟨(R u48 (R u32 Z3284 32) 48),Z7293,(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨(R (R (R Z1067 u5 5) u17 17) u53 53),Z5071,(R (R (R Z1067 u5 5) u17 17) u53 53),(R (R (R Z1067 u5 5) u17 17) u53 53)⟩,⟨(R Z1973 u118 118),(R Z6126 u89 89),(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R u112 Z2484 112),Z6887,(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3524,Z7392,Z3524,Z3524⟩⟩⟩,⟨⟨⟨Z309,Z3856,Z7524,Z309⟩,⟨(R u83 Z1406 83),Z5260,(R u83 Z1406 83),(R u83 Z1406 83)⟩,⟨Z2156,Z6388,Z2156,Z2156⟩,⟨(R u50 Z2960 50),Z7088,(R u50 Z2960 50),(R u50 Z2960 50)⟩⟩,⟨⟨(R Z562 u67 67),Z4762,(R Z7672 u85 85),(R Z562 u67 67)⟩,⟨(R u32 Z1579 32),Z5495,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u112 Z2274 112),(R Z6717 u68 68),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3140,(R Z7212 u74 74),Z3140,Z3140⟩⟩,⟨⟨Z747,Z4926,Z7764,Z747⟩,⟨Z1818,(R Z5956 u68 68),Z1818,Z1818⟩,⟨(R u112 Z2386 112),(R Z6805 u68 68),(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3378,(R Z7315 u118 118),Z3378,Z3378⟩⟩,⟨⟨(R (R Z1145 u85 85) u118 118),Z5115,(R (R Z1145 u85 85) u118 118),(R (R Z1145 u85 85) u118 118)⟩,⟨Z2009,(R (R Z6186 u74 74) u85 85),Z2009,Z2009⟩,⟨(R u116 Z2674 116),Z6929,(R u116 Z2674 116),(R u116 Z2674 116)⟩,⟨Z3613,(R Z7425 u85 85),Z3613,Z3613⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z3618,(R Z7431 u85 85),(R u65 Z23 65)⟩,⟨Z1164,Z5126,Z1164,Z1164⟩,⟨Z2016,(R Z6197 u74 74),Z2016,Z2016⟩,⟨(R u116 (R Z2680 u114 114) 116),Z6939,(R u116 (R Z2680 u114 114) 116),(R u116 (R Z2680 u114 114) 116)⟩⟩,⟨⟨Z328,Z3862,Z7530,Z328⟩,⟨(R u32 Z1426 32),Z5265,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2165,Z6398,Z2165,Z2165⟩,⟨Z2979,Z7094,Z2979,Z2979⟩⟩,⟨⟨Z581,Z4769,(R Z7682 u85 85),Z581⟩,⟨(R u96 Z1600 96),Z5505,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u112 Z2285 112),(R (R Z6726 u68 68) u118 118),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3152,(R (R Z7229 u74 74) u85 85),Z3152,Z3152⟩⟩,⟨⟨Z764,Z4935,Z7769,Z764⟩,⟨Z1845,(R Z5966 u68 68),Z1845,Z1845⟩,⟨Z2401,(R (R Z6822 u68 68) u85 85),Z2401,Z2401⟩,⟨Z3394,(R (R Z7332 u85 85) u89 89),Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u3 Z146 3),Z3668,Z7452,(R u3 Z146 3)⟩,⟨(R u32 Z1219 32),Z5166,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u48 Z2038 48),(R Z6250 u89 89),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z2795,(R Z6985 u89 89),Z2795,Z2795⟩⟩,⟨⟨Z372,Z3879,Z7549,Z372⟩,⟨Z1476,Z5307,Z1476,Z1476⟩,⟨Z2201,(R Z6520 u89 89),Z2201,Z2201⟩,⟨(R (R Z3021 u51 51) u57 57),(R Z7127 u89 89),(R (R Z3021 u51 51) u57 57),(R (R Z3021 u51 51) u57 57)⟩⟩,⟨⟨(R (R Z643 u5 5) u9 9),Z4806,(R Z7703 u89 89),(R (R Z643 u5 5) u9 9)⟩,⟨(R u96 Z1643 96),Z5607,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2315,(R (R (R Z6752 u68 68) u74 74) u85 85),Z2315,Z2315⟩,⟨Z3191,(R Z7248 u74 74),Z3191,Z3191⟩⟩,⟨⟨Z883,Z5001,(R Z7808 u118 118),Z883⟩,⟨Z1905,Z6030,Z1905,Z1905⟩,⟨(R u112 Z2433 112),(R Z6840 u68 68),(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3441,(R Z7350 u89 89),Z3441,Z3441⟩⟩⟩,⟨⟨⟨Z263,Z3716,(R Z7481 u118 118),Z263⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),Z5214,(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨(R u112 Z2074 112),Z6314,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z2829,Z7019,Z2829,Z2829⟩⟩,⟨⟨Z472,Z4212,(R (R Z7640 u85 85) u89 89),Z472⟩,⟨Z1519,Z5431,Z1519,Z1519⟩,⟨Z2228,Z6570,Z2228,Z2228⟩,⟨(R Z3051 u115 115),(R Z7153 u118 118),(R Z3051 u115 115),(R Z3051 u115 115)⟩⟩,⟨⟨Z669,Z4854,(R Z7727 u89 89),Z669⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5718,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2337,(R (R Z6774 u68 68) u118 118),Z2337,Z2337⟩,⟨Z3236,(R Z7269 u74 74),Z3236,Z3236⟩⟩,⟨⟨(R (R Z1014 u19 19) u52 52),Z5060,(R Z7848 u118 118),(R (R Z1014 u19 19) u52 52)⟩,⟨Z1946,(R Z6082 u118 118),Z1946,Z1946⟩,⟨(R u112 Z2473 112),(R Z6861 u68 68),(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3467,Z7368,Z3467,Z3467⟩⟩⟩,⟨⟨⟨Z293,Z3820,(R Z7512 u89 89),Z293⟩,⟨(R (R Z1358 u74 74) u89 89),Z5239,(R (R Z1358 u74 74) u89 89),(R (R Z1358 u74 74) u89 89)⟩,⟨Z2130,Z6362,Z2130,Z2130⟩,⟨(R u113 Z2921 113),Z7059,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u3 Z532 3),Z4746,(R Z7658 u85 85),(R u3 Z532 3)⟩,⟨(R u96 Z1558 96),Z5459,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u48 Z2247 48),Z6642,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3115,(R Z7192 u74 74),Z3115,Z3115⟩⟩,⟨⟨(R Z720 u74 74),Z4897,Z7747,(R Z720 u74 74)⟩,⟨Z1765,Z5849,Z1765,Z1765⟩,⟨(R u48 Z2359 48),(R Z6792 u68 68),(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3320,(R Z7302 u118 118),Z3320,Z3320⟩⟩,⟨⟨Z1101,Z5089,Z1101,Z1101⟩,⟨Z1978,(R Z6150 u118 118),Z1978,Z1978⟩,⟨(R u113 Z2518 113),(R Z6902 u74 74),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3543,Z7401,Z3543,Z3543⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u81 81),Z3637,(R Z7436 u89 89),(R (R (R u65 Z34 65) u67 67) u81 81)⟩,⟨Z1184,Z5138,Z1184,Z1184⟩,⟨Z2021,(R Z6206 u74 74),Z2021,Z2021⟩,⟨(R (R Z2731 u85 85) u118 118),Z6950,(R (R Z2731 u85 85) u118 118),(R (R Z2731 u85 85) u118 118)⟩⟩,⟨⟨Z342,Z3867,Z7535,Z342⟩,⟨(R u96 Z1440 96),Z5277,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2176,(R Z6458 u85 85),Z2176,Z2176⟩,⟨Z2991,(R Z7110 u85 85),Z2991,Z2991⟩⟩,⟨⟨(R (R Z612 u68 68) u74 74),Z4775,(R Z7689 u89 89),(R (R Z612 u68 68) u74 74)⟩,⟨(R u96 Z1605 96),Z5540,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨Z2295,(R Z6734 u68 68),Z2295,Z2295⟩,⟨Z3156,(R (R Z7234 u74 74) u85 85),Z3156,Z3156⟩⟩,⟨⟨Z773,Z4957,(R Z7777 u118 118),Z773⟩,⟨(R u116 Z1852 116),(R (R Z5982 u68 68) u85 85),(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨(R u48 Z2405 48),(R (R Z6827 u68 68) u85 85),(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3412,(R Z7336 u85 85),Z3412,Z3412⟩⟩⟩,⟨⟨⟨Z159,Z3677,Z7457,Z159⟩,⟨(R u96 Z1235 96),Z5183,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u48 Z2045 48),Z6266,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R (R Z2809 u51 51) u53 53),Z6997,(R (R Z2809 u51 51) u53 53),(R (R Z2809 u51 51) u53 53)⟩⟩,⟨⟨Z379,Z3883,(R Z7558 u118 118),Z379⟩,⟨Z1484,Z5312,Z1484,Z1484⟩,⟨Z2205,(R Z6530 u89 89),Z2205,Z2205⟩,⟨Z3028,(R Z7132 u118 118),Z3028,Z3028⟩⟩,⟨⟨Z648,Z4810,(R Z7708 u89 89),Z648⟩,⟨(R u96 Z1647 96),Z5635,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨Z2320,(R (R Z6756 u68 68) u74 74),Z2320,Z2320⟩,⟨(R Z3206 u118 118),(R Z7253 u74 74),(R Z3206 u118 118),(R Z3206 u118 118)⟩⟩,⟨⟨Z921,Z5011,Z7814,Z921⟩,⟨Z1920,Z6038,Z1920,Z1920⟩,⟨(R u112 Z2437 112),(R Z6845 u68 68),(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3449,Z7354,Z3449,Z3449⟩⟩⟩,⟨⟨⟨(R (R Z270 u2 2) u5 5),Z3735,Z7486,(R (R Z270 u2 2) u5 5)⟩,⟨Z1312,Z5221,Z1312,Z1312⟩,⟨Z2084,Z6322,Z2084,Z2084⟩,⟨(R Z2836 u115 115),(R Z7030 u118 118),(R Z2836 u115 115),(R Z2836 u115 115)⟩⟩,⟨⟨(R (R Z481 u2 2) u9 9),Z4248,(R Z7644 u85 85),(R (R Z481 u2 2) u9 9)⟩,⟨(R u32 Z1523 32),Z5435,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2232,(R Z6584 u118 118),Z2232,Z2232⟩,⟨(R Z3073 u52 52),(R (R Z7176 u74 74) u85 85),(R Z3073 u52 52),(R Z3073 u52 52)⟩⟩,⟨⟨Z677,Z4861,Z7733,Z677⟩,⟨Z1712,Z5743,Z1712,Z1712⟩,⟨Z2341,(R Z6778 u68 68),Z2341,Z2341⟩,⟨Z3260,(R Z7274 u74 74),Z3260,Z3260⟩⟩,⟨⟨(R u116 (R u83 Z1019 83) 116),Z5064,(R u116 (R u83 Z1019 83) 116),(R u116 (R u83 Z1019 83) 116)⟩,⟨Z1955,Z6098,Z1955,Z1955⟩,⟨(R u112 Z2477 112),(R (R Z6874 u68 68) u118 118),(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3510,(R Z7378 u118 118),Z3510,Z3510⟩⟩⟩,⟨⟨⟨Z297,Z3827,(R (R Z7517 u89 89) u118 118),Z297⟩,⟨Z1376,Z5243,Z1376,Z1376⟩,⟨Z2135,Z6367,Z2135,Z2135⟩,⟨(R u113 Z2933 113),Z7075,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z548,Z4755,(R Z7663 u85 85),Z548⟩,⟨Z1570,Z5468,Z1570,Z1570⟩,⟨(R u48 Z2254 48),(R Z6680 u118 118),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨(R (R Z3130 u53 53) u57 57),(R (R Z7203 u74 74) u85 85),(R (R Z3130 u53 53) u57 57),(R (R Z3130 u53 53) u57 57)⟩⟩,⟨⟨Z736,Z4906,Z7752,Z736⟩,⟨(R u3 Z1783 3),Z5871,(R u3 Z1783 3),(R u3 Z1783 3)⟩,⟨(R u48 Z2363 48),(R Z6797 u68 68),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3335,Z7306,Z3335,Z3335⟩⟩,⟨⟨Z1114,Z5101,Z1114,Z1114⟩,⟨Z1990,Z6166,Z1990,Z1990⟩,⟨(R u50 (R u49 Z2529 49) 50),(R Z6910 u74 74),(R u50 (R u49 Z2529 49) 50),(R u50 (R u49 Z2529 49) 50)⟩,⟨Z3559,(R Z7406 u118 118),Z3559,Z3559⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z87 u68 68) u74 74),Z3647,(R Z7442 u89 89),(R (R Z87 u68 68) u74 74)⟩,⟨(R Z1198 u85 85),Z5142,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨Z2025,(R Z6222 u74 74),Z2025,Z2025⟩,⟨Z2748,Z6956,Z2748,Z2748⟩⟩,⟨⟨(R Z349 u67 67),Z3871,Z7539,(R Z349 u67 67)⟩,⟨(R u96 Z1450 96),Z5289,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R Z2185 u74 74),(R Z6490 u85 85),(R Z2185 u74 74),(R Z2185 u74 74)⟩,⟨(R Z2997 u114 114),(R Z7117 u85 85),(R Z2997 u114 114),(R Z2997 u114 114)⟩⟩,⟨⟨(R (R Z617 u68 68) u74 74),Z4782,(R Z7694 u89 89),(R (R Z617 u68 68) u74 74)⟩,⟨(R u32 Z1627 32),Z5572,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨Z2307,(R Z6739 u68 68),Z2307,Z2307⟩,⟨Z3166,(R (R Z7238 u74 74) u89 89),Z3166,Z3166⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4979,(R Z7789 u118 118),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1871,(R Z5994 u68 68),Z1871,Z1871⟩,⟨(R u48 Z2409 48),(R (R Z6831 u68 68) u89 89),(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3418,(R Z7341 u85 85),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3697,(R Z7463 u118 118),(R u65 Z227 65)⟩,⟨(R u96 Z1242 96),Z5189,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u112 Z2058 112),Z6282,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z2815,Z7001,Z2815,Z2815⟩⟩,⟨⟨Z403,Z3984,Z7563,Z403⟩,⟨Z1502,Z5342,Z1502,Z1502⟩,⟨Z2214,Z6542,Z2214,Z2214⟩,⟨Z3035,Z7136,Z3035,Z3035⟩⟩,⟨⟨Z656,Z4825,(R (R Z7713 u89 89) u118 118),Z656⟩,⟨(R u96 Z1651 96),Z5692,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨Z2329,(R (R Z6761 u68 68) u74 74),Z2329,Z2329⟩,⟨Z3222,(R Z7258 u74 74),Z3222,Z3222⟩⟩,⟨⟨(R (R Z933 u81 81) u114 114),Z5016,(R Z7825 u118 118),(R (R Z933 u81 81) u114 114)⟩,⟨Z1925,Z6048,Z1925,Z1925⟩,⟨(R u48 Z2459 48),(R (R Z6851 u68 68) u118 118),(R u48 Z2459 48),(R u48 Z2459 48)⟩,⟨Z3455,Z7359,Z3455,Z3455⟩⟩⟩,⟨⟨⟨Z284,Z3758,(R Z7503 u85 85),Z284⟩,⟨Z1317,Z5230,Z1317,Z1317⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),Z6338,(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨Z2843,(R Z7045 u74 74),Z2843,Z2843⟩⟩,⟨⟨(R u3 Z517 3),Z4720,(R Z7649 u85 85),(R u3 Z517 3)⟩,⟨(R u32 Z1534 32),Z5439,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2236,Z6598,Z2236,Z2236⟩,⟨(R u116 Z3080 116),(R Z7180 u74 74),(R u116 Z3080 116),(R u116 Z3080 116)⟩⟩,⟨⟨Z692,Z4871,Z7738,Z692⟩,⟨Z1749,Z5749,Z1749,Z1749⟩,⟨Z2345,(R Z6783 u68 68),Z2345,Z2345⟩,⟨(R u48 (R u32 Z3274 32) 48),(R (R Z7286 u74 74) u118 118),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨(R u116 Z1030 116),Z5068,(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨Z1968,Z6110,Z1968,Z1968⟩,⟨(R u112 Z2481 112),(R Z6878 u68 68),(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3519,(R Z7389 u118 118),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u3 Z305 3),Z3832,(R Z7521 u89 89),(R u3 Z305 3)⟩,⟨(R u83 Z1395 83),Z5257,(R u83 Z1395 83),(R u83 Z1395 83)⟩,⟨Z2144,(R Z6382 u118 118),Z2144,Z2144⟩,⟨(R u50 Z2957 50),Z7085,(R u50 Z2957 50),(R u50 Z2957 50)⟩⟩,⟨⟨Z557,Z4759,(R (R Z7668 u85 85) u118 118),Z557⟩,⟨(R u32 Z1575 32),Z5480,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u48 Z2261 48),Z6702,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3134,(R Z7207 u74 74),Z3134,Z3134⟩⟩,⟨⟨Z740,Z4912,(R Z7761 u118 118),Z740⟩,⟨(R (R Z1814 u67 67) u115 115),Z5951,(R (R Z1814 u67 67) u115 115),(R (R Z1814 u67 67) u115 115)⟩,⟨(R u112 Z2377 112),(R Z6802 u68 68),(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3343,Z7311,Z3343,Z3343⟩⟩,⟨⟨(R Z1142 u85 85),Z5106,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨Z2002,(R Z6176 u74 74),Z2002,Z2002⟩,⟨(R u116 Z2671 116),Z6923,(R u116 Z2671 116),(R u116 Z2671 116)⟩,⟨Z3574,Z7410,Z3574,Z3574⟩⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z99 1) 3),Z3661,(R Z7448 u118 118),(R u3 (R u1 Z99 1) 3)⟩,⟨(R u32 Z1210 32),Z5146,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z2029,(R Z6230 u74 74),Z2029,Z2029⟩,⟨(R u50 Z2753 50),(R (R Z6977 u85 85) u118 118),(R u50 Z2753 50),(R u50 Z2753 50)⟩⟩,⟨⟨Z356,Z3875,Z7544,Z356⟩,⟨(R u96 Z1457 96),Z5303,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2189,(R Z6506 u89 89),Z2189,Z2189⟩,⟨Z3006,(R Z7121 u89 89),Z3006,Z3006⟩⟩,⟨⟨Z628,Z4802,(R Z7698 u89 89),Z628⟩,⟨(R u32 Z1636 32),Z5597,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨Z2311,(R Z6746 u68 68),Z2311,Z2311⟩,⟨Z3181,(R (R (R Z7243 u74 74) u89 89) u118 118),Z3181,Z3181⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4985,Z7795,(R u112 (R u96 Z813 96) 112)⟩,⟨(R (R (R Z1896 u5 5) u33 33) u53 53),(R Z6018 u68 68),(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R (R Z1896 u5 5) u33 33) u53 53)⟩,⟨(R u112 Z2429 112),(R (R Z6836 u68 68) u89 89),(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3434,(R Z7345 u89 89),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R Z244 u85 85),Z3704,Z7472,(R Z244 u85 85)⟩,⟨Z1255,Z5208,Z1255,Z1255⟩,⟨(R u112 Z2067 112),Z6294,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z2822,Z7009,Z2822,Z2822⟩⟩,⟨⟨(R u65 Z447 65),Z4148,(R (R Z7635 u85 85) u89 89),(R u65 Z447 65)⟩,⟨(R Z1515 u89 89),Z5414,(R Z1515 u89 89),(R Z1515 u89 89)⟩,⟨Z2223,Z6556,Z2223,Z2223⟩,⟨(R Z3046 u115 115),Z7145,(R Z3046 u115 115),(R Z3046 u115 115)⟩⟩,⟨⟨Z665,Z4848,(R (R Z7723 u89 89) u118 118),Z665⟩,⟨(R u96 Z1655 96),Z5707,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨Z2333,(R Z6769 u68 68),Z2333,Z2333⟩,⟨Z3232,(R Z7263 u74 74),Z3232,Z3232⟩⟩,⟨⟨(R (R u83 (R (R Z985 u67 67) u81 81) 83) u115 115),Z5053,(R Z7843 u118 118),(R (R u83 (R (R Z985 u67 67) u81 81) 83) u115 115)⟩,⟨Z1932,Z6062,Z1932,Z1932⟩,⟨(R u48 Z2466 48),(R Z6856 u68 68),(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3462,Z7363,Z3462,Z3462⟩⟩⟩,⟨⟨⟨Z289,Z3762,(R Z7508 u85 85),Z289⟩,⟨(R (R Z1354 u74 74) u89 89),Z5234,(R (R Z1354 u74 74) u89 89),(R (R Z1354 u74 74) u89 89)⟩,⟨Z2115,(R Z6354 u85 85),Z2115,Z2115⟩,⟨(R u116 Z2872 116),Z7054,(R u116 Z2872 116),(R u116 Z2872 116)⟩⟩,⟨⟨Z522,Z4741,(R Z7653 u85 85),Z522⟩,⟨(R u96 Z1548 96),Z5453,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2240,(R Z6634 u118 118),Z2240,Z2240⟩,⟨Z3101,(R Z7185 u74 74),Z3101,Z3101⟩⟩,⟨⟨Z705,Z4881,(R Z7743 u118 118),Z705⟩,⟨(R Z1759 u114 114),Z5790,(R Z1759 u114 114),(R Z1759 u114 114)⟩,⟨(R u48 Z2349 48),(R (R Z6788 u68 68) u118 118),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨(R u112 (R u96 Z3300 96) 112),(R Z7295 u85 85),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨(R (R (R Z1068 u5 5) u17 17) u53 53),Z5072,(R (R (R Z1068 u5 5) u17 17) u53 53),(R (R (R Z1068 u5 5) u17 17) u53 53)⟩,⟨(R Z1974 u118 118),Z6130,(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨(R u112 Z2485 112),Z6891,(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3525,Z7394,Z3525,Z3525⟩⟩⟩,⟨⟨⟨Z310,Z3858,(R Z7526 u118 118),Z310⟩,⟨(R Z1409 u89 89),Z5261,(R Z1409 u89 89),(R Z1409 u89 89)⟩,⟨Z2158,Z6389,Z2158,Z2158⟩,⟨Z2965,(R Z7090 u118 118),Z2965,Z2965⟩⟩,⟨⟨(R Z563 u67 67),Z4763,(R (R Z7678 u85 85) u118 118),(R Z563 u67 67)⟩,⟨(R u32 Z1580 32),Z5498,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u112 Z2275 112),(R Z6721 u68 68),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3141,(R Z7213 u74 74),Z3141,Z3141⟩⟩,⟨⟨Z748,Z4927,Z7765,Z748⟩,⟨Z1822,(R Z5958 u68 68),Z1822,Z1822⟩,⟨(R u112 Z2387 112),(R (R (R Z6818 u68 68) u85 85) u89 89),(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3380,Z7316,Z3380,Z3380⟩⟩,⟨⟨(R (R Z1146 u85 85) u118 118),Z5116,(R (R Z1146 u85 85) u118 118),(R (R Z1146 u85 85) u118 118)⟩,⟨Z2010,(R (R Z6188 u74 74) u85 85),Z2010,Z2010⟩,⟨(R u116 (R (R Z2675 u114 114) u115 115) 116),Z6931,(R u116 (R (R Z2675 u114 114) u115 115) 116),(R u116 (R (R Z2675 u114 114) u115 115) 116)⟩,⟨Z3614,(R Z7426 u85 85),Z3614,Z3614⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z28 65),Z3619,(R Z7433 u85 85),(R u65 Z28 65)⟩,⟨(R Z1173 u19 19),Z5127,(R Z1173 u19 19),(R Z1173 u19 19)⟩,⟨Z2018,(R Z6198 u74 74),Z2018,Z2018⟩,⟨(R u113 Z2718 113),(R Z6941 u118 118),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z334,Z3863,Z7531,Z334⟩,⟨(R u32 Z1430 32),Z5266,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2167,Z6400,Z2167,Z2167⟩,⟨Z2984,(R (R Z7107 u85 85) u89 89),Z2984,Z2984⟩⟩,⟨⟨Z588,Z4771,(R Z7686 u85 85),Z588⟩,⟨(R u96 Z1601 96),Z5508,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u112 Z2286 112),(R Z6730 u68 68),(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3153,(R (R Z7230 u74 74) u85 85),Z3153,Z3153⟩⟩,⟨⟨Z765,Z4942,(R Z7771 u118 118),Z765⟩,⟨Z1846,(R Z5970 u68 68),Z1846,Z1846⟩,⟨(R u48 Z2402 48),(R (R (R Z6824 u68 68) u85 85) u118 118),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3395,(R Z7333 u85 85),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u3 Z147 3),Z3670,Z7453,(R u3 Z147 3)⟩,⟨(R u32 Z1221 32),Z5167,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u48 Z2039 48),Z6254,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z2796,(R (R Z6987 u89 89) u118 118),Z2796,Z2796⟩⟩,⟨⟨Z375,Z3880,Z7550,Z375⟩,⟨Z1479,Z5308,Z1479,Z1479⟩,⟨Z2202,(R Z6522 u89 89),Z2202,Z2202⟩,⟨(R (R Z3023 u51 51) u57 57),Z7128,(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩⟩,⟨⟨(R (R Z644 u5 5) u9 9),Z4807,(R Z7704 u89 89),(R (R Z644 u5 5) u9 9)⟩,⟨(R u96 Z1644 96),Z5609,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2317,(R (R (R Z6753 u68 68) u74 74) u89 89),Z2317,Z2317⟩,⟨Z3194,(R Z7249 u74 74),Z3194,Z3194⟩⟩,⟨⟨(R u50 Z901 50),Z5002,(R Z7809 u118 118),(R u50 Z901 50)⟩,⟨Z1911,(R Z6034 u74 74),Z1911,Z1911⟩,⟨(R u112 Z2434 112),(R Z6841 u68 68),(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3445,(R Z7351 u89 89),Z3445,Z3445⟩⟩⟩,⟨⟨⟨Z267,Z3719,(R Z7482 u118 118),Z267⟩,⟨Z1307,Z5217,Z1307,Z1307⟩,⟨(R u112 Z2076 112),Z6315,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z2833,(R Z7027 u118 118),Z2833,Z2833⟩⟩,⟨⟨Z475,Z4224,(R (R Z7641 u85 85) u89 89),Z475⟩,⟨(R u32 Z1520 32),Z5432,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2229,Z6574,Z2229,Z2229⟩,⟨Z3052,(R Z7164 u118 118),Z3052,Z3052⟩⟩,⟨⟨Z670,Z4857,(R Z7729 u89 89),Z670⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5727,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2338,(R Z6775 u68 68),Z2338,Z2338⟩,⟨Z3248,(R Z7270 u74 74),Z3248,Z3248⟩⟩,⟨⟨(R Z1015 u52 52),Z5061,Z7850,(R Z1015 u52 52)⟩,⟨Z1950,(R Z6084 u118 118),Z1950,Z1950⟩,⟨(R u112 Z2474 112),(R Z6862 u68 68),(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3488,Z7369,Z3488,Z3488⟩⟩⟩,⟨⟨⟨Z294,Z3823,(R Z7513 u89 89),Z294⟩,⟨(R Z1359 u74 74),Z5240,(R Z1359 u74 74),(R Z1359 u74 74)⟩,⟨Z2131,Z6363,Z2131,Z2131⟩,⟨(R u113 Z2924 113),Z7067,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z541,Z4751,(R Z7659 u85 85),Z541⟩,⟨(R u96 Z1559 96),Z5460,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u48 Z2248 48),Z6644,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3121,(R Z7193 u74 74),Z3121,Z3121⟩⟩,⟨⟨(R Z723 u74 74),Z4900,(R Z7749 u118 118),(R Z723 u74 74)⟩,⟨Z1770,Z5859,Z1770,Z1770⟩,⟨(R u48 Z2360 48),(R (R Z6794 u68 68) u85 85),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3328,Z7303,Z3328,Z3328⟩⟩,⟨⟨Z1102,Z5091,Z1102,Z1102⟩,⟨Z1980,(R Z6152 u118 118),Z1980,Z1980⟩,⟨(R (R (R u113 (R Z2521 u81 81) 113) u114 114) u115 115),(R Z6903 u74 74),(R (R (R u113 (R Z2521 u81 81) 113) u114 114) u115 115),(R (R (R u113 (R Z2521 u81 81) 113) u114 114) u115 115)⟩,⟨Z3553,Z7402,Z3553,Z3553⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z3639,(R Z7437 u89 89),(R u65 Z67 65)⟩,⟨(R u83 Z1191 83),Z5139,(R u83 Z1191 83),(R u83 Z1191 83)⟩,⟨Z2022,(R Z6207 u74 74),Z2022,Z2022⟩,⟨(R u50 Z2745 50),Z6951,(R u50 Z2745 50),(R u50 Z2745 50)⟩⟩,⟨⟨Z346,Z3868,Z7536,Z346⟩,⟨(R u96 Z1444 96),Z5281,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2179,(R Z6466 u85 85),Z2179,Z2179⟩,⟨(R Z2993 u114 114),(R Z7111 u85 85),(R Z2993 u114 114),(R Z2993 u114 114)⟩⟩,⟨⟨(R (R Z613 u68 68) u74 74),Z4776,(R Z7690 u89 89),(R (R Z613 u68 68) u74 74)⟩,⟨(R u96 Z1606 96),Z5541,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨Z2300,(R (R Z6736 u68 68) u85 85),Z2300,Z2300⟩,⟨Z3157,(R (R Z7235 u74 74) u85 85),Z3157,Z3157⟩⟩,⟨⟨Z774,Z4959,Z7781,Z774⟩,⟨(R u116 Z1856 116),(R (R Z5986 u68 68) u89 89),(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨(R u48 Z2406 48),(R (R Z6828 u68 68) u85 85),(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3413,(R (R Z7338 u85 85) u118 118),Z3413,Z3413⟩⟩⟩,⟨⟨⟨Z161,Z3679,Z7458,Z161⟩,⟨(R u96 Z1236 96),Z5184,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u48 Z2047 48),(R Z6274 u118 118),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R (R Z2810 u51 51) u53 53),Z6998,(R (R Z2810 u51 51) u53 53),(R (R Z2810 u51 51) u53 53)⟩⟩,⟨⟨Z382,Z3884,(R Z7559 u118 118),Z382⟩,⟨Z1485,Z5314,Z1485,Z1485⟩,⟨Z2206,Z6534,Z2206,Z2206⟩,⟨Z3029,Z7133,Z3029,Z3029⟩⟩,⟨⟨Z650,Z4811,(R Z7709 u89 89),Z650⟩,⟨(R u96 Z1648 96),Z5649,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨Z2326,(R (R Z6757 u68 68) u74 74),Z2326,Z2326⟩,⟨(R Z3208 u118 118),(R Z7255 u74 74),(R Z3208 u118 118),(R Z3208 u118 118)⟩⟩,⟨⟨Z923,Z5013,Z7816,Z923⟩,⟨Z1922,Z6040,Z1922,Z1922⟩,⟨(R u48 Z2456 48),(R Z6846 u68 68),(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3451,Z7355,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R (R Z272 u2 2) u5 5),Z3739,Z7488,(R (R Z272 u2 2) u5 5)⟩,⟨Z1313,Z5222,Z1313,Z1313⟩,⟨(R (R Z2105 u9 9) u33 33),Z6324,(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,⟨(R Z2838 u115 115),Z7031,(R Z2838 u115 115),(R Z2838 u115 115)⟩⟩,⟨⟨(R (R Z483 u2 2) u9 9),Z4320,(R Z7645 u85 85),(R (R Z483 u2 2) u9 9)⟩,⟨(R u32 Z1531 32),Z5436,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2233,Z6586,Z2233,Z2233⟩,⟨Z3075,(R (R Z7177 u74 74) u89 89),Z3075,Z3075⟩⟩,⟨⟨Z678,Z4862,Z7734,Z678⟩,⟨Z1723,Z5744,Z1723,Z1723⟩,⟨Z2342,(R Z6779 u68 68),Z2342,Z2342⟩,⟨Z3261,(R (R Z7283 u74 74) u118 118),Z3261,Z3261⟩⟩,⟨⟨(R u116 (R u83 Z1022 83) 116),Z5065,(R u116 (R u83 Z1022 83) 116),(R u116 (R u83 Z1022 83) 116)⟩,⟨Z1957,(R Z6102 u74 74),Z1957,Z1957⟩,⟨(R u112 Z2478 112),(R (R Z6875 u68 68) u118 118),(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3512,Z7380,Z3512,Z3512⟩⟩⟩,⟨⟨⟨Z298,Z3829,(R Z7518 u89 89),Z298⟩,⟨Z1383,Z5247,Z1383,Z1383⟩,⟨Z2136,Z6368,Z2136,Z2136⟩,⟨(R u113 Z2936 113),Z7079,(R u113 Z2936 113),(R u113 Z2936 113)⟩⟩,⟨⟨Z550,Z4756,(R Z7664 u85 85),Z550⟩,⟨Z1572,Z5469,Z1572,Z1572⟩,⟨(R u48 Z2255 48),(R Z6684 u118 118),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨(R (R Z3131 u53 53) u57 57),(R (R Z7204 u74 74) u89 89),(R (R Z3131 u53 53) u57 57),(R (R Z3131 u53 53) u57 57)⟩⟩,⟨⟨Z737,Z4908,Z7753,Z737⟩,⟨(R (R Z1786 u33 33) u51 51),Z5883,(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,⟨(R u48 Z2364 48),(R Z6798 u68 68),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3337,(R Z7308 u85 85),Z3337,Z3337⟩⟩,⟨⟨Z1121,Z5103,Z1121,Z1121⟩,⟨Z1991,(R Z6170 u74 74),Z1991,Z1991⟩,⟨(R u50 (R u49 Z2530 49) 50),(R Z6916 u74 74),(R u50 (R u49 Z2530 49) 50),(R u50 (R u49 Z2530 49) 50)⟩,⟨Z3560,Z7407,Z3560,Z3560⟩⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z89 1) 3),Z3649,Z7444,(R u3 (R u1 Z89 1) 3)⟩,⟨(R u32 Z1203 32),Z5143,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z2026,(R Z6224 u74 74),Z2026,Z2026⟩,⟨Z2749,(R Z6972 u85 85),Z2749,Z2749⟩⟩,⟨⟨(R Z351 u67 67),Z3872,(R Z7541 u118 118),(R Z351 u67 67)⟩,⟨(R u96 Z1451 96),Z5290,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R Z2186 u74 74),(R Z6494 u89 89),(R Z2186 u74 74),(R Z2186 u74 74)⟩,⟨(R Z2998 u114 114),(R Z7118 u89 89),(R Z2998 u114 114),(R Z2998 u114 114)⟩⟩,⟨⟨Z618,Z4783,(R Z7695 u89 89),Z618⟩,⟨(R u32 Z1628 32),Z5583,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨Z2308,(R (R Z6743 u68 68) u118 118),Z2308,Z2308⟩,⟨Z3167,(R (R Z7239 u74 74) u89 89),Z3167,Z3167⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4980,(R Z7790 u118 118),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1873,(R Z5998 u68 68),Z1873,Z1873⟩,⟨(R u48 Z2410 48),(R (R Z6832 u68 68) u89 89),(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3420,(R Z7342 u85 85),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3699,(R Z7469 u118 118),(R u65 Z231 65)⟩,⟨(R u96 Z1244 96),Z5197,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u112 Z2061 112),Z6284,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z2816,Z7002,Z2816,Z2816⟩⟩,⟨⟨(R Z404 u68 68),Z4008,Z7565,(R Z404 u68 68)⟩,⟨Z1508,Z5362,Z1508,Z1508⟩,⟨Z2217,(R Z6550 u118 118),Z2217,Z2217⟩,⟨Z3037,(R Z7140 u118 118),Z3037,Z3037⟩⟩,⟨⟨Z657,Z4828,(R Z7714 u89 89),Z657⟩,⟨(R u96 Z1652 96),Z5697,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨Z2330,(R Z6765 u68 68),Z2330,Z2330⟩,⟨Z3223,(R (R Z7260 u74 74) u118 118),Z3223,Z3223⟩⟩,⟨⟨(R (R Z934 u81 81) u114 114),Z5030,(R Z7826 u118 118),(R (R Z934 u81 81) u114 114)⟩,⟨Z1927,(R Z6054 u85 85),Z1927,Z1927⟩,⟨(R u48 Z2461 48),(R Z6852 u68 68),(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3456,Z7360,Z3456,Z3456⟩⟩⟩,⟨⟨⟨Z285,Z3759,(R Z7504 u85 85),Z285⟩,⟨Z1327,Z5231,Z1327,Z1327⟩,⟨Z2110,Z6342,Z2110,Z2110⟩,⟨Z2844,(R (R Z7048 u74 74) u118 118),Z2844,Z2844⟩⟩,⟨⟨Z518,Z4733,(R Z7650 u85 85),Z518⟩,⟨(R u32 Z1535 32),Z5440,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2237,Z6599,Z2237,Z2237⟩,⟨Z3081,(R Z7181 u74 74),Z3081,Z3081⟩⟩,⟨⟨Z694,Z4874,Z7739,Z694⟩,⟨Z1751,Z5753,Z1751,Z1751⟩,⟨Z2346,(R Z6784 u68 68),Z2346,Z2346⟩,⟨(R u48 (R u32 Z3280 32) 48),(R Z7287 u74 74),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨Z1044,Z5069,Z1044,Z1044⟩,⟨(R Z1971 u118 118),Z6114,(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨(R u112 Z2482 112),(R Z6879 u68 68),(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3521,(R Z7390 u118 118),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u3 Z307 3),Z3852,Z7522,(R u3 Z307 3)⟩,⟨(R u83 Z1403 83),Z5258,(R u83 Z1403 83),(R u83 Z1403 83)⟩,⟨Z2145,(R Z6384 u118 118),Z2145,Z2145⟩,⟨Z2958,Z7086,Z2958,Z2958⟩⟩,⟨⟨(R Z559 u67 67),Z4760,(R Z7669 u85 85),(R Z559 u67 67)⟩,⟨(R u32 Z1576 32),Z5483,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u112 Z2269 112),Z6710,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3137,(R Z7208 u74 74),Z3137,Z3137⟩⟩,⟨⟨Z745,Z4916,(R Z7762 u118 118),Z745⟩,⟨(R (R Z1815 u67 67) u115 115),(R Z5954 u68 68),(R (R Z1815 u67 67) u115 115),(R (R Z1815 u67 67) u115 115)⟩,⟨(R u112 Z2378 112),(R Z6803 u68 68),(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3372,Z7312,Z3372,Z3372⟩⟩,⟨⟨(R (R Z1143 u85 85) u118 118),Z5107,(R (R Z1143 u85 85) u118 118),(R (R Z1143 u85 85) u118 118)⟩,⟨Z2004,(R Z6178 u74 74),Z2004,Z2004⟩,⟨(R u116 Z2672 116),Z6924,(R u116 Z2672 116),(R u116 Z2672 116)⟩,⟨Z3589,(R (R Z7423 u85 85) u89 89),Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z101 1) 3),Z3663,Z7449,(R u3 (R u1 Z101 1) 3)⟩,⟨(R u32 Z1215 32),Z5147,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2030,Z6234,Z2030,Z2030⟩,⟨Z2754,(R Z6982 u89 89),Z2754,Z2754⟩⟩,⟨⟨Z359,Z3876,Z7545,Z359⟩,⟨(R u96 Z1458 96),Z5304,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2192,(R (R Z6514 u89 89) u118 118),Z2192,Z2192⟩,⟨Z3009,(R (R Z7123 u89 89) u118 118),Z3009,Z3009⟩⟩,⟨⟨Z634,Z4803,(R (R Z7700 u89 89) u118 118),Z634⟩,⟨(R u32 Z1638 32),Z5601,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨Z2312,(R Z6747 u68 68),Z2312,Z2312⟩,⟨Z3182,(R (R Z7244 u74 74) u89 89),Z3182,Z3182⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4986,(R Z7798 u118 118),(R u112 (R u96 Z819 96) 112)⟩,⟨(R (R (R Z1897 u5 5) u33 33) u53 53),(R Z6020 u68 68),(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R (R Z1897 u5 5) u33 33) u53 53)⟩,⟨(R u112 Z2430 112),(R (R Z6837 u68 68) u89 89),(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3436,(R Z7346 u89 89),Z3436,Z3436⟩⟩⟩,⟨⟨⟨Z247,Z3706,Z7473,Z247⟩,⟨(R (R Z1275 u9 9) u17 17),Z5209,(R (R Z1275 u9 9) u17 17),(R (R Z1275 u9 9) u17 17)⟩,⟨(R u112 Z2070 112),(R Z6302 u85 85),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z2823,(R Z7011 u118 118),Z2823,Z2823⟩⟩,⟨⟨(R u65 Z450 65),Z4172,(R (R Z7636 u85 85) u89 89),(R u65 Z450 65)⟩,⟨(R Z1516 u85 85),Z5418,(R Z1516 u85 85),(R Z1516 u85 85)⟩,⟨Z2224,Z6558,Z2224,Z2224⟩,⟨(R Z3047 u115 115),(R Z7147 u118 118),(R Z3047 u115 115),(R Z3047 u115 115)⟩⟩,⟨⟨Z666,Z4850,(R (R Z7724 u89 89) u118 118),Z666⟩,⟨(R u96 Z1656 96),Z5711,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨Z2334,(R Z6770 u68 68),Z2334,Z2334⟩,⟨Z3233,(R Z7264 u74 74),Z3233,Z3233⟩⟩,⟨⟨(R (R u83 (R (R Z986 u67 67) u81 81) 83) u115 115),Z5057,(R Z7844 u118 118),(R (R u83 (R (R Z986 u67 67) u81 81) 83) u115 115)⟩,⟨Z1934,Z6066,Z1934,Z1934⟩,⟨(R u48 Z2467 48),(R (R Z6858 u68 68) u118 118),(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨Z3463,(R Z7365 u118 118),Z3463,Z3463⟩⟩⟩,⟨⟨⟨Z290,Z3763,(R Z7509 u85 85),Z290⟩,⟨(R Z1355 u89 89),Z5235,(R Z1355 u89 89),(R Z1355 u89 89)⟩,⟨Z2116,(R Z6356 u85 85),Z2116,Z2116⟩,⟨(R u116 Z2873 116),(R Z7056 u85 85),(R u116 Z2873 116),(R u116 Z2873 116)⟩⟩,⟨⟨(R u3 Z529 3),Z4742,(R (R Z7655 u85 85) u118 118),(R u3 Z529 3)⟩,⟨(R u96 Z1549 96),Z5454,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2241,(R Z6636 u118 118),Z2241,Z2241⟩,⟨Z3105,(R Z7187 u74 74),Z3105,Z3105⟩⟩,⟨⟨Z706,Z4884,Z7744,Z706⟩,⟨(R Z1761 u114 114),Z5813,(R Z1761 u114 114),(R Z1761 u114 114)⟩,⟨(R u48 Z2350 48),(R Z6789 u68 68),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨(R u112 (R u96 Z3306 96) 112),Z7297,(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨Z1095,Z5077,Z1095,Z1095⟩,⟨(R Z1975 u118 118),Z6134,(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R u112 Z2487 112),Z6893,(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3531,Z7396,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u3 Z318 3),Z3859,Z7527,(R u3 Z318 3)⟩,⟨(R u32 Z1419 32),Z5262,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2159,Z6390,Z2159,Z2159⟩,⟨Z2973,Z7091,Z2973,Z2973⟩⟩,⟨⟨(R Z564 u67 67),Z4764,(R (R Z7679 u85 85) u118 118),(R Z564 u67 67)⟩,⟨(R u32 Z1581 32),Z5499,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u112 Z2279 112),(R Z6722 u68 68),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3145,(R Z7214 u74 74),Z3145,Z3145⟩⟩,⟨⟨Z749,Z4930,Z7766,Z749⟩,⟨Z1840,(R (R Z5962 u68 68) u74 74),Z1840,Z1840⟩,⟨(R u112 Z2388 112),(R (R Z6819 u68 68) u85 85),(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3384,Z7317,Z3384,Z3384⟩⟩,⟨⟨(R Z1147 u118 118),Z5117,(R Z1147 u118 118),(R Z1147 u118 118)⟩,⟨Z2013,(R (R Z6190 u74 74) u89 89),Z2013,Z2013⟩,⟨(R u116 (R (R Z2676 u114 114) u115 115) 116),Z6932,(R u116 (R (R Z2676 u114 114) u115 115) 116),(R u116 (R (R Z2676 u114 114) u115 115) 116)⟩,⟨Z3615,(R Z7427 u85 85),Z3615,Z3615⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37371 ok37371)
