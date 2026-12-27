import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1_H3_R1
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
private def s29952 : Store4 := (node (node (node (node (node (node (lf 22541666230281) (lf 9297996769550045495326) (lf 22541666230281) (lf 22541666230281)) (node (lf 103366442524850) (lf 1125988427864424474) (lf 103366442524850) (lf 103366442524850)) (node (lf 135804250415303) (lf 115456103563276) (lf 135804250415303) (lf 135804250415303)) (node (lf 139105067245789) (lf 84669778198554) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 963870386419859607) (lf 9372080995515052818484) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 103916399648939) (lf 891810593559330866) (lf 103916399648939) (lf 103916399648939)) (node (lf 6241869853) (lf 945833994321805326) (lf 6241869853) (lf 6241869853)) (node (lf 3457353) (lf 7305676356389798494246) (lf 3457353) (lf 3457353))) (node (node (lf 8191210140627843104918) (lf 88520216551438) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 2105535) (lf 2416017416) (lf 2105535) (lf 2105535)) (node (lf 1892519) (lf 7248363540) (lf 1892519) (lf 1892519)) (node (lf 6862900443329807499280) (lf 97863917453362) (lf 6862900443329807499280) (lf 6862900443329807499280))) (node (node (lf 12617908397) (lf 945844441963970574) (lf 12617908397) (lf 12617908397)) (node (lf 114912858267791) (lf 1126015363751493640) (lf 114912858267791) (lf 114912858267791)) (node (lf 2023543) (lf 82470620446742) (lf 2023543) (lf 2023543)) (node (lf 7600770212876601507868) (lf 1126035154961088620) (lf 7600770212876601507868) (lf 7600770212876601507868)))) (node (node (node (lf 1171471) (lf 8043618178033072422952) (lf 1171471) (lf 1171471)) (node (lf 101717107957911) (lf 115454224138273) (lf 101717107957911) (lf 101717107957911)) (node (lf 9076798001593970114710) (lf 675618016813301774) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 9445881521099733975230) (lf 91266847391780) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 32437673631771) (lf 9298239977124063477814) (lf 32437673631771) (lf 32437673631771)) (node (lf 9224227824150620029082) (lf 1157540566243360838) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 6376087639) (lf 82470620020756) (lf 6376087639) (lf 6376087639)) (node (lf 3539297) (lf 1098969576329019430) (lf 3539297) (lf 3539297))) (node (node (lf 28590255439909) (lf 108862456250376) (lf 28590255439909) (lf 28590255439909)) (node (lf 14228750536) (lf 801725399422943240) (lf 14228750536) (lf 14228750536)) (node (lf 8389533805) (lf 137447141654548) (lf 8389533805) (lf 8389533805)) (node (lf 8043618164838932889616) (lf 9224471013028577312818) (lf 8043618164838932889616) (lf 8043618164838932889616))) (node (node (lf 105015105904783) (lf 141300532297748) (lf 105015105904783) (lf 105015105904783)) (node (lf 16174948559) (lf 82468338319372) (lf 16174948559) (lf 16174948559)) (node (lf 135805189939383) (lf 9076897045045469675542) (lf 135805189939383) (lf 135805189939383)) (lf 7600842270470639566876))) (node (node (node (lf 9346855575561) (lf 9371873825534146887724) (lf 9346855575561) (lf 9346855575561)) (node (lf 9076653869361651826838) (lf 1157518573862993958) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 16711885013) (lf 945833992576598030) (lf 16711885013) (lf 16711885013)) (node (lf 3547567) (lf 97863783039012) (lf 3547567) (lf 3547567))) (node (node (lf 15944730714125) (lf 9372026963314640552008) (lf 15944730714125) (lf 15944730714125)) (node (lf 16980091067) (lf 134151224066122) (lf 16980091067) (lf 16980091067)) (node (lf 14966972575) (lf 7248052244) (lf 14966972575) (lf 14966972575)) (node (lf 3473789) (lf 9076689890457726533674) (lf 3473789) (lf 3473789))) (node (node (lf 31338833174565) (lf 10804822028) (lf 31338833174565) (lf 31338833174565)) (node (lf 48933166964745) (lf 945847186716147720) (lf 48933166964745) (lf 48933166964745)) (node (lf 69276682272814) (lf 891795194289356822) (lf 69276682272814) (lf 69276682272814)) (node (lf 6198817661073102192664) (lf 9076897071433748742214) (lf 6198817661073102192664) (lf 6198817661073102192664))) (node (node (lf 11879702697) (lf 891801246972297238) (lf 11879702697) (lf 11879702697)) (node (lf 1089990970954121427) (lf 765703198936973324) (lf 1089990970954121427) (lf 1089990970954121427)) (node (lf 16712114361) (lf 747682207921127450) (lf 16712114361) (lf 16712114361)) (lf 9371783744745506291740))) (node (node (node (lf 1237015) (lf 9150512897748741242926) (lf 1237015) (lf 1237015)) (node (lf 16711622825) (lf 801734202965245994) (lf 16711622825) (lf 16711622825)) (node (lf 138003542139091) (lf 7305712371992677990414) (lf 138003542139091) (lf 138003542139091)) (node (lf 3490079) (lf 137447141359652) (lf 3490079) (lf 3490079))) (node (node (lf 52228882915351) (lf 9371927887421373104206) (lf 52228882915351) (lf 52228882915351)) (node (lf 12819325103) (lf 10805428332) (lf 12819325103) (lf 12819325103)) (node (lf 1777873) (lf 1107978974740693012) (lf 1777873) (lf 1777873)) (node (lf 7600743184681767469072) (lf 1125993373519151146) (lf 7600743184681767469072) (lf 7600743184681767469072))) (node (node (lf 128654538801323) (lf 137449758998540) (lf 128654538801323) (lf 128654538801323)) (node (lf 59928820162635) (lf 108856617779208) (lf 59928820162635) (lf 59928820162635)) (node (lf 2007157) (lf 9002776802378071228438) (lf 2007157) (lf 2007157)) (node (lf 9371765728147973521432) (lf 1126034055449444426) (lf 9371765728147973521432) (lf 9371765728147973521432))) (node (node (lf 102266796671155) (lf 765700457674129434) (lf 102266796671155) (lf 102266796671155)) (node (lf 16443449557) (lf 97863917256716) (lf 16443449557) (lf 16443449557)) (node (lf 140204578791611) (lf 9224173762259030786074) (lf 140204578791611) (lf 140204578791611)) (lf 7600833264370896437278)))) (node (node (node (node (lf 21991843299337) (lf 7896134291938117009438) (lf 21991843299337) (lf 21991843299337)) (node (lf 134153036562613) (lf 93461307228193) (lf 134153036562613) (lf 134153036562613)) (node (lf 122609976631447) (lf 7382859788) (lf 122609976631447) (lf 122609976631447)) (node (lf 1153060609606779068) (lf 1098962979259269146) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 31337759301653) (lf 9371864823832450269238) (lf 31337759301653) (lf 31337759301653)) (node (lf 138001394393243) (lf 945853789087875122) (lf 138001394393243) (lf 138001394393243)) (node (lf 8389369933) (lf 9224317870850037137422) (lf 8389369933) (lf 8389369933)) (node (lf 3391829) (lf 801732000385220646) (lf 3391829) (lf 3391829))) (node (node (lf 270367) (lf 17247879201) (lf 270367) (lf 270367)) (node (lf 2105533) (lf 891790796242665480) (lf 2105533) (lf 2105533)) (node (lf 16711999689) (lf 137447141359636) (lf 16711999689) (lf 16711999689)) (node (lf 6346436645261274316816) (lf 945853785531105330) (lf 6346436645261274316816) (lf 6346436645261274316816))) (node (node (lf 25841409253391) (lf 88520216395790) (lf 25841409253391) (lf 25841409253391)) (node (lf 114363102445710) (lf 137447141638152) (lf 114363102445710) (lf 114363102445710)) (node (lf 69826975031351) (lf 1125982378402594838) (lf 69826975031351) (lf 69826975031351)) (node (lf 8855148809891132719132) (lf 9224480056511715786868) (lf 8855148809891132719132) (lf 8855148809891132719132)))) (node (node (node (lf 43433863667727) (lf 7600842279266732589100) (lf 43433863667727) (lf 43433863667727)) (node (lf 105015642841255) (lf 17247862820) (lf 105015642841255) (lf 105015642841255)) (node (lf 5973401625) (lf 7305604285601620901902) (lf 5973401625) (lf 5973401625)) (node (lf 1056895) (lf 801734195516096548) (lf 1056895) (lf 1056895))) (node (node (lf 31887850700827) (lf 8043681238323460374586) (lf 31887850700827) (lf 31887850700827)) (node (lf 4094124085) (lf 141300532625478) (lf 4094124085) (lf 4094124085)) (node (lf 6376054863) (lf 765696601867108372) (lf 6376054863) (lf 6376054863)) (node (lf 3457393) (lf 9224471006431507546150) (lf 3457393) (lf 3457393))) (node (node (lf 3087335463) (lf 115457378631688) (lf 3087335463) (lf 3087335463)) (node (lf 47284235075655) (lf 1125984577425457160) (lf 47284235075655) (lf 47284235075655)) (node (lf 68727060930605) (lf 693636808403271702) (lf 68727060930605) (lf 68727060930605)) (node (lf 8043708236831480463376) (lf 1098987168514785350) (lf 8043708236831480463376) (lf 8043708236831480463376))) (node (node (lf 792729753094504590) (lf 10805428244) (lf 792729753094504590) (lf 792729753094504590)) (node (lf 14027432081) (lf 801725399422943244) (lf 14027432081) (lf 14027432081)) (node (lf 9150697582724241866934) (lf 801725399423025178) (lf 9150697582724241866934) (lf 9150697582724241866934)) (lf 6863008536317934354460))) (node (node (node (lf 82209907429036952849072136) (lf 7600869301964008489006) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 3825639449) (lf 1157533967026012198) (lf 3825639449) (lf 3825639449)) (node (lf 1794139) (lf 1107963581577854990) (lf 1794139) (lf 1794139)) (node (lf 3490065) (lf 108856617779236) (lf 3490065) (lf 3490065))) (node (node (lf 51129237069837) (lf 8855419052257054507084) (lf 51129237069837) (lf 51129237069837)) (node (lf 12684992669) (lf 141304022384714) (lf 12684992669) (lf 12684992669)) (node (lf 1056857) (lf 137447141048340) (lf 1056857) (lf 1056857)) (node (lf 3383707) (lf 93465870942250) (lf 3383707) (lf 3383707))) (node (node (lf 10920724719606218145800) (lf 93469293232140) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 14564270279) (lf 93463454760968) (lf 14564270279) (lf 14564270279)) (node (lf 16174948529) (lf 82470754353174) (lf 16174948529) (lf 16174948529)) (node (lf 7895918115857467949080) (lf 115456103563338) (lf 7895918115857467949080) (lf 7895918115857467949080))) (node (node (lf 11879686289) (lf 1157540563022135318) (lf 11879686289) (lf 11879686289)) (node (lf 133055538446547) (lf 91266713174028) (lf 133055538446547) (lf 133055538446547)) (node (lf 69827377979451) (lf 7748398207562563272730) (lf 69827377979451) (lf 69827377979451)) (lf 9371873816738053865500))) (node (node (node (lf 47832447049751) (lf 9150548926545760272430) (lf 47832447049751) (lf 47832447049751)) (node (lf 67624059232307) (lf 1157533967294447658) (lf 67624059232307) (lf 67624059232307)) (node (lf 122610245066907) (lf 801718806379905038) (lf 122610245066907) (lf 122610245066907)) (node (lf 3457327) (lf 1108000964973576228) (lf 3457327) (lf 3457327))) (node (node (lf 86441664234464075638292494) (lf 9372026969911710318676) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (node (lf 12819292319) (lf 141303753916524) (lf 12819292319) (lf 12819292319)) (node (lf 1712289) (lf 945853783786012692) (lf 1712289) (lf 1712289)) (node (lf 9371630615761105649680) (lf 9076897056040585953322) (lf 9371630615761105649680) (lf 9371630615761105649680))) (node (node (lf 33538124898341) (lf 725164211931660302) (lf 33538124898341) (lf 33538124898341)) (node (lf 12249124504285802504204) (lf 1098987168514752520) (lf 12249124504285802504204) (lf 12249124504285802504204)) (node (lf 8121131061) (lf 801723202010497046) (lf 8121131061) (lf 8121131061)) (node (lf 8043744270026546003992) (lf 1108000964973789266) (lf 8043744270026546003992) (lf 8043744270026546003992))) (node (node (lf 133053390700723) (lf 891801247240732698) (lf 133053390700723) (lf 133053390700723)) (node (lf 48934106587207) (lf 108858899480588) (lf 48934106587207) (lf 48934106587207)) (node (lf 9372081034555501134010) (lf 891797395997245466) (lf 9372081034555501134010) (lf 9372081034555501134010)) (lf 8043591150937750011934)))) (node (node (node (node (lf 24740957921293) (lf 9371873817837565493278) (lf 24740957921293) (lf 24740957921293)) (node (lf 34638307680279) (lf 97859890610209) (lf 34638307680279) (lf 34638307680279)) (node (lf 135804653068487) (lf 137447141654540) (lf 135804653068487) (lf 135804653068487)) (node (lf 69827243728991) (lf 9224470999834437779482) (lf 69827243728991) (lf 69827243728991))) (node (node (lf 84628054252200188107210772) (lf 9150512902146787754038) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 138001528610987) (lf 141299190448178) (lf 138001528610987) (lf 138001528610987)) (node (lf 16980353243) (lf 1125977980356362254) (lf 16980353243) (lf 16980353243)) (node (lf 3359067) (lf 945847186716442662) (lf 3359067) (lf 3359067))) (node (node (lf 1319071) (lf 88520215609352) (lf 1319071) (lf 1319071)) (node (lf 1450145) (lf 891795194289242120) (lf 1450145) (lf 1450145)) (node (lf 16711753897) (lf 1108000964973576212) (lf 16711753897) (lf 16711753897)) (node (lf 9371702673355143708688) (lf 97863917731890) (lf 9371702673355143708688) (lf 9371702673355143708688))) (node (node (lf 34637770711055) (lf 1157560353694859278) (lf 34637770711055) (lf 34637770711055)) (node (lf 5436465229) (lf 1126034055449444360) (lf 5436465229) (lf 5436465229)) (node (lf 69277219209270) (lf 9224317875248083648534) (lf 69277219209270) (lf 69277219209270)) (lf 6862945485923151052828))) (node (node (node (lf 42884040736783) (lf 8043618180232095678508) (lf 42884040736783) (lf 42884040736783)) (node (lf 135801968418967) (lf 17247879204) (lf 135801968418967) (lf 135801968418967)) (node (lf 8120901705) (lf 9002704740385986658318) (lf 8120901705) (lf 8120901705)) (node (lf 2105599) (lf 93465736462372) (lf 2105599) (lf 2105599))) (node (node (lf 102815008792731) (lf 8043735281518988918842) (lf 102815008792731) (lf 102815008792731)) (node (lf 4094074925) (lf 1157562556476244038) (lf 4094074925) (lf 4094074925)) (node (lf 14967070935) (lf 1098962979258581012) (lf 14967070935) (lf 14967070935)) (node (lf 3375481) (lf 801734199408476202) (lf 3375481) (lf 3375481))) (node (node (lf 127005875314855) (lf 135250735710216) (lf 127005875314855) (lf 127005875314855)) (node (lf 118211393167559) (lf 108856349065224) (lf 118211393167559) (lf 118211393167559)) (node (lf 68726792233005) (lf 7748326147769501958166) (lf 68726792233005) (lf 68726792233005)) (node (lf 9372080975723843518480) (lf 9224317901636362715206) (lf 9372080975723843518480) (lf 9372080975723843518480))) (node (node (lf 3288719405) (lf 141303753916436) (lf 3288719405) (lf 3288719405)) (node (lf 1728595) (lf 108856349065228) (lf 1728595) (lf 1728595)) (node (lf 13872528070710259515480) (lf 84669643391002) (lf 13872528070710259515480) (lf 13872528070710259515480)) (lf 7379535384781250838556))) (node (node (node (lf 114361021759633) (lf 7600896323561772761134) (lf 114361021759633) (lf 114361021759633)) (node (lf 12416639157) (lf 1157540564095877158) (lf 12416639157) (lf 12416639157)) (node (lf 52232909905995) (lf 7748380186566983991310) (lf 52232909905995) (lf 52232909905995)) (node (lf 3490073) (lf 1098987168514752548) (lf 3490073) (lf 3490073))) (node (node (lf 121508719730843) (lf 8043744299713359953998) (lf 121508719730843) (lf 121508719730843)) (node (lf 4228341807) (lf 141301337931858) (lf 4228341807) (lf 4228341807)) (node (lf 1827033) (lf 1125991174495322132) (lf 1827033) (lf 1827033)) (node (lf 5756068777307456864272) (lf 945849387484594218) (lf 5756068777307456864272) (lf 5756068777307456864272))) (node (node (lf 1400875) (lf 10805133324) (lf 1400875) (lf 1400875)) (node (lf 1712329) (lf 1098971775351734280) (lf 1712329) (lf 1712329)) (node (lf 16443662547) (lf 747680008763654166) (lf 16443662547) (lf 16443662547)) (node (lf 7822194189957278826520) (lf 7382859850) (lf 7822194189957278826520) (lf 7822194189957278826520))) (node (node (lf 16174686353) (lf 1098966829831716886) (lf 16174686353) (lf 16174686353)) (node (lf 64327135158293) (lf 945849385739436044) (lf 64327135158293) (lf 64327135158293)) (node (lf 69277555056698) (lf 9076563780872066908186) (lf 69277555056698) (lf 69277555056698)) (lf 9150566931048665137180))) (node (node (node (lf 47282624118807) (lf 9371765743541136310324) (lf 47282624118807) (lf 47282624118807)) (node (lf 67624193450011) (lf 945849388893880362) (lf 67624193450011) (lf 67624193450011)) (node (lf 999920078253867162) (lf 891790798927478798) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3375425) (lf 137447141638180) (lf 3375425) (lf 3375425))) (node (node (lf 87421577519247) (lf 9150666042126304673878) (lf 87421577519247) (lf 87421577519247)) (node (lf 17114325151) (lf 141303619682414) (lf 17114325151) (lf 17114325151)) (node (lf 1990891) (lf 108856617779220) (lf 1990891) (lf 1990891)) (node (lf 6641530507245635469328) (lf 7748524321546269409330) (lf 6641530507245635469328) (lf 6641530507245635469328))) (node (node (lf 26941055082509) (lf 765700456868823054) (lf 26941055082509) (lf 26941055082509)) (node (lf 61028331806795) (lf 7248363528) (lf 61028331806795) (lf 61028331806795)) (node (lf 139104933028021) (lf 9076599807470062682134) (lf 139104933028021) (lf 139104933028021)) (node (lf 9372080980121890029592) (lf 1126015363751723090) (lf 9372080980121890029592) (lf 9372080980121890029592))) (node (node (lf 29140480991253) (lf 945844442769276954) (lf 29140480991253) (lf 29140480991253)) (node (lf 47834326425623) (lf 1126008766681628684) (lf 47834326425623) (lf 47834326425623)) (node (lf 9372076526007534436538) (lf 84669643702298) (lf 9372076526007534436538) (lf 9372076526007534436538)) (lf 7379535385880762466334)))) (node (node (node (node (lf 24191134990349) (lf 9150566932148176764958) (lf 24191134990349) (lf 24191134990349)) (node (lf 65424633159703) (lf 108860308766756) (lf 65424633159703) (lf 65424633159703)) (node (lf 8191327264458147414166) (lf 78072573493262) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 115457138711704186097745982) (lf 891803990382395428) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 972878685320454294) (lf 8855401025763917086774) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 138001260109979) (lf 1157562555134066738) (lf 138001260109979) (lf 138001260109979)) (node (lf 14832803997) (lf 82465788182548) (lf 14832803997) (lf 14832803997)) (node (lf 3440993) (lf 945847188595556390) (lf 3440993) (lf 3440993))) (node (node (lf 29140078370853) (lf 91270269943816) (lf 29140078370853) (lf 29140078370853)) (node (lf 14295867593) (lf 82470754238472) (lf 14295867593) (lf 14295867593)) (node (lf 136354878521512) (lf 135247849947156) (lf 136354878521512) (lf 136354878521512)) (node (lf 7527055287578597376016) (lf 1098976173398802482) (lf 7527055287578597376016) (lf 7527055287578597376016))) (node (node (lf 97318524510351) (lf 91270269943828) (lf 97318524510351) (lf 97318524510351)) (node (lf 5436416017) (lf 108856348934156) (lf 5436416017) (lf 5436416017)) (node (lf 136905775308983) (lf 1125982378402873366) (lf 136905775308983) (lf 136905775308983)) (lf 7822194192156302082076))) (node (node (node (lf 113261375783055) (lf 9371864818334892130348) (lf 113261375783055) (lf 113261375783055)) (node (lf 7010591510958326464662) (lf 141303753916452) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 14564384969) (lf 765690004797423630) (lf 14564384969) (lf 14564384969)) (node (lf 3416479) (lf 1125993373518610468) (lf 3416479) (lf 3416479))) (node (node (lf 981886983952629915) (lf 8855419042361449857082) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 8389107741) (lf 7382581281) (lf 8389107741) (lf 8389107741)) (node (lf 14967038159) (lf 93461307228180) (lf 14967038159) (lf 14967038159)) (node (lf 3506553) (lf 7748524317148222898218) (lf 3506553) (lf 3506553))) (node (node (lf 126456052383911) (lf 10804690956) (lf 126456052383911) (lf 126456052383911)) (node (lf 126458200129735) (lf 7382269960) (lf 126458200129735) (lf 126458200129735)) (node (lf 69826438094895) (lf 9224065673668950442006) (lf 69826438094895) (lf 69826438094895)) (node (lf 6862891440528599253016) (lf 1126008766681940038) (lf 6862891440528599253016) (lf 6862891440528599253016))) (node (node (lf 7583703085) (lf 765700457405693974) (lf 7583703085) (lf 7583703085)) (node (lf 6040485971) (lf 7382269964) (lf 6040485971) (lf 6040485971)) (node (lf 16712130805) (lf 1125984577425539098) (lf 16712130805) (lf 16712130805)) (lf 8043618171436002656284))) (node (node (node (lf 46732801187861) (lf 7822347324439237607470) (lf 46732801187861) (lf 46732801187861)) (node (lf 12416622761) (lf 1107976778603741222) (lf 12416622761) (lf 12416622761)) (node (lf 50033349713947) (lf 7305676343195658960910) (lf 50033349713947) (lf 50033349713947)) (node (lf 3490077) (lf 7248363556) (lf 3490077) (lf 3490077))) (node (node (lf 120958896832669) (lf 9371909873022863589454) (lf 120958896832669) (lf 120958896832669)) (node (lf 4228309023) (lf 1157560358258262098) (lf 4228309023) (lf 4228309023)) (node (lf 1810649) (lf 945849385739436052) (lf 1810649) (lf 1810649)) (node (lf 6641512492847125954576) (lf 9224317886243199926314) (lf 6641512492847125954576) (lf 6641512492847125954576))) (node (node (lf 3892690987) (lf 10805428236) (lf 3892690987) (lf 3892690987)) (node (lf 5235114059) (lf 97861501337608) (lf 5235114059) (lf 5235114059)) (node (lf 16577880243) (lf 765694404991467542) (lf 16577880243) (lf 16577880243)) (node (lf 9371720692151699734552) (lf 134148204118090) (lf 9371720692151699734552) (lf 9371720692151699734552))) (node (node (lf 3892740147) (lf 1157562553255018518) (lf 3892740147) (lf 3892740147)) (node (lf 14564368595) (lf 891810587452260364) (lf 14564368595) (lf 14564368595)) (node (lf 140204713140459) (lf 801725403315453978) (lf 140204713140459) (lf 140204713140459)) (lf 9372080982320913285148))) (node (node (node (lf 100066162573463) (lf 9298086853637220974644) (lf 100066162573463) (lf 100066162573463)) (node (lf 67623924883483) (lf 1157559256062263338) (lf 67623924883483) (lf 67623924883483)) (node (lf 1126021967331868826) (lf 945833992576909326) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 3506497) (lf 1108019656671526948) (lf 3506497) (lf 3506497))) (node (node (lf 105014031999119) (lf 9372063014101892137072) (lf 105014031999119) (lf 105014031999119)) (node (lf 1564861) (lf 1157560360539963508) (lf 1564861) (lf 1564861)) (node (lf 958501) (lf 1098987168514752532) (lf 958501) (lf 958501)) (node (lf 8043483056850111528976) (lf 9076689894855773044786) (lf 8043483056850111528976) (lf 8043483056850111528976))) (node (node (lf 103365905588394) (lf 891801246435426318) (lf 103365905588394) (lf 103365905588394)) (node (lf 61029271330891) (lf 115455969345544) (lf 61029271330891) (lf 61029271330891)) (node (lf 1135043461982863540) (lf 9002902903167637831702) (lf 1135043461982863540) (lf 1135043461982863540)) (node (lf 6715326497336932417564) (lf 134148204118124) (lf 6715326497336932417564) (lf 6715326497336932417564))) (node (node (lf 33538661720085) (lf 141297579835418) (lf 33538661720085) (lf 33538661720085)) (node (lf 103367511432038939215151126) (lf 134148203823116) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 68727329366077) (lf 945840591525789722) (lf 68727329366077) (lf 68727329366077)) (lf 7896044219945569435678))))) (node (node (node (node (node (lf 40133852274697) (lf 9371783745845017919518) (lf 40133852274697) (lf 40133852274697)) (node (lf 1098981675520925874) (lf 1157562553523453978) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 119311441649815) (lf 1098993765584617484) (lf 119311441649815) (lf 119311441649815)) (node (lf 139105067245757) (lf 1098962979259252762) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 117659959279767) (lf 7896044233139708969014) (lf 117659959279767) (lf 117659959279767)) (node (lf 103916399648923) (lf 1157533967831318578) (lf 103916399648923) (lf 103916399648923)) (node (lf 6241820749) (lf 945833994456023054) (lf 6241820749) (lf 6241820749)) (node (lf 3457357) (lf 7748398214159633039398) (lf 3457357) (lf 3457357))) (node (node (lf 8191210140627843104910) (lf 10805583892) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 1548473) (lf 115454223941640) (lf 1548473) (lf 1548473)) (node (lf 16577781959) (lf 7382581268) (lf 16577781959) (lf 16577781959)) (node (lf 7526983229984559317008) (lf 1098976173398507570) (lf 7526983229984559317008) (lf 7526983229984559317008))) (node (node (lf 1433647) (lf 1157540562485264398) (lf 1433647) (lf 1433647)) (node (lf 122609439662223) (lf 7382859784) (lf 122609439662223) (lf 122609439662223)) (node (lf 69827109511255) (lf 82470754664470) (lf 69827109511255) (lf 69827109511255)) (node (lf 7822131141761518780444) (lf 1108019656671527022) (lf 7822131141761518780444) (lf 7822131141761518780444)))) (node (node (node (lf 25840603766799) (lf 9371864816135868874792) (lf 25840603766799) (lf 25840603766799)) (node (lf 135802102669491) (lf 115457378631716) (lf 135802102669491) (lf 135802102669491)) (node (lf 5973401685) (lf 9076473702282449567758) (lf 5973401685) (lf 5973401685)) (node (lf 1153061709118423230) (lf 1098969576328445988) (lf 1153061709118423230) (lf 1153061709118423230))) (node (node (lf 50029859676187) (lf 9372026953419035902006) (lf 50029859676187) (lf 50029859676187)) (node (lf 9224227824150619963546) (lf 108862456561734) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 6376087631) (lf 82470754238484) (lf 6376087631) (lf 6376087631)) (node (lf 3391845) (lf 1107976775717978150) (lf 3391845) (lf 3391845))) (node (node (lf 1368103) (lf 10805133320) (lf 1368103) (lf 1368103)) (node (lf 1630279) (lf 84669643309064) (lf 1630279) (lf 1630279)) (node (lf 7584194637) (lf 1108019656671526932) (lf 7584194637) (lf 7584194637)) (node (lf 7600977371862391160848) (lf 945864778902487110) (lf 7600977371862391160848) (lf 7600977371862391160848))) (node (node (lf 105015105872015) (lf 10805133332) (lf 105015105872015) (lf 105015105872015)) (node (lf 14027448465) (lf 82470620020748) (lf 14027448465) (lf 14027448465)) (node (lf 9372063017957968363734) (lf 9224470997635414523926) (lf 9372063017957968363734) (lf 9372063017957968363734)) (lf 6862999529118679597084))) (node (node (node (lf 26939175854093) (lf 9298140892434703007788) (lf 26939175854093) (lf 26939175854093)) (node (lf 9076653868811560468630) (lf 801732003941990438) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 14564368537) (lf 78072573624334) (lf 14564368537) (lf 14564368537)) (node (lf 3383707) (lf 97863917256740) (lf 3383707) (lf 3383707))) (node (node (lf 33537051025429) (lf 9372081006510169096264) (lf 33537051025429) (lf 33537051025429)) (node (lf 12685058221) (lf 135250735710282) (lf 12685058221) (lf 12685058221)) (node (lf 17114587295) (lf 7382269972) (lf 17114587295) (lf 17114587295)) (node (lf 3506557) (lf 9224263843047671382058) (lf 3506557) (lf 3506557))) (node (node (lf 22542605918217) (lf 17247272972) (lf 22542605918217) (lf 22542605918217)) (node (lf 1477229061658452038) (lf 91266713174024) (lf 1477229061658452038) (lf 1477229061658452038)) (node (lf 1974385) (lf 82468338434070) (lf 1974385) (lf 1974385)) (node (lf 6346391613663047041048) (lf 9224471024023693590598) (lf 6346391613663047041048) (lf 6346391613663047041048))) (node (node (lf 11879702673) (lf 1157533965952270358) (lf 11879702673) (lf 11879702673)) (node (lf 119861130461395) (lf 801731996492808204) (lf 119861130461395) (lf 119861130461395)) (node (lf 9445854497302812229816) (lf 9076545766473557393434) (lf 9445854497302812229816) (lf 9445854497302812229816)) (lf 8043681221830785957916))) (node (node (node (lf 30238650343447) (lf 9298086850338686091310) (lf 30238650343447) (lf 30238650343447)) (node (lf 16711622809) (lf 1157522972178006058) (lf 16711622809) (lf 16711622809)) (node (lf 121510733439131) (lf 801718803963985934) (lf 121510733439131) (lf 121510733439131)) (node (lf 3522847) (lf 115455969345572) (lf 3522847) (lf 3522847))) (node (node (lf 34636696870927) (lf 9298239990318203011150) (lf 34636696870927) (lf 34636696870927)) (node (lf 12819325087) (lf 8657944684) (lf 12819325087) (lf 12819325087)) (node (lf 2105561) (lf 1125993373518610452) (lf 2105561) (lf 2105561)) (node (lf 7822104113566684741648) (lf 1098971775352291370) (lf 7822104113566684741648) (lf 7822104113566684741648))) (node (node (lf 128655344107691) (lf 141304022384652) (lf 128655344107691) (lf 128655344107691)) (node (lf 44535388921869) (lf 945864778902454280) (lf 44535388921869) (lf 44535388921869)) (node (lf 8389599349) (lf 9076563778673043652630) (lf 8389599349) (lf 8389599349)) (node (lf 8043618169236979400728) (lf 1126035154961088586) (lf 8043618169236979400728) (lf 8043618169236979400728))) (node (node (lf 1089973376620331187) (lf 1157518573057687578) (lf 1089973376620331187) (lf 1089973376620331187)) (node (lf 16443482325) (lf 1098976173398310924) (lf 16443482325) (lf 16443482325)) (node (lf 140204578660539) (lf 891797393581326362) (lf 140204578660539) (lf 140204578660539)) (lf 8043555122140730982430)))) (node (node (node (node (lf 39584029343753) (lf 8043708244528061857822) (lf 39584029343753) (lf 39584029343753)) (node (lf 1499191) (lf 93469293232164) (lf 1499191) (lf 1499191)) (node (lf 135804116164807) (lf 134148204101644) (lf 135804116164807) (lf 135804116164807)) (node (lf 1153060609204125884) (lf 1107970178648227866) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 48929945346069) (lf 7896134305132256542774) (lf 48929945346069) (lf 48929945346069)) (node (lf 105015911276715) (lf 1157540564901183538) (lf 105015911276715) (lf 105015911276715)) (node (lf 8389369885) (lf 78072708431886) (lf 8389369885) (lf 8389369885)) (node (lf 3359063) (lf 9002812839971183280166) (lf 3359063) (lf 3359063))) (node (node (lf 270365) (lf 137449759055994) (lf 270365) (lf 270365)) (node (lf 1515697) (lf 78072573444104) (lf 1515697) (lf 1515697)) (node (lf 16712081609) (lf 115455969345556) (lf 16712081609) (lf 16712081609)) (node (lf 6420223621556246741008) (lf 945853785665323058) (lf 6420223621556246741008) (lf 6420223621556246741008))) (node (node (lf 61026049810471) (lf 141296774529038) (lf 61026049810471) (lf 61026049810471)) (node (lf 122059751022734) (lf 134148204118024) (lf 122059751022734) (lf 122059751022734)) (node (lf 69277286588502) (lf 945838392368316438) (lf 69277286588502) (lf 69277286588502)) (lf 9150296715071022415900))) (node (node (node (lf 25290780835855) (lf 7896026213243641315372) (lf 25290780835855) (lf 25290780835855)) (node (lf 105015642841239) (lf 7382269985) (lf 105015642841239) (lf 105015642841239)) (node (lf 5973385289) (lf 7748326143371455447054) (lf 5973385289) (lf 5973385289)) (node (lf 1056893) (lf 891806189405683748) (lf 1056893) (lf 1056893))) (node (node (lf 49480036745243) (lf 8043708259921224646714) (lf 49480036745243) (lf 49480036745243)) (node (lf 4094124077) (lf 1157559257941311558) (lf 4094124077) (lf 4094124077)) (node (lf 8523604055) (lf 945840589646282772) (lf 8523604055) (lf 8523604055)) (node (lf 3482023) (lf 7305712387385840779306) (lf 3482023) (lf 3482023))) (node (node (lf 3624206375) (lf 10805411848) (lf 3624206375) (lf 3624206375)) (node (lf 5235081287) (lf 91262015537160) (lf 5235081287) (lf 5235081287)) (node (lf 62129722466349) (lf 6272586621870053474326) (lf 62129722466349) (lf 62129722466349)) (node (lf 9371873810140984098832) (lf 1126008766681661510) (lf 9371873810140984098832) (lf 9371873810140984098832))) (node (node (lf 855780697969082510) (lf 134151224066068) (lf 855780697969082510) (lf 855780697969082510)) (node (lf 16174948553) (lf 84669643309068) (lf 16174948553) (lf 16174948553)) (node (lf 9372063017957162926262) (lf 891797393312612378) (lf 9372063017957162926262) (lf 9372063017957162926262)) (lf 7896026204447548293148))) (node (node (node (lf 82209907429036952849055752) (lf 7600878309163263246382) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 8120639541) (lf 91270270238758) (lf 8120639541) (lf 8120639541)) (node (lf 51133398278219) (lf 1125977980355772430) (lf 51133398278219) (lf 51133398278219)) (node (lf 3522833) (lf 945864778902454308) (lf 3522833) (lf 3522833))) (node (node (lf 51129237020685) (lf 9298140910026889052236) (lf 51129237020685) (lf 51129237020685)) (node (lf 16980091053) (lf 115459526328402) (lf 16980091053) (lf 16980091053)) (node (lf 729121) (lf 891803990382395412) (lf 729121) (lf 729121)) (node (lf 3441023) (lf 1098971775351996458) (lf 3441023) (lf 3441023))) (node (node (lf 11879653543) (lf 97867339808780) (lf 11879653543) (lf 11879653543)) (node (lf 1646791) (lf 945849385739436040) (lf 1646791) (lf 1646791)) (node (lf 140753663295664) (lf 1098960780235407382) (lf 140753663295664) (lf 140753663295664)) (node (lf 8043492068447412797464) (lf 1098993765584617546) (lf 8043492068447412797464) (lf 8043492068447412797464))) (node (node (lf 16174686381) (lf 88520753250326) (lf 16174686381) (lf 16174686381)) (node (lf 1744981) (lf 801734195516096524) (lf 1744981) (lf 1744981)) (node (lf 68727731871803) (lf 765696606296424474) (lf 68727731871803) (lf 68727731871803)) (lf 8043735265026314502172))) (node (node (node (lf 29688827412503) (lf 9371909855430677545006) (lf 29688827412503) (lf 29688827412503)) (node (lf 34638576115755) (lf 93469293494314) (lf 34638576115755) (lf 34638576115755)) (node (lf 138003676356763) (lf 9002812826777043746830) (lf 138003676356763) (lf 138003676356763)) (node (lf 3359031) (lf 1126015363751493668) (lf 3359031) (lf 3359031))) (node (node (lf 86441664369572614550798358) (lf 9372081013107238862932) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 17114325175) (lf 137449758998636) (lf 17114325175) (lf 17114325175)) (node (lf 9445732885817342951584) (lf 97863783038996) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 5829873768000938803216) (lf 9224471008630530801706) (lf 5829873768000938803216) (lf 5829873768000938803216))) (node (node (lf 24741897609229) (lf 88520215789582) (lf 24741897609229) (lf 24741897609229)) (node (lf 14765654221) (lf 1107994367903711240) (lf 14765654221) (lf 14765654221)) (node (lf 66528305913909) (lf 7748434234160559046678) (lf 66528305913909) (lf 66528305913909)) (node (lf 9371909843336049639448) (lf 1126015363751706706) (lf 9371909843336049639448) (lf 9371909843336049639448))) (node (node (lf 1482805) (lf 1157533966220705818) (lf 1482805) (lf 1482805)) (node (lf 65426915254343) (lf 108859033698316) (lf 65426915254343) (lf 65426915254343)) (node (lf 9372081034555501002938) (lf 9002902905366661087258) (lf 9372081034555501002938) (lf 9372081034555501002938)) (lf 7600878300367170224158)))) (node (node (node (node (lf 42333143965709) (lf 8043735266125826129950) (lf 42333143965709) (lf 42333143965709)) (node (lf 30239992635415) (lf 97865192325156) (lf 30239992635415) (lf 30239992635415)) (node (lf 122609976533143) (lf 1126034055449444364) (lf 122609976533143) (lf 122609976533143)) (node (lf 69827243663423) (lf 9224480007033692536858) (lf 69827243663423) (lf 69827243663423))) (node (node (lf 84628054252200188107210760) (lf 9298086854736732602422) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 138001528610971) (lf 1157559256599134258) (lf 138001528610971) (lf 138001528610971)) (node (lf 14832853149) (lf 1107963581578461198) (lf 14832853149) (lf 14832853149)) (node (lf 3473755) (lf 91266713468966) (lf 3473755) (lf 3473755))) (node (node (lf 1319069) (lf 17247141896) (lf 1319069) (lf 1319069)) (node (lf 2105521) (lf 82468338319368) (lf 2105521) (lf 2105521)) (node (lf 136355549855944) (lf 1126015363751493652) (lf 136355549855944) (lf 136355549855944)) (node (lf 6420241635954756255760) (lf 1098976173398786098) (lf 6420241635954756255760) (lf 6420241635954756255760))) (node (node (lf 61026049777679) (lf 1125988427059118094) (lf 61026049777679) (lf 61026049777679)) (node (lf 5436465225) (lf 78067741605900) (lf 5436465225) (lf 5436465225)) (node (lf 140204444672243) (lf 82470754942998) (lf 140204444672243) (lf 140204444672243)) (lf 8043537106642709839900))) (node (node (node (lf 113811198828687) (lf 7600977387255553949740) (lf 113811198828687) (lf 113811198828687)) (node (lf 105015642742935) (lf 134151224066084) (lf 105015642742935) (lf 105015642742935)) (node (lf 5973286937) (lf 9076491716680959082510) (lf 5973286937) (lf 5973286937)) (node (lf 2105597) (lf 93465870680100) (lf 2105597) (lf 2105597))) (node (node (lf 120409073901723) (lf 8043744288718243676218) (lf 120409073901723) (lf 120409073901723)) (node (lf 4094074909) (lf 115459526115402) (lf 4094074909) (lf 4094074909)) (node (lf 14967070927) (lf 1107970178647539732) (lf 14967070927) (lf 14967070927)) (node (lf 3408249) (lf 801734199542693930) (lf 3408249) (lf 3408249))) (node (node (lf 100067236446375) (lf 141303753916424) (lf 100067236446375) (lf 100067236446375)) (node (lf 127008023109831) (lf 4966350856) (lf 127008023109831) (lf 127008023109831)) (node (lf 69826572574799) (lf 693636813235109910) (lf 69826572574799) (lf 69826572574799)) (node (lf 5829873772398985314328) (lf 108859034009670) (lf 5829873772398985314328) (lf 5829873772398985314328))) (node (node (lf 3288719377) (lf 137449758998548) (lf 3288719377) (lf 3288719377)) (node (lf 50033618231379) (lf 4966350860) (lf 50033618231379) (lf 50033618231379)) (node (lf 113643749955258445950812216) (lf 84669777608730) (lf 113643749955258445950812216) (lf 113643749955258445950812216)) (lf 7527109337371195686940))) (node (node (node (lf 29139004497941) (lf 8043618181331607306286) (lf 29139004497941) (lf 29139004497941)) (node (lf 12416639145) (lf 91270270517286) (lf 12416639145) (lf 12416639145)) (node (lf 52232909905947) (lf 747675610717143054) (lf 52232909905947) (lf 52232909905947)) (node (lf 3522841) (lf 1107994367903711268) (lf 3522841) (lf 3522841))) (node (node (lf 103364831715482) (lf 8855401038958056620110) (lf 103364831715482) (lf 103364831715482)) (node (lf 4228341791) (lf 1098993768604794962) (lf 4228341791) (lf 4228341791)) (node (lf 1827025) (lf 801734195516096532) (lf 1827025) (lf 1827025)) (node (lf 5829855753602429288464) (lf 945849387618811946) (lf 5829855753602429288464) (lf 5829855753602429288464))) (node (node (lf 32438747504683) (lf 115459526115340) (lf 32438747504683) (lf 32438747504683)) (node (lf 1777865) (lf 1107978974740693000) (lf 1777865) (lf 1777865)) (node (lf 16443662515) (lf 9224119716864478986262) (lf 16443662515) (lf 16443662515)) (node (lf 7895981166252251250712) (lf 134148204101706) (lf 7895981166252251250712) (lf 7895981166252251250712))) (node (node (lf 1466419) (lf 1107974029086474262) (lf 1466419) (lf 1466419)) (node (lf 12544308438262711230546) (lf 93465736462348) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 68177976049722) (lf 9224137733462011756570) (lf 68177976049722) (lf 68177976049722)) (lf 9298140883638609985564))) (node (node (node (lf 118208171548823) (lf 8043618184630142189620) (lf 118208171548823) (lf 118208171548823)) (node (lf 32439015923739) (lf 141298653560874) (lf 32439015923739) (lf 32439015923739)) (node (lf 9224371956933029675162) (lf 9002902898769591320590) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3408193) (lf 134148204118052) (lf 3408193) (lf 3408193))) (node (node (lf 122606218076311) (lf 9372026971011221946454) (lf 122606218076311) (lf 122606218076311)) (node (lf 516153) (lf 141303753916526) (lf 516153) (lf 516153)) (node (lf 16242262246) (lf 945864778902454292) (lf 16242262246) (lf 16242262246)) (node (lf 6862891436130552741904) (lf 891810590002561074) (lf 6862891436130552741904) (lf 6862891436130552741904))) (node (node (lf 33538124849165) (lf 1157518572252381198) (lf 33538124849165) (lf 33538124849165)) (node (lf 52232104534087) (lf 134148203823112) (lf 52232104534087) (lf 52232104534087)) (node (lf 136905641074869) (lf 9224173760060007530518) (lf 136905641074869) (lf 136905641074869)) (node (lf 6346391615862070296604) (lf 9076897078030818508882) (lf 6346391615862070296604) (lf 6346391615862070296604))) (node (node (lf 64324987412517) (lf 1157540563290570778) (lf 64324987412517) (lf 64324987412517)) (node (lf 65426781003799) (lf 115454224449548) (lf 65426781003799) (lf 65426781003799)) (node (lf 2072701) (lf 1098962979258974234) (lf 2072701) (lf 2072701)) (lf 7527109338470707314718)))) (node (node (node (node (lf 41783321034765) (lf 9298140884738121613342) (lf 41783321034765) (lf 41783321034765)) (node (lf 93696104730989123407855638) (lf 141300532297764) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 9076798002144061571222) (lf 675618011847245838) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 115457138711701987074490430) (lf 91264431472676) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 972878685320454294) (lf 9298122883533751631926) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 138001260044443) (lf 108862456283206) (lf 138001260044443) (lf 138001260044443)) (node (lf 16980353229) (lf 765694402843820052) (lf 16980353229) (lf 16980353229)) (node (lf 3473761) (lf 9002956955159259398182) (lf 3473761) (lf 3473761))) (node (node (lf 3020234789) (lf 93461307203592) (lf 3020234789) (lf 3020234789)) (node (lf 1679561) (lf 1107967979624251400) (lf 1679561) (lf 1679561)) (node (lf 136355549610152) (lf 137447141638164) (lf 136355549610152) (lf 136355549610152)) (node (lf 8043564121643404345360) (lf 1107983372787761202) (lf 8043564121643404345360) (lf 8043564121643404345360))) (node (node (lf 97318524477583) (lf 93461307203604) (lf 97318524477583) (lf 97318524477583)) (node (lf 7583965201) (lf 4966219788) (lf 7583965201) (lf 7583965201)) (node (lf 140204310323415) (lf 1098960780236013590) (lf 140204310323415) (lf 140204310323415)) (lf 8043555121041219354652))) (node (node (node (lf 927837191354318991) (lf 8043708252224643252268) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 9076653869361651925158) (lf 137449758998564) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 16711885015) (lf 801718802353258510) (lf 16711885015) (lf 16711885015)) (node (lf 3449251) (lf 891810587452260388) (lf 3449251) (lf 3449251))) (node (node (lf 119859250954395) (lf 9150566947541339553850) (lf 119859250954395) (lf 119859250954395)) (node (lf 12685107381) (lf 10805428298) (lf 12685107381) (lf 12685107381)) (node (lf 17114587351) (lf 108856349065236) (lf 17114587351) (lf 17114587351)) (node (lf 3539321) (lf 891806191956049962) (lf 3539321) (lf 3539321))) (node (node (lf 126456052433063) (lf 88520752545804) (lf 126456052433063) (lf 126456052433063)) (node (lf 126458200178887) (lf 134148203511816) (lf 126458200178887) (lf 126458200178887)) (node (lf 69276749652046) (lf 747680004066017302) (lf 69276749652046) (lf 69276749652046)) (node (lf 7526974227183351070744) (lf 1098987168515080262) (lf 7526974227183351070744) (lf 7526974227183351070744))) (node (node (lf 3288670225) (lf 1157518572789252118) (lf 3288670225) (lf 3288670225)) (node (lf 6040502355) (lf 134148203511820) (lf 6040502355) (lf 6040502355)) (node (lf 16712130777) (lf 7305658335394219212826) (lf 16712130777) (lf 16712130777)) (lf 8855274910680699322396))) (node (node (node (lf 28589181566997) (lf 7896134300734210031662) (lf 28589181566997) (lf 28589181566997)) (node (lf 12416622745) (lf 1157560355305472038) (lf 12416622745) (lf 12416622745)) (node (lf 67626072694811) (lf 7748398200965493506062) (lf 67626072694811) (lf 67626072694811)) (node (lf 3359007) (lf 7382581284) (lf 3359007) (lf 3359007))) (node (node (lf 1302559) (lf 8855419053356566134862) (lf 1302559) (lf 1302559)) (node (lf 4228243487) (lf 1126015366369067090) (lf 4228243487) (lf 4228243487)) (node (lf 1810641) (lf 93465736462356) (lf 1810641) (lf 1810641)) (node (lf 6862873421732043227152) (lf 93465871220778) (lf 6862873421732043227152) (lf 6862873421732043227152))) (node (node (lf 102816082665643) (lf 17247879180) (lf 102816082665643) (lf 102816082665643)) (node (lf 6040420427) (lf 945853783786012680) (lf 6040420427) (lf 6040420427)) (node (lf 16846315731) (lf 7748398205363540017174) (lf 16846315731) (lf 16846315731)) (node (lf 7600842268271616311320) (lf 135247849963594) (lf 7600842268271616311320) (lf 7600842268271616311320))) (node (node (lf 3892756531) (lf 88521021095962) (lf 3892756531) (lf 3892756531)) (node (lf 14832804051) (lf 97861501337612) (lf 14832804051) (lf 14832804051)) (node (lf 139105067163867) (lf 801725403449671706) (lf 139105067163867) (lf 139105067163867)) (lf 6862945487022662680606))) (node (node (node (lf 117658348617879) (lf 9371873829932193398836) (lf 117658348617879) (lf 117658348617879)) (node (lf 94905178124558541550665770) (lf 1107978977626996778) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 6241869909) (lf 78072573935630) (lf 6241869909) (lf 6241869909)) (node (lf 3522881) (lf 1126034055449444388) (lf 3522881) (lf 3522881))) (node (node (lf 122606218043535) (lf 9372081028500401651824) (lf 122606218043535) (lf 122606218043535)) (node (lf 1564857) (lf 1157562559563251828) (lf 1564857) (lf 1564857)) (node (lf 195720855257124) (lf 1107994367903711252) (lf 195720855257124) (lf 195720855257124)) (node (lf 9371648630159615164432) (lf 9224263847445717893170) (lf 9371648630159615164432) (lf 9371648630159615164432))) (node (node (lf 11812577450) (lf 1157533965415399438) (lf 11812577450) (lf 11812577450)) (node (lf 61028197556239) (lf 115456103563272) (lf 61028197556239) (lf 61028197556239)) (node (lf 1117027414004367540) (lf 9076689879462610255894) (lf 1117027414004367540) (lf 1117027414004367540)) (node (lf 6862900449926877265948) (lf 135247849963628) (lf 6862900449926877265948) (lf 6862900449926877265948))) (node (node (lf 64324987297813) (lf 1098966830100152346) (lf 64324987297813) (lf 64324987297813)) (node (lf 103367511432038939215052822) (lf 135247849668620) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 114852675792889672658419804) (lf 9002956948562189631514) (lf 114852675792889672658419804) (lf 114852675792889672658419804)) (lf 8043618172535514284062))))) (node (node (node (node (node (lf 40134926016521) (lf 8043681222930297585694) (lf 40134926016521) (lf 40134926016521)) (node (lf 134152768102578) (lf 91270269943844) (lf 134152768102578) (lf 134152768102578)) (node (lf 135804250415255) (lf 1108000964973576204) (lf 135804250415255) (lf 135804250415255)) (node (lf 1153060609606975676) (lf 1107970178648211482) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 1253401) (lf 8043618185729653817398) (lf 1253401) (lf 1253401)) (node (lf 138001394393267) (lf 97867340005426) (lf 138001394393267) (lf 138001394393267)) (node (lf 8389369941) (lf 9002956941965119864846) (lf 8389369941) (lf 8389369941)) (node (lf 3490125) (lf 765703203366191142) (lf 3490125) (lf 3490125))) (node (node (lf 8191210140627843072142) (lf 93469293944874) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 1548465) (lf 7247855624) (lf 1548465) (lf 1548465)) (node (lf 16577781927) (lf 134148203823124) (lf 16577781927) (lf 16577781927)) (node (lf 7600770206279531741200) (lf 1107983372787466290) (lf 7600770206279531741200) (lf 7600770206279531741200))) (node (node (lf 26941189349415) (lf 88520216379406) (lf 26941189349415) (lf 26941189349415)) (node (lf 122059751022790) (lf 134148204101640) (lf 122059751022790) (lf 122059751022790)) (node (lf 69827109511223) (lf 1098960780235718678) (lf 69827109511223) (lf 69827109511223)) (node (lf 7895918118056491204636) (lf 1126034055449444462) (lf 7895918118056491204636) (lf 7895918118056491204636)))) (node (node (node (lf 43432789811215) (lf 8043708250025619996712) (lf 43432789811215) (lf 43432789811215)) (node (lf 101717107859607) (lf 7248052257) (lf 101717107859607) (lf 101717107859607)) (node (lf 5973401673) (lf 693632410356760590) (lf 5973401673) (lf 5973401673)) (node (lf 1153061708849987774) (lf 1107976775717404708) (lf 1153061708849987774) (lf 1153061708849987774))) (node (node (lf 50031738724379) (lf 9372062982216054931510) (lf 50031738724379) (lf 50031738724379)) (node (lf 9224218816401005428890) (lf 141300532609094) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 8523604059) (lf 1125982378402168852) (lf 8523604059) (lf 8523604059)) (node (lf 3375473) (lf 1125991174495895590) (lf 3375473) (lf 3375473))) (node (node (lf 30239724216359) (lf 115454224113672) (lf 30239724216359) (lf 30239724216359)) (node (lf 47834058006599) (lf 1098962979258581000) (lf 47834058006599) (lf 47834058006599)) (node (lf 7584194605) (lf 1126034055449444372) (lf 7584194605) (lf 7584194605)) (node (lf 9371864802941729341456) (lf 108858899513414) (lf 9371864802941729341456) (lf 9371864802941729341456))) (node (node (lf 7010555477762724118670) (lf 115459526115348) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 14027432137) (lf 84664811470860) (lf 14027432137) (lf 14027432137)) (node (lf 9372063017957968363702) (lf 747682203089272858) (lf 9372063017957968363702) (lf 9372063017957968363702)) (lf 7600869292068403839004))) (node (node (node (lf 26939175854089) (lf 9372026947921477763116) (lf 26939175854089) (lf 26939175854089)) (node (lf 3825655833) (lf 1157522971909570598) (lf 3825655833) (lf 3825655833)) (node (lf 16711885001) (lf 78072707842062) (lf 16711885001) (lf 16711885001)) (node (lf 3440913) (lf 1107983372787269668) (lf 3440913) (lf 3440913))) (node (node (lf 51129237069845) (lf 8855365009061525962828) (lf 51129237069845) (lf 51129237069845)) (node (lf 12685058205) (lf 141303753916490) (lf 12685058205) (lf 12685058205)) (node (lf 778329) (lf 134148203511828) (lf 778329) (lf 778329)) (node (lf 3539325) (lf 945849385739698218) (lf 3539325) (lf 3539325))) (node (node (lf 26940786663433) (lf 91270269943820) (lf 26940786663433) (lf 26940786663433)) (node (lf 1477229061658451976) (lf 1098969576328445960) (lf 1477229061658451976) (lf 1477229061658451976)) (node (lf 13577380161132323012656) (lf 945838390623109142) (lf 13577380161132323012656) (lf 13577380161132323012656)) (node (lf 6862900447727854010392) (lf 9224480031222948347974) (lf 6862900447727854010392) (lf 6862900447727854010392))) (node (node (lf 16174686383) (lf 88520752971798) (lf 16174686383) (lf 16174686383)) (node (lf 133055269994707) (lf 891803990382395404) (lf 133055269994707) (lf 133055269994707)) (node (lf 2056315) (lf 6567806586843004485658) (lf 2056315) (lf 2056315)) (lf 7600977378459460927516))) (node (node (node (lf 47830836387863) (lf 9371873826633658515502) (lf 47830836387863) (lf 47830836387863)) (node (lf 1531963) (lf 891806195512819754) (lf 1531963) (lf 1531963)) (node (lf 138003542139035) (lf 7748434229762512535566) (lf 138003542139035) (lf 138003542139035)) (node (lf 3424553) (lf 115456103563300) (lf 3424553) (lf 3424553))) (node (node (lf 52228882915343) (lf 9372062995410194464846) (lf 52228882915343) (lf 52228882915343)) (node (lf 17114325179) (lf 17247879276) (lf 17114325179) (lf 17114325179)) (node (lf 1777825) (lf 891810587452260372) (lf 1777825) (lf 1777825)) (node (lf 7895891089861657165840) (lf 1107978974741250090) (lf 7895891089861657165840) (lf 7895891089861657165840))) (node (node (lf 128655344124075) (lf 88520215658510) (lf 128655344124075) (lf 128655344124075)) (node (lf 51132458688525) (lf 108858899480584) (lf 51132458688525) (lf 51132458688525)) (node (lf 68727597867093) (lf 9224137731262988501014) (lf 68727597867093) (lf 68727597867093)) (node (lf 9371864807339775852568) (lf 115456103776338) (lf 9371864807339775852568) (lf 9371864807339775852568))) (node (node (lf 133053122248883) (lf 801729254693158938) (lf 133053122248883) (lf 133053122248883)) (node (lf 1098999269854716114) (lf 1107983372787269644) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 138004481663163) (lf 7748524308352129875994) (lf 138004481663163) (lf 138004481663163)) (lf 7600842271570151194654)))) (node (node (node (node (lf 39585103085577) (lf 8855364983772758523934) (lf 39585103085577) (lf 39585103085577)) (node (lf 31339772796967) (lf 93467145748516) (lf 31339772796967) (lf 31339772796967)) (node (lf 118211661586583) (lf 137447141638156) (lf 118211661586583) (lf 118211661586583)) (node (lf 2089087) (lf 1125984577426145306) (lf 2089087) (lf 2089087))) (node (node (lf 31337759285257) (lf 8043708257722201391158) (lf 31337759285257) (lf 31337759285257)) (node (lf 105015911276699) (lf 97867340283954) (lf 105015911276699) (lf 105015911276699)) (node (lf 14832853205) (lf 1098956382189486094) (lf 14832853205) (lf 14832853205)) (node (lf 3424599) (lf 891803992932794406) (lf 3424599) (lf 3424599))) (node (node (lf 270361) (lf 10804625416) (lf 270361) (lf 270361)) (node (lf 1515681) (lf 1107963581577674760) (lf 1515681) (lf 1515681)) (node (lf 16712081577) (lf 115456103563284) (lf 16712081577) (lf 16712081577)) (node (lf 6862945479326081286160) (lf 9002956961756329164850) (lf 6862945479326081286160) (lf 6862945479326081286160))) (node (node (lf 34637770743823) (lf 1098966829294845966) (lf 34637770743823) (lf 34637770743823)) (node (lf 999913480378695822) (lf 135247849963528) (lf 999913480378695822) (lf 999913480378695822)) (node (lf 69277286588470) (lf 945838392502534166) (lf 69277286588470) (lf 69277286588470)) (lf 9297870667660967264284))) (node (node (node (lf 42882966880271) (lf 9371765739143089799212) (lf 42882966880271) (lf 42882966880271)) (node (lf 100617327796375) (lf 10805428260) (lf 100617327796375) (lf 100617327796375)) (node (lf 8120901717) (lf 693632415188598798) (lf 8120901717) (lf 8120901717)) (node (lf 1056889) (lf 93463454760996) (lf 1056889) (lf 1056889))) (node (node (lf 49481915793435) (lf 9298086856935755857978) (lf 49481915793435) (lf 49481915793435)) (node (lf 4094124061) (lf 1107994370789785670) (lf 4094124061) (lf 4094124061)) (node (lf 6375989279) (lf 84669643309076) (lf 6375989279) (lf 6375989279)) (node (lf 3506545) (lf 801734197126774826) (lf 3506545) (lf 3506545))) (node (node (lf 3624255527) (lf 17247862792) (lf 3624255527) (lf 3624255527)) (node (lf 5771952199) (lf 93461307228168) (lf 5771952199) (lf 5771952199)) (node (lf 8389501005) (lf 6567734527049943171094) (lf 8389501005) (lf 8389501005)) (node (lf 9371927853336512643088) (lf 945864780647383110) (lf 9371927853336512643088) (lf 9371927853336512643088))) (node (node (lf 855780697969049742) (lf 141303619682324) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 14027399313) (lf 91262015537164) (lf 14027399313) (lf 14027399313)) (node (lf 9372058511608756486326) (lf 84667361689626) (lf 9372058511608756486326) (lf 9372058511608756486326)) (lf 8043600157037493141532))) (node (node (node (lf 936845490254913678) (lf 7896026214343152943150) (lf 936845490254913678) (lf 936845490254913678)) (node (lf 3825541145) (lf 141298384846886) (lf 3825541145) (lf 3825541145)) (node (lf 67626206978123) (lf 7305658328797149446158) (lf 67626206978123) (lf 67626206978123)) (node (lf 3408153) (lf 108858899480612) (lf 3408153) (lf 3408153))) (node (node (lf 85837127663781805736280084) (lf 9372026965513663807564) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 16980091037) (lf 141301337915474) (lf 16980091037) (lf 16980091037)) (node (lf 106390194915959185433296928) (lf 945847186716147732) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3506559) (lf 1107978974740955178) (lf 3506559) (lf 3506559))) (node (node (lf 12416524455) (lf 108862456250380) (lf 12416524455) (lf 12416524455)) (node (lf 14027399367) (lf 93465736462344) (lf 14027399367) (lf 14027399367)) (node (lf 16577896691) (lf 1107967979624366102) (lf 16577896691) (lf 16577896691)) (node (lf 7379472332187444281368) (lf 1108000964973576266) (lf 7379472332187444281368) (lf 7379472332187444281368))) (node (node (lf 11879653521) (lf 88520753266710) (lf 11879653521) (lf 11879653521)) (node (lf 48933972369429) (lf 891806189405683724) (lf 48933972369429) (lf 48933972369429)) (node (lf 69827243499579) (lf 765696606430642202) (lf 69827243499579) (lf 69827243499579)) (lf 8043744272225569259548))) (node (node (node (lf 47281013456919) (lf 9371927869829187059758) (lf 47281013456919) (lf 47281013456919)) (node (lf 67624193450035) (lf 141298653282346) (lf 67624193450035) (lf 67624193450035)) (node (lf 138003407855771) (lf 891790796511559694) (lf 138003407855771) (lf 138003407855771)) (node (lf 3359035) (lf 7382859812) (lf 3359035) (lf 3359035))) (node (node (lf 86441664369572614550798350) (lf 9298140915524447191126) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 12819226783) (lf 137447611514988) (lf 12819226783) (lf 12819226783)) (node (lf 1925351) (lf 1107983372787269652) (lf 1925351) (lf 1925351)) (node (lf 6198808649475800924176) (lf 9224480015829785559082) (lf 6198808649475800924176) (lf 6198808649475800924176))) (node (node (lf 59926403964965) (lf 747686058359308302) (lf 59926403964965) (lf 59926403964965)) (node (lf 1695823) (lf 1126008766681628680) (lf 1695823) (lf 1695823)) (node (lf 139104664576213) (lf 801723204292198422) (lf 139104664576213) (lf 139104664576213)) (node (lf 9371927857734559154200) (lf 1098993765584846930) (lf 9371927857734559154200) (lf 9371927857734559154200))) (node (node (lf 31339638579237) (lf 88521021407258) (lf 31339638579237) (lf 31339638579237)) (node (lf 52232641470535) (lf 1098987168514752524) (lf 52232641470535) (lf 52232641470535)) (node (lf 9372081034554964132026) (lf 9076689881661633511450) (lf 9372081034554964132026) (lf 9372081034554964132026)) (lf 7896026205547059920926)))) (node (node (node (node (lf 42334217707533) (lf 8043744273325080887326) (lf 42334217707533) (lf 42334217707533)) (node (lf 65424633258023) (lf 108856349065249) (lf 65424633258023) (lf 65424633258023)) (node (lf 135804116066455) (lf 1126035154961088524) (lf 135804116066455) (lf 135804116066455)) (node (lf 69826975227999) (lf 765703198936973348) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 84628054252200188107194376) (lf 9371900852629469298742) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 102816351084699) (lf 1107983375673507890) (lf 102816351084699) (lf 102816351084699)) (node (lf 14832804045) (lf 1125977980356378638) (lf 14832804045) (lf 14832804045)) (node (lf 3375457) (lf 1098969576328740902) (lf 3375457) (lf 3375457))) (node (node (lf 1319065) (lf 88520752545800) (lf 1319065) (lf 1319065)) (node (lf 2105505) (lf 945838390622994440) (lf 2105505) (lf 2105505)) (node (lf 136355549855912) (lf 7382859796) (lf 136355549855912) (lf 136355549855912)) (node (lf 6862963493724590800912) (lf 1107983372787744818) (lf 6862963493724590800912) (lf 6862963493724590800912))) (node (node (lf 91277957943850287122169870) (lf 1157562552718147598) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 5436448841) (lf 891790796242665484) (lf 5436448841) (lf 5436448841)) (node (lf 140204444672215) (lf 1098960780235997206) (lf 140204444672215) (lf 140204444672215)) (lf 6862963500321660567580))) (node (node (node (lf 95668115996815) (lf 7896125292435443646508) (lf 95668115996815) (lf 95668115996815)) (node (lf 135802505322663) (lf 141303619682340) (lf 135802505322663) (lf 135802505322663)) (node (lf 8120901657) (lf 9224065669270903930894) (lf 8120901657) (lf 8120901657)) (node (lf 2105593) (lf 1098971775351734308) (lf 2105593) (lf 2105593))) (node (node (lf 102265185861787) (lf 9298122885732774887482) (lf 102265185861787) (lf 102265185861787)) (node (lf 4094009373) (lf 141301337702474) (lf 4094009373) (lf 4094009373)) (node (lf 17114587355) (lf 1125984577425457172) (lf 17114587355) (lf 17114587355)) (node (lf 3424633) (lf 9002812842170206535722) (lf 3424633) (lf 3424633))) (node (node (lf 1035927981531660455) (lf 137449758998536) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 1035945575865450695) (lf 115454224138248) (lf 1035945575865450695) (lf 1035945575865450695)) (node (lf 69826572574767) (lf 9002704744784033169430) (lf 69826572574767) (lf 69826572574767)) (node (lf 6198808653873847435288) (lf 1098987168515063878) (lf 6198808653873847435288) (lf 6198808653873847435288))) (node (node (lf 3288703017) (lf 747686058896179222) (lf 3288703017) (lf 3288703017)) (node (lf 49483795300435) (lf 115454224138252) (lf 49483795300435) (lf 49483795300435)) (node (lf 13872528070710259286072) (lf 1098962979258662938) (lf 13872528070710259286072) (lf 13872528070710259286072)) (lf 7822257242551085383708))) (node (node (node (lf 46731190542357) (lf 9297996778346138517550) (lf 46731190542357) (lf 46731190542357)) (node (lf 12416639129) (lf 91270270533670) (lf 12416639129) (lf 12416639129)) (node (lf 52232909840411) (lf 747675610851360782) (lf 52232909840411) (lf 52232909840411)) (node (lf 3375389) (lf 1126008766681628708) (lf 3375389) (lf 3375389))) (node (node (lf 120957017759898) (lf 9150548944137946316878) (lf 120957017759898) (lf 120957017759898)) (node (lf 8523341883) (lf 1157559258746617938) (lf 8523341883) (lf 8523341883)) (node (lf 2105567) (lf 891806189405683732) (lf 2105567) (lf 2105567)) (node (lf 6198790635077291409424) (lf 9002956957358282653738) (lf 6198790635077291409424) (lf 6198790635077291409424))) (node (node (lf 3087368235) (lf 141301337702412) (lf 3087368235) (lf 3087368235)) (node (lf 50033081294923) (lf 1125993373518610440) (lf 50033081294923) (lf 50033081294923)) (node (lf 16846348531) (lf 6567806584643981230102) (lf 16846348531) (lf 16846348531)) (node (lf 8043555118842196099096) (lf 135247849947210) (lf 8043555118842196099096) (lf 8043555118842196099096))) (node (node (lf 32439284441139) (lf 1157560354231730198) (lf 32439284441139) (lf 32439284441139)) (node (lf 102762974726248130400632852) (lf 93465870680076) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 69277487677498) (lf 7305712378589747757082) (lf 69277487677498) (lf 69277487677498)) (lf 9371927859933582409756))) (node (node (node (lf 118209782161559) (lf 9371864822732938641460) (lf 118209782161559) (lf 118209782161559)) (node (lf 67623924949035) (lf 93469293789226) (lf 67623924949035) (lf 67623924949035)) (node (lf 1126021967399051418) (lf 9076689875064563744782) (lf 1126021967399051418) (lf 1126021967399051418)) (node (lf 3440961) (lf 135247849963556) (lf 3440961) (lf 3440961))) (node (node (lf 105014032031887) (lf 9298239996915272777818) (lf 105014032031887) (lf 105014032031887)) (node (lf 516145) (lf 141304022384750) (lf 516145) (lf 516145)) (node (lf 958573) (lf 108858899480596) (lf 958573) (lf 958573)) (node (lf 7379400270195359711248) (lf 891810590136778802) (lf 7379400270195359711248) (lf 7379400270195359711248))) (node (node (lf 59926403915789) (lf 801729253887852558) (lf 59926403915789) (lf 59926403915789)) (node (lf 61028197556295) (lf 135247849668616) (lf 61028197556295) (lf 61028197556295)) (node (lf 139104664330421) (lf 891795196839772182) (lf 139104664330421) (lf 139104664330421)) (node (lf 6420178592157042720796) (lf 9224471030620763357266) (lf 6420178592157042720796) (lf 6420178592157042720796))) (node (node (lf 64324987412501) (lf 88521021685786) (lf 64324987412501) (lf 64324987412501)) (node (lf 65427317907527) (lf 7248363532) (lf 65427317907527) (lf 65427317907527)) (node (lf 68727732084845) (lf 1107970178647932954) (lf 68727732084845) (lf 68727732084845)) (lf 7600896314765679738910)))) (node (node (node (node (lf 41784394776589) (lf 9371927861033094037534) (lf 41784394776589) (lf 41784394776589)) (node (lf 93696104730989123407757334) (lf 10805133348) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 9076770979996205891734) (lf 7748308128972945932302) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 1153061709118619870) (lf 945847186716147748) (lf 1153061709118619870) (lf 1153061709118619870))) (node (node (lf 118759605141657) (lf 9371909859828724056118) (lf 118759605141657) (lf 118759605141657)) (node (lf 7010609527555859234970) (lf 141300532330566) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 14832738461) (lf 891795194289242132) (lf 14832738461) (lf 14832738461)) (node (lf 3490145) (lf 9224317884044176670758) (lf 3490145) (lf 3490145))) (node (node (lf 3557105701) (lf 93469293232136) (lf 3557105701) (lf 3557105701)) (node (lf 1745097) (lf 1125982378402168840) (lf 1745097) (lf 1745097)) (node (lf 16846250155) (lf 134148204118036) (lf 16846250155) (lf 16846250155)) (node (lf 7896026197850478526480) (lf 1125997771565678642) (lf 7896026197850478526480) (lf 7896026197850478526480))) (node (node (lf 105015105904807) (lf 97867339808788) (lf 105015105904807) (lf 105015105904807)) (node (lf 14027448525) (lf 82465788182540) (lf 14027448525) (lf 14027448525)) (node (lf 140204310323383) (lf 1107967979624972310) (lf 140204310323383) (lf 140204310323383)) (lf 6862972507520915324956))) (node (node (node (lf 113261375897743) (lf 8855364991469339918380) (lf 113261375897743) (lf 113261375897743)) (node (lf 9076653869361651925142) (lf 141304022384676) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 14564384921) (lf 891790796242845710) (lf 14564384921) (lf 14564384921)) (node (lf 3482023) (lf 97861501337636) (lf 3482023) (lf 3482023))) (node (node (lf 119859250970779) (lf 9298140900131284402234) (lf 119859250970779) (lf 119859250970779)) (node (lf 12685107373) (lf 17247879242) (lf 12685107373) (lf 12685107373)) (node (lf 14967038111) (lf 4966350868) (lf 14967038111) (lf 14967038111)) (node (lf 3391869) (lf 891806192090267690) (lf 3391869) (lf 3391869))) (node (node (lf 1384489) (lf 141297310679052) (lf 1384489) (lf 1384489)) (node (lf 1646665) (lf 135247849357320) (lf 1646665) (lf 1646665)) (node (lf 61580100878382) (lf 765694402843934742) (lf 61580100878382) (lf 61580100878382)) (node (lf 7895909108658213191704) (lf 1107994367904038982) (lf 7895909108658213191704) (lf 7895909108658213191704))) (node (node (lf 7583703057) (lf 801729254424723478) (lf 7583703057) (lf 7583703057)) (node (lf 120410953392339) (lf 135247849357324) (lf 120410953392339) (lf 120410953392339)) (node (lf 16712130745) (lf 7748380193164053757978) (lf 16712130745) (lf 16712130745)) (lf 9150422815860589019164))) (node (node (node (lf 46182978224149) (lf 8043708253324154880046) (lf 46182978224149) (lf 46182978224149)) (node (lf 16711622837) (lf 1125991177113255974) (lf 16711622837) (lf 16711622837)) (node (lf 67626072629275) (lf 765690009226657806) (lf 67626072629275) (lf 67626072629275)) (node (lf 3408159) (lf 134148203823140) (lf 3408159) (lf 3408159))) (node (node (lf 17044242358287) (lf 9150566958536455831630) (lf 17044242358287) (lf 17044242358287)) (node (lf 8523341855) (lf 1157562557281550418) (lf 8523341855) (lf 8523341855)) (node (lf 2105565) (lf 93465870680084) (lf 2105565) (lf 2105565)) (node (lf 7379382255796850196496) (lf 1098971775352274986) (lf 7379382255796850196496) (lf 7379382255796850196496))) (node (node (lf 129205167055019) (lf 135250735710220) (lf 129205167055019) (lf 129205167055019)) (node (lf 6040436811) (lf 97863783038984) (lf 6040436811) (lf 6040436811)) (node (lf 16846315699) (lf 765694407273168918) (lf 16846315699) (lf 16846315699)) (node (lf 7600878297068635340824) (lf 137447141654602) (lf 7600878297068635340824) (lf 7600878297068635340824))) (node (node (lf 102816619602099) (lf 747686059164614682) (lf 102816619602099) (lf 102816619602099)) (node (lf 134705007206611) (lf 945853783786012684) (lf 134705007206611) (lf 134705007206611)) (node (lf 139105067032763) (lf 9002812833374113513498) (lf 139105067032763) (lf 139105067032763)) (lf 8043537107742221467678))) (node (node (node (lf 963870386419859607) (lf 8043744285419708792884) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 94905178124558541550665754) (lf 1157560355573907498) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 6241869901) (lf 1107963581578166286) (lf 6241869901) (lf 6241869901)) (node (lf 3547567) (lf 1126035154961088548) (lf 3547567) (lf 3547567))) (node (node (lf 7010483411371519295630) (lf 9372081032898448162936) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 1564849) (lf 1126035157578367094) (lf 1564849) (lf 1564849)) (node (lf 2023655) (lf 1126008766681628692) (lf 2023655) (lf 2023655)) (node (lf 6198817656675055681552) (lf 945853783786209330) (lf 6198817656675055681552) (lf 6198817656675055681552))) (node (node (lf 103365905588394) (lf 88520216100878) (lf 103365905588394) (lf 103365905588394)) (node (lf 61028197523471) (lf 1098993765584617480) (lf 61028197523471) (lf 61028197523471)) (node (lf 1135041812513849524) (lf 9224263832052555104278) (lf 1135041812513849524) (lf 1135041812513849524)) (node (lf 7379409283991684235292) (lf 1108019656671527020) (lf 7379409283991684235292) (lf 7379409283991684235292))) (node (node (lf 134702591025331) (lf 1107974029354909722) (lf 134702591025331) (lf 134702591025331)) (node (lf 119311441748167) (lf 137447141359628) (lf 119311441748167) (lf 119311441748167)) (node (lf 114852675792889672658288700) (lf 9076743924857162055706) (lf 114852675792889672658288700) (lf 114852675792889672658288700)) (lf 8855274911780210950174))))) (node (node (node (node (node (lf 40134926082057) (lf 7600977379558972555294) (lf 40134926082057) (lf 40134926082057)) (node (lf 134153036538034) (lf 141298384551972) (lf 134153036538034) (lf 134153036538034)) (node (lf 122609976631495) (lf 1126015363751493644) (lf 122609976631495) (lf 122609976631495)) (node (lf 9445872513900345000124) (lf 1125984577426128922) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 13745439023113) (lf 9371846809433940754486) (lf 13745439023113) (lf 13745439023113)) (node (lf 103916399583387) (lf 141299190153266) (lf 103916399583387) (lf 103916399583387)) (node (lf 6241820701) (lf 9076743918260092289038) (lf 6241820701) (lf 6241820701)) (node (lf 3457359) (lf 801731998103519270) (lf 3457359) (lf 3457359))) (node (node (lf 1318945) (lf 141301337702433) (lf 1318945) (lf 1318945)) (node (lf 1548449) (lf 78066667864072) (lf 1548449) (lf 1548449)) (node (lf 15503777959) (lf 135247849668628) (lf 15503777959) (lf 15503777959)) (node (lf 8043492064049366286352) (lf 1125997771565383730) (lf 8043492064049366286352) (lf 8043492064049366286352))) (node (node (lf 34637770743847) (lf 141296774512654) (lf 34637770743847) (lf 34637770743847)) (node (lf 999913480378695822) (lf 135247849947144) (lf 999913480378695822) (lf 999913480378695822)) (node (lf 66528440148023) (lf 1107967979624677398) (lf 66528440148023) (lf 66528440148023)) (node (lf 8043492070646436053020) (lf 1126035154961088622) (lf 8043492070646436053020) (lf 8043492070646436053020)))) (node (node (node (lf 43433863553039) (lf 7527055302971760164908) (lf 43433863553039) (lf 43433863553039)) (node (lf 135802102669479) (lf 8657928228) (lf 135802102669479) (lf 135802102669479)) (node (lf 8120901719) (lf 6567734522651896659982) (lf 8120901719) (lf 8120901719)) (node (lf 2105473) (lf 1125991174495322148) (lf 2105473) (lf 2105473))) (node (node (lf 50031738740763) (lf 9372080996614564446262) (lf 50031738740763) (lf 50031738740763)) (node (lf 9224227823600260169882) (lf 108862456578118) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 6376087583) (lf 84664811470868) (lf 6376087583) (lf 6376087583)) (node (lf 3441009) (lf 1125991174495911974) (lf 3441009) (lf 3441009))) (node (node (lf 29689901285415) (lf 115459526115336) (lf 29689901285415) (lf 29689901285415)) (node (lf 47284235075655) (lf 1107970178647539720) (lf 47284235075655) (lf 47284235075655)) (node (lf 68727060930637) (lf 1126035154961088532) (lf 68727060930637) (lf 68727060930637)) (node (lf 7896134284241535614992) (lf 108859033731142) (lf 7896134284241535614992) (lf 7896134284241535614992))) (node (node (lf 855780697969082534) (lf 10805411860) (lf 855780697969082534) (lf 855780697969082534)) (node (lf 16174948557) (lf 765696601867108364) (lf 16174948557) (lf 16174948557)) (node (lf 9372063017957968232630) (lf 765696601867190298) (lf 9372063017957968232630) (lf 9372063017957968232630)) (lf 8043591149838238384156))) (node (node (node (lf 82209907429036952849072140) (lf 9372080991117006307372) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 3825639465) (lf 891803996489564198) (lf 3825639465) (lf 3825639465)) (node (lf 16711884953) (lf 1098956382188896270) (lf 16711884953) (lf 16711884953)) (node (lf 3457297) (lf 1125997771565187108) (lf 3457297) (lf 3457297))) (node (node (lf 33537051025421) (lf 9298086866831360507980) (lf 33537051025421) (lf 33537051025421)) (node (lf 16980091061) (lf 137449758998602) (lf 16980091061) (lf 16980091061)) (node (lf 761945) (lf 135247849357332) (lf 761945) (lf 761945)) (node (lf 3359103) (lf 93465736724522) (lf 3359103) (lf 3359103))) (node (node (lf 31338833174537) (lf 93461307203596) (lf 31338833174537) (lf 31338833174537)) (node (lf 14027399367) (lf 891806189405683720) (lf 14027399367) (lf 14027399367)) (node (lf 13577380161132188794928) (lf 82470620135446) (lf 13577380161132188794928) (lf 13577380161132188794928)) (node (lf 7600770210677578252312) (lf 115455969345610) (lf 7600770210677578252312) (lf 7600770210677578252312))) (node (node (lf 11879686313) (lf 141297311105046) (lf 11879686313) (lf 11879686313)) (node (lf 133055538430163) (lf 945847186716147724) (lf 133055538430163) (lf 133055538430163)) (node (lf 69827377979483) (lf 7305676349792728727578) (lf 69827377979483) (lf 69827377979483)) (lf 9371864809538799108124))) (node (node (node (lf 47832447000599) (lf 8855401021365870575662) (lf 47832447000599) (lf 47832447000599)) (node (lf 33539064487979) (lf 891806193365336106) (lf 33539064487979) (lf 33539064487979)) (node (lf 138003676356819) (lf 801718806245687310) (lf 138003676356819) (lf 138003676356819)) (node (lf 3506477) (lf 1098993765584617508) (lf 3506477) (lf 3506477))) (node (node (lf 52231030431771) (lf 9372081009808703979598) (lf 52231030431771) (lf 52231030431771)) (node (lf 12819292335) (lf 141303619682412) (lf 12819292335) (lf 12819292335)) (node (lf 2105553) (lf 97861501337620) (lf 2105553) (lf 2105553)) (node (lf 8043465042451602014224) (lf 1125993373519167530) (lf 8043465042451602014224) (lf 8043465042451602014224))) (node (node (lf 1417261) (lf 725162012908371982) (lf 1417261) (lf 1417261)) (node (lf 59928551710733) (lf 108859033698312) (lf 59928551710733) (lf 59928551710733)) (node (lf 68727597867061) (lf 7305712376390724501526) (lf 68727597867061) (lf 68727597867061)) (node (lf 7896134288639582126104) (lf 1098993765584830546) (lf 7896134288639582126104) (lf 7896134288639582126104))) (node (node (lf 133053390684339) (lf 1157522971104264218) (lf 133053390684339) (lf 133053390684339)) (node (lf 1761367) (lf 945864778902454284) (lf 1761367) (lf 1761367)) (node (lf 9372081034555501134042) (lf 891797395863027738) (lf 9372081034555501134042) (lf 9372081034555501134042)) (lf 8043564129339985739806)))) (node (node (node (node (lf 39585103151113) (lf 9298086841542593069086) (lf 39585103151113) (lf 39585103151113)) (node (lf 34638307680295) (lf 141298653020196) (lf 34638307680295) (lf 34638307680295)) (node (lf 135804116164759) (lf 134148204118028) (lf 135804116164759) (lf 135804116164759)) (node (lf 69827243729007) (lf 9076897047244492931098) (lf 69827243729007) (lf 69827243729007))) (node (node (lf 48929945329673) (lf 8855364996966898057270) (lf 48929945329673) (lf 48929945329673)) (node (lf 138001528610995) (lf 141299190431794) (lf 138001528610995) (lf 138001528610995)) (node (lf 14832853197) (lf 1107963581578444814) (lf 14832853197) (lf 14832853197)) (node (lf 3473751) (lf 9224263840848648126502) (lf 3473751) (lf 3473751))) (node (node (lf 270353) (lf 17247076360) (lf 270353) (lf 270353)) (node (lf 2105529) (lf 7247921160) (lf 2105529) (lf 2105529)) (node (lf 16174882985) (lf 1098993765584617492) (lf 16174882985) (lf 16174882985)) (node (lf 8043537100045640073232) (lf 9224317890641246437426) (lf 8043537100045640073232) (lf 8043537100045640073232))) (node (node (lf 61026049810447) (lf 1107974028549603342) (lf 61026049810447) (lf 61026049810447)) (node (lf 122059683840142) (lf 1108019656671526920) (lf 122059683840142) (lf 122059683840142)) (node (lf 65978684325942) (lf 9002956946363166375958) (lf 65978684325942) (lf 65978684325942)) (lf 9371657643955939688476))) (node (node (node (lf 42884040622095) (lf 7527109346167288709164) (lf 42884040622095) (lf 42884040622095)) (node (lf 135801968418983) (lf 8657944612) (lf 135801968418983) (lf 135801968418983)) (node (lf 5973385241) (lf 693632415322816526) (lf 5973385241) (lf 5973385241)) (node (lf 1056881) (lf 945849385739436068) (lf 1056881) (lf 1056881))) (node (node (lf 49481915809819) (lf 9371873833230728282170) (lf 49481915809819) (lf 49481915809819)) (node (lf 8389107771) (lf 1157560357452955718) (lf 8389107771) (lf 8389107771)) (node (lf 8523603999) (lf 84669777526804) (lf 8523603999) (lf 8523603999)) (node (lf 3539313) (lf 7748434245155675324458) (lf 3539313) (lf 3539313))) (node (node (lf 100617059377319) (lf 10805428232) (lf 100617059377319) (lf 100617059377319)) (node (lf 5772001351) (lf 97859890610184) (lf 5772001351) (lf 5772001351)) (node (lf 7315497005) (lf 7305604289999667413014) (lf 7315497005) (lf 7315497005)) (node (lf 9372026932528314974224) (lf 9002956972751445442630) (lf 9372026932528314974224) (lf 9372026932528314974224))) (node (node (lf 855780147877691534) (lf 135250735710228) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 16174948497) (lf 97859890610188) (lf 16174948497) (lf 16174948497)) (node (lf 2039929) (lf 945840589646364698) (lf 2039929) (lf 2039929)) (lf 9371765730346996776988))) (node (node (node (lf 936845490254913678) (lf 9150404811357684154414) (lf 936845490254913678) (lf 936845490254913678)) (node (lf 8120639513) (lf 945847192018108454) (lf 8120639513) (lf 8120639513)) (node (lf 51133398212635) (lf 747675608435441678) (lf 51133398212635) (lf 51133398212635)) (node (lf 3424537) (lf 108859033698340) (lf 3424537) (lf 3424537))) (node (node (lf 85837127663781805736280076) (lf 9372081008709192351820) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 4228341815) (lf 115459526344786) (lf 4228341815) (lf 4228341815)) (node (lf 1827037) (lf 1098969576328445972) (lf 1827037) (lf 1827037)) (node (lf 3539327) (lf 1125993373518872618) (lf 3539327) (lf 3539327))) (node (node (lf 101166882300070) (lf 141300532297740) (lf 101166882300070) (lf 101166882300070)) (node (lf 14564270279) (lf 93465870680072) (lf 14564270279) (lf 14564270279)) (node (lf 16846332147) (lf 1125982378402283542) (lf 16846332147) (lf 16846332147)) (node (lf 7527046284777389129752) (lf 1126015363751493706) (lf 7527046284777389129752) (lf 7527046284777389129752))) (node (node (lf 16174686377) (lf 141297311399958) (lf 16174686377) (lf 16174686377)) (node (lf 51132995624981) (lf 93463454760972) (lf 51132995624981) (lf 51132995624981)) (node (lf 69277555056730) (lf 9002776804577094483994) (lf 69277555056730) (lf 69277555056730)) (lf 8855419025868775440412))) (node (node (node (lf 47282624069655) (lf 9372062977818008420398) (lf 47282624069655) (lf 47282624069655)) (node (lf 34638576050203) (lf 945849391041364010) (lf 34638576050203) (lf 34638576050203)) (node (lf 1126021967399051474) (lf 891790798793261070) (lf 1126021967399051474) (lf 1126021967399051474)) (node (lf 3506491) (lf 135247849947172) (lf 3506491) (lf 3506491))) (node (node (lf 86441664369572614550765582) (lf 9371927891819419615318) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 17114325167) (lf 141304022384748) (lf 17114325167) (lf 17114325167)) (node (lf 1990887) (lf 1125997771565187092) (lf 1990887) (lf 1990887)) (node (lf 6420169578360718196752) (lf 891810587720859698) (lf 6420169578360718196752) (lf 6420169578360718196752))) (node (node (lf 59926403964941) (lf 1157516373229092878) (lf 59926403964941) (lf 59926403964941)) (node (lf 44535523139655) (lf 115454224449544) (lf 44535523139655) (lf 44535523139655)) (node (lf 139104933028053) (lf 801723204426416150) (lf 139104933028053) (lf 139104933028053)) (node (lf 9372026936926361485336) (lf 1108000964973805650) (lf 9372026936926361485336) (lf 9372026936926361485336))) (node (node (lf 33538661834789) (lf 141297579540506) (lf 33538661834789) (lf 33538661834789)) (node (lf 65426781003847) (lf 1107994367903711244) (lf 65426781003847) (lf 65426781003847)) (node (lf 9298289549712696230074) (lf 9224263834251578359834) (lf 9298289549712696230074) (lf 9298289549712696230074)) (lf 8043600158137004769310)))) (node (node (node (node (lf 42334217805837) (lf 8855419026968287068190) (lf 42334217805837) (lf 42334217805837)) (node (lf 65424633258007) (lf 108862456250404) (lf 65424633258007) (lf 65424633258007)) (node (lf 9076798002144061571270) (lf 945833992576466958) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 115457138711704186634616894) (lf 801731996492808228) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 101165808427158) (lf 8043744286519220420662) (lf 101165808427158) (lf 101165808427158)) (node (lf 138001260109995) (lf 1157560356110778418) (lf 138001260109995) (lf 138001260109995)) (node (lf 16980353237) (lf 9076897040647423164430) (lf 16980353237) (lf 16980353237)) (node (lf 3408225) (lf 945847188461338662) (lf 3408225) (lf 3408225))) (node (node (lf 1319057) (lf 88521021014024) (lf 1319057) (lf 1319057)) (node (lf 9445588753034933305504) (lf 82470620020744) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 131956832010408) (lf 134148204101652) (lf 131956832010408) (lf 131956832010408)) (node (lf 7600833256674315042832) (lf 1125997771565662258) (lf 7600833256674315042832) (lf 7600833256674315042832))) (node (node (lf 97318524510375) (lf 88521021014036) (lf 97318524510375) (lf 97318524510375)) (node (lf 7583965257) (lf 93461307097100) (lf 7583965257) (lf 7583965257)) (node (lf 140204444672183) (lf 1107967979624955926) (lf 140204444672183) (lf 140204444672183)) (lf 7600833263271384809500))) (node (node (node (lf 113260302041231) (lf 8043699245025388494892) (lf 113260302041231) (lf 113260302041231)) (node (lf 135801968320663) (lf 135250735710244) (lf 135801968320663) (lf 135801968320663)) (node (lf 14564384981) (lf 747675606019506190) (lf 14564384981) (lf 14564384981)) (node (lf 2105585) (lf 1107978974740693028) (lf 2105585) (lf 2105585))) (node (node (lf 119857371906203) (lf 9371909862027747311674) (lf 119857371906203) (lf 119857371906203)) (node (lf 8389107757) (lf 17247862858) (lf 8389107757) (lf 8389107757)) (node (lf 14967070879) (lf 91262015537172) (lf 14967070879) (lf 14967070879)) (node (lf 3449251) (lf 891806189674348586) (lf 3449251) (lf 3449251))) (node (node (lf 126455515512999) (lf 88520215609356) (lf 126455515512999) (lf 126455515512999)) (node (lf 126457663258823) (lf 7248052232) (lf 126457663258823) (lf 126457663258823)) (node (lf 62129856700463) (lf 9076491721079005593622) (lf 62129856700463) (lf 62129856700463)) (node (lf 6346382606463792283672) (lf 1107994367904022598) (lf 6346382606463792283672) (lf 6346382606463792283672))) (node (node (lf 3288702993) (lf 1157516373765963798) (lf 3288702993) (lf 3288702993)) (node (lf 5772050515) (lf 7248052236) (lf 5772050515) (lf 5772050515)) (node (lf 13872528070710125068344) (lf 1107970178647621658) (lf 13872528070710125068344) (lf 13872528070710125068344)) (lf 7896044218846057807900))) (node (node (node (lf 46732801155093) (lf 9371783754641110941742) (lf 46732801155093) (lf 46732801155093)) (node (lf 16711622839) (lf 141298385141798) (lf 16711622839) (lf 16711622839)) (node (lf 67626072694859) (lf 9002758783581515202574) (lf 67626072694859) (lf 67626072694859)) (node (lf 3391773) (lf 115454224449572) (lf 3391773) (lf 3391773))) (node (node (lf 990895282853224602) (lf 9298122896727891165262) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 4228309039) (lf 1108000967859552338) (lf 4228309039) (lf 4228309039)) (node (lf 1826977) (lf 93463454760980) (lf 1826977) (lf 1826977)) (node (lf 6346364587667236257808) (lf 9076743933653255077930) (lf 6346364587667236257808) (lf 6346364587667236257808))) (node (node (lf 3892674603) (lf 17247862796) (lf 3892674603) (lf 3892674603)) (node (lf 49483258363979) (lf 891810587452260360) (lf 49483258363979) (lf 49483258363979)) (node (lf 16577880275) (lf 7305676347593705472022) (lf 16577880275) (lf 16577880275)) (node (lf 8855211858086892765208) (lf 137447141638218) (lf 8855211858086892765208) (lf 8855211858086892765208))) (node (node (lf 3624304691) (lf 1125988427595989014) (lf 3624304691) (lf 3624304691)) (node (lf 12544308438262711230484) (lf 1107978974740693004) (lf 12544308438262711230484) (lf 12544308438262711230484)) (node (lf 140204713140467) (lf 7748434236359582302234) (lf 140204713140467) (lf 140204713140467)) (lf 9372026939125384740892))) (node (node (node (lf 118209782210711) (lf 8043708256622689763380) (lf 118209782210711) (lf 118209782210711)) (node (lf 67623924949019) (lf 141298653577258) (lf 67623924949019) (lf 67623924949019)) (node (lf 1126020867820241050) (lf 9224263827654508593166) (lf 1126020867820241050) (lf 1126020867820241050)) (node (lf 3473729) (lf 137447141654564) (lf 3473729) (lf 3473729))) (node (node (lf 122606218076303) (lf 9372026973210245202010) (lf 122606218076303) (lf 122606218076303)) (node (lf 96718788214909369626001440) (lf 1108019659557224564) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 892965) (lf 108859033698324) (lf 892965) (lf 892965)) (node (lf 7600761199080276983824) (lf 9002902918560800620594) (lf 7600761199080276983824) (lf 7600761199080276983824))) (node (node (lf 90673421238059478307602444) (lf 1157522970298957838) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 43435743043599) (lf 137447141359624) (lf 43435743043599) (lf 43435743043599)) (node (lf 1135043461982863572) (lf 891795196973989910) (lf 1135043461982863572) (lf 1135043461982863572)) (node (lf 6641539521041959993372) (lf 9224480037820018114642) (lf 6641539521041959993372) (lf 6641539521041959993372))) (node (node (lf 31339638464533) (lf 88521021702170) (lf 31339638464533) (lf 31339638464533)) (node (lf 65426780905495) (lf 7382581260) (lf 65426780905495) (lf 65426780905495)) (node (lf 68727329366109) (lf 945840591391571994) (lf 68727329366109) (lf 68727329366109)) (lf 7822257243650597011486)))) (node (node (node (node (lf 41784394874893) (lf 9372026940224896368670) (lf 41784394874893) (lf 41784394874893)) (node (lf 101717107957927) (lf 17247584292) (lf 101717107957927) (lf 101717107957927)) (node (lf 9076798002144061472918) (lf 675618016679084046) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 1153061709118619838) (lf 91266713174052) (lf 1153061709118619838) (lf 1153061709118619838))) (node (node (lf 1269787) (lf 9150666024534118629430) (lf 1269787) (lf 1269787)) (node (lf 9224227824150620029098) (lf 945864784204152902) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 16980353181) (lf 82468338319380) (lf 16980353181) (lf 16980353181)) (node (lf 3514795) (lf 91266847965222) (lf 3514795) (lf 3514795))) (node (node (lf 3557138469) (lf 97867339808776) (lf 3557138469) (lf 3557138469)) (node (lf 1745101) (lf 84664811470856) (lf 1745101) (lf 1745101)) (node (lf 16779141290) (lf 135247849963540) (lf 16779141290) (lf 16779141290)) (node (lf 9371765723749927010320) (lf 9076897060438632464434) (lf 9371765723749927010320) (lf 9371765723749927010320))) (node (node (lf 96218744414351) (lf 108862456250388) (lf 96218744414351) (lf 96218744414351)) (node (lf 14027448521) (lf 801723200399654924) (lf 14027448521) (lf 14027448521)) (node (lf 140204310192311) (lf 1125982378402889750) (lf 140204310192311) (lf 140204310192311)) (lf 7527055294175667142684))) (node (node (node (lf 1187857) (lf 9298086849239174463532) (lf 1187857) (lf 1187857)) (node (lf 9076626847213796245654) (lf 765703206922960934) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 14564368585) (lf 78070291922958) (lf 14564368585) (lf 14564368585)) (node (lf 3514795) (lf 945853783786012708) (lf 3514795) (lf 3514795))) (node (node (lf 1286173) (lf 9371927876426256826426) (lf 1286173) (lf 1286173)) (node (lf 12685107357) (lf 134148203823137) (lf 12685107357) (lf 12685107357)) (node (lf 17114587343) (lf 115454224138260) (lf 17114587343) (lf 17114587343)) (node (lf 3416479) (lf 9002902914162754109482) (lf 3416479) (lf 3416479))) (node (node (lf 26940786663461) (lf 88521021014028) (lf 26940786663461) (lf 26940786663461)) (node (lf 44535120453641) (lf 137447141048328) (lf 44535120453641) (lf 44535120453641)) (node (lf 567515133149560878) (lf 801723200399769622) (lf 567515133149560878) (lf 567515133149560878)) (node (lf 8043483061248158040088) (lf 1126008766681956422) (lf 8043483061248158040088) (lf 8043483061248158040088))) (node (node (lf 11879702701) (lf 1157522970835828758) (lf 11879702701) (lf 11879702701)) (node (lf 133605361377491) (lf 137447141048332) (lf 133605361377491) (lf 133605361377491)) (node (lf 16712114393) (lf 747682207786909722) (lf 16712114393) (lf 16712114393)) (lf 9297996768450533867548))) (node (node (node (lf 46182978256917) (lf 8855364992568851546158) (lf 46182978256917) (lf 46182978256917)) (node (lf 12416524441) (lf 1157562554328760358) (lf 12416524441) (lf 12416524441)) (node (lf 104576584825608357357961242) (lf 9002776797980024717326) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3440927) (lf 135247849668644) (lf 3440927) (lf 3440927))) (node (node (lf 34636696870935) (lf 9298140911126400680014) (lf 34636696870935) (lf 34636696870935)) (node (lf 12819325111) (lf 7382859809) (lf 12819325111) (lf 12819325111)) (node (lf 1810593) (lf 1098971775351734292) (lf 1810593) (lf 1810593)) (node (lf 7526956208386795044880) (lf 1107978974741233706) (lf 7526956208386795044880) (lf 7526956208386795044880))) (node (node (lf 102266259734699) (lf 141303753916428) (lf 102266259734699) (lf 102266259734699)) (node (lf 1679437) (lf 1125997771565187080) (lf 1679437) (lf 1679437)) (node (lf 16309182643) (lf 765694407407386646) (lf 16309182643) (lf 16309182643)) (node (lf 7896026202248525037592) (lf 1108019656671526986) (lf 7896026202248525037592) (lf 7896026202248525037592))) (node (node (lf 133603213631667) (lf 1157516374034399258) (lf 133603213631667) (lf 133603213631667)) (node (lf 16443416787) (lf 97863783038988) (lf 16443416787) (lf 16443416787)) (node (lf 140204578791643) (lf 9076599809669085937690) (lf 140204578791643) (lf 140204578791643)) (lf 6862963501421172195358))) (node (node (node (lf 117659959230615) (lf 9372026952319524274228) (lf 117659959230615) (lf 117659959230615)) (node (lf 94905178124558541550600218) (lf 1157562554597195818) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 8389369947) (lf 1125977980356083726) (lf 8389369947) (lf 8389369947)) (node (lf 3424585) (lf 6567806593440074252326) (lf 3424585) (lf 3424585))) (node (node (lf 8191075032088930599054) (lf 10805583884) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 1564833) (lf 1157562559697469558) (lf 1564833) (lf 1564833)) (node (lf 1892551) (lf 115454224449556) (lf 1892551) (lf 1892551)) (node (lf 6346391609265000529936) (lf 97863783235634) (lf 6346391609265000529936) (lf 6346391609265000529936))) (node (node (lf 12617883818) (lf 141296774234126) (lf 12617883818) (lf 12617883818)) (node (lf 100949364644900102929432590) (lf 1108000964973576200) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1135043461982617780) (lf 945838390623420438) (lf 1135043461982617780) (lf 1135043461982617780)) (node (lf 7526983236581629083676) (lf 1126034055449444460) (lf 7526983236581629083676) (lf 7526983236581629083676))) (node (node (lf 134702859460787) (lf 1157560354500165658) (lf 134702859460787) (lf 134702859460787)) (node (lf 119311441748119) (lf 115455969345548) (lf 119311441748119) (lf 119311441748119)) (node (lf 114852675792889672121417788) (lf 9224317877447106904090) (lf 114852675792889672121417788) (lf 114852675792889672121417788)) (lf 9150422816960100646942))))))
set_option maxRecDepth 524288 in
private def p29952 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xc3c04e40438ce6197432686330c6218dc47d82b9021618d447c862709ce0c54189824b125a1dbc3b284c5084e23cc04c807300ea207c0dc82d905ee03bc010804d0e5e011431b863109c60c3c17a804301de207c0398fee808b18c431b863511f21d9421388f3098a1934496876f049619cc32e863311f60ae40858627127a01cc03a881f03720b6417b80ef008a243a3b2c6310c6e18d447c824b0c6623ec2b38764925b092c085843500a60242467c6350c62141411785590b49233631a86312025229e31a863307be15442bb464f8d6e193a452c67505ed1d8631c8760914718dc31a889589fe3f0a444c10d012a012c443c64f0d6e1912438c18f14ad19ae364866a81330c5418784e30131195e08580a3094e195c06748478d72194634f865090732924534818b1551196e41686948c8f193c35b86988c7b18f432346438c86196c076482d8d92196a340c3e7076d14ae31b86330c621a0429588fa9047115c1dd47c780a21cba3d7c4cd0b6e1a7434c452b8a56211a340c6370c621a02392ca971f6a296a340c5270a622112058c6310c66233c31b88cd06260c240588181107214a4496464b8c82192a058c30f062618c43408823029e18cc4678637119a139c26e83150612060402888390e4a14a45148957002201043e3898701ae067c0af80b100691a0631884e709c60c54189830f00a21a0439247658c4e1d8635985b68d4f18cc3188a8f148a17d454c85e9053629e2340c001013a1d9231dc2150371121631e86a88863158410443978d561a020dccfdf037218c431b88a30c6a229431988a7061e0c24416852915ce159c1048870837318c431b88a30c6a2294242888708620e5c31988a70c4e138c18a830f0ac21d8441681b90a52151c353863b0d6a40fc2db47618c6a18dc24285130a02146c38fc30f205115fe31a8633061e0c242bf85770aa60802242c631090a22242738315062601443d7871e890b18c431988a7208e18d4452862709c6137418a830f06120c6444a8565085a12142db86b30c721a241eb809d0ec2015482047af8c6218dc4518633114e149c4ab8013207a1eba823c6310c6a22942718315061e40fe127903ea08b117455a5043837a0e6c2a3504181b21eba35ec6bf0d7940fe04e876094e7139c18a831300a1194e3208652945329cc4ab816b145140f626e83150612036281dc309060229e415050398aba0a640f4503795620dd457a5035853202d2819c0f1016d40c606c80b6a05f0d2c19b502d842604b2815c457077140a60e3814ea04f0c0426a8102a00f133480386988d0b133434283d6a04b133481286168c37133430d90258d8e1a52811c113057e0b7c18b5019a03211c2810c54f09e5407e26a84d7062d26ae4d384f51355407633982f6a0370624094501987860f142ad8474a02f053c80ac5010275404e2a685a48b4f169c27785aaa02315640f3500f8aaa168a806c27503b5402e32086a0a01304bc11c50078b6a1a7631d86b48caf133432b86bf0d2d1a1634b863f8d7e1a2215bc63f0d3a13320bbc2b702ed199e268838682ef1224298817706d2199c34f86848d8f1b2436350059cd61164730428f851e08a451ec55d03d128ee51d8a3d062d400e08a8fef09c60c5a800c5110aed3ffe2aa84f29ffb14742794ffb8586080a7fcc50709e53fde16181c7062d025e08a809694c7298c53083169d173a2c27a8e88947f28fc52083169feb14042794ff39cf613d47384ff189ea39627f7c115013503f608882e301f93fb61f8832c9fd714747f5466d8d9219b27f5c29702c93fa6281833a8c3718a430d4fe785ee1aa435586769fcb155c1e44fe38ab213ca345c6c90d15239e0c4815491c718dc319863111ce14d44714fe18316064c4b94fdf86260c240c04fdd89ce0c54189804c9fb706240ac4fc981b602ba7e0c45906b93e8e31b86350a262be619e832a95d30fbc1974a798c6618c47d18a790bda179c277854f0aaa156c2ae8acd1f822ba4549821515f12ba67e4821515d13f06132830102460c3c11d8fc103b63f227e0cfc115cd3f661a583389faf3f4c14b8fd5141f283c27b8a729fab09947c84fd3946213dc5724fc989ea2a3a53cca791f913f4606080ac911f14e429a888e9f9f13bc31a863307760ee41e5857709fa2be41f784ff15553f361f783ba9f97159c0ec4fc989ba13542384fc7842a076a7e2c6370c6a18c4452889f0a6622427e1c34b0a253f0657c86370c6a18cc27184d50a260d2c20b8aab07de2264290889a9f7f062c0aa4fbd95f22ba627a8ae89f77064c0964fb995e60dd45574fb786ce0d6a7d8c0c100bd29e67d18a358ab618cc31885e914f20a5c51a8fb09f6b084c4ea4a359f5e13d427b8a349f6713fc1c24fb194523ebc27c8ae69f5f18d4319830f061208042bc4fa583e6076253cc26514f229dc5728fa502ad3eb61af835a94f3099453c486f8b1221ba472c58711c929e67c88a731f5a13d453c4fad8c6a18cc1ef85769f573e645554fa982ea0d9c7d3c0c1003d3e960b68a309f47048c7d0c4ed0c6e18d41898f9f861e3e760a785149f3727e455e845915a13e6627a8aa49f2f18d4319884910c2159c43148db91c214d446d4f958b4608c420c4ad5881a0f22566cad509ea2b327c9c375065d3e460c581589f1f062c0964f8d86ea0d727c5c5050b49) (ReplayFast.packedGroup 6 0x1c9410a8219137d15163ca854512e6140427e88d2809b26ec31b8313061e0c241808a63009a084c0dc888f1095234e27f8a7d06260c040d3830f061228fc53b8a6d09ce138c26a8a69070a0dd447d89bb083e090410c83f71115213618a84e3061e027403c45458f2a15144bf85011099220e5628a9d0c62138c26a88fb138e107c1fb886a909b13f455e8a4d03160c4c18081a7158a13fc41cc4e709c613541878301070a23ec20f82410b0d151627e8544903b18cc318886510c6171c1ae45458a02151238cc60f0a811a9681b8a991562138c26a841f13b20fdc10b888a8b0f18d431885868c87236429a88d28a8b1e5438c86350c62139c27184d506260c3c18081a711e613fc1c288fb083e09042a286430b0f20742c385850b0621322c3c6310c6a20740dc858710d5190e187830111f6090426a84e3083e18cc3188fb913aa212c432886310b61c942e3806911be217405987e48a8b0c3c1808313034e23ec12084d509c6107c31888f91072220c46f85450316231c30789b70c230fdc46c4545813e18dc31986271212295c4e78185030e08641fb81b91132226c44586110b8e0dbc44b854501661a9432187ec910718c41848301053e220c0c588c70c1e291413a88ae9107295c54889cf042a09d41fb888291f703c401e48f995e6062c52d48f38c6a18c427384d515ea297c57f818b09fe0e1481b886110ca1614096471986260c044ca88e9131626440d5860f0e32230631888c110c923b647685c911dd237e277831509ba0c3c184830103d2090407880d9016920be1f3832e8b9717342e5856a8f2b137426a831306120c041518475105e21b453f8a6d13c6117453b88df0a0e140c0d3879514f9237e53b8a6d0c6618c427384d514d20e141ba88ab915a23842e488de90db137426a847506120c04151886d15922af418983010a0213f40d38795158921b627f886d09ba135423a830906020a8c31884e706260e1445588ad0a0213f40d38fb910a6215c30788c491872b941ba8aa491570c2418082a30626230c13c850109fa069c4ff87958c1e1e52436c1591406137426a847509fe18d431884e709c613541898301070a40dc28084fd034e2bfc430886510ba160c2c280a710b6212c3f28077083d20be26e84d508ea0c2418082a3105e29fc53689e308ba29dc46388f310da22aa479c4e709aa3eca436c8c70c62238c2e488e0905f0c2418082a3105e137426a8475159227bc55e82790316231c52688f3115920be26e84d508ea0c2418082a309ce23e4417886d11f6231c7d988ac91f718dc3198ae5118a20c445c8529117922b63198631115622bc2e388ac91f3059c417815710db230c13c818b0a02277a417caf50316140452f47958c6215ac43685cb10ad1c56417879500261c52479c4e709aa141c1c248eb82de055a474c4e709aa0e2a465c20b025923264ad836715c9210e41885c91085231e29c8537008523164fc845d15e9230e4fc827915e923061ba84ff12f51c667f0850112dd1c0e38c872300521c0a38dc8c10e0e00a438d48c1804a009c3f3486992c6139c26e836b15de0d9c434480d8c6e18c4408880d0a6a1f92437c9e314da18c426e84d514fe11d422e860f11c120de46588c90a5220da434c0b10c6e18cc4628533106614a4463484f81ba00c2423c10b00aa093404a456d8ada13ca422c2c90f1d207e25a8624903b213c43788689007085409647d9845607a417180788faf0b3430443a5874a123c27547c78c5e1512303c575092e181a3e0c63304ba15c42e1478f822603623b8c55907911dbe15c85fe8ecb133c269836a8ec310e425c839f09d51cc608483910052196e266865b01dd191e0f981fb19c915fe1278435099a191c048456b8afe18cc318863511fa0c5427384e309ba0c4c187830901b20144104809d0fb21cc4440877100a626b4489856b000623ac18e88c28e5f067c0b246b38aae1cba324c69f0c91011e0de839b008d15fe359831d0afd1cbe31a863109fa168a359c635061e18dc189851b0a2614040a746898aa23eba339c54d0cc713f42794659881a01ea022c04501611936086824f086a024442385b68c831a7c32c442d885a1f543e080a70f1d10b62168803014622fa31cc6330c62153c28e85e88acb13fc27945478c82198a295cfe70a8d10b605280a11039109e27f902e81331174470407384f2055a021c6370c62137418a8309008603643eb40458a56255a021c6370c62010c02288e8808718c431a863711f20c4c1808309061e010c03090030ede093c21a863311f6189c2b2876100e50116318863706260c04184830f00860184801876f09ce0c54028872f063a2304001890f00260114058404d861e0c0411c85050479011631b863106360c7c46088e9008a0262021c427008618e431b8631085a01cc02688e906322302216c6310c6e0c241898181108a139c18a80110f8d109e31b863106260c240588181108a14ac00b8956849714ac05840998c6218dc2738313062a014439784e3061e027448980030edd01ce31886370d1218cc47d848b0c6a23e42b2842d07ae011631b863109c60c54187805500890136318863709ce0c4c18a80510e5e138c187890f0006011604e876e808718c431b863511f21acc021887f008a1dbc21a824f0c4e0c3c18482090ac216da022c4e3062a)) (q (ReplayFast.packedGroup 6 0xdf445b8fd70bd122de319804514fa0624431863110ca2bfc2e48fda90d7219c5578045004213b427384dd09aa0c4c180891315fe0e340d68165052a11cc44f486789c6135420b804500420c4c18088b7034a21c42c3820b10ce235c7dd897290bf18dc319885f0a52218a433c58704161354273804500420e3431b863110b6219c4358533130521c64388189032629da438c871148125ce52483ef14a1253e1bd837d1539244e27784ed0c6618c4484c2970bd122de022802106260c040d688b691d30fbc56e48b789c6135420b804509da13740b28feb052a11cc45b820b03ba23a447ac4d509ce00841c68af515522af446b88ed86ee1f22474c4d509ce0114010838d09de18cc31a857911d2292454e8aab03260dec7cb48e989aa137423984e3082e01144648fbb1225235e55483ef15a122de26a84dd1fd613b40b2829508e6138c20b80450b0e22dc0c98a491226297a45bc045155225dc45ac377157901162808044913329cc01a404589fe0112352c6a5208a27ca352c45b08ae27ba04cc2770c1e116c45f404d8c6e18cc02188f50b9222e2022c04d008a18c427784ed0c6617a414d8a790bce11244748a56808b013404c86a509fa011241bcad11f360eea3e4c6330c62235c46c85c711a10c6e31986311132172c45b85c71169092e56883f1139d035e22c88d0808b011414a88ec808b135418d8631062a13741848473008a2aa45588aaf154227ac307845b01ae253c3ea80c1134102c610481e4808b0c6c48488c909aa139c1c2897311da056c318831509ce137418480d706d620dc125860f06ea21043e48045002e02c24b9caf3158a0dd44b949138c62244c52b497795d22b4244fc6370c622bcc5628ad906ea115c44f48c9919240dc5644973958a2b644b1c45706b924f65748a5091932bfc5748adc863713bc26e84d506360f24476829508e923165548ab1155e2a94307856b0a42010a434c60f0ba90c6e4348aa915622abc307856b00860c6c552486987ce21a446288ec86370c6c29380b0918b0a54484815b063620dc7c9824b958a2adc307824a906f137426a84750c6e18cc5728abd118a232441b431b8c6e18d4189830f0636053c28d490989da3f7c0b048ed89da0c4c184818102c521a626a84e714be23b4484815b070a2bd4564903710d1242627384d5070a237a476c4ef09da05940f488db8306232a450c45d06b91a9627e86a4913f236c42e48998c6618c447688b28d4b26544c8898b0c1e15ac0218521130d026627e8973009a18dc27184d5061e0c0411d86a70132105c352884d121e1c9449e81b91132227c30785351359227e180830f04761a9c27184d5082e213457f8a5b152e2b6409681b909da18dc31a8633030614d40b288a1113e099444dc5c712112136180830f047618cc57a8a5715e62a44568821507de06e444d85c707751a9627184d5082e1a9c276863109ba0c2418082a108e605940c189770d4a21344b1821514be244e528891313bd258e26a84dd08e618c454c89e71516244e30783ef08b623ba426c4d509ba11cc1848301054218d43198aff152e2b644ff845b04ee22f448488ba8d4b13b41848301054205940c189ba81330c04187823b09ce13544b181830132213439281b9070a244c4d8860f0d4a2b224d8c725130704b452b491386020c3c11d872515e6244c52d409992c6060c3538301061e08ec18a84e312ee02644c189b10e4a26de04e807e936326dc0dc498386020c3c11d8aff152e27fc4c182770e4a020c06d895f136222be06080a88d4f0c04187823b15522ac45578a490c762a0a04cc3e712c6060c4bb89bf1386271c1848301054218c404c8a5f148a277c3078277115e0dd452640998c62085454c89e70c1e15ac3538a8706ea0262353c4ed09de18d431983bd0aee1a9c54949c387ce0c2418082a115fe2a5c4ff82771386271e1b6832e93872bfc4e188ad06ea2b124e1c4ef0c6a18cc1de85771f7926fe18089bb861e08ec0dc8983136f183c4d6c12d14bd260e0968a5a92ef295c57988031521258e180830f047613bc27684e709c6135418481650542213420f83c9070a02cc01e495b927a258c557493d92b624f24b9c4fd0f29244e31b89128c8718dc318864310b5244e096888f03711e5648989948a8b060c096404d8a8a1e544b9850109fe18c427784ed0c660c4c180830f061228fc53c8a6d0bd20a6427384d514d2069c53b838506ea23ec026479589fa1e524b7c16b02ad1e56280879491ab222c2c288d491e318dc31a88f10b0a22624b1caa107e6270a4adc3ef07ee2722460c22d010520e61f8832e8f2b151446084ff09da18c427786330bd2179c224879510720a6453c88e994923e34526483986260c040d3863709ce1354187830904760a741c288fb0e4a06e4447883910963ee45624795861e0c0452b8af314f228d414c8ad104760eec1f383f3121e273a392c795136e1c9410b8a44918318c427784ed0c6615142f384490bd20c4c1878301034a25bc4c88a79146a0a644c1897f11d208ec4bb898b042a0eec0c588c10b063f124abc20b0b2124f656c83f113a924b60288034909b03c4426491386020c3c11d898b12de26444bb863b8c1e18ea487c0f1010524267e58fce91fb03c405e48f987ee0cba479c27902b1237e18a84e70626234e02880388f2b) (ReplayFast.packedGroup 6 0x139c1c684e3082e0c6c57a88e910da190a18dc6a5063518ee0cf884b0e5e218431d892c8f93011427384d506120c041c280d910961cbc44c863b10ce0a8231dc31509aa0c0444d40d989ba135423784e7070a138c20b830f06020364426823b0c76297c54c8aff042a20da31dc301061e08ec42887c906ea2b1431d8a868f93138c26a84170f921c7c4ad890f2075036626e84d508de0c6c35280d901ad1a9626a84e7070a138c20b86a50b0e0dd43474587958a0fbc55a431b89ba135423784e3082e2bd42c3831b052a203244dc295045a040244cc19f0079083602286350c62138c26a820c90c3067c0b283090602218415046b58a3a1ad2448c4d509ba11c42718417061e0c0411e895b0b0a234456c8ac508b227fa447c4e709aa0e1418a8313033e234a06bc4e709aa0e14564903709aa137423884e3082e2b2456e88e901ae280a438caf30a3a01d446b88711107262c435832e90e3139c26a838510ce2032437c4e709aa0e1402284e3061e0c0452b8a5b149a297c1ba851d00ea08ec2c284170d6b156c27945858b0a18d431886b490db21ac1ba897e90cf011418783011096217c11e486386fa0cba430c045061e0c040cf884b047a03c444c485f833e23ea42cc4e709aa0e142e2830906021f2418d886b118e0dd4150897f158a067c307888290a3137426a85c508de138c20b8973149a0dd43e4484b833e04ea424c4e309aa105c2e28045062a139c26e838508de1a944ad822d0276020c0cf80d9204d1a9626e84d50b8a11bc31887c906360dd414a8ac50d4a183c477483783722bd431b84e709aa0e14447812c905329e4464481d830623ea406c587106d1d6e5398036809b137426a85c508de139c1c2871f10d60dd4543897f11fa137426a85c508de18c435289ef009a09dc29988be8e3f22b42e586330c6222aa06cc31509ba0c2414a80d901751b2e020802e8d4f19cc7d5468f808a3e8a343c45b0771193602284f2841b15647ca85a480eb18cc318855d1211013e22d83ba808b13fc2808075008a1a1c3264045808a21ac276804500420c0418981ad02ca1354273838d00ea13f4106829b0d4e1a3c27e8045009e04f43ad812914b51a3e1808075061e13f411d8585065d0836180807509da01140108313035a059481d889a80eb140427f804510d61c7c106807509de13b43198631053217a2106c0450e3e21c426a84e700420e343198301062606b4431863110ca0c2410682a310a21b2c2e4882910be2bba106c20d09de13b431986310d1d1d6e52d819315e51c7e022802109da0c0418981ad02c21b2e38f804e8b0b18d4318858511ca06e22c2c5830b122242027c501009e161434384ff0c991a1e10684ef09da18cc3188309060217a42f3846d05391936022887109aa139c010838d06260c040d286330c620c3c184829f10d6219443188510b9213f457f823b1019161627f804f041a13bc27686330c621a1c03a846d0bcd01d626a84e7008a00841c6831306020694438886b09fa01d4562881d15fd01d626a84e7008a00841c6863510c2083427786330c4e0c3c1808581101a161436582411096216c03081dd00ea15e445a8f9710921d6c1de864d00ae2162425c6330c62219443188510b9226b2343c045041a13bc27686330c6221ac343868f8bce28d44334687808a21ac027887109aa139c010838d10da13f453b886f14f9013e280804500420c4c18081ad009d146e34386ab0d1d013e27f804f008a18dc31a886b09fa146c57c8aae809f13fc0278581008a008431884e709aa0c3c180884b071a295c4a78865101a183c11d891314bd212e0278581008a008427384d5061e0c0445b823b109522de10684ed146a013c0b284ef0c6a18cc26e84d5052a22dc0ee857908ea22d245bc4d509ce0114010884b871a21ac406c84b0b0b18d431888650b0a2182027c0450c6e18d427f851b067a013c4068a49129e0caa44dc4ef09da18cc318830906020a842f3886788920d74526480d8b020c04187823b0c6a18dc28d833d09fe083402284ed146a064c3538a91042a226c0dc84d509ce0114010838d0c6a21ac44585831121013e27f84d509ce0114010838d09da059431883150626244c14a902710ce295c4a78a5f101a183c011804f0e55219e02284ed02ca0a5431a86370a360cf427f81931552219c44dc3e70659219e106891309aa13bc26e84750791083627f820c8d9718d431888650b062182106c50104191ad646a88d88b0f235c579420d89fa219c02280210c6a18c431384e709c61354189830f0602105c11d838d035a226c4388587155e296c54b8ad915e60df442d884b10ca21841f483ed041a083c45b85b50b8a1ad430b86b70d95226e022802106020c4c0d684d509ce0e34433830f0476138c20b84ed0c6a18cc318816504ca24f43538977109a25cc474837d0326161c432886110c62a5c44d8ad8927b13b4022802106020c4c0d6816510ce0a6c49e903b129d25de0108301062606b426a84e7071a138c20b86a7109a0df432148e9956223a457f497392e6296a49ec867053640ec524893d14b5219e27e8866929f29241be8a56916b1354273804500420e34319863110d62194431885d1f2e171c57d486b929e22d45544867808a008427784ed0c6618c427384d506260c044338aaf14b621ac0d2838d15e6))) (q (q (ReplayFast.packedGroup 6 0xb343c7469f85d2041234dc3ef07e6350234cc20b02751a5e10590388d2b0d741f3836d06751a461b6835c8d1f0f441db468d830604ea344c36d066d1a0e2ae822d03d119fe11690388cfb09cc0ed467b85b61cc233cc8fb11fa060c33bc26502b1189e31386068ceb157414c81e68ce30d9c1ac466988b20eea332c377065d15fe086857e8caf120432b4661885e211a326c62b0edd190e12c8ff68b6f18b42db45b58c5a16d22d8c62d0b61033e08580ce819b042c06646178c52185a30cc6290c3116ce31685b28097043c0254095821a0252048c10d0121024e08680928bfb18ac2fe45fb8c5617ea2ffc62b0bfd18ee34f86608c731aac34146278d5619a2312c6b70d19188e35b867e89f71afc27d46218d921a4227dc6a309f5133635084cc8c3f1a6c266461d8d321332305c6970999182634a84cc85ef19e417b46078cee0bda074c10901d103ae08480ea81db04240764049821e0122077c10901dd1816318881e8beb18cc30345e78c661f5a023c10f008d170e31790428b570964814458784b23fea2c2c8c711c5014608b805081ab044c06a40d38226034a082c1110209040608881008a9718dc2a5409d822a02722c1c6330c1515ae318862489c718d42e140ff822203fa081c111020513763188622889b18c431043f58c62187a1f5c6310c390e3e3198608871318cc302414982920bdc33a86b70cc90c9e17b84cd201619ea18ac4f71e8d09f617b827d0cda19c2101c67105ed06e617b867d0cf506be07880368353350447e8daa81af0e3c2698388809b06a417e81ae80870114021804d0aae3ff40dc8ab10086013431a80450c62155c2d286370c66139c26a830f06120e1406b88cf14362a0c28a8689154a04bc555820311be07cc2fa897b10d621e20dcc635009a011431880430aae169435983e70c6e139c26a838501ae233c28a8689025e237c38f8309061e080c27384d5070a18cc57a8a91131628c45728af103e621ac2fa887881af3e84021804d008a155c279404d8086011435a8043009a2aa45588aaf0c1e15ac4538aab0bea2a92026c043009a13c402286350c6e144c18a83e7067a035c0dc4315863a0f120dcc6a9062901361f5804d008a18dc31a8313061214540978586809b035c022804d03720f9c18a886d0c6e18d4289833d064d0c5606b888283730c54271830f136d013626a84e701ae0e3418a84e30602107c08281b910da161457f8ac513aa0cbc026809b88920d72026c31509c60c3c026806700d2026c3a341b989aa139c1c68af3131621ac2c240d787d6011427384dd09aa0c3c180819f10960fd411e80d703720e1447d847487eb0fac022884b008618dc31a84e309aa157c116841f078a0c74289424b83262192106c18302c906e602286350c6e144c2788043063a0f1a040c55109e5013631981b91126171c44640438086147402685550c990136021804d0a3a01147cc9021155501d613281da809b013427184d5082e010c28e80450c6e18d427384dd070a223c106886d00ea11c414d863902ca145409785851f7901d602680430a3a01d4447820d10da139c26a838509c6105c02286370c6a18cc3188315060217b42f3829b0a9e040c4488515010204bc3218acd07de3ef2040c31509c60c3c04e8080841b01344388042809b138c26a84170086147403a84e7061e0c0411d804d15522a0c5578a49042a06e41c285851f8a14cc2c188f081b311241dd404d8086147403a8301061e08ec27184d5082e171402286370c6a0c4c4378829053605940d68515121e04f4392812a808701340218ab115422a7422b80450c6a18c435384f102b6168a06bc045062a139c189863a809b2314021c0450c6e18d431884e309ba135402184f10a2a11bc09e80d9041a168c2d2841900ee082c11b824b009a04ac52f404d841a013406b424b862a1374184830120620a8206cc0d907ea1a9206cc4e709aa010c1c280450c6a13c431884e301b2168c2d2841900ee1d6a06cc4e709aa0e1422680d88087010c1f58627008a18d4318824b046e16ac1f3868f15ea1c7e436832e8d1f011431a8637008618c41f5824b046e144c19e85ab07ce233426e84d508de139c313838d041a1a3c354c86d064d1a3e184830f04062a445688abd13162bc4518845706ee07cc43b424b89ba135423784e700860fac313838d041a011431b86350c62138c18783010832169c2898515067a40241258af515ba276443683f10c85092e27184d50832139c1c6824b10da0caa125cabd1316092c476462786260c240cf858783020582226c19f11bd0fd6436868e87d70c4c02286370c6a3e7a18dc20b03b5035e52b8ad1157a115c06b815b87ce0eea06bc0450c6e18d431885a70416145409e812a80871f2418d80d70d4a21b402188e9065d010e352886d09ba135423784e7071a138c20b88590e3e161c7ee879500862b6451c889f08ae056c097883b02362092021c6310c4e183c1f783f507d615ac02188e10e56241c226839b099a1a6c35586a9208614a47ef88408f2b3f742c28ad91322115c499895f00821ca206bc31b0f921354273838d09c6105c18a84dd060211bc352884910da2bfc06b8585052a08b408280bc8d4b137426a846f09c6105c57988f513150c6e26a87c909c6105c18d884d0f2a0df4347431b8f920c0418981ad09aa) (ReplayFast.packedGroup 6 0xc5e0219022854f010c27542a580860c5a103c2a505f20a9a102c207060608123f1c5890a811f7e50f881a8c6f028c3df46338c66215231ac27502b118ce42b85c710a518c613a81d88b9712bc16e90248b0b12bc16e83268a630f9c34744e78aaa3ff226ac6c70c310d8623680b686271dcc3f180a50fbd0c261de84708603147414d81628087228c021417782ae14c42e94045855e0c9a021c4e709aa0e1450d80431186011427b8a02808b010c50d89ff1185010e7e98a1b0c6e011431a8513067a283c021832b1549010e0218309062605e4319863106b20d741b38361089205dc13285cb0bd60c0441e815482ef05640ab81b10b0a05b40bb4a0f8086283a51ac21303ad278e28e89e29463154c2794a29882a08ea50fc8bd01421f4a50dcab709ee287a503c22d00f1280e50f8375143527fe27b8a3093f30ddc195430f8416212a180c313061e0c241808aef147605b453f49f38a8e13322c5c60f0b1527be11e813893d7064c09449e78d7a182a4f1c29b02c9231e14a81649083115c1ad483d918e18dc318883d0a6a21024efc4d909a2110c21e901893b3123423a49d58066270a4e7c4ed13930d3c19c843b0a2507160e2854a938f01340d581c10271270e1768102937f156c23683c693770cf428b49b79faa079a4d8c03d135b00dc4d0c1c300a11a660c18698932b062c46fc37511bd26461f78f92931712fc1c2498787e61a9a4c1c5390b2125fe1bd897b831e237a4bbc07912e710f404e495f8bfa1af480e495b82a607624aac20b0271253e1f3894388da20d24a0c21703b524f616181bf062d24ce4aa8953062d24b610a81d6922705bc0aa490983ea075a483c3a70397072c2a548f580f210f420b48f1841604aa476c5f908fe0c9a474c3ef0659234e1d08336916f0fcc10c86a691270f2c1dc479587e621da121c16f003906a627a8795035213dc121889311be0dd472883df1436285c45b4893848613dc0d487950306062c44984f511a60d641ba855b1ca214041ef813b09e60f1c1e2820b0bb60f9c2c785af0aed234e33c8e18912713d41af8367112523161fb86a69127156c4a0894317760f7c462832090e30f7c1e34795848621c43ca4877842e1a9a438c8770a0e06a42c08183026e04ec438835f0696207c19083bd084e141c2ad83c7106a0f641ef83311192052c449487789ea06a427b824310ee281c5028e230696109c1ef88d28f2b1a2446f41a989ee090c0d487951c9623961ba88e386b20d9c5da48df86b2148c29e479589ee090c0d488df1c3a141c1a5833706da1e5440f850706960cdc1f38183031e04dc09d8c410296082c1c0854b0a2616bc2c748df90ee090a46cc4ff066d235e1ba8f930c3f187c1ae48d586ea23e2469c8cd073a0c82467c18302b123362ad83c7078a0ff444748b78ab6231445b48c984ae138a121c4f709ea090c2ad8e7307be0f1c224885106b523161e383c508720d444474243835213dc732423f84860bec11f48b7878e0c842248fac916b13d46a548ad814e00c2455c55b069a0d3c4478835078e101c1ee84ea8c3f11241f38834872f0e5c30f488f88c2119c275486787be0f1241ac55b07911aa60a681368a5f14040a68225027106a629786a9035219e61ba8358835314bc43381a909ee1aa44478669176205bc6d583b102a216041ac835b06da0dec2248c3d0cf220d4453c18302a9227e1d3854a906b140409b8039007a052c02880f702f60ea4210883490cf14bc0d484f70d52223c1f7869b10ce226e22c835a90cf36ac5d8816f02aa286c50b85010306063c09b813b187a094c0a5829310cd14be44d8367035213dc354888f0a0214bc0aa81570306063c132813b0416164429c8fc1113e23e45d28b9310ce2e7244fcb311b5630f44338cbb0d4e350244dc367035213dc44783ef1761224e28988918742152a354c4f710b21aa2447c5010696223640f833710db0f9c441486b89c2106a398c4f5188d1aa6446886d0352140427b87310cd2393c3548db3188a0eec224832f06da055433c81831a9204ec105886a8e63223443684f71c9e1cc4197488d90da06a4280834b066e220e1b6835906960d7c43cc6a5064121b627b83e707de207c727484989ea3942423c14b026d1496280813900fe053404e41a9909213dc423887710da062c0aa815904ca149429e837506f630f41ad880d035121b60c5886c90ef062c436887186b21a261a584ff0d1121be1a3833690db14bc0aa45ed86960c822f5c5ed09e217aa423c4f7108e393c1f788510cd236cc3548c4510b2393c1f7815502ae060c13288671a920864435c06f1986021c59c486791f623f4078846b006a21861d18384908f13dc27f834b10a2211c19b485982de2ee2428c367177121360c78154909313dc71088491c320dd4414c82906b1212627b84ff06960cdc414884786da0d6241dc3e1106f0dac190482986ce2eb2412c3e7103f13fc7ec480d843204b20d4c44908b206a231dc63b05ed1f5e22488fc8f931124348479582aa14bc1ac466f8c7619ba3b7c18902591d6e0a383268e630d541dd472b867a0cb2392c5170a261c7e13086c98876138a35fc26501691ade27b8e188d67099410581e88d5704f409c46a986ee0d62353c08700dd1a961e583b68d4704ec09b80f50d43094c11e429385120a4c18b42cd893e)) (q (ReplayFast.packedGroup 6 0x6ec7ca80948be3044c10d87d3043a1f44127843502261f4431684df060e0e3c2c1854f0ac204443c382d3022e1be408384e9062216dc2a586bb0f9e06f40dc82ab0f3617dc2f8851d02f117de26b82ff0bb2167e339856a84370444089878705a6045c37c821d09d20abc10d87d1049e10d42fb859f0be617ac21a824f0c56135c08382ff03721aec2da85810ad517de08981110092135c17f8aeb0c3a1134216811102261e1c257862b022e1be408386250f9e06f41cd81b9064e1aec2fb85b68c4b13a4188854a8c3b18ac08981170df2041c27485810b6a1aec0dc859f836e06f43cd81cb0f9d164e2ac81e90b3e1dc210dc5f3043a086c2f580490226045c37c8935000600043e185110f25086e26b82ff0ad60abc31585f30222044c3c382d3022e1be410e8049020e13a418881150b02164c2cb85950f5a01f4031824513ae17bc2a5851d0f9e26e40de8273040619ac10d404989ae0bfc2e284dd00910fe630e862507f118f608b81110e0206f43fe46378222044c3ff80a30f7918ce08881130c6d181e0888113022a1ce405187448b8f041c0a44563808e030404845218142122c40d421d8222044c08a874b01421cfa0a4c62d049e10d4803404989be0c1c2e2838f022e044408984e9085a1f7c2e38721009205240db81bd1086072c45c414982261ee426f83070b8a0e3c45e848b057204443fd84af05ba04543b181170e4218a4083814903721aec10e88b90a4222ec28588a9073210cc193452189be0c1c2e2838f117a04543b184350ac616da10ec10703721abc08b84210e41052608887fb095e04543b181170e4218a4083824d049e208445d850d11720e6c28887c711521ab421982b68093137c18385c5071e0444089842d0fbe171c3dc88bd05721fec25782dd022e1c8431484e90622152c45c8535037a0e6c3198149022a1d8c08b872102221fec083831105fe069c0d580211ff62214097882100020934024863d0c0d052626f83070b8a0e3c3ef85c709d20c442a588b9022e1c840de85350c1e04443fd81130f7222f415c84af05ba04543b18629020e0bfc29081ad02460524410812f110a018c12282030cd608720a4c1bd000209340a44521822e1c8427483110a9622e40de81130f720ae408a876302221fec0838021033e3fec290812d14a53fee03182450c7603ba3efc111022617342e487de8b8f044408985c70c6f18dc4004ff7860e0c440c04fe784a20902347c3ef0d1d3f8617781ad0a0a15aa7efc1bf03010a0e14181e69fbb096c7ebc44301393f560cf81369fa7063c29e44bd80ee12f408041c9839201427e7c3e107c60a9a7e5c339073e0cea7e2c2c304013ef6247836a9f73017c05281d88343130c226419983420664152425d89e215dc12e857c9f6b079c12881e88cdf0b4c13f866f01d93ece27f834b0a2d1aae10586ab024128a6186811105fe045403c8a2900f53ebe13281d89f5b045c08880369f570fcc1dd4fa387ce01ea033c111022a1d1c03388089f43044408a823700f13e7e1f8868e9f370fc41dd4f99867a04f428c4ad395a613d45654f9783e2076232cc111022a196232ac5b90af1033606680eb105a19527cac64f11492eb625782dd01d92e4e15c85fc95ff139426b85050a0e107a57dc5b90a312be62a981e495eb008c4b54af386da00da578c5e109b92bbe0ee820095cf095409c4ae584b2094409c4309891a12c41844add854a0a0c11e4ad981e223f4568c0b5110f124c3c7417f83ca0aec0f4417b82f60c140bf4421837a0e6c3e34093849e10d404988870091107621084d108392b3601182db01dd16ce12785b29593157c56681e901fb03f4171810308122b22566c55f05d229a40818ac9896e0f22562c4f109da04ec09c81e503d20b840e0825903fe0a9255ec43f086e0ce255bc50708ee11d4259840706752ad626784db07152ac617584bb0b3e15aa2fac2c70be92abe2808516955714147ff4aa9846604ea552c3f1076d2a5e54b8aa195420dec1be8eee95433c041bb8ef4953b0bc42618102953312441c74a9798d231841ba8c62893713f427342cb89360b2a549c5eb0be2153c2c142cb85960e3c1608162874b12c41d24a91897a270a4f3c9e70bf9127624e878e951f12643c74a8b873a0e2a543c4bf09b92a0e12f807894ff141c09d4a7d810e003a53cc3cb0af50af60b282bd02c129de1e289d907910e9621c83a494e7141c0b2813702c20b7c1298a5694db059452b816094d30ba403b84bd0209298e17484c101ae0e2c0828507073e01dc19c4a5f86f60d7252dc03f0071295e0e382bd0549294622e85d4949b04dc09984ed05be0592524c9dd01822662503c111022a281a522c11102260a5405a4a41822e044450d4a39852e11ca50dc19f0069215e2818856941f0c1c18881788ecf0a7c05a4749822e044408a87670dca00943a44a038abe0f124ffc507066d257e196800f02560f9c042820b00fd24f62ae81e6919b15740f248c3842604aa455c05103860582451c5991191223e21b83bd0835132e26384c90996172416a895e888f103c2ab83c485970b2c1c74263888e098c04e41d183a2014242bc415067512562478495078d21560a682270271010e021893c90a7010c455483d808623323b0c043111d0a4e0218292874b010c1d2464380861d82275c0430c85) (ReplayFast.packedGroup 6 0x15c08980910c0e10bc21484330fee1fe43f882f3085a031c285863d02221ff404a81170e02135c27485110fb6000402586490d5a1f1c29987f506620e12063c111022e1c04089877b00260c643f940958222045c380839b07321ff428587f081270244088811300ae1dec24081170e02181c08382b70c161334361863f0c96194c04987fd0a1a142c3ed87f10376093404a40938122044408980570ef612043038049060e137c04985610b0618cc32685291fee0c4a049c11102261dec18384df172620042c1856f0fee01541eb40578122181c08b8111020e044c18384df0146129c37980c7085a18a431287bb0736024c2c18561019218dc2b785710f6a1e8c23d842f00ae182c4d1863f08b20f52064c1130122028c31284a70222031c216862909be0c1c04985830ac20e3c5498607049e10d427685af022e044c37987bb0736041c28985b70d720adc23e847b0f660c643da4093822e044c04880a30de618943dd839b037a0444063842d0c52024c25386070092041c31985eb08fe2bac0648637049e10d419382b70bf21ae42db40c9822e044c3798935000600043d885110f21031e0898091014613a418880c70a961eea063c0910146044c071879d0126045c37984a70c0e135c18384df05fe15ac26e80c90b0218dc21a80df08fe1efc2c185d90ac2031c2d9859b0b3a1ac43db87a9105a01a456640e38126024425380a30c0e135c089830709be0c4417f856b09ba16040648637086a037c23f87bf0b0617642b080c70b66166c7f0859d0d621edc01087a9105a01a407740df8122181c08b811301461bcc1cd84a70b8d032626b82ff0ad6045c08980a30de60e6c0de862f094e181c0888107060e137c08a82d105e61ea403e87b700c609144e584290b72160c4e888ed0c65031e089830709be11fc23d87bf0f6a15b42c14093822e044c04880a30de6181c08882f505ba038c06f82db05b210b43ce87a90c4a0b443dd86370736024c00085ef0f21024610d84e9062209ec08a821b0ec6087445d8435049e0b4c08987b9022e1c8408887fb020e0c1c26f8311037a0e6c0728a1f071e160c2a780c901220acc15a80c3018e21cc4188889000220842d5817901c314047fe40c982221fec08982dd0bee10b2048c0e1073606f419382f7018a03243248651008e037404840e1837a0382072c1bd086a093c15c842101c3039c07280e105ee1924328856288430ae4245839b037a10d41278327099a038c06f864b008e03042bf421d85a6086c08a876302261ee408b872102221fec02484e5061a041c18384df0842087412682450492208444288730a1a0b4445c842d073612bc218858309c6144450f85811152122c21985ca886304543b181130f7204443fd81070ac215cc2b888b1143e121c21789e685a7086c27483110c5e09ee2a588b8843b086c2188421043a04543b181130f72045c39081110ff60124083830709be0c4417b901d0ca20ab435e88a905a620840008661116209ec2c18a1f0a16122c32688b90a52060441842d3843610c4210821d05a510c608887fb02260b7416c842d05a22212210c11304361ee408887fb060e137c15982b910e6121450f42d3822a1d8c08987b9022e1c8408382f7055a144445442ad8ca21924219809484f715842b78a1f091617f210ec1170e4206ec0de88210a1a22e210dc049022e04440838113043a086c05082ad0e0e09ec26284c9098e10bc2148433086a204c40a880510320b4c179842d084210c40dc81bb037a1f7428788168863044412685110fb91086272830d02221b3c36286170b02138c2b0856f0acd0bce26b82ff0b2a15aa169c11102260b3c16a87ef05a210b213dc1110436028408b8707055a0874186810702260c1c13d87dd000206ec12682d3085a189440b862f07360bcc16787ef05a2206421088890096014c32287e90d3a10c42db44218222044c18383110022060418942f3849a06ec00082f70c3a19242f842d3843a093408b811101421c1c0dd8001055a041c27483110c520b5430e82f701821924025839b0b0d09ee088821b0142045c383821d0092041c089830709be0b4c13d82f3048a093c12487ef10321fa4286881707360b4421684210b02166440a84ab0c2e1b3415b8521090b15c42c144218222044c05082d1085a045c383839b055a139408387c11192148440d85eb0ac22bf42fe86c10d86121415b861508410b4626b82ff0b2e15aa13dc21b01420444089827b05a20b3c16a87e70fde10b42f7c12f0c9e135c18882ff0bdd193e18384df071e18b62fb85828bdf15ac26e81a70aaa14742f7427b8436028408b81110e0e13a4188827b037a161e2a5881684f7086c05082d3022e044438382ad043a041c45282f70c9e192404a880504f6144440c45678bfa206a13dc21b0142044410e81170e0e041c16982ad114a193c17b8649012a20142878817040619b40dc86c50d760c1c26f827b0b0615842db427b84360ab405080490222044c18383110a42206c32685fd0ace14a42b087e90626161c0e9817902a209ea04ac003073202542f8c0c100950b4e088862f0c5a205c28688188437087408b8111020e044c18384df0f0e1be4169821b0fa6160c2f885710ade1e9c3e582a90492015c21789030c3a1e4c28687cf037a22943278095000614443e1461d8002)))) (q (q (q (ReplayFast.packedGroup 6 0x1ece2a78ffc8f630fcc10b83bb00e2029c4a047af8a8614f23d6c2151f751ea623880468f4f13e47ba47a38426076a3cec2771dc11a5634a83ba8f37084c7c7468b8d160fea3c9c18b0c6910ce17f84df060e0a84219479188ae297a3c6c1f508611e2e0c586c68f1312ec26e478781ba01c2335c0dd015d176627884ed0b72403c2ec85788b4719ac2d147858b72024428c81cf11211e0e15080468efb15343be477f84ee076a367c5470d9d1df62dc857a8ef708647dd47798b72168a3bbc51d02c91dd622e835a8ee315747fe4763843204aa1eac19f07a91d2e28e8ec88e8b17cc0f5857c8e73059c0af473386f61b12390c1f51ca11c060c186f3841629fa366c27302b11b1e0b681548d8b063c42746c387060e0415346c188220e0c19d46bb88b21a54334460d817e017a29fc60d0a7d1ae61bd853c8d6305b442646af84e63e42356c2131f751a7613b8ec28cd716a41758a868cc3085c04a465388020ce2328c3d10771193e1bb835c8c9b0fc4334464b8216043402d401f82de007a324c4c1020119161b6882e8bff17fc2d6463d83f63ec231bc0d3057e18ce16481628c5b3a140ba8bc08acf07d42b3462587ee085c038461d86fa064c4274619831e0562303c251040117fe30685408bfb09cc0ab45f9844e04ea2fbc19f037917c61f384768bdf07d402e45e7852e058a2f1c4590771172e26784db0709171e117884a8b870bb408043b588b20ed22dbc2a5203e139420c45b5896627622d9c3e705a1167e15d82b28b3b052c1524135845e04d2216c1090859166e11890388b2f0b9c021458785fa0c2c0a589ee8b0b0bbc2d2457f85be0a922b8c13b0d4204da2b6c2df05c229fa2b3c27303b1158e1128a83027114d61ba8c7a8a670dd4450452b87fa0d3c15c452985de1372290c5470d7514461c384b309720c4a286c22d03c9142e11781e4899709e47c844c984ca0aba263c34f08060ce2262c1f3146912f60f9892c894b0a5c15744a3830604a224fc4490625122e14a81e6890b105419c447f84e63e9223cc12d041b099410644778c1a16b221ac3f1009d10ce2398046886309dc0ec442d8c521612214c10d1ff5039e08780e688430b7c56e43d78212172a1eaca7314fd0e6e2a888668633067452641c9839222aa048c4fd0121015e27e80568627157c1e442f58962223a179c4fd10a90b6e14a80bc82fb0b940be42d385d212f2168c5070675068617881a08573141c19c42b78876228a0e8c3af03a10ace2af81e8855f157c0f342ad8932211213dc49f0bcd093e22483e7079109360f281e904930aec104421d88f2133c23b421b87ee0cb20dec505046e04ea0ddc559046207920dcc30b060a2bba0bec5e302f312d426e414982460444089831105fe00840c981ad0ee9039e0de839b0a5503961f7866881c7044408a807a81bf141427940c98aa221c2063c1170222202c394802310b9029618882ff035502563078590812316e428940578b721452025c4e909be0daa023c111022602e402389f509ee276a024c37b06b1011e26b82ff008e13b402b859f00ae158402384ed0226024402580a7022e044405286eb0c4a1e240de862f022a1ccc0248107060e137c2168a9305aa0e3c3c6847f055e17f436285010372297412682450255015e02380570226024402580a7022e044405286eb0c4a1e241cd81bd0c5e0454399804909ca0c3418384df0b0602543c6842d08fe0abc16a80c7086a13f4271878a808f015c08980910096029c08b8111014a1bac3128789073606f431781150e66012418384df008e160c3c6847f055e025421685eb05aa2bac293877f018e10bc219878306321df2063c111022a044c39984e5020e182419386c7048a093c30b87790f16160446440958226024402580a70222029426f83070b061e34157847f00ae045c37586250f120e6c3178049020e13a404a860b0d7a17fc293836b0efd02560898111022a1ccc21484350f0a0bcc3c5404780ae044c048804b014e045c08880a50dd618943c4839b037a18bc08a87330092041c2b080470f1a11fc15785fd0d860adc2178429086a1e0c3c2878b0ae60bcc3bb842d0492132a023c56100ae044c048804b014e045c08880a50dd618943c4839b0c5e04543998107008e15c42ba878b0f06093c21a847b0f5d011e26f8307071e015c08980910096029c08b8111014a1bac3128789037a18bc08a87330092041c274831105fe1ddc1548249012a10b454982d50a3a0bdc0dc86490d9e186429a877503560084023836b02fa1dfc00a8312812b137c183838f0a9e024e2ec84f280af024402580a70226044405284d705fe1284252845508a6128c3c2842d012a1e02025c117022213a418880570e02012c1cd854b0ff9012e27483110a960244303804b0c6e10d408381110226015c3bd8481018e024c21684a5056e1ab435c824f022e1c043fe85b709ea170a049c0910c0e012c31b81110226015c3bd848109ae041c17f80930ad616040a440958ad6135c274838508162aca049c0570222024425187f50c4a18f425087f90c0e012c31b8435049e045c38081130ef6135c27482ff0ad616042da86b9055a1fc4198898a8097031c08880570122044c04a804b0126128425287f905e610b2063c11100ae0124089830709be18a4315890b085a18b4400404b8222) (ReplayFast.packedGroup 6 0x44408a8fa30659038e06c81d3061a044417f811501c601e4207823a8b43036432c8111022a01e403d820b07ce168218fc31f078d168656681d70b421e840f8866514391e8633289a28b4325940f8896a81b3168406c8ad28ecf10cc27387a88b43044408a807b00f20f9c10583bb08920e3603a804681b326ac19180d9201d05260a1812881b305240e980d915fa1d9a06cc111022a052403c807b0b423e8406c87b307191bbe0a1812a871b293c08a811100f2082c08b831105fe2b3c0d38fbb006a260206cc111022a01ec1f380d8829305240e9843309fa401a0a4c9ab0646403a012ca47154e135c08b811309d20c4417f8979071a06b40c981490dde00943d049ab8222045403c900913562b2c0e9830d02220c1c08a900f0a9a01ec2cc820114f228ca807c4e509ae044408a841700f5402e22480b6a01326ac56581d302220454514807b07ce402206cc11102260362804c50703a60444089900901b3036405b5009a00e10ca519c111022a1a0403d49ab935628cc088811500f2401610581d6946707d40f88a329597044408a8a9f1596082c03c4fe1822e044c02080c10de12b2e7f0900515ae074c088811315a62b2c219807501691d9e219811102260c1c17f87669597141c3d98acb14de06a455950078f661ea2219c4d708653f860e98a28890b0d2c2424fd989ae044408984df008e02d42384de392e223ac4c24773822204547f0471388163f6237fc1170222378c3b99007002e1bfc0148712a00f045c08881130dde00a437547738222044c00a802500261dca6f1c7170026378a38bc11702261c5c00b86f6a00b044408a841500f5400e54289a303ea2b027ffc35d13453fee1bd8fef831e1c62445c3f107ee2b5a42dc923010e268a393c4d709d20e1c08b811106220bfc0d58f230e4d202626b84e9070e044479187491116018c404472790121c9c011885a939b27344e2496792ce3fbc4884ff792f2297c5534fef8d4e25927f3c21304322a527f0c23100f13f7614c846d008d3e560c48a749e473c8c54d8b93154d3c8e1bb837d15753796327835d172626224dbc98912e226dc4b64de38222044c3d080230f011fae26b830709be0bfc3f547a989ae0c1c26f82ff0f512f060888113060e0bfc1b087668fd70a8c23a80468e370c34183831105fe063c0c98a3e80cf044403387ea818f045c088871b018d2e4e1ba837b12f12bf626b81110226137c05b80b5053611ba3d4c29d0f512bbe3278a80926b0a5c49a4aeb9292252c49d893f04e619aa56eca4f14de3e445674acd89ae045c08884e9070a00da549c44904ca011a4e6c9cd0092259a543c2e5054529ce25c841a826313bc09881e494bb29747f7459f845e167c2854583896a0c4a09ac5050269125e282822f14c50e261c4858308c2125c45d4a638272070409d46058ad6181425d831294bb10f422183c494af07340284a5384f209d46d44a4d886e125c153493d85ce0b8417d82f9041208042a981e881ff0ba403f80fe850b0a1449e47d39482378c3e98f2294832904798845d1bc9290622c84571bdd0dfe192837e85930b240af4a1f89320f924fac2c50f1d0f761ee88448aff09442bf45e7831604a22cbc2510bce165c7f549ef84e617f44f3c11f03b1275e11b813893a3154c0f349bb8a1a08b427781389373157c353820b03ca07ac02e498b86a2145a485c9031b7236bc22b8dac9207401422e845b1cad23b606b8a630982270c53f48d387420e142838fd50296152a45ece771b66117472d469b8d360fc472948bb8abe0f1a45cc3a1038922c6247847480fb111c207823103763f7403e4867843e158c45188669157352473a83f71c9d22a62ac822f0a0a16b2452c2b31fce0aba319c6330169228e110825b00f1223e20e841b08720cda444c2af127a0872324c0350c9200e2101c2a9040522162af81e490e7130c26e48718ab207a2433c4ef03c9091e2ac855d07e9080e123820290ab08b4099484f852a057a226c28b052e1132422c551078d0176043805c8807100c04e80789087123421b84b1054d173e22b85ce8c0f15e42d482c50c0d20c625c838a90430d3446985129037116c3354785837e206a33dc4fd0f0910a616c84288c5f12b433d45878a02161a073c62f01cd0f5e31483d68fd314143f445c78a0a171a2fcc5050bf1142e2ab850a8bcf14742f344c789fe131a242c5030909206e05e82ed03592066018844904ca205e06d80bc9027112405e46a190963f5439787ff05be1a82402c18920590f5652083d48fff14140cf8a410bf21ffa0e5c3ab039516762808fd514821fa40a6859c8fef084c1f883bb0fee1e8a148c51d0a020a42400c20d12811ffe7ea819f0fd229b23adc1450eb51ebe3d787b88ffb08543b747fb89f23ad23fcc4f91af11ee619587b902510a46520819f0e5e3f540b08291029a295a3fbc0a700e11fd62be81eb03ad1fce28284e68fe313f47ff47ef831615023f4c235034604ea3eec3a70fb91746314862b0ba11f9e1ba88388fbf14643eec1cf0a9519562a686548fb715342dc85768e8b07643a285d281bf153406f47d388b63caa3e8c3ef009d1f3e30785ce8f970fcc3de47c788b63eaa300c6010bd51f0e09e8afa8f833e4470d47bf89760faa3dec21901291eee2248fd08f7304f44dd47b784ca3f1a3dac2f10ad5)) (q (ReplayFast.packedGroup 6 0x44450d830d05fe000c120851d0b8a00047f5804f0306222c09686a71331000608b811114360c3417f8003048200840a88113000209940b28183025a290c52c8a5507ee16440eb87ed0f56185415480a10cdd000618682ff0006090400081db1529000608b811507ee250438e875f14860004095408f822e044450d851d0006274c4da808f025a060c7f581650f6e26f2047c003022e044450d830d05fe090404780a38aba0a5c0f4408f8006274c4da82151379013e14b82b2804b000c4e081170222286c52380251502147424d8aad10022032012c0031382045c0888a1b148e3fac0c1880d09362ab2002c1170222286c48c8025052e3fac002804e804b000c48a8111022e286c48c891f042600942248923009e0236348803a809f045c0888a1b0a8a2462012c003122a045c0888a1b1232247c109838c800b000c48a820b0432084c4988871123d000e0128111022a01e410580050006045c7dd812d030600d44884025800624ba002c0d9140e2464001c02501b2281c0668a45022e044c08a804f00060014003808d0da1000e012831101b2281c186814f00060334522804f011b29244a2404f819a0364522804f0902050c4ed4003822e044c08a86ed00061cd2027c04f0cb2120401280cd01b2291426b81170222044c26f8115000a001c36886d3014602843738a390db5013e01280cd01b2291426b81170222044c26f8115009e02340028147000e051436886d30146028437386db052e11cc03e844d0dd212bc16e8a170c5200940838341067e023c08880d900fa26cc4d4860f135d023e06280c3064d023606c8a07061a0c440a7804f019a036452284d7061a045c0888113060e137c18882ff011a1bb437e80a101461c34387829708e601f42268711146e28ec3078a2c811b0094088811500061d040948aef15e9013e0a18480804b03640668a4502220454012865900f60f9c046808f130225a41dd804f0892264c14b8046811f0694012408d8222045406c802500f2082c03d83e70ee619640668a45011a27c44fe8997077611241db858f008e0f2c1e885af03be07742bd89fa811b033406c81150222009403d83e70cb202344d283bb0892116c02382971365023606680d9022204540128079041601ec1f38659140e0c34183831105fe02344998945077604b422d81831fd62582046c1b10222045406c807900f61dcc32c80cd148a135c08b811309be010406086eb0da21bd4046808f06621bdc006801900360e440da8471008e1be422681dd08fa1bec7f082b1085900963d0894d133e036450387a1019a29144f480c1148e045c0888115004a25e401a88db00f1009606c8a070f420084012448182220454478807883631e844908111022a196403d83e701b203345228917124e0eec224845b126a011a0d2c111022a036403c807b0cb2033408b8fad006a0ccc7ec81df154d038e1e58a0281b303644a580cd01b2045c08880e312ea286c5148acc81c7038c22480d9150a03340d289e5151a2bf20d2c0e30892036454284d709be027c546847081c703645428111022a293c4f2807b07ce038c32c86691511049e1bd8fc081c7044406c81271486045c0668a1b12ea293c4f28a8509ae13a40718a80824f036452789e5150a135c274812314522a04566897501c70e1c1bb80e30082247a071c1170222044c37b870501461ca2066c0d9019a252c08880e3140e03340238265022a01e4105894512923f6c5678936819b038c023830705fe293c14e8a07024e03340c180e30cee011a093c31105fe03340c18111022a01e4105830d060e28fc48e8a0b0286049a066c111105a038c02382651bc6283c0718061061a045c088810702260c1c18882ff022a16840d2814f0e36241451f891d1416050c020870f0dda1b5437e870b0e12120415a80a3094e06c40c880cd01d6023431d471b8b42038c023826512de3f6c50245a181c6011c13280d9140e1684530470393d2267c060894c8dff1c6c7ca451189fa3f8a077c1170222044c37f870301de209c008879e81df008c013880681c7038c26b81110226137c0778471206a11ba1abc44906b60d741b686fe81df038c5038111022a03bc5258ad30222038c50380ef149629ac08a897d00f2082c3b740ef8cb2283c0718a07089213a418882ff01de29945e08511034a25c41bb83570dfe25225e0c2ff061a0c1c0718a07062228fc577c111022a2b4e03c820b159f045c0888545006903be0718a0701de0c4417f81a712030444416c117006903be32c80e3141e281c274831105fe14440d280ef0cb21124137835b0dfe253233ec20b04ca0aca137c4490c9d03be33e80e30cb225e44b4890100c2041c4b28937089203041ad835d1fa202ac1b2836306e6099413780ef111220b40f586091f6210bc02d467d81c619f4569820b159e038a569c111022a01e2567ca0712da04ac488814312d519f60888a070892044c05a82650cb2193c7ed8a4681c7038c5e080d914c23f6433e894a951b1964577467d84ca16864758a8c81c71ea406c84490cb22a04542864f159a25d206cc5a101b21964088811501c601e4105867d0416076c0108265008e11247fb8a9a8cfb074c08b811112f2286c5328bc10cfa27a2565c1f103ad2a9e0ae84f294f3156c0704a4f822228ce08980b693572b0427c8a1c8f43) (ReplayFast.packedGroup 6 0x1d643a8874d0c5212bc5d6842b073227ca033c4e909be0dac36d40638002045c0888037149e0ccc1df8035154e0282029c00109ae137c2378a4e80970444519800080770eec493400587762692000c0cd0006139426b830709be0bfc0588005083e000423a804705420c4c01d8aad0fa63eac54f403b819a135c26f800108ea02c42728003000a107c17f8307008e0a84189888b007628044f6882313e100ee26b84df000211d405884e50006001420f82ff060e011c1508313019a222c13285a10076001426b84df000211d405884e50006107c17f8307008e0a8418982650b422b3430a403b85fe0c1c00084d709be11d402382a10fd602c42728003000a107c066830d022e044408981150ed220543e68063112e09040ee8a1b10fa014c4b24001800a02c4066800113fa27a44f683f7065e0dd44fb4001800a000401d80b100960f7c1e58067159a01a2033c95d00ce2bda034c069011a259449b863d12d5023606683f70cca26aa034c0cd07ee2b04332898c80cf26bc31e8a36807701a40028acc8003012c1e58005016203340008aad153e27a454d83f30769000605880cd1116135c26f8471008e099403383b7022e0444197836d0cca2604000803b119e29ba033c3b71565012e05884e50006135c002841f0096031c0238265019a019c0468aad153e27a454d83f30cd1023605880ef036227f456b8a7b1586116404641b1819a045c0888af311f103be05880cd111603bc4b489810c9a25f2077c0050162139400184d7083e1c9a033c0b109ca000c26b8005083e012c0638047061a0bfc14b8001047a019c07740c78ab60f02034c00513d21c0c31d8978809702c4272800309ae001420f84df203100160588003060e0bfc0638005053a011c1a5881f05ea012a002c2ff018e135c18384df000a01a2077c0b1019a25d44c789690f622602063c4d70006139405880c70836207a063c0c709da03bc05884e509ae0c3427484df0622152c23a88bb07be138c7e140ef8162000c186830705fe03bc45d831307be0824442824115fe0c3427280b109c613a4188854b1f8503be1868307018e1794444820907be0d2c025c04b0641031e2af85648163031c37580ef0162031c1868307047206c410482a38ab20e6c1ef83c70bca176c37882b28363135c07780b1018e13a411c83850a3a156408b811106220bfc442850b0416069c0d8803b136e1bfc09642398a2203ba0d8c11702220c4417f81a700761bb44b640c7818e27c406689ed13ee06c43f389e88363031c07780b109ae137c2388047052e2784132815903060b744ee822f14fd031e05880ef0006139426b84df018e11c40238265052e29bc0d88adc818f02c407784d709be11c4023829704ca000c27284d7018e29ac55d8f91149606c611781b10832233c53f40c788b21a4402382971f5a031a0d8c559115217847fa40c7819a011c13284590cd6000c186830706220bfc0d5897113123e444b6822f14fe16dc5c9897907e22342058c0ef019a135c18384e905fe02c41588265054613f47f1815d12020e2c06385a1130225f432686bb12f1031e50089f113da031c4b440b1836213f407788bb07be08e418984e90622152c0588599061a0c447ce40b18ab20c3418380b084730c3418382090a1506c626b84df08e903be001830d05fe03bc11c80cd09ca135c0d884330f52000427385030832019c4b6896912f226043fb897483630c1c17f86f5053a011c07784d709d2137c18881a712020e2c0d890191fd20c220d8c30705fe0a740238449081606c437c865913d91be66f28ff68deb155c26b84df0dea077c23a430980060c3417f8239019a0f7c184806712da25944ba898d0426242237ac557060e0bfc02382a103bf147433140ef89ae0c1c26f82ff01de1fcc03440ef8a0a1d9c37584e9060e0bfc14e80471f7a283c22484d706220e1456681ab03be03bc6f1896912e209cc4ba406988ea1e0a033cf2309ae13a41c580cd022a019c404806900ca1d72378c5990aed1bb6066830d02220c1c18882ff1496277451f8a5506f603740c787e48dd7140c38946df810e016a337c35f06b1005e33786db0026005c36b46db822e044c08a866f0e6e0054368463b8c76033236cc01701591b567c8818b04ca232c0f446778222044c1b08afc8cdf044c08a873b022e04543a780110dbd196606689a312fa030431dc0dd01522a4c1c6461592fa11744c945a1819a1684559854515b51686066866b10361164563454588ba19aa240c4fd0b59023608b811102b2060c046447388ae3eaa226c02902b110b608b81130e4620cc00887c48723045c08887eb12a2293c3e48036871b037405542dd93c2062c4fb42b1808e135c088811309be02d423942a986b60444089900a818f135c26f83b108ae11bc06341df80062bac49b41b58be619520d8c94b127e25244ac8937034b09cc30c40cd80062714066893b06ce272a06cc16b02a9033600189c5019a000c4e640cd822e04445798358818b11241ad40c387ce0e6a050c111022602d202ac1170226045436c80550de1023e2aa85a8804b13fc3b840018002001627f851d0006139426b881f0fe21ad420d40018936001401281170222286c00184e509ae107c047800101423f9c521821714b1028608b811114360c3417f80030482028a000c08f022e))) (q (q (ReplayFast.packedGroup 6 0x1464367c1cf029d1b0e44286918cf60aca342c5a90b4a0b943c4467b94c604ec572833286230c2c36484ed0622073c28c467787920f1c0dcc40707b600ea063c1b9018d199e11790388cbb13dc5a6465b89de15ea1cfc39f075a00da32cc33914e60cda325c3df0aa20c7c19042bfa06623f415f878e821b01fc13185a882170f9c19c40099412266c4a3810d0216043c00c864b0232002448d465789fa1f0a322c5050fd2298c0114643966e13d459d464183462aa231ec37712f518ee487840580f2101404e463391f61914487461789c2199a30ac041005917961e485d7878a0cec7e584b3091a2af401d45b789e2140c19d85ad097e0b9457845b583622a72063c2bb018d1686259839d0075111622284e2866316e42a684fd0b460cc433d459789fa1de22cac3f100dd15fe0cd8132893b02f405b82bf093906de0db8128848701041b382428ad70cf400744eb846e06f44e1808289d300d4184803c89cb2aa411982ed00f1041605b81050175137e4a78e6089af26fc236830105360ab405d41b7804e003203ec1b7159201f2257c1e903c213c40238162890f08b453f404383ce3ed402143938aba40e4066848a86ff0e4c1bf447185f20c140d5444d83e207d46da444389ee379a219c4f71c0510b627c8bf888430854565440b9f863ecc13083c18d92207a1dfc43900750ed625a846e874b10ac34240938bae024a149c293174a369c0b78db08723079c11d42e3895a196a082c2e302090dfe254837e871b165425d856a870f0e1c1c28ebb02ea2f321c3ce4d176205bc715438582da05ac5f44361873a0daa1abceb10aa63b72199c2bb05c2008a194c501045a154c04484f2862313b4392430d8e3e145a184c3a314ad0c1e1f7886285ff0c1417c81ad02bd0bde1be8193005d0bd613584af04e609d407586cf0c2d0bc672284f71e290b7627c8c96856b13e477442b183060522154c4f71b2d040e27c8da081ff03fc08142a7996207c46ee42a582d62f2214ecdf31bf6115c7084293852605d40b58dca85272eac0b68ba68483141c1688fcb096600ea11cc0c10719000e03d80830886000a0eec0f100f506de03e840f002e02cc18941b18332130c17887ff0ad5066626182f1031b147426e4117852a07a208ac2870c65044e1e285b5079104460f58120820f37c427b8dac81df37fc13a8dd6819f0ddc4b1400180022932066c0010b2d032e0008842818f00042bf40b180021b0a052c0011f9d02860008420811b00040cc408b80020e92044c001158901a60008a6c8087000402140658002214a031c00110790156000876080a70004149404b8002190a023c00109d500ee00082a6804700041524017846221c200ac0f71361004e078890f000b01ec001c2550139000626f800109d20daa000c001000a2914009894b019a045c088811312a202d40018265126e286c3d18944802700140008a450222044c52780b50892099400a8013002e000c4d181d903e22872001c001149e11243278002802f000c3278a84802b045c0888a1b019a000408980b504ca291400a8a850f46292a00ac001149e1124154836706ba0004527844900060dd457040138002293c224897d06b60d9c4c24005802a005c01d80150026012c4a6894911fe000406684d7022e044408984e9022a0e1c4a8893906ee001422480b906b209940ac815700461b8437b804701160ad41ca8656809700ec009894d129223fc00a8001013e033426b81170222041c08984e9022a283c1c3895112720ddc40387e1000a1c143c081b7056a11f406780310e8e19040c6808905ed004e01d80150025011e06680650651004e26b84e9141e0e1c791801280770c8c00184490095005e49b8911019a045c08a8a0f12ca021c00b401580020444089803b016d004e089842d0e2e005400987968077112400183231599000e001882500c500161ae895080070004001867700a5000e0298001022e0444089800306c200dc1b683bb06ba2aca001c0530006001400080cd128611b47ee899f0816011c4ce89af002309944a0400380a60004088811300aa000c1dd8361153d000e00080cd000600444b389750776085c4c0898f0816250a008c01114d6297c53a4011941e004413280688023000408b8111007611b4008808d06ba056401387068023033442d80108077033401d808700da02341dd8ab2811b11341ae4069941e0004023846d07762acc4a980a506ad015602980010222044c81a405380aa014c031ca9b06b625341b38aa280a703340298063000202841328a4500ce2a144a081d91586400c205839a80cf1a241ae406380c624e44d18fb7134d018e507806312fa29ac4a88115022e248c066885b00821b5c0b58a1c8023045c08981150e7e1b9c3aa801112a1018e0668053060e0bfc0338047053e22ec1e589b900c5019e0668063010e014c507835b06ba0d7c1b68067022e044c08a873d0dca1d4c3a48011126d019e001840b05ea17b2031c35b121a0d9c4954055819a045c088805510b61a4401b4055959a014c40f8001022e044401b836d149e02840be80210006102c17a833100c6283c7ff805500ce0e4202ac3b10002027c18681170222044c18381150dc61ba436e86d30da2121c215805900aa2eb4104865d0ac218fc1e940678002027c0888107022a019c06580110e86) (ReplayFast.packedGroup 6 0x13e421949178f66240248ac4f71bed244627c8dfa921b22ec482c4491f19240627b8e011b96062c0a48b2280c70d1c03148ff8dde2c8a46dcdb7020e36c427a81a91b6a1ecc6d348d98ee22222468c11d03ad233645d84a51405232e27b8dbe9173112444544c983d61322066c297019a079a19cc3cb089222ea058c0b1067122264448da6914b37640d48dc491170f9c18945d7881a175c56a4889835236c243ece0103523732438c079152201fa42dc3f301291616282833393ae06f40dd801702960cca25dc5050b4a12ec294813a882316e42a68505103e214c41082f30822052c2c280a50e4d214e21386e911723eca421c28f0769161628282350046161453f483d8ab208bc25645b386da16ca26ec6f113a1094e27e854d0b7219cc368851905f6094c12c84bb0b4a195404984dc9067156400b81bb046216de0bf866309fa06342dc8832831b12ec0c64415882a16da367c5190d9e144a419c5bd041112d62828557088e08dc7f285ad096a27642ef84f289030c4c24082b28d231a44189482d80fe02744ef87de904f085c0eb481d8e4e08043be45e181123fd2172cf99025506362d282e50bc2063454340b181620cda40dc49108e9118623083dc902b0a5400b480989ee3b6a403c2f915b118c60f8863086ff10941bf43bf89620efa28dc4d101390fee56880bc81630ff4058437f89520c941bf851b07f507161d581c4897f12fc1f5480198660ddc6fa47ed89ee2d923f5c16d02d62f7a3f2c45708ba375a07fc4f91bb901ee07f807a8fc313dc78b479d8fc21f943ce8dca8fcb09d41398e068fc33ac478b82791bb11436286867b147919de213836d12c5196e0b588e6887f0a543d44083882a020a1edc3df0736012c190433586a20c82120c40901f6000a0dcc55f0481044e21f8439140501561ed81b900aa19dc0898334800b0014041460d8c1a02ea163c4ef0cb60b1c2bb47dd990632243078c868d3b1f74755869d1b8d1f763f087dd04f23bea3f0cdd504ea37ba163c2c7071d1f7e1ec83c28fbb09dc1398ec2830301a40b082bd05fa06020b7c16f17fe05ac731416f82de05d45da47cd8ab2045a3e4cf690c1e3daa0e7c1cf0a1e224446c43e5892215da1cec4db09c20f941a3c34706420e744374401882210023e2c4ff06960baa3e1c34b0c951ede0c5880c8deb05ec7ef87768c0300ec37a86008f6b13fc81047b1935a23ea3d5c427098e02c23d4c0f111fa02d40f082c5110d090628383c504820f221a7c4ff1f960d3c19c47a19b4e1e7e27b8dca82eb05d40b68bd0869f0d3c01d479785ce0b7c17e82f90302057a3c4c22d01110bde02082f68f07153c30185788dcb15840fa86e4832f065c1408022888311045014781882612cc19d477983ce07a4452825105f20822071c3e701c51dce1b6881c876b1bc41da43898aba07a455885ea850b0e2416382848ed33f6c359876e8ecf0ddc574426f84de03223b0c1430bcd1cf613281e6895b1cf40f2433384b20cca076c4ad01d91d7e12d809c8ebb0eb4028475999223ce41bb8f568eab094c12c88848e77094c39d441989e213b4297814d0b7a16a425d8519087210620e6c2fd039900a6038832f005204b23a9c37d11f1007e1b380c1003d0ed614288cd043e008a0d0c1a1016a02f424983b48ea30df4195425f81ba021c036409784be025a329cda7035236b20e6c1cd0c910d261a4865284bf097c573474d88b2116c783474986ce226a3a3c4590ca11d0e1e8805c8e831bcc80645ff841617fa39fc5190fba144a175c7df0a2505e62dc85970b520bac0bc46b983261ae239ec67b03d1100e20180828e770704097814e8e6f08dc0414241891a2af412047358a0e1aea00ac4d300291a6e030869a8e530e942d045978a9a165a1b0c48f06c11b8625988b085830b0437045a1891e1682261c4c30f691b0628186c08e4f16e42a68577058e1df225dc5a909761692392c22d00fd1b6e36d80ca800f001c19647238a0a212a390c4f71831001e037800702551c7e27a8e5c8e3b060c31a439786ce21021a1c483072e0d0a1b5c3a906d50bb617682e700f11c6e27b8c5c8e2f13dc629471389ee322a388c37d06ee3d42387ce6d1cb20dd472645358a6a322a383c1f50e0d1c361d0838a8e1705d40b58eda8e1313e474a4401880200ea323c6ff1dee191c71d470783e239ca382c16b1f7d1c0e27b8d508dff1bfc0f881f319f11bfe3908cba8dfb13dc75846fb9e1213dc71f46f989f23d7a37bc4f71ea91af627b8d188d1713dc751405580aa20d22fdc68b0c11122631583950912182c35e85fa8deb123c258803a8cef19dc234803a8d2308c400b840f090305f4240450b8a1608bc28286908903157c24044a58962107c26c8474809f013c06684a480870a54463804302c516de1188559002e140c2db84f2846b08d411380228de307f40ff80228b2711b44df8675053240e42ba85eb05d6164c30246ed86f622b452f46e98a0e04da373c2150255186e27f89c88b8700dc2e180388957399c0fa8e3e874b134426c846e864f12ac314861a83f30e542158483074a07e419346e5997e343c0f98ce88dc72f3c26acbf502da2eca16ac62905aa135410146e18bba2a6236ec55f045a1a440f246db89a6138420c46d7874e00ea25bc4b3096e00f2369c23702191b462dc84ed0122)) (q (ReplayFast.packedGroup 6 0x3fa34ccda91b72294c4a08d288baf06e40458da71b8a34ac3be8ca8811706e403280e9011610366e88ddf0b52384a045c0e900ca06e4045840d0d3213e46ee85a91c2110363c58da6811701940dc840d01d2041c3c4808b0f3e13dc14985a91c0d0a4e1d88de10fca3f346ea408b8f1201940dc80e90fea03a403281b9081a1a7427b85d701d214bc03281b9040e15441cd83df0c9621141a883bf01161244249857d20023f1409b89a105262eac3ce87148d3b37fc34e8dee8feb37246e2855107360f7c32580c906a20efc24887f5200225523c4c40d00ca041c6d58db912561b3e6d7869d8736192c1f3872a881b041c032840d0d3a13dc33b8e068d3b01940dc80e91b4e1a666d48db914a6168a206c065037203a434c869d081a244234ecdaf081b103440f46998dc237246ff85d781de168c6eb41b980ca06e434c85d70d9e041c3c4869c8f870ec427c829d1f5634d23c4c7c309f22644704469d876236ac4858fcc8baf019434c81b901d2041c2a984f30f12175c6f68e13126a34da2ebc55301d213cc3c481071292175a34cc1b900ca03a434c8db71bfa161c48e46998372019407486990d3a24441da83cb0dba13e46f58b251a6a32c41fb89b88ebb37ac5928d35118a32c234ec1b900ca03a46d78dab0dba0ed469483cb07ee329c4dc8b1e8d3306e403280e90d32161e1ef83b48373041c03280e90b0e06e47098dfd0bb7115c2cf41b98dba06e43618d3719660f9c10586a7164d161e2c3869d00ca24642ed469d80ca03a42a9851f1ff1176e2ed80e90aa63fe43c485d68b0f019434e89190b0d1a763708699922a36ba329c9631c21176e1d8890b1b6a194465345d78762242c7d58d288b0f03a46d78b1f0dba06e469486c3194e0f9c12ec20b0d4d0196083806504ba11d4444887d09ee0c464c88de684bb11d4083825d11121a6407485db03e2214c09e829302410976083875d00ca11d4074850d2042041c2ed858704ba0c44105808886231e7c0d48987164509763298db080cb03a408380650d3a175c12e875d0ab60c423bec1f1104d097612e875d8d9e246444445db995206a4656425d8ab60f7c81084610736032420483ff0bb600ec12e857d05260d440f5820106420c1444f8517027a11d409088888baf175c34e4311862240822ebc55d0a1a3fd418885d70d9f24646db45d7923223622c3cd33035234aa188c3df0736032423385db083e10ec2bb4065820e1a7408380e90bae01942c3842700c622441ef840a80cb041c074869d037215741a58565084e019420583111121175e2eb869d9b9237f40d48df68baf156c2eb4699914a377a30fc84b046e24c46d945b3820e20041ae45b18336211a2cfc35d0b660eea0e7c3d5033e3f5442584870296073c11489cf0c921d7432c428b8a5e131c1168487013a21c209ac22f0b3e0acc342828b0b7a008c0cb814b026916a613a85a28b4b0f9c2248fe48b47403434c81588a57187c1974521845e028a25ac40f096914362ae822d0a190ed636e88cc869b34bc34e894082ef0f1c25283c480cb14ac14781b900ca118420389ff00760e84557814b076902c601d834d0161042e13a8744819b033405140e98d9e042c08380e9123215342dc8939088613dc0bb8e0085cb13dc6ec417786ea0cbc1f385a904160b92074c5a51276041c085877d0762087448581771b4e24842c085610a9a16e433989391b5636cc3f38375065e0f9c1f483ed0b2e16a42d18199041623747dd880b0b62148407441778efa36e4529835b02ee36c249dc93b129b2464490493b820e042c2d2877d127220cc4a4893a929738043f38d329293110c4a2894789ee24d4703494589ee34ca49fc9331bd124ee0838db91b5634a449ac3f110451df63be84e712011df62738db31b4e36c4497893912691696085877d0b4a245249cc34b04a516963be85a50fb6246249bc4f719591f6e2ab83df0c961f6c1a8839b078e12441df478b89f2373a172c2e506551a162ac868503d11df62d28daf124216de2ab83df0e4e1f6c54c83c68b4b041c27389370f160a8e049891884a322142db82b281271fc42aa85b907be0a8c39387db0efa080404982510b491e2e6e48df90f1637da49bc4e71b5e369c6d986eb126b23fc6d549339f7e046c2f349318fce34a2449c8930e89245e00b82310d0923fe0c583750f5d1a46207869091d307ac32a410b82161b3e4658da48217042c23ac91b1b6d042e08588b10216246408584f71646042c0a1812b08ea042c083891711fe32b445b83b104161b3c19e88e91bcd1b3e57c81fd0d9e16fc2b98263064234cc3b2841700fd23fe27b8931041623fa498c34b15f207f4367857306420d7c4208e0688eb042c48b8475116313dc65684211bb1192e1ef864b07360c8425888b088eb11d448c47c389f237aa23ac7c3122a154c1ef839b019212c423a849506420cf41f384f7065a379a3e1c919122a1b861a583df0f86109c3708320923f13dc703410b922e247c6dc810708ae24c41a5810b077524c67e68daa9257115c7e6491f9b5e245c6dc891f1b5236c4495892f89ea36d2495c2151b5e36cc1cd83e70129249e1fb8094924711340eb491f923e24866da84f51b61247e2af83df073603241f384b108ea1254190833d06960cb46d5491d89f2383a48dc4f71c09245e46d89171233) (ReplayFast.packedGroup 6 0x13dc7be44b589ee3b4223ac4f718cd113627c8ed4888713dc68544339d5e3b5c3d68ed2881b13e45a88c5f05023b8a200c1890d8d0f9610a8c7485f340840dfc4f909ee3cd20d6c1bf035a0be437a43b589ee24cc75d434d91ce046c80d433398c20a045ab431189ee3cca172c4f71de50a9e27b8c6e854713dc640429d89ee3cb2149c4f91e750a2e27c8f0c8503050c4f5425189ee3c2207fc4f91ed903a627c8f2e81070194074810701fe019427e810709fe03a448d808281ff13f427f8281010503ee0a186e681df064c38c40e981de03a407f806481df019407480fb124103a60328501020e03bc465810700ca03bc27e891b020e019407480ef009e22c20cbc905019103be27f8dab11ae36ca074c06509fe13f4280810701de03a404181971b8637046dd89911b79065e27f84fd032e384c7058ded1bfa06e622b8f8c832f065c0dc89331c1a24ac6fc41b99b9a26446e4419789fe24fc6e340e9820e03a403240ef820e0194074850109fa13fc07780ff923203ee27783df0c9603241cd83510a120f941df40ef9b4a369c6dc8db71b5636cc1ba818b0e3103a628084fd01d2232c27e890101d322246db408381fe36da032c083032e03a403280ef046603ec083828b0372094414941b99b5e06e4694428b851624640cf87e90c921674393831d03a20242145cdaf0c3e36aa119c411103e109c1ce840102ee2ad20cbc0ef01061f6c4a640fb81d203bc0418065046e12d442580fb02be041c27c84f7185a0a7452f8e0882bf153419940fb80ca03a40778237109612d4041815e81df03bc04180e9020e065c07d828b04660a8c0838ded1c2637f422b85b285470a4c151891f06ee1d9c6fc8cab03e2075c105868d0e310a8e617899118550a4e6f48a4114be30a2145c0fb032e0a2c1498ded0b661124064891c85270a2c07d819701de0a8c08384f909ee0a4c3ae42a3832e03ec06b8083020e03a429780ef03a60a2c27c84f7052638446f58c311c120ddc307820519620a9c491887b04161efc416429381921124616864f1bcd0a2e1d880fb032e03a40778083020e36dc6d58c2506ee329c47c86651a520f9c29786cf105a082c49140fb832e041c07d847501fe0a0627b8e01062237da07dc0e900ca03bc0e9822509e2212c7ea814d033e020c07d81cf8f2e08f207dc4e905a603ec53b419781d2020c032881f0696109c1f384b902ee0e2c476808b09c20d1c41086e10cb20f2c13180790416057c0cb83b71bf9065e27b8e07012a38020afc107121636cc52f8c2481ff36ac6d789911b6503be0748065010603bc083815f032e36a46ef8dd5184e1d9c6eb826f01fd065e074808300ca041c0e782330502065c27c8e0f0f8637ea0cbc52f045a04ec09c819d032e12ba140c3290886094627b894b1bed08ce6db8dab184a1d9c6d741cf81d2020c2c3894c82bf03a4032808301de041c7ea884b033e05340a581cf0466057c6ef8dd51bb626446eb415f833e08a4034c02300d20a04278815f0586079a119c84b033e03bc1728229045a0ed42c38649063a0f6446481d10a25073e6db8da91b6636ac1148991004636bc14082af008e057a077c107103e109c25c87bf01de37846ef8b211752376c307817701162ad41c58c270dc22adc1d180410fca1cb20bbcfd510960e0452b82d3143503be213881f097203bc045838b05161b8443540ef884e207c25c88d3039e1b84205408380ca03a43f980930106019407480ef02ee041a112cfd50d42212c0cf8225046601a20bbc51d20420a4427c8e0f1bf637ac3b38c3081df1ad4032409380ca03a43f980650a3a408407483d50117102c40f8427074220c2041c06501d21fcc46d406581d2041c0328083012605dc12880ef01160a4c151891f08ae3e6c22143338b7212ea151c5a91a710a4e48f8275052607640f88caa852709d43ed8fa50865022e07781770126020c04589450886251c083408b82ee024c032808b1bae1f6c07f408b81260194074808b122903be083825102ee024c041806501d220f414986eb084e10441b680ef0ca607cc33b8d3916521d0c65a4293907a378437587e50b3e375a128c79f012505de049808300ca03a4083817704a213dc4a58de684a3104448c417780ca024c15189148127020c03280e9020e369c694883d1b52024c6dc81771b5e242c49a859f1b5505de6dc82750fb6329c22681d88127020c694810700ca024c6d78177037336ac1f88f931b6505de0748065010634a441e8da9012636bc2088b1f194e36d42268742812736c4049892e811708bc2ac8250810701940748107096a1e84045808302ee16a448f41778116020c19982e48107020c6dc8daf1b56258c1ba8db28117020c0de8183046e1554045844309ee38041ba832f0be21502045cdab1b62237c6d94083837a08dc42b808309822752032c0e900ca06e4206808b00ca06e40838177076208742d185d7083a0a4c103834d07de1a6413a84571165175e03281b9011605dc08385d7103e19dc1f386999a7232d443b8b288baf19dc6f045a39ba611cc69541778b4601940dc808b0bae1a6434e871502ee13e43aecd35042e1d7238acdff1a62085c80641778aa20f7c0bb469d9bae375469683f701fe1cac32545a380ca06e404585d70d3203a434e80ef0dc22462077cdff01de168a34ecdd70dc2))))) (q (q (q (q (ReplayFast.packedGroup 6 0x5a43a48f1085bb2f643a48ef285272f2c3a48eb084ff020c13f820f8f0e083a13fc0cd010611647e6827f10662f5a13fc4591f9a1d247e88265002e3b7a107c0cd0e59080e25e8191819a20020a0c5b9041104fe09f84590282334c28e87f119da3f343c38ce4828303345cb874919b504fe67380cd19ad03ee1f8866481d713dc5c3406381d6018c0a0813f0f4213dc07d84fd11fe322a07dc82101f504fe41084f7191e13f42738c5c81d703ac03181510ec103ee58681430bce324a075c14100c603ac07d84ff0e36139c3d982dc81f7316424d8c7481d7108407d8b0680c70d34031808302821004075813f03220ddc33283e71286080c2aa84fd1ffa0f5a101ced709462dfa0c8c0630106048c0c884fd0fe2209c3a541919e9a0a4c766413f83a6160410a813f0cca0f9c09689430306278c219413f842a1eb4096818313c63b22075c13f0a9206441bb89f90cca0fa41f684f701d6060c0c989e31db503ae0a4812d006200bc10780eb07320d120c8c6f70aaa13f47fe8800827f0fbc10a85c50dce04b44968fc70b2204fc0c1819103de18a44f1827f0012080a200c141081a05440e988050ffa1004336876f0cbe3ccc5c3848510b1197e200865e8cdb3c947aa84850f39080e3368202881b050403180830efa1e1427f840d09f2128c27387b3171d1036091881312721032409cb5305023b923c2c72d0a3a128c3f88b6a8efb085437387ad025a050c0c189e3169d1dbe0a1901a8d73036c4094549842600a2251c1430946278a149c46d0df106b627b876e8283152414980630106048c0d68323152e050404d86f8828311d437e84f702823c420d6c0630106048c35c851d053606b235cc54908ea0a4c2a4877d0f0a150c35c901b028613dc5ae46b98d723aca3c2c6fd1f6604f480d477d9de63bd44bf8eaa8edf13e4789471389f231aa37cc29b13c61e1418046f589f23c6232fc37b0281152603180830a92197c03180832072082c7c787128cbf0e4c38d454980c6020c81c820b0ede0e4c81c820b0a91189627b862389f23de22c9c4f709f23b722a4c4f71f763b6a1c4c94308da164c14c8285071100a61f8802885271e843cf806301060a4c81c83e584163eea199c4f71a2905a61ba8fc081470cf41294063866605a403180a311ae1c4a199c0630f4105a605180630a9201540a184f918e631c42f3812b18b214740b4867307ca0cca2a4c06301460154584416982861df2031c0a300c605a4312855b0dea1e2c0a1828120361d2c33141698146018c31280a302d2018a149c65f16b105a60b48f011ea2013c2008ec882d305a41408b49009e2d62031c0a300c6152402a86f90ab6211c14983e7081e188c58882811aed1be63d686f88a9301542a446f5908a2dd414086f4908b16043d686f48a932d841408f2680c7028c422805589fe156c375834b00c60f7c1ec840b00aa1524448842690b32c5c1408d92908f2dac1408f3c908b028c2ad8333009e1da475e8281168d0cce1998ef485270f241cd844914be0a4a410c21511a21b9a3f1c1f114691be610a81d703e233da37acf5b0842340a32dccd708423b32312c3770a5516b627b8b788a7f13e46c7445381ba18921ebced71da60b5627e882083bf13e46c240a783523bca051c0a305460b5432d80a3062a15541bb80a703be16042e289f90cca10941bb83d71da50b5616a865b01460c542e2853f08a6064c2d1453f8cca27e421283771ede0f5e0c9867914be00c42a08395089e0f5a229c149025a08545ad40a783120d7437a80a702b10b5632d80a3062a03342ae87690cca0ddc76b87691da6064c3f18fba823313f457d40a38cb6028c3d08fc106ea1c4a051c65b0fea028c2e281190a3a114c3f882d4897b13dc77f42d5908a1be425e8abf05a9114e2a784530a7e1e7a229c5c508a616b23dcc4790ded16b67ad8f0115720b5229fc4fd06fa064c7dd832f0f72082c1f385430a7e16b2422cf051e0620b63478ce688a70df41408ae916e90466400840120363bfc2fe82730232076216ac3ef1f9a114c16a447f9e0211fc7ac480b89f23b2a051c80b0146082c7dd84f70fea3d42413c37d1043064c3d7480b8aba1da43fa880189ee3b1a3fac3771f811f6e27b87da8fcb13dc6c547db89f23d9a3e1c4f709f232323cecec71dfe20146c0478989ee13e47a94479842a11e47e340cd8aba033232dc78905461e2414e84ff0f3a13dc7848bff16f2196c0a18ed109ce1b9c7b4479d8ee213dc5ff8f650e0a3b423c4c7890f3a0a9a3d0c4f718f51e7627b878718f51d8627b8b0b19161d8462e47898f121e743c3879f89ee3d423cec12705021e2e27b8b708f131e2c3c48bea8f17049c1408b608f133c9c3a48f328f0f2094334477d91e2028a3bbc4f91e051d7677b8f4101f62da232fc2811e010b5610a87ad0dce3f1c4968591027e0b52311c2130f0d0b6673384f51cc505a6473837d02da05060c588e70dea406c7dd816905b205047e980e7005d0d161a286230cbd1cc627b8d748e5b13dc75d471581b6127237ac18900611b3e736885902ad1a863988c42835b1ddc0d681628d3b0104213836d005d1a663f88e448d1b244c73746538cc639d230fcb7d0ce62dfa2f8c6c71e11175e27b8f688b6713dc5e945a389ee3d922c3c4f71ef5142627b8cda89832f943398be28977) (ReplayFast.packedGroup 6 0xf5628e83d48637015418d87788dcf13a4374431b8ede0c6c02a879d0efa050c27c81851806197c3738c048efb01543be8b030f6309d44b7479d80aa13dc74b431b863613dc02a88531a1604f40f8816f0241128e52f837b031e206430c431b80aa2d2c283831b103e109c66c836d097207c45e884f91daa128c62d87999f5e1e12251c34b0702029425147858c2a17ce35c835c86370154041831b0be6387471780550d9a062c732477d9682018c5c045f380aa020c18d89ef1d0613e40318ed51db2117413b85d31f8e10c42f988e91dad0c6e18d80550ef3398c213836d11c50c6e041831b0edd16b602a85ac8edf015425a431b84e60c6a375c9131cb1019e14d89e3060214747ef81150c06019a07bc055180100de02a81af067600dc07b888e84ab13dc749423b8046067455441dd83ba243c12a87970475015637580548ec32dd46c386a71a0d1d7e13c88ea8ebb34243538d888e73034405d46e18abe1b5236cc4bd1c790e8628381cf833e212c35481ce869f13dc5c440b183061ce202ac4ff01620154370834e816302c41a7c3a1069e13fc3ae41f383e607c436c475d8702188c21344bf8f7e12fc19d474b8c1e29423a0c23d01ea02f2058c0b107410c6e3668183063629fa2c1c2771f8d0fae3df858307d5111622285148e1b07c4218470b84ea1862372cc4f00c630fa36dc55f0ef11b660fa8e2283e732dc0f98cce8da7331427a8cc08bff0dec0c985ff1f751abe28f84f287fb1e8c106902c87430e8440f434f89b213441fe834e894719bc190449f89460f9c24f8a5e8ceb0f2c1f389b8831b13c40c6417989fa05e2171c39505c5041626781048cdb156448b44198a0e20f209ac5010269089e0e986e482df05440b741cd844e10620e0c1c10399000626780008cbf104449c440b89fe102a314c50510790d2628183488c0f0ef436d442b8a0a275a1a1c54d0c0d0b8e21583428213042417145e58a0a1b4a058c55107ba17941fe80b087431bac27f83a08c4f1c34213462389fe102c3e288910616138a2f4c4f91b35177627c8eea8b0f082416182fe8087045c02182e7118d15ee22e8a5e8af31a2445044c18d3e02d2251c0950cfa1862082c463020a22ea000c491000222ea24cc51f1461101e0c18740820b126408243dd88c60f721edc2790a890e862138407156a2a2c1c583a107b6102a23fc4f71d1110f673a81a91cd910ce36c815687030e04437440d81b601aa200c16b0bf90fb60fc888e832b13dc6ae41198c4e0652033c4c30bd1018e031851d0fe2019c4f1811907d9072e27f834b0532102c32c8907157a0c8208cc18309ee05244018b8680af04640e5805687db019c03189e303060e4c27b814916b902c627f840701610a4e1498acb0426077a149c4f91a0907de27c8d60823f40cc24c82be80c70a4c031811f09ee2c3c0f881251609047e0a18129025607dc08f81d502ad018e149806300ce13e427b8b4d02863b741f684011596084c6ae44019186326a1f6c54f01e2336c565820b121e01e4131843d013a1d7c18185790af62b6454785dd20650f5e0a188c287330d2c129841b08761f1214cc34b01e21eac232849d206612641904293852613dc14c838596ba050c2f38f108533019c81c820b0dde157427b86d517050a4e03384f7169a050c095820b20723ac20c2c14302d604940c2815683f303c43d841f792b604820c8c213146a061e08e812a830b0754095412582d6075c06c81250241035614c867501e22b64162903480cf0354066806700aa061428e87f1019a061c46b82dd08f2161a0c3c1870a3a1fc43dc4187819a12f20c2c51d0fe20a4c172406781aa0334033851d0fe2147412884790bad03560418399070a03540c2818711ae27bc16e418787ae0616400818513de3c020c2c18b0d5e03645ed40d5870a0e642ad819107da1b5427b852b06e6188c27b8d1501061584230839b07be05ec5c18c090e162b7c57183e701aa050c0a480c102423e9c1968187030a1e640fb81f887db06441ebc8d7101106462ad819110010e161cc80550e5a0c440c5838502a90ed627b8f248733019c04183b5096a0e644f78f0a876b019c2d1855d0daa12d21ccc5e70d5e050c5ad42038ce22f4209fc55d0da9019e0338083027e080c4f7845907323f3427b8169076a155427e8ffd1db50ed627c8f828733074c33483e7103e1cb428e84f90fe21d72101c08300ce27bc041813f08b2080c7e684f702d23b6c7bd84fd0f65080e041813f00ce19a41f382030a3a1ed43f8829388f213dc79b4203903e0ed475e413f80ce020c0e98203027e24cc23f413f840604fc41084f909fa3d7a101c9ef0a9e208427b8ec70a3a198c7aa413f904213e476584e71ebd04460b3811080cf019c041813f0526080c1a2c16905bb13dc7884293827e020c033820308b224cc1ae86891de9080e4998f0080cf1574041813f040611640338fcd0daa13dc149864d1b250a4e4198f7a80cf04fc101808308b2157403386d5062109fe7d58d76840704fc2ae819189ee1b547a8413f827e020c0c8845904060a4c28e827f1f9a1fc43268d7084ff11643f887871ace3eac77c420381060334101820f82d22022101c20f0105064609f81911ad23ab428e87f11e0a1d8c0a18b58827f020c09f820308b209fc149851d0f0e0b747e686510982)) (q (ReplayFast.packedGroup 6 0x140433d41f5811e38f40fa8e5d08ee386c65e86d50d1e156472f44779cba161472f868f197907d671e85530652069636a8e1a811f069404781f51a7a38b419fc37511f20d7419785a51c6d07d65968e2d00c211dc70a81971c6a0dd45068009076232e40fa835d06560cbc33c892d09420cfc1a0847d07f111de7168375032e32e471a81f506ba0cbc0eb844907ce082c3ef8524834b11dc0d2808f09be13ec64c879b196d13ee0cb837506ba0cbc22483e707860f241e584ef11fe2cac69d81f300b9137e1ba835d065e235c22483e71fca0f2427785a91a9e23e473e4477834a023c23b808f034a137c135837506ba0cbc46b844907ce3f94251876f0fde30da26fc4df08ee0dd41ae832f11ae11241f383c909de16a42518c4a89bf09ac23bc08306ea0d7419588d708ba0cf43258cc90ace39ea135c37504cf0d641ae832b06be112419e84fa834b023c1338e1b034a1e6c6a141a58646023c1338e1b04d630fc23b81a5020d11de61f837d09bd09ae0c5826a84cf099c375847689bf1c2c26f832e90db0e6c72e46eb86fa30fc59986eb1a851d6e4758e588dd72ecc65e80870016060c375400b86da00f401c80db007e01b4192800a84cf099c23bccbd065e0f9c435839b1cc239744a18567020d099e191836d06fa30fc5d98cbd04ce060c135c6cd02b2020c13a845108da3982133c8fb007a041c06d8273115d023e23b8e2f011e387472b8b3503160dd45108a2306b20d74197832b02b204a45da836506c61284212826b04ce1d6a23bc08f08ee38b470a87e71a7a206461c8193100638dc27e8826903338b41ba83230c0638b231ec7e70c7911de047870f0fce18f404784770e1d18f669d89951a8d11de40c886d0c7a387c31e8375031e258c73889911f260f9c7378f8f0a82082c27e855508ed21b661b8995188520661ba83230c051c3e70d870f1cb1204e037808719791c3e0c589131765195622484508c070d747e084490106114615f84db0b9607e211ac54f1fe9023e11a8e31102608d471784511c5a180c71b850506ea20e41978d3d07ce16e411b808e8c07264471644519c5a147c06f89911c6d08d611a82d9046a21bc22883230e1e2cdc3018c431cb23f0430c8bb7010609943c246039cb23f04195835d10720d64041833d0892351c1af84fb823e0c82228c71f11be060c0d48819037a0dd43388602846b08d4225ce5711ca398a11ac86f064608d472c870f166e289c512856106560d7427d8341067e112c228860a846b153c7fa84ed046a237c0c181a906ea19c45de81bd0c0720e45ce42359766244c0c1813b026e082c0a581d710da07ac72f86550c0608d2437c51f10de0b644378ff310ea0c8c72c870f12c521d60dc871e90df037c437827510ea398c4758bb490eb21bc43a8e59132239ba43ac27511d62ecc4c88bbc90df398473589911cf921b61f78983065d21ae13a900d02b2082c42dc18320291e0613b87808b7f13841a985bf05d5216611b815e8b2b021c2ca485389ea387a423c449078d211627a8e6c907b206473747dd9cca39ac3ee8e68906722d46a3481989ea39e23eec7dd1881204e27a8e34900b1404297822d065219b409d8a6308e206ac104828d03c119b6297822d01e225dc487424983162efc4898e70837713f433681bb002e16f42dc82488ffb000c19047dd86fa3fba0f2c95701e2154c0f2890f00f207f44b9468d8d1a2ef2077c37d01dd1efe36a8e268f73331c6db8fd117791e7622480c88f1f0ce47e8477d998e39f46db8bbd0efa1e0622d8fd08efb39f413c8db68c7706ec11880f1114618ea3bcc5530da91dbe625860f18911d0622b86948dcf067c42581cf00ee1b9a337c4ef0e89186e10b885a8b5b03dc2c5c81f10da109a2b9c0d90e02075a261c0bb017a0b3426185ea8adf23f407887810edd149e1f3801289cb23f43a0430f831e0362113c45710d103de187805501ee139473484851a8a084c32f8e67044e075a272c05501ee0c3c18d8215103e39941f384790a3a0254735430f80aa03dc59a831b1c3a141c40f8427197e0f9c7328bb50a4e08cc24284e51a8a310418786a68a4f015407b8e1d084e207c5da836d063639940458e6b0a0e074c59a88a1010613946208fd5033e212c0e7807709d113961b6802114be18543c28ab50892036c0bbc2870f1e02da07bc0f700aa05dc242865f09f2363c1098acb1a1d05de02a85d7104203de18d805501ee05dc62885270ade197c272456f80aa3a7427f8381084e0db440f834b1142020c2b78321157a032c08f86588adf0db4337452780aa14743da84e589f23a6a0bbc81f084e12e41a584ff06360154045817709ca3f54425838111a6295c3e2861b14360adc2dc80f10cb1139640f842709720d2c27f8055182e2a2c313838b03e20c8444a839d0ae616e42b784bf0fba220464088750a4e21fa0bbc31b01160db427f8055010605dc4508c88811713fc28e82910fe61ed404540f780aa03dc74c837b0b5a0d2c02a835d08920d641af8321199a0f2c5e381f10c2a017c7d880db017e02dc04140f780420d2c2d684ff0636015440f89ff0972189c1c58fb30c3622541ce814d029616bc13185b90f6619642728023069627fc1b6881f07ce01543bc8083050e1e1407b8c070b1630123bcc0550af2344c6038fa91ed51dbe23784930169) (ReplayFast.packedGroup 6 0xdd41be8c3e867f067c4f185468023004411fce6911aa395a008c32300c210740e983f10752085c008823f067e242c10e8896867f01840e9823f07520fc419f82170646018420e860f1282227413281a087531f9c72f401180c2074c3a983a9039e13b4008872e867f1f9c73042258a020892102c01f067e147410284ab0106149473484791c3914962bf83ef0cd211e470d44ab803e147414d84ab1cd2351470e8115042a3eec62044ab803e0a6c28e84ab1a9a397c08a86f91892112452f44ab803e278c0c1829b0a3a12ac08a830715d20dd437244ab900634ea08ac0f111fa04545684205803e0cfc0e985250106168472b8375003e14741918cbf176a18dc06082910a02035c810820509561e922d0c5250a8f020c2a383ef0aff05a472f454785221332292c51d0536278c39781830a4a395c59a8c4106ea14ae3658bb48a4b13341f78e5f177a2cf462483750f091336431832f06ea30fa19fc33f099a39ac2998e56899b240c04f8fcd1cfa09dc3dc447b88b609dc434443387de218c1d4433f81060f64219833e87b30f646a2433f803e074c19f8e691c3a395c3d68375188220bc0ee443d896211bc26c84168867007c19184331a8a2cd472b8375176a0e7c620832f06ba0cac30a83e708920cf406d849d0ff910ce19f83d99a9a26446a143a9932230fa1cfc19f08a2217c0788035096e218219fc33f1cfa06e472f433f86460fbc4c883070776195461f42e7919e06f2146c2f31039096e0ff8ad884972304433807907fe02720e1c6f115f103e61f3822d11821c9407c8085001e04f44dd857f0272096c277817f0045069e0c1800a813703c447a890e809b03c401e81af0386069c14682e70f51007e0268e330136396c0418bb91986007c73640ed8a56228473b409b813603b42af804d167238cc1258d49073e388419f809b009a38cc72d83a908920d741ec81831986021c00543d982b219f409643a991760c4c1e583e71372330a1cfcd490646142c66188ab0a49092e026809b01da157c71986dd1c42092c19fc7691889092e19180f1077a280c45d840907fe118c01d839f04230c84085c3a90b4206ba076c04d1c66390c108804d0136390c0768d49167238cc6618087021639cc38385ef03b20f2c13a89bf1ced042e1ef8551019226fc224810b1ced03b60268e431c6603b4108c08304e61b3a076c04d1c860134719809b16722ee472d8cc301da31141bb826f0f0a1c1c7d740ed9cb60c8c13383bd06da26fc47d871d1ced026e0268e65013601347198e5b01da36cc108864d1a9108460728e75002e09945dc818988b210cc44d40ed809a2ce47198e5b01da35240c48e2107e2001c1058823207239da0c4cd4907e2208c73b8667087903b60268e5b01da388459c8e3317720844622837703121b2a108c04d1cb6035473b8457067e0d72076c66d0b0a31143b38e7481370134721804d1cca38cc72d809b1b6609cc5dc84591fa2330a04dc04d1cca396c04d8e651a922ce441c83f1013e28ac517837706e60dbc6618aa51f36021c35383cd08f601b410884cd0a8e03b204dc04d167238cc191824b1c420cfc04d8c4503121b2c5dc409b8136396a19fc04d1c66396c1b68377188a23ec0d78183038605640d38265100d092e5dc81f51cea06f40c189131cd907d672d832307de1d9c1dd8655188901360fa8e2d06ea0f64717804d01060d74295845d1c7101360fa83d91c5e38b4026833f1a79023e1fb87bc809b07d41ec8e2f011e38a41c48e391c5a0dd419186911c6e0fac486860f100a38541de80d71872013412543d983ea38b41ba87dd03ea38b40478e2907b238541ba87df1872064c4c88e3709fa1eba3efc1f510310f661ba83d90fbb20e469e43d986ea16145748e3684d7103c7f241f583ea023c13580830b4a0f6404185a516661f7436e8d43197a1f7c2858e5e8fbf0fdc292c5250d4d1f762af81a48ef30f9c43645a59c7a0dd41ae88d708ba391a135c1f504d616941ecc37506ba112418983e71f250ef61ec8451077a004a3b7c9b911720d7236ec5010db909ae2d281f5011e2cbc1ba826b1c8a1bae2ab86c386ba093c197410d8a0a155c11b840f021909ae1ba88f91a7e2ebc361826b18751b0e1ba867f831e1b2a04dc09b08a116960fa808f1c7a157c1c485a51c3619fc72f851f0cc519fe0c583891cc20c8c3db80ef1a8630fc078845108c6056413282af0cf727d405a45a583ea023c71e850b03ea023c71e83891cc2157c1918e5f07d6183c2d28c3f01ae0df40c78619065e219413283e708e20abc7da839b041116961c48e610cda350c1fb80950a4b082c28086c289bf036c1f388c083eb07d404784df1c7e149470e85a50da914961ba85251a8a23e43148e688a4b0dd429285670c7b242c1ae45678a021432292c5850cfe19b43ee44df83ea023c292863d09be0dd42f089910ace166c0dd45679c4a159c2d2c4ef11fd159e36a8e248a4b07d404785250ace16922f0cfc1010516961ba8991107218a46a64567811e14942b3858506ea2ba46634567811e14942c2837506522014041845915d2194473c452589be1f9c69f44df86ea0c8c7e080830c06128c61d41f59cae2ccc04781f509bd13ee7f88e5c89bf350c71e84df1c361de427d44df89be13ee72e8f9f1979137e65e855307e21a9c10585e088ef))) (q (q (ReplayFast.packedGroup 6 0x4cc3aa81c1202d01ee00f807b1c86001c047855b0a3a046471084790ca5046600f800714f2023e03d808f188a396c003826f1ce601ec422408f80f6390c73b8007011e36cc45e82770862330c38383df0aa21d12047c07b003e2ce40108e431cee28ac5178151011e38840e48d49205a1e8c461826904da05140a381188393001c00f832304b20842047c07b003e2ce472d8323033e0e7c6618d49010e002c1ae88f90892085c73a408584161c8a03dc007011e156c00f851d0cc6001c46b801f000e135c041855b1cbe38f40e48c3f08a613346a183e7106a0e6c1e284671cba0f2c65e807b010a17ba0e4c01f000e397c28e84d701062ecc65e80c108f2386c39781c904ca036c0544181833e07241cd82d32029023e0478181000e07d61ba86ea8303060404741c9833e226450d84e9074604dc27681c88303001c00f822503020dd40cb820483030d0c1ba8197047e13341ae84ef07ce11241e181f50006036c350803103061aa40c08136868713c411f43418682199211fc37506821332112c007003e08fc0418343044a0dd42d2835d08ba39f423c8e2686870dd427886c28683093c1ae423f800e007c11f834105920c8c1084341844a007a11fc007003e0c8c11f82c986ea0b2447c8e6f09ea065c73c42c99a8e3e4c27a83e70736352a11fc4ed0422073e1cf81ce811f001c047823f000e007c1648e590682350c7308e3d010609dc27a8e5d07be0d0c3d18e1a8687067c2fc881c8683111c135824113b10b26003801f1cb20b2427a8e5d07ba03241cd8253067f0d441df42c9833e17e427a8e5d07be207212cc3bd088d023e003808f047f396426683e707361c7a0fac83d11f220ca047c1f51c7a398472f808f0b06020a047ce5f0246001c00f83230422023c6a1421188a207741de846908c60ffc01d8351042107d671e80071cc2397c72c8e1b197a07d4041827709ea397406487bb176507d600f8323073e350c008c3f70cc1001e0088e65000e396c0fa8d4907e2007c06688231ced07d672d801f019a39dc22b83bb07de06ec73a40078022399400f8e431cb607d46a48007188a033c73b851d0ece39d455585491c41001e6a483f11c86007c59c823f000e388211fcb391a92390c5dc823f19861ffc3ca8e7483eb004473281f51cb631143b38e7505921fc472d837704b10b261bb801f0a3a09664b18e7683eb004472d8e651c862ee40fa8db30e9239b20fac01f1cb62ee411f8cc303ea39d408a82650536076473b870708ae1534449423f8a3a39dc1cb8e6c83cb0db447785b511310046008801f03ca08fc0668e3e847f00440f2801f019a004400f81e51c7a14744c8869883cb007c0f28e6b1c7e395c12c8d450592310411f8e1d0ef615ec73480830ab20b661f28116847f096411f822f02be0b6211fc23f1a890b2612c8d451cae39ac16a8375003e0b2470e88f91cd2007c2ac8e63022e082c096812b030604f427a884f00ae399a164c5c70591096672b83751cd6007c191833f01ae310412c8e1d032603bc73485590462005c08b890b043a21740ae866284b3395c1ba8b3504b22ed219fce5706ea007c1918131067e0a5400b8220867f18f472b42c991f239a212cc32f09be18520f2c1e507e23e4c0f282c904b239647f6833d04a61c7a164c25903ca0ea44c8827b9cc2023c70d425983ca09ec00f82590b8e0cfa13dc7e71c7909660f2801f0592096421983a884b30ea41f8819f06820d0c04a88c7041613b442541e584f607940dd8e47037238f20f2c25907b20b2400f832303ca397c73e837508ae0d8c52f8c4886c708842f0422b9cc239c43388bbe84430a54078843f08a2045405a8221045613c424989f50721079621983ef0682183c4c883431cb2079438f434392160eea1a0c9911cc1096600f825906821614117815f10650d067238d3f1c7a17dc22b864f187509661ec82c9026213341f78e5f1cfa39bc1cb8bbc826308b40cf884b10aa13b4098825903010b2672289911c7908ee14a81148333154c73d407f8a5e140411d4011859201fc008801f0682126c620836318820df41a18b351cd6395c0e9801f1cc613d4733815f197e082c45086a701060f9c0cc43638d5a38721a1c0df05b10d06164807f067f12ac41c42c980fe0b2400842d58a66020a164c44b003e20e41ba8b3307e213f41648e1b1096082c40942c987e2001e1098006842f067c2ce8287059202ea079c35309fa16ec39f407f8022007c24d8341095601fc6a28d4f12c6350a03fc4ab00fe310407982d51c3903ce10b8b3480ff12ac03f832f07ce03cc11b81bd085613ac438814d0a3501fe255807f01e70cfc27e84ab01e612ac4138963187d03ce4b18e1a80ff08dc0de84cd07ce1cdc03f80f304c614a42d343418682351413dcd4f0372350a0ccc4f109da165c0bc85b9033202dc13d8342868316042958a231442395c59a8bb506ea19e41ae832b065e11f41b184a106820fe2295c52b0a8e020c7e08e6117661e0465e45478646114419783e7074a004a295c36d06ea39845d98cbd0f02020c0d7c8fb035e00544d084db0a4b11bc15f4217837a060c2954205842e214c27a8b37188608145db433f967e312c5df82051c4d085e6238e2317762cec102c1930d95004600f8205002208fc1d483f1042e20e41ba84ab067e2ccc0038e1a8957) (ReplayFast.packedGroup 6 0x369a0a2c145025a021404180ad04e609763c38330828b04b4042806f028a38fc2838093036b1e1c71e414580de0214283812d012602b40a281478f0e38b20a2c08500de141c0968093015a1cd4139875b176504b603785c5013e06d412e8a1314222cbc7148e17031605642f3812d1f7e05140a382cf055609f212ec1b5010a01bc05684ff103e109c14c838109720e642c584fa836b06d404282599c7e162c71e41b5810a06d45808b33084e0db43388b36836b01bc04280ad0b1638b45d98e59197a244c0c1881f053229fc1f3825d1a850216037805f1c96021402f8c3d036a36ac0938e48836b06d44f18183053639241bd8a5f0892088640b8030836b38ac1c3884c810b017c71d8e4b1976286450a806f010a14741488e191c9206d46d58fc10cd2178c1b8837907fa11e41e683cf0bf506d628e829b13c6060c81681151a81021602f8e3b1c9638ac0428e1903161b343cd8dab02b23504132812d11fa082c224815b121d021602f8e2b1c7601bc042805f1b5638ec071ce2b04e6038a08cc50501e208dc39b85630809021602f8e4b166232ec5d880851a821e5472985051c9a244c0c1813b0fe2082c35381d707ce07ac2ec86fe810b03c408c8289010a10ac11b8a830c8904660788ad90606021411b84050e6d021602f8e4900eb394c0d48e4c80df017c03a80551c76021470c806f00aa017c61e81931c92297c7dd902d089208546a0826b1ca501be02f807500aa38ec0428e191caa01bc6d582771c9211743a585d3023210c2037c05500be01bc598414b90923932037c05f00aa32ec0a58e5304b2350451a8213010e1bfc061806e8297015410a892d012a030c37f408580ea015402f8e551c7602146d5827708621bfc1ef85510e8a1174724408580ea015402f8b31010a30f471d8e4914be0dec22480c90c8e07641328785176102160a5819f00be01d402a8e3b1caa02146d582771c921174450836d1f9200f2042c05500be38ec1cf8d41036a09944a081db010a394a0dac05f00aa2ec4724872f1c9a13b41b381cf06b6112410b414b80be01d402a8e3b1caa38ac0da822100be015472a80550295088602a8e2b1c76395472482710892088472982c98a0a16a2110c275044225046a0427180aa38ac71d8e5504ea032432381d880b309dc22d80590d0d01d613882c900ea38fc33b8e3c80eb09c403a80ad81ee395a03ac07504e2020c48582c904ee1e1c056878d197908ce283881f04661b9a198c7c11c5902b63c38e5d10d2197c72f405980b202b2164c27100ea39ac6dc87871cc1016602c843084e3017c71d8cbb1caa392c03a8dab0f022ec20a5cdab1c560e1c039407580ea09c47238e3f1c820e5c5d7407f8a0e3f540a5807e84f7140c34a427180ea16b403a805f1c96017c72a80ed97620e5c726407580ea042413480ec84db2ccc70d8c3f1766064c7dd902d0d9608546a1836d10ae397a134cb33187e2ecc213836d156a185406d817703bb12cc237417782ee02f203ace3d1cae09a408480ed1cc232f470d8075090a350c10989090cbe397203ace1b1cbe085430d8d4301e2077403a8413089211bc24986bf10d101d603a88fc84d304240768507070232f40cf8a7f04161ba452b8a1b007203c41d0890906623972084c05f1c9103b608480ed0b5a38fc33b8e46844309d4110423f98962cfc1bd818f0d962efa112c49308dd0426076805f197638ec72a8e2b0212017c7258e5520560f44728827508ae0f2c33785a884430d743b98158836b1c2c61e41199ca607ac0da86fe81db03b47168e3d1cc21e4c70d41099c7638ac3c98e1881db017c7248e2d1c7a398413a840702b1038e72688eb1761017e03d801f019a03bc00381190442017c622826f01de31141bb800700f6157c00f813301da36ca02fc0ef0442017c45e835b10a239b202fc0ef003e001c03d8b391986017c6a4855f022e122c10581eb0157021c03780e300b9017e077801f000e01ec01082211cee28bc0308205177236cc45e8fd101820994138835d055e0dbc1ad81eb00b602ac1b2805f085e0422110c0ef1cb50466077807b000e007c09a8e751cb6046462280fd06ee23e46a4411981de001c03d801f06461b7459c81191a9222ac12e8cc2842311a426042058abe0a5424580f111fa02d423189f4808f07fc046884f008e015a0e4c19f0086045c245884f09da08a40238fd481df001c03d801f009e03ba099c29509163ed42c340ef826603bc003807b0abe08fa077c205026603bc0e484fd1c36209c61f4205800e01ec00f8135026603bc0e4c4ab1cbe23e46a140ef80f6001c3488133003e03f47308e1b187e03bc72f40fd8abe08b4159811701fa092a099c1c9000e065c369813300f60724003890d07960dd410286eb1a9a1dbc59e420580f6001c348820482671604003801f00f604cc0e4819706ea23e410286db1a9e0a544508d28840b001c00f807b0266072448683750646088412089d911160cba0e4c0070392397c72c84f50b6e39720e4c133039209ec6a141c9800e01ec0998691040a397c0e4820b110a0acc0f5826500f6001c65e8bb30f1e3ec2102c07b000e1a4400f83230442020a0e4c0070266386c72c812d09ea07243bc832e839314e43bc85908267007c003807b0b8e04c408c820b0592398472f89271a8504660cf855f022e)) (q (ReplayFast.packedGroup 6 0x32ec0378b31024e36ac09e8e530d2235040c5845d034b2ec40608fd109921b7a0c5c0551c9104f602a80ef1c9211743ba87cf0a5a3932093c02500aa03bc5988cbb00de157c08b848b040a082c0f580ab1a8103b6077802500aa38ac0238e19009b0094370806e808f03bc0128055197601bc02a80ef1caa142c729860f0abe2cc436e8d41008e082c44281e903d6099402e833910d1011e02a86a7015616341f3856907363942012c06f01da013401280471cae049c6d78e6b0af203b2093c0471cae39ac0938e1d009a01bc09e8c4106f6064c7dd820b0e32062a09ec06f009a010c14a80ed008e32fc72b856f1a8a0a5459a80870279062e3e68e68827b207c21383e706da17cc0364127809a03b403785070ee2011c03780ed009a39ac72b813d18820dec3148e690c1e14ec02485231cc5011e03780ed009a0094023890b01da20941dd40d5989206a4621404d831601bc026855d034a01bc06a818b009a072c70a8c391c5a049c7dd86970105072e037818b01aa01342ae86d5186e386c70f837b1051035607680d500de01340c5855d0a060e041a5881f04a61f142de81c98b32093206ac0ed09fe03b409f818b00de01342ae80d5034b38bc36a8e1c81ab03b427f804d01da062c037855d07020354041834b0f56131c40f84270f8a133c3118263014a1f64190838d0c02099412e418b80de01342ae80ed0a0e143420c818b033b141c1a58ff5103e109c32c84b90c4e273a0c5c06f009a03b4283850d027d01c61f980710d723eaa09fc3810696207c175843b0cb104f62838419033e0e04243881f0f8a109c21d8a72808f013409f80ed008e062c33b813c831703b409f804d008e03b4134804c827b312c730837b032614f40948543027a3eca023c19d0cee011a021c4ed09de010a023c06f03160a546a187cb1cbe140c2ac90110702045c7da8797103e1f1402382b6833b1a24115418b852a08ec0788ad909e202d41628282827f03b409f8e270cee386a09fc04d00de0a540768101027e176c0c54199833a12ba0c5c04d00de03b40808268827f312c59f8bbf1cc204b61bd8784809b013409680ed1cae1a2431e412d809a38bc0968c41031e03b45da869d166904b6037804d1c5e39ac65f80ed025a38740c586d509de15641c08e690e3220341b681f91a8904b659a85070cda18a40da83811a8a39a41b680870e32060c3748a7f14ae082c2068034809b0134096813f033201bc076823f0392115c0d286d48393115c52f8c36827f38b4096870e809b03b40268147027d06962778694828f1e1c041413f809a04b4716813f1c36132c041413f8492389a026c0ed025a013409f8e391c2a115c0a38d3d0f9609ec71b41479c72115c0a3815b82b6004a09fc04d01da04b409f806f034a140c2ac87410f7d069633b8e270f6e39f209fc04d027e19dc076414789b21344292413f809a03b4037812d1c4e353c0c586d502b213bc13287d70d290136716806f025a013409f8559034904fe70d818b0f6e1a32026c0ed025a01bc0268415027d013672f812d009a04fe69d818b173a244c6a3404d825a3984307806f009a0db43f78e1a825b03b4096813f028e066671c87911871051e0378629028e31243c88e7c828f01bc0a3850703320fcc11f8227012a099410581e114fe24f44e3419998361e446a7413f825a04fc0768735010504fe096806f01da19b43148507027e06d41b681990e8239f20ccc963033106d628382d1002a223a0ccc3f319922cfc353820b076e12b41e88198827f01bc33686771a9d04b609f80ed0d1204b20a3c507045a121c4e3856d127a078209fc0ed00de04fc3148e611c5a397c041890b028b09e4434413f9cc232f428386291cbe19b46a183f3012a0edc10583d1095a154c72e40ed80de03b4066805f00de03b40a28e19027e38aa0a2c05f1c9203b47258cbb00de0514715851d052e0e4c341872f1b56350461e845904722ec20a2c06f01da017c724862900e903b602f8e4b1caa042402f80ec81e7017c7258e5500de392422b80f314be30f2079ce4b1caa392422b80f31c56171c729860f020208740a280610d3610740f28962828b04c46a04101833e072427888c681e7115c65d80f31b5609e47e88bb081e719b43148d411f56394a042c4d3020101be02f808500aa38ec037855b01e638647248145187a064c7dd902d042a3504729840f09fa17fa0a2c08500aa017c03780f31c3238ec2ad81451c56147423c86631ca50516042805500be01bc0798e191c76062c3cd86cd1a8236ac1de89be81e702140378a79010a015402f806f1c9a38ac72481a91ca60bcc042805500be38ac0bd8387010a015402f806f1c9a39245d88367166232ec2ad810d14ba350404389130ce21d3c29b84950eca03cc36b8756812725fc72640858126021461d8e3f00de051471e812714be0dec6d484490536278c0c18220828b30ec5978e29031e38f41bd86cb175d021604285ad028a024c042806f011613fc61f8e1b09ce1eb472f4145828a16b4042414581260214136834b13fe0db4096cc3f166638b433f8bb281270214096814500de38f40498e3e828b01bc042812d028a02b4049c51d09fe1ed42b287870aaa024c0e58300828b02b465e851d0f6a207c2988e5c825b021409681451c7e06d46d44145825a02140568145028e) (ReplayFast.packedGroup 6 0x4407980e91d8633547558175002203a4069862901e6335475581f10232355c5a3805d07960f44179881d1d7d03a600880d301e618a428280e919fa16a467240e98c521414074813b030604f406c81a4827b04ec0c180d917e103a6314820b01d204f40af41a58b522f6209ec629201a13e477b813d2055057e5658efa81d33cac8068eee81a700440698e4b1e623ae4074808303ca2f9a074c01101a6392c7988eb901f23bc43368f311d7203e477880e90452087c27c80711e5d03a628084ad0aa603a207cc27502ae05ac5f340d3802203e47158eb702be0694041821d1d86115c7608cd51d7a183c27c8ebf0aa62f340608fd104ca27440f481ff0452034c1fa87d4834b38ac33684f9034e3afa0afc01101f23b0c66a8e2b1d56057c0bac70d0105057e07c80111d563b0466a8b47008e1e546ab414589ee3ce207cc01101e603e40af81a501061f4c0f2823f045a05d40a28bee847f09e442d8158834b057c07c801101e619b40d284f9047e11cc0d38f40847f069c3fc41a589f2069c794415f81f200440798f4502be1f4c27c8f431f560ca46be415f8cda13e40d38f4281f3004407c815f19ee33ec6728cf10c1e09d422b85d482bf03e400880f302be020c0f289ef17b1057e00880f301f218c47778ef908ae011c7d58d6681f3004467e80f31df63d145f88b6d02d61e542fe8d7d008e37ba008c01101f218a42828065034a057c7178cd91db21c34757415f834a004407c850500ca057c003422783ca2f720afc6290a0a089c0af845d0b523e34785415f9dfa057c2fe42278c52089a0d2c01101f214140328629034a001c11f8247049a14cc66e424d8c9a1c346aa84f910b23ad2123ccd70e1a3ab211fcecf1dce0dd427c88391dd621646b241a5802203e4003850500ca069411f89ef0c52193413c8fc106ea0b9c6b7423f8c5207944f78bda834b18a40d2862913de05a478e41a593de3c1a07cc0f9034a08ae25a8e2e834b004407c8083000e0694039422793de3c3a0d2c1a50a6607860f28c00834b3dc47bb837511f20cbc1ac832b1b220f9c1af833d0a5e0c847eb8c070e4a05ac2fe8f0e80e73d3c039815f82d62fca07cc01101f2020c0af80e502d23b920afcecd1d9e1f4408340f98022057c0d281e10106039407c8b8d0fce13e458d8329171d03e622c8fc10c9a0eec1ba832501f236720f0c10703c23d8c0f28bfa83c31f4468481e10d1e082c7b085530a0212b20f0c3ef16ee3424347875d06523d820d2c1a5010627bc07281691e35069608389ef0e9a3f34782415f8022242c7e6877c80e3072c0d2401180e2001c008862903c2336475781f109f23b54802815e83c3004408c862900e2001c0f083f1045613e476586a5051907866ac8d650372357a008c071002219b420e81e11d8a3b5c76988d51ab507860f0822b03c20fc47648ecd1d9e335c5a4860f012a021c1058501012e04ec256876b0346091a008c071008e089c76b8ed31db23abc0088d5a844f07841f88227045724d43f38ee6844f3b247668ecf0cc23ab20f0cd591ac626446af41df994a2b2c6b941dd834e368a081c4f717e903fe27b8d8080e3040c038800703ba03fc314850503be18a428287e903c216a4785837509f2072c179862910d60d741978f0d08920f9c0af859710e6013a0f0cd131e1e2e040f884f900ba04f47ba41df83be36420d3c1cb011103fe0d381cb011203fc1ba81e0834f069c03781830c6a17c20efc5a91ad5069e7bb8d131b222e040d38c0683bb3d3c67f8b6f1afe07747a686290c623bf20eecbf3034f021c06c81a711f1040e08c804781e2001402382be80e3001c0ee81cb0cda01c4314808902061f9c7cd84571f0e34843478f84820717a44c8810280e319b431481cb011201c4105901503060972038c22700e2060c11c83f101b208ac5fd40718a02405435480a103be0fc4038422b812a2fda038c0710ec107760ee8007023209340c18501047e082c0af822b0b52036427c8c1284bb0364216424d82324054105823e849313dc11d423f8a0208fc12484571f3616a47c68d6e849340346b48ce70b2a2d6211fc22709ee08ec78e87e71ae508ee0eb81f11a35089e5bb8d890b2a34220eec06f000e07740c18501045616a4113423981b22e82113c22701b230544c88c10845703645ed8be10fce2e7a113c0d917f907760e5852f01e2089c04d851b00f101be0e58501202a1aa4113806f0142172c0ee84e4844f03c40028047009d088627b8f6a842b04f477141759aee3cfc79e87c71bd105be0b781751da107e627b8df71e1227bc76841e582d601ca044c5010c5228c40f2808881e703cc72741e58452087c0d241e18a7e13e447c8f72839714042d841a5814213720c5c4450a2d04f61e5828c824f0f8419040f589f213dc6ca40ef89c216ec1a982ea81db03d40198570816f136c2e58051007101be351803c809f02f418b80b6809b0a7c1fd4047887a11bc2688012800b133c26c8417000900960378025008e013c012805501de03b470c804d1c5503b6012805501de011c03783891b5632ec59880ed1a82049c22481a4824f20d433a88ba81db009436e806e808f03bc01280551caa049c61e80471b5615ec09e4047804a01540778127187a011c70c80ed00de157c16c413d80aa03bc724412781da009402a80ef1caa)))) (q (q (q (ReplayFast.packedGroup 6 0x20c07183870bfa1cb2080c09b0022040408c81bf0295046608c80df0fd2072c17985b90046014c3c182c50176177c036414d804a393a080c09b0022040403a872d013614041c3813d914e01c209bc1f10d562b2a03ac0751c5504061da8e4881f313dc76e409b800e026c07c81010106083c400413189ee3e3476d410189f213dc76e804f02320f2c5528d5c81f3026c003880109ee3b6c4c88ede8137001c04d80ed01f2046408083f1154a3e4c1e5804f0c49040627b8ba3194203d40b581f1051a048418e865681f313e427b8f53051a04641e58aa51b01026e00380ed000e03e40c181010416072c00885010272053402984c3089211ac04d81311f3608e2080c0070202076c13281318022130c2248f9b1f9a13dc6cb8f7b06ea180a080c00701f21bdc0bd81a303060fbc7e6844908a2107406c81010dc620aa080c501025e08f412b8519038a145207cc50100e103ce07b831481a7009473240d1804a39da05bc1451ca902b627b8d98814313dc770409989ee302204bc4f71819025675780f71d8902160cf86490612295c042889880ff02b471f4073800e392a038c07101e200f2038c13b0ae20ba401e406f82761aa405084e480db013c3038596807b00f401a8309026d013e3f481cb05e61c9c011401180de0044034804f00da0e84360821708de123c24685ec80db0044034804f0a0e01fc036806f802201a4119804e80db0a1c2b740698a0204c4080819f10963f543548229038201a2027c01100de013c280844300e20942027c01100e6013c036809519ee328c657864d1a05025604b806f012a141403840979dea35bc780864d1bb5025604a8f3d0fa609fa04ac1751c1a367c3268f5c80e70044027806f00e6019404a85a304a201c46798d130a6633fa04ac011009e01cc03285f700de01b416e807119ee34843e88d1e80e3212c1058aca80df001c079406d804a0044027806f010601b40388073833e13b439782bd05420bec17e82df202e0c62038c84b041613dc0b4877f1de501be012806d00de1414425820b09ee08ec78b406f89ee3e044c88f3880db020c026806d09ee3c9421a8d8080db01342fb808309ee3d5423d8efe809f0044027819f0396085c25b80b708dd013e008819f00dd013627b8f5680230044283804f009a18a425f806d197e344c66c8d0d1a2233fc0388083043a0262038c66d09f2069c687406d8022141c0268629097e013c0388e2f1db23b4c76b8ec50c1e01b4041821d08ba01cc6ad8b4b012e021c3b640738a0e121c11686410336070c226406d8cda3b143148d5b0a0e06d40368b4a80e30044026804f00e23dc4732807303c2020a039cf490c5219b46c68507036a2dec036c36d010e01b41ae407180220134027802500e2020c10e85070c5212fc039809503ca301404cc45d04f2183c450815906da14dc0c189ff11ee143c3744095812a36446038b8102d6030427c86df1eea07ac2a9873d02ad02562838487045a19040cd81c30f4d01ae043806a80e301c43368629036a0db404a80d1180a05ac1ae80990b9a055a068c60f013319b431481b506da072c044840b0a8614ea04ac66d09f2069c7ba40718cda141c3148bf309f23d2c06c8553030612b43548070809b013c04c80250886013c04c8025096a00940268011009e020c04a80f7044e3c3a04acf4f1dfa09e47cb404d809e08ac0278011012a03dc0268e3f08220a2a04ac04f012a02662d18e64812b013c0128f4f1dfa09d44b78bf2809f004402780950106141c06980990e6a18a47668ecf09f23b2c2a984ad045a1f1c6ac40998106141c35d86290132116c0f280d117423eac5fd40d1890e060c47940998c523d8c0688d8907e60262068c507090e08b4320819b0386032e27c8f60812b0044027862901a6141c33680cb01a2338466e8ce319360fcc04a820b09f212b42a98cde81a319b4314850701a21d046528d2707e6220c0da40d18cda18a46838d031a12327c1f98b9b01b2060c37980948197013c00880d30196176c06880cb0cda18a407c84f9034e2e4207cc507010e167c036c44900d9034633684f903b9032e06886290cda141c0da8383019603e423784d906961962065c62909f2032c5b940f98a0e021c036c34b103e19641f38abd00da1c5419040d18cda18a428384f91b0a032e2a984ad043e01c6114807081332ff45bb80d90e021d72027c0d30022013c04c808301a21d342cf80ca81a30344076c9ef01050266027821d0022034c1038083013203b43c38eac81db1d3428384bf0f0e3c047828f070c1e09e445f40998a0e12fc10380830b5a27bc7648ecd01323b3a027c0110a0e013c0768ce70e8233ba076c04f002203b466b85db19c503b60278011009a034c07684110cee13e469240ed9a121ec45cd404f809e004402680d301a3034420886770bb90346208880a809f004402680d3009e032c33b84f908223c82065c4f908223c0a027c011009a034c318850707021b041a4803b03e21fa4027842703960bcc1b6802306ba03442248faf0175013e2b98bfc809b00441a580110a0e27fc1c1804d0cb2136455e846f064203b424e404d93fe0ae4283838101e219040268563060a100c027872901960c82074c4f71a35034e00880251cee141c3a08e5a80230044069862901d2392c7988eb901f23bc2074c0d30c52) (ReplayFast.packedGroup 6 0x39e01e8083005e27bc27c8ecb0fea3b5206cc8090187030c43140d586fa063c30c83071072150417a8030817313dc5c240ad9e92029c7b840918a3a08d2040c4f71a2d00be0488721012224dc280808104ee076c10580910276060c01740a786ee2282017c03d086207bc0f684f71a2a0df429e8541005e184c07340918122020204ac4f718590246386850100c9020604880e9012200f404a8c35192a31fc1ba867906560d741af833d06420f2c0404095812200f428081f100ca13dc0eb81d9041604ec0c18f5706ee22b4327409181221c8428081f10a3a076413280948127199403a409181061404048851d012613e435a90211a1d024e048851d03e213e435a81d703b2082c09d818320423d2c3768f6c812300f4280809304ca147404a84f90121025609b816702c5024e0ec8fa503e21404048c51d15561ecc68e83071a4501d64318f5a807b01d401e814c80eb00f409885ad00e9023e22480410d9600ac1aa80db003601ee05f80b880eb038c01ec07505ca01d4153807b00ea00f427b8f3919ea13e427b8b651e4a1c347cb808304ca023c799879d14bd023e79d812d17d9022e13a808593ce055a03dc07b00ea13dc7928f2d0f223cca03dc075007a051203ac07b00ea0154128407b8696207c21383e709722a2c43c4075903e109c25c83e70a0e01541c583470b5a0f2c1db8314807b01d401e8e3b00aa096203ac03d05ca015401e84bd084e0db42c5806d9e1219c45ee403d807a01b403a8c3d1c9e024c724407580da0a9c036803d00df13dc5f484f7061e3cca036c03d00da01bc61f806708220352037c5ad0f4101b601e805502a201b418d807f1e92054418d8055061e2fca036c03d00da01bc0128e5b1cda090c5dc406f804a2ce2036c58b0f3e213418784d480cf141c02a881f084e0e74418403d807a019c0128e3280cf022c0a6405d804a330a01ec03d0e5a015404a805389ee162c763403d8116140428e82f8806b147406f854f00cd002e008800b00f6017401a88d705b9002e005805f002200cc01a805d021a141427b8d6d00da067c425820b00a6036c01e406d83ea3aca02ec0351dfe13dc02f405399d601ac5ae400b802200cc01a800b011e07d427c806f1e31002e01a808f002200cc0868d6917b62d64673808709f203647818183001620bc1cd4035806600d403d80530106017403680110a0a1ad446b8cdd1db63ea45ea406d8066141400880350d6a0174400807a80bb014c04189ef00f5014e01a807b002226fc1ef84f909ee189446b8f52806b00cc01a805f00a60044086850500da0db41ba805d033e3f5401c81d114ae0eb4048862480bb357c5a78cdd03e2017427c821480db0044375803280a70b2400884f90dd60dd40378f84806b017c0198011006a018402985050fd2015403a819f1faa021401e81b109f213dc7a9806d042d01d627c8ecb00df0f7c0274053806600440a885050aae1aba01ac05f006600d42fb80fe806b004401a810d032900d6008810d10d602b2019c033052200d4008805500a601bc7558ef9014e00ca037c01100a600d402f84f7035a03242248f8d1e21014e0378033006a01d40298011013701543964053806a00cc037807500a603b203ac01100aa01d2040c1f11f7101be019806f00a6020c00f84f713de3b6a037c0350022235c0194053802201544a189bf013610dc20f84b9002900ce019801100aa014c71d805505c9014e029806f006a023c01984f705aa3c42037c053011e00cc01a8011010213dc78884f906ea072c280835d065e11241f3806f0792060c2a887191e3d02060478033006a13dc13383751e21014e04787e1006702040cf80330a024054105805301061dfc12440818022147c01985010102164c28080110a3e00cc2798551023d04be1ba8718823f047c019827509ee13e44b78c0a823f13e427b8f7e8067004402a8032821303c405a409b937e11b408f4035806a13e47f84035806a3974039c4f71ea500d603984bd006a0a4400884f71d8e0f7c4df8bf50802020a039c01100e301540844053833e01c201ac50100221544279851f002201540e781808067023c0a64023804a39b2008c0730046026c01980f700221064128403380460c5404d402380e600440118419013610440d64011802201cc283838103960d2c40f84270f8a00cc44888430619008e0398507070200441ea809b006a1b041a4803b0fd2072c20882f30046014c032878713de202a029c46500a61ce201ac07303a600ce283838103960d2c21387c5027e224428b8261006a04bc01984028263009472140e3804a396a04dc073084e00941b68e6d1cb619c45dc40358a0e0e043748a5714fe207c44a8599006a01c4169407380220a44071809b00e600440e588430fb5038e071809b002204640e58843037d038e04d86290232038c098813d89f212ea098c4f707de13e43128f931ea5038e04d80e30021046602f814c81c7072c4214007800e053204dc09b00e61f6c071809b00e607e408c801082032494494860881c7026c03984b503f205bc280813c8137026c07181ad0136038c36c810101060b9422c81310fd60b741ba883915d2055427b8d6d030606f478a41018136004436c81011d563bcc0d481191df1040604d80e300221b6427b8f110232264478a40e3800e38ea04dc09b0202)) (q (ReplayFast.packedGroup 6 0x122c08289f5042202ea035c02d007a006402a802f01ae2b2404180dd0b020fac02a806d1e7e015406e854504ca0acc1058cf700d62d9a036c37b1022183c02a8144807b00b402a802f00320e24564806d00de00f403e8730807b015401e8d7a80df0064016802f00aa0e24564806d00de00f46bb406f805e00b400c8389159201b42c08a7900e60a3c037407380aa00f46ab406d8712020c147805500da01cc03d822f0566099430c831080f7015479e806f8c0a01ba039c05500e608bc2908481168e0f9c12f8cd480e7015453c8ec080db0a3c02a85810c0a01b4188806f831e297c0ac844904ca22ec15785eb0aea0a12036ca79013500f6116824a806b01542858ec0805f00b402a83b4805b00bc01a801900da00b463c86291906321c46a8090805b00b43148018805b0064016806f007a3dbc03d8f4906ee23e201ec03d061e301201ec03d031e006427c8073065235fc0978d9080e73dd47fd8f4a807b00f4041875309463d32037ced31dae0df447c8072805b0a8c00c85670fca01bc3338083005a3b4c7688ec506fa080a037c09500de3d247b281a91edd025676987531dad024660e84f90652321203dcd8d09f20ca47b640739ab60ca4226406f86fa23e42eb406d805e00d4151832301ae0064036862900de01cc3f2806780860a540334073852a06841918061083a13dc7b28f690f921c44308406f810601b400c803d09ee1f6c1948d8a807b00f47a487531e9900f61bb80a711f23dda017c073007a00d400c802f00f6324c63e83751072308c27c8329192d00be00c806f0a0213dc01785350a1a20e460f408f89ee1c441974073803218a401a80190a0201cc03d8c9318fa1f9c1ba8c231f8208b4041901502720a540cc407b803213dc7aa8377107213dc09e83291b2d01ce01a80190a021dc4039802f89ee1f0c0178c7a80e700d4037c4f70e222ba2033c22d0272066409d4035806a019c153406d80321574070403d803208bc2ac849705e6405423881ab05de0b8401e8f8a806b019c14e8067006a13dc7998f390f223c92033c0190832010600c84270696207c03384b91516049c194841a807b05040f14035803215747fa851d006a01bc75b8ebb1d7a0dec3388bcc806b0064280850d0aba10640ce402d8b461ac43998f46803709cc0c44019807a017c00c8475007a00b400d826f007a00b41bb801b003200d406f80410a3a01b407d84f710b235b2020c03d003200b41bb801b006a037c1288505003200f419184f7107235b40e68237037a20747eb8a6305da06aa01ac25109ee3c441838f14805b006425e401b835a006627b801b003201cc01e802d0063065c645402d80360064039803d005a00be27b8c81191626443f38c8f10b2307a016c01b00e6006427b854f007a32046458f930fce26441f38c1f0bca323a00dc7a1003301cc01e801904de006a015c3770681006e0398019005e00f427b855117ea032422483df137e0e6c1f3802d065a1d1419e8b7104ca0c84020835f003602fc05a80db14d2216c015402d90c63d7200cc073005e00f40168031006a13dc1bb809f06b20d7404289f90cca112423e826504ea10941ca84a108be1a4c310863902020da40b580410c2a006406d807a806b00d4042826506ee0d7433283b308ae112406a8d2103e2183201ac76706ee035427b88390cca0f9c2a78d930bca3dea018c03d005a0c5406a879e805b13dc01e802f005a00c41bb8b4d19b62f4c0f8879880632004016c03d00e600bc018803506ee27e41ae833d08920ddc1ac835f09ee0c841f1817701b6023c0164035862a00c601e8073005e02441bb835906be0d7422b84490cca0fbc4fc833d10720c8401a83e30a0205dc06d8031030604ec1058acb03be21646934091807a01cc04884f7012a1c4442c88391b01025627b8f55060e3d42039c7c3005e01cc01e878909ee13e468b837703e20d74332844907ce07641e1826507961832039c0730f85023e5ff804116f101ce27c808f007a00bc191807306ee0d641ae835f089213dc4fc80850cca0cf4212826504ea128419080bb017a0ab41668a1f01b6185c0168031021e054c244883e811f13e4017803d011e13dc04a8f53019e3dfa047c0b909ee164c7a98c0b13c60a6c1bb835d0306023a05ccb7316fa2d4433287f307de2e3a04acf4b18063d9c1bb8670809313e405c402f810600bc01e804901ce0124017803d012a0c8c0618aa11e021e741ae4095807a025401780d91e021fd478540d9831e1b1c77f87f51e110256041802f007a025406c80e798c6039c632819718d1039e0b48c6881b300bc3894095805e00f406c80e71d5a02543fa8eae81cf039c0618f01014e03b2073c0e7014e02443fa8f0e81cf0c8c5508efd15d23c143f98859107235a206cc02f0ff6036401780e70de903b653c8f1c81cf00f427c8f03014e235c79040d9805e0a2c01e802f01b2039c076803d1e02029c3f98f1c81db03b4782874719d903b63b3882c81cf1fd478140d982d21dda04ac0c31d6501260d6802f80920254024802f13de1c6a024c02f007a020c073804913de0362024c03d005e020c07389ef0106200402487f51da5012600485610ea2218c0b48a5f009210941ca8a7108aa113c3058cd90c7e07c41e98fb117a1039e01e8083005e039c4f784f91d96029c77588d71dc5) (ReplayFast.packedGroup 6 0x2e32059c11905ca02cc0a187ec816704644618c9d084235ea04eca9905820bfa04dc0890aa20f7c02a83dd01920f14258841f09c210e441b4089806a17142db407985860aec17f4077806a171440d80c880030f7c05b81ff140600d42e285510002136421d838f0aed0006044809b016e07f41ef88bb0892280c2588055083e027400082b300f2099406d80b3015e020a000c0b707be280c044809b117612c402a841f006a17140ff888707ce082c0638077016a192c19e80010b5e015408c832d09ee163c79b40b787be22ec2a8857d05820aba044c3df1176280c01a85c500aa18a400381cb06520224252409b84a616e400040358aa20f7c02a80b70136037406483c50962013c01984a5083e0f7401a404f809e001a06ec09b07be111c19480328137026c07e809b016e015474780c908923e3475340b781360f7c4df8055016e0374041800701fa09bc08d40b787be154406483c508c20cfc05b411b9d1a2f146658fa91c3102de1ef832108c20dac0648361007226fc23385c3088e02dc1af844906b603f205bc0330336210a04dc055013602da089c2b3022e09947e88082816f015405b80d10aa20f7c1e383c507ce0cb419e83211f7a13842a883df078e16dc02a83c507ce0cb4197833d0642192c24a806d09ee1d62087c4f901ed043627a810082171adc746410580aa162c74b41019d4213dc71140ff8c5a05b415240fd84aa386a07dc07d01ef017c70c40ef872e2e52076c031005d039e0358055191631bc0cb8c7a8003157c1ef839b01920d442bb8001077d0386364844109c5037e38b802e81bb001c05f80dd18ae315402a8c4d032e313a06ec0bf09ea314a05fc063005d008e05f8e808033026c031802300c6147427a87b5003103660e980a281af034427b834b01ae13fc02a888d1ed5035e02680d08187102c3e2854b06160f0205fce2b00c63b0a05dcf3900c6393203ec0bb00fa141400886b500aa002c0df85b7002101f623f80bb00fa140c27380bf090a197c0f980c30e1219dc6688ea90e86354a061cb4309ea2d1205fc05501ee3a4203ec07d04a902f627c84f71d4101f605d849b00f902e66a888391d2d01f605c807d017613e427b8e8d1aa23a843f385b71d2d01f605c80bb09f213dc03e8ea11d1a3a9403a83751d2e033c2998c530106149c19740bb806611fc01980bb0b5a095205dc0330d1613dc0198e8d09ee00cc74f84f700663a4c01980bb09ee264474b40bb806613dc27c81971d4102e627b8e9e8147028c05c802f00c6007c4998f010cee3c7205cc01f00aa2f74017801f00aa1c1478540a3814600bc00f84f900c6054405c8705103e0f9c05d8f5910463e1205cc06302a202e405dc4ff093102e64998c0e8147007c01784f900aa028c0a1811b1f7e2dea051c5e700aa30047b685530145007e05c801f09ee0e1200fc0b902a2007c71d40b9823202ec49984f70c4a2e0c2a980b8817724cc04c40b98286028a053c0e51f11024622b8090814725bc359812a810f050c043856b04a5027e0518fec80db12c401d841f00da0cd204dc0630231000e223840f04d6090400180f113b10256224831e81270afc26c80128123116c0834075881e01d2047c2130d4d01d62a88075079101fe02a8d7480fb13f4077407b89da063203ac54d02f101ce02a865880930124321406f80aa01fa036c4e1021501ae3e186a08003136c000406780223872005c00b000d00ce019800680230044003402f808200bc0694061804a3882017c05f029a00942c58e5a803300947394007805a0064030802f0832001a030c02d0083015408c403d9a8a01546a0402f805a017c020814c805b00bc0168031807a1e8427b80310f8500f602a82a6806b1384089883a805f006401686dd005a006401a802f007a0df443183e714060c4c22484f906ba0f7c6c2403d9b0613e41378d9a806b0064016802f00ce00d403083e7045e0acc13286190079019e01a802f005a006403383e707ee0c4c224806b0c9e3d6a035c18f14be1b1c7aa4067811e00ba01ec4f70cca3d4201ac03d0069018611782b3062605f4454403d8032142c0164035805e0064016803d00ce00d4766826f056900d6030855f052a045c2458105006a0f9c18984690d3e19ea01ac03500e9019e016805501ae00f401780191592020c0338ee51d9a235c2bd8eec80cf29e404983e714060c4c22483eb01ba19ac13282af0bea019c0538f5b06fa20442e4880e80cf3d8c52f8f86806b157c08b80350c9d00f627b802f0e2223e201ac449062629a416d402f805a006401a802f0a16015436e8d7a805f00d400c802d00aa00bc36e8d76805f00d401e802f003200b403386dd00aa35f424f8d5680cf00b400c806b00ce01b2035c02f005a020c1bd803d003216041f5803500aa035c07e8d7d0c1e117447084a509f20e6c6bc4035803200b402a806b006a142c79e4035805e00b400c803d00d601bc0398083094600d2039c05500e63cfc1ed8ebc80e701541bd86c50af63b0a037c55f00aa01bc08b848b041608bc0f58b6b015633ea037c055010601bc09a8f3c80df01542bd81351e8901ae030802f005a015400c806b00da01bc75e805519ee01545b3807304160acc132896f17d501ce02a80ab0d4e07ec1f3839b1e7501be251805514be112427c80c91d7d01b62af8295022e))) (q (q (ReplayFast.packedGroup 6 0xa74725400b8002028c0058b4b0002002c5ad8001005a03345bd800117022d8c5bf83750a6623e40418047162900b60008b6e8017002c015c78b1665002e005802b005a00c44958b2f00c62d7a018c0cd07de017c411834e805b1fb4598402b814600ac0318b2c8057028c5a38b5512562d2200fcf05019a3d8a005c0eb1679001e00080108007109c418881e8003001c00182b3110a11dc000808d007e017c00180d90056164a001c001011a002c00f808d00063a2a00fc08d000600ac02a80a30dfa007a003c08d000600ac02f802d000e028c37e402d811a017c0158001000e03642c94007811a017c00080bd011a002c000850b043e001c0e582290dba157c28080e11fea00b439d803100a2192401583890a3d00c61a8851311220ebc01c402d8316015c28c4027805a037a001c03b00be009c02f8003005600042c940038066017c04580630062000c41089331f0d00ce076805f00660004015834d0b2500ce02f803b004d00c60e9803100160232018c031007a015401940318062084c020803d00aa40340248909098a32ea024c0550092018c0008e50809301540008f42808300f402a802b1c5613e40008ebe807b00f40008048807b000401880b507ae017a01dc1d3001500c6015803b006200040fb403b808200ec01e8001106500f603184f9000218c46d1403b83a600ec00583b1007901060e9803b00160ec4020803d804e00f2020cc9900c6022c652403b80aa01fc00084f51af100c6015805500be38aa015c001018e00c401580ed008201e42af80b7008602340318071040a020c0628b8b1f0a303c0a1845d11e2044a015c0710062157c015808c806300ec021809d00e202340368377006202dc23c86eb009e348a036c0c901d900c602084f70192039c01880b70156010c020806300da364c03a8f7880db02dc021804113d6050c0008b84806313c4064808d00e200c406d8c6700da3c42018c0c9016e00c406d80011ef9036e27b804080630104018804100861eb400086248193032427880b7011a0104038800109ee03147bc40c9818e0274021804100c6000c03c804f816e010c02080c908f2013a064c0431f2e08340a440c78156010400080f4816f13e4020405d80ba2da2055c08d0156155c020807100020314312408d811a0102055c043008201c402a80b7146a02ac27c80011e3e3bdc46a8f188157157c05b804100e2015427c800101563e0c0628f408157010c01b8001008213e402a821901562da4000804109f2157c03880c51715027604e8040816f07ac021804109f20474461812b0ec6082c44280011e3d027600081ac80e301c40008788811b015400081be80fb3cac30e8f5c80db297c127886280bb19cc5b5403780ba13dc01b8d0080d3243c31983e702ba1f5c1dd406789fa088c2de8684806f01e402e84430086017401b806900ce115c031807909ee01b4675807d13221f2c52f8cf51832328400a814680fb00dc35e805c80db017427b80371a3216b4034899119e9019e0338042806f00dc034c33300b900de0348037037201e4221805c806f017427b8cf50cbe00da034c04300ba019e03180e880c331dc63780ef18d9015e1d5854a8087010c003806900220154036404380ae00fc02183230139015e07e80cd0112015c04180430646018427b80f680c314cc74f405780fa01842a98067008603f414a848b1f6a07fc046884f0b560c8c07b84f71d3e015c4c88ea280fb037c07e8067019a0224067804280c3010c19180bd01ed010e0338043010603f43c3810a8087018403e810b01fa019c1c9808908ae010c34a4067807e02cc0334015852a010c00a88fd02120e0c11240b5820213d405a403f816e00fa062c3750d8502de02a810e816b13e470f40b389f213dc08080011d2d027600880fa813702fc06b4095800e04ca047c1850145022675284f71c4d020627b8bc880f3000401b404f80022e3a019c0331d1900f669d800b007900fe0008100806f00dc27c86d2806f0204662403580c60282013c0010179007e00f8e28802b015401b8015066e0cec1d683ec803b0db400e8155007e009c0c1803901bd00ce0868001806a00ec0008033009e01dc743404f809e0d7c06280c8806b013c1af839b07ce00ec2a883df006600d403c884706b603f46ac8cd7011e2d2203cc0350066013c1af803b07be111c0648449005e0d6c32d80fc806b00d413a804f0aa20f7c04a8744806700041ef8032809f00041ef80790067013c019407987360f7c190833d01920f9c01d8001006a154402a8351077e12441ee857d010607ac21880791d1239fc3af8bc280f3028c1968eaa80ef028c756406d80fa046201dc03b0112000402a803301f500ee01a85c50aa20f7c1e283e70076192c39580768077048c04d855107be0f141ff84090192022400080350b8a01541ee809d007601b427682c706a2170419082cb0afa01e41004077813615441ef83c50812015408c8001006a020c03b857d03d610c4172409d8246026c2a883df078a0ffc20480c90112000401a85c500aa0f7401d806d06a20c841d3873f131617040a781c7060a0274100857c81370224000805501660154000809b0232022401a85c50c96020c19e80b5016e086c78285331e3502de6b785331ad102d605a8143118620846c385331b3902d64108b750a66) (ReplayFast.packedGroup 6 0x2e0048003000a010c02f802301c6140c037801900290026001800b00120bc2005c01f000a00440068009004e002a014cf9704ca0082013c04300c6008c37b84f7191e033c7c040218086050c0a480b10241007e000800500860044031800d0012020c023804303220aa2008c00900210036004800d0023009473a400d801216b437b400b801200042eb8e6880130024005800100061bea005c009001600340008442801b00140218421001700040698009800200140218009001a018c0018037003e008c04184f70042004400588b7008e26446b7401f8012003427f801f001d00860018efe803f00140218063002b1d0406b401187de000c3328474801f000c25e400d800604c2004c0050012010c01281190032003c73b4009800a208402140038012003400184ff068e0f2c3408fca80070014004800d019a000c1a584ff01ae207c1f387c5087600442ac80670cbe0722008c001019a01cc00a80910775003e33b80e2801b001400680830002003c08b820b0086034c27b86ef16f1003e000804301a613c42a988c7030613e40a48b7c801b00140048001019a034c0068553000213e47a585791ee90036066800d001e0d2c27f881f0702030c17580670391003e00680cd0002034c1a584ff01ae109c1c08383014a0c841af8775062900360008043001a026c2bc8c78801b0004069809b001a15e47a4400d80020a042bd8b6e8013001402180cd00460024017800d0ac2154c00780110106007c0008c79190614cc644401f8002007c1be81931f76209c431854109da0a042c4861e803f00040564011805e00440008553022e082c02184f71f763d92008c001054600ba007c02f001e1e84017800f00460334008816901ca3254649893503763082008c02f010613dc64587e71322307c40a8c8e801f008c066800f06ee1fd406786651072020c1f784f71b3220547c0400f8086008c066800f020e045c10580111f763d72008c043005213dc7a887111b02064c38c88151ea9003e0218023001e10d43e884f7003e00446c0401f9eb60a045ba4011819a06ea007c023008603340e98f5d00fa0c1c6c481bb003d00360068011000a00240178023019a13e40358021001e020a010c00100d600bc27c80950ab22df43b38b8e802300140048023001a010c01780cd09f201ac0078083012a13c415888c6801f00041bb8fc10c9e11747ba400d8f1200ba004c023000a0024006805f0f120004007805f09da0044032862502d21f6a008c001001e017c278829509163ed410482c50c4a1f6c08487e701e9003e021800f118e060c0a4805e801f003c27d8789001f003c02f80830a661892007c001019a020c00780111cf6332448586511cd5004600080cd09f23dd428880a6801f032c730400d804600dc00680210046010c02f8143001e033400880828043017c01b800d0205004602f80110a660262008c09700bd003e2a9801100850036021855300be050c01080cd001a13b40078065002323c408b400f8aa6030409584f704162be40f481eb04ca048402d8fd1015205c40b984a708521744576400d80be010c0a1812b0292082c0c18af902220582004c005004600ac00080cd00be13dc5bc8b8903722e0a002c009000a0092004ce33000b0004008801700c6028427b8b4d000200d40118027006200840088017005a00240a181490256060c16b820b000a115c4b1902b104621040dc893506e60dbc1bf83e909060c9c007800d0baa173c12281b30c560112002c00100620014008801719ae01dc38687e3010618cc6ac40358002004400b802d000a13e433b80771d96208432f8ecc8067018c06b40278002004400b8027005900c627b80010022005c76d8b4d05023172002c02d00a60012013c3ef00c613dc77088231d8d001640485b3000a00040088035002d00160138001005a004400b802303a6142432e84f705ee3b7c62e87d1116e372c6ae80f1000a13e415f80f906ae1124434826504b6079a013c59309ee0004008801700c606ec66d8d5d004e2d32016c0010969009e0008011010e005a00dc0630cee035a00bc4f700863a1400b84f71d12005c00d85ad01f9007600081ae802f03f40188023016613dc02180171d0a2f2407f8ea307de0cbc1dd83550039005e27c81010aa600c401180b30cc616e404f80270e06005c118817f00f5009e05980fd0062008c27b802d0112033c013863b1aa100c627b810501f9004e0008013074a024a016c59b1aa1006e07e80b30102008c000847f003625bc27b808304ca3a7c06a8375004e0d743eb80b880470004008810b023200c4011808f00c62db43d880a280470004008802d1d7200240118a670066115c5a383bb06ba0ee40a184a906da04a4420818305c606dc0068a5b18b100ce0168eb6806300040168bcd00222f140518bb100c62fc413a8f97173100b608c84f71e4a046427b8043017600b422b8043006e046401881f109ee018c51a870d010600cc27681bf0b7e3ccc6ba8a5f02b60182019c043023200dc01881f109f20764496826502ca060c0a4805c8063046427b8ef3023200dc0008043019a074c01684f7006206fc05d8f370aa63c9479984570f96297c6ba8c6f0016011c0a18be9010604ac3598fd0806313dc02180cd024614440dd80671aea06fc3688b65067a050c53e402d8002)) (q (ReplayFast.packedGroup 4 0x2140ea8186801300040028003024a00ba003c0bf0005001600180a30001000e0038017005d000600280430016009400180010012006406880370f022ee2005c0030016008c2d684f70006002400682771f2e3402006c00b0046001401980428017001402180630002000c00487f7001600343348fc1064a13dc5c4814312be3662006c00b000a010c031804c8017002c0008009000613dc02c8d008017000c00482770002116c00280430fee178c334889b1f8207642118483023a1744057862f0251000e001813100120004001800f1f820db421383450045000600080030df600040698001000a010c00c8221000a002438680368013002c0018011035a0024008800b09ee00540028043001a008c03180030246020c7888f171dfe1f9c3c882531ada004c63340158002000c7844011800a0044006800b0106006c00a4013802600742e5804a8037010c3f18036802b13dc01180150036010c01b81f100c63e5c0eb82650416008400f8b19163a06e4589401f80d2045200dc03703e200a4585401589ee010c01b81f100c63e5c13280210e222dc44b18b8880230004002800b006e07c40ec84f704ca00845bc400d8002002c00680f30002000c00682510015003600280430016003400484850cbe0a4c0018776801b0014005801b0085) (ReplayFast.packedGroup 0 0x14000802f011600bc003809700120004002802f0006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29952 : (runProg 6 (evenMask 217) (s29952,get4 s29952 0) p29952).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1_H3_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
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
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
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
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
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
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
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
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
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
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1479 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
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
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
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
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1991 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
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
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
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
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2337 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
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
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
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
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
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
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2548 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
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
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z2946 := (m.sepC 57 (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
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
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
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
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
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
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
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
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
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
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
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
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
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
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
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
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5887 := (m.poolC false [9] [15, 63] 1 0 (by decide))
  have Z5907 := (m.poolC false [20] [15, 63] 1 0 (by decide))
  have Z5926 := (m.poolC false [40] [15, 63] 0 1 (by decide))
  have Z5938 := (m.poolC false [54] [15, 63] 0 1 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5981 := (m.poolC false [3, 20] [15] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6001 := (m.poolC false [3, 40] [15] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 40] [63] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 53] [15] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6053 := (m.poolC false [5, 20] [15] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [63] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [15] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 24] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6185 := (m.poolC false [9, 20] [15] 0 0 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [63] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 53] [15] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [15] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [15] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 20] [63] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 36] [63] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6353 := (m.poolC false [17, 20] [15] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [15] 1 0 (by decide))
  have Z6355 := (m.poolC false [17, 20] [63] 0 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6357 := (m.poolC false [17, 24] [15] 0 0 (by decide))
  have Z6359 := (m.poolC false [17, 24] [63] 0 0 (by decide))
  have Z6365 := (m.poolC false [17, 34] [15] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6367 := (m.poolC false [17, 34] [63] 0 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6373 := (m.poolC false [17, 40] [15] 0 0 (by decide))
  have Z6375 := (m.poolC false [17, 40] [63] 0 0 (by decide))
  have Z6381 := (m.poolC false [17, 53] [15] 0 0 (by decide))
  have Z6383 := (m.poolC false [17, 53] [63] 0 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6385 := (m.poolC false [17, 54] [15] 0 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [15] 1 0 (by decide))
  have Z6387 := (m.poolC false [17, 54] [63] 0 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [15] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [15] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 24] [15] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 24] [63] 0 1 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6459 := (m.poolC false [20, 34] [63] 0 0 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6467 := (m.poolC false [20, 40] [63] 0 0 (by decide))
  have Z6476 := (m.poolC false [20, 53] [63] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 54] [15] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 58] [15] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6500 := (m.poolC false [24, 34] [63] 0 1 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6514 := (m.poolC false [24, 53] [15] 1 0 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6526 := (m.poolC false [24, 58] [15] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6613 := (m.poolC false [36, 54] [15] 0 0 (by decide))
  have Z6614 := (m.poolC false [36, 54] [15] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6617 := (m.poolC false [36, 57] [15] 0 0 (by decide))
  have Z6618 := (m.poolC false [36, 57] [15] 1 0 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 60] [15] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6634 := (m.poolC false [40, 53] [15] 1 0 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6638 := (m.poolC false [40, 54] [15] 1 0 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6642 := (m.poolC false [40, 57] [15] 1 0 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6673 := (m.poolC false [53, 54] [15] 0 0 (by decide))
  have Z6674 := (m.poolC false [53, 54] [15] 1 0 (by decide))
  have Z6675 := (m.poolC false [53, 54] [63] 0 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6687 := (m.poolC false [53, 60] [63] 0 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6702 := (m.poolC false [57, 58] [15] 1 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 60] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 60] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 60] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 20, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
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
  have Z7292 := (m.poolC false [9, 58, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 20, 24] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 20, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [10, 53, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 60] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [12, 36, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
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
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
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
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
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
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 53, 60] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 54, 60] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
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
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [40, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 60] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 60] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 60] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 60] [] 0 0 (by decide))
  intro h3 h5 h9 h50 h66 h74 h98 h101 h116 h118 h119
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u5 := negOk (f:=f) (i:=5) (fun eq => h5 ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u66 := posOk (f:=f) (i:=66) ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mpr h66)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u101 := negOk (f:=f) (i:=101) (fun eq => h101 ((cell (p:=z) (x:=36) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u67 := (R u66 (R u65 Z19 65) 66)
  have u69 := (R u66 (R u65 Z20 65) 66)
  have u73 := (R u66 (R u65 Z21 65) 66)
  have u81 := (R u66 (R u65 Z22 65) 66)
  have u97 := (R u66 (R u65 Z23 65) 66)
  have u2 := (R u66 Z35 66)
  have u68 := (R u98 (R u66 (R u65 Z65 65) 66) 98)
  have u70 := (R u98 (R u66 (R u65 Z68 65) 66) 98)
  have u82 := (R u98 (R u66 (R u65 Z71 65) 66) 98)
  have u32 := Z1625
  have u96 := Z1626
  have u34 := (R u98 Z1712 98)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u51 := (R u50 (R u49 Z2490 49) 50)
  have u53 := (R u50 (R u49 Z2491 49) 50)
  have u57 := (R u50 (R u49 Z2492 49) 50)
  have u33 := (R u50 (R u49 Z2493 49) 50)
  have u17 := (R u50 (R u49 Z2494 49) 50)
  have u114 := (R u50 Z2522 50)
  have u52 := (R u116 Z2628 116)
  have u129 := (R (R (R (R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5) u9 9) u17 17) u33 33)
  have u193 := (R u129 Z3317 129)
  have u194 := (R u193 Z3318 193)
  have u195 := (R u129 Z3319 129)
  have u196 := (R u195 Z3320 195)
  have u197 := (R u129 Z3321 129)
  have u198 := (R u197 Z3322 197)
  have u199 := (R u129 Z3323 129)
  have u200 := (R u199 Z3324 199)
  have u132 := (R Z3351 u194 194)
  have u134 := (R Z3372 u194 194)
  have u135 := (R Z3384 u196 196)
  have u138 := (R Z3412 u194 194)
  have u139 := (R Z3424 u196 196)
  have u141 := (R Z3445 u198 198)
  have u146 := (R Z3488 u194 194)
  have u147 := (R Z3500 u196 196)
  have u149 := (R Z3521 u198 198)
  have u153 := (R Z3559 u200 200)
  have u163 := (R Z3644 u196 196)
  have u165 := (R Z3665 u198 198)
  have u169 := (R Z3703 u200 200)
  have u183 := (R Z3820 u196 196)
  have u187 := (R Z3852 u196 196)
  have u189 := (R Z3869 u198 198)
  have good : Claims4 f s29952 := ⟨⟨⟨⟨⟨⟨Z158,Z5266,Z158,Z158⟩,⟨(R (R Z1354 u74 74) u82 82),Z6346,(R (R Z1354 u74 74) u82 82),(R (R Z1354 u74 74) u82 82)⟩,⟨Z2223,(R (R Z7018 u70 70) u119 119),Z2223,Z2223⟩,⟨Z3190,(R (R Z7479 u118 118) u119 119),Z3190,Z3190⟩⟩,⟨⟨(R Z563 u67 67),Z5652,(R Z563 u67 67),(R Z563 u67 67)⟩,⟨Z1497,Z6498,Z1497,Z1497⟩,⟨(R u48 Z2352 48),(R Z7153 u118 118),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3656,Z7569,Z3656,Z3656⟩⟩,⟨⟨Z773,Z5883,Z773,Z773⟩,⟨(R u96 Z1647 96),(R (R (R Z6717 u68 68) u70 70) u82 82),(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u116 (R u113 Z2605 113) 116),(R (R (R Z7267 u74 74) u101 101) u118 118),(R u116 (R u113 Z2605 113) 116),(R u116 (R u113 Z2605 113) 116)⟩,⟨Z4773,(R (R Z7708 u101 101) u119 119),Z4773,Z4773⟩⟩,⟨⟨(R (R (R Z1147 u70 70) u82 82) u118 118),Z6142,(R (R (R Z1147 u70 70) u82 82) u118 118),(R (R (R Z1147 u70 70) u82 82) u118 118)⟩,⟨Z2010,(R Z6868 u68 68),Z2010,Z2010⟩,⟨Z2999,(R (R Z7372 u101 101) u118 118),Z2999,Z2999⟩,⟨Z5065,(R Z7848 u118 118),Z5065,Z5065⟩⟩⟩,⟨⟨⟨Z300,Z5368,Z300,Z300⟩,⟨Z1389,(R Z6373 u82 82),Z1389,Z1389⟩,⟨Z2241,(R Z7064 u119 119),Z2241,Z2241⟩,⟨Z3260,(R (R Z7497 u82 82) u119 119),Z3260,Z3260⟩⟩,⟨⟨Z621,Z5703,Z621,Z621⟩,⟨Z1515,Z6576,Z1515,Z1515⟩,⟨(R u48 Z2402 48),(R (R Z7183 u74 74) u118 118),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3764,(R Z7624 u118 118),Z3764,Z3764⟩⟩,⟨⟨(R (R (R Z904 u2 2) u17 17) u146 146),(R Z5994 u68 68),(R (R (R Z904 u2 2) u17 17) u146 146),(R (R (R Z904 u2 2) u17 17) u146 146)⟩,⟨(R (R u98 (R Z1759 u97 97) 98) u114 114),(R Z6782 u68 68),(R (R u98 (R Z1759 u97 97) 98) u114 114),(R (R u98 (R Z1759 u97 97) 98) u114 114)⟩,⟨(R u50 Z2745 50),(R (R Z7289 u74 74) u119 119),(R u50 Z2745 50),(R u50 Z2745 50)⟩,⟨Z4854,Z7731,Z4854,Z4854⟩⟩,⟨⟨Z1188,(R Z6200 u74 74),Z1188,Z1188⟩,⟨(R u112 Z2064 112),(R (R Z6924 u70 70) u101 101),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z3045,Z7395,Z3045,Z3045⟩,Z5107⟩⟩,⟨⟨⟨Z354,Z5487,Z354,Z354⟩,⟨Z1411,Z6404,Z1411,Z1411⟩,⟨(R u112 Z2280 112),(R Z7088 u82 82),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3339,(R (R Z7517 u82 82) u118 118),Z3339,Z3339⟩⟩,⟨⟨Z676,Z5785,Z676,Z676⟩,⟨(R u96 Z1549 96),(R Z6618 u101 101),(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u112 Z2436 112),(R (R (R Z7210 u74 74) u82 82) u118 118),(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3877,Z7658,Z3877,Z3877⟩⟩,⟨⟨Z991,(R (R Z6046 u70 70) u82 82),Z991,Z991⟩,⟨Z1827,(R Z6811 u68 68),Z1827,Z1827⟩,⟨(R (R (R Z2813 u51 51) u53 53) u183 183),(R Z7311 u82 82),(R (R (R Z2813 u51 51) u53 53) u183 183),(R (R (R Z2813 u51 51) u53 53) u183 183)⟩,⟨Z4921,Z7794,Z4921,Z4921⟩⟩,⟨⟨(R u96 Z1232 96),Z6258,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R Z2130 u97 97),(R Z6959 u70 70),(R Z2130 u97 97),(R Z2130 u97 97)⟩,⟨(R u116 Z3093 116),(R Z7419 u119 119),(R u116 Z3093 116),(R u116 Z3093 116)⟩,Z5147⟩⟩,⟨⟨⟨Z512,Z5563,Z512,Z512⟩,⟨(R u96 Z1457 96),Z6450,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2327,Z7119,Z2327,Z2327⟩,⟨Z3465,(R (R Z7545 u82 82) u101 101),Z3465,Z3465⟩⟩,⟨⟨Z737,Z5831,Z737,Z737⟩,⟨(R u96 Z1600 96),(R (R Z6674 u118 118) u119 119),(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u112 Z2481 112),(R Z7236 u74 74),(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z4743,(R Z7681 u118 118),Z4743,Z4743⟩⟩,⟨⟨(R (R Z1091 u69 69) u81 81),(R Z6098 u70 70),(R (R Z1091 u69 69) u81 81),(R (R Z1091 u69 69) u81 81)⟩,⟨Z1927,(R (R Z6848 u68 68) u101 101),Z1927,Z1927⟩,⟨Z2946,Z7340,Z2946,Z2946⟩,⟨Z5001,(R Z7816 u101 101),Z5001,Z5001⟩⟩,⟨⟨(R (R Z1301 u73 73) u81 81),Z6302,(R (R Z1301 u73 73) u81 81),(R (R Z1301 u73 73) u81 81)⟩,⟨(R u98 Z2176 98),(R (R Z6988 u70 70) u119 119),(R u98 Z2176 98),(R u98 Z2176 98)⟩,⟨Z3146,Z7443,Z3146,Z3146⟩,Z5214⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z162 u2 2) u3 3) u132 132),Z5286,(R (R (R Z162 u2 2) u3 3) u132 132),(R (R (R Z162 u2 2) u3 3) u132 132)⟩,⟨(R (R Z1359 u74 74) u82 82),(R Z6353 u82 82),(R (R Z1359 u74 74) u82 82),(R (R Z1359 u74 74) u82 82)⟩,⟨Z2228,(R (R (R Z7027 u70 70) u118 118) u119 119),Z2228,Z2228⟩,⟨(R Z3208 u118 118),(R Z7483 u119 119),(R Z3208 u118 118),(R Z3208 u118 118)⟩⟩,⟨⟨Z568,Z5679,Z568,Z568⟩,⟨Z1502,Z6506,Z1502,Z1502⟩,⟨(R u48 Z2362 48),Z7157,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3708,(R Z7583 u118 118),Z3708,Z3708⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),(R Z5938 u119 119),(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u96 Z1651 96),(R Z6739 u68 68),(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u116 Z2662 116),(R (R Z7271 u74 74) u101 101),(R u116 Z2662 116),(R u116 Z2662 116)⟩,⟨Z4784,(R Z7713 u118 118),Z4784,Z4784⟩⟩,⟨⟨Z1160,(R Z6154 u119 119),Z1160,Z1160⟩,⟨(R (R Z2026 u101 101) u119 119),(R (R Z6877 u68 68) u118 118),(R (R Z2026 u101 101) u119 119),(R (R Z2026 u101 101) u119 119)⟩,⟨Z3018,(R Z7376 u101 101),Z3018,Z3018⟩,⟨Z5069,Z7852,Z5069,Z5069⟩⟩⟩,⟨⟨⟨Z320,Z5423,Z320,Z320⟩,⟨Z1397,(R (R Z6384 u82 82) u118 118),Z1397,Z1397⟩,⟨(R u48 Z2249 48),Z7073,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨(R u48 (R u32 Z3274 32) 48),(R Z7501 u82 82),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨(R (R (R Z639 u5 5) u9 9) u141 141),Z5712,(R (R (R Z639 u5 5) u9 9) u141 141),(R (R (R Z639 u5 5) u9 9) u141 141)⟩,⟨(R u32 Z1520 32),(R Z6588 u119 119),(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u48 Z2406 48),(R Z7190 u74 74),(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3829,Z7631,Z3829,Z3829⟩⟩,⟨⟨(R (R (R (R Z959 u3 3) u17 17) u51 51) u147 147),(R Z6003 u68 68),(R (R (R (R Z959 u3 3) u17 17) u51 51) u147 147),(R (R (R (R Z959 u3 3) u17 17) u51 51) u147 147)⟩,⟨(R (R (R Z1787 u3 3) u33 33) u163 163),(R Z6792 u68 68),(R (R (R Z1787 u3 3) u33 33) u163 163),(R (R (R Z1787 u3 3) u33 33) u163 163)⟩,⟨Z2749,(R Z7293 u82 82),Z2749,Z2749⟩,⟨Z4878,(R Z7773 u101 101),Z4878,Z4878⟩⟩,⟨⟨(R Z1197 u119 119),(R (R Z6218 u74 74) u119 119),(R Z1197 u119 119),(R Z1197 u119 119)⟩,⟨(R u112 Z2071 112),(R Z6935 u70 70),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z3049,(R Z7400 u82 82),Z3049,Z3049⟩,Z5127⟩⟩,⟨⟨⟨Z378,Z5513,Z378,Z378⟩,⟨(R u32 Z1425 32),Z6416,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2295,(R Z7093 u82 82),Z2295,Z2295⟩,⟨Z3397,(R (R Z7531 u82 82) u101 101),Z3397,Z3397⟩⟩,⟨⟨Z680,Z5807,Z680,Z680⟩,⟨(R u96 Z1559 96),(R Z6628 u101 101),(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u48 Z2466 48),(R (R Z7214 u74 74) u82 82),(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3881,(R (R Z7663 u101 101) u119 119),Z3881,Z3881⟩⟩,⟨⟨(R Z1014 u52 52),(R Z6054 u70 70),(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨(R u98 Z1846 98),(R (R Z6821 u68 68) u101 101),(R u98 Z1846 98),(R u98 Z1846 98)⟩,⟨(R u116 Z2885 116),(R (R Z7316 u82 82) u119 119),(R u116 Z2885 116),(R u116 Z2885 116)⟩,⟨Z4931,(R (R Z7799 u101 101) u119 119),Z4931,Z4931⟩⟩,⟨⟨(R u96 Z1241 96),Z6268,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R (R Z2135 u73 73) u97 97),(R (R Z6966 u70 70) u118 118),(R (R Z2135 u73 73) u97 97),(R (R Z2135 u73 73) u97 97)⟩,⟨Z3109,Z7427,Z3109,Z3109⟩,Z5171⟩⟩,⟨⟨⟨Z531,Z5574,Z531,Z531⟩,⟨Z1473,Z6460,Z1473,Z1473⟩,⟨Z2334,(R Z7124 u119 119),Z2334,Z2334⟩,⟨Z3540,(R Z7550 u82 82),Z3540,Z3540⟩⟩,⟨⟨Z746,Z5849,Z746,Z746⟩,⟨(R u96 Z1604 96),(R Z6684 u118 118),(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u112 Z2485 112),(R Z7241 u74 74),(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z4750,Z7685,Z4750,Z4750⟩⟩,⟨⟨Z1100,Z6110,Z1100,Z1100⟩,⟨(R Z1950 u34 34),(R Z6853 u68 68),(R Z1950 u34 34),(R Z1950 u34 34)⟩,⟨(R u50 Z2961 50),(R Z7345 u101 101),(R u50 Z2961 50),(R u50 Z2961 50)⟩,⟨Z5042,(R Z7825 u118 118),Z5042,Z5042⟩⟩,⟨⟨(R (R Z1306 u73 73) u81 81),Z6314,(R (R Z1306 u73 73) u81 81),(R (R Z1306 u73 73) u81 81)⟩,⟨Z2191,(R (R Z7004 u70 70) u118 118),Z2191,Z2191⟩,⟨Z3153,(R Z7457 u119 119),Z3153,Z3153⟩,Z5242⟩⟩⟩,⟨⟨⟨⟨Z261,Z5291,Z261,Z261⟩,⟨Z1372,(R Z6357 u82 82),Z1372,Z1372⟩,⟨Z2232,(R (R Z7033 u70 70) u119 119),Z2232,Z2232⟩,⟨Z3223,Z7487,Z3223,Z3223⟩⟩,⟨⟨Z588,Z5684,Z588,Z588⟩,⟨Z1507,(R Z6520 u119 119),Z1507,Z1507⟩,⟨(R u112 Z2377 112),(R Z7166 u118 118),(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3733,(R Z7605 u101 101),Z3733,Z3733⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),(R Z5958 u68 68),(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u96 Z1655 96),(R Z6770 u68 68),(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u116 Z2674 116),(R Z7276 u74 74),(R u116 Z2674 116),(R u116 Z2674 116)⟩,⟨Z4798,(R (R Z7723 u118 118) u119 119),Z4798,Z4798⟩⟩,⟨⟨Z1165,Z6164,Z1165,Z1165⟩,⟨(R u48 Z2032 48),(R Z6882 u68 68),(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R (R (R Z3025 u51 51) u57 57) u187 187),Z7382,(R (R (R Z3025 u51 51) u57 57) u187 187),(R (R (R Z3025 u51 51) u57 57) u187 187)⟩,Z5077⟩⟩,⟨⟨⟨(R (R (R Z326 u3 3) u5 5) u135 135),Z5459,(R (R (R Z326 u3 3) u5 5) u135 135),(R (R (R Z326 u3 3) u5 5) u135 135)⟩,⟨Z1402,(R (R Z6388 u82 82) u119 119),Z1402,Z1402⟩,⟨(R u48 Z2259 48),Z7079,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨(R u112 (R u96 Z3300 96) 112),(R (R Z7507 u82 82) u118 118),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨Z647,Z5733,Z647,Z647⟩,⟨(R u32 Z1530 32),Z6600,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u112 Z2428 112),(R Z7199 u74 74),(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3858,(R Z7638 u118 118),Z3858,Z3858⟩⟩,⟨⟨Z971,(R Z6022 u68 68),Z971,Z971⟩,⟨Z1796,(R (R Z6797 u68 68) u82 82),Z1796,Z1796⟩,⟨Z2754,Z7300,Z2754,Z2754⟩,⟨Z4903,Z7781,Z4903,Z4903⟩⟩,⟨⟨(R u32 Z1203 32),(R Z6228 u74 74),(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z2083,(R (R Z6950 u70 70) u82 82),Z2083,Z2083⟩,⟨(R Z3073 u52 52),(R (R Z7406 u82 82) u118 118),(R Z3073 u52 52),(R Z3073 u52 52)⟩,Z5138⟩⟩,⟨⟨⟨(R (R Z405 u68 68) u70 70),Z5534,(R (R Z405 u68 68) u70 70),(R (R Z405 u68 68) u70 70)⟩,⟨(R u96 Z1440 96),Z6424,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2306,Z7100,Z2306,Z2306⟩,⟨Z3437,(R Z7536 u82 82),Z3437,Z3437⟩⟩,⟨⟨Z707,Z5823,Z707,Z707⟩,⟨(R u32 Z1574 32),(R Z6640 u119 119),(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u112 Z2473 112),(R Z7226 u74 74),(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z4733,(R Z7668 u118 118),Z4733,Z4733⟩⟩,⟨⟨Z1042,(R (R Z6070 u70 70) u101 101),Z1042,Z1042⟩,⟨(R u116 (R u98 Z1856 98) 116),(R Z6826 u68 68),(R u116 (R u98 Z1856 98) 116),(R u116 (R u98 Z1856 98) 116)⟩,⟨(R u113 Z2927 113),(R Z7327 u118 118),(R u113 Z2927 113),(R u113 Z2927 113)⟩,⟨Z4959,(R (R (R Z7808 u101 101) u118 118) u119 119),Z4959,Z4959⟩⟩,⟨⟨(R u96 Z1247 96),Z6282,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2146,(R Z6975 u70 70),Z2146,Z2146⟩,⟨(R (R (R Z3127 u53 53) u57 57) u189 189),Z7432,(R (R (R Z3127 u53 53) u57 57) u189 189),(R (R (R Z3127 u53 53) u57 57) u189 189)⟩,Z5184⟩⟩,⟨⟨⟨(R (R (R Z538 u3 3) u9 9) u139 139),Z5597,(R (R (R Z538 u3 3) u9 9) u139 139),(R (R (R Z538 u3 3) u9 9) u139 139)⟩,⟨Z1482,Z6467,Z1482,Z1482⟩,⟨(R Z2343 u101 101),(R Z7141 u119 119),(R Z2343 u101 101),(R Z2343 u101 101)⟩,⟨Z3614,(R (R Z7560 u82 82) u118 118),Z3614,Z3614⟩⟩,⟨⟨Z761,Z5857,Z761,Z761⟩,⟨(R u96 Z1608 96),(R Z6692 u119 119),(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u113 Z2515 113),(R (R Z7257 u74 74) u101 101),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z4755,Z7698,Z4755,Z4755⟩⟩,⟨⟨Z1107,Z6122,Z1107,Z1107⟩,⟨Z1980,(R (R (R Z6858 u68 68) u101 101) u118 118),Z1980,Z1980⟩,⟨Z2985,Z7351,Z2985,Z2985⟩,⟨Z5056,(R Z7829 u119 119),Z5056,Z5056⟩⟩,⟨⟨Z1315,Z6322,Z1315,Z1315⟩,⟨Z2204,(R Z7008 u70 70),Z2204,Z2204⟩,⟨Z3157,(R (R Z7463 u101 101) u118 118),Z3157,Z3157⟩,Z5258⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z268 u2 2) u5 5) u134 134),Z5304,(R (R (R Z268 u2 2) u5 5) u134 134),(R (R (R Z268 u2 2) u5 5) u134 134)⟩,⟨Z1380,(R Z6367 u82 82),Z1380,Z1380⟩,⟨Z2237,(R (R Z7048 u74 74) u118 118),Z2237,Z2237⟩,⟨Z3235,(R Z7492 u82 82),Z3235,Z3235⟩⟩,⟨⟨(R Z614 u74 74),Z5694,(R Z614 u74 74),(R Z614 u74 74)⟩,⟨Z1511,Z6532,Z1511,Z1511⟩,⟨(R u112 Z2387 112),(R (R Z7174 u74 74) u82 82),(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3760,(R Z7614 u119 119),Z3760,Z3760⟩⟩,⟨⟨Z894,(R Z5978 u68 68),Z894,Z894⟩,⟨(R u98 Z1749 98),(R (R Z6775 u68 68) u119 119),(R u98 Z1749 98),(R u98 Z1749 98)⟩,⟨(R u116 (R Z2678 u114 114) 116),(R (R Z7285 u74 74) u118 118),(R u116 (R Z2678 u114 114) 116),(R u116 (R Z2678 u114 114) 116)⟩,⟨Z4817,(R Z7727 u119 119),Z4817,Z4817⟩⟩,⟨⟨Z1177,(R Z6182 u74 74),Z1177,Z1177⟩,⟨(R u48 Z2048 48),(R (R Z6908 u70 70) u74 74),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z3035,(R Z7391 u118 118),Z3035,Z3035⟩,Z5095⟩⟩,⟨⟨⟨(R (R Z349 u67 67) u69 69),Z5480,(R (R Z349 u67 67) u69 69),(R (R Z349 u67 67) u69 69)⟩,⟨Z1407,(R Z6396 u82 82),Z1407,Z1407⟩,⟨(R u112 Z2273 112),(R Z7083 u82 82),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3331,(R Z7511 u82 82),Z3331,Z3331⟩⟩,⟨⟨(R Z668 u69 69),Z5743,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u32 Z1535 32),(R (R Z6613 u101 101) u119 119),(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u112 Z2432 112),(R (R Z7203 u74 74) u82 82),(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3863,Z7653,Z3863,Z3863⟩⟩,⟨⟨(R (R Z986 u67 67) u81 81),(R (R Z6034 u70 70) u74 74),(R (R Z986 u67 67) u81 81),(R (R Z986 u67 67) u81 81)⟩,⟨(R (R Z1815 u67 67) u97 97),(R (R (R Z6802 u68 68) u82 82) u119 119),(R (R Z1815 u67 67) u97 97),(R (R Z1815 u67 67) u97 97)⟩,⟨Z2807,Z7306,Z2807,Z2807⟩,⟨Z4910,(R Z7790 u118 118),Z4910,Z4910⟩⟩,⟨⟨(R u32 Z1216 32),Z6246,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169),(R (R (R Z6955 u70 70) u82 82) u119 119),(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169),(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169)⟩,⟨(R u116 Z3080 116),(R Z7410 u82 82),(R u116 Z3080 116),(R u116 Z3080 116)⟩,Z5143⟩⟩,⟨⟨⟨Z478,Z5559,Z478,Z478⟩,⟨(R u96 Z1450 96),Z6442,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2313,Z7109,Z2313,Z2313⟩,⟨Z3456,(R (R (R Z7541 u82 82) u101 101) u118 118),Z3456,Z3456⟩⟩,⟨⟨(R (R Z723 u70 70) u74 74),Z5827,(R (R Z723 u70 70) u74 74),(R (R Z723 u70 70) u74 74)⟩,⟨(R u32 Z1578 32),Z6648,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u112 Z2477 112),(R Z7231 u74 74),(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z4738,Z7672,Z4738,Z4738⟩⟩,⟨⟨(R (R (R (R Z1068 u5 5) u17 17) u53 53) u149 149),(R (R Z6086 u70 70) u119 119),(R (R (R (R Z1068 u5 5) u17 17) u53 53) u149 149),(R (R (R (R Z1068 u5 5) u17 17) u53 53) u149 149)⟩,⟨(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165),(R (R Z6831 u68 68) u101 101),(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165),(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165)⟩,⟨(R u113 Z2934 113),(R Z7335 u101 101),(R u113 Z2934 113),(R u113 Z2934 113)⟩,⟨Z4965,(R (R Z7812 u101 101) u119 119),Z4965,Z4965⟩⟩,⟨⟨(R (R (R (R Z1279 u9 9) u17 17) u57 57) u153 153),Z6292,(R (R (R (R Z1279 u9 9) u17 17) u57 57) u153 153),(R (R (R (R Z1279 u9 9) u17 17) u57 57) u153 153)⟩,⟨(R u98 Z2164 98),(R Z6983 u70 70),(R u98 Z2164 98),(R u98 Z2164 98)⟩,⟨Z3133,(R Z7439 u118 118),Z3133,Z3133⟩,Z5192⟩⟩,⟨⟨⟨(R (R Z559 u67 67) u73 73),Z5630,(R (R Z559 u67 67) u73 73),(R (R Z559 u67 67) u73 73)⟩,⟨Z1486,Z6484,Z1486,Z1486⟩,⟨(R Z2347 u101 101),(R Z7145 u101 101),(R Z2347 u101 101),(R Z2347 u101 101)⟩,⟨Z3618,(R Z7564 u82 82),Z3618,Z3618⟩⟩,⟨⟨Z767,Z5870,Z767,Z767⟩,⟨(R u96 Z1643 96),Z6704,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u50 (R u49 Z2531 49) 50),(R Z7262 u74 74),(R u50 (R u49 Z2531 49) 50),(R u50 (R u49 Z2531 49) 50)⟩,⟨Z4763,Z7703,Z4763,Z4763⟩⟩,⟨⟨(R (R Z1143 u82 82) u118 118),Z6134,(R (R Z1143 u82 82) u118 118),(R (R Z1143 u82 82) u118 118)⟩,⟨Z1991,(R (R Z6864 u68 68) u118 118),Z1991,Z1991⟩,⟨(R Z2994 u114 114),Z7367,(R Z2994 u114 114),(R Z2994 u114 114)⟩,⟨Z5061,(R (R Z7843 u118 118) u119 119),Z5061,Z5061⟩⟩,⟨⟨Z1324,(R Z6336 u119 119),Z1324,Z1324⟩,⟨Z2212,(R (R Z7013 u70 70) u101 101),Z2212,Z2212⟩,⟨Z3176,(R Z7470 u119 119),Z3176,Z3176⟩,Z5262⟩⟩⟩⟩,⟨⟨⟨⟨⟨Z159,Z5267,Z159,Z159⟩,⟨(R Z1355 u82 82),Z6348,(R Z1355 u82 82),(R Z1355 u82 82)⟩,⟨Z2224,(R Z7019 u70 70),Z2224,Z2224⟩,⟨Z3191,(R Z7480 u118 118),Z3191,Z3191⟩⟩,⟨⟨(R (R Z564 u67 67) u73 73),Z5657,(R (R Z564 u67 67) u73 73),(R (R Z564 u67 67) u73 73)⟩,⟨Z1498,Z6500,Z1498,Z1498⟩,⟨(R u48 Z2359 48),(R Z7154 u119 119),(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3675,Z7571,Z3675,Z3675⟩⟩,⟨⟨Z774,(R Z5887 u74 74),Z774,Z774⟩,⟨(R u96 Z1648 96),(R (R Z6724 u68 68) u70 70),(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u113 Z2615 113),(R (R (R Z7268 u74 74) u101 101) u119 119),(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z4775,(R Z7709 u101 101),Z4775,Z4775⟩⟩,⟨⟨Z1148,Z6144,Z1148,Z1148⟩,⟨Z2021,(R (R (R Z6874 u68 68) u118 118) u119 119),Z2021,Z2021⟩,⟨Z3005,(R (R Z7373 u101 101) u119 119),Z3005,Z3005⟩,⟨Z5066,(R Z7849 u119 119),Z5066,Z5066⟩⟩⟩,⟨⟨⟨Z308,Z5389,Z308,Z308⟩,⟨Z1390,(R Z6375 u82 82),Z1390,Z1390⟩,⟨(R u48 Z2243 48),Z7066,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨(R Z3261 u119 119),(R Z7498 u82 82),(R Z3261 u119 119),(R Z3261 u119 119)⟩⟩,⟨⟨Z622,Z5704,Z622,Z622⟩,⟨Z1516,(R Z6582 u118 118),Z1516,Z1516⟩,⟨(R u48 Z2403 48),(R (R Z7184 u74 74) u119 119),(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3776,(R Z7625 u118 118),Z3776,Z3776⟩⟩,⟨⟨Z936,(R (R Z5998 u68 68) u101 101),Z936,Z936⟩,⟨Z1765,(R (R Z6788 u68 68) u118 118),Z1765,Z1765⟩,⟨(R u50 Z2746 50),(R Z7290 u74 74),(R u50 Z2746 50),(R u50 Z2746 50)⟩,⟨Z4868,(R Z7769 u101 101),Z4868,Z4868⟩⟩,⟨⟨Z1191,(R (R Z6202 u74 74) u101 101),Z1191,Z1191⟩,⟨(R u112 Z2065 112),(R (R Z6927 u70 70) u118 118),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z3046,Z7396,Z3046,Z3046⟩,Z5116⟩⟩,⟨⟨⟨Z356,Z5501,Z356,Z356⟩,⟨Z1412,Z6406,Z1412,Z1412⟩,⟨(R u112 Z2281 112),(R (R Z7090 u82 82) u118 118),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3341,(R (R Z7518 u82 82) u119 119),Z3341,Z3341⟩⟩,⟨⟨Z677,Z5788,Z677,Z677⟩,⟨(R u96 Z1556 96),(R Z6622 u101 101),(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u112 Z2437 112),(R (R (R Z7211 u74 74) u82 82) u119 119),(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3878,Z7659,Z3878,Z3878⟩⟩,⟨⟨Z992,(R (R Z6048 u70 70) u82 82),Z992,Z992⟩,⟨(R (R Z1839 u34 34) u52 52),(R (R Z6813 u68 68) u118 118),(R (R Z1839 u34 34) u52 52),(R (R Z1839 u34 34) u52 52)⟩,⟨Z2840,(R (R Z7312 u82 82) u101 101),Z2840,Z2840⟩,⟨Z4922,Z7795,Z4922,Z4922⟩⟩,⟨⟨(R u96 Z1235 96),Z6260,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R (R Z2131 u73 73) u97 97),(R Z6960 u70 70),(R (R Z2131 u73 73) u97 97),(R (R Z2131 u73 73) u97 97)⟩,⟨Z3101,Z7421,Z3101,Z3101⟩,Z5152⟩⟩,⟨⟨⟨Z518,Z5564,Z518,Z518⟩,⟨(R u96 Z1458 96),Z6452,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2328,(R Z7120 u101 101),Z2328,Z2328⟩,⟨Z3467,(R (R Z7547 u82 82) u118 118),Z3467,Z3467⟩⟩,⟨⟨Z738,Z5833,Z738,Z738⟩,⟨(R u96 Z1601 96),(R (R Z6675 u118 118) u119 119),(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u112 Z2482 112),(R Z7237 u74 74),(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z4744,(R Z7682 u119 119),Z4744,Z4744⟩⟩,⟨⟨(R (R Z1093 u69 69) u81 81),(R Z6100 u70 70),(R (R Z1093 u69 69) u81 81),(R (R Z1093 u69 69) u81 81)⟩,⟨Z1928,(R Z6849 u68 68),Z1928,Z1928⟩,⟨(R u50 Z2957 50),Z7341,(R u50 Z2957 50),(R u50 Z2957 50)⟩,⟨Z5007,(R Z7817 u101 101),Z5007,Z5007⟩⟩,⟨⟨(R Z1302 u81 81),Z6304,(R Z1302 u81 81),(R Z1302 u81 81)⟩,⟨(R u98 Z2179 98),(R Z6989 u70 70),(R u98 Z2179 98),(R u98 Z2179 98)⟩,⟨Z3147,(R Z7453 u101 101),Z3147,Z3147⟩,Z5217⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u132 132),Z5287,(R (R (R Z163 u2 2) u3 3) u132 132),(R (R (R Z163 u2 2) u3 3) u132 132)⟩,⟨Z1360,(R Z6354 u82 82),Z1360,Z1360⟩,⟨Z2229,(R (R Z7028 u70 70) u118 118),Z2229,Z2229⟩,⟨(R Z3210 u118 118),(R Z7484 u119 119),(R Z3210 u118 118),(R Z3210 u118 118)⟩⟩,⟨⟨Z569,Z5681,Z569,Z569⟩,⟨Z1503,Z6508,Z1503,Z1503⟩,⟨(R u48 Z2364 48),(R (R Z7163 u118 118) u119 119),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3716,Z7585,Z3716,Z3716⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5951,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u96 Z1652 96),(R (R Z6743 u68 68) u118 118),(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u116 Z2671 116),(R (R Z7273 u74 74) u118 118),(R u116 Z2671 116),(R u116 Z2671 116)⟩,⟨Z4785,(R Z7714 u119 119),Z4785,Z4785⟩⟩,⟨⟨Z1161,(R Z6156 u119 119),Z1161,Z1161⟩,⟨(R (R Z2027 u101 101) u119 119),(R (R Z6878 u68 68) u119 119),(R (R Z2027 u101 101) u119 119),(R (R Z2027 u101 101) u119 119)⟩,⟨(R (R (R Z3020 u51 51) u57 57) u187 187),(R Z7378 u118 118),(R (R (R Z3020 u51 51) u57 57) u187 187),(R (R (R Z3020 u51 51) u57 57) u187 187)⟩,Z5070⟩⟩,⟨⟨⟨(R (R (R Z321 u3 3) u5 5) u135 135),Z5448,(R (R (R Z321 u3 3) u5 5) u135 135),(R (R (R Z321 u3 3) u5 5) u135 135)⟩,⟨Z1398,(R (R Z6385 u82 82) u119 119),Z1398,Z1398⟩,⟨(R u48 Z2253 48),Z7075,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨(R u48 (R u32 Z3280 32) 48),(R Z7503 u82 82),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨(R (R (R Z640 u5 5) u9 9) u141 141),Z5727,(R (R (R Z640 u5 5) u9 9) u141 141),(R (R (R Z640 u5 5) u9 9) u141 141)⟩,⟨(R u32 Z1521 32),Z6592,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u48 Z2407 48),(R Z7195 u74 74),(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3830,Z7634,Z3830,Z3830⟩⟩,⟨⟨(R (R (R (R Z960 u3 3) u17 17) u51 51) u147 147),(R (R Z6010 u68 68) u118 118),(R (R (R (R Z960 u3 3) u17 17) u51 51) u147 147),(R (R (R (R Z960 u3 3) u17 17) u51 51) u147 147)⟩,⟨(R (R (R (R Z1788 u3 3) u33 33) u51 51) u163 163),(R (R Z6793 u68 68) u82 82),(R (R (R (R Z1788 u3 3) u33 33) u51 51) u163 163),(R (R (R (R Z1788 u3 3) u33 33) u51 51) u163 163)⟩,⟨Z2750,Z7295,Z2750,Z2750⟩,⟨Z4882,(R Z7775 u101 101),Z4882,Z4882⟩⟩,⟨⟨(R Z1198 u119 119),(R Z6222 u74 74),(R Z1198 u119 119),(R Z1198 u119 119)⟩,⟨(R u112 Z2073 112),(R (R Z6941 u70 70) u118 118),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z3050,(R Z7402 u82 82),Z3050,Z3050⟩,Z5132⟩⟩,⟨⟨⟨Z379,Z5524,Z379,Z379⟩,⟨(R u32 Z1426 32),(R Z6418 u101 101),(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2300,(R Z7094 u82 82),Z2300,Z2300⟩,⟨Z3399,(R Z7532 u82 82),Z3399,Z3399⟩⟩,⟨⟨Z689,Z5809,Z689,Z689⟩,⟨(R u96 Z1560 96),(R Z6634 u118 118),(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u48 Z2467 48),(R Z7218 u74 74),(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨Z3883,(R Z7664 u101 101),Z3883,Z3883⟩⟩,⟨⟨(R u116 Z1022 116),(R Z6058 u70 70),(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨(R u116 (R u98 Z1847 98) 116),(R Z6822 u68 68),(R u116 (R u98 Z1847 98) 116),(R u116 (R u98 Z1847 98) 116)⟩,⟨(R (R Z2890 u118 118) u119 119),(R Z7317 u82 82),(R (R Z2890 u118 118) u119 119),(R (R Z2890 u118 118) u119 119)⟩,⟨Z4932,(R Z7800 u101 101),Z4932,Z4932⟩⟩,⟨⟨(R u96 Z1242 96),(R Z6274 u118 118),(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2136,(R Z6971 u70 70),Z2136,Z2136⟩,⟨Z3115,(R Z7429 u118 118),Z3115,Z3115⟩,Z5173⟩⟩,⟨⟨⟨(R (R (R Z533 u3 3) u9 9) u139 139),Z5576,(R (R (R Z533 u3 3) u9 9) u139 139),(R (R (R Z533 u3 3) u9 9) u139 139)⟩,⟨Z1477,(R Z6462 u101 101),Z1477,Z1477⟩,⟨Z2337,Z7125,Z2337,Z2337⟩,⟨Z3572,(R Z7551 u82 82),Z3572,Z3572⟩⟩,⟨⟨Z747,Z5852,Z747,Z747⟩,⟨(R u96 Z1605 96),(R Z6686 u118 118),(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u112 Z2487 112),(R (R Z7243 u74 74) u118 118),(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z4751,Z7686,Z4751,Z4751⟩⟩,⟨⟨Z1101,(R Z6114 u82 82),Z1101,Z1101⟩,⟨(R (R (R Z1974 u70 70) u101 101) u118 118),(R Z6854 u68 68),(R (R (R Z1974 u70 70) u101 101) u118 118),(R (R (R Z1974 u70 70) u101 101) u118 118)⟩,⟨Z2962,Z7346,Z2962,Z2962⟩,⟨Z5046,(R Z7826 u118 118),Z5046,Z5046⟩⟩,⟨⟨Z1307,Z6316,Z1307,Z1307⟩,⟨Z2197,(R (R Z7005 u70 70) u119 119),Z2197,Z2197⟩,⟨Z3154,Z7458,Z3154,Z3154⟩,Z5250⟩⟩⟩,⟨⟨⟨⟨Z262,Z5293,Z262,Z262⟩,⟨Z1374,(R Z6359 u82 82),Z1374,Z1374⟩,⟨Z2233,(R Z7035 u70 70),Z2233,Z2233⟩,⟨Z3226,Z7488,Z3226,Z3226⟩⟩,⟨⟨Z590,Z5685,Z590,Z590⟩,⟨Z1508,Z6524,Z1508,Z1508⟩,⟨(R u112 Z2378 112),(R Z7168 u119 119),(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3738,(R (R Z7607 u101 101) u118 118),Z3738,Z3738⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),(R (R Z5964 u68 68) u74 74),(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u96 Z1656 96),(R (R Z6771 u68 68) u101 101),(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u116 (R Z2675 u114 114) 116),(R Z7277 u74 74),(R u116 (R Z2675 u114 114) 116),(R u116 (R Z2675 u114 114) 116)⟩,⟨Z4799,(R Z7724 u118 118),Z4799,Z4799⟩⟩,⟨⟨Z1167,Z6166,Z1167,Z1167⟩,⟨(R u48 Z2035 48),(R (R Z6887 u70 70) u82 82),(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z3026,(R (R Z7388 u118 118) u119 119),Z3026,Z3026⟩,Z5083⟩⟩,⟨⟨⟨Z346,Z5473,Z346,Z346⟩,⟨Z1403,(R Z6390 u82 82),Z1403,Z1403⟩,⟨(R u48 Z2260 48),Z7080,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨(R u112 (R u96 Z3306 96) 112),(R (R Z7508 u82 82) u119 119),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨Z660,Z5738,Z660,Z660⟩,⟨(R u32 Z1531 32),(R Z6602 u101 101),(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u112 Z2429 112),(R Z7200 u74 74),(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3859,(R Z7639 u119 119),Z3859,Z3859⟩⟩,⟨⟨(R (R Z983 u67 67) u81 81),(R Z6024 u68 68),(R (R Z983 u67 67) u81 81),(R (R Z983 u67 67) u81 81)⟩,⟨Z1808,(R (R (R Z6798 u68 68) u82 82) u101 101),Z1808,Z1808⟩,⟨Z2795,(R Z7302 u118 118),Z2795,Z2795⟩,⟨Z4904,(R (R Z7787 u118 118) u119 119),Z4904,Z4904⟩⟩,⟨⟨(R u32 Z1209 32),(R Z6230 u74 74),(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨Z2084,(R (R (R Z6951 u70 70) u82 82) u101 101),Z2084,Z2084⟩,⟨Z3075,(R (R Z7407 u82 82) u119 119),Z3075,Z3075⟩,Z5139⟩⟩,⟨⟨⟨Z471,Z5537,Z471,Z471⟩,⟨(R u96 Z1444 96),(R Z6430 u118 118),(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2308,(R Z7102 u118 118),Z2308,Z2308⟩,⟨Z3439,(R Z7537 u82 82),Z3439,Z3439⟩⟩,⟨⟨(R (R Z718 u70 70) u74 74),Z5824,(R (R Z718 u70 70) u74 74),(R (R Z718 u70 70) u74 74)⟩,⟨(R u32 Z1575 32),Z6642,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u112 Z2474 112),(R Z7227 u74 74),(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z4734,(R Z7669 u119 119),Z4734,Z4734⟩⟩,⟨⟨Z1044,(R Z6074 u70 70),Z1044,Z1044⟩,⟨(R u116 (R u98 Z1858 98) 116),(R Z6827 u68 68),(R u116 (R u98 Z1858 98) 116),(R u116 (R u98 Z1858 98) 116)⟩,⟨(R u113 Z2928 113),Z7331,(R u113 Z2928 113),(R u113 Z2928 113)⟩,⟨Z4960,(R (R Z7809 u101 101) u118 118),Z4960,Z4960⟩⟩,⟨⟨Z1254,Z6286,Z1254,Z1254⟩,⟨(R Z2157 u34 34),(R (R Z6977 u70 70) u118 118),(R Z2157 u34 34),(R Z2157 u34 34)⟩,⟨(R (R (R Z3130 u53 53) u57 57) u189 189),Z7433,(R (R (R Z3130 u53 53) u57 57) u189 189),(R (R (R Z3130 u53 53) u57 57) u189 189)⟩,Z5185⟩⟩,⟨⟨⟨Z545,Z5603,Z545,Z545⟩,⟨Z1483,(R Z6476 u118 118),Z1483,Z1483⟩,⟨Z2344,Z7142,Z2344,Z2344⟩,⟨Z3615,(R (R Z7561 u82 82) u119 119),Z3615,Z3615⟩⟩,⟨⟨Z763,Z5859,Z763,Z763⟩,⟨(R u32 Z1628 32),(R Z6696 u119 119),(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114),(R Z7258 u74 74),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114)⟩,⟨Z4757,(R Z7700 u118 118),Z4757,Z4757⟩⟩,⟨⟨Z1112,Z6124,Z1112,Z1112⟩,⟨Z1988,(R (R Z6860 u68 68) u101 101),Z1988,Z1988⟩,⟨Z2988,Z7352,Z2988,Z2988⟩,⟨Z5058,Z7830,Z5058,Z5058⟩⟩,⟨⟨Z1316,Z6324,Z1316,Z1316⟩,⟨Z2205,(R (R Z7009 u70 70) u101 101),Z2205,Z2205⟩,⟨Z3158,(R Z7465 u101 101),Z3158,Z3158⟩,Z5259⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z269 u2 2) u5 5) u134 134),Z5305,(R (R (R Z269 u2 2) u5 5) u134 134),(R (R (R Z269 u2 2) u5 5) u134 134)⟩,⟨Z1383,(R Z6368 u82 82),Z1383,Z1383⟩,⟨Z2238,(R Z7054 u82 82),Z2238,Z2238⟩,⟨Z3236,(R (R Z7493 u82 82) u101 101),Z3236,Z3236⟩⟩,⟨⟨(R Z616 u68 68),Z5696,(R Z616 u68 68),(R Z616 u68 68)⟩,⟨Z1512,(R Z6570 u101 101),Z1512,Z1512⟩,⟨(R u112 Z2388 112),(R Z7176 u74 74),(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3761,Z7615,Z3761,Z3761⟩⟩,⟨⟨(R u50 Z896 50),(R Z5981 u68 68),(R u50 Z896 50),(R u50 Z896 50)⟩,⟨(R u98 (R u66 Z1751 66) 98),(R Z6777 u68 68),(R u98 (R u66 Z1751 66) 98),(R u98 (R u66 Z1751 66) 98)⟩,⟨(R u116 (R Z2680 u114 114) 116),(R (R Z7286 u74 74) u118 118),(R u116 (R Z2680 u114 114) 116),(R u116 (R Z2680 u114 114) 116)⟩,⟨Z4821,(R Z7728 u119 119),Z4821,Z4821⟩⟩,⟨⟨Z1180,(R Z6185 u74 74),Z1180,Z1180⟩,⟨(R u48 Z2050 48),(R (R (R Z6909 u70 70) u74 74) u101 101),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z3042,(R Z7392 u119 119),Z3042,Z3042⟩,Z5097⟩⟩,⟨⟨⟨(R Z350 u69 69),Z5483,(R Z350 u69 69),(R Z350 u69 69)⟩,⟨Z1408,(R Z6398 u82 82),Z1408,Z1408⟩,⟨(R u112 Z2274 112),(R Z7084 u82 82),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3333,(R Z7513 u82 82),Z3333,Z3333⟩⟩,⟨⟨(R (R Z669 u69 69) u73 73),Z5744,(R (R Z669 u69 69) u73 73),(R (R Z669 u69 69) u73 73)⟩,⟨(R u96 Z1546 96),(R (R Z6614 u101 101) u119 119),(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u112 Z2433 112),(R (R Z7206 u74 74) u82 82),(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3864,(R Z7655 u118 118),Z3864,Z3864⟩⟩,⟨⟨(R (R Z988 u67 67) u81 81),(R Z6038 u70 70),(R (R Z988 u67 67) u81 81),(R (R Z988 u67 67) u81 81)⟩,⟨(R (R Z1817 u67 67) u97 97),(R (R Z6803 u68 68) u82 82),(R (R Z1817 u67 67) u97 97),(R (R Z1817 u67 67) u97 97)⟩,⟨(R (R (R Z2808 u51 51) u53 53) u183 183),(R Z7307 u82 82),(R (R (R Z2808 u51 51) u53 53) u183 183),(R (R (R Z2808 u51 51) u53 53) u183 183)⟩,⟨Z4912,(R Z7791 u119 119),Z4912,Z4912⟩⟩,⟨⟨(R u32 Z1218 32),Z6248,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169),(R (R Z6956 u70 70) u82 82),(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169),(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169)⟩,⟨(R u116 Z3086 116),Z7414,(R u116 Z3086 116),(R u116 Z3086 116)⟩,Z5144⟩⟩,⟨⟨⟨(R (R (R Z480 u2 2) u9 9) u138 138),Z5560,(R (R (R Z480 u2 2) u9 9) u138 138),(R (R (R Z480 u2 2) u9 9) u138 138)⟩,⟨(R u96 Z1451 96),Z6444,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2314,Z7111,Z2314,Z2314⟩,⟨Z3460,(R (R (R Z7542 u82 82) u101 101) u119 119),Z3460,Z3460⟩⟩,⟨⟨Z724,Z5828,Z724,Z724⟩,⟨(R u32 Z1580 32),Z6650,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u112 Z2478 112),(R (R Z7233 u74 74) u118 118),(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z4740,(R (R Z7678 u118 118) u119 119),Z4740,Z4740⟩⟩,⟨⟨Z1070,(R (R Z6088 u70 70) u119 119),Z1070,Z1070⟩,⟨(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165),(R Z6832 u68 68),(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165),(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165)⟩,⟨(R u113 Z2936 113),Z7336,(R u113 Z2936 113),(R u113 Z2936 113)⟩,⟨Z4971,(R (R Z7813 u101 101) u119 119),Z4971,Z4971⟩⟩,⟨⟨(R (R (R (R Z1280 u9 9) u17 17) u57 57) u153 153),(R Z6294 u82 82),(R (R (R (R Z1280 u9 9) u17 17) u57 57) u153 153),(R (R (R (R Z1280 u9 9) u17 17) u57 57) u153 153)⟩,⟨(R u98 Z2167 98),(R (R Z6984 u70 70) u101 101),(R u98 Z2167 98),(R u98 Z2167 98)⟩,⟨Z3139,(R Z7440 u119 119),Z3139,Z3139⟩,Z5197⟩⟩,⟨⟨⟨(R (R Z560 u67 67) u73 73),Z5631,(R (R Z560 u67 67) u73 73),(R (R Z560 u67 67) u73 73)⟩,⟨Z1488,Z6486,Z1488,Z1488⟩,⟨(R u48 Z2349 48),(R (R Z7147 u101 101) u118 118),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3619,(R Z7565 u82 82),Z3619,Z3619⟩⟩,⟨⟨Z768,Z5871,Z768,Z768⟩,⟨(R u96 Z1644 96),Z6708,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R (R u50 (R Z2548 u34 34) 50) u52 52),(R Z7263 u74 74),(R (R u50 (R Z2548 u34 34) 50) u52 52),(R (R u50 (R Z2548 u34 34) 50) u52 52)⟩,⟨Z4767,Z7704,Z4767,Z4767⟩⟩,⟨⟨(R (R (R Z1144 u70 70) u82 82) u118 118),Z6136,(R (R (R Z1144 u70 70) u82 82) u118 118),(R (R (R Z1144 u70 70) u82 82) u118 118)⟩,⟨Z1993,(R (R Z6865 u68 68) u119 119),Z1993,Z1993⟩,⟨(R Z2996 u114 114),Z7368,(R Z2996 u114 114),(R Z2996 u114 114)⟩,⟨Z5062,(R (R Z7844 u118 118) u119 119),Z5062,Z5062⟩⟩,⟨⟨Z1327,Z6338,Z1327,Z1327⟩,⟨Z2214,(R (R Z7014 u70 70) u101 101),Z2214,Z2214⟩,⟨Z3179,Z7471,Z3179,Z3179⟩,Z5263⟩⟩⟩⟩,⟨⟨⟨⟨⟨Z160,Z5272,Z160,Z160⟩,⟨(R (R Z1357 u74 74) u82 82),(R Z6350 u82 82),(R (R Z1357 u74 74) u82 82),(R (R Z1357 u74 74) u82 82)⟩,⟨Z2225,(R Z7020 u70 70),Z2225,Z2225⟩,⟨(R Z3206 u118 118),(R Z7481 u118 118),(R Z3206 u118 118),(R Z3206 u118 118)⟩⟩,⟨⟨Z565,Z5658,Z565,Z565⟩,⟨Z1499,(R Z6502 u101 101),Z1499,Z1499⟩,⟨(R u48 Z2360 48),Z7155,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3677,(R Z7573 u118 118),Z3677,Z3677⟩⟩,⟨⟨Z775,Z5907,Z775,Z775⟩,⟨(R u96 Z1649 96),(R (R (R Z6726 u68 68) u70 70) u118 118),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u113 Z2616 113),(R (R Z7269 u74 74) u101 101),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z4776,(R Z7710 u101 101),Z4776,Z4776⟩⟩,⟨⟨Z1149,(R Z6150 u118 118),Z1149,Z1149⟩,⟨(R (R Z2024 u101 101) u119 119),(R (R Z6875 u68 68) u118 118),(R (R Z2024 u101 101) u119 119),(R (R Z2024 u101 101) u119 119)⟩,⟨Z3006,(R Z7374 u101 101),Z3006,Z3006⟩,⟨Z5067,(R Z7850 u119 119),Z5067,Z5067⟩⟩⟩,⟨⟨⟨Z309,Z5392,Z309,Z309⟩,⟨Z1394,(R (R Z6381 u82 82) u118 118),Z1394,Z1394⟩,⟨(R u48 Z2247 48),(R Z7068 u82 82),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨(R Z3262 u119 119),(R Z7499 u82 82),(R Z3262 u119 119),(R Z3262 u119 119)⟩⟩,⟨⟨Z628,Z5706,Z628,Z628⟩,⟨Z1517,(R Z6584 u118 118),Z1517,Z1517⟩,⟨(R u48 Z2404 48),(R Z7187 u74 74),(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3826,(R Z7626 u118 118),Z3826,Z3826⟩⟩,⟨⟨Z941,(R Z6001 u68 68),Z941,Z941⟩,⟨Z1770,(R Z6790 u68 68),Z1770,Z1770⟩,⟨(R u50 Z2747 50),(R Z7291 u74 74),(R u50 Z2747 50),(R u50 Z2747 50)⟩,⟨Z4875,(R (R Z7771 u101 101) u118 118),Z4875,Z4875⟩⟩,⟨⟨Z1195,(R Z6206 u74 74),Z1195,Z1195⟩,⟨(R u112 Z2067 112),(R (R Z6932 u70 70) u82 82),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z3047,(R Z7398 u82 82),Z3047,Z3047⟩,Z5119⟩⟩,⟨⟨⟨Z359,Z5505,Z359,Z359⟩,⟨(R u32 Z1419 32),Z6408,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u112 Z2285 112),(R (R Z7091 u82 82) u119 119),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3394,(R Z7520 u82 82),Z3394,Z3394⟩⟩,⟨⟨Z678,Z5792,Z678,Z678⟩,⟨(R u96 Z1557 96),(R Z6624 u101 101),(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u48 Z2457 48),(R (R Z7212 u74 74) u82 82),(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3879,(R Z7660 u101 101),Z3879,Z3879⟩⟩,⟨⟨Z995,(R Z6050 u70 70),Z995,Z995⟩,⟨(R (R Z1844 u34 34) u52 52),(R Z6815 u68 68),(R (R Z1844 u34 34) u52 52),(R (R Z1844 u34 34) u52 52)⟩,⟨(R Z2865 u52 52),(R Z7313 u82 82),(R Z2865 u52 52),(R Z2865 u52 52)⟩,⟨Z4926,Z7796,Z4926,Z4926⟩⟩,⟨⟨(R u96 Z1236 96),(R Z6262 u101 101),(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R (R Z2133 u73 73) u97 97),(R Z6962 u70 70),(R (R Z2133 u73 73) u97 97),(R (R Z2133 u73 73) u97 97)⟩,⟨Z3105,Z7423,Z3105,Z3105⟩,Z5157⟩⟩,⟨⟨⟨Z519,Z5565,Z519,Z519⟩,⟨Z1466,Z6458,Z1466,Z1466⟩,⟨Z2331,Z7121,Z2331,Z2331⟩,⟨Z3510,(R (R Z7548 u82 82) u119 119),Z3510,Z3510⟩⟩,⟨⟨Z739,Z5836,Z739,Z739⟩,⟨(R u96 Z1602 96),(R (R Z6676 u118 118) u119 119),(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u112 Z2483 112),(R Z7239 u74 74),(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z4745,(R Z7683 u119 119),Z4745,Z4745⟩⟩,⟨⟨(R (R Z1094 u69 69) u81 81),(R Z6102 u74 74),(R (R Z1094 u69 69) u81 81),(R (R Z1094 u69 69) u81 81)⟩,⟨Z1933,(R (R Z6851 u68 68) u118 118),Z1933,Z1933⟩,⟨Z2958,Z7342,Z2958,Z2958⟩,⟨Z5028,(R (R Z7823 u118 118) u119 119),Z5028,Z5028⟩⟩,⟨⟨(R (R Z1304 u73 73) u81 81),Z6306,(R (R Z1304 u73 73) u81 81),(R (R Z1304 u73 73) u81 81)⟩,⟨(R Z2185 u74 74),(R Z6990 u70 70),(R Z2185 u74 74),(R Z2185 u74 74)⟩,⟨Z3151,Z7454,Z3151,Z3151⟩,Z5227⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z164 u2 2) u3 3) u132 132),Z5288,(R (R (R Z164 u2 2) u3 3) u132 132),(R (R (R Z164 u2 2) u3 3) u132 132)⟩,⟨Z1362,(R Z6355 u82 82),Z1362,Z1362⟩,⟨Z2230,(R (R Z7030 u70 70) u118 118),Z2230,Z2230⟩,⟨Z3211,(R Z7485 u119 119),Z3211,Z3211⟩⟩,⟨⟨Z579,Z5682,Z579,Z579⟩,⟨Z1504,(R Z6514 u118 118),Z1504,Z1504⟩,⟨(R u112 Z2375 112),(R Z7164 u118 118),(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3719,(R Z7600 u118 118),Z3719,Z3719⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),(R (R Z5954 u68 68) u70 70),(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u96 Z1653 96),(R Z6746 u68 68),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u116 Z2672 116),(R (R Z7274 u74 74) u119 119),(R u116 Z2672 116),(R u116 Z2672 116)⟩,⟨Z4788,Z7715,Z4788,Z4788⟩⟩,⟨⟨Z1162,Z6158,Z1162,Z1162⟩,⟨(R Z2028 u119 119),(R (R Z6879 u68 68) u119 119),(R Z2028 u119 119),(R Z2028 u119 119)⟩,⟨(R (R (R Z3021 u51 51) u57 57) u187 187),(R Z7379 u119 119),(R (R (R Z3021 u51 51) u57 57) u187 187),(R (R (R Z3021 u51 51) u57 57) u187 187)⟩,Z5071⟩⟩,⟨⟨⟨(R (R (R Z322 u3 3) u5 5) u135 135),Z5453,(R (R (R Z322 u3 3) u5 5) u135 135),(R (R (R Z322 u3 3) u5 5) u135 135)⟩,⟨Z1400,(R (R Z6386 u82 82) u119 119),Z1400,Z1400⟩,⟨(R u48 Z2254 48),(R Z7077 u118 118),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨(R u48 (R u32 Z3283 32) 48),(R (R Z7504 u82 82) u101 101),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨(R (R (R Z643 u5 5) u9 9) u141 141),Z5730,(R (R (R Z643 u5 5) u9 9) u141 141),(R (R (R Z643 u5 5) u9 9) u141 141)⟩,⟨(R u32 Z1522 32),Z6594,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u48 Z2410 48),(R (R Z7197 u74 74) u118 118),(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3831,(R Z7635 u101 101),Z3831,Z3831⟩⟩,⟨⟨(R (R (R (R Z962 u3 3) u17 17) u51 51) u147 147),(R (R Z6012 u68 68) u118 118),(R (R (R (R Z962 u3 3) u17 17) u51 51) u147 147),(R (R (R (R Z962 u3 3) u17 17) u51 51) u147 147)⟩,⟨(R (R (R (R Z1789 u3 3) u33 33) u51 51) u163 163),(R (R Z6794 u68 68) u82 82),(R (R (R (R Z1789 u3 3) u33 33) u51 51) u163 163),(R (R (R (R Z1789 u3 3) u33 33) u51 51) u163 163)⟩,⟨(R u50 Z2751 50),Z7296,(R u50 Z2751 50),(R u50 Z2751 50)⟩,⟨Z4897,(R Z7777 u118 118),Z4897,Z4897⟩⟩,⟨⟨(R Z1199 u119 119),(R Z6224 u74 74),(R Z1199 u119 119),(R Z1199 u119 119)⟩,⟨(R u112 Z2074 112),(R (R Z6946 u70 70) u82 82),(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z3051,(R (R Z7403 u82 82) u101 101),Z3051,Z3051⟩,Z5133⟩⟩,⟨⟨⟨(R Z403 u70 70),Z5526,(R Z403 u70 70),(R Z403 u70 70)⟩,⟨(R u32 Z1430 32),(R Z6420 u101 101),(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2303,Z7098,Z2303,Z2303⟩,⟨Z3433,(R (R Z7534 u82 82) u118 118),Z3433,Z3433⟩⟩,⟨⟨Z694,Z5813,Z694,Z694⟩,⟨(R u96 Z1561 96),(R Z6636 u118 118),(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u48 Z2471 48),(R Z7220 u74 74),(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3885,(R Z7665 u101 101),Z3885,Z3885⟩⟩,⟨⟨(R u116 Z1024 116),(R Z6066 u70 70),(R u116 Z1024 116),(R u116 Z1024 116)⟩,⟨(R u116 Z1850 116),(R (R Z6824 u68 68) u118 118),(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨(R u113 Z2921 113),(R Z7318 u82 82),(R u113 Z2921 113),(R u113 Z2921 113)⟩,⟨Z4956,(R Z7801 u101 101),Z4956,Z4956⟩⟩,⟨⟨(R u96 Z1244 96),(R Z6278 u119 119),(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2140,(R Z6973 u70 70),Z2140,Z2140⟩,⟨Z3121,(R Z7430 u119 119),Z3121,Z3121⟩,Z5178⟩⟩,⟨⟨⟨(R (R (R Z534 u3 3) u9 9) u139 139),Z5580,(R (R (R Z534 u3 3) u9 9) u139 139),(R (R (R Z534 u3 3) u9 9) u139 139)⟩,⟨Z1479,(R Z6464 u101 101),Z1479,Z1479⟩,⟨Z2340,(R Z7137 u101 101),Z2340,Z2340⟩,⟨Z3589,(R (R (R Z7557 u82 82) u118 118) u119 119),Z3589,Z3589⟩⟩,⟨⟨Z748,Z5855,Z748,Z748⟩,⟨(R u96 Z1606 96),(R Z6687 u118 118),(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u113 Z2511 113),(R Z7246 u74 74),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z4752,Z7687,Z4752,Z4752⟩⟩,⟨⟨Z1102,Z6118,Z1102,Z1102⟩,⟨Z1977,(R Z6855 u68 68),Z1977,Z1977⟩,⟨Z2978,(R Z7348 u118 118),Z2978,Z2978⟩,⟨Z5050,(R Z7827 u119 119),Z5050,Z5050⟩⟩,⟨⟨Z1309,(R Z6318 u101 101),Z1309,Z1309⟩,⟨Z2200,(R Z7006 u70 70),Z2200,Z2200⟩,⟨Z3155,Z7459,Z3155,Z3155⟩,Z5252⟩⟩⟩,⟨⟨⟨⟨Z263,Z5298,Z263,Z263⟩,⟨Z1375,(R Z6365 u82 82),Z1375,Z1375⟩,⟨Z2235,(R Z7036 u70 70),Z2235,Z2235⟩,⟨Z3228,(R Z7489 u82 82),Z3228,Z3228⟩⟩,⟨⟨Z591,Z5692,Z591,Z591⟩,⟨Z1509,Z6526,Z1509,Z1509⟩,⟨(R u112 Z2385 112),(R Z7169 u119 119),(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3758,(R Z7609 u101 101),Z3758,Z3758⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),(R Z5966 u68 68),(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u96 Z1657 96),(R Z6772 u68 68),(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u116 (R Z2676 u114 114) 116),(R (R (R Z7283 u74 74) u118 118) u119 119),(R u116 (R Z2676 u114 114) 116),(R u116 (R Z2676 u114 114) 116)⟩,⟨Z4802,(R Z7725 u118 118),Z4802,Z4802⟩⟩,⟨⟨Z1172,Z6168,Z1172,Z1172⟩,⟨(R u48 Z2041 48),(R Z6892 u70 70),(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z3031,(R Z7389 u118 118),Z3031,Z3031⟩,Z5091⟩⟩,⟨⟨⟨(R (R Z347 u67 67) u69 69),Z5475,(R (R Z347 u67 67) u69 69),(R (R Z347 u67 67) u69 69)⟩,⟨Z1404,(R Z6392 u82 82),Z1404,Z1404⟩,⟨(R u48 Z2261 48),Z7081,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨(R u112 (R u96 Z3309 96) 112),(R Z7509 u82 82),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨(R (R Z665 u69 69) u73 73),Z5741,(R (R Z665 u69 69) u73 73),(R (R Z665 u69 69) u73 73)⟩,⟨(R u32 Z1533 32),(R Z6604 u101 101),(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u112 Z2430 112),(R Z7201 u74 74),(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3860,Z7640,Z3860,Z3860⟩⟩,⟨⟨(R Z984 u81 81),(R Z6026 u68 68),(R Z984 u81 81),(R Z984 u81 81)⟩,⟨(R Z1812 u97 97),(R (R Z6799 u68 68) u82 82),(R Z1812 u97 97),(R Z1812 u97 97)⟩,⟨Z2796,Z7304,Z2796,Z2796⟩,⟨Z4905,(R Z7788 u118 118),Z4905,Z4905⟩⟩,⟨⟨(R u32 Z1212 32),Z6242,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R (R (R Z2105 u9 9) u33 33) u169 169),(R (R Z6952 u70 70) u82 82),(R (R (R Z2105 u9 9) u33 33) u169 169),(R (R (R Z2105 u9 9) u33 33) u169 169)⟩,⟨(R Z3077 u52 52),(R Z7408 u82 82),(R Z3077 u52 52),(R Z3077 u52 52)⟩,Z5141⟩⟩,⟨⟨⟨Z472,Z5540,Z472,Z472⟩,⟨(R u96 Z1445 96),(R Z6434 u119 119),(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2310,(R Z7103 u119 119),Z2310,Z2310⟩,⟨Z3451,(R Z7538 u82 82),Z3451,Z3451⟩⟩,⟨⟨(R (R Z719 u70 70) u74 74),Z5825,(R (R Z719 u70 70) u74 74),(R (R Z719 u70 70) u74 74)⟩,⟨(R u32 Z1576 32),Z6644,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u112 Z2475 112),(R Z7229 u74 74),(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z4735,Z7670,Z4735,Z4735⟩⟩,⟨⟨(R (R (R (R Z1065 u5 5) u17 17) u53 53) u149 149),(R Z6076 u70 70),(R (R (R (R Z1065 u5 5) u17 17) u53 53) u149 149),(R (R (R (R Z1065 u5 5) u17 17) u53 53) u149 149)⟩,⟨Z1873,(R Z6828 u68 68),Z1873,Z1873⟩,⟨(R u113 Z2930 113),Z7332,(R u113 Z2930 113),(R u113 Z2930 113)⟩,⟨Z4961,(R (R Z7810 u101 101) u118 118),Z4961,Z4961⟩⟩,⟨⟨Z1255,Z6288,Z1255,Z1255⟩,⟨Z2159,(R (R Z6978 u70 70) u119 119),Z2159,Z2159⟩,⟨(R (R (R Z3131 u53 53) u57 57) u189 189),Z7435,(R (R (R Z3131 u53 53) u57 57) u189 189),(R (R (R Z3131 u53 53) u57 57) u189 189)⟩,Z5186⟩⟩,⟨⟨⟨Z548,Z5624,Z548,Z548⟩,⟨Z1484,(R Z6478 u119 119),Z1484,Z1484⟩,⟨(R Z2345 u101 101),Z7143,(R Z2345 u101 101),(R Z2345 u101 101)⟩,⟨Z3616,(R (R Z7562 u82 82) u119 119),Z3616,Z3616⟩⟩,⟨⟨Z764,Z5864,Z764,Z764⟩,⟨(R u32 Z1629 32),(R Z6700 u119 119),(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u50 (R u49 Z2527 49) 50),(R (R Z7260 u74 74) u118 118),(R u50 (R u49 Z2527 49) 50),(R u50 (R u49 Z2527 49) 50)⟩,⟨Z4758,(R Z7701 u119 119),Z4758,Z4758⟩⟩,⟨⟨Z1114,Z6126,Z1114,Z1114⟩,⟨Z1989,(R (R Z6861 u68 68) u101 101),Z1989,Z1989⟩,⟨Z2991,(R Z7365 u118 118),Z2991,Z2991⟩,⟨Z5059,Z7831,Z5059,Z5059⟩⟩,⟨⟨Z1317,(R Z6330 u118 118),Z1317,Z1317⟩,⟨Z2206,(R (R (R Z7011 u70 70) u101 101) u118 118),Z2206,Z2206⟩,⟨Z3163,(R Z7466 u101 101),Z3163,Z3163⟩,Z5260⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z270 u2 2) u5 5) u134 134),Z5306,(R (R (R Z270 u2 2) u5 5) u134 134),(R (R (R Z270 u2 2) u5 5) u134 134)⟩,⟨Z1385,(R (R Z6370 u82 82) u101 101),Z1385,Z1385⟩,⟨Z2239,Z7061,Z2239,Z2239⟩,⟨(R Z3258 u119 119),(R Z7494 u82 82),(R Z3258 u119 119),(R Z3258 u119 119)⟩⟩,⟨⟨(R (R Z617 u68 68) u74 74),Z5697,(R (R Z617 u68 68) u74 74),(R (R Z617 u68 68) u74 74)⟩,⟨Z1513,(R Z6572 u101 101),Z1513,Z1513⟩,⟨(R u112 Z2389 112),(R Z7179 u74 74),(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3762,Z7617,Z3762,Z3762⟩⟩,⟨⟨(R u50 Z898 50),(R Z5982 u68 68),(R u50 Z898 50),(R u50 Z898 50)⟩,⟨(R u98 (R u66 Z1753 66) 98),(R Z6778 u68 68),(R u98 (R u66 Z1753 66) 98),(R u98 (R u66 Z1753 66) 98)⟩,⟨(R u113 Z2725 113),(R (R Z7287 u74 74) u119 119),(R u113 Z2725 113),(R u113 Z2725 113)⟩,⟨Z4843,(R Z7729 u119 119),Z4843,Z4843⟩⟩,⟨⟨Z1185,(R Z6190 u74 74),Z1185,Z1185⟩,⟨(R u112 Z2058 112),(R (R Z6918 u70 70) u82 82),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z3043,(R Z7393 u119 119),Z3043,Z3043⟩,Z5104⟩⟩,⟨⟨⟨(R (R Z352 u67 67) u69 69),Z5484,(R (R Z352 u67 67) u69 69),(R (R Z352 u67 67) u69 69)⟩,⟨Z1409,(R Z6400 u82 82),Z1409,Z1409⟩,⟨(R u112 Z2275 112),(R Z7086 u82 82),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3335,(R (R Z7514 u82 82) u101 101),Z3335,Z3335⟩⟩,⟨⟨(R (R Z670 u69 69) u73 73),Z5745,(R (R Z670 u69 69) u73 73),(R (R Z670 u69 69) u73 73)⟩,⟨(R u96 Z1547 96),(R (R Z6616 u101 101) u119 119),(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u112 Z2434 112),(R (R (R Z7207 u74 74) u82 82) u101 101),(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3874,(R Z7656 u119 119),Z3874,Z3874⟩⟩,⟨⟨Z989,(R Z6040 u70 70),Z989,Z989⟩,⟨Z1818,(R (R Z6804 u68 68) u82 82),Z1818,Z1818⟩,⟨(R (R (R Z2810 u51 51) u53 53) u183 183),(R Z7308 u82 82),(R (R (R Z2810 u51 51) u53 53) u183 183),(R (R (R Z2810 u51 51) u53 53) u183 183)⟩,⟨Z4915,(R Z7792 u119 119),Z4915,Z4915⟩⟩,⟨⟨(R u32 Z1221 32),Z6250,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2110,(R (R Z6957 u70 70) u82 82),Z2110,Z2110⟩,⟨(R u116 Z3087 116),Z7416,(R u116 Z3087 116),(R u116 Z3087 116)⟩,Z5145⟩⟩,⟨⟨⟨(R (R (R Z483 u2 2) u9 9) u138 138),Z5561,(R (R (R Z483 u2 2) u9 9) u138 138),(R (R (R Z483 u2 2) u9 9) u138 138)⟩,⟨(R u96 Z1452 96),Z6446,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2315,(R Z7113 u118 118),Z2315,Z2315⟩,⟨Z3462,(R (R Z7543 u82 82) u101 101),Z3462,Z3462⟩⟩,⟨⟨Z735,Z5829,Z735,Z735⟩,⟨(R u32 Z1582 32),Z6652,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u112 Z2479 112),(R (R Z7234 u74 74) u119 119),(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z4741,(R Z7679 u118 118),Z4741,Z4741⟩⟩,⟨⟨Z1083,(R Z6094 u70 70),Z1083,Z1083⟩,⟨(R (R (R (R Z1897 u5 5) u33 33) u53 53) u165 165),(R (R Z6834 u68 68) u118 118),(R (R (R (R Z1897 u5 5) u33 33) u53 53) u165 165),(R (R (R (R Z1897 u5 5) u33 33) u53 53) u165 165)⟩,⟨(R u113 Z2937 113),(R Z7338 u118 118),(R u113 Z2937 113),(R u113 Z2937 113)⟩,⟨Z4994,(R (R Z7814 u101 101) u119 119),Z4994,Z4994⟩⟩,⟨⟨Z1281,Z6298,Z1281,Z1281⟩,⟨Z2168,(R Z6985 u70 70),Z2168,Z2168⟩,⟨Z3141,Z7441,Z3141,Z3141⟩,Z5203⟩⟩,⟨⟨⟨(R Z561 u73 73),Z5638,(R Z561 u73 73),(R Z561 u73 73)⟩,⟨Z1489,Z6488,Z1489,Z1489⟩,⟨(R u48 Z2350 48),(R Z7150 u101 101),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3620,(R Z7566 u82 82),Z3620,Z3620⟩⟩,⟨⟨Z771,Z5872,Z771,Z771⟩,⟨(R u96 Z1645 96),Z6710,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u116 (R u113 Z2603 113) 116),(R Z7264 u74 74),(R u116 (R u113 Z2603 113) 116),(R u116 (R u113 Z2603 113) 116)⟩,⟨Z4768,(R Z7705 u101 101),Z4768,Z4768⟩⟩,⟨⟨(R (R Z1145 u70 70) u118 118),(R Z6138 u101 101),(R (R Z1145 u70 70) u118 118),(R (R Z1145 u70 70) u118 118)⟩,⟨Z1996,(R Z6866 u68 68),Z1996,Z1996⟩,⟨(R Z2997 u114 114),Z7369,(R Z2997 u114 114),(R Z2997 u114 114)⟩,⟨Z5063,(R Z7846 u118 118),Z5063,Z5063⟩⟩,⟨⟨Z1337,Z6342,Z1337,Z1337⟩,⟨Z2217,(R (R Z7015 u70 70) u101 101),Z2217,Z2217⟩,⟨Z3181,Z7472,Z3181,Z3181⟩,Z5264⟩⟩⟩⟩,⟨⟨⟨⟨⟨Z161,Z5277,Z161,Z161⟩,⟨(R (R Z1358 u74 74) u82 82),(R Z6352 u82 82),(R (R Z1358 u74 74) u82 82),(R (R Z1358 u74 74) u82 82)⟩,⟨Z2226,(R Z7021 u70 70),Z2226,Z2226⟩,⟨Z3207,(R Z7482 u118 118),Z3207,Z3207⟩⟩,⟨⟨Z567,Z5671,Z567,Z567⟩,⟨Z1500,(R Z6504 u101 101),Z1500,Z1500⟩,⟨(R u48 Z2361 48),Z7156,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3684,(R Z7580 u101 101),Z3684,Z3684⟩⟩,⟨⟨Z777,Z5926,Z777,Z777⟩,⟨(R u96 Z1650 96),(R (R Z6731 u68 68) u74 74),(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u113 Z2617 113),(R (R Z7270 u74 74) u101 101),(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z4779,(R Z7711 u101 101),Z4779,Z4779⟩⟩,⟨⟨Z1159,(R Z6152 u118 118),Z1159,Z1159⟩,⟨(R Z2025 u101 101),(R (R Z6876 u68 68) u118 118),(R Z2025 u101 101),(R Z2025 u101 101)⟩,⟨Z3009,(R Z7375 u101 101),Z3009,Z3009⟩,⟨Z5068,(R Z7851 u119 119),Z5068,Z5068⟩⟩⟩,⟨⟨⟨Z310,Z5422,Z310,Z310⟩,⟨Z1395,(R (R Z6383 u82 82) u118 118),Z1395,Z1395⟩,⟨(R u48 Z2248 48),Z7071,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3264,(R Z7500 u82 82),Z3264,Z3264⟩⟩,⟨⟨Z634,Z5707,Z634,Z634⟩,⟨Z1518,(R Z6586 u119 119),Z1518,Z1518⟩,⟨(R u48 Z2405 48),(R (R Z7188 u74 74) u82 82),(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3828,(R Z7629 u119 119),Z3828,Z3828⟩⟩,⟨⟨(R (R (R Z957 u3 3) u17 17) u147 147),(R Z6002 u68 68),(R (R (R Z957 u3 3) u17 17) u147 147),(R (R (R Z957 u3 3) u17 17) u147 147)⟩,⟨(R (R (R Z1786 u33 33) u51 51) u163 163),(R Z6791 u68 68),(R (R (R Z1786 u33 33) u51 51) u163 163),(R (R (R Z1786 u33 33) u51 51) u163 163)⟩,⟨Z2748,(R Z7292 u74 74),Z2748,Z2748⟩,⟨Z4877,(R (R Z7772 u101 101) u119 119),Z4877,Z4877⟩⟩,⟨⟨(R Z1196 u119 119),(R (R Z6214 u74 74) u118 118),(R Z1196 u119 119),(R Z1196 u119 119)⟩,⟨(R u112 Z2070 112),(R Z6934 u70 70),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z3048,(R Z7399 u82 82),Z3048,Z3048⟩,Z5122⟩⟩,⟨⟨⟨Z377,Z5508,Z377,Z377⟩,⟨(R u32 Z1424 32),Z6414,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨(R u112 Z2287 112),(R Z7092 u82 82),(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3395,(R Z7521 u82 82),Z3395,Z3395⟩⟩,⟨⟨Z679,Z5794,Z679,Z679⟩,⟨(R u96 Z1558 96),(R Z6626 u101 101),(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u48 Z2461 48),(R (R Z7213 u74 74) u82 82),(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3880,(R (R Z7662 u101 101) u118 118),Z3880,Z3880⟩⟩,⟨⟨Z997,(R Z6053 u70 70),Z997,Z997⟩,⟨(R u98 Z1845 98),(R Z6820 u68 68),(R u98 Z1845 98),(R u98 Z1845 98)⟩,⟨(R Z2866 u52 52),(R (R Z7315 u82 82) u118 118),(R Z2866 u52 52),(R Z2866 u52 52)⟩,⟨Z4929,(R (R Z7798 u101 101) u118 118),Z4929,Z4929⟩⟩,⟨⟨(R u96 Z1238 96),(R Z6264 u101 101),(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R (R Z2134 u73 73) u97 97),(R Z6964 u70 70),(R (R Z2134 u73 73) u97 97),(R (R Z2134 u73 73) u97 97)⟩,⟨Z3108,Z7425,Z3108,Z3108⟩,Z5164⟩⟩,⟨⟨⟨Z522,Z5573,Z522,Z522⟩,⟨Z1471,Z6459,Z1471,Z1471⟩,⟨Z2333,(R Z7123 u118 118),Z2333,Z2333⟩,⟨Z3533,(R Z7549 u82 82),Z3533,Z3533⟩⟩,⟨⟨Z740,Z5837,Z740,Z740⟩,⟨(R u96 Z1603 96),(R Z6680 u118 118),(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u112 Z2484 112),(R (R Z7240 u74 74) u101 101),(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z4746,(R Z7684 u119 119),Z4746,Z4746⟩⟩,⟨⟨Z1095,Z6106,Z1095,Z1095⟩,⟨Z1934,(R (R Z6852 u68 68) u119 119),Z1934,Z1934⟩,⟨Z2959,Z7344,Z2959,Z2959⟩,⟨Z5030,(R Z7824 u118 118),Z5030,Z5030⟩⟩,⟨⟨(R (R Z1305 u73 73) u81 81),Z6308,(R (R Z1305 u73 73) u81 81),(R (R Z1305 u73 73) u81 81)⟩,⟨Z2189,(R Z7002 u70 70),Z2189,Z2189⟩,⟨Z3152,(R Z7456 u118 118),Z3152,Z3152⟩,Z5230⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z165 u2 2) u3 3) u132 132),Z5290,(R (R (R Z165 u2 2) u3 3) u132 132),(R (R (R Z165 u2 2) u3 3) u132 132)⟩,⟨Z1371,(R Z6356 u82 82),Z1371,Z1371⟩,⟨Z2231,(R (R Z7031 u70 70) u119 119),Z2231,Z2231⟩,⟨Z3222,Z7486,Z3222,Z3222⟩⟩,⟨⟨Z580,Z5683,Z580,Z580⟩,⟨Z1505,(R Z6516 u118 118),Z1505,Z1505⟩,⟨(R u112 Z2376 112),(R Z7165 u118 118),(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3721,Z7604,Z3721,Z3721⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),(R (R Z5956 u68 68) u70 70),(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u96 Z1654 96),(R (R (R Z6759 u68 68) u74 74) u118 118),(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u116 Z2673 116),(R Z7275 u74 74),(R u116 Z2673 116),(R u116 Z2673 116)⟩,⟨Z4794,Z7717,Z4794,Z4794⟩⟩,⟨⟨Z1164,Z6162,Z1164,Z1164⟩,⟨(R (R Z2029 u101 101) u119 119),(R Z6881 u68 68),(R (R Z2029 u101 101) u119 119),(R (R Z2029 u101 101) u119 119)⟩,⟨(R (R (R Z3023 u51 51) u57 57) u187 187),Z7380,(R (R (R Z3023 u51 51) u57 57) u187 187),(R (R (R Z3023 u51 51) u57 57) u187 187)⟩,Z5072⟩⟩,⟨⟨⟨(R (R (R Z323 u3 3) u5 5) u135 135),Z5455,(R (R (R Z323 u3 3) u5 5) u135 135),(R (R (R Z323 u3 3) u5 5) u135 135)⟩,⟨Z1401,(R (R Z6387 u82 82) u119 119),Z1401,Z1401⟩,⟨(R u48 Z2255 48),(R Z7078 u119 119),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨(R u48 (R u32 Z3284 32) 48),(R Z7505 u82 82),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨(R (R (R Z644 u5 5) u9 9) u141 141),Z5731,(R (R (R Z644 u5 5) u9 9) u141 141),(R (R (R Z644 u5 5) u9 9) u141 141)⟩,⟨(R u32 Z1523 32),Z6596,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u48 Z2411 48),(R (R Z7198 u74 74) u119 119),(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3832,Z7636,Z3832,Z3832⟩⟩,⟨⟨Z967,(R (R Z6014 u68 68) u119 119),Z967,Z967⟩,⟨(R (R (R (R Z1791 u3 3) u33 33) u51 51) u163 163),(R (R Z6795 u68 68) u82 82),(R (R (R (R Z1791 u3 3) u33 33) u51 51) u163 163),(R (R (R (R Z1791 u3 3) u33 33) u51 51) u163 163)⟩,⟨(R u50 Z2753 50),Z7298,(R u50 Z2753 50),(R u50 Z2753 50)⟩,⟨Z4900,Z7779,Z4900,Z4900⟩⟩,⟨⟨(R Z1200 u119 119),(R Z6226 u74 74),(R Z1200 u119 119),(R Z1200 u119 119)⟩,⟨(R u112 Z2076 112),(R (R Z6948 u70 70) u82 82),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z3052,(R Z7404 u82 82),Z3052,Z3052⟩,Z5137⟩⟩,⟨⟨⟨(R Z404 u68 68),Z5529,(R Z404 u68 68),(R Z404 u68 68)⟩,⟨(R u32 Z1432 32),Z6422,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2304,(R Z7099 u101 101),Z2304,Z2304⟩,⟨Z3434,(R (R Z7535 u82 82) u119 119),Z3434,Z3434⟩⟩,⟨⟨Z695,Z5816,Z695,Z695⟩,⟨(R u32 Z1573 32),(R Z6638 u119 119),(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u112 Z2472 112),(R Z7224 u74 74),(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3886,(R Z7666 u101 101),Z3886,Z3886⟩⟩,⟨⟨(R (R Z1036 u68 68) u82 82),(R Z6068 u70 70),(R (R Z1036 u68 68) u82 82),(R (R Z1036 u68 68) u82 82)⟩,⟨(R u116 Z1852 116),(R (R Z6825 u68 68) u119 119),(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨(R u113 Z2924 113),(R Z7319 u82 82),(R u113 Z2924 113),(R u113 Z2924 113)⟩,⟨Z4957,(R Z7802 u101 101),Z4957,Z4957⟩⟩,⟨⟨(R u96 Z1245 96),(R Z6280 u119 119),(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2143,(R (R Z6974 u70 70) u101 101),Z2143,Z2143⟩,⟨(R (R (R Z3126 u53 53) u57 57) u189 189),Z7431,(R (R (R Z3126 u53 53) u57 57) u189 189),(R (R (R Z3126 u53 53) u57 57) u189 189)⟩,Z5183⟩⟩,⟨⟨⟨(R (R (R Z536 u3 3) u9 9) u139 139),Z5585,(R (R (R Z536 u3 3) u9 9) u139 139),(R (R (R Z536 u3 3) u9 9) u139 139)⟩,⟨Z1480,Z6466,Z1480,Z1480⟩,⟨(R Z2342 u101 101),(R Z7140 u118 118),(R Z2342 u101 101),(R Z2342 u101 101)⟩,⟨Z3595,(R (R Z7559 u82 82) u118 118),Z3595,Z3595⟩⟩,⟨⟨Z749,Z5856,Z749,Z749⟩,⟨(R u96 Z1607 96),(R Z6688 u118 118),(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u113 Z2512 113),(R Z7247 u74 74),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z4754,(R Z7697 u101 101),Z4754,Z4754⟩⟩,⟨⟨Z1105,Z6120,Z1105,Z1105⟩,⟨Z1978,(R (R Z6856 u68 68) u101 101),Z1978,Z1978⟩,⟨Z2984,(R Z7349 u119 119),Z2984,Z2984⟩,⟨Z5053,(R Z7828 u119 119),Z5053,Z5053⟩⟩,⟨⟨Z1312,(R Z6320 u101 101),Z1312,Z1312⟩,⟨Z2203,(R Z7007 u70 70),Z2203,Z2203⟩,⟨Z3156,Z7460,Z3156,Z3156⟩,Z5253⟩⟩⟩,⟨⟨⟨⟨Z267,Z5303,Z267,Z267⟩,⟨Z1376,(R Z6366 u82 82),Z1376,Z1376⟩,⟨Z2236,(R Z7046 u74 74),Z2236,Z2236⟩,⟨Z3234,(R Z7490 u82 82),Z3234,Z3234⟩⟩,⟨⟨(R (R Z612 u68 68) u74 74),Z5693,(R (R Z612 u68 68) u74 74),(R (R Z612 u68 68) u74 74)⟩,⟨Z1510,Z6528,Z1510,Z1510⟩,⟨(R u112 Z2386 112),Z7170,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3759,(R Z7613 u118 118),Z3759,Z3759⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),(R Z5970 u68 68),(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u96 Z1658 96),(R (R Z6774 u68 68) u118 118),(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u116 (R Z2677 u114 114) 116),(R (R Z7284 u74 74) u118 118),(R u116 (R Z2677 u114 114) 116),(R u116 (R Z2677 u114 114) 116)⟩,⟨Z4805,(R Z7726 u118 118),Z4805,Z4805⟩⟩,⟨⟨Z1175,(R Z6174 u74 74),Z1175,Z1175⟩,⟨(R u48 Z2047 48),(R (R Z6905 u70 70) u74 74),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z3032,(R Z7390 u118 118),Z3032,Z3032⟩,Z5094⟩⟩,⟨⟨⟨(R (R Z348 u67 67) u69 69),Z5476,(R (R Z348 u67 67) u69 69),(R (R Z348 u67 67) u69 69)⟩,⟨Z1406,(R Z6394 u82 82),Z1406,Z1406⟩,⟨(R u112 Z2269 112),(R Z7082 u82 82),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨(R u112 (R u96 Z3310 96) 112),(R Z7510 u82 82),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨(R (R Z666 u69 69) u73 73),Z5742,(R (R Z666 u69 69) u73 73),(R (R Z666 u69 69) u73 73)⟩,⟨(R u32 Z1534 32),(R (R Z6612 u101 101) u118 118),(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u112 Z2431 112),(R (R Z7202 u74 74) u82 82),(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3861,(R Z7652 u101 101),Z3861,Z3861⟩⟩,⟨⟨(R (R Z985 u67 67) u81 81),(R Z6030 u70 70),(R (R Z985 u67 67) u81 81),(R (R Z985 u67 67) u81 81)⟩,⟨(R (R Z1814 u67 67) u97 97),(R (R (R Z6801 u68 68) u82 82) u118 118),(R (R Z1814 u67 67) u97 97),(R (R Z1814 u67 67) u97 97)⟩,⟨Z2797,Z7305,Z2797,Z2797⟩,⟨Z4906,(R Z7789 u118 118),Z4906,Z4906⟩⟩,⟨⟨(R u32 Z1215 32),Z6244,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169),(R (R (R Z6954 u70 70) u82 82) u118 118),(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169),(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169)⟩,⟨(R Z3078 u52 52),(R Z7409 u82 82),(R Z3078 u52 52),(R Z3078 u52 52)⟩,Z5142⟩⟩,⟨⟨⟨Z475,Z5541,Z475,Z475⟩,⟨(R u96 Z1446 96),(R Z6436 u119 119),(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2312,Z7104,Z2312,Z2312⟩,⟨Z3452,(R (R Z7539 u82 82) u101 101),Z3452,Z3452⟩⟩,⟨⟨(R Z721 u70 70),Z5826,(R Z721 u70 70),(R Z721 u70 70)⟩,⟨(R u32 Z1577 32),Z6646,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u112 Z2476 112),(R (R Z7230 u74 74) u101 101),(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z4736,Z7671,Z4736,Z4736⟩⟩,⟨⟨(R (R (R (R Z1067 u5 5) u17 17) u53 53) u149 149),(R (R Z6084 u70 70) u118 118),(R (R (R (R Z1067 u5 5) u17 17) u53 53) u149 149),(R (R (R (R Z1067 u5 5) u17 17) u53 53) u149 149)⟩,⟨(R (R (R Z1893 u5 5) u33 33) u165 165),(R Z6830 u68 68),(R (R (R Z1893 u5 5) u33 33) u165 165),(R (R (R Z1893 u5 5) u33 33) u165 165)⟩,⟨(R u113 Z2933 113),Z7334,(R u113 Z2933 113),(R u113 Z2933 113)⟩,⟨Z4962,(R (R Z7811 u101 101) u118 118),Z4962,Z4962⟩⟩,⟨⟨(R (R (R (R Z1278 u9 9) u17 17) u57 57) u153 153),Z6290,(R (R (R (R Z1278 u9 9) u17 17) u57 57) u153 153),(R (R (R (R Z1278 u9 9) u17 17) u57 57) u153 153)⟩,⟨(R Z2162 u34 34),(R Z6980 u70 70),(R Z2162 u34 34),(R Z2162 u34 34)⟩,⟨Z3132,Z7437,Z3132,Z3132⟩,Z5189⟩⟩,⟨⟨⟨Z557,Z5627,Z557,Z557⟩,⟨Z1485,(R Z6480 u119 119),Z1485,Z1485⟩,⟨(R Z2346 u101 101),Z7144,(R Z2346 u101 101),(R Z2346 u101 101)⟩,⟨Z3617,(R (R Z7563 u82 82) u119 119),Z3617,Z3617⟩⟩,⟨⟨Z765,Z5865,Z765,Z765⟩,⟨(R u32 Z1642 32),Z6702,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u50 (R u49 Z2529 49) 50),(R (R Z7261 u74 74) u119 119),(R u50 (R u49 Z2529 49) 50),(R u50 (R u49 Z2529 49) 50)⟩,⟨Z4760,Z7702,Z4760,Z4760⟩⟩,⟨⟨Z1121,Z6128,Z1121,Z1121⟩,⟨Z1990,(R (R Z6862 u68 68) u101 101),Z1990,Z1990⟩,⟨(R Z2993 u114 114),(R Z7366 u119 119),(R Z2993 u114 114),(R Z2993 u114 114)⟩,⟨Z5060,Z7832,Z5060,Z5060⟩⟩,⟨⟨Z1321,(R Z6334 u119 119),Z1321,Z1321⟩,⟨Z2209,(R (R (R Z7012 u70 70) u101 101) u119 119),Z2209,Z2209⟩,⟨Z3175,(R Z7469 u118 118),Z3175,Z3175⟩,Z5261⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z272 u2 2) u5 5) u134 134),Z5309,(R (R (R Z272 u2 2) u5 5) u134 134),(R (R (R Z272 u2 2) u5 5) u134 134)⟩,⟨Z1388,(R (R Z6372 u82 82) u101 101),Z1388,Z1388⟩,⟨Z2240,(R Z7063 u118 118),Z2240,Z2240⟩,⟨(R Z3259 u119 119),(R (R Z7496 u82 82) u118 118),(R Z3259 u119 119),(R Z3259 u119 119)⟩⟩,⟨⟨Z618,Z5702,Z618,Z618⟩,⟨Z1514,Z6574,Z1514,Z1514⟩,⟨(R u112 Z2390 112),(R (R Z7180 u74 74) u101 101),(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3763,(R (R Z7623 u118 118) u119 119),Z3763,Z3763⟩⟩,⟨⟨(R u50 Z901 50),(R Z5986 u68 68),(R u50 Z901 50),(R u50 Z901 50)⟩,⟨(R u98 (R u66 Z1756 66) 98),(R (R Z6779 u68 68) u82 82),(R u98 (R u66 Z1756 66) 98),(R u98 (R u66 Z1756 66) 98)⟩,⟨(R (R (R Z2731 u101 101) u118 118) u119 119),(R (R Z7288 u74 74) u119 119),(R (R (R Z2731 u101 101) u118 118) u119 119),(R (R (R Z2731 u101 101) u118 118) u119 119)⟩,⟨Z4848,Z7730,Z4848,Z4848⟩⟩,⟨⟨Z1186,(R Z6198 u74 74),Z1186,Z1186⟩,⟨(R u112 Z2061 112),(R Z6921 u70 70),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z3044,(R Z7394 u119 119),Z3044,Z3044⟩,Z5106⟩⟩,⟨⟨⟨Z353,Z5486,Z353,Z353⟩,⟨Z1410,Z6402,Z1410,Z1410⟩,⟨(R u112 Z2279 112),(R (R Z7087 u82 82) u101 101),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3337,(R Z7515 u82 82),Z3337,Z3337⟩⟩,⟨⟨Z671,Z5746,Z671,Z671⟩,⟨(R u96 Z1548 96),(R Z6617 u101 101),(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u112 Z2435 112),(R (R Z7208 u74 74) u82 82),(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3875,Z7657,Z3875,Z3875⟩⟩,⟨⟨Z990,(R Z6042 u70 70),Z990,Z990⟩,⟨Z1825,(R (R Z6805 u68 68) u82 82),Z1825,Z1825⟩,⟨(R (R Z2812 u51 51) u183 183),(R Z7309 u82 82),(R (R Z2812 u51 51) u183 183),(R (R Z2812 u51 51) u183 183)⟩,⟨Z4916,(R Z7793 u119 119),Z4916,Z4916⟩⟩,⟨⟨(R u96 Z1229 96),Z6252,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2121,(R (R Z6958 u70 70) u82 82),Z2121,Z2121⟩,⟨(R u116 Z3092 116),(R Z7418 u118 118),(R u116 Z3092 116),(R u116 Z3092 116)⟩,Z5146⟩⟩,⟨⟨⟨(R (R (R Z484 u2 2) u9 9) u138 138),Z5562,(R (R (R Z484 u2 2) u9 9) u138 138),(R (R (R Z484 u2 2) u9 9) u138 138)⟩,⟨(R u96 Z1456 96),Z6448,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2318,Z7115,Z2318,Z2318⟩,⟨Z3463,(R (R Z7544 u82 82) u101 101),Z3463,Z3463⟩⟩,⟨⟨Z736,Z5830,Z736,Z736⟩,⟨(R u96 Z1599 96),(R (R Z6673 u118 118) u119 119),(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u112 Z2480 112),(R Z7235 u74 74),(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z4742,(R Z7680 u118 118),Z4742,Z4742⟩⟩,⟨⟨(R (R Z1089 u69 69) u81 81),(R Z6096 u70 70),(R (R Z1089 u69 69) u81 81),(R (R Z1089 u69 69) u81 81)⟩,⟨Z1924,(R Z6838 u68 68),Z1924,Z1924⟩,⟨(R u113 Z2939 113),(R Z7339 u119 119),(R u113 Z2939 113),(R u113 Z2939 113)⟩,⟨Z4996,(R Z7815 u101 101),Z4996,Z4996⟩⟩,⟨⟨Z1293,Z6300,Z1293,Z1293⟩,⟨(R u98 Z2170 98),(R (R Z6987 u70 70) u118 118),(R u98 Z2170 98),(R u98 Z2170 98)⟩,⟨Z3145,Z7442,Z3145,Z3145⟩,Z5211⟩⟩,⟨⟨⟨(R (R Z562 u67 67) u73 73),Z5649,(R (R Z562 u67 67) u73 73),(R (R Z562 u67 67) u73 73)⟩,⟨Z1490,Z6492,Z1490,Z1490⟩,⟨(R u48 Z2351 48),(R Z7151 u101 101),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3654,Z7567,Z3654,Z3654⟩⟩,⟨⟨Z772,(R Z5879 u70 70),Z772,Z772⟩,⟨(R u96 Z1646 96),Z6712,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u116 (R u113 Z2604 113) 116),(R (R Z7265 u74 74) u101 101),(R u116 (R u113 Z2604 113) 116),(R u116 (R u113 Z2604 113) 116)⟩,⟨Z4769,(R (R Z7707 u101 101) u118 118),Z4769,Z4769⟩⟩,⟨⟨(R (R (R Z1146 u70 70) u82 82) u118 118),(R Z6140 u101 101),(R (R (R Z1146 u70 70) u82 82) u118 118),(R (R (R Z1146 u70 70) u82 82) u118 118)⟩,⟨Z2002,(R Z6867 u68 68),Z2002,Z2002⟩,⟨(R Z2998 u114 114),(R Z7370 u101 101),(R Z2998 u114 114),(R Z2998 u114 114)⟩,⟨Z5064,(R Z7847 u118 118),Z5064,Z5064⟩⟩,⟨⟨Z1340,Z6344,Z1340,Z1340⟩,⟨Z2219,(R (R Z7017 u70 70) u118 118),Z2219,Z2219⟩,⟨Z3182,Z7473,Z3182,Z3182⟩,Z5265⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29952 ok29952)
