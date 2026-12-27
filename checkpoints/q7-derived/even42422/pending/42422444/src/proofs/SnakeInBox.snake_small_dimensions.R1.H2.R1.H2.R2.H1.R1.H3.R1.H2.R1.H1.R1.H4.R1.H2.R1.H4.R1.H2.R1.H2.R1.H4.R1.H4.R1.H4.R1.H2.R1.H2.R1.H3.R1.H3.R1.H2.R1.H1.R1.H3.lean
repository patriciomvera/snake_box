import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1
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
private def s23773 : Store4 := (node (node (node (node (node (node (lf 22541666230281) (lf 9298122869240100470812) (lf 22541666230281) (lf 22541666230281)) (node (lf 8523341871) (lf 9298276025712291807322) (lf 8523341871) (lf 8523341871)) (node (lf 729169) (lf 1098987168514752524) (lf 729169) (lf 729169)) (node (lf 3252619) (lf 1044950569250865202) (lf 3252619) (lf 3252619))) (node (node (lf 10330573028833030774792) (lf 7822239234749645635624) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 1044953874766045382) (lf 1157536165243994138) (lf 1044953874766045382) (lf 1044953874766045382)) (node (lf 7315742795) (lf 747682203089272858) (lf 7315742795) (lf 7315742795)) (lf 3547567)) (node (node (lf 127005338443943) (lf 9297978763947629002798) (lf 127005338443943) (lf 127005338443943)) (node (lf 16174948559) (lf 1157560357721391178) (lf 16174948559) (lf 16174948559)) (node (lf 16846332147) (lf 9003074042152501477402) (lf 16846332147) (lf 16846332147)) (lf 3277173)) (node (node (lf 1482805) (lf 8855419042361449857082) (lf 1482805) (lf 1482805)) (node (lf 14564384921) (lf 16375513096) (lf 14564384921) (lf 14564384921)) (node (lf 9445854496202495295672) (lf 8560235097389424853030) (lf 9445854496202495295672) (lf 9445854496202495295672)) (lf 7379400274593406222360))) (node (node (node (lf 43432789811215) (lf 8043555122140730982430) (lf 43432789811215) (lf 43432789811215)) (node (lf 1056825) (lf 10805084168) (lf 1056825) (lf 1056825)) (node (lf 9445732885817342951584) (lf 6125012664882062114830) (lf 9445732885817342951584) (lf 9445732885817342951584)) (node (lf 3326221) (lf 1044946171204288580) (lf 3326221) (lf 3326221))) (node (node (lf 120409073885339) (lf 9150512894450206359592) (lf 120409073885339) (lf 120409073885339)) (node (lf 1679437) (lf 1157533967026012198) (lf 1679437) (lf 1679437)) (node (lf 13429788193594314408012) (lf 7748380193164053757978) (lf 13429788193594314408012) (lf 13429788193594314408012)) (lf 3162443)) (node (node (lf 101166882300070) (lf 9298113871936450363438) (lf 101166882300070) (lf 101166882300070)) (node (lf 120410953392339) (lf 1126035157578367094) (lf 120410953392339) (lf 120410953392339)) (node (lf 13724936101522781667380) (lf 15838576676) (lf 13724936101522781667380) (lf 13724936101522781667380)) (lf 3244411)) (node (node (lf 8120639543) (lf 9150539933640156676168) (lf 8120639543) (lf 8120639543)) (node (lf 138003676356819) (lf 945864778902454280) (lf 138003676356819) (lf 138003676356819)) (node (lf 140204713140459) (lf 13556596804) (lf 140204713140459) (lf 140204713140459)) (lf 8043681219631762702360))) (node (node (node (lf 26939175854089) (lf 8043699237328807100446) (lf 26939175854089) (lf 26939175854089)) (node (lf 2105505) (lf 17247272972) (lf 2105505) (lf 2105505)) (node (lf 15638257831) (lf 9224119712466432475150) (lf 15638257831) (lf 15638257831)) (node (lf 3408159) (lf 9224281872839343685702) (lf 3408159) (lf 3408159))) (node (node (lf 34636696870927) (lf 6862972516317008347180) (lf 34636696870927) (lf 34636696870927)) (node (lf 129757137731789) (lf 17248993398) (lf 129757137731789) (lf 129757137731789)) (node (lf 8523751531) (lf 84666959151130) (lf 8523751531) (lf 8523751531)) (lf 3375457)) (node (node (lf 129754989985965) (lf 9298239976024551850036) (lf 129754989985965) (lf 129754989985965)) (node (lf 16443416787) (lf 1062927584632881160) (lf 16443416787) (lf 16443416787)) (node (lf 69827109511223) (lf 1098989367538040868) (lf 69827109511223) (lf 69827109511223)) (lf 7379382255796850196496)) (node (node (lf 67624193450011) (lf 8855401037858544992332) (lf 67624193450011) (lf 67624193450011)) (node (lf 6241820701) (lf 84666958954508) (lf 6241820701) (lf 6241820701)) (node (lf 68727329366109) (lf 129755928952906) (lf 68727329366109) (lf 68727329366109)) (lf 6715371533333206204444))) (node (node (node (lf 1482909) (lf 9298140884738121613342) (lf 1482909) (lf 1482909)) (node (lf 127008023060679) (lf 141303753916428) (lf 127008023060679) (lf 127008023060679)) (node (lf 136904835915945) (lf 1107963581577969678) (lf 136904835915945) (lf 136904835915945)) (node (lf 3506477) (lf 9076897073632771997770) (lf 3506477) (lf 3506477))) (node (node (lf 1319069) (lf 8855355984270085161004) (lf 1319069) (lf 1319069)) (node (lf 122609439694991) (lf 141303619682372) (lf 122609439694991) (lf 122609439694991)) (node (lf 132507057856689) (lf 8560181047596826542106) (lf 132507057856689) (lf 132507057856689)) (lf 3342697)) (node (node (lf 3288670225) (lf 9371909859828724056118) (lf 3288670225) (lf 3288670225)) (node (lf 14967038151) (lf 91262015537160) (lf 14967038151) (lf 14967038151)) (node (lf 9372063017957968232630) (lf 134151559610406) (lf 9372063017957968232630) (lf 9372063017957968232630)) (lf 7379508356586416799760)) (node (node (lf 12685107373) (lf 9298239990318203011150) (lf 12685107373) (lf 12685107373)) (node (lf 6376054815) (lf 13556596748) (lf 6376054815) (lf 6376054815)) (node (lf 115457138711704186634616894) (lf 108856349327410) (lf 115457138711704186634616894) (lf 115457138711704186634616894)) (lf 8855256896282189807644)))) (node (node (node (node (lf 1188989885655154697) (lf 9371927859933582409756) (lf 1188989885655154697) (lf 1188989885655154697)) (node (lf 12819325087) (lf 9372063014101892137072) (lf 12819325087) (lf 12819325087)) (node (lf 1827025) (lf 1126010965704917004) (lf 1827025) (lf 1827025)) (node (lf 3449251) (lf 1126015363751493682) (lf 3449251) (lf 3449251))) (node (node (lf 2080612379) (lf 9371765736944066543656) (lf 2080612379) (lf 2080612379)) (node (lf 12175328519692063703115) (lf 2105380) (lf 12175328519692063703115) (lf 12175328519692063703115)) (node (lf 16846266603) (lf 891797393312612378) (lf 16846266603) (lf 16846266603)) (lf 3260741)) (node (node (lf 126456052383911) (lf 7600959373956556062766) (lf 126456052383911) (lf 126456052383911)) (node (lf 14027432081) (lf 1157559258746617938) (lf 14027432081) (lf 14027432081)) (node (lf 16846315731) (lf 9224480007033692536858) (lf 16846315731) (lf 16846315731)) (lf 3252619)) (node (node (lf 134153036562613) (lf 9150666026733141884986) (lf 134153036562613) (lf 134153036562613)) (node (lf 14564270233) (lf 108856349179912) (lf 14564270233) (lf 14564270233)) (node (lf 69827377979483) (lf 9224471006431507546150) (lf 69827377979483) (lf 69827377979483)) (lf 8043492068447412797464))) (node (node (node (lf 1216014783430770703) (lf 7379517371482252951582) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 1564849) (lf 141300800765960) (lf 1564849) (lf 1564849)) (node (lf 1925349) (lf 9529753614) (lf 1925349) (lf 1925349)) (node (lf 3440913) (lf 1044950569250865220) (lf 3440913) (lf 3440913))) (node (node (lf 981886983952629915) (lf 8855392010868080934952) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 59928551710733) (lf 1157562554328760358) (lf 59928551710733) (lf 59928551710733)) (node (lf 132507057873069) (lf 9076545766473557393434) (lf 132507057873069) (lf 132507057873069)) (lf 3342667)) (node (node (lf 1044936280432255142) (lf 9298122879135705120814) (lf 1044936280432255142) (lf 1044936280432255142)) (node (lf 119861130461395) (lf 98312) (lf 119861130461395) (lf 119861130461395)) (node (lf 136905641074869) (lf 108856349179940) (lf 136905641074869) (lf 136905641074869)) (lf 3391869)) (node (node (lf 3825541145) (lf 9150548940839411433544) (lf 3825541145) (lf 3825541145)) (node (lf 138003676356763) (lf 1098989367538040840) (lf 138003676356763) (lf 138003676356763)) (node (lf 140204578660539) (lf 16375513156) (lf 140204578660539) (lf 140204578660539)) (lf 9298239960631389061144))) (node (node (node (lf 82209907429036952849055752) (lf 9298086841542593069086) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 178125984563269) (lf 10804936716) (lf 178125984563269) (lf 178125984563269)) (node (lf 1108013067185733798) (lf 111060204470286) (lf 1108013067185733798) (lf 1108013067185733798)) (node (lf 3195173) (lf 9224434995226674561094) (lf 3195173) (lf 3195173))) (node (node (lf 10551960982613844549646) (lf 9371765739143089799212) (lf 10551960982613844549646) (lf 10551960982613844549646)) (node (lf 5302214727) (lf 141302814277682) (lf 5302214727) (lf 5302214727)) (node (lf 8523751471) (lf 1062934181702942746) (lf 8523751471) (lf 8523751471)) (lf 3490145)) (node (node (lf 97318524477583) (lf 8855337975369133785142) (lf 97318524477583) (lf 97318524477583)) (node (lf 1761367) (lf 84664811470856) (lf 1761367) (lf 1761367)) (node (lf 13798732086666477846582) (lf 1062964968028782628) (lf 13798732086666477846582) (lf 13798732086666477846582)) (lf 7822122127965194256400)) (node (node (lf 104466222637210) (lf 9150666036628746534988) (lf 104466222637210) (lf 104466222637210)) (node (lf 14832853197) (lf 1125984577425457164) (lf 14832853197) (lf 14832853197)) (node (lf 114852675792889672121417788) (lf 127557442535506) (lf 114852675792889672121417788) (lf 114852675792889672121417788)) (lf 8043537106642709839900))) (node (node (node (lf 116560313417880) (lf 9372080983420424912926) (lf 116560313417880) (lf 116560313417880)) (node (lf 126458200178887) (lf 945844441963970574) (lf 126458200178887) (lf 126458200178887)) (node (lf 136905372803241) (lf 1125977980356034574) (lf 136905372803241) (lf 136905372803241)) (node (lf 3309875) (lf 9003074072938827055186) (lf 3309875) (lf 3309875))) (node (node (lf 1315079681447624741) (lf 8855364991469339918380) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 999913480378728590) (lf 945864778902454305) (lf 999913480378728590) (lf 999913480378728590)) (node (lf 1990771) (lf 9224263834251578359834) (lf 1990771) (lf 1990771)) (lf 3211631)) (node (node (lf 11879702697) (lf 9372080996614564446262) (lf 11879702697) (lf 11879702697)) (node (lf 5973401673) (lf 11140382728) (lf 5973401673) (lf 5973401673)) (node (lf 2039929) (lf 891803990382493734) (lf 2039929) (lf 2039929)) (lf 7527172381168909221904)) (node (node (lf 16980091061) (lf 9298122900026426048596) (lf 16980091061) (lf 16980091061)) (node (lf 14967070935) (lf 16509747212) (lf 14967070935) (lf 14967070935)) (node (lf 9445881521099733975230) (lf 129749620391986) (lf 9445881521099733975230) (lf 9445881521099733975230)) (lf 9371783744745506291740)))) (node (node (node (node (lf 42333143965709) (lf 6420223629252828135454) (lf 42333143965709) (lf 42333143965709)) (node (lf 17114325175) (lf 17247535137) (lf 17114325175) (lf 17114325175)) (node (lf 1810641) (lf 1126015363751493644) (lf 1810641) (lf 1810641)) (node (lf 3383707) (lf 1099008059235991602) (lf 3383707) (lf 3383707))) (node (node (lf 6107144219) (lf 8855337967672552390696) (lf 6107144219) (lf 6107144219)) (node (lf 120410416455883) (lf 141300800765988) (lf 120410416455883) (lf 120410416455883)) (node (lf 1941613) (lf 1062934181702828058) (lf 1941613) (lf 1941613)) (lf 3211591)) (node (node (lf 57727112241189) (lf 9371846805035894243374) (lf 57727112241189) (lf 57727112241189)) (node (lf 1728595) (lf 1157559260223012968) (lf 1728595) (lf 1728595)) (node (lf 66528306159669) (lf 1107976775717404708) (lf 66528306159669) (lf 66528306159669)) (lf 3408249)) (node (node (lf 12416639143) (lf 8855355999663247949896) (lf 12416639143) (lf 12416639143)) (node (lf 67626072694811) (lf 129749620244488) (lf 67626072694811) (lf 67626072694811)) (node (lf 68727731871803) (lf 13556596786) (lf 68727731871803) (lf 68727731871803)) (lf 6862963498122637312024))) (node (node (node (lf 113260302041231) (lf 8043618172535514284062) (lf 113260302041231) (lf 113260302041231)) (node (lf 1548465) (lf 141303082745864) (lf 1548465) (lf 1548465)) (node (lf 1990891) (lf 1098956382188896270) (lf 1990891) (lf 1990891)) (node (lf 3375385) (lf 1126029657402867780) (lf 3375385) (lf 3375385))) (node (node (lf 51129237069837) (lf 9150548923247225389096) (lf 51129237069837) (lf 51129237069837)) (node (lf 100344827939109294114947084) (lf 13288874054) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 139104127590605) (lf 108861986488346) (lf 139104127590605) (lf 139104127590605)) (lf 3391829)) (node (node (lf 59927477723173) (lf 9298276001523035996206) (lf 59927477723173) (lf 59927477723173)) (node (lf 1744981) (lf 134148203315208) (lf 1744981) (lf 1744981)) (node (lf 9298276040563618382004) (lf 111055641018404) (lf 9298276040563618382004) (lf 9298276040563618382004)) (lf 3506557)) (node (node (lf 12416639145) (lf 9298239987019668127816) (lf 12416639145) (lf 12416639145)) (node (lf 138003407790235) (lf 1098993765584617480) (lf 138003407790235) (lf 138003407790235)) (node (lf 9372081034554964132026) (lf 115462009143366) (lf 9372081034554964132026) (lf 9372081034554964132026)) (lf 6715326497336932417564))) (node (node (node (lf 417819) (lf 8855392005370522796062) (lf 417819) (lf 417819)) (node (lf 47834058006599) (lf 108862456250380) (lf 47834058006599) (lf 47834058006599)) (node (lf 62129453998121) (lf 135249460641806) (lf 62129453998121) (lf 62129453998121)) (node (lf 3326245) (lf 9002956974950468698186) (lf 3326245) (lf 3326245))) (node (node (lf 122606218076303) (lf 7896044227642150830124) (lf 122606218076303) (lf 122606218076303)) (node (lf 5302214671) (lf 141304022384690) (lf 5302214671) (lf 5302214671)) (node (lf 1648386740367212622) (lf 909811792090791962) (lf 1648386740367212622) (lf 1648386740367212622)) (lf 3195235)) (node (node (lf 96768768655502) (lf 7822347328837284118582) (lf 96768768655502) (lf 96768768655502)) (node (lf 119311441748167) (lf 891797393312530440) (lf 119311441748167) (lf 119311441748167)) (node (lf 140204444672215) (lf 1126027458379579428) (lf 140204444672215) (lf 140204444672215)) (lf 8043492064049366286352)) (node (node (lf 4094124061) (lf 9372081008709192351820) (lf 4094124061) (lf 4094124061)) (node (lf 16980353237) (lf 11140382732) (lf 16980353237) (lf 16980353237)) (node (lf 9445872513900345000124) (lf 137453047332946) (lf 9445872513900345000124) (lf 9445872513900345000124)) (lf 7379472334386467536924))) (node (node (node (lf 14429905055) (lf 7600842277067709333544) (lf 14429905055) (lf 14429905055)) (node (lf 57729259986953) (lf 1107974028549603342) (lf 57729259986953) (lf 57729259986953)) (node (lf 9150666052579048063144) (lf 9224281842053018107918) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3424567) (lf 9224480037820018114642) (lf 3424567) (lf 3424567))) (node (node (lf 1368103) (lf 9298140892434703007788) (lf 1368103) (lf 1368103)) (node (lf 7583965263) (lf 1157552660871446598) (lf 7583965263) (lf 7583965263)) (node (lf 7852679219) (lf 8560235090792355086362) (lf 7852679219) (lf 7852679219)) (lf 3309935)) (node (node (lf 16174686381) (lf 9150485882748046737466) (lf 16174686381) (lf 16174686381)) (node (lf 8120901717) (lf 1098969576328445960) (lf 8120901717) (lf 8120901717)) (node (lf 113643749955257345633878072) (lf 1098969576328544294) (lf 113643749955257345633878072) (lf 113643749955257345633878072)) (lf 8855337954478412857360)) (node (node (lf 4228341815) (lf 9372081013107238862932) (lf 4228341815) (lf 4228341815)) (node (lf 14967038159) (lf 135247849472012) (lf 14967038159) (lf 14967038159)) (node (lf 1056895) (lf 909835981346619442) (lf 1056895) (lf 1056895)) (lf 7822347314543632957468)))) (node (node (node (node (lf 1207006484530069517) (lf 8043537107742221467678) (lf 1207006484530069517) (lf 1207006484530069517)) (node (lf 516153) (lf 17247076360) (lf 516153) (lf 516153)) (node (lf 2105561) (lf 1099008059235991564) (lf 2105561) (lf 2105561)) (node (lf 3326217) (lf 1126035154961088562) (lf 3326217) (lf 3326217))) (node (node (lf 50031738740763) (lf 9298077839840896450600) (lf 50031738740763) (lf 50031738740763)) (node (lf 119860593524939) (lf 141303753916452) (lf 119860593524939) (lf 119860593524939)) (node (lf 68727060930637) (lf 91269800181786) (lf 68727060930637) (lf 68727060930637)) (lf 3342663)) (node (node (lf 57727112224777) (lf 9150512897748741242926) (lf 57727112224777) (lf 57727112224777)) (node (lf 6107619411) (lf 1157560360003092588) (lf 6107619411) (lf 6107619411)) (node (lf 66528305913909) (lf 13288128548) (lf 66528305913909) (lf 66528305913909)) (lf 3506553)) (node (node (lf 16577388711) (lf 9298086864632337252424) (lf 16577388711) (lf 16577388711)) (node (lf 121510733439131) (lf 115454224400392) (lf 121510733439131) (lf 121510733439131)) (node (lf 114248139091603013227069498) (lf 16375513138) (lf 114248139091603013227069498) (lf 114248139091603013227069498)) (lf 9371765728147973521432))) (node (node (node (lf 1187857) (lf 7896107270340352737310) (lf 1187857) (lf 1187857)) (node (lf 1515681) (lf 137449758998536) (lf 1515681) (lf 1515681)) (node (lf 16443613413) (lf 747675606824828942) (lf 16443613413) (lf 16443613413)) (node (lf 3375389) (lf 8560199086184591867974) (lf 3375389) (lf 3375389))) (node (node (lf 10478164998020239958028) (lf 9298239969427482083368) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 120960239378634) (lf 17248698450) (lf 120960239378634) (lf 120960239378634)) (node (lf 8855504637150434525356) (lf 129752707727386) (lf 8855504637150434525356) (lf 8855504637150434525356)) (lf 3539285)) (node (node (lf 129754989985965) (lf 8043618184630142189620) (lf 129754989985965) (lf 129754989985965)) (node (lf 134704738771155) (lf 78069889089544) (lf 134704738771155) (lf 134704738771155)) (node (lf 2023543) (lf 1126008766681628708) (lf 2023543) (lf 2023543)) (lf 3408255)) (node (node (lf 12416524441) (lf 9372081006510169096264) (lf 12416524441) (lf 12416524441)) (node (lf 9224371956933029609626) (lf 9529573388) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 68727732084845) (lf 135253218738246) (lf 68727732084845) (lf 68727732084845)) (lf 7895918118056491204636))) (node (node (node (lf 12147990681) (lf 9298122870339612098590) (lf 12147990681) (lf 12147990681)) (node (lf 179226167279687) (lf 127554154201100) (lf 179226167279687) (lf 179226167279687)) (node (lf 1621357445551554600) (lf 909805195020877838) (lf 1621357445551554600) (lf 1621357445551554600)) (node (lf 3309863) (lf 9224416983027188301898) (lf 3309863) (lf 3309863))) (node (node (lf 270365) (lf 9297996777246626889772) (lf 270365) (lf 270365)) (node (lf 114912858300559) (lf 141301337702468) (lf 114912858300559) (lf 114912858300559)) (node (lf 7584194665) (lf 1107970178647883802) (lf 7584194665) (lf 7584194665)) (lf 3342691)) (node (node (lf 1450033) (lf 8855392018564662329398) (lf 1450033) (lf 1450033)) (node (lf 14967038163) (lf 1062934181702746120) (lf 14967038163) (lf 14967038163)) (node (lf 136905775308983) (lf 108862791794726) (lf 136905775308983) (lf 136905775308983)) (lf 6862963493724590800912)) (node (node (lf 4094009373) (lf 9298122896727891165262) (lf 4094009373) (lf 4094009373)) (node (lf 6376087631) (lf 1125991174495322124) (lf 6376087631) (lf 6376087631)) (node (lf 8523833463) (lf 135255768875116) (lf 8523833463) (lf 8523833463)) (lf 7895990175650529263644))) (node (node (node (lf 14362787992) (lf 9150368779262130241576) (lf 14362787992) (lf 14362787992)) (node (lf 128107132035271) (lf 141297579343898) (lf 128107132035271) (lf 128107132035271)) (node (lf 9150666052578913616040) (lf 9076861011850404134926) (lf 9150666052578913616040) (lf 9150666052578913616040)) (node (lf 3440961) (lf 9224480052113669275756) (lf 3440961) (lf 3440961))) (node (node (lf 161631296618535) (lf 7600878309163263246382) (lf 161631296618535) (lf 161631296618535)) (node (lf 7583965257) (lf 1157540566511796298) (lf 7583965257) (lf 7583965257)) (node (lf 8255332435) (lf 8707908122574102265882) (lf 8255332435) (lf 8255332435)) (lf 3482023)) (node (node (lf 3959857203) (lf 9371873833230728282170) (lf 3959857203) (lf 3959857203)) (node (lf 8120901657) (lf 13556596744) (lf 8120901657) (lf 8120901657)) (node (lf 136905641107641) (lf 1107976775717650470) (lf 136905641107641) (lf 136905641107641)) (lf 9298113855443775946768)) (node (node (lf 4228309039) (lf 9372062999808240975958) (lf 4228309039) (lf 4228309039)) (node (lf 17114587295) (lf 127550328700940) (lf 17114587295) (lf 17114587295)) (node (lf 2105599) (lf 1062960569982206002) (lf 2105599) (lf 2105599)) (lf 7896161312436369653788))))) (node (node (node (node (node (lf 40133852274697) (lf 8855419025868775440412) (lf 40133852274697) (lf 40133852274697)) (node (lf 8523341855) (lf 9372063002007264231514) (lf 8523341855) (lf 8523341855)) (node (lf 106390194915959185433296928) (lf 945866977925742604) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3318163) (lf 1062964968028782642) (lf 3318163) (lf 3318163))) (node (node (lf 10330573028833030774792) (lf 8855256902879259574312) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 127557846040777) (lf 1157540563290570778) (lf 127557846040777) (lf 127557846040777)) (node (lf 1007723) (lf 10335059994) (lf 1007723) (lf 1007723)) (lf 3178821)) (node (node (lf 127005875314855) (lf 9371765740242601426990) (lf 127005875314855) (lf 127005875314855)) (node (lf 14027448465) (lf 1157562556744679498) (lf 14027448465) (lf 14027448465)) (node (lf 16443662547) (lf 9076861018447473901594) (lf 16443662547) (lf 16443662547)) (lf 3309941)) (node (node (lf 64324987412517) (lf 9150566947541339553850) (lf 64324987412517) (lf 64324987412517)) (node (lf 14564368585) (lf 16509747208) (lf 14564368585) (lf 14564368585)) (node (lf 2056315) (lf 9002956955159259398182) (lf 2056315) (lf 2056315)) (lf 8043483061248158040088))) (node (node (node (lf 43433863553039) (lf 7379481342685233922078) (lf 43433863553039) (lf 43433863553039)) (node (lf 1056817) (lf 17247535112) (lf 1056817) (lf 1056817)) (node (lf 942187) (lf 84671925010446) (lf 942187) (lf 942187)) (node (lf 3244303) (lf 1062960569982206020) (lf 3244303) (lf 3244303))) (node (node (lf 120409073901723) (lf 9298086847040151207976) (lf 120409073901723) (lf 120409073901723)) (node (lf 51132458688581) (lf 1157552658723962918) (lf 51132458688581) (lf 51132458688581)) (node (lf 13429788193594314407980) (lf 8560036932408750424090) (lf 13429788193594314407980) (lf 13429788193594314407980)) (lf 3195211)) (node (node (lf 1044936280432255142) (lf 9371900848231422787630) (lf 1044936280432255142) (lf 1044936280432255142)) (node (lf 133605092925651) (lf 1157562559697469558) (lf 133605092925651) (lf 133605092925651)) (node (lf 139104933028053) (lf 16375513124) (lf 139104933028053) (lf 139104933028053)) (lf 3277179)) (node (node (lf 3825639465) (lf 9298113886230101524552) (lf 3825639465) (lf 3825639465)) (node (lf 122610245066907) (lf 945866977925742600) (lf 122610245066907) (lf 122610245066907)) (node (lf 139105067229371) (lf 14093533252) (lf 139105067229371) (lf 139105067229371)) (lf 9298059816646293913624))) (node (node (node (lf 44531361898505) (lf 9298077834343338311710) (lf 44531361898505) (lf 44531361898505)) (node (lf 9445588753034933305504) (lf 91270269943820) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 16577781959) (lf 9529868302) (lf 16577781959) (lf 16577781959)) (node (lf 3440927) (lf 8560235114981610897478) (lf 3440927) (lf 3440927))) (node (node (lf 52231030431771) (lf 7527055302971760164908) (lf 52231030431771) (lf 52231030431771)) (node (lf 1695823) (lf 17249026170) (lf 1695823) (lf 1695823)) (node (lf 7584178255) (lf 891797393312727066) (lf 7584178255) (lf 7584178255)) (lf 3408225)) (node (node (lf 1433647) (lf 9372026952319524274228) (lf 1433647) (lf 1433647)) (node (lf 16443449557) (lf 1098956382188716040) (lf 16443449557) (lf 16443449557)) (node (lf 66528440148023) (lf 1107996566926999588) (lf 66528440148023) (lf 66528440148023)) (lf 7822104113566684741648)) (node (node (lf 67623924949019) (lf 9298122895628379537484) (lf 67623924949019) (lf 67623924949019)) (node (lf 6241755165) (lf 891797393312530444) (lf 6241755165) (lf 6241755165)) (node (lf 68727329366077) (lf 134153975529546) (lf 68727329366077) (lf 68727329366077)) (lf 7379454319987958022172))) (node (node (node (lf 1745053) (lf 9371927861033094037534) (lf 1745053) (lf 1745053)) (node (lf 117661570236615) (lf 725164211931660302) (lf 117661570236615) (lf 117661570236615)) (node (lf 128108608430249) (lf 1125977980355887118) (lf 128108608430249) (lf 128108608430249)) (node (lf 3162419) (lf 9224471026222716846154) (lf 3162419) (lf 3162419))) (node (node (lf 1319065) (lf 9150503889449974857772) (lf 1319065) (lf 1319065)) (node (lf 122609439662223) (lf 141303753916484) (lf 122609439662223) (lf 122609439662223)) (node (lf 1153054011597390000) (lf 8707755000186771390490) (lf 1153054011597390000) (lf 1153054011597390000)) (lf 3178861)) (node (node (lf 7583703081) (lf 9150666024534118629430) (lf 7583703081) (lf 7583703081)) (node (lf 16577650887) (lf 294920) (lf 16577650887) (lf 16577650887)) (node (lf 9150697582724241866934) (lf 135251071254566) (lf 9150697582724241866934) (lf 9150697582724241866934)) (lf 7379517363785671557136)) (node (node (lf 12685107357) (lf 9298276019115222040654) (lf 12685107357) (lf 12685107357)) (node (lf 8523604047) (lf 14093533196) (lf 8523604047) (lf 8523604047)) (node (lf 140204578889951) (lf 111055641018418) (lf 140204578889951) (lf 140204578889951)) (lf 9371765730346996776988)))) (node (node (node (node (lf 1188989886728896521) (lf 9298239962830412316700) (lf 1188989886728896521) (lf 1188989886728896521)) (node (lf 17114325179) (lf 9372081028500401651824) (lf 17114325179) (lf 17114325179)) (node (lf 2105567) (lf 1044950569250865164) (lf 2105567) (lf 2105567)) (node (lf 3482023) (lf 1099005860212703282) (lf 3482023) (lf 3482023))) (node (node (lf 32437673631771) (lf 8043618178033072422952) (lf 32437673631771) (lf 32437673631771)) (node (lf 1486246156383649867) (lf 17247387684) (lf 1486246156383649867) (lf 1486246156383649867)) (node (lf 15906726091) (lf 909811792090529818) (lf 15906726091) (lf 15906726091)) (lf 3293509)) (node (node (lf 126456052433063) (lf 8855337970971087274030) (lf 126456052433063) (lf 126456052433063)) (node (lf 16174948553) (lf 1157560358258262098) (lf 16174948553) (lf 16174948553)) (node (lf 1126035163149394130) (lf 91264028819492) (lf 1126035163149394130) (lf 1126035163149394130)) (lf 3277175)) (node (node (lf 1499191) (lf 9298239979323086733370) (lf 1499191) (lf 1499191)) (node (lf 16711884953) (lf 111055640870920) (lf 16711884953) (lf 16711884953)) (node (lf 69827377979451) (lf 9224480013630762303526) (lf 69827377979451) (lf 69827377979451)) (lf 7379454317788934766616))) (node (node (node (lf 113811198713999) (lf 7600878300367170224158) (lf 113811198713999) (lf 113811198713999)) (node (lf 1564833) (lf 141301337702408) (lf 1564833) (lf 1564833)) (node (lf 1990885) (lf 78068681310222) (lf 1990885) (lf 1990885)) (node (lf 3457297) (lf 1126015363751493700) (lf 3457297) (lf 3457297))) (node (node (lf 119859250954395) (lf 9298113868637915480104) (lf 119859250954395) (lf 119859250954395)) (node (lf 59928820162629) (lf 1318962) (lf 59928820162629) (lf 59928820162629)) (node (lf 139104396091597) (lf 9224119719063502241818) (lf 139104396091597) (lf 139104396091597)) (lf 3457357)) (node (node (lf 127555698294953) (lf 9371909855430677545006) (lf 127555698294953) (lf 127555698294953)) (node (lf 133055269994707) (lf 3355541512) (lf 133055269994707) (lf 133055269994707)) (node (lf 134705544077493) (lf 111055640870948) (lf 134705544077493) (lf 134705544077493)) (lf 3416479)) (node (node (lf 8120639529) (lf 9298122893429356281928) (lf 8120639529) (lf 8120639529)) (node (lf 138003407855819) (lf 1126010965704917000) (lf 138003407855819) (lf 138003407855819)) (node (lf 9372081034555501134042) (lf 16509747268) (lf 9372081034555501134042) (lf 9372081034555501134042)) (lf 9372026936926361485336))) (node (node (node (lf 936845490254913678) (lf 9371873817837565493278) (lf 936845490254913678) (lf 936845490254913678)) (node (lf 178126521434181) (lf 17247387660) (lf 178126521434181) (lf 178126521434181)) (node (lf 1908841) (lf 115458251046926) (lf 1908841) (lf 1908841)) (node (lf 3227941) (lf 9076897071433748742214) (lf 3227941) (lf 3227941))) (node (node (lf 10671579279) (lf 7379535393577343860780) (lf 10671579279) (lf 10671579279)) (node (lf 43435743043599) (lf 141303082745906) (lf 43435743043599) (lf 43435743043599)) (node (lf 7583948847) (lf 1107970178647736346) (lf 7583948847) (lf 7583948847)) (lf 3514795)) (node (node (lf 105015105872015) (lf 9150485880549023481910) (lf 105015105872015) (lf 105015105872015)) (node (lf 65426781003847) (lf 747682203089190920) (lf 65426781003847) (lf 65426781003847)) (node (lf 13798705064518622036022) (lf 1098993765584617508) (lf 13798705064518622036022) (lf 13798705064518622036022)) (lf 8855139796094808195088)) (node (node (lf 137451705696443) (lf 9298239989218691383372) (lf 137451705696443) (lf 137451705696443)) (node (lf 16980353243) (lf 294924) (lf 16980353243) (lf 16980353243)) (node (lf 114852675792886373586534460) (lf 129756465823826) (lf 114852675792886373586534460) (lf 114852675792886373586534460)) (lf 9297915703657241051164))) (node (node (node (lf 12282224793) (lf 8855211866882985787432) (lf 12282224793) (lf 12282224793)) (node (lf 1646665) (lf 1044923633766301710) (lf 1646665) (lf 1646665)) (node (lf 132506789159081) (lf 9076689875064563744782) (lf 132506789159081) (lf 132506789159081)) (node (lf 3326259) (lf 9224435001823744327762) (lf 3326259) (lf 3326259))) (node (node (lf 160531650773029) (lf 9298086849239174463532) (lf 160531650773029) (lf 160531650773029)) (node (lf 999913480378695822) (lf 945864782056669254) (lf 999913480378695822) (lf 999913480378695822)) (node (lf 7986913395) (lf 8560199061995336056858) (lf 7986913395) (lf 7986913395)) (lf 3244399)) (node (node (lf 11879702673) (lf 7527172404258653405242) (lf 11879702673) (lf 11879702673)) (node (lf 8120901719) (lf 91262820859912) (lf 8120901719) (lf 8120901719)) (node (lf 66528440393833) (lf 909818389160411174) (lf 66528440393833) (lf 66528440393833)) (lf 7600959357463881646096)) (node (node (lf 12684992669) (lf 9298239993616737894484) (lf 12684992669) (lf 12684992669)) (node (lf 14967070927) (lf 16778215436) (lf 14967070927) (lf 14967070927)) (node (lf 1153061709118423230) (lf 134148203774002) (lf 1153061709118423230) (lf 1153061709118423230)) (lf 7527172387765978988572)))) (node (node (node (node (lf 42334217707533) (lf 7379454321087469649950) (lf 42334217707533) (lf 42334217707533)) (node (lf 12819226783) (lf 141300800765985) (lf 12819226783) (lf 12819226783)) (node (lf 2105565) (lf 1062977062656868364) (lf 2105565) (lf 2105565)) (node (lf 3178761) (lf 1108015258624950322) (lf 3178761) (lf 3178761))) (node (node (lf 50031738724379) (lf 9298059825442386935848) (lf 50031738724379) (lf 50031738724379)) (node (lf 129207314784459) (lf 141301337702436) (lf 129207314784459) (lf 129207314784459)) (node (lf 68726792478797) (lf 1098962979258662938) (lf 68726792478797) (lf 68726792478797)) (lf 3227975)) (node (node (lf 57727112241161) (lf 9298077843139431333934) (lf 57727112241161) (lf 57727112241161)) (node (lf 5839167571) (lf 1157560359734657128) (lf 5839167571) (lf 5839167571)) (node (lf 68727329415253) (lf 1125991174495322148) (lf 68727329415253) (lf 68727329415253)) (lf 3424633)) (node (node (lf 135802102669479) (lf 9298077857433082495048) (lf 135802102669479) (lf 135802102669479)) (node (lf 67626072629275) (lf 134148203626504) (lf 67626072629275) (lf 67626072629275)) (node (lf 69827243696219) (lf 14093533234) (lf 69827243696219) (lf 69827243696219)) (lf 7527046284777389129752))) (node (node (node (lf 113261375783055) (lf 9297996769550045495326) (lf 113261375783055) (lf 113261375783055)) (node (lf 1548449) (lf 141303619682312) (lf 1548449) (lf 1548449)) (node (lf 133056612319460) (lf 1107963581577854990) (lf 133056612319460) (lf 133056612319460)) (node (lf 3408153) (lf 1108019656671526980) (lf 3408153) (lf 3408153))) (node (node (lf 10478020867438799962124) (lf 9298122875837170237480) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 130306155323595) (lf 17248600134) (lf 130306155323595) (lf 130306155323595)) (node (lf 139104127393965) (lf 111061009776666) (lf 139104127393965) (lf 139104127393965)) (lf 3424597)) (node (node (lf 59926403915789) (lf 9372062977818008420398) (lf 59926403915789) (lf 59926403915789)) (node (lf 64327135158341) (lf 747675606019325960) (lf 64327135158341) (lf 64327135158341)) (node (lf 9150688575524852891828) (lf 115454224400420) (lf 9150688575524852891828) (lf 9150688575524852891828)) (lf 3539325)) (node (node (lf 12416639129) (lf 9372026963314640552008) (lf 12416639129) (lf 12416639129)) (node (lf 9224371956933029675210) (lf 1108000964973576200) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 9298289549712696230074) (lf 127556637229126) (lf 9298289549712696230074) (lf 9298289549712696230074)) (lf 6862900449926877265948))) (node (node (node (lf 679963) (lf 9298113863140357341214) (lf 679963) (lf 679963)) (node (lf 1468220762757857351) (lf 141300800765964) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 66527500509225) (lf 137448483930126) (lf 66527500509225) (lf 66527500509225)) (node (lf 3162407) (lf 8707908148962381332554) (lf 3162407) (lf 3162407))) (node (node (lf 8191210140627843104910) (lf 8043618180232095678508) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 5302181903) (lf 108862456250436) (lf 5302181903) (lf 5302181903)) (node (lf 1648379043382935598) (lf 945840589646626842) (lf 1648379043382935598) (lf 1648379043382935598)) (lf 3228003)) (node (node (lf 104465417232526) (lf 7896134305132256542774) (lf 104465417232526) (lf 104465417232526)) (node (lf 14564384979) (lf 909811792090447880) (lf 14564384979) (lf 14564384979)) (node (lf 140204444672183) (lf 1126029657402867748) (lf 140204444672183) (lf 140204444672183)) (lf 7379454313390888255504)) (node (node (lf 4094074925) (lf 8855392031758801862734) (lf 4094074925) (lf 4094074925)) (node (lf 14832738461) (lf 91262820859916) (lf 14832738461) (lf 14832738461)) (node (lf 9445872513899808129212) (lf 129757942218856) (lf 9445872513899808129212) (lf 9445872513899808129212)) (lf 7379481341585722294300))) (node (node (node (lf 12215107736) (lf 7822203205952626606120) (lf 12215107736) (lf 12215107736)) (node (lf 57729259970569) (lf 88521021095962) (lf 57729259970569) (lf 57729259970569)) (node (lf 8855486620552901755048) (lf 9002956941965119864846) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3522871) (lf 9076861061328427384936) (lf 3522871) (lf 3522871))) (node (node (lf 30239724216359) (lf 9372026947921477763116) (lf 30239724216359) (lf 30239724216359)) (node (lf 5436465169) (lf 1157554859894734918) (lf 5436465169) (lf 5436465169)) (node (lf 8255365235) (lf 9002956948562189631514) (lf 8255365235) (lf 8255365235)) (lf 3408241)) (node (node (lf 11879653521) (lf 9298059835337991585850) (lf 11879653521) (lf 11879653521)) (node (lf 5973385241) (lf 409608) (lf 5973385241) (lf 5973385241)) (node (lf 136905775554793) (lf 1107976775717503014) (lf 136905775554793) (lf 136905775554793)) (lf 9298077826646756917264)) (node (node (lf 4228341807) (lf 9150666042126304673878) (lf 4228341807) (lf 4228341807)) (node (lf 17114587351) (lf 108856349327372) (lf 17114587351) (lf 17114587351)) (node (lf 1056893) (lf 1044943972181000242) (lf 1056893) (lf 1056893)) (lf 7896134290838605381660)))) (node (node (node (node (lf 1207006484530167821) (lf 8855193846986918133790) (lf 1207006484530167821) (lf 1207006484530167821)) (node (lf 516145) (lf 78067540279304) (lf 516145) (lf 516145)) (node (lf 1777825) (lf 1108015258624950284) (lf 1777825) (lf 1777825)) (node (lf 3178765) (lf 909835981346619460) (lf 3178765) (lf 3178765))) (node (node (lf 6107389979) (lf 7822347321140702724136) (lf 6107389979) (lf 6107389979)) (node (lf 128656686547147) (lf 141304022384676) (lf 128656686547147) (lf 128656686547147)) (node (lf 68727060930605) (lf 747682203894595610) (lf 68727060930605) (lf 68727060930605)) (lf 3457353)) (node (node (lf 89464347826477860678582280) (lf 9298086850338686091310) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 7718232147) (lf 1157562559026380908) (lf 7718232147) (lf 7718232147)) (node (lf 68727329169461) (lf 13556596772) (lf 68727329169461) (lf 68727329169461)) (lf 3539321)) (node (node (lf 1107989974287311014) (lf 9371873840927309676616) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 121510733373595) (lf 129749620391944) (lf 121510733373595) (lf 121510733373595)) (node (lf 114248065300118170422165562) (lf 16509747250) (lf 114248065300118170422165562) (lf 114248065300118170422165562)) (lf 7379535382582227583000))) (node (node (node (lf 9346855575561) (lf 8043681222930297585694) (lf 9346855575561) (lf 9346855575561)) (node (lf 2105529) (lf 88520215609356) (lf 2105529) (lf 2105529)) (node (lf 134156258181349) (lf 747675608032788494) (lf 134156258181349) (lf 134156258181349)) (node (lf 3391773) (lf 8707773038774536716358) (lf 3391773) (lf 3391773))) (node (node (lf 12684861595) (lf 9372026945722454507560) (lf 12684861595) (lf 12684861595)) (node (lf 129756332400842) (lf 17248878696) (lf 129756332400842) (lf 129756332400842)) (node (lf 9298240007368015970476) (lf 134150754304026) (lf 9298240007368015970476) (lf 9298240007368015970476)) (lf 3359063)) (node (node (lf 15839133869) (lf 9150485879449511854132) (lf 15839133869) (lf 15839133869)) (node (lf 14564368595) (lf 891790796242665480) (lf 14564368595) (lf 14564368595)) (node (lf 69827109511283) (lf 945866977925742628) (lf 69827109511283) (lf 69827109511283)) (lf 3441023)) (node (node (lf 16711622825) (lf 8855365009061525962828) (lf 16711622825) (lf 16711622825)) (node (lf 6241869901) (lf 84664811470860) (lf 6241869901) (lf 6241869901)) (node (lf 68727732084829) (lf 137452242026566) (lf 68727732084829) (lf 68727732084829)) (lf 8043492070646436053020))) (node (node (node (lf 14295474329) (lf 9371909846634584522782) (lf 14295474329) (lf 14295474329)) (node (lf 179226167328839) (lf 141303082745868) (lf 179226167328839) (lf 179226167328839)) (node (lf 1621361843598065704) (lf 945833992576712718) (lf 1621361843598065704) (lf 1621361843598065704)) (node (lf 3326247) (lf 9003074068540780544074) (lf 3326247) (lf 3326247))) (node (node (lf 270361) (lf 7527172396562072010796) (lf 270361) (lf 270361)) (node (lf 114912858267791) (lf 127554154201156) (lf 114912858267791) (lf 114912858267791)) (node (lf 7584194641) (lf 1125984577425801242) (lf 7584194641) (lf 7584194641)) (lf 3178857)) (node (node (lf 3288719401) (lf 9298113876334496874550) (lf 3288719401) (lf 3288719401)) (node (lf 135804116164807) (lf 1098962979258581000) (lf 135804116164807) (lf 135804116164807)) (node (lf 135805189939383) (lf 111061815083046) (lf 135805189939383) (lf 135805189939383)) (lf 7379472327789397770256)) (node (node (lf 8389107757) (lf 9371909873022863589454) (lf 8389107757) (lf 8389107757)) (node (lf 8523604059) (lf 409612) (lf 8523604059) (lf 8523604059)) (node (lf 69827243728959) (lf 137454792163436) (lf 69827243728959) (lf 69827243728959)) (lf 9297942725255005323292))) (node (node (node (lf 14362787998) (lf 9297942731852075089960) (lf 14362787998) (lf 14362787998)) (node (lf 128107668906183) (lf 88521021358106) (lf 128107668906183) (lf 128107668906183)) (node (lf 1925227) (lf 9076897040647423164430) (lf 1925227) (lf 1925227)) (node (lf 3473729) (lf 9224480056511715786868) (lf 3473729) (lf 3473729))) (node (node (lf 161631833489447) (lf 7822239238048180518958) (lf 161631833489447) (lf 161631833489447)) (node (lf 7583965201) (lf 1157552661139882058) (lf 7583965201) (lf 7583965201)) (node (lf 8255332403) (lf 9003056027753991962650) (lf 8255332403) (lf 8255332403)) (lf 3506545)) (node (node (lf 7717953587) (lf 8043735281518988918842) (lf 7717953587) (lf 7717953587)) (node (lf 14564384981) (lf 14093533192) (lf 14564384981) (lf 14564384981)) (node (lf 9445854497302812360920) (lf 1125991174495567910) (lf 9445854497302812360920) (lf 9445854497302812360920)) (lf 9298239956233342550032)) (node (node (lf 4228309023) (lf 9372081014206750490710) (lf 4228309023) (lf 4228309023)) (node (lf 778333) (lf 909835981346619404) (lf 778333) (lf 778333)) (node (lf 2105597) (lf 1098989367538040882) (lf 2105597) (lf 2105597)) (lf 8855392004271011168284))))) (node (node (node (node (node (lf 40134926016521) (lf 9150566931048665137180) (lf 40134926016521) (lf 40134926016521)) (node (lf 12819325111) (lf 9372081016405773746266) (lf 12819325111) (lf 12819325111)) (node (lf 1827037) (lf 1044946171204288524) (lf 1827037) (lf 1827037)) (node (lf 3350935) (lf 1098993765584617522) (lf 3350935) (lf 3350935))) (node (node (lf 1777817) (lf 9150404808059149271080) (lf 1777817) (lf 1777817)) (node (lf 1663051) (lf 1044923634571608090) (lf 1663051) (lf 1663051)) (node (lf 876619) (lf 84665751076890) (lf 876619) (lf 876619)) (lf 3195205)) (node (node (lf 127005875364007) (lf 7600896323561772761134) (lf 127005875364007) (lf 127005875364007)) (node (lf 14027432137) (lf 1157552661676752978) (lf 14027432137) (lf 14027432137)) (node (lf 16846348531) (lf 9076897047244492931098) (lf 16846348531) (lf 16846348531)) (lf 3342709)) (node (node (lf 11363716799950966136882) (lf 9298140900131284402234) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 16711885013) (lf 16778215432) (lf 16711885013) (lf 16711885013)) (node (lf 69827377979507) (lf 9076743931454231822374) (lf 69827377979507) (lf 69827377979507)) (lf 8855139800492854706200))) (node (node (node (lf 43433863667727) (lf 8043564129339985739806) (lf 43433863667727) (lf 43433863667727)) (node (lf 96718788214909369626001440) (lf 108862456250376) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 23757471850) (lf 693632411296284686) (lf 23757471850) (lf 23757471850)) (node (lf 3293455) (lf 1107996566926999620) (lf 3293455) (lf 3293455))) (node (node (lf 102265185861787) (lf 9371873823335123632168) (lf 102265185861787) (lf 102265185861787)) (node (lf 59928551710789) (lf 1157559255793827878) (lf 59928551710789) (lf 59928551710789)) (node (lf 13429734148749316948012) (lf 8707610884998695272474) (lf 13429734148749316948012) (lf 13429734148749316948012)) (lf 3244363)) (node (node (lf 127555161366694) (lf 8855401021365870575662) (lf 127555161366694) (lf 127555161366694)) (node (lf 133605361361107) (lf 78066265194504) (lf 133605361361107) (lf 133605361361107)) (node (lf 139104933028021) (lf 16509747236) (lf 139104933028021) (lf 139104933028021)) (lf 3309947)) (node (node (lf 3825639449) (lf 9371900862525073948744) (lf 3825639449) (lf 3825639449)) (node (lf 138003676356811) (lf 1044946171204288520) (lf 138003676356811) (lf 138003676356811)) (node (lf 139105067163867) (lf 15570108484) (lf 139105067163867) (lf 139105067163867)) (lf 9371846792941266337816))) (node (node (node (lf 82209907429036952849072140) (lf 7896134291938117009438) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 46734412161093) (lf 1318924) (lf 46734412161093) (lf 46734412161093)) (node (lf 16577781927) (lf 9530015758) (lf 16577781927) (lf 16577781927)) (node (lf 3490079) (lf 9002956972751445442630) (lf 3490079) (lf 3490079))) (node (node (lf 10551960966121102983182) (lf 6862999537914772619308) (lf 10551960966121102983182) (lf 10551960966121102983182)) (node (lf 5436465227) (lf 17247535154) (lf 5436465227) (lf 5436465227)) (node (lf 7584178223) (lf 945840589646479386) (lf 7584178223) (lf 7584178223)) (lf 3440993)) (node (node (lf 3288719399) (lf 9372080995515052818484) (lf 3288719399) (lf 3288719399)) (node (lf 16443482325) (lf 1107963581577674760) (lf 16443482325) (lf 16443482325)) (node (lf 69826975031351) (lf 1126010965704917028) (lf 69826975031351) (lf 69826975031351)) (lf 7379400270195359711248)) (node (node (lf 138001394393243) (lf 8855419052257054507084) (lf 138001394393243) (lf 138001394393243)) (node (lf 8389369885) (lf 945840589646282764) (lf 8389369885) (lf 8389369885)) (node (lf 114852675792889672658419804) (lf 135253487173706) (lf 114852675792889672658419804) (lf 114852675792889672658419804)) (lf 7600815248872875294748))) (node (node (node (lf 14295670941) (lf 9298239963929923944478) (lf 14295670941) (lf 14295670941)) (node (lf 126457663258823) (lf 17248141326) (lf 126457663258823) (lf 126457663258823)) (node (lf 136904835899561) (lf 909805195021025294) (lf 136904835899561) (lf 136904835899561)) (node (lf 3195187) (lf 9224480033421971603530) (lf 3195187) (lf 3195187))) (node (node (lf 1319057) (lf 9298077842039919706156) (lf 1319057) (lf 1319057)) (node (lf 999913480378728646) (lf 141304022384708) (lf 999913480378728646) (lf 999913480378728646)) (node (lf 1153054011328954544) (lf 9002902905366661087258) (lf 1153054011328954544) (lf 1153054011328954544)) (lf 3244397)) (node (node (lf 7583703057) (lf 9372026953419035902006) (lf 7583703057) (lf 7583703057)) (node (lf 9076798002144061571270) (lf 111055640756232) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 9372063017957162926262) (lf 137450094542886) (lf 9372063017957162926262) (lf 9372063017957162926262)) (lf 9371765723749927010320)) (node (node (lf 16980091067) (lf 9372062995410194464846) (lf 16980091067) (lf 16980091067)) (node (lf 6375989279) (lf 15570108428) (lf 6375989279) (lf 6375989279)) (node (lf 140204578889919) (lf 115454224400434) (lf 140204578889919) (lf 140204578889919)) (lf 8043618171436002656284)))) (node (node (node (node (lf 1188989886728962057) (lf 9372026939125384740892) (lf 1188989886728962057) (lf 1188989886728962057)) (node (lf 12819292335) (lf 9372081032898448162936) (lf 12819292335) (lf 12819292335)) (node (lf 1826977) (lf 1062964968028782604) (lf 1826977) (lf 1826977)) (node (lf 3514795) (lf 1108013059601662002) (lf 3514795) (lf 3514795))) (node (node (lf 50029859676187) (lf 7600959370658021179432) (lf 50029859676187) (lf 50029859676187)) (node (lf 1486246157188956235) (lf 10805084196) (lf 1486246157188956235) (lf 1486246157188956235)) (node (lf 16846250187) (lf 945840589646364698) (lf 16846250187) (lf 16846250187)) (lf 3342661)) (node (node (lf 1384489) (lf 9150485876150976970798) (lf 1384489) (lf 1384489)) (node (lf 14027399313) (lf 1157562557281550418) (lf 14027399313) (lf 14027399313)) (node (lf 2007157) (lf 909818389160312868) (lf 2007157) (lf 2007157)) (lf 3309943)) (node (node (lf 65424633258023) (lf 9372026955618059157562) (lf 65424633258023) (lf 65424633258023)) (node (lf 1794139) (lf 115454224252936) (lf 1794139) (lf 1794139)) (node (lf 68727732068443) (lf 557106) (lf 68727732068443) (lf 68727732068443)) (lf 8855193843688383250456))) (node (node (node (lf 113811198828687) (lf 8043600158137004769310) (lf 113811198828687) (lf 113811198828687)) (node (lf 2105535) (lf 127554154201096) (lf 2105535) (lf 2105535)) (node (lf 1925351) (lf 945833992576598030) (lf 1925351) (lf 1925351)) (node (lf 3490065) (lf 1062977062656868420) (lf 3490065) (lf 3490065))) (node (node (lf 119859250970779) (lf 9371900844932887904296) (lf 119859250970779) (lf 119859250970779)) (node (lf 59929625468997) (lf 2105394) (lf 59929625468997) (lf 59929625468997)) (node (lf 139104396091565) (lf 10335174682) (lf 139104396091565) (lf 139104396091565)) (lf 3490125)) (node (node (lf 1417261) (lf 9150666020136072118318) (lf 1417261) (lf 1417261)) (node (lf 133055538430163) (lf 4563501064) (lf 133055538430163) (lf 133055538430163)) (node (lf 9298276040563618513108) (lf 135247849472036) (lf 9298276040563618513108) (lf 9298276040563618513108)) (lf 3441021)) (node (node (lf 8120639513) (lf 8855419050058031251528) (lf 8120639513) (lf 8120639513)) (node (lf 120410684874907) (lf 1044950569250865160) (lf 120410684874907) (lf 120410684874907)) (node (lf 9372081034555501134010) (lf 16778215492) (lf 9372081034555501134010) (lf 9372081034555501134010)) (lf 9372080980121890029592))) (node (node (node (lf 936845490254913678) (lf 7896161313535881281566) (lf 936845490254913678) (lf 936845490254913678)) (node (lf 178126521466949) (lf 10805084172) (lf 178126521466949) (lf 178126521466949)) (node (lf 66528037642313) (lf 127552879132686) (lf 66528037642313) (lf 66528037642313)) (node (lf 3260709) (lf 9224471024023693590598) (lf 3260709) (lf 3260709))) (node (node (lf 12819095707) (lf 7527109346167288709164) (lf 12819095707) (lf 12819095707)) (node (lf 6375989323) (lf 141303619682354) (lf 6375989323) (lf 6375989323)) (node (lf 8523702319) (lf 1125984577425653786) (lf 8523702319) (lf 8523702319)) (lf 3539297)) (node (node (lf 855780697969049742) (lf 9371846809433940754486) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 12617996333166656897094) (lf 10334978056) (lf 12617996333166656897094) (lf 12617996333166656897094)) (node (lf 13798732086116386258998) (lf 1108000964973576228) (lf 13798732086116386258998) (lf 13798732086116386258998)) (lf 6198817656675055681552)) (node (node (lf 1126004373065261210) (lf 9372026965513663807564) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 14832853149) (lf 108856349065228) (lf 14832853149) (lf 14832853149)) (node (lf 139105067245805) (lf 134154512400466) (lf 139105067245805) (lf 139105067245805)) (lf 9371702679952213475356))) (node (node (node (lf 14429708441) (lf 6715398561528040243240) (lf 14429708441) (lf 14429708441)) (node (lf 57729259987013) (lf 1062938032275816462) (lf 57729259987013) (lf 57729259987013)) (node (lf 136904835670185) (lf 8560199055398266290190) (lf 136904835670185) (lf 136904835670185)) (node (lf 3506485) (lf 9076897078030818508882) (lf 3506485) (lf 3506485))) (node (node (lf 160532187643941) (lf 8855392013067104190508) (lf 160532187643941) (lf 160532187643941)) (node (lf 1712209) (lf 1157540566243360838) (lf 1712209) (lf 1712209)) (node (lf 8255348851) (lf 9002920919765170602010) (lf 8255348851) (lf 8255348851)) (lf 3260783)) (node (node (lf 11879686313) (lf 8043681238323460374586) (lf 11879686313) (lf 11879686313)) (node (lf 5973401625) (lf 91264028819464) (lf 5973401625) (lf 5973401625)) (node (lf 113643749955258445950812216) (lf 945847186716246054) (lf 113643749955258445950812216) (lf 113643749955258445950812216)) (lf 7822320286348798918672)) (node (node (lf 16980091053) (lf 9372026969911710318676) (lf 16980091053) (lf 16980091053)) (node (lf 17114587355) (lf 108856349179916) (lf 17114587355) (lf 17114587355)) (node (lf 1153061708849987774) (lf 135247849619506) (lf 1153061708849987774) (lf 1153061708849987774)) (lf 8855337961075482624028)))) (node (node (node (node (lf 42334217805837) (lf 7600815249972386922526) (lf 42334217805837) (lf 42334217805837)) (node (lf 17114325167) (lf 141303619682337) (lf 17114325167) (lf 17114325167)) (node (lf 1810593) (lf 1099005860212703244) (lf 1810593) (lf 1810593)) (node (lf 3211529) (lf 1108019656671526962) (lf 3211529) (lf 3211529))) (node (node (lf 3959676955) (lf 9371846801737359360040) (lf 3959676955) (lf 3959676955)) (node (lf 129207314800843) (lf 141302814277668) (lf 129207314800843) (lf 129207314800843)) (node (lf 68726792478765) (lf 1107970178647621658) (lf 68726792478765) (lf 68726792478765)) (lf 3260743)) (node (node (lf 57727649128485) (lf 7896134300734210031662) (lf 57727649128485) (lf 57727649128485)) (node (lf 6107603027) (lf 1157562558757945448) (lf 6107603027) (lf 6107603027)) (node (lf 68727597867093) (lf 409636) (lf 68727597867093) (lf 68727597867093)) (lf 3449251)) (node (node (lf 12819292327) (lf 8855365006862502707272) (lf 12819292327) (lf 12819292327)) (node (lf 121510733439179) (lf 135247849472008) (lf 121510733439179) (lf 121510733439179)) (node (lf 69827243499579) (lf 15570108466) (lf 69827243499579) (lf 69827243499579)) (lf 7379481339386699038744))) (node (node (node (lf 927837191354318991) (lf 9371783745845017919518) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 2105533) (lf 135250735710216) (lf 2105533) (lf 2105533)) (node (lf 15906709733) (lf 1125977980355772430) (lf 15906709733) (lf 15906709733)) (node (lf 3424537) (lf 1126034055449444420) (lf 3424537) (lf 3424537))) (node (node (lf 10478164998020239958042) (lf 9371909852132142661672) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 130306960629963) (lf 17248632906) (lf 130306960629963) (lf 130306960629963)) (node (lf 9298240007368016167116) (lf 115459056353306) (lf 9298240007368016167116) (lf 9298240007368016167116)) (lf 3473749)) (node (node (lf 11068532865974057410572) (lf 9372080992216517935150) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 64327403610181) (lf 9529573384) (lf 64327403610181) (lf 64327403610181)) (node (lf 9298262528114529304756) (lf 909835981346619428) (lf 9298262528114529304756) (lf 9298262528114529304756)) (lf 3359103)) (node (node (lf 16711622839) (lf 9298276015816687157320) (lf 16711622839) (lf 16711622839)) (node (lf 8191345281055680184474) (lf 1126015363751493640) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 9372076526007534436538) (lf 129755660517446) (lf 9372076526007534436538) (lf 9372076526007534436538)) (lf 7379409283991684235292))) (node (node (node (lf 679987) (lf 8043744273325080887326) (lf 679987) (lf 679987)) (node (lf 1468220762757857351) (lf 115459526115340) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 1621361844068098120) (lf 78069889384462) (lf 1621361844068098120) (lf 1621361844068098120)) (node (lf 3211559) (lf 9003056054142271029322) (lf 3211559) (lf 3211559))) (node (node (lf 1318945) (lf 8855274919476792344620) (lf 1318945) (lf 1318945)) (node (lf 6375989263) (lf 141300532297796) (lf 6375989263) (lf 6375989263)) (node (lf 1648386739964330030) (lf 1044919782925172762) (lf 1648386739964330030) (lf 1648386739964330030)) (lf 3260771)) (node (node (lf 855780697969049742) (lf 9298086854736732602422) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 14564384967) (lf 945840589646282760) (lf 14564384967) (lf 14564384967)) (node (lf 136905775440087) (lf 11140481062) (lf 136905775440087) (lf 136905775440087)) (lf 7600815242275805528080)) (node (node (lf 4094074909) (lf 8855401038958056620110) (lf 4094074909) (lf 4094074909)) (node (lf 1826911) (lf 945847186716147724) (lf 1826911) (lf 1826911)) (node (lf 9445872510601273245884) (lf 134155988795496) (lf 9445872510601273245884) (lf 9445872510601273245884)) (lf 7600842270470639566876))) (node (node (node (lf 14362591384) (lf 7895990182247599030312) (lf 14362591384) (lf 14362591384)) (node (lf 99135754527527676485877828) (lf 10805788698) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 9150634525732254580904) (lf 9224317870850037137422) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3350935) (lf 9224435013918372233320) (lf 3350935) (lf 3350935))) (node (node (lf 1324087980348211239) (lf 9298276000423524368428) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 5436448841) (lf 1157560357452955718) (lf 5436448841) (lf 5436448841)) (node (lf 7986896979) (lf 9076743924857162055706) (lf 7986896979) (lf 7986896979)) (lf 3441009)) (node (node (lf 16174686377) (lf 8043699252721969889338) (lf 16174686377) (lf 16174686377)) (node (lf 8120901705) (lf 557064) (lf 8120901705) (lf 8120901705)) (node (lf 136905775554777) (lf 945847186716393510) (lf 136905775554777) (lf 136905775554777)) (lf 9298086833846011674640)) (node (node (lf 4228341791) (lf 9298239994716249522262) (lf 4228341791) (lf 4228341791)) (node (lf 17114587343) (lf 111055641018380) (lf 17114587343) (lf 17114587343)) (node (lf 1056889) (lf 945866977925742642) (lf 1056889) (lf 1056889)) (lf 8855364982673246896156)))) (node (node (node (node (lf 1171471) (lf 9297915704756752678942) (lf 1171471) (lf 1171471)) (node (lf 1056829) (lf 78073982730248) (lf 1056829) (lf 1056829)) (node (lf 2105553) (lf 1126029657402867724) (lf 2105553) (lf 2105553)) (node (lf 3244301) (lf 1062958370958917700) (lf 3244301) (lf 3244301))) (node (node (lf 102815008792731) (lf 7896134297435675148328) (lf 102815008792731) (lf 102815008792731)) (node (lf 128657491853515) (lf 11141390374) (lf 128657491853515) (lf 128657491853515)) (node (lf 62129722466349) (lf 747682205102555162) (lf 62129722466349) (lf 62129722466349)) (lf 3490121)) (node (node (lf 128104984289447) (lf 9371873826633658515502) (lf 128104984289447) (lf 128104984289447)) (node (lf 7718264915) (lf 1157560360539963508) (lf 7718264915) (lf 7718264915)) (node (lf 13724936103172250681396) (lf 14093533220) (lf 13724936103172250681396) (lf 13724936103172250681396)) (lf 3187075)) (node (node (lf 3825655849) (lf 7896161336625625464904) (lf 3825655849) (lf 3825655849)) (node (lf 138003542139035) (lf 134148203773960) (lf 138003542139035) (lf 138003542139035)) (node (lf 114248139087094465260372026) (lf 16778215474) (lf 114248139087094465260372026) (lf 114248139087094465260372026)) (lf 8043618169236979400728))) (node (node (node (lf 26939175854093) (lf 8855337962174994251806) (lf 26939175854093) (lf 26939175854093)) (node (lf 1450145) (lf 88521021014028) (lf 1450145) (lf 1450145)) (node (lf 16577798375) (lf 7453232281387094294542) (lf 16577798375) (lf 16577798375)) (node (lf 3490077) (lf 9002920943954426413126) (lf 3490077) (lf 3490077))) (node (node (lf 14832345243) (lf 9372062974519473537064) (lf 14832345243) (lf 14832345243)) (node (lf 1062970472298815690) (lf 17248911468) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 9298226494919463764140) (lf 135250265948186) (lf 9298226494919463764140) (lf 9298226494919463764140)) (lf 3424599)) (node (node (lf 129754989985965) (lf 8855355988668131672116) (lf 129754989985965) (lf 129754989985965)) (node (lf 134705007206611) (lf 909805195020582920) (lf 134705007206611) (lf 134705007206611)) (node (lf 66528440377431) (lf 1044946171204288548) (lf 66528440377431) (lf 66528440377431)) (lf 3506559)) (node (node (lf 16711622809) (lf 9298086866831360507980) (lf 16711622809) (lf 16711622809)) (node (lf 6241820749) (lf 747682203089190924) (lf 6241820749) (lf 6241820749)) (node (lf 68727732019293) (lf 115462277578826) (lf 68727732019293) (lf 68727732019293)) (lf 8855148809891132719132))) (node (node (node (lf 1745049) (lf 8855419026968287068190) (lf 1745049) (lf 1745049)) (node (lf 118211393167559) (lf 141303619682316) (lf 118211393167559) (lf 118211393167559)) (node (lf 136905372803303) (lf 1044913185855258638) (lf 136905372803303) (lf 136905372803303)) (node (lf 3522857) (lf 9076861044835752968266) (lf 3522857) (lf 3522857))) (node (node (lf 270353) (lf 7600977387255553949740) (lf 270353) (lf 270353)) (node (lf 122609439695047) (lf 141302814277700) (lf 122609439695047) (lf 122609439695047)) (node (lf 7584194609) (lf 7453376403172240179226) (lf 7584194609) (lf 7584194609)) (lf 3211625)) (node (node (lf 7583703087) (lf 9371900852629469298742) (lf 7583703087) (lf 7583703087)) (node (lf 14430134471) (lf 1107970178647539720) (lf 14430134471) (lf 14430134471)) (node (lf 9372063017957968363734) (lf 115459861659686) (lf 9372063017957968363734) (lf 9372063017957968363734)) (lf 7379481334988652527632)) (node (node (lf 8389107741) (lf 8855419053356566134862) (lf 8389107741) (lf 8389107741)) (node (lf 6376054863) (lf 557068) (lf 6376054863) (lf 6376054863)) (node (lf 8523800671) (lf 137455329034356) (lf 8523800671) (lf 8523800671)) (lf 7600878299267658596380))) (node (node (node (lf 1253401) (lf 9371729708147047514152) (lf 1253401) (lf 1253401)) (node (lf 1044953874766045382) (lf 141297579491354) (lf 1044953874766045382) (lf 1044953874766045382)) (node (lf 893035) (lf 9224470993237368012814) (lf 893035) (lf 893035)) (lf 3506497)) (node (node (lf 161631833538599) (lf 7896026214343152943150) (lf 161631833538599) (lf 161631833538599)) (node (lf 14027448525) (lf 1157554860163170378) (lf 14027448525) (lf 14027448525)) (node (lf 7718199347) (lf 9076843004048964386842) (lf 7718199347) (lf 7718199347)) (lf 3539313)) (node (node (lf 7717969971) (lf 8855392020763685584954) (lf 7717969971) (lf 7717969971)) (node (lf 14564384969) (lf 15570108424) (lf 14564384969) (lf 14564384969)) (node (lf 9445854497302812229816) (lf 9076707902657212792870) (lf 9445854497302812229816) (lf 9445854497302812229816)) (lf 9372026932528314974224)) (node (node (lf 8523341879) (lf 9150666044325327929434) (lf 8523341879) (lf 8523341879)) (node (lf 778329) (lf 945864778902454284) (lf 778329) (lf 778329)) (node (lf 2105593) (lf 1107996566926999602) (lf 2105593) (lf 2105593)) (lf 9371900838335818137628))))) (node (node (node (node (node (lf 40134926082057) (lf 9298140883638609985564) (lf 40134926082057) (lf 40134926082057)) (node (lf 12819325103) (lf 9298276037806919712880) (lf 12819325103) (lf 12819325103)) (node (lf 1827033) (lf 1107996566926999564) (lf 1827033) (lf 1827033)) (node (lf 3416479) (lf 1108000964973576242) (lf 3416479) (lf 3416479))) (node (node (lf 1269787) (lf 9297978760649094119464) (lf 1269787) (lf 1269787)) (node (lf 58829174317131) (lf 1157554856941944858) (lf 58829174317131) (lf 58829174317131)) (node (lf 8255266891) (lf 84666959036442) (lf 8255266891) (lf 8255266891)) (lf 3227973)) (node (node (lf 126455515512999) (lf 8043618181331607306286) (lf 126455515512999) (lf 126455515512999)) (node (lf 16174948557) (lf 1157554860700041298) (lf 16174948557) (lf 16174948557)) (node (lf 16577880275) (lf 9224470999834437779482) (lf 16577880275) (lf 16577880275)) (lf 3211639)) (node (node (lf 16443220149) (lf 9371927876426256826426) (lf 16443220149) (lf 16443220149)) (node (lf 16711885001) (lf 4563812360) (lf 16711885001) (lf 16711885001)) (node (lf 69827377979499) (lf 9076897053841562697766) (lf 69827377979499) (lf 69827377979499)) (lf 7379409281792660979736))) (node (node (node (lf 1216014783430656015) (lf 8043591150937750011934) (lf 1216014783430656015) (lf 1216014783430656015)) (node (lf 1564861) (lf 141300532297736) (lf 1564861) (lf 1564861)) (node (lf 1892581) (lf 747675606019506190) (lf 1892581) (lf 1892581)) (node (lf 3326223) (lf 1126010965704917060) (lf 3326223) (lf 3326223))) (node (node (lf 119857371906203) (lf 7896161319033439420456) (lf 119857371906203) (lf 119857371906203)) (node (lf 42336231399437) (lf 1157560355305472038) (lf 42336231399437) (lf 42336231399437)) (node (lf 13429788191944845393964) (lf 9002758790178584969242) (lf 13429788191944845393964) (lf 13429788191944845393964)) (lf 3293515)) (node (node (lf 127555698237606) (lf 9150548926545760272430) (lf 127555698237606) (lf 127555698237606)) (node (lf 133605361377491) (lf 84664140267528) (lf 133605361377491) (lf 133605361377491)) (node (lf 136905641205973) (lf 16778215460) (lf 136905641205973) (lf 136905641205973)) (lf 3375485)) (node (node (lf 8120639541) (lf 8855401035659521736776) (lf 8120639541) (lf 8120639541)) (node (lf 122610245001371) (lf 1062960569982205960) (lf 122610245001371) (lf 122610245001371)) (node (lf 140204578791643) (lf 15838576708) (lf 140204578791643) (lf 140204578791643)) (lf 8855419023669752184856))) (node (node (node (lf 82209907429036952849072136) (lf 8043708244528061857822) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 1459212463857270853) (lf 2105356) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 15503777959) (lf 108861181181966) (lf 15503777959) (lf 15503777959)) (node (lf 3178789) (lf 9224317901636362715206) (lf 3178789) (lf 3178789))) (node (node (lf 10551960982613844549658) (lf 7527091331768779194412) (lf 10551960982613844549658) (lf 10551960982613844549658)) (node (lf 44535523106831) (lf 141301337702450) (lf 44535523106831) (lf 44535523106831)) (node (lf 8523751503) (lf 1044919782925025306) (lf 8523751503) (lf 8523751503)) (lf 3473761)) (node (node (lf 3154436111) (lf 8043618185729653817398) (lf 3154436111) (lf 3154436111)) (node (lf 1098999269854716114) (lf 1125977980355592200) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 13798732086666477846614) (lf 1044950569250865188) (lf 13798732086666477846614) (lf 13798732086666477846614)) (lf 7600761199080276983824)) (node (node (lf 138001528610971) (lf 9298140910026889052236) (lf 138001528610971) (lf 138001528610971)) (node (lf 14832853205) (lf 1098962979258581004) (lf 14832853205) (lf 14832853205)) (node (lf 114852675792889672658288700) (lf 137452510462026) (lf 114852675792889672658288700) (lf 114852675792889672658288700)) (lf 7822176177757792567324))) (node (node (node (lf 1745077) (lf 9372026940224896368670) (lf 1745077) (lf 1745077)) (node (lf 126458200129735) (lf 88520216051726) (lf 126458200129735) (lf 126458200129735)) (node (lf 136905372803273) (lf 945833992576860174) (lf 136905372803273) (lf 136905372803273)) (node (lf 3277107) (lf 9003056058540317540434) (lf 3277107) (lf 3277107))) (node (node (lf 29140078370853) (lf 9371864818334892130348) (lf 29140078370853) (lf 29140078370853)) (node (lf 8191291231262545068174) (lf 1157536168196784198) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 9445818463007429755056) (lf 9076689881661633511450) (lf 9445818463007429755056) (lf 9445818463007429755056)) (lf 3309933)) (node (node (lf 11879702701) (lf 9372062982216054931510) (lf 11879702701) (lf 11879702701)) (node (lf 5973401685) (lf 115454224138248) (lf 5973401685) (lf 5973401685)) (node (lf 9372058511608756486326) (lf 91264028917798) (lf 9372058511608756486326) (lf 9372058511608756486326)) (lf 8043618164838932889616)) (node (node (lf 12685058221) (lf 9372081009808703979598) (lf 12685058221) (lf 12685058221)) (node (lf 8523603999) (lf 16375513100) (lf 8523603999) (lf 8523603999)) (node (lf 140204578693311) (lf 127550328700978) (lf 140204578693311) (lf 140204578693311)) (lf 9297996768450533867548)))) (node (node (node (node (lf 24740957921293) (lf 9372080982320913285148) (lf 24740957921293) (lf 24740957921293)) (node (lf 12819292319) (lf 10805583884) (lf 12819292319) (lf 12819292319)) (node (lf 1810649) (lf 1098993765584617484) (lf 1810649) (lf 1810649)) (node (lf 3547567) (lf 1126027458379579442) (lf 3547567) (lf 3547567))) (node (node (lf 3959660571) (lf 7896107275837910876200) (lf 3959660571) (lf 3959660571)) (node (lf 1486246157188972619) (lf 17247535140) (lf 1486246157188972619) (lf 1486246157188972619)) (node (lf 137454793089226) (lf 1044919782924910618) (lf 137454793089226) (lf 137454793089226)) (lf 3162439)) (node (node (lf 22542605918217) (lf 9298059828740921819182) (lf 22542605918217) (lf 22542605918217)) (node (lf 8855378520966094717072) (lf 1157554862176436328) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 68727597867123) (lf 945847186716147748) (lf 68727597867123) (lf 68727597867123)) (lf 3375481)) (node (node (lf 11437512784544570728486) (lf 9372062984415078187066) (lf 11437512784544570728486) (lf 11437512784544570728486)) (node (lf 67626072694859) (lf 127550328553480) (lf 67626072694859) (lf 67626072694859)) (node (lf 68727732002875) (lf 13288128562) (lf 68727732002875) (lf 68727732002875)) (lf 9297915701458217795608))) (node (node (node (lf 95668115996815) (lf 9297978755151535980574) (lf 95668115996815) (lf 95668115996815)) (node (lf 1548473) (lf 141302814277640) (lf 1548473) (lf 1548473)) (node (lf 1990887) (lf 1044913185855143950) (lf 1990887) (lf 1990887)) (node (lf 3522833) (lf 1108013059601662020) (lf 3522833) (lf 3522833))) (node (node (lf 1286173) (lf 8855401018067335692328) (lf 1286173) (lf 1286173)) (node (lf 59928551661581) (lf 2105412) (lf 59928551661581) (lf 59928551661581)) (node (lf 132507057627309) (lf 10335322138) (lf 132507057627309) (lf 132507057627309)) (lf 3277139)) (node (node (lf 33538124849165) (lf 9298239972726016966702) (lf 33538124849165) (lf 33538124849165)) (node (lf 133055538446547) (lf 115454223941640) (lf 133055538446547) (lf 133055538446547)) (node (lf 9298276040563618513076) (lf 137447141163044) (lf 9298276040563618513076) (lf 9298276040563618513076)) (lf 3473789)) (node (node (lf 12416639157) (lf 9371927884122838220872) (lf 12416639157) (lf 12416639157)) (node (lf 138003407855771) (lf 1062964968028782600) (lf 138003407855771) (lf 138003407855771)) (node (lf 9372081034555501002938) (lf 111063962566726) (lf 9372081034555501002938) (lf 9372081034555501002938)) (lf 6346391615862070296604))) (node (node (node (lf 114361021759633) (lf 8043735266125826129950) (lf 114361021759633) (lf 114361021759633)) (node (lf 1630279) (lf 17247535116) (lf 1630279) (lf 1630279)) (node (lf 66528037642281) (lf 134149948997646) (lf 66528037642281) (lf 66528037642281)) (node (lf 3309861) (lf 9224480031222948347974) (lf 3309861) (lf 3309861))) (node (node (lf 14966579355) (lf 7822257251347178405932) (lf 14966579355) (lf 14966579355)) (node (lf 52232104534031) (lf 141303753916466) (lf 52232104534031) (lf 52232104534031)) (node (lf 8523472943) (lf 891797393312874522) (lf 8523472943) (lf 8523472943)) (lf 3162467)) (node (node (lf 104465417232550) (lf 9371864823832450269238) (lf 104465417232550) (lf 104465417232550)) (node (lf 12618104422856315822150) (lf 84666958954504) (lf 12618104422856315822150) (lf 12618104422856315822150)) (node (lf 140204444672231) (lf 1126015363751493668) (lf 140204444672231) (lf 140204444672231)) (lf 7379409277394614468624)) (node (node (lf 1126004373065261210) (lf 9298276018015710412876) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 14832804045) (lf 115454224138252) (lf 14832804045) (lf 14832804045)) (node (lf 9445872513900345131196) (lf 135254024044626) (lf 9445872513900345131196) (lf 9445872513900345131196)) (lf 6862963500321660567580))) (node (node (node (lf 14429905049) (lf 7379481348182792060968) (lf 14429905049) (lf 14429905049)) (node (lf 40136939708425) (lf 1157559254183215118) (lf 40136939708425) (lf 40136939708425)) (node (lf 9150666052579048063176) (lf 9076707889463073259534) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3359031) (lf 9224471030620763357266) (lf 3359031) (lf 3359031))) (node (node (lf 160532187676709) (lf 8855419034664868462636) (lf 160532187676709) (lf 160532187676709)) (node (lf 5436465225) (lf 1044943976006484038) (lf 5436465225) (lf 5436465225)) (node (lf 7852679251) (lf 9224281848650087874586) (lf 7852679251) (lf 7852679251)) (lf 3285391)) (node (node (lf 11879686289) (lf 8855337977568157040698) (lf 11879686289) (lf 11879686289)) (node (lf 5973385289) (lf 945847186716147720) (lf 5973385289) (lf 5973385289)) (node (lf 113643749955258445145505848) (lf 1044926379994791974) (lf 113643749955258445145505848) (lf 113643749955258445145505848)) (lf 8043681215233716191248)) (node (node (lf 1564735) (lf 9372062998708729348180) (lf 1564735) (lf 1564735)) (node (lf 14967070879) (lf 134148203626508) (lf 14967070879) (lf 14967070879)) (node (lf 2105473) (lf 137447141310514) (lf 2105473) (lf 2105473)) (lf 8043699236229295472668)))) (node (node (node (node (lf 1207006483456327693) (lf 7895963155152276619294) (lf 1207006483456327693) (lf 1207006483456327693)) (node (lf 17114325151) (lf 10804625416) (lf 17114325151) (lf 17114325151)) (node (lf 1777873) (lf 1108013059601661964) (lf 1777873) (lf 1777873)) (node (lf 3293449) (lf 1126034055449444402) (lf 3293449) (lf 3293449))) (node (node (lf 6107160603) (lf 8855355982071061905448) (lf 6107160603) (lf 6107160603)) (node (lf 1053962173398221003) (lf 141303619682340) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 59930564993069) (lf 1125984577425539098) (lf 59930564993069) (lf 59930564993069)) (lf 3293511)) (node (node (lf 31338833158153) (lf 8855364992568851546158) (lf 31338833158153) (lf 31338833158153)) (node (lf 7718215763) (lf 1157559260491448428) (lf 7718215763) (lf 7718215763)) (node (lf 68727597867061) (lf 557092) (lf 68727597867061) (lf 68727597867061)) (lf 3473785)) (node (node (lf 135802505322663) (lf 9150512912042392404040) (lf 135802505322663) (lf 135802505322663)) (node (lf 138003542139091) (lf 137447141163016) (lf 138003542139091) (lf 138003542139091)) (node (lf 114248139091603013227069530) (lf 15838576690) (lf 114248139091603013227069530) (lf 114248139091603013227069530)) (lf 7379517368183718068248))) (node (node (node (lf 113261375897743) (lf 7600959365160463040542) (lf 113261375897743) (lf 113261375897743)) (node (lf 1515697) (lf 141303753916424) (lf 1515697) (lf 1515697)) (node (lf 16443580645) (lf 91268994875406) (lf 16443580645) (lf 16443580645)) (node (lf 3490073) (lf 1126035154961088580) (lf 3490073) (lf 3490073))) (node (node (lf 85837127663781805736280076) (lf 8855419032465845207080) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1062970472298815690) (lf 14094180434) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 9298240007368016167084) (lf 127553684439066) (lf 9298240007368016167084) (lf 9298240007368016167084)) (lf 3490133)) (node (node (lf 12617908397) (lf 9371765743541136310324) (lf 12617908397) (lf 12617908397)) (node (lf 12544308438262711230546) (lf 78068681129992) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 9298276040562678857908) (lf 945864778902454308) (lf 9298276040562678857908) (lf 9298276040562678857908)) (lf 3383707)) (node (node (lf 16711622837) (lf 9372062992111659581512) (lf 16711622837) (lf 16711622837)) (node (lf 9224371956933029675162) (lf 1126034055449444360) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 2072701) (lf 134153707094086) (lf 2072701) (lf 2072701)) (lf 7822131141761518780444))) (node (node (node (lf 1286297) (lf 8855401012569777553438) (lf 1286297) (lf 1286297)) (node (lf 179225630408775) (lf 141301337702412) (lf 179225630408775) (lf 179225630408775)) (node (lf 1621361844068098088) (lf 891790796242960398) (lf 1621361844068098088) (lf 1621361844068098088)) (node (lf 3227943) (lf 9076843030437243453514) (lf 3227943) (lf 3227943))) (node (node (lf 270367) (lf 9150422824656682041388) (lf 270367) (lf 270367)) (node (lf 114912858300615) (lf 141300800766020) (lf 114912858300615) (lf 114912858300615)) (node (lf 1974385) (lf 1062934181703090202) (lf 1974385) (lf 1974385)) (lf 3309923)) (node (node (lf 104465350049934) (lf 9371873831031705026614) (lf 104465350049934) (lf 104465350049934)) (node (lf 16577667287) (lf 1044919782924828680) (lf 16577667287) (lf 16577667287)) (node (lf 136905775440055) (lf 11140628518) (lf 136905775440055) (lf 136905775440055)) (lf 8855193839290336739344)) (node (node (lf 8389107765) (lf 9150548944137946316878) (lf 8389107765) (lf 8389107765)) (node (lf 6376087639) (lf 1098969576328445964) (lf 6376087639) (lf 6376087639)) (node (lf 2089087) (lf 134156257230956) (lf 2089087) (lf 2089087)) (lf 7822203199355556839452))) (node (node (node (lf 117659959279768) (lf 8855220874082240544808) (lf 117659959279768) (lf 117659959279768)) (node (lf 99135754527527676485877768) (lf 17248239642) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 9150666052579047833768) (lf 9076842997451894620174) (lf 9150666052579047833768) (lf 9150666052579047833768)) (node (lf 3408193) (lf 9224480049914646020200) (lf 3408193) (lf 3408193))) (node (node (lf 1324087980348211239) (lf 9372080991117006307372) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 5436448785) (lf 1157562556476244038) (lf 5436448785) (lf 5436448785)) (node (lf 7986896947) (lf 9224317877447106904090) (lf 7986896947) (lf 7986896947)) (lf 3457393)) (node (node (lf 3691421747) (lf 8855364999165921312826) (lf 3691421747) (lf 3691421747)) (node (lf 5973286937) (lf 13288128520) (lf 5973286937) (lf 5973286937)) (node (lf 136905641238745) (lf 1098969576328691750) (lf 136905641238745) (lf 136905641238745)) (lf 8855391997673941401616)) (node (node (lf 8523341883) (lf 9372026971011221946454) (lf 8523341883) (lf 8523341883)) (node (lf 14966972575) (lf 115454224400396) (lf 14966972575) (lf 14966972575)) (node (lf 1056881) (lf 1044946171204288562) (lf 1056881) (lf 1056881)) (lf 9298086840443081441308)))) (node (node (node (node (lf 25840603766799) (lf 6862963501421172195358) (lf 25840603766799) (lf 25840603766799)) (node (lf 466993) (lf 88521021014024) (lf 466993) (lf 466993)) (node (lf 1712289) (lf 1108019656671526924) (lf 1712289) (lf 1712289)) (node (lf 3293453) (lf 1107994367903711300) (lf 3293453) (lf 3293453))) (node (node (lf 120407194837147) (lf 8855364989270316662824) (lf 120407194837147) (lf 120407194837147)) (node (lf 128657491869899) (lf 17248337958) (lf 128657491869899) (lf 128657491869899)) (node (lf 68726792233005) (lf 7305658335394219212826) (lf 68726792233005) (lf 68726792233005)) (lf 3539273)) (node (node (lf 128105521160359) (lf 9150539919346505515054) (lf 128105521160359) (lf 128105521160359)) (node (lf 12470512453668972429395) (lf 1157562559563251828) (lf 12470512453668972429395) (lf 12470512453668972429395)) (node (lf 13724918087124272185396) (lf 15570108452) (lf 13724918087124272185396) (lf 13724918087124272185396)) (lf 3219847)) (node (node (lf 3825655833) (lf 8855392028460266979400) (lf 3825655833) (lf 3825655833)) (node (lf 122610245066955) (lf 909835981346619400) (lf 122610245066955) (lf 122610245066955)) (node (lf 140204713140467) (lf 13288128580) (lf 140204713140467) (lf 140204713140467)) (lf 7822320290746845429784))) (node (node (node (lf 44531361898509) (lf 9298059819944828796958) (lf 44531361898509) (lf 44531361898509)) (node (lf 2105521) (lf 10804822028) (lf 2105521) (lf 2105521)) (node (lf 15638257863) (lf 9002758783581515202574) (lf 15638257863) (lf 15638257863)) (node (lf 3359007) (lf 9076707920249398837318) (lf 3359007) (lf 3359007))) (node (node (lf 990895282853224602) (lf 9372080988917983051816) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 129757137707210) (lf 17248977012) (lf 129757137707210) (lf 129757137707210)) (node (lf 9298240007367613317292) (lf 137449289236506) (lf 9298240007367613317292) (lf 9298240007367613317292)) (lf 3318163)) (node (node (lf 15839232173) (lf 8855419039062914973748) (lf 15839232173) (lf 15839232173)) (node (lf 14832804051) (lf 1044913185854963720) (lf 14832804051) (lf 14832804051)) (node (lf 69827109511255) (lf 1062960569982205988) (lf 69827109511255) (lf 69827109511255)) (lf 3539327)) (node (node (lf 1531963) (lf 8855392030659290234956) (lf 1531963) (lf 1531963)) (node (lf 8389369941) (lf 10334978060) (lf 8389369941) (lf 8389369941)) (node (lf 68727732019261) (lf 127556905664586) (lf 68727732019261) (lf 68727732019261)) (lf 9371657643955939688476))) (node (node (node (lf 14295670937) (lf 9150566932148176764958) (lf 14295670937) (lf 14295670937)) (node (lf 127007486189767) (lf 135250735710220) (lf 127007486189767) (lf 127007486189767)) (node (lf 136904835915977) (lf 1098956382189010958) (lf 136904835915977) (lf 136904835915977)) (node (lf 3391789) (lf 9224434997425697816650) (lf 3391789) (lf 3391789))) (node (node (lf 1319071) (lf 8043699245025388494892) (lf 1319071) (lf 1319071)) (node (lf 113813078204559) (lf 141303082745924) (lf 113813078204559) (lf 113813078204559)) (node (lf 111225898279994892218925104) (lf 7748524308352129875994) (lf 111225898279994892218925104) (lf 111225898279994892218925104)) (lf 3309929)) (node (node (lf 3288702993) (lf 8855401025763917086774) (lf 3288702993) (lf 3288702993)) (node (lf 16577650899) (lf 1125984577425457160) (lf 16577650899) (lf 16577650899)) (node (lf 9372063017957968363702) (lf 127554489745446) (lf 9372063017957968363702) (lf 9372063017957968363702)) (lf 9297942718657935556624)) (node (node (lf 12685107381) (lf 9150666037728258162766) (lf 12685107381) (lf 12685107381)) (node (lf 8523604055) (lf 13288128524) (lf 8523604055) (lf 8523604055)) (node (lf 8523800639) (lf 137455463252086) (lf 8523800639) (lf 8523800639)) (lf 7822239228152575868956))) (node (node (node (lf 1261056277933719577) (lf 7379517376979811090472) (lf 1261056277933719577) (lf 1261056277933719577)) (node (lf 118761216090310) (lf 891801247240732698) (lf 118761216090310) (lf 118761216090310)) (node (lf 8255283307) (lf 9224480000436622770190) (lf 8255283307) (lf 8255283307)) (lf 3522881)) (node (node (lf 100617059377319) (lf 9150404811357684154414) (lf 100617059377319) (lf 100617059377319)) (node (lf 14027448521) (lf 1157559258209747018) (lf 14027448521) (lf 14027448521)) (node (lf 16577896691) (lf 9224416956638909235226) (lf 16577896691) (lf 16577896691)) (lf 3178869)) (node (node (lf 11289920815357227335731) (lf 8855401027962940342330) (lf 11289920815357227335731) (lf 11289920815357227335731)) (node (lf 16711885015) (lf 15838576648) (lf 16711885015) (lf 16711885015)) (node (lf 9445854497302006923448) (lf 9224281855247157641254) (lf 9445854497302006923448) (lf 9445854497302006923448)) (lf 9372080975723843518480)) (node (node (lf 4228243487) (lf 9298239996915272777818) (lf 4228243487) (lf 4228243487)) (node (lf 761945) (lf 1062958370958917644) (lf 761945) (lf 761945)) (node (lf 2105585) (lf 1126010965704917042) (lf 2105585) (lf 2105585)) (lf 8855401011470265925660))))))
set_option maxRecDepth 524288 in
private def p23773 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x100c2b88ef30d893cee24e88f69e7317ec2fc85ff14161074120823f046a013c0a0877f11ee004c24e8a5a9e6b17fc2fc8f349e6f09bc5784f358932127c4794f338bfe17f420e8419047e08ec090827f088211ba29ec53d08493cc678e82489e5701545834f25849a3c7634580ec939b183c31748e792c222244b085f90bf627442ff89cd11ce126c55e4ec79d26109275fc19b031a0512513cb0500aa2b224b3c4251d7e0a2a4b0c5fb0bfe232425d494f84921a2c075472b8bfe17f42fd84390a5e10c425a46f78c761cac31944bf8c161bda25dc4bf085212ea464c23f08f308d409b447788f2109c23b469b944e288c1368a2e8a6f1be434d45318a6e10ac2984765847e08ec091465d8c1e19720a2c5f9028a253c20e8241047e013c4648764828b051449bc41d08260b02464c5f90bfe25942fd89690932051411f823514b6004c09e88c88c13012431486090c6a0202444c23f046a05023ccc2590deb092c200cea10d1d05162fc85fd12ce17ec4b4823b046a3cac0a2843508723c7458841459e5612442fc85fd12ce17fc4b285fb12d217bc20c8413028a1bd41ff840106e20de44ae8799068e143402d87e303ba172c394860712c21bcc3b2816509bd1bd60a285fb0bf217f44b389690832104c37a850d0a2a0d1c4ae471387262be237acf2b092217e42fe89670bfe25942fd89690bde1074120823f0dea1f8c1e281dd1112172c10f87290c0e1bcc79846f58bfe3cac24885f90bfa259c4b285ef126e15c438986090dea25843b2894d82ca0bec26f41d783ae172a49bc1ad034e1e6402c8936911307741e285710b961ac638883238e561ca20a2c5f90bfa259c0a2888903560c442fd8f2b12d217bc358895d1e660c8c2b88517126e25344b087650002017c3cc4961883a090411f804e929b17fc2fe8a2f1d8e11c2191c5ef0bf617e44b485fd12ce3cac1888145111206ac358895d1e4a107420c836b06ea25844a683230866098413f4f338bf217fc4b281631e5612442f7841d048208fc38986090dea3cc626f82fb009e1d92358c51506e20efc2b883370d621c42797cedf04993be61238edf8d1a2a9632880ee828b05142818ebc92073b7c07d468b8c9e118e35f868a828b17e423185ff0bf63c9425b823b1df217e42fe8967129a0dd42ff896505f217ec795849112d217bc11f822d0a2e069c588857108de11043898aa50c121bd426f8145029e240a231c5ff0bf63c9425b85f90bfa259c4b4823b08c63cc277ccef9126d118e20e84190a0610cc2318f2f04f93cc677c89370a2e2afa794c41d1e513cbe11f823b08663cb622381229e5717e42fe89670bfe2594226894d083a112c794c41905053c9e58a8afb071e2c12792c48b085217fc2fd841d082608fc11a8137057212fa791c2491e4310943418f1f8e3a1b3a78ec517031224da78dc5091e293c6602a8aca9e2f032c0534eb5854e3ad2309c71d0c253c562fd85f90b560ebc3004ed98cb63b6412c4f1386ba09a2788c5f907ea1082787c4030bc21cd43604f0d9e0a0ed2785c3cf0571139e2ff84e69e1319dc1124f0789b2134a782c329065614241dc4837906e008c0108822906f20dc00f89088acb123c21945618ac210bc2b24f038c1e1b32779c6090e2521b6201863b0e561b0a100c889040221b2059cef30165197e395865e87a703841e980be8d631cac35846c98c1a1b2420146ad8d961ab239ac7370e692a365478a8d04853c060e18d8c9dff122425e4a4188da160251fca41147e090a77ec1e7026d3bee28284329df3079c0c44ef7886a10ca77ac48908653bce31e82250c1a19f2778caad1556090a54eca9d153e090a392c6bf0e493b3e2128ecf01f13bbe74186a28c47195c38486229ddb1cac31d4eeb844a1bdc37c867a9dd31c243904ee78e6e1aea371c71d0dc53b962ff85fb0bf2279c26489e09dc7051c5324e9d8a0e3a7234bc6bf0d2d3b8622982589dbf3b143294ed58bfe17f476a4edd9d56095a302c6050cb53b6e32d825b1db3181434c4ed786ba01ea4b1c5ff0bfa114422989629dab114422989f29d6f3adc21246a58e121a9273fc47d08491946302865094f307242d646019cfe1804563805314f139fe3008e7e9da7004c52d46af8dde1aba768c4251d9f195438f86d09cff015473f4ecd822203b274dc14701f9180630085fb0bf2142474d85ac9d9709b412b4e9d8bfa17e474e4ec985523b0a763c4270bfe17f420e8419087e09fc23c4ec58e3a191a30dc71d0c353b0e2408ec18c060a3275fce850d493af62fe85fb068214b2333c6ef0ccd3aee2428ab49d7315144994eb78dae3aa41474eb5851a3ace75182489d531afc35346038d4e109430186d68c0317ec2fc84310912123474d85af157a2ad423d8ea90da61804352838d051a3ac61528aae9d532ad4209840b076a0e3423d8431085a10a42fe85f91d522afc74b8ac10aba3a7c1a48ab31d5f0b241478ead84b63aae74886a29d5317f42fd852d06622abc753c2a51d4b0a341268ea38d423a8638e86829d3f17f42fc835b0ab93a761af855c9d3708b411a81c89d330a941264e9789d6109274ac42504b63a4e3688e918e3e1a42747c6011d1b1b4c2124e8b88623a261ae832e9d0f127424f89fe9d0b1c243694e838e3e1952740c2c9051d39fe0288a829cfb107420c825d04f9) (q (ReplayFast.packedGroup 6 0x25a42b08f3d146e00ec5304099848217e42fd841d047e01343bf822d10d2007c49a81550bf617e443486410c66107411f82410ce601343bf802113ce097411d83d700f6007c49a80e9046a03fc0c488bf0132251421a805d0bf217ec07485fd141a27c428c8a9701ce22221ebc23b07ae03a411a841308320d1c0c4867687af17ec2fc85fd141a1eb41bc81ad0c6619cc20e823f048201343bf80dd087e093c205822d06220d74789807f13f601d431880d30e6e1aec1a683d7140a0eb417446778bf217ec4a2841d047e0904026877f01d217f450689f10a3228cc01d8a5c8ce717ec2fc85fd141a00f4339844f1e8622fa339c0e916222a542fd85f9047608d40c48ac903062512320c5f90bf600f42fe8a0d137211343398a2f0c6610fc133835d0c8119ce2fd85f9137218cc0748241083a1064209823f047601343bf803b000a22fc095843f04ce0d741a389f1149e29741998a568c83288c0748a330bf617e420c841314560d1c19989f08c7b051c54f463b8a0e3a7a319c23f045a107420582eb02a618ca317c62f0d021a7a319c5fb0bf2279c01e84cb1269181e365862c8103036c040447989fe10dc21e843281d3232423c80e88a2f0d7403a40438bfe17ec02188e688f3107420982b90582122c032421b81b606b41bc807f15aa15c20fac3c503ba172c05a873103af1b2c31e40c5887e0a0a04cc5ff0bfa10fc238405f80be20243f480990f7d017e02f8835011a261a05fc5031d11027e53b8ac303862ab2032c5ff0bf610e425b40619dd6137a02fc0930116218a025cee3153d00f602f803d0096297201ec5f90bfe00f440685fd0bf6018403185308097012c2fc85ff083a08fc120804f0efa017c2098235007a203405f8419146600ec53780650f56000c4d982b9058209fc24582df053e027c01840658bf217fc01e80571019017e2fc85ff007a20342fd8a0b0bfa282428a851700c9012e2fc85ff083a08fc120804f0efa11e447385ff0bf617e447984bb15163b4a021c4bb1516296a020c683049900f62fd85f90bfe282c1e2803d0c0e17bc2fe8a090e52010424881d7128607742e5851500ce27b2020c03d0c0e18ec0208abd0bf217fc11a823f028223cc0998a88808317e42ff85fb141607741e2803f81b202e201ec5f90bfe03642fe8a090c6600f43d58379035a01fa01ec5f90bfe1074120823f007a013c3be403d8bf217f42ff8a09007a27dc1b586c30c8217ec50583c501b217bc020821903420514035886707c2100c0648043007e2862020c7110bf217fc2fe8a09007a27dc1b580410d8619dc32085fb141607741e280d90bde08d411682250ce615b42a1814500d6219c1f081f5080626340e480871e5203140218a18808317fc2fc821f02c222ec2fc85fd0bfe28242f78673008215c201ec5f90bfe00f44a187110cee17ec50581dd01b217f450485ef083a090411f806d00de219c0a281a103f60894339805f009e27b43be837102c215c445d804188963d0a01ec6770c8218cc2fd85f90bfe282c0ee80d90bfa28242f7841d048208fc0d38f270f56292c1fe836b13ee01b40378867028a07ec11280c9003a012c3be80410bfe17e410d803d019201b443340418bf217fc2fe8a0914960dac4fb83fd0c663c9c3d581a70cee19042fd8a0b03ba03642f7806d00de219c0a281fb044a03240208a189e531b0c32085fb0bf217fc50583c501b217f450485ef083a090411f8543028a01ac43383e10806031400e803f00961df2525c5f90bfa17fc50481a70bf6282c28b85ef0e2215c422585f90bfa17fc504823f04763ca45254f27834e03641bc807e9d7b140c29646358e2a18d233cc6790449182606d86088d6f18d438a862880cb27b403289428c1b183435b46738bf617e42ff8a0b0bfa282428a851713da017c4a1460f8c1e19ca337c7370cdd2c3e43680b695ab1c6431bc6cb0c6d2a4e0ae84de949704ac4d74a318332157a0ebc51703ad1a6e549869b15aa09c456e49af8bfe17e44d7844d1e8926be2ff85f91e7e26ca4b0c63f0d8118ae31a87150d89182e305862a8c7f1cdc31f461188061b04308863f018d225609b84b68e0f1c7c383472b8bfa17e41b1855c81d3239c2ff85fd0bf617e420e84190826102c11f823b01d209fc4b08a4b152626cc4db872b087212d4244848b086204ac75e88950766113c79389ae8e57106420e827f0e56258411f823b025628c2549c69b04e63cda525c0e912c2106420e827f0bfe17f42fc823f0476288c56a8add04e226cc4db844f025622524b0c419083a09fc2ff85fd086e3ccc23b472b8bfe17ec2fc89b9093226ca074c961086e10fc2ff85fd08e211bc13580e914961caa545c5ff0bf617e479a8f3b1415292e21b85fd0bf6292c29780670a59292e4738503161e3caa395cac511ce2b2c1578a4a81d304342ff85fd0bf612ec39584b5025a06042188ebd0a5a0cc45498a8b01d22b12549c68b01d20154549468b80aa2b62074c0e90d16092a4b0c8e712c23d0c5188b0f961e126479c4889911223da587c5ff0bf617e450588891e6928c620e8419050617fc2fe85f914622c3c50489b31e8b114c45d4f43847e08ec0954adf826e12ea518c41d08320a0c2fe85f9161e2b7c51882731e7e26da7a0cae3054a2c0279fc44f11293cf62fe85fb0bf228342a189fa9de7) (ReplayFast.packedGroup 6 0x40c2168f1b0bfa17e42248af1162a2bec2608589051e1a8c38f86910caa096c74d834903161582391c11301f515060cd85408e170eb414f454191f217f42fc891d0a82246236cc5fb0bf20eac2d5465b8dde1c2a29ec6ef0e45055602e8074820705540818447087e1d920aac1010206111c31e801d045a08fc0aa8443087e10b445e853d1626196c1688b01053e22dc36c453d820610fc223844302020074116823f02aa21d431e88bd0a7a17f42fc8aa3154e196c4d688fe8db3040408184470c7a0074116823f02aa110c21f841d083225dc29e8b130506202232dc5ff0bfa21c448c844f122d14f645e81010206111c31e887506920074116823f02aa17f42fc814503163a6c32d86750db226a44d6803d1266130c29e49ad8bfe17f429f84c7125926a62fe85f9123a14fc48c49778bfa17e45518aa71552176447fc03d1266113c43e48bd8202040c223863d003a08b411f8155087e097c43c48758206111c11f843f0476048c43a48b78762180243ac1010206111c31e801d045a08fc0aa843f10ea098443cc809157521d6080801d088e08b411f8155088610fc11d88750ab72c4c0cd8144820721e42228977047e21e41168101003a054c20c840b088a0d9420e82eb0ab622dc08187ad05a6051457a48b788161074080801d10f20bac20c844506ca08fc11681530ab6110445b828111fd22de1698af090f326a4080801d045a08fc0aa843d11ee1d9445b89a9087a1d9447b8101028e21e245bca27101317f44044879803a08b411f81550816107417585ff0bfa2a8c43c8737117a228426488b6914317fc2fe88a09353040400e8419081608fc11d822d06ca066c0aa863d028a2b024bbc977158124365788b1306962c1243cc2d315412026404890d10f21134437497795720d2c55948ff8bfa23fc4bb49a78b7200ca4c6c2d105a62b9a4a2c2a51d8523fe2fe88ff1daa25124bbc8ff1352113c447471381de191e2128f1f0c8d0e461c8871315050e461c8838f15011b4e2ff85fb007a27fc2c589808b3713b424185b91cfe166c77486d28e6f17fc2fc873692bf1c243754721890613cc2ec872092a73a0c34249278932239a492cf2104992456241842491fb121c1c9828e916f114c4ef47218b3a3a3c390488589063a5243bc5ff0bfa26b44fe8453116d20262ff85fd10ed19ce4f289190992277a2adc5ff0bf223f448a41018ab62994080822d046a17e4217842d0bf629e2080c673088a2b042238ab308822aec2fc842f085a17ec2d585ad0832102c1d880a3075e202455c8365006e0d2c08281008ce717e4217842d0bf616ac2d6823f047608d41168a9d0c02028c7788673087e110c0a78abb0eca2b040cd8037031a097c44246738bf210bc21685fb0c0216ac1d88672820317f401b8101124e249426389530a82275a492c5ff0bfa27cc2a0895e91ff17fc4bb455b94ca2b0c2ad84470886269a44ac5ff0bfa17ec47f455b847e08b411d8235112a11140a781cb1de2156c492805114ed156e2ad8235045a072c222843d157623dc3b288bd06be263455c8235045a072c56185ff0826102c53b83b7013e0e444c084c9120d2256561842d084e17fc2fd823f046a2b042ec803d135e110455d84d9112a2af24d7cac3134f2b042ec89b292f31a5c12d4977915e3b544d348bd8bfa17e401e89af117a11444db48758bfe17f443a490d889e11444864877925a21dc229890a92c7032c03d49278bfa17e401e89f9089e22d2492c0cb014a015c03a4875924e21d4227892492971eb42ff85f912ee13244bc49498da23a5a36ac6d5084922162ff85fd110a258c4a4844f129527465688055161922162ff85fd11062214226887e93733b4407d49b3958208fc116823b046a2a7475f8ef08ce708fc116814f083a102c33948a1913e2284226888c917b17f42fc89af1179263606580a5130f015c03941458bfa17e40a248fd93b613244ea467385ca25820a2c673028a150429f88fc828b17e42fe8673028a150c4954961819600da374c71f0dd103f676d80fc928b113445849438db21092484c6d1084923fe50388b908a626c247bc41d083209f2479c5950b2200ca46ec2c915e522261528a7c90131074205844705c91fa613682488f5b133c265803c8f5703e42798ed08eff271c4e2849b11bd1df62128e9304ad1dae47385ff0bf626ec26388dd093626f239bc909133613244ca47299326236c24d89908e23110c56046f1906e1daa041c0d90352020a35dc5f702c6114426f469f890a134c1458ea90de11a0e1f685ec8cef0fcc1b2467391fe3ae44934641860a0f24210463b8bf606dc292857c8c6707742e443f9886a0fe410b85ed0bd618c6282843d1de918b62018961019102e606e8011078602e2315c50306820cb2120c1ad06f20136201862b00fd010e28285ac806717ec2fc8241083a08fc11a804f0efe00cc09b85f90bf6274447b8013008500ce20e823f0482013c02685fb0bfe10642098235045a0ae4160848b0c5a0b7c019814f088e09941418435112918b6248803d0bf217ec20e823f0482013c3bf82fb02ca0374026801d0bfa28342f7841904fe26e4226894d0df61b2c3168aaf156609bc02343d79db203ea04cc4430c7501360268a6480d704dc15c84ba809b17ec2fc85fd0482107411f804d0efe0f5c04c806d00d6))) (q (ReplayFast.packedGroup 6 0x121476ecedd05152b9e1648ab28c53011c0d683790c5218d4040492d8b0a162475b47ad8f5a17fc2fe85f9125a131c499491195f62b9c1368ad68e6f2bdc572826d1629164e35285851d1916362c68593006501ae2ff85fb083a104c11f823500d51b0e78f86c30832107413e869b0bfe17e439b87ad1216131c4884f1f820217fc2fe841d083210d413f846e9e2b3a84785c249155d1b1613686c495bf100412b46c38d860b0c34d8aaf15661b1631e82568d8717fc2fd823f046a0a8456f421f81ba1b14361860b0c6a011c10f80809e070f1c1dc4eeb9dc600b414d4ee5805a3b8e10980d29db3136453b84a4951714245454ed58ad6115a769c037006205ae0b5804e9d870d2c12d4ebf8696288a75cc2c905151aa631086a89d5b008c0234eab831a03ea74fc3491d3b0cc41954e8b875e3a2a74bc3af14c93a566b3805119392a7e1528a9e9d270ebc54a4e8f83ce059c1214a5794ae29541214e858ad614721c0c07307020d9273fcc5504de2cda738c27308b1381e1378b569a530d2c12c4afd8602099257ac27311412bce1c68a6515e30d245114a93854a2a4a564c35d1e26099c17f8ac895ab0cc41964ac984ce299413d8a6e955316cc2d682110d0506d60da857c954f0a94551ce8d084a1a942318a9f851a0e3454f4aa18692096254fc32d0662093238ac2c30e292a561ae8a64952727f421282c308c61c52545c3af06592a0e1ae826694fb0cfc196494b84d6252a53cc509065929de37186ce94df0e5c1d0842094cb142419749d59d1a1094352846313a929762208a5c94c31094165897894bb047c0c8810894b70b244b34a4f8d2e0962525c4d908b1047608e81069483140451bc437086528ce12480190c421a322d8c26904ce0b0c13587008b5f16c421885ae945f043c0754a2b9d8e288e164825a94330b241294a09871a0a3a502cec704b127f6152896693f33c8445049f786fe15f24f9c18301dd2796751828a93af043c76749d5849a0c5414649b384e209624d7c18b021a04224d6c27316a126a62b5851e93370b2c756828a838b07140e382428b3f167c21949978666091a4cac2a9131b00ec00c4977830214ca4a6c26f04b1252e37c8264923301546944917823203aa38fc15d0cf11c7608681068e2b099413582488e130a94380ceb305151bfe34386db094d1be6161828a8ddf0aa414546e58596096a365c4bf0d8902ce06c80b28483036c12043f98bf20fe20fac0d903e9020e1b98082843717d410d46338be618ca35fc5f715251a762fe8a408ae317d42b8456f8bea15ba05bc0d9016d02d606c80b48bc317c42f0456d8bea15b2024c0dd0091011606e804489bf17dc26f407f81b601fa2e3c5f30b8d172e2f985ca8b8b17cc2e245c98be6172233ac6cb0d39191636586448cd719d433546218cea188230cc6750c31187e35f861e8c2f1afc30b46ab8df21aaa35ec7150d791ace38a86b28ce31c5433846dd8dde1c0236dc7090dc91876384861c8daf1c7c36e46158e3e1852366c71d0dfd1b1e38e86da884b1b5c21244038d9a100a362c6c708051b0e36284028d831b0c201467d8d82100a112c67d044919ee33d8224922b176424184d4818f035c063404781ba011a064c0d7019122de24188b68893123422446bb85f21aea341c5f90d0524162fb894c8e57040439548ff860a3c2a2f6c7ad1dc9013e072804e89cb17fc27244e38bfe138a2eac5fb0ba916062fe85808bd717e42f6457f8bfa15fa2bec5fd0af915ee2fe857a81a7037c06945e98bf217aa2e9c5f90bd117462fd85d28b9f17ec2e843d38bf6173a0f5c1eb07a519fe11284031e0619fa340c2250d0219fa47cc0cb006123de08880fa917b121c23f8dc0916f11f46ed46eb8dd622dc70c84fd1ce122de27c84fb1c0d1bae27a84f709e638220abc4251d0a1baa0a8c1510452055a450c2a5049121e6198824a90eb121423e8afc901304042ff85fd1e6611c23b2ce910c911b3e36784248e4b16ac388c38d1d6d1bd62fe85f9007a2794226899a8d4f167439286a68d230e3434846d188020962348ceab051d0106347871d0081195637a82568c7b100412446278da22452021c5fb0bf2010a312c5d90079156e06580ac8a83040474e44498bf617e41d885050b550986199824a829b04042fe85f90abe15740c5834901f9051633a862682071afc3124101847e08ec0808103087e3cb2081c103020211047a141038892098422587650203040400e823f045a05142208153020621d443c4103828a110455d8145088e102c20e8101003a0bac081842d029a1c2c43a898d0d21053611a822d0892072c0a2844708161074080801d05d6027c4a541458206040400e823f047608b40a681450892098421f844306ba18f42ad4449820610bc2168f1484c3040431e840b083a0074175823f045a0534081842d0bfe17ec2fc823b046a072c130870b131a247448d8917120a11242c5843d0a822c8a130c235045a072c080863d0816107400e82eb047e053404f82611209112632a8aa284c304041698ab2828b0514388823f045a040400e814d0c7a202422588f6828b08fc1168101003a053411d85390336112431e880904c20512224c5390896112243ac447088223da438c56b0a951a462ff88a10d22114c22789948d2317fc2fe89df08a2265a32ac101131a) (q (ReplayFast.packedGroup 6 0x13d4226c101047e08ec11a822d09b2265c746890912be1b5c38382671e0e115c1a48143021a152c08380f315390f6e04c8ac0877709ac79e43918a0a1caa192c44d08a6112c02185ff047e08ec11a812b027221ac122cabd151204cc523405996060a94572404b808617fc2fe85fb083a104c2058583009600f437a847f072216242c285b900b2091415b89c507660c947608ebd15fd0c962ff841d0826010c15b86cf1d42102c4e283b3007a04042fe85f906620c94370855d138214fc1268ae2848b010c2ff85fd083a104c15e89c8839b263c31c40598722012c01e858b0b0617fc2fe805911ba262202cc391009600f42c485830826102c11a822d00b2021c1dc81cd0da5016602583910dea11fc01e805907c6091401e892d15ad091637a82a5016f0abc52940598dea0e4412283bb06ea0bd42de85ef0d82016477680b6877728441528a12848b222454040b78b06012c37a803d072216242de85bf048a16e405b8273054a28a205bc41308160ecc01e81010bfe17f42fd85f915ae2b8415485030a5a02dc370855d0ffe14fc7a042458bfe200c05b82af05522b5a02cc6f5072216f41ba85ef05ea19f431f86c90b72012c01e85890b0617fc209840b00b209141d986d3013a3d0442e85db018d09161c8804b007a16242ff8245013a028442e8203018d091637a83910b72012c01e85890b16160c2ff85fd0bf61b4c7a0853f12fe0c9c370852d12fa091457040598e32160c02181010826102c29c856d035a069c02c8565076501662ff87a700b224fa1c8c6f508fe012c01e85830bfe17f42fd85ef0826102c503837512760ecc4ff858d11e60f6c1c886cf1316021c37184a109460bd41dd899f101602743088864933f03640ec8015161d184606b82030c21263e31f80c6927717ec2fe85ff0096281c37a847f0896040449d898f086613a428186cf0dc612847a0856b15fe0a94570498f8862040421985830086123a49dc0990d35237611a822d03951bd60218abc8097010c26c804b09f62b2a025c93b04d611344c784d9090e10947548043090e1074205804b11ba0b9449686f48097121c2c18235045a265c496828f071a072c02545478bb2151a4cec04309f213cc58380991631265e08082c304c9263e226893b0bfa17ec2fc8a0d008613644c789970bb22c624cbc583008604042b2c5070ac9263e2c180430bfa17ec209840b160e0ecc1c78a0092e31b34367493b95ae09cc514490d831a03f2361c4ed0d85232608880f88e6f2c0457f806b89d61092021c04300d5150639b85410f591cde11f823b046a08b477846e18826102c19083b28ce72ae425dc0551559112630286e081d310e42194065957e3ce4074404b8bfa17e450188f3131d010e2fe85fb0bf2107420c806500963c7c13e8043089212ec34d8abb158215ac4da8587136d11260218aaf083210740258f1f04fa0194286848b0826102c3398449162a1b641a38365121a2c444ce44498916112436c8ac2889319cc224804b0832107478f827d00ca14342ff85f908260d1c39b89a50982267a39bc0430832012c20980650a1a0d1c78f8aaf083a09f419988c88ce7012c78f869a80871124241848b00862b0a224c04b097624ec78f87370916019455784490832107413e85ff0bf62b4427886cf1d4219cc2b58b2312e210ac28384b5161a0a844cb4971897624ec245806500963c7c55784490832107413e873715a213c43678ea10ce615ac59184250d2e2bdc08085fd0bf22a842ae4673846a08b40e585fd12e2027c4d083ad0ce60a724d0c50d0bfa10642098347161a0ccc4d0493b891601940258f1f155e12ec2248419083a09f428684130db20d1c556804300aa232628685fd0bf608ec11a8aed04da2c2c2b589b51342146c0c4893a808708d4116804288932c5436c8a268087010c22481c8897701942768aaf00963c7c2ff85fb119212ec150869b1e4527be136877c926715ac2a346d98a121b62357c9f31589012e0258aae863f120c212404b80ca012c2458101047e08b40a982df04ca09a414d829f04d60d24150838d04921a24357831f1e262ae2498cedf0491247e34b82568d8713ec5664065957e122c11f8235026e0192339c2a10491012e7ad804b08722afa025c6c31e76012c3958ac08097012c55744cd8c9e03aa025c50d1eb610d4035848b1e7617f42fd85f90832104c025848315862aec2d583ab0ad60d1c55c833313de133448f404b89d601ac36181010d9e1b54363865b126224cc2b5867305be012c0858107031604342a484c91da924ce7ad8435157524c67ad8435157613ac29c85fd0bf215ac33989331e7217ec2fe893115121434035848b1e7617fc2fc8419082616ac1d58291068e12ec48f812d0a361c4a7adc06b09163cec08084329eb31a2c571487189d621c27abc41908260c841a34f55828e03e218fc4ef06660c7a7a9cb1f09d613bc591809916193d4619186c09e9f11bc55d4f4d9e42092a3d6c055157119ce3d685ff0bfa17e43394f4b898e24ba7a4c4ed0ad617642a48f478cb61b527a2c3490a951a2e04c868b15892c46582833316213cfe1b182689e7b04045414f3b885617ec2ff8431119212da79ccac30bb22b0279bc41d08260ae279acb150bb22c4a799c4c108493cb648180ea9e573a0c07d4f2992121b5c22d4f278592) (ReplayFast.packedGroup 6 0x2bec2b787170a6e09d408a89ca84eb0bd4152827483b710740ae85fb0bfe016405b89e10bfa281c019886b0dea010c20981db086e0adc4e58f410a7e27d43d38e7d054a225456e41db8bfe17ec08a89cb0bf617f42ff8a0700660574021843b1e8211dc29f825d13e904560ae8f3680b302dc43586f502ba10ac02185ff0bfa107420982b70f4e045421d847703b600f41668059139226ec12e89c10a7e2b0202cc04302ba21d41528f4115c2176427582c500b10b3608085ff0bfa17e420c84130aba026412e834713be26ec4e982a50a2a2b820edc26b083a05742098043056e10ac08085fd0bf208fc11a849903b6157412e81390ed5076e24d8499083a05742098043056e239c43a82cd03b62c7c5728f5311822a6a0edc42b085217ec2fc85ab071a0a2478a86a0822b1bd425084370f4e10740ae841300860adc05b886b0dea10ac08085ff0bfa17e411f8235022a076c2ae80990d160a9409c8a271392225c4dd88e108a6097419241db8bf217ec21584290b560e343d3841d02ba104c02182b7016e1bd443a81db054a3d0416284f715890b162fc85fb085610a439241db807a17fc2fe89c9112e0a2435086a51d423a3429d8b13058a2b8a08ac03d086e1e9c20e815d0826010c15b80b710d61bd443a85ff0bfa045479a81db059b010c0ae88750bb216142c48f410f21045601e8437083a05742098043056e17fc20580990766045456e8b15054a16244e24115882605742058099076610ac08085f90bfa157401e841d00860adc43a85ff022a16240edcae500b22a6c4e4889703b60b162298248822b17fc4ee825d10ed02de0ae80430bfe17ec20e8413056e02dc4738115098e272a05bc0b7055b3ac437a41158dea10740ae841300860adc465811508760b0c4358875020217fc44b826504d62a2420e815d0826010c15b85ff0bfa272401e8f0b03b706ac286868708c61b6c21284a50b0a14ec0ed80e7127a14ac4df83bf06e2171c358856c822b10740ae841300860adc05b886b0dea17fc2fe844b086e11dc1358115119610740ae841300860adc16282cd058621d411f823b046a08b41568a8d152e0a9444442ad883a05742098043056e21d42ff84a30806225c45482a50559128e01e841d02ba104c02182b70bfe17f425182a5139222243ac44a3885610a408085fb0bf22b842dc8ae504d23d5c2d54403808617fc11f8235080626fc24f813911d9100e2ff85fd0bde0efc15682a513921cac0d58371142a3bca156cae10e56144c28d849f0e2504562ff85fb0066131c75889ca816f0b0c43586f502ba04042ff85fd0bf608ec11a8a13152202dc01984c707c6281c45c826504d62b5c08a8afb086e2bfc15589eb0a3206244a042ab82ba2b5c435804310ea10642098331068e092c04c84630e6d04562ff85fb083a05742098043056e272c15582ad0bfa281c0d588750896045421d8403066214ac12589410d0e039c36d84a2880714342fd85fd0bfe281c01985ef13d614c41b881810d92100c38c856d0a76177c38981310d0102de37a815d0086107420982b7016e232e2638926918b13bc2758af901322c02460c9430d9e194475080ef0a36092a444c5ff0bfa2724124850f1e4102de0ae8a910dea02dc0998a52816f010c11f82350272057456b841d0826010c15b86f50bfe02dc470486b82ba21ac5738ab490d708d411f80430272057420e840b05ca1bd42ff85fb082621ac47589e1093a0adc4de486b846a08fc021813902ba107420582e50dea104c444849f10d5222611a823f008604e40ae841d08160b9437a85ff082623a424c886b856e1daa41ac23f047608d411684fb1de1055e48a84f302ad1f3e0218f188a8f13cc7a385468f4f057455a47918c060a223accae10832104c1988347048e02642318b1d0a761092395c5ff0bfa272428a89be8df30a94124846309021092370ca77094d1a6e22880ea82bb12ec0ae8ab88c7300cc2ff85fb1e96246a308c03d093200ca304c47d0d9e3b643718b13094e10dc2dc8b1c8bb73b4474d45bf821e0f5a2dec3ad053915962c48834894310dc26c8aba85f32b0c79c89a7157d05760ae84290086107420982c1053505760ae835d0852010c17c8321126e0a7217cc235045a10a436c81cb0856010c2ff85fd0bf608fc11d832d075a0a4404f82f9086e062409c8457119e231446a88d7119a236428c8499162d115e021824485f339f434d809f046a08b40e580430bfe17ec4b7897312d6126454380511595069e1a0832a82bb10ac19785fd05220eb419584290db2010c2ff841d0832102c11f8235045a019c0aa805d00c6034c7758141009e0b7c13f81cf048a027c46287cf11a21e4446a88d7119a1d6446588c1034e0da40ae82f90022000c304444d85963b721ddc043157a2ad4025844b0086107420c8413047e08d41dd82b7155e09f4152813911b50eee225841d083209f455a804b0086107420982b7155e0a94192c5ff0bf6264424d89928097012c192841d08160b94225891115ce010c2ff85fd13be136455e404b8096010c1dd8b1b1606120422b844d01322c8c56884f71d1a1a9437c81011e25115e02180591635113602589d107771bd41dd832504d6113422b84e9158e13dc3958b0a88af09ac19286f5089a13a422b84fd0e562b3a226c47d089a0e44560445788fa)))) (q (q (ReplayFast.packedGroup 6 0x127457e84e488e711042394531888a3bea295c1950215146e141826689bb137428ac2d105a637c2289c3cb0ba1143e2e8853489bb315c1648c5889b70fb42d485d288270fa420944d58b721482264cf510b8d12ee15389e50499128e1398248894300ec005449d8616139224cc44900150afe6f9826f1bcd0aee15f84110575115e1fa85e888931864346442184de092220ec1b900e50eee1dd845a88330eac532441386fa04e2205c2d1051d100e2218f3e87e3072c05243db84da116412b83bb8d2e1b7a1c8c44704c90e3e2168427097a12dc18384e486eb0dec1b5c3f102290d1e74886151d06096400680fb069201f40c58078864b0eac14e42f99d063a4412c854301f50ade2ac81b4855b0dfc2bf427586be141c195425383761a72122c65f026900561228011002a1d6a122c7d100261d12121c11308b6112407d423f8dee01fa11dc3ab14f108d61e483cf065908b62448ef683b7047c0c98108805700ac74741c580562b220a6c02b14dd04f601581c4827300ac320411580561082080c02b0485012e2a284d48057012c015848d0db219ca07bc2a100870b0c14d402b897600aa019c9710a3900ae019802b1572141c79c403380562b0c021803301ee13fc2838b090b722c1a07bcab900862af4015850305f1027e0ae886080cb02343f3402b808600ac55e403d8a422a94382402b9586019404f85b90b1200f430884d9093600ac08085ff0bfa17ec55f8abb0a5a14bc2378331030209ac5578ef91511027e561806511e617fc2fd8235045a00cc07b80331e7200ac08085ff0bfa17ec11f822d0272053c04f892f0586136408a8f4e827317f408085f9006628c479c4115820217e42fe855d047e08ec11a822d029e2a7404f814d04ba2aca07bc4c90396262a04fc5ed0c71019656181010bfa17e411f823b046a08b40e580650b7200cc79c8ef10aba157c2cd809f158611fc08a804b12861094302869701ee1b4c1d687ac81ef062c1a48033005604042ff85fd047e08ec11a822d09b213242638abb08e211bc086826b01ee094c54e8ab301fe097431c40658a82019208ac835158502de78e824a80b30b7c14f404b80b2012c561409989b2129202cc043048a076c79b80b7047e08d4021813d156a0ab42fd88e5056e17fc4708059013204542408ac1119614ec4b340b7808608fc11a81410272115c05b40598bfe17f402c40b795720adc2ff88e1022a2ad42408275158213d405b42f587ce080c78742c58fde21040458974857b0ebc05340938f5e2084049881e856f010c0258b1b03b61f3c58386011d163c6a13ac39103b5012e0ed8ab5008610742098487056e012c4ce813911ce176458c8099160e091e1c78ec082730ab455a404b883a104c02182b7022a176402541158c22239a025c41d0826010c0ed82b70b06102c11f8235009604e408a83db076504562ff85fb022a237c478849911dd012e20e84130086076c02582b7005617fc08085fd08de09ac55a85fb071e163413a8099058a2b64450824711cd09d62c6841d0826010c02582b7005617fc08085fd08de09ac2fd8f4115c6239c12482478b12118c79989ca822b04b42ff85fb1d0e0452025c043157a076c13a80991576010c015804b156a121c2ff85fd0bf6107420982bd05ea2b8c58e82a50a0614b415b88e70662091c23184d91396161421242f59576136431242cd822603e215ec1db04ea026455d802b00962ad424384ed0b722b042b589090daa1b5c36e845b1d0a010c2fe85fb047e08d409c8a8901ce23d213ac4130b06102c1d98ab5090e010c20e82bd059a09d427c8ab5055a3b0213ac487008617ec11f823b046a08b45838a57055209d2166c043083a104c15e8ab50bfe17ec11f823b046a08b41c78b05160e295c15488e70b1213644e542c580862c1c1528ad884eb0a344738593138d076e13a802b03b50aae1648edc84eb00ac40441db87762aea0d5c4f3084905764c2808b100d04c602e807880b301644e441158bfe17ec3bf402b82ba2ad401586f5086e2abc55f82a5046a08fc0218139083a057420982b71d76115c47385ff0bfa17ec47288e311c2143c05bc4c712cd00ae7a1802a80b317f42fd89cf0936238a016c2a712cd00ae0ae85ff0bfa1bd40ed84d9005600b423b8afb054a2b72016c6f503b600ac24e84d910d600b455d82a5086e2a3c570805909d63d6202cc2a50086057443a89430ca21aba016c26b0dea076c015849d00b2136405b886b0086057443a842b0bfa17ec5488afb086e2b5c57f88c5055610944a184630ca2092c07783330a322be44f1825d065500ae02c803303b6132437a84d909ba02dc435815d085604042fe85fb0bf217bc20e840b005604544de89131132273c174825d005a06ac2ae89c3108614fc1b583df01ae080c54c8b130ade10dc387871b0e6a1a042f081310d861822015c05902ba010c2fe85fb083a104c01582b7139d00ae2ff85fd08ee01640ae80430bf61074209802b056e264a015c6f503b6136402c80330992136c05b886b049e05741ba802b0cea1c640ae80430bf6107420982b70876226428681ab0ae100ae02185fb083a104c2058277056e26f4489889905d200ac002877283b7016405b886b049e1bd40ae842b020217fc2fe85fb0bf2281c4f088b90356076c29c855d04ba11dc4d8889506ea) (q (ReplayFast.packedGroup 6 0x224045875103a200fc24880e105ee0bec1628467095e024c0078244816319ec33f860b0162011224dc3c50b95022603280df011220c2030c16505f60182234c2fb0d962412233c0df01c2200c045885c87cf037c0708065081a08ac2e9805f083608e42bf859501ca11a4233849b07ce0004003876e8937037c07087c9011620621f3ca390bb228d2129c06504a6260a04fc06501be038404f425381be0384308420381be038c03a41d9891212c42cf41d5888a10ca0abc48302ad06a6283835f065d0576283835b065d05062ec854c8187140c19640c1886e15cc237408f886e15cc238408d88fe0232041c5e900ff01fc2c8858b10c501fe2b2883080cb037c07080a914e900fe06f80e1015229d4032809b007d019601f80df01c2019404887b280cb025c01fc08f083e08f404180e3011e1e74032898306f206b424d80e10fca03943b380df106203541198415047a059417d807f02ba17442ea80c1007e07640a040c181c61e74072876701be20c40708203018207fc0fd805f0c52241c4a385a1000204a4445403f82ca00fa03fc16506f206b40ee807f018600fa03fc3c505f60902032c49b011e038c3ce80e10fca03943b380df1062019420d823901aa08cc20a81d500fe06a40cf81a51116251c49c84e70aa6260402f82fb07ce13242ea857d04a6057429c896d078a0ddc17a44c981c61e7407087e501be20c406a850d0a5214944bd815d07820dcc264449b811e107c11e85f70107138c4c0407f811e19040ea866301c61e7407087e501ca1d9c06f883100ca106c11c80d50466105411e82251e1218dc312832312da01fc4458001010625ec2e385d50b02057423383c50c66260424d81418282234a03fc08f0c820754331806500fd190606f883101c2080c0fd805f0aa6251a0eac0e1011e1f9406f8831046610540ea81dd127219040ae407f81c61e7407087e501ca1d9c06f8831083603541128f090c6e0c8c312896d04a6171c4bd837300fd189631b83770c49171e286852302ba0f142e3466381ca1d9c0b081651116139c4c046538836037c0d481a51032209c29482528c73106c11c80df0e7e1ccc2f085390afa143429186388aa3103411585510bd507de06f80e103e207dc416855300bd190629285d48bbb037c070808b0aa6017c072875105f6074420d80d50c7606d430488610b5e143459085c70e6217743644553881a08ac2a985ea8c73171c430462580060202047c08f0c491686206822b0b4211e42f5462581be038404ac0950f7501962c1840d045617a40324611900a022c42f460981160f14430459581be0384071878901161e0a273c41f047a11a4273406581be038402f84150466160c2e8858900ca037c41880e101121f922c4c0df01c216542c5809e80cb037c070858900ca20ca300c48503860e4c47e85d90d4d17fe2af81148a3717ec28d45fd84da28120b7c16f009d17ee13382ff04d1125624a85208bf313fc07445b58a0a12242da45ef853a0bf414f45ed891214042e685b286eb1b5c32440c5880e102413480c504c508d617e8509046a142453283750659177e124828704ad164e23e86ce8a770cec1a983288a5f04cc075451781ca037c018449981ca037c16f8030839b29a41d68a62834709bc087894e81eb29fc1378a1e81cf037c0718516816715cc297408d8b7213b43704067839a02d201fc07f0c6a19e200fc0e501be00fc3a780f50bda20a400f80b3102603fc411802f1476008c52681a31d2208ac11e82390466037c0718066807f164c11c80df046608f411580e3142e14ec2ef803f011a019e03a8a4906920954528835d00aa295a01fca170a7617b407a801f01ca039c3b080670eda0f041b98a4901ca1d8c115823d047208cc51f85ef0cca198c30a8ec5001603bc0d481d9047e00fa073ca17149a0384071818100d20cc407384990495039e115823d047208cc51f80e501ce04dc3ad45ef82fe13dc0cc8a5e8b27007c526823901ca0384119823d0456038c34786951d42199c2c9810d01661d1450b80f50bda177c51f811904962964198844100d206040c48a49086e05fc23a84f70ae6297a2c9ce91149a068e11c8233047a08ac2c98a3e8167000450b401f81c603d42f687970332007a046c0e501be0b0c01080311475007e07180e10f02037c3c385df0f3603943a080f50bda1e5c00f879501fe1e2c0b08a49011a283c1158a5f09ee01d41a4805509b629543d2835d0406294412c86950cce05fc02881d5034602ca2efc0df01c206fc04580a51479164e07080e30c921a142f740f5949a08e407280df046608f411580e31486164c50b8a3f021e1d4c409801f0bf2177c07a45f981c2038c32c865308c63b142f7c24b01da0cc40c08068803f039406f801e811b038c06f878701c2029c3d0808d147917b606f80e30bbf062c039401f8286007c0178a3a8b2708e411e81208a7708e407280e1047a038c3a2878100021f0c29d859301fe04822c9c0e301be01ca29dc0e101be1ed40728745005e1f4c00f8a3a846309cc1368a24827f09cc2b5824b0a76116a09dc13b046204fa2c6c2a7146516161698eca8ae3121475c456f81021adc02341b1803e07fc0644129836205a407f81288adb0824069835907de0cba2afc38306f6099a2a0c40508220ba229dc4630dbd14de16f829a893b) (ReplayFast.packedGroup 6 0x162e15781330b151ac62418e6a80bf11f402f46af890a250a356cd9708723662330c661087210d46ea46ab86ea292a354c35b04d11a9e17182db02291a7e72284371c851a762318ea91296092234dc48505a23ada34ac3b105390626071823301c208e40c480688d17338c21c8ce48d030b4434f4413853e104c14d467f838636ea33dc5630422115a209c2910722104c05846798d520a32339cd99086e365202fc4d900bd199669f84391a81198e6478437192519866e984371bad195e32b8d3e8cbf372421a8dca8cbb370421a8dbe8caf10d469e46538ca610d421b8e5a8ca7394c21c8e548c97187c32746419a8210dc69e463b99da10dc67546399a9610e46a446379a9610dc6a346338756341a314c629086a10dc680462999f610e467c4625981e10dc605460b8c161b3a08dc11b0cba1bf2308c2af0fd1182e75087e88c133cac342460189e213ec73745f589e235b22f4c3b1053d177613785c68bab16dc25340438542010c12b45d384da1a64346825701ee1fa22e5c56908b5172623e8d968b8f2b7c21042538232094a2dac26f04ad16be1398119129d162e2128e8d0d9e118c36d8ec50b1609222d1c4f909fa318a2d0c40508220b922cfc47d1b95134e137865480bf134c02f88c88b2b044408c8b6e8b2311f46da458b8d3612922c4c2a1124915961f58f028ab30d2405845538222043c59f4551853e0a6c1f483c9076d15362428a2a8a8f046405b45298c2e193a292c0ef092e1082291c10d01d9139e24282c91d6d136e24385fc89930e344a244a781de129c36d864a896703b476284830d9d12be102810086a310ac2138350895b19440a1871d01d90d461a8855f065512ae240826f13f112a60288c22892b11f41528a5a883b0e4c760436b853e17bc1b5419183221074084449388fa1092235c199021111a610a85e888cf0d7c2b1444f8496118c200c48508490ffe0288c5887cf288c1e1c3490e220cba1bfc56b0bb215221bcc26f04950db62428c48864b09ec1aa826685f70f1c1e7829c85130a9414442f980a2315a17bc24b1d460a3a17ac18d10e10b5663b843518f10b3e1a9833b065501f61d5832c801b01f400642c586a60caa15bc24b080234a2158c26f0f3103561d580d5046a0a7a141c3850655097e1e3811484bb0d8c133425381da146422d42458222060c076424192a6092a112c183007b089401e824d0d1a1a2432886dd092a03ba01ec497092600f2112c6d51286249436e86510a42127c0774219831605fa0fbc48718a507d61368f4c83e7044413680b683e3060c62741db84de043c05b41d988260a7a0ebc0f7049907462418546838b17dc23441c188fa3b620d6c0d705e9069624089fc82bf10fc0e2414f89ee18020a0c4eb1d0904d627589a8825317d412041278be607d2060c43d0181023e21e808e824b049c11b812481fb10f40ed40d5891a0c9205cc3c50c6502c62238268813f111c133409586fe0ada049c20b09b5024613682f908b5022e1c6808986920cba041c273049501fe223843280cb0b4c0a380fc80c313cc0a0405f92be195a024c4450332042a022c1e50b46173a01fc3ed0bd10046032801101360044032809100ca004406f80e1012e1eca008c0e100221f9403280df01290046032803f0922037c04485950116018403f805f043207040fb825306f2004404f86090c661cb431a808100ca022404580df01ca1d442ca806100fe017c10c803f092207040088609013e18cc398862510761cbc25f81f3104a07c44168001103204a4225846b120a119a008c06501121654045806100fe017c0fb825306f2037c07081f3104a07c441680e50ea2074401f8491081a035420f808308ce0bec02480930966210400883c301621bec30386ad0d92011415882cf003a0a1417488468163039406f875105f608f411584df089e206407f814e80930bec00781350cc2197c30386f30092137c000844b02522062041c0df01ca1d4425588410022291203fc0e501be0194044808b0ea200fc2fb85f308ce218425588410022283a030c0e501be0194044808b0ea200fc20680e10456057c0b2809308ce12a425680610bd217ac28285b280c3039406f80650112022c3a8816508ce00fc070815f012612bc42084ad0c12027c0e8849100fe18cc39881d70171017e06f80650112022c0e8859501aa0384119841500c20ff41ff836d06e60de41bb8855109e094c41d85510ca6017c34086390b06162429185ce80c3037c03280890116165401f849101c201840cf81ad034a20b412988270aa6017c041809f0c1216bc2c486330e621c9c39a80b107be21542ac83e70bba119a058c0e501be0194044808b0ea2035436482fb0bc2119c29c83e6810700fc20d8233082a18ec29285b50b9d018607280df00ca0224045875103a2165401f849108360354070841f0cf63c2411286ab0c4a20ec1228083016219fc30483c3058a12ac233828308960182058c0650112022c06f883b07f6007406f80650112022c0728751007e124420680e1083e08ac16a884705d20bac142848b04ba097c42a83df00be17a42f585050b66076442080110561020e06a808903a23c2412286810e6619ec30580e501be01940458751007e124420680e1045602c402283fb001e004404982c50966027c2e485830105091607280df00ca))) (q (ReplayFast.packedGroup 6 0xf9431643cf879e17fe18281148bb715142f045818bee1c7a033c3e100cd0c0e0ef82070201091e27c824685f713d47638d2882e70c0c0b9422b846217bc1ae82df05ba0ca417d822a8acb051c013452796d62dc40c18b608a2f2e1c1368b88857f0afc262c27104e63782107c111171d034e10780d2897701546e644af86663822234c2a509de2492232c05516e5107e02a8d1c8827104c641441b81960292209cbbf026632e2206cd1d07e3015468a43db9cbe2e9c1a4835d06be38ec72e83db09e63a44398890887b72534711413183320d7c098827487b3111c05885fb07d604521dec269085e0caa1c2c0cb00e90bde13782cb05ed0cd619a83d910d90dee198834906e10dae21f8f131d120d740af832507d60b9c2fd83990229042e0cc836302150d4624185da8217110c058809f021604241a8851b08da01cc35b856086a3101c1c3807308d21582173c32b0aca0cba172c50904590b5e38e84f90db50a5645e87310902371a149c1a51a910a4602a8d90850332d412fc055195908f624681d881f33b6c07c4239822604fa007c00f06f508d600787c88467003c1b54231801e1f920d7c00f035d08ae00785fe8407003c16b41cf801e104a0e6c00f0d4d035600780d48377003c11a402b801e00aa0afc00f02bd0536007814c827b003c09e4139801e04e20c4c00f1e21045600781148203003c0804137801e109c13483eb0bf60cac1a8825e81ff109c0cc81090ac611940dd8527070a1602068c0d11da503d621184ba81cf192c4c640e5891214c2071c35b1d2d038623f842481bf11f43d940a788721e22039c5050ac5007e0a38156802b0cc432a401190f6228c012881c801f2aac262841f083612bc073807304fa004420680e501be08cc11e801505ca00c41ed83ab052208c409b800e802b12bc008841f0836039c039827d062200541d68231003e08e4072823d025601440e68a85143e29cc01d81190ea50056257820306be0d2403980e7081a107c173841b04fa08f411581530501003e00f80e501c200543f58769001e236a039c4af01ce004431e80df01c601cc1018321064e029c02881cf075e29d2053c3ab075a110420d8233083e08f413f8189086e10cc07a83bd05260a5409b84730186145c07f80a6877b122c0e740f5883e08f43b781ce814f0fc402880f514f50046119822b0022072406f80e1014d0a061188281077a0db231ec4af0472037c11580e3040601cc1af819a8c470b4c12b4027804e188c07c4513891217e21f8c3bd01ca038451d8a6d002a1ca2118c3f104622b4a140c41b083e0a041f883bd14e229ac53384f70bf9131655880e7095f015455b44158ad6090a1f8c23115b609c451041cf839e0f6c1f841cf881a08cc20a822b039d0fc62068233082a08ac0e583b300210f6e06f80e1046608ac15e83f0839f073c1dc801087a70b4c12d4007800e1d0a1dec0e501be0ef2118c231145a09bc57743bd906e0ef43ae80250e9d0ef607280df0de10b9620680e501be107c172803086e309b43cc433d854e3a92156c26f129a0abc31e42838afe0ab41414169821205a408540c387a6144c06185d084ef081c295417382e6013a107c20f00f1074e128827683430d7c74b40c3867a030a0c2c11104da1b141ed82570caa1a3c34c8e91077a3b14363860501da116c07d80f903a606841b8851902ee0614336860d066e131418b8908835f06bc257453d922a176429e460f887e10ca2ffc5ff05d516761ac832e86f70bec1bd429187920a441dc453d8b3a14f437643d18c1e1cfa0f6c4b9096a07b41e885ce8fcb10bc216829d065a0cbc1e7837b86f60daa3e9c0511aa91f461538ec08f9f0a9c146430b861612d23e4c5ef1e220a7a3e1c0551ab91eee6ae80551aa91ed609980ee8b7f09bc2df41c581ba07120d6c5f103591ece2428dc08e570a1439540d5891a03523d7c4eb126502ce21b80b28eff11143bf4773886e1dca300c4fd0c010c9621f832484bb110c12e47ad89022a7a3d3c143004d1e962108b7c8f431404244843900fd1e760f081c88f3717342d5479792a6020a250c27302321282009c9170026002a3cac441091a29023c8c4351aa5076616f81d88f170b7c13440b389fe02ca3c4c5cd1dfd1a5624686948bd312342f44787887a3bea3c1c26d02220f5a3c0c48b1b2d1dfe0cb814b0215138e6da848b1b5d05d6183817509c511e624584788ee713fc2b9852c83ab13fc0ea476f8916138a3b5cdbb090e36ba3b3c4831b751d8e2ec859685af122c16b438f885e17342f685ad071e08a43414761887e395a10bc2170bd5018624180608eb7140411647058b9a1c142f645358b9a14d23acc18d1d351d462418b848e8b120c6e84741890639ba39bcdbd090e3742399c4831b8d1cc624284831cbd1cae242848319dd0b5e16b82dd022a0ad41cd829c8b9706042e585328e4b13dc27e8d848e3b342427a86da83b309940ec82688cf719ec2ae45d58302175232dc56912ed018636a865b00c11c6e246829e893313fc24c4719891a3bea24cc5730a65076624c82df03b214da38bc5730ab91c466e884fb1b2509e613c84e28e1f366c2798d9c8e0b16ac37ec20b0bd51bde29a852d0deb06dc15646e184d6098a36dccf509e633da36ccccb0da713cc66646cb9c7610d471c46c389023a9a35bc21508ad) (q (ReplayFast.packedGroup 6 0x3cc204ec30f007201a402a826d0d56180412186a701391aae2f4869505860a8436246a789922dea28cc2a10d2912c621483558d2e118c12b80f781ee0922121c429008724243058e91008501a60bd803900aa14641218463084a01a43a08183013b120c6a74069861e00e4225843b030210ac214842700aa0ec42f4869505860a8415a84b10d8a16cc2d58235010a189c1aa855f00ea027403446279a6e060c722451980720154336424382f60c3c01c842900aa09cc041824905420a7434a829b071a0b0c1218d4b181e004c3a086ce802704643098ec50025090e139817b02ee05e402a81830a32353c1218d0f0d4e34dc2da8e910c4d1a9e08587211a9919b65b381831761152e07684c90c8d0c3e057800f061e3682264c11904e203b43248e910dae095c2618458801f10ac1d6800f065d0c3e02a8da3090a0c3a1f3c4250d2e10ac1f3430f80720c3c26484250d2e2bc42128ea908560cbc1c68e80899302bc09b8d9e861f13dc278830f034238ca1edc0cb02a903fe215835f01fe09d2187c4fb09e238d2154c0631e2d04de1ae8136838313c4323409992e2147a02bc18302661c4a01cc3db0a9612040e0809900ae0d741af80391c3e18ac27b838d061e2fca01cc09900ae0d7c2a584c9038200e41ed83490c560e341d782a90b6313ec27b8e3685531204760842505521a5c12c82711659152e02b80990992003c0e0803907b60d24698862b06ba0d7c1d78bf51c363894713813309ee11fc38986cf084a24240bb8ec50d2e1c1c2a58ee101d513260e0803907b6026402b834900a20d741af862b199e33641c684f7099233441d58cdb08fe109434b825904e22d3a264c4811d820aa45e041c180720f6c04c8057069201442d881c1054a18441ae835f19ce18ac27b84c8838316c401c83db0132015c1a4805106ba0d7c353866d03823224673862b09ee0eac2c5847f19d119b604c805706ba16c40288bc300ae02642d8803907b60d24215805104da19b412c868f1d42092c198807d17911a9e2d8864180a232ca2d8c03907b6026402b8349001e16c4320826d038209643478ea104960cc45458c090cdb13ec23f85fc8c8316c402b8099001e00e41ed861b09ee0d7469a862b075e2fec720847f0b15186e1af835d1c7d16c601c83db0132015c1a482a509b613ec27b861106be0d742d8461184da1b443f445b19c9e16361a08a8a89b712042158aa6894b10947508ea90f5900e604c805706ba0f6c04c8057086e014401c8cd506be18ac0078e2f17f20e3471084f71d910c3e1548ec080730f6c04c8057069210dc215805100723384315834106be0e3467e84f7128a33ac03e8cff08fe109434b894d16ad00e61ed809900ae0d2421b84390a1a003c2c68e390c8218ac1a98359075e0e6408a8c050576396426d82af026611fc36784250c363a84371869700320924252825b007209ac26b82c3061d163604c834107b6026402b843708560cb4545838d128a136e27d84f706be39da1edc09900ae10dc21c850d00a20f6c7168cf90c560d040078a8b071a194c73a8c1309f6121c3e843db8132015c1ae843900a232e404c843900ae0d241a08a8b001e0f6c7188e231c3a13ec2438b9b084a09c452743db813210e402b83411516003c215832d071a0f6c7248e3b09f6121c3e88bfe87b702645458057001e10e41ed826d00ae0d2412c868f1d421fa415384db0872307226dc4fb09b5003e2158429075a003c1964099813210e402a8dca838309b43688610813301545f1805500a232d404c80af80aa368a04cc055013219b415785b100ae0d24214842700aa02bc5b3827304921a143438e910c3a09644c68d3703b230b2057c0550b5e1bb41368ba106c62ecc27b81c081330abc2d8805508fa1a9c04c82af1a762d9c57a82730d0e163430e86a50076006c1468c2d015e0e3478b4099884e01542d78ba30dda09b45d0869d0dce0262353c0550cdb04cc68e45b180aa16c22c9c5930c36263202bc055034e015c2d8c4371b91015e2d886db0d6e01540d386a70d5634cc3368b670d760924343861d179e263400c8c2d0072032c1c28057006202141f5839b05b2045235dc2af179d1aae2d886db0d6e01540d386a70d562e6448b864f1d8a187c35d8e2b07621a5402b82a118ce26345fb46ab834e015435386b70cda1bb408c86ab122d1bb602a8b2f055e09244988ea102f6164a336c26d0cd91b6e35b805100aa069c353843719a633c46468bc5055e16bc5aa46b780aa069c35b8d1c8d7713ec2c946b780aa069c353813300aa069c5f146a78872372a2d8c1a7087201546e581a700aa11f46d181a700aa16c415282af180516c60d380550b6219b41248ea11b620ddc69d8c03026624c40bd86ce8cdb10dc213826b04ce390c1398ba08b63069c21b80550b6209bc1368bac8b63069c2d885db80aa36f22d8c24908a31a1c352857080af0e1402b8f1686ef109c2d84137885604dc197423f855202320dcc3df0bb5063e1e0823e81b70674079818e809b036c1e0804c82371aec0028451023504860dc8120810307ec1f280c88007000c0cf8377010115be1f582e886fb31041658d7e84470df408a42218846266a10fc21f0442088c2b741a78a06069a24dc1dd0935192e06c83c51ea202e211fc23f016909fe13f82e3018918f61ae83288c5b) (ReplayFast.packedGroup 6 0x148436e8689049a0abc5fd42198d9609cc2a38d34825300e400d800f00d23a5c16a842b06560cc4037830f052604a42418baa8253006c00780691d2e10ac195833100de0c3c137824b0436195434286690e063a4412c812905ee0e8c19d80390036003c0348e9705aa10ac195833100de11fc1be851f0a4215a42c7821908cd0e8e6be81db1a850bde01c801b001e01a474b82d508560cac198806f061e0bdc19dcd7f03b63512094c3dd003610ac1958331061e09bc12586850c2a00e400780691d2e0b5419783a307320cec08a82ed07b601bc07f812905ee0b4c63842f788fe0bdc1bec6650992194a17bc51f0a42150c2c7817e825339847328c6f180e147c29085bb007604a40044293884a1b5410d86dd04de0a4c5d484d517550b5627d84f11cc50a4e136826f174a10d45d3406980de006c187842b0a96147416a806906be09d407f8e97065e0cc41c683db05260bdc27d842507ce086c165826d04de2cfc21a8b4085ef006c187803906fa09bc17b821b18fa13c4212437d80722edc5a384f105960f9a149c137001e121c149865504de2e12149c48705960a1c1be8b47016a0a4a16ac4f70a3a152c00d830f05920f9c24382d50caa095c198868f15163a8412482a717d50b56136826f16fe10d45be42bd854e2f92034c51d0a96006c187803900d20a9c15e855d0b2a109410d826d183610d460b42bd861e01a4153851d0a96006c01c8e9715160d241988c1b086a307c60b84f104da17f4143865480d314742a582bd00360c3c01c82d50aba14fc243806885ab3a5c54583490662184412686851d221b9416a453f98fe39e416584350d8a39da15ec01b061e00e40658593057a14fa2cac4871bbd164e00d830f0072018c545853f8a7e157627d84f11cf514762a5801b061e00e426d82a50a3a13ec27b84f11cf63a5c54583af069208841548c7a8a9700e400d813703420c3c09b854b17bd0dd6139811901da0dd422d454b854e14fe2428068882b063420a41a189f613dc2788e4d0342392a28ec48108560d7c28e827488cf10ac213846686f7240c076406f803604dc01c806f06f62f340c18c008a3b0a94198832f08030e34752437b86f601bc0bd801b061e00e428e81830a7e086c200453f84da305421a84db183114765e5806f80de0dee00d800f00720dec0c18dc28967199423f8e62843710ac34b8463043609621bdc00f1a35086e1a48e9d0495025674b837b151501be0bd801b061e0a9c0378137012a34643058d1f086a136c69040958902121c68c8d271a423a5c21a83490c22347a037c30f054e05dc00d8137001e00e4215818309660d240378db70c221982037c491026604ec15d843b118e112c04a806f11c6086c3c944b3854e3a5c197832b071a0cc475284a7890e3772149c7911a72354461a82cb0d8901a62158aa2803700e402a82930036060c6e6401b80aa0c3c149801b00d20bcc5f18427054e090c253864f0d3a120432f44a781de04cc32f42f380aa2dea034c0690bb5006e03480551b7a015400d8db1061e0bcc19ac2c90d890bce1878055054e2f8a146c1190a95006e187805500360a94153828d086a302a146c0551819006e01c8055003613c46e6401b80aa12cc00d40b584de043c798401b80aa372c2408293061e00e402a80510a3a2bac57486271c8a2ff409980ef094e193c2e185c10c3e118c754801b00323a64377828d016a0bcc19a451d892a0c3a258c481054a182a1bbc2a508990a4e1bb80551a6e0c3c0348377052600e402a84b109e2394431c82c9054a1b12258c26d1a76125e164891f08010a4e02a86371a6e13c469d8d47059210d4149437780d20c3c02a84970072015421184f709e2394431c8e6d054a0d8c1bb44979b7a109c24286cf1d422f3c153871512cd07661378179855e1652034c06900aa372429f851d02f210d4187803900aa07645d88b6705822cbc34a82af026602345da41d98a3a05e421a82c1061e076413784b10c9e14fc01c842900aa1a5414d8601058610942ee847f0d76125c4f98e6e8a7f14740bc843503b20c3c01c80551cd213c45d782c104de1a54258831f1cd514761cd8429053a0a7c16182a103b20c3c02a837f8bba2dea0bcc43503b20c3c01c842900aa17bc1d8860106fe0a6c161859312123a442da8baf00aa10a42f783b1061e07641bf829b058600e430084350b26242474885b5176a2ec412d83491d1a3ba436786cd071a10ac213859b0b7205e42cb851d0bae14fc2b4855d1b9d164e23e86b086ff00e4300843500aa0a841bf8e6b1a9e30447378133030624c41378bb486ff120c36784251d8a12c41378435007201543368b67165e1ed45d741d980aa3474034830f007210a4213805506fe05ec31381830cda07647338c73086a189473482af0266164a1bfc069061e00e402a837f09ee13c43008e670d3e39b434a843504ba0a843128e6904d61656099893086ff01a402a837f0cbd12ce21a8dc886ff11f43678ec501de02760998be280d30c3c01c805500d2027420f86b70d4e109c25984830d9e2424762870701da043408c859502122ec4085818b06fe2eca294c52901d912ce5d0811909651ade20f8069061e00e402a84f10c022ec434a82a104851a9e21484270d4e1a547238bb503b2046463a8c1101da14a425046a785422dec121c2730232))))) (q (q (q (ReplayFast.packedGroup 6 0x1c3b6443b800a00043cf403389e2060c0194237846e1392214cbd717aa2f642c68bbc88431a8c7488a22883b140421c8534882b13e4367440b8a0212243cd43218a0e0c82186c427085e14ca018c2ff061a00c21edc49305a625e21d1c05116e50df61a4837c851f09bc2ef8255051e0d241c6824b06fb0cc4194437b888a1dfc0b481008297052c295437789020dda032c18d00c90d36242840a86770fbc771432188860d6c18fc32f061f0cac13485fb07d60f1c2af811485eb13cc18f41af83be06ba16ac67d1dce0d32149c3eb05fa045213cc43f08ea09e4238428b887a1c5a112c2cb04ad0866157842083e713ac2b58f2883b70b4424282a7051505f6243841c82f7111c084414182fa05ec1bd408d822201fe48486cf1d063b1410c80fa80fb0a9c380403d88fa2424748862280731234280807e80270d7c20c400f861e003c01c805103b604dc03e8141002633946448bc3030605e2009c14100a200e4007803d03b603fc0f9830f002610ec03e844b0436136c212847f044a023431d80d51a0d089664580d5192d02360288039001e07cc187842b044a060c198832d06560d2404641f389ee13c468241418026003c0288cb880fb076c21581f306560cc40098137061e003c01c805100fa050414981db026e0b520f9c1db026e07cc16ac00f055b014465841f380a200e4007830f03b604dc21581f30282004c03e832d069209bc5a48b5b09e202320f9c039007a0c3c009843b14ba076c07f89f706a60d641358137001e10a40288331067e0c8408a81f308ee0c1c180829700fa0b5467282ad19b90b56187800f007201441378b5b16a60ab627884da83e7043403e814103e60a4e13783a3169107ce6448f25055e2f0a0a0c14104de33940c18c8882832d240c18b5a826b00bc0b9803680fb338c1378b588027076c09b830f001e014421a813500fa05ec0bb8435007a076c07f8137061e003c01c80510026324c6478c89192a15ac10d84250dbe1c3422a84c10a91004e03e817b0922076c09b830f001e00e4215805103061a2c314821b084a1b7c5ad811908b2004c195833109861952009c34904b218443478013178d01f6248803d03b603fc09b800f0072014403e8c930d1618a468284f7051a2d6a03ec435007a076c07f8137061e003c215842700a213c403e8c8f19123254136856b04361b7c381870d08b6147c086833102120cac0c58f4480fb10d40ed8137061e003c028807d026b04d41368e06826b26b4670407d886a076c09b803d01e20c3c007805100fa0a4c670833b16a101f601e81db09e210d407f830f001e10ac02881f3051a086c5ae8b270e061c340a0807d066204d203ec32b069217f430882a716a61ebc03e858716bd07ce0078051196d076e00781d980aa01a60288cb4807b003c02a8051196a0c3c0078051026e00f40ec8c81191209b410d86590e06076c19880690e462d22034c051001e00e464984f1031605dc0c6851f00d232520edc30f00a204dc0078c89007209b410d870d192610ac195827506920bd464a41d980720c3c01e8051001e10ac0ec826d0436193c36f81db06560d2412c868f1d42092c0f981110f0608660bb80ec83e7329c1298b4a83b70c3c0ec80510072003c136821b0cb20cc40ed8ca709e2060c1468b4a83b707cc0bb88f683b3014401c800f026e339464f84f1030604440d080ed19ce192432682751d061b7419880fb0a3e062c034c56908cd00f601e835f06920df421a8137061e003c0288069192232245a482ad177501a609b800f00a201a40ec8ce316a22f0c673810f0266063479641d9861e003c01c805103b62d6c0ec8d0483b70144007830f043200e421584f10306076c0468ad484332d6468181d9831a16fa046c38d128a08645938b53055e04cc1d5808d16bd01a609b830f001e00e40288ca7194a2d2c64f84f10306086201ec37d086a04dc187800f00720144034803d194e32945a58c9f177a060c0ec403d88560cac198832f061e003c01c8051007a05ec0c18d0105aa2f1c070c2af124901a609b830f001e01445a486631922322413784f100d2086c64580e10832325a01ec42b06560cc409b830f001e00e402881db19ca00f467141db83b62d641d1cb5b007b13c401e437d826e0c3c00780390856014467d8c8f194633840c1837d06560cc40ed8b5686fb04dc028800f19c20c3c1a4835f19fa06342df8b568253043c094430f801e0bde0288cae85ab120423f863319d90a4e09b8c9f01fe339a0d0c111025306341bd406f84e61052034c42b00370cbc195838d06621b0a007c06f00d2006c0078b7880df068400d812906be0d24034806f001e0c3c01c826f0526096410d868f0e061c34750824b06622a2c16a842509660bdc248829485ef195c6a181410f5e161c6a24293861e0684137806900de006c00782930436193c07681190cb90a4e18781a104de006c094835f069201a4037800f02f2301c00d830f09ee0866137894d04361a3c32784251d4214920d0c01b025201a40378137001e0c3c01c81a1173e186c1498e4115160cc45fd8219055e093417b868c852704dc0078b9f1c7a34d414986cb067715ac1ba429388fe191c14942f79a6a1944149c0ef02662fea094c06900de006c09b800f061e00e42158e9706560cc416a81291c7a2e7c72082190b72) (q (ReplayFast.packedGroup 6 0x122421c850108c210ca008c2fd0526062420540038a0210e42e6852d004a15dc3b9844b091212d420e809303ce06dc248850d0b060044219860f0882117c03b80c901ae16b4205802b00ce09f41768309014601b4104810102b2000c06d88ab117e224c44387cb0f1e17c41b7819f11460f8c02640db83f6126c3e340038e5a1cbc31a84bf09be22443c687570006220a06bc44b0922160c1fc811b07e619dc08a8a8b05da0c240f580a381460fec06b86f30646171445183e51039035e06b83e50eaa241444f40d790361afc40840a381461f144468755113e226c45183c506de0712051c0d70146048a06bc0db10e5028e06b81fb070e1c9c1b7863f102621bc0d887528023009428084390b9a14b4244801108be10ca008c5010872173429680250aee1dcc24484b5019200441598115074a0a7a008c5010b9a107424484390a5a06dc25a8093092214342c180a102b60bb418480110236035c051889d102e223c45388b307ca0592051c0a307ba0f8440a40a381ba028c45181239172132c43d40dd90e6226c06dc4cb1151035e06b80dd0e9900460ad82ed01b6009421c80a10a02173420e84890a5a06dc3b9847300ee12d404984910a1a160c2d6802b00ce07e40b382010022048c2f9816d0a8a1f0443f8139110105b60d688ac82cf227445a84c7115d05961b7838682b7009421c85cd091212d43b980c90571048e45f8545110d036e01284390b9a122425a87730192140438284090571032624485010429028601285cd091210e425a850107f20cac1834077955208140cd402b840e00aa012c5cd08721074280852d036e00942bf81bd0dea101c05082170bd6084403b40a18a02107421c85cd0a5a06dc0498489096a009437a857f0b5a02840de81e70616061a050c40b07620c12033c0a103d500962e68489087212d420e809303ce140429681b70aea056c03381010bca16b420581c70792009413a83b4804b107428084390b9a14b40db80930912075425a857502b6019c09181e7020217942d681c703d6102c1e4829304120c0c0d781ef0a721244286858307aa0fa4008816702ca05b41b381c901b20f0406d80c910d224d450580250bee0bc431640c98be2178439d873d0d7a1914364834f058e0bc4064886481b725544f3891b0bc20f4406d416d86ce07ec39387350c7e19bc77385e1033a05b406b80c9070e0d3c06d82c7123905b62f987bf10ce05b4425419d8be6255c3f1816d12c905960f381b7020207bc286816503f61c9c39a863f0bc2276c42d892b004a03220b2c92913f6133c4ec40f382ca03ca0b3c1e7036e04040f78167033a06e42f087fd124627c44f681dd01b619c406c858083731ce439d83230ce2036c3eb80b91241059e4ae88fb099e2542008c167035a178439c873d064619140fd8887103a004404088a2835b22d445f88a511761f341b385f302db0bc43254167915a21cc267889a82b70acc15a8115074a178c20540678a0210e42e6852d0912019c1cc85ac81470d9c1c340678a0210e424484330146019c04981670a0210e42e6852d0aea14e424484b5092214342c1854f08861554205820b07de0e740508293010e0ae4176815b13d226ac4fd845d06de06b20adc1270fe61ffc26587d88147019c28084390b9a14b42ba8489096a12442c180c70a9e110c2aa840b04160fbc1ce80a301420a4c15c8857108a1ee442d883910b2213417685f707c604e61b7864a818f140421c8ef480cf140421c85cd0a5a12241f783990126140421c85cd0a5a2a2c043816d02ce15d42448539096a1244286858308160c1c1ce83a901420454149813905da019c2ab843280cf105c1b38067018e035c1f0838712aa24042678968818f056c3d8406780ce031c0fe81b907be0d9c39c873b06461af41a781fb107e094442441fb877e1712063c869024e1efa033c36701ae0f840fd8387018e072431f83c100ce087433e4417882e0f8423681fb018e190c32286710e7a06e445680db124511b63ef812712b5105e3db812710a50e1e2f983bf070d0fbe049830b84521e72182c40f082e0ae2105c20b060a0c2a1c7c2090f390e1e36083230b89085620283c90e09046e10a802a81e70674079811a860f12242e685010b5a102c1e483ef01460ed213ec3c907d20452105c38704f907263fb880f099e1f6a0c3c101035e082403b415b905620a441783dd05de17cc32540a7822a0e9415c4093883a061c0ad841d030e029c24484390b9a12dc18385010a5a082c1e481150aee15d421980930b5a0e3c0e4445d87820efc400438f87920ec415c40938912024c1c7420b891210e42e685010a5a102c2f6820b0bd60e662a7843282b7029c24484390b9a12dc18385010a5a10740db84070732102c2f3815b09c204021ccc0a7091210e42e684b7060e140429683a907da16b4219845d0393139411481c884270b4c442419787320cfc194407384ba0d8c21f8199009211ac03d846d042601ca0c9c19703260402238c4430d510a5e24683ab052d119e279876288b313cc241853c88af141c197404384da010a22ac447020d01ce2018363088601cc22b856088770154625438b8266265211bc7df0ff215143fe415b8bc608dc2bf400182b6000475640d381a601d2100c3dd07be22920dec38b037a15fa0fcc20103fa07e443e40078876) (ReplayFast.packedGroup 6 0x122415c81a1995a068465b42b9856a33ca15bc489191a0ad6284813708650aae02a8cca8547015464d4293801e330213ec25f04f90a2e0878289831a26e213fc10f137109f60af8cb480f30cc4000400d80f20434006427b92861b3c7a686510d8e0cc42e580ec80c3250c7a68651066203b40c0806082af1114235403588aa05ec0a1818b02ae00d4161855884cb0d2c4a6402b81da19247628e910dae00aa07cc2d3028e03e2011c647004505b6137816c81ff11142838275033203fc22b856708660fb42d38f0282df0b4c123416782ce196c0b742378a061bdc1968001046d09863cb8722817f140c18780be8343060c0d040838106254c16642538a22116a128c35d063d091e2418157095a250a120c50306d508de1e583b882bb141c0ae4235886e183a117c331071a18f2111c00f1909087e1368376834b0b440d2421d89f6321207dc0fb04da090210bc3e9044500b6164802c842b014465f4139854604e2023c40b07ea011a03dc36300f5081e10385bc82470b6409142119aba051c625420b841614da0dbc42f03d215fc11781b70a1d07a6217830d03d214b2105c42d0f1508266c7867f196107a60f485d0840f10c41964201887e29020fec1fd03ff122c101829a83fb122c15a82b304fa08ca0fdc5d91bdd07e621f82e483e314dc1e48058829b142408a814d0b3907be744835d085e09a20f5c27506be0cc4200845683cf10842b840d7888e0cac06b832e833f10fc2fd819f04cd0576222815d06b6035c19541dd875a08c20e9cb9708fe2e4208dc4fd023501b61cf806c83930ad41598114838f36b47808cae838b01446c941b1856a06c20dec2f71b1906e602a8c8480d301a46c941b184ca09a41b085fe803b076400e41af815e36320d6c0551b19067e13d8114833b09b41aa419380c217543b94077854a3acc03b418f8662020a0c4c6c71d8a09cc08c8253027d061e1b083eb04d105d62798487128505c608c813e82df03443b289b282db0ccc15b4167823209c41dd89b282cb0cc43cc41638692069a0b0c4811d320a9437f403f887a00fa0adc4f70d9d0566137826082730f74128836905a9039e157813301ce14ba093c5ef053a0ad408a412385c2045208dc4ef09f2385a089c47502ea11ba079c1131ea901b61ca8114807f15cc0368563042200fa06ec18301a1036e0a38680819305240c9837a809b032402640d9833201ea06bc3c70abe0f62068c11901d90326204827e8173121475740a786e6063a051c487048d028626285168127102406840478912011a040c48308cd01de240828880db13fc145406789ee1572030c437093101361c183ce808f1404382403589e60182015c4eb1daa096c26186ce804b15cc27f84370a5a07a424c4023826628ba010c76501d500766c98053195900460f88c42800f3b4447b40018126000420e81711df9000628085cd083a12240128773000216cc2d6868304523bf4049400387e61bf2000c501004a17343b984890046000420583f30e090006011850108721734296841d036e024c0f38489096a00942bb87730192004401580db0866110403b845f0c1e0134001844b092214342c1827d07d216a403382ed06ca0c445458007003a035c01a83c1004201b402383370d721ad44e684bf01421dec49780010f51011e1b9836f0f4500d64d189eb12b61de407989208043036428683c10042058c05186fb0c1a0cdc1b784cb121d008643289b10ef624bc50581ff00420dbc2f8862c803b12441e280b90e4e1cb4397863f0d6612fc1c780a1003a0cdc1fe836f0ee2242c0d8883c803b274c4288959006a1dda003c50d010201b4104856d020200740ac80070fea202c40687ed0e961fec3c283e306de00141df821e800f137c37d86f30c0e0c8c00381fb014e035a003c749000e011a053c4c7101d02062868081014e035c40584cb0fb5029e0fd87fb0fe2132c3eb40818e4e1cbc31f84bf010202860b184de81031fd43f087bd0e9600d601080808047140421c85cd0a5a10740db8093091212d40128773019200ac06d8433088201dc22584910a1a160c01180a705da102415987050b52019c01a80a1046e07ec39784bf1e1a04f40ac84df101a1f842a287fe814317342448439096a140401287730192024c06d80a70566102438280230922143406e40358b9a122421c84b50a0214b401285770ee60324008841d036e024c06d80a10e0a10cc22080770c1e013400182a1092214346b1803501bb049c0438f0c806b00d406e8c6b1c7e051c16887d481bb00d406e8c6f090a0b2415587470fea1f7407987d481bb051c16987d4814f17342448439096a03740128773019214042968577014d03762e68489087212d4012877301920ae420585cd091210e425a85010a5a00942bb8773019208d206dc30902dd008e20e85010872173429681b7012600ac24480250ee610cc220807708be12d42bb80c90022013400184910046035e4cc895512361dd407989e08047009428084390b9a14b4244843308be12d42bb87730192004402680030896035c4d8877b13ea27ac497836f05de00140b0802303a618bc02340d78a02173424484390a5a00943b9843308be12d42bb80c900220134001844b0922035c265875e81af058c05186fb0cea0bc426589211252243c1b3800503a5028e17884de809b))) (q (ReplayFast.packedGroup 6 0xadc659821d058e01bc66d84fb198102360038cb3003602443958443088a0b1c0468c9f03723272046c01b19660b1c04880fb000e1cac22182a3011a0a1a07dc0071966006c048872b08860b5c16340919966006c00382c7012203ec0d082e7199e07d45a740fb83421cac17380fa8343111c64c40fb837232c2048c2c71906001c019801b1966068417380911a12121c1a7409185ce04440488cdb1982121c144409185ce04442178091031a02342438ce904da03ec74f83d685cf1b6418484fb1a1106860038cb30e56320c16382fd0612001c1638c8319661cac17e803305ce068217ec3371a110b9e1638c83000e32cc173872b011a3302173c2c71906001c659801b0e560444217842704f609ac1ae82e704c50b5e6448c87059227ba163c033196d0a1e0378cc2812304446658cc3012209b4324868512120924075828703090a8e1518cc085570d740d342a3890a0232003ccb30036320c0198caf000e32dc65682a31932111465e848509ee06e2151c24f058d001e0038443196109f61c6832b1d6e0cc416186e11e99001e65e8cb1088e32640d082f1000d07d61388496837309b4217842503ea1a5c198832b069228620adc62b0372069a019ccb30036121421f843d0066056c16b84250d2e32c465a8ebf0555056e64182a3195d00ce00d843d05fa056c659801b087a121418f8033084a1a5c75f8cb4806700cc13e431f803610fc12f8cde85fb32cc00d843f087a32c424282fd0592109475b869715e50bbe1778ca885fb32b427b8cbc85470a8c24282c905fa2d32151c485087e10f42208c9f19ce330c27b82a316a10bf6217826f04a50bc61a0800085b3194406e407b80920664201807b07ee3b9216ac2a503ce0c6c24a411d82920472019c4f509fa332a00dc25f05fa00cc07f801a84a7195412b83310d26090619686a51411087610e8c96846f0b2c1098eb706920e3422b42099d2216d207fc35f01fd00ce17e8cbd195e32cc019824105e20b52019ccaf0482094c64182f11966006c184872b0daa199c4a18651196e32b411b84310856140c65d856b030600cc38980ed0b6e04b408684bd02120a840c5860b041205fa11bccb306121cac65b831f046e0b64198832b069232ec2b581d0846f0d0421c832b06b208da18fc4250d2e33a40fa833116be0cac1a489b285e332cc00d825319060c2439589430ca2094428182f085b33d340fa89ac84a70b6465e40d18232193c36f825301a10c3e1cb8a7c85b30b642848241196632bc12882d485b31424244830f08650906657824105b20c7c65e43618c9e19a407689af02fd0c7e6598cbf0e5632c40d58697059216d45a64241996a32f4641801b05b232cc120831f0e56250c32882f1997e32ec65680350306148a16cccb5197a0bc46578cb30a120b942428cbb09d60b62178ccb5197a32bc1788cb305ca121428082d886b71204549401b80363262185c64701b9006e12f801b195d0b665538cb880df044403742c7996e0444658806f84da0b2412b81850041006e037801b196a32cc39582930a0e0c2a15bcce909f6330a149ccbf09f632b2122c50704a1088e283836a84370c5c125401b84be006a0e0c3310666000465d419389020ccc234401b85fa064c03785051966088c15b8293196601bc28281930036088c15b81c103d60b620e0ccb30a0a0adc2898cb3058e044424281c104da0b2410d8185099907066728cc30382091215bc433091232bc65c82a5196e0cd4658422380de1414128401b990e323c1118c91054a006c19a8c88803714141ad801a8447141424482230865064e65a81931966057c15b41eb854a12040f5430f801e32b215bc2e5061e32bc15b82a5196232ec65684f114b50c3e1728cb883270c3c65a4161854a12040c9833102c23cbc2db818101650c3e03784370f0e0d0431585a50ee50a8e4848e8306c906e61c68349017101be657830f05560c3c15181b900de0d841874367854e1a721b0ccb306c205d43028b4d06cb043c7558cac86c3015466641b983720c3e1878cbc869f02346654337999613ec4a186511d9a060c1ae81a71a090c8e281830481231b5c6638cc302220242187c06f19320c3c6418cbb195a060c0948b4c863f13ac2798d06861f32cc65a872b0612140c185c305177d0c2627b86d2860f0d7405f4305854e2a8a17ec1d919890bc627b8cac85df13dc64d42d9801e332213ec4f7198901be0378cbc82b70aac67a406f84fa32cc0378c81193a056c64f8c9d1946326c27b84b1194a031c653856b03060dd45a5415b82b60a8c650415b8a120b946528481193613dc252815a80df097c03742cd869613d451542b7890232e2037ccb3056e01bc66a8c8719a604441668cd709020b6466042cd8a121224149843280df32cc15b806f059a0b5216cc18d09ee26e216accad197232dc65884f709610b3606381a0858f003c663424599c233941228cc28343068465d406f991e3224136806f19220a94793406f818e324c642806f16910ade6578cb3056e32c46568cb909ee125215bc2e519690ad6242892484fb09f415a82ab054632cc0dc84f5034232b465b8cbb031a044406382b719710ad615a8cf50573142412842b584fa0ad46418c99000e32ca15bc4811371001e6568cb9196e063427b8481000d0ad624482b7056a328215bc0c7056e) (q (ReplayFast.packedGroup 6 0x2dcc08780291b36365404784f504e6366437c85010d5a121413d40c1887a08b205ac69d084900ae164806a805300a4010802b012f0ebc1548a8a80ff043c03bc14100fd019602a8db08057019417980af004e176c02a802b1b622f8c137810f054e02d412481770c1100ae21f80771b9a13c40c1835b0252372c0158dce80ef10fc28082350eb611ec6e581a1013a0582032cd8d1b262dcc18f806504de043c5ed82a704920d1c34240659b1e2f6c15380771b2e1204032407797b60a9c21f822d0eb613a46cc8333056901ae4848eb71d220c6412d406593aa0c5c18e8ea4805300a401381f50119012e0288de2805300a40258027011a0194028850902722dca032c02701e60232030c06b0d2e16d202fc2c30b6900a60148027038a0232001c5ab000616ca025c027011a01446c7815f1b2600a6013805301190086010805f188a012c0138029011a018402a8c4b012a3132030c027005202340308c471d26312a02fc05f004231140138029011a01840328bb918960a9c74b834903cd0196623815f1895018602a804a80bf00840138c4880830ebc74b835f031d00ae282822c8043012c0138029011a00ac5ee8be100822f940108bdf00aa3a4c5f1404180aa2f8c74b815f06be0d24168814717be24345f4402b8096009c014808d00aa017c02580270052023402080611b4a368c0888e970b1a0d741af83491b52367c6d5818300550186153806115160cc407d406183823722020c027005202340208da31d2e16340af835f012e367a020c04b004e00a404682a700c20b2c0328e9715160d2419880410dc90196153837e80c3009c014808d00ca3a4c153807700c2373203bc43f004e03c4063815102760aec6e581470266230a032cdb10b1a36dc030c4f10375017e02a8dbd1d2e0d741a4835f1b5e01946e2404b9886012c01380c11b22365c0a382d100bd012e621831f00c2009c014808d00ee012c0888485028e3b3c27480db1b26038c07c8d8e81b7051c24281111d9e364c6cd83af1d2e13ac0c78d988097380474b83af06be38340c78e0b00960d746f94077863e03040888485028e3b3c46480770cb103060308d94811f0ccc09f8b7280c3040c18f80611886023c6c9850901f2043c5b9408f9b2e0b546c6406198860c7c081802700c2363c1878d9280c3049403084d71b2e036c1528d8c80ef0c74754834c80c3365c0308d9903263632030cd9705a21214060808f04d604346c68077063a0182092cd971b3613d40d28d8c82070c7c0138029011a310c21a8489020604943c38d931b360ebc74b818f00963662092c125086a18c2092c485059a366a081c1030249063e2f68003081504966c781f91b25040e21a8489020614143078d8e8207366c27a821116e5025e6d4804b1b5500a6081809700520a8c092821d0a1204e61378138830b0d2474e837882730b242428252820700a40814125804e00a41ff410380a22cda04bc0290546025c17c81030a120c841ae832b034e0cc410e805118be317411c8c6082070a8c0138029061e0be204bc0290546009c0788b3d16760c3c0928553167e0c2450d8a1d0a120c4416783211d120d740a68b45071a0cac0d382ed16720cc45a1857b09d615ac24289251e5222c409c8eb680530a8c0138029012e040c284810f01f1040e01380f380a2364204bc051012e2e2c5c78021170d025e0288103170e056c5c9804b172a10f417281eb1721012e242804b129100a602882a3004e025c0c2810f005237c42848df701e60d7432c832b08c6063c6f141858206025c028820f0051040e0288b8a812f025c08781030053051c16880291ea9040e02882fc812f01442848184805319640818ea90052025c1a6418586d62e2207ccf5501f219641a48ea9065e0e341a6402182220b2c13681850042089218fc0271b210c3e284836a8613142418742fd8a120dac6f842e789ea13bc70a42d78d3218147aa404b828e0b2c7488e830dd21b940258e9a856f110c28942a380a60712108c147090a275a0e0c11103b63bbc7aa41bb83b6121430140fb849a3a8c0ed405789421124251402781aa009c0e08d1c804f015c2f483b10d2a06ec0e08da3004e015c2f482df07621a540dd81c11b620a84161837e804f07040138057076217a434a81bb1b45009e0e0802700ae17a434a83b105860a840dd837e80af03ec0e080d51969009e0e082a3056e0ec42f4869503760b0c24680f1189636c45f18211004e37241928201040637346e5859f09e2015a013c111004e00ec5bd42b7876217a434a81bb1b250a8e0e080fb196a32c414bc3ab15290a2620c829706a60d640e441c187e20a242f48695058607040d682a10bba11920e0c1c1051217a416f828b80aa363a144c05501f632b20e0c0550381075e19282028383363407d81c10bd20b0c5b98c4317b6043c01d8564838330942468bbf169a043c01d8f5501ce051c32c8cb9004e118c0e081d6850f110c38c428184de0d520cec19d0c9d03ee07d81f4843b014462a41f580a2363207dc0fb00a60e8c0288d93083208ec1a48331056103ee02980fa837311f42c540fb81f607120d0cdcf16f613dc14540fb834203ec1d5842f1d1106860e282b901f701446c740919912110c64a408d8502006e00d80070122111404680fb195613ec64d40fb800e023400d80910886) (ReplayFast.packedGroup 6 0x35c1908d631ac213ac081414d9b1a051e1ae82971d2e04fa09bc6191285047e24284831afd036e2538dc281a70d9c5ed4091823e1342041c4850e6501b627b84eb1b31017674b83af031d008627984f71bfd0046008802100ba024462c405d810601740ee806c80bb020c036842f00b9020e0108321002237f46958151087e111c6fb80d31ad604446ff814709061eaa02ec231073e0d7402e402180420c84041809186ba01b421781dd02aa08c2041c01118de31941ae8151085e10fc223832b18da30f4198818d04c22cf2010c0210106036c127813700da07740288090826f035427b818d06a201b40ee81b481b7036c190814d1a21036e06d814d00da077411881c11901036e06a814d1a25020e19080111a8634c41ae8151085e10fc223832b1a7a3434198818d04c22d92010c321026e008404181470642036c27d848306a23b3c0c6811100a201b421f81dd19f9036e19080db00da07740b040db89ee1d64741890908f60d7403680db085e07740aac39f00bb01741954083828e004404184fb09060d44767818d02221d840a84083828e0044713835d02a210bc21f832b1cb20cc40418baa82a30d742fd8f1305d215bc0a84137826e05541908d63037601b40ee8231071a1c840e18c9883830e340e187208377035403681dd0429055609b814d888e01b61ae82510bf62a0c789843105ba036c1d6814d00d904de00881371ab5034e1ae85091d2e299419583a100bb017406941378022093c22381370c3609442fd8f1303760ba40a8c63d07ee055209bc011026e111c01a810d09ee120c3678ec501da060c1838dc2826f111c00882b904a22a0c7138137037609ac23181508377111c19380b10bf615ba0dac051192d0696283843282ef0eb4315416180a2342209fc051003504de17a8dc6824307bc1de80c51e05047e26b81ec8207121400f407580ce007e1ae8177085e09f419740118022007c014828506ba3a5c00380511a2900ce2438dac803f0aac0088033085e110c21f8075003e318462e8c631856317c2b5811103a20d241958331166e04fc62a401f806601d4242843f0886019c0088103023e34b400f8d2e823f00444a18605028e2322081ce0d003e383a03ac0330886019c21f801102c201d43578103186630c461a8485031a3d22081c6050ca2004408880ed03063aac63d407598ee30bc242818d04fe2cfa019c2450066047c00880f1050a0d7409b82510bf62a0c78984310ade0ba42a0863d07ee3b5c03a81b30336089c11485cf093a23fc25a4033850a088c00880f1050a019c78982c3020600cc02884851d6e05dc1c98dee823f0484142811e82430a14111801101e20a14090401f85a2007a090c35d026e0c942fd8f1305d20fdc76b8075036a06cc0cd8229024209e20d0cd9909da36720cac4fb09e231f2033c06702f501f603e8d8709e6362203ec4ed09d6362a008c07d00220a14223811f823e3c4a0bac4f31bdd05361c480d2816b0a9c05a407d80fa05d40a681951ae505360ba807d0a120d74744832b071a0cc4242814d09d6069c6b8417580fa05d40cac443057105d6028807d0a120d747448e97071a3084177869a829b1b3c75b8ea10586098c135824b0d3630ea03ec32100fa05d461c8c41184e053424386cf06ba069c7628c3f01ba2cca0bacd55029a05d40b0c42f02c23a220bac07d060e06546858d791af635dc0ba82d916d906560a68177090e35920c9c4871b3905ee0bd84ed09d638620bdce1509e6385a0bbc42508c62a0c789826b0586092c1178eb682c30e3434d415d89ee13c46c3415190f218f20a6c4f709f6362a008c44b02be0042093c38b17b5049621381e881b708ac0f7405b8b06016a067c0db0af502fe2458126809b0e0c02640a989fa0b9a03ec011050a0d7403e8447023e02c203ecd5f0023004414281030fa60b1a008c28500220b1c21f835d04ce09ac134825109d201cc2fd82c3050a15bc31e833100fa113c6d6407d91fa1a84750824b1b1a053c6d5405b89f61c3a008c0111a2a345c6938c2909f6120c1688967008b0a9c5e5401182ba0a140228c5318a231141b68c4309ee05d401a8651021a03b45dc8323002101160ae843f050a0d7409b825104d2099c2fd80bf086213a4161854105d215bc13580cf0c7a3b5c03a8331032a016c47f80a9008a072c0f084bd00fa36b40d28dda80fb0a1406f8125049601f423182f517d104966d48bdd1b4e04cc11f411f86ba17ec17484070a35040e1b5850706ba10fc2fd8f130ade0ba431e80cf1dae01d40d9805b0336081405440db8afa06d408f817a811f3474014c0db0042009c0818125011e00a46e44125824a008404b80db004e04ea092c125011e009c6de410380a2040a0a0c485067904ee028808c824b036c088848500ed03e66e680011b95036e06d80f88207025c04640f9820603e418f80210222121409283090a120b3c0a68bed05b60d742388263034e2fc413581f317dd04961848509022212141678d8f05720d7474481cd08860cac0d3838d04c60cc4135833d1bda07cc6f54103811e364a07cc31f090a023c0148dc91b6614241ae8e8906560e341988da5057a3a92047c055011d038e342821b1211023e04780db863e036c0378d8c81b700a46ca408f9b1a0c7c0478d8f04ba100c13582c3090a01f45ed408f863e)))) (q (q (ReplayFast.packedGroup 6 0xac00880a51bbe36e402d81031705029601580cb09ee0292065c0bd005502ce0158503086e10cc059848e8193008427d8e64816700ac0428503086e10cc23d8011017a02cc6c7870f02062dca059c0b30173016c27b8dde8167140c21b843308f6029602880111962040c5a64085810a3682051c125036e15e41414085805636ac315838d075a021204ec5b102e902160e387211b5901ee015804d802200be0228d18805700bc0158447047a00dc015807b013a00bc0158447014a013404280b1090a028a04ec09d005602c46c640a58056029403dc07b06c60482052c0a5005e00ac223823d006d0296015809d016200bc223823d01be366c6c684f50147034c212409d805e00ac042c447047a0a4203fc69701a1017e2208db2805700ac6c9802b1b620214015805f1b7a368c03f84f11b9a2f8c16482a701ea0cd419880fd1b9101fe242807e812738a41858b98810b00ac6c9802b1b6200ac02f8dbd1b9e121427b8da300ff00b45f1402b80aa363c03f848500d200aa03fc05500be3642034c31b063a02e202fc05f1b26017c6d8805f014600bc246807f010a37346d18b7b0502193c06e8dc9088201440348cb4810b00041a18345016a0e9408a407f805e12346d18dcb17c62dec04e82af04de01e44988dc903061e546e64079833a245a02fc02f00fe111422080551b1e123402f8d8d1b2a366c5b9834b02da0dc403c8d9880bf17246c68d9b09ea24243678e911d42017c5bf81cd1bb101fe029807e80bf021415082af0536017c59440858c161e9203fc055005e32b4034c3b102e6032c2ad8149032204f2025c1fb1bd900be025802f00d1012e017803180a6097a017c07f005e00c401bcd93009636f2018c031005f065c0178093006e070a017c07f0e8a032c0cb81c5073600bc22286eb028e041448489611d220b0c0918085070a0d2412d8db0805f065c1cd838d0196071403f8191029600bc0a48101017602940df81e50606032406c812b06ae02cc05a8dd11b9a166c6e540c99ba21c846e740a3808a34da03fc0c9088e042c065819700fe00c41c681870286028c1d981bf0822031c16180551b3a11646cd41d183263642064c0551b1e01540f081d1088a032c024819101b204ac0648349017602940ef81e50166046c4848e9104b22dcc1378d8c83a301546c786eb03c207446c641e1890636720e8c9091d222dcc1328d9a83870ecc20880c682e7032c01740938b42070a01bc3eb012500be01b802f02e6041a095c4450092055c0c88149025503f63bf811d01fa0094080403185be0e4422380310f15073e27e84f91b3907361a58265136638b208ec4410239072e3008e0909da38120e4c483197d071620482e11da5070e1f583b28383080c0e740318196065c018839b042d031e063896083770e4c27341b586aa0bd20cfc231072a0e7c0cf80b483670eb438585bd0bde0bac20282c081af09bc06b414f8696084a060c26d01e5011620680450a12345c68a80d51a36053c06084f102b6348a060c485059227bc24a8d1f018234820a7c40d008a345406a8d1b1a4a13dc24285091a2e2d8c081c26f01e7242474882591d3e3d32022c103029e346c0798c291a2e2d8c13780450899053e0818d1b1a4e345427d80f3081a053c0af81a8829f346c1648d151a4e34940a7801b0592345c5b181970d2216d2081cd270206345427d80f318520b4c5b181351a2d040e68a840d017a040a0cfc3390589066e22082e4832f032c2ad8f1703c6072c102898682d7156c78b816b03c6072c2178276831f044c14c417b849a096c15082c3053105ae154832c82cb0d7c02481a9067603620b0c34902c902f61d682a91e2e14ec194832d017a10c4119415f871a139a0aac48b0bf1054628c8248801b06640068156829b17a434a82c3054217720a3c0cb0702258a09acec70b6904860cc8962822b048c38d410380a2320a079c4831a4d03c6138877c81af0d5421240c782d623e205ac48b0246072414d40a38ab6032c0c380a28163015402540a98a52002a051c3b3079a0292025c0110096347203fc13508a9012e02580111aba004414280290e6e01fc5bd404b8022028c27884f70096373c6d180111b962dec15280a900e63722054c011013a16ba051c0f10022013c6ae8011090a111c05a8be280fb0a9c4ea4075854e028a027c0111b45013600886eb018e02a2025c0110e221e846e6401f89e218046c180291a9500461ae8011003e0b7c3c5820b04c610bc026832a803f013c00f804b1965013e1ae8011070a013c22380b1013e17ec1718389032e0452025c0f3003f007c025848506420aac03a401f803e03c4027807d1982012c6f7839306420a14155817b06ba121475b82c3024101f600f80f105ee013e008832106ba032c1c289630366066c114820d006e00bc16d804e803f040c06b804b06420a14155807d023e007a06bc35d050a051c00880d701620b8c0cf8485013e09ac19f863d071a3ad45ed4147850a00441ae80d701620b8c0a3819e8207040c21f83251b1a0a14008835d1e2607340a3c197027d040e1428d5701af0d7400884470162027c28d82e3081e157c1c483851e09012e1ae832102be0a5c74b850901ae0cac19882ab0206012c6e18dbf1ab6371411c8b788097012c6594103828e040c0148d1482070534155835d0a12) (q (ReplayFast.packedGroup 6 0xb0c04f4009801213c40c183ad03ba03540058017003200ee13783ad06f2092419882a1040d006634684630ca20d8407681bf021a02ac056810900c601c41944017970a06a40b78b82801736b40d4816f1b55002606a80871b522e041378ddd17ce13ec01d807300ca1c2c2de86190c420b0c150800b0012006400b8655022e04bc05340a985420b0c2e340a5887612ec0c180a5006a01546d1800f00aa18045f18b7b007609bc0bc8dcb051a122c6e484410866142c0ab810d0151029601c80350d2a0a842f482c300aa0dfc6d1409f84121a12049c2cb04de1c22036cdfb1bea05646f14039807201b4656407d8d0a3a4401b406d8072310c01c803500fa01b46c88b731b1a014c6c98503027101b603e8035007236445b98d99059636340298d9301fe366c03685b509561a3c7488d97031224246ca819b032501f601a803916e601f46c6826f00a6364c0b281a701260d246ce870f042501f601c8b73006a36340298d9302ca366c036807c812708ec0b0841880fb09bc16980370caa3a44198890904760782039c47b0862040a032c26f0d321a3407b85b480bf38340da8e0e807312a401c813a809f0cc407c403980a2076401a8b4d195e09bc16980370caa1a5c1988165047632f465f81c9035500de16985b4806b00d468c80351a2a004420f8035806a363c01a8c47006a00dc01c804f1b5e36ec5bb84fb0ed62f7c02f8503060a367a02fc1311b721dac6db818309f60b44185805f048d013e01a8064806f00d401b806500a218ac1d68cb0806f00d45ef8035007200dc02a8441009e04c46d8404f80a236ec03284fb050a2ddc6cf8db7196236e401d8183075a091c17a82c30c3e0a7c2718133055e006201bc03500aa36cc6d8805119620eb4098862b1b72367c6db8b770ad6060c1ba4035806e310c01b8011007200d46c88d93039e01f46c64035806e00446c9804f012600dc5ed8b731b1a014c6568073064a366c01a810d01ce1e040e08d96812700e401b804f0022364c6c684f917b636545b981e1026e1282027c0370072367201bc037002210ea01bc0370072024c02a8011009e2dec5f180111ba2027c0398dce813f00ec00882f5006a185c086805101ce002c65a83251b9609ac0fe809e8127004401c80551b4637243a28711121218545f184a116f500de008803680bb122421c853100b902362788092807302346c7808d002234546c68d93188600e46c88b73019e1e846cb8481054a02945ed83150cf20e2a067cd911b1a00446c98d9909de01f2052ce990d0e1874093407d890a01f45ed403981a236643d080391b2e19cc0088d931b1a029427a80ce81a336340088d9301a603440298cad0bd200446c984ef084a075c2e440d181a23652069c0111b260ccc231824d00a60a8434a8cac81a336340088d9306662dcc0b880cf8216366a057cdf71bf2378c5c584d9023239c2046c08d1a32004420f409b8882026a046c08d015e01545f140af811a0344057803700aa033c6e6800f0071033e223850d00aa060c5bd8051001e32d414385e90d2a0a841218dc9064a033c10181131b9609ac0bc403780aa00da068c065011b023400880d51b5d0236008828501a201440468a8b1b3e0cc462382a701f503460088bde817b00ac098801a805f0584196401b8056004405e8d8f017a2dcc015801b0a1200bc09c8d8c81970afc12b40c9972204e46f440bd8056006c0178285027e025c01540bb854e0cd2051c4e9017613cc5ca81391bd9006e051870f003502ee5cb81391bdd006e051802b003602160088d8e803700bc142802b017602140dd801a817700ac051802f050a074416484250d2e118c7548b97051e37ba051c0b9005e1214142802b0022028c6dc8dbb05ea3aa45ef8d9f054e1f3c0be838d02d60232059c15f0c55028e0178285005604fc042c02f00560214273409b8a0628da042c38d02d5016e1648914805f00bc02d8d91005600bc02d813f0056025c017805b1b2200ac008802f00b6021401080830136060c3678ec500a203b4659810d014636fc1858b788147250c3358441023a29740a581090202062c05d817f037e106a04dc02f00b6020c01580110042370c6d78da10a06040c5bc4081888236fa02dc02b01aa016c2868067005602040f0848b002210946c78d8d05022dca040c05b005602f428680670056122c0088215055a120c2128051195e0a045a6405b8056020402d8d98810300ac05e805b00a232ea02dc48b0a0610e40cf8432805f00ac02d802f002202146c884f10102037c4a140818ca237040c180a2805f00ac06a802f1b2e00ac01788b70a1a019c7468ee91b3a366c2dc85d90102166405e809b195900be0158011005e22dc0598051017a32e2059c1830a1a019c4a1865101de04cc05e8051177d016e02d8dc3005600446db802b01aa019c6cc802b01aa22dc05980bd00a23402059cda9084a118c5f38219170101ee1378e9702c22a2a02dc0b300b601ec6c840b380b601ec015858d027d028e3da8be0810b011469a407b81aa00aa02dc02b00f6016a010c021019237f203dc4410682109c281832d065601ec1e586f680f7109c28180a280b7021401585030166016c01582950022123c219800f1be237f46fb826d004203ca02dc0b300f6021401588b70a06016c6cb870f1b2a02960dc8bda80b7) (ReplayFast.packedGroup 6 0x10f40d2407b80a2078203cc00516d101ce06a8d7480e300a4022858301620192036c029008901ae76681110302116c2b4830c80cb34640148dba80c713d427e8d7280c30d24198817a80bf02d41ca80be80bb10fc19281ff040606c202dcb7309f62e12017c4e9005e0cba026c04d0849015e245829b0566031a019c0331b41013e0088cb0809b01cc140404b855a363a024c641001100fe16b8584807b00a400c403b8b3e01542e44039834213ec2788ddc806f015439b4035851636c2016c4850059007e27e801e800f009c003402b839e1c42012c0b90e1d001605e80048037006c00240218056001200cc04d0819005e2418dac802b16546e24005806a0014022400d8a0603a2004c4851b2100160068285006a00140048b37049e13742428015007a315200ac0050012316c0068005090a00d4142824f09ba0092006c0050012316401c8035000a002459b824f001a0eb473f8c55003200ec0d9868508623a44550832e801b00d4002800900722cdc62d8e7f18aa005c63185a30906105448482fb0c263a440068c60801300d400a82cb0012001401c8b73004200dc242803d84de16d432a81350d260cc42748240806f0b2c01e8485007e140c01b403f9bde12141658deb09da019c4b383e71d6e2984484823708620a841c683490dd2012c0488328807b093c02e8509033637ac0328de7057e01fc0654021806a001400a8b7305960084242826f0b6a3a440718d9280430b2c010402580d201aa00ac039002a002401a800516e636346c880198916002e01d800b0e15005e2f480a90d2900560048005007200d45b9803d007e09bc0128015002e11140aa808b0031005e3758016804b009404c8016807f00f401a8de31bca122c01f8439009e07546f7805b029e37b201fc2d31bd613bc07884251bce1a5c220825b1d860d246f680d903320124066816902a500f601a847b1b1a09bc01e8439002a364414081d50c9e00fc150807d049100fe137824f05360a741d382eb05fe0c0425c812d00f203ac086847300bd0056127800100ae005201ec26f004a0b4c2418655095e385a012c26f049e015c2da868f1d4205440364009806a001401c8025001100de0988ded013a019a012c485004a00dc28180c9007a140c5c3821f054a12545c7822106923a5c197803f014500de0128485059600dc01e8de91c22032403085071c2500f60498d8c806f2e1c5c98b91054a125411084ed06923a5c5cb4025890a0b2c0408025006e380a012c2cb0126008601b8de48013001401a8039049e020c004850300f62dcc01e80711bc61454010826f00c6195436f8331015e10dc0124071875a0cbc1a483d30d1e3a8401d8d8c807b026c5b940098106001401a8089001200f402d82d300e1022e6fa84f91bfd01c613785b51d22364c21180e280b737bc27c8de4807b0b4c0458009849e2e2c5c8805b00e2124c01e82d3088a1a5c0508009171d0226041800500722dcc01a8d91049e015c3ca8695057e032c6ca82a10d1e046436286c7149637a2041c005007200d4041808d0112068404dc2d3011502261278b9317162e445cb83ad036613b4218808907b5023604680998236072a046c2d301162e1c5c98b8d1722074c038833301c22caa041c08300f703545c5807b1bc5020e12780570106364c04584ef1b31022e2e484250d2e16d46c64083970e2e4c5c68b8b17220ccc277869508fa1622040cb8d006f01a401b4071971a13e45cb405b8dd62e345cb814f1729015e16185e90a2900de242806a800b015c01b8005007200d421d85030b1a07dc0408071020613dc27d805a810316340fb850316722d1c27d8305164901c663484fb0165015e0028057007200dc0bb8c4880af10ec01bc005006a00dc0ad805680cf0b2c1e18a6080cb153404584e680af001401b8039006a003c02b817700ca13ec0b1821280cb140c7138bab0262069c1a08021069201cc0b3809b1cb100962b985030a5a0094061406384de1a5c231818504a9015e06a8da100f62de2027c439076217a40728046806f00d4002803900aa2dec01b8dbd009e1c4402b8da2809f0b2c28684851b4609bc049804f0ca900de5f18da3006e1c4402bc745002d00de3ca86951b920a8402b401984de109434b8617001b09641a4800c801315cc21b815509fe096c12b834904d600fc33d818e800b00640028009007200d401b8c4e80b704c463f403789e2060c624806303ee1b3c7468ec512be03b40868b3518a60c2c0988c4d18a21104083814300b5006601a80190072001401b818309e2003c03182cb090a139c2a686cf1212259c1c683491d8a1b3474882a1065e0ca422b80ef01da08942178431066204b4086826b013214842b484530b6e127c23a84bd1cea05bc73940639d2e0d242a64037806a00640028063006e04c40334037890a109434b8ea900ca00dc6d44065973a076c59840638a122e0409c8da8803300d401c8009000a370c5bc8019026237146e384f10306020c0b7830b0101006674b8a8b06920cc41588da0800b10ec01a8055003212ec2788005090a00b42128697006e2cba002c4f103060b2c5cc84850d9e250c212808d1d8a051434b844101da089408680050f4e041a00cc055001236f200bcec7006d002601c8035014a0024627818301aa06541d681dd188a006401d8b348017))) (q (q (ReplayFast.packedGroup 5 0x5046d740158032006c03b810f16ea006c038801f075a06a405c803b002a1a5c2318431065e0184196401f803601dc087807100b62de403b810f005a2ca200dc00501322f446ab8b6904de00dc0048d5a802b00cc748870b0b7a0eb416182a104b60df403d400f8022149c6b480431acd00060078055003e10d400d800f007a007c21a84891ace00041d885e90d2a1e1c15080630122011c6b84001807a359c5e9800f1ab60a9c0268001066200f45e98d671ab60a9c00a800f00d201ea00ac03d012600545e9803d012600546b38489003e35641008d61001e019c04882a700ba356a00ac01f086a006a007c03d003e10d4244801b002a010400780d50bd201cc3c38725058601245b74041803e10d400d8015007a12246b68d6701aa01f40208d5b1ae63584275802d17a5005601e8d5901260052033c0111ada026c03182b71ae1007e01e8005003e093c0498d54803f001400f80d5007a35640078d67012a35ba00fc005003e35640148919011d007e0368005003e359c6b780671ab602ec5e940678d56359a00fc055000a01b40078695054217a416180730d8a3602007cd5b0126003c2c1808700aa2f5421480970a1213c40338c36801f356c0078055012601fc04f8d75013a007c016409f8126122474b807d00820d240ae854c80ff01fc6b0809d0b1a35d203fc09309e2355c153807f1b021424041409d80020cc404982a708a20932049c09d01260044010409d9ab2003c00d4037854e00da00dc0e50035026e27785f4813313c427d8d610b1a3592049c0110f7501360268d6081230ccc03d404d866613bc03d400980120132046c00901ad019e004806681170024079408980123ad2041c009060901de00480768103002413f40238012008a03fc0090c1501ee004892480f300244a1406580121b52025c0090d9d0126004813480870024081403b8012109201bc0091e4500ce0048908803b002402140178012030200ac0111ad9002e0328d588013121400480490016002403d81c8801700ec0058289058608ec1988009002201e40de84d30095002e00e800980120014005801700fe047c019803700f2043c008876b04de020c1988275002a0634094808107ad020e03c80110ed609bc08780b7056202060c18349034e036a03fc00900160014038807e804f04c400d4017890a346a005c0090016009c06a80210f85002e0048017001601543a2400b80f211ec008800b0ecd002600481e1004e03540108d5480ff12146ad403b80fe1644008803a80ff22dc03f807901be06bc0a680310b3d01fe06a80de80f301e43a880291a2a01e43a880718052009c0388d1a80fb) (ReplayFast.packedGroup 4 0x15403c860516e6310c0878f5480170de45b94009800201e43288029145e104c245808d00060b7c0f880590aa203141db400785be015a002c0010f75000e01a8001802200240018001000e2f6a000c001000a001c6cb4005800e0abc0028d151aaa04cc0d18b72800300040074009800e363a000c0071a2a001c0058001007236340048d91005a2f6a004c0070002363400580390011002e0038d8d001609bc5b9400b8a06001c0058d951b1a00040458025005e11e41c68d9101122f6a005c00b000e3634000811104da01bc01f8d911886122c2e9801506aa194401c802f0dbe003400b833900d5002e002800a801f001c042400b800e3552001c0071b19000600080270b060044022800a80030004014801d004e000c13a81a900260cc41c681411ab5000e1788027003a000401484890a12358400d806501061b746ad83ab083208ec00183310b6e14840c1800e803700a400d8d608003009c01480011d29007600c8027000e00a45e9401b89e213ac6b9400980122dca00bc39f00bd005600e8431002d001e0288015009e01140028051002a006c2838c99195e001c14980431699006e0028051002a32f464c818d09ee02045a64015802a004468c8bdf1b3e009c6ac800b09f6006c6dc818d01022dda00dc01104ea06a4198838d075a)) (q (ReplayFast.packedGroup 2 0x146c98077021e2dea001c001004200140148007000601546c68d9d17b601d46c84007800200aa001c031001e00340048007000500260068001001e0084002805300160b0c02b8b4d001232ba005c055009600cc0d68ea11d22096c189800a801f01540008021000a2f6c5b980231b2d00360008021000a) (ReplayFast.packedGroup 0 0x6400180010042))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23773 : (runProg 6 (evenMask 217) (s23773,get4 s23773 0) p23773).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1.H3 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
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
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1257 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1264 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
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
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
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
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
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
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1635 := (m.upC 31 0 [29, 63] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1638 := (m.upC 31 0 [27, 63] (by decide))
  have Z1640 := (m.upC 31 0 [23, 63] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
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
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1991 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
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
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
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
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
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
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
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
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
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
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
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
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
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
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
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
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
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
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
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
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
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
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3107 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3114 := (m.upC 60 0 [61, 52, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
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
  have Z3164 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3224 := (m.upC 62 0 [60, 58, 30] (by decide))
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
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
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
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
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
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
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
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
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
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5914 := (m.poolC false [33] [15, 63] 0 1 (by decide))
  have Z5922 := (m.poolC false [36] [15, 63] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5957 := (m.poolC false [3, 6] [15] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 6] [63] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [63] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [63] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 24] [63] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [63] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6304 := (m.poolC false [12, 20] [63] 0 1 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [63] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 24] [63] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 24] [15] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 24] [63] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 33] [63] 0 1 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6460 := (m.poolC false [20, 34] [63] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 36] [63] 0 1 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 40] [63] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 51] [63] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 53] [63] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 57] [63] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 58] [63] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 60] [63] 0 1 (by decide))
  have Z6496 := (m.poolC false [24, 33] [63] 0 1 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [15] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6573 := (m.poolC false [34, 40] [15] 0 0 (by decide))
  have Z6575 := (m.poolC false [34, 40] [63] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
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
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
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
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [12, 53, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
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
  have Z7673 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 53, 60] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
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
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 51, 60] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 53, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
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
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 60] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 60] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 60] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 60] [] 0 0 (by decide))
  intro h9 h21 h50 h51 h55 h66 h74 h75 h85 h89 h119
  have u9 := posOk (f:=f) (i:=9) ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mpr h9)
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u66 := posOk (f:=f) (i:=66) ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mpr h66)
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u9 (R u1 Z5 1) 9)
  have u3 := (R u9 (R u1 Z9 1) 9)
  have u5 := (R u9 (R u1 Z12 1) 9)
  have u17 := (R u9 (R u1 Z15 1) 9)
  have u33 := (R u9 (R u1 Z16 1) 9)
  have u67 := (R u66 (R u65 Z19 65) 66)
  have u69 := (R u66 (R u65 Z20 65) 66)
  have u73 := (R u66 (R u65 Z21 65) 66)
  have u81 := (R u66 (R u65 Z22 65) 66)
  have u97 := (R u66 (R u65 Z23 65) 66)
  have u68 := (R u74 (R u66 (R u65 Z63 65) 66) 74)
  have u70 := (R u74 (R u66 (R u65 Z66 65) 66) 74)
  have u82 := (R u74 (R u66 (R u65 Z69 65) 66) 74)
  have u98 := (R u74 (R u66 (R u65 Z70 65) 66) 74)
  have u10 := (R u74 Z459 74)
  have u11 := (R u75 Z512 75)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s23773 := ⟨⟨⟨⟨⟨⟨Z158,Z5181,Z158,Z158⟩,⟨(R u32 Z1581 32),Z5866,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u48 Z2465 48),(R Z7006 u70 70),(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨Z3322,(R Z7712 u89 89),Z3322,Z3322⟩⟩,⟨⟨(R Z590 u11 11),Z5356,(R Z590 u11 11),(R Z590 u11 11)⟩,⟨(R Z1869 u68 68),Z6320,(R Z1869 u68 68),(R Z1869 u68 68)⟩,⟨(R u49 Z2687 49),(R Z7398 u82 82),(R u49 Z2687 49),(R u49 Z2687 49)⟩,Z3620⟩,⟨⟨Z969,Z5530,Z969,Z969⟩,⟨(R u112 Z2064 112),Z6624,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R u113 Z2924 113),Z7480,(R u113 Z2924 113),(R u113 Z2924 113)⟩,Z3847⟩,⟨⟨Z1307,Z5743,Z1307,Z1307⟩,⟨(R u112 Z2275 112),(R (R (R Z6826 u21 21) u68 68) u85 85),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3104,Z7612,Z3104,Z3104⟩,Z4911⟩⟩,⟨⟨⟨Z309,Z5217,Z309,Z309⟩,⟨(R u32 Z1638 32),(R (R Z5990 u68 68) u98 98),(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u112 Z2487 112),Z7069,(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3380,(R Z7742 u98 98),Z3380,Z3380⟩⟩,⟨⟨Z654,Z5394,Z654,Z654⟩,⟨Z1924,Z6416,Z1924,Z1924⟩,⟨(R Z2755 u50 50),Z7416,(R Z2755 u50 50),(R Z2755 u50 50)⟩,Z3661⟩,⟨⟨(R (R Z1036 u68 68) u82 82),Z5570,(R (R Z1036 u68 68) u82 82),(R (R Z1036 u68 68) u82 82)⟩,⟨Z2110,Z6710,Z2110,Z2110⟩,⟨(R Z2971 u50 50),(R (R (R Z7507 u21 21) u82 82) u85 85),(R Z2971 u50 50),(R Z2971 u50 50)⟩,Z3869⟩,⟨⟨(R u32 Z1420 32),Z5771,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2333,(R Z6849 u68 68),Z2333,Z2333⟩,⟨Z3133,(R (R (R Z7644 u21 21) u85 85) u98 98),Z3133,Z3133⟩,Z5016⟩⟩,⟨⟨⟨Z359,Z5280,Z359,Z359⟩,⟨(R u96 Z1657 96),(R (R Z6048 u70 70) u82 82),(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u113 Z2605 113),Z7106,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3462,Z7775,Z3462,Z3462⟩⟩,⟨⟨Z738,Z5420,Z738,Z738⟩,⟨(R (R Z1976 u70 70) u98 98),(R (R Z6488 u21 21) u85 85),(R (R Z1976 u70 70) u98 98),(R (R Z1976 u70 70) u98 98)⟩,⟨(R u55 Z2789 55),(R (R Z7434 u89 89) u98 98),(R u55 Z2789 55),(R u55 Z2789 55)⟩,Z3758⟩,⟨⟨(R (R Z1147 u70 70) u82 82),Z5648,(R (R Z1147 u70 70) u82 82),(R (R Z1147 u70 70) u82 82)⟩,⟨(R u74 Z2172 74),(R Z6743 u68 68),(R u74 Z2172 74),(R u74 Z2172 74)⟩,⟨Z3006,(R Z7543 u82 82),Z3006,Z3006⟩,Z4741⟩,⟨⟨Z1482,Z5803,Z1482,Z1482⟩,⟨(R u48 Z2361 48),(R (R Z6936 u70 70) u98 98),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3175,(R (R Z7662 u21 21) u85 85),Z3175,Z3175⟩,Z5076⟩⟩,⟨⟨⟨(R u74 (R u66 Z502 66) 74),Z5305,(R u74 (R u66 Z502 66) 74),(R u74 (R u66 Z502 66) 74)⟩,⟨Z1799,(R Z6096 u70 70),Z1799,Z1799⟩,⟨Z2663,(R Z7126 u89 89),Z2663,Z2663⟩,⟨Z3533,Z7815,Z3533,Z3533⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5477,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z2018,(R Z6560 u98 98),Z2018,Z2018⟩,⟨Z2879,Z7455,Z2879,Z2879⟩,Z3800⟩,⟨⟨(R u32 Z1218 32),Z5697,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u75 Z2233 75),(R (R Z6793 u68 68) u82 82),(R u75 Z2233 75),(R u75 Z2233 75)⟩,⟨Z3048,(R (R Z7575 u21 21) u85 85),Z3048,Z3048⟩,Z4828⟩,⟨⟨(R u96 Z1547 96),Z5833,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u48 Z2408 48),(R (R (R Z6974 u21 21) u70 70) u85 85),(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3234,(R (R Z7688 u89 89) u98 98),Z3234,Z3234⟩,Z5134⟩⟩⟩,⟨⟨⟨⟨(R (R Z163 u2 2) u3 3),Z5186,(R (R Z163 u2 2) u3 3),(R (R Z163 u2 2) u3 3)⟩,⟨(R u96 Z1601 96),Z5870,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u112 Z2474 112),(R Z7015 u70 70),(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3333,(R Z7717 u89 89),Z3333,Z3333⟩⟩,⟨⟨(R u9 Z619 9),Z5362,(R u9 Z619 9),(R u9 Z619 9)⟩,⟨(R Z1892 u33 33),(R (R (R Z6356 u21 21) u82 82) u85 85),(R Z1892 u33 33),(R Z1892 u33 33)⟩,⟨(R u113 Z2712 113),(R Z7402 u82 82),(R u113 Z2712 113),(R u113 Z2712 113)⟩,Z3637⟩,⟨⟨(R (R Z986 u67 67) u81 81),Z5543,(R (R Z986 u67 67) u81 81),(R (R Z986 u67 67) u81 81)⟩,⟨(R u112 Z2071 112),Z6644,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R u113 Z2936 113),Z7488,(R u113 Z2936 113),(R u113 Z2936 113)⟩,Z3854⟩,⟨⟨(R (R Z1355 u82 82) u89 89),Z5747,(R (R Z1355 u82 82) u89 89),(R (R Z1355 u82 82) u89 89)⟩,⟨(R u112 Z2286 112),(R (R Z6830 u68 68) u89 89),(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3108,Z7631,Z3108,Z3108⟩,Z4932⟩⟩,⟨⟨⟨(R (R Z326 u3 3) u5 5),Z5248,(R (R Z326 u3 3) u5 5),(R (R Z326 u3 3) u5 5)⟩,⟨(R u96 Z1645 96),(R Z6000 u68 68),(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u113 Z2507 113),(R (R (R Z7083 u21 21) u82 82) u85 85),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3394,(R Z7748 u98 98),Z3394,Z3394⟩⟩,⟨⟨(R Z667 u73 73),Z5399,(R Z667 u73 73),(R Z667 u73 73)⟩,⟨Z1934,Z6448,Z1934,Z1934⟩,⟨Z2764,Z7421,Z2764,Z2764⟩,Z3670⟩,⟨⟨(R Z1040 u68 68),Z5575,(R Z1040 u68 68),(R Z1040 u68 68)⟩,⟨(R (R Z2131 u73 73) u97 97),(R (R (R (R Z6719 u21 21) u68 68) u70 70) u85 85),(R (R Z2131 u73 73) u97 97),(R (R Z2131 u73 73) u97 97)⟩,⟨Z2988,(R (R Z7513 u82 82) u89 89),Z2988,Z2988⟩,Z3874⟩,⟨⟨(R u32 Z1430 32),Z5776,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2337,(R Z6860 u68 68),Z2337,Z2337⟩,⟨Z3147,(R (R (R Z7649 u21 21) u85 85) u98 98),Z3147,Z3147⟩,Z5052⟩⟩,⟨⟨⟨Z379,Z5290,Z379,Z379⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R Z6058 u70 70) u89 89),(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,⟨(R Z2626 u119 119),(R (R Z7110 u21 21) u85 85),(R Z2626 u119 119),(R Z2626 u119 119)⟩,⟨Z3489,Z7790,Z3489,Z3489⟩⟩,⟨⟨(R Z749 u11 11),Z5453,(R Z749 u11 11),(R Z749 u11 11)⟩,⟨(R u55 Z1989 55),(R Z6512 u89 89),(R u55 Z1989 55),(R u55 Z1989 55)⟩,⟨(R u55 Z2796 55),(R Z7439 u89 89),(R u55 Z2796 55),(R u55 Z2796 55)⟩,Z3762⟩,⟨⟨Z1180,Z5668,Z1180,Z1180⟩,⟨Z2189,(R (R Z6779 u68 68) u82 82),Z2189,Z2189⟩,⟨(R Z3021 u51 51),(R Z7547 u82 82),(R Z3021 u51 51),(R Z3021 u51 51)⟩,Z4761⟩,⟨⟨(R (R Z1513 u85 85) u89 89),Z5811,(R (R Z1513 u85 85) u89 89),(R (R Z1513 u85 85) u89 89)⟩,⟨(R u112 Z2376 112),(R Z6945 u70 70),(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3182,(R (R Z7667 u21 21) u85 85),Z3182,Z3182⟩,Z5083⟩⟩,⟨⟨⟨(R u74 (R Z508 u73 73) 74),Z5312,(R u74 (R Z508 u73 73) 74),(R u74 (R Z508 u73 73) 74)⟩,⟨(R (R Z1817 u67 67) u97 97),Z6142,(R (R Z1817 u67 67) u97 97),(R (R Z1817 u67 67) u97 97)⟩,⟨Z2672,(R Z7136 u98 98),Z2672,Z2672⟩,⟨Z3560,Z7824,Z3560,Z3560⟩⟩,⟨⟨(R (R Z904 u2 2) u17 17),Z5484,(R (R Z904 u2 2) u17 17),(R (R Z904 u2 2) u17 17)⟩,⟨(R Z2027 u119 119),Z6573,(R Z2027 u119 119),(R Z2027 u119 119)⟩,⟨Z2893,Z7460,Z2893,Z2893⟩,Z3820⟩,⟨⟨(R u96 Z1232 96),Z5707,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u48 Z2247 48),(R (R (R Z6806 u21 21) u68 68) u85 85),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3052,(R Z7579 u89 89),Z3052,Z3052⟩,Z4859⟩,⟨⟨(R u96 Z1558 96),Z5841,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u112 Z2428 112),(R (R (R Z6980 u21 21) u70 70) u85 85),(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3260,(R (R Z7692 u89 89) u98 98),Z3260,Z3260⟩,Z5147⟩⟩⟩,⟨⟨⟨⟨Z262,Z5194,Z262,Z262⟩,⟨(R u96 Z1605 96),(R Z5914 u98 98),(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u112 Z2478 112),(R Z7021 u70 70),(R u112 Z2478 112),(R u112 Z2478 112)⟩,⟨Z3341,(R Z7724 u89 89),Z3341,Z3341⟩⟩,⟨⟨(R u9 Z625 9),Z5378,(R u9 Z625 9),(R u9 Z625 9)⟩,⟨Z1899,(R Z6372 u82 82),Z1899,Z1899⟩,⟨Z2734,(R Z7406 u82 82),Z2734,Z2734⟩,Z3644⟩,⟨⟨Z993,Z5550,Z993,Z993⟩,⟨Z2083,Z6664,Z2083,Z2083⟩,⟨Z2950,(R Z7499 u82 82),Z2950,Z2950⟩,Z3859⟩,⟨⟨(R u75 Z1394 75),Z5757,(R u75 Z1394 75),(R u75 Z1394 75)⟩,⟨Z2314,(R (R Z6834 u68 68) u89 89),Z2314,Z2314⟩,⟨Z3115,(R (R (R Z7635 u21 21) u85 85) u89 89),Z3115,Z3115⟩,Z4955⟩⟩,⟨⟨⟨(R (R Z348 u67 67) u69 69),Z5263,(R (R Z348 u67 67) u69 69),(R (R Z348 u67 67) u69 69)⟩,⟨(R u96 Z1649 96),(R Z6012 u68 68),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u113 Z2515 113),(R Z7092 u82 82),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3432,(R Z7762 u98 98),Z3432,Z3432⟩⟩,⟨⟨Z680,Z5405,Z680,Z680⟩,⟨Z1948,(R (R Z6458 u21 21) u85 85),Z1948,Z1948⟩,⟨Z2777,(R (R Z7425 u21 21) u85 85),Z2777,Z2777⟩,Z3708⟩,⟨⟨Z1113,Z5584,Z1113,Z1113⟩,⟨Z2136,(R (R Z6728 u68 68) u70 70),Z2136,Z2136⟩,⟨Z2995,(R (R Z7523 u82 82) u98 98),Z2995,Z2995⟩,Z3878⟩,⟨⟨(R u96 Z1444 96),Z5784,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2341,(R Z6866 u68 68),Z2341,Z2341⟩,⟨Z3155,(R (R Z7653 u21 21) u85 85),Z3155,Z3155⟩,Z5061⟩⟩,⟨⟨⟨(R u9 (R u1 Z423 1) 9),Z5294,(R u9 (R u1 Z423 1) 9),(R u9 (R u1 Z423 1) 9)⟩,⟨Z1770,(R Z6066 u70 70),Z1770,Z1770⟩,⟨Z2647,(R (R Z7116 u21 21) u85 85),Z2647,Z2647⟩,⟨Z3496,Z7800,Z3496,Z3496⟩⟩,⟨⟨Z765,Z5458,Z765,Z765⟩,⟨(R u55 Z1993 55),(R Z6532 u89 89),(R u55 Z1993 55),(R u55 Z1993 55)⟩,⟨(R u55 (R Z2808 u51 51) 55),(R Z7445 u98 98),(R u55 (R Z2808 u51 51) 55),(R u55 (R Z2808 u51 51) 55)⟩,Z3767⟩,⟨⟨(R (R Z1197 u85 85) u119 119),Z5680,(R (R Z1197 u85 85) u119 119),(R (R Z1197 u85 85) u119 119)⟩,⟨Z2217,(R Z6784 u68 68),Z2217,Z2217⟩,⟨Z3031,(R Z7556 u82 82),Z3031,Z3031⟩,Z4779⟩,⟨⟨(R u32 Z1522 32),Z5816,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u112 Z2386 112),(R (R (R Z6959 u21 21) u70 70) u85 85),(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3207,(R (R Z7672 u21 21) u85 85),Z3207,Z3207⟩,Z5092⟩⟩,⟨⟨⟨(R u75 Z557 75),Z5332,(R u75 Z557 75),(R u75 Z557 75)⟩,⟨Z1828,Z6162,Z1828,Z1828⟩,⟨Z2676,Z7151,Z2676,Z2676⟩,⟨Z3575,Z7832,Z3575,Z3575⟩⟩,⟨⟨Z936,Z5501,Z936,Z936⟩,⟨(R u48 Z2038 48),Z6580,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R u49 Z2902 49),Z7468,(R u49 Z2902 49),(R u49 Z2902 49)⟩,Z3824⟩,⟨⟨(R u96 Z1242 96),Z5714,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u48 Z2254 48),(R Z6815 u68 68),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3078,(R Z7585 u89 89),Z3078,Z3078⟩,Z4864⟩,⟨⟨(R u32 Z1573 32),Z5852,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u112 Z2432 112),(R (R Z6990 u70 70) u89 89),(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨(R u48 (R u32 Z3274 32) 48),(R Z7697 u89 89),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩,Z5165⟩⟩⟩,⟨⟨⟨⟨(R (R Z270 u2 2) u5 5),Z5203,(R (R Z270 u2 2) u5 5),(R (R Z270 u2 2) u5 5)⟩,⟨(R u32 Z1628 32),(R (R Z5956 u68 68) u70 70),(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u112 Z2482 112),(R Z7028 u70 70),(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3359,(R Z7732 u89 89),Z3359,Z3359⟩⟩,⟨⟨Z634,Z5388,Z634,Z634⟩,⟨(R (R Z1919 u69 69) u97 97),(R Z6396 u82 82),(R (R Z1919 u69 69) u97 97),(R (R Z1919 u69 69) u97 97)⟩,⟨Z2748,(R (R Z7411 u21 21) u85 85),Z2748,Z2748⟩,Z3651⟩,⟨⟨Z1005,Z5563,Z1005,Z1005⟩,⟨(R u9 Z2096 9),Z6684,(R u9 Z2096 9),(R u9 Z2096 9)⟩,⟨Z2962,(R (R (R Z7503 u21 21) u82 82) u85 85),Z2962,Z2962⟩,Z3863⟩,⟨⟨(R u75 Z1406 75),Z5766,(R u75 Z1406 75),(R u75 Z1406 75)⟩,⟨Z2328,(R (R Z6841 u68 68) u98 98),Z2328,Z2328⟩,⟨Z3127,(R (R (R Z7640 u21 21) u85 85) u89 89),Z3127,Z3127⟩,Z5001⟩⟩,⟨⟨⟨Z353,Z5271,Z353,Z353⟩,⟨(R u96 Z1653 96),(R Z6026 u68 68),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u113 Z2553 113),(R Z7096 u89 89),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3451,Z7770,Z3451,Z3451⟩⟩,⟨⟨(R Z697 u10 10),Z5413,(R Z697 u10 10),(R Z697 u10 10)⟩,⟨(R (R Z1972 u70 70) u98 98),(R (R Z6468 u21 21) u85 85),(R (R Z1972 u70 70) u98 98),(R (R Z1972 u70 70) u98 98)⟩,⟨Z2783,(R (R Z7429 u21 21) u85 85),Z2783,Z2783⟩,Z3715⟩,⟨⟨(R (R Z1143 u82 82) u85 85),Z5603,(R (R Z1143 u82 82) u85 85),(R (R Z1143 u82 82) u85 85)⟩,⟨Z2165,(R (R Z6738 u68 68) u98 98),Z2165,Z2165⟩,⟨Z2999,(R Z7538 u82 82),Z2999,Z2999⟩,Z3882⟩,⟨⟨(R u96 Z1456 96),Z5788,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2345,(R (R (R Z6889 u21 21) u70 70) u85 85),Z2345,Z2345⟩,⟨Z3163,(R (R Z7658 u21 21) u85 85),Z3163,Z3163⟩,Z5067⟩⟩,⟨⟨⟨(R u74 Z497 74),Z5301,(R u74 Z497 74),(R u74 Z497 74)⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),(R Z6078 u70 70),(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨(R (R Z2651 u50 50) u51 51),(R Z7120 u89 89),(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,⟨Z3505,Z7807,Z3505,Z3505⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5462,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z2007,(R Z6544 u98 98),Z2007,Z2007⟩,⟨(R u55 Z2841 55),(R Z7451 u98 98),(R u55 Z2841 55),(R u55 Z2841 55)⟩,Z3774⟩,⟨⟨Z1201,Z5689,Z1201,Z1201⟩,⟨(R u75 Z2228 75),(R Z6788 u68 68),(R u75 Z2228 75),(R u75 Z2228 75)⟩,⟨Z3035,(R (R Z7569 u21 21) u85 85),Z3035,Z3035⟩,Z4802⟩,⟨⟨(R u32 Z1533 32),Z5826,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u48 Z2403 48),(R Z6970 u70 70),(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨(R u55 Z3222 55),(R (R Z7680 u21 21) u85 85),(R u55 Z3222 55),(R u55 Z3222 55)⟩,Z5109⟩⟩,⟨⟨⟨(R u75 (R (R Z562 u67 67) u73 73) 75),Z5337,(R u75 (R (R Z562 u67 67) u73 73) 75),(R u75 (R (R Z562 u67 67) u73 73) 75)⟩,⟨Z1850,(R Z6308 u89 89),Z1850,Z1850⟩,⟨Z2680,Z7165,Z2680,Z2680⟩,⟨Z3616,Z7848,Z3616,Z3616⟩⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z5524,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨(R u48 Z2047 48),Z6604,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R u49 Z2910 49),Z7474,(R u49 Z2910 49),(R u49 Z2910 49)⟩,Z3830⟩,⟨⟨(R u9 Z1260 9),Z5731,(R u9 Z1260 9),(R u9 Z1260 9)⟩,⟨(R u48 Z2261 48),(R (R (R Z6821 u21 21) u68 68) u85 85),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3094,(R Z7595 u98 98),Z3094,Z3094⟩,Z4887⟩,⟨⟨(R u32 Z1577 32),Z5861,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u112 Z2437 112),(R (R Z6995 u70 70) u98 98),(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨(R u112 (R u96 Z3300 96) 112),(R Z7707 u89 89),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩,Z5172⟩⟩⟩⟩,⟨⟨⟨⟨⟨Z159,Z5183,Z159,Z159⟩,⟨(R u32 Z1582 32),Z5867,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u48 Z2471 48),(R Z7009 u70 70),(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3326,(R Z7713 u89 89),Z3326,Z3326⟩⟩,⟨⟨(R Z591 u10 10),Z5359,(R Z591 u10 10),(R Z591 u10 10)⟩,⟨(R (R Z1870 u68 68) u98 98),Z6324,(R (R Z1870 u68 68) u98 98),(R (R Z1870 u68 68) u98 98)⟩,⟨(R u55 (R u49 Z2692 49) 55),(R (R (R Z7399 u21 21) u82 82) u85 85),(R u55 (R u49 Z2692 49) 55),(R u55 (R u49 Z2692 49) 55)⟩,Z3632⟩,⟨⟨Z971,Z5531,Z971,Z971⟩,⟨(R u112 Z2065 112),Z6628,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R u113 Z2927 113),Z7481,(R u113 Z2927 113),(R u113 Z2927 113)⟩,Z3848⟩,⟨⟨Z1316,Z5744,Z1316,Z1316⟩,⟨(R u112 Z2279 112),(R (R (R Z6827 u21 21) u68 68) u85 85),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3105,Z7615,Z3105,Z3105⟩,Z4916⟩⟩,⟨⟨⟨Z310,Z5225,Z310,Z310⟩,⟨(R u32 Z1640 32),(R (R Z5992 u68 68) u98 98),(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨(R u49 Z2499 49),(R (R Z7070 u21 21) u85 85),(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3385,(R Z7743 u98 98),Z3385,Z3385⟩⟩,⟨⟨Z660,Z5395,Z660,Z660⟩,⟨Z1929,Z6428,Z1929,Z1929⟩,⟨(R Z2756 u50 50),Z7417,(R Z2756 u50 50),(R Z2756 u50 50)⟩,Z3663⟩,⟨⟨(R Z1037 u82 82),Z5571,(R Z1037 u82 82),(R Z1037 u82 82)⟩,⟨Z2112,Z6712,Z2112,Z2112⟩,⟨Z2984,(R (R (R Z7509 u21 21) u82 82) u85 85),Z2984,Z2984⟩,Z3870⟩,⟨⟨(R u32 Z1424 32),Z5772,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z2334,(R Z6856 u68 68),Z2334,Z2334⟩,⟨Z3138,(R (R (R Z7645 u21 21) u85 85) u98 98),Z3138,Z3138⟩,Z5019⟩⟩,⟨⟨⟨Z360,Z5283,Z360,Z360⟩,⟨(R u96 Z1658 96),(R Z6050 u70 70),(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u113 Z2615 113),(R (R (R Z7107 u21 21) u85 85) u89 89),(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3463,Z7776,Z3463,Z3463⟩⟩,⟨⟨Z740,Z5422,Z740,Z740⟩,⟨Z1977,(R (R Z6492 u21 21) u85 85),Z1977,Z1977⟩,⟨(R u55 Z2790 55),(R Z7435 u89 89),(R u55 Z2790 55),(R u55 Z2790 55)⟩,Z3759⟩,⟨⟨Z1148,Z5649,Z1148,Z1148⟩,⟨(R u74 Z2178 74),(R Z6745 u68 68),(R u74 Z2178 74),(R u74 Z2178 74)⟩,⟨Z3009,(R Z7544 u82 82),Z3009,Z3009⟩,Z4744⟩,⟨⟨Z1485,Z5805,Z1485,Z1485⟩,⟨(R u48 Z2363 48),(R Z6937 u70 70),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3176,(R (R Z7664 u21 21) u85 85),Z3176,Z3176⟩,Z5078⟩⟩,⟨⟨⟨(R u74 (R u66 Z503 66) 74),Z5306,(R u74 (R u66 Z503 66) 74),(R u74 (R u66 Z503 66) 74)⟩,⟨(R (R Z1813 u67 67) u97 97),Z6110,(R (R Z1813 u67 67) u97 97),(R (R Z1813 u67 67) u97 97)⟩,⟨Z2664,(R Z7127 u89 89),Z2664,Z2664⟩,⟨Z3553,Z7816,Z3553,Z3553⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5478,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z2021,(R Z6564 u98 98),Z2021,Z2021⟩,⟨(R Z2890 u119 119),Z7456,(R Z2890 u119 119),(R Z2890 u119 119)⟩,Z3810⟩,⟨⟨(R u32 Z1219 32),Z5702,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u75 Z2235 75),(R (R (R (R Z6794 u21 21) u68 68) u82 82) u85 85),(R u75 Z2235 75),(R u75 Z2235 75)⟩,⟨Z3049,(R (R Z7576 u21 21) u85 85),Z3049,Z3049⟩,Z4839⟩,⟨⟨(R u96 Z1548 96),Z5835,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u48 Z2409 48),(R (R (R Z6975 u21 21) u70 70) u85 85),(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3249,(R (R Z7689 u89 89) u98 98),Z3249,Z3249⟩,Z5137⟩⟩⟩,⟨⟨⟨⟨(R (R Z164 u2 2) u3 3),Z5188,(R (R Z164 u2 2) u3 3),(R (R Z164 u2 2) u3 3)⟩,⟨(R u96 Z1602 96),Z5871,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u112 Z2475 112),(R Z7016 u70 70),(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3335,(R Z7720 u89 89),Z3335,Z3335⟩⟩,⟨⟨Z621,Z5368,Z621,Z621⟩,⟨(R (R Z1894 u5 5) u33 33),(R (R Z6360 u82 82) u89 89),(R (R Z1894 u5 5) u33 33),(R (R Z1894 u5 5) u33 33)⟩,⟨(R u113 Z2713 113),(R Z7403 u82 82),(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3639⟩,⟨⟨(R (R Z988 u67 67) u81 81),Z5547,(R (R Z988 u67 67) u81 81),(R (R Z988 u67 67) u81 81)⟩,⟨(R u112 Z2073 112),Z6648,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R Z2942 u89 89),(R (R Z7491 u82 82) u98 98),(R Z2942 u89 89),(R Z2942 u89 89)⟩,Z3855⟩,⟨⟨Z1360,Z5748,Z1360,Z1360⟩,⟨(R u112 Z2287 112),(R (R Z6831 u68 68) u89 89),(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3109,Z7632,Z3109,Z3109⟩,Z4942⟩⟩,⟨⟨⟨Z336,Z5250,Z336,Z336⟩,⟨(R u96 Z1646 96),(R Z6004 u68 68),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u113 Z2508 113),(R (R Z7084 u82 82) u89 89),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3395,(R Z7753 u98 98),Z3395,Z3395⟩⟩,⟨⟨(R (R Z669 u69 69) u73 73),Z5401,(R (R Z669 u69 69) u73 73),(R (R Z669 u69 69) u73 73)⟩,⟨Z1936,(R (R (R Z6450 u21 21) u85 85) u89 89),Z1936,Z1936⟩,⟨Z2774,Z7422,Z2774,Z2774⟩,Z3675⟩,⟨⟨(R (R Z1041 u68 68) u82 82),Z5576,(R (R Z1041 u68 68) u82 82),(R (R Z1041 u68 68) u82 82)⟩,⟨(R (R Z2133 u73 73) u97 97),(R (R (R Z6720 u68 68) u70 70) u89 89),(R (R Z2133 u73 73) u97 97),(R (R Z2133 u73 73) u97 97)⟩,⟨Z2992,(R (R Z7514 u82 82) u89 89),Z2992,Z2992⟩,Z3875⟩,⟨⟨(R u32 Z1431 32),Z5777,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2338,(R Z6862 u68 68),Z2338,Z2338⟩,⟨Z3152,(R (R (R Z7650 u21 21) u85 85) u98 98),Z3152,Z3152⟩,Z5053⟩⟩,⟨⟨⟨(R Z403 u70 70),Z5291,(R Z403 u70 70),(R Z403 u70 70)⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R Z6060 u70 70) u89 89),(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,⟨Z2628,(R (R Z7111 u21 21) u85 85),Z2628,Z2628⟩,⟨Z3491,Z7794,Z3491,Z3491⟩⟩,⟨⟨(R u75 Z761 75),Z5454,(R u75 Z761 75),(R u75 Z761 75)⟩,⟨Z1990,(R Z6516 u89 89),Z1990,Z1990⟩,⟨(R u55 Z2797 55),(R Z7442 u89 89),(R u55 Z2797 55),(R u55 Z2797 55)⟩,Z3763⟩,⟨⟨Z1191,Z5669,Z1191,Z1191⟩,⟨Z2203,(R Z6780 u68 68),Z2203,Z2203⟩,⟨(R Z3023 u51 51),(R Z7549 u82 82),(R Z3023 u51 51),(R Z3023 u51 51)⟩,Z4764⟩,⟨⟨(R (R Z1514 u85 85) u89 89),Z5812,(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,⟨(R u112 Z2377 112),(R (R (R (R Z6947 u21 21) u70 70) u82 82) u85 85),(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3184,(R (R Z7668 u21 21) u85 85),Z3184,Z3184⟩,Z5086⟩⟩,⟨⟨⟨(R u75 Z544 75),Z5323,(R u75 Z544 75),(R u75 Z544 75)⟩,⟨Z1818,Z6146,Z1818,Z1818⟩,⟨Z2673,Z7143,Z2673,Z2673⟩,⟨Z3561,Z7826,Z3561,Z3561⟩⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z5486,(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨(R Z2028 u119 119),Z6575,(R Z2028 u119 119),(R Z2028 u119 119)⟩,⟨(R u49 Z2895 49),Z7462,(R u49 Z2895 49),(R u49 Z2895 49)⟩,Z3821⟩,⟨⟨(R u96 Z1235 96),Z5708,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u48 Z2248 48),(R (R Z6807 u68 68) u89 89),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3054,(R Z7580 u89 89),Z3054,Z3054⟩,Z4860⟩,⟨⟨(R u96 Z1559 96),Z5848,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u112 Z2429 112),(R (R (R Z6981 u21 21) u70 70) u85 85),(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨(R Z3261 u119 119),(R (R Z7694 u89 89) u98 98),(R Z3261 u119 119),(R Z3261 u119 119)⟩,Z5148⟩⟩⟩,⟨⟨⟨⟨Z263,Z5198,Z263,Z263⟩,⟨(R u96 Z1606 96),Z5922,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u112 Z2479 112),(R Z7022 u70 70),(R u112 Z2479 112),(R u112 Z2479 112)⟩,⟨Z3351,(R Z7725 u89 89),Z3351,Z3351⟩⟩,⟨⟨Z628,Z5380,Z628,Z628⟩,⟨Z1905,(R Z6376 u82 82),Z1905,Z1905⟩,⟨Z2742,(R Z7408 u82 82),Z2742,Z2742⟩,Z3645⟩,⟨⟨Z999,Z5557,Z999,Z999⟩,⟨(R u9 Z2087 9),Z6668,(R u9 Z2087 9),(R u9 Z2087 9)⟩,⟨Z2952,(R Z7500 u82 82),Z2952,Z2952⟩,Z3860⟩,⟨⟨Z1395,Z5759,Z1395,Z1395⟩,⟨Z2315,(R (R Z6836 u68 68) u89 89),Z2315,Z2315⟩,⟨Z3117,(R (R (R Z7636 u21 21) u85 85) u89 89),Z3117,Z3117⟩,Z4957⟩⟩,⟨⟨⟨(R (R Z349 u67 67) u69 69),Z5266,(R (R Z349 u67 67) u69 69),(R (R Z349 u67 67) u69 69)⟩,⟨(R u96 Z1650 96),(R Z6020 u68 68),(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u113 (R (R Z2521 u81 81) u97 97) 113),(R Z7093 u82 82),(R u113 (R (R Z2521 u81 81) u97 97) 113),(R u113 (R (R Z2521 u81 81) u97 97) 113)⟩,⟨Z3433,(R Z7766 u98 98),Z3433,Z3433⟩⟩,⟨⟨(R Z692 u10 10),Z5406,(R Z692 u10 10),(R Z692 u10 10)⟩,⟨Z1953,(R (R Z6460 u21 21) u85 85),Z1953,Z1953⟩,⟨Z2780,(R (R Z7426 u21 21) u85 85),Z2780,Z2780⟩,Z3710⟩,⟨⟨Z1114,Z5585,Z1114,Z1114⟩,⟨Z2144,(R Z6735 u68 68),Z2144,Z2144⟩,⟨Z2996,(R (R Z7524 u82 82) u98 98),Z2996,Z2996⟩,Z3879⟩,⟨⟨(R u96 Z1445 96),Z5785,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2342,(R Z6867 u68 68),Z2342,Z2342⟩,⟨Z3156,(R (R Z7654 u21 21) u85 85),Z3156,Z3156⟩,Z5062⟩⟩,⟨⟨⟨(R u9 (R u1 Z424 1) 9),Z5296,(R u9 (R u1 Z424 1) 9),(R u9 (R u1 Z424 1) 9)⟩,⟨(R (R Z1786 u33 33) u51 51),(R Z6072 u70 70),(R (R Z1786 u33 33) u51 51),(R (R Z1786 u33 33) u51 51)⟩,⟨Z2648,(R (R Z7117 u21 21) u85 85),Z2648,Z2648⟩,⟨Z3498,Z7803,Z3498,Z3498⟩⟩,⟨⟨Z774,Z5459,Z774,Z774⟩,⟨(R u55 Z1996 55),(R Z6534 u98 98),(R u55 Z1996 55),(R u55 Z1996 55)⟩,⟨(R u55 (R Z2810 u51 51) 55),(R Z7446 u98 98),(R u55 (R Z2810 u51 51) 55),(R u55 (R Z2810 u51 51) 55)⟩,Z3769⟩,⟨⟨(R (R Z1198 u85 85) u119 119),Z5681,(R (R Z1198 u85 85) u119 119),(R (R Z1198 u85 85) u119 119)⟩,⟨(R u75 Z2219 75),(R Z6785 u68 68),(R u75 Z2219 75),(R u75 Z2219 75)⟩,⟨Z3032,(R Z7560 u82 82),Z3032,Z3032⟩,Z4789⟩,⟨⟨(R u32 Z1530 32),Z5819,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u112 Z2389 112),(R (R Z6960 u70 70) u89 89),(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3208,(R (R Z7673 u21 21) u85 85),Z3208,Z3208⟩,Z5105⟩⟩,⟨⟨⟨(R u75 (R (R Z559 u67 67) u73 73) 75),Z5333,(R u75 (R (R Z559 u67 67) u73 73) 75),(R u75 (R (R Z559 u67 67) u73 73) 75)⟩,⟨Z1834,(R Z6294 u82 82),Z1834,Z1834⟩,⟨Z2677,Z7155,Z2677,Z2677⟩,⟨Z3579,Z7835,Z3579,Z3579⟩⟩,⟨⟨Z941,Z5505,Z941,Z941⟩,⟨(R u48 Z2039 48),Z6584,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R u49 Z2904 49),Z7471,(R u49 Z2904 49),(R u49 Z2904 49)⟩,Z3827⟩,⟨⟨(R u96 Z1244 96),Z5715,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u48 Z2255 48),(R (R (R (R Z6818 u21 21) u68 68) u85 85) u89 89),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3080,(R Z7586 u89 89),Z3080,Z3080⟩,Z4874⟩,⟨⟨(R u32 Z1574 32),Z5857,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u112 Z2433 112),(R (R Z6992 u70 70) u98 98),(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨(R u48 (R u32 Z3280 32) 48),(R Z7699 u89 89),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩,Z5166⟩⟩⟩,⟨⟨⟨⟨(R (R Z272 u2 2) u5 5),Z5204,(R (R Z272 u2 2) u5 5),(R (R Z272 u2 2) u5 5)⟩,⟨(R u32 Z1629 32),(R Z5957 u68 68),(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u112 Z2483 112),(R Z7029 u70 70),(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3372,(R Z7733 u98 98),Z3372,Z3372⟩⟩,⟨⟨(R u9 Z637 9),Z5390,(R u9 Z637 9),(R u9 Z637 9)⟩,⟨(R (R Z1920 u69 69) u97 97),(R Z6400 u82 82),(R (R Z1920 u69 69) u97 97),(R (R Z1920 u69 69) u97 97)⟩,⟨Z2749,(R Z7412 u89 89),Z2749,Z2749⟩,Z3656⟩,⟨⟨Z1014,Z5564,Z1014,Z1014⟩,⟨(R u9 Z2099 9),Z6688,(R u9 Z2099 9),(R u9 Z2099 9)⟩,⟨Z2965,(R (R (R Z7504 u21 21) u82 82) u85 85),Z2965,Z2965⟩,Z3864⟩,⟨⟨(R Z1408 u89 89),Z5767,(R Z1408 u89 89),(R Z1408 u89 89)⟩,⟨Z2330,(R (R Z6843 u68 68) u98 98),Z2330,Z2330⟩,⟨Z3130,(R (R (R Z7641 u21 21) u85 85) u89 89),Z3130,Z3130⟩,Z5002⟩⟩,⟨⟨⟨Z354,Z5272,Z354,Z354⟩,⟨(R u96 Z1654 96),(R Z6030 u70 70),(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R (R Z2574 u82 82) u98 98),(R Z7097 u98 98),(R (R Z2574 u82 82) u98 98),(R (R Z2574 u82 82) u98 98)⟩,⟨Z3452,Z7771,Z3452,Z3452⟩⟩,⟨⟨(R u74 Z703 74),Z5414,(R u74 Z703 74),(R u74 Z703 74)⟩,⟨(R (R Z1973 u70 70) u98 98),(R (R Z6472 u21 21) u85 85),(R (R Z1973 u70 70) u98 98),(R (R Z1973 u70 70) u98 98)⟩,⟨Z2784,(R (R Z7431 u21 21) u85 85),Z2784,Z2784⟩,Z3716⟩,⟨⟨(R (R (R Z1144 u70 70) u82 82) u85 85),Z5614,(R (R (R Z1144 u70 70) u82 82) u85 85),(R (R (R Z1144 u70 70) u82 82) u85 85)⟩,⟨(R u74 Z2166 74),(R Z6739 u68 68),(R u74 Z2166 74),(R u74 Z2166 74)⟩,⟨Z3000,(R Z7539 u82 82),Z3000,Z3000⟩,Z3883⟩,⟨⟨(R u96 Z1457 96),Z5792,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u48 Z2350 48),(R (R Z6932 u70 70) u82 82),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3164,(R (R Z7659 u21 21) u85 85),Z3164,Z3164⟩,Z5068⟩⟩,⟨⟨⟨(R u74 Z498 74),Z5302,(R u74 Z498 74),(R u74 Z498 74)⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),(R Z6084 u70 70),(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨(R (R Z2652 u50 50) u51 51),(R Z7121 u89 89),(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,⟨Z3506,Z7809,Z3506,Z3506⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5464,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z2010,(R Z6546 u98 98),Z2010,Z2010⟩,⟨(R u55 Z2843 55),(R Z7452 u98 98),(R u55 Z2843 55),(R u55 Z2843 55)⟩,Z3793⟩,⟨⟨(R u32 Z1206 32),Z5691,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨Z2229,(R Z6790 u68 68),Z2229,Z2229⟩,⟨Z3045,(R (R Z7570 u21 21) u85 85),Z3045,Z3045⟩,Z4803⟩,⟨⟨(R u32 Z1534 32),Z5827,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u48 Z2404 48),(R (R (R (R Z6971 u21 21) u70 70) u85 85) u89 89),(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3224,(R (R Z7681 u21 21) u85 85),Z3224,Z3224⟩,Z5113⟩⟩,⟨⟨⟨(R u75 (R (R Z564 u67 67) u73 73) 75),Z5338,(R u75 (R (R Z564 u67 67) u73 73) 75),(R u75 (R (R Z564 u67 67) u73 73) 75)⟩,⟨Z1852,(R Z6310 u98 98),Z1852,Z1852⟩,⟨Z2681,Z7170,Z2681,Z2681⟩,⟨Z3617,Z7852,Z3617,Z3617⟩⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z5525,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨(R u48 Z2050 48),Z6608,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R u49 Z2911 49),Z7476,(R u49 Z2911 49),(R u49 Z2911 49)⟩,Z3831⟩,⟨⟨(R u9 Z1264 9),Z5733,(R u9 Z1264 9),(R u9 Z1264 9)⟩,⟨(R u112 Z2269 112),(R (R (R Z6822 u21 21) u68 68) u85 85),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3099,(R Z7596 u98 98),Z3099,Z3099⟩,Z4899⟩,⟨⟨(R u32 Z1578 32),Z5862,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u48 Z2456 48),(R Z7001 u70 70),(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨(R u112 (R u96 Z3306 96) 112),(R Z7709 u89 89),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩,Z5174⟩⟩⟩⟩,⟨⟨⟨⟨⟨Z160,Z5184,Z160,Z160⟩,⟨(R u96 Z1599 96),Z5868,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u112 Z2472 112),(R Z7010 u70 70),(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3328,(R Z7715 u89 89),Z3328,Z3328⟩⟩,⟨⟨(R u75 (R u74 Z595 74) 75),Z5360,(R u75 (R u74 Z595 74) 75),(R u75 (R u74 Z595 74) 75)⟩,⟨Z1871,Z6326,Z1871,Z1871⟩,⟨(R u55 (R u49 Z2693 49) 55),(R (R Z7400 u82 82) u89 89),(R u55 (R u49 Z2693 49) 55),(R u55 (R u49 Z2693 49) 55)⟩,Z3633⟩,⟨⟨Z980,Z5534,Z980,Z980⟩,⟨(R u112 Z2067 112),Z6632,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R u113 Z2930 113),Z7486,(R u113 Z2930 113),(R u113 Z2930 113)⟩,Z3849⟩,⟨⟨(R Z1330 u10 10),Z5745,(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨(R u112 Z2280 112),(R (R (R Z6828 u21 21) u68 68) u85 85),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3106,Z7616,Z3106,Z3106⟩,Z4917⟩⟩,⟨⟨⟨Z320,Z5230,Z320,Z320⟩,⟨(R u32 Z1642 32),(R Z5994 u68 68),(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51),(R Z7071 u89 89),(R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51),(R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51)⟩,⟨Z3388,(R Z7746 u98 98),Z3388,Z3388⟩⟩,⟨⟨(R (R Z665 u69 69) u73 73),Z5396,(R (R Z665 u69 69) u73 73),(R (R Z665 u69 69) u73 73)⟩,⟨Z1930,Z6440,Z1930,Z1930⟩,⟨(R Z2757 u50 50),Z7418,(R Z2757 u50 50),(R Z2757 u50 50)⟩,Z3665⟩,⟨⟨(R (R Z1038 u68 68) u82 82),Z5573,(R (R Z1038 u68 68) u82 82),(R (R Z1038 u68 68) u82 82)⟩,⟨Z2115,(R (R Z6713 u68 68) u70 70),Z2115,Z2115⟩,⟨Z2985,(R (R (R Z7510 u21 21) u82 82) u85 85),Z2985,Z2985⟩,Z3871⟩,⟨⟨(R u32 Z1425 32),Z5773,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2335,(R Z6857 u68 68),Z2335,Z2335⟩,⟨Z3139,(R (R (R Z7646 u21 21) u85 85) u98 98),Z3139,Z3139⟩,Z5020⟩⟩,⟨⟨⟨Z377,Z5286,Z377,Z377⟩,⟨Z1723,(R (R (R Z6054 u21 21) u70 70) u85 85),Z1723,Z1723⟩,⟨(R u113 Z2616 113),(R (R (R Z7108 u21 21) u85 85) u98 98),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3465,Z7779,Z3465,Z3465⟩⟩,⟨⟨(R Z746 u11 11),Z5432,(R Z746 u11 11),(R Z746 u11 11)⟩,⟨(R u55 Z1980 55),(R (R Z6496 u89 89) u98 98),(R u55 Z1980 55),(R u55 Z1980 55)⟩,⟨(R u55 Z2791 55),(R Z7437 u89 89),(R u55 Z2791 55),(R u55 Z2791 55)⟩,Z3760⟩,⟨⟨(R u55 Z1155 55),Z5652,(R u55 Z1155 55),(R u55 Z1155 55)⟩,⟨(R u74 Z2181 74),(R Z6746 u68 68),(R u74 Z2181 74),(R u74 Z2181 74)⟩,⟨Z3018,(R Z7545 u82 82),Z3018,Z3018⟩,Z4758⟩,⟨⟨Z1502,Z5807,Z1502,Z1502⟩,⟨(R u48 Z2364 48),(R Z6939 u70 70),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3179,(R (R Z7665 u21 21) u85 85),Z3179,Z3179⟩,Z5080⟩⟩,⟨⟨⟨(R u74 Z504 74),Z5308,(R u74 Z504 74),(R u74 Z504 74)⟩,⟨(R (R Z1814 u67 67) u97 97),(R (R Z6124 u21 21) u85 85),(R (R Z1814 u67 67) u97 97),(R (R Z1814 u67 67) u97 97)⟩,⟨Z2669,(R Z7129 u98 98),Z2669,Z2669⟩,⟨Z3555,Z7817,Z3555,Z3555⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5479,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R Z2024 u119 119),(R Z6568 u98 98),(R Z2024 u119 119),(R Z2024 u119 119)⟩,⟨(R Z2891 u119 119),Z7458,(R Z2891 u119 119),(R Z2891 u119 119)⟩,Z3813⟩,⟨⟨(R u32 Z1221 32),Z5704,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2236,(R (R Z6798 u68 68) u82 82),Z2236,Z2236⟩,⟨Z3050,(R (R Z7577 u21 21) u85 85),Z3050,Z3050⟩,Z4848⟩,⟨⟨(R u96 Z1549 96),Z5836,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u48 Z2410 48),(R (R (R Z6976 u21 21) u70 70) u85 85),(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3250,(R (R Z7690 u89 89) u98 98),Z3250,Z3250⟩,Z5143⟩⟩⟩,⟨⟨⟨⟨(R (R Z165 u2 2) u3 3),Z5189,(R (R Z165 u2 2) u3 3),(R (R Z165 u2 2) u3 3)⟩,⟨(R u96 Z1603 96),Z5872,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u112 Z2476 112),(R Z7017 u70 70),(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3337,(R Z7721 u89 89),Z3337,Z3337⟩⟩,⟨⟨Z622,Z5374,Z622,Z622⟩,⟨(R (R Z1896 u5 5) u33 33),(R (R Z6362 u82 82) u98 98),(R (R Z1896 u5 5) u33 33),(R (R Z1896 u5 5) u33 33)⟩,⟨(R u113 Z2724 113),(R Z7404 u82 82),(R u113 Z2724 113),(R u113 Z2724 113)⟩,Z3641⟩,⟨⟨Z989,Z5548,Z989,Z989⟩,⟨(R u112 Z2074 112),Z6652,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z2946,(R Z7493 u82 82),Z2946,Z2946⟩,Z3856⟩,⟨⟨Z1375,Z5749,Z1375,Z1375⟩,⟨Z2295,(R (R Z6832 u68 68) u89 89),Z2295,Z2295⟩,⟨Z3111,(R (R (R (R Z7633 u21 21) u85 85) u89 89) u98 98),Z3111,Z3111⟩,Z4948⟩⟩,⟨⟨⟨Z346,Z5253,Z346,Z346⟩,⟨(R u96 Z1647 96),(R Z6006 u68 68),(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u113 Z2511 113),(R Z7088 u82 82),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3397,(R Z7754 u98 98),Z3397,Z3397⟩⟩,⟨⟨(R (R Z670 u69 69) u73 73),Z5402,(R (R Z670 u69 69) u73 73),(R (R Z670 u69 69) u73 73)⟩,⟨Z1941,(R (R (R Z6452 u21 21) u85 85) u89 89),Z1941,Z1941⟩,⟨Z2775,(R (R (R Z7423 u21 21) u85 85) u89 89),Z2775,Z2775⟩,Z3677⟩,⟨⟨Z1095,Z5581,Z1095,Z1095⟩,⟨(R (R Z2134 u73 73) u97 97),(R (R (R Z6721 u68 68) u70 70) u98 98),(R (R Z2134 u73 73) u97 97),(R (R Z2134 u73 73) u97 97)⟩,⟨Z2993,(R (R Z7520 u82 82) u89 89),Z2993,Z2993⟩,Z3876⟩,⟨⟨(R u32 Z1432 32),Z5779,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2339,(R Z6863 u68 68),Z2339,Z2339⟩,⟨Z3153,(R (R (R Z7651 u21 21) u85 85) u98 98),Z3153,Z3153⟩,Z5056⟩⟩,⟨⟨⟨(R Z404 u68 68),Z5292,(R Z404 u68 68),(R Z404 u68 68)⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R Z6062 u70 70) u98 98),(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,⟨Z2645,(R (R Z7112 u21 21) u85 85),Z2645,Z2645⟩,⟨Z3493,Z7795,Z3493,Z3493⟩⟩,⟨⟨(R u75 Z762 75),Z5455,(R u75 Z762 75),(R u75 Z762 75)⟩,⟨(R u55 Z1991 55),(R Z6524 u89 89),(R u55 Z1991 55),(R u55 Z1991 55)⟩,⟨(R u55 Z2802 55),(R Z7443 u89 89),(R u55 Z2802 55),(R u55 Z2802 55)⟩,Z3764⟩,⟨⟨(R Z1195 u85 85),Z5671,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R Z2211 u11 11),(R (R (R Z6781 u21 21) u68 68) u85 85),(R Z2211 u11 11),(R Z2211 u11 11)⟩,⟨(R Z3025 u51 51),(R Z7550 u82 82),(R Z3025 u51 51),(R Z3025 u51 51)⟩,Z4768⟩,⟨⟨(R Z1515 u89 89),Z5813,(R Z1515 u89 89),(R Z1515 u89 89)⟩,⟨(R u112 Z2378 112),(R (R Z6950 u70 70) u82 82),(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3189,(R (R Z7670 u21 21) u85 85),Z3189,Z3189⟩,Z5087⟩⟩,⟨⟨⟨(R u75 Z545 75),Z5328,(R u75 Z545 75),(R u75 Z545 75)⟩,⟨Z1821,Z6150,Z1821,Z1821⟩,⟨Z2674,Z7146,Z2674,Z2674⟩,⟨Z3569,Z7830,Z3569,Z3569⟩⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z5490,(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨Z2030,Z6576,Z2030,Z2030⟩,⟨(R u49 Z2898 49),Z7465,(R u49 Z2898 49),(R u49 Z2898 49)⟩,Z3822⟩,⟨⟨(R u96 Z1238 96),Z5712,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u48 Z2249 48),(R (R Z6808 u68 68) u98 98),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3075,(R Z7581 u89 89),Z3075,Z3075⟩,Z4861⟩,⟨⟨(R u96 Z1560 96),Z5849,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u112 Z2430 112),(R (R Z6983 u70 70) u89 89),(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨(R Z3262 u119 119),(R (R Z7695 u89 89) u98 98),(R Z3262 u119 119),(R Z3262 u119 119)⟩,Z5153⟩⟩⟩,⟨⟨⟨⟨Z267,Z5200,Z267,Z267⟩,⟨(R u96 Z1607 96),Z5942,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u112 Z2480 112),(R Z7024 u70 70),(R u112 Z2480 112),(R u112 Z2480 112)⟩,⟨Z3352,(R Z7730 u89 89),Z3352,Z3352⟩⟩,⟨⟨(R u9 Z630 9),Z5381,(R u9 Z630 9),(R u9 Z630 9)⟩,⟨Z1911,(R Z6380 u82 82),Z1911,Z1911⟩,⟨Z2743,(R Z7409 u82 82),Z2743,Z2743⟩,Z3647⟩,⟨⟨Z1002,Z5560,Z1002,Z1002⟩,⟨(R u9 Z2090 9),Z6672,(R u9 Z2090 9),(R u9 Z2090 9)⟩,⟨Z2958,(R (R (R (R Z7501 u21 21) u82 82) u85 85) u89 89),Z2958,Z2958⟩,Z3861⟩,⟨⟨(R u75 Z1403 75),Z5764,(R u75 Z1403 75),(R u75 Z1403 75)⟩,⟨Z2326,(R (R Z6837 u68 68) u89 89),Z2326,Z2326⟩,⟨Z3121,(R (R (R Z7637 u21 21) u85 85) u89 89),Z3121,Z3121⟩,Z4969⟩⟩,⟨⟨⟨(R Z350 u69 69),Z5267,(R Z350 u69 69),(R Z350 u69 69)⟩,⟨(R u96 Z1651 96),(R Z6022 u68 68),(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u113 Z2549 113),(R Z7094 u82 82),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3434,(R Z7767 u98 98),Z3434,Z3434⟩⟩,⟨⟨(R Z694 u10 10),Z5407,(R Z694 u10 10),(R Z694 u10 10)⟩,⟨Z1958,(R (R Z6464 u21 21) u85 85),Z1958,Z1958⟩,⟨Z2781,(R (R Z7427 u21 21) u85 85),Z2781,Z2781⟩,Z3712⟩,⟨⟨(R Z1119 u21 21),Z5586,(R Z1119 u21 21),(R Z1119 u21 21)⟩,⟨Z2150,(R (R (R Z6736 u21 21) u68 68) u85 85),Z2150,Z2150⟩,⟨Z2997,(R Z7531 u82 82),Z2997,Z2997⟩,Z3880⟩,⟨⟨(R u96 Z1446 96),Z5786,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2343,(R Z6868 u68 68),Z2343,Z2343⟩,⟨Z3157,(R (R Z7655 u21 21) u85 85),Z3157,Z3157⟩,Z5063⟩⟩,⟨⟨⟨(R u9 (R u1 Z426 1) 9),Z5298,(R u9 (R u1 Z426 1) 9),(R u9 (R u1 Z426 1) 9)⟩,⟨(R (R Z1787 u3 3) u33 33),(R Z6074 u70 70),(R (R Z1787 u3 3) u33 33),(R (R Z1787 u3 3) u33 33)⟩,⟨(R (R Z2649 u50 50) u51 51),(R (R Z7118 u89 89) u98 98),(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩,⟨Z3500,Z7805,Z3500,Z3500⟩⟩,⟨⟨Z777,Z5460,Z777,Z777⟩,⟨(R u55 Z1997 55),(R Z6536 u98 98),(R u55 Z1997 55),(R u55 Z1997 55)⟩,⟨(R u55 (R Z2813 u51 51) 55),(R Z7447 u98 98),(R u55 (R Z2813 u51 51) 55),(R u55 (R Z2813 u51 51) 55)⟩,Z3771⟩,⟨⟨(R Z1199 u119 119),Z5685,(R Z1199 u119 119),(R Z1199 u119 119)⟩,⟨(R u75 Z2224 75),(R Z6786 u68 68),(R u75 Z2224 75),(R u75 Z2224 75)⟩,⟨Z3033,(R (R (R Z7567 u21 21) u85 85) u89 89),Z3033,Z3033⟩,Z4791⟩,⟨⟨(R u32 Z1531 32),Z5824,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2401,(R Z6964 u70 70),Z2401,Z2401⟩,⟨Z3210,(R (R Z7675 u21 21) u85 85),Z3210,Z3210⟩,Z5107⟩⟩,⟨⟨⟨(R u75 (R (R Z560 u67 67) u73 73) 75),Z5334,(R u75 (R (R Z560 u67 67) u73 73) 75),(R u75 (R (R Z560 u67 67) u73 73) 75)⟩,⟨Z1839,(R (R Z6302 u21 21) u85 85),Z1839,Z1839⟩,⟨Z2678,Z7157,Z2678,Z2678⟩,⟨Z3613,Z7836,Z3613,Z3613⟩⟩,⟨⟨(R (R Z957 u3 3) u17 17),Z5506,(R (R Z957 u3 3) u17 17),(R (R Z957 u3 3) u17 17)⟩,⟨(R u48 Z2041 48),Z6596,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R u49 Z2907 49),Z7472,(R u49 Z2907 49),(R u49 Z2907 49)⟩,Z3828⟩,⟨⟨(R u96 Z1245 96),Z5720,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u48 Z2259 48),(R (R (R (R Z6819 u21 21) u68 68) u85 85) u98 98),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3081,(R Z7590 u98 98),Z3081,Z3081⟩,Z4881⟩,⟨⟨(R u32 Z1575 32),Z5858,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u112 Z2435 112),(R (R Z6993 u70 70) u98 98),(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨(R u48 (R u32 Z3283 32) 48),(R Z7705 u89 89),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩,Z5168⟩⟩⟩,⟨⟨⟨⟨Z300,Z5206,Z300,Z300⟩,⟨(R u32 Z1635 32),(R Z5959 u68 68),(R u32 Z1635 32),(R u32 Z1635 32)⟩,⟨(R u112 Z2484 112),(R Z7030 u70 70),(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3375,(R Z7736 u98 98),Z3375,Z3375⟩⟩,⟨⟨Z647,Z5391,Z647,Z647⟩,⟨(R (R Z1922 u69 69) u97 97),(R (R Z6402 u21 21) u85 85),(R (R Z1922 u69 69) u97 97),(R (R Z1922 u69 69) u97 97)⟩,⟨Z2750,(R Z7413 u98 98),Z2750,Z2750⟩,Z3658⟩,⟨⟨Z1022,Z5565,Z1022,Z1022⟩,⟨(R u9 Z2102 9),Z6704,(R u9 Z2102 9),(R u9 Z2102 9)⟩,⟨(R Z2968 u50 50),(R (R (R Z7505 u21 21) u82 82) u85 85),(R Z2968 u50 50),(R Z2968 u50 50)⟩,Z3866⟩,⟨⟨(R u32 Z1418 32),Z5768,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨Z2331,(R (R Z6845 u68 68) u98 98),Z2331,Z2331⟩,⟨Z3131,(R (R (R Z7642 u21 21) u85 85) u89 89),Z3131,Z3131⟩,Z5007⟩⟩,⟨⟨⟨Z356,Z5273,Z356,Z356⟩,⟨(R u96 Z1655 96),(R Z6042 u70 70),(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u113 Z2603 113),Z7099,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3456,Z7773,Z3456,Z3456⟩⟩,⟨⟨(R u74 Z704 74),Z5416,(R u74 Z704 74),(R u74 Z704 74)⟩,⟨(R Z1974 u70 70),(R (R Z6476 u21 21) u85 85),(R Z1974 u70 70),(R Z1974 u70 70)⟩,⟨Z2785,(R (R Z7432 u21 21) u85 85),Z2785,Z2785⟩,Z3719⟩,⟨⟨(R (R Z1145 u70 70) u85 85),Z5621,(R (R Z1145 u70 70) u85 85),(R (R Z1145 u70 70) u85 85)⟩,⟨Z2168,(R Z6740 u68 68),Z2168,Z2168⟩,⟨Z3002,(R Z7540 u82 82),Z3002,Z3002⟩,Z3885⟩,⟨⟨(R u96 Z1458 96),Z5794,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u48 Z2359 48),(R Z6933 u70 70),(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3166,(R (R Z7660 u21 21) u85 85),Z3166,Z3166⟩,Z5069⟩⟩,⟨⟨⟨(R u74 (R u66 Z500 66) 74),Z5303,(R u74 (R u66 Z500 66) 74),(R u74 (R u66 Z500 66) 74)⟩,⟨Z1796,(R Z6092 u70 70),Z1796,Z1796⟩,⟨Z2659,(R Z7122 u89 89),Z2659,Z2659⟩,⟨Z3515,Z7810,Z3515,Z3515⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5473,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z2014,(R Z6548 u98 98),Z2014,Z2014⟩,⟨(R u55 Z2844 55),Z7453,(R u55 Z2844 55),(R u55 Z2844 55)⟩,Z3794⟩,⟨⟨(R u32 Z1210 32),Z5692,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R u75 Z2230 75),(R Z6791 u68 68),(R u75 Z2230 75),(R u75 Z2230 75)⟩,⟨Z3046,(R (R Z7571 u21 21) u85 85),Z3046,Z3046⟩,Z4816⟩,⟨⟨(R u32 Z1535 32),Z5828,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u48 Z2406 48),(R (R (R (R Z6972 u21 21) u70 70) u85 85) u98 98),(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨(R u55 Z3228 55),(R (R Z7686 u21 21) u85 85),(R u55 Z3228 55),(R u55 Z3228 55)⟩,Z5130⟩⟩,⟨⟨⟨Z565,Z5339,Z565,Z565⟩,⟨(R Z1865 u98 98),(R Z6312 u98 98),(R Z1865 u98 98),(R Z1865 u98 98)⟩,⟨(R u55 (R u49 Z2682 49) 55),Z7171,(R u55 (R u49 Z2682 49) 55),(R u55 (R u49 Z2682 49) 55)⟩,Z3618⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z5526,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨(R u112 Z2058 112),Z6612,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R u49 Z2913 49),Z7477,(R u49 Z2913 49),(R u49 Z2913 49)⟩,Z3832⟩,⟨⟨(R u9 Z1270 9),Z5734,(R u9 Z1270 9),(R u9 Z1270 9)⟩,⟨(R u112 Z2273 112),(R (R (R Z6823 u21 21) u68 68) u85 85),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3101,Z7610,Z3101,Z3101⟩,Z4900⟩,⟨⟨(R u32 Z1579 32),Z5863,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u48 Z2457 48),(R Z7002 u70 70),(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨(R u112 (R u96 Z3309 96) 112),(R Z7710 u89 89),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩,Z5177⟩⟩⟩⟩,⟨⟨⟨⟨⟨Z161,Z5185,Z161,Z161⟩,⟨(R u96 Z1600 96),Z5869,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u112 Z2473 112),(R Z7014 u70 70),(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3331,(R Z7716 u89 89),Z3331,Z3331⟩⟩,⟨⟨Z618,Z5361,Z618,Z618⟩,⟨Z1874,Z6332,Z1874,Z1874⟩,⟨(R u49 Z2698 49),(R (R Z7401 u82 82) u98 98),(R u49 Z2698 49),(R u49 Z2698 49)⟩,Z3635⟩,⟨⟨(R (R Z985 u67 67) u81 81),Z5537,(R (R Z985 u67 67) u81 81),(R (R Z985 u67 67) u81 81)⟩,⟨(R u112 Z2070 112),Z6636,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R u113 Z2933 113),Z7487,(R u113 Z2933 113),(R u113 Z2933 113)⟩,Z3852⟩,⟨⟨(R u74 Z1352 74),Z5746,(R u74 Z1352 74),(R u74 Z1352 74)⟩,⟨(R u112 Z2285 112),(R (R (R Z6829 u68 68) u89 89) u98 98),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3107,Z7630,Z3107,Z3107⟩,Z4927⟩⟩,⟨⟨⟨(R (R Z323 u3 3) u5 5),Z5242,(R (R Z323 u3 3) u5 5),(R (R Z323 u3 3) u5 5)⟩,⟨(R u96 Z1643 96),(R Z5996 u68 68),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u113 Z2506 113),(R Z7082 u82 82),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3390,(R Z7747 u98 98),Z3390,Z3390⟩⟩,⟨⟨(R (R Z666 u69 69) u73 73),Z5397,(R (R Z666 u69 69) u73 73),(R (R Z666 u69 69) u73 73)⟩,⟨Z1931,Z6444,Z1931,Z1931⟩,⟨(R Z2759 u50 50),Z7420,(R Z2759 u50 50),(R Z2759 u50 50)⟩,Z3668⟩,⟨⟨(R (R Z1039 u68 68) u82 82),Z5574,(R (R Z1039 u68 68) u82 82),(R (R Z1039 u68 68) u82 82)⟩,⟨Z2121,(R (R Z6716 u68 68) u70 70),Z2121,Z2121⟩,⟨Z2986,(R (R (R Z7511 u21 21) u82 82) u85 85),Z2986,Z2986⟩,Z3873⟩,⟨⟨(R u32 Z1426 32),Z5775,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2336,(R Z6858 u68 68),Z2336,Z2336⟩,⟨Z3145,(R (R (R Z7647 u21 21) u85 85) u98 98),Z3145,Z3145⟩,Z5047⟩⟩,⟨⟨⟨Z378,Z5287,Z378,Z378⟩,⟨(R (R Z1733 u33 33) u50 50),(R (R (R Z6056 u21 21) u70 70) u85 85),(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨(R u113 Z2617 113),(R (R Z7109 u21 21) u85 85),(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3488,Z7781,Z3488,Z3488⟩⟩,⟨⟨(R Z747 u11 11),Z5445,(R Z747 u11 11),(R Z747 u11 11)⟩,⟨Z1984,(R Z6508 u89 89),Z1984,Z1984⟩,⟨(R u55 Z2795 55),(R Z7438 u89 89),(R u55 Z2795 55),(R u55 Z2795 55)⟩,Z3761⟩,⟨⟨(R u55 Z1167 55),Z5658,(R u55 Z1167 55),(R u55 Z1167 55)⟩,⟨(R Z2183 u98 98),(R Z6747 u68 68),(R Z2183 u98 98),(R Z2183 u98 98)⟩,⟨(R Z3020 u51 51),(R Z7546 u82 82),(R Z3020 u51 51),(R Z3020 u51 51)⟩,Z4760⟩,⟨⟨Z1508,Z5809,Z1508,Z1508⟩,⟨(R u112 Z2375 112),(R Z6943 u70 70),(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3181,(R (R Z7666 u21 21) u85 85),Z3181,Z3181⟩,Z5081⟩⟩,⟨⟨⟨(R u74 (R u66 Z505 66) 74),Z5309,(R u74 (R u66 Z505 66) 74),(R u74 (R u66 Z505 66) 74)⟩,⟨(R (R Z1815 u67 67) u97 97),(R Z6130 u98 98),(R (R Z1815 u67 67) u97 97),(R (R Z1815 u67 67) u97 97)⟩,⟨Z2671,(R Z7130 u98 98),Z2671,Z2671⟩,⟨Z3559,Z7820,Z3559,Z3559⟩⟩,⟨⟨Z894,Z5480,Z894,Z894⟩,⟨Z2025,Z6572,Z2025,Z2025⟩,⟨Z2892,Z7459,Z2892,Z2892⟩,Z3816⟩,⟨⟨(R u96 Z1229 96),Z5706,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u48 Z2243 48),(R (R Z6799 u68 68) u82 82),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3051,(R (R Z7578 u89 89) u98 98),Z3051,Z3051⟩,Z4854⟩,⟨⟨(R u96 Z1556 96),Z5837,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u48 Z2411 48),(R (R (R Z6979 u21 21) u70 70) u85 85),(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3253,(R (R Z7691 u89 89) u98 98),Z3253,Z3253⟩,Z5146⟩⟩⟩,⟨⟨⟨⟨Z261,Z5192,Z261,Z261⟩,⟨(R u96 Z1604 96),(R Z5879 u70 70),(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u112 Z2477 112),(R Z7019 u70 70),(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨Z3339,(R Z7722 u89 89),Z3339,Z3339⟩⟩,⟨⟨(R u9 Z624 9),Z5376,(R u9 Z624 9),(R u9 Z624 9)⟩,⟨(R (R Z1897 u5 5) u33 33),(R (R Z6364 u82 82) u98 98),(R (R Z1897 u5 5) u33 33),(R (R Z1897 u5 5) u33 33)⟩,⟨(R (R Z2731 u85 85) u119 119),(R Z7405 u82 82),(R (R Z2731 u85 85) u119 119),(R (R Z2731 u85 85) u119 119)⟩,Z3642⟩,⟨⟨Z992,Z5549,Z992,Z992⟩,⟨Z2079,Z6656,Z2079,Z2079⟩,⟨Z2947,(R Z7494 u82 82),Z2947,Z2947⟩,Z3858⟩,⟨⟨(R Z1385 u11 11),Z5751,(R Z1385 u11 11),(R Z1385 u11 11)⟩,⟨Z2312,(R (R Z6833 u68 68) u89 89),Z2312,Z2312⟩,⟨Z3114,(R (R (R Z7634 u21 21) u85 85) u89 89),Z3114,Z3114⟩,Z4950⟩⟩,⟨⟨⟨(R (R Z347 u67 67) u69 69),Z5256,(R (R Z347 u67 67) u69 69),(R (R Z347 u67 67) u69 69)⟩,⟨(R u96 Z1648 96),(R Z6008 u68 68),(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u113 Z2512 113),(R Z7089 u82 82),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3399,(R Z7757 u98 98),Z3399,Z3399⟩⟩,⟨⟨Z671,Z5404,Z671,Z671⟩,⟨Z1943,(R (R (R Z6456 u21 21) u85 85) u98 98),Z1943,Z1943⟩,⟨Z2776,(R (R (R Z7424 u21 21) u85 85) u98 98),Z2776,Z2776⟩,Z3703⟩,⟨⟨Z1112,Z5582,Z1112,Z1112⟩,⟨(R (R Z2135 u73 73) u97 97),(R (R Z6724 u68 68) u70 70),(R (R Z2135 u73 73) u97 97),(R (R Z2135 u73 73) u97 97)⟩,⟨Z2994,(R (R Z7521 u82 82) u89 89),Z2994,Z2994⟩,Z3877⟩,⟨⟨(R u96 Z1440 96),Z5782,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2340,(R Z6864 u68 68),Z2340,Z2340⟩,⟨Z3154,(R (R Z7652 u21 21) u85 85),Z3154,Z3154⟩,Z5058⟩⟩,⟨⟨⟨(R (R Z405 u68 68) u70 70),Z5293,(R (R Z405 u68 68) u70 70),(R (R Z405 u68 68) u70 70)⟩,⟨Z1765,(R (R Z6064 u70 70) u98 98),Z1765,Z1765⟩,⟨Z2646,(R (R Z7115 u21 21) u85 85),Z2646,Z2646⟩,⟨Z3495,Z7796,Z3495,Z3495⟩⟩,⟨⟨(R u75 Z763 75),Z5457,(R u75 Z763 75),(R u75 Z763 75)⟩,⟨Z1992,(R Z6528 u89 89),Z1992,Z1992⟩,⟨(R u55 Z2807 55),(R Z7444 u98 98),(R u55 Z2807 55),(R u55 Z2807 55)⟩,Z3765⟩,⟨⟨(R (R Z1196 u85 85) u119 119),Z5679,(R (R Z1196 u85 85) u119 119),(R (R Z1196 u85 85) u119 119)⟩,⟨(R Z2214 u11 11),(R (R Z6783 u68 68) u98 98),(R Z2214 u11 11),(R Z2214 u11 11)⟩,⟨Z3030,(R Z7551 u82 82),Z3030,Z3030⟩,Z4774⟩,⟨⟨(R Z1516 u85 85),Z5814,(R Z1516 u85 85),(R Z1516 u85 85)⟩,⟨(R u112 Z2385 112),(R (R Z6952 u70 70) u82 82),(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3206,(R (R Z7671 u21 21) u85 85),Z3206,Z3206⟩,Z5091⟩⟩,⟨⟨⟨(R u75 Z548 75),Z5330,(R u75 Z548 75),(R u75 Z548 75)⟩,⟨Z1822,Z6160,Z1822,Z1822⟩,⟨Z2675,Z7150,Z2675,Z2675⟩,⟨Z3572,Z7831,Z3572,Z3572⟩⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z5499,(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨(R u48 Z2035 48),Z6578,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R u49 Z2901 49),Z7467,(R u49 Z2901 49),(R u49 Z2901 49)⟩,Z3823⟩,⟨⟨(R u96 Z1241 96),Z5713,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u48 Z2253 48),(R Z6811 u68 68),(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3077,(R Z7582 u89 89),Z3077,Z3077⟩,Z4863⟩,⟨⟨Z1572,Z5851,Z1572,Z1572⟩,⟨(R u112 Z2431 112),(R (R Z6989 u70 70) u89 89),(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3264,(R (R Z7696 u89 89) u98 98),Z3264,Z3264⟩,Z5160⟩⟩⟩,⟨⟨⟨⟨(R (R Z269 u2 2) u5 5),Z5202,(R (R Z269 u2 2) u5 5),(R (R Z269 u2 2) u5 5)⟩,⟨(R u96 Z1608 96),(R (R Z5954 u68 68) u70 70),(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u112 Z2481 112),(R Z7025 u70 70),(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3357,(R Z7731 u89 89),Z3357,Z3357⟩⟩,⟨⟨(R u9 Z631 9),Z5386,(R u9 Z631 9),(R u9 Z631 9)⟩,⟨(R Z1918 u97 97),(R Z6392 u82 82),(R Z1918 u97 97),(R Z1918 u97 97)⟩,⟨Z2744,(R Z7410 u82 82),Z2744,Z2744⟩,Z3649⟩,⟨⟨Z1003,Z5562,Z1003,Z1003⟩,⟨(R u9 Z2093 9),Z6680,(R u9 Z2093 9),(R u9 Z2093 9)⟩,⟨Z2959,(R (R (R (R Z7502 u21 21) u82 82) u85 85) u98 98),Z2959,Z2959⟩,Z3862⟩,⟨⟨Z1404,Z5765,Z1404,Z1404⟩,⟨Z2327,(R (R Z6838 u68 68) u89 89),Z2327,Z2327⟩,⟨Z3126,(R (R (R Z7638 u21 21) u85 85) u89 89),Z3126,Z3126⟩,Z4992⟩⟩,⟨⟨⟨(R (R Z352 u67 67) u69 69),Z5269,(R (R Z352 u67 67) u69 69),(R (R Z352 u67 67) u69 69)⟩,⟨(R u96 Z1652 96),(R Z6024 u68 68),(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u113 Z2550 113),(R (R Z7095 u21 21) u85 85),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3437,(R Z7768 u98 98),Z3437,Z3437⟩⟩,⟨⟨Z695,Z5408,Z695,Z695⟩,⟨(R Z1971 u98 98),(R (R Z6466 u21 21) u85 85),(R Z1971 u98 98),(R Z1971 u98 98)⟩,⟨Z2782,(R (R Z7428 u21 21) u85 85),Z2782,Z2782⟩,Z3713⟩,⟨⟨(R (R (R Z1142 u70 70) u82 82) u85 85),Z5597,(R (R (R Z1142 u70 70) u82 82) u85 85),(R (R (R Z1142 u70 70) u82 82) u85 85)⟩,⟨(R Z2159 u10 10),(R (R Z6737 u68 68) u89 89),(R Z2159 u10 10),(R Z2159 u10 10)⟩,⟨Z2998,(R Z7532 u82 82),Z2998,Z2998⟩,Z3881⟩,⟨⟨(R u96 Z1452 96),Z5787,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2344,(R Z6882 u68 68),Z2344,Z2344⟩,⟨Z3158,(R (R Z7657 u21 21) u85 85),Z3158,Z3158⟩,Z5066⟩⟩,⟨⟨⟨(R u74 (R u66 Z496 66) 74),Z5299,(R u74 (R u66 Z496 66) 74),(R u74 (R u66 Z496 66) 74)⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),(R Z6076 u70 70),(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨(R (R Z2650 u50 50) u51 51),(R Z7119 u89 89),(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩,⟨Z3501,Z7806,Z3501,Z3501⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5461,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z2004,(R Z6540 u98 98),Z2004,Z2004⟩,⟨Z2840,(R Z7448 u98 98),Z2840,Z2840⟩,Z3773⟩,⟨⟨(R (R Z1200 u85 85) u119 119),Z5686,(R (R Z1200 u85 85) u119 119),(R (R Z1200 u85 85) u119 119)⟩,⟨(R u75 Z2225 75),(R Z6787 u68 68),(R u75 Z2225 75),(R u75 Z2225 75)⟩,⟨Z3034,(R (R (R Z7568 u21 21) u85 85) u98 98),Z3034,Z3034⟩,Z4795⟩,⟨⟨(R u32 Z1532 32),Z5825,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u48 Z2402 48),(R Z6968 u70 70),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3211,(R (R Z7679 u21 21) u85 85),Z3211,Z3211⟩,Z5108⟩⟩,⟨⟨⟨(R u75 (R Z561 u73 73) 75),Z5336,(R u75 (R Z561 u73 73) 75),(R u75 (R Z561 u73 73) 75)⟩,⟨Z1843,(R (R Z6304 u21 21) u85 85),Z1843,Z1843⟩,⟨Z2679,Z7161,Z2679,Z2679⟩,⟨Z3615,Z7842,Z3615,Z3615⟩⟩,⟨⟨(R (R Z958 u17 17) u51 51),Z5508,(R (R Z958 u17 17) u51 51),(R (R Z958 u17 17) u51 51)⟩,⟨(R u48 Z2045 48),Z6600,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R u49 Z2908 49),Z7473,(R u49 Z2908 49),(R u49 Z2908 49)⟩,Z3829⟩,⟨⟨(R u9 Z1257 9),Z5728,(R u9 Z1257 9),(R u9 Z1257 9)⟩,⟨(R u48 Z2260 48),(R (R (R Z6820 u21 21) u68 68) u85 85),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3092,(R Z7594 u98 98),Z3092,Z3092⟩,Z4885⟩,⟨⟨(R u32 Z1576 32),Z5859,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u112 Z2436 112),(R (R Z6994 u70 70) u98 98),(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨(R u48 (R u32 Z3284 32) 48),(R Z7706 u89 89),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩,Z5170⟩⟩⟩,⟨⟨⟨⟨Z308,Z5211,Z308,Z308⟩,⟨(R u32 Z1636 32),(R Z5970 u68 68),(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u112 Z2485 112),(R Z7034 u70 70),(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3378,(R Z7739 u98 98),Z3378,Z3378⟩⟩,⟨⟨Z648,Z5393,Z648,Z648⟩,⟨(R (R Z1923 u69 69) u97 97),(R (R Z6404 u21 21) u85 85),(R (R Z1923 u69 69) u97 97),(R (R Z1923 u69 69) u97 97)⟩,⟨Z2754,Z7414,Z2754,Z2754⟩,Z3660⟩,⟨⟨Z1024,Z5569,Z1024,Z1024⟩,⟨(R Z2104 u33 33),Z6708,(R Z2104 u33 33),(R Z2104 u33 33)⟩,⟨(R Z2970 u50 50),(R (R (R Z7506 u21 21) u82 82) u85 85),(R Z2970 u50 50),(R Z2970 u50 50)⟩,Z3868⟩,⟨⟨(R u32 Z1419 32),Z5770,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2332,(R Z6848 u68 68),Z2332,Z2332⟩,⟨Z3132,(R (R (R Z7643 u21 21) u85 85) u98 98),Z3132,Z3132⟩,Z5014⟩⟩,⟨⟨⟨Z357,Z5275,Z357,Z357⟩,⟨(R u96 Z1656 96),(R (R Z6046 u70 70) u82 82),(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u113 Z2604 113),Z7104,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3460,Z7774,Z3460,Z3460⟩⟩,⟨⟨(R Z721 u70 70),Z5417,(R Z721 u70 70),(R Z721 u70 70)⟩,⟨(R (R Z1975 u70 70) u98 98),(R (R Z6484 u21 21) u85 85),(R (R Z1975 u70 70) u98 98),(R (R Z1975 u70 70) u98 98)⟩,⟨Z2786,(R (R Z7433 u21 21) u85 85),Z2786,Z2786⟩,Z3756⟩,⟨⟨(R (R (R Z1146 u70 70) u82 82) u85 85),Z5643,(R (R (R Z1146 u70 70) u82 82) u85 85),(R (R (R Z1146 u70 70) u82 82) u85 85)⟩,⟨(R u74 Z2169 74),(R Z6742 u68 68),(R u74 Z2169 74),(R u74 Z2169 74)⟩,⟨Z3005,(R Z7541 u82 82),Z3005,Z3005⟩,Z3886⟩,⟨⟨Z1466,Z5798,Z1466,Z1466⟩,⟨(R u48 Z2360 48),(R (R (R Z6934 u21 21) u70 70) u85 85),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3167,(R (R Z7661 u21 21) u85 85),Z3167,Z3167⟩,Z5072⟩⟩,⟨⟨⟨(R u74 Z501 74),Z5304,(R u74 Z501 74),(R u74 Z501 74)⟩,⟨Z1797,(R Z6094 u70 70),Z1797,Z1797⟩,⟨Z2662,(R Z7125 u89 89),Z2662,Z2662⟩,⟨Z3528,Z7811,Z3528,Z3528⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5476,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z2016,(R Z6552 u98 98),Z2016,Z2016⟩,⟨Z2866,Z7454,Z2866,Z2866⟩,Z3799⟩,⟨⟨(R u32 Z1215 32),Z5694,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u75 Z2231 75),(R Z6792 u68 68),(R u75 Z2231 75),(R u75 Z2231 75)⟩,⟨Z3047,(R (R Z7572 u21 21) u85 85),Z3047,Z3047⟩,Z4824⟩,⟨⟨(R u96 Z1546 96),Z5832,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u48 Z2407 48),(R (R (R Z6973 u21 21) u70 70) u85 85),(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨(R u55 Z3229 55),(R (R Z7687 u21 21) u85 85),(R u55 Z3229 55),(R u55 Z3229 55)⟩,Z5131⟩⟩,⟨⟨⟨(R (R Z588 u10 10) u11 11),Z5353,(R (R Z588 u10 10) u11 11),(R (R Z588 u10 10) u11 11)⟩,⟨(R (R Z1866 u68 68) u98 98),Z6314,(R (R Z1866 u68 68) u98 98),(R (R Z1866 u68 68) u98 98)⟩,⟨(R u49 Z2686 49),Z7172,(R u49 Z2686 49),(R u49 Z2686 49)⟩,Z3619⟩,⟨⟨Z967,Z5529,Z967,Z967⟩,⟨(R u112 Z2061 112),Z6620,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R u113 Z2921 113),Z7478,(R u113 Z2921 113),(R u113 Z2921 113)⟩,Z3842⟩,⟨⟨(R Z1276 u17 17),Z5739,(R Z1276 u17 17),(R Z1276 u17 17)⟩,⟨(R u112 Z2274 112),(R (R (R Z6824 u21 21) u68 68) u85 85),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3103,Z7611,Z3103,Z3103⟩,Z4903⟩,⟨⟨(R u32 Z1580 32),Z5864,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u48 Z2461 48),(R Z7004 u70 70),(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨(R u112 (R u96 Z3310 96) 112),(R Z7711 u89 89),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩,Z5179⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23773 ok23773)
