import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1_H3_R1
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
private def s34225 : Store4 := (node (node (node (node (node (node (lf 1138823) (lf 3424565) (lf 1138823) (lf 1138823)) (node (lf 1319069) (lf 7896161310237346398232) (lf 1319069) (lf 1319069)) (node (lf 5704884293) (lf 945844442769276954) (lf 5704884293) (lf 5704884293)) (node (lf 106390194915959185433296928) (lf 9224110709665224228886) (lf 106390194915959185433296928) (lf 106390194915959185433296928))) (node (node (lf 42334217707533) (lf 3211631) (lf 42334217707533) (lf 42334217707533)) (node (lf 1053937981860438154) (lf 9150341752166807830558) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 1062970472298815628) (lf 675614715459846152) (lf 1062970472298815628) (lf 1062970472298815628)) (node (lf 1941613) (lf 8707755005684329529380) (lf 1941613) (lf 1941613))) (node (node (lf 86321931657363) (lf 6862891436130552741904) (lf 86321931657363) (lf 86321931657363)) (node (lf 1515701) (lf 8043681228427855724584) (lf 1515701) (lf 1515701)) (node (lf 102762089264516544363790356) (lf 945832893065232396) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 16980582613) (lf 1126030756914511940) (lf 16980582613) (lf 16980582613))) (node (node (lf 102814874558611) (lf 7526983234382605828120) (lf 102814874558611) (lf 102814874558611)) (node (lf 16845856923) (lf 725157614727577612) (lf 16845856923) (lf 16845856923)) (node (lf 121510733439131) (lf 7305604288900155785236) (lf 121510733439131) (lf 121510733439131)) (lf 3285391))) (node (node (node (lf 565285) (lf 3293509) (lf 565285) (lf 565285)) (node (lf 1324087980348211239) (lf 9150296715071022415900) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 40136939708425) (lf 91270270189606) (lf 40136939708425) (lf 40136939708425)) (node (lf 1892547) (lf 7453223280784909303834) (lf 1892547) (lf 1892547))) (node (node (lf 43433863553039) (lf 3473785) (lf 43433863553039) (lf 43433863553039)) (node (lf 130303739125901) (lf 7379508364282998194206) (lf 130303739125901) (lf 130303739125901)) (node (lf 131405666967755) (lf 891787497708224520) (lf 131405666967755) (lf 131405666967755)) (node (lf 132507057823949) (lf 9224443983734231646244) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 30238650343447) (lf 8043492064049366286352) (lf 30238650343447) (lf 30238650343447)) (node (lf 12416639127) (lf 8043708253324154880046) (lf 12416639127) (lf 12416639127)) (node (lf 47834326425623) (lf 8707529813608332689422) (lf 47834326425623) (lf 47834326425623)) (lf 16711999671)) (node (node (lf 1286173) (lf 7822176175558769311768) (lf 1286173) (lf 1286173)) (node (lf 12685107357) (lf 725162012908371982) (lf 12685107357) (lf 12685107357)) (node (lf 9224362949183415074970) (lf 9224110708565712601108) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3162391))) (node (node (node (lf 4899282953) (lf 3539277) (lf 4899282953) (lf 4899282953)) (node (lf 57727112241189) (lf 6863008536317934354460) (lf 57727112241189) (lf 57727112241189)) (node (lf 50033081294923) (lf 130852689133636) (lf 50033081294923) (lf 50033081294923)) (node (lf 1892551) (lf 1044919782925172762) (lf 1892551) (lf 1892551))) (node (node (lf 7600842271574514024582) (lf 878294296514854936) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 105015105904807) (lf 7527172388865490616350) (lf 105015105904807) (lf 105015105904807)) (node (lf 8781587041621250719886) (lf 7305577262904345001996) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 201218144985166) (lf 8781596026274342125606) (lf 201218144985166) (lf 201218144985166))) (node (node (lf 7896026205551489900690) (lf 7600842263873569800208) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 3825541145) (lf 8043699252721969889338) (lf 3825541145) (lf 3825541145)) (node (lf 8191327264458147414166) (lf 8781388847497343172622) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 16711884985)) (node (node (lf 121506572181645) (lf 7895990173451506008088) (lf 121506572181645) (lf 121506572181645)) (node (lf 12819325103) (lf 738671711406555156) (lf 12819325103) (lf 12819325103)) (node (lf 14832853149) (lf 945837291111743508) (lf 14832853149) (lf 14832853149)) (lf 3375389))) (node (node (node (lf 9597722763) (lf 3318163) (lf 9597722763) (lf 9597722763)) (node (lf 1044928033423917192) (lf 8043708243428550230044) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 42336231399437) (lf 7305541231908302716936) (lf 42336231399437) (lf 42336231399437)) (node (lf 136904835670185) (lf 7453250307880231714852) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 10403094675) (lf 927848737299611694) (lf 10403094675) (lf 10403094675)) (node (lf 3288702993) (lf 9150566932148176764958) (lf 3288702993) (lf 3288702993)) (node (lf 16174948553) (lf 738667309266403340) (lf 16174948553) (lf 16174948553)) (node (lf 131407143362735) (lf 1071965570347876420) (lf 131407143362735) (lf 131407143362735))) (node (node (lf 7969714099905612644488) (lf 8855419019271705673744) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 67623924883483) (lf 137449759055994) (lf 67623924883483) (lf 67623924883483)) (node (lf 16711885001) (lf 5682272796012252938260) (lf 16711885001) (lf 16711885001)) (lf 14020102025499227422780)) (node (node (lf 86441664369572614550765582) (lf 7379535382582227583000) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 1056825) (lf 765700457405693974) (lf 1056825) (lf 1056825)) (node (lf 14967070879) (lf 8781596016378737475604) (lf 14967070879) (lf 14967070879)) (lf 3326247)))) (node (node (node (node (lf 1597579) (lf 3506491) (lf 1597579) (lf 1597579)) (node (lf 3020234789) (lf 6346391615862070296604) (lf 3020234789) (lf 3020234789)) (node (lf 179226167279687) (lf 1125988427864424474) (lf 179226167279687) (lf 179226167279687)) (node (lf 1826977) (lf 765694404588814358) (lf 1826977) (lf 1826977))) (node (node (lf 112710479093899) (lf 3342703) (lf 112710479093899) (lf 112710479093899)) (node (lf 24741897609229) (lf 7527046288075924013086) (lf 24741897609229) (lf 24741897609229)) (node (lf 52232104534087) (lf 6125057697579801018376) (lf 52232104534087) (lf 52232104534087)) (node (lf 68726792233005) (lf 8560199067492894195748) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 117108525670547) (lf 7895909104260166680592) (lf 117108525670547) (lf 117108525670547)) (node (lf 12148056213) (lf 7527055302971760164908) (lf 12148056213) (lf 12148056213)) (node (lf 14564368595) (lf 1125976880844406796) (lf 14564368595) (lf 14564368595)) (lf 16980418773)) (node (node (lf 120409073885339) (lf 8043492068447412797464) (lf 120409073885339) (lf 120409073885339)) (node (lf 4094124085) (lf 725164211797442572) (lf 4094124085) (lf 4094124085)) (node (lf 138003676356819) (lf 8707556838504631844884) (lf 138003676356819) (lf 138003676356819)) (lf 3482023))) (node (node (node (lf 13355786375) (lf 3260743) (lf 13355786375) (lf 13355786375)) (node (lf 100617059377319) (lf 7600815248872875294748) (lf 100617059377319) (lf 100617059377319)) (node (lf 128107668906183) (lf 1044926383820439590) (lf 128107668906183) (lf 128107668906183)) (node (lf 1908965) (lf 8781388854094412939290) (lf 1908965) (lf 1908965))) (node (node (lf 1216014783430770703) (lf 3219847) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 846771849111306380) (lf 6863008537417445982238) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 131405666967695) (lf 1062924286098440200) (lf 131405666967695) (lf 131405666967695)) (node (lf 132507057627309) (lf 909818389160558630) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 1252030385236410391) (lf 7527028265980833103888) (lf 1252030385236410391) (lf 1252030385236410391)) (node (lf 12819292311) (lf 7822320306140008218676) (lf 12819292311) (lf 12819292311)) (node (lf 14564384979) (lf 6272568603073497448462) (lf 14564384979) (lf 14564384979)) (lf 1761463)) (node (node (lf 33537051025421) (lf 9150341748868272947224) (lf 33537051025421) (lf 33537051025421)) (node (lf 16980091061) (lf 765700456868823054) (lf 16980091061) (lf 16980091061)) (node (lf 6241869901) (lf 7453232284685629177876) (lf 6241869901) (lf 6241869901)) (lf 3326231))) (node (node (node (lf 40134926082057) (lf 3195219) (lf 40134926082057) (lf 40134926082057)) (node (lf 101716168335525) (lf 7600896313666168111132) (lf 101716168335525) (lf 101716168335525)) (node (lf 181425459019851) (lf 945866983227408458) (lf 181425459019851) (lf 181425459019851)) (node (lf 66528037642313) (lf 7748542322750639390746) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 44531361898505) (lf 927848735823216664) (lf 44531361898505) (lf 44531361898505)) (node (lf 131404458746027) (lf 8043681222930297585694) (lf 131404458746027) (lf 131404458746027)) (node (lf 5436465169) (lf 8707529812508821061644) (lf 5436465169) (lf 5436465169)) (node (lf 201218077605934) (lf 945849385739649066) (lf 201218077605934) (lf 201218077605934))) (node (node (lf 1253401) (lf 7527091316375616405520) (lf 1253401) (lf 1253401)) (node (lf 12416639145) (lf 8855419042361449857082) (lf 12416639145) (lf 12416639145)) (node (lf 5973401625) (lf 7453232281387094294542) (lf 5973401625) (lf 5973401625)) (lf 16980599019)) (node (node (lf 1302559) (lf 6715425574329711493144) (lf 1302559) (lf 1302559)) (node (lf 12819292319) (lf 88520618704916) (lf 12819292319) (lf 12819292319)) (node (lf 16980353229) (lf 1125981278890917908) (lf 16980353229) (lf 16980353229)) (lf 3490077))) (node (node (node (lf 10403045515) (lf 3473761) (lf 10403045515) (lf 10403045515)) (node (lf 32438747504683) (lf 9150566931048665137180) (lf 32438747504683) (lf 32438747504683)) (node (lf 100344827939109294114947084) (lf 639585918440816648) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 9150634525732254580904) (lf 8781415881189735350308) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 1237139) (lf 981897981551394894) (lf 1237139) (lf 1237139)) (node (lf 12282405011) (lf 6641611585233067819048) (lf 12282405011) (lf 12282405011)) (node (lf 50033618231379) (lf 8560027917512914272268) (lf 50033618231379) (lf 50033618231379)) (node (lf 62129856946281) (lf 1062960569982206020) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1269787) (lf 6862891440528599253016) (lf 1269787) (lf 1269787)) (node (lf 12685107371) (lf 725162012505718792) (lf 12685107371) (lf 12685107371)) (node (lf 67626206978075) (lf 675621312529612820) (lf 67626206978075) (lf 67626206978075)) (lf 16980484317)) (node (node (lf 122606218043535) (lf 8043618169236979400728) (lf 122606218043535) (lf 122606218043535)) (node (lf 1564857) (lf 945844442500841494) (lf 1564857) (lf 1564857)) (node (lf 1827023) (lf 9224434967738883866644) (lf 1827023) (lf 1827023)) (lf 3244331)))) (node (node (node (node (lf 172041) (lf 3440961) (lf 172041) (lf 172041)) (node (lf 125906229469349) (lf 6862900449926877265948) (lf 125906229469349) (lf 125906229469349)) (node (lf 113812943986823) (lf 891802896977936420) (lf 113812943986823) (lf 113812943986823)) (node (lf 1777873) (lf 1044917583901917206) (lf 1777873) (lf 1777873))) (node (node (lf 774704907479523466) (lf 3506545) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 59927477723149) (lf 6862972508620426952734) (lf 59927477723149) (lf 59927477723149)) (node (lf 52232104534031) (lf 7453223270889304653832) (lf 52232104534031) (lf 52232104534031)) (node (lf 13429788193594314162220) (lf 8560235096289913225252) (lf 13429788193594314162220) (lf 13429788193594314162220))) (node (node (lf 117110136316053) (lf 9297861653864642740240) (lf 117110136316053) (lf 117110136316053)) (node (lf 103915996881045) (lf 8043618181331607306286) (lf 103915996881045) (lf 103915996881045)) (node (lf 14295916693) (lf 6051198666989325418510) (lf 14295916693) (lf 14295916693)) (lf 138555109966036)) (node (node (lf 120409073901723) (lf 6346436649659320827928) (lf 120409073901723) (lf 120409073901723)) (node (lf 4094074925) (lf 88520081833996) (lf 4094074925) (lf 4094074925)) (node (lf 138003407855819) (lf 6272631656766815633428) (lf 138003407855819) (lf 138003407855819)) (lf 3211535))) (node (node (node (lf 11208417415) (lf 3195211) (lf 11208417415) (lf 11208417415)) (node (lf 1035927981531660455) (lf 8043555121041219354652) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 128107668906121) (lf 909820594022334506) (lf 128107668906121) (lf 128107668906121)) (node (lf 1876133) (lf 7748380193164053757978) (lf 1876133) (lf 1876133))) (node (node (lf 113810124955783) (lf 3473789) (lf 113810124955783) (lf 113810124955783)) (node (lf 1433647) (lf 7527109338470707314718) (lf 1433647) (lf 1433647)) (node (lf 122609439694991) (lf 6124958620587021942796) (lf 122609439694991) (lf 122609439694991)) (node (lf 139104127393965) (lf 1071947978161815590) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 100615582834823) (lf 6862963493724590800912) (lf 100615582834823) (lf 100615582834823)) (node (lf 1499287) (lf 7822320307239519846454) (lf 1499287) (lf 1499287)) (node (lf 122609976631495) (lf 7305604285601620901902) (lf 122609976631495) (lf 122609976631495)) (lf 1693423836756508760)) (node (node (lf 85837127663781805736280084) (lf 7895981166252251250712) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1564735) (lf 945844441963970574) (lf 1564735) (lf 1564735)) (node (lf 8389369941) (lf 7305676346494193844244) (lf 8389369941) (lf 8389369941)) (lf 3490073))) (node (node (node (lf 110511187370119) (lf 3391829) (lf 110511187370119) (lf 110511187370119)) (node (lf 128105521160359) (lf 8855274910680699322396) (lf 128105521160359) (lf 128105521160359)) (node (lf 120410416439435) (lf 1126010968322555978) (lf 120410416439435) (lf 120410416439435)) (node (lf 1621357445551554600) (lf 7453232293481722200100) (lf 1621357445551554600) (lf 1621357445551554600))) (node (node (lf 82209907429036952849072136) (lf 878294296917508126) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 131403384938639) (lf 8043699237328807100446) (lf 131403384938639) (lf 131403384938639)) (node (lf 7583965201) (lf 6051225687487578062860) (lf 7583965201) (lf 7583965201)) (node (lf 16175194319) (lf 1125993373518823466) (lf 16175194319) (lf 16175194319))) (node (node (lf 84628054252200188107210760) (lf 7600959357463881646096) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 16711622837) (lf 9150539933640156676168) (lf 16711622837) (lf 16711622837)) (node (lf 5973286937) (lf 891790796243107854) (lf 5973286937) (lf 5973286937)) (lf 139105067032763)) (node (node (lf 34636696870927) (lf 8043591147639215128600) (lf 34636696870927) (lf 34636696870927)) (node (lf 1564831) (lf 945844442366623764) (lf 1564831) (lf 1564831)) (node (lf 6376087631) (lf 9224263830953043476500) (lf 6376087631) (lf 6376087631)) (lf 3490079))) (node (node (node (lf 13624369291) (lf 3178857) (lf 13624369291) (lf 13624369291)) (node (lf 163831125213227) (lf 6641584558137745408030) (lf 163831125213227) (lf 163831125213227)) (node (lf 130306960629963) (lf 666607516205088776) (lf 130306960629963) (lf 130306960629963)) (node (lf 15906726059) (lf 945846087204765732) (lf 15906726059) (lf 15906726059))) (node (node (lf 1728659) (lf 6862873421732043227152) (lf 1728659) (lf 1728659)) (node (lf 12215287954) (lf 7379508369780556333096) (lf 12215287954) (lf 12215287954)) (node (lf 1522266157846528083) (lf 747674508521160716) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 132507192107241) (lf 1062964968028782660) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 50031738740763) (lf 8043483061248158040088) (lf 50031738740763) (lf 50031738740763)) (node (lf 138001394393243) (lf 765700456466169864) (lf 138001394393243) (lf 138001394393243)) (node (lf 67626072694859) (lf 8559964871516177481748) (lf 67626072694859) (lf 67626072694859)) (lf 1958079)) (node (node (lf 8191210140627843104910) (lf 9150485864056349065240) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 1515681) (lf 1125988427595989014) (lf 1515681) (lf 1515681)) (node (lf 778329) (lf 6125057705276382412822) (lf 778329) (lf 778329)) (lf 3375405)))) (node (node (node (node (lf 303117) (lf 3547567) (lf 303117) (lf 303117)) (node (lf 125356406538405) (lf 7822131141761518780444) (lf 125356406538405) (lf 125356406538405)) (node (lf 8486466154191170060422) (lf 1044925284308811812) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1892581) (lf 6125057707475405668378) (lf 1892581) (lf 1892581))) (node (node (lf 918828892453732493) (lf 3375481) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 103915460059301) (lf 8043564129339985739806) (lf 103915460059301) (lf 103915460059301)) (node (lf 100949364644900102929465414) (lf 9224110701968642834440) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 139104127639757) (lf 8781695104366632828964) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 954862087250813074) (lf 7379409277394614468624) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 31339772698647) (lf 7896107279136445759534) (lf 31339772698647) (lf 31339772698647)) (node (lf 1761367) (lf 7305577264003856629774) (lf 1761367) (lf 1761367)) (lf 138553767657652)) (node (node (lf 8043618172539944263826) (lf 6862945483724127797272) (lf 8043618172539944263826) (lf 8043618172539944263826)) (node (lf 8389107757) (lf 945844441829752844) (lf 8389107757) (lf 8389107757)) (node (lf 9224371956933029675210) (lf 7748371182666264117268) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3440913))) (node (node (node (lf 1122313) (lf 3342667) (lf 1122313) (lf 1122313)) (node (lf 1384489) (lf 7527055294175667142684) (lf 1384489) (lf 1384489)) (node (lf 1044953874296258696) (lf 108862456250436) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 15638257831) (lf 8707628899397204787226) (lf 15638257831) (lf 15638257831))) (node (node (lf 7600770206283894702214) (lf 878288798419763216) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 61026049810447) (lf 8043618172535514284062) (lf 61026049810447) (lf 61026049810447)) (node (lf 131405532684431) (lf 6051198665889813790732) (lf 131405532684431) (lf 131405532684431)) (node (lf 9298240007368015970476) (lf 8707755006783841157158) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 100615985488007) (lf 8043555114444149587984) (lf 100615985488007) (lf 100615985488007)) (node (lf 3825655833) (lf 7822320309438543102010) (lf 3825655833) (lf 3825655833)) (node (lf 118211661586583) (lf 7305649321597894688782) (lf 118211661586583) (lf 118211661586583)) (lf 2040041)) (node (node (lf 103914386186389) (lf 7379481339386699038744) (lf 103914386186389) (lf 103914386186389)) (node (lf 4228309039) (lf 1125988427059118094) (lf 4228309039) (lf 4228309039)) (node (lf 8389369885) (lf 8781415872393642328084) (lf 8389369885) (lf 8389369885)) (lf 3244315))) (node (node (node (lf 900803498022609030) (lf 3539287) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 128104447385737) (lf 8043681221830785957916) (lf 128104447385737) (lf 128104447385737)) (node (lf 8634058123378647646346) (lf 5460866824533992112136) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 128108474212521) (lf 8781397866791225835556) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 114908697043081) (lf 927848736225869854) (lf 114908697043081) (lf 114908697043081)) (node (lf 1071952929991475342) (lf 9298086841542593069086) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 14027448465) (lf 7453178237092054122508) (lf 14027448465) (lf 14027448465)) (node (lf 16040943791) (lf 909835981346619460) (lf 16040943791) (lf 16040943791))) (node (node (lf 119307280507017) (lf 8043699229632225706000) (lf 119307280507017) (lf 119307280507017)) (node (lf 1531963) (lf 88520216551438) (lf 1531963) (lf 1531963)) (node (lf 14564384921) (lf 1062927584633323534) (lf 14564384921) (lf 14564384921)) (lf 1135045110511911098)) (node (node (lf 52228882882575) (lf 7822239225953552613400) (lf 52228882882575) (lf 52228882882575)) (node (lf 499769) (lf 1125988427461771284) (lf 499769) (lf 499769)) (node (lf 6375989279) (lf 8781559987581718446100) (lf 6375989279) (lf 6375989279)) (lf 3211559))) (node (node (node (lf 1946296333) (lf 3195245) (lf 1946296333) (lf 1946296333)) (node (lf 102816082649227) (lf 7527028273677414498334) (lf 102816082649227) (lf 102816082649227)) (node (lf 130306960629901) (lf 8559955857719852957704) (lf 130306960629901) (lf 130306960629901)) (node (lf 16846250187) (lf 1125990074983940132) (lf 16846250187) (lf 16846250187))) (node (node (lf 46731190542357) (lf 6346382602065745772560) (lf 46731190542357) (lf 46731190542357)) (node (lf 11363464596172608667668) (lf 7527172394363048755240) (lf 11363464596172608667668) (lf 11363464596172608667668)) (node (lf 981901281160872082) (lf 765688907030675468) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 132506990739664) (lf 1071984262045827140) (lf 132506990739664) (lf 132506990739664))) (node (node (lf 1270064576834289691) (lf 6641539518842936737816) (lf 1270064576834289691) (lf 1270064576834289691)) (node (lf 138001528610987) (lf 945844441561317384) (lf 138001528610987) (lf 138001528610987)) (node (lf 104576584825608357357961290) (lf 6051225691885624573972) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 1056881)) (node (node (lf 270365) (lf 7822347312344609701912) (lf 270365) (lf 270365)) (node (lf 1728707) (lf 88521021358106) (lf 1728707) (lf 1728707)) (node (lf 761937) (lf 7453223278585886048278) (lf 761937) (lf 761937)) (lf 3506477))))) (node (node (node (node (node (lf 1204359) (lf 3359031) (lf 1204359) (lf 1204359)) (node (lf 1319065) (lf 8043744270026546003992) (lf 1319065) (lf 1319065)) (node (lf 1459212463857270853) (lf 1044923634571608090) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 1827037) (lf 747680006079299606) (lf 1827037) (lf 1827037))) (node (node (lf 5167620109) (lf 3244399) (lf 5167620109) (lf 5167620109)) (node (lf 1053944578930204810) (lf 6420241643651337650206) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 1695823) (lf 6051225685288554807304) (lf 1695823) (lf 1695823)) (node (lf 68727060930637) (lf 8781541981979301953572) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 99516071190675) (lf 7526974222785304559632) (lf 99516071190675) (lf 99516071190675)) (node (lf 12685058213) (lf 8855337967672552390696) (lf 12685058213) (lf 12685058213)) (node (lf 12544200349672429731860) (lf 1044912086343778316) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 16980582581) (lf 7748542346939895201862) (lf 16980582581) (lf 16980582581))) (node (node (lf 120407060603027) (lf 7600770210677578252312) (lf 120407060603027) (lf 120407060603027)) (node (lf 138001260044443) (lf 725160913262510092) (lf 138001260044443) (lf 138001260044443)) (node (lf 138003542139083) (lf 7453178241490100633620) (lf 138003542139083) (lf 138003542139083)) (lf 3350935))) (node (node (node (lf 9597689991) (lf 3162439) (lf 9597689991) (lf 9597689991)) (node (lf 161631296618535) (lf 9297870667660967264284) (lf 161631296618535) (lf 161631296618535)) (node (lf 57729259986953) (lf 891803996489564198) (lf 57729259986953) (lf 57729259986953)) (node (lf 1925315) (lf 7748371185964799000602) (lf 1925315) (lf 1925315))) (node (node (lf 43433863667727) (lf 3506553) (lf 43433863667727) (lf 43433863667727)) (node (lf 103915460010125) (lf 7600869293167915466782) (lf 103915460010125) (lf 103915460010125)) (node (lf 114912858300559) (lf 909801896486141960) (lf 114912858300559) (lf 114912858300559)) (node (lf 132507057823917) (lf 765703200681836582) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 47830836387863) (lf 8855148803294062952464) (lf 47830836387863) (lf 47830836387863)) (node (lf 1515703) (lf 8855364992568851546158) (lf 1515703) (lf 1515703)) (node (lf 12617996333166656897094) (lf 8781316789903305113614) (lf 12617996333166656897094) (lf 12617996333166656897094)) (lf 16711868599)) (node (node (lf 15944730714125) (lf 7895963151853741735960) (lf 15944730714125) (lf 15944730714125)) (node (lf 16980091067) (lf 725164211931660302) (lf 16980091067) (lf 16980091067)) (node (lf 9224371956382669815962) (lf 6272640663966070390804) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3211543))) (node (node (node (lf 22541666230281) (lf 3359055) (lf 22541666230281) (lf 22541666230281)) (node (lf 57727112241161) (lf 8043600157037493141532) (lf 57727112241161) (lf 57727112241161)) (node (lf 1486237360290627659) (lf 909835987185123398) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 1892519) (lf 1062934181703090202) (lf 1892519) (lf 1892519))) (node (node (lf 1187857) (lf 878297595049787416) (lf 1187857) (lf 1187857)) (node (lf 96218744414351) (lf 7600959365160463040542) (lf 96218744414351) (lf 96218744414351)) (node (lf 8781650092566125297806) (lf 7453151215494289850380) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 201218144985134) (lf 9224317884044176670758) (lf 201218144985134) (lf 201218144985134))) (node (node (lf 7896026202252887867526) (lf 8043564121643404345360) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 8120639529) (lf 8043708259921224646714) (lf 8120639529) (lf 8120639529)) (node (lf 1777753) (lf 9224110705267177717774) (lf 1777753) (lf 1777753)) (lf 2056315)) (node (node (lf 8117414157133615939732) (lf 8043564126041450856472) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 12819325087) (lf 747686058761961492) (lf 12819325087) (lf 12819325087)) (node (lf 14832804045) (lf 1044916484390289428) (lf 14832804045) (lf 14832804045)) (lf 3391773))) (node (node (node (lf 10403029131) (lf 3375457) (lf 10403029131) (lf 10403029131)) (node (lf 1044936279962468488) (lf 8043735265026314502172) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 59928551710733) (lf 7748263089678137262088) (lf 59928551710733) (lf 59928551710733)) (node (lf 9150666052579048063176) (lf 7748398213060121411620) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 1220755) (lf 981891932828155950) (lf 1220755) (lf 1220755)) (node (lf 3288670225) (lf 9298140884738121613342) (lf 3288670225) (lf 3288670225)) (node (lf 14027399313) (lf 7305649320498383061004) (lf 14027399313) (lf 14027399313)) (node (lf 16040714415) (lf 1126008766681628740) (lf 16040714415) (lf 16040714415))) (node (node (lf 7969822190145161576596) (lf 5829873772398985314328) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 11585104751533025091626) (lf 725156514947497992) (lf 11585104751533025091626) (lf 11585104751533025091626)) (node (lf 14564270233) (lf 6051207677487115059220) (lf 14564270233) (lf 14564270233)) (lf 114852675792889672121417788)) (node (node (lf 87421577519247) (lf 7527109335172172431384) (lf 87421577519247) (lf 87421577519247)) (node (lf 1056817) (lf 88520752922646) (lf 1056817) (lf 1056817)) (node (lf 14967038159) (lf 9224317874148572020756) (lf 14967038159) (lf 14967038159)) (lf 3457321)))) (node (node (node (node (lf 1597587) (lf 3350935) (lf 1597587) (lf 1597587)) (node (lf 1315079681447624741) (lf 6420178592157042720796) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 179226167328839) (lf 747687708901818404) (lf 179226167328839) (lf 179226167328839)) (node (lf 1810649) (lf 891795194289618966) (lf 1810649) (lf 1810649))) (node (node (lf 112711552835723) (lf 3408241) (lf 112711552835723) (lf 112711552835723)) (node (lf 59926403964965) (lf 8043555122140730982430) (lf 59926403964965) (lf 59926403964965)) (node (lf 61028197556295) (lf 6272631650169745866760) (lf 61028197556295) (lf 61028197556295)) (node (lf 1639378441600868428) (lf 8707773020082839044132) (lf 1639378441600868428) (lf 1639378441600868428))) (node (node (lf 117110136283283) (lf 8043483056850111528976) (lf 117110136283283) (lf 117110136283283)) (node (lf 1482917) (lf 8043618180232095678508) (lf 1482917) (lf 1482917)) (node (lf 119311307530389) (lf 7748542315054057996300) (lf 119311307530389) (lf 119311307530389)) (lf 16980418741)) (node (node (lf 102815008776339) (lf 8855148807692109463576) (lf 102815008776339) (lf 102815008776339)) (node (lf 4094124077) (lf 738678858970333196) (lf 4094124077) (lf 4094124077)) (node (lf 122610245066907) (lf 8781343814799604269076) (lf 122610245066907) (lf 122610245066907)) (lf 3514795))) (node (node (node (lf 10134610055) (lf 3293511) (lf 10134610055) (lf 10134610055)) (node (lf 96218610196615) (lf 8043537106642709839900) (lf 96218610196615) (lf 96218610196615)) (node (lf 119310502125705) (lf 1071947981584711718) (lf 119310502125705) (lf 119310502125705)) (node (lf 15638241445) (lf 9224110711864247484442) (lf 15638241445) (lf 15638241445))) (node (node (lf 87420906365067) (lf 3391869) (lf 87420906365067) (lf 87420906365067)) (node (lf 1062952877763674276) (lf 7379517371482252951582) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 122609439695047) (lf 1071931485487398920) (lf 122609439695047) (lf 122609439695047)) (node (lf 139104127590605) (lf 945847186716393510) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 1252047977422454807) (lf 7895963147455695224848) (lf 1252047977422454807) (lf 1252047977422454807)) (node (lf 1564855) (lf 7896107282434980642868) (lf 1564855) (lf 1564855)) (node (lf 119311441748119) (lf 675618013994729486) (lf 119311441748119) (lf 119311441748119)) (lf 15503909047)) (node (node (lf 51129237069837) (lf 9297915701458217795608) (lf 51129237069837) (lf 51129237069837)) (node (lf 12684992669) (lf 88520216051726) (lf 12684992669) (lf 12684992669)) (node (lf 8389369947) (lf 7748380189865518874644) (lf 8389369947) (lf 8389369947)) (lf 3408153))) (node (node (node (lf 84122371432583) (lf 3227987) (lf 84122371432583) (lf 84122371432583)) (node (lf 92919941079177) (lf 7822257242551085383708) (lf 92919941079177) (lf 92919941079177)) (node (lf 120410416455883) (lf 1044946175029739594) (lf 120410416455883) (lf 120410416455883)) (node (lf 66528037642281) (lf 6272640672762163413028) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 26939175837705) (lf 878288799225069596) (lf 26939175837705) (lf 26939175837705)) (node (lf 131403384971407) (lf 9150485867354883948574) (lf 131403384971407) (lf 131403384971407)) (node (lf 5436448841) (lf 9224038646573628030988) (lf 5436448841) (lf 5436448841)) (node (lf 16175194347) (lf 1044928579018194986) (lf 16175194347) (lf 16175194347))) (node (node (lf 13745439023113) (lf 7527109330774125920272) (lf 13745439023113) (lf 13745439023113)) (node (lf 12416639129) (lf 9150566947541339553850) (lf 12416639129) (lf 12416639129)) (node (lf 5973385289) (lf 8560036925811680657422) (lf 5973385289) (lf 5973385289)) (lf 16980598971)) (node (node (lf 17044242358287) (lf 7379508360984463310872) (lf 17044242358287) (lf 17044242358287)) (node (lf 1564855) (lf 81372518055956) (lf 1564855) (lf 1564855)) (node (lf 14832738461) (lf 7453376399873705295892) (lf 14832738461) (lf 14832738461)) (lf 3522845))) (node (node (node (lf 11476787339) (lf 3490145) (lf 11476787339) (lf 11476787339)) (node (lf 1342104577880981547) (lf 9298140883638609985564) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 100344827939109294114897932) (lf 5682263782215928414216) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 16040960235) (lf 9224137738959569895460) (lf 16040960235) (lf 16040960235))) (node (node (lf 14161207443) (lf 5756068777307456864272) (lf 14161207443) (lf 14161207443)) (node (lf 12550840467) (lf 7379481348182792060968) (lf 12550840467) (lf 12550840467)) (node (lf 5839167571) (lf 8707601870102859120652) (lf 5839167571) (lf 5839167571)) (node (lf 111225898279995991998988336) (lf 1071967769371164740) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 32437673631771) (lf 7379400274593406222360) (lf 32437673631771) (lf 32437673631771)) (node (lf 12685107355) (lf 725164211529007112) (lf 12685107355) (lf 12685107355)) (node (lf 52232909905947) (lf 7305586274501646270484) (lf 52232909905947) (lf 52232909905947)) (lf 1139548160517701820)) (node (node (lf 7010483411371519295630) (lf 7600959361861928157208) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 1564833) (lf 1044923634303172630) (lf 1564833) (lf 1564833)) (node (lf 14966972575) (lf 9224443974938138624020) (lf 14966972575) (lf 14966972575)) (lf 3260715)))) (node (node (node (node (lf 303113) (lf 3473729) (lf 303113) (lf 303113)) (node (lf 125906229502117) (lf 7379409283991684235292) (lf 125906229502117) (lf 125906229502117)) (node (lf 118211393151111) (lf 909817295487451172) (lf 118211393151111) (lf 118211393151111)) (node (lf 1777825) (lf 1062931982679834646) (lf 1777825) (lf 1777825))) (node (node (lf 918820095555379338) (lf 3539313) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 90671650296583557193433100) (lf 7379481342685233922078) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 61028197556239) (lf 7748371176069194350600) (lf 61028197556239) (lf 61028197556239)) (node (lf 1639378441399271468) (lf 8707809048879858073636) (lf 1639378441399271468) (lf 1639378441399271468))) (node (node (lf 117110136348821) (lf 6346391609265000529936) (lf 117110136348821) (lf 117110136348821)) (node (lf 12685058213) (lf 7527172397661583638574) (lf 12685058213) (lf 12685058213)) (node (lf 14564368533) (lf 6124985643284297842702) (lf 14564368533) (lf 14564368533)) (lf 138555109966004)) (node (node (lf 120409073868939) (lf 6420223625954293252120) (lf 120409073868939) (lf 120409073868939)) (node (lf 4094074909) (lf 76974471544844) (lf 4094074909) (lf 4094074909)) (node (lf 120410684874907) (lf 738671707312914452) (lf 120410684874907) (lf 120410684874907)) (lf 3244303))) (node (node (node (lf 13355901063) (lf 3244363) (lf 13355901063) (lf 13355901063)) (node (lf 1035923583082487942) (lf 9297933718055750565916) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 1044953874766045382) (lf 945849391041364010) (lf 1044953874766045382) (lf 1044953874766045382)) (node (lf 16040927463) (lf 9224119719063502241818) (lf 16040927463) (lf 16040927463))) (node (node (lf 113811198697607) (lf 3506557) (lf 113811198697607) (lf 113811198697607)) (node (lf 26941189349391) (lf 7600896314765679738910) (lf 26941189349391) (lf 26941189349391)) (node (lf 131405532717199) (lf 639588117464072204) (lf 131405532717199) (lf 131405532717199)) (node (lf 9298240007368016167116) (lf 1125991174495567910) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 118209782161559) (lf 7527046280379342618640) (lf 118209782161559) (lf 118209782161559)) (node (lf 12819292327) (lf 7896107283534492270646) (lf 12819292327) (lf 12819292327)) (node (lf 14967038163) (lf 6125057700878335901710) (lf 14967038163) (lf 14967038163)) (lf 1693423836756377656)) (node (node (lf 85837127663781805736280076) (lf 6641611576436974796824) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 4228341815) (lf 1044923633766301710) (lf 4228341815) (lf 4228341815)) (node (lf 6241820701) (lf 7453250299084138692628) (lf 6241820701) (lf 6241820701)) (lf 3522841))) (node (node (node (lf 110512261177481) (lf 3424597) (lf 110512261177481) (lf 110512261177481)) (node (lf 128104447402121) (lf 9150422815860589019164) (lf 128104447402121) (lf 128104447402121)) (node (lf 8634058124478226456770) (lf 1062964971585765458) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 136905372803303) (lf 7748380198661611896868) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 82209907429036952849055752) (lf 878297595452440606) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 131404458745999) (lf 8855355976573503766558) (lf 131404458745999) (lf 131404458745999)) (node (lf 14027448525) (lf 6272586616372495335436) (lf 14027448525) (lf 14027448525)) (node (lf 16175194287) (lf 7453376411968333201450) (lf 16175194287) (lf 16175194287))) (node (node (lf 84628054252200188107194376) (lf 7896107262643771342864) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 12416524441) (lf 8043744296414825070664) (lf 12416524441) (lf 12416524441)) (node (lf 8120901657) (lf 909805195021025294) (lf 8120901657) (lf 8120901657)) (lf 16846250203)) (node (node (lf 52228882915343) (lf 7379517368183718068248) (lf 52228882915343) (lf 52228882915343)) (node (lf 516157) (lf 1044923634168954900) (lf 516157) (lf 516157)) (node (lf 6376087583) (lf 7748542319452104507412) (lf 6376087583) (lf 6376087583)) (lf 3522847))) (node (node (node (lf 13624500363) (lf 3211625) (lf 13624500363) (lf 13624500363)) (node (lf 163831125229611) (lf 6715371534432717832222) (lf 163831125229611) (lf 163831125229611)) (node (lf 121509793849485) (lf 7305577260705321746440) (lf 121509793849485) (lf 121509793849485)) (node (lf 16846282987) (lf 1044925280483311652) (lf 16846282987) (lf 16846282987))) (node (node (lf 1220629) (lf 7600743184681767469072) (lf 1220629) (lf 1220629)) (node (lf 12483723410) (lf 7600869298665473605672) (lf 12483723410) (lf 12483723410)) (node (lf 120410953392339) (lf 7305658327697637818380) (lf 120410953392339) (lf 120410953392339)) (node (lf 1085498367919587536) (lf 1071972167417741380) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 1270046982769180699) (lf 6198817661073102192664) (lf 1270046982769180699) (lf 1270046982769180699)) (node (lf 12819325099) (lf 88519813398536) (lf 12819325099) (lf 12819325099)) (node (lf 50033349713947) (lf 8707538824106122330132) (lf 50033349713947) (lf 50033349713947)) (lf 137454927200446)) (node (node (lf 8191210140627843072142) (lf 9298059816646293913624) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 104466222612640) (lf 738678859909857306) (lf 104466222612640) (lf 104466222612640)) (node (lf 778321) (lf 6272631657866327261206) (lf 778321) (lf 778321)) (lf 3391789)))) (node (node (node (node (lf 565261) (lf 3178821) (lf 565261) (lf 565261)) (node (lf 125356406571173) (lf 7895918118056491204636) (lf 125356406571173) (lf 125356406571173)) (node (lf 8486466157489704943750) (lf 1071946882073083940) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1925349) (lf 6272631660065350516762) (lf 1925349) (lf 1925349))) (node (node (lf 1171471) (lf 3408249) (lf 1171471) (lf 1171471)) (node (lf 95119232770189) (lf 8855220868584682405918) (lf 95119232770189) (lf 95119232770189)) (node (lf 100948774286038799349235726) (lf 747672309497905160) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 139104127639725) (lf 9224416962136467374116) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 954862087519248530) (lf 7526983229984559317008) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 34638307581975) (lf 8043681231726390607918) (lf 34638307581975) (lf 34638307581975)) (node (lf 48934106587159) (lf 7453151216593801478158) (lf 48934106587159) (lf 48934106587159)) (lf 2040039)) (node (node (lf 8043618172539944263818) (lf 7379454317788934766616) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 8389107741) (lf 1071945231396356108) (lf 8389107741) (lf 8389107741)) (node (lf 8191345281055680184474) (lf 8560027921910960783380) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 3457297))) (node (node (node (lf 1677860873) (lf 3391821) (lf 1677860873) (lf 1677860873)) (node (lf 26940786663461) (lf 7600842270470639566876) (lf 26940786663461) (lf 26940786663461)) (node (lf 8560262142083443769480) (lf 111061479538756) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 1958119) (lf 891797393312874522) (lf 1958119) (lf 1958119))) (node (node (lf 7600842263877932630150) (lf 918841536031588368) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 34637770711055) (lf 8855274911780210950174) (lf 34637770711055) (lf 34637770711055)) (node (lf 131406606491791) (lf 6124985642184786214924) (lf 131406606491791) (lf 131406606491791)) (node (lf 9298226494919463764140) (lf 8781541983078813581350) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 118209782210711) (lf 9297933711458680799248) (lf 118209782210711) (lf 118209782210711)) (node (lf 8120639543) (lf 7896107285733515526202) (lf 8120639543) (lf 8120639543)) (node (lf 14430134423) (lf 7453223274187839537166) (lf 14430134423) (lf 14430134423)) (lf 2039993)) (node (node (lf 103914386186381) (lf 7527055291976643887128) (lf 103914386186381) (lf 103914386186381)) (node (lf 4228309023) (lf 725162013311025172) (lf 4228309023) (lf 4228309023)) (node (lf 14832853205) (lf 9224137730163476873236) (lf 14832853205) (lf 14832853205)) (lf 3277083))) (node (node (node (lf 900812294115631238) (lf 3359067) (lf 900812294115631238) (lf 900812294115631238)) (node (lf 128105521160329) (lf 7600977378459460927516) (lf 128105521160329) (lf 128105521160329)) (node (lf 8634058124478159274122) (lf 6051162634893771505672) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 136905372803273) (lf 9224119724561060380708) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 936836693155233928) (lf 981891931754414110) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 1071961176664260750) (lf 8043735266125826129950) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 14027432137) (lf 8707556834106585333772) (lf 14027432137) (lf 14027432137)) (node (lf 131407411798191) (lf 945864778902454340) (lf 131407411798191) (lf 131407411798191))) (node (node (lf 101715094446217) (lf 9298077826646756917264) (lf 101715094446217) (lf 101715094446217)) (node (lf 67624059232283) (lf 88520619204628) (lf 67624059232283) (lf 67624059232283)) (node (lf 14564368585) (lf 1071934784022282254) (lf 14564368585) (lf 14564368585)) (lf 2072701)) (node (node (lf 86441664234464075638292494) (lf 7896026202248525037592) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (node (lf 499761) (lf 725164212468531222) (lf 499761) (lf 499761)) (node (lf 14967070935) (lf 9224281845351552991252) (lf 14967070935) (lf 14967070935)) (lf 3227943))) (node (node (node (lf 3020038157) (lf 3309933) (lf 3020038157) (lf 3020038157)) (node (lf 129205167055019) (lf 7600815249972386922526) (lf 129205167055019) (lf 129205167055019)) (node (lf 1062970472298815690) (lf 8707529810309797806088) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 16846250155) (lf 7453376408669798318116) (lf 16846250155) (lf 16846250155))) (node (node (lf 5704458261) (lf 6420169578360718196752) (lf 5704458261) (lf 5704458261)) (node (lf 11363464596172608667668) (lf 7600959370658021179432) (lf 11363464596172608667668) (lf 11363464596172608667668)) (node (lf 981902380672499858) (lf 7748398199865981878284) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 1007699) (lf 1126027458379579460) (lf 1007699) (lf 1007699))) (node (node (lf 87421711769747) (lf 6715326495137909162008) (lf 87421711769747) (lf 87421711769747)) (node (lf 138001528610971) (lf 1044923633363648520) (lf 138001528610971) (lf 138001528610971)) (node (lf 104576584825608357357895706) (lf 6125012668180596998164) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 3187075)) (node (node (lf 270361) (lf 7896134288639582126104) (lf 270361) (lf 270361)) (node (lf 46734412161093) (lf 84671052939290) (lf 46734412161093) (lf 46734412161093)) (node (lf 1056861) (lf 7748371183765775745046) (lf 1056861) (lf 1056861)) (lf 3522861))))) (node (node (node (node (node (lf 1597575) (lf 3359035) (lf 1597575) (lf 1597575)) (node (lf 1319057) (lf 9150548914451132366872) (lf 1319057) (lf 1319057)) (node (lf 1630279) (lf 1062938033081122842) (lf 1630279) (lf 1630279)) (node (lf 1827033) (lf 7748380190965030502422) (lf 1827033) (lf 1827033))) (node (node (lf 42334217805837) (lf 3285391) (lf 42334217805837) (lf 42334217805837)) (node (lf 1053944579064422538) (lf 6862963501421172195358) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 44535523139655) (lf 693629113969360904) (lf 44535523139655) (lf 44535523139655)) (node (lf 68727060930605) (lf 9224263839749136498724) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 117108257235091) (lf 7600761199080276983824) (lf 117108257235091) (lf 117108257235091)) (node (lf 12685058197) (lf 9150485872852442087464) (lf 12685058197) (lf 12685058197)) (node (lf 12544200348022960848916) (lf 1062926485121695756) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 16711983285) (lf 8707809069770579001418) (lf 16711983285) (lf 16711983285))) (node (node (lf 102814874558603) (lf 7822131139562495524888) (lf 102814874558603) (lf 102814874558603)) (node (lf 9224227824150619963546) (lf 666609719321985036) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 121510733373595) (lf 7748326146669990330388) (lf 121510733373595) (lf 121510733373595)) (lf 3416479))) (node (node (node (lf 10134560903) (lf 3211591) (lf 10134560903) (lf 10134560903)) (node (lf 161631833489447) (lf 6420223628153316507676) (lf 161631833489447) (lf 161631833489447)) (node (lf 57729259970569) (lf 909818394999078950) (lf 57729259970569) (lf 57729259970569)) (node (lf 128658297356482) (lf 8560027925209495666714) (lf 128658297356482) (lf 128658297356482))) (node (node (lf 1215997190170869775) (lf 3539321) (lf 1215997190170869775) (lf 1215997190170869775)) (node (lf 130303739076749) (lf 8043591150937750011934) (lf 130303739076749) (lf 130303739076749)) (node (lf 131405666967751) (lf 945830694041976840) (lf 131405666967751) (lf 131405666967751)) (node (lf 139104396091597) (lf 7305676356389798494246) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 47832447000599) (lf 9297870661063897497616) (lf 47832447000599) (lf 47832447000599)) (node (lf 12416639143) (lf 9298086850338686091310) (lf 12416639143) (lf 12416639143)) (node (lf 12617996333166656897046) (lf 9224038647673139658766) (lf 12617996333166656897046) (lf 12617996333166656897046)) (lf 1892567)) (node (node (lf 33537051025429) (lf 8043537104443686584344) (lf 33537051025429) (lf 33537051025429)) (node (lf 12685058221) (lf 738678859104550926) (lf 12685058221) (lf 12685058221)) (node (lf 1810525) (lf 747678906567671828) (lf 1810525) (lf 1810525)) (lf 3277079))) (node (node (node (lf 40133852274697) (lf 3457359) (lf 40133852274697) (lf 40133852274697)) (node (lf 57727112224777) (lf 7379535384781250838556) (lf 57727112224777) (lf 57727112224777)) (node (lf 181424653697099) (lf 1044943976006484038) (lf 181424653697099) (lf 181424653697099)) (node (lf 15503777959) (lf 1071941381092048922) (lf 15503777959) (lf 15503777959))) (node (node (lf 9346855575561) (lf 878300893584719896) (lf 9346855575561) (lf 9346855575561)) (node (lf 131403384971431) (lf 7822320294045380313118) (lf 131403384971431) (lf 131403384971431)) (node (lf 8781650092566125265038) (lf 7748299120674179547148) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 1648379043718479918) (lf 891806189405896746) (lf 1648379043718479918) (lf 1648379043718479918))) (node (node (lf 7896026205551489900678) (lf 6862999522521609830416) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 8120639513) (lf 8043735281518988918842) (lf 8120639513) (lf 8120639513)) (node (lf 5973401685) (lf 747675608032788494) (lf 5973401685) (lf 5973401685)) (lf 68727731871803)) (node (node (lf 8117414157133615939724) (lf 9150368770466037219352) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1564859) (lf 765700457271476244) (lf 1564859) (lf 1564859)) (node (lf 16980353237) (lf 1062930883168206868) (lf 16980353237) (lf 16980353237)) (lf 3440925))) (node (node (node (lf 11476770955) (lf 3408225) (lf 11476770955) (lf 11476770955)) (node (lf 1044936279962452104) (lf 8043744272225569259548) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 59928551661581) (lf 5460875831733246869512) (lf 59928551661581) (lf 59928551661581)) (node (lf 9150666052579048063144) (lf 8560054952304818077732) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 14161191059) (lf 981891933633462330) (lf 14161191059) (lf 14161191059)) (node (lf 7583703057) (lf 9298239963929923944478) (lf 7583703057) (lf 7583703057)) (node (lf 16174948497) (lf 7453223273088327909388) (lf 16174948497) (lf 16174948497)) (node (lf 8855513644349823500462) (lf 945866977925742660) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 7969822190145161576584) (lf 6198808653873847435288) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 11585104751533025091610) (lf 725157614459142152) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 16711884953) (lf 6124994653782087483412) (lf 16711884953) (lf 16711884953)) (lf 16980599021)) (node (node (lf 105014032031887) (lf 7600896311467144855576) (lf 105014032031887) (lf 105014032031887)) (node (lf 96718788214909369626001440) (lf 891801246972297238) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 1827031) (lf 9224416953340374351892) (lf 1827031) (lf 1827031)) (lf 3162411)))) (node (node (node (node (lf 106662426919046) (lf 3375425) (lf 106662426919046) (lf 106662426919046)) (node (lf 99517413531813) (lf 6641539521041959993372) (lf 99517413531813) (lf 99517413531813)) (node (lf 118211393167559) (lf 765702107411333156) (lf 118211393167559) (lf 118211393167559)) (node (lf 1810641) (lf 909809593067536406) (lf 1810641) (lf 1810641))) (node (node (lf 112711552868493) (lf 3457393) (lf 112711552868493) (lf 112711552868493)) (node (lf 59926403964941) (lf 8855211861385427648542) (lf 59926403964941) (lf 59926403964941)) (node (lf 43435743043599) (lf 738665110243147784) (lf 43435743043599) (lf 43435743043599)) (node (lf 1639378441600868396) (lf 8781559996377811468324) (lf 1639378441600868396) (lf 1639378441600868396))) (node (node (lf 99516339658901) (lf 8855139796094808195088) (lf 99516339658901) (lf 99516339658901)) (node (lf 1482901) (lf 7379508373079091216430) (lf 1482901) (lf 1482901)) (node (lf 14832804051) (lf 8781596011980690964492) (lf 14832804051) (lf 14832804051)) (lf 16980287669)) (node (node (lf 120407194820755) (lf 9150296712871999160344) (lf 120407194820755) (lf 120407194820755)) (node (lf 4094124061) (lf 747686058225090572) (lf 4094124061) (lf 4094124061)) (node (lf 138003676356811) (lf 9224065672569438814228) (lf 138003676356811) (lf 138003676356811)) (lf 3547567))) (node (node (node (lf 11208351879) (lf 3342663) (lf 11208351879) (lf 11208351879)) (node (lf 127005338443943) (lf 6862963500321660567580) (lf 127005338443943) (lf 127005338443943)) (node (lf 128106595147913) (lf 93469293445162) (lf 128106595147913) (lf 128106595147913)) (node (lf 1941733) (lf 747682205102555162) (lf 1941733) (lf 1941733))) (node (node (lf 113809185431687) (lf 3416479) (lf 113809185431687) (lf 113809185431687)) (node (lf 1062952877763674252) (lf 8043600158137004769310) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 131405532717255) (lf 1125974681821151240) (lf 131405532717255) (lf 131405532717255)) (node (lf 139104127590573) (lf 1044926379994939430) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 1252047979033067543) (lf 6420241635954756255760) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 12282290327) (lf 8043681235024925491252) (lf 12282290327) (lf 12282290327)) (node (lf 14564384967) (lf 6051225688587089690638) (lf 14564384967) (lf 14564384967)) (lf 136354878636214)) (node (node (lf 85835946946058649289785356) (lf 7379472332187444281368) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 16980091053) (lf 891801246435426318) (lf 16980091053) (lf 16980091053)) (node (lf 6241869853) (lf 9224119715764967358484) (lf 6241869853) (lf 6241869853)) (lf 3424537))) (node (node (node (lf 92918464454791) (lf 3277139) (lf 92918464454791) (lf 92918464454791)) (node (lf 128104447402149) (lf 7896044218846057807900) (lf 128104447402149) (lf 128104447402149)) (node (lf 129207314784459) (lf 1062960573539254346) (lf 129207314784459) (lf 129207314784459)) (node (lf 62129453998121) (lf 747687702660694052) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 44533509398537) (lf 878304192388087836) (lf 44533509398537) (lf 44533509398537)) (node (lf 105015105872015) (lf 9298059819944828796958) (lf 105015105872015) (lf 105015105872015)) (node (lf 5436448785) (lf 6051207673089068548108) (lf 5436448785) (lf 5436448785)) (node (lf 16175194343) (lf 1062942977796112426) (lf 16175194343) (lf 16175194343))) (node (node (lf 48929945346057) (lf 7600896307069098344464) (lf 48929945346057) (lf 48929945346057)) (node (lf 12416622761) (lf 9298140900131284402234) (lf 12416622761) (lf 12416622761)) (node (lf 8120901717) (lf 8707610878401625505806) (lf 8120901717) (lf 8120901717)) (lf 139105067163867)) (node (node (lf 34636696870935) (lf 7600869289869380583448) (lf 34636696870935) (lf 34636696870935)) (node (lf 12819226783) (lf 891801246838079508) (lf 12819226783) (lf 12819226783)) (node (lf 16980353181) (lf 7748524305053594992660) (lf 16980353181) (lf 16980353181)) (lf 3359007))) (node (node (node (lf 13624270987) (lf 3514795) (lf 13624270987) (lf 13624270987)) (node (lf 1342104577880981547) (lf 6346436652957855711262) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 130306155323595) (lf 6051198663690790535176) (lf 130306155323595) (lf 130306155323595)) (node (lf 16846266603) (lf 891802890871013412) (lf 16846266603) (lf 16846266603))) (node (node (lf 1269907) (lf 6346364587667236257808) (lf 1269907) (lf 1269907)) (node (lf 12550856851) (lf 7600842277067709333544) (lf 12550856851) (lf 12550856851)) (node (lf 6107603027) (lf 8781388846397831544844) (lf 6107603027) (lf 6107603027)) (node (lf 111225898279995991730552880) (lf 1126010965704917060) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 50029859676187) (lf 7526974227183351070744) (lf 50029859676187) (lf 50029859676187)) (node (lf 16845873339) (lf 738678858701897736) (lf 16845873339) (lf 16845873339)) (node (lf 52232909840411) (lf 7453160227091591118868) (lf 52232909840411) (lf 52232909840411)) (lf 2056431)) (node (node (lf 8191075032088930599054) (lf 7822320290746845429784) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 1548473) (lf 1062938032812687382) (lf 1548473) (lf 1548473)) (node (lf 1826975) (lf 6051225692985136201750) (lf 1826975) (lf 1826975)) (lf 3309867)))) (node (node (node (node (lf 565257) (lf 3506497) (lf 565257) (lf 565257)) (node (lf 98967590600869) (lf 7526983236581629083676) (lf 98967590600869) (lf 98967590600869)) (node (lf 8486466157489772093634) (lf 909817293339967524) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 1712289) (lf 1071939182068793366) (lf 1712289) (lf 1712289))) (node (node (lf 918828891648401546) (lf 3359091) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 90673421238059478307651596) (lf 7600842271570151194654) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 61028197523471) (lf 8560027915313891016712) (lf 61028197523471) (lf 61028197523471)) (node (lf 132507057873101) (lf 8781596025174830497828) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 810733705035423890) (lf 6420178585559972954128) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 12148056213) (lf 7600959373956556062766) (lf 12148056213) (lf 12148056213)) (node (lf 14832803989) (lf 6272559595874242691086) (lf 14832803989) (lf 14832803989)) (lf 138555109834932)) (node (node (lf 6862900449933387776138) (lf 6641584554839210524696) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 8389107765) (lf 891801246301208588) (lf 8389107765) (lf 8389107765)) (node (lf 138003407855771) (lf 7305649324896429572116) (lf 138003407855771) (lf 138003407855771)) (lf 3293455))) (node (node (node (lf 13356032135) (lf 3260747) (lf 13356032135) (lf 13356032135)) (node (lf 1035927981128999046) (lf 6715398554930970476572) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 972891882211819656) (lf 1062942981353209898) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 1908967) (lf 765696603612069914) (lf 1908967) (lf 1908967))) (node (node (lf 113811198828687) (lf 3539325) (lf 113811198828687) (lf 113811198828687)) (node (lf 25841409253391) (lf 7822257243650597011486) (lf 25841409253391) (lf 25841409253391)) (node (lf 131406606491847) (lf 8781289767206029213708) (lf 131406606491847) (lf 131406606491847)) (node (lf 9298240007368016167084) (lf 7748524314949199642662) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 100615985488019) (lf 7600833256674315042832) (lf 100615985488019) (lf 100615985488019)) (node (lf 1515577) (lf 8043681236124437119030) (lf 1515577) (lf 1515577)) (node (lf 122609976631447) (lf 6272631653468280750094) (lf 122609976631447) (lf 122609976631447)) (lf 13872528070709319761976)) (node (node (lf 85837127663781805736230924) (lf 6715398552731947221016) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 4228341807) (lf 1062938032275816462) (lf 4228341807) (lf 4228341807)) (node (lf 8389369933) (lf 7748398204264028389396) (lf 8389369933) (lf 8389369933)) (lf 3162395))) (node (node (node (lf 110512261243017) (lf 3359063) (lf 110512261243017) (lf 110512261243017)) (node (lf 101716168319113) (lf 9297996768450533867548) (lf 101716168319113) (lf 101716168319113)) (node (lf 8043708269824413548682) (lf 1126027460996972648) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 128108608430249) (lf 8560036937906308562980) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 79724190736521) (lf 878304192522305566) (lf 79724190736521) (lf 79724190736521)) (node (lf 855780147877691534) (lf 8043708244528061857822) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 14027448521) (lf 693631312992616460) (lf 14027448521) (lf 14027448521)) (node (lf 132507191861423) (lf 7748524317148222898218) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 84122774184073) (lf 7600977371862391160848) (lf 84122774184073) (lf 84122774184073)) (node (lf 16711622825) (lf 8043708269816829296716) (lf 16711622825) (lf 16711622825)) (node (lf 14564384981) (lf 945833992576860174) (lf 14564384981) (lf 14564384981)) (lf 16846250171)) (node (node (lf 52231030431771) (lf 7527091320773662916632) (lf 52231030431771) (lf 52231030431771)) (node (lf 516153) (lf 1062938032678469652) (lf 516153) (lf 516153)) (node (lf 6376054863) (lf 8560199058696801173524) (lf 6376054863) (lf 6376054863)) (lf 3178789))) (node (node (node (lf 7453250302387237781643) (lf 3309929) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 102816082665643) (lf 6862945487022662680606) (lf 102816082665643) (lf 102816082665643)) (node (lf 130305886871693) (lf 7453151213295266594824) (lf 130305886871693) (lf 130305886871693)) (node (lf 16040943819) (lf 1062939679261229092) (lf 16040943819) (lf 16040943819))) (node (node (lf 1946361877) (lf 7895891089861657165840) (lf 1946361877) (lf 1946361877)) (node (lf 12483739794) (lf 7379517376979811090472) (lf 12483739794) (lf 12483739794)) (node (lf 981902380739748034) (lf 7748380185467472363532) (lf 981902380739748034) (lf 981902380739748034)) (node (lf 132507124990160) (lf 1126015363751493700) (lf 132507124990160) (lf 132507124990160))) (node (node (lf 1270064574955225115) (lf 6346391613663047041048) (lf 1270064574955225115) (lf 1270064574955225115)) (node (lf 12819325083) (lf 891801246032773128) (lf 12819325083) (lf 12819325083)) (node (lf 67626072694811) (lf 8781325800401094754324) (lf 67626072694811) (lf 67626072694811)) (lf 1056893)) (node (node (lf 1318945) (lf 8043699234030272217112) (lf 1318945) (lf 1318945)) (node (lf 1630403) (lf 747686059164614682) (lf 1630403) (lf 1630403)) (node (lf 1056863) (lf 738672806824542230) (lf 1056863) (lf 1056863)) (lf 3440941)))) (node (node (node (node (lf 303125) (lf 3195205) (lf 303125) (lf 303125)) (node (lf 1368103) (lf 8043492070646436053020) (lf 1368103) (lf 1368103)) (node (lf 1646665) (lf 1125990077601628196) (lf 1646665) (lf 1646665)) (node (lf 1876163) (lf 738675005847797786) (lf 1876163) (lf 1876163))) (node (node (lf 25840603766799) (lf 3424633) (lf 25840603766799) (lf 25840603766799)) (node (lf 130303739125925) (lf 9297942726354516951070) (lf 130303739125925) (lf 130303739125925)) (node (lf 100949364644900102929432590) (lf 7305658325498614562824) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 130307900154029) (lf 8781713118765142343716) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 954862087519273109) (lf 7600770206279531741200) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 1396149973103861782) (lf 9150485876150976970798) (lf 1396149973103861782) (lf 1396149973103861782)) (node (lf 48934106488855) (lf 7748299121773691174926) (lf 48934106488855) (lf 48934106488855)) (lf 2040023)) (node (node (lf 8043618171440365453450) (lf 7527028270378879615000) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 12685107381) (lf 1125988426924900364) (lf 12685107381) (lf 12685107381)) (node (lf 9224371956933029675162) (lf 8707601874500905631764) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3490065))) (node (node (node (lf 2751602697) (lf 3457357) (lf 2751602697) (lf 2751602697)) (node (lf 31338833174565) (lf 8043564128240474112028) (lf 31338833174565) (lf 31338833174565)) (node (lf 1044953874766045320) (lf 115459526115396) (lf 1044953874766045320) (lf 1044953874766045320)) (node (lf 16040911047) (lf 909811792090791962) (lf 16040911047) (lf 16040911047))) (node (node (lf 7600842271574581174410) (lf 981891930814890000) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 61026049777679) (lf 9150422816960100646942) (lf 61026049777679) (lf 61026049777679)) (node (lf 8781650092566125297862) (lf 6272559594774731063308) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 9298240007367613317292) (lf 7748542329347709157414) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 6715326495144419672198) (lf 7379481334988652527632) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 3825639449) (lf 8043681238323460374586) (lf 3825639449) (lf 3825639449)) (node (lf 14967038151) (lf 7748371179367729233934) (lf 14967038151) (lf 14967038151)) (lf 16712016057)) (node (node (lf 121506572230797) (lf 7600842268271616311320) (lf 121506572230797) (lf 121506572230797)) (node (lf 4228243487) (lf 725164212334313492) (lf 4228243487) (lf 4228243487)) (node (lf 14832853197) (lf 891794094777991188) (lf 14832853197) (lf 14832853197)) (lf 3293467))) (node (node (node (lf 900812294652502150) (lf 3391835) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 828755251310133384) (lf 8043699236229295472668) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 1679437) (lf 6124949611188743929864) (lf 1679437) (lf 1679437)) (node (lf 136905372803241) (lf 765702101170208804) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 936836693155217544) (lf 1080971123556745246) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 1071961176664227982) (lf 8043744273325080887326) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 16174948557) (lf 6125057699778824273932) (lf 16174948557) (lf 16174948557)) (node (lf 16040911055) (lf 1044943972181000260) (lf 16040911055) (lf 16040911055))) (node (node (lf 119309428007049) (lf 8043708236831480463376) (lf 119309428007049) (lf 119309428007049)) (node (lf 34638576050203) (lf 88521021857818) (lf 34638576050203) (lf 34638576050203)) (node (lf 16711885013) (lf 1125977980356034574) (lf 16711885013) (lf 16711885013)) (lf 68727732019293)) (node (node (lf 86441664369572614550798358) (lf 8043600154838469885976) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 1056829) (lf 738678859641421846) (lf 1056829) (lf 1056829)) (node (lf 14967070927) (lf 8560235087493820203028) (lf 14967070927) (lf 14967070927)) (lf 3260711))) (node (node (node (lf 24740957921293) (lf 3342701) (lf 24740957921293) (lf 24740957921293)) (node (lf 837765199746654346) (lf 7822176178857304195102) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 990906280989769868) (lf 9224038644374604775432) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 15772246187) (lf 7748524313849688014884) (lf 15772246187) (lf 15772246187))) (node (node (lf 46732801155093) (lf 6641530507245635469328) (lf 46732801155093) (lf 46732801155093)) (node (lf 12416622757) (lf 7822320299542938452008) (lf 12416622757) (lf 12416622757)) (node (lf 1744981) (lf 891789696731480076) (lf 1744981) (lf 1744981)) (node (lf 24831279186) (lf 1071986461069115460) (lf 24831279186) (lf 24831279186))) (node (node (lf 87421711769739) (lf 6862900447727854010392) (lf 87421711769739) (lf 87421711769739)) (node (lf 12550758555) (lf 1071945231127920648) (lf 12550758555) (lf 12550758555)) (node (lf 121510733439179) (lf 6272586620770541846548) (lf 121510733439179) (lf 121510733439179)) (lf 3219847)) (node (node (lf 270353) (lf 8043708241229526974488) (lf 270353) (lf 270353)) (node (lf 5167980613) (lf 891801247240732698) (lf 5167980613) (lf 5167980613)) (node (lf 1056857) (lf 8560027923010472411158) (lf 1056857) (lf 1056857)) (lf 3359023))))) (node (node (node (node (node (lf 1204363) (lf 3391803) (lf 1204363) (lf 1204363)) (node (lf 1351717) (lf 6198817663272125448220) (lf 1351717) (lf 1351717)) (node (lf 179225630408775) (lf 1071945232335880218) (lf 179225630408775) (lf 179225630408775)) (node (lf 1827025) (lf 9224119716864478986262) (lf 1827025) (lf 1827025))) (node (node (lf 95118293049483) (lf 3309935) (lf 95118293049483) (lf 95118293049483)) (node (lf 1417261) (lf 7379472335485979164702) (lf 1417261) (lf 1417261)) (node (lf 61028331806795) (lf 7305604282303086018568) (lf 61028331806795) (lf 61028331806795)) (node (lf 62129722466349) (lf 7748542328248197529636) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 99516339626131) (lf 7822122127965194256400) (lf 99516339626131) (lf 99516339626131)) (node (lf 1548469) (lf 9150512894450206359592) (lf 1548469) (lf 1548469)) (node (lf 12544200349672429617172) (lf 1071933684510654476) (lf 12544200349672429617172) (lf 12544200349672429617172)) (lf 16711852213)) (node (node (lf 120407060603019) (lf 7895918115857467949080) (lf 120407060603019) (lf 120407060603019)) (node (lf 1548349) (lf 725162012774154252) (lf 1548349) (lf 1548349)) (node (lf 122610245066955) (lf 8559982885914686996500) (lf 122610245066955) (lf 122610245066955)) (lf 3449251))) (node (node (node (lf 11208302727) (lf 3227975) (lf 11208302727) (lf 11208302727)) (node (lf 161631833538599) (lf 7379454319987958022172) (lf 161631833538599) (lf 161631833538599)) (node (lf 114912455614601) (lf 945847192018108454) (lf 114912455614601) (lf 114912455614601)) (node (lf 15906709733) (lf 8707601877799440515098) (lf 15906709733) (lf 15906709733))) (node (node (lf 1216014783430656015) (lf 3187075) (lf 1216014783430656015) (lf 1216014783430656015)) (node (lf 130304812884109) (lf 8855247890182446678046) (lf 130304812884109) (lf 130304812884109)) (node (lf 114912858267791) (lf 1044909887320522760) (lf 114912858267791) (lf 114912858267791)) (node (lf 139104396091565) (lf 891803990382641190) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 47832447049751) (lf 7379454313390888255504) (lf 47832447049751) (lf 47832447049751)) (node (lf 12819292327) (lf 8043618184630142189620) (lf 12819292327) (lf 12819292327)) (node (lf 119311441748167) (lf 6051207674188580175886) (lf 119311441748167) (lf 119311441748167)) (lf 1892535)) (node (node (lf 51129237069845) (lf 8855193843688383250456) (lf 51129237069845) (lf 51129237069845)) (node (lf 12685058205) (lf 747686058359308302) (lf 12685058205) (lf 12685058205)) (node (lf 6241869909) (lf 7305658332095684329492) (lf 6241869909) (lf 6241869909)) (lf 3293463))) (node (node (node (lf 40134926016521) (lf 3539279) (lf 40134926016521) (lf 40134926016521)) (node (lf 89464347826477860678565896) (lf 7527109337371195686940) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 181425459003467) (lf 1071965573770756166) (lf 181425459003467) (lf 181425459003467)) (node (lf 1908841) (lf 1125984577425801242) (lf 1908841) (lf 1908841))) (node (node (lf 26939175854089) (lf 900827138058944536) (lf 26939175854089) (lf 26939175854089)) (node (lf 105015105904783) (lf 7896107270340352737310) (lf 105015105904783) (lf 105015105904783)) (node (lf 8781650092016033906830) (lf 8559955859918876213260) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1648379043718479918) (lf 909820588183814186) (lf 1648379043718479918) (lf 1648379043718479918))) (node (node (lf 7896026205551422750854) (lf 7379517363785671557136) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 12416639157) (lf 8043744288718243676218) (lf 12416639157) (lf 12416639157)) (node (lf 8120901719) (lf 7305658328797149446158) (lf 8120901719) (lf 8120901719)) (lf 8255135803)) (node (node (lf 8117414157133615890572) (lf 9297942723055982067736) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 12819292335) (lf 81368424128532) (lf 12819292335) (lf 12819292335)) (node (lf 14832803997) (lf 1071938082557165588) (lf 14832803997) (lf 14832803997)) (lf 3473693))) (node (node (node (lf 13624254603) (lf 3440993) (lf 13624254603) (lf 13624254603)) (node (lf 1400875) (lf 8855419025868775440412) (lf 1400875) (lf 1400875)) (node (lf 100344237589254090412032012) (lf 6051171642093026263048) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 8855486620552901755048) (lf 8707628904894762926116) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 10403111059) (lf 981896882039767116) (lf 10403111059) (lf 10403111059)) (node (lf 12550856885) (lf 7527046293573482151976) (lf 12550856885) (lf 12550856885)) (node (lf 1728595) (lf 7748371178268217606156) (lf 1728595) (lf 1728595)) (node (lf 1974385) (lf 1044946171204288580) (lf 1974385) (lf 1974385))) (node (node (lf 7969822190145161560200) (lf 6420169582758764707864) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 94905178124558541550600218) (lf 725160912994074632) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1794139) (lf 6272568606372032331796) (lf 1794139) (lf 1794139)) (lf 16980598973)) (node (node (lf 122606218076303) (lf 7896044216647034552344) (lf 122606218076303) (lf 122606218076303)) (node (lf 1564861) (lf 909815645481811990) (lf 1564861) (lf 1564861)) (node (lf 14967038111) (lf 8781713109969049321492) (lf 14967038111) (lf 14967038111)) (lf 3195179)))) (node (node (node (node (lf 106505) (lf 3408193) (lf 106505) (lf 106505)) (node (lf 125905692598437) (lf 6715326497336932417564) (lf 125905692598437) (lf 125905692598437)) (node (lf 127007486189767) (lf 90170758561828) (lf 127007486189767) (lf 127007486189767)) (node (lf 1810593) (lf 945838390623371286) (lf 1810593) (lf 1810593))) (node (node (lf 112711552966797) (lf 3482023) (lf 112711552966797) (lf 112711552966797)) (node (lf 59926403915789) (lf 9297933719155262193694) (lf 59926403915789) (lf 59926403915789)) (node (lf 61029271330891) (lf 7305649318299359805448) (lf 61029271330891) (lf 61029271330891)) (node (lf 1639371844329504812) (lf 9224281854147646013476) (lf 1639371844329504812) (lf 1639371844329504812))) (node (node (lf 117108525703317) (lf 9150287701274697891856) (lf 117108525703317) (lf 117108525703317)) (node (lf 12416622757) (lf 7379517380278345973806) (lf 12416622757) (lf 12416622757)) (node (lf 121510330785941) (lf 9224317869750525509644) (lf 121510330785941) (lf 121510330785941)) (lf 15369674933)) (node (node (lf 102815008776331) (lf 9297870665461944008728) (lf 102815008776331) (lf 102815008776331)) (node (lf 8389107771) (lf 765700456734605324) (lf 8389107771) (lf 8389107771)) (node (lf 122610245001371) (lf 6125057704176870785044) (lf 122610245001371) (lf 122610245001371)) (lf 3383707))) (node (node (node (lf 13355835527) (lf 3162443) (lf 13355835527) (lf 13355835527)) (node (lf 100616656707719) (lf 7527046286976412385308) (lf 100616656707719) (lf 100616656707719)) (node (lf 128107132035209) (lf 891806195512819754) (lf 128107132035209) (lf 128107132035209)) (node (lf 15906676901) (lf 7453232287984164061210) (lf 15906676901) (lf 15906676901))) (node (node (lf 113810124972175) (lf 3441021) (lf 113810124972175) (lf 113810124972175)) (node (lf 1062952877763625100) (lf 7379535385880762466334) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 113813078204559) (lf 6051171644292049518604) (lf 113813078204559) (lf 113813078204559)) (node (lf 130307497500845) (lf 1062940778772856870) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 1252047979033116695) (lf 6641602564839673528336) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 1499303) (lf 8043618185729653817398) (lf 1499303) (lf 1499303)) (node (lf 14564384919) (lf 693632412504244238) (lf 14564384919) (lf 14564384919)) (lf 2039929)) (node (node (lf 85837127537679366701088780) (lf 7600833261072361553944) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 16980091037) (lf 909815644944941070) (lf 16980091037) (lf 16980091037)) (node (lf 6241820749) (lf 765693305077186580) (lf 6241820749) (lf 6241820749)) (lf 3473689))) (node (node (node (lf 92919001325703) (lf 3293523) (lf 92919001325703) (lf 92919001325703)) (node (lf 101716168335497) (lf 8043618171436002656284) (lf 101716168335497) (lf 101716168335497)) (node (lf 129207314800843) (lf 1071967772794011722) (lf 129207314800843) (lf 129207314800843)) (node (lf 1621361844068098120) (lf 7305658340891777351716) (lf 1621361844068098120) (lf 1621361844068098120))) (node (node (lf 82209907429036952849072140) (lf 981891931620196380) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 131404458746023) (lf 7600977379558972555294) (lf 131404458746023) (lf 131404458746023)) (node (lf 5436416017) (lf 675616914483101708) (lf 5436416017) (lf 5436416017)) (node (lf 132507192058063) (lf 1071950177185071146) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 84628054252200188107210772) (lf 8043618164838932889616) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 12416622745) (lf 8855365006862502707272) (lf 12416622745) (lf 12416622745)) (node (lf 5973385241) (lf 765690006542303246) (lf 5973385241) (lf 5973385241)) (lf 139105067163835)) (node (node (lf 52228882915351) (lf 7896017195049270280216) (lf 52228882915351) (lf 52228882915351)) (node (lf 1564847) (lf 909815645347594260) (lf 1564847) (lf 1564847)) (node (lf 6376087639) (lf 8781541973183208931348) (lf 6376087639) (lf 6376087639)) (lf 3408159))) (node (node (node (lf 11476885643) (lf 3539297) (lf 11476885643) (lf 11476885643)) (node (lf 163830319906859) (lf 6420223629252828135454) (lf 163830319906859) (lf 163830319906859)) (node (lf 114912724082829) (lf 6124985639985762959368) (lf 114912724082829) (lf 114912724082829)) (node (lf 15906726091) (lf 909817289648930852) (lf 15906726091) (lf 15906726091))) (node (node (lf 14161240211) (lf 6420151563962208682000) (lf 14161240211) (lf 14161240211)) (node (lf 12483739828) (lf 9150368779262130241576) (lf 12483739828) (lf 12483739828)) (node (lf 6107619411) (lf 9224110704167666089996) (lf 6107619411) (lf 6107619411)) (node (lf 111225898279994892218925104) (lf 1044950569250865220) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 50031738724379) (lf 7895909108658213191704) (lf 50031738724379) (lf 50031738724379)) (node (lf 138001394393259) (lf 747686057956655112) (lf 138001394393259) (lf 138001394393259)) (node (lf 67626341195803) (lf 7748308132271480815636) (lf 67626341195803) (lf 67626341195803)) (lf 2056383)) (node (node (lf 8191210140627843104918) (lf 7896107267041817853976) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1548449) (lf 1071945232067444758) (lf 1548449) (lf 1548449)) (node (lf 778333) (lf 693636810550755350) (lf 778333) (lf 778333)) (lf 3326251)))) (node (node (node (node (lf 172045) (lf 3522881) (lf 172045) (lf 172045)) (node (lf 125355869667493) (lf 7600770212876601507868) (lf 125355869667493) (lf 125355869667493)) (node (lf 8486430125394151096454) (lf 945846092506480676) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 999920078052524192) (lf 1125982378402545686) (lf 999920078052524192) (lf 999920078052524192))) (node (node (lf 918828892453707914) (lf 3252619) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 90673421238059478307602444) (lf 7895990176750040891422) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 61029271330831) (lf 8781388844198808289288) (lf 61029271330831) (lf 61029271330831)) (node (lf 132507057873069) (lf 9224317882944665042980) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 954848893111279762) (lf 6862900443329807499280) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 1499191) (lf 7822320302841473335342) (lf 1499191) (lf 1499191)) (node (lf 990910679573217428) (lf 666610814739972110) (lf 990910679573217428) (lf 990910679573217428)) (lf 136354744402100)) (node (node (lf 8043492070650799079562) (lf 6715371531134182948888) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 4094009373) (lf 909815644810723340) (lf 4094009373) (lf 4094009373)) (node (lf 138003407790235) (lf 7453223277486374420500) (lf 138003407790235) (lf 138003407790235)) (lf 3375377))) (node (node (node (lf 7305658333200028598407) (lf 3293515) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1035927981531652230) (lf 6862972507520915324956) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 1044949476249747592) (lf 1071950180607967274) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 15638257863) (lf 8560054946807259938842) (lf 15638257863) (lf 15638257863))) (node (node (lf 6420178585566483398790) (lf 3383707) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 61026049810471) (lf 7896044219945569435678) (lf 61026049810471) (lf 61026049810471)) (node (lf 122609439662223) (lf 5534689831825006821388) (lf 122609439662223) (lf 122609439662223)) (node (lf 8855504637150434525356) (lf 8560181054193896308774) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 118208171532435) (lf 7822194185559232315408) (lf 118208171532435) (lf 118208171532435)) (node (lf 3825655861) (lf 8043744286519220420662) (lf 3825655861) (lf 3825655861)) (node (lf 14430134471) (lf 738668408778031118) (lf 14430134471) (lf 14430134471)) (lf 13872528070709319761976)) (node (node (lf 86322065875085) (lf 6862972505321892069400) (lf 86322065875085) (lf 86322065875085)) (node (lf 4228341791) (lf 1071945231530573838) (lf 4228341791) (lf 4228341791)) (node (lf 6241755165) (lf 8560054943508725055508) (lf 6241755165) (lf 6241755165)) (lf 3195163))) (node (node (node (lf 756688309946753158) (lf 3424599) (lf 756688309946753158) (lf 756688309946753158)) (node (lf 128105521160357) (lf 7600959364060951412764) (lf 128105521160357) (lf 128105521160357)) (node (lf 8634004080183119200394) (lf 1126029660020228204) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 132506789388489) (lf 8707610890496253411364) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 114908697059465) (lf 918841536971112478) (lf 114908697059465) (lf 114908697059465)) (node (lf 1071961176664260774) (lf 8855364983772758523934) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 16174948559) (lf 7305604284502109274124) (lf 16174948559) (lf 16174948559)) (node (lf 16040943823) (lf 9224263843047671382058) (lf 16040943823) (lf 16040943823))) (node (node (lf 101715094462601) (lf 7896125277042280857616) (lf 101715094462601) (lf 101715094462601)) (node (lf 16711622809) (lf 88520082333708) (lf 16711622809) (lf 16711622809)) (node (lf 14564384969) (lf 1044913185855406094) (lf 14564384969) (lf 14564384969)) (lf 16846119099)) (node (node (lf 34636696838159) (lf 7600878297068635340824) (lf 34636696838159) (lf 34636696838159)) (node (lf 516145) (lf 1071945231933227028) (lf 516145) (lf 516145)) (node (lf 6376054815) (lf 8707773011286746021908) (lf 6376054815) (lf 6376054815)) (lf 3162407))) (node (node (node (lf 1155085) (lf 3178861) (lf 1155085) (lf 1155085)) (node (lf 102815948431499) (lf 7379454321087469649950) (lf 102815948431499) (lf 102815948431499)) (node (lf 130306155323533) (lf 7748299118475156291592) (lf 130306155323533) (lf 130306155323533)) (node (lf 16040943787) (lf 1071946878650187812) (lf 16040943787) (lf 16040943787))) (node (node (lf 29139004497941) (lf 5829873768000938803216) (lf 29139004497941) (lf 29139004497941)) (node (lf 1482805) (lf 8043618178033072422952) (lf 1482805) (lf 1482805)) (node (lf 963886882651390098) (lf 9224119711366920847372) (lf 963886882651390098) (lf 963886882651390098)) (node (lf 132507124957392) (lf 1062977062656868420) (lf 132507124957392) (lf 132507124957392))) (node (node (lf 1270064576834273307) (lf 6420178589958019465240) (lf 1270064576834273307) (lf 1270064576834273307)) (node (lf 16845889723) (lf 909815644542287880) (lf 16845889723) (lf 16845889723)) (node (lf 67626072629275) (lf 9224047658170929299476) (lf 67626072629275) (lf 67626072629275)) (lf 1056889)) (node (node (lf 270367) (lf 9298077831044803428376) (lf 270367) (lf 270367)) (node (lf 1663171) (lf 765700457674129434) (lf 1663171) (lf 1663171)) (node (lf 761945) (lf 7305649325995941199894) (lf 761945) (lf 761945)) (lf 3457325)))) (node (node (node (node (lf 565269) (lf 3227973) (lf 565269) (lf 565269)) (node (lf 1324087980348211239) (lf 8855148809891132719132) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 57729259987013) (lf 765703206922960934) (lf 57729259987013) (lf 57729259987013)) (node (lf 1925351) (lf 7305649328194964455450) (lf 1925351) (lf 1925351))) (node (node (lf 43432789811215) (lf 3449251) (lf 43432789811215) (lf 43432789811215)) (node (lf 103915460059277) (lf 6862999530218191224862) (lf 103915460059277) (lf 103915460059277)) (node (lf 114912858300615) (lf 765686708007419912) (lf 114912858300615) (lf 114912858300615)) (node (lf 139104396091621) (lf 9224434976534976888868) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 1237015) (lf 7895918111459421437968) (lf 1237015) (lf 1237015)) (node (lf 12416639143) (lf 7600977388355065577518) (lf 12416639143) (lf 12416639143)) (node (lf 52232641470487) (lf 8559955861018387841038) (lf 52232641470487) (lf 52232641470487)) (lf 2039991)) (node (node (lf 8043618172539877081226) (lf 7600815246673852039192) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 12685107373) (lf 725160913396727822) (lf 12685107373) (lf 12685107373)) (node (lf 9224371956933029609626) (lf 8781388850795878055956) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3522833))) (node (node (node (lf 4899086345) (lf 3490125) (lf 4899086345) (lf 4899086345)) (node (lf 22542605918217) (lf 8043591149838238384156) (lf 22542605918217) (lf 22542605918217)) (node (lf 1663051) (lf 127554154201156) (lf 1663051) (lf 1663051)) (node (lf 16040911015) (lf 945840589646626842) (lf 16040911015) (lf 16040911015))) (node (node (lf 7600842271574581174406) (lf 878288798956634136) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 91277957943850287122169894) (lf 9297996769550045495326) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 8191291231262545068174) (lf 666609715228344332) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 1957999) (lf 9224281855247157641254) (lf 1957999) (lf 1957999))) (node (node (lf 7895918115861830975622) (lf 7527055287578597376016) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 8120639541) (lf 9150485882748046737466) (lf 8120639541) (lf 8120639541)) (node (lf 14430036119) (lf 8560027918612425900046) (lf 14430036119) (lf 14430036119)) (lf 16711884985)) (node (node (lf 103914386137229) (lf 7822203197156533583896) (lf 103914386137229) (lf 103914386137229)) (node (lf 12819325111) (lf 738678859507204116) (lf 12819325111) (lf 12819325111)) (node (lf 16980353243) (lf 909808493555908628) (lf 16980353243) (lf 16980353243)) (lf 3326235))) (node (node (node (lf 900812294652559497) (lf 3539291) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 1044936279962468516) (lf 9298077833243826683932) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 59928551710789) (lf 630578719186059272) (lf 59928551710789) (lf 59928551710789)) (node (lf 132506789159081) (lf 7305676355290286866468) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 10134659219) (lf 900827139535339566) (lf 10134659219) (lf 10134659219)) (node (lf 3288719377) (lf 8855419026968287068190) (lf 3288719377) (lf 3288719377)) (node (lf 14027432081) (lf 6272631652368769122316) (lf 14027432081) (lf 14027432081)) (node (lf 16040911023) (lf 1062958370958917700) (lf 16040911023) (lf 16040911023))) (node (node (lf 6789122479188201341064) (lf 8043744265628499492880) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 67624193450011) (lf 91270270689318) (lf 67624193450011) (lf 67624193450011)) (node (lf 14564368537) (lf 8781596013080202592270) (lf 14564368537) (lf 14564368537)) (lf 68727732019261)) (node (node (lf 86441664369572614550798350) (lf 9150404799263056248856) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 466993) (lf 747686058896179222) (lf 466993) (lf 466993)) (node (lf 1827035) (lf 8707809040083765051412) (lf 1827035) (lf 1827035)) (lf 3309863))) (node (node (node (lf 42333143965709) (lf 3162479) (lf 42333143965709) (lf 42333143965709)) (node (lf 1053944579064430763) (lf 8043537107742221467678) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 8707854109071898132620) (lf 6051207670890045292552) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 9224444023324234301610) (lf 8560181053094384680996) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 3557007381) (lf 6715317483540607893520) (lf 3557007381) (lf 3557007381)) (node (lf 12416622741) (lf 7896107275837910876200) (lf 12416622741) (lf 12416622741)) (node (lf 46734814781461) (lf 909804095509397516) (lf 46734814781461) (lf 46734814781461)) (node (lf 16980582629) (lf 1126029657402867780) (lf 16980582629) (lf 16980582629))) (node (node (lf 102815008792731) (lf 7379409281792660979736) (lf 102815008792731) (lf 102815008792731)) (node (lf 16845856939) (lf 1125988426656464904) (lf 16845856939) (lf 16845856939)) (node (lf 138003542139091) (lf 693635711039127572) (lf 138003542139091) (lf 138003542139091)) (lf 3252619)) (node (node (lf 1319071) (lf 9150512885654113337368) (lf 1319071) (lf 1319071)) (node (lf 5704851525) (lf 909815645750247450) (lf 5704851525) (lf 5704851525)) (node (lf 1056849) (lf 8781388851895389683734) (lf 1056849) (lf 1056849)) (lf 3391797))))))
set_option maxRecDepth 524288 in
private def p34225 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4400987b508920d64418877d0f4604a418b8f9a86c700ec0fe83630891146e28f851b0c010d8e008800f106220d43be87810f461eec1b145f5802200542b385730aee17d4003800900ca36bc76486918a2213e22fac21d023e00fc0618011002600e4048809308ba1a442fa86fd880e20943be883108891a4614d87d90cae3a5c291c3f9001a148c01b46578cf61bf22fac011002a3b146d78ec907ea038c291c53709f50f76072800c86330ac40d08169023e004400a80131f1e0f7434085230e863e340488093050e117418c84070bea0a6c7368e77181e39bc32083f50cea12b42378625050a1b941b986f903d6195c56145f59d9e39746d782a301c60c243b8838505e50c66008800f10462094414877b0efa1e0443b87b70f4a05e4094838d06321e847cc87790d21175619583848a47068400a80130f06101c7c685f50122024c2ea829b108e113429182848f070044007882510521df43c087b70f4a0d8e0bc8129071a0d8c7b58579916e20121eec567043a068408f8011002a004c01c83dd0aea3e340488579080a00dc3c1829b0fb200341fb8e6e8fb303c40718d988f071e0c1fb8ec68f073e3400680f11d9115e60488579053639b41fa8e6f0cfa1f722bccec507ea3b1c76787d90cea116a1eec5ad0ace06840088015001e004c2fa8407105a1e0c3d4812b0252173c290851d0af20f7442d88b71ed517d67c680910bea0a6c423867d1cda0fd43eec7dd08b5211e7468e8f0cee1bf61bf82848beb3e3476283f51d8e1bf42fa483b8ce618923eec4ad1ced1f6676386fd895a3b3a18dc03d03961dfc7a084990342030c00a801306363e3c24985770dfa01942ea46fd8122175414d82a11d3a1db474f45d59da21db4767431b807a1f6418d452386fe39e218dc31b07360f747a08013001e00440fe80c7093200f401d81cb043e3e4429184410d25148e2d68013001e00440fe80c7007a00ec10f8f910342088c241803b019207f40618015001e1f743c087a5025614642ea8523107517d622d86791da1148e000800900ca019c769864108350c6e7a085ad0026003c00881fd018e126401e803b0396087c7c8831b063206847cc8f6b036a1e3c3e187c710aa1e143c4880f107a3e1c01e81cb0efe1de42fe85f5007a00ec0e580c90186005400780131f3a1bf43bd88770d223e3c29188470255148e24685730a453e7622084668eff02a43c9877f0fb6088a7c7cf8d0122024c7c7829b054239d27a0c03d03963e741c68f40882b0fd420a4f9d893200f40e58f41001e00440fe80c7007a00ec10f8f6b0f1e201418d83170342030c009835906c63e6e37d82f5000e03c407180911b6a0a6c6cc4f419e8205e27b5c7c1101a3daa7ccc7750b720f940da880f1f2f22b43e14f958ef21bb47c9c3e5111a223c4094f91872e0a4c3f987f70f0a1e2440787c71ed73dac7c34f8f9d9a0a9423a8e609f1b01940338ec6912b0a9410d47b582f21eec3c0883508911e86008800f1f0e2034407878f0f0a201442a87c3036a17bc2fb85ad0b6e16e47c684070f420d8c0bc88950f691e8637d85230f413e3644a88228a3b148428e85790c02216c45b886290773e3404945d58baa123428e860110ca1e1441d84670d253d067a087b69f1b11743494f8b80ca0a6c04847a18d2604ac43b88a70f413e2609487a50f021f741124f8786320c6c1f24f8586160c3465c4f838c6218927c0c0e300193dfe45b8854908722dc4214f7d8fca3dee45388769ef33cec2234f7786b20bd224cc499007a3dd615a8f739e823dbe3f3826e972709bc3f288958ef621dc3494499807a00ec0e582b5043e0c6c18c81a1018e07f40618011002a003c0098287072e12640da87c30f8e1e143c4880f0fee0f9414b87750ef22e4c04c845d0d161f6643b877b0dfb1f5c11145fb862a086a24cc1cb007600f415a821f062e0c6418d8f6f02560e5c009800f03fa031c14380c9018617ec2d683e5101a203c3c78785112a1fcc14b82230fb21f6c3be877f0f6e20c43c9888302f202a41ac83610932148437e4f7181e2038c66244998b5a14640d08011001e126436186e91ee20bd40718cc1198e1ce4320872c9ee3024400382f49edf0ad401e88478f4a1e043ee8222893317bc2fd85b707ca111c40b84990f1a211a7b6c7ff10021e143c3880f0f8a0f947b5c5fb0369087e10f81291ed31f747b3c8850f493d961fc8f6381e200327a7cf4f080d20ae430882a9ec30ad41394f5f804602e27aec82d04e61fbe3c187ee9eb7112479d82729eb31e0c3f04f578fc2102c7aac78310593d4e0e5817901521edc7a8c8a90f213d3e41588610fbd20ce44b88329e9b1f543f24f4b804a0032427c861109d2136442884c9e930adc1374b038dd2090420f8b029e8f0af41134f45883e101a3eac8a70fa93d0e06a802300c202ea7a0cf0b04453cfe0308f369e7b20dc2244f3b8fda20de43088369e73117c2234f37805e0032110c77d0fb2088279acf2705e93cce2458f3188923cbe2058f2d9e2a20c240dc8a710353cae07882f49e530a1c1374f27862e089a792c0e91e4700ac0064f218c463c7e0308f1d8046003278dc06100193c661138f0d04e53c5e3be87d9044d3c5645488248fd3225c3f44f138a7213ea788cf071e1f089c786c7e71e1722a43ec4f098916102a783c2b704e5) (ReplayFast.packedGroup 6 0x24c1438e5d1cde303c72683f7001a147413780a1104a0c9c11781eb14fe112c53d451d8fce1fac3be87810f461eec094817904ef0c5c7bb4165893201d40d081cb01360594033811f0022005401c827682cb05a408f803f007600f40618011002a00e404882a302ca0c5c09487a30efa1edc0bc835905e60d1c1848da517921e4224cc0750342030c0088015002605bc28e80a10932000c003800b01e2038c0488093050e1174423857310aa36d2423cd93056236fc6d78dc91b4a0ae433c8dc70c7e189410782328f27157c43b44998f2615cc28e80a1056205bc2b380750342072c0b4811f0076026c0088015002600e446880010012126472e8d93181e393473882b909f239dc285863f046e0c7c193887703d60454173897c8933072c0d0807502de14740508793023e00ec0618011002a004c01c8847062e04a43d1877d0fce20c424c8271088a0a1c22e80989a170c2408a4c15978a0fca423c09b02d2072c0d080750ace05bc28e80a10f2615cc46880090002047c01d803d0186004400a801300720bc442383090132117424c82b105721114418877d0f4604ac28c84fb1b56378431f823691a3047c0618011002a004c01c809101260a1c22e849910ab111479d8270908f0bd41788805041a2344423479380ea068408f8011002a004c01c879300ce39bc13bc8551b7e30ec754830904ed215617a82f1073a21523c9c16f0342072c01d80c3002a004c0488093050e1e4c412831702521e8c3be87e704e23972412c2f5073e39bc23a82aa8f2706840618091050e05bc03a81cb02d2047c01f803b007a026c0088015002600e40b2831702521e8c3be87e704e212623c8c32707e5059617a82f1100a0c2410682fd14ee25cc5e481648a3b05bc0d080c30022005428e8007001603c40718091050e1e442b98dc08f23159c0e58011002a36bc6df8dc904d619e43f3845b0efa120c3c880a88a3b05bc03a81a10396047c01d8011002a004c01c851d062e04a43d1877d0fce09cc24c451d8a3a15cc4128009000205bc2b380750342072c0b4811f0076030c04d8011002a004c01c82f505e2201460a809908ba33ec24c82730f261f9c2418493091a1df43d1812b0a3213ec7298e951cfa18fc20d4cfb86160bc260ac03f007600f40088015002600e4143808b182a110405487910efa1f9c1358498982b29e44c08ac1069a2a0e10181658ac60592423c2fd108e083427c84fb12e6155443bc20302c91476412806702de072c28e803b062e04a43d1877d0fce00541398ec68a3b20940338009000216b40b78075039600ec06481fd0022005400982f110ee39447308c1504e61f9c3be87910f4602a409584830ba2146428e8e7b0c8a106a43bc3091b7d20962d6816f00ea06840e5811f007603240fe80c3002200540098091050e209413587e70efa1e443d180a9025604a418b8a8307ea0fdc1fc88770ae632f62468eda90ef21dc7374a838a3217442418567001a32f45418573091a13ec17a82f1108e394c01a8e7c908f0e7c18482fd1bc62f444234cbd88b619e41788dc9061239e2541ca8310ef0bd443b82f09507394460a80350a3a39ea43bc39f10ab0c2417e8ddb179e211e1bb83f2904b004400a801300721262402c1ff078607aa3c9c0a9088a17d63c888a9106112666168ea31cba36bc18482f104ef046c08a831f04ed0c6e05482bb86c6209a10fc6730efd01d615d803d0076072c24c81a1023e004400a800f002600e403a831b0bea201410f8793014201cc3d08cfe900b004400786fb1ee11e9678588308f2700e4009800f0022047c0d08499007a00ec0e582bb0bea01d410e809b002a087c05087a10f2600343d280368fbb18f431247a5801e00543c982b10076004c3208cff0cfa1894142828106b205e43db877d0f4604a418b82f1042633823d0c4490f6a20c41ac877d05ea1e8c18b8128843f004c0078011043e0c5c7c282f08f270fdc67f477b87363e6218dc2bb039612640d0811f002200540078013007217d418d80070ef634223c1c6770eff18ec312477b807a00ec1bf82f5062e3e2218dc011002a003c18d851f81c632fa18dc11f0022003c00980390a3e332c6778b9d0635147e01e803b0a3d17d665e8b8f19be038c18dc30905e2046c08a832304ef157c0b24075857600f40e58499023e004400a800f0ace01d42ba85771ee233e413b807319fd09de10e809b001e00e413b83f7063200342418037095a0c6c15e877e8a471f6c1b1c8970f250c6e2918d0c84ef148c68540758ace0aec01e803b0396126410e8169023e031c0fe809b002200540078039063610fc2b98f7100ea0d8c0048277057a34247b8837f05ea1ca43b684fb1a1909de08f8011001e004c10f83171f220bd41b9837f04f209dc5ce81eb15050d8e00780111ee200f401d821d023e00e41b1851f86fe195c17a82b1062e087a1b1c5231a1d01d603a852319f50c6e0088015001e004c67c8d0906fe0c6c003807305e6330c1848ce48637003c00a8d0919f20c6c15886568637072c18d803d0efd0c6e01d803d0022005400780130906028410f831706c6147c0038073197a0c6c66f451f863233e21b1ccc319ca038c18dc30905e10c661fb867d08b50aee01d81cb0932068401f80c7019207f4061809b06360ac415e82bb01420c642fa83630342)) (q (ReplayFast.packedGroup 6 0x3a5c2b98e8e86770e2419b82f8864f047c04d820302be21dc2a186050c16157c2b1856503da2b145658a130eee0434550833f021616bc2d88ac1159a0ebc1f981c50762023c543839105f30bec1f287ff115a203a085c7770a0e2144082c78511361cca03ac1cb02d2047c01d803d018e07f404d8011001e004c03a8743020a0cd41f483ed1a1e042c4b9834d069225e44bd83931f0e2f0c1c2826705f220047b6878707721fd44bb829304ea25d2085c3ed07d20cd41a7835306963e2453a8a7314e20e141c9826705f220047b6878707721fd4537829304ea29b2082c1cb023e00fc01d803d03fa004400a800f002600e44db8105021632fc18681a10a3d059644b87b8821700e401d811f136e072c01f8013001e005400880c303fa00f403a810512fe25cc06381650762042c28d830b04ba09945e086470cc20c9c4c6897b06760f643bd89850e1a263a28dc0390026003c00a8011018607f4063803b007a25cc01f897f02160ec44bc83930a360994330898d067e3dda28dc03b12f20e4c1d881a1018e07f40618011002a003c0098f8b1b5e0d844be83bf12f60cdc7bb410b87ce146c184825d04ca191c32f8661131626343bc8f9b021626141ecc54d0b66141c42888530f0a1e1c44d87c50e6e0f640da4f9b861222fc0d081170ab63e6c0328093001a136c01a84349f3739741b08f99878a25f228dc8bf0342045400380911f32024a0b2c039007626dc0d080c300220054009851b02ca364c1828731981e0fca0b2c1a11f160c2418181648a3700ec01f897f0186004400a80130072146c28f8d928a373e2c28d82a302ca147e07181148a370264048821b09b6019c3158ed30c1610f20b2c74302d230541c2836112f904160d0811f0406057c43b81050a86157c2b18565023629dc5628acb0b661ddc18a82650c8e141c428878511361cc203ac075039605a408f803b007a031c0fe809b00220054007801302ca146c1f48d0f1f36147c4b98cf10492338228fc00307da0d3c1a9834b1f1229d428f821519ba190c11a4f9b83423e6c4b9834d022a32e41248cba9f370fb41a7835306963e2453a851f042a338228fc51f0552337413a86430461147e10c86190c5e0ab467882750461146e0b280750396047c01f803b007a03240fe8011002a003c0098039136e147c28d8fa312e625fc7cd89751f4e3ea41858cb89f530e5c08589850b6606d43e2878710a60c541328661131a15342834f9b800e3ea41068f9b19de337433d8fb29f53072c08f8fa312fe3ea465f4fb386f23ec616082849f5f0ddc19382ee9f53002c0d0811d0ab634246788fa919c2093410784391f5b19143124fa987ce19ec33682ac8a3700e4009800f002a00440fe80c9007a00ec01f8165023e26dc28f81cb0a363ea465f4fab8cda1aea7d4c1a11f423e7a4fec6430c49146e1f581a1023e057c43b85430abe158c2b28559023629dc5638ac5159616cc3bb89fd150e0e5c28d49fd841a338228fc1cb0a3e27f27d3cce11f4b18c410d4fa3840604124fec1a113fa3e7c7d08cb917060c0c1f94fa1861233827cfc115197d3e761d2820d17160fca7cdc3a5041a0aa24fec1a1023e21dc4fe85430abe158c2b28559150e2b1c5628acb072e16cc3bb851b836a1f0c3e287850f0e2194429851b0a013e1e1c98f869f33136c08e855b0b8610d421e86370cb2198438986250d621dac33c847a820b057c43b81050206158c1c98aa09f23080c1f941058406057c43b8103020a158c2b28aa1158a2b2c19f85b3036a3e3e17d87c51f1b227c4004f6b8cf618924fec2031ed6057a4dbc169013607fc0f58169136e05bc4fe4f89871a0cd41a78353069629c45398f8787663dde7b682f89edf189c3124f6b840621dc2af811b1e830e941f94ed38c5e11ea6d1c20302bd27f61f5809b03da0f3430285e10bd621dc4e180a113f9343e0ff81ea9a1b19b431249b787d6026c0f683c3079a18142f5887713ca02844db4bc394ea0d4c4be47c98f920f943c5881491a32f0c1f94847983e0fca3c9c1790a3a09c23c8c1150f26046a3c0c6730fb912665498a8312ed05960d080c300220054009816500ca024414d849901c6364a24cc011002a004c6c98e7906fe20920b2c0750342030c24c81650006001c00580e30122024c3c080e3002200540098d928f0311740e5803b0f22111c41888350efa1e043d187bb025205e43f5c31706b21e823c8c2870396004400a8013108e36bc3c883590f420c5c09487a30efa3dba3d0c30b05dd1e460bc826b0a3b1eec44287ea82cb126403a81a1039600ec0b2851d0f4200ec06180131a1a0c5c09487a30efa1edc3f3883102f20d6417988d1068e0a1c1d2826f1c9630343c84d0d81860bd4178835902f21eec3c087eb106a23441ce83590022004c143826b1cd63644606837705fe0fca28ec165093201d40d081cb0076026c28e87a181421e8253dc8310891147608f803b0186004428e831702521e8c3be87b70fce20c40bc835905e60d1c181830911a20a1c1378da3064e305228ec169007a030c00882f505e20d64402830905fa05e43dd87810fd620d428e88d181321174223451d873a0d64143820d04d629bc1e08c1482cb005400981650a3a019c7374825861a0bca28ec165093201d40d081cb02d2047c01d803d0186026c00a80130122) (ReplayFast.packedGroup 6 0x40048a7919a90a5e43b85590aca158c2af86110c1629f43d18cd517f6024c152847b0896141414b854494fb33541068090936f21dc2ac85630c2218144db8a7d14db0004004807114d929f6101815f10ee157c070811b0ab215943028197032a1d5c3b9863b05ce1cb24dbc8770ab2158c2af86110c0a080c0af89b702363d0466a80910002002453cc06714db12fc261863d083121ae08f88770ac6157c101815f018627841e78f9110d6038408d8f4106221fcc67049e193c2028404f8a9293c32b0c04e8b1490d721ac4dbc0070f463e4470e82a319a921ae08f88770abe080c0af811b0406057c7c883111c391e8e0488cd482f7047c04d81ff0f460f440bd441187ea1044006485380c632fa0c7c3371f0d05ee0ff811f0136343c0c7817b02fe0bcc1d383f28fff198421e418f8026003c008811f031e030c04d8d0f03fe3d047c287f380c602420c7c11f0136343c076818e86771e34437418f801e005400880c30676026c08f8d0f03fe07cc0c785e10fe51ff64e989cb04a227823f9c19d0fe3018c7cf418f83fe062c0c787b70f930e7c1f947b781223e7a19dc1ff023e026c01c833b0f470fa42f681f28f1f000403782d505b618fc11a47858f0e22723bec1af0c021f0c45688648d0f0e4c7c781ac867707fc08f88770c0a0f440f942978d0e169c14b8b2b06762cca343cb2d06762cd22a2cb5116522cc43bb833a8a0b2cfc3bb8b3916762cf415fc5a7052d07063e481ac821322b43f94075823e00fc01d803d018e03240fe809b002200540098169039601d40e083e907da0fc468782bf12c625cc1a6834906aa25e44bd898d0eee09440b987b70efa1e8c0958109038613a62d285c10b8e26244c282978b9e13a2084c1fd018e00f401d803f039601d40e0809b023e05a41f48d0f057e25cc1aa898d002600441a68979069225ec3bb825102e61edc3be87a30256151c19a810903d509461d9833a821300f401d803f039601d40e0809b023e05a41f48d0f057e25cc1aa898d069a25e44bf896307e20fb419a8011002a00e41c88395071225d44c78bc302e6119c2e687b7130207143be80870f4604ac2a38109052e2612084c8bf07d2026c2ad8109001a14044bb80a11306135420889b704a210ea280c27504560b5215fc3f107da0cd40b4811f002200540098039069e0d4c1ab8a0714ee29c4540856302c2043c53e854d03d60e44536846714f20a5e2d7810a83d71ddc17d81050ffd070603a81cb02d200fc01d803d018e03240fe8011002a003c0098039064e07ac4b1897312fe08043c283e703820afc0e185c70b9617344c28981131e364c106897507320a5a15fc1c1039600ec01c8013001e005400881fd0192031c01e803f02d201d419381eb12c625fc4b98113130a14044ba82bf1302141414bc5af0d0e262c270865f0df21a0414b42bf839600ec01c8013001e005400881fd018e00f401f816900ea0c9c0f5896312e61e141f381c10a0225d408383b1040225fc45f811f0136172c26d81c5011200342828545130610444db821d045612647cc8269052617a43f884c50f1e1afc3fe82be8a8b02841e784988a0b00e4009800f002a00440fe80c7007a00ec01f8169039601d419381eb12c607043c289730a0225d41c58f988a03041c0e5897f117e047c04d820d04ba099432a865919c2021c006803504561264050898309aa10d430284bf098a19d431244678402172c04781c483831e141f381cb007600e4009800f002a00440fe80c9018e00fc0b48075064e07ac4b1820112f207040e185a50b82171c2e585cd1312119c4c241c18072004c00a801103fa031c01d803f02d2072c03a832703d625e43c283e7039600ec01c8013001e005400881fd0192031c01f816900ea0c9c0f5896304022a1c4c281c1038a16942e085cb0b9a2624233c981131e2b043ba8f990e8a1d8445788b10f0e1e24429883d0a0a15cc23341c1839600ec0f580390026005400881fd018e00fc0b48075064e25fc08f8785079e1264050898312c608040e0886b1f3113a62a284e90c021404566c86510a322b4428486b89aa0ec41e585e912f6185c19d85610eee26323c5c78b10d61802560c78503d600e40098015002207f4063803b007e05a40e58075064e0e247cc4a878f0a072c01d80390026005400881fd018e00fc0b48075064e07ac4b1820112fe047c2e3855b079e12640508983107f13543e2c5e90c2d1e160e5803b0072004c0078015002207f406480c7007a00fc0b48075064e07ac4b1820112e61e141d38a870386172c2e6883f1302263c4ba83990f892a1e18687848d0f16bc3438296936f104401b483f874e083439847858072004c00a801103fa031c01d803f02d2072c03a832703d6258c3c2877b075620067d28d928f0b072c01d80390026003c00a801103fa0324063803d007e05a403a832703d625e44bf897312c61e141c383ab075e06fc4ba898f0f8a260426d87f519c210f432c821a8feb150c2b0855b131a261419f85b102151f162da8689052f0a5c23587f90f7321b441f478583fa031c01d81cb00ea00e40098015002200fc0b4832703d6258c3bdc20107e5147e10081c109aa25e430b85430ac2156c4c68119130a0cfc00380e5021602542d389890896166a28dc8a90f4507ae0b4811f013607fc1e881ea87b3))) (q (q (ReplayFast.packedGroup 6 0x42c4e185b10b5e271c4dd844b08fa11ec044808f0d562b0410d84e9830638720ecc4d5013a07f427489c50eee095c4e081d90b82171c4e182bf137d066e01c8013002a004406480c7007600fc0bd818f0202026c45f897903360f3c343897b0b4a147c4c645a5831e08040bd803b018e07f400880130eee1692343c22905aa0b7413186330cee214a2d2c25112fa151e1d083f28a3f080433083f304ca18c41d5821a833725e4100811f03fa030c04d842903360ec42a1860b0aae15842ad87f5130e26344c2898f0eee0cfc15f83af021626240e185af0306061c5608980876313541008257130e13a44c68777076113a626a87fe83b308043e2419b92f208040cd898d067e07642a186050c16156c3fa8119130a263c07083af038a042c28f85af08cf119c4c041d984ae07621d8c5e909d2185a193c20107420a5e1df83f284af13543d141d992f208040cd898d0eee0cfc26a89870a8e07644c2810b057e16943db898883b3135410085c70f89066e26a85610ffd0406100811f03fa057c43b8a83021a043c08085430c0a182c30885650ab2066c04e81d905e60e841e08f9083b307f44f08b171632237c5868b1d067e1ddc08582bf0b5e2c6c589844b038206dc23e41c189ee166a0cdc11f10ee15642b2820102be043c0868a8303422b1c562832715422b2c0dc833f0eee0afc7c88ac907620624557838905f1063e0bd8075007e00ec01e80c703fa0044007818f066a066c0e0899b14ee289c1a7835703ae2bc40ec8b0483830cd41a6835306aa272c4bf896b04ae27c20cdc18f07d20cd40bd8075007600f406381fd0136004400a800f002600e40cd829712e6259404e81d7013e264c4cf83b903820e341cb8999132209d44db43b989aa1ddc3bc89a9134e1b8c32d86f6852f0fc41f48335023e07f404d8563069e0d2c1ab816107721a1c0eb809f0efa13544da80e10f1e0a5a4dac4d51c3a10f44d6c62b0431259e07182f08efb2bcc58381d914511a1e503868714e10ee60fe83b9013a075c5748a2503b22bba1dcca0714e22a045398a6f07261ddc1dc81c08337063c19a817b00ea00ec0638011002a003c009834d06920d4c1aa819b0efa32fc061809b12ce3e2c6c9496787d20b541248d928efb07f42a2877d013a0ee44b1897903b226323bec97712ce26cc4e2825783ae07661c98777038106b6050809f12ed066e0c78353069a01d40618015001e004c01c8a87022a0474003819b012633520cdc55b09b6387412b843c831f05ec03a811f007e00ec01e80c903fa004400780390336063c4cd8a77144e21dc0ec85430abe159457e8b050b661ddc3be418f833605ec03a811f007600f406380c903fa030c04d8011002a003c0098039150625cc04e809f1326267c0d6818f197d1fc61e083f2831f00540088039023e2a0c4b9899f1afe135446080630126063c4ca87f107d60f041e38199132e17742de81270c2e155c4d147f18fe60e94008801315863e2c10982db0dc22cc20c7c9650022003c00987f107820f1c4cc818f132d1fc63f980630126267c3f881990a031774188c44b035f1b8c26141ad89aa047c541896512e606b466a80e1150e045c2ad850100de01c4594899d0b6e06bc3e38789107a11ac3408ce1087a0c4431582ad042d14060708500835b047c54189ad035a038403185018a02045a4d6c4d5078e265c09389a30aae1e8e2068434835b047c5418a6d035914062ad84d5052f104421a41ad822a001c53c87a2833705ec03a803f0076031c0fe80c3013600440078013052e26d40cd897f12d6027404f89b913d62ce42808b8519722e0c1e781ad166a0fcc4d68299073e0b5411487fc8a03231c0768500967325ac46380e1150e14041e78b35835a3e744d6450180c61fcc006819509330f04280419b936a05ec0088015001e066c24c8cbf00c60dd458ac0ed03291ede2ee861689330a5c4da817b033600e40078015007600fc08f849900c6004c67083150f6d12660708117013606540cb83c1162a10a624c8982833710a43db89b50186004400a800f0026066a599c2b504463c347b0419b96661fcc65f41998336001c0cc4b33841a0e9456144298f6e26d400a800f002610a2598c6db0c4910a606184291f412cb65c883f2965718241f94b298b8611f258ac5dd09aa156c20884bf08760fdc22786558caa214e32c862488531fcc10683a50e610b3e2ee84d507d616f42258617098612fc21482cf04c51ede3db80ed13691fc6008801516291266050809f09311ede14b89b502f6004400a800f0f6e2a1c42983c503291ede14b89b502f6030c0088015001e1fc454381950f6e2c561cf8bc907e52b0e5df83f29583136c20885dd089612fa543c0e10229260e4c1809d137926d603a8011002a26d46bf480f901e0f924dac0e3136929e670e8cd517f214124dac075002229e44da8013061635e253ec3c1078e0bd253cc9b500ea00540098a6d862a38724dac29700ea004400a89b48fef1ba43624293824e275a0d6c397035a1f1c3c487f70526099c4dbc6e305b526d608a8d7e90d70ad4111454592f602744da450585460fca14bc17b00ea00fc06380c90022005400780130072047c43b85590ac61844302820302be07f4061809b10d626dc1d883cb078a0a5c0708a6d03290a5e43b85590ac618443028e1d052e) (ReplayFast.packedGroup 6 0x15863c687d28a9b3e4c377454786c209c22a2c6410c4904161cd85b90ec2041445545438c6a1892281c0230a05147e039800c8a0701ac0064501911e1f8a0dac1fb036913a6073849980c60032233c89f0f59114640883e4885318ac312441b83f6054c06984138f5a227c3cc44118c5a11ea1dcc8b710050ec643687b0875f18b435a4399857e218a1cac7890f350afe45b87cc836b054c15f81b487230c341c3c0e3067f0cbc178433782aa037c0a143358c021cdc3c28866809f000c18a8631022a013c10c43118c621c4a17cc78d0f3d0ba63188218859f0f944088787113a1cca15fc7c3115a1eaa12bc7891119094635e861b0d710136026800c845703a47a5421580e200320f5c0ed00190766045800c83830b9426886ee833722b4455418f8a06214444d418790c220820c2c78d0f6506061c0819a82f701a40cf415f87020652087c63d010d04363f08f550811042e077810180d20032064c20d04b90226044838f071628ca044ca2d07322952043c3f5083501d626d8434807b00fc01d803d018e03240fe809b00220054009803900ea05ec0c78101066a043404389731336027404f8993133e0ee426a810f1342057c2a1860b0aae15844d189a9024e0afc4cb89a5068e042c2d7899d089611f40478089042a13a45604087821a0cd408f81fd01360d341a48355030e08ac04f8087118e274c4f589cb13e2049c3bb89ef0ffa07640c0818513da15340f5839513e617340e041858b8e07020c0c185030200320e0c3ed0402259c0e1408786aa0d241a68335023e070412b808704a20ba44e78a050a9a07ac1c889b1059e0e2413a89e6859f0fa44db42518aae1df2043c35506920d341f683e9066a23244e689d713fe27e43bb854d04a207ac4f28391010e26ba12bc519024e0ba44eb89df0a9a042c26a87770b5e0b3c28089d4838308042e3855b107e0d541a4834d07da23244e689d713fe1ddc12881c113c908ae04d835506920d341f683e9066a07f445f897912f626343bb8251178608ac4c2854d03d60e444ba8087893209d416a82490552021c00681811c3908ae45f809b069a0fb40e0c1c10b8e08040e181850302003424c880083830d241a68966830f0d2408681ad0a8a260c0c3809d024e26e44e0855704ad061e08681ad13060d242a28355069a0fb419a81fd12fe25e44c6877704a22f0c0c389850a9a07ac1c889750382155c4c382bf021626242d7818908cd070626a825703ae261c15f8988830f06b44c1810f89aa08042e3855b0f890436100811f069e0d4c1a58187021e2bd40938aff0ab20432087c34b069e080408f810e830f0d2c1a9834f0402047c53b810f8ac604364b381608203063c0bd8075007e00ec01e80c903fa026c0088015002600e4080810d12e6266c04e809f1326267c08783a704020ee40e0815f0aae061a0e0c3a709aa08042e3855b0c2e178c0c3c9a3024e265c1e383f2821f26544cd84d511820ee408789a102be150c302860b0aae15844d189a9057e0cfc4d2810b0b6216bc4d5899d089612fc261847b081e1b6c0c1c6ab0c49057e4d084d503ae095c4d282bf1345043e4cd855b1336135410085c70c2e178c4d18127132e0f1c1f983ab042a20040dc8e1c821b080408f81fd0136057c43b8a83021a043c2a186050c2215942ac8a7715e22bf45828aff013a027c3bb833f057e2bac57d810b160216bc1888af88203063c0bd803f0076031c06481fd0136004400a8013007204040c1897f013a027c4dc89eb0382061a0ecc413045600da0cdc0ed05e9061e10083cf07e60f3c1d083ab075e27cc3ba87fd04520bcc16a82dd000e1b6c14141838072004c00a80110192031c01d803f02f6063c0808201023e066c1d3818303b2181430585570ac2156c3fa809d023e07f404d8429118627044e289bf024e1ddc2a282bf1386041c0c341d983820762174c9d9024e2802167c12713b20afc4ee422f81da067a0ecc09d023e07f404d84291186095c4e081270a8a08bc0ec89be85271804566850683b313540eb89c3057e1dd43bb89c70e0627120c1c18303830e9c3ff418383fa026c21483b10c0a182c2ab85610ab6261c4c689850eee0afc4c482930305061e0ec818708a20702149c107117e0a4a0c1c3a70ef5041e1d38201020e060c0e1429389aa0b3c0c38292859f13541d38201038a0704033829388221dc4262422f874e08042e381130386071c03182e903b31044006822f006d075e1008546833700e4009801500220324063803b007e05ec0c7810100ea07f404d819b03ae027c0ec851f0a86155c2b0855b0b4a0a4c1678687064e002c17942cf84020b3c4ed8a05066e1ddc12881eb13ce0e1c3f842cf8402049c4ef89d90eee0cfc17c82bf07e6042c4ee85af059e2752149c8c913f61a1c14945a5918a1e3a28fc11f0f46147c2d2877d10a60f1c11486e305b91df62f1840d0efa0fe42a048538402214c4ed8a050eee09444f383a10fe1214e09389df05f21ffe10087f5879e0fca2a3c5c10f6d0be619f8777070e0be228fc20111921a1c4eb83cf0a3e27fc3bb82510a8e27923d1c8c5139a1df43c7c9cf024e2724343c3c70d0d1df626a85e3081a10ec26286350cb22cc22d2c3cf0a3d076604e811f03fa026c21489b309aa07642a1860b0aae15842ad89c1138a26fc3bb833f057e)) (q (ReplayFast.packedGroup 6 0x385603280949a1f1e2c45181fc980300d411a4bfb80c606dc04b4bc3836e038408d410b8046042a5e0c2b710a52e663ca80a8970b009c0064b51839626ee13989bb01512aa655b8aa9024a25f25a7c07305052cfe033800c967b01cc1424b3b8556024259cc48d0df92cd6374848b169d1a26344826e931b0a6c10b4863931a218a598c24104452ca61fa8b04964b0a8423e49b993721112591c6710c492c7623a82a89637072c0544b198482089258bc2bd04452c4e3388b04961b19c4150806505012c1e3368b058c5a189209ac13503dd2bf641b8446820303b40804afb8052003257ccf3d0fd92bd601089dc910322041374aef84962bba579c66d1f052bc6337806708ea115a577c02704652ba63178624959b16ec2cf4acb80da0032563c0e306120bca562c035046d2b0e2ad855508292b0620e866695430bcc1788359062e3c42543c48b08892a0e2f484bc95032fac1f94a798ab2059a539c0e31b5527ce21689f3138e105a538c51909fa13da537c6330c4929b6324840293330a1c4cc48a9915209c2085c3f9021528ce31e841694532e641f94a2598020fca502c70d0eb1280630786150402081423d809293f718e44fd49ff862e08924fdc24d046527e60748e14931f0a1c4c749f38c560964216866693e3107428c8418937326e441c472f8e5e1c424f6c015191127ae3f7888893cf107c4f2c01f1b35277e158827293bb277400a80111b252776646801f18d9276e07882f293b3024c1d582aa8a1f039428784f8913b107444e49d78ace146427d49d586a6097a4e9c01d1b49273e75582b51aa92736415840a939706ec0ca49c9870221ca4e3c4d70de92716374865093870d6443949bf832e08040de861693771e543f649b98fde09ba4dbc345067526d615c826e93671f441f249b18ace11224d7cf0d04dd20263e8880893570ad411349a99e1e09ba4d3cf4d04dd26960aa805c934300840098c9a933f0d64177499d856a09ba4ccc239042d265e2468f2f088926563ad86929327078c3c4437b86da0bca1b8c37106f50c3e187824905d10dee1bd83f29323159408c498f86b209c244dc89b131b066c3b04987879207ca4c2cc7f002a37d24c1c30d111d227644e841693030c5c0c0497f8a32120c04348b785a208ca456c32d030122a6143821a914f19cc1fa863d1f05227e185888e913b120c222488f8702221607682f290e7018c07081b7033913a61fa84e890e3118c222486d81d20bd2274c03309d12186246840a90331bac405c25710cd04163ba8104836b153c0da41ad835a260a3d1c07111391cd62a787a289cb03a427243fb8b5e0fea265c77509951cce1a68f4083f31ddc39a41b383f206ca0d8c1f9036107f63bb873281a707f406940cf83fa033a377c7790ddd054e0fd8152829f07ec0a7415183f605423b0c7750ec11d8e3ba87628dd71de437547fb90321fea3e5c8190f951f4643687d08f7f202c3df47a990161ea23dec8610f791e9e43087a6908b223c422483d911e20f242bc89f10ad2176456885c900f22b4403485b916e216a3ddc8850f7521be454887290d3229c438460190de1802433c8690c012196433860090c72194300481590c618021f2c81507c9204e40983e483b707dc0ed41dd83ee07720efc1f703bd03460fe80d083c307dc0f0478d87f21e323c3c3f70f0d1af60fe86bc83831de40e040758ab601d2064c34d019125ee26d8b2881bb081406e40db840a036a0e1c2010385071610081c488af0fdc22b41f383fe07ca0f7c1ff03dd13de1fc84f689eb0fe427a441987ea106220bc3f5082d13e61fc84f889f70fe427d445387ee114a22dc3f708b5059e101816682c3080c0b041638406058a22ac3f708a911661fb845883db07fc0f641f183fe07c2464c065119110e61028438820f1704083431980e60c6219bc025066d205e3ad875886770f94300833b102d203640683e492f30f9440c881692eb078c05c49738c7a12e4017808692d7018406a809492cf039c0f1817a8feb01a43fa44c7857a0ae475244c1898e181c26049658cfa1ae24aac1cb1529250e1fb86b8923701ac161802d0181237e037837d050920060188800919319c41508282918f3cb422448c5858600b411b46ab87ee1aaa461c06b0181230620f8402917f18a431248ab862e14643f0479590c21e5244ec59308b5225e5918685164922361218aea9107102c440cf150fcd214e20586c5107f204441348219e9e089a408c8971105200e2bb84488fff00ac3ff4801865a051a0a5c14b13351ffe07381e3028d1ff618b82f48feb00ac0f180c08fc722a444047e19eae089a3e9c463051a1f367bc82708f8b24fc4aa80a312351f0e32182dc8f671ec449080a312851ec604f80a115311eb64f089508f4707e407c834102a51e7e38486248f3b1b14222879b906e221a136cf0d04d9139619482f5078604f221cc4e501b510de21b861108711e3e26d85bd0c2d1bb63bc86ec838f08040e3478d81e213ea265c39b0ec511ae32d865d00b50fee1fd84cb08d51e2601580b6873318041cc81e08d230fe407286908f0f019c22a477d821a08921a1c0650019091e1a182468ef7019c04941b581f216cc0da473790da1e7235ec2e509a2033a0f5c06303d51ae631485428bf718c42fd46ab8cfa1892343c3f50a8916961fa80eb1e25) (q (ReplayFast.packedGroup 6 0xb3a0fec8a503f91d763a1860907d61dcc30783ef0ed607fc100864721360d6c1af875d146a40f6534816b15c128d684e820503ea08043bb83450aa607e444c88a1114a0ee412b897921420cd481e816b0bb2175c0e7890b14c2299418e82df0dc61ca451a503d8d7e08140ff8921207a0b7c56f86d31531428635f820503fe42840b58921207a132456f86d115a9428635f82050402242c81e84c914ce1b44530475d86c2183c1f787430ed607fc100909f119e29ac3ae8c350cee1ae284fc16b0b722b8a84ec1ff0402080c4c4816b12e10cd63bb83450aa60cd284dc6bf040a07fc0fa820104062ae44a78b4d149e27a45a587750b720d142a981f91142228c12b903d16921b445a185d909921e2a84cc6150cba1be284bc0d1072a204a4d9c121067226cc0f04f9b9f362afa84ac6090c2a01ac03984c2a127081410083ef05560abc032809288c72ffc5c4846318094246382862496770fbc100820516751f0e1e786df0f85423e48f8d62a11b03b41b582f2a1170da417980070505407626a901ca1130d3c088855f02cd421e15c86c4a10b179c0f74ff78cfa3fda841c67705960a12840c10f0f1e28ca2fac493057a17d226ac41909aa021a83fc45909a6116a367c66d0eca1d6226bc6cf09ae1bda7f2c2c707e53f3e07682f3068e0bd2174c3bf04363f941744f6d89163db47844fa589a63e9427d8fcf09f141f633a845aa0f70dfc80883f320f30c8c18082eea0ef00bc05c4809876e0d9c40481de82bf03b40af507585ae02da839c2050402024a838c62d0efd41be18582e8a0db08140ff83eb017a02e401682d6a0d7185430786250c4e12027afc20503fe3d7a834c99b024629da833c2050406015a832c20503fe00bc25780b8a0c71ae4827c0290c26081430a82030866413c02f50618472417e1118bf4a0bb107402c4fdb81da3f6a82dc5370829416610281ff0402000c049844b0171415e39c8712a0ab0c2c38c5053805a02da828c1b103ba0afc3e0504f87e20994013825ea09b07fc100800d032e2f6c0128b6aa097119c228504987361d82822c6fb17b11e6631a90448f0b07e43c28798a08b18a48225047840a080c11c804300be2d8a822c7390cd13fd63aa8772884b109420f8b748b830d341a38234817f187c30c825507e60a647fa8282817b02f400080be838f01a40f1896701ce06542e081c6a08710b40148416923f34440e58d7891eb247c09088f4a0830e74795503f8c4e29ba7a2c4951e8940f617284d10dd9104e1a2855302a2104c068503b813a0ef40f045c987ee17243b2847aa0730d241148262a06f0d140fe5035804a051a402c0f1206e0bd429ac805078607c429a9034a06f03c41e4813b03e240d62f084faa067187c818c237046a0bc417a83c1069a0c1c1f9502f8ab6155420c502d8c061834261502b80da12bc22b50298e52021a813c645006a3f4c0438557087922de016863f116d409633a84b308ad408e26c85dd0989408623a82a50129407e11a83c7068e3d025cccb99110d407621e8418a0370f442f681f08b7f16fc3b5501985820fca7d4c29b1f51405e31590158c6a3daa803c7e310f13ea61418fa9200d404e14d829d0901404633e83cf078a2cf2807c67d078e0efc59e500d882e021c3c7c5db0f1d401e14d898d201a086a3f8c2830502086c803839d0fe140361ce83f2a01719dc14050098b8e071a803c21b069a085a802c255042d400e12a8218931b0a6c4c6834d043540062f381f08f7f1efc41c4fd3806a3f4a7fec24b1ff93ffe016863f05a208da7fec217074a08627fdc53f02853fe601a80869fef01cc22b4ff5873a086a7f9c5e90ee53fc61d08090958b191456246618cc209927f7c5e309f53fb62c884fa9fd70a141cf82808f1f155c3c74fe9892611227f3c645006a3f9a1b7c36f05053f9e1198fe7050938561508e149fcf0a041df8fe586921f227f1c2850f920a0209dc3c90276179c0f94fe1892617d622485f501513f7e158849301512d3e33e8b4e9fab00b47ea4fd9840a080c0138fd89fbb07fc1018f0e9fb707fc100837d03293f6612580569faf08140ff8fd49a17080410180e31a153f5616180b69f2319047c846d589ae1b5437b4875880e20ac43a4fd38c8a105a379c4e10de53f462f381ec8f5304bc20587a910593f3e2aa8fcd8bc6185a7e5c75705e93f262c884589f8f117c2224fc5878617840c881ee8757018406a896b01260eac0e14fc38ce63f0631988be9f7f03ac29d84f69f2f16e40cd8f9702121d8c0d9836105293ef605f80bb0bce04ec1e4806903dd3eee2b2835702cd3ee618382ee9f6f15940b14fb5837e04527c8c0331f2105161d486250ce61daa0a0c141000605127d9c2c516193ea6032828107820a0a7d3c6330de21b927d2c5bd0b8613e206dc0db01253e8e33a806708e6115a4bfcf510a3602a44bf812e9edf19b47b74159805605647c34fa18f8e06ca7cfc45d0906115a7cecf1315c53e6e0b68a549f3319444cc868e9f27092c11a4f5589063d527c8c53f010d25be50d812112dd2d0652e8ad102d62d027c7ca09151605bc5424f89813e02744dc4f8781aa01627bcc1b30d7a1f1e1ca87c69eef0d841394f6d8aee231a7aac2b113713d3624586fc9e5f10742034f13969a05ac535422f80de08ba788c57706c23d6a787c32d0279) (ReplayFast.packedGroup 6 0x6a610282011202134417287790c2607d430a878b102a1804448884305f21bb424e80d10c8e1924202803908762912082c205040203240b689010eba0f5c0e881cd077a0eec51b8a4108a21c7c5288a5309a200ec20940c983fe041455c80c9169206a41de8451162106a61008105149e07fc55c88e50c2a03245a486f50df2053c789839b0b72080c4f4822d1696154c1a285b30c2a1bd4102894f03fe2ae40fa84510da22c445a182df0bb2132419d41a5913607e20a7c3ef0c1e3f0c3b540c9840604144f4822d1696154c1a285b311ca08045278205129e07fc55c83f103ea0fbc30782e509a207f4789876b039e053c1c98397034a06a45938b0b08361c2c01c804315ee08340648265055618e47b541cf91ca080c4f48205129e07fc55c81d1039a0ef41dd841316222cbc1ad8039008640e457b414f839e1344172833b07ca069c0d5873707621af40e5814e839f0b940ea81d3039e0f9439b83b1146908b62d98105040627a411683390bf916ce08288e503fe2ae406682010c2a1de43ba8b6116923c4c17dc7490dea1be436688be845b041433085f7045a080c4f48201149e08144a781ff157203340fa83e5101e0ec40cd85b315ee010c39a82fb168916ce08286610bee08b4102894f019a42642d984d1169119860ff8ab9077617f638f8b2e8bef08040828a4f03fe2ae41c9839b164e1c0c78945b3840627a41008a4f03fe2ae40fa83e5101e0ec40cd82fb168a16cc2a780f90676073c0a7450187621cdc2a8875e85f71c0478985b90ec108b6102894f05c60b9457b909916910416066820503fe07d484e822d02d60e3449081050bfa17dc2a785510aa62b6c5648ae1048e0bec280897905c60b9453f880d15bd14060ff833d0e0e2a9217dc1ff116a1c0442b424783fe0ecc38f8aac820b07fc116816b040a24841c6909d03ea041453f804305c60d0417d8adf0ef213442b783b3155a1c7c570864b048e1e14069424786820b8c02181ff04020fbc03b807d03463e3c0a982af0f5e081c28082468adf0d04171804307ca15bc39b866085f708140ff892103ea185437a86d108a22b5405e8a9909921ec41da8b59212d04160ff822d02d642740828339068a2ab438f8ae0820b08b40b581ff11b6033417d83b507662a64556870d15c607fc38f810515c1175e30483eb0bad1c3611483f107de183c3b5874906b6097c3938f828baf1dcc16b85698cf61d62228c6150ad10bee116816b040a07fc490861505f60b7c1728a990ad22b7a17dc22d02d607fc17d8aa5213a081449081f50bae0e34228846712f222d442c870d11422b6a17dc1f5045a05ac2eb838d08a2119c84e80f705f6054a450c0f90076054a42cc22d071a05ac06681ff213e215e3b08ae2901b185432f86f88ebf011426781530cc3068c06945d783fe1de43bb8adf21322b8217dc22d03fe05ac84e820500762482167c6790c4908b684e83f1040a07fc0fa82010406287448583b7059e29ac11687030e0228fc08e8a6307120cf407e854f16b615bc515909914ce0b9422884671f1a054c17d8039008a081c3308a588adf010c171904b02a508b630783ef04020b3c535876b03fe28741db82051216233c84e861514d20d142a9856f0df2299c17284d10e92175c1c58389146228fc3858625045a28ac021864b03f222841858395055e01dc069422d87e20fbc10682ab055e097c032822d0509175e100820512160b942a983450eee07d44bc88a5206d15be100860f07de1dac467835b8e921ae2167c1ff040228741db909d071e0d6c53483450aa61dd41008205121607d430a82cf0c8e07e4452897905be0b9451e8a670ad31b4c37a42cf8eea0804102890b03ea185437c82cf14cd149607882f50e521e321dcc6730eb10d6e1c7877503fe080450e83b7040a242c84e80cd03ea1854101871f0e3a290c0a0812106722fc43b686f514ce0b94406831d87720c72066c60903fe08041f582030e861dcc31d835b0e3e1c740a080cd0a4a0d8484e856f02d6233c5328a43024e15a22b7c1ff0406050446d8aad15ba04942b4cbe105de19dc848452583fe080c30783ef0e861dac10281f50402185455c894f169a293c4f48b47165e1dd42dc839b0a92175c19c83bb0e721be45a482e509a20cea066c7430c120fac3b9860f07de1dac0ff81f5040615a42ba856f21461d747cd8775019a05b44be8aa9156e152443288570a4903363ba81ff0406050410281f5040228444808a41149a048419c83bb0a9214945f688591efe1d7c0c2880d102a03340a850a383fe0804852435b8c1e0fbc3a1876b03fe08041ad90a3214b05c40b787451445428e3a1860907d61dcc102820114a6428c4be816d120213442648a510da22922851c75d0aa60d1430783ef0e861dac7cd87750ade15a4850c1f51a1d426e10281ff122e0b9455d4a5383fe080455e816d14a53e6e0ff82011f3525f610281ff122e13442648abb0da22aca3aec1ff0402080c4b4816d12f90d6e3a1860f07de1dac10281ff03ea1854101875d0df2426c1ad8ab9129e2d344f48b4b16921dd40fec39b068a154c17281fd05f206144bc81d1039a28d635e81a3029d0d6e10281ff03ea0d6c1af909d02d62b845718921146a2b7a84dc20503ea08041018a4f14d629a4485897114ce0d6c1af8a358eea0d142a982cf85ca))))) (q (q (q (ReplayFast.packedGroup 6 0x80c0c2867301fa053c4c588dd15ae2b9436e811c829f07fc30a86f90da223640a78ad8830b051406680c903fe08040cc8609040a0fbc30a86f515762b5c0d2875b0eb219e433d8a8309862fdc0178184834b301460381ff040a185437a892304021b0443f8f7b0d161a3422e807f050e02645c44185816e09a403082ad1519051606680c903fe08040cc8185090608140ff8615028a1bd437c8451017a2e8c0d2892501422a720d2c20503fe069405088b9029d06964698fc2828b120c10281ff12462b943a481451536041605e8104828b183c0ff8ae5040a248c46e8adf0406262c60282010562069460386df023b05143cf8aa7023a03dc5de41a58906081410086c310fe3dec345868d08ba01fc220828708a6026466c4185890603240ff820103321854307875b01fa1bd46038adf0eb219e433d8bff0882124c5698ba308fe018483640fd8eb60ee2066c0c903fe08040cc82050c2a23dc0668a1f0dea11443688184819b07fc1008a1d142206640648c050c2a183c0668c0701fa288c3a286830d0a302450a8a090eb219e433d8bff08fe2fdc04581a50906124c8368ba2834b182410281ff0402185450b89b91506130c0c7c2b1005e02da07ec1ff040206640648c05019a301c3748c0311960fbc307835b0ed50336100820503fe23dc0648199019a288c07e86df0dba061650580bd142e04160508ba281fb183c1f7876b0ce608040ff88cb0406258c0a2879f141a286408e80fd177903360ff8201143a28440cc80c90eb61d141dc8c0881930324082817102de06a40d2818f040208140ff88f7030a287c2688779019a07d41f7860f0eda1dac51185ab071e218a0d2c1ff04020324082817102de061450f88cb0406258c0d2861f0e4a1ae439381411436283c0928bef17da1ba45f541a9840207fc10181a912c506960c78201019204140b8820503fe05bc47b8185143e13443bc820312c603340fa81a5144616ac1c7876111661e2c0d4c5490aa6286c38e8a20834b0804064810502e207fc0b788cb07de183c3b581a50e161d2431241a5831e0804064810502e207fc0b78185143e08040ff8a0d0c1e0fbc3b5820511ee1344465820312c607d43a486250f3e1bfc50c811d1442169c07e8bd5066a1ba45eb418f819204140b8820103fe05bc465860907d6173c2b6856b0ba2286c50b818f0ee61ca439281d30cf218943ac870b05dd063e10080c9020a05bc0b881ff0ba2285c465860f0dba063c1c78389144628340a2c70b0289063e08280c902e205bc0ff82010ba2285c3718a0b076a1afc10189630b9e286c38e8a21068a17c410288f7030a287c26882e50ef2184c0fa86151f2a0f9432386490e6e0ec4509840d087600e4069801702a50616064810502de05c40ff82010c2a1bd40c285d10da2285a0c2c0c9020a05c40b7818f030a07fc10088cb0c2a1bd437c814f14460e3c2d58775019a07d4431418f83fe080c10089630aa2154c50981a91441061608281ff019205c40b78201040a23dc26481cd142d041610281ff020a245c0c284d109922aec0e68ab2830b03243ae818514a6154c1a281d503fe08040828a110b5a07d468780c9030a294c0ff8201020a28442d688d50eba03341f7860f0b9e15b42b585d1156e2acc0e68abb034a063c36b86e30dba1db43b58c5718a231547cd8685167a192c7c7862514ea083c155418f8aa607fc1008a1111aa18241f587730e4a074c33c87590c4a1c2c3848a9f206e2ad407b818e83a7182430a84bd0a6e31220d2c10503fe03242e88ab3039a426c2e78ab70eba06145298553068a081448b820114222354304861507d6191c0d2877303f2228c2808aaf081a2a0c0e7c6790d710696323810503fe03243ae818514a6154c1a28201142216b446a80cd029e3e6c1cd81a4839b185436886f4830b07540ff8105019207340e981850b9e073a0eac1ff020a235406686150ef21dd45b08abb05f62afa0e9c1ff020a03243ae8549039f1c7455b41a98c2a06a20e6c1ff040a245c30a84d1099e2aec55781a98cb61be20c2c0c903fe08040828a110b5a07d43c586011166061406481ff0402041450885ad0eba03340ff8205122e08045089049157e1c043818ab5153e0cf44504105840a0804064816d1202233406681ff0c2a041452886f50df211443688a37017a02747e18bb8820b0804064816d0eba03340ff8203020a06a40e68a530e3e1c74520814102421db45f841cd840a08040b68901146e027426882e50ef2174c3ae81f50aa6073430082f9007603420e6c201119a184c10281ff07de185430785ab14aa1dac0a78749039a18f436e80bd176619242198a44835303240b68201020a28dc10289010ba61d7430483eb0ee6073c529855303a616ac52a8749039a40dc39287271132293452082bf024e40ea082c1050192174c0b6875d0c1208041f581a90ee6073c529855303a616ac52a8749039a40dc39287c30e4e2264526809b14820afc09381e083a703243ae8553068a0814100816d120213443bc85d32141073e1f5820102da1d741f881ff07de080c38f871d148205040908bed17de1ba439c8a8083530814100816d120213443bc85d30eba07d435f86d90dbe1b8c524809f039a06a4529871f0e3a290452681210a920e620d4c5530351073610088cd0b56169c52a879f1495) (ReplayFast.packedGroup 6 0x7560ff82010332032460280b307de07e415680fd011601dc1558bf7019a0fac01c8fd917ea0bec5d182d5013a26743f28f7b0d261a3c17284d101a6075451e8b11071e16e47d041d583fe08040cc80c9180a02cc5fb83ef03f20ab41558fd917ea03f404582fb174626743f28f7b0d2600e403b80cd03aa0a4217dc2050c261854101906500463e1c02b825908650a465fa8bf704020fac5d182d5013a3d8451b87e50b5a3dec349868f07360b9426881b30f8e034a0fcc1ff04020664064822d17120a440fc807914590a461168b89040201e4518422d840a0804033809083f303342e983b7087e07fc1008199019230140598bf703f22e8c0ef87cf10ba08b45c9806d040a07fc15880bd016e12cc0168c07056e2fd2116c5ab0e8a15ea0fcc0c903fe08040cc80b317ee0334602809d04de1f947bd869303ab1d140ea8679181107560ff82010332205c60440fd819207fc1008199016603341f780fd17120ab40a2c079145d03f65fb907300c2019c5d18f8917fd02ce07e814503fe08040cc80c9016607e410283ef0c1e0a1c04c8b8903aa01f452e8a47045a1d0c3a2876b14bd08b6066814503fe08040cc80c9016607e4102828701322e240ea807d14ba174c5238c050522099c60488090cf6027c141827f14b61b8c84a41d583fe08040cc80c9180a0514102828701322e241478bf3052202cc0fc8267019a182430a894b12b2174c0fe8c091012075404d84bf114e130a0fec20507de183c3a187450ed6256a0eac0cd03fe08040cc80c9016607e40a2820512b2174c45d894b180a0a1c04c8b89051e2fcc14882671812202433d809b03fa1f1207ec14503fe08040cc80c9180a02cc5ff81f904ce033410280fd17e63e2c5c481d505f630242b4875b0d2621e443d8f0b106e111c22283351206252c00b85ad076e08b219ac48303fe027c0828ba31236417a17dc1ff040206640648145016607e45ff860907e20fbc1f587430ee619dc17d83f911ce15c451242fb83fe08040cc80c901fa2fcc3a1860907d61dcc17cc6310efd075606481ff040206641028f8b1712005c0ea41fd8f863e0a0eac0c903fe08040cc80b317fe08140a281f9019a07f40ea8903129625642d6838d076e174c828812102462524394895683fb05140ff82010332032405981f904ce033410189e313ea25b41db85ad03fa08b61c681b106ce15e43e041fd87de183c10187430e8a1dac4fb41d584720814101804316d6015c0008003000a008c014904d17462ff40918996835318a439c8662829f18a439c866481fb07fc1008199019203f20a2c0b30c2a183c23d40b383fe08040cc80c9063201cc33e8459028a3014603845d169e0a1c33e8b3d0562120c1fb86090c2a02cc5fa82c3098a1914312862918061ba43fb90070d1d02ce60386150dea19f459e82b1090601cc1fb8c05040a0fac101821d05ba41940598bfd029e18940ea841d00b22dac21181a883ab101c41388110fee06a631a8c02829f2ff410e861307e21854318862917e6097c5fc84331606300a0a2c67d167a0c641fb81ff0402066406486e10c4a18c45f980fd80422fe2066c0c903fe08040cc80fd028a03340a783f70eda301460386e906b6300a0a7c0cd028a03f40ff8201033203246028615029e2fdc0fc81d5180e1ba460181a906b507e6102820108ba118c04c8f8b212507563b68144829f1db40a741a98b92235a0d2c2b51371053e3a48c05040a080430a8c070dd2300c31a81a5029e0a1c145828d17e62e247c185c9013106965ff818f980a061622f8bf8829f301c1338bff03a607545d1806114010336066814f071a051407e81ff040206640648c05040a18540c28c070eb219e433d8bff17ee06940d4868303a62e8c0ea806120da120c541818f137107560ff83ef0c2a183c23f82ad1511074e24982b9137106a6304820503fe0fbc30a8ae3124a2a3c2d682ad00ee3de404d849309862b620d2c38d040a07fc1f5868504d20a345718925153a16b47bc809b05b506161dc8144829f05143b680cd03fe2ae42d68205122e23540a280fd040206640648c050c2a183c60386e918061ae433c867b0e922ffc5fb8abf07361a0c3428ab110aa11fc24980771ef1051630483eb0ee607fc100819901923024602814501fa1a1434183ef0c2a183c0a781a511aa2ac45428185152106960ff83ef0c2a183c3a288db15a22a2c54c81858dbe1b6437186250c6211ec18c82aa829f07fc100819901923024602814501fa1a14341820507de185430782b1030a1d1446d892115a22a2c082814f15a9061615881ff040206640648c05028a03f43428683040a0fbc30a860f11aa245c5588a85020a2acc0a7c6dd0dae1894318847b167a0aaa0a2c1ff040206640648c090c1e0fbc3b58ae30e8e2afa08eca250ae22ffa082c2b1040a07fc241810481fb03240ff8201033208141f786150c1e03f43b58c09023a1bd40a2892508a21b440a781051539051630a81ff0c1e0fbc07e876b019208040cc8c09023a1be437a818511aa05120c2c1ff0e8a236c0a2c6cb0d71047655d8adf0e8a2b9207ec0cd03fe08040cc80c9180a051407e82b108a22b5c3718c07034a1d6c3638759110e222433c867b106e1fbc5ff8bf70d12111207ec14503fe03f454a81cd153503f60a280cd019207fc10081990c1e)) (q (ReplayFast.packedGroup 6 0x5ac46d82051242011c34086090c2a0fac35f849715aa130c262843f0cde103c3b9875903062b4403f8468835707d4220838d101e11444bc88b51026095c1ca820503fe04740b58921008e1a04304820107d606ac06785ef00fa01fc7c78b410d621aa41ad83970ec606c43a186bf0ee5114610281ff023a11040b58921071a011c3408201099a13445a083970d4a1aa41ad8f8f00fa3e5a0d5c81306760e540d580ce88832394023862d0d9e0ee220dc71f06690ef617284d10a990eee10082051216293c08e804705c20b9451886a7072d0ee630483eb030a1dca1ccc4d1101607021b3c1ff023a011c3678399073605b446a836687370e6402386cf040223341b34399808e1b3c08e81ff040205bc0b888cb06cd0e5e0ff820114ce05ac56f43938c2a1ce40c286f686cf18241f587730e360d963358b04866b047419a8b4a86b704740ff82011f3909fe1f5828304fe01ac16e433583fe080481e41fd80ce11620fcc43300b10736023866d0eb2190c0c1c66d0305047602386cf008e07fc1008199039a2fdc3388c0903f218ec0fe811d160907f60ff8201033207345fb81f9008e18ec3388b2903fe08040cc81cd17ee07e431d833517fe07f41658ba3008e23245c48609040a18545fe84bf091a257403c8a60866b011c33883f700e62d3c22c86af1646011a0fec1ff040206640fe8046857f08140ff8ad512ba027459041cd83fe08040cc8047039a07f60fc866b057e41c410281ff0012001446d88e3117a02dc0fe42bf83fe08040cc8c09023a011c148c1f904d319ac83841fd813a2e8a0fcc60903bf0fac3b941dd8a6e13ea0edc66b207d0756259907c839b099c023860907d61dcc36f86d9039a0b5419782f500162c120c7c20503fe063a0e6c0470c1208140ff83eb0ee61b7c36c86e3031e2c120d9c3eb05aa18fc16d41b185ca1baa08ec3f107de0fac1fb83f90239063e004800501710616335877e820b0b94268881881fb154c4db40f7865e3caa066c3f713f90326337806708ea1162059c0f109f1011e0ff82010332032460280b317ee03341458bf301ee18543078201020a08140668287013207fc0cc80c9180a02cc5fb828b17e602440338ed300c20534304818501fa08040668287020a08140ff8199019202cc5fb809100ce2ffc04c845d088a20c47a880611746011c4a68269014d06160ff82010332032408280cd050e081460280b317ee0a2c5f9809100c22e8c30a860f0132019c7698bff029a124c2468c070f022ff2066c10503fe08040cc80c9180a033422e907300ce06145ff40fd898619cc0c740cd820a011c06481ff0402066410280cd129625640fe90731206302403381d517fd033605983ef01fa0aac06680f6829b185430783f708f503de30783ef0ed618c418587a10e3e1c4a066c0fd020a022c05983ef0556033407b8047040a22f40ff820103320324602867908b607344b0814d180e1ba435c8c02829b19e40238205117a1b747c140f7819a03f4082808b016607fc100819901922fdc5ff844710721fbc13780f70299063e36e862481ef0ac410281ff03a60adc5d1905317e9033607e80b307de0aac02381ff0402066406480cd040a0804480820311e2342c5de80f706162512066c0cd0ba61d0c0828077008e03240ff8201033202cc5fb820504060edc0c788eb0b5a0e340d881b2831f03342e9874301fa04140458077008e03240ff82010332063c5ff867908b62fe40e681db0b5a0e340d9857b10b61f020edcbff07ee0edc2e98743040a080448681db0af6217c2b081dd02460484484872911fd076e6028205040216ac2d389110d26241c43d870106b6061c4878a6d1805063e05983ef01fa0aac02381d5031e08141008389061623f20c7c0cd0ba603341db87430192063c3e7880706c9063e06481ff040206640598bf7031e03320eac0cd076e174c0828077019207fc100819901662fdc2d6838d03661f0415f818f831e077a07ec10500ee011c06481ff040206640598bf7019a081404c8931127223e422e83b70ba603f42d6838d03661d0c0d8c7c1057e216c0ef857b031f074c0a6c76d180d041602380c903fe08040cc80b317ee301410283ef0c2a183c5c482ad051a041423f8463126504160ff82010332032402380b307de0ab46028bf717120a341028931127203f43a188f9071a16b406685d3040623b421f86790af6217c3e581b101ee03e44978a05126d03f610283ef0c1e1dac60487451275011e06481ff040206646028047031e2ffc07e8067171211945fc40fd88ba0fac22c84550cf219d47f9404783fe08040cc80c9180a02cc5fb80cd040a18543078203008e0a1c145828d17e62e2404c80910002001c030806717462ffc769809d013e085c222823910623c2c07e8b6b20c200f47878bda81fb3f6482f4047819207fc100819901662fdc0668c05040a185430780fd03aa2ffc23f8f8900ee2e8c030804716d6008c7af8f55016d011e5fb8f89174608140ff814d088e20c441c8f151e161fbc13782b1020a02dc3c4802f005a2f6c5fe8bf5080e102c0238127044905365fb81db1f122d742e986930d1e16ac0a641db90f621f441b87ef088a0414137414d83ea080410184d10d7a1e5c1ca82bf10ce076c0ef814d07a60edc7bc896883ab07fc100819901922fe40ea801516d5) (q (ReplayFast.packedGroup 6 0x66c3fd835d07ae081447b88cb0d0218240fa83eb01fa219c12b8153142a06bc7c786a70d5a287c08280c70d7e118c50341af81020a520a9c0fd0d0207fc10086a50d321ac40a98a1e834f07fc10088cb0b5616a42d38a23142a286434c81a70dbe1e7a0d3c60907d61dcc393818282a7080410281ff11ee0fac06386eb140e1afc114827f05ad04260ff8201023a022403a80cb02de080c0b88963068a154c10288f711961ddc02386810c2618240fa861507d6042444981531f1e0e2c170819b0bf216ac2d48a23142a1a9450f83bd0dd6191c32486bf14261dcc0c186410865066e45a868103fe07d410086010ec603f45114153840208140ff88f703ea054c30084cd09a228543548a1e82a707fc10081528213022408e8075019605bc0ff8203040205c44b18345040a23dc3bb804703ea05447c7810902a716ac2d48a230d622852084c11d040207fc03a80cb02e207d4044877702de081447b820312c60d140a88f8f0aa6232c023868107e2042451180fd10ce095c34d86a70d5a287c1728399018e0cec3238a070712283410686250c86097a0a8c38b05c225e2084c089023a01d4065816f03fe080c100817112c60d142a9820511ee1ddc023868103ea0e3c3b1897911660b94170878b143e3e3c26686a9142903f6100820503fe23dc26684d1142a1a9450f40cb80ea047402381ff0c5a1b3c065816d11aa0ee2068c1530a0e21443d540cb8402011c31686cf119a0ee2063c64b0381022603a811d011205b40ff816f06ce2af2044c075023a0e6c0ff820114a605c45104075823a011c10282010212233c527890b00ea0b841728a31072e1a8c044839306690226023810900ea04741008a4f040a242c172839701120b8451886a30d2e0f7c0ff8a1d040625c44678553018e05440908123148629943958624818f042403a83bb06b60804102890b05c228c4023811d149e0b941cb86a914ba16d426683db07c607fc50e868103ea1eac233819b10ca1d8c2ec824714c10226100820512160b8c51582df147a0b84518820312e20fc430a8039008a032c0638a590cbe099413186f7054a0b445c04075808e080408488cf00ea022404d81ff143a0814485809d147a027c53086090c2a0fac37187c30ee60b6c26181830cda425422c40898402042446780470112033e3a1829081130804084820312e20814485803b04020814084890b0112034439b81ff143a080c4b880cf066a104c090812314861ca453240cf80ea08040848a4f03fe28741db81f501fa069c1f28389019d069e1008109149e233c08e80470ef22d841cb866d0d3e1c6c31240fd840608040848971067a033e3818a3e80eb08040ff811d06b603f42da8b4102122874102890b119e18241f580cf14c201d404e8a3d0dc6175c0e6877280eb042410080cf14c20d6c07e85b114c607fc08e85b5168217bc527838f0eea022450e83b7040625c4102890b03ea26cc521871f066a0d1440983e5072a1f4406881e1007201140918a5914ca103403a40cf840204241ad80fd0b62298c0ff811d0b6a2d042f78a4f071e1dd40448a1d076e080c4b88205121607d404f89b314861c7c19a834510260e5442280d1019e00e4022807714b225ec03a843f080a126a07ec2010212293c1ad838f0eea02240ff8a1d076e080c4b88205121607d40d7824714c2027c2ec89b301fa069a123c7430c120fac10081090ee618ec46780470dae2c120d7c2010212293c1c7877503fe28741db820312e2011c34081f50ec622d44bc8339068a069e20d8a42811308040848a4f03fe28741db820312e2081448588cf023a011c34081f50bfe17e426684d109922d041cb8a610d521a54352835b0112069c3b188b512f20d041a28a2b066a197426b8b04834f18241f587430da21dca084c11d008e1a040ff8441213a05ac1d88451034e0f541af8247066a154c084835b213e132c4578467035e03d40a941af823a11040b581ff040a248484e83b108a2069c1ea80470d020d7c084909f06b6132c4598501159222c412b83b515320ecc5568039008629fc81c86470cbe07041cb4109823a110484e816b076211440d38247066a154c0ff8201076a2a641d98aad06ba0814490838d008e1a0430481f50c2a11541cb84d102123e3c35886ad15a201fc2db846511221cdc3dc878b019e11a4248809b087e06bc56a4465840a07fc49084d111b618241f586ef0362192c35f8a7f08c71dcc11487271ed60b5a084c4d100fa0a543fc81090e6e222c06986ef0072010c323903914fd11560ff88db040a248430482010c2a0fac352869f0da61a9c56880990dee1dcc03f86351ed62e3a228c20503fe0474220816b1242011c10087790eea0e5c57186a50d4e2b4404c807f16ad0ec610281ff023a11040b58921008e182410083eb05c20b7c1728f8f15320e5c34b86a703571b4c3ac8772834f07fc08e844102d642740d385490aa62b7438e8334834f07fc08e844102d642740d38339068a106c55641a7840a07fc08e844102d624841c6909d008e1a0430981f504021854409880f07ca20f412b83b10a022b24228856f0356115419d909f0b6e069c5a081530d4a00e41cb843d0c8e0ef222ac11d088205ac0ff8a7f1592081449080470d02185422a86eb072e197c37b86d10da61ec456a44558bde026c0ff811d0882) (ReplayFast.packedGroup 6 0x7463b465d803a374a2d1c0e313b902d607180e901da168c07d80b50cba277407184d28cbf0084706465d8b5a180c3038605075606c4219862708f506c606a80030361196e00980211949183621084068a0f0dfc14143e78022324a05ac62d07ce03ec07680e901c6186c31480b509a7004c00e802118e10f9e07d80ed01d2038c30d86290c5a277405ac003000e035405a84d3016e17ac0f783e70556070a269c0d50006196c269847b0c16183421982d11f0e275402d40b5800e141c2f581ef078602d414241b19f0e06c402d465b81aa001c4ec896a8a0f000c00380d5016e0b2c306850707551836301860d0979192e00e8dcc8ac3158402b45e1804218022dbc003000e178207dc5b701f6192601080e301e2180600e8dc0820b1b140828b308bf30cac7f945b781f6038c2db85f90bff00746de45e181aa16b42f080b88bfb0cbc46245f9804203ea2f8c04720f516de07d85b70be117de00e8d688be31bec003861b0042116c07680e901c617c42c685ad0be7004c00e8c708b5b000c00385ac8be3038c2f7c01d1b91176600e8dc28b6f18b431480e901c6120c2598021003a370c6b48dc71b8a175c41388110b6d175e290840a8ba7070c2e8c36d1f71172631686290c36186416586f90dc903ee07880fb0b731f642d8c01f1ce103ee07180fb0b53365400f8e6c81f718b431480ed01d2038c00180070c361bec2d88e731bea39d46c98e790b521484413882910223d9c42685b90ace13c42e489dd01f6035409581c90171173e0c1837f0cae41e47f245c98b0603b4071844b075627722dcc61b08b6120c2598e770b6f1ba436045b18c5a18a407480e30b6216d600f8d628b670ac419782368b6303b407480e30006001c30d85210b62208c41385ab10d2204427f8d9b1b3a368420f85b308b6163400a8c6d0b5b03542d68f428b67038c00180070c32120c2598d9f0fee271415882390cae08cc6c882b71b1d16c62908003000e15bc2058421083e120c64a8e9b08b63d0c06a858d0b5b0f3405c45ab800e186c411882910362134278856708b211744f384028b5337d42908003000e15bc20584230906323422d8f4301aa02e42f083cd879a07ba2d3c657065e186c1bf82c105de0a0c83c8f408b47038c2d0c56d0af700842bcc01d1a2d0e26003861b07120dfc180828320223d022b7c521081115b6688801f1a6d0a5e0018619058a0a5c2b5c31f046d15a616282368ac3368c0b1856300b5154e2aa85168aa3186c14f908a87130dfc32b82ef07120f1c16e41c3812202542e581c28a9b0fcc59586130a8111e623c86168a931774566452b836e045a24fc0670726185c24f84568a0f134c23d45018c360dcc17a83c7050913661b483a5050513362de859c895712ac1c944cb800610b402e44c9874a0aaa228c47508a22bc2250c201040a0242118c32f0461127628c872c88ab0cc40c04107878e3d0204bc107012d0a5e00180070c36186422a82c5046e0a5c142439388de0e4a24dc3bf0935125e30c849689370f0456244978a4e40bc27b449188b641fc7e64473878208da234c0270469119e013824f0469119610182010229118e032818288ab0b147f542a7854e0fca228c5dd1f66385426c84c4867f03c419f44418ae6111a20dc4ad08b6420422b4413865a054a1f1c32f01da0bc21efc2b716610f6e07882f087af0d8478343d58b76170c22c43d388be110a1dec5df0c2d0eee20f84088773019c250846f08ad0ede29584f687670dfc4ed43358b220cd41d8cfa508b50e6e2dd8616873300a42168418872f0df4442439581ca0d0a0c1c29f03050e4e2398616871f1e3c22d438b8ab210521c4c61b00ce0a145a782ef05920a7c19183f286df0adc55041cd8c6207321b3c63713e50d7e03189be86bb18f481442e98c620ba21adcfe71589066e319819a86a7001c82c41a98c6a06a20a7c635029d0d1631890548683019c810433b8cd63e9a19ac6791f910b960358fd685c703a47ee42e180d63f52117c37d045d0b7e1fc87a281fb03a407e40cf8c5e033a065c3c501950a560359082852301b4832427f8c6e410a12bc62f112909260378fda848f03c427b41e186ae3eda0e6c30b0f420d6445441c1846a08dc124901883630d4c0b141af875a06ae2e2876a834f0fd47d6419b8de219920c1c67b06dd05c624a82bd0fc105be1b48fe482a703a417841518b46180c2d0411d873e0dcc1544109857a3d1c364810590221f6a07ec33105e1033e152821681971d5c063c5df0ee5022630983f10c2a098c7fc843a80eb19047fc40478c1207fc10083eb008e1a0408e8075019605bc0b880cf018e17bc2f985d1142e0224511838f0ec622c412b80fd0ee619b43ac40fd840208140ff88f70d7e1b440d88a1e811307fc100811d00ea032c0b8816f008e033c06385cf14361c942b685f30bde02241018963068a081447b88cb0eee1a040fa82910cda060c3128a150d5a3e3c04c8081172e11a45a78841171e0d740a840cf83fe08040b781711196033a063c1ff040204740448075019605bc101817112c6154c10288f70eee011c340860903ea0fac08483d307660ed45078a0b034e031c511876311661e2c26684d1142a287c34a81aa818f011c0448777023a01d4065816f02e207fc101820112c6154c08483d30766283c1da8a0b034e)))) (q (q (ReplayFast.packedGroup 6 0xc63b84ed14e6229c40981b108f121e637483150bf6086414382390d1e21e443d886f106e22744e248b988be08cc0018419010e10742418445106220bc4378f7b1f3122de15b8f0713d61b1245ac6411ed522ce0718d6a916303a407180ed1ac12246197889084670084119801f0c620a5a09bc00309720b2c4b98137118522be3148e549153006c67348a78396124c2e948a58d1e3dec3eb48a3857a1fda450c0e31b99226e0718ddc91331ab40b4800301c63dc46ee8c77111605d42d6889309060adc374879c846703c4119489581c631da449c0e31bc1204e0718d1c8e1b3df43474233804208cc071801f0e19062e0c5881288f3006c00f8f7088ef11dc23c489186fe0bba43fc28b04dd12de1438784836321fc0d844a7896e129c30b488b8a7a12dc04348858bce02e23dfc4470f7e05e243fc40d0b59219629e84b5010d08ce3188233003e0084316886381c63672421c32f158a08d4166824f0ba20fca119c01f0465202e20189f109e11b4e30d86190006001c40545d3857a2112119c631023e03ec369884308be008442e80e301da35e42208831105e1f8c7bd801518da21946c8887d1a2208cc6c7801b197205d44318d9e846703b407186470c32000c00382331b3e1ba434786fb050e0a346d08cb9065e03542e9487d88be038c0768d79088220e43f788350f7620c47a88573039605e400d8361197236840528d8f065e1db45628fdf1b3d219607180ed1af2110441a87bb106215cc5df800710ca344400d86fb1972173c6d048659ea2038c0768d79177e186c30c8003000e072c0bc8359050a0a0c15880a912fe124c18b8d9f05de0b241808f4090c71ba415b86c282eb25cc25c853d0b59029600381cb133a0ad4052817490bf124c3ce485d81c6365242dc0e31b61216607680e31b01210e071884290af035404948438c3618640018007108600846cb8bbf00362bd465c86fb1b42205c428c4ab0b1a160c24f484597321fda421c0fb00423652420c0ed1af11b4e07180210da52066143899484670b44119897309720b447ff88b71f7a014c20b418b80060a5416584b90316230a255c45b0956116240bc52d08561062405d02b095e0a444054815857209ca409c003000e12e414a8973059603041e190848ccb000c00384b30cc9203e7e288c28bf317e4396480d88963f4c3c780749017403422d469b81e21a6a404c0e91c25201e07180e91ad11846305861108f60eaa392c0f10e491fee12182228f9f03c40718dd28e3b15cc79c40fb8c6203ea384c0f10e391bae078870881f71bac07180e901f6358c00f86dc81f703c437580fb0e361bac1c480fb8dd6038c07d87cf080a15cc29087c3016a1f463e887f9803e1cd23e8ccb90036364a3e7c0ed01c61bac6bc801f0e8503ee37580fb01c61f2e6cb801f1cdd1bae37580210f63038c07485f68dd70084353802101c61ec420285210f9615cc3e180b500321baa3e5c0ed01c61a923e3c8c70bad1f0e2468f308f831ba408247b981c603b46c147b181f61ebe01087ab81c61e8e00e8dbe8f171464430478588ba25aa3bcc62d1b891dde3168e428eeb049c05447638c6218a471247619fe2070a3afc41f0add1d763148e648e8b008400d8ce48e8718c470e47358dda3382398c62d1ce91b8e00d86e28e4b038c6e0471d81d237ea38dc6311ce11c363188d988e1303a40718d6e8e0718b468247018c5a3bc20f7c5eb03dd1bfe3148eee8d5b038c35646ef81d21b763188df481f718c436e80e301f61bb600c80171b2503ee07186310dba03ec67086eb803a32fa36ec0e30db91b8e00f8cb88dbb006c36e46df81d232da36ec631003e03ec0108cb88db303a46b846d38c52366a368ccdf00363972366c6cd0036005c6b446cd999e007c65b46c78d8e006c00b8dc48d8f341400f8cc88d7b1af400d80171b911af6684801f19951ac6318862d19d51ab60768d848d4f03c473880e30c011a9670e801d1afd16de18d84068187001c2db845a814b029406181a1050e0242351c0210d3f007c6c7469b81d2383a34cc63101e2038c2d3c5a700420e2600f87d881f718c407180f101f60e242d3c6011ce10e2631880e301e203ec0108164836b125415c8b508307165c22d4165803e366207dc0fb02ca101431886290c5a038c07480b5030606d42d3801d1bea39cc73b83891cb9172615c849510a5169e6d78dc31b8e35a41c4c6e9057212542908852830718c437d8165030506d673a801d1b89060e07181830eda17220c1c76d1b9103ee37d8165080a001c3188183036a03ec2e486570b4e0b741f583888b4f001c318801d181e169a0dac6310df60594202800701c603ec5e48dc90b4e0e220c1c6310df6059400380e3036a1a6432b818306fe0b2483c801d0e6117c61bf85f08d3318c42e4c01d1cf106d62e48bc9036a37222e4c61b077212cc2e446978c5230fa34ac3170f511996332845a8d2718a46e141658c6205922d5c0d500ad13b61978f9286730354048429781c603a46b141b5852e0e220b2c0e301d200842da862901c603a420280b501da008404d80770a42279420f856f104e20a42d581651ece13fc6bc908f002a04ac097833909da05d40bc838d03691a3618b812e8d1309044e24685848227fa341c23900ad199614a82cb1f8a0302119c233046e0d2413246618026) (ReplayFast.packedGroup 6 0x38c6e748c790ba001c07185070536330226bcaf108ea1d9426b86b291770adc111864d0d890b3615b8f2684db086410d8239050e09b411141fb83f6399c33e8e8a83f719c43378e6083ef0ccc1668236825307dc0fd81288ccb19f433242178c72085a405c7390e21114622880c88497202c37d80e3118e2584290895b003e107c6dd856f104e1fa40108015117631f483781cd049608e418b877d1b59256e37d80e3003e379401080151176256c63e49598cea1dfa405c6fb10161bec07182330016231c4ae8961003e1e0c6f589631bb61aac4ac86431bca36b420f856f104621a44e28689047241bc45d49638ae6122c3e3495d8df6038c1198021003e22ec5ec895c92c31bec071894d003e3742463c01f118d25763f88de892b7096483749598c6a1aaa4abc7650d651b1e07180070d8e1fc414e84a117051b1e0718bd509da1b1a4a7c0ed01c636245de87f0929b19044a682330016189433680e30df6008400f86bd04ae22ea4a6c0e3129e1bec052894c929f0294431c0e30466008400f80150d8e218c5ea825518f5253600f8de884ab0c2c837821b04aa14141bb894b86561e824a4c7230e2d25162b9844884af0a944524097819211d4152809704ad24ee18582569273138c21e493781d2038c6b9455d8eca1572498c239158124be15088c9019211d43a886ba924b0ad46af455d8e321c4c1ea855c92471b9c36249218eca1c6248dc1cb12fd245e0e581788fe319c43f848658c8221923f8c007053a1fc2488c00b1a191a2e2b98ebe8abb157428b418b83161a2a487c2b710fd24362f287729217002c41d49098e72235c38985c50a2d241e00185aa91e323c435c46d981c61b62481c0e901c6359a480c0e31b6523fe0718d1a91fb03b46c340a58042029247cc31702810e3e20b838f010d1d2639c87490e2523c630f88ed0e7210342fc48ed938e06a2052c641014923ae0718d8e91cf03a40718d6491cb038c6ec48c381c636e223cc0e901c635d2081c0e301da35ea052c01f014a11e408182331185029600f810308f20294472823300161bec312867901c636b2472c2330016000c42886250cf2007c37d80e3002a31f2405c01f11a511e608180a508f208cc001801f11ca202c42880e301da239c00a8c6a9017117c11980e301da202c6bd48e788be08cc40548e5803e08cc00188e510a2038c00a8c7490a33f6442848e581c636a2471c6e91f3121f60718d9088f311e400f829690871bec715447988f2007c05281031176227400a884301c6344443e8d909087000c0718bbf1b1e210c6364479803e040c23c867b11771bec45d48c78df603a446348dd9a2a037c69448c781c635da45ccbb71f5232d2052c0a51172040c119801f118d236607180ed1b15235e39c8716871f0a44257838f2055231e00586fb0c4a1aac33a86791032231c15b80e31bd5231e837830b0472086c4638222919b0c5446685fa9033038c6dd40a5814a206446ac01f11612296185821a9033029445c8103003e08cc1b3845f101715cc38e882f106a206c7bd884d101613f40ba480b8006202a1b3c0e901c635b2052c8b90206029440c801f08be08cc00586fb0c4a234c7b5867311960054340800301c603b46c58c6b056e41bc18583670472086c6c38223050e1ba445248d381c603b46c648cb81c603b46be4819803e1ee2052c8b9014a040a0bac30b068a206410d40a581c6007c46a86fb119605a408f8ddb11a637ac2b980150e3a36ec63e86bd106220d441c81751ea21eec3f780a51a492356119800b0c4a232c3398f6b003e038c6ec8db90e3a41bc418883904723c2c3f78225062e0732465c6bf0d0208cc00586fb0c4a232c33f80e311a708cc18588c50d79233610c828704723dca465c01f0466002c312867b11960c5c46648cf856e09bc4cc8222919b1d543d048cb8466232c38e88311e1621ec11248cb81c636cc18582b70436089c463c287135d231614d821a917308cc081801f1172230e00586fb01c60b3c6d048b99172007c0818233117a002c37d86250ce622ea45ec0e31b3d22e600f8297003e22e4420c0e3108122e600f889d003e040c119800b0df622e47b588bb81c6368245cc1030e3a20e43f788311e16006c08f801f0006038c6c889dd1972205c15b8f0710fa088c1ac8d11047241e406a816300ad22760718d96912b19ec14248798df63a82265c6fb1d1d040e32081028363005463b4103803e03c40d8823301d21f6444d8103002a2252081c259085a040c43c84ca820709644d681030995226639c821b035f1c5c0d7871290f708e4837487983c219a2428cffd15de092c11a8219078e17041f9421793f6093410c901f042d1d6e2e08f408e5f3ea414d84a086bb12e41ae8ffe83171d6c3974137826e062a3f2c1cb1089194633c885089db001c14d898d04360bac1818fe504f9106e33a841a88f308cc005862483631904078801f036208cc00586250cea224c0d882330016189433c86ab01e2007c37487d90d5a038c6f18db506c20c2c837821b04720a1c13887e70fca21bc7bd865107fa1a3a0d8c01f0f9e03c43ec864101c608cc00586250362224c33986770dd6117c3568015023e191c0018c771b6a378c276857706c2006c53987bf1132072c40941b188be08cc00188790dd222e4296853d0dd61ab400a8169023e)) (q (ReplayFast.packedGroup 6 0x7c2359c6190c3e1aca398c6310e610a6e00382f284fb019414d827c90830c2c42048c78a22045a0ccc067045504ee17380f10f1a02cc0898199033a01a409d48bd8a1a13e245cc6210016001481848b3856e088a083c3470a0e041c32b46cf8d9e177c2dd859a8aa3186c03284d90aa1227619182ff05e1222e00582f105e60d24193470d8e1a09ba43ec6290a22235a09bc06b026e00321dec32f2065058e2dd83bc822304440b1486f90de21f42b985751dd921f677a85771dc921be7238e3f0ae238f21ecc3d91c56388c2b88e2087b30f642bb85751d0d21a633e807306e63ec2431c03102791a2e29984fa892312447618e310aee3af2248c4910aea15c471744918d1638ca1eac3d50921216e039867d050121460788fbf0a760cc407e90352112050218fc85102a1054e18f80e90062216c0a9485d81d2200242dc321069e04f2428c59d0b7a3fda2e6c0ed032a0f2417a41ef816e07bc05d41c58b9a0712425c1cb1be12126001830b05e2210617482f28763187c1d8845889231554248483f93221c5a40fc1b7032d207676782bd1d45205e31b88be9017019c0388cd0831718b40c547f18162067a3f5c07100e6386a2e7c06b0b9d127e031849e87ff01941ff42cf87ee0b3a3e3c02710a10cd633c833485f7019c17d429780d60a5a3dcc62920ad07de32181f68bfb190c2fe47498c52202a1aec02d06b91cbe31787f08ddb0fe47b546df805e222a327c641102d15a631f85688c73006c37645078cf6141a0cdc6270335158e0118f86830701c40c143b98cea0ee21ccc63707310b8e01882e289570354011805a893f127c2c784aa8717158c1c54585836e06522b7c6290e91127e2558585093d147e1fb851e8ad70fd479f455d805203540308973097202e47a185e707990eb6033841a85cb19b431681a685870eb415642978c8600b416182e50ad60a5a087c4ad021d13fe216866889d719e445f44698c72094c23444d780ca3ea2201c3f515f5100613f842d11d90e3e0358282852f0b0c0fb8fe284af005464c421780da12bc017838e8207085c08188d482eb248c0ba424b8eca3eaa10bc01f0496100c339840109ae0a5c12b8681020608cc001800706ce11e422f871d091620c441c8f0b0fde006c32786fd09fe233c20f8a0111ce085c36c4403803e135c14b82570206092c119800b06ce117c38e821f0a8620c441784790db221bc7bd864f083e238a200c01f0206240c2b7855c852f007c125867904ae040c4a682330016001c200821f13fa150c23c88e70db2107c00d84ff0ade240c15b82970d8e120c22b845d0dbe100c2758409104621a47bd88e28dbf207440f8f0b0fd2233a363c7f7107e101a2b7c1030466092c00383ff0c9d095e00f856f020608cc49b801b04ae13fa04bc007012d193e00f82968adf007c081829780420a5a2aec01b09ff038c36f44d7929a040c00f840181d222ca1ffc67b0e5d062e33c855c82eb3c5478584071262088a081c01f031605d43dc894d10b214840108841049608cc005821f11b23c24413882d0fd220cc7ac8a8708be253c46588cf020627f4336886282eb092c33c801f129a062c42c8021108208cc005821f0a8627f446c81cd02061d7c413882d0fd23d640ba88cf119505d600f894d031621641258679087e008413380ed02ea23321a2c3731295073607188fc830719e40c1418b849608cc0c586790036008400f8015039a14841a2884907fe10042b78f2d08810d1644e80e311d5073600a801f0042006c125818b0cda19cc33c867b0c3e25341198003039a21744ad834510c61c7441888391e161fbc26b84ff10a2038c63944ff9846327412a8cf289af0adc78387eb044d0d160718dca839b253400f885a8317231c0b486c707fe10042b78827106611040bac3ff0ade208c7bd88690802008400d84ff049608cc005821f0a8605d444e88e51096238c0718cc304ae375a0bac00b0466092c2a183ff0ade209c3f488231ef621a420080150042006c31284ff09fa05d41a2818b0616073439087168317038c00582330a86087c010801b0c4a22f465c818b09ae218a1a2c0e311721f1a0bac021046621f40ba83450eca218a0c5c6e90316193a426c1cb057a16da425c0e31ba91b1e119800b13fa1b1a3e3c0e31b351b1e4638521109200843e386c6909315cc278884910963c54419840907fa11023e3c00b0466092c2a18015003e006c3128521000e038c3e388b9083e1d7c41188291036213420184f108ba159c22c88eb979e31d412a8cc29173331c5e9825518f11f1e071800b0466092c2a1821f003e006c2908007113a23ac6cd88bd1972135c20f875f056e218c41186e91036214c7cf84028d8f08cc005824b043e007c00d8021118e14840b48007119a15cc4b187c7091a13c446188bd1172212c36388330e39233600582330496150c00f801b0a42001c071887d1202107c3af88231052206c426840309e211742b38459119a2f3c7d48cc29203001c480895c90fb038c00582330a86087c00f801b000e2efc44e887d1b3622f465c892f0cae173c43182b11a22247c24a884492bb038c6db490197a6366c7d48cc6919b007c48048c78466002c4fe88c7129a038c00f8da6918f092c4a682330016006c010801f002a2174463885b043e256c15b88cd179a330412a8c7292b7) (q (ReplayFast.packedGroup 6 0x1a0c83a408987de25ec1568a0112f20b9c044808b050e001c4bf8239041e08343c082f1186e30ac5db8317133a0ad411087e68f030fd43c0497fa0de022a4bdc08b12f20b9c1fa81de85cf18241f7860f07d60b9a4bcc08b1a1602244bc808b07ea1904498897a92fb2f140088b7092f70fbc1568063140125e65eb801f188124c63358ae88d0708140ff84b920ed02261fa808b0c120fbc30783eb0d0602240308069055a1904574866d05cf0e142cf804683bf19b43208ae881130a1c044808b1a16077c1734683850e02240458d0b03be0fac35f82d7040a07fc05b82e797522e9c135cb9f056e09bc3f38f0b040a080c00888b30d062d920efc029005e2d940088b9e81130fac35f82d707ea0a1c30483ef0c2a026c261864103be02241738047057e0d641c0826b062e24c44b8866d123d24c6045800719f50b9e30481ff0402183c3d9859b01da223c0c0819500020b9a044c641011614dc20a8087000200a4498808920dd077e30486bf03bd25ce57982ac92e3022c1f78ae9123d24c61fa83ef1ede247e50082ac84d71acc48f82270fb61fa41358c31186615cc5fb491f984a309c2b98bf48f671824307859b07021662173c3170d66022c14382050406083402b87b304de1f9c3f68f0b106e0b9c7a38047184a159c7f446b387e20fbc1f586b28f67182430a86bf0136130c1f582d707e20fbc6188b71108e124c15e86ae8d670ae415e88468d5f081410189bd1282010c576408b8d5e022c1f782a90556184c1f8820504021854101891f01260004004806300c21a74336862512e21acc02c80570866191412f46b38366184c3048615087a1acc21284bf0f5a24c45d246b38c2a18f437b87650d650afe10281ff0f660afa4b8c3ef0552022c10282010126002415580630d3a19b448f854292db122c2498bac8cab080c02c865500ad25ae57c826e923f0fbc31682aa8d5f022c1f782a9055641cc000800900c61a74336862d181e184c1f882050c2a080c0098b7300b2015c32a896d04bd1a76304860f0b3e0d7a045c14d07de0aac154808b0d5e1a7422e82870c26081430a820312d62dcc48f802700b2015c129896d834e10ca48fcc3b185a25b40028023209e00a45d58c3903b6247a4b6c3f1040a080c02c8057083a097c2168c3916721bf45d584831ebd25ae0a68013181d0e0e30481ff0402183c0cb8195070616624a7c3ef163a0aaa0a6c6150c1e0534809894f0206008460b80e5003e2efa4a7c94f029a25ac33e83f712da18924a7c6150c1e0534809894f12d601cc1fb800d0c52413a4b6c96d129e1854307814d20260fc431a904f04be419a4b6c14d129e25ac1fb8073170925ae0a689698c2a183c592847a929f053430a860f2026253a4b0c2450486302a480c02116d923b630486150c6e18cc26247ad840a07fc3d6414d809e05340d242f987ee23b212cc4b305ad069600f801b170505361f78d0b0551013e10083eb011606941528a01029a2464480896105f60b5417c844b12d20964072804f00190966500859307d60fbc2c8838505f6184c1028615040625b4006805900ae03ac12c8433014a25ac61a496d87d60fbc1c283f1004a25c44b5c01f07e207fc1f783eb173e23445ec8bbb177a0ad41b081cb152125a650082fb0c2618244b4800d129a0094014854112d625cc4b6801f030641124b9c3f107de0fac4b8c01f182925b61f881ff07de0fac00f8b9f11a22eec5de8bcd056a14840e58a9692d3184c10286150406000c081805900ae314c12c80a508650be668582a514020bec4b482f9020625ae00f8bd085f3116c3048615001a00a417c84c492d31e340788f8306161cac1784961834a240404582a5140224640a683f10c6241bc2a1826286bf011c309860903fe0fbc30a83eb06bd253618a84649203069404582a5140224643188900884b10945bd8421188924de00a801f16cd2466309860903fe0fbc30a83eb089a19e4023835f870a03b41af4901834a0a940a689fc8f5b27843d6893d014624623d6c20503fe1eb20d2c1a507de0aac23a8900834b0a1c22e86090c2a183c21f847b08fa0a94150869d0d5e1aa404581a5034e00846068c11129a24dc5d284bf091a26e4158863f0dc92536304820503fe185401680b701720b4425e494b97de2f840e98ba0834b183c30a843f08fa022c23d86a90d3a0a84152828708ba0fac4a5894d05aa25742418021181630340d28ba492bb18ec372494d8c1e185421f847d011611ec152894d1ebe253e010801516d9253622e86150c1e10fc23d847d054a0a84045894b050e120c4a682b113720084606494d8972120c22e820503fe02dc011802116da304421086fc929710fc304820503fe18541f582d7129602dc05e802f0979252e1438021126f303460d81d3174924c60098b64925f24bc6238bad03a630ba497c3f103fe0fbc1f58203124630dc4238ba917c2124c15e8997137a048c54a4923923e2edc5d382b7091626e248fc48d03a626e415a8c2a9203008460948fd80663fea476c023159523ae1e2838490c729e443148e7883a19a2471c32f20820cfa118c6430461236603680c091ab0c2c19f48bd892a1b222afc5bf117a1daa2acc5590abe13da088c55f0221233e37b82690df1233603180670b3d07b61e4814303d9232e012813c842b0fdc10a417d82fa) (ReplayFast.packedGroup 6 0x12f40c782db04d60934118426b87d6182430a81ad097a063c16d808b00923f64309843b04d6048c3d6426b8c26022c0248fd90c2a06b421d8609097a063c1028201175e2d945d98bb7175a09ac4b68423054a1bf44a88a5700fe2e02135c6150dee184c21d8609097a2ebc5b28bb3176e2ed45d684231669063e0248643011608140ff83ef005a02e40c7838c835b012401a864301163f64143820504020fbc1f58d0b065e2b1411a82b1041e083412683e305e20bbc173800712220d643b682ad05b641b4049848308ba06b46188c4f18963134374870c835b21544be412792962f9a091c26b084a30e2044c009024d012609181ad0112012400483ef043e0b9c031818505590226044808b0c1218541f586190c3618bc1da86f9067906b60248007011625340d643b58092002404583ef071b01a4030897305cd048e024808b0c5600240038089050e25340918633024f049c312433d85aa12fc37242b388ba1f32135c425187e108c5b941ad809202241438123800206b400381ff0406048c09f826b0a32309460f8c2b184621843598880824708140ff86090c2a12f41f582d7017a00040d6838d067a0acc09182b5057230aa091c001040a07fc101826f137a250454a87e71e2a101c205841d008a048c02c8b6885670fac16b82010406311c26382b317990e361c68c4312da311a1c6c48d092a313a19ec3eb05ae182430a84bd0402080c6188c37185e2f1424686b3056728ec07a89bc84d707fc101813d027e0c5c28c8221186e05c46174221933a07d678689aa835b08140ff86090c2a12f41f582d7017a2e9c5db826b1751049e004860907de183c4988673055a0496466835e81070cc409e404980920fac1f783f10116342c468801f184101260248083011604940018023024e06b40fa8b711a1600445e241f583fe08040ca83590ace022c143820504e21f9c3f68f0b106e112424180bd056221ec11141ad824a001411082e70ce606b2093c04900460014001822101160fc40ff8201032e0b9c33989710c66098c83741258092088410281ff040202dc05c86e10db6049409381970eda0b9a093c6090c1e07d4093859a83eb07fc10081950f66049e1fc8970824b012410281ff016e088405c86db0dc2002c4b840838092022c10281ff01060ac405b802316ee000c008894d179d020e0248c251862022c79487e71e16088c11c8d0b179e0814101801116ee008c02b405f83fe080c78a8f0b0816089c28c88f88093020c5d78049184a0ad4143826f01062ebc0248c25056a022462186090c2a12fc1f582d504420fbc3f38f151e1626ac111823900be2ddc1218c4b0676247a02fc20503fe080c02f8057083a00942048be7024a049c4bb4083809202243048615097e0fac16a808b010607d422e90731702022c6858017173d07d6045808904420fac16a86090c2a12fc0248083050e183c15985670f9a0d6419e82e70b3619cc0fa433d83fe080458a42b3850e07fc100804706b209c43f682b301da065a159c83705ce2e8c3398441176207d61fc81ad8c7625c2041c287040a07fc100820303ea1234611899d056a1fb441b81ad122a23ec4778083088e159c0b68bfd032e03d40708bcc810711748398083172906b615a848d03fe080410181ad013e282c07a8d0b179907d614386a911e6238442a89b9088a3e241c683b5056a0acc4188c231e2a01e40ff8203035a101c5af820503fe07d4101841d008a133c5b780d300be1cdc10683e5067a2a8a470c8f3040607fc0d6828708ba41cc03f8b8d172a267415a87e71e2a3c2c47048f383fe080451d809d142d1aa6143820503fe08041018941123a23cc48282b50d521174839808317191aa61f881ff04020fbc1f5885506b205ac5fa819501c203d446840498112182430a84bf07d60b5411083f1040a07fc10083ef040630c44238c2f17521234491891d11e61aa4049845d1672265c222841d0a32048c4188be11e16050418b82250472012402f8b708d5330bc2468201040a24140ff83ef055a2e3c35480830f891aa633586a89247248c24681ff04020fbc10181ad013a285c4ae82ad171e19ac03f86a9159d257624682050402080c049845d1672265c222841d008a20c45b88f0b00b2017c012823917c204941124923891a08140ff8201040626f44a08a951246024c22e8b39132e1074022812316e22f84497c02500b1248e1028941040228ec1f782ad171e19ac03f8b1f0d531aa44ae42218112022c143860907e2081410083ef0c2a0fac10184bd05ae41b44bc82a5044230c461b8847185e2ea45c7896d057a28ec4a080c500fe2dc4497905d167108860458979054a182430a8089097a41b41f582d7050e08141008221124625ec6238c2b176e2e6c24682b512fd25ee49183eb05ae0814100896d12f62e9c5c082b712ff28ec03f894092f70fac16b82050402080c359826f147626f44a087e700fe3c547858b8d172a23861118f2f208d08863048615097a310c6128c4f175e125415e88e1044125e61f7891e9247248c5d681d3188d24be1f582d70c12185425e83f1040a0fbc1018c31186e211c6178ba912da24bc15e8b39004a26f44a0804516e1088610281ff0406310c6128baf092a0af44de8941152a26a401d812116ee08ac5f34089840a07fc1f783eb12f60ab4044802f00c2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x80c02b825f041e141a06dc0a30076008c10286130c2a080c0fc40a3813a028a062c2050ca9027633d804387ea205a01dc67b00760fd440b804280f31904589404380760a4401786130c12183c124837f008e19042cd8537203900ee03c809d07d60fc402f83ef0086028c5408423040a05b40ff82e104c62f7c1218927040600ec4cd40a382460312021c123013a01e410281ff05c20fc4021842101b6308480b825d181e08fc051412387ee001403e40a38842017c1f883ef07d6048c2a68c3d0a42028a091c6350842108c34b86ec81b7048c02140a3840a080c49580451345010e0b68079040a07fc17083f101b6098c0c7804303ea41bc05141f583fe080c8344043840a080c4a989ef00862bfa0c7c05f0c2618242a087290219036e33d837f008e036c35c416d8c26185421a414186fe0bd2086c37f1e55027604e807881b70fdc00583f90706036a062c67b0d7102760088013179a342c6084079840a07fc1708b6f00f20dfc32b80f1008e1ff42b3859116ee02745ba820503fe0b845b782b10596089c5be87df09163cf203ec609040a07fc30a80b900fa02da04ec20503fe00bc05c80b709060ac411387a5089101e603c837f008d01e61248b7900be19ec30483f107de183c1f5859b052215341bf805f16d20a445ba8521040a07fc1708b6f050a0a0c1588079090602747fb407980be2da410281ff0402080c3f088f512de01e40628b6281b7182430783f707f2166a062c2050402024c04ec14d16e50226186846481071444123405f81d2017c0ff82030662050446582f506fe022404186fb16fd02260ff885100be0fc4102820107de0fac044800f002628a47c58c1681130cc402f80e905ea0dfc10282010df6003c0098b9d1f163072040c10d044d01fe249894480fb0b2c25e405f80be03a4000808080bf0b8c03e809d009203a403f804706b2080c198808111fa00ac2508b81172a2e345cb805f171d01f6074807d0056020203ec07701b60274024807f008e0d6410286150c1e0fac23e82e305aa05b40c7807d090607d40628c31184a2ddc0448c12818b118406241f5840a30b46108b73181e022615a8088818b0fc412e820503ea302c5b68c0d056a031449f41f587e208141f783eb03ea211c5b8823f018a24a20fac28910a9063e1f8825d0c1e185403b847d00922d945d28ba717522ebc5d58289047e1184573416d81b605b45d28021175505b610181ff013a03a4012813f07d60b8c16a860f0c2a01dc23e80490c1201f425f840d031d036e18580fc814318cc41d405f891a0ad47b0805f0fcd027603f80470c120fc40ff820107de18541f583f701420b8c07480db000200cc0128197070a19e422c845b098a07d4131906f0c26036c0198615004a0fdc050800100fe011c1f583ef03fe08040748197070a19e422c845b0c1213140fa843b07e20b8c13182d50246084c04e80a381462584614409d83fe080453b8a27160202740b68ba2842724045b9409d840a07fc5758a77013a249a0fac8ed03ea076c59d906a83eb23b421440db81d20202051c23f04863062050c20503fe0fac015806d0f1202e425982e305ad01fe10281ff07d60b8c0fa807f005601b43c48259017101fe0ff820300fe1464198814081130314144892c80ff0fac17182d503ea03a40ff820301420c5c0a0813d119614fc07e800100fe02245c6800f16dd022617181f5040607fc07480a1062e232c0a0853f027a03f41f582d5000201fc10982f506b202245b88b75055a102c24180db01450ab641387e91ec1022617181f50406184c0ff80e901420c5c46581410a7e04f407e83eb05aa000403f8213040a18541568c2f172a0ad40628089086a24f2044c3eb05aa0222156c2e303ea080c0ff80e901420c5c46581410a7e04f407e83eb05aa000403f8213055a1024044c41d01110ab60748317040607fc17a835903ea0fac17182d501fa050429f88cb027a000403f800f104e1fa47b08b8e81430fac17182d503ea03a40ff8203066203f404088fd1196000403f80a104272e040078b6481b70fdc30a86750c76189422b86e520d61a8437c40a18c26185421a83eb05aa0284044c00100fe0fdc0448123089e1ae2050c20503fe251c587809d155502261f787ad0246022431a80a108ae01f433782ac81430fdc226906a80ff0fdc30982010c2a036c250804f086a253c225844d04262eac3d686250c6a048a03ec20503fe080403f87c501422c2403e8a38814302740508ace83eb182430781f50b3611542cc426b862e0d6479541f583fe21420d6c1f51ec1013e10282010942013c049418f840a080c497412583fe0804037819681472d9424a8b7c813f2fe42b98c3a810b08e420e877c810714ec5bc408183fe080c041407f840a07fc092807f0102021448980a31259020610281ff040223ec05188f680ff07fc1008081013e01fc5044125824a01fc4794125840a080449a8085120902261f883ef07d62d8c5ca8421165901260c78049011604943b680890006235413541258c12063c024864301160fbc307861b0c3a18bc4b882ad0eda0492044c18f0eda0b9c07682e7035a063c024864301160224006426b85ce063c0248643011618240ff82010c1e16640448196835b18240ff82010c1e002400583f90b32065a0c7c1ad0092022c304861507d6) (ReplayFast.packedGroup 6 0xec28240bf807602fa0d9c03b1fc9069601d878e832700ec174416d80763f8a0a6c03b0f91049601d835a824700ec7a0412180760dc207cc03b0e65037601d861681b700ec1f940c58076186404385dd09aa13dc24b839a81470cc417a409f80da0752046c08d01b9022601d86410b76145c29b84d50f6e021a02fc0e9066240d2027c00100b101262458802808b14dc087403b808a013c01d814d0c2a183c024822d09010126022804f08ea00ec0a68021003606942fd8b8a808f189c33783f70a8501160228047126e00ea022c04f0076183c30a847d008a036a023c60f0c2a013c23e803b01b601940318613040a080c0008059029a05b423d869d0cda0314219805703be0fc4172825e808b001c044403b809e185430780450ace00ec23e804901461284090809f00c230f45d581230d222f2201dc205040200ec0928f8b181e007402f8bc88077049461680450ace011c1ac804f007607fc100806708ea0d7c48c8b3b08b6120c0af8d0b17f22f240088b731fb20bec6108bab056a2d42051c04f040a080430a860f036611f2045c5190f1901160458b91008a30f40278205040203e45d5819317f2028c0d9c0490fe503e60458b91009e0184250804901f22f24008801d16e60bec607419381162e4401d81cb024603e45e44123813608140ff820107d6080c008801d16e6303c7c58fd9185a0b5461082b5141603d44bb40f9808a30f4100820301ca231a04cc511061a1c62022c08b009e2e4402280f901320124090c03b040a08043f984a117f20184091404992d2012207cc60f008a2e44273860903fe08042cd859900c6057a04cc4e701f2017e0718088808b2e441fb8067008a2eac02f800d013219f40c9405f972206cc273805f01c603e610081ff143a080c4c486130c1e2f2428b80f915b5017e0228bab0076072c0768bf8808b06cc02383f709ce00ec02f86130c1208140ff861504060a4461c85410a42257c5018add02422cdc1768f1f16e610d40228b5283670fdc0d98bab06a63c7c5b980130022303c4a68bc88367019c2508287009e113423a8193036630b459d81f516e600446858bc883eb08141018fd900ae30840ecc2391ee906ce03384a1009e0fdc0ec820504023e2c607801d01c62f220c9c3f7040a080404c8f8b181e004c8318b728133000c04d806709420a1c027847509ce00ec02f86130c1207fc1f58203185a2cec4a68bc900222dcc7ec802918420b5461c8541056a14841108a9702422702027c2050402013c04c81930ef62e420c9c04f0115026602780990249013e00d8193009e026610282010132024c03280488327006c10282010ef6013a0b5c32f1f950516316824a809f007c010804e824f01b4812412581162e42091c1cb1755022e00b80191792342c607404f9706342c5c5403b80be013c5f3803b08ba08141008be308c2117c5c38bed01320a94045404f80be013c01d845d040a08043bd40a381de028a01dc05f0076013e5c3805f00362f8a01dc05f00762f9c0338be3009e00845ee40db81b641ca01dc205040210fc01d8049024a048c04c816d028a064c339866d09420184093874f0e9a011a0a2c12300be00ec5f0843f00920814100814509421fcc0308bdb1742083c22288390fde18ec02f8ba10c1207fc100861517de130c15c8a95147605ac1394145809205140d941938c2a183c208862482db0024250414580c21282091c123087e00ec024820500be05b44998b87040205120b6c6150c1e11f2091c05f170e00ec5f0843f0092048a092c43f0076012402f8be1024a0d7c5c3812300760494023805f06b20d7c5f88be10f9a15c45f486910d99049601d843f05ce017c30481ff0402183c2b38599088e03bc41c87ef024a06544668b870032017c5ee894d02d9049602f82e700922f841ac819304e212845c3812385122f7431888a4807710fc02f86090c2a07d401d8ba102462f9425f848d03f22fc40928213087e18243078258842718543078047057e2d5413c8275094211fa0fcc05f087e1824307824906fe011c2cd83b306160c345ee801d1775048e02f81230ace0494023837f17e1048e1fa803b00be2e840fa8bed07e20fbc1f5844710623c2c3f181f9024619ec7b581a7041e18dc31e8bdf1502228c5f7412387ea017c5d0843f0c1218541f58123006a00a45ef8b6904262fac31b86250cee2fbc26182dd09262c5c15e82390d5d084e02f8243162e1e0c5f741f980be18c40fc412380be2e8421f86090c2a01f426183f50c12183c3208625010e14dc2cc804704f60afa03ec3f50cee1f7201dc05f03ea2fb410281ff007601ac0918bf1024a01f40178683017202dc5f784830562110c41887e30fee23c45f5407d80d610fc109807c84b309242cf421380be000c0118b69002202245dd412380d60fd4091420f80be12342498be50c7a2fba092c05f0ace15dc2b88bdb17d203bc09241f580be07d40fccbdd00422f8a0fac05f040a08047c5829d170e17ec0b6412780be2fb45f38ba117c2182430a83eb17de049c26186f505b6124c15c8896831f189c591416d802e2eea051c1ff0402028a045c2a10115036e0a684a0809f08141008f8b009d00ee035803a8147164c038819680770814101803b00463d7c05180db081e0162051c0db07ea3dac051803b004608140ff82e107e2)) (q (ReplayFast.packedGroup 6 0x89a334c061112a118c0d940758b7640bc03a44a5894a0bca270c7390c5218d40a7866909c210d2204c41f118229c420446cf8d9e03e240bc513107d1dee3148908817719dc05d4137805e04da12ac63104a906e607081b88d6b03a43bd403381d200ca03ac03500e90b962c682e48b9b0dd42e6461781e61ad22a3c0e10c2d01361fb804c896b187425a44d581ca151a25ec62909790f9607184d4876f03941db419181d206421c1c02107c90d6e076835a862b002c1c1413f804a04fa0c9c315032520361fb89589007038c44e46a98c52235a319c0e30c65156e1d186a888cb03bc232440d8ab61032051c0e901451b7e32086de8c9f00a432743a98e7218a438883a911ad17962f2872c8ffb1bec6e447f98df635723eec6fb1a491f2637d8e5a8f8b1bec6f247b78df636823b7c0e31b8d1cee37381a88d6b00743fc44dd89ba356a34ecdc7056e36ba26ec2b71a9d0aa605c84bb05510f4639d80da855312a406e420d8bbe1d6207cc7650c5a1a7426e83a50e220d443b780da811f0e9407c820d001600241e283d10552023c0ca44dd8c5a1d94388871f09ba002c34e82f506ee1652329c37701b513760a2866d0c5a1d9435a84dd0e222c1c32988ce8f67152c653824119351eb6320905a8a770cc429d861e8ccf0cfc19786430ccd187e1ed878d048e1c1c30f478f8eda23aa086c10d020e0eca0e2c06f06fa112c141403380660fd40518641038a18923bdc32d00d2078c0a981b9066a0dd406d41b983720dac0ca433386660c9619280da8b2b0c0418380da8a4b16541c085248a8f0c342888118875b01b401781fe8223151c1b083ac819f0d3c088404d80ce033c04b804d06811d6e37d8e068e6f0c04399c32305e11cbe701800b007600846f846a38d46274c726428181da0df423f40bb859601ac140808d01751c66011806101aa07ba386c3c704520b5a37ec1b70fe50a6e1bf829b0cad1be658b8f0d13691bde45986f59e1a3d22372c495162e0af43ed88110d890ebe3b283ae8dc31f9c3f186c8809f055402743cd81720f3405d418587f2061236dc2b9136a27ac3fb46cd865e3ffa363ce710d6f1bec73c454b991a39cc1218e4c87f716bc2a58867107a0fea359ce4d1caa107c72746af99de1bec67346a98ea216fa350c0ed00751a7631689208c27184c56346978c820ba2341c3f904d1187e795872d0c76032a12ec7390c36187c12e86688acb00cc2b246678ca23caa32ac72d078a2432328c2370b820fc2319c30506f5185e0db81148c2b01b410246138612129625282f0877b1d441de460f865e0602068c54f01a10f8e32083e28c131864396870505e117ee25184568b9f055446544b581f600320f8c4b503e1171618680fc8b3f0c341784599861a160e17982f106b20c5c0d645658a7e043a2a6c54d061a06c20fbc02d03ee036a2a6c3870361152601681f68a7b176c2cf4517892a1b1a282c10300750a9633582a48363145c0d8443981e200ea152c62f15e211d41528341096610e435b41b18362040c282451781e2141601d8af489db018c0cf44df89be007c00d801518b1137e26f8c71001e32fa26fc0170022317a26bc0111b8106c600f81b0828f072428c8146824301840f180e701b604844e544d5913a009c1c38643065e0bd41f88236899f190429b84fb09ee131e04384d50bba16ec81780dc838b190404385e9078a1b5c7fa4189874206240e244bf87820532107c067041d12f639c88d70b8a1c4a253c067040912961df821b04320d240a6419987ee0662250c37f08ff0bcc23f82f4893f13e427b857d0a5203721dbc50b076d11fe1a38b4f201e048a23ec645180107ce01289a480af00940aa805d00ae138c2194197832e07cc0ce447788be2ce2239c1c9032d11962c9846509f5031606284fa88cb186c2c98071054e13e2230ccbd1aa911663c682a70165113e0748191100a2142226c32d1589112e07682f31f9e048a221c06f0302041c1cb443b8692036a1d8c679076110a609c8986884b037c791441b800a00244ba403b807633ea208c61d0c42199c331840f86aa036a144c28919a2386c1468e2686af0d5c2b2887683e70f0c0f9440d8b86136c06e408d89be02321f9c2370b820bd41f8c39d0782036a1f7c47302990fae24582b71eb50f9600a801b18b50f8e29e808687ab078c09e43bd89e61c621dacc770df631f20f8c4a501b907b60f681f08763160c22c43ad8fda0e6e3de817687270d54389428f99c2117c672428987260a3c1448e388727336c1458cd2871b16540c0813b111d01d6322807509aa177406e419190a214ec05181910f190e0e07d862486e3089c7b4812e86bf19ec33b877286b70df417a413f81be055409f424f849e036a1a9c4f70a9213ea19ec3f91edd016e216802900b50cd607182f485f70ad44dd42e98cf2085a173cf5704450b961dc858301b90b8e17a82f109360e7406d403b80762102170c03b10910afe01d88b8855b00ec3ad42a780760f5214ec03b0761041e01d810682c700ec0b1429180760ef213cc03b093d095601d825484eb00ec23b425980761cba125c03b09ad092601d84ec845b00ec40642138076129a107c03b0ca1081601d8334840700ec1c9420180760eb20ffc03b083507e601d82a683eb00ec2e741df807642020e0c03b038105be01d816e83ab) (q (ReplayFast.packedGroup 6 0x32e471816b11d60b14065469b8226402234cc05305f105f61b480da815701cc22c404f82aa0094027805d0156097c1f4834d02fa0452331c6630e0519a6013832f0aad17c601480530be1198e01086b082c713dc27d863507f218a435c80c70e7214243658163085e198a2b4c28b16323c3413842779ec209dc4d542c5865e0b143c180050ad10b1616280530c360cbc118856905e20bd41a6800106e605b2182c3052119196624a88831029148e2918b1a876f072c290812e80af0edc02b45f18a6e03122e0c1c90b9d16ce029861b00de14040e245a3803e00846ce45858c5a15d6078830d0d22020c28883db05e6156c39187148aaf014c30c83f387e60bc2060c02b0181153e1a683f08097012c1a588768a830d241a683da817b155c2a0408d80e6027c09384b3052a0b2c7e2900b011a02f2159c0630b09024e1fb8b3e812302440498287056513d624982b91eb512e61b984879006036a171c619065e00d402982e30b820bc2220c63301b60bfc19082f08423084431a8e7287c712c406e42118c6a0842119c1490ac5084608180f11d210696284852909e902d637d8e9a80a7038c029801d0d3202d42a74125802e340207dc6fb1c2d02d605a87790466186c00380fb04221a6c07680f10dfe1c0471f81cb034a04941f141a5816a1de407680fb046603c471f86ff0c5a1a6c10881a51d560af43f243e387c62112108c0fb0421069607d80b50ef208cc30c80030906124c04381a50a6e3b921f1c48309260694772412585620ae40928ec881f703ec22088510da602d43bc82330c36001c07684870e861ddc1f18e350df604941608e470b2a2242243c4410da602d43bc82330906124c0d28e3c8883214405a877902d203ec36982330c36001c24380e90882069424187310dba072c42282b10971110624380fb016a1de4119861900061cc422085b3091d12e609285f0891f124c03f879b0fed03ee07180fb0c621a8a07dc851016a1de407d82bd01c6014c07680e90da61afc11986190006191c00e87310dba1a04374857503960b644228483082e021c3798fd1153503ee071805301da08cc00e8742816b18c405a84870b4502d6243823301e21c6c05a861900061bec3188e79065e152411a8595049e0db417740b5890e02d411986311c9902d607d8207016a08cc35340fb891e02d624382330e6202d411980ed0e8502d605a82330ddd02d642880b501c6014a05ac647023e05a405a823301f6186400b86311cda338437d8e790dbe07d432c8e5d090612e44a28e7710621ba415b87e30d8919660018417010e20742d68557127102d605a80e300a6026c318801d0cb102d611980fb0cd2038c0298207013602d430b4839802632023bcc2330c62121c69b46db803232ca32cc233110115d607180530466072c00e86db087e069424186310aea185c32c8359119221444228e748db718c40718053003a072c1198e6f0ae63f842a746d3846603ec24386698c6239b232cc003000e217a2a7c2330df618c473b852d8eda39e2247c0f104661c6a243c0e3003a014a220c6311cdd0f8e14586da842308cc07d8210879b03a470542ad81d23822108c0f11db5014e11980fb0006001c6de880701da35fc0298dbf034a07fc36984831b8e345c0e582111b4a0cbc56282b101521e544438693158a0ac46e387f70ef1084615e80a906c61e543ed88870d261fdc5988dc50c5e364a029c2330e4a1ff411986190006001c0298daf0a0e0dfc32b82111b4a0cbc16082ad05dd084611980ed00a636bc1bf876d1b8e35fc40386930c5a18c483c8dc51b26229c00c8d170cd232fa029c23300a6369410882938eda371a108c6930c5a18c46e28d9303ef0f7c786890e80a7084418b823301da35fc3928573100e03ec6de876d08fa2b146e382b100a625ac7ad828706b20bbc0fb8d1703963f82029c23301da03a407d8dbd0c32000c00384830926105c04383e31a2e19642968052842308cc07680e901f636f430c8003000e08442418417010e0f8c29682930eda0cbc23e8dc70cb2124c68b8053879a014c49c4293800608cc07d8dbd0c32084424180870a32099c0768d7f0e4a15cc4038bc7179636943b68dc7110a1a7424784870fbe20f441b884f088213c42d7854f05250846133823301da35fc3928945106220e478587ef113a225c11980ed1afe201c07d8dbd0c32000c562847d056209cc137891b050e345c4cf81f78466186400180070b8208446c9801903ee17cc65f83a706712276119832f112f36943b688858d3a089a3b0c0070ec1220669b86d31cdd2146314885090f7000c00380d50e32219e1e180b690bf39dc0ff8e6e90a308cc0718dc3003a214242ac0e31b8521463188e7283830ccc0e045f18c6217c23f2cd550fca3bc22f8c2331c3a39740038233000603ec73681ff0da6069424185f1046621260748df48be308cc73b8d370572072c0548795110e1b222bac2330da6069424188491cba34dc35380ed01c6387439a8f530aa2159c2ba85f11cf121261198d371376072c0768e1c834b186400184170c3618640018007010e116c0d28456908f1bec759481d8006001c04388850799137640e84dd1a89207640e82b505723ac2420c57d01b9031e39c872d0796031a41fc2bd10bd0e1e3208035070e0cbc1f94135879204d241ec12d1ed2) (ReplayFast.packedGroup 6 0x154c24e80211c6a391471d82b7091621fc0ba87e6893b168c72141758fc605d220cc7391c3a389c7148e1f08be106418b849d071507ce31483f90a8614dc3a9878c809f07cc2e783370bce013a082c6e909160adc0824747856e22cc786887e88230ac4208841d01011d0e18b859e831f0fe40c746e1856e122c37087470d921e6c22446e189160adc37082728e630fe4589471b80ca08aa380c56701151bfe41286a48ddf34c46438f1f19ad041e1bf810705e510663148fc31ed638a470d848b1f8e0adc78b8830842700bc10984188dab0fe47a68289107638a2360c3f9160d1aee20e84aa8d1f14641c546518686335230dc3f5160d17ee0a080531ed517962ca82f2878b17941e245db84160a122dec37302f914ae24a82bd05cd105e71e84170a0a14aa0f9c1f30692097a2cec6a903561ee22c7c6430c621f1a065c32f01963caa2b2c0f1088114ae2958e21087239222abc0f1021e3cac1e2c3c50eaa0d7c4754553861a21f220bc52b1c41084e10984168a57008471e42a78c62092a144c2891c4214ac71482a70aa514ae3a1801b0ec614746418743051238842958e1f083e18b471380530c3a33444058f1f170a34b470c84f9857a145a144c2891c3e155c24fc51d19050a9e153857d0b0e1d0c029801b19a20ee406e8509093d0a9e3a180530c3613ec27c82a70036202a2abc7630e8618b471380530c3a152c69684279e3e0afa144c2891c52109c2a9ce230df61db471544278a3a17c464141f1805203740f884271465152e20f8476851318b4713874308be1d8c029861d0dd2154c2a58e1b088a1e7428e882f0572320c7bd8d2d0d1e3c7c144454b8ec618b4713874300a618742a58e1f083e005423b8c830a0634b22a5c62d1c4e1d8c374874308be152c696883f052238622a5c74300a6152a2a9c74300a6124c2458d2d1c3e152e2b582be8a57147464180290e86014c04982bf80363342148c51d1906009c1978667057e155c71189fd0522149e0818e1c8a3b005470e44f39af2007c70e44e38c86136e19783f283cf13cc2a940b983ce02e2109c5270425135e7ab8224895b1424236448189f20a9c27d42ed88463d3c3fd424d9b6a00747314235865e183c209876d190a32046558235000600d401682f5194231a41ac837f036a327a11ac76d1956104c640832f0c8608dc11a85570cce0ac411c8ca505da0bd4177800b12220bdc7b58ca9193e120412d8ca7049a3232176c32f0c860bb432882f088270cbc32180310826194443644818c8e047c2408ca10c8a00d425684831fa6409c271832f05c62b140d386fb056232b430782cf05223214651881d091e31a2256c48119421ba432286fb195a183c19782e3190a2b1416782b11946128e362879b1289120637484810bae209c40886c08903122c24a8ca318d20fdc01686fb195a19e4321832f0aae1892176c10305da0e4e37d8cac85db0bb41758faf06da190c029800b000608d431280db0e9e0e4a1f1c59f1b2105862ac816084a31aec1f1825088e30e8c2ea446d893e161c27c445387820b5a0d5c3a303550f8e31386d48163128c1f140af81e211fa02cc0af0162016213cc0ef04f110560298624881b0a2c7ba43ad86c23ddc28e8916871f01b42fd438b950e3cb478440758c86077429b807509ed0c6629087c2853b3d643f7827684f301c42c9829c848b19d435c422d8df63b42100c2450f65011638d84ad0c7a19d41fb822d040200a4022827915860e2c2958319071d09162a58701048a3ab21c7c5f31f06277218cc71b0c7a12b433a827915860e2c2958201005206c2022c4ad045a019c83e8fa3008a139c2ce422d808a18f43b6822d0cea0fdc7c186fb1a12006473c43098df6391a146c0170032003c636422d8eda011438d86fb0036008401d8cee83ff006c00f8cc4821f0bd41ce82f0808b01140388001021e01cc38d872905e20bd4183878e83bf008445441178cea250a022c6750c7a045c02281ff00520fdc7c18702834718142ed843d0829045e022811682e7161c4204117822e15947074117822e0fdc134412b88e211b406e4117822e011625686750256115c000804482571c6c256863d0a6e043c20a800109b641f42c3840d093d045e3b6871b095a18f41d68ef108a6077c18c907d0002019c0388417021e136c28c8e3f1aaa3bd476484811a02072c1b085cb0b860a3413887e70fda146c3de812b02e605240d181171b81077e256845303be00a4116871b0cea0eb41fb8d551d5632941c78ec90b1e0d6476489cf194a0bcc17b86ff0612135a2c7cf610fce3c2c37786b91ddd0e3e22987310b1e16f41fb838f0f051cc622985bd0b3b1db42ef859c88a73bc43b684ad0cea0eb47fb845708a6019c03885671c7e355477a8ec91a02072c1b0828d0f251c6e003800303fd1c5638a8019001e323238acce10026317a381c021002a324a380c23f0a951bfe7558ec9194a39c4778823f04b51bce146828b19c1096e14589a702d5066e39e825b03351bbe15a87fa8dbb1d9c38940bf869240e41e3870d04be0b7403580be83d30dcc06d40c180da049c04f84b30b7a1fd406081e90b391b4e07484a086e3072c15a83708d9703c468086b18df6342230ac0f10c2916ce1bb83cb1e550e3e02985b309421672105c2c702460fc41c7416b8516082a03ac03500e9)))) (q (q (ReplayFast.packedGroup 6 0x80463487470df232a414384750289085e3208216885718dc3134159895e18142fd842b02b10ba620a865305d2168c01080190c4e186465985e7059d1a260098c9e8ca7190420a46518042186600c8d02882b186430f80130032008430c86510ca6328433c83f7082a3c7a329cc610d320b3a328c0130042328430c8021079e189c3288ec51aa23b7476f82410819194603383f704562bc47628d511dba382c24182b50a462cc2128c679019211d457888c9161a0a843a882508c4f0fdc275461f859e014c25043cf8042006467e42dd80e6195c1e782dc8c33008400e8dbd01c6128476286190c37038c29346198c763b821bcc0210d4d06ce06d81b306f222520acc1590b590eae78f80e3075517ee01480928bcf090400c840d0cc5168e010801919f115fe012809289e7008476d449d80d60b2c8054309893a073427980210611127626d849c898f190403a41cd80ea0734263863b00423912263c63b1c51073603a81cd098e15fa2b4c59505dd1386198859e898f190c27041cd882e01d42b485a309b6127427984c7003a040c003848b039a22c4120852105ce0ac415b86571c69131e2f3801d098d179e3938140898f122c2f38021048238d415b83df05ce131c3ef45e79b0e38dc293c8250b3e0adc1ac83171e3113ce26d849d0a4e13cc03a87270b3d176e0108e3e8b4701d42d186411c3d041e0a08065020d136e26d80750bb618641a986a48b7b00a41a1459b80ca2e1226dc0750b3616f43108021021a03c400084da81f3144407c45bd821a179c70e459b8b3615a403a84170b7a190c31d85db1c8238d4716870f1c89176e010859a8b7b166c03a85a38c82008471d459b80ea105c3208e1f0c7638a414884f28aff190c70c45698c6a01d22abc0651e950d4e07880990d2220941a983a30b7d14f603585bd0bb6276a1a9c0990d22020c3b4853c85231a441488082848f091c14880b285c7008429442918a32159c799407580ea0a44184829106a6021a0d3c2e3034d136e2cd8e1c86a7387400986a507ca08d2132c4db000a27f203ac49d010e01d470e8667004e14a2118c02704620e1203ac0750aae0fe40438417065e0d4c33388e31e56009c0168231070a2c4c0108e271c4a387c2a58d2c84630fa41e082650461155e03a855701e2021c19788e3058a3cac20c83730e7a036a2abc075010e0cbc47188eb1e5501d6043829107f20cbc3b680f10cce17ec30f8f2b1c8a01d40168e350a320d6471d86591a5d0a460438021052114fe78489d70891143e197814089ff15fc287425384a613fa294c0131909147603584ef820e0502043c0871c3213860108e2c898f13bc79e44718e0221820bac48b02ea29ea21ec01d1b09106632a82f4841b03a4019410580ca100a043c087020a083418440438e72010c20c442789ca0e12106c087041a0412021c0430dae3e4220ccf910a7e17e2106c0211085076e1ac8f34820b08340438e1d020a076c71d8e41082e391c71f83f901e2106472184271c6a10f4722874d0f0510f612086e9091600643728cd51a5e3c7c642842310ea1a22213c5691c39106658983651c6a1b8472241db86a638fa082ce3f03b6390c1fc841701e214ec3288e3b083218a435c87831c8a041424585190a6614a47848557104e20b418b832b10663d6411282271e8e21c411c82b11a5e335438c84e0883311c435241db831e38d41fc81db1c8a189c20b80f1098e10f471d420d8832168c043820d0042105c712835301e2389c70f854b1a5a0fe428e84271905168e2d184188aa301942a8850101b5168e10680870c36008471385a31c3e105c22f83f90c8e1d8c3c18e290d1e041230dc0210c35194629b878d048e177c566461b81e211c4360420d841a1cc420c407987ea01e2304c0a306621952106c08700420832263c2b702ea122c3f38831089209cc2b383590f1a22ac17a4471904a0c342cf84710f7110f629b80c703b9083620b8e2b1c46386c10683531c3e0a2437081851c510d4e29b80f10f1a091c1a98acd098e1eb45618607005210f2106c41707f238ac0ed8e29041a1b8470f420d8a6e0416063878c810f041437a820d010e19ec71d831506fe1bfa043c20d09ce0fd47b58053010d166e00c86508ad31a942cf8825062e0d642b4420d841a390c3768e350516006400986a519aa3214071830d0b32167c07e8d2f062e0cac4d482b10e310836336861b1c760c5427386cf0e6e0db4329408787ea3dac33d837f02820bcc083870b000201ac3ac820d0e521db42cd902d010d00ce29f83310c1200ca37ac10500421bb20bac2b7091605d2376ce1d0206007c6bc86331006167c19580da8d83007c6bc41f3861a20943a787b8820b12740f984170d821bd408286ed0e9b1614352474980323352387c241056e122c1ef82e70fbe146441b89b10f191bb620b81f300421b02082c3f90dda20ec312866d0042390c71d8e411c8a041471a46f5882e07cc36086f50a6e014c27b81dd0e1e1d5c17946f587f21bb441d86250cda00847218e351c8207dc72246d58dea0f7a360ce1d1c4a1b04713845f0e92387c20f86d48e9314dc05284f709f6131c01485428bcf019415f45a38a6e0e642a1c015190507ce0f9849d9c7e10660108e22867b18a41fc85430a221a443a6874883e7105c1fc833d0c521bb441d81f30832) (ReplayFast.packedGroup 6 0x387408185fb0a8501de17280bb030601dc01086790136066471a85291bde030c24184b30bae391441382b710221b220ccc0211bde14a4231820300ce19e41fb802301aa3c7c06181b309060fa40ae85d703de241c41682b104723d64111409b85ca02ec0c1802100ce0fdc21286a480ef060c172867900ee085c71d40778176060c04d807705ca19e41fb8103042e004c377418381760b9401086a505c634bc0cc8def030614843298e35041e1db4722420f82e2196418b83590669060e1078e3a8273214c11c86e7029d02ee09c8101017504e607380bb81760b9415f8e1c817704e408083aa811b023401580ba820303b42cb818300da0fdc1c087f10201067e24a89cd040104e61d580e780e2165c0c1819f00e2039c09c419f81da17a40c08381130e067a1d5c2e500421d2209cc59707ee06041c0800d0272067a17dc6371edd0b9627380f2817712cc05d8126828f125432c814705f5094624a82bd104216dc18b85c084231b6c69b41599cea006c67540f3834a0564738815901e601ec0d2867907ee05a417282030c1609441d880e301d208446c98df50a42004464683ab018611d424184b31cea39dc3748bc0876301ec079815905ca0fdc78f8169034a09444ee85270dd9094603686790762038c07482111cba364c6fa82510cae19942908e75056239dc00886e9191a1a2442943b189423972172c15900f6069417283b087c70a3462d801119710ec617c871485cb038c39a415980f606941fb815905ca005464983891e3d0b960ef815980f606941fb810302b23c7c172801513ba193464b882506e31d5c04f42e587ee3c7c25082dd802a322a0acc10300f6052617c838281e701ec079806d034a0fdc0b48149040639b401781591f0227720a4c697034a338c0a480e3096105260d282f9001e323a079c1a502d203cc10181491cfa05643814149834a0fdc0818f1f0ad605220fecf1f0293005464740f3834a19e410b827680f7069403d82dd039e03cc69e8d37034a34fc033867907ee040c2508d35002a319c1158d270ada14843af8823105220ac40d8f6703b6167c1868d41062e04b40a4811909fa144c46082e508ba07f2079c1cf05ba01ec0d283711ce206940798e5d056a1bd41d880e91bea14840e586ed092a172437c852a876303cc0d28e5d07621bb2079c1a50cf2094425086d3042237d473a81cb01e61bb21b8c1cf05ba01ec0d2837107c6398c1c481a506e23a44300876d1d290f8e16e81cf034a01ec1b88e91083e019c128861f0cae3a4c15885170c763a521b8c1a5020612841f180150d1a0dc42bf876d192d0dc60d2810309420f8c00a868d056a1bdc2908371062e0bd41ac858d1eba1d7a37bc1a5020612841f1801f0b32358a346c6010dae37f42bf8c9487c7040c03383f71cca007c00a8c8b045637cc29081cb0ebe20a41f18f670d19174e00a8c6685bb01ec0d282dd1cfa39c4381801f0fb217ea16ec1a50ba61bdc73682dd008a069473b85fb06de0c344ee46f7834a040c00f80150dee01142fd81b10a4e325a37bc1a51b2a19343b68e828c9b040c29342dd80a60b722e9c1a50ba606947368e5d0bcf190430f45d3820600542508093191600a472f42dd859e190473640f3892a174a03dc5e7034a34dc07985e7039e0b740d286f50dda01ec670405f8392017a03dc495056a05a400b807b0fbe221c0ed88bb01c603a484785b680f7125415a882b0f2a101c053807b0dee3d2432687e70fc6421a37cc64d0b6d1bd60d28e728ddb1db473b458d8eda3a6216ec21d05ba16322f3c1df039e03cc08181a50942179c36dc01b195d179e2f38103003633a4300876d19d918067a2882b03b5179e00d8cde87630ad424a86c9053a2222108c211062903ce10e82dd01e60ec40d28d3705d216360d28e5c8763069439a40f383be069413b8045034a0ec407981030036337c6768f8506dd12c667180171b290ec60d286e284ef006c67142018fbe09da0d2c5e70c02080c1008591034908062f38601040200840098ca507ee0de478f420380ce19e41d8845708b6163410143b180ce12c405882030761180636d84a10c02038c2f381cf04020874253802100261bb47778d551d92273c120886b0fbe1f6c3ca87e9163621fc2418af11de11bb62538e0f03323292300c6010db708041bc46018bce080401084a70c011b5e15a81db092a1b063ca8b1a8d13120c06142018402194c344469d9e3e31c2344c5e7040207d43444699803a36ba100c2010d1f18cc40180db06560ddc19a4201803a0802061c3f701863c7a100c1cf0d12179c033820107ee00846d78dc304821a3c290801318e2008c25a821f0d3a371c173874709062bc46e2468f9e4a35a2344c201039e1a2400e85210042345c6e182410a560a4a344c01d0bce019c1fb80211ad208ac2f942778fda09da313c019003a189a329c0e30941189e0108cbe8c33004c63141db8fda1f7c15b81db1e0d179e00c841500da0fdc010801d0e2a32fc257c0e31e39105610e82dd082a10ae01086da882b168c0108019003a32fc174c0e30b310b7630f863b05b9073e1fb81ce841f193c1074201882a19e410b821d082a011416e8415043a19e4174820f0042004c215864f0bce12bc81584750402327c3a38ca88bcf011465544af882a0ba41078021002610ac3278689043a)) (q (ReplayFast.packedGroup 6 0x223c1a3832902420312080c49901aa060444783470702008c03484ab0ac210c421781e312ce106c0eb815e818b0e04447806903c6071c1d3815e810301dc027808105f6004c00e80190042040410985f3018a328a109c021003a0064027808105f60fe478f8107197d04061fc81011e3e33f465f8637085a13fc10942fb803a00843478dc0841f083c54342e58916076c41588370a7d0b8e11c86ba82031c542b58ca081b33dbc200408181021a3c00e80190042099c2738077039a013c6df81010be632fc030861101aa03643bd422b8ad632fa080c1011b7a073c149418382aa060a06cc3070992070a040c04f0042007415f80210a3a18cc17180d90456004c01085a31c12327c2908061095e188401184b501aa167c4128317077e020438c42e38a3a004c0108199193d0afe28e8dae84571474762408185621044040846b0876239a113c0210413006468041ed8ace11ca0e8c88f03020d1c221801d0042168c6d780630c6605d60db85cd01b505160108ec6827f19b40a283af08ba1b9c3ce40d38dce421a027c04f00ee07340c0888f0796165202dc2b7044d013e02780f100b6013c03b87af027e014c005801d01a6204c104857302ea1484799821f03d905d60d2800703ba20c47858b3107be0ac432b817481a70074029800b01a61bac44d824103a2087c44940d3803a15cc0698319034904fe09f801d0042013c02d80530412090411582bf0f0207b215fc22b00a619040f989111a9e1d1c0718d208457038c68c420981c6347a09fc01d00ee013c02d87af00a604fc44d86eb0482074444987811141074624982bd0a462c5a09fc01d00ee013c3d780530016034c09f824103a2087c32081f31222230c20680e31bcd07ce029800b11690746029800b043e256a09fc077009e1ebc0698021027d05d60748d28827f013c029800b043e016c77c40a18c7a242a02dc04f01e2013c03b805b027e07440108d55003a15cc029800b02ea02840f6417580a6002c79985210c6a3dac0ba88dc83db038c69141dd891625120e8c13f003a23fa0d2c0530016087c23c413f80a6002c07480e30142008400e813f0e4a00742b980d3063235d209fc8e50f9e0d9c24a820880b7016c027802101c615e202dc04f00ee016c01080530016038c050801d0d4e034c6e3405b8f56002c0818f03014a18dc7b78f04809f016c083804f0af5041e34880830b0a209418683bc818b0fe41488fc31955013e027805b020e008400987150b32031464f4107809e134a062c0650219022628c8082810b00a4267404f809e016c1d9830d00b6013c08680650c4d013e044805b02d220140838021010a12340628553009e05a4402840507f201dc10e8e09039604fc2c2821e827f130416c84dd15290216010805b00ee18cc76385b30b060bfc06d404f880a0fe410e813f0456173c02b8519009e0c5c04241078112016c03b801d004236fc6d780c583a208042b3882b0f1613ea044c05b0042006404480c50cf60772062c10d00ca33f2044c1f300ee016c04484ff018a05a40f681070042087426e81a5057e2cc43ef87950b323824767849316350afe7658ef91c22124c3608200834b13fc06280f3034907ce00e802100b601dc0b48805043a07cc7628e0b056a072c3b68ed909820b647708493152907ce0f98dbc83bb0fe42f88544811300a40ee85370c9e022427b41ed805207b2062c029018908f629b808283db169429c8155047a16240f640c5818a1e0211ec539027d031624b80c50a6207c20f9c02502aa13942b241078a6e0e6202dc05b003a006401081f3020e32ca11dcf2d088d073e24581cf03b5083e41b81da83e7345c6a7830d06de1db46ad40d987ea07cc35c405b8032016c06c8021020e340206cc05b003a008476485991b81016e03b80d900b5074624682b503a1082615e820396360aec2eb40d98032008406c84ef06fe019467f85730632028c66741d192d6112410488311e1621aa06cc01d004203642468573036636bc18c84e11c1106ce79e820081b30084763801d004216646df405b8eda0064010807700b60364069820300ee036406980211d9e007401085991b8d036600c802103a203640d2c0211dce3bac76381f71dd1036601081b280b70064010805b01a6069477e80d91d9e080e27780651a0d03662b9801300420ad4145896b09063b8413f8caa80b70064010807701b23ba402d8ec703a313bc0328cfe80b7008476c8013003200847758cff19461d1c11c805a839f20dc4a241b381e63b620d2c1011dc1034e2b98013003201fc15e84930bea20c40e581d11ea23c2c3f180a7162e3d1c36284d1047a08ec069831d0f2d03660808ed880b709fc1cc805b0bc60364261419982aa00940c1c4e5088104061fa82fa81e70fd403dc641160d01de03b807b01cf164433c806708b102ee038880b0036387203dc0770b2202ec34887d080ef01ec05d807701e60404711407b817601dc03d80e71c4502ee05d8101017618540d280770bb502ee20a8067017619e42c884588177069403b80e70bb5026e08080e680ef01dc08080e700ef0b9403b8e1d05ca01dc05d83f70136040c78f849e81370b9403b809b1c3e34b470e8103030637b429084a11c360ad40e78e25083e007c04087431af1060e03b82e51c3a02ec081857f0a85026e17280770176) (q (ReplayFast.packedGroup 6 0x2ac1ac85671ea50f861f084d1832a0c3404185110b0a2522267c0390993113c01b44c3892a0af417643db86460c041ed44658056008c1ccc41110060d9e078830d0b0a135440b887684f3394472c83990136396c13c86fb1ca509e6076807107ee395472782790b261194355878d08b2392c28c866f1cae1ba42e48d33001a008c1b343998732130c01183aa89870e642618e531c9a0fdc03681030019130e0368f648733386472c8e4f1a6612541cc84c31ca6393c1d586a3004a37c40ca852103961a52261c003000234cc1028e5b1c9e12543598e4d080e209c3f4801f0986363c72584698b0a020c0ca872b0d550e662348e531c9a040c1cc446981e20e667268093066505a61cc84690e4605a2199c02100363372127c333049e11f21eec3dd077905a6314816882c303c40b044c386c2205225cce79096b006c677437986f23932255c59300e21162251c66f1609125e0098ca289130054648437980360de40498cdc890b1d1467f80191cdd11e60088d62847b35dc00e8e00810b0214078823d00761042239c1cb0aee17d2215c3611b910ece1d9842a810b03c4042446b9cee005464b43e39976003c637428d87c60a34009801d18b1118e00b8cf0886310c401085b4888339dc00f8d9e886317dc6fa442b8d323972212ce4d003233c220dc839130910560d88c9b00223692208c4d313b9100673c83fb802632b21f0c02107bf007c68843cd89063c421dec6390c2e084c65f43b380420ec600f8d90875f327c0098e5c875726841b3439b9a6600846a24211885608421c3c38718ce008463443878026005469b43838706319c00e8c648707004c0088d1086f300d4014836793da39321a9c2b1068f15dc1d6432984c6086218ec7a51e8d04be078858b025d0bee7ac82b285cf0a4c163c69101320c142df42bf8a222f0a159c49311121b22156c2b91fc10a9633b8136834717740d140c78c6a031a096c603025906660748198852716141a940cb81e2032a144c369097109962d186d0808718dc021425380a61542124c6710a7908a63218264817f08a405f417d858205f2119c0e3070d08ae0298248820f03c4083418f8c6a063a109c0210dc5079e2dd81e683ef18c414441f58d02198a0e8c3830e2902ae33e80aa82630384159404b8262012a06fc0df0b9d013602682a48133161404c41c580a6242a0d2c0530a010656071859e83070e9c34d417b81c62092019c207006505ae315889882d318dc129413786b607141e388de825f0df41cb835b0226261c0ca412d81e2160405985c7032d04a6649800f19cd04861fa81df0b7a1c0a080c3f5026d03460198e71003e1a3c6cc40a18066028403b8e87020639ba050c0e300660284062c70902062122050c053018a02843c0807705ce00cc068810102d2040c08f8053006607cc32089110fa2397473a82b70dd2229c69b86df0b5a120c251410180662772062c0e30066028408188490142031403b82e7006615cc029800b043e148479980d1820639da062c0330b51028601985b881033c2c1ef404f80a6002c10f4033809e00cc1bc404f809e02040108019003a004c08383f90d3a32fa040c03305f501ee0108ec8806700cc03b82e7010201ec0808033003a14842b98f33018902060198081003a02840f98858814305a4019808100a6002c00384e7009e01dc06840818066020400e80a1018b040c029800b043e1dba050c10300a604e4320891101c636bc0fb8dc4810300cc040801d0206215203dc07b0066014c005800709ce013c03b801d116205a4068407b820200cc040807700f60484173801d120603140d2407b80660204090810300160ab41e680a113f207dc03d88088143014c0504121803a1b62080c101006503467b58657058e141c1bf81f50d9e165415782ef0e421b72019c033009e060c12082130042006400e801302421484115888f03020e0417b83171632135c3be87df0fae122424287a7106e213c3ea812d025e04a40e4817b03a2159c0b5844709e216bc1fd83e101a108ae0198213024214840c18013003a0064010804f00ee07342b98f33045608cc149876d19550a4e03080d5052620942cf8359062e024458c81a107361f7a119c68f197d08ae00e80210d1e0afa090c04f0042006400e868f0241084e03b8021003a1a3c6df41838102008400e868f1b8503161ef87a503b900ce00e803300421a3c6b4403388aa008401984e10be500ce03b81cd006603140278021003a060c0e782130525060e015801d03060afa109c02b0305031603b865f009e01dc0158021003a004c6df8183194500ce00c8021009e0314019856b199d031602780210032007409084e11c15020604083790102014c0059015018904e60718dbc818b08cc040800b1f86040c10980770456148418e801d0ede0adc245813901890c760818ecf01da258c0e642338102002c7e18103046618dc7b7801d0026038c2008c7085cf03b40e6423381c617fa115c1030f61089601087a28427020403b8213003a1f3a109c0810203040c03b87aa818b0adc24582e681030204292804f0102084c00e8019004217cc6e08cbf024206040628101062e35a411c82250a421f7c3be87a7083a08cc0964213930602020ebc3f51e6d071e03481b710ad057e24582b70fc104060118100824308ac6de40c58302) (ReplayFast.packedGroup 6 0x7744188f151e16101c02088b304f100c6646803d013634dc018803f1c9900c601884e28137026c0c8ce4d1ce211540518e7906b215c41f5409b83c601a420b8f330ace104440f81d0807b026c211803d09121c0c0c88015130a0e1c1018c828323119400a8190807b39bc738803d1c9a01dc35b403d9ce2119401e4423842a108c3818423002a104c0c8c1911911108e363807704f10f2e0368f2284f3104c726409b813608562448e6e8137108c04d8279080a00f42a68037042900f66468d37007a37d204dc09b07ee1014232805104bb18d435c87390e6e106412e83cb0ee6181c302843488cb00b427144578df63802211c09b080a104c2114437825a324a211c2ed00a1105e28c88008813028474c43e78ae60c6215dcd330dc2350a135c48b089220c478583eb04d6016a0a3c331014611541ac82bb07d6051c2b88d4282a71ad40a9415f98fe322437d852102be260464c43e1833e350a15dcd330576396a1eec45505d90aee2b884f482a70cb40f187ff02a6218a101c4950572080a053c02709c500f624a82b9007a175c15d80a6807f125415b829d040220b43ca8407007e029a1dcc5210cb10c1e1f38d9885db18d439c860884630cbc271810f04620bd2093c62d0a120c043a08716823303c42ac850b05fe0462028c051024e39ec72780771d0a0bb437d8e7c85db203407881650b0a12c216ecce31e3e323a093c051024e0b747438e6f0df63a3c00f868f1b2d0b763e5829387f209a4130c10705cd095e00f8d96835b00446484127835a049c37d876d1cb506b609380770cea0fdc37d863b062a39e40d68d4300da3c7412b41ad8df601dc39b8e79101a06947358253096906961748187803e36820b2c67500ce0ee424084ad02e5049e0938e91101a16144f28e72824f049c7298e4d01e219d419986a300ce0ee422c81730a1611b2093c16504c2061c738807702ca069469e809f024e177c26641a58cea18ec18a880d02c2398c03981a51152094c2ca8732830f03c40c381ad03ef0fdc69b806d1e3e12bc39a41ad81e20be41f0418781e219d416e82930402160c4158187035a107c204840708ba120c22b8067003e006c7c241ad81e2160c03b81f71cf20d840d68307062e1e3c79542dd901a0f6c2c2825307790a4e4068585076507de0fb880c84c3098413cc7031ce10986406858508210946174841083f70b7472e41658cea12ac7388675095603b41fb81371cc61c0c0b08d3d1e3e077a0b0c2e902c9014613c805100be3a340b08e6f02060dbc00f81fa82c33984737810302c2132a0fdc30d1b2d058627780650e8902d600b8ce480bf014413c8077016a09e403b805110f209e403b805103fa09e402f805103f61bec03b83f71cf2040c0b08f1f0969058620f8d43003e058427e405f84f2014402f80770169017e03b887900ee017c0fec6fb1d09017e02f80ed05f207ee03b86fb032f095c73c405f81da0a0403b82d900ae0adc0cb807703060adc24a819f053a080428c8521105a1e547a280a900be37d20cbc261086e04b4211888c832301dc09641838df6350a096c6fb193104ae03b80578df639aa028c27900a204ac0968e7b1d123a340c18d3b1cde03bc1fc801500ae32420c1c0ef092a0af4737841f1e8a2084416829d062e0d6c730412d80a209e409581fb1cfe3a0c0968e6d002a042c647412d81de164c0558e5f056e01c422c866f1d021a2c0c880b30f1a155469c812d032e0a742c180dd1112060c23787f709061e1a0fdc5930f1a14640388459015603bc0fe81fb1d3234fc0cf8e6483f7090c0fd8e771cd211941dd41fb833e07ea121c3e11a6d07ee69a8e5d03f6107c27c41fd80e2164c22c866f00ee07f4163841083fb01c407783f90297008c78f83dc825739f47438e911d2a03b40958d3d092a0af4738841f1e8a20844168317053a0d6c731412b9ce21c0c73883f701da008c24c88a880a309e40288e7b1d123a34743841701e204ac69d8495057a0bb46488e6f083e13c46fc801f04a2365a095ce7b1d1239bc0958261086e052c29d8df882973244121841f0292047c648814b1b2d0526083829282570fe407880579e3e1d12028c27900a239f402b8d390b5211a41748e5e80af03c41fb8e6d03fa03c40a4405184f201447488e951c4639c420f80571a7a125415e84f105da1c246fd8c93003e09446cc40578e0601b41fb84af02c9014613c805101e204ac02b8e770126127e00d8cec80af015c7128d3f093e113c6fe449f857a125407884c882c309446d0405781e20584049849f098601cc02b844f0a01015e07884ff099e015c1de44cf9a4e18046f944c381e2024c1fb83dc893f03c404983f7023e140420f83dd098634b430087ea88cb20ac1004161893e113c2808465083e058403384c389e20842232cd27098631fa0b0c3f71ec5052e0b0814a82570fdc02880f1159502c6337806d016204ac22b405181e211942678051192a389474c8d3f004a125415e8dfd0993138436b8e6480a3133c40284c9192e39dc6a08e29004a107c6ff81cb088213dc02884d489ef35042348e6905b20ad454944c98992009427b850181e238746fa8d370dae125415e84e11cb913fe2a0825e89ef13dc26444fd9a8638ac2788e0089ef00941f0801f083e125415e88210b6e0c5c0ca908e89e3125442644e1815e))))) (q (q (q (ReplayFast.packedGroup 6 0x3c428182150cfa02ac057837306d210440e880cf02e6046406d4113825e04ea083c85d0a323db207bc03107f2259402040b18156161c2be80b1024e0922077c53b006100fe15e84f1007e2c6a075c54d004e0d0c28f874480bf19f402f40cf88de0e3a059c2910821026e23c8c7e81130fe407583ca80bf03bc2c982df20fe3fbc26240318082017c0188e950206006c67680650111022e5c2846a811313bc43c403180be00c40448041011602cc6fd8e870916017c04d8e97019e0c240a883d91eda012428c883103be1c0c78a80a7080e394c20f84731d2234f431a8f1f11d21ce42fc40cf826e0d6c18b832f1ca6005464981df1e4234f405dc2bd05f63d1a059c0890116017c0208e8701363a5c198835b06123db428c801f0e060cdc6cc409b89de01940ef40898116017c020809b09de110c04480650612148402e87448137026c045805f01660c2437d8e0112c63a3a059c041026e0d6c338831701661bec7008e8f1d3e14842eb87a9104e0724419822f0ace0f4a059c48b0995026e02f8041023e0224198801f0df606546d0408b8082128423f867d087e0fdc202805b04520cbc32182f10e0a195202fce770082026c0038e71109214840768e1d00ba39bc02f8d37092a175c413836316361bec15886571cf1017e020808b00bd026e0208e71013639bc0598d3701761bec1f38e790886387205dc0890d6d02ce28e86b6813739c402084a10d6d017e020867d087e0fdc20286b900bd022e33e829681131284221830902820c5c28e850f066237e46938df1063a077202dc6b900a1010600080f10002016c00080410062014c0058e71109203b42908e1d00ba39bc03b867913fa393202ec5731e65010600080f10081016e73b81031d29010600086c70063040c1c44001800239a4018805b1a82010402e8e8d091a029c72c8071853a06cc416847080bb101421f80a700be154c220405b8062000473b83f900823c7c24f4041800211aa01bc195010604cc26a4001806200dc0008041094e099201bc001006200dc020ce6105220eca01ec51902c500de0188405087e00f402f80370c6a1ce40b18729083100f619f832f0c86106438387390166164c118403780620fe4202825c800300c42028037087e122c02084c1007a000429284db100a0b9403882b900b60b644aa8df080b700c401b8041007a000403882b9091610fc29284db05ca016c4028247080a130404481b5039615341ac85b7152a009c79589db083a1c34067805c8113041c2184071820e168202dcdf51c9a34dc02d81b4807f3d441fe803e8003010401e80370062091c00082bb00e21444351407184d61c040cf400180e2019c15c8247091610fc6fa8e79068e136c0538667067e0cbc64680011e5600441ac8d9309ea26ec08981ec80e334dc033c0a70a99010601b80310082019a034c107077901061fc8f1f0081019e1fc82e5075600b478d81d080830a441de403780620fe40208037002a007c2428c911b2e3c7c69d80a705d2394201bc03d008200c400d809b006e129c7f682050176084466685190396125415c831b081500de202809b006e007c1fc80f7057201c40348067011214643c68567075a35e406580d0811319641b0808a80cf12e471580670dae2e1472d406988620224034407187f201c42c98b850f1a14640cf86590666270c35140f787f210142d0821100ce2e14068c55300a100de0e8854d006e024a04dc2f90731022e0cf80a71c3101a6693819f014e37c202dc35901ed01060188e6f007a0e6417c8d37014e3934280819f0b26022a01ec53b006300c474a84410df606541868ea106460cac1bd80da806300c401e8e631ce201040538e530dc2034474b40419d0e029c729801f05f236641748d3c807b00f401880411cba37cc02d843f0df639ac4b181cd070205ec1d8405b9cc2029c0958e4a80830104034843f0916029c0a985210df6175c1c58f33105a007c00d896308ba159c7ac8309028e060404d831700b6363a0a3c1870972071c0a341539be2073c6f686fb1c020e040bd843080d301040348521080a029c028801f02a639442938d9682a71bec32382f90c6a051c03b88af059d051e1f08e5a80d337e40538df100ee115a020cdf50a42010473786fb1e663c2473c8573105a38747ac8181062e016c0538e4c808337d429080a71c9a067c0fb403f90622a1a01ec031007a398c73884131ca600fc743848b03b6083c41583fd080d00fe2bf81de807b00f42e283b2807b00f421f8031082600fc18481dd0ae620d419880a30f760d640e781790392037c351403f806200f42098025007e051c0aa802503c601a40dc80df09ca0c8406d403f8826064422a86fb030d00f60188025080a00f4737841300a203f4051839d07ba007c6cb819902aa109a01ec4050826014431a83f709d60bb2018c46b03f600f4018803f02a615340204153802a324c2a6815e807f122c7388df50a42175c799838b0822074441385670ae611743f48e1d17f6263c4394031807a00c401f8413008310fc18480151926073c644403f806200f401f8041002a319c1288c888137223c4e48f84808322b400a8436807f122c0a9803f104e1f6c784860d0a32322416687fe807f1fa441984490ace259c1ac838104e60adc72985711cb500c601e848b087e39c464680310612) (ReplayFast.packedGroup 6 0x91473740358c7600d4173825680e31a0c04280f10062393472b847708be1acc2108997007a322201ac675026900c624680f100e1009e0188027006a34f469b80f1016500d62098031004e02d403380351ce2021473640679bf602146fb4035816a00c4013803500ce02141c8813280cf04c473e4035816a00c401382c5006a398c0428e5e806b02d40188027025e019c3b6832f1cfa3a5c7118045006a0d4c56240b5804e00c405a8e71014f03c40538391082102d60188027025e01a41c480b480cf03c4033412f81da019a018c027006102ce05385d28063139c09780310166049c1198e6c825f1db405986b6816b0cbc08782f5058a1e3a059c10300cd028601083ae804f009c07880a70722134a01ac035034e138c33580a51e09009e01080270c92029c32d4027816602840138d53016a06446ad40b5882634ac29086fb00ba35743078d2e804f02cc0508413025e1db400e80b5004e051a097c4130166028400e812f016a04e40a3c807014e106a09cc3e70df6234c0538400816b02d41f28224825f004c00e860f046a04bc05383e50ede201c4b18224804f00741f386fb025e100409d8dc901c6009c31f8063036e0fcc18285cd064902ce09c86490cb602cc1134139827208441c385a101c602ca09cc0a10c860074009816d028e19d418a80a70271051e009816d065e104c0a3822d02e60f9419a8cab08360d641dc4173803a1ff20b6c643033208d20a3c32f0c8601cc434867d062a106417882f506a205f40b641398df60e4463e40a1803a02840a38139014d0286050801d0eda08cc068c7fd1b8102860b980350c8a007406881a704660cbc27185a1076635a46e38ac508fa0b6c07682b90472126c35282ef03960bdc12d8dc50cda028443782ad0449066633482ce83231db43fc418d8df635520c3cf6b00a613ba0c0cee30df63b6a0b9c32f158a069c160827b0ad1034607480d082e31ce438883a90abd05a61fc8394827f005472e40d38c5a19b424982b9027e0a1c4da81d30fce11743f180d312ad058e2e1847a82bf0fe43218b0682ab39cc00d8ce882a700842ff41478042004c6504141807e367a09dc0210032342209ac3f9117d04ce01f8e82826308cc05540cb80321862024c46501da014c00580cb0091041e0188e5e816b008424b40498bfa04c402440ab807e3a52024c6cd08ca02ac071824d015602d4083846501da0c2407181330c96038c0168643065e08dc1588f770fda20dc32e80490269041e23280ab020e02d407680e3005a007400985490c860cbc00c8c770b2a08dc1778467198a035425f8760826b00744494133803a378a055c0ab02630d7436f85490ee5049e01f8e7681571b3437d846501c602ac093801d1ba1049e37d8126825f190c03a41278d9a04c42328127025e03b407480e30612007411e89631bd504c636680aa825f038c747801d1bb504ae3c28446824f119408380ab0df6038c08185ee8233006400e8cca820f00b41688fff013e12cc46c818d0bda04d205ac0311cf902c601f8878815303542b040a187ee128a04dc1e7018d00fe04d80850d7e00fc2d4409b81ee1afc06780a901de02742218119061202c409583f5013600a40508573020e34dc08183430db5028635f80cf005202a4077811901620fd46cb8e8901420d0c05a409b8d7e033c05480ef0886046418480b10256049c2b9828d070601942fa84ef039603a404d412b83e6147208cc6bf015203bc2f380ce820f17d40e587d10e3610c206cc6fb097102a607b83b3020e046405887cb0256036405485a081b31afc067812b0162041c08c84110f9634dc06c80a1025d02a608180a9042504be05487d0825702c435f80cf020e10441fa812f01b2040c09540d98c820fd435f80d91ce504be050812b9e3e1f42058c6bf019e041c08c8411025602c43518641005205a419781a709c6183c11b866d02060c241588e751a6e123c739412b8d460cbc2a485d1049d02c60148e51016239ba054c493056e08040d987950ace15cc054830903920e042764127835a365a08fc1cb0559046608380770d461afc06781070cf2069a089c67d042d041e07780f78b623662077c6fb1b42007c73c40eb81260ef2068c44d14fa0b6a067c0690b51032e19785490c8627f42ca82ef06da0f441e240b3804e024a058c10309c502ae03481fd1cf9017e037808500bd022e23a8e1480d300fc73b8031008202ac034808b087e006c676814907f20e541be835b072e04ec098858b0851022e034803f006201042028e8d00e6034401f803101e20fe404540ab806201a40558149008201a41be817a815700c402080af015602c40674069888200fe01880f1008200fc277806500d100fe075843f016600c402080cb01de03dc26d803f05221a8c2d08473086100fe2458d431cb639e401f8e0081ef032c123806f06b60e5c089835b062e04dc35185a102e21464195878d0bbe0d7a065c247087e03c41fc80f7020e046426d8f6d0a32032c3c6411981e20fe4037837d170a10440e8812f10e5041e25c859b032d03de21f80f107f20cb408c8f2b06b614d408384da81d702cc0188041080a03ac02880f71cde007c2a98d96823312e438d819681d703c41fc80eb1cde01cc05580af170a10440e88451019f156c04c40b3806203c41fc80410a0602cc020803107f2)) (q (ReplayFast.packedGroup 6 0x200c18280da82f305e41fc819d01e23c7a0cec2610317024c208417987f209a404982610779010e04280431c1d049624582b7024a1f9c418826f096e111205cc06301aa008c25d80b88267216c5a7900507e2086a044c3f7011204ca092cf0b1e2a101c17182228193018419c4093819210e40498125061605e40c58007007505e618587650622227c367837706da103c83741258126049433d837f02f20c2c3d0829b078e10ec837417986060a648454125824a024c04ec30b0c561ee43548635013a15bc3cf415986ee069a092c159024a024a0acc093061618c410e8155a0de0ca483c83550e960c420a3c1c5007504ee2b98178824b0c2c092863104aa03fc10d82c3029a0c4438f87a0824b0ddc19582ee813b002c252409381260274185863101fe086c14c834501b5027618580930c6223140d1406f86fa03b4037819c812700ec0498439019202740818154813b024c21c8130812718c418581251276086c0d7906f0276049449d809d0c620c2c10d81af20de0a8c406840f012600ec08180e90d42087419587a106b2114c136887b09b904ee1aa821d02d6098a092c0c90d7a1bec049c09d024a24ec1858631043606bc8378355043a06b421c906f0c620c2c10d82a3081e0b8404980e90d42203419587a106b20f04136887b027502760a38505028e027421c80c902ab007c6da414788720274098c22d1d91027621c80c9013a04c40a385051ba5051e04e801f026310e477280f58df63bb204ec0f50262141409884390192378c092893b013a117c6ef409d861618c401d821b013a0a1c0aa41318872032406840f5803e0c2c3188439043a03d40d9893b007641bc350821b035e002c074886f06aa051c37d864102d61894194867f0aba04c46ae4147861618c410d893b035e41bc1aa82870df63b8c0a381591e0106ce01d80170d9503d621c8ef5061618c40648125127600ec350821b01d2054471f886f050e06bc08881e101e9049621c80c9024903fe17e900281eb03d407f89d0835b05ac19441a786560bd20d2c6750c6205820d1c0c909bd066633a8a6e832f3b8c76c8e0b068e38ea0c8c0611e49060e1ba82f482fb006c00b8dbc824b07fc0928dc0818f031c27d416d8cea05861fc877e82b31dc40ea415586c215dc3e640c98c620322056c5210a550136026809701262bc4056834082630864098821a8193038c309404d809a2bc41a090230191051e15b848b12d504ee15b8924827301ac0eb4135856209f2099c08d0cca140a098c28703b102a601180a8806f00dc1b341298c0e068a065c0cb025104be32881548243018442b410d827612e2082c027073503ce1998424816b0e3416340b3804616aa04ec0f10d590126729803d8092009a01ac035007a090c69e407f88be08ec1dd407d8cea016a01ec0351a6e0f7c3478183006b00d403e80f700fa00d4738803d1cfa009c72980e305d20484731407d804e01f403f869f1c9901fe03f803d004e01f4727809d1ca239340818378813b393421f8e4f01e605ec72b83590702117c1848573041a212c3df407f804e1f2403ec03d00fa16a401e807d03fa0ba40588e5e80fb01f4059809d00fa01fc058c37f02f501fe03b80f301c605ec0ca830d06b20e0418b81cd01620dbc03f8e60816339a47468e771d3a3d8479d871c813b01f404e80b101c61bec05a407f9e8e1e9403f40b587ea065c2de84b8813b01f404e80b3807e110204ec6fb05d239aa03ec0b300fa00d41bf809d02f601943e8407d816601f402980b5082204143e840b587ea01f402980b500520d0c06c40b587ea021c0e840b38eda011426580ef0166038c0bd8195061a0efc1c283ed0742046c289851501c608343c8802910ca07c2059c0450c7a0fd41b2817b032a0c341ac80b3097209940ac85711ec21f4c3f6828f15f902ce07084e900c606dc2a3840306961e4204ec3f50166061c31e803f013a102427740b381c613ba043c12f0f0500f601a8027007a394c738808702c2398a043c01f1b3201c6144817a807b009c01e8071010e1a8c21f817b032a0e0419881cd07ce37c2043c07100d200f420280271ca20fdc7e1805080e300f401387c880b73f04028403d804e00d401e80b300b61bec73581a51cf1019e2b881b280b701a433b863b087e1bec35b8137010e0f641f387c3003e065c70085191b420cc419b403d80d21db40348405004e0144314880d099500d6042803d00ce00d472f80270cfa10fc02d4067810a00f401a8e5f00ce39b4086806504ed019e01e80851d0a39ec0138e4f006a397c273844f00ce02d41738070816b02141fc8671026e387c23982691d0500f601e80b38eda01a201ec069006a009c01e8e5d0cee02cc21f808500b70fe402d40b380d218ec01a8e5d0cee0c541fc878305261cdc6c982530c2d00f6034803d0cea0fe421f8085004e016a01ec0b3006a02d401e412f9006094a05ac3f900d219dc31d83150f060a4c39b82530fa100f67338e610a9611dc22f80f11cca10844cb803d191502ce1fc826900d100d60428027006a01a409982e91c9d01c604285a8806b021401a80271c9e0ba42d44035804e00d41fc863b0ce602140388031016501c61fc863b0ce6021403880b3917e0142038c6831cae393431d867307f2021423b88bf0d6500d601380710d06021402883f9006a) (q (ReplayFast.packedGroup 6 0x6c64685031cb9011601a8cdf19ce316c03580231ec9000603e8021000100be06a80610aee0d8402a400180fa00040178045015200cc37d80811aba0ba42f7408187ea018425785ee808b01f4017801900661ac2017c00100fa00bc019808507ea011401480a503d6020477a8ef31c7e3bbc1b0827f085a120c39d88b6810300a41fa80a503d600bc01980851dea3bcc71f83d701021f9a022c00100fa021432d402f805e02940228033010a0fd4049821d005207ac26380b501ea3bd47728eef139e0f3413f40f5814a02d4049804500520fd40f584c7006602141208ef51aaa0d8459940b580520fd40f581910ab900be31e808507ea00bc6528d55047e103405a402f814a02141fa802f00c23e0433040b586ca3bc2052c085041101f6000807d014a02d40818093006a15ac05a810301ea0c34049801b06de33b207ac093042502d60498035005e0fd405a80611f02049a05ac6410df603d41fa8b07016903d60498e78816b024c05a81951cee39d418b82b70de626a205ac093024d029603e8001014a040c04980350ad6024c042876d0169029603e80930df614b203ec0930002021403e80ab0c363a5203ec001012600d431e808507ea39c41b28e93014a15ac04981de808f2f0c08d81bf070900ae01a801500360b72000c047000200ac01080931cfa024c37d8e850206056439b8093021616a2015c00100420fe40008093006a03c403e806101ae00aa03ec0470126338c036817c808f00040108093008e10fc1fb821d00fa01a2036c17b061a038c04c85110d22062408d404f861a0afc0a4403180620bfc0ad8546808f00040108001008e01b4347806d02f6099c0ca8093062e0d6478c82b100d21a0c0ca817b077e0c34071862d006a171440b804f01d7006c357404f9006038c0278719070a21dc7da406d812601a43b6809300da18b4049818500d1013e03081b70b9a0672023c001008e013c0ca817b062e0d6478c82b1032a05ec1df830d002a024c03485c51006042c01a80b501d604b438140eb8e323d0c0e38bc30952058a05ac11503bd013e05a809300d200d40278411029a084a05ac09300db007c3db8d98808f0004049803507f203c4130802b84263c7c0d84001800200ac05a8047012600d417485fe808f000401580b500da011c049803500660ba40b985e0808f19bc049803509560ba402385d90066024c120801d0d4a10ac599406d87ee024c01a803301ea0ba4036824501d63bfc37d8ef081d700cc04980eb02e61a9a036c2e900d903d615a8093006a03c414e888901ea045c07588bd1df903ae00982010f2a0a2c110801d05d20ad404980eb18e2371c0128495033e1dd421840f581e208043ca82b5012600d407a81111dee3be4227828b092a067c708877504410446120801d081a0ba46e240f581e2024c33a84ab01ea09040b2812e81eb00cc2068b331dfe0d8472140b5812600d40198d5d031a02d407880930c5a05b46ad836f061a168205ac093006a35640788033016a355c31481710a22168205ac093006a0a2c07882110daa05946ad406d80da00cc00e8de90df6377a036c033081a090400e87c51bb900ae0498001006a00cc01580f101da03a4071886f0bc21fe415a819700661bec77683191c2d00ae0158d53012600d400e82e91b7d00c618281748057024c01a806d05d217fc0188033003a0ba42f0802b1b9101b60368d55012600d401987f880db354404985a10292024c0368d590c5a024c01a80331aba1b840c28d5a80db168434080b480cf1f7468e402b891a019a000c02b000201b407185e101c600cc0b94091803a372a036c02b0002024c07180cf012639c402786b680ab02440d0817702221eec1438835025500ae000814b00660604015805507ee01b478f80a980661bec1fd406d80da0fdc78e81a680ab089c1fb8f1f0cb500ae02a803301ea0154019802b029e024c37d8f01024a1002015c0550066099c31d814f031603f419880a300560e740bc834f02ce0184054418b80661bec0c5817b0bdd062e0198e170a421cdc0c585ef01aa0d640198267061a065418b832b03523bec35487b903560e8c0fc81b28353090458c84d70fb6120c3f489df1e85062e01980930801053e0198093022b1bec08640559dca089c0198ef500aa1b84779405580c200cc133805501fa0cc4051839d0cb602a606a81ac80ab01540bd85e080ab196c0c58f1f0e6e02a4378814f035201542f0830d11160452054c0d506b200cc1338093043a3bbc0d7828701920e840d9825f015106ce0ca86fd0ba906be13887e70bc23c2c342819483170d640198ef1051609c43f38f0b003a37041868195062e2c642ce8eee829700040c5814a835b06b4015817902ae036a0d6c2d307861e220b3c5c502ce3eec297872c8317024c738818b0df639e40a6c68f02b2035403087370bca0db41c0814d0385062e04986fb1cf205642088633090d052e0498001029639c20bcc4e507aa0e120a5c0930df639e40ac8737077a042e31980da81af0fe408540378046037406b82a8800303c4000806d07f200dc085c511061a161426a84af0a760d5c38b4037800201b404983f90296062a000c00107f203c478f81a302160522000c17904ce024c0788737000200dc26941a7812607420d1c093077900060008e6c82f30fe41348178833b) (ReplayFast.packedGroup 6 0x206201fc0010126038c0788053001600fc7318e69043e015a02ec05d1d6218ec37d81471d65013620280ef009a0382077c0ef01c21bec759863104aa0c2c0aa40ef813a038637d8eb30d1e1a8a058c681007603cc35185751d56038475180b1108d038672686a301be018c71640df840e037c70185c50d45037e06f828b040e03cc35183ab001a05ec0ca810506b20c5c0e582710fce1fb428d87bd076e04ec75385fb009d037e10380e30d45036e31880cd8cfa033206ac7210e25032e0108e4e8023018406b80f1001a0042064c049010a393a016c02d004d02de1f180ef016d02f607f81e8816f005c62e40b3831e05c2008cda700223272052c0171b55028e755817b032a064c04ac0210091021e071808680c70c3403181b70b9a0c1407082f10a8e0d2c06d408f8042396a03ac11f020901660028556809f023c0278ebd08723942027cea9004214147284037809e01b2018c32b021500360028f1e80130034002c005001600ea002c00507ea0024018809501460294059805901aa00dc0f78071001e035401b83f902460b5a038c00b0c46082c0b782f280b300d402c802101ea00d41fb862100ea0fe403880fb1c1d01c61fc80f507ee21bc0a880711aaa072c80d88da80b303d400080588167029404a8001016e02cc01a80f500b102ce00580b305e902de00582f5021e07a2052c30100161cca051c0310016028c065832102420bc2051c0a3012a000401883f9001602dc0528e6300660cc408788ea814b02dc04a800107f20fd405280b9801e041a052c0950002029205bc0090c4603f41b984d901b502561fb83f90246032401a808f07ee18840188075012a032401a83f90246041405b80bd06b20fd42b980211d4e123435187b503920cc406f40b7820a0fdc1fa83f90e5e02e404783e7016d032604a80b38016049417880c906960d2405940c9877e0c9c06d839f0191049606a800500120e7409083f110ce036a090c34f069a02ca05ec3f9024602e60108eaa816f00847534037800a002401b409587f2048c0bd86a2806f0f1c1e480b680630fe40918037001200c4351405987f2016201bc03701ea025401b8082812b0004311813707f204c2047c0211d5100de00280370012035405b81e50016023c1798fcf01b606ec1d280c8811f001401b800901aa02dc0f28f430bd6264c311813707f20fd4310836b02fe036c09080c9055609d40ae856306461cfc05e872c806f188c09b83f90246002c092812b07da0b5416b80b9012a0aac01b812104ea0574059808f06920bc201bc12507f2048c311813705aa0b5c05c8fcf001206f401b4095824a0fe40918623026e0b5416b80b901aa3f3c00480950fe6172c01bc17f006e0574059854f111504ae0928623026e0fe409182d501b60dac0dd844b019104961e3810a8247187431087c7007904761878643065e0bc4177800300a60fbc10d4105820a351204ec09d061605aa08dc7b9097a4234447876a820b007c689817b032a064c08240e581ca024c26885a0822f024c041411182d201b2085c0ed030503de009803481cb10e40824083804200d203fc07f11aa009a03fc07f01ea0394689801f1a8901fe04280f51a8e03dc6a48111021603e43488083067a35342b3851900fe352a088c0f51a89042e07a801f1a2503de07a84a71962006c6a240f5812600cc01a407b80f63a92077c03900220f8a06cc021003a3e046e440cb87d20094074832102ae050c800813c8187014c005877e81830a5c0134077812601da05acec102063ac204fc03d1c9502360498e6d00663b8a015c021005501ee0498e5f00663b5a011c2cb052a0dc404684b3013e0304011880e80ab014402a880d00a601ec0a7405580aa0142043c0650cee200c1448283050a0bcc164812280ab00cc37d80211dd90146028880d00a6015403dc73704a501564068093077a161411340518126008411284851dca0fe40434045893a0a5414f81e8801f003c00080a500a2003c0008045028a2034029816500f50146007805100aa01c637d8071004200cc2f74055801e014405484f30cee02d402a8160816b0f3c054c63b0cee0c54054873704a6058403885e08153024c113806d07790146007800100a20296273807d80660166010813080a30004007804500f610fc049804f076501160008080801f0004049821d006a003c273805900a201141528677093a0b2c0358295073e195c052807d099502960498035014a12cc24240459cc20fdc0224059801e024c01a800100b202a403080b505960a54144865701dd02d60498e5d016a1a3c1d840b58126015a054c093006a020424e8295023a0e7c0d382af0336036a052c33b055d016621f800f012600d400080a501520a541448411052a0dcc24e829f01b60a8414482cb054a018406a87191e861e243088157095210cc02c40a98002003c049876d00ad0296049803501020b2c035865701260362040c09304c9003e000800e80fb030425980c3011901163238e610eba0662007c00f008a00e4049803500fa398c14a8289060d01f61fc807d012604fa007c0450072024c065800f01260fe401a8cdf093a0a543c1839f03ea0aba022c045012600d40408e63052a0a2407b4081806a0fe40788f1f191601f63c1805587b6094a022c093008a015400d8e7080ab024c01a83f901e2)))) (q (q (ReplayFast.packedGroup 6 0x6a003c085002e001c0078010802f009c00b80110037009c00d81a5009d006e21f8024802300442a9802c8023009c0158001006602140258eb70022006c6794011810a0004008800101ca00fc0428ebb0572006475c86e909ce032443f87e70fc61b0a015c033010a001c1fc8ec5004e3a94049802a8067009c02280190066000c75740338002001c0238041008a001c0498032808f011c02280270032001c02982411d9a3b3c37486e501ca1a64036806101ad011e0038ecb008b00fc0108068803300b400c806c8067009c75140198032001c0bd830d032a14441df8046803319b41fc801915d218bc3b2830b01aa029200cc0190d06021407c80ce80330064022803302be016467880e7009e001c751801700fe1a0c0698eb0808b01640af8007008901660af8021006a005c01a80070002337c006805880a7001c75140378042007401b4051802e020a025c007010a3b140008ea6805b001c01f80a7005900de08680631b91009e21c80a6804b10e40128027000e00dc01640459c9a000472e4025806e009403083bc804b001c01b8025005b0ecc00086a2804b00b47b24023800e02140074007808a009400e800509ce008c05480068047008c21f8036808b008c21f80050126021401b8052804b00140498023087e02140128037019d00960128005012600d403580d7077900960028093006a02fc0224023804602bc01280bf03d1008e01180050126087404283f9009601a433b805a809700dc1124023810a008c00280931cf6024401b8023800a01dc33e807308b202bc1b4802309aa065404c806d02220284025808b0b7d008e002803100aa01cc0028093010a00d401180d70061008e0028093004639ea01dc051006300140498031022600ec01a40498052023a01dc01d000d00c6002800701260074067402586d20172003c0250df6001400380930bc20502012c005012605040198024800f001404981410066001c012c0211b91001e00280930282001c0108dc6800f00140498141004200ec0128085000e001404981410066370c6de8c710d2636fc05980c30c6a063c39c85090a1a026c28c85331eda0374184842f0f32046c055806f00620e9c21d403b800a024c0a080210cfa0fe400386b91b850096002809300260502003c0250076002c00280930282008412085a11b8e2c5c15e8f590566001a01dc1a30009001e00280930282001c012800b00760af40428021009a014c2188225092a017c2708d7e8077008468b4025800a024c2698140800f00140498141002600cc012800700ca025c1da4025800a024c0a0801300660ed40028093028200cc0058067000a024c0a0803b004a090401980491bd6378c6e880ad1aed012600280930282008437d8dc0800f024c0a080190066001a01dc019000a00cc0048007800e3312004c0650011002e0028093001a0ef2002c00505c200ea002c0490076002c00240498c6200ee00285fd004d005e1d5800d01e5001600b803f075603cc002803b01c1005e00b8eab002e00fc04a403b804200ea00bc03f002e00dc351403b8756022401a4017807601d43518017009218c40998299017a02ba024c67d00920a9c03a803b0d45012603a80b7007711a400bc03b00ea028c33e803b00ea36ac00b8cf5054e012200bc03b00ea005c0518daa8007000c05840b3800602ca004c0030011011e00180468057000c01540c38006031a060c003027102fe0018736816b000c28e40ab80061062052c00319f502860018558813b000c2b540978006100a047c0030a3d0036001800c8113000c2814075819a19f431880c0807700ec27380db007900ee001807300750176001847e807713bc37d8eb3000600ec0474059814207ea029c1530b51008e0448022809b000c02c403f800600ea017c03d1c9d007e73e80931d69002e005821b0626190c0e0400b8c860a640e040078df60462001c0030c9200bc049800b01de03a400f80070eb500be00580c4803f002c07780e901e2381404987088017007c07180f10006002c0178093009a02ac0118034805f000c07780e301e236ac024801f001619f400180ef01c603c4029824b007d002e00180ef003e038c078802f0126002c115803f814a33d2005c0ef000600bc04980f1007e3b0400f804f0016038c0768053020a072c02e8cf507fe231424882eb026a3f8202ec093014901360018648805f03c407180030b4d002e00180f101da03bc71880931c46038c21e40038016000c08180ef01c1002e37d801f00a603bc003830b118a000c071802f1b59001e837801f04b200fc0058007030e195c1bf87a1013a02fa01fc03f003d000e081809301c6007c00580530f06049c0198003000e1bec06c403f8cee030a00fc0ef003d00be00b8cf6803f00bc00f8103007e038c07480ed1c5a36947018ea701c21484026805d009d01360268462805f00fc00f8103005e33c407180171b4900be00f8103007e03c4029800b005e02d410f8846805f03b400f8103007e38b475180e91c06037c7578097009e15cc07d805300ea00bc759866d0d0d025e07180970d45037e07d801f020600fc0768ea31c5a037c7268255108d03ee01f80e30829007e01f80f101c603bc6d5801f1d55012600e804881df03c402bc03d0616047201fc0e301e2024c000824d007e00cc00086fb003a) (ReplayFast.packedGroup 4 0x3400c800501260f9c0868401009a385a009c003001600346aa801900263b940028093006a004401d8055032a3bcc18b84950211004e001800b001a355400c8005001e10fc00d801510de004a00dc003001a006400282a506b63bcc18b80ba8027000c005800d1aaa118422488350f760064002800f012600d400e80d102f617141ac89171c1d002e00580390022006400280930026069c208808700d1005600c800501260c22005c00300320014005800f001a32b437d8ca4801701ac00580891006188c0388feb03d20a12006c003003200140498015001e006c0108035001a03aa00fc43f00aa001200dc005001e024c00d86fb0042326200dc003000a024c38140198006006c00c803f0172027a00dc03f0006006404f8035013a020200cc003040e00f403e8017802e000c10380e11d55005e10380508023000c008803f007a006464e8013000600ba008c0010006087400880168033000c008801b043a006200dc01b0006163c01e401b9d4e00fc06540198002005e76a86fb00f500460018011000a087400b8021003d005e37d8011002e00840028093016a3a1200bc011022e0012008c0031db6001437d808c801f02d407a400780ae000e00180230021000e0078007004e000a007c0070032009c75740078042004400380350126)) (q (ReplayFast.packedGroup 3 0xd2006c00b003203040018011001a35540018019000a00340088ef30016024c0078ef5002618dc31486ab1dca010c239801b0611004e001800d0022004c7788019000a3bcc15e800f012639c40058eef0f82120c24986411dca19f403980490502116c094831e8027006403c800a8023002c00c80c100220064002800b001e003400980970725004e00c806500320014049800f0229004600c8005012603da005c019000a024c00580350022003c00680130df6357400a8eed07ee19f435c8efb0482007c0188f010b8a14ac2908e16802b0064002800f0016003400986fb1aba024c01a8011087e007401b8014803b) (q (ReplayFast.packedGroup 1 0x1c00b803f000600f400080511c99000600080110006006400280930016003408080350cb6006400580290012000c00c80050126002c0068101044e) (ReplayFast.packedGroup 0 0x2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34225 : (runProg 6 (evenMask 217) (s34225,get4 s34225 0) p34225).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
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
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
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
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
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
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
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
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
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
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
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
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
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
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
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
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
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
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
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
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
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
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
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
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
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
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1635 := (m.upC 31 0 [29, 63] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1638 := (m.upC 31 0 [27, 63] (by decide))
  have Z1640 := (m.upC 31 0 [23, 63] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1646 := (m.upC 31 1 [30, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1650 := (m.upC 31 1 [29, 15] (by decide))
  have Z1653 := (m.upC 31 1 [27, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1991 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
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
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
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
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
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
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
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
  have Z2468 := (m.upC 47 0 [39, 63] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2476 := (m.upC 47 1 [46, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2478 := (m.upC 47 1 [45, 39] (by decide))
  have Z2480 := (m.upC 47 1 [45, 15] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2483 := (m.upC 47 1 [43, 15] (by decide))
  have Z2485 := (m.upC 47 1 [39, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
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
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2910 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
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
  have Z2999 := (m.sepC 58 (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3140 := (m.upC 60 1 [61, 52, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3146 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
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
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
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
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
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
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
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
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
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
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5887 := (m.poolC false [9] [15, 63] 1 0 (by decide))
  have Z5895 := (m.poolC false [12] [15, 63] 1 0 (by decide))
  have Z5903 := (m.poolC false [18] [15, 63] 1 0 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [63] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [63] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [15] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6179 := (m.poolC false [9, 17] [63] 0 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 20] [15] 1 0 (by decide))
  have Z6193 := (m.poolC false [9, 33] [15] 0 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6195 := (m.poolC false [9, 33] [63] 0 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [15] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 53] [15] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [15] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 20] [15] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6302 := (m.poolC false [12, 20] [15] 1 0 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6311 := (m.poolC false [12, 33] [63] 0 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [15] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 36] [63] 0 0 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [15] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 33] [15] 1 0 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 40] [15] 1 0 (by decide))
  have Z6474 := (m.poolC false [20, 53] [15] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 54] [15] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [15] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [15] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6610 := (m.poolC false [36, 53] [15] 1 0 (by decide))
  have Z6614 := (m.poolC false [36, 54] [15] 1 0 (by decide))
  have Z6626 := (m.poolC false [36, 60] [15] 1 0 (by decide))
  have Z6634 := (m.poolC false [40, 53] [15] 1 0 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 20, 60] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 40, 54] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 60] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 54, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  intro h2 h3 h5 h9 h50 h57 h88 h89 h98 h122 h123 h127
  have u2 := posOk (f:=f) (i:=2) ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mpr h2)
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u5 := negOk (f:=f) (i:=5) (fun eq => h5 ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u17 := (R u2 (R u1 Z6 1) 2)
  have u33 := (R u2 (R u1 Z7 1) 2)
  have u66 := (R u2 Z35 2)
  have u25 := (R u89 Z1254 89)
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
  have u63 := (R u127 Z3211 127)
  have u128 := (R u127 (R u112 (R u96 Z3300 96) 112) 127)
  have u81 := (R u113 (R u89 (R u65 Z876 65) 89) 113)
  have good : Claims4 f s34225 := ⟨⟨⟨⟨⟨⟨(R u65 Z24 65),Z3566,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u112 (R u96 Z819 96) 112),Z5036,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u2 Z1730 2),Z6322,(R u2 Z1730 2),(R u2 Z1730 2)⟩,⟨(R u48 Z2471 48),Z7319,(R u48 Z2471 48),(R u48 Z2471 48)⟩⟩,⟨⟨Z263,Z3820,Z263,Z263⟩,⟨(R Z1091 u81 81),Z5205,(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨(R Z1976 u98 98),(R Z6769 u98 98),(R Z1976 u98 98),(R Z1976 u98 98)⟩,⟨Z2734,Z7534,Z2734,Z2734⟩⟩,⟨⟨Z486,Z4757,Z486,Z486⟩,⟨(R u122 (R u89 Z1337 89) 122),Z5377,(R u122 (R u89 Z1337 89) 122),(R u122 (R u89 Z1337 89) 122)⟩,⟨Z2158,(R Z6994 u98 98),Z2158,Z2158⟩,⟨(R u122 Z2984 122),(R Z7765 u98 98),(R u122 Z2984 122),(R u122 Z2984 122)⟩⟩,⟨⟨Z650,Z4928,Z650,Z650⟩,⟨(R u89 Z1511 89),Z6030,(R u89 Z1511 89),(R u89 Z1511 89)⟩,⟨Z2328,Z7193,Z2328,Z2328⟩,Z3324⟩⟩,⟨⟨⟨(R u2 (R u1 Z45 1) 2),Z3639,(R u2 (R u1 Z45 1) 2),(R u2 (R u1 Z45 1) 2)⟩,⟨(R (R Z958 u17 17) u51 51),Z5070,(R (R Z958 u17 17) u51 51),(R (R Z958 u17 17) u51 51)⟩,⟨Z1822,(R Z6410 u98 98),Z1822,Z1822⟩,⟨(R u113 Z2513 113),Z7403,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z310,Z3862,Z310,Z310⟩,⟨Z1131,Z5237,Z1131,Z1131⟩,⟨Z2006,(R Z6839 u98 98),Z2006,Z2006⟩,⟨Z2772,Z7563,Z2772,Z2772⟩⟩,⟨⟨Z518,Z4779,Z518,Z518⟩,⟨(R u89 Z1389 89),Z5561,(R u89 Z1389 89),(R u89 Z1389 89)⟩,⟨Z2204,Z7048,Z2204,Z2204⟩,(R u123 Z3034 123)⟩,⟨⟨Z671,Z4945,Z671,Z671⟩,⟨(R u96 Z1548 96),Z6106,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2346,Z7214,Z2346,Z2346⟩,Z3422⟩⟩,⟨⟨⟨(R u2 Z157 2),Z3679,(R u2 Z157 2),(R u2 Z157 2)⟩,⟨Z993,Z5127,Z993,Z993⟩,⟨Z1873,(R Z6554 u98 98),Z1873,Z1873⟩,⟨(R u123 (R u113 Z2615 113) 123),(R Z7447 u98 98),(R u123 (R u113 Z2615 113) 123),(R u123 (R u113 Z2615 113) 123)⟩⟩,⟨⟨Z352,Z4060,Z352,Z352⟩,⟨Z1185,Z5268,Z1185,Z1185⟩,⟨Z2026,Z6908,Z2026,Z2026⟩,⟨(R (R (R Z2808 u51 51) u53 53) u63 63),Z7614,(R (R (R Z2808 u51 51) u53 53) u63 63),(R (R (R Z2808 u51 51) u53 53) u63 63)⟩⟩,⟨⟨Z561,Z4818,Z561,Z561⟩,⟨(R u32 Z1430 32),Z5720,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2237,Z7091,Z2237,Z2237⟩,(R u122 Z3094 122)⟩,⟨⟨Z715,Z4973,Z715,Z715⟩,⟨(R u96 Z1600 96),Z6179,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u112 Z2378 112),(R Z7250 u98 98),(R u112 Z2378 112),(R u112 Z2378 112)⟩,Z3451⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3756,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1038 u88 88),Z5167,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1931,Z6722,Z1931,Z1931⟩,⟨Z2674,Z7504,Z2674,Z2674⟩⟩,⟨⟨(R u65 Z437 65),Z4392,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u32 Z1215 32),Z5304,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u112 Z2073 112),(R Z6949 u98 98),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z2832,(R Z7737 u98 98),Z2832,Z2832⟩⟩,⟨⟨Z613,Z4894,Z613,Z613⟩,⟨Z1486,Z5951,Z1486,Z1486⟩,⟨(R u112 Z2285 112),Z7173,(R u112 Z2285 112),(R u112 Z2285 112)⟩,(R Z3181 u58 58)⟩,⟨⟨Z749,Z5002,Z749,Z749⟩,⟨(R u32 Z1638 32),Z6246,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u112 Z2431 112),Z7274,(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3506⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3595,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u2 Z895 2),Z5058,(R u2 Z895 2),(R u2 Z895 2)⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),Z6346,(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2476 112),(R Z7333 u98 98),(R u112 Z2476 112),(R u112 Z2476 112)⟩⟩,⟨⟨Z282,Z3825,Z282,Z282⟩,⟨Z1101,Z5213,Z1101,Z1101⟩,⟨Z1988,Z6793,Z1988,Z1988⟩,⟨Z2754,Z7540,Z2754,Z2754⟩⟩,⟨⟨Z492,Z4762,Z492,Z492⟩,⟨(R u89 Z1341 89),Z5422,(R u89 Z1341 89),(R u89 Z1341 89)⟩,⟨(R u122 Z2165 122),(R Z7000 u98 98),(R u122 Z2165 122),(R u122 Z2165 122)⟩,(R u122 Z2989 122)⟩,⟨⟨Z654,Z4932,Z654,Z654⟩,⟨(R u32 Z1520 32),Z6042,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2333,Z7197,Z2333,Z2333⟩,Z3335⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3647,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z967,Z5080,Z967,Z967⟩,⟨Z1852,Z6426,Z1852,Z1852⟩,⟨(R u122 (R u113 Z2550 113) 122),Z7407,(R u122 (R u113 Z2550 113) 122),(R u122 (R u113 Z2550 113) 122)⟩⟩,⟨⟨(R (R Z326 u3 3) u5 5),Z3868,(R (R Z326 u3 3) u5 5),(R (R Z326 u3 3) u5 5)⟩,⟨(R Z1142 u88 88),Z5247,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z2013,(R Z6843 u98 98),Z2013,Z2013⟩,⟨Z2776,(R Z7589 u98 98),Z2776,Z2776⟩⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z4790,(R (R Z533 u3 3) u9 9),(R (R Z533 u3 3) u9 9)⟩,⟨(R u89 Z1398 89),Z5610,(R u89 Z1398 89),(R u89 Z1398 89)⟩,⟨(R u123 Z2218 123),Z7056,(R u123 Z2218 123),(R u123 Z2218 123)⟩,(R u127 (R u123 Z3044 123) 127)⟩,⟨⟨Z679,Z4949,Z679,Z679⟩,⟨(R u96 Z1558 96),Z6122,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u48 Z2350 48),Z7219,(R u48 Z2350 48),(R u48 Z2350 48)⟩,Z3430⟩⟩,⟨⟨⟨Z161,Z3699,Z161,Z161⟩,⟨Z1017,Z5140,Z1017,Z1017⟩,⟨(R (R (R Z1897 u5 5) u33 33) u53 53),Z6602,(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R (R Z1897 u5 5) u33 33) u53 53)⟩,⟨Z2645,Z7461,Z2645,Z2645⟩⟩,⟨⟨Z360,Z4092,Z360,Z360⟩,⟨Z1189,Z5272,Z1189,Z1189⟩,⟨(R u48 Z2039 48),Z6912,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R (R (R Z2813 u51 51) u53 53) u63 63),(R Z7645 u98 98),(R (R (R Z2813 u51 51) u53 53) u63 63),(R (R (R Z2813 u51 51) u53 53) u63 63)⟩⟩,⟨⟨Z565,Z4840,Z565,Z565⟩,⟨(R u96 Z1444 96),Z5743,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u48 Z2249 48),Z7099,(R u48 Z2249 48),(R u48 Z2249 48)⟩,(R u127 Z3133 127)⟩,⟨⟨Z724,Z4979,Z724,Z724⟩,⟨(R u96 Z1604 96),(R Z6194 u98 98),(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u112 Z2388 112),(R Z7256 u98 98),(R u112 Z2388 112),(R u112 Z2388 112)⟩,Z3456⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3761,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1044,Z5184,Z1044,Z1044⟩,⟨Z1948,(R Z6738 u98 98),Z1948,Z1948⟩,⟨Z2678,Z7508,Z2678,Z2678⟩⟩,⟨⟨(R u89 (R u65 Z446 65) 89),Z4632,(R u89 (R u65 Z446 65) 89),(R u89 (R u65 Z446 65) 89)⟩,⟨(R u89 Z1283 89),Z5327,(R u89 Z1283 89),(R u89 Z1283 89)⟩,⟨Z2084,Z6953,Z2084,Z2084⟩,⟨Z2841,(R Z7743 u98 98),Z2841,Z2841⟩⟩,⟨⟨Z618,Z4910,Z618,Z618⟩,⟨(R u89 Z1497 89),Z5966,(R u89 Z1497 89),(R u89 Z1497 89)⟩,⟨Z2305,(R Z7178 u98 98),Z2305,Z2305⟩,(R u122 Z3201 122)⟩,⟨⟨Z768,Z5007,Z768,Z768⟩,⟨(R u96 Z1644 96),Z6266,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u127 (R u112 Z2435 112) 127),Z7286,(R u127 (R u112 Z2435 112) 127),(R u127 (R u112 Z2435 112) 127)⟩,Z3521⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z37 1) 2),Z3616,(R u2 (R u1 Z37 1) 2),(R u2 (R u1 Z37 1) 2)⟩,⟨Z924,Z5062,Z924,Z924⟩,⟨Z1798,Z6366,Z1798,Z1798⟩,⟨(R u112 Z2481 112),(R Z7356 u98 98),(R u112 Z2481 112),(R u112 Z2481 112)⟩⟩,⟨⟨(R Z294 u66 66),Z3831,(R Z294 u66 66),(R Z294 u66 66)⟩,⟨Z1115,Z5224,Z1115,Z1115⟩,⟨Z1992,Z6798,Z1992,Z1992⟩,⟨(R Z2758 u53 53),Z7546,(R Z2758 u53 53),(R Z2758 u53 53)⟩⟩,⟨⟨Z501,Z4766,Z501,Z501⟩,⟨Z1350,Z5537,Z1350,Z1350⟩,⟨(R u122 Z2172 122),Z7039,(R u122 Z2172 122),(R u122 Z2172 122)⟩,(R u122 (R Z2993 u121 121) 122)⟩,⟨⟨Z660,Z4937,Z660,Z660⟩,⟨(R u32 Z1530 32),(R Z6062 u98 98),(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨Z2338,Z7203,Z2338,Z2338⟩,Z3384⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3663,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z984 u81 81),Z5097,(R Z984 u81 81),(R Z984 u81 81)⟩,⟨Z1864,Z6462,Z1864,Z1864⟩,⟨(R u122 (R u113 Z2557 113) 122),Z7416,(R u122 (R u113 Z2557 113) 122),(R u122 (R u113 Z2557 113) 122)⟩⟩,⟨⟨Z344,Z3877,Z344,Z344⟩,⟨Z1148,Z5259,Z1148,Z1148⟩,⟨Z2018,Z6888,Z2018,Z2018⟩,⟨Z2780,(R Z7593 u98 98),Z2780,Z2780⟩⟩,⟨⟨Z546,Z4802,Z546,Z546⟩,⟨(R u123 (R u89 Z1402 89) 123),Z5665,(R u123 (R u89 Z1402 89) 123),(R u123 (R u89 Z1402 89) 123)⟩,⟨Z2226,Z7073,Z2226,Z2226⟩,(R (R Z3073 u58 58) u59 59)⟩,⟨⟨Z694,Z4960,Z694,Z694⟩,⟨Z1572,Z6142,Z1572,Z1572⟩,⟨(R u48 Z2360 48),Z7229,(R u48 Z2360 48),(R u48 Z2360 48)⟩,Z3437⟩⟩,⟨⟨⟨Z176,Z3708,Z176,Z176⟩,⟨Z1024,Z5144,Z1024,Z1024⟩,⟨Z1912,Z6626,Z1912,Z1912⟩,⟨(R (R Z2651 u50 50) u51 51),Z7493,(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩⟩,⟨⟨Z378,Z4192,Z378,Z378⟩,⟨Z1193,Z5280,Z1193,Z1193⟩,⟨(R u48 Z2050 48),Z6932,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R u127 Z2821 127),(R Z7651 u98 98),(R u127 Z2821 127),(R u127 Z2821 127)⟩⟩,⟨⟨Z590,Z4860,Z590,Z590⟩,⟨(R u96 Z1452 96),Z5771,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u48 Z2260 48),(R Z7128 u98 98),(R u48 Z2260 48),(R u48 Z2260 48)⟩,Z3141⟩,⟨⟨Z738,Z4986,Z738,Z738⟩,⟨(R u127 (R u96 Z1608 96) 127),Z6206,(R u127 (R u96 Z1608 96) 127),(R u127 (R u96 Z1608 96) 127)⟩,⟨(R u48 Z2403 48),Z7264,(R u48 Z2403 48),(R u48 Z2403 48)⟩,Z3465⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3793,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R (R (R Z1067 u5 5) u17 17) u53 53),Z5195,(R (R (R Z1067 u5 5) u17 17) u53 53),(R (R (R Z1067 u5 5) u17 17) u53 53)⟩,⟨Z1958,(R Z6754 u98 98),Z1958,Z1958⟩,⟨(R u113 Z2714 113),(R Z7524 u98 98),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u89 (R u65 Z452 65) 89),Z4740,(R u89 (R u65 Z452 65) 89),(R u89 (R u65 Z452 65) 89)⟩,⟨(R (R u89 (R Z1304 u81 81) 89) u121 121),Z5342,(R (R u89 (R Z1304 u81 81) 89) u121 121),(R (R u89 (R Z1304 u81 81) 89) u121 121)⟩,⟨(R (R Z2105 u9 9) u33 33),(R Z6961 u98 98),(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,⟨Z2867,(R Z7749 u98 98),Z2867,Z2867⟩⟩,⟨⟨Z634,Z4916,Z634,Z634⟩,⟨Z1502,Z5982,Z1502,Z1502⟩,⟨Z2312,Z7182,Z2312,Z2312⟩,(R u127 (R u123 Z3255 123) 127)⟩,⟨⟨Z774,Z5018,Z774,Z774⟩,⟨(R u96 Z1653 96),Z6290,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u48 Z2457 48),Z7307,(R u48 Z2457 48),(R u48 Z2457 48)⟩,Z3527⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z41 1) 2),Z3620,(R u2 (R u1 Z41 1) 2),(R u2 (R u1 Z41 1) 2)⟩,⟨(R (R Z933 u66 66) u81 81),Z5066,(R (R Z933 u66 66) u81 81),(R (R Z933 u66 66) u81 81)⟩,⟨Z1815,Z6378,Z1815,Z1815⟩,⟨(R u113 Z2506 113),Z7398,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R Z299 u66 66),Z3858,(R Z299 u66 66),(R Z299 u66 66)⟩,⟨Z1126,Z5230,Z1126,Z1126⟩,⟨Z1998,Z6805,Z1998,Z1998⟩,⟨Z2768,Z7553,Z2768,Z2768⟩⟩,⟨⟨(R Z509 u66 66),Z4774,(R Z509 u66 66),(R Z509 u66 66)⟩,⟨Z1368,Z5545,Z1368,Z1368⟩,⟨Z2189,Z7044,Z2189,Z2189⟩,(R u122 (R Z2997 u121 121) 122)⟩,⟨⟨Z667,Z4941,Z667,Z667⟩,⟨(R u32 Z1534 32),Z6074,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2342,Z7208,Z2342,Z2342⟩,Z3394⟩⟩,⟨⟨⟨Z141,Z3670,Z141,Z141⟩,⟨Z989,Z5106,Z989,Z989⟩,⟨(R Z1868 u98 98),(R Z6534 u98 98),(R Z1868 u98 98),(R Z1868 u98 98)⟩,⟨(R u113 Z2605 113),Z7429,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z348,Z3984,Z348,Z348⟩,⟨Z1164,Z5263,Z1164,Z1164⟩,⟨Z2022,Z6903,Z2022,Z2022⟩,⟨Z2784,Z7600,Z2784,Z2784⟩⟩,⟨⟨Z555,Z4808,Z555,Z555⟩,⟨(R u32 Z1419 32),Z5710,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2230,Z7086,Z2230,Z2230⟩,(R u123 (R u122 Z3080 122) 123)⟩,⟨⟨Z703,Z4969,Z703,Z703⟩,⟨(R u32 Z1577 32),Z6166,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u48 Z2364 48),Z7234,(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3445⟩⟩,⟨⟨⟨(R Z189 u66 66),Z3724,(R Z189 u66 66),(R Z189 u66 66)⟩,⟨Z1031,Z5152,Z1031,Z1031⟩,⟨Z1922,Z6714,Z1922,Z1922⟩,⟨Z2670,Z7497,Z2670,Z2670⟩⟩,⟨⟨Z392,Z4224,Z392,Z392⟩,⟨(R Z1197 u88 88),Z5290,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u112 Z2065 112),Z6938,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R u127 Z2828 127),(R Z7733 u98 98),(R u127 Z2828 127),(R u127 Z2828 127)⟩⟩,⟨⟨Z600,Z4871,Z600,Z600⟩,⟨Z1466,Z5883,Z1466,Z1466⟩,⟨(R u112 Z2275 112),(R Z7132 u98 98),(R u112 Z2275 112),(R u112 Z2275 112)⟩,(R Z3156 u121 121)⟩,⟨⟨Z742,Z4995,Z742,Z742⟩,⟨(R u32 Z1632 32),Z6230,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u48 Z2410 48),Z7268,(R u48 Z2410 48),(R u48 Z2410 48)⟩,Z3500⟩⟩,⟨⟨⟨(R u2 Z258 2),Z3811,(R u2 Z258 2),(R u2 Z258 2)⟩,⟨Z1082,Z5199,Z1082,Z1082⟩,⟨Z1970,Z6758,Z1970,Z1970⟩,⟨(R u113 Z2724 113),(R Z7530 u98 98),(R u113 Z2724 113),(R u113 Z2724 113)⟩⟩,⟨⟨Z472,Z4753,Z472,Z472⟩,⟨(R Z1328 u25 25),Z5373,(R Z1328 u25 25),(R Z1328 u25 25)⟩,⟨(R Z2134 u121 121),(R Z6972 u98 98),(R Z2134 u121 121),(R Z2134 u121 121)⟩,⟨(R (R Z2892 u88 88) u128 128),(R Z7755 u98 98),(R (R Z2892 u88 88) u128 128),(R (R Z2892 u88 88) u128 128)⟩⟩,⟨⟨(R (R Z644 u5 5) u9 9),Z4924,(R (R Z644 u5 5) u9 9),(R (R Z644 u5 5) u9 9)⟩,⟨Z1507,Z6002,Z1507,Z1507⟩,⟨Z2316,Z7188,Z2316,Z2316⟩,(R u48 (R u32 Z3284 32) 48)⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5029,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z6310 u98 98),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u48 Z2462 48),Z7312,(R u48 Z2462 48),(R u48 Z2462 48)⟩,Z3533⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3572,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u112 (R u96 Z822 96) 112),Z5042,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R (R Z1733 u33 33) u50 50),Z6326,(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨(R u112 Z2472 112),(R Z7322 u98 98),(R u112 Z2472 112),(R u112 Z2472 112)⟩⟩,⟨⟨(R u2 Z265 2),Z3821,(R u2 Z265 2),(R u2 Z265 2)⟩,⟨(R Z1093 u81 81),Z5208,(R Z1093 u81 81),(R Z1093 u81 81)⟩,⟨Z1977,Z6779,Z1977,Z1977⟩,⟨Z2748,Z7535,Z2748,Z2748⟩⟩,⟨⟨Z488,Z4759,Z488,Z488⟩,⟨(R u89 Z1338 89),Z5378,(R u89 Z1338 89),(R u89 Z1338 89)⟩,⟨(R Z2159 u58 58),(R Z6995 u98 98),(R Z2159 u58 58),(R Z2159 u58 58)⟩,⟨(R u122 Z2985 122),Z7769,(R u122 Z2985 122),(R u122 Z2985 122)⟩⟩,⟨⟨Z651,Z4929,Z651,Z651⟩,⟨Z1512,Z6034,Z1512,Z1512⟩,⟨Z2329,Z7194,Z2329,Z2329⟩,Z3328⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3642,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z5071,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨Z1828,Z6414,Z1828,Z1828⟩,⟨(R u113 Z2516 113),Z7404,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z320,Z3863,Z320,Z320⟩,⟨Z1138,Z5239,Z1138,Z1138⟩,⟨Z2007,(R Z6840 u98 98),Z2007,Z2007⟩,⟨Z2773,(R Z7568 u98 98),Z2773,Z2773⟩⟩,⟨⟨Z519,Z4780,Z519,Z519⟩,⟨(R u123 (R u89 Z1390 89) 123),Z5562,(R u123 (R u89 Z1390 89) 123),(R u123 (R u89 Z1390 89) 123)⟩,⟨(R Z2210 u59 59),Z7049,(R Z2210 u59 59),(R Z2210 u59 59)⟩,(R u123 Z3035 123)⟩,⟨⟨Z676,Z4946,Z676,Z676⟩,⟨(R u96 Z1549 96),Z6110,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2347,Z7215,Z2347,Z2347⟩,Z3424⟩⟩,⟨⟨⟨Z158,Z3680,Z158,Z158⟩,⟨Z999,Z5133,Z999,Z999⟩,⟨(R (R Z1892 u33 33) u53 53),Z6570,(R (R Z1892 u33 33) u53 53),(R (R Z1892 u33 33) u53 53)⟩,⟨(R u123 (R u113 Z2616 113) 123),(R Z7448 u98 98),(R u123 (R u113 Z2616 113) 123),(R u123 (R u113 Z2616 113) 123)⟩⟩,⟨⟨Z353,Z4068,Z353,Z353⟩,⟨Z1186,Z5269,Z1186,Z1186⟩,⟨Z2027,Z6909,Z2027,Z2027⟩,⟨(R (R (R Z2809 u51 51) u53 53) u63 63),Z7617,(R (R (R Z2809 u51 51) u53 53) u63 63),(R (R (R Z2809 u51 51) u53 53) u63 63)⟩⟩,⟨⟨Z562,Z4821,Z562,Z562⟩,⟨(R u32 Z1431 32),Z5727,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2242,Z7094,Z2242,Z2242⟩,Z3105⟩,⟨⟨Z720,Z4974,Z720,Z720⟩,⟨(R u96 Z1601 96),Z6182,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u112 Z2385 112),(R Z7251 u98 98),(R u112 Z2385 112),(R u112 Z2385 112)⟩,Z3452⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3758,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R Z1040 u88 88),Z5173,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z1934,Z6724,Z1934,Z1934⟩,⟨Z2675,Z7505,Z2675,Z2675⟩⟩,⟨⟨(R u89 (R u65 Z440 65) 89),Z4404,(R u89 (R u65 Z440 65) 89),(R u89 (R u65 Z440 65) 89)⟩,⟨(R u32 Z1218 32),Z5305,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u112 Z2074 112),Z6950,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R u127 Z2833 127),(R Z7740 u98 98),(R u127 Z2833 127),(R u127 Z2833 127)⟩⟩,⟨⟨Z614,Z4904,Z614,Z614⟩,⟨(R Z1488 u25 25),Z5954,(R Z1488 u25 25),(R Z1488 u25 25)⟩,⟨(R u112 Z2286 112),Z7174,(R u112 Z2286 112),(R u112 Z2286 112)⟩,Z3182⟩,⟨⟨Z761,Z5003,Z761,Z761⟩,⟨(R u32 Z1640 32),(R Z6254 u98 98),(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨(R u112 Z2432 112),Z7277,(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3512⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3613,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R Z905 u17 17) u50 50),Z5059,(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),Z6350,(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2477 112),(R Z7353 u98 98),(R u112 Z2477 112),(R u112 Z2477 112)⟩⟩,⟨⟨Z283,Z3827,Z283,Z283⟩,⟨Z1102,Z5217,Z1102,Z1102⟩,⟨Z1989,Z6794,Z1989,Z1989⟩,⟨(R (R Z2755 u50 50) u53 53),Z7541,(R (R Z2755 u50 50) u53 53),(R (R Z2755 u50 50) u53 53)⟩⟩,⟨⟨Z495,Z4763,Z495,Z495⟩,⟨(R u122 (R u89 Z1342 89) 122),Z5459,(R u122 (R u89 Z1342 89) 122),(R u122 (R u89 Z1342 89) 122)⟩,⟨Z2166,Z7009,Z2166,Z2166⟩,(R u122 Z2990 122)⟩,⟨⟨Z656,Z4933,Z656,Z656⟩,⟨(R u32 Z1521 32),Z6046,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2334,Z7198,Z2334,Z2334⟩,Z3337⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3649,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z968,Z5083,Z968,Z968⟩,⟨Z1853,Z6434,Z1853,Z1853⟩,⟨(R u113 Z2552 113),Z7410,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z328,Z3874,Z328,Z328⟩,⟨(R Z1143 u88 88),Z5248,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z2014,(R Z6844 u98 98),Z2014,Z2014⟩,⟨Z2777,(R Z7590 u98 98),Z2777,Z2777⟩⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z4793,(R (R Z534 u3 3) u9 9),(R (R Z534 u3 3) u9 9)⟩,⟨(R u123 (R u89 Z1399 89) 123),Z5611,(R u123 (R u89 Z1399 89) 123),(R u123 (R u89 Z1399 89) 123)⟩,⟨Z2219,(R Z7058 u98 98),Z2219,Z2219⟩,(R u123 Z3045 123)⟩,⟨⟨Z680,Z4950,Z680,Z680⟩,⟨(R u96 Z1559 96),(R Z6130 u98 98),(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u48 Z2351 48),Z7220,(R u48 Z2351 48),(R u48 Z2351 48)⟩,Z3433⟩⟩,⟨⟨⟨Z172,Z3701,Z172,Z172⟩,⟨Z1018,Z5141,Z1018,Z1018⟩,⟨Z1899,Z6606,Z1899,Z1899⟩,⟨Z2646,Z7489,Z2646,Z2646⟩⟩,⟨⟨Z365,Z4124,Z365,Z365⟩,⟨Z1190,Z5274,Z1190,Z1190⟩,⟨(R u48 Z2041 48),Z6916,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R u127 Z2815 127),(R Z7646 u98 98),(R u127 Z2815 127),(R u127 Z2815 127)⟩⟩,⟨⟨Z567,Z4850,Z567,Z567⟩,⟨(R u96 Z1445 96),Z5744,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u48 Z2253 48),Z7101,(R u48 Z2253 48),(R u48 Z2253 48)⟩,(R u127 Z3135 127)⟩,⟨⟨Z735,Z4981,Z735,Z735⟩,⟨(R u127 (R u96 Z1605 96) 127),(R Z6195 u98 98),(R u127 (R u96 Z1605 96) 127),(R u127 (R u96 Z1605 96) 127)⟩,⟨(R u112 Z2389 112),Z7257,(R u112 Z2389 112),(R u112 Z2389 112)⟩,Z3458⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3762,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R (R Z1063 u5 5) u17 17),Z5185,(R (R Z1063 u5 5) u17 17),(R (R Z1063 u5 5) u17 17)⟩,⟨Z1950,Z6749,Z1950,Z1950⟩,⟨(R u113 Z2708 113),Z7511,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u65 Z447 65),Z4733,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u89 Z1286 89),Z5330,(R u89 Z1286 89),(R u89 Z1286 89)⟩,⟨(R u57 Z2086 57),Z6954,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z2864,(R Z7744 u98 98),Z2864,Z2864⟩⟩,⟨⟨Z621,Z4911,Z621,Z621⟩,⟨(R u89 Z1498 89),Z5970,(R u89 Z1498 89),(R u89 Z1498 89)⟩,⟨Z2308,Z7179,Z2308,Z2308⟩,(R Z3208 u128 128)⟩,⟨⟨Z771,Z5013,Z771,Z771⟩,⟨(R u96 Z1646 96),Z6270,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2436 112),Z7289,(R u112 Z2436 112),(R u112 Z2436 112)⟩,Z3522⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z38 1) 2),Z3617,(R u2 (R u1 Z38 1) 2),(R u2 (R u1 Z38 1) 2)⟩,⟨Z927,Z5063,Z927,Z927⟩,⟨Z1809,Z6370,Z1809,Z1809⟩,⟨(R u112 Z2483 112),(R Z7357 u98 98),(R u112 Z2483 112),(R u112 Z2483 112)⟩⟩,⟨⟨(R Z295 u66 66),Z3832,(R Z295 u66 66),(R Z295 u66 66)⟩,⟨Z1116,Z5225,Z1116,Z1116⟩,⟨Z1993,Z6799,Z1993,Z1993⟩,⟨(R (R Z2759 u50 50) u53 53),Z7547,(R (R Z2759 u50 50) u53 53),(R (R Z2759 u50 50) u53 53)⟩⟩,⟨⟨Z504,Z4769,Z504,Z504⟩,⟨(R u122 Z1351 122),Z5542,(R u122 Z1351 122),(R u122 Z1351 122)⟩,⟨(R u122 Z2178 122),Z7040,(R u122 Z2178 122),(R u122 Z2178 122)⟩,(R u122 (R Z2994 u121 121) 122)⟩,⟨⟨Z664,Z4938,Z664,Z664⟩,⟨(R u32 Z1531 32),(R Z6063 u98 98),(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2339,(R Z7205 u98 98),Z2339,Z2339⟩,Z3385⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3665,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z985 u81 81),Z5100,(R Z985 u81 81),(R Z985 u81 81)⟩,⟨(R Z1865 u98 98),Z6466,(R Z1865 u98 98),(R Z1865 u98 98)⟩,⟨(R u113 Z2602 113),Z7422,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z345,Z3878,Z345,Z345⟩,⟨Z1151,Z5260,Z1151,Z1151⟩,⟨Z2019,(R Z6891 u98 98),Z2019,Z2019⟩,⟨Z2781,(R Z7596 u98 98),Z2781,Z2781⟩⟩,⟨⟨Z548,Z4804,Z548,Z548⟩,⟨(R u123 Z1404 123),Z5666,(R u123 Z1404 123),(R u123 Z1404 123)⟩,⟨(R u123 Z2227 123),Z7082,(R u123 Z2227 123),(R u123 Z2227 123)⟩,(R (R Z3075 u58 58) u59 59)⟩,⟨⟨Z695,Z4966,Z695,Z695⟩,⟨(R u32 Z1573 32),Z6146,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u48 Z2361 48),Z7230,(R u48 Z2361 48),(R u48 Z2361 48)⟩,Z3439⟩⟩,⟨⟨⟨Z186,Z3710,Z186,Z186⟩,⟨Z1025,Z5145,Z1025,Z1025⟩,⟨Z1918,Z6634,Z1918,Z1918⟩,⟨Z2659,Z7494,Z2659,Z2659⟩⟩,⟨⟨Z379,Z4200,Z379,Z379⟩,⟨Z1194,Z5281,Z1194,Z1194⟩,⟨(R u112 Z2058 112),Z6934,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R u127 Z2822 127),Z7652,(R u127 Z2822 127),(R u127 Z2822 127)⟩⟩,⟨⟨Z591,Z4862,Z591,Z591⟩,⟨(R u96 Z1456 96),Z5774,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u48 Z2261 48),(R Z7129 u98 98),(R u48 Z2261 48),(R u48 Z2261 48)⟩,(R u127 Z3145 127)⟩,⟨⟨Z739,Z4992,Z739,Z739⟩,⟨(R u32 Z1627 32),Z6210,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u48 Z2405 48),Z7265,(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3467⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3794,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R (R (R Z1068 u5 5) u17 17) u53 53),Z5196,(R (R (R Z1068 u5 5) u17 17) u53 53),(R (R (R Z1068 u5 5) u17 17) u53 53)⟩,⟨Z1959,Z6755,Z1959,Z1959⟩,⟨(R u113 Z2718 113),(R Z7525 u98 98),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z459,Z4743,Z459,Z459⟩,⟨(R (R u89 (R Z1305 u81 81) 89) u121 121),Z5344,(R (R u89 (R Z1305 u81 81) 89) u121 121),(R (R u89 (R Z1305 u81 81) 89) u121 121)⟩,⟨Z2110,Z6962,Z2110,Z2110⟩,⟨(R Z2887 u128 128),(R Z7750 u98 98),(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩,⟨⟨(R (R Z639 u5 5) u9 9),Z4921,(R (R Z639 u5 5) u9 9),(R (R Z639 u5 5) u9 9)⟩,⟨(R u89 Z1503 89),(R Z5990 u98 98),(R u89 Z1503 89),(R u89 Z1503 89)⟩,⟨Z2313,Z7183,Z2313,Z2313⟩,(R (R u127 Z3261 127) u128 128)⟩,⟨⟨Z775,Z5019,Z775,Z775⟩,⟨(R (R u96 (R Z1658 u88 88) 96) u128 128),Z6294,(R (R u96 (R Z1658 u88 88) 96) u128 128),(R (R u96 (R Z1658 u88 88) 96) u128 128)⟩,⟨(R u48 Z2458 48),Z7308,(R u48 Z2458 48),(R u48 Z2458 48)⟩,Z3528⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z42 1) 2),Z3632,(R u2 (R u1 Z42 1) 2),(R u2 (R u1 Z42 1) 2)⟩,⟨(R (R Z934 u66 66) u81 81),Z5067,(R (R Z934 u66 66) u81 81),(R (R Z934 u66 66) u81 81)⟩,⟨Z1817,Z6386,Z1817,Z1817⟩,⟨(R u113 Z2507 113),Z7399,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z300,Z3859,Z300,Z300⟩,⟨Z1127,Z5231,Z1127,Z1127⟩,⟨Z1999,(R Z6808 u98 98),Z1999,Z1999⟩,⟨Z2769,Z7556,Z2769,Z2769⟩⟩,⟨⟨(R Z510 u66 66),Z4775,(R Z510 u66 66),(R Z510 u66 66)⟩,⟨Z1377,Z5546,Z1377,Z1377⟩,⟨Z2193,Z7045,Z2193,Z2193⟩,(R u127 (R u123 Z3030 123) 127)⟩,⟨⟨Z668,Z4942,Z668,Z668⟩,⟨(R u32 Z1535 32),Z6086,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2343,Z7209,Z2343,Z2343⟩,Z3395⟩⟩,⟨⟨⟨(R u2 Z152 2),Z3672,(R u2 Z152 2),(R u2 Z152 2)⟩,⟨Z990,Z5107,Z990,Z990⟩,⟨Z1869,(R Z6538 u98 98),Z1869,Z1869⟩,⟨(R u123 (R u113 Z2612 113) 123),(R Z7444 u98 98),(R u123 (R u113 Z2612 113) 123),(R u123 (R u113 Z2612 113) 123)⟩⟩,⟨⟨Z349,Z4016,Z349,Z349⟩,⟨Z1165,Z5264,Z1165,Z1165⟩,⟨Z2023,Z6904,Z2023,Z2023⟩,⟨Z2785,Z7601,Z2785,Z2785⟩⟩,⟨⟨Z557,Z4811,Z557,Z557⟩,⟨(R u32 Z1420 32),Z5711,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u123 Z2231 123),Z7087,(R u123 Z2231 123),(R u123 Z2231 123)⟩,(R u123 (R u122 Z3082 122) 123)⟩,⟨⟨Z705,Z4970,Z705,Z705⟩,⟨(R u32 Z1578 32),Z6170,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u112 Z2375 112),Z7237,(R u112 Z2375 112),(R u112 Z2375 112)⟩,Z3446⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3733,(R Z190 u66 66),(R Z190 u66 66)⟩,⟨Z1035,Z5157,Z1035,Z1035⟩,⟨Z1923,Z6717,Z1923,Z1923⟩,⟨Z2671,Z7500,Z2671,Z2671⟩⟩,⟨⟨(R Z404 u88 88),Z4236,(R Z404 u88 88),(R Z404 u88 88)⟩,⟨(R Z1198 u88 88),Z5293,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u112 Z2067 112),Z6941,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z2829,(R Z7734 u98 98),Z2829,Z2829⟩⟩,⟨⟨Z605,Z4874,Z605,Z605⟩,⟨Z1476,Z5887,Z1476,Z1476⟩,⟨(R u112 Z2279 112),(R Z7133 u98 98),(R u112 Z2279 112),(R u112 Z2279 112)⟩,Z3158⟩,⟨⟨Z746,Z4996,Z746,Z746⟩,⟨(R u32 Z1633 32),Z6234,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u112 Z2428 112),Z7271,(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3501⟩⟩,⟨⟨⟨(R u2 Z259 2),Z3816,(R u2 Z259 2),(R u2 Z259 2)⟩,⟨Z1083,Z5200,Z1083,Z1083⟩,⟨(R Z1971 u98 98),Z6759,(R Z1971 u98 98),(R Z1971 u98 98)⟩,⟨(R u113 Z2725 113),Z7531,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R u2 Z474 2),Z4754,(R u2 Z474 2),(R u2 Z474 2)⟩,⟨(R Z1333 u58 58),Z5374,(R Z1333 u58 58),(R Z1333 u58 58)⟩,⟨(R Z2135 u121 121),Z6975,(R Z2135 u121 121),(R Z2135 u121 121)⟩,⟨(R u57 (R u49 Z2910 49) 57),(R Z7758 u98 98),(R u57 (R u49 Z2910 49) 57),(R u57 (R u49 Z2910 49) 57)⟩⟩,⟨⟨Z645,Z4925,Z645,Z645⟩,⟨Z1508,Z6006,Z1508,Z1508⟩,⟨Z2319,Z7189,Z2319,Z2319⟩,Z3318⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5030,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1723,(R Z6311 u98 98),Z1723,Z1723⟩,⟨(R u48 Z2463 48),Z7313,(R u48 Z2463 48),(R u48 Z2463 48)⟩,Z3534⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z27 65),Z3589,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u112 (R u96 Z823 96) 112),Z5044,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1765,Z6330,Z1765,Z1765⟩,⟨(R u112 Z2473 112),Z7325,(R u112 Z2473 112),(R u112 Z2473 112)⟩⟩,⟨⟨Z267,Z3823,Z267,Z267⟩,⟨(R Z1094 u81 81),Z5211,(R Z1094 u81 81),(R Z1094 u81 81)⟩,⟨Z1978,(R Z6783 u98 98),Z1978,Z1978⟩,⟨Z2749,Z7538,Z2749,Z2749⟩⟩,⟨⟨Z489,Z4760,Z489,Z489⟩,⟨(R u89 Z1339 89),Z5379,(R u89 Z1339 89),(R u89 Z1339 89)⟩,⟨(R Z2161 u58 58),(R Z6996 u98 98),(R Z2161 u58 58),(R Z2161 u58 58)⟩,⟨(R u122 Z2987 122),Z7798,(R u122 Z2987 122),(R u122 Z2987 122)⟩⟩,⟨⟨Z652,Z4930,Z652,Z652⟩,⟨Z1516,Z6035,Z1516,Z1516⟩,⟨Z2330,Z7195,Z2330,Z2330⟩,Z3331⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3644,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z5074,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨Z1834,Z6418,Z1834,Z1834⟩,⟨(R (R u113 (R Z2521 u81 81) 113) u121 121),Z7405,(R (R u113 (R Z2521 u81 81) 113) u121 121),(R (R u113 (R Z2521 u81 81) 113) u121 121)⟩⟩,⟨⟨(R (R Z321 u3 3) u5 5),Z3864,(R (R Z321 u3 3) u5 5),(R (R Z321 u3 3) u5 5)⟩,⟨Z1140,Z5242,Z1140,Z1140⟩,⟨Z2009,(R Z6841 u98 98),Z2009,Z2009⟩,⟨Z2774,Z7569,Z2774,Z2774⟩⟩,⟨⟨Z522,Z4782,Z522,Z522⟩,⟨(R u123 Z1395 123),Z5564,(R u123 Z1395 123),(R u123 Z1395 123)⟩,⟨(R Z2212 u59 59),Z7052,(R Z2212 u59 59),(R Z2212 u59 59)⟩,(R u127 (R u123 Z3042 123) 127)⟩,⟨⟨Z677,Z4947,Z677,Z677⟩,⟨(R u96 Z1556 96),Z6114,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2348,(R Z7217 u98 98),Z2348,Z2348⟩,Z3427⟩⟩,⟨⟨⟨Z159,Z3684,Z159,Z159⟩,⟨Z1005,Z5138,Z1005,Z1005⟩,⟨(R (R (R Z1894 u5 5) u33 33) u53 53),Z6578,(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R (R Z1894 u5 5) u33 33) u53 53)⟩,⟨(R u113 Z2617 113),(R Z7449 u98 98),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z354,Z4072,Z354,Z354⟩,⟨Z1187,Z5270,Z1187,Z1187⟩,⟨Z2028,Z6910,Z2028,Z2028⟩,⟨(R (R Z2810 u51 51) u53 53),(R Z7643 u98 98),(R (R Z2810 u51 51) u53 53),(R (R Z2810 u51 51) u53 53)⟩⟩,⟨⟨Z563,Z4827,Z563,Z563⟩,⟨(R u32 Z1432 32),Z5733,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u48 Z2243 48),(R Z7097 u98 98),(R u48 Z2243 48),(R u48 Z2243 48)⟩,Z3115⟩,⟨⟨Z721,Z4976,Z721,Z721⟩,⟨(R u127 (R u96 Z1602 96) 127),Z6186,(R u127 (R u96 Z1602 96) 127),(R u127 (R u96 Z1602 96) 127)⟩,⟨(R u112 Z2386 112),(R Z7252 u98 98),(R u112 Z2386 112),(R u112 Z2386 112)⟩,Z3454⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3759,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1041 u88 88),Z5178,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z1943,Z6731,Z1943,Z1943⟩,⟨Z2676,Z7506,Z2676,Z2676⟩⟩,⟨⟨(R u65 Z441 65),Z4536,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u32 Z1221 32),Z5308,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u112 Z2076 112),Z6951,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z2836,(R Z7741 u98 98),Z2836,Z2836⟩⟩,⟨⟨Z616,Z4905,Z616,Z616⟩,⟨(R Z1489 u25 25),Z5958,(R Z1489 u25 25),(R Z1489 u25 25)⟩,⟨(R u112 Z2287 112),Z7175,(R u112 Z2287 112),(R u112 Z2287 112)⟩,(R u122 Z3189 122)⟩,⟨⟨Z764,Z5004,Z764,Z764⟩,⟨(R u32 Z1642 32),Z6258,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u127 (R u112 Z2433 112) 127),Z7282,(R u127 (R u112 Z2433 112) 127),(R u127 (R u112 Z2433 112) 127)⟩,Z3517⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u81 81),Z3614,(R (R (R u65 Z34 65) u66 66) u81 81),(R (R (R u65 Z34 65) u66 66) u81 81)⟩,⟨Z920,Z5060,Z920,Z920⟩,⟨Z1796,Z6354,Z1796,Z1796⟩,⟨(R u112 Z2478 112),(R Z7354 u98 98),(R u112 Z2478 112),(R u112 Z2478 112)⟩⟩,⟨⟨Z289,Z3829,Z289,Z289⟩,⟨Z1105,Z5218,Z1105,Z1105⟩,⟨Z1990,(R Z6796 u98 98),Z1990,Z1990⟩,⟨(R (R Z2756 u50 50) u53 53),Z7542,(R (R Z2756 u50 50) u53 53),(R (R Z2756 u50 50) u53 53)⟩⟩,⟨⟨Z497,Z4764,Z497,Z497⟩,⟨(R u122 (R u89 Z1343 89) 122),Z5511,(R u122 (R u89 Z1343 89) 122),(R u122 (R u89 Z1343 89) 122)⟩,⟨(R u122 Z2168 122),Z7018,(R u122 Z2168 122),(R u122 Z2168 122)⟩,(R u122 Z2991 122)⟩,⟨⟨Z657,Z4934,Z657,Z657⟩,⟨(R u32 Z1522 32),Z6050,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2335,Z7201,Z2335,Z2335⟩,Z3339⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3651,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z969,Z5091,Z969,Z969⟩,⟨Z1854,(R Z6454 u98 98),Z1854,Z1854⟩,⟨(R u122 (R u113 Z2553 113) 122),(R Z7413 u98 98),(R u122 (R u113 Z2553 113) 122),(R u122 (R u113 Z2553 113) 122)⟩⟩,⟨⟨Z333,Z3875,Z333,Z333⟩,⟨(R Z1145 u88 88),Z5253,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z2015,(R Z6847 u98 98),Z2015,Z2015⟩,⟨Z2778,(R Z7591 u98 98),Z2778,Z2778⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z4799,(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨(R u89 Z1400 89),Z5612,(R u89 Z1400 89),(R u89 Z1400 89)⟩,⟨(R u123 Z2223 123),Z7068,(R u123 Z2223 123),(R u123 Z2223 123)⟩,(R u123 (R Z3049 u121 121) 123)⟩,⟨⟨Z692,Z4956,Z692,Z692⟩,⟨(R u96 Z1560 96),Z6134,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u48 Z2352 48),Z7226,(R u48 Z2352 48),(R u48 Z2352 48)⟩,Z3434⟩⟩,⟨⟨⟨Z173,Z3703,Z173,Z173⟩,⟨Z1019,Z5142,Z1019,Z1019⟩,⟨Z1905,Z6610,Z1905,Z1905⟩,⟨Z2647,(R Z7491 u98 98),Z2647,Z2647⟩⟩,⟨⟨Z372,Z4148,Z372,Z372⟩,⟨Z1191,Z5275,Z1191,Z1191⟩,⟨(R u48 Z2045 48),Z6918,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R u127 Z2818 127),(R Z7647 u98 98),(R u127 Z2818 127),(R u127 Z2818 127)⟩⟩,⟨⟨Z574,Z4851,Z574,Z574⟩,⟨(R u96 Z1450 96),Z5745,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u48 Z2254 48),Z7102,(R u48 Z2254 48),(R u48 Z2254 48)⟩,Z3139⟩,⟨⟨Z736,Z4983,Z736,Z736⟩,⟨(R u96 Z1606 96),Z6198,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u112 Z2390 112),Z7258,(R u112 Z2390 112),(R u112 Z2390 112)⟩,Z3460⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3763,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R (R Z1064 u17 17) u53 53),Z5193,(R (R Z1064 u17 17) u53 53),(R (R Z1064 u17 17) u53 53)⟩,⟨Z1953,Z6750,Z1953,Z1953⟩,⟨(R u113 Z2712 113),(R Z7522 u98 98),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R u89 (R u65 Z449 65) 89),Z4736,(R u89 (R u65 Z449 65) 89),(R u89 (R u65 Z449 65) 89)⟩,⟨(R u89 Z1292 89),Z5332,(R u89 Z1292 89),(R u89 Z1292 89)⟩,⟨(R u57 Z2089 57),Z6955,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z2865,(R Z7747 u98 98),Z2865,Z2865⟩⟩,⟨⟨Z622,Z4912,Z622,Z622⟩,⟨(R u89 Z1499 89),Z5974,(R u89 Z1499 89),(R u89 Z1499 89)⟩,⟨Z2310,Z7180,Z2310,Z2310⟩,(R u127 (R u123 Z3248 123) 127)⟩,⟨⟨Z772,Z5014,Z772,Z772⟩,⟨(R u96 Z1648 96),Z6274,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u127 (R u112 Z2437 112) 127),Z7293,(R u127 (R u112 Z2437 112) 127),(R u127 (R u112 Z2437 112) 127)⟩,Z3524⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z39 1) 2),Z3618,(R u2 (R u1 Z39 1) 2),(R u2 (R u1 Z39 1) 2)⟩,⟨(R (R Z930 u66 66) u81 81),Z5064,(R (R Z930 u66 66) u81 81),(R (R Z930 u66 66) u81 81)⟩,⟨Z1812,Z6371,Z1812,Z1812⟩,⟨(R u112 Z2485 112),(R Z7358 u98 98),(R u112 Z2485 112),(R u112 Z2485 112)⟩⟩,⟨⟨(R Z296 u66 66),Z3833,(R Z296 u66 66),(R Z296 u66 66)⟩,⟨Z1119,Z5227,Z1119,Z1119⟩,⟨Z1996,Z6800,Z1996,Z1996⟩,⟨Z2763,Z7548,Z2763,Z2763⟩⟩,⟨⟨(R Z506 u66 66),Z4770,(R Z506 u66 66),(R Z506 u66 66)⟩,⟨(R u122 Z1353 122),Z5543,(R u122 Z1353 122),(R u122 Z1353 122)⟩,⟨(R u122 Z2181 122),Z7041,(R u122 Z2181 122),(R u122 Z2181 122)⟩,(R u122 (R Z2995 u121 121) 122)⟩,⟨⟨Z665,Z4939,Z665,Z665⟩,⟨(R u32 Z1532 32),Z6066,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2340,Z7206,Z2340,Z2340⟩,Z3388⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3666,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z986 u81 81),Z5103,(R Z986 u81 81),(R Z986 u81 81)⟩,⟨(R Z1866 u98 98),Z6474,(R Z1866 u98 98),(R Z1866 u98 98)⟩,⟨(R u123 (R u113 Z2603 113) 123),(R Z7424 u98 98),(R u123 (R u113 Z2603 113) 123),(R u123 (R u113 Z2603 113) 123)⟩⟩,⟨⟨Z346,Z3879,Z346,Z346⟩,⟨Z1160,Z5261,Z1160,Z1160⟩,⟨Z2020,Z6897,Z2020,Z2020⟩,⟨Z2782,Z7598,Z2782,Z2782⟩⟩,⟨⟨Z550,Z4805,Z550,Z550⟩,⟨Z1413,Z5667,Z1413,Z1413⟩,⟨Z2228,Z7083,Z2228,Z2228⟩,(R Z3077 u59 59)⟩,⟨⟨Z697,Z4967,Z697,Z697⟩,⟨(R u32 Z1574 32),Z6150,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u48 Z2362 48),Z7231,(R u48 Z2362 48),(R u48 Z2362 48)⟩,Z3441⟩⟩,⟨⟨⟨Z187,Z3716,Z187,Z187⟩,⟨Z1029,Z5146,Z1029,Z1029⟩,⟨Z1919,Z6670,Z1919,Z1919⟩,⟨Z2664,Z7495,Z2664,Z2664⟩⟩,⟨⟨Z380,Z4212,Z380,Z380⟩,⟨(R Z1195 u88 88),Z5287,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u112 Z2061 112),(R Z6936 u98 98),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z2823,Z7653,Z2823,Z2823⟩⟩,⟨⟨Z593,Z4868,Z593,Z593⟩,⟨(R u96 Z1457 96),Z5791,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u112 Z2269 112),(R Z7130 u98 98),(R u112 Z2269 112),(R u112 Z2269 112)⟩,(R u127 Z3146 127)⟩,⟨⟨Z740,Z4993,Z740,Z740⟩,⟨(R u32 Z1628 32),Z6214,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u48 Z2406 48),Z7266,(R u48 Z2406 48),(R u48 Z2406 48)⟩,Z3488⟩⟩,⟨⟨⟨Z244,Z3799,Z244,Z244⟩,⟨Z1070,Z5197,Z1070,Z1070⟩,⟨Z1960,Z6756,Z1960,Z1960⟩,⟨(R u113 Z2719 113),(R Z7526 u98 98),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u2 Z470 2),Z4745,(R u2 Z470 2),(R u2 Z470 2)⟩,⟨(R (R u89 (R Z1306 u81 81) 89) u121 121),Z5353,(R (R u89 (R Z1306 u81 81) 89) u121 121),(R (R u89 (R Z1306 u81 81) 89) u121 121)⟩,⟨(R Z2130 u121 121),Z6964,(R Z2130 u121 121),(R Z2130 u121 121)⟩,⟨(R (R Z2890 u88 88) u128 128),(R Z7753 u98 98),(R (R Z2890 u88 88) u128 128),(R (R Z2890 u88 88) u128 128)⟩⟩,⟨⟨(R (R Z640 u5 5) u9 9),Z4922,(R (R Z640 u5 5) u9 9),(R (R Z640 u5 5) u9 9)⟩,⟨(R u89 Z1504 89),Z5994,(R u89 Z1504 89),(R u89 Z1504 89)⟩,⟨Z2314,Z7184,Z2314,Z2314⟩,(R u48 (R u32 Z3280 32) 48)⟩,⟨⟨Z777,Z5024,Z777,Z777⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6298,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u48 Z2459 48),(R Z7310 u98 98),(R u48 Z2459 48),(R u48 Z2459 48)⟩,Z3530⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z43 1) 2),Z3633,(R u2 (R u1 Z43 1) 2),(R u2 (R u1 Z43 1) 2)⟩,⟨Z936,Z5068,Z936,Z936⟩,⟨Z1818,Z6398,Z1818,Z1818⟩,⟨(R u113 Z2509 113),(R Z7401 u98 98),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z308,Z3860,Z308,Z308⟩,⟨Z1128,Z5233,Z1128,Z1128⟩,⟨Z2002,Z6809,Z2002,Z2002⟩,⟨Z2770,Z7557,Z2770,Z2770⟩⟩,⟨⟨(R Z511 u66 66),Z4776,(R Z511 u66 66),(R Z511 u66 66)⟩,⟨(R (R Z1383 u25 25) u59 59),Z5548,(R (R Z1383 u25 25) u59 59),(R (R Z1383 u25 25) u59 59)⟩,⟨Z2198,Z7046,Z2198,Z2198⟩,(R u127 (R u123 Z3031 123) 127)⟩,⟨⟨Z669,Z4943,Z669,Z669⟩,⟨(R u96 Z1546 96),Z6098,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2344,Z7210,Z2344,Z2344⟩,Z3397⟩⟩,⟨⟨⟨(R u2 Z153 2),Z3675,(R u2 Z153 2),(R u2 Z153 2)⟩,⟨Z991,Z5110,Z991,Z991⟩,⟨(R Z1870 u98 98),(R Z6542 u98 98),(R Z1870 u98 98),(R Z1870 u98 98)⟩,⟨(R u113 Z2613 113),(R Z7445 u98 98),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z350,Z4032,Z350,Z350⟩,⟨Z1167,Z5265,Z1167,Z1167⟩,⟨Z2024,Z6905,Z2024,Z2024⟩,⟨Z2786,Z7605,Z2786,Z2786⟩⟩,⟨⟨Z559,Z4816,Z559,Z559⟩,⟨(R u32 Z1425 32),Z5712,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u123 Z2232 123),Z7088,(R u123 Z2232 123),(R u123 Z2232 123)⟩,(R u123 Z3087 123)⟩,⟨⟨Z706,Z4971,Z706,Z706⟩,⟨(R u32 Z1580 32),Z6174,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u112 Z2376 112),(R Z7248 u98 98),(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z3447⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3735,(R Z191 u66 66),(R Z191 u66 66)⟩,⟨(R Z1036 u88 88),Z5160,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z1924,Z6718,Z1924,Z1924⟩,⟨Z2672,(R Z7502 u98 98),Z2672,Z2672⟩⟩,⟨⟨(R Z405 u88 88),Z4240,(R Z405 u88 88),(R Z405 u88 88)⟩,⟨(R Z1199 u88 88),Z5298,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u112 Z2070 112),Z6946,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R u127 Z2830 127),(R Z7735 u98 98),(R u127 Z2830 127),(R u127 Z2830 127)⟩⟩,⟨⟨Z611,Z4878,Z611,Z611⟩,⟨Z1480,Z5895,Z1480,Z1480⟩,⟨(R u112 Z2280 112),(R Z7136 u98 98),(R u112 Z2280 112),(R u112 Z2280 112)⟩,Z3166⟩,⟨⟨Z747,Z4997,Z747,Z747⟩,⟨(R u32 Z1635 32),Z6238,(R u32 Z1635 32),(R u32 Z1635 32)⟩,⟨(R u112 Z2429 112),Z7272,(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3503⟩⟩,⟨⟨⟨Z261,Z3817,Z261,Z261⟩,⟨(R Z1089 u81 81),Z5201,(R Z1089 u81 81),(R Z1089 u81 81)⟩,⟨(R Z1972 u98 98),Z6763,(R Z1972 u98 98),(R Z1972 u98 98)⟩,⟨(R u113 Z2726 113),Z7532,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z475,Z4755,Z475,Z475⟩,⟨(R u89 Z1335 89),Z5375,(R u89 Z1335 89),(R u89 Z1335 89)⟩,⟨Z2136,(R Z6992 u98 98),Z2136,Z2136⟩,⟨(R (R (R u57 (R Z2916 u25 25) 57) u58 58) u59 59),(R Z7759 u98 98),(R (R (R u57 (R Z2916 u25 25) 57) u58 58) u59 59),(R (R (R u57 (R Z2916 u25 25) 57) u58 58) u59 59)⟩⟩,⟨⟨Z646,Z4926,Z646,Z646⟩,⟨(R u89 Z1509 89),Z6014,(R u89 Z1509 89),(R u89 Z1509 89)⟩,⟨Z2326,Z7190,Z2326,Z2326⟩,Z3320⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5031,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u2 Z1725 2),Z6314,(R u2 Z1725 2),(R u2 Z1725 2)⟩,⟨(R u48 Z2466 48),Z7314,(R u48 Z2466 48),(R u48 Z2466 48)⟩,Z3536⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z28 65),Z3591,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z883,Z5057,Z883,Z883⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),Z6334,(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨(R u112 Z2474 112),Z7331,(R u112 Z2474 112),(R u112 Z2474 112)⟩⟩,⟨⟨Z281,Z3824,Z281,Z281⟩,⟨Z1095,Z5212,Z1095,Z1095⟩,⟨Z1980,Z6784,Z1980,Z1980⟩,⟨Z2750,Z7539,Z2750,Z2750⟩⟩,⟨⟨Z491,Z4761,Z491,Z491⟩,⟨(R u122 (R u89 Z1340 89) 122),Z5394,(R u122 (R u89 Z1340 89) 122),(R u122 (R u89 Z1340 89) 122)⟩,⟨(R Z2162 u58 58),(R Z6997 u98 98),(R Z2162 u58 58),(R Z2162 u58 58)⟩,(R u122 Z2988 122)⟩,⟨⟨Z653,Z4931,Z653,Z653⟩,⟨Z1519,Z6038,Z1519,Z1519⟩,⟨Z2332,Z7196,Z2332,Z2332⟩,Z3333⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3645,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z5078,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨Z1851,Z6422,Z1851,Z1851⟩,⟨(R u113 Z2549 113),Z7406,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R (R Z323 u3 3) u5 5),Z3866,(R (R Z323 u3 3) u5 5),(R (R Z323 u3 3) u5 5)⟩,⟨Z1141,Z5243,Z1141,Z1141⟩,⟨Z2010,(R Z6842 u98 98),Z2010,Z2010⟩,⟨Z2775,(R Z7588 u98 98),Z2775,Z2775⟩⟩,⟨⟨Z531,Z4789,Z531,Z531⟩,⟨(R u89 Z1397 89),Z5603,(R u89 Z1397 89),(R u89 Z1397 89)⟩,⟨Z2217,Z7054,Z2217,Z2217⟩,(R u127 (R u123 Z3043 123) 127)⟩,⟨⟨Z678,Z4948,Z678,Z678⟩,⟨(R u96 Z1557 96),Z6118,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u48 Z2349 48),Z7218,(R u48 Z2349 48),(R u48 Z2349 48)⟩,Z3428⟩⟩,⟨⟨⟨Z160,Z3688,Z160,Z160⟩,⟨Z1015,Z5139,Z1015,Z1015⟩,⟨(R (R (R Z1896 u5 5) u33 33) u53 53),Z6586,(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R (R Z1896 u5 5) u33 33) u53 53)⟩,⟨Z2628,(R Z7452 u98 98),Z2628,Z2628⟩⟩,⟨⟨Z359,Z4084,Z359,Z359⟩,⟨Z1188,Z5271,Z1188,Z1188⟩,⟨Z2029,Z6911,Z2029,Z2029⟩,⟨(R (R Z2811 u53 53) u63 63),(R Z7644 u98 98),(R (R Z2811 u53 53) u63 63),(R (R Z2811 u53 53) u63 63)⟩⟩,⟨⟨Z564,Z4839,Z564,Z564⟩,⟨(R u96 Z1440 96),Z5738,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u48 Z2248 48),Z7098,(R u48 Z2248 48),(R u48 Z2248 48)⟩,(R u57 Z3124 57)⟩,⟨⟨Z723,Z4977,Z723,Z723⟩,⟨(R u96 Z1603 96),(R Z6193 u98 98),(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u112 Z2387 112),(R Z7253 u98 98),(R u112 Z2387 112),(R u112 Z2387 112)⟩,Z3455⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3760,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1042,Z5183,Z1042,Z1042⟩,⟨Z1946,Z6734,Z1946,Z1946⟩,⟨Z2677,Z7507,Z2677,Z2677⟩⟩,⟨⟨(R u65 Z443 65),Z4604,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u89 Z1281 89),Z5318,(R u89 Z1281 89),(R u89 Z1281 89)⟩,⟨Z2083,Z6952,Z2083,Z2083⟩,⟨Z2840,(R Z7742 u98 98),Z2840,Z2840⟩⟩,⟨⟨Z617,Z4907,Z617,Z617⟩,⟨Z1490,Z5962,Z1490,Z1490⟩,⟨Z2295,Z7176,Z2295,Z2295⟩,(R u122 Z3191 122)⟩,⟨⟨Z765,Z5006,Z765,Z765⟩,⟨(R u96 Z1643 96),Z6262,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2434 112),Z7283,(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z3519⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z36 1) 2),Z3615,(R u2 (R u1 Z36 1) 2),(R u2 (R u1 Z36 1) 2)⟩,⟨Z922,Z5061,Z922,Z922⟩,⟨Z1797,(R Z6362 u98 98),Z1797,Z1797⟩,⟨(R u112 Z2480 112),(R Z7355 u98 98),(R u112 Z2480 112),(R u112 Z2480 112)⟩⟩,⟨⟨Z293,Z3830,Z293,Z293⟩,⟨Z1114,Z5220,Z1114,Z1114⟩,⟨Z1991,Z6797,Z1991,Z1991⟩,⟨(R (R Z2757 u50 50) u53 53),Z7545,(R (R Z2757 u50 50) u53 53),(R (R Z2757 u50 50) u53 53)⟩⟩,⟨⟨Z498,Z4765,Z498,Z498⟩,⟨(R u122 Z1348 122),Z5522,(R u122 Z1348 122),(R u122 Z1348 122)⟩,⟨Z2169,Z7021,Z2169,Z2169⟩,(R u122 Z2992 122)⟩,⟨⟨Z658,Z4935,Z658,Z658⟩,⟨(R u32 Z1523 32),Z6054,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2336,Z7202,Z2336,Z2336⟩,Z3341⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3661,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z970,Z5093,Z970,Z970⟩,⟨Z1863,Z6458,Z1863,Z1863⟩,⟨(R u113 Z2555 113),Z7415,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z335,Z3876,Z335,Z335⟩,⟨(R Z1147 u88 88),Z5258,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z2016,Z6887,Z2016,Z2016⟩,⟨Z2779,(R Z7592 u98 98),Z2779,Z2779⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z4800,(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨(R u123 (R u89 Z1401 89) 123),Z5658,(R u123 (R u89 Z1401 89) 123),(R u123 (R u89 Z1401 89) 123)⟩,⟨(R u123 Z2225 123),(R Z7072 u98 98),(R u123 Z2225 123),(R u123 Z2225 123)⟩,Z3052⟩,⟨⟨Z693,Z4958,Z693,Z693⟩,⟨(R u96 Z1561 96),Z6138,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u48 Z2359 48),(R Z7228 u98 98),(R u48 Z2359 48),(R u48 Z2359 48)⟩,Z3436⟩⟩,⟨⟨⟨Z175,Z3704,Z175,Z175⟩,⟨Z1023,Z5143,Z1023,Z1023⟩,⟨Z1911,Z6614,Z1911,Z1911⟩,⟨(R (R Z2649 u50 50) u51 51),Z7492,(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩⟩,⟨⟨Z377,Z4172,Z377,Z377⟩,⟨Z1192,Z5277,Z1192,Z1192⟩,⟨(R u48 Z2048 48),(R Z6922 u98 98),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z2819,(R Z7648 u98 98),Z2819,Z2819⟩⟩,⟨⟨Z588,Z4854,Z588,Z588⟩,⟨(R u96 Z1451 96),Z5764,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u48 Z2255 48),(R Z7108 u98 98),(R u48 Z2255 48),(R u48 Z2255 48)⟩,Z3140⟩,⟨⟨Z737,Z4985,Z737,Z737⟩,⟨(R u127 (R u96 Z1607 96) 127),Z6202,(R u127 (R u96 Z1607 96) 127),(R u127 (R u96 Z1607 96) 127)⟩,⟨(R u48 Z2402 48),Z7261,(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3462⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3764,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R (R (R Z1065 u5 5) u17 17) u53 53),Z5194,(R (R (R Z1065 u5 5) u17 17) u53 53),(R (R (R Z1065 u5 5) u17 17) u53 53)⟩,⟨Z1954,Z6751,Z1954,Z1954⟩,⟨(R u113 Z2713 113),(R Z7523 u98 98),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u65 Z450 65),Z4737,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R (R u89 (R Z1302 u81 81) 89) u121 121),Z5337,(R (R u89 (R Z1302 u81 81) 89) u121 121),(R (R u89 (R Z1302 u81 81) 89) u121 121)⟩,⟨(R u57 Z2095 57),Z6958,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z2866,(R Z7748 u98 98),Z2866,Z2866⟩⟩,⟨⟨Z628,Z4915,Z628,Z628⟩,⟨Z1501,Z5978,Z1501,Z1501⟩,⟨Z2311,Z7181,Z2311,Z2311⟩,(R u127 (R u123 Z3250 123) 127)⟩,⟨⟨Z773,Z5015,Z773,Z773⟩,⟨(R u96 Z1650 96),Z6278,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u48 Z2456 48),(R Z7297 u98 98),(R u48 Z2456 48),(R u48 Z2456 48)⟩,Z3525⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z40 1) 2),Z3619,(R u2 (R u1 Z40 1) 2),(R u2 (R u1 Z40 1) 2)⟩,⟨(R (R Z932 u66 66) u81 81),Z5065,(R (R Z932 u66 66) u81 81),(R (R Z932 u66 66) u81 81)⟩,⟨Z1814,Z6374,Z1814,Z1814⟩,⟨(R (R u112 Z2487 112) u128 128),(R Z7361 u98 98),(R (R u112 Z2487 112) u128 128),(R (R u112 Z2487 112) u128 128)⟩⟩,⟨⟨(R Z298 u66 66),Z3854,(R Z298 u66 66),(R Z298 u66 66)⟩,⟨Z1121,Z5229,Z1121,Z1121⟩,⟨Z1997,Z6802,Z1997,Z1997⟩,⟨Z2764,Z7551,Z2764,Z2764⟩⟩,⟨⟨(R Z507 u66 66),Z4773,(R Z507 u66 66),(R Z507 u66 66)⟩,⟨Z1360,Z5544,Z1360,Z1360⟩,⟨(R Z2184 u98 98),(R Z7043 u98 98),(R Z2184 u98 98),(R Z2184 u98 98)⟩,(R u122 (R Z2996 u121 121) 122)⟩,⟨⟨Z666,Z4940,Z666,Z666⟩,⟨(R u32 Z1533 32),Z6070,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2341,Z7207,Z2341,Z2341⟩,Z3392⟩⟩,⟨⟨⟨Z139,Z3668,Z139,Z139⟩,⟨(R Z988 u81 81),Z5104,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨(R Z1867 u98 98),Z6478,(R Z1867 u98 98),(R Z1867 u98 98)⟩,⟨(R u113 Z2604 113),Z7428,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z347,Z3881,Z347,Z347⟩,⟨Z1161,Z5262,Z1161,Z1161⟩,⟨Z2021,Z6901,Z2021,Z2021⟩,⟨Z2783,Z7599,Z2783,Z2783⟩⟩,⟨⟨Z551,Z4806,Z551,Z551⟩,⟨(R u32 Z1414 32),Z5693,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R u123 Z2229 123),(R Z7085 u98 98),(R u123 Z2229 123),(R u123 Z2229 123)⟩,(R Z3078 u58 58)⟩,⟨⟨Z702,Z4968,Z702,Z702⟩,⟨(R u32 Z1575 32),Z6154,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u48 Z2363 48),Z7232,(R u48 Z2363 48),(R u48 Z2363 48)⟩,Z3443⟩⟩,⟨⟨⟨(R Z188 u66 66),Z3719,(R Z188 u66 66),(R Z188 u66 66)⟩,⟨Z1030,Z5149,Z1030,Z1030⟩,⟨Z1920,Z6686,Z1920,Z1920⟩,⟨Z2666,Z7496,Z2666,Z2666⟩⟩,⟨⟨Z386,Z4220,Z386,Z386⟩,⟨(R Z1196 u88 88),Z5288,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u112 Z2064 112),Z6937,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R u127 Z2827 127),Z7659,(R u127 Z2827 127),(R u127 Z2827 127)⟩⟩,⟨⟨Z599,Z4870,Z599,Z599⟩,⟨(R u96 Z1458 96),Z5879,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u112 Z2273 112),(R Z7131 u98 98),(R u112 Z2273 112),(R u112 Z2273 112)⟩,(R u127 Z3147 127)⟩,⟨⟨Z741,Z4994,Z741,Z741⟩,⟨(R u32 Z1629 32),Z6218,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u48 Z2408 48),Z7267,(R u48 Z2408 48),(R u48 Z2408 48)⟩,Z3498⟩⟩,⟨⟨⟨Z247,Z3810,Z247,Z247⟩,⟨Z1076,Z5198,Z1076,Z1076⟩,⟨Z1966,Z6757,Z1966,Z1966⟩,⟨(R u113 Z2720 113),(R Z7527 u98 98),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z471,Z4751,Z471,Z471⟩,⟨Z1307,Z5368,Z1307,Z1307⟩,⟨(R Z2133 u121 121),Z6970,(R Z2133 u121 121),(R Z2133 u121 121)⟩,⟨(R (R Z2891 u88 88) u128 128),(R Z7754 u98 98),(R (R Z2891 u88 88) u128 128),(R (R Z2891 u88 88) u128 128)⟩⟩,⟨⟨(R (R Z643 u5 5) u9 9),Z4923,(R (R Z643 u5 5) u9 9),(R (R Z643 u5 5) u9 9)⟩,⟨(R u89 Z1505 89),Z5998,(R u89 Z1505 89),(R u89 Z1505 89)⟩,⟨Z2315,Z7187,Z2315,Z2315⟩,(R u48 (R u32 Z3283 32) 48)⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5027,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6302,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u48 Z2461 48),Z7311,(R u48 Z2461 48),(R u48 Z2461 48)⟩,Z3531⟩⟩⟩,⟨⟨⟨⟨(R u2 (R u1 Z44 1) 2),Z3635,(R u2 (R u1 Z44 1) 2),(R u2 (R u1 Z44 1) 2)⟩,⟨(R (R Z957 u3 3) u17 17),Z5069,(R (R Z957 u3 3) u17 17),(R (R Z957 u3 3) u17 17)⟩,⟨Z1821,Z6402,Z1821,Z1821⟩,⟨(R u113 Z2511 113),Z7402,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z309,Z3861,Z309,Z309⟩,⟨Z1129,Z5236,Z1129,Z1129⟩,⟨Z2004,(R Z6819 u98 98),Z2004,Z2004⟩,⟨Z2771,Z7560,Z2771,Z2771⟩⟩,⟨⟨Z512,Z4778,Z512,Z512⟩,⟨(R u89 Z1388 89),Z5551,(R u89 Z1388 89),(R u89 Z1388 89)⟩,⟨Z2202,Z7047,Z2202,Z2202⟩,(R u127 (R u123 Z3032 123) 127)⟩,⟨⟨Z670,Z4944,Z670,Z670⟩,⟨(R u96 Z1547 96),Z6102,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2345,Z7211,Z2345,Z2345⟩,Z3399⟩⟩,⟨⟨⟨(R u2 Z154 2),Z3677,(R u2 Z154 2),(R u2 Z154 2)⟩,⟨Z992,Z5122,Z992,Z992⟩,⟨Z1871,(R Z6546 u98 98),Z1871,Z1871⟩,⟨(R u113 Z2614 113),(R Z7446 u98 98),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z351,Z4056,Z351,Z351⟩,⟨Z1170,Z5266,Z1170,Z1170⟩,⟨Z2025,(R Z6907 u98 98),Z2025,Z2025⟩,⟨Z2787,Z7611,Z2787,Z2787⟩⟩,⟨⟨Z560,Z4817,Z560,Z560⟩,⟨(R u32 Z1426 32),Z5714,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u123 Z2235 123),Z7089,(R u123 Z2235 123),(R u123 Z2235 123)⟩,(R u123 Z3088 123)⟩,⟨⟨Z714,Z4972,Z714,Z714⟩,⟨(R u96 Z1599 96),Z6178,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u112 Z2377 112),(R Z7249 u98 98),(R u112 Z2377 112),(R u112 Z2377 112)⟩,Z3449⟩⟩,⟨⟨⟨(R Z193 u66 66),Z3741,(R Z193 u66 66),(R Z193 u66 66)⟩,⟨(R Z1037 u88 88),Z5163,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z1930,(R Z6721 u98 98),Z1930,Z1930⟩,⟨Z2673,Z7503,Z2673,Z2673⟩⟩,⟨⟨(R u65 Z434 65),Z4384,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u32 Z1209 32),Z5303,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u112 Z2071 112),Z6947,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R u127 Z2831 127),(R Z7736 u98 98),(R u127 Z2831 127),(R u127 Z2831 127)⟩⟩,⟨⟨Z612,Z4889,Z612,Z612⟩,⟨Z1482,Z5903,Z1482,Z1482⟩,⟨(R u112 Z2281 112),Z7154,(R u112 Z2281 112),(R u112 Z2281 112)⟩,Z3167⟩,⟨⟨Z748,Z4999,Z748,Z748⟩,⟨(R u32 Z1636 32),Z6242,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u127 (R u112 Z2430 112) 127),Z7273,(R u127 (R u112 Z2430 112) 127),(R u127 (R u112 Z2430 112) 127)⟩,Z3505⟩⟩,⟨⟨⟨Z262,Z3818,Z262,Z262⟩,⟨(R Z1090 u81 81),Z5203,(R Z1090 u81 81),(R Z1090 u81 81)⟩,⟨Z1974,Z6765,Z1974,Z1974⟩,⟨Z2731,Z7533,Z2731,Z2731⟩⟩,⟨⟨(R u2 Z476 2),Z4756,(R u2 Z476 2),(R u2 Z476 2)⟩,⟨(R u89 Z1336 89),Z5376,(R u89 Z1336 89),(R u89 Z1336 89)⟩,⟨Z2145,(R Z6993 u98 98),Z2145,Z2145⟩,⟨(R u122 Z2983 122),(R Z7762 u98 98),(R u122 Z2983 122),(R u122 Z2983 122)⟩⟩,⟨⟨Z647,Z4927,Z647,Z647⟩,⟨(R u89 Z1510 89),Z6026,(R u89 Z1510 89),(R u89 Z1510 89)⟩,⟨Z2327,(R Z7192 u98 98),Z2327,Z2327⟩,Z3322⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5033,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u2 Z1727 2),Z6318,(R u2 Z1727 2),(R u2 Z1727 2)⟩,⟨(R u48 Z2468 48),Z7316,(R u48 Z2468 48),(R u48 Z2468 48)⟩,Z3564⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34225 ok34225)
